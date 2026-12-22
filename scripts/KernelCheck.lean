/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Lean

/-!
# `KernelCheck.lean`: kernel-level hygiene and baseline declaration lock

Complements `scripts/check_source_options.py`, `lake build`, `lake exe module-system`, and
`lake exe axioms` by inspecting compiled module data in the Lean kernel to reject:
- `import all`
- compiler overrides (`@[csimp]`, `@[extern]`, `@[implemented_by]`)
- `unsafe` declarations and `initialize` / `@[init]` hooks
- disproof/refutation/counterexample theorems whose kernel proof terms (directly, via tactics
  such as `simp`/`norm_num`, or through module-local `private`/auxiliary helpers) rely on
  unambiguous Lean/Mathlib totalization junk-value lemmas (e.g., `div_zero`, `integral_undef`,
  `deriv_zero_of_not_differentiableAt`, `Real.sSup_empty`, `riemannZeta_one`)
- public non-`@[expose]` definitions in strict-`module` `PaperLib.*` content modules that are not
  referenced in any public theorem or lemma signature of the module (including bundled equivalences
  and definitions mentioned only in unreferenced abbreviations or private bodies)
- newly minted axioms or megatheorems (when `--forbid-new-axioms` is passed)
- deletions, signature edits, visibility reductions, or non-proof definition/opaque body edits to
  pre-existing public declarations (when `--baseline <Mod> <Base.lean>` is passed).

Baseline elaboration mirrors `PaperLib` `lakefile.toml` `[leanOptions]`. Reducibility and
attributes (`abbrev` vs `@[expose] def`, `@[simp]`, `@[instance]`, `@[ext]`) and indirect `private`
helper edits are intentionally not compared.

Usage:
  `lake env lean --run scripts/KernelCheck.lean [--forbid-new-axioms]
    [--module <Mod>]... [--baseline <Mod> <Base.lean>]...`
-/

open Lean

private def parseMod (s : String) : Name :=
  let flush (c : List Char) (a : Name) :=
    if c.isEmpty then a else .str a (String.ofList c.reverse)
  let rec go : List Char → Bool → List Char → Name → Name
    | [], _, cur, acc => flush cur acc
    | '«' :: r, q, cur, acc => go r true (if q then '«' :: cur else cur) acc
    | '»' :: r, q, cur, acc => go r false (if q then cur else '»' :: cur) acc
    | '.' :: r, true, cur, acc => go r true ('.' :: cur) acc
    | '.' :: r, false, cur, acc => go r false [] (flush cur acc)
    | ch :: r, q, cur, acc => go r q (ch :: cur) acc
  go s.trimAscii.toString.toList false [] .anonymous

private def proofTypeIn? (env : Environment) (lctx : LocalContext) (e : Expr) : IO (Option Expr) := do
  let coreCtx : Core.Context := { fileName := "<kernel-check>", fileMap := default }
  try
    let (res, _) ← ((do
      if ← Meta.isProof e then return some (← Meta.inferType e) else return none
    ).run' { lctx }).toIO coreCtx { env }
    return res
  catch _ =>
    return none

/-- Compares expressions modulo proof-irrelevant (`Prop`) subterms of the same proposition
(avoiding false positives when hoisted `_proof_N` indices shift in types or bodies) and, when
`allowSorry` is true, permits replacing only `sorryAx` subterms in definition/opaque bodies. -/
private partial def eqModProofs (baseEnv privEnv : Environment)
    (bLctx fLctx : LocalContext) (b f : Expr) (nextId : Nat) (allowSorry : Bool) : IO Bool := do
  let rec go (bL fL : LocalContext) (be fe : Expr) (nid : Nat) : IO Bool := do
    if be.equal fe then return true
    if allowSorry && be.isAppOf ``sorryAx then return true
    if let (some bTy, some fTy) :=
        (← proofTypeIn? baseEnv bL be, ← proofTypeIn? privEnv fL fe) then
      return ← go bL fL bTy fTy nid
    match be, fe with
    | .mdata _ b', _ => go bL fL b' fe nid
    | _, .mdata _ f' => go bL fL be f' nid
    | .app bf ba, .app ff fa =>
      if !(← go bL fL bf ff nid) then return false
      go bL fL ba fa nid
    | .lam bn bt bb bi, .lam fn ft fb fi =>
      if bi != fi || !(← go bL fL bt ft nid) then return false
      let id : FVarId := { name := .num `_kernel_check nid }
      let fv := Expr.fvar id
      go (bL.mkLocalDecl id bn bt bi) (fL.mkLocalDecl id fn ft fi)
        (bb.instantiate1 fv) (fb.instantiate1 fv) (nid + 1)
    | .forallE bn bt bb bi, .forallE fn ft fb fi =>
      if bi != fi || !(← go bL fL bt ft nid) then return false
      let id : FVarId := { name := .num `_kernel_check nid }
      let fv := Expr.fvar id
      go (bL.mkLocalDecl id bn bt bi) (fL.mkLocalDecl id fn ft fi)
        (bb.instantiate1 fv) (fb.instantiate1 fv) (nid + 1)
    | .letE bn bt bv bb nd, .letE fn ft fv fb nd' =>
      if nd != nd' || !(← go bL fL bt ft nid) || !(← go bL fL bv fv nid) then
        return false
      let id : FVarId := { name := .num `_kernel_check nid }
      let fvar := Expr.fvar id
      go (bL.mkLetDecl id bn bt bv nd) (fL.mkLetDecl id fn ft fv nd')
        (bb.instantiate1 fvar) (fb.instantiate1 fvar) (nid + 1)
    | .proj bt bi bs, .proj ft fi fs =>
      if bt != ft || bi != fi then return false
      go bL fL bs fs nid
    | _, _ => return false
  go bLctx fLctx b f nextId

private def isUserDecl (n : Name) : Bool :=
  !isPrivateName n && !n.isInternalDetail

private def baselineOptions : Options :=
  ({} : Options)
    |>.setBool `pp.unicode.fun true
    |>.setBool `autoImplicit false
    |>.setBool `relaxedAutoImplicit false
    |>.set `maxSynthPendingDepth (3 : Nat)
    |>.setBool `warningAsError false
    |>.setBool `warn.sorry false

/-- True when `ind` is a multi-constructor inductive defined in `modIdx` itself. -/
private def isLocalMultiCtorInd (env : Environment) (modIdx : ModuleIdx) (ind : Name) : Bool :=
  env.getModuleIdxFor? ind == some modIdx &&
    match env.checked.get.find? ind with
    | some (.inductInfo iv) => iv.ctors.length >= 2
    | _ => false

/-- Recognizes the compiler-synthesized unsafe `T.ctorIdx._impl` helper for local `T`. -/
private def isCompilerCtorIdxImpl (env : Environment) (modIdx : ModuleIdx) : Name → Bool
  | .str (.str ind "ctorIdx") "_impl" => isLocalMultiCtorInd env modIdx ind
  | _ => false

/-- Recognizes the compiler-synthesized `@[implemented_by T.ctorIdx._impl]` on `T.ctorIdx`. -/
private def isCompilerCtorIdx (env : Environment) (modIdx : ModuleIdx) (n target : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" => target == .str n "_impl" && isLocalMultiCtorInd env modIdx ind
  | _ => false

/-- Unambiguous Lean/Mathlib totalization junk-value lemmas forbidden in
disproof/refutation/counterexample proofs. -/
private def disproofJunkLemmas : NameSet :=
  ([ `MeasureTheory.integral_undef
   , `intervalIntegral.integral_undef
   , `circleIntegral.integral_undef
   , `MeasureTheory.VectorMeasure.integral_undef
   , `deriv_zero_of_not_differentiableAt
   , `fderiv_zero_of_not_differentiableAt
   , `gradient_eq_zero_of_not_differentiableAt
   , `SimpleGraph.dist_eq_zero_of_not_reachable
   , `Real.sSup_of_not_bddAbove
   , `Real.sInf_of_not_bddBelow
   , `csSup_of_not_bddAbove
   , `csInf_of_not_bddBelow
   , `tsum_eq_zero_of_not_summable
   , `Real.sSup_empty
   , `Real.sInf_empty
   , `div_zero
   , `Nat.div_zero
   , `Int.ediv_zero
   , `EuclideanDomain.div_zero
   , `EReal.div_zero
   , `Ordinal.div_zero
   , `Real.sqrt_eq_zero_of_nonpos
   , `ZMod.inv_zero
   , `Complex.Gamma_zero
   , `Real.Gamma_zero
   , `Complex.Gamma_neg_nat_eq_zero
   , `Real.Gamma_neg_nat_eq_zero
   , `Matrix.nonsing_inv_apply_not_isUnit
   , `riemannZeta_one
   , `Mathlib.Meta.NormNum.isNat_inv_zero
   , `Mathlib.Meta.NormNum.isInt_ediv_zero
   ] : List Name).foldl (·.insert ·) {}

private def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithChars xs ys

private def containsChars (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty
  | s@(_ :: xs) => startsWithChars s pat || containsChars pat xs

/-- True when `s` contains `"refut"` not immediately preceded by `"ir"`. -/
private def containsRefutNotIrrefut (s : List Char) : Bool :=
  let rec go (p2 p1 : Option Char) : List Char → Bool
    | [] => false
    | cur@(c :: xs) =>
      (startsWithChars cur ['r', 'e', 'f', 'u', 't'] && !(p2 == some 'i' && p1 == some 'r')) ||
        go p1 (some c) xs
  go none none s

private def disproofKeywords : List (List Char) :=
  ["disproof", "disprov", "counterexample", "errata", "erratum", "literal_false"].map String.toList

private def isDisproofSegment (s : String) : Bool :=
  let cs := s.toLower.toList
  disproofKeywords.any (containsChars · cs) || containsRefutNotIrrefut cs

private def isDigitsOnly (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

private def isCompilerAuxSegment (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || s == "eq_spec" ||
    s == "congr_simp" || s == "splitter" ||
    s == "induct" || s == "induct_unfolding" ||
    s == "fun_cases" || s == "fun_cases_unfolding" || s == "mutual_induct" ||
    (s.startsWith "eq_" && isDigitsOnly (s.drop 3).toString) ||
    (s.startsWith "match_" && isDigitsOnly (s.drop 6).toString) ||
    (s.startsWith "proof_" && isDigitsOnly (s.drop 6).toString) ||
    (s.startsWith "_proof_" && isDigitsOnly (s.drop 7).toString)

private def isCompilerAuxName (n : Name) : Bool :=
  n.isInternalDetail || match n with
    | .str _ s => isCompilerAuxSegment s
    | .num (.str _ "_auxLemma") _ => true
    | _ => false

/-- True for non-`Meta`, non-root `PaperLib.*` content modules subject to the opacity gate. -/
private def isCheckedPaperLibMod (mod : Name) : Bool :=
  (`PaperLib).isPrefixOf mod && mod != `PaperLib && mod != `PaperLib.SmokeTest &&
    !(`PaperLib.Meta).isPrefixOf mod

/-- True for auto-generated constructor `.inj`, `.injEq`, and `.sizeOf_spec` theorems. -/
private def isCtorBoilerplateThm (env : Environment) : Name → Bool
  | .str parent s =>
    (s == "inj" || s == "injEq" || s == "sizeOf_spec") &&
      (env.checked.get.find? parent matches some (.ctorInfo _))
  | _ => false

/-- True when `n` or an enclosing parent name is a registered global or scoped instance
(covering both `@[no_expose] instance` declarations and `deriving` helpers like `instBEqT.beq`). -/
private def hasInstanceAncestor (instNames : NameSet) : Name → Bool
  | .anonymous => false
  | n@(.str parent _) => instNames.contains n || hasInstanceAncestor instNames parent
  | n@(.num parent _) => instNames.contains n || hasInstanceAncestor instNames parent

/-- Finds public non-`@[expose]` definitions in a `PaperLib.*` `module` (present in `expMd` with
`hasValue = false` and in `privEnv` as `.defnInfo`) that are not referenced in any public
theorem/lemma signature of `mod` (transitively unfolding module-local exposed definitions such as
`abbrev`s). Runs in a `@[noinline]` frame so `expMd`'s region can be freed immediately after. -/
@[noinline] private def findOpaquePublicDefIssues
    (mod : Name) (expMd : ModuleData) (privEnv : Environment) (modIdx : ModuleIdx)
    (modData : ModuleData) (baseLocal : PHashMap Name ConstantInfo) : BaseIO (Array String) := do
  if !expMd.isModule then return #[]
  let mut expHasValue : NameMap Bool := {}
  for c in expMd.constants do
    expHasValue := expHasValue.insert c.name c.hasValue
  let mut instNames : NameSet := {}
  for entry in Meta.instanceExtension.ext.getModuleEntries privEnv modIdx do
    let gn? := match entry with
      | .scoped _ se => se.globalName?
      | .global ge => ge.globalName?
    if let some gn := gn? then
      instNames := instNames.insert gn
  let mut pubThmUsed : NameSet := {}
  for name in modData.constNames do
    if !isPrivateName name && !isCompilerAuxName name && !isCtorBoilerplateThm privEnv name &&
        !privEnv.isProjectionFn name && expHasValue.contains name then
      if let some (.thmInfo tv) := privEnv.checked.get.find? name then
        for c in tv.type.getUsedConstants do
          pubThmUsed := pubThmUsed.insert c
  let mut worklist := pubThmUsed.toArray
  let mut head : Nat := 0
  while head < worklist.size do
    let cur := worklist[head]!
    head := head + 1
    if expHasValue.find? cur == some true then
      if let some (.defnInfo dv) := privEnv.checked.get.find? cur then
        for c in dv.type.getUsedConstants do
          if !pubThmUsed.contains c then
            pubThmUsed := pubThmUsed.insert c
            worklist := worklist.push c
        for c in dv.value.getUsedConstants do
          if !pubThmUsed.contains c then
            pubThmUsed := pubThmUsed.insert c
            worklist := worklist.push c
  let mut opaqueDefs : Array Name := #[]
  for name in modData.constNames do
    if !isPrivateName name && !isCompilerAuxName name && !baseLocal.contains name &&
        expHasValue.find? name == some false then
      if privEnv.checked.get.find? name matches some (.defnInfo _) then
        if !isMarkedMeta privEnv name && !hasInstanceAncestor instNames name &&
            !privEnv.isProjectionFn name && !isAuxRecursor privEnv name &&
            !isNoConfusion privEnv name && !pubThmUsed.contains name then
          opaqueDefs := opaqueDefs.push name
  let sorted := opaqueDefs.qsort Name.lt
  return sorted.map fun name =>
    let lineTag := match declRangeExt.find? privEnv name with
      | some r => s!" (line {r.range.pos.line})"
      | none => ""
    s!"{mod}: {name}{lineTag}: public non-`@[expose]` def is not referenced in any public \
      theorem/lemma signature (mark `@[expose]`, add a public specification/unfolding theorem, \
      or make it `private`)"

/-- Checks `mod`'s exported `.olean` for unreferenced opaque public definitions in `PaperLib.*`. -/
private unsafe def checkPaperLibOpaquePublicDefs
    (mod : Name) (privEnv : Environment) (modIdx : ModuleIdx) (modData : ModuleData)
    (baseLocal : PHashMap Name ConstantInfo) : IO (Array String) := do
  if !isCheckedPaperLibMod mod then return #[]
  let oleanPath ← try findOLean mod catch _ => return #[]
  if !(← oleanPath.pathExists) then return #[]
  let (expMd, expReg) ← readModuleData oleanPath
  let msgs ← findOpaquePublicDefIssues mod expMd privEnv modIdx modData baseLocal
  expReg.free
  return msgs

/-- True for user-authored public or private theorem names denoting a disproof, refutation,
counterexample, or erratum (excluding `irrefut*` and compiler-synthesized auxiliary constants). -/
private def isDisproofDeclName (env : Environment) (n : Name) : Bool :=
  let user := (privateToUserName? n).getD n
  if (declRangeExt.find? env n).isNone && isCompilerAuxName user then false
  else match user with
    | .str _ s => isDisproofSegment s
    | _ => false

/-- Walks the kernel proof term of `root` together with any module-local `private` declarations
and compiler-synthesized auxiliary constants it references, stopping at imported modules so
upstream library proofs are not traversed. Returns sorted `(junkLemma, helperChain)` pairs. -/
private partial def findDisproofJunkUses (env : Environment) (modIdx : ModuleIdx) (root : Name) :
    Array (Name × List Name) := Id.run do
  let mut visited : NameSet := ({} : NameSet).insert root
  let mut found : NameMap (List Name) := {}
  let mut queue : Array (Name × List Name) := #[(root, [])]
  let mut head : Nat := 0
  while head < queue.size do
    let (cur, path) := queue[head]!
    head := head + 1
    let curUser := (privateToUserName? cur).getD cur
    let value? : Option Expr :=
      match env.checked.get.find? cur with
      | some (.thmInfo v) => some v.value
      | some (.defnInfo v) =>
        if isPrivateName cur || isCompilerAuxName curUser then some v.value else none
      | _ => none
    if let some val := value? then
      for c in val.getUsedConstants do
        if disproofJunkLemmas.contains c then
          if !found.contains c then
            found := found.insert c path
        else if !visited.contains c && env.getModuleIdxFor? c == some modIdx then
          let user := (privateToUserName? c).getD c
          let isAux := isCompilerAuxName user
          if isPrivateName c || isAux then
            visited := visited.insert c
            let nextPath := if isAux then path else path ++ [user]
            queue := queue.push (c, nextPath)
  return found.toArray.qsort fun a b => Name.lt a.1 b.1

private unsafe def checkModule
    (mod : Name) (hasBaseline : Bool) (baseEnv? : Option Environment) (forbidNewAxioms : Bool) :
    IO (Array String) := do
  let mut issues : Array String := #[]
  let note (msg : String) : String := s!"{mod}: {msg}"
  if hasBaseline && baseEnv?.isNone then
    issues := issues.push (note "baseline file failed to elaborate")
  let pubEnv? ←
    if baseEnv?.isSome then
      pure (some (← importModules #[{ module := mod }] {} (level := .exported)))
    else
      pure none
  let privEnv := (← importModules #[{ module := mod, importAll := true }] {}).setExporting false
  let some modIdx := privEnv.getModuleIdx? mod
    | return #[s!"{mod}: module not found in environment"]
  let modData := privEnv.header.moduleData[modIdx.toNat]!
  if modData.imports.any (·.importAll) then
    issues := issues.push (note "`import all` is forbidden")
  if !(Compiler.CSimp.ext.ext.getModuleEntries privEnv modIdx).isEmpty then
    issues := issues.push (note "@[csimp] is forbidden")
  let baseLocal : PHashMap Name ConstantInfo := (baseEnv?.map (·.constants.map₂)).getD {}
  let basePriv? : Option Environment := baseEnv?.map (·.setExporting false)
  for name in modData.constNames do
    if let some ci := privEnv.checked.get.find? name then
      if ci.isUnsafe && !isCompilerCtorIdxImpl privEnv modIdx name then
        issues := issues.push (note s!"{name}: unsafe declaration")
      if (ci matches .thmInfo _) && isDisproofDeclName privEnv name then
        let displayName := (privateToUserName? name).getD name
        for (junk, chain) in findDisproofJunkUses privEnv modIdx name do
          let via :=
            if chain.isEmpty then ""
            else s!" (via {" -> ".intercalate (chain.map toString)})"
          issues := issues.push <| note
            s!"{displayName}: disproof/counterexample proof uses totalization junk lemma `{junk}`{via}"
      if forbidNewAxioms then
        if let .axiomInfo av := ci then
          let kept ← match basePriv?, baseLocal.find? name with
            | some basePriv, some (.axiomInfo bv) =>
              if bv.levelParams != av.levelParams then pure false
              else eqModProofs basePriv privEnv {} {} bv.type av.type 0 (allowSorry := false)
            | _, _ => pure false
          if !kept then
            issues := issues.push (note s!"{name}: new axiom/megatheorem is forbidden")
    if isExtern privEnv name then
      issues := issues.push (note s!"{name}: @[extern] is forbidden")
    if let some impl := Compiler.getImplementedBy? privEnv name then
      if !isCompilerCtorIdx privEnv modIdx name impl then
        issues := issues.push (note s!"{name}: @[implemented_by] is forbidden")
    if hasInitAttr privEnv name || isIOUnitInitFn privEnv name
        || (getInitFnNameFor? privEnv name).isSome then
      issues := issues.push (note s!"{name}: initialize/@[init] is forbidden")
  issues := issues ++
    (← checkPaperLibOpaquePublicDefs mod privEnv modIdx modData baseLocal)
  if let (some baseEnv, some pubEnv) := (baseEnv?, pubEnv?) then
    let basePub := baseEnv.setExporting true
    let basePriv := baseEnv.setExporting false
    for (name, bci) in baseLocal.toList do
      if isUserDecl name then
        if let some bpub := basePub.find? name then
          match pubEnv.find? name with
          | none => issues := issues.push (note s!"missing locked declaration `{name}`")
          | some fci =>
            let sameSig ←
              if fci.levelParams != bci.levelParams then pure false
              else eqModProofs basePriv privEnv {} {} bci.type fci.type 0 (allowSorry := false)
            if !sameSig then
              issues := issues.push (note s!"altered signature of `{name}`")
            else if bpub.hasValue && !fci.hasValue then
              issues := issues.push (note s!"reduced visibility of `{name}`")
            else match bci, (privEnv.find? name).getD fci with
              | .defnInfo bv, .defnInfo fv =>
                if !(← eqModProofs basePriv privEnv {} {} bv.value fv.value 0 (allowSorry := true)) then
                  issues := issues.push (note s!"altered definition of `{name}`")
              | .opaqueInfo bv, .opaqueInfo fv =>
                if !(← eqModProofs basePriv privEnv {} {} bv.value fv.value 0 (allowSorry := true)) then
                  issues := issues.push (note s!"altered definition of `{name}`")
              | .inductInfo bv, .inductInfo fv =>
                if fv.ctors != bv.ctors then
                  issues := issues.push (note s!"altered constructors of `{name}`")
              | .thmInfo _, .thmInfo _
              | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _
              | .axiomInfo _, .axiomInfo _ | .axiomInfo _, .thmInfo _ => pure ()
              | _, _ => issues := issues.push (note s!"altered kind of `{name}`")
  return issues

private structure CliConfig where
  forbidNewAxioms : Bool := false
  targets : Array (Name × Option String) := #[]

private partial def parseArgs (args : List String) (cfg : CliConfig := {}) :
    Except String CliConfig :=
  match args with
  | [] => .ok cfg
  | "--forbid-new-axioms" :: rest => parseArgs rest { cfg with forbidNewAxioms := true }
  | "--module" :: m :: rest =>
    parseArgs rest { cfg with targets := cfg.targets.push (parseMod m, none) }
  | "--baseline" :: m :: p :: rest =>
    parseArgs rest { cfg with targets := cfg.targets.push (parseMod m, some p) }
  | flag :: _ =>
    .error s!"kernel-check: invalid or incomplete argument `{flag}`"

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error msg => IO.eprintln msg; return 2
  if cfg.targets.isEmpty then
    IO.eprintln "usage: KernelCheck.lean [--forbid-new-axioms] \
      [--module <Mod>]... [--baseline <Mod> <Base.lean>]..."
    return 2
  initSearchPath (← findSysroot)
  -- Elaborate all trusted baseline sources before `importModules` (without `loadExts := true`)
  -- runs on candidate `.olean`s, as Lean 4.36 rejects `runFrontend` after a non-`loadExts` import.
  let mut prepared : Array (Name × Bool × Option Environment) := #[]
  for (mod, basePath?) in cfg.targets do
    match basePath? with
    | none => prepared := prepared.push (mod, false, none)
    | some basePath =>
      enableInitializersExecution
      let env? ← Elab.runFrontend (← IO.FS.readFile basePath) baselineOptions basePath mod
      prepared := prepared.push (mod, true, env?)
  let mut failed := false
  for (mod, hasBase, baseEnv?) in prepared do
    for msg in ← checkModule mod hasBase baseEnv? cfg.forbidNewAxioms do
      IO.eprintln msg
      failed := true
  return if failed then 1 else 0
