module

public meta import Batteries.Linter.Basic
public meta import Lean.Util.CollectAxioms
public meta import PaperLib.Meta.Megatheorem
public meta import Lean.Meta.Constructions.CtorIdx

/-!
# `PaperLib.Meta.Linter.ForbidAxioms`

Environment linter forbidding raw `axiom` declarations, `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe` declarations, compiler
overrides (`@[implemented_by]`, `@[extern]`, `@[csimp]`, `initialize`/`@[init]`),
and silent megatheorem contagion:
- Foundational axioms permitted everywhere: `{propext, Classical.choice, Quot.sound}`
  (or `{propext, Quot.sound}` for `@[constructive_zf]`).
- Compiler-generated `ctorIdx` / `ctorIdx._impl` pairs on local non-unsafe,
  non-builtin inductives with `numCtors != 1` (both `0`-constructor empty and
  `>= 2`-constructor `Type`-valued inductives, public or private) are permitted
  only after exact kernel verification matching `scripts/Axioms.lean`.
- Valid `.megatheoremAx` axioms (elaborated by `megatheorem` in non-`Meta`
  `PaperLib.*` modules and verified directly in the kernel `Environment`):
  - Inside `PaperLib.*`, ONLY declarations carrying `@[megatheorem]` or
    `@[megatheorem_corollary]` (plus range-less same-module compiler auxiliaries,
    including multi-index `.match_1_1`/`.match_1_2` verified via
    `Meta.Match.Extension`) may transitively reach a `.megatheoremAx`, keeping
    all unmarked `PaperLib` modules under standard Lean axioms.
  - Outside non-`Meta` `PaperLib.*` (including `Papers.*` and `PaperLib.Meta.*`),
    `@[megatheorem]` and `@[megatheorem_corollary]` are forbidden, while `Papers.*`
    theorems may freely use `PaperLib` megatheorems and corollaries (tracked
    automatically via `collectAxioms`).
-/

public meta section

open Lean

/-- Foundational axioms permitted across `PaperLib` and `Papers`.
`sorryAx` is deliberately excluded so any `sorry` fails `lake exe runLinter`
and `lake exe axioms`. -/
@[simp] public def allowedAxioms : Array Name :=
  #[`propext,
    `Classical.choice,
    `Quot.sound]

/-- Restricted axiom set permitted on declarations tagged `@[constructive_zf]`
(forbidding `Classical.choice` and all megatheorems). -/
@[simp] public def constructiveZfAllowedAxioms : Array Name :=
  #[`propext,
    `Quot.sound]

/-- Tag attribute marking constructive ZF declarations whose transitive axiom
cone must exclude `Classical.choice` (`axs ⊆ #[propext, Quot.sound]`). -/
public initialize constructiveZfAttr : TagAttribute ←
  registerTagAttribute `constructive_zf
    "Forbid Classical.choice in this declaration's transitive axiom cone."

/-- Returns `true` when `declName` carries the `@[constructive_zf]` attribute in `env`. -/
public def hasConstructiveZfTag (env : Environment) (declName : Name) : Bool :=
  constructiveZfAttr.hasTag env declName

private def csimpEntryThmName : ScopedEnvExtension.Entry Compiler.CSimp.Entry → Name
  | .global e | .scoped _ e => e.thmName

/-- Returns every theorem name registered with `@[csimp]` or `@[scoped csimp]` inside module
`modIdx?` (or in the current in-memory module when `modIdx? = none`). -/
public def csimpDeclsInModule (env : Environment) (modIdx? : Option ModuleIdx) : Array Name :=
  let privEnv := env.setExporting false
  match modIdx? with
  | some modIdx =>
    (Compiler.CSimp.ext.ext.getModuleEntries privEnv modIdx).map csimpEntryThmName
  | none =>
    (Compiler.CSimp.ext.ext.getState privEnv).newEntries.reverse.toArray.map csimpEntryThmName

/-- Returns `true` iff `declName` carries `@[csimp]` or `@[scoped csimp]` registered in its own
module `declModIdx` (or in the current in-memory module when `declModIdx = none`, including
active `@[local csimp]`). Checking per-module entries catches `@[scoped csimp]` outside its
namespace and prevents cross-module `attribute [csimp]` from misattributing blame onto an
innocent imported target. -/
public def hasCSimpInModule (env : Environment)
    (declModIdx : Option ModuleIdx) (declName : Name) : Bool :=
  let privEnv := env.setExporting false
  match declModIdx with
  | some modIdx =>
    (Compiler.CSimp.ext.ext.getModuleEntries privEnv modIdx).any
      (csimpEntryThmName · == declName)
  | none =>
    (Compiler.CSimp.ext.ext.getState privEnv).newEntries.any
      (csimpEntryThmName · == declName) ||
      Compiler.hasCSimpAttribute privEnv declName

/-- Returns forbidden global automation attributes (`simp`, `sr_*`, `push_cast` and other
forbidden `SimpExtension`s, `norm_cast`, `ext`, `csimp`, `grind`, `instance`) attached to
`declName` in `env`. -/
private def forbiddenAutomationAttrsOn (env : Environment) (declName : Name) : CoreM (Array Name) := do
  let mut bad : Array Name := #[]
  if (Meta.simpExtension.getState env).isLemma (.decl declName) then
    bad := bad.push `simp
  let simpMap ← Meta.simpExtensionMapRef.get
  for (attrName, ext) in simpMap.toList do
    if isForbiddenMegatheoremAttr attrName && !bad.contains attrName &&
        (ext.getState env).isLemma (.decl declName) then
      bad := bad.push attrName
  if (Meta.NormCast.normCastExt.up.getState env).isLemma (.decl declName) ||
      (Meta.NormCast.normCastExt.down.getState env).isLemma (.decl declName) ||
      (Meta.NormCast.normCastExt.squash.getState env).isLemma (.decl declName) then
    bad := bad.push `norm_cast
  if (Meta.Ext.extExtension.getState env).contains declName then
    bad := bad.push `ext
  if hasCSimpInModule env (env.getModuleIdxFor? declName) declName then
    bad := bad.push `csimp
  let gs := Meta.Grind.grindExt.getState env
  if gs.ematch.contains (.decl declName) || gs.inj.contains (.decl declName)
      || gs.extThms.contains declName then
    bad := bad.push `grind
  if Meta.isInstanceCore env declName then
    bad := bad.push `instance
  return bad

private def isDigitsOnly (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

private def isAuxIndexTail (s : String) : Bool :=
  !s.isEmpty && (s.splitOn "_").all isDigitsOnly

private def isCompilerEqOrSplitter (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || s == "eq_spec" || s == "congr_simp" || s == "splitter" ||
    (s.startsWith "eq_" && isDigitsOnly (s.drop 3).toString)

private def isMatchAuxSegment (s : String) : Bool :=
  s.startsWith "match_" && isAuxIndexTail (s.drop 6).toString

private def isNonMatchCompilerAuxSegment (s : String) : Bool :=
  s.startsWith "_" || isCompilerEqOrSplitter s ||
    (s.startsWith "proof_" && isAuxIndexTail (s.drop 6).toString)

private def isCompilerAuxDeclName (n : Name) : Bool :=
  n.isInternalDetail || match n with | .str _ s => isCompilerEqOrSplitter s | _ => false

private def hasNoDeclRange (privEnv : Environment) (decl : Name) : Bool :=
  (declRangeExt.find? privEnv decl).isNone &&
    (declRangeExt.find? (level := .server) privEnv decl).isNone

/-- True iff `n` is registered as a Lean compiler matcher in `Meta.Match.Extension` for `modIdx?`
(safe under `loadExts := false`). When `allowPublicUser` is true (only after stripping an outer
aux suffix such as `.splitter`/`.eq_1`), a private name may also match its same-module public
matcher. -/
private def isMatcherInMod (privEnv : Environment) (declMod : Name)
    (modIdx? : Option ModuleIdx) (allowPublicUser : Bool) (n : Name) : Bool :=
  let check (cand : Name) : Bool :=
    match modIdx? with
    | some modIdx =>
      privEnv.getModuleIdxFor? cand == some modIdx &&
        (Meta.Match.Extension.extension.getModuleEntries privEnv modIdx).any (·.name == cand)
    | none =>
      privEnv.getModuleIdxFor? cand == none && Meta.isMatcherCore privEnv cand
  check n || (allowPublicUser && (privateToUserName? n).any fun u =>
    !isPrivateName u && n == mkPrivateNameCore declMod u && check u)

private partial def stripCompilerAuxParent (privEnv : Environment) (declMod : Name)
    (modIdx? : Option ModuleIdx) (n : Name) : Option Name :=
  let rec go (cur : Name) (stripped : Bool) : Option Name :=
    match cur with
    | .str p s =>
      if isMatchAuxSegment s then
        if isMatcherInMod privEnv declMod modIdx? stripped cur then go p true
        else none
      else if isNonMatchCompilerAuxSegment s then go p true
      else if stripped then some cur else none
    | .num p _ =>
      if isPrivatePrefix cur then none
      else match p with
        | .str _ s => if s.startsWith "_" then go p true else none
        | _ => none
    | .anonymous => none
  go n false

/-- Kernel-verified megatheorem allowance check matching `scripts/Axioms.lean`: allows `declName`
when tagged `@[megatheorem]` or `@[megatheorem_corollary]`, or when it is a range-less
compiler-generated auxiliary (including multi-index `.match_1_1`/`.match_1_2` verified via
`Meta.Match.Extension`) owned by the same module as a tagged parent. -/
public def hasVerifiedMegatheoremAllowance (env : Environment) (declName : Name) : Bool :=
  let privEnv := env.setExporting false
  let allowed (d : Name) :=
    hasMegatheoremTag privEnv d || hasMegatheoremCorollaryTag privEnv d
  let declModIdx := privEnv.getModuleIdxFor? declName
  let declMod := declOwningModule privEnv declName
  let sameModAllowed (p : Name) :=
    privEnv.getModuleIdxFor? p == declModIdx && allowed p
  allowed declName ||
    (hasNoDeclRange privEnv declName && isCompilerAuxDeclName declName &&
      (stripCompilerAuxParent privEnv declMod declModIdx declName).any fun parent =>
        sameModAllowed parent ||
          (privateToUserName? parent).any fun u =>
            !isPrivateName u && parent == mkPrivateNameCore declMod u && sameModAllowed u)

private def stripForallsN (e : Expr) : Nat → Array Expr → Option (Array Expr × Expr)
  | 0, acc => some (acc, e)
  | k + 1, acc =>
    match e with
    | .forallE _ d b _ => stripForallsN b k (acc.push d)
    | _ => none

private def stripLamsMatching (e : Expr) (doms : Array Expr) (idx : Nat := 0) : Option Expr :=
  if h : idx < doms.size then
    match e with
    | .lam _ d b _ => if d == doms[idx] then stripLamsMatching b doms (idx + 1) else none
    | _ => none
  else some e

private def stripLamsN (e : Expr) : Nat → Option Expr
  | 0 => some e
  | k + 1 => match e with | .lam _ _ b _ => stripLamsN b k | _ => none

private def mkIndAppBVars (ind : Name) (us : List Level) (n shift : Nat) : Expr :=
  mkAppN (.const ind us) (Array.ofFn (n := n) fun k => .bvar (n - 1 - k.val + shift))

/-- Return `some iv` iff `ind` is a non-unsafe, non-builtin local inductive in `modIdx?` with
`numCtors != 1` (both `0`-constructor empty inductives and `>= 2`-constructor inductives) whose
local, range-less `casesOn` matches `Lean.mkCasesOnImp` and eliminates into `Type`. -/
private def isLocalCtorIdxImplInd (privEnv : Environment) (kenv : Kernel.Environment)
    (modIdx? : Option ModuleIdx) (ind : Name) : Option InductiveVal := do
  guard (privEnv.getModuleIdxFor? ind == modIdx?)
  let some (.inductInfo iv) := kenv.find? ind | none
  guard (!iv.isUnsafe && iv.numCtors != 1 && !Compiler.LCNF.isRuntimeBuiltinType ind)
  let casesOnName := mkCasesOnName ind
  guard (privEnv.getModuleIdxFor? casesOnName == modIdx? && hasNoDeclRange privEnv casesOnName)
  let some (.defnInfo coVal) := kenv.find? casesOnName | none
  guard (coVal.levelParams.length == iv.levelParams.length + 1 && coVal.all == [casesOnName])
  let .ok (.defnDecl expCo) := mkCasesOnImp kenv ind | none
  guard (coVal.levelParams == expCo.levelParams && coVal.type == expCo.type &&
    coVal.value == expCo.value && coVal.safety == expCo.safety && coVal.hints == expCo.hints)
  return iv

/-- Verify that `(ind.ctorIdx, ind.ctorIdx._impl)` in `modIdx?` matches the exact kernel
definitions, `@[implemented_by]` binding, and range-less metadata emitted by `Lean.mkCtorIdx` /
`mkCtorIdxImpl` (public or private). -/
private def isCompilerCtorIdxPair (env : Environment) (kenv : Kernel.Environment)
    (modIdx? : Option ModuleIdx) (ind : Name) : Bool := Id.run do
  let privEnv := env.setExporting false
  let some iv := isLocalCtorIdxImplInd privEnv kenv modIdx? ind | return false
  let ctorIdxName := mkCtorIdxName ind
  let implName := Name.mkStr ctorIdxName "_impl"
  if privEnv.getModuleIdxFor? ctorIdxName != modIdx? ||
      privEnv.getModuleIdxFor? implName != modIdx? then
    return false
  if !hasNoDeclRange privEnv ctorIdxName || !hasNoDeclRange privEnv implName then
    return false
  if Compiler.getImplementedBy? privEnv ctorIdxName != some implName then
    return false
  let some (.defnInfo implVal) := kenv.find? implName | return false
  let some (.defnInfo ctorVal) := kenv.find? ctorIdxName | return false
  if implVal.safety != .unsafe || implVal.hints != .opaque ||
      implVal.levelParams != iv.levelParams || implVal.all != [implName] then
    return false
  if ctorVal.safety != .safe || !(ctorVal.hints matches .regular _) ||
      ctorVal.levelParams != iv.levelParams || ctorVal.all != [ctorIdxName] ||
      ctorVal.type != implVal.type then
    return false
  let n := iv.numParams + iv.numIndices
  let us := iv.levelParams.map mkLevelParam
  let indApp0 := mkIndAppBVars ind us n 0
  let indApp1 := mkIndAppBVars ind us n 1
  let some (doms, restTy) := stripForallsN implVal.type n (Array.mkEmpty n) | return false
  let .forallE _ discrTy (.const ``Nat []) _ := restTy | return false
  if discrTy != indApp0 then return false
  let allDoms := doms.push indApp0
  let some implBody := stripLamsMatching implVal.value allDoms | return false
  match implBody with
  | .app (.app (.const c [u]) indTy) (.bvar 0) =>
    if c != ``getObjTagNat || u.isAlwaysZero || indTy != indApp1 then return false
  | _ => return false
  let some ctorBody := stripLamsMatching ctorVal.value allDoms | return false
  ctorBody.withApp fun fn args => Id.run do
    if fn != .const (mkCasesOnName ind) (.succ .zero :: us) then return false
    let altBase := iv.numParams + 1 + iv.numIndices + 1
    if args.size != altBase + iv.numCtors then return false
    for k in [:iv.numParams] do
      if args[k]! != .bvar (n - k) then return false
    let some motiveBody := stripLamsN args[iv.numParams]! (iv.numIndices + 1) | return false
    if motiveBody != .const ``Nat [] then return false
    for k in [:iv.numIndices] do
      if args[iv.numParams + 1 + k]! != .bvar (iv.numIndices - k) then return false
    if args[iv.numParams + 1 + iv.numIndices]! != .bvar 0 then return false
    let mut cidx := 0
    for c in iv.ctors do
      let some (.ctorInfo cInfo) := kenv.find? c | return false
      if cInfo.cidx != cidx then return false
      let some altBody := stripLamsN args[altBase + cidx]! cInfo.numFields | return false
      if altBody != .lit (.natVal cidx) then return false
      cidx := cidx + 1
    return true

/-- Returns `true` iff `n` is a verified compiler-generated `ind.ctorIdx._impl` in `modIdx?`. -/
public def isCompilerCtorIdxImpl (env : Environment) (kenv : Kernel.Environment)
    (modIdx? : Option ModuleIdx) : Name → Bool
  | .str (.str ind "ctorIdx") "_impl" => isCompilerCtorIdxPair env kenv modIdx? ind
  | _ => false

/-- Returns `true` iff `(n, target)` is a verified compiler-generated
`@[implemented_by ind.ctorIdx._impl]` binding on `ind.ctorIdx` in `modIdx?`. -/
public def isCompilerCtorIdx (env : Environment) (kenv : Kernel.Environment)
    (modIdx? : Option ModuleIdx) (n target : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" =>
    target == .str n "_impl" && isCompilerCtorIdxPair env kenv modIdx? ind
  | _ => false

open Batteries.Tactic.Lint in
/-- Checks the transitive axioms of every declaration against `allowedAxioms`,
`constructiveZfAllowedAxioms`, compiler-override / `unsafe` rules (with verified
`ctorIdx`/`ctorIdx._impl` parity), and the `PaperLib` megatheorem anti-contagion rules. -/
@[env_linter, simp] public def forbidExtraAxioms : Batteries.Linter where
  noErrorsFound := "No constants with extra axioms"
  errorsFound := "FOUND constants with extra axioms"
  test declName := withoutExporting do
    let env ← getEnv
    let privEnv := env.setExporting false
    let kenv := privEnv.checked.get
    let declMod := declOwningModule privEnv declName
    let declModIdx := privEnv.getModuleIdxFor? declName
    let isMetaMod := (`PaperLib.Meta).isPrefixOf declMod
    if !isAllowedMegatheoremModule declMod &&
        (hasMegatheoremTag privEnv declName || hasMegatheoremCorollaryTag privEnv declName) then
      return m!"`{declName}` in `{declMod}` carries `@[megatheorem]` or \
        `@[megatheorem_corollary]`; canonical megatheorems and corollaries must live in \
        non-`Meta` `PaperLib.*` modules, never `{declMod}`"
    if isAllowedMegatheoremModule declMod && hasMegatheoremTag privEnv declName then
      let badAttrs ← forbiddenAutomationAttrsOn privEnv declName
      unless badAttrs.isEmpty do
        return m!"`{declName}` in `{declMod}` carries `@[megatheorem]` together with \
          forbidden automation attribute(s) `{badAttrs.toList}`; remove them to prevent \
          silent megatheorem contagion"
    let c ← getConstInfo declName
    if !isMetaMod then
      let isUns := (kenv.find? declName).any (·.isUnsafe) || c.isUnsafe
      if isUns && !isCompilerCtorIdxImpl privEnv kenv declModIdx declName then
        return m!"`{declName}` in `{declMod}` is a forbidden `unsafe` declaration"
      if isExtern privEnv declName then
        return m!"`{declName}` in `{declMod}` uses forbidden `@[extern]`"
      if let some impl := Compiler.getImplementedBy? privEnv declName then
        if !isCompilerCtorIdx privEnv kenv declModIdx declName impl then
          return m!"`{declName}` in `{declMod}` uses forbidden `@[implemented_by]`"
      if hasCSimpInModule privEnv declModIdx declName then
        return m!"`{declName}` in `{declMod}` uses forbidden `@[csimp]`"
      if hasInitAttr privEnv declName || isIOUnitInitFn privEnv declName then
        return m!"`{declName}` in `{declMod}` uses forbidden `initialize`/`@[init]`"
    match c with
    | .axiomInfo _ =>
      if allowedAxioms.contains declName || isValidMegatheoremAxiom privEnv declName then
        return none
      return m!"`{declName}` is a forbidden raw `axiom`! Only foundational Lean axioms and \
        `megatheorem` declarations in non-`Meta` `PaperLib.*` modules are permitted"
    | .thmInfo _
    | .defnInfo _
    | .opaqueInfo _
    | .inductInfo _
    | .ctorInfo _
    | .recInfo _ =>
      let axs ← Lean.collectAxioms declName
      if hasConstructiveZfTag privEnv declName then
        unless !axs.all (constructiveZfAllowedAxioms.contains ·) do return none
        return m!"`{declName}` is tagged `@[constructive_zf]` but uses axioms `{axs}` \
          (only `{constructiveZfAllowedAxioms}` allowed)"
      let extra := axs.filter (!allowedAxioms.contains ·)
      if extra.isEmpty then
        return none
      let invalid := extra.filter (!isValidMegatheoremAxiom privEnv ·)
      unless invalid.isEmpty do
        return m!"`{declName}` uses forbidden axiom(s) `{invalid}` \
          (full axiom cone: `{axs}`)"
      let inHorizon := declMod == `PaperLib || (`PaperLib).isPrefixOf declMod
      if inHorizon && !hasVerifiedMegatheoremAllowance privEnv declName then
        return m!"`{declName}` in `{declMod}` depends on megatheorem axiom(s) `{extra}` \
          without `@[megatheorem_corollary]`! Unmarked `PaperLib` declarations must \
          stay under standard Lean axioms; either prove `{declName}` unconditionally or \
          mark intentional megatheorem consequences `@[megatheorem_corollary]`"
      return none
    | _ => return none

end
