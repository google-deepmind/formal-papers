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

-- Adapted from Batteries' `scripts/runLinter.lean` for Formal Papers (`PaperLib` & `Papers`).
-- Stays non-`module` so `importModules` (`importAll := true`) exposes all docstrings to
-- `Lean.findDocString?`, and imports Mathlib/PaperLib linters directly in `runLinterOnGroups`.
import Batteries.Linter
import Batteries.Data.Array.Basic
import Lake.CLI.Main
import Lean
import Std.Sync.Mutex

set_option autoImplicit true -- to match Batteries

open Lean Core Meta Elab Command Batteries.Linter Lake
open System (FilePath)

/-- Collect all declarations in modules satisfying `includeModule`. -/
def getDeclsFilterModuleName (includeModule : Name → Bool) : CoreM (Array Name) := do
  let env ← getEnv; let mut decls ← getDeclsInCurrModule
  let modNames := env.header.moduleNames; let modData := env.header.moduleData
  for i in [:modNames.size] do
    if includeModule modNames[i]! then
      let idx : ModuleIdx := i
      for declName in modData[i]!.constNames do
        if env.getModuleIdxFor? declName == some idx then decls := decls.push declName
  return decls

private def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]
private def constructiveZfAllowedAxioms : Array Name := #[`propext, `Quot.sound]

def declOwningMod (env : Environment) (declName : Name) : Name :=
  (env.getModuleIdxFor? declName).bind (env.header.moduleNames[·.toNat]?) |>.getD env.mainModule

/-- True iff `mod` is strictly under `PaperLib.*` (excluding root `PaperLib` and `Meta`). -/
def isAllowedMegatheoremMod (mod : Name) : Bool :=
  (`PaperLib).isPrefixOf mod && mod != `PaperLib && !(`PaperLib.Meta).isPrefixOf mod

structure LinterTagSets where
  mega : Std.HashSet Name := {}
  cor  : Std.HashSet Name := {}
  zf   : Std.HashSet Name := {}

/-- Single-pass extraction of `megatheorem`, `megatheorem_corollary`, and `constructive_zf` tags. -/
unsafe def collectLinterTagSets (env : Environment) : LinterTagSets := Id.run do
  let mut mega : Std.HashSet Name := {}; let mut cor : Std.HashSet Name := {}
  let mut zf : Std.HashSet Name := {}
  for md in env.header.moduleData do for (ename, entries) in md.entries do
    if ename == `megatheorem then
      for entry in entries do mega := mega.insert (unsafeCast entry : Name)
    else if ename == `megatheorem_corollary then
      for entry in entries do cor := cor.insert (unsafeCast entry : Name)
    else if ename == `constructive_zf then
      for entry in entries do zf := zf.insert (unsafeCast entry : Name)
  return { mega, cor, zf }

private def isDigitsOnly (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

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

def hasMegaAllowance
    (env : Environment) (megaSet corSet : Std.HashSet Name) (decl : Name) : Bool :=
  let privEnv := env.setExporting false
  let allowed (d : Name) := megaSet.contains d || corSet.contains d
  let declModIdx := privEnv.getModuleIdxFor? decl
  let declMod := declOwningMod privEnv decl
  let sameModAllowed (p : Name) :=
    privEnv.getModuleIdxFor? p == declModIdx && allowed p
  allowed decl ||
    (hasNoDeclRange privEnv decl && isCompilerAuxDeclName decl &&
      (stripCompilerAuxParent privEnv declMod declModIdx decl).any fun parent =>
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

def isCompilerCtorIdxImpl (env : Environment) (kenv : Kernel.Environment)
    (modIdx? : Option ModuleIdx) : Name → Bool
  | .str (.str ind "ctorIdx") "_impl" => isCompilerCtorIdxPair env kenv modIdx? ind
  | _ => false

def isCompilerCtorIdx (env : Environment) (kenv : Kernel.Environment)
    (modIdx? : Option ModuleIdx) (n target : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" =>
    target == .str n "_impl" && isCompilerCtorIdxPair env kenv modIdx? ind
  | _ => false

/-- Kernel-environment check that `axName` is a private `<thm>.megatheoremAx` axiom in a
non-`Meta` `PaperLib.*` module paired with an identical `@[megatheorem]` theorem. -/
private def isValidMegatheoremAx
    (env : Environment) (megaSet : Std.HashSet Name) (axName : Name) : Bool :=
  (do
    guard (isPrivateName axName)
    let privEnv := env.setExporting false
    let kenv := privEnv.checked.get
    let .axiomInfo axVal ← kenv.find? axName | none
    let axMod := declOwningMod privEnv axName
    guard (isAllowedMegatheoremMod axMod)
    let .str thmName "megatheoremAx" ← privateToUserName? axName | none
    guard (axName == mkPrivateNameCore axMod (.str thmName "megatheoremAx"))
    let .thmInfo thmVal ← kenv.find? thmName | none
    guard (privEnv.getModuleIdxFor? thmName == privEnv.getModuleIdxFor? axName)
    guard (megaSet.contains thmName && thmVal.levelParams == axVal.levelParams &&
      thmVal.type == axVal.type)
    guard (thmVal.value == mkConst axName (axVal.levelParams.map mkLevelParam))).isSome

def getLakeWorkspace : IO Workspace := do
  let (elanInstall?, leanInstall?, lakeInstall?) ← findInstall?
  let config ← MonadError.runEIO <| mkLoadConfig { elanInstall?, leanInstall?, lakeInstall? }
  let some ws ← loadWorkspace config |>.toBaseIO
    | throw <| IO.userError "failed to load Lake workspace"
  return ws

structure LinterConfig where
  showHelp           : Bool := false
  noBuild            : Bool := false
  fastNoWorkspace    : Bool := false
  inShard            : Bool := false
  lintOnly           : Bool := false
  isolateOut?        : Option String := none
  noBisectCollisions : Bool := false
  jobs?              : Option Nat := none
  batchSize?         : Option Nat := none

private def parsePositiveNatArg (flag raw : String) : Except String Nat :=
  match raw.trimAscii.toString.toNat? with
  | some n => if n > 0 then .ok n else .error s!"{flag} requires a positive integer, got `{raw}`"
  | none => .error s!"{flag} requires a positive integer, got `{raw}`"

private def validateIsolateOutPath (raw : String) : Except String String :=
  let s := raw.trimAscii.toString
  if s.isEmpty then .error "empty path after `--isolate-out`"
  else if s.startsWith "-" then
    .error s!"invalid path `{raw}` after `--isolate-out` (starts with `-`)"
  else .ok raw

def parseLinterArgs (args : List String) : Except String (LinterConfig × List String) :=
  let rec go (rest : List String) (cfg : LinterConfig) (specs : List String) :
      Except String (LinterConfig × List String) :=
    match rest with
    | [] =>
      let finalSpecs := specs.reverse
      if (cfg.lintOnly || cfg.isolateOut?.isSome) && !cfg.inShard then
        .error "`--lint-only` and `--isolate-out` require `--in-shard`"
      else if cfg.lintOnly && cfg.isolateOut?.isSome then
        .error "`--lint-only` cannot be combined with `--isolate-out`"
      else if cfg.lintOnly then
        match finalSpecs with
        | [spec] =>
          let s := spec.trimAscii.toString
          if s.startsWith "+" && !(s.drop 1).toString.trimAscii.toString.isEmpty then
            .ok (cfg, finalSpecs)
          else .error "`--lint-only` requires a single exact `+Mod` module spec"
        | _ => .error "`--lint-only` requires a single exact `+Mod` module spec"
      else .ok (cfg, finalSpecs)
    | "-h" :: tl | "--help" :: tl => go tl { cfg with showHelp := true } specs
    | "--no-build" :: tl => go tl { cfg with noBuild := true } specs
    | "--fast-no-workspace" :: tl => go tl { cfg with fastNoWorkspace := true } specs
    | "--in-shard" :: tl => go tl { cfg with inShard := true } specs
    | "--lint-only" :: tl => go tl { cfg with lintOnly := true } specs
    | "--isolate-out" :: val :: tl =>
      validateIsolateOutPath val >>= fun p => go tl { cfg with isolateOut? := some p } specs
    | ["--isolate-out"] => .error "missing value after `--isolate-out`"
    | "--no-bisect-collisions" :: tl => go tl { cfg with noBisectCollisions := true } specs
    | "-j" :: val :: tl | "--jobs" :: val :: tl =>
      parsePositiveNatArg "--jobs" val >>= fun n => go tl { cfg with jobs? := some n } specs
    | ["-j"] | ["--jobs"] => .error "missing value after `--jobs`"
    | "--batch-size" :: val :: tl =>
      parsePositiveNatArg "--batch-size" val >>= fun n =>
        go tl { cfg with batchSize? := some n } specs
    | ["--batch-size"] => .error "missing value after `--batch-size`"
    | arg :: tl =>
      if let some val := arg.dropPrefix? "--jobs=" then
        parsePositiveNatArg "--jobs" val.toString >>= fun n =>
          go tl { cfg with jobs? := some n } specs
      else if let some val := arg.dropPrefix? "-j=" then
        parsePositiveNatArg "-j" val.toString >>= fun n =>
          go tl { cfg with jobs? := some n } specs
      else if let some val := arg.dropPrefix? "--batch-size=" then
        parsePositiveNatArg "--batch-size" val.toString >>= fun n =>
          go tl { cfg with batchSize? := some n } specs
      else if let some val := arg.dropPrefix? "--isolate-out=" then
        validateIsolateOutPath val.toString >>= fun p =>
          go tl { cfg with isolateOut? := some p } specs
      else go tl cfg (arg :: specs)
  go args {} []

private def parsePositiveNatEnv (varName : String) : IO (Except String (Option Nat)) := do
  let some raw ← IO.getEnv varName | return .ok none
  let s := raw.trimAscii.toString
  if s.isEmpty then return .ok none
  return (parsePositiveNatArg varName s).map some

/-- Format a millisecond duration concisely for stderr progress logs. -/
private def fmtElapsedMs (ms : Nat) : String :=
  if ms < 1000 then s!"{ms}ms"
  else let c := (ms % 1000) / 10; s!"{ms / 1000}.{if c < 10 then s!"0{c}" else s!"{c}"}s"

/-- Format a module `Name` for `+Mod` shard arguments, quoting special characters in `«...»`. -/
private def formatFastModuleName : Name → String
  | .anonymous => ""
  | .num p k =>
    let pre := formatFastModuleName p
    if pre == "" then toString k else s!"{pre}.{k}"
  | .str p s =>
    let quote := s.isEmpty || s.any fun c =>
      c == '.' || c == '-' || c == ':' || c == '/' || c.isWhitespace
    let seg := if quote then s!"«{s}»" else s
    let pre := formatFastModuleName p
    if pre == "" then seg else s!"{pre}.{seg}"

/-- Convert a relative `.lean` path into its Lean module `Name` (preserving dots in segments). -/
private def relPathToModuleName (p : FilePath) : Name :=
  ((p.withExtension "").components.filter fun c => c != "" && c != ".").foldl (init := .anonymous)
    fun acc c =>
      let unq :=
        if c.startsWith "«" && c.endsWith "»" && c.length >= 2 then
          ((c.drop 1).dropEnd 1).toString
        else c
      .str acc unq

/-- Parse a module name (preserving dots inside `«...»` guillemets) or relative `.lean` path. -/
private def parseFastModuleName (raw : String) : Name :=
  let s := raw.trimAscii.toString
  if s == "" then .anonymous
  else if s.endsWith ".lean" then relPathToModuleName s
  else
    let flush (c : List Char) (a : Name) :=
      if c.isEmpty then a else .str a (String.ofList c.reverse)
    let rec go : List Char → Bool → List Char → Name → Name
      | [], _, cur, acc => flush cur acc
      | '«' :: r, q, cur, acc => go r true (if q then '«' :: cur else cur) acc
      | '»' :: r, q, cur, acc => go r false (if q then cur else '»' :: cur) acc
      | '.' :: r, true, cur, acc => go r true ('.' :: cur) acc
      | '.' :: r, false, cur, acc => go r false [] (flush cur acc)
      | ch :: r, q, cur, acc => go r q (ch :: cur) acc
    go s.toList false [] .anonymous

private def minOptNat : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none   => some a
  | none, some b   => some b
  | none, none     => none

/-- Combine host `/proc/meminfo` and container cgroup v1/v2 `(totalKiB, availKiB)`, taking the
tighter bound for both and clamping `availKiB <= totalKiB`. Zero entries are treated as unknown. -/
def combineHostAndCgroupMemKiB
    (hostTotal? hostAvail? cgTotal? cgAvail? : Option Nat) : Option Nat × Option Nat :=
  let effTotal := minOptNat (hostTotal?.filter (· > 0)) (cgTotal?.filter (· > 0))
  let effAvail :=
    minOptNat (minOptNat (hostAvail?.filter (· > 0)) (cgAvail?.filter (· > 0))) effTotal
  (effTotal, effAvail)

/-- Read Linux `/proc/meminfo` (or `RUNLINTER_MEMINFO_PATH`) `(MemTotal, MemAvailable)` in KiB. -/
private def readProcMemInfoKiB : IO (Option Nat × Option Nat) := do
  let rawPath := ((← IO.getEnv "RUNLINTER_MEMINFO_PATH").getD "").trimAscii.toString
  let path := if rawPath.isEmpty then "/proc/meminfo" else rawPath
  let raw ← try IO.FS.readFile path catch _ => return (none, none)
  let parseField (line pfx : String) : Option Nat :=
    (line.dropPrefix? pfx).bind fun s =>
      ((s.toString.splitOn " ").filter (· != "")).head?.bind (·.trimAscii.toString.toNat?)
  let mut total? : Option Nat := none; let mut avail? : Option Nat := none
  for line in raw.splitOn "\n" do
    total? := total?.orElse fun _ => parseField line "MemTotal:"
    avail? := avail?.orElse fun _ => parseField line "MemAvailable:"
    if total?.isSome && avail?.isSome then break
  return (total?, avail?)

private def cgroupUnlimitedBytesBound : Nat := (1 : Nat) <<< 60

private def readCgroupNatFile? (path : FilePath) : IO (Option Nat) := do
  let raw ← try IO.FS.readFile path catch _ => return none
  let s := raw.trimAscii.toString
  return if s.isEmpty || s == "max" then none else s.toNat?

private def readCgroupStatField? (statPath : FilePath) (field : String) : IO (Option Nat) := do
  let raw ← try IO.FS.readFile statPath catch _ => return none
  let pfx := s!"{field} "
  for line in raw.splitOn "\n" do
    if let some rest := line.dropPrefix? pfx then
      if let some v := rest.toString.trimAscii.toString.toNat? then return some v
  return none

private def readCgroupDirKiB
    (dir : FilePath) (limitFile curFile statField : String)
    (altStatField? : Option String := none)
    (hostTotalKiB? : Option Nat := none) : IO (Option Nat × Option Nat) := do
  let some limitBytes ← readCgroupNatFile? (dir / limitFile) | return (none, none)
  if limitBytes == 0 || limitBytes >= cgroupUnlimitedBytesBound then return (none, none)
  let limitKiB := max 1 (limitBytes / 1024)
  if hostTotalKiB?.any fun ht => ht > 0 && limitKiB >= ht then return (none, none)
  let availKiB? ← match ← readCgroupNatFile? (dir / curFile) with
    | none => pure none
    | some curBytes =>
      let statPath := dir / "memory.stat"
      let mut reclaim := (← readCgroupStatField? statPath statField).getD 0
      if reclaim == 0 then
        if let some alt := altStatField? then
          reclaim := (← readCgroupStatField? statPath alt).getD 0
      let availBytes := limitBytes - min limitBytes (curBytes - min curBytes reclaim)
      pure (some (max 1 (availBytes / 1024)))
  return (some limitKiB, availKiB?)

private def cgroupAncestorDirs (base : FilePath) (rel : String) : Array FilePath := Id.run do
  let segs := (rel.splitOn "/").filter fun s => !s.isEmpty && s != "." && s != ".."
  let mut chain : Array FilePath := #[base]
  let mut cur := base
  for seg in segs do cur := cur / seg; chain := chain.push cur
  return chain.reverse

private def readProcSelfCgroupPaths : IO (Option String × Option String) := do
  let raw ← try IO.FS.readFile "/proc/self/cgroup" catch _ => return (none, none)
  let mut v2? : Option String := none; let mut v1? : Option String := none
  for line in raw.splitOn "\n" do
    let s := line.trimAscii.toString
    if let some rel := s.dropPrefix? "0::" then v2? := v2?.orElse fun _ => some rel.toString
    else
      let parts := s.splitOn ":"
      if parts.length >= 3 && (parts[1]!.splitOn ",").contains "memory" then
        v1? := v1?.orElse fun _ => some (":".intercalate (parts.drop 2))
  return (v2?, v1?)

private def minCgroupChainKiB
    (dirs : Array FilePath) (limitFile curFile statField : String)
    (altStatField? : Option String := none) (hostTotalKiB? : Option Nat := none) :
    IO (Option Nat × Option Nat) := do
  let mut bestT? : Option Nat := none; let mut bestA? : Option Nat := none
  for dir in dirs do
    let (t?, a?) ← readCgroupDirKiB dir limitFile curFile statField altStatField? hostTotalKiB?
    if t?.isSome then bestT? := minOptNat bestT? t?; bestA? := minOptNat bestA? a?
  return (bestT?, bestA?)

/-- Read container cgroup v2 or v1 memory limits in KiB (`RUNLINTER_CGROUP_DIR` overrides host
cgroup paths for hermetic testing). -/
private def readCgroupMemKiB (hostTotalKiB? : Option Nat) : IO (Option Nat × Option Nat) := do
  let overrideDir := ((← IO.getEnv "RUNLINTER_CGROUP_DIR").getD "").trimAscii.toString
  if !overrideDir.isEmpty then
    let dir : FilePath := overrideDir
    let (v2T, v2A) ← readCgroupDirKiB dir "memory.max" "memory.current" "inactive_file"
    if v2T.isSome then return (v2T, v2A)
    let (v1T, v1A) ← readCgroupDirKiB dir "memory.limit_in_bytes" "memory.usage_in_bytes"
      "total_inactive_file" (some "inactive_file") hostTotalKiB?
    if v1T.isSome then return (v1T, v1A)
    return ← readCgroupDirKiB (dir / "memory") "memory.limit_in_bytes" "memory.usage_in_bytes"
      "total_inactive_file" (some "inactive_file") hostTotalKiB?
  let (v2Rel?, v1Rel?) ← readProcSelfCgroupPaths
  let (v2T, v2A) ← minCgroupChainKiB
    (cgroupAncestorDirs "/sys/fs/cgroup" (v2Rel?.getD ""))
    "memory.max" "memory.current" "inactive_file"
  if v2T.isSome then return (v2T, v2A)
  minCgroupChainKiB (cgroupAncestorDirs "/sys/fs/cgroup/memory" (v1Rel?.getD ""))
    "memory.limit_in_bytes" "memory.usage_in_bytes"
    "total_inactive_file" (some "inactive_file") hostTotalKiB?

/-- Read effective `(totalKiB, availKiB)` as `min(host /proc/meminfo, cgroup v1/v2 limit)`. -/
private def readHostMemInfoKiB : IO (Option Nat × Option Nat) := do
  let (hostTotal?, hostAvail?) ← readProcMemInfoKiB
  let (cgTotal?, cgAvail?) ← readCgroupMemKiB hostTotal?
  return combineHostAndCgroupMemKiB hostTotal? hostAvail? cgTotal? cgAvail?

/-- Deterministic area/bucket key so shards never mix distinct heavy `PaperLib.<Area>` or
`Papers.<slug>` trees. -/
def moduleAreaKey (mod : Name) : Name :=
  match mod.components with
  | `PaperLib :: (.str .anonymous area) :: _ => .str `PaperLib area
  | `Papers :: (.str .anonymous slug) :: _   => .str `Papers slug
  | root :: _                                => root
  | []                                       => .anonymous

/-- Sort `modules` deterministically by `(moduleAreaKey, Name.lt)` and chunk each area bucket into
contiguous shards of at most `maxPerProc` modules. -/
def buildModuleShards (modules : Array Name) (maxPerProc : Nat) : Array (Array Name) := Id.run do
  let cap := max 1 maxPerProc
  let sorted := modules.qsort fun a b =>
    let ka := moduleAreaKey a; let kb := moduleAreaKey b
    if ka == kb then Name.lt a b else Name.lt ka kb
  let mut shards : Array (Array Name) := #[]
  let mut cur : Array Name := #[]
  let mut curKey? : Option Name := none
  for m in sorted do
    let k := moduleAreaKey m
    if !cur.isEmpty && (curKey? != some k || cur.size >= cap) then
      shards := shards.push cur; cur := #[]
    cur := cur.push m; curKey? := some k
  if !cur.isEmpty then shards := shards.push cur
  return shards

/-- Parallel dispatch parameters selected from host RAM, CPU cores, and CLI/env overrides. -/
structure DispatchPlan where
  maxPerProc   : Nat
  workers      : Nat
  childThreads : Nat
  deriving Repr, BEq

/-- Default per-subprocess module cap from `MemAvailable` and `MemTotal`:
`<7 GiB -> 1`, `7–12 GiB -> 2`, `12–24 GiB` (or `total <= 28 GiB`) `-> 4`,
`24–32 GiB -> 16`, `>=32 GiB -> 64`. Zero entries are treated as unknown. -/
def defaultMaxPerProc (totalKiB? availKiB? : Option Nat) : Nat :=
  let gib := 1024 * 1024
  let total? := totalKiB?.filter (· > 0)
  match availKiB?.filter (· > 0) with
  | some avail =>
    if avail < 7 * gib then 1
    else if avail < 12 * gib then 2
    else if avail < 24 * gib || total?.any (· <= 28 * gib) then 4
    else if avail < 32 * gib then 16
    else 64
  | none => match total? with
    | some total =>
      if total < 12 * gib then 1 else if total <= 28 * gib then 3
      else if total < 48 * gib then 16 else 64
    | none => 4

/-- Conservative per-worker RAM estimate (GiB) used to bound concurrent subprocess count. -/
private def estWorkerGiB (maxPerProc : Nat) : Nat :=
  if maxPerProc <= 1 then 6 else if maxPerProc <= 4 then 7
  else if maxPerProc <= 16 then 8 else if maxPerProc <= 64 then 10 else 12

def computeDispatchPlan
    (totalKiB? availKiB? : Option Nat) (effCores : Nat)
    (jobsOverride? batchOverride? : Option Nat) : DispatchPlan :=
  let gib := 1024 * 1024
  let total? := totalKiB?.filter (· > 0); let avail? := availKiB?.filter (· > 0)
  let cores := max 1 effCores
  let maxPerProc := max 1 (batchOverride?.getD (defaultMaxPerProc total? avail?))
  let estGiB := estWorkerGiB maxPerProc
  let workers := match jobsOverride? with
    | some j => max 1 j
    | none =>
      let coreCap := min 32 (max 1 (cores / 2))
      let memCap := match avail? with
        | some avail =>
          if avail < 7 * gib then 1
          else if avail < 12 * gib then min 2 (max 1 ((avail / gib) / estGiB))
          else max 1 ((let g := avail / gib; if g > 2 then g - 2 else 1) / estGiB)
        | none => match total? with
          | some total => max 1 ((total / gib) / (estGiB + 2))
          | none => min 4 coreCap
      max 1 (min coreCap memCap)
  { maxPerProc, workers, childThreads := min 8 (max 1 (cores / workers)) }

private def effectiveHostCores : IO Nat := do
  let hw := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let base := if hw == 0 then 4 else hw
  match (← IO.getEnv "LEAN_NUM_THREADS").bind (·.trimAscii.toString.toNat?) with
  | some t => return if t > 0 then min base t else base
  | none => return base

private def isLeanHostExe (exePath : FilePath) : Bool :=
  exePath.fileName matches some "lean" | some "lean.exe"

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- True when `mod` belongs to the local repository (`PaperLib`, `PaperLib.*`, `Papers`, `Papers.*`)
or is directly in the audited module / prefix set. -/
def isLocalOrAuditedMod (auditedMods prefixMods : Std.HashSet Name) (mod : Name) : Bool :=
  mod == `PaperLib || (`PaperLib).isPrefixOf mod || mod == `Papers || (`Papers).isPrefixOf mod ||
    auditedMods.contains mod || (!prefixMods.isEmpty && prefixMods.toArray.any (·.isPrefixOf mod))

/-- Parse `import <modB> failed, environment already contains '<decl>' from <modA>` from a Lean
import error string, returning `some (modA, modB)` when both module names parse cleanly. -/
def parseEnvCollisionMods? (msg : String) : Option (Name × Name) := Id.run do
  for rawLine in msg.splitOn "\n" do
    let parts := rawLine.trimAscii.toString.splitOn " failed, environment already contains '"
    if parts.length < 2 then continue
    let impParts := parts[0]!.splitOn "import "
    let fromParts := ("'".intercalate (parts.drop 1)).splitOn "' from "
    if impParts.length < 2 || fromParts.length < 2 then continue
    let modAStr0 := fromParts.getLast!.trimAscii.toString
    let modAStr := if modAStr0.endsWith "." then (modAStr0.dropEnd 1).toString else modAStr0
    let modA := parseFastModuleName modAStr
    let modB := parseFastModuleName impParts.getLast!.trimAscii.toString
    if !modA.isAnonymous && !modB.isAnonymous then return some (modA, modB)
  return none

/-- Classification of why a multi-module shard may (or may not) be bisected. -/
inductive BisectReason | none | externalCollision | oomOrCrash deriving BEq, Repr

/-- True iff `exitCode` is a POSIX `128 + sig` OOM/crash signal (`SIGABRT=134`, `SIGKILL=137`,
`SIGSEGV=139`, platform `SIGBUS`). Excludes `SIGHUP=129`, `SIGINT=130`, `SIGQUIT=131`,
`SIGTERM=143`, `SIGXCPU=152`, etc. -/
def isOomOrCrashExitCode (exitCode : UInt32) : Bool :=
  exitCode == 134 || exitCode == 137 || exitCode == 139 ||
    (if System.Platform.isOSX then exitCode == 138 else exitCode == 135)

/-- True iff `exitCode` is a cancellation/termination signal (`SIGHUP=129`, `SIGINT=130`,
`SIGQUIT=131`, `SIGTERM=143`). -/
def isTerminationSignalExitCode (exitCode : UInt32) : Bool :=
  exitCode == 129 || exitCode == 130 || exitCode == 131 || exitCode == 143

/-- True iff `stderr` matches a genuine C++/Lean allocator OOM diagnostic. Never matches broad
`"failed to import"` or missing/corrupt `.olean` errors. -/
def isOomErrorMsg (msg : String) : Bool :=
  let lower := msg.toLower
  containsSubstr lower "std::bad_alloc" || containsSubstr lower "cannot allocate memory" ||
    containsSubstr lower "memory allocation failed" || containsSubstr lower "out of memory"

/-- Classify whether a failed shard subprocess should be bisected (strictly external upstream
collision when `allowCollisionBisect` is true, or genuine OOM/crash signal/diagnostic). Local
collisions, self-collisions, unattributed collisions, missing/corrupt `.olean` errors, termination
signals (`SIGHUP`/`SIGINT`/`SIGQUIT`/`SIGTERM`), and genuine lint failures fail closed. -/
def classifyBisectShard
    (out : IO.Process.Output) (auditedMods : Std.HashSet Name := {})
    (prefixMods : Std.HashSet Name := {}) (allowCollisionBisect : Bool := true) : BisectReason :=
  if out.exitCode == 0 || isTerminationSignalExitCode out.exitCode then .none
  else if containsSubstr out.stderr "environment already contains" then
    if !allowCollisionBisect then .none
    else match parseEnvCollisionMods? out.stderr with
      | some (modA, modB) =>
        if modA != modB &&
            !isLocalOrAuditedMod auditedMods prefixMods modA &&
            !isLocalOrAuditedMod auditedMods prefixMods modB then
          .externalCollision
        else .none
      | none => .none
  else if isOomOrCrashExitCode out.exitCode then .oomOrCrash
  else if isOomErrorMsg out.stderr then .oomOrCrash
  else .none

def isBisectableErrorMsg
    (auditedMods : Std.HashSet Name := {}) (prefixMods : Std.HashSet Name := {})
    (msg : String) (allowCollisionBisect : Bool := true) : Bool :=
  classifyBisectShard { exitCode := 1, stdout := "", stderr := msg }
    auditedMods prefixMods allowCollisionBisect != .none

def shouldBisectShard
    (out : IO.Process.Output) (auditedMods : Std.HashSet Name := {})
    (prefixMods : Std.HashSet Name := {}) (allowCollisionBisect : Bool := true) : Bool :=
  classifyBisectShard out auditedMods prefixMods allowCollisionBisect != .none

/-- Partition `lintCore` findings into:
1. Sorted offending modules in `auditedSet` to re-verify in isolated single-module `Environment`s,
2. Findings whose declaration cannot be mapped to a module in `auditedSet` (kept fail-closed). -/
def partitionLinterResultsByMod
    (env : Environment) (auditedSet : Std.HashSet Name)
    (results : Array (NamedLinter × Std.HashMap Name MessageData)) :
    Array Name × Array (NamedLinter × Std.HashMap Name MessageData) := Id.run do
  let privEnv := env.setExporting false
  let mut offending : Std.HashSet Name := {}
  let mut unattributed : Array (NamedLinter × Std.HashMap Name MessageData) := #[]
  for (linter, msgs) in results do
    let mut unmapped : Std.HashMap Name MessageData := {}
    for (decl, msg) in msgs do
      let mod? := (privEnv.getModuleIdxFor? decl).bind (privEnv.header.moduleNames[·.toNat]?)
      match mod? with
      | some mod =>
        if auditedSet.contains mod then offending := offending.insert mod
        else unmapped := unmapped.insert decl msg
      | none => unmapped := unmapped.insert decl msg
    if !unmapped.isEmpty then unattributed := unattributed.push (linter, unmapped)
  return (offending.toArray.qsort Name.lt, unattributed)

/-- Handoff emitted by a failing multi-module shard listing the exact modules whose `lintCore`
findings must be re-verified in clean single-module `Environment`s. -/
structure IsolatePlan where
  baseFailed    : Bool
  offendingMods : Array Name
  deriving Repr, BEq

def formatIsolatePayload (baseFailed : Bool) (offendingMods : Array Name) : String :=
  let hdr := s!"base_failed={if baseFailed then 1 else 0} count={offendingMods.size}"
  let lines := #[hdr] ++ offendingMods.map formatFastModuleName ++ #["end_isolate_plan"]
  "\n".intercalate lines.toList ++ "\n"

def parseIsolatePayload? (raw : String) (shardMods : Array Name) : Option IsolatePlan := Id.run do
  if !raw.endsWith "\n" then return none
  let rawLines := ((raw.dropEnd 1).toString).splitOn "\n"
  if rawLines.length < 3 then return none
  let hdr :: restWithEnd := rawLines | return none
  if restWithEnd.getLast? != some "end_isolate_plan" then return none
  let modLines := restWithEnd.dropLast
  let hdrParsed? : Option (Bool × Nat) :=
    match hdr.splitOn " " with
    | [bfPart, cntPart] =>
      let bf? :=
        if bfPart == "base_failed=0" then some false
        else if bfPart == "base_failed=1" then some true
        else none
      let cnt? := (cntPart.dropPrefix? "count=").bind fun s =>
        let cs := s.toString
        if isDigitsOnly cs then cs.toNat?.filter (toString · == cs) else none
      match bf?, cnt? with
      | some bf, some cnt => if cnt > 0 then some (bf, cnt) else none
      | _, _ => none
    | _ => none
  let some (baseFailed, expectedCount) := hdrParsed? | return none
  if modLines.length != expectedCount then return none
  let modSet : Std.HashSet Name := shardMods.foldl (init := {}) (·.insert ·)
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := Array.mkEmpty expectedCount
  for s in modLines do
    if s.isEmpty || s != s.trimAscii.toString then return none
    let m := parseFastModuleName s
    if m.isAnonymous || !modSet.contains m || seen.contains m then return none
    seen := seen.insert m
    out := out.push m
  if out.size != expectedCount then return none
  return some { baseFailed, offendingMods := out.qsort Name.lt }

/-- Maximum UTF-8 byte length of the stderr failure summary footer (including trailing newline) so
bounded CI log tail captures keep the summary intact. -/
def maxFailureSummaryBytes : Nat := 1300
private def maxSummaryAreas : Nat := 10
private def maxSummarySamples : Nat := 15

structure FailureSummary where
  failingShards : Nat := 0
  totalShards   : Nat := 0
  totalFindings : Nat := 0
  byCategory    : Std.HashMap String Nat := {}
  byArea        : Std.HashMap String Nat := {}
  failingFiles  : Std.HashSet String := {}
  uniqueLocs    : Std.HashSet String := {}
  sampleLocs    : Array String := #[]

private partial def stripDotSlash (s : String) : String :=
  if let some rest := s.dropPrefix? "./" then stripDotSlash rest.toString else s

private def normalizeReportPath (s : String) : String := Id.run do
  let clean := stripDotSlash s.trimAscii.toString
  if clean.startsWith "PaperLib/" || clean.startsWith "Papers/" then
    return clean
  let segs := (clean.splitOn "/").toArray
  let mut idx? : Option Nat := none
  for i in [:segs.size] do
    if i + 1 < segs.size && (segs[i]! == "PaperLib" || segs[i]! == "Papers") then
      idx? := some i
  match idx? with
  | none => return clean
  | some i => return "/".intercalate (segs.extract i segs.size).toList

private def modNameToRelPath (mod : Name) : String :=
  if mod.isAnonymous then ""
  else stripDotSlash (Lean.modToFilePath "." mod "lean").toString

private def leadingDeclToken (s : String) : String := Id.run do
  let mut inGuil : Bool := false
  let mut acc : List Char := []
  for c in s.trimAscii.toString.toList do
    if c == '«' then inGuil := true
    else if c == '»' then inGuil := false
    else if !inGuil && (c == ' ' || c == '\t' || c == '\n' || c == '\r') then break
    acc := c :: acc
  return String.ofList acc.reverse

private def normalizeDeclName (raw : String) : String :=
  let s0 := raw.trimAscii.toString
  let s1 := (s0.splitOn ".{").head?.getD s0
  let s2 := if let some r := s1.dropPrefix? "@" then r.toString else s1
  let s3 := if let some r := s2.dropPrefix? "_root_." then r.toString else s2
  if let some r := s3.dropPrefix? "@" then r.toString else s3

private def isResolvedLeanFile (path : String) : Bool :=
  path.length > 5 && path.endsWith ".lean" && !path.endsWith "/.lean"

private def isResolvedLeanLoc (loc : String) : Bool :=
  match loc.splitOn ".lean:" with
  | [pfx, lineNo] => !pfx.isEmpty && !pfx.endsWith "/" && isDigitsOnly lineNo
  | _ => false

private def locRank (loc : String) : Nat :=
  if isResolvedLeanLoc loc then 0
  else if isResolvedLeanFile loc then 1
  else 2

private def sampleLocLt (a b : String) : Bool :=
  let ra := locRank a
  let rb := locRank b
  if ra != rb then ra < rb else a < b

private def hasWhitespaceOutsideGuil (s : String) : Bool := Id.run do
  let mut inGuil : Bool := false
  for c in s.toList do
    if c == '«' then inGuil := true
    else if c == '»' then inGuil := false
    else if !inGuil && (c == ' ' || c == '\t' || c == '\n' || c == '\r') then return true
  return inGuil

private def isPlausibleModToken (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: _ =>
    !hasWhitespaceOutsideGuil s && (c.isAlpha || c == '_' || c == '«') &&
      !s.endsWith "." && !s.endsWith ":"

private def privateDeclMod? (decl : String) : Option Name := do
  let rest ← decl.dropPrefix? "_private."
  match rest.toString.splitOn ".0." with
  | modStr :: _ :: _ =>
    if modStr.isEmpty then none
    else
      let pm := parseFastModuleName modStr
      if pm.isAnonymous then none else some pm
  | _ => none

private def resolvePrivateDeclFile? (decl : String) : Option (String × String) := do
  let pm ← privateDeclMod? decl
  let f := modNameToRelPath pm
  if isResolvedLeanFile f then some (f, f) else none

private def formatAreaKey (mod : Name) : String :=
  match mod.components with
  | `PaperLib :: (.str .anonymous area) :: _ => s!"PaperLib.{area}"
  | `Papers :: (.str .anonymous slug) :: _   => s!"Papers.{slug}"
  | (.str .anonymous root) :: _              => root
  | root :: _                                => root.toString
  | []                                       => "other"

private def stripLeanExt (s : String) : String :=
  if s.endsWith ".lean" then (s.dropEnd 5).toString else s

private def areaFromPath (path fallback : String) : String :=
  let clean := normalizeReportPath path
  if let some rest := clean.dropPrefix? "PaperLib/" then
    match rest.toString.splitOn "/" with
    | area :: _ =>
      let seg := stripLeanExt area
      if seg.isEmpty then fallback else s!"PaperLib.{seg}"
    | [] => fallback
  else if let some rest := clean.dropPrefix? "Papers/" then
    match rest.toString.splitOn "/" with
    | slug :: _ =>
      let seg := stripLeanExt slug
      if seg.isEmpty then fallback else s!"Papers.{seg}"
    | [] => fallback
  else fallback

private def areaFromModName (modStr fallback : String) : String :=
  let m := parseFastModuleName modStr
  if m.isAnonymous then fallback else formatAreaKey m

private def parseErrorLocLine? (rawLine : String) : Option (String × String × String × String) :=
  if rawLine.startsWith " " || rawLine.startsWith "\t" then none
  else
    let line := rawLine.trimAscii.toString
    let parts := line.splitOn ": error: "
    if parts.length < 2 then none
    else
      let lhs := parts[0]!
      let rest := ": error: ".intercalate (parts.drop 1)
      let segs := lhs.splitOn ":"
      if segs.length < 3 then none
      else
        let colStr := segs.getLast!
        let withoutCol := segs.dropLast
        let lineStr := withoutCol.getLast!
        let fileRaw := ":".intercalate withoutCol.dropLast
        if fileRaw.isEmpty || fileRaw.startsWith "[" ||
            !isDigitsOnly lineStr || !isDigitsOnly colStr then
          none
        else
          let rawDecl := leadingDeclToken rest
          let decl := normalizeDeclName rawDecl
          some (normalizeReportPath fileRaw, lineStr, decl, rest)

private def classifyFallbackMsg (msg : String) : String :=
  if containsSubstr msg "Left-hand side simplifies" ||
      containsSubstr msg "Left-hand side does not simplify" ||
      containsSubstr msg "can prove this:" || containsSubstr msg "simpNF" then "simpNF"
  else if containsSubstr msg "unused argument" || containsSubstr msg "unusedArguments" then
    "unusedArguments"
  else if containsSubstr msg "missing documentation string" || containsSubstr msg "docBlame" then
    "docBlame"
  else if containsSubstr msg "contains `sorry`" || containsSubstr msg "sorryStatement" then
    "sorryStatement"
  else if containsSubstr msg "forbidden raw `axiom`" ||
      containsSubstr msg "uses forbidden axiom" ||
      containsSubstr msg "depends on megatheorem axiom" ||
      containsSubstr msg "carries `@[megatheorem]`" ||
      containsSubstr msg "forbidden automation attribute" ||
      containsSubstr msg "is tagged `@[constructive_zf]`" ||
      containsSubstr msg "forbidden `unsafe`" ||
      containsSubstr msg "forbidden `@[implemented_by]`" ||
      containsSubstr msg "forbidden `@[extern]`" ||
      containsSubstr msg "forbidden `@[csimp]`" ||
      containsSubstr msg "forbidden `initialize`/`@[init]`" ||
      containsSubstr msg "forbidExtraAxioms" then "forbidExtraAxioms"
  else if containsSubstr msg "unconstrained propositions or predicates" ||
      containsSubstr msg "structurePropField" then "structurePropField"
  else if containsSubstr msg "unused in reduced kernel proof term" ||
      containsSubstr msg "unusedExplicitPropHyp" then "unusedExplicitPropHyp"
  else if containsSubstr msg "contains an underscore" ||
      containsSubstr msg "defsWithUnderscore" then "defsWithUnderscore"
  else "other"

private def parseAxiomErrorInfo (body : String) : Option String × Option String :=
  let mod? :=
    match body.splitOn " in `" with
    | _ :: after :: _ =>
      match after.splitOn "`" with
      | m :: _ => if m.isEmpty then none else some m
      | [] => none
    | _ => none
  let rawDecl? :=
    match body.splitOn "`" with
    | _ :: first :: rest =>
      if first.startsWith "@[" then
        match rest with
        | _ :: second :: _ => if second.isEmpty then none else some second
        | _ => none
      else if first.isEmpty then none else some first
    | _ => none
  let decl? := rawDecl?.bind fun d =>
    let norm := normalizeDeclName d
    if norm.isEmpty then none else some norm
  (decl?, mod?)

private def addFinding (sum : FailureSummary) (cat area file loc : String) : FailureSummary :=
  let byCategory := sum.byCategory.alter cat fun | some n => some (n + 1) | none => some 1
  let byArea := sum.byArea.alter area fun | some n => some (n + 1) | none => some 1
  let failingFiles :=
    if isResolvedLeanFile file then sum.failingFiles.insert file else sum.failingFiles
  let (uniqueLocs, sampleLocs) :=
    if loc.isEmpty || sum.uniqueLocs.contains loc then (sum.uniqueLocs, sum.sampleLocs)
    else
      let ul := sum.uniqueLocs.insert loc
      let sl :=
        if sum.sampleLocs.size < maxSummarySamples then
          (sum.sampleLocs.push loc).qsort sampleLocLt
        else if sampleLocLt loc sum.sampleLocs.back! then
          (sum.sampleLocs.set! (sum.sampleLocs.size - 1) loc).qsort sampleLocLt
        else sum.sampleLocs
      (ul, sl)
  { sum with
    totalFindings := sum.totalFindings + 1
    byCategory, byArea, failingFiles, uniqueLocs, sampleLocs }

structure LeafFailure where
  mods     : Array Name
  exitCode : UInt32 := 1
  stdout   : String := ""
  stderr   : String := ""
  deriving Repr

private def classifyLeafCrash?
    (exitCode : UInt32) (stderr : String) (includeNonSignal : Bool := true) : Option String :=
  if exitCode == 137 || isOomErrorMsg stderr then some "oom"
  else if exitCode >= 128 then some "signal"
  else if containsSubstr stderr "terminated with exit code " then
    let codeStr :=
      ((stderr.splitOn "terminated with exit code ").drop 1).head?.bind fun rest =>
        (rest.trimAscii.toString.splitOn "\n").head?.bind fun ln =>
          (ln.splitOn " ").head?
    match codeStr.bind (·.toNat?) with
    | some c => if c == 137 then some "oom" else some "signal"
    | none => some "signal"
  else if !includeNonSignal then none
  else if containsSubstr stderr "environment already contains" then some "collision"
  else if containsSubstr stderr "Could not find olean" ||
      containsSubstr stderr "does not exist" ||
      containsSubstr stderr "failed to import" then some "import"
  else none

private def collectDeclLocMapFromLeaf
    (declLocMap : Std.HashMap String (String × String)) (leaf : LeafFailure) :
    Std.HashMap String (String × String) := Id.run do
  let shardModSet : Std.HashSet Name := leaf.mods.foldl (init := {}) (·.insert ·)
  let mut declLocMap := declLocMap
  let mut pass1InLinter : Bool := false
  let mut pass1Mod? : Option Name := none
  for rawLine in leaf.stdout.splitOn "\n" do
    if rawLine.startsWith " " || rawLine.startsWith "\t" then continue
    let trimmed := rawLine.trimAscii.toString
    if trimmed.isEmpty then continue
    if let some after := trimmed.dropPrefix? "/- The `" then
      let parts := after.toString.splitOn "` linter reports:"
      if parts.length >= 2 && !parts[0]!.isEmpty then
        pass1InLinter := true; pass1Mod? := none; continue
    if (trimmed.startsWith "[" && containsSubstr trimmed "] Axiom audit:") ||
        trimmed.startsWith "-- Linting passed for " || trimmed.startsWith "-- Found " ||
        trimmed.startsWith "-- (slow linters skipped)" then
      pass1InLinter := false; pass1Mod? := none; continue
    if let some modRest := trimmed.dropPrefix? "-- " then
      let mStr := modRest.toString.trimAscii.toString
      if isPlausibleModToken mStr then
        let m := parseFastModuleName mStr
        if !m.isAnonymous && (shardModSet.contains m || pass1InLinter) then
          pass1Mod? := some m; continue
    if let some (file, lineNo, decl, _) := parseErrorLocLine? rawLine then
      if !decl.isEmpty then
        let existing? := declLocMap[decl]?
        if existing?.isNone || existing?.any (fun (_, l) => !isResolvedLeanLoc l) then
          declLocMap := declLocMap.insert decl (file, s!"{file}:{lineNo}")
      continue
    if let some rest := trimmed.dropPrefix? "#check " then
      if let some m := pass1Mod? then
        let rawDecl := leadingDeclToken rest.toString
        let decl := normalizeDeclName rawDecl
        if !decl.isEmpty && !declLocMap.contains decl then
          let f := modNameToRelPath m
          if isResolvedLeanFile f then
            declLocMap := declLocMap.insert decl (f, f)
  return declLocMap

private def recordLeafFailure
    (sum : FailureSummary) (declLocMap : Std.HashMap String (String × String))
    (leaf : LeafFailure) : FailureSummary :=
  Id.run do
    let mut sum := sum
    let shardMods := leaf.mods
    let defaultArea := match shardMods[0]? with
      | some m => formatAreaKey m
      | none => "other"
    let singleModFile? :=
      if shardMods.size == 1 && !shardMods[0]!.isAnonymous then
        some (modNameToRelPath shardMods[0]!)
      else none
    let lookupDeclLoc (decl : String) : Option (String × String) :=
      match declLocMap[decl]? with
      | some (df, dl) => if singleModFile?.all (df == ·) then some (df, dl) else none
      | none => none
    let shardModSet : Std.HashSet Name := shardMods.foldl (init := {}) (·.insert ·)
    let lines := leaf.stdout.splitOn "\n"
    let mut curLinter? : Option String := none
    let mut curMod? : Option String := none
    let mut leafFindings : Nat := 0
    for rawLine in lines do
      if rawLine.startsWith " " || rawLine.startsWith "\t" then continue
      let trimmed := rawLine.trimAscii.toString
      if trimmed.isEmpty then continue
      if let some after := trimmed.dropPrefix? "/- The `" then
        let parts := after.toString.splitOn "` linter reports:"
        if parts.length >= 2 && !parts[0]!.isEmpty then
          curLinter? := some parts[0]!
          curMod? := none
          continue
      if trimmed.startsWith "[" && containsSubstr trimmed "] Axiom audit:" then
        curLinter? := none; curMod? := none; continue
      if trimmed.startsWith "-- Linting passed for " || trimmed.startsWith "-- Found " ||
          trimmed.startsWith "-- (slow linters skipped)" then
        curLinter? := none; curMod? := none; continue
      if let some modRest := trimmed.dropPrefix? "-- " then
        let m := modRest.toString.trimAscii.toString
        if isPlausibleModToken m then
          let pm := parseFastModuleName m
          if !pm.isAnonymous && (curLinter?.isSome || shardModSet.contains pm) then
            curMod? := some m; continue
      if let some rest := trimmed.dropPrefix? "DOCSCAN " then
        let rawDecl := leadingDeclToken rest.toString
        let decl := normalizeDeclName rawDecl
        let (file, loc) := match lookupDeclLoc decl <|> resolvePrivateDeclFile? decl with
          | some fl => fl
          | none => match singleModFile? with | some f => (f, f) | none => ("", decl)
        let area := areaFromPath file defaultArea
        sum := addFinding sum "docscan" area file loc
        leafFindings := leafFindings + 1
        continue
      if trimmed.startsWith "[" && containsSubstr trimmed "] error: " then
        if containsSubstr trimmed "] error: DOCSCAN found " then continue
        let body := "] error: ".intercalate ((trimmed.splitOn "] error: ").drop 1)
        let (decl?, mod?) := parseAxiomErrorInfo body
        let resolvedMod? :=
          (mod?.bind fun m =>
            let pm := parseFastModuleName m
            if pm.isAnonymous then none else some pm) <|> decl?.bind privateDeclMod?
        let (file, loc) :=
          match resolvedMod? with
          | some pm =>
            let f := modNameToRelPath pm
            if isResolvedLeanFile f then
              match decl?.bind (declLocMap[·]?) with
              | some (df, dl) => if df == f then (df, dl) else (f, f)
              | none => (f, f)
            else match decl?.bind lookupDeclLoc with
              | some fl => fl
              | none => ("", decl?.getD "")
          | none =>
            match decl?.bind lookupDeclLoc with
            | some fl => fl
            | none => match singleModFile? with
              | some f => (f, f)
              | none => ("", decl?.getD "")
        let area := match resolvedMod? with
          | some pm => formatAreaKey pm
          | none => areaFromPath file defaultArea
        sum := addFinding sum "axioms" area file loc
        leafFindings := leafFindings + 1
        continue
      if let some (file, lineNo, _, rest) := parseErrorLocLine? rawLine then
        let cat := curLinter?.getD (classifyFallbackMsg rest)
        let area := areaFromPath file defaultArea
        sum := addFinding sum cat area file s!"{file}:{lineNo}"
        leafFindings := leafFindings + 1
        continue
      if let some rest := trimmed.dropPrefix? "#check " then
        let cat := curLinter?.getD (classifyFallbackMsg rest.toString)
        let rawDecl := leadingDeclToken rest.toString
        let decl := normalizeDeclName rawDecl
        let (file, loc) := match curMod? with
          | some m =>
            let f := modNameToRelPath (parseFastModuleName m)
            if isResolvedLeanFile f then
              match declLocMap[decl]? with
              | some (df, dl) => if df == f then (df, dl) else (f, f)
              | none => (f, f)
            else ("", decl)
          | none => match lookupDeclLoc decl <|> resolvePrivateDeclFile? decl with
            | some fl => fl
            | none => match singleModFile? with | some f => (f, f) | none => ("", decl)
        let area := match curMod? with
          | some m => areaFromModName m defaultArea
          | none => areaFromPath file defaultArea
        sum := addFinding sum cat area file loc
        leafFindings := leafFindings + 1
        continue
      if let some rest := trimmed.dropPrefix? "LINT_ERR " then
        let restTrim := rest.toString.trimAscii.toString
        let rawCat := leadingDeclToken restTrim
        let afterCat := (restTrim.drop rawCat.length).toString.trimAscii.toString
        let cat := if rawCat.isEmpty then "other" else rawCat
        let rawDecl := leadingDeclToken afterCat
        let decl0 := if rawDecl.endsWith ":" then (rawDecl.dropEnd 1).toString else rawDecl
        let decl := normalizeDeclName decl0
        let (file, loc) := match lookupDeclLoc decl <|> resolvePrivateDeclFile? decl with
          | some fl => fl
          | none => match singleModFile? with | some f => (f, f) | none => ("", decl)
        let area := areaFromPath file defaultArea
        sum := addFinding sum cat area file loc
        leafFindings := leafFindings + 1
        continue
    let crashCat? := classifyLeafCrash? leaf.exitCode leaf.stderr (leafFindings == 0)
    if leafFindings == 0 || crashCat?.isSome then
      let cat := crashCat?.getD "other"
      let (file, loc) := match singleModFile? with
        | some f => (f, f)
        | none => ("", "")
      sum := addFinding sum cat defaultArea file loc
    return sum

/-- Parse one failing shard's captured stdout/stderr (or per-leaf failures after bisection) into
`FailureSummary` (stdout/stderr unchanged). -/
def recordShardFailure
    (sum : FailureSummary) (shardMods : Array Name) (stdout stderr : String)
    (leafFailures : Array LeafFailure := #[]) : FailureSummary :=
  let sum := { sum with failingShards := sum.failingShards + 1 }
  let leaves : Array LeafFailure :=
    if !leafFailures.isEmpty then leafFailures
    else #[{ mods := shardMods, exitCode := 1, stdout, stderr }]
  let declLocMap := leaves.foldl collectDeclLocMapFromLeaf {}
  leaves.foldl (fun s leaf => recordLeafFailure s declLocMap leaf) sum

private def truncateUtf8 (s : String) (maxBytes : Nat) : String := Id.run do
  if s.utf8ByteSize <= maxBytes then return s
  if maxBytes <= 3 then
    let mut acc : List Char := []; let mut used : Nat := 0
    for c in s.toList do
      if used + c.utf8Size > maxBytes then break
      acc := c :: acc; used := used + c.utf8Size
    return String.ofList acc.reverse
  let limit := maxBytes - 3
  let mut acc : List Char := []; let mut used : Nat := 0
  for c in s.toList do
    if used + c.utf8Size > limit then break
    acc := c :: acc; used := used + c.utf8Size
  return String.ofList acc.reverse ++ "..."

private def joinFittedLine
    (pfx : String) (items : Array String) (totalCount : Nat) (maxBytes : Nat) : String := Id.run do
  if items.isEmpty then return truncateUtf8 s!"{pfx}(none)" maxBytes
  let mut shown : Array String := #[]
  for item in items do
    let nextShown := shown.push item
    let rem := totalCount - nextShown.size
    let suffix := if rem > 0 then s!", (+{rem} more)" else ""
    let cand := pfx ++ ", ".intercalate nextShown.toList ++ suffix
    if cand.utf8ByteSize <= maxBytes then shown := nextShown else break
  if shown.isEmpty then
    let rem := totalCount - 1
    let suffix := if rem > 0 then s!", (+{rem} more)" else ""
    let avail := maxBytes - min maxBytes (pfx.utf8ByteSize + suffix.utf8ByteSize)
    let firstTrunc := truncateUtf8 items[0]! avail
    if firstTrunc.isEmpty then
      return truncateUtf8 s!"{pfx}(+{max totalCount items.size} more)" maxBytes
    return truncateUtf8 (pfx ++ firstTrunc ++ suffix) maxBytes
  let rem := totalCount - shown.size
  let suffix := if rem > 0 then s!", (+{rem} more)" else ""
  return pfx ++ ", ".intercalate shown.toList ++ suffix

/-- Format a compact, deterministically sorted failure summary strictly bounded to
`<= maxFailureSummaryBytes` UTF-8 bytes (including trailing newline when printed via `eprintln`). -/
def formatFailureSummary (sum : FailureSummary) : String :=
  let budget := maxFailureSummaryBytes - 1
  let header := s!"[runLinter] summary: {sum.failingShards}/{sum.totalShards} failing shard(s), \
    {sum.totalFindings} finding(s) across {sum.failingFiles.size} file(s)"
  let sortedCats := sum.byCategory.toArray.qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let catItems := sortedCats.map fun (k, v) => s!"{k}={v}"
  let sortedAreas := sum.byArea.toArray.qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let topAreas := sortedAreas.extract 0 maxSummaryAreas
  let areaItems := topAreas.map fun (k, v) => s!"{k}={v}"
  let catLine := joinFittedLine "[runLinter] categories: " catItems sortedCats.size 320
  let areaLine := joinFittedLine "[runLinter] top areas: " areaItems sortedAreas.size 340
  let prefixBlock := s!"{header}\n{catLine}\n{areaLine}\n"
  let sampleBudget :=
    if budget > prefixBlock.utf8ByteSize then budget - prefixBlock.utf8ByteSize else 0
  let out :=
    if sampleBudget >= 28 then
      let sampleLine := joinFittedLine "[runLinter] samples: "
        sum.sampleLocs sum.uniqueLocs.size sampleBudget
      prefixBlock ++ sampleLine
    else
      s!"{header}\n{catLine}\n{areaLine}"
  truncateUtf8 out budget

structure ShardResult where
  failed       : Bool
  aborted      : Bool := false
  stdout       : String
  stderr       : String
  numMods      : Nat
  bisections   : Nat := 0
  leafFailures : Array LeafFailure := #[]

private structure DispatchState where
  completedShards         : Nat := 0
  reportedCompletedShards : Option Nat := none
  completedMods           : Nat := 0
  totalBisections         : Nat := 0
  anyFailed               : Bool := false
  nextToFlush             : Nat := 0
  pending                 : Std.HashMap Nat ShardResult := {}
  lastProgressMs          : Nat := 0
  summary                 : FailureSummary := {}

/-- Shared concurrency throttle & OOM serialization gate across parallel shard workers. -/
private structure GateState where
  activeChildren : Nat := 0
  oomWaiting     : Nat := 0
  oomExclusive   : Bool := false
  maxConcurrent  : Nat
  aborted        : Bool := false

structure WorkerGate where
  private mutex   : Std.Mutex GateState
  private condvar : Std.Condvar

def WorkerGate.new (maxConcurrent : Nat) : BaseIO WorkerGate := do
  return { mutex := ← Std.Mutex.new { maxConcurrent := max 1 maxConcurrent }
           condvar := ← Std.Condvar.new }

def WorkerGate.maxConcurrent (g : WorkerGate) : BaseIO Nat :=
  g.mutex.atomically fun ref => return (← ref.get).maxConcurrent

def WorkerGate.recordOomBackoff (g : WorkerGate) : BaseIO Nat :=
  g.mutex.atomically fun ref => do
    let next := max 1 ((← ref.get).maxConcurrent / 2)
    ref.modify fun st => { st with maxConcurrent := next }
    return next

def WorkerGate.markAborted (g : WorkerGate) : BaseIO Unit :=
  g.mutex.atomically fun ref => do
    ref.modify fun st => { st with aborted := true }
    g.condvar.notifyAll

def WorkerGate.isAborted (g : WorkerGate) : BaseIO Bool :=
  g.mutex.atomically fun ref => return (← ref.get).aborted

def WorkerGate.runWithSlot (g : WorkerGate) (exclusive : Bool) (action : IO α) : IO α := do
  if !exclusive then
    g.mutex.atomicallyOnce g.condvar
      (do let st ← get
          return st.oomWaiting == 0 && !st.oomExclusive && st.activeChildren < st.maxConcurrent)
      (modify fun st => { st with activeChildren := st.activeChildren + 1 })
    try action finally
      g.mutex.atomically fun ref => do
        ref.modify fun st => { st with activeChildren := st.activeChildren - 1 }
        g.condvar.notifyAll
  else
    g.mutex.atomically fun ref => ref.modify fun st => { st with oomWaiting := st.oomWaiting + 1 }
    g.mutex.atomicallyOnce g.condvar
      (do let st ← get; return st.activeChildren == 0 && !st.oomExclusive)
      (modify fun st => {
        st with oomWaiting := st.oomWaiting - 1, oomExclusive := true, activeChildren := 1 })
    try action finally
      g.mutex.atomically fun ref => do
        ref.modify fun st => { st with oomExclusive := false, activeChildren := 0 }
        g.condvar.notifyAll

private def formatShardGroupName (mods : Array Name) : String :=
  if mods.size == 1 then mods[0]!.toString
  else if mods.size <= 4 then ", ".intercalate (mods.toList.map (·.toString))
  else s!"{mods[0]!} (+{mods.size - 1} more)"

private def withIsolateTempPath (f : Option FilePath → IO α) : IO α := do
  let tmp? ← try
      let (_, p) ← IO.FS.createTempFile
      pure (some p)
    catch _ =>
      pure none
  try f tmp?
  finally
    if let some p := tmp? then
      try IO.FS.removeFile p catch _ => pure ()

/-- Re-run all `@[env_linter]` checks on a single offending module in a fresh isolated
`Environment` under `gate`, retrying once serialized on OOM/crash signals. -/
private def runIsolatedLintMod
    (selfExe : String) (childThreads : Nat) (shardLabel : String)
    (mod : Name) (gate : WorkerGate)
    (emitStderr : String → IO Unit) (oomExclusive : Bool) : IO (Bool × IO.Process.Output) := do
  if ← gate.isAborted then
    return (true, { exitCode := 1, stdout := "", stderr := "" })
  let args := #["--no-build", "--fast-no-workspace", "--in-shard", "--lint-only",
    s!"+{formatFastModuleName mod}"]
  let runOnce (excl : Bool) : IO IO.Process.Output :=
    gate.runWithSlot excl <| IO.Process.output {
      cmd := selfExe, args, env := #[("LEAN_NUM_THREADS", some (toString childThreads))]
    }
  let mut out ← runOnce oomExclusive
  if out.exitCode == 0 then return (false, out)
  if isTerminationSignalExitCode out.exitCode then
    gate.markAborted
    return (true, out)
  if !oomExclusive && (isOomOrCrashExitCode out.exitCode || isOomErrorMsg out.stderr) then
    let newCap ← gate.recordOomBackoff
    emitStderr s!"[runLinter] {shardLabel} isolated {mod} failed with rc={out.exitCode} \
      (OOM/signal); retrying serialized (maxJobs={newCap})"
    if ← gate.isAborted then
      return (true, { exitCode := 1, stdout := "", stderr := "" })
    out ← runOnce true
    if out.exitCode == 0 then return (false, out)
    if isTerminationSignalExitCode out.exitCode then
      gate.markAborted
      return (true, out)
  return (false, out)

/-- Run one exact-`+Mod` shard subprocess under `gate`, isolating offending modules from failing
multi-module shards into clean single-module `Environment`s, bisecting recursively in half on
strictly external upstream collisions (when `allowCollisionBisect` is true) or OOM/crash signals
(serialized exclusively under OOM backoff), while failing closed on local collisions, termination
signals, unattributed findings, and all genuine lint/axiom/docscan/import errors. -/
partial def runShardWithBisect
    (selfExe : String) (childThreads : Nat) (shardLabel : String)
    (auditedMods : Std.HashSet Name) (mods : Array Name)
    (allowCollisionBisect : Bool) (gate : WorkerGate)
    (emitStderr : String → IO Unit) (oomExclusive : Bool := false) : IO ShardResult := do
  if ← gate.isAborted then
    return { failed := true, aborted := true, stdout := "", stderr := "", numMods := 0 }
  let (out, isolatePlan?) ←
    if mods.size > 1 then
      withIsolateTempPath fun isoPath? => do
        let mut args := #["--no-build", "--fast-no-workspace", "--in-shard"]
        if let some p := isoPath? then
          args := args ++ #["--isolate-out", p.toString]
        args := args ++ mods.map (s!"+{formatFastModuleName ·}")
        let out ← gate.runWithSlot oomExclusive <| IO.Process.output {
          cmd := selfExe, args, env := #[("LEAN_NUM_THREADS", some (toString childThreads))]
        }
        let plan? ←
          if out.exitCode == 1 then
            match isoPath? with
            | some p =>
              let raw ← try IO.FS.readFile p catch _ => pure ""
              pure (parseIsolatePayload? raw mods)
            | none => pure none
          else pure none
        pure (out, plan?)
    else
      let args := #["--no-build", "--fast-no-workspace", "--in-shard"] ++
        mods.map (s!"+{formatFastModuleName ·}")
      let out ← gate.runWithSlot oomExclusive <| IO.Process.output {
        cmd := selfExe, args, env := #[("LEAN_NUM_THREADS", some (toString childThreads))]
      }
      pure (out, none)
  if out.exitCode == 0 then
    return { failed := false, stdout := out.stdout, stderr := out.stderr, numMods := mods.size }
  if isTerminationSignalExitCode out.exitCode then gate.markAborted
  if let some plan := isolatePlan? then
    let mut leaves : Array LeafFailure :=
      if plan.baseFailed then
        #[{ mods, exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr }]
      else #[]
    if ← gate.isAborted then
      return {
        failed := true, aborted := true, stdout := out.stdout, stderr := out.stderr
        numMods := 0, leafFailures := leaves
      }
    emitStderr s!"[runLinter] {shardLabel} ({mods.size} modules) reported linter finding(s) \
      in {plan.offendingMods.size} module(s); isolating per module"
    let mut allStdout := out.stdout
    let mut allStderr := out.stderr
    let mut anyIsoFailed := false
    let mut anyAborted := false
    for m in plan.offendingMods do
      if ← gate.isAborted then
        anyAborted := true
        break
      let (aborted, isoOut) ←
        runIsolatedLintMod selfExe childThreads shardLabel m gate emitStderr oomExclusive
      if aborted then
        anyAborted := true
        if isoOut.exitCode >= 128 then
          let isoStderr :=
            if isoOut.stderr.trimAscii.toString.isEmpty then
              s!"[runLinter] {shardLabel} ({m}) terminated with exit code {isoOut.exitCode}\n"
            else isoOut.stderr
          allStdout := allStdout ++ isoOut.stdout
          allStderr := allStderr ++ isoStderr
          leaves := leaves.push
            { mods := #[m], exitCode := isoOut.exitCode,
              stdout := isoOut.stdout, stderr := isoStderr }
        break
      if isoOut.exitCode != 0 then
        anyIsoFailed := true
        let isoStderr :=
          if isoOut.exitCode >= 128 && isoOut.stderr.trimAscii.toString.isEmpty then
            s!"[runLinter] {shardLabel} ({m}) terminated with exit code {isoOut.exitCode}\n"
          else isoOut.stderr
        allStdout := allStdout ++ isoOut.stdout
        allStderr := allStderr ++ isoStderr
        leaves := leaves.push
          { mods := #[m], exitCode := isoOut.exitCode,
            stdout := isoOut.stdout, stderr := isoStderr }
      else
        if !isoOut.stdout.isEmpty then allStdout := allStdout ++ isoOut.stdout
        if !isoOut.stderr.isEmpty then allStderr := allStderr ++ isoOut.stderr
    let failed := plan.baseFailed || anyIsoFailed || anyAborted
    if !failed then
      allStdout := allStdout ++ s!"-- Linting passed for {formatShardGroupName mods}.\n"
    return {
      failed, aborted := anyAborted, stdout := allStdout, stderr := allStderr
      numMods := if anyAborted then 0 else mods.size
      leafFailures := leaves
    }
  let reason :=
    if ← gate.isAborted then .none
    else classifyBisectShard out auditedMods {} allowCollisionBisect
  if mods.size > 1 && reason != .none then
    let mid := mods.size / 2
    let left := mods.extract 0 mid; let right := mods.extract mid mods.size
    let nextOomExcl ← match reason with
      | .oomOrCrash =>
        let newCap ← gate.recordOomBackoff
        emitStderr s!"[runLinter] {shardLabel} ({mods.size} modules) failed with \
          rc={out.exitCode} (OOM/signal); bisecting into {left.size}+{right.size} \
          (serialized OOM backoff, maxJobs={newCap})"
        pure true
      | .externalCollision =>
        emitStderr s!"[runLinter] {shardLabel} ({mods.size} modules) failed with \
          rc={out.exitCode} (external collision); bisecting into {left.size}+{right.size}"
        pure oomExclusive
      | .none => pure oomExclusive
    let lRes ← runShardWithBisect selfExe childThreads s!"{shardLabel}L"
      auditedMods left allowCollisionBisect gate emitStderr nextOomExcl
    let rRes ←
      if ← gate.isAborted then
        pure { failed := true, aborted := true, stdout := "", stderr := "", numMods := 0 }
      else
        runShardWithBisect selfExe childThreads s!"{shardLabel}R"
          auditedMods right allowCollisionBisect gate emitStderr nextOomExcl
    return {
      failed := lRes.failed || rRes.failed || lRes.aborted || rRes.aborted
      aborted := lRes.aborted || rRes.aborted
      stdout := lRes.stdout ++ rRes.stdout
      stderr := lRes.stderr ++ rRes.stderr, numMods := lRes.numMods + rRes.numMods
      bisections := 1 + lRes.bisections + rRes.bisections
      leafFailures := lRes.leafFailures ++ rRes.leafFailures
    }
  let stderr :=
    if out.exitCode >= 128 && out.stderr.trimAscii.toString.isEmpty then
      let modHint := if mods.size == 1 then s!" ({mods[0]!})" else ""
      s!"[runLinter] {shardLabel}{modHint} terminated with exit code {out.exitCode}\n"
    else out.stderr
  let leaf : LeafFailure := { mods, exitCode := out.exitCode, stdout := out.stdout, stderr }
  return {
    failed := true, stdout := out.stdout, stderr, numMods := mods.size, leafFailures := #[leaf]
  }

/-- Execute `shards` across a bounded parallel worker pool, flushing captured stdout/stderr in
strictly deterministic shard order and emitting periodic progress updates on stderr. -/
private def dispatchShards
    (selfExe groupName : String) (auditedMods : Std.HashSet Name)
    (shards : Array (Array Name)) (totalMods : Nat) (plan : DispatchPlan)
    (allowCollisionBisect : Bool) : IO Bool := do
  let numShards := shards.size
  let numWorkers := max 1 (min plan.workers numShards)
  let startMs ← IO.monoMsNow
  let progressStep := max 1 (numShards / 20)
  let gate ← WorkerGate.new numWorkers
  let logMutex ← Std.Mutex.new
    ({ lastProgressMs := startMs, summary := { totalShards := numShards } } : DispatchState)
  let emitStderr (msg : String) : IO Unit :=
    logMutex.atomically fun _ => do
      IO.eprintln msg
      (← IO.getStderr).flush
  emitStderr s!"[runLinter] dispatching {totalMods} module(s) across {numShards} shard(s) \
    (maxPerProc={plan.maxPerProc}, jobs={numWorkers}, threads/job={plan.childThreads})"
  let nextIdxMutex ← Std.Mutex.new (0 : Nat)
  let runWorker : IO Unit := do
    repeat
      if ← gate.isAborted then break
      let idx ← nextIdxMutex.atomically fun ref => ref.modifyGet fun i => (i, i + 1)
      if idx >= numShards then break
      let mods := shards[idx]!
      let label := s!"shard {idx + 1}/{numShards}"
      let res ← runShardWithBisect selfExe plan.childThreads label
        auditedMods mods allowCollisionBisect gate emitStderr
      let nowMs ← IO.monoMsNow
      logMutex.atomically fun ref => do
        let st0 ← ref.get
        let doneShards := if res.aborted then st0.completedShards else st0.completedShards + 1
        let doneMods := st0.completedMods + res.numMods
        let totBisect := st0.totalBisections + res.bisections
        let anyFailed := st0.anyFailed || res.failed || res.aborted
        let mut pending := st0.pending.insert idx res
        let mut nextFlush := st0.nextToFlush
        let mut summary := st0.summary
        while let some r := pending[nextFlush]? do
          let flushIdx := nextFlush
          pending := pending.erase flushIdx
          nextFlush := nextFlush + 1
          if !r.stdout.isEmpty then IO.print r.stdout
          if !r.stderr.isEmpty then IO.eprint r.stderr
          if r.failed && (!r.aborted || !r.leafFailures.isEmpty) then
            summary := recordShardFailure summary shards[flushIdx]! r.stdout r.stderr r.leafFailures
        let shouldReport :=
          !res.aborted &&
          (doneShards == numShards ||
          (numShards >= 4 &&
            (doneShards % progressStep == 0 || nowMs - st0.lastProgressMs >= 15000)))
        let lastProgressMs := if shouldReport then nowMs else st0.lastProgressMs
        let reportedCompletedShards :=
          if shouldReport then some doneShards else st0.reportedCompletedShards
        if shouldReport then
          let bisectSuffix :=
            if totBisect > 0 then s!", {totBisect} bisection(s)" else ""
          IO.eprintln s!"[runLinter] completed {doneShards}/{numShards} shard(s) \
            ({doneMods}/{totalMods} module(s)) in {fmtElapsedMs (nowMs - startMs)}{bisectSuffix}"
        (← IO.getStdout).flush; (← IO.getStderr).flush
        ref.set {
          completedShards := doneShards, reportedCompletedShards
          completedMods := doneMods, totalBisections := totBisect
          anyFailed, nextToFlush := nextFlush, pending, lastProgressMs, summary
        }
  if numWorkers == 1 then runWorker
  else
    let tasks ← (Array.range numWorkers).mapM fun _ => IO.asTask (prio := .dedicated) runWorker
    for outcome in tasks.map (·.get) do
      match outcome with | .ok () => pure () | .error err => throw err
  let finalSt ← logMutex.atomically fun ref => do
    let st ← ref.get
    let mut summary := st.summary
    if !st.pending.isEmpty then
      for (sIdx, r) in st.pending.toArray.qsort (fun a b => a.1 < b.1) do
        if !r.stdout.isEmpty then IO.print r.stdout
        if !r.stderr.isEmpty then IO.eprint r.stderr
        if r.failed && (!r.aborted || !r.leafFailures.isEmpty) then
          summary := recordShardFailure summary shards[sIdx]! r.stdout r.stderr r.leafFailures
    return { st with summary }
  let hasFailure := finalSt.anyFailed || (← gate.isAborted)
  if finalSt.completedShards < numShards &&
      finalSt.reportedCompletedShards != some finalSt.completedShards then
    let nowMs ← IO.monoMsNow
    let bisectSuffix :=
      if finalSt.totalBisections > 0 then s!", {finalSt.totalBisections} bisection(s)" else ""
    IO.eprintln s!"[runLinter] completed {finalSt.completedShards}/{numShards} shard(s) \
      ({finalSt.completedMods}/{totalMods} module(s)) in \
      {fmtElapsedMs (nowMs - startMs)}{bisectSuffix}"
  if hasFailure then
    IO.eprintln (formatFailureSummary finalSt.summary)
  else
    IO.println s!"-- Linting passed for {groupName}."
  (← IO.getStdout).flush; (← IO.getStderr).flush
  return hasFailure

/-- Initialize Lean's `.olean` search path from `LEAN_PATH`, falling back to `.lake/` build dirs. -/
def initLinterSearchPath : IO Unit := do
  let mut extra : System.SearchPath := []
  if ((← IO.getEnv "LEAN_PATH").getD "").trimAscii.toString == "" then
    let mut dirs : Array FilePath := #[]
    let rootLib : FilePath := ".lake/build/lib/lean"
    if ← rootLib.isDir then dirs := dirs.push rootLib
    let pkgsDir : FilePath := ".lake/packages"
    if ← pkgsDir.isDir then
      for entry in (← pkgsDir.readDir).qsort (·.fileName < ·.fileName) do
        let lib := entry.path / ".lake" / "build" / "lib" / "lean"
        if ← lib.isDir then dirs := dirs.push lib
    extra := dirs.toList
  Lean.initSearchPath (← Lean.findSysroot) extra

/-- True if `olean` exists as a loose `.olean` file or inside a packed `<Root>.leanpkg`. -/
def oleanOrLeanpkgExists (mod : Name) (olean : FilePath) : IO Bool := do
  if ← olean.pathExists then return true
  match mod.components.foldl (fun d _ => d.bind (·.parent)) (some olean) with
  | some dir => (dir / s!"{mod.getRoot}.leanpkg").pathExists
  | none => return false

/-- Resolve `mod`'s `.olean` path if present (loose or `.leanpkg`), without throwing. -/
def findExistingOLean? (mod : Name) : IO (Option FilePath) := do
  let p ← try Lean.findOLean mod catch _ => return none
  return if ← oleanOrLeanpkgExists mod p then some p else none

private def hasNumComponent : Name → Bool
  | .anonymous => false | .str p _ => hasNumComponent p | .num _ _ => true
private def detachString (s : String) : String := String.ofList s.toList
private def detachNat (n : Nat) : Nat :=
  if n < 0x40000000 then n else (detachString (toString n)).toNat!
private inductive NameSeg | str (s : String) | num (k : Nat) deriving Inhabited
private def nameSegsRev (n : Name) : Array NameSeg := Id.run do
  let mut segs : Array NameSeg := #[]; let mut cur := n
  while !cur.isAnonymous do
    match cur with
    | .anonymous => break
    | .str p s => segs := segs.push (.str s); cur := p
    | .num p k => segs := segs.push (.num k); cur := p
  return segs
private def detachRegionName (n : Name) : Name := Id.run do
  let segs := nameSegsRev n; let mut out : Name := .anonymous; let mut idx := segs.size
  while idx > 0 do
    idx := idx - 1
    match segs[idx]! with
    | .str s => out := .str out (detachString s)
    | .num k => out := .num out (detachNat k)
  return out
private unsafe def freeRegions (regions : Array CompactedRegion) : IO Unit :=
  for region in regions.reverse do region.free

private def resolveOLeanCached
    (sp : SearchPath) (cache : Std.HashMap Name FilePath) (mod : Name) :
    IO (FilePath × Std.HashMap Name FilePath) := do
  let pkg := mod.getRoot
  if let some rootDir := cache[pkg]? then return (modToFilePath rootDir mod "olean", cache)
  if let some rootDir ← sp.findRootWithExt "olean" mod then
    return (modToFilePath rootDir mod "olean", cache.insert pkg rootDir)
  throw <| IO.userError s!"unknown module prefix '{pkg.toString (escape := false)}'"

/-- Open `.olean` parts for `mFile`, invoke `f` on the module's full `ModuleData` inside a
`@[noinline]` frame so every region-backed object is released before `freeRegions` runs. -/
@[noinline] private unsafe def readAndExtractModuleParts {α : Type}
    (mFile : FilePath) (f : ModuleData → BaseIO α) : IO (α × Array CompactedRegion) := do
  let (mainData, mainReg) ← CompactedRegion.read (α := ModuleData) mFile #[]
  if !mainData.isModule then return (← f mainData, #[mainReg])
  let sFile := OLeanLevel.server.adjustFileName mFile
  let pFile := OLeanLevel.private.adjustFileName mFile
  let (_, serverReg) ←
    try CompactedRegion.read (α := ModuleData) sFile #[mainReg]
    catch e => mainReg.free; throw e
  let (privData, privReg) ←
    try CompactedRegion.read (α := ModuleData) pFile #[mainReg, serverReg]
    catch e => serverReg.free; mainReg.free; throw e
  return (← f privData, #[mainReg, serverReg, privReg])

/-- Read `.olean` parts for `mod`, run `f` on its `ModuleData`, and immediately free all regions
(returns `none` only when `mod` resides inside a packed `.leanpkg` archive). -/
private unsafe def withModuleParts {α : Type}
    (sp : SearchPath) (cache : Std.HashMap Name FilePath) (mod : Name)
    (f : ModuleData → BaseIO α) : IO (Option α × Std.HashMap Name FilePath) := do
  let (mFile, cache) ← resolveOLeanCached sp cache mod
  if !(← mFile.pathExists) then
    if ← oleanOrLeanpkgExists mod mFile then return (none, cache)
    throw <| IO.userError s!"object file '{mFile}' of module {mod} does not exist"
  let (res, regions) ← readAndExtractModuleParts mFile f
  freeRegions regions
  return (some res, cache)

private def pushNatVarint (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ba; let mut v := n
  while v >= 0x80 do out := out.push (((v &&& 0x7F) ||| 0x80).toUInt8); v := v >>> 7
  return out.push v.toUInt8
private def pushString (ba : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8; (pushNatVarint ba bytes.size).append bytes

private def pushName (ba : ByteArray) (n : Name) : ByteArray := Id.run do
  let segs := nameSegsRev n
  let mut out := pushNatVarint ba segs.size
  let mut idx := segs.size
  while idx > 0 do
    idx := idx - 1
    match segs[idx]! with
    | .str s => out := pushString (out.push 1) s
    | .num k => out := pushNatVarint (out.push 2) k
  return out

private def pushNameList (ba : ByteArray) (ns : List Name) : ByteArray := Id.run do
  let mut out := pushNatVarint ba ns.length
  for n in ns do out := pushName out n
  return out

private def pushSyntax (ba : ByteArray) (stx : Syntax) : ByteArray := Id.run do
  let mut out := ba; let mut work : Array Syntax := #[stx]
  while !work.isEmpty do
    let cur := work.back!; work := work.pop
    match cur with
    | .missing => out := out.push 0
    | .node _ kind args =>
      out := pushNatVarint (pushName (out.push 1) kind) args.size
      let mut i := args.size
      while i > 0 do i := i - 1; work := work.push args[i]!
    | .atom _ val => out := pushString (out.push 2) val
    | .ident _ rawVal val preresolved =>
      out := pushNatVarint (pushName (pushString (out.push 3) rawVal.repair.toString) val)
        preresolved.length
      for pr in preresolved do
        match pr with
        | .namespace ns => out := pushName (out.push 0) ns
        | .decl n fields =>
          out := pushNatVarint (pushName (out.push 1) n) fields.length
          for f in fields do out := pushString out f
  return out

private def pushMData (ba : ByteArray) (m : MData) : ByteArray := Id.run do
  let mut out := pushNatVarint ba m.entries.length
  for (k, v) in m.entries do
    out := pushName out k
    out := match v with
      | .ofString s => pushString (out.push 0) s
      | .ofBool b => (out.push 1).push (if b then 1 else 0)
      | .ofName n => pushName (out.push 2) n
      | .ofNat n => pushNatVarint (out.push 3) n
      | .ofInt (.ofNat n) => pushNatVarint ((out.push 4).push 0) n
      | .ofInt (.negSucc n) => pushNatVarint ((out.push 4).push 1) n
      | .ofSyntax stx => pushSyntax (out.push 5) stx
  return out

private structure CanonTable where
  ptrs  : Std.HashMap USize Nat := {}
  map   : Std.HashMap ByteArray Nat := {}
  out   : ByteArray := ByteArray.empty
  count : Nat := 0

private def CanonTable.intern (t : CanonTable) (key : ByteArray) (addr : USize) :
    Nat × CanonTable :=
  let ⟨ptrs, map, out, count⟩ := t
  match map[key]? with
  | some id => (id, ⟨ptrs.insert addr id, map, out, count⟩)
  | none => (count, ⟨ptrs.insert addr count, map.insert key count, out.append key, count + 1⟩)

private unsafe def internLevel (t : CanonTable) (root : Level) : Nat × CanonTable := Id.run do
  let mut t := t; let mut work : Array (Bool × Level) := #[(false, root)]
  let mut vals : Array Nat := #[]
  while !work.isEmpty do
    let (done, u) := work.back!; work := work.pop
    let addr := ptrAddrUnsafe u
    if !done then
      if let some id := t.ptrs[addr]? then vals := vals.push id; continue
      let mut leaf? : Option ByteArray := none
      match u with
      | .zero => leaf? := some (ByteArray.mk #[0])
      | .param n => leaf? := some (pushName (ByteArray.mk #[1]) n)
      | .mvar mid => leaf? := some (pushName (ByteArray.mk #[2]) mid.name)
      | .succ l => work := work.push (true, u) |>.push (false, l)
      | .max l1 l2 | .imax l1 l2 =>
        work := work.push (true, u) |>.push (false, l2) |>.push (false, l1)
      if let some key := leaf? then
        let (id, t') := t.intern key addr; t := t'; vals := vals.push id
    else
      let key := match u with
        | .succ _ =>
          let id1 := vals.back!; pushNatVarint (ByteArray.mk #[3]) id1
        | .max _ _ =>
          pushNatVarint (pushNatVarint (ByteArray.mk #[4]) vals[vals.size - 2]!) vals.back!
        | .imax _ _ =>
          pushNatVarint (pushNatVarint (ByteArray.mk #[5]) vals[vals.size - 2]!) vals.back!
        | _ => ByteArray.empty
      match u with
      | .succ _ => vals := vals.pop
      | .max _ _ | .imax _ _ => vals := vals.pop.pop
      | _ => continue
      let (id, t') := t.intern key addr; t := t'; vals := vals.push id
  return (vals.back!, t)

/-- Canonical `Expr.eqv`-invariant DAG serializer for checking `Lean.subsumesInfo` on detached
range-less theorems after `CompactedRegion.free`. -/
private unsafe def serializeThmSubsumptionKey
    (levelParams : List Name) (all : List Name) (ty : Expr) : ByteArray := Id.run do
  let mut lvl : CanonTable := {}; let mut expr : CanonTable := {}
  let mut work : Array (Bool × Expr) := #[(false, ty)]; let mut vals : Array Nat := #[]
  while !work.isEmpty do
    let (done, e) := work.back!; work := work.pop
    let addr := ptrAddrUnsafe e
    if !done then
      if let some id := expr.ptrs[addr]? then vals := vals.push id; continue
      let mut leafKey? : Option ByteArray := none
      match e with
      | .bvar i => leafKey? := some (pushNatVarint (ByteArray.mk #[0]) i)
      | .fvar fid => leafKey? := some (pushName (ByteArray.mk #[1]) fid.name)
      | .mvar mid => leafKey? := some (pushName (ByteArray.mk #[2]) mid.name)
      | .sort u =>
        let (lid, lvl') := internLevel lvl u; lvl := lvl'
        leafKey? := some (pushNatVarint (ByteArray.mk #[3]) lid)
      | .const n us =>
        let mut key := pushNatVarint (pushName (ByteArray.mk #[4]) n) us.length
        for u in us do
          let (lid, lvl') := internLevel lvl u; lvl := lvl'; key := pushNatVarint key lid
        leafKey? := some key
      | .lit (.natVal v) => leafKey? := some (pushNatVarint (ByteArray.mk #[9]) v)
      | .lit (.strVal s) => leafKey? := some (pushString (ByteArray.mk #[10]) s)
      | .app f a => work := work.push (true, e) |>.push (false, a) |>.push (false, f)
      | .lam _ t b _ | .forallE _ t b _ =>
        work := work.push (true, e) |>.push (false, b) |>.push (false, t)
      | .letE _ t v b _ =>
        work := work.push (true, e) |>.push (false, b) |>.push (false, v) |>.push (false, t)
      | .mdata _ x | .proj _ _ x => work := work.push (true, e) |>.push (false, x)
      if let some key := leafKey? then
        let (id, expr') := expr.intern key addr; expr := expr'; vals := vals.push id
    else
      let mut key := ByteArray.empty
      match e with
      | .app _ _ =>
        key := pushNatVarint (pushNatVarint (ByteArray.mk #[5]) vals[vals.size - 2]!) vals.back!
        vals := vals.pop.pop
      | .lam _ _ _ _ =>
        key := pushNatVarint (pushNatVarint (ByteArray.mk #[6]) vals[vals.size - 2]!) vals.back!
        vals := vals.pop.pop
      | .forallE _ _ _ _ =>
        key := pushNatVarint (pushNatVarint (ByteArray.mk #[7]) vals[vals.size - 2]!) vals.back!
        vals := vals.pop.pop
      | .letE _ _ _ _ nd =>
        let h := (ByteArray.mk #[8]).push (if nd then 1 else 0)
        key := pushNatVarint (pushNatVarint (pushNatVarint h vals[vals.size - 3]!)
          vals[vals.size - 2]!) vals.back!
        vals := vals.pop.pop.pop
      | .mdata m _ =>
        key := pushNatVarint (pushMData (ByteArray.mk #[11]) m) vals.back!; vals := vals.pop
      | .proj s i _ =>
        key := pushNatVarint (pushNatVarint (pushName (ByteArray.mk #[12]) s) i) vals.back!
        vals := vals.pop
      | _ => continue
      let (id, expr') := expr.intern key addr; expr := expr'; vals := vals.push id
  let out := pushNameList (pushNameList ByteArray.empty levelParams) all
  let out := ((pushNatVarint out lvl.count).append lvl.out)
  pushNatVarint ((pushNatVarint out expr.count).append expr.out) vals.back!

private def runStridedIO {α β : Type} [Inhabited α] (maxWorkers : Nat) (items : Array α)
    (fn : Array α → IO β) : IO (Array β) := do
  if items.isEmpty then return #[]
  if items.size <= 4 || maxWorkers <= 1 then return #[← fn items]
  let wCount := min maxWorkers items.size
  let slices := (Array.range wCount).map fun w => Id.run do
    let mut s : Array α := Array.mkEmpty ((items.size + wCount - 1) / wCount)
    let mut pos := w
    while pos < items.size do s := s.push items[pos]!; pos := pos + wCount
    return s
  let tasks ← slices.mapM fun sl => IO.asTask (fn sl)
  tasks.mapM fun t => match t.get with | .ok v => pure v | .error e => throw e

@[noinline] private def extractLocalScanPass1
    (known : Std.HashMap Name Nat) (isLocal : Name → Bool) (md : ModuleData) :
    BaseIO (Array Name × Array Name × Array UInt64) := do
  let mut freshLocal : Array Name := #[]; let mut extImps : Array Name := #[]
  for imp in md.imports do
    if !known.contains imp.module then
      if isLocal imp.module then freshLocal := freshLocal.push (detachRegionName imp.module)
      else extImps := extImps.push (detachRegionName imp.module)
  -- Always build a fresh heap `Array` (never `md.constNames.map`, which returns the region-backed
  -- empty array verbatim when `md.constNames.isEmpty` and segfaults after `region.free`).
  let mut hashes : Array UInt64 := Array.mkEmpty md.constNames.size
  for cname in md.constNames do hashes := hashes.push (hash cname)
  return (freshLocal, extImps, hashes)

@[noinline] private def extractExtScanPass1
    (known : Std.HashMap Name Nat) (localHashes : Std.HashMap UInt64 Nat) (md : ModuleData) :
    BaseIO (Array Name × Array UInt64) := do
  let mut fresh : Array Name := #[]; let mut hits : Array UInt64 := #[]
  for imp in md.imports do
    if !known.contains imp.module then fresh := fresh.push (detachRegionName imp.module)
  for cname in md.constNames do
    let h := hash cname; if localHashes.contains h then hits := hits.push h
  return (fresh, hits)

private structure LocalConstSig where
  name    : Name
  modName : Name
  isLocal : Bool
  thmSig? : Option (UInt64 × ByteArray)
  deriving Inhabited

@[noinline] private unsafe def extractLocalScanPass2
    (dupHashSet : Std.HashSet UInt64) (modName : Name) (isLocal : Bool) (md : ModuleData) :
    BaseIO (Array LocalConstSig) := do
  let drName := declRangeExt.name; let mut drSet : Std.HashSet Name := {}
  for (ename, entries) in md.entries do
    if ename == drName then
      for entry in entries do
        let (n, _) : Name × DeclarationRanges := unsafeCast entry
        if dupHashSet.contains (hash n) then drSet := drSet.insert (detachRegionName n)
  let mut out : Array LocalConstSig := #[]; let mut seenInMod : Std.HashSet Name := {}
  for i in [:md.constNames.size] do
    let cname := md.constNames[i]!
    if dupHashSet.contains (hash cname) then
      if let some cinfo := md.constants[i]? then
        let dName := detachRegionName cname
        if seenInMod.contains dName then continue
        seenInMod := seenInMod.insert dName
        let thmSig? : Option (UInt64 × ByteArray) :=
          if drSet.contains dName then none
          else match cinfo with
            | .thmInfo tv =>
              let key := serializeThmSubsumptionKey tv.levelParams tv.all tv.type
              some (hash key, key)
            | _ => none
        out := out.push { name := dName, modName, isLocal, thmSig? }
  return out

/-- Expand non-`+` prefix/library targets into exact concrete leaf modules via built `.olean`
imports and perform a fast parallel duplicate-declaration pre-check across all local modules and
their transitive external dependencies (flagging local-vs-local and local-vs-external duplicates
while leaving strictly external-vs-external collisions for bisection). -/
private unsafe def expandAndCheckLocalModules
    (initialMods : Array Name) (allExactSpecs : Bool) (anyGroupPred : Name → Bool) :
    IO (Array Name × Array (Name × Name × Name)) := do
  let sp ← searchPathRef.get
  let rootPkgs := initialMods.foldl (init := ({} : Std.HashSet Name)) fun s m => s.insert m.getRoot
  let isLocalMod (m : Name) : Bool :=
    m == `PaperLib || (`PaperLib).isPrefixOf m || m == `Papers || (`Papers).isPrefixOf m ||
      rootPkgs.contains m.getRoot || (!allExactSpecs && anyGroupPred m)
  let mut allMods : Array Name := Array.mkEmpty initialMods.size
  let mut modToIdx : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity initialMods.size
  let mut lintMods : Array Name := Array.mkEmpty initialMods.size
  let mut lintSeen : Std.HashSet Name := Std.HashSet.emptyWithCapacity initialMods.size
  for m in initialMods do
    if !modToIdx.contains m then
      modToIdx := modToIdx.insert m allMods.size; allMods := allMods.push m
    if !lintSeen.contains m then lintSeen := lintSeen.insert m; lintMods := lintMods.push m
  let hw := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let ioWorkers := if hw == 0 then 8 else max 1 (min hw 16)
  let mut localHashOwner : Std.HashMap UInt64 Nat := {}
  let mut dupHashMods : Std.HashMap UInt64 (Array Nat) := {}
  let mut extFrontier : Array Name := #[]; let mut extSeen : Std.HashSet Name := {}
  let mut waveStart := 0
  while waveStart < allMods.size do
    let waveEnd := allMods.size; let modSnap := modToIdx
    let mut waveItems : Array (Nat × Name) := Array.mkEmpty (waveEnd - waveStart)
    for i in [waveStart:waveEnd] do waveItems := waveItems.push (i, allMods[i]!)
    let workerOuts ← runStridedIO ioWorkers waveItems fun slice => do
      let mut cache : Std.HashMap Name FilePath := {}
      let mut out : Array (Nat × Array Name × Array Name × Array UInt64) :=
        Array.mkEmpty slice.size
      for (mIdx, mod) in slice do
        let (res?, cache') ← withModuleParts sp cache mod (extractLocalScanPass1 modSnap isLocalMod)
        cache := cache'
        if let some (fresh, extImps, hashes) := res? then
          out := out.push (mIdx, fresh, extImps, hashes)
      return out
    for wOut in workerOuts do for (mIdx, fresh, extImps, hashes) in wOut do
      for nm in fresh do
        if !modToIdx.contains nm then
          modToIdx := modToIdx.insert nm allMods.size; allMods := allMods.push nm
        if !allExactSpecs && anyGroupPred nm && !lintSeen.contains nm then
          lintSeen := lintSeen.insert nm; lintMods := lintMods.push nm
      for em in extImps do
        if !extSeen.contains em then
          extSeen := extSeen.insert em; extFrontier := extFrontier.push em
      for h in hashes do
        let (prev?, ho') := localHashOwner.getThenInsertIfNew? h mIdx; localHashOwner := ho'
        if let some prev := prev? then if prev != mIdx then
          dupHashMods := dupHashMods.alter h fun
            | none => some #[prev, mIdx]
            | some arr => some (if arr.back? == some mIdx then arr else arr.push mIdx)
    waveStart := waveEnd
  let localCount := allMods.size
  if lintMods.size <= 1 || localHashOwner.isEmpty then return (lintMods, #[])
  -- Scan transitive external dependencies in parallel, matching only against `localHashOwner`.
  for em in extFrontier do
    if !modToIdx.contains em then
      modToIdx := modToIdx.insert em allMods.size; allMods := allMods.push em
  let localHashSnap := localHashOwner
  while waveStart < allMods.size do
    let waveEnd := allMods.size; let modSnap := modToIdx
    let mut waveItems : Array (Nat × Name) := Array.mkEmpty (waveEnd - waveStart)
    for i in [waveStart:waveEnd] do waveItems := waveItems.push (i, allMods[i]!)
    let workerOuts ← runStridedIO ioWorkers waveItems fun slice => do
      let mut cache : Std.HashMap Name FilePath := {}
      let mut out : Array (Nat × Array Name × Array UInt64) := Array.mkEmpty slice.size
      for (mIdx, mod) in slice do
        let (res?, cache') ←
          withModuleParts sp cache mod (extractExtScanPass1 modSnap localHashSnap)
        cache := cache'
        if let some (fresh, hits) := res? then out := out.push (mIdx, fresh, hits)
      return out
    for wOut in workerOuts do for (mIdx, fresh, hits) in wOut do
      for nm in fresh do
        if !modToIdx.contains nm then
          modToIdx := modToIdx.insert nm allMods.size; allMods := allMods.push nm
      for h in hits do
        if let some prev := localHashOwner[h]? then
          dupHashMods := dupHashMods.alter h fun
            | none => some #[prev, mIdx]
            | some arr => some (if arr.back? == some mIdx then arr else arr.push mIdx)
    waveStart := waveEnd
  if dupHashMods.isEmpty then return (lintMods, #[])
  let mut dupHashSet : Std.HashSet UInt64 := Std.HashSet.emptyWithCapacity dupHashMods.size
  let mut candSeen : Array Bool := Array.replicate allMods.size false
  let mut candMods : Array (Name × Bool) := #[]
  for (h, idxs) in dupHashMods do
    dupHashSet := dupHashSet.insert h
    for idx in idxs do
      if !candSeen[idx]! then
        candSeen := candSeen.set! idx true
        candMods := candMods.push (allMods[idx]!, idx < localCount)
  let sigChunks ← runStridedIO ioWorkers candMods fun slice => do
    let mut cache : Std.HashMap Name FilePath := {}; let mut out : Array LocalConstSig := #[]
    for (mod, isLoc) in slice do
      let (sigs?, cache') ←
        withModuleParts sp cache mod (extractLocalScanPass2 dupHashSet mod isLoc)
      cache := cache'
      if let some sigs := sigs? then out := out ++ sigs
    return out
  let mut byName : Std.HashMap Name (Array LocalConstSig) :=
    Std.HashMap.emptyWithCapacity dupHashMods.size
  for chunk in sigChunks do for sig in chunk do
    byName := byName.alter sig.name fun | some arr => some (arr.push sig) | none => some #[sig]
  let mut collisions : Array (Name × Name × Name) := #[]
  let pushPair (cs : Array (Name × Name × Name)) (cname : Name) (a b : Name × Bool) :=
    if !(a.2 || b.2) then cs
    else cs.push (if Name.lt a.1 b.1 then (cname, a.1, b.1) else (cname, b.1, a.1))
  for (cname, rawEntries) in byName.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    if rawEntries.size < 2 then continue
    let mut nonSubsumed : Array (Name × Bool) := #[]
    let mut subClasses : Std.HashMap (UInt64 × ByteArray) (Array (Name × Bool)) := {}
    for e in rawEntries.qsort (fun a b => Name.lt a.modName b.modName) do
      let owner := (e.modName, e.isLocal)
      match e.thmSig? with
      | none => nonSubsumed := nonSubsumed.push owner
      | some key =>
        subClasses := subClasses.alter key fun
          | some arr => some (arr.push owner) | none => some #[owner]
    let classes := subClasses.toArray.qsort fun a b => Name.lt a.2[0]!.1 b.2[0]!.1
    for i in [:nonSubsumed.size] do
      for j in [i + 1 : nonSubsumed.size] do
        collisions := pushPair collisions cname nonSubsumed[i]! nonSubsumed[j]!
      for (_, cMods) in classes do for cm in cMods do
        collisions := pushPair collisions cname nonSubsumed[i]! cm
    for ci in [:classes.size] do for cj in [ci + 1 : classes.size] do
      for m1 in classes[ci]!.2 do for m2 in classes[cj]!.2 do
        collisions := pushPair collisions cname m1 m2
  return (lintMods, collisions)

/-- Recursively collect `.lean` modules under a single directory (e.g. `Papers/<slug>/`). -/
private partial def collectSubdirLeanModules (dir : FilePath) : IO (Array Name) := do
  if !(← dir.isDir) then return #[]
  let mut acc : Array Name := #[]
  for entry in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if entry.fileName.startsWith "." then continue
    if ← entry.path.isDir then acc := acc ++ (← collectSubdirLeanModules entry.path)
    else if entry.path.extension == some "lean" then
      acc := acc.push (relPathToModuleName entry.path)
  return acc

/-- Expand `Papers.«<slug>»` without loading Lake (optional root + subdir `.lean` files;
transitive `.olean`-only submodules are expanded subsequently by `expandAndCheckLocalModules`). -/
private def expandFastPaperRoot (paperRoot : Name) (slug : String) : IO (Array Name) := do
  let hasRoot := (← findExistingOLean? paperRoot).isSome ||
    (← (Lean.modToFilePath "." paperRoot "lean").pathExists)
  let mut seen : NameSet := {}; let mut mods : Array Name := #[]
  for m in (if hasRoot then #[paperRoot] else #[]) ++
      (← collectSubdirLeanModules (("Papers" : FilePath) / slug)) do
    unless seen.contains m do seen := seen.insert m; mods := mods.push m
  return if mods.isEmpty then #[paperRoot] else mods

/-- Resolve explicit module targets without calling `Lake.loadWorkspace`. -/
def tryDetermineModulesToLintFast (targetSpecs : List String) :
    IO (Except String (Array (String × Array Name × (Name → Bool)))) := do
  if targetSpecs.isEmpty then
    return .error "no explicit module targets passed (default package target requires workspace)"
  let mut groups : Array (String × Array Name × (Name → Bool)) := #[]
  for rawSpec in targetSpecs do
    let s0 := rawSpec.trimAscii.toString
    if s0 == "" || s0.startsWith "@" || s0.startsWith "-" then
      return .error s!"target `{s0}` requires Lake workspace resolution"
    let baseSpec ← match s0.splitOn ":" with
      | [b] | [b, _] => pure b
      | _ => return .error s!"target `{s0}` requires Lake workspace resolution"
    let isPlus := baseSpec.startsWith "+"
    let modStr := if isPlus then (baseSpec.drop 1).toString else baseSpec
    if modStr.contains '/' && !modStr.endsWith ".lean" then
      return .error
        s!"package-qualified or directory target `{s0}` requires Lake workspace resolution"
    let modName := parseFastModuleName modStr
    if modName.isAnonymous || hasNumComponent modName then
      return .error s!"target `{s0}` could not be parsed as a module name"
    if !isPlus && modName.getPrefix.isAnonymous then
      return .error s!"library/package target `{s0}` requires Lake workspace facet discovery"
    let pred : Name → Bool := if isPlus then (· == modName) else (modName.isPrefixOf ·)
    match modName with
    | .str (.str .anonymous "Papers") slug =>
      let mods ← if isPlus then pure #[modName] else expandFastPaperRoot modName slug
      groups := groups.push (modName.toString, mods, pred)
    | _ =>
      let srcPath := Lean.modToFilePath "." modName "lean"
      if (← findExistingOLean? modName).isNone && !(← srcPath.pathExists) &&
          (← (srcPath.withExtension "").isDir) then
        return .error
          s!"directory-prefix target `{s0}` has no root module and requires Lake discovery"
      groups := groups.push (modName.toString, #[modName], pred)
  return .ok groups

set_option linter.deprecated false in
def getModulesOfKey (ws : Workspace) : BuildKey → IO (Option (Array Name × (Name → Bool)))
  | .module modName | .packageModule _ modName =>
    return some (#[modName], (modName.isPrefixOf ·))
  | .packageTarget _ targetName => do
    if let some lib := ws.findLeanLib? targetName then
      return some ((← lib.getModuleArray).map (·.name),
        fun m => (`PaperLib).isPrefixOf m || (`Papers).isPrefixOf m || lib.isLocalModule m)
    return (ws.findLeanExe? targetName).map fun exe =>
      (#[exe.config.root], (· == exe.config.root))
  | .package pkgName => do
    let some pkg := ws.findPackageByName? pkgName | return none
    let mut modules := #[]
    for lib in pkg.leanLibs do
      modules := modules ++ (← lib.getModuleArray).map (·.name)
    return some (modules ++ pkg.leanExes.map (·.config.root), pkg.isLocalModule)
  | .facet target _ => getModulesOfKey ws target

def determineModulesToLint (targetSpecs : List String) :
    IO (Array (String × Array Name × (Name → Bool))) := do
  let ws ← getLakeWorkspace
  let specs ← match ← parseTargetSpecs ws targetSpecs |>.toBaseIO with
    | .ok specs => pure specs
    | .error err => throw <| IO.userError (toString err)
  let mut groups := #[]
  for spec in specs do
    if let some modules ← getModulesOfKey ws spec.info.key then
      groups := groups.push (toString spec.info, modules)
  if groups.isEmpty then throw <| IO.userError "no targets found to lint"
  return groups

/-- True iff `n` is a range-less compiler-generated equation lemma (`f.eq_<k>`, `f.eq_def`). -/
def isGeneratedEqnLemma (env : Environment) (n : Name) : Bool := Id.run do
  let some (decl, suffix) := Meta.declFromEqLikeName env n | return false
  let some mod := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) | return false
  let lem := Name.str decl suffix
  unless n == lem || n == mkPrivateNameCore mod (privateToUserName lem) do return false
  return (declRangeExt.find? (level := .exported) env n <|>
    declRangeExt.find? (level := .server) env n).isNone

def skipGeneratedEqns (linter : NamedLinter) : NamedLinter :=
  if linter.name != `checkType then linter else
  { linter with test := fun n => do
      if isGeneratedEqnLemma (← getEnv) n then return none else linter.test n }

/-- True when `n` lives under `Papers.<mod_id>.<rest>` and `<rest>` contains no `_`, so Mathlib's
`defsWithUnderscore` would only flag the underscored `<mod_id>` namespace segment. -/
def isPaperNamespaceOnlyUnderscore (n : Name) : Bool :=
  match n.components with
  | `Papers :: _modId :: rest => !rest.isEmpty && !rest.any (·.toString.contains '_')
  | _ => false

def skipPaperNamespaceUnderscore (linter : NamedLinter) : NamedLinter :=
  if !(linter.name matches .str _ "defsWithUnderscore") then linter else
  { linter with test := fun n => do
      if isPaperNamespaceOnlyUnderscore n then return none else linter.test n }

/-- `docBlame`-parity declaration kind classification for direct `DOCSCAN`. -/
def docscanKind? (megaSet : Std.HashSet Name) (declName : Name) : MetaM (Option String) := do
  let env ← getEnv
  if env.isPrivateOrAutoDecl declName || isGeneratedEqnLemma env declName ||
      (← isInstance declName) then return none
  if let .str p s := declName then
    if (← isInstance p) || #["parenthesizer", "formatter", "delaborator", "quot"].contains s then
      return none
  match ← getConstInfo declName with
  | .axiomInfo .. =>
    return if isValidMegatheoremAx env megaSet declName then none else some "axiom"
  | .opaqueInfo .. => return some "constant"
  | .defnInfo info =>
    return if (← isProjectionFn declName) && (← isProp info.type) then none else some "definition"
  | .inductInfo .. => return some "inductive"
  | _ => return none

/-- Module-system-safe direct docstring audit via `Lean.findDocString?`. -/
unsafe def runDirectDocscan
    (groupName : String) (decls : Array Name) (megaSet : Std.HashSet Name) : CoreM Bool := do
  let env ← getEnv
  let undoc ← MetaM.run' do
    let mut missing : Array String := #[]
    for decl in decls do
      if (nolintAttr.getParam? env decl).any (·.contains `docBlame) then continue
      if let some kind ← docscanKind? megaSet decl then
        if (← findDocString? env decl).isNone then
          missing := missing.push s!"DOCSCAN {decl} /- {kind} missing documentation string -/"
    return missing
  unless undoc.isEmpty do
    for msg in undoc.qsort (· < ·) do IO.println msg
    IO.println s!"[{groupName}] error: DOCSCAN found {undoc.size} undocumented public \
      declaration(s)"
  return !undoc.isEmpty

/-- Axiom audit enforcing `allowedAxioms`, `@[constructive_zf]`, kernel `megatheorem` validation,
compiler-override / `unsafe` checks (with verified `ctorIdx`/`ctorIdx._impl` parity and
module-local `@[csimp]`/`@[scoped csimp]` scanning), and the `@[megatheorem_corollary]`
anti-contagion boundary inside `PaperLib.*`. -/
unsafe def auditAxioms
    (groupName : String) (decls : Array Name) (tags : LinterTagSets)
    (auditedMods : Array Name) : CoreM Bool := do
  let env ← getEnv; let privEnv := env.setExporting false
  let kenv := privEnv.checked.get
  let (megaSet, corSet, zfSet) := (tags.mega, tags.cor, tags.zf)
  let mut used : Std.HashSet Name := {}; let mut errors : Array String := #[]
  for m in auditedMods do
    if (`PaperLib.Meta).isPrefixOf m then continue
    let entries : Array (ScopedEnvExtension.Entry Compiler.CSimp.Entry) :=
      match privEnv.getModuleIdx? m with
      | some modIdx => Compiler.CSimp.ext.ext.getModuleEntries privEnv modIdx
      | none =>
        if m == privEnv.mainModule then
          (Compiler.CSimp.ext.ext.getState privEnv).newEntries.reverse.toArray
        else #[]
    for entry in entries do
      match entry with
      | .global e =>
        errors := errors.push s!"[{groupName}] error: `{e.thmName}` in `{m}` uses \
          forbidden `@[csimp]`"
      | .scoped _ e =>
        errors := errors.push s!"[{groupName}] error: `{e.thmName}` in `{m}` uses \
          forbidden `@[csimp]` (scoped)"
  for decl in decls do
    let declMod := declOwningMod privEnv decl
    let declModIdx := privEnv.getModuleIdxFor? decl
    let isMetaMod := (`PaperLib.Meta).isPrefixOf declMod
    if !isAllowedMegatheoremMod declMod && (megaSet.contains decl || corSet.contains decl) then
      errors := errors.push s!"[{groupName}] error: `{decl}` in `{declMod}` carries \
        `@[megatheorem]` or `@[megatheorem_corollary]` (forbidden outside non-`Meta` `PaperLib.*`)"
      continue
    if !isMetaMod then
      if let some ci := kenv.find? decl then
        if ci.isUnsafe && !isCompilerCtorIdxImpl privEnv kenv declModIdx decl then
          errors := errors.push s!"[{groupName}] error: `{decl}` in `{declMod}` is a \
            forbidden `unsafe` declaration"
      if isExtern privEnv decl then
        errors := errors.push s!"[{groupName}] error: `{decl}` in `{declMod}` uses \
          forbidden `@[extern]`"
      if let some impl := Compiler.getImplementedBy? privEnv decl then
        if !isCompilerCtorIdx privEnv kenv declModIdx decl impl then
          errors := errors.push s!"[{groupName}] error: `{decl}` in `{declMod}` uses \
            forbidden `@[implemented_by]`"
      if hasInitAttr privEnv decl || isIOUnitInitFn privEnv decl then
        errors := errors.push s!"[{groupName}] error: `{decl}` in `{declMod}` uses \
          forbidden `initialize`/`@[init]`"
    let axs ← collectAxioms decl; used := axs.foldl (·.insert ·) used
    if zfSet.contains decl then
      let bad := axs.filter (!constructiveZfAllowedAxioms.contains ·)
      unless bad.isEmpty do
        errors := errors.push s!"[{groupName}] error: `@[constructive_zf]` declaration `{decl}` \
          depends on forbidden axioms: {bad}"
    else
      let extra := axs.filter (!allowedAxioms.contains ·)
      unless extra.isEmpty do
        let invalid := extra.filter (!isValidMegatheoremAx privEnv megaSet ·)
        if !invalid.isEmpty then
          errors := errors.push
            s!"[{groupName}] error: `{decl}` depends on forbidden axioms: {invalid}"
        else
          let inPaperLib := declMod == `PaperLib || (`PaperLib).isPrefixOf declMod
          let isSelf := (kenv.find? decl matches some (.axiomInfo _)) &&
            isValidMegatheoremAx privEnv megaSet decl
          if inPaperLib && !isSelf && !hasMegaAllowance privEnv megaSet corSet decl then
            errors := errors.push s!"[{groupName}] error: `{decl}` in `{declMod}` depends on \
              megatheorem axioms {extra} without `@[megatheorem_corollary]`"
  let usedNames := (used.toArray.qsort Name.lt).toList.map toString
  IO.println s!"[{groupName}] Axiom audit: {decls.size} declarations checked; \
    axioms used: {usedNames}"
  for msg in errors do IO.println msg
  return !errors.isEmpty

private def buildLinterImports
    (mods : Array Name) (lintModule : Name) (mathlibLintMods : Array Name)
    (metaLintersMod : Name) (hasMetaLinters : Bool) : Array Import := Id.run do
  let importSpecs :=
    mods.map (·, true) ++ #[(lintModule, false)] ++ mathlibLintMods.map (·, false) ++
      (if hasMetaLinters then #[(metaLintersMod, true)] else #[])
  let mut imported : Std.HashSet Name := Std.HashSet.emptyWithCapacity importSpecs.size
  let mut imports : Array Import := Array.mkEmpty importSpecs.size
  for (m, importAll) in importSpecs do
    unless imported.contains m do
      imported := imported.insert m; imports := imports.push { module := m, importAll }
  return imports

/-- Run all `@[env_linter]` checks on a single module `mod` inside a fresh isolated `Environment`
(in-process fallback when subprocess self-spawning is unavailable). -/
private unsafe def runIsolatedLintInProcess
    (mod lintModule : Name) (mathlibLintMods : Array Name)
    (metaLintersMod : Name) (hasMetaLinters : Bool) : IO Bool := do
  -- `withImporting` resets `runInitializersRef` on every `importModules`, and `loadExts := true`
  -- requires keeping compacted regions alive (`leakEnv := true`) for cached initializer state.
  unsafe Lean.enableInitializersExecution
  let imports := buildLinterImports #[mod] lintModule mathlibLintMods metaLintersMod hasMetaLinters
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true) (leakEnv := true)
  let env ← Runtime.markPersistent env
  Prod.fst <$> (CoreM.toIO · { fileName := "", fileMap := default } { env }) do
    let decls ← getDeclsFilterModuleName (· == mod)
    let linters := (← getChecks (slow := true) (runAlways := none) (runOnly := none))
      |>.map skipGeneratedEqns |>.map skipPaperNamespaceUnderscore
    let results ← lintCore decls linters (inIO := true)
    let envLintFailed := results.any (!·.2.isEmpty)
    if envLintFailed then
      IO.print <|← (← formatLinterResults results decls (groupByFilename := true)
        (useErrorFormat := true) s!"in {mod}" (runSlowLinters := true) .medium
        linters.size).toString
    return envLintFailed

/-- Spawn `--in-shard --lint-only` sequentially for `offendingMods` on the inline fallback path,
aborting the remaining loop on termination signals (`SIGHUP`/`SIGINT`/`SIGQUIT`/`SIGTERM`) while
failing closed. -/
def runInlineIsolatedSpawns (selfExe : String) (offendingMods : Array Name) : IO Bool := do
  let mut anyIsoFailed := false
  for m in offendingMods do
    let out ← IO.Process.output {
      cmd := selfExe
      args := #["--no-build", "--fast-no-workspace", "--in-shard", "--lint-only",
        s!"+{formatFastModuleName m}"]
    }
    if !out.stdout.isEmpty then IO.print out.stdout
    if !out.stderr.isEmpty then IO.eprint out.stderr
    if isTerminationSignalExitCode out.exitCode then
      IO.eprintln s!"[runLinter] isolated lint ({m}) terminated with exit code {out.exitCode}; \
        aborting remaining modules"
      anyIsoFailed := true
      break
    if out.exitCode != 0 then
      if out.exitCode >= 128 && out.stderr.trimAscii.toString.isEmpty then
        IO.eprintln s!"[runLinter] isolated lint ({m}) terminated with exit code {out.exitCode}"
      anyIsoFailed := true
  return anyIsoFailed

/-- Run Batteries + Mathlib + PaperLib linters on target groups in one persistent `Environment`
(or dispatch same-area bounded parallel shards with per-module isolation & collision/OOM bisect). -/
unsafe def runLinterOnGroups
    (cfg : LinterConfig)
    (groups : Array (String × Array Name × (Name → Bool)))
    (searchPathReady : Bool := false)
    (allExactSpecs : Bool := false) : IO Bool := do
  unless searchPathReady do initLinterSearchPath

  let missingOLeanMsg? (module : Name) : IO (Option (Option FilePath × String)) := do
    try
      let p ← Lean.findOLean module
      if ← oleanOrLeanpkgExists module p then return none
      return some (some p, s!"Could not find olean for module `{module}` at given path:\n  {p}")
    catch err =>
      return some (none, s!"Could not find olean for module `{module}` in search path:\n  {err}")
  let buildIfNeeded (target : String) (mods : Array Name) : IO Unit := do
    if cfg.noBuild then
      for module in mods do
        if let some (_, msg) ← missingOLeanMsg? module then
          IO.eprintln s!"[{target}] {msg}\n  (--no-build is set; run `lake build {target}` first.)"
          IO.Process.exit 1
    else if (← mods.anyM fun m => return (← missingOLeanMsg? m).isSome) then
      let rc ← (← IO.Process.spawn {
        cmd := (← IO.getEnv "LAKE").getD "lake", args := #["build", target], stdin := .null
      }).wait
      if rc != 0 then
        IO.eprintln s!"[{target}] `lake build {target}` failed with exit code {rc}."
        IO.Process.exit 1
      for m in mods do
        if (← findExistingOLean? m).isNone then
          IO.eprintln s!"[{target}] `lake build {target}` did not produce `.olean` for `{m}`."
          IO.Process.exit 1
  let totalHint := groups.foldl (init := 0) fun acc (_, ms, _) => acc + ms.size
  let mut seenMods : Std.HashSet Name := Std.HashSet.emptyWithCapacity totalHint
  let mut modules : Array Name := Array.mkEmpty totalHint
  for (targetName, mods, _) in groups do
    buildIfNeeded targetName mods
    for m in mods do
      unless seenMods.contains m do seenMods := seenMods.insert m; modules := modules.push m
  let groupName :=
    if groups.size == 1 then groups[0]!.1
    else if groups.size <= 4 then ", ".intercalate (groups.toList.map (·.1))
    else s!"{groups[0]!.1} (+{groups.size - 1} more)"
  let lintModule := `Batteries.Linter
  buildIfNeeded s!"+{lintModule}" #[lintModule]
  let mathlibLintMods ← #[
    `Mathlib.Init, `Mathlib.Tactic.Linter.Lint, `Mathlib.Tactic.Linter.Style,
    `Mathlib.Tactic.Linter.TacticDocumentation, `Mathlib.Tactic.SetNotationForOrder
  ].filterM fun m => return (← findExistingOLean? m).isSome
  let metaLintersMod := `PaperLib.Meta.Linters
  if !cfg.noBuild && (← ("PaperLib/Meta/Linters.lean" : FilePath).pathExists) then
    buildIfNeeded s!"+{metaLintersMod}" #[metaLintersMod]
  let hasMetaLinters := (← findExistingOLean? metaLintersMod).isSome
  if !cfg.inShard && (!allExactSpecs || modules.size > 1) then
    let anyGroupPred (m : Name) : Bool := groups.any fun (_, _, pred) => pred m
    let (expandedMods, localCollisions) ←
      expandAndCheckLocalModules modules allExactSpecs anyGroupPred
    modules := expandedMods
    seenMods := expandedMods.foldl
      (init := Std.HashSet.emptyWithCapacity expandedMods.size) (·.insert ·)
    unless localCollisions.isEmpty do
      for (cname, modA, modB) in localCollisions do
        IO.eprintln s!"import {modB} failed, environment already contains '{cname}' from {modA}"
      (← IO.getStderr).flush; return true
  let selfPath ← IO.appPath; let canSpawnSelf := !isLeanHostExe selfPath
  if !cfg.inShard && modules.size > 1 then
    let (total?, avail?) ← readHostMemInfoKiB
    let plan := computeDispatchPlan total? avail? (← effectiveHostCores) cfg.jobs? cfg.batchSize?
    let shards := buildModuleShards modules plan.maxPerProc
    if canSpawnSelf then
      return ← dispatchShards selfPath.toString groupName seenMods shards
        modules.size plan (!cfg.noBisectCollisions)
    else IO.eprintln s!"[runLinter] running under `{selfPath}`; skipping subprocess sharding."
  unsafe Lean.enableInitializersExecution
  let imports :=
    buildLinterImports modules lintModule mathlibLintMods metaLintersMod hasMetaLinters
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true) (leakEnv := true)
  let env ← Runtime.markPersistent env
  let isSingleLintOnly := cfg.inShard && cfg.lintOnly && modules.size == 1 && allExactSpecs
  let (directFailed, inlineIsolate?) ←
    Prod.fst <$> (CoreM.toIO · { fileName := "", fileMap := default } { env }) do
      let includeMod : Name → Bool :=
        if allExactSpecs then fun m => seenMods.contains m
        else fun m => seenMods.contains m || groups.any fun (_, _, pred) => pred m
      let auditedMods := (env.header.moduleNames.filter includeMod).qsort Name.lt
      let decls ← getDeclsFilterModuleName includeMod
      let linters := (← getChecks (slow := true) (runAlways := none) (runOnly := none))
        |>.map skipGeneratedEqns |>.map skipPaperNamespaceUnderscore
      let results ← lintCore decls linters (inIO := true)
      let envLintFailed := results.any (!·.2.isEmpty)
      if isSingleLintOnly then
        if envLintFailed then
          IO.print <|← (← formatLinterResults results decls (groupByFilename := true)
            (useErrorFormat := true) s!"in {groupName}" (runSlowLinters := true) .medium
            linters.size).toString
        (← IO.getStdout).flush; (← IO.getStderr).flush
        return (envLintFailed, none)
      let tags := collectLinterTagSets env
      let axiomFailed ← auditAxioms groupName decls tags auditedMods
      let docscanFailed ← runDirectDocscan groupName decls tags.mega
      if envLintFailed && auditedMods.size > 1 then
        let auditedSet : Std.HashSet Name := auditedMods.foldl (init := {}) (·.insert ·)
        let (offendingMods, unattributed) := partitionLinterResultsByMod env auditedSet results
        if !offendingMods.isEmpty then
          if !unattributed.isEmpty then
            IO.print <|← (← formatLinterResults unattributed decls (groupByFilename := true)
              (useErrorFormat := true) s!"in {groupName}" (runSlowLinters := true) .medium
              linters.size).toString
          let baseFailed := axiomFailed || docscanFailed || !unattributed.isEmpty
          match cfg.isolateOut? with
          | some outPath =>
            (← IO.getStdout).flush; (← IO.getStderr).flush
            IO.FS.writeFile outPath (formatIsolatePayload baseFailed offendingMods)
            return (true, none)
          | none =>
            (← IO.getStdout).flush; (← IO.getStderr).flush
            return (baseFailed, some offendingMods)
      if envLintFailed then
        IO.print <|← (← formatLinterResults results decls (groupByFilename := true)
          (useErrorFormat := true) s!"in {groupName}" (runSlowLinters := true) .medium
          linters.size).toString
      let failed := envLintFailed || axiomFailed || docscanFailed
      unless failed do IO.println s!"-- Linting passed for {groupName}."
      (← IO.getStdout).flush; (← IO.getStderr).flush
      return (failed, none)
  if let some offendingMods := inlineIsolate? then
    let anyIsoFailed ←
      if canSpawnSelf then
        runInlineIsolatedSpawns selfPath.toString offendingMods
      else
        let mut failedIso := false
        for m in offendingMods do
          if ← runIsolatedLintInProcess m lintModule mathlibLintMods
              metaLintersMod hasMetaLinters then
            failedIso := true
        pure failedIso
    let failed := directFailed || anyIsoFailed
    unless failed do IO.println s!"-- Linting passed for {groupName}."
    (← IO.getStdout).flush; (← IO.getStderr).flush
    return failed
  return directFailed

private def linterUsage : String :=
  "Usage: runLinter [--no-build] [--fast-no-workspace] [--no-bisect-collisions] \
    [--jobs <N>] [--batch-size <N>] [PaperLib]..."

unsafe def main (args : List String) : IO Unit := do
  let (cfg0, mods) ← match parseLinterArgs args with
    | .ok v => pure v
    | .error err => IO.eprintln s!"[runLinter] {err}\n{linterUsage}"; IO.Process.exit 2
  if cfg0.showHelp then IO.println linterUsage; IO.Process.exit 0
  let envJobs? ← match ← parsePositiveNatEnv "RUNLINTER_JOBS" with
    | .ok v => pure v | .error err => IO.eprintln s!"[runLinter] {err}"; IO.Process.exit 2
  let envBatch? ← match ← parsePositiveNatEnv "RUNLINTER_BATCH_SIZE" with
    | .ok v => pure v | .error err => IO.eprintln s!"[runLinter] {err}"; IO.Process.exit 2
  let cfg : LinterConfig := {
    cfg0 with
    jobs? := cfg0.jobs?.orElse fun _ => envJobs?
    batchSize? := cfg0.batchSize?.orElse fun _ => envBatch?
  }
  let allExactSpecs := !mods.isEmpty && mods.all fun s => s.trimAscii.toString.startsWith "+"
  let (groups, searchPathReady) ←
    if cfg.fastNoWorkspace || !mods.isEmpty then
      initLinterSearchPath
      match ← tryDetermineModulesToLintFast mods with
      | .ok gs => pure (gs, true)
      | .error reason =>
        IO.eprintln s!"[runLinter] --fast-no-workspace: {reason}; \
          falling back to Lake.loadWorkspace."
        pure (← determineModulesToLint mods, true)
    else pure (← determineModulesToLint mods, false)
  let failed ← runLinterOnGroups cfg groups searchPathReady allExactSpecs
  IO.Process.exit (if failed then 1 else 0)
