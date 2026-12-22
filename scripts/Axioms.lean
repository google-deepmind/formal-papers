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
# Shared declaration-ownership and axiom audits for Formal Papers & PaperLib

Audits `PaperLib` (default), `Papers` (`--root Papers`), or explicit built modules
(`--module <Mod>`) for duplicate declarations and transitive axiom compliance (`propext`,
`Classical.choice`, `Quot.sound`, plus kernel-verified `PaperLib.*` `.megatheoremAx` constants
gated by `@[megatheorem]`/`@[megatheorem_corollary]`).

When disjoint audited modules transitively import independently developed external upstream
dependencies that share an incompatible declaration name (e.g., two upstream packages extending
the same Mathlib namespace), `axioms` partitions the audited modules into minimal collision-free
groups using the compiled `.olean` import graph and audits every module in a collision-free kernel
`Environment` while preserving full cross-group duplicate-declaration and axiom checks. Collisions
involving any local/`PaperLib`/`Papers` module or occurring within a single audited module always
fail closed.
-/

open Lean

namespace AxiomAudit

/-- Format a millisecond duration concisely for stderr phase timing logs. -/
def fmtElapsedMs (ms : Nat) : String :=
  if ms < 1000 then s!"{ms}ms"
  else let c := (ms % 1000) / 10; s!"{ms / 1000}.{if c < 10 then s!"0{c}" else s!"{c}"}s"

/-- Emit a concise stderr timing log line and flush immediately for live CI logs. -/
def logPhase (msg : String) : IO Unit := do IO.eprintln s!"[axioms] {msg}"; (← IO.getStderr).flush

/-- Parallel worker count for pure CPU phases (shard dedup, fixed-point graph scans). -/
def cpuWorkerCount : Nat :=
  let hw := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  if hw == 0 then 8 else max 1 (min hw 64)

/-- Parallel worker count for `.olean` `mmap`/`munmap` I/O (capped to avoid kernel lock
contention and TLB shootdown overhead on high-core hosts). -/
def ioWorkerCount : Nat :=
  let hw := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  if hw == 0 then 8 else max 1 (min hw 16)

private def stridedSlices {α : Type} [Inhabited α] (wCount : Nat) (items : Array α) :
    Array (Array α) :=
  (Array.range wCount).map fun w => Id.run do
    let mut s : Array α := Array.mkEmpty ((items.size + wCount - 1) / wCount)
    let mut pos := w
    while pos < items.size do s := s.push items[pos]!; pos := pos + wCount
    return s

/-- Run pure worker tasks over strided slices of `items` using Lean's thread pool. -/
def runStridedPure {α β : Type} [Inhabited α] (maxWorkers : Nat) (items : Array α)
    (fn : Array α → β) : Array β :=
  if items.isEmpty then #[]
  else if items.size <= 4 || maxWorkers <= 1 then #[fn items]
  else ((stridedSlices (min maxWorkers items.size) items).map fun sl =>
    Task.spawn fun _ => fn sl).map (·.get)

/-- Run an `IO` worker over strided slices of `items` in parallel when `items.size > 4`. -/
def runStridedIO {α β : Type} [Inhabited α] (maxWorkers : Nat) (items : Array α)
    (fn : Array α → IO β) : IO (Array β) := do
  if items.isEmpty then return #[]
  if items.size <= 4 || maxWorkers <= 1 then return #[← fn items]
  let tasks ← (stridedSlices (min maxWorkers items.size) items).mapM fun sl => IO.asTask (fn sl)
  tasks.mapM fun t => match t.get with | .ok v => pure v | .error e => throw e

/-- Linear-ownership adjacency push (avoids quadratic copies in `Array (Array Nat)`). -/
@[inline] def pushAdj (adj : Array (Array Nat)) (k v : Nat) : Array (Array Nat) :=
  let a := adj[k]!
  let adj := adj.set! k #[]
  adj.set! k (a.push v)

/-- Deep-copy a `String` onto the standard heap so backing `CompactedRegion`s can be freed. -/
def detachString (s : String) : String := String.ofList s.toList

/-- Ensure a `Nat` is either a tagged scalar (`< 2^30`) or freshly allocated on the heap. -/
def detachNat (n : Nat) : Nat :=
  if n < 0x40000000 then n else (detachString (toString n)).toNat!

private inductive NameSeg | str (s : String) | num (k : Nat) deriving Inhabited

/-- Split a `Name` into root-to-leaf segments iteratively (stack-safe for arbitrary depth). -/
def nameSegsRev (n : Name) : Array NameSeg := Id.run do
  let mut segs : Array NameSeg := #[]
  let mut cur := n
  while !cur.isAnonymous do
    match cur with
    | .anonymous => break
    | .str p s => segs := segs.push (.str s); cur := p
    | .num p k => segs := segs.push (.num k); cur := p
  return segs

/-- Iteratively deep-copy a `Name` onto the standard heap (stack-safe for arbitrary depth). -/
def detachName (n : Name) : Name := Id.run do
  let segs := nameSegsRev n
  let mut out : Name := .anonymous
  let mut idx := segs.size
  while idx > 0 do
    idx := idx - 1
    match segs[idx]! with
    | .str s => out := .str out (detachString s)
    | .num k => out := .num out (detachNat k)
  return out

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
@[inline] def isAllowedAxiom (c : Name) : Bool :=
  c == ``propext || c == ``Classical.choice || c == ``Quot.sound

def declOwningMod (env : Environment) (declName : Name) : Name :=
  (env.getModuleIdxFor? declName).bind (env.allImportedModuleNames[·.toNat]?) |>.getD env.mainModule

/-- True iff `mod` is strictly under `PaperLib.*` (excluding root `PaperLib` and `Meta`). -/
def isAllowedMegatheoremMod (mod : Name) : Bool :=
  (`PaperLib).isPrefixOf mod && mod != `PaperLib && !(`PaperLib.Meta).isPrefixOf mod

/-- Return `some thmName` iff `axName` is a private `<thmName>.megatheoremAx` axiom in a
non-`Meta` `PaperLib.*` module paired with an identical `@[megatheorem]` theorem. -/
def megatheoremAxiomInfo? (env : Environment) (kenv : Kernel.Environment)
    (megaSet : Std.HashSet Name) (axName : Name) : Option Name := do
  guard (isPrivateName axName)
  let privEnv := env.setExporting false
  let .axiomInfo axVal ← kenv.find? axName | none
  let axMod := declOwningMod privEnv axName
  guard (isAllowedMegatheoremMod axMod)
  let .str thmName "megatheoremAx" ← privateToUserName? axName | none
  guard (axName == mkPrivateNameCore axMod (.str thmName "megatheoremAx"))
  let .thmInfo thmVal ← kenv.find? thmName | none
  guard (privEnv.getModuleIdxFor? thmName == privEnv.getModuleIdxFor? axName)
  guard (megaSet.contains thmName && thmVal.levelParams == axVal.levelParams &&
    thmVal.type == axVal.type)
  guard (thmVal.value == mkConst axName (axVal.levelParams.map mkLevelParam))
  return thmName

def pathToModule (p : System.FilePath) : Name :=
  (p.withExtension "").components.foldl Name.mkStr .anonymous

private partial def collectLeanModulesAux (dir : System.FilePath) (acc : Array Name) :
    IO (Array Name) := do
  let mut out := acc
  for entry in ← dir.readDir do
    if ← entry.path.isDir then out ← collectLeanModulesAux entry.path out
    else if entry.path.extension == some "lean" then out := out.push (pathToModule entry.path)
  return out

def collectLeanModules (dir : System.FilePath) : IO (Array Name) := do
  if !(← dir.pathExists) then return #[]
  let mut files : Array Name := #[]
  let mut subdirs : Array System.FilePath := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then subdirs := subdirs.push entry.path
    else if entry.path.extension == some "lean" then files := files.push (pathToModule entry.path)
  let parts ← runStridedIO ioWorkerCount subdirs fun slice => do
    let mut localAcc : Array Name := #[]
    for sd in slice do localAcc ← collectLeanModulesAux sd localAcc
    return localAcc
  return (parts.foldl (· ++ ·) files).qsort Name.lt

def auditedModules (roots : Array Name) : IO (Array Name) := do
  let mut acc := #[]
  for root in roots do
    let rootStr := root.toString
    let subMods ← collectLeanModules rootStr
    if root == `Papers && subMods.isEmpty then continue
    if ← (s!"{rootStr}.lean" : System.FilePath).pathExists then acc := acc.push root
    acc := acc ++ subMods
  return acc

def inAuditedTarget (roots explicitMods : Array Name) (mod : Name) : Bool :=
  (explicitMods ++ roots).any fun r => mod == r || r.isPrefixOf mod

private unsafe def pushCompoundChildren (stack : Array Expr) : Expr → Array Expr
  | .app f a => stack.push a |>.push f
  | .lam _ d b _ | .forallE _ d b _ => stack.push b |>.push d
  | .letE _ t v b _ => stack.push b |>.push v |>.push t
  | .mdata _ b | .proj _ _ b => stack.push b
  | _ => stack

/-- Iterative DAG traversal visiting every referenced constant in `e`, stopping early when
`onConst` returns `true`. -/
private unsafe def visitExprConstsM {m : Type → Type} [Monad m] (e : Expr)
    (onConst : Name → m Bool) : m Bool := do
  let mut visited : PtrSet Expr := mkPtrSet 16
  let mut stack : Array Expr := #[e]
  while !stack.isEmpty do
    let cur := stack.back!; stack := stack.pop
    match cur with
    | .const c _ => if ← onConst c then return true
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => pure ()
    | _ =>
      if visited.contains cur then continue
      visited := visited.insert cur
      if let .proj typeName _ _ := cur then if ← onConst typeName then return true
      stack := pushCompoundChildren stack cur
  return false

/-- Hot-path expression scan reusing a single per-module `PtrSet` and stack across declarations. -/
private unsafe def exprTouchesSetShared (e : Expr) (bad : Std.HashSet Name)
    (visited : PtrSet Expr) (stack : Array Expr) : Bool × PtrSet Expr × Array Expr := Id.run do
  let mut visited := visited
  let mut stack := stack.push e
  while !stack.isEmpty do
    let cur := stack.back!; stack := stack.pop
    match cur with
    | .const c _ => if bad.contains c then return (true, visited, #[])
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => pure ()
    | _ =>
      if visited.contains cur then continue
      visited := visited.insert cur
      if let .proj typeName _ _ := cur then
        if bad.contains typeName then return (true, visited, #[])
      stack := pushCompoundChildren stack cur
  return (false, visited, stack)

private structure LocalReachCtx where
  md       : ModuleData
  extBad   : Std.HashSet Name
  localIdx : Std.HashMap Name Nat

private structure LocalReachState where
  states       : Array UInt8
  cyclePending : Array Nat

private abbrev LocalReachM := ReaderT LocalReachCtx (StateM LocalReachState)

mutual
private unsafe def evalLocalExpr (e : Expr) : LocalReachM (Bool × Bool) := do
  let ctx ← read
  StateT.run (m := LocalReachM)
    (visitExprConstsM (m := StateT Bool LocalReachM) e fun c => do
      if ctx.extBad.contains c then return true
      if let some idx := ctx.localIdx[c]? then
        let (r, cyc) ← liftM (evalLocalConst idx)
        if cyc then set true
        return r
      return false) false

private unsafe def evalLocalConst (j : Nat) : LocalReachM (Bool × Bool) := do
  match (← get).states[j]! with
  | 2 => return (false, false)
  | 3 => return (true, false)
  | 1 => return (false, true)
  | _ => pure ()
  modify fun s => { s with states := s.states.set! j 1 }
  let ctx ← read
  let cname := ctx.md.constNames[j]!
  let (res, cyc) ← match ctx.md.constants[j]! with
    | .axiomInfo v =>
      if !isAllowedAxiom cname then pure (true, false) else evalLocalExpr v.type
    | .defnInfo v | .thmInfo v | .opaqueInfo v =>
      let (r1, c1) ← evalLocalExpr v.type
      if r1 then pure (true, false)
      else let (r2, c2) ← evalLocalExpr v.value; pure (r2, c1 || c2)
    | .ctorInfo v | .recInfo v => evalLocalExpr v.type
    | .inductInfo v =>
      let (r1, c1) ← evalLocalExpr v.type
      if r1 then pure (true, false)
      else
        let mut hitC := c1; let mut found := false
        for ctor in v.ctors do
          if ctx.extBad.contains ctor then found := true; break
          if let some idx := ctx.localIdx[ctor]? then
            let (rc, cc) ← evalLocalConst idx
            hitC := hitC || cc
            if rc then found := true; break
        pure (found, hitC)
    | .quotInfo _ => pure (false, false)
  if res then
    modify fun s => { s with states := s.states.set! j 3 }; return (true, false)
  else if !cyc then
    modify fun s => { s with states := s.states.set! j 2 }; return (false, false)
  else
    modify fun s => { s with cyclePending := s.cyclePending.push j }; return (false, true)
end

private unsafe def analyzeTaintedModule (md : ModuleData)
    (extBad : Std.HashSet Name) : Array Name := Id.run do
  let n := md.constants.size
  let mut localIdx : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity n
  for j in [:n] do localIdx := localIdx.insert md.constNames[j]! j
  let ctx : LocalReachCtx := { md, extBad, localIdx }
  let initSt : LocalReachState := { states := Array.replicate n 0, cyclePending := #[] }
  return (((do
    let mut out : Array Name := #[]
    for j in [:n] do
      let (res, _) ← evalLocalConst j
      let st ← get
      if !st.cyclePending.isEmpty then
        let pending := st.cyclePending; let mut states := st.states
        set ({ states := #[], cyclePending := #[] } : LocalReachState)
        if res then
          for p in pending do if states[p]! == 1 then states := states.set! p 0
        else
          for p in pending do states := states.set! p 2
        set ({ states, cyclePending := #[] } : LocalReachState)
      if res then out := out.push md.constNames[j]!
    return out).run ctx).run initSt).1

private unsafe def scanModuleForNewBad (md : ModuleData) (extBad : Std.HashSet Name)
    (triggerSet : Std.HashSet Name) : Array Name := Id.run do
  let mut visited : PtrSet Expr := mkPtrSet (md.constants.size * 4)
  let mut stack : Array Expr := Array.mkEmpty 64
  let mut touched := false
  for j in [:md.constants.size] do
    let cname := md.constNames[j]!
    if extBad.contains cname then continue
    let (directBad, exprs) : Bool × Array Expr := match md.constants[j]! with
      | .axiomInfo v => (!isAllowedAxiom cname, #[v.type])
      | .defnInfo v | .thmInfo v | .opaqueInfo v => (false, #[v.type, v.value])
      | .ctorInfo v | .recInfo v => (false, #[v.type])
      | .inductInfo v => (v.ctors.any (triggerSet.contains ·), #[v.type])
      | .quotInfo _ => (false, #[])
    if directBad then touched := true; break
    for e in exprs do
      let (r, v', s') := exprTouchesSetShared e triggerSet visited stack
      visited := v'; stack := s'
      if r then touched := true; break
    if touched then break
  if !touched then return #[]
  return (analyzeTaintedModule md extBad).filter (!extBad.contains ·)

/-- BFS over `revAdj` starting strictly from outgoing neighbors of `seeds`. -/
def reverseCone (numMods : Nat) (revAdj : Array (Array Nat)) (seeds : Array Nat) :
    Array Nat := Id.run do
  let mut seen := Array.replicate numMods false
  let mut q : Array Nat := #[]
  for sm in seeds do
    for nxt in revAdj[sm]! do
      if !seen[nxt]! then seen := seen.set! nxt true; q := q.push nxt
  let mut h := 0
  while h < q.size do
    let u := q[h]!; h := h + 1
    for nxt in revAdj[u]! do
      if !seen[nxt]! then seen := seen.set! nxt true; q := q.push nxt
  return q

/-- Compute a sound superset of all constants in `privEnv` that transitively reach any
non-foundational axiom, using a zero-barrier parallel reverse-cone fixed point over
compacted `ModuleData` (including bidirectional edges for cross-module subsumed constants). -/
unsafe def findNonPureFixedPoint (privEnv : Environment) : BaseIO (Std.HashSet Name) := do
  let modNames := privEnv.allImportedModuleNames
  let numMods := modNames.size
  let modData := privEnv.header.moduleData
  let mut nameToIdx : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity numMods
  for i in [:numMods] do nameToIdx := nameToIdx.insert modNames[i]! i
  let mut revAdj : Array (Array Nat) := Array.replicate numMods #[]
  let mut directAxMods : Array Nat := #[]
  let mut badSet : Std.HashSet Name := {}
  for i in [:numMods] do
    let md := modData[i]!
    for imp in md.imports do
      if let some depIdx := nameToIdx[imp.module]? then revAdj := pushAdj revAdj depIdx i
    let mut hasAx := false
    for j in [:md.constants.size] do
      let ci := md.constants[j]!
      if ci matches .axiomInfo _ then
        let cname := md.constNames[j]!
        if !isAllowedAxiom cname then hasAx := true; badSet := badSet.insert cname
      if ci matches .thmInfo _ | .axiomInfo _ then
        if let some owner := privEnv.getModuleIdxFor? md.constNames[j]! then
          let o := owner.toNat
          if o != i then revAdj := pushAdj (pushAdj revAdj o i) i o
    if hasAx then directAxMods := directAxMods.push i
  if directAxMods.isEmpty then return {}
  let mut seedMods := directAxMods
  for i in directAxMods do
    for c in analyzeTaintedModule modData[i]! badSet do badSet := badSet.insert c
  let mut triggerSet := badSet
  let numWorkers := min cpuWorkerCount 32
  while !seedMods.isEmpty do
    let queue := reverseCone numMods revAdj seedMods
    if queue.isEmpty then break
    let badSnap := badSet; let trigSnap := triggerSet
    let hitsArr := runStridedPure numWorkers queue fun qSlice =>
      qSlice.filterMap fun mIdx =>
        let newly := scanModuleForNewBad modData[mIdx]! badSnap trigSnap
        if newly.isEmpty then none else some (mIdx, newly)
    let mut nextSeeds : Array Nat := #[]
    let mut nextTrigger : Std.HashSet Name := {}
    for hits in hitsArr do
      for (mIdx, newly) in hits do
        nextSeeds := nextSeeds.push mIdx
        for c in newly do badSet := badSet.insert c; nextTrigger := nextTrigger.insert c
    seedMods := nextSeeds; triggerSet := nextTrigger
  return badSet

private structure NonFoundAxiomsCtx where
  kenv     : Kernel.Environment
  skipPure : Name → Bool

private structure NonFoundAxiomsState where
  seen   : Std.HashMap Name (Array Name) := {}
  axioms : Std.HashSet Name := {}

private abbrev NonFoundAxiomsM := ReaderT NonFoundAxiomsCtx (StateM NonFoundAxiomsState)

private unsafe def collectNonFoundShared (c : Name) : NonFoundAxiomsM Unit := do
  let ctx ← read
  if ctx.skipPure c then return
  if let some axs := (← get).seen[c]? then
    if !axs.isEmpty then modify fun st => { st with axioms := axs.foldl (·.insert ·) st.axioms }
    return
  let saved ← modifyGet fun st =>
    (st.axioms, { st with axioms := {}, seen := st.seen.insert c #[] })
  let visitExpr (e : Expr) : NonFoundAxiomsM Unit := do
    let _ ← visitExprConstsM e fun u => do
      if !ctx.skipPure u then collectNonFoundShared u
      return false
  match ctx.kenv.find? c with
  | some (.axiomInfo v) =>
    if !isAllowedAxiom c then modify fun st => { st with axioms := st.axioms.insert c }
    visitExpr v.type
  | some (.defnInfo v) | some (.thmInfo v) | some (.opaqueInfo v) =>
    visitExpr v.type; visitExpr v.value
  | some (.ctorInfo v) | some (.recInfo v) => visitExpr v.type
  | some (.inductInfo v) =>
    visitExpr v.type
    for ctor in v.ctors do if !ctx.skipPure ctor then collectNonFoundShared ctor
  | some (.quotInfo _) | none => pure ()
  let curAxs := (← get).axioms
  let result := if curAxs.isEmpty then #[] else curAxs.toArray.qsort Name.lt
  let nextAxs := if result.isEmpty then saved else result.foldl (·.insert ·) saved
  modify fun st => { seen := st.seen.insert c result, axioms := nextAxs }

/-- Collect exact transitive non-foundational axioms for `decls`, pruning pure constants. -/
unsafe def collectNonFoundAxiomsBatch (kenv : Kernel.Environment) (skipPure : Name → Bool)
    (decls : Array Name) (capHint : Nat := decls.size * 2 + 16) : Array (Name × Array Name) :=
  let go : NonFoundAxiomsM _ := decls.mapM fun d => do
    collectNonFoundShared d
    return (d, (← get).seen[d]?.getD #[])
  (go.run { kenv, skipPure }).run' { seen := Std.HashMap.emptyWithCapacity capHint }

private def isDigitsOnly (s : String) : Bool := !s.isEmpty && s.all Char.isDigit
private def matchCongrEqIdx? (s : String) : Option Nat :=
  (s.dropPrefix? Meta.Match.congrEqnThmSuffixBasePrefix).bind fun tail =>
    let t := tail.toString
    if !t.startsWith "0" && isDigitsOnly t then t.toNat? else none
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

/-- Look up a compiler matcher's `MatcherInfo` directly from its owning module's serialized
`Meta.Match.Extension` entries (safe under `importModules (loadExts := false)`). -/
private def lookupMatcherInfoNoExts? (privEnv : Environment) (cand : Name) :
    Option Meta.MatcherInfo :=
  match privEnv.getModuleIdxFor? cand with
  | some modIdx =>
    ((Meta.Match.Extension.extension.getModuleEntries privEnv modIdx).find? (·.name == cand)).map
      (·.info)
  | none => Meta.getMatcherInfoCore? privEnv cand

/-- True iff `n` is registered as a Lean compiler matcher in `Meta.Match.Extension` for `modIdx?`
(safe under `loadExts := false`). When `allowPublicUser` is true (only after stripping an outer
aux suffix such as `.splitter`/`.eq_1`), a private name may also match its same-module public
matcher. When `validIdx? = some k`, additionally requires `0 < k ∧ k ≤ info.numAlts`. -/
private def isMatcherInMod (privEnv : Environment) (declMod : Name)
    (modIdx? : Option ModuleIdx) (allowPublicUser : Bool) (n : Name)
    (validIdx? : Option Nat := none) : Bool :=
  let check (cand : Name) : Bool :=
    privEnv.getModuleIdxFor? cand == modIdx? &&
      (lookupMatcherInfoNoExts? privEnv cand).any fun info =>
        match validIdx? with | none => true | some k => 0 < k && k ≤ info.numAlts
  check n || (allowPublicUser && (privateToUserName? n).any fun u =>
    !isPrivateName u && n == mkPrivateNameCore declMod u && check u)

/-- True iff `n` is a `<matcher>.congr_eq_<k>` theorem (`1 ≤ k ≤ info.numAlts`) on a same-module
matcher registered in `Meta.Match.Extension`. -/
private def isMatcherCongrEqInMod (privEnv : Environment) (declMod : Name)
    (modIdx? : Option ModuleIdx) (n : Name) : Bool :=
  match n with
  | .str p s =>
    (matchCongrEqIdx? s).any fun k =>
      ((privEnv.find? n) matches some (.thmInfo _)) &&
        isMatcherInMod privEnv declMod modIdx? false p (validIdx? := some k)
  | _ => false

/-- `isReservedName` safe under `importModules (loadExts := false)`: Lean's `MatchEqs`
reserved-name predicates gate `<matcher>.congr_eq_<k>` (and matcher `splitter`) on `isMatcherCore`,
which reads `Meta.Match.Extension` state (empty when `loadExts := false`), so consult the owning
module's serialized `Meta.Match.Extension` entries directly and enforce `1 ≤ k ≤ numAlts` plus
theorem kind on `congr_eq_<k>`. -/
def isReservedNameNoExts (env : Environment) (n : Name) : Bool :=
  isReservedName env n || match n with
    | .str p s =>
      let privEnv := env.setExporting false
      match matchCongrEqIdx? s with
      | some k =>
        ((privEnv.find? n) matches some (.thmInfo _)) &&
          (lookupMatcherInfoNoExts? privEnv p).any fun info => 0 < k && k ≤ info.numAlts
      | none =>
        s == "splitter" &&
          (privateToUserName? p).any fun u => (lookupMatcherInfoNoExts? privEnv u).isSome
    | _ => false

private partial def stripCompilerAuxParent (privEnv : Environment) (declMod : Name)
    (modIdx? : Option ModuleIdx) (n : Name) : Option Name :=
  let rec go (cur : Name) (stripped : Bool) : Option Name :=
    match cur with
    | .str p s =>
      if isMatchAuxSegment s then
        if isMatcherInMod privEnv declMod modIdx? stripped cur then go p true
        else none
      else if let some k := matchCongrEqIdx? s then
        if isMatcherInMod privEnv declMod modIdx? stripped p (validIdx? := some k) then go p true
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

/-- Read serialized `TagAttribute` declaration names directly from `.olean` `ModuleData.entries`. -/
unsafe def collectTaggedDecls (env : Environment) (extName : Name) : Std.HashSet Name := Id.run do
  let mut out : Std.HashSet Name := {}
  for md in env.header.moduleData do
    for (ename, entries) in md.entries do
      if ename == extName then
        for entry in entries do out := out.insert (unsafeCast entry : Name)
  return out

private def hasNoDeclRange (privEnv : Environment) (decl : Name) : Bool :=
  (declRangeExt.find? privEnv decl).isNone &&
    (declRangeExt.find? (level := .server) privEnv decl).isNone

def hasAllowanceInSets (env : Environment) (megaSet corSet : Std.HashSet Name)
    (decl : Name) : Bool :=
  let privEnv := env.setExporting false
  let allowed (d : Name) := megaSet.contains d || corSet.contains d
  let declModIdx := privEnv.getModuleIdxFor? decl
  let declMod := declOwningMod privEnv decl
  let sameModAllowed (p : Name) :=
    privEnv.getModuleIdxFor? p == declModIdx && allowed p
  allowed decl ||
    (hasNoDeclRange privEnv decl &&
      (isCompilerAuxDeclName decl || isMatcherCongrEqInMod privEnv declMod declModIdx decl) &&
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

/-- Return `some iv` iff `ind` is a non-unsafe, non-builtin local inductive in `modIdx` with
`numCtors != 1` (both `0`-constructor empty inductives and `>= 2`-constructor inductives) whose
local, range-less `casesOn` matches `Lean.mkCasesOnImp` and eliminates into `Type`. -/
private def isLocalCtorIdxImplInd (privEnv : Environment) (kenv : Kernel.Environment)
    (modIdx : ModuleIdx) (ind : Name) : Option InductiveVal := do
  guard (privEnv.getModuleIdxFor? ind == some modIdx)
  let some (.inductInfo iv) := kenv.find? ind | none
  guard (!iv.isUnsafe && iv.numCtors != 1 && !Compiler.LCNF.isRuntimeBuiltinType ind)
  let casesOnName := mkCasesOnName ind
  guard (privEnv.getModuleIdxFor? casesOnName == some modIdx && hasNoDeclRange privEnv casesOnName)
  let some (.defnInfo coVal) := kenv.find? casesOnName | none
  guard (coVal.levelParams.length == iv.levelParams.length + 1 && coVal.all == [casesOnName])
  let .ok (.defnDecl expCo) := mkCasesOnImp kenv ind | none
  guard (coVal.levelParams == expCo.levelParams && coVal.type == expCo.type &&
    coVal.value == expCo.value && coVal.safety == expCo.safety && coVal.hints == expCo.hints)
  return iv

/-- Verify that `(ind.ctorIdx, ind.ctorIdx._impl)` in `modIdx` matches the exact kernel
definitions, `@[implemented_by]` binding, and range-less metadata emitted by `Lean.mkCtorIdx` /
`mkCtorIdxImpl` (public or private). -/
private def isCompilerCtorIdxPair (env : Environment) (kenv : Kernel.Environment)
    (modIdx : ModuleIdx) (ind : Name) : Bool := Id.run do
  let privEnv := env.setExporting false
  let some iv := isLocalCtorIdxImplInd privEnv kenv modIdx ind | return false
  let ctorIdxName := mkCtorIdxName ind
  let implName := Name.mkStr ctorIdxName "_impl"
  if privEnv.getModuleIdxFor? ctorIdxName != some modIdx ||
      privEnv.getModuleIdxFor? implName != some modIdx then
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
    (modIdx : ModuleIdx) : Name → Bool
  | .str (.str ind "ctorIdx") "_impl" => isCompilerCtorIdxPair env kenv modIdx ind
  | _ => false

def isCompilerCtorIdx (env : Environment) (kenv : Kernel.Environment)
    (modIdx : ModuleIdx) (n target : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" => target == .str n "_impl" && isCompilerCtorIdxPair env kenv modIdx ind
  | _ => false

private def foundationalBit (c : Name) : UInt8 :=
  if c == ``propext then 1 else if c == ``Classical.choice then 2
  else if c == ``Quot.sound then 4 else 0

private abbrev FoundationalMaskM := ReaderT Kernel.Environment (StateM (Std.HashMap Name UInt8))

mutual
private unsafe def exprFoundationalMask (e : Expr) (init : UInt8) : FoundationalMaskM UInt8 := do
  if init == 7 then return 7
  let (_, acc) ← StateT.run (m := FoundationalMaskM)
    (visitExprConstsM (m := StateT UInt8 FoundationalMaskM) e fun c => do
      let acc := (← get) ||| (← liftM (foundationalAxiomMask c))
      set acc
      return acc == 7) init
  return acc

/-- Memoized 3-bit mask of foundational axioms (`propext`, `Classical.choice`, `Quot.sound`)
transitively reached by `c`. -/
unsafe def foundationalAxiomMask (c : Name) : FoundationalMaskM UInt8 := do
  if let some res := (← get)[c]? then return res
  modify (·.insert c 0)
  let res ← match (← read).find? c with
    | some (.axiomInfo v) => exprFoundationalMask v.type (foundationalBit c)
    | some (.defnInfo v) | some (.thmInfo v) | some (.opaqueInfo v) =>
      exprFoundationalMask v.value (← exprFoundationalMask v.type 0)
    | some (.ctorInfo v) | some (.recInfo v) => exprFoundationalMask v.type 0
    | some (.inductInfo v) =>
      let mut acc ← exprFoundationalMask v.type 0
      for ctor in v.ctors do
        if acc == 7 then break
        acc := acc ||| (← foundationalAxiomMask ctor)
      pure acc
    | some (.quotInfo _) | none => pure 0
  modify (·.insert c res)
  return res
end

/-- Detached per-group audit output (safe to retain after `Environment.freeRegions`). -/
structure GroupAuditResult where
  envModCount       : Nat := 0
  auditedCount      : Nat := 0
  megaAxs           : Array String := #[]
  megaThms          : Array String := #[]
  stdMask           : UInt8 := 0
  messages          : Array String := #[]
  auditedMods       : Array Name := #[]
  explicitCrossDups : Array Name := #[]
  reservedCrossDups : Array Name := #[]

/-- Audit every declaration in modules satisfying `shouldAuditMod` inside `env`, returning only
heap-detached values so `env.freeRegions` can safely release compacted `.olean` memory afterward. -/
@[noinline] unsafe def auditGroupEnv (env : Environment) (explicitMods : Array Name)
    (shouldAuditMod : Name → Bool) (crossDupNames : Std.HashSet Name := {})
    (computeMask : Bool := true) (parallelThreshold : Nat := 4096) : BaseIO GroupAuditResult := do
  let privEnv := env.setExporting false
  let kenv := privEnv.checked.get
  let megaSet := collectTaggedDecls env `megatheorem
  let corSet := collectTaggedDecls env `megatheorem_corollary
  let modNames := env.allImportedModuleNames
  let shouldAuditIdx := modNames.map shouldAuditMod
  let mut candidates : Array Name := #[]
  let mut messages : Array String := #[]
  let mut auditedMods : Array Name := #[]
  for i in [:modNames.size] do
    if !shouldAuditIdx[i]! then continue
    let m := modNames[i]!
    auditedMods := auditedMods.push (detachName m)
    let isMetaMod := (`PaperLib.Meta).isPrefixOf m
    let allowMegaTag := isAllowedMegatheoremMod m
    let modIdx : ModuleIdx := i
    let modData := privEnv.header.moduleData[i]!
    let mut modHasExtern := false; let mut modHasImplBy := false; let mut modHasInit := false
    if !isMetaMod then
      let checkAllImports := !explicitMods.isEmpty || !(m == `PaperLib || (`PaperLib).isPrefixOf m)
      if modData.imports.any (fun imp => imp.importAll && (checkAllImports || imp.isExported)) then
        messages := messages.push s!"  {m} → `import all` is forbidden"
      if !(Compiler.CSimp.ext.ext.getModuleEntries privEnv modIdx).isEmpty then
        messages := messages.push s!"  {m} → `@[csimp]` is forbidden"
      modHasExtern := !(externAttr.ext.getModuleEntries privEnv modIdx).isEmpty
      modHasImplBy := !(Compiler.implementedByAttr.ext.getModuleEntries privEnv modIdx).isEmpty
      modHasInit := !(regularInitAttr.ext.getModuleEntries privEnv modIdx).isEmpty ||
        !(builtinInitAttr.ext.getModuleEntries privEnv modIdx).isEmpty
    for j in [:modData.constNames.size] do
      let declName := modData.constNames[j]!
      let isOwner := privEnv.getModuleIdxFor? declName == some modIdx
      if isOwner then
        if !allowMegaTag && (megaSet.contains declName || corSet.contains declName) then
          messages := messages.push
            s!"  {declName} ({m}) → forbidden `@[megatheorem]`/`@[megatheorem_corollary]` tag \
              outside non-`Meta` PaperLib.*"
        candidates := candidates.push declName
      if !isMetaMod then
        let ci? := if isOwner then modData.constants[j]? else kenv.find? declName
        if let some ci := ci? then
          if ci.isUnsafe && !isCompilerCtorIdxImpl privEnv kenv modIdx declName then
            messages := messages.push s!"  {declName} ({m}) → unsafe declaration is forbidden"
        if (modHasExtern || !isOwner) && isExtern privEnv declName then
          messages := messages.push s!"  {declName} ({m}) → `@[extern]` is forbidden"
        if modHasImplBy || !isOwner then
          if let some impl := Compiler.getImplementedBy? privEnv declName then
            if !isCompilerCtorIdx privEnv kenv modIdx declName impl then
              messages := messages.push s!"  {declName} ({m}) → `@[implemented_by]` is forbidden"
        if (modHasInit || !isOwner) &&
            (hasInitAttr privEnv declName || isIOUnitInitFn privEnv declName) then
          messages := messages.push s!"  {declName} ({m}) → `initialize`/`@[init]` is forbidden"
  let nonPureAxioms : Array (Name × Array Name) ←
    if candidates.size <= parallelThreshold then
      pure (collectNonFoundAxiomsBatch kenv (fun _ => false) candidates)
    else
      let badSet ← findNonPureFixedPoint privEnv
      let nonPure := if badSet.isEmpty then #[] else candidates.filter (badSet.contains ·)
      if nonPure.isEmpty then pure #[]
      else pure (collectNonFoundAxiomsBatch kenv (!badSet.contains ·) nonPure
        (min badSet.size (nonPure.size * 2 + 16)))
  let mut distinctMegaAxs : Std.HashSet Name := {}
  let mut distinctMegaThms : Std.HashSet Name := {}
  for (declName, extra) in nonPureAxioms do
    if extra.isEmpty then continue
    let declMod := declOwningMod privEnv declName
    let mut invalid : Array Name := #[]
    for ax in extra do
      if let some thmName := megatheoremAxiomInfo? env kenv megaSet ax then
        distinctMegaAxs := distinctMegaAxs.insert ax
        distinctMegaThms := distinctMegaThms.insert thmName
      else invalid := invalid.push ax
    if !invalid.isEmpty then
      messages := messages.push s!"  {declName} ({declMod}) → disallowed axiom(s) {invalid.toList}"
      continue
    let inPaperLib := declMod == `PaperLib || (`PaperLib).isPrefixOf declMod
    let isSelf := (kenv.find? declName matches some (.axiomInfo _)) &&
      (megatheoremAxiomInfo? env kenv megaSet declName).isSome
    if inPaperLib && !isSelf && !hasAllowanceInSets privEnv megaSet corSet declName then
      messages := messages.push
        s!"  {declName} ({declMod}) → megatheorem contagion without `@[megatheorem_corollary]`: \
          {extra.toList}"
  let stdMask : UInt8 :=
    if !computeMask || !messages.isEmpty then 0
    else ((do
      let mut acc : UInt8 := 0
      for d in candidates do
        if acc == 7 then break
        acc := acc ||| (← foundationalAxiomMask d)
      return acc).run kenv).run' {}
  let mut explicitCross : Std.HashSet Name := {}; let mut reservedCross : Array Name := #[]
  unless crossDupNames.isEmpty do
    for i in [:modNames.size] do for (name, _) in declRangeExt.getModuleEntries env i do
      if crossDupNames.contains name then explicitCross := explicitCross.insert (detachName name)
    for name in crossDupNames do
      if isReservedNameNoExts env name then reservedCross := reservedCross.push (detachName name)
  return {
    envModCount := modNames.size, auditedCount := candidates.size
    megaAxs := distinctMegaAxs.toArray.map (detachString ∘ toString)
    megaThms := distinctMegaThms.toArray.map (detachString ∘ toString)
    stdMask, messages := messages.map detachString, auditedMods
    explicitCrossDups := explicitCross.toArray, reservedCrossDups := reservedCross
  }

def buildUsedAxioms (stdMask : UInt8) (megaThms : Array String) (hasErrors : Bool) : Array String :=
  if hasErrors then #[]
  else
    let usedStd :=
      (allowedAxioms.filter fun a => (stdMask &&& foundationalBit a) != 0).toArray.map toString
    usedStd ++ megaThms.qsort (· < ·)

def report (label : String) (audited megaCount : Nat)
    (usedAxioms messages : Array String) : IO UInt32 := do
  if messages.isEmpty then
    IO.println s!"axioms: audited {audited} declaration(s) in [{label}]; \
      all within foundational axioms {allowedAxioms} + {megaCount} valid PaperLib megatheorem(s)."
    IO.println s!"axioms-used: {(toJson usedAxioms).compress}"; return 0
  IO.eprintln
    s!"axioms: {messages.size} declaration(s) in [{label}] violate axiom/megatheorem policy:"
  messages.forM IO.eprintln; IO.eprintln s!"foundational allowed: {allowedAxioms}"; return 1

end AxiomAudit

namespace DuplicateDeclarations

def check (env : Environment) (localModules : Std.HashSet Name) : IO UInt32 := do
  let modules := env.allImportedModuleNames
  let isLocalIdx := modules.map (localModules.contains ·)
  let mut localConstEst := 0
  for i in [:modules.size] do
    if isLocalIdx[i]! then
      localConstEst := localConstEst + env.header.moduleData[i]!.constNames.size
  let mut localNames : Std.HashSet Name := Std.HashSet.emptyWithCapacity localConstEst
  for i in [:modules.size] do
    if isLocalIdx[i]! then
      for name in env.header.moduleData[i]!.constNames do localNames := localNames.insert name
  let mut owners : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity localNames.size
  let mut collisions : Array (Name × Name × Name) := #[]
  let mut collisionNames : Std.HashSet Name := {}
  for i in [:modules.size] do
    let isLocI := isLocalIdx[i]!
    for name in env.header.moduleData[i]!.constNames do
      if !localNames.contains name then continue
      match owners.getThenInsertIfNew? name i with
      | (none, owners') => owners := owners'
      | (some prevIdx, owners') =>
        owners := owners'
        if prevIdx != i && (isLocI || isLocalIdx[prevIdx]!) then
          collisions := collisions.push (name, modules[prevIdx]!, modules[i]!)
          collisionNames := collisionNames.insert name
        if isLocI then owners := owners.insert name i
  let mut explicitNames : Std.HashSet Name := {}
  unless collisionNames.isEmpty do
    for i in [:modules.size] do for (name, _) in declRangeExt.getModuleEntries env i do
      if collisionNames.contains name then explicitNames := explicitNames.insert name
  let mut bad := 0
  for (name, prev, mod) in collisions do
    if explicitNames.contains name || !AxiomAudit.isReservedNameNoExts env name then
      IO.eprintln s!"duplicate-declarations: {name} is declared in both {prev} and {mod}"
      bad := bad + 1
  if bad != 0 then
    IO.eprintln "Keep one canonical declaration and import its module from the other files."
    return 1
  IO.println s!"duplicate-declarations: checked {localModules.size} local modules and \
    {modules.size - localModules.size} dependency modules; no duplicate declarations."
  return 0

end DuplicateDeclarations

namespace UpstreamPartition

/-- True iff `m` belongs to `localModules`, `PaperLib`, or `Papers`. Collisions involving any
owned module are never partitioned and always fail closed. -/
def isOwnedPkgMod (localModules : Std.HashSet Name) (m : Name) : Bool :=
  localModules.contains m ||
    m == `PaperLib || (`PaperLib).isPrefixOf m ||
    m == `Papers || (`Papers).isPrefixOf m

private unsafe def freeRegions (regions : Array CompactedRegion) : IO Unit := do
  for region in regions.reverse do region.free

private def resolveOLeanWithCache (sp : SearchPath)
    (cache : Std.HashMap Name System.FilePath) (mod : Name) :
    IO (System.FilePath × Std.HashMap Name System.FilePath) := do
  let pkg := mod.getRoot
  match cache[pkg]? with
  | some rootDir => return (modToFilePath rootDir mod "olean", cache)
  | none =>
    if let some rootDir ← sp.findRootWithExt "olean" mod then
      return (modToFilePath rootDir mod "olean", cache.insert pkg rootDir)
    let pkgPath := System.FilePath.mk <| pkg.toString (escape := false)
    throw <| IO.userError s!"unknown module prefix '{pkgPath}'\n\n\
      No directory '{pkgPath}' or file '{pkgPath}.olean' in the search path entries:\n\
      {"\n".intercalate <| sp.map (·.toString)}"

private unsafe def readModulePartsWithCache (sp : SearchPath)
    (cache : Std.HashMap Name System.FilePath) (mod : Name) :
    IO (ModuleData × Array CompactedRegion × Std.HashMap Name System.FilePath) := do
  let (mFile, cache) ← resolveOLeanWithCache sp cache mod
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {mod} does not exist"
  let (mainData, mainReg) ← CompactedRegion.read (α := ModuleData) mFile #[]
  if !mainData.isModule then return (mainData, #[mainReg], cache)
  let mut opened := #[mainReg]
  try
    let sFile := OLeanLevel.server.adjustFileName mFile
    let (_, serverReg) ← CompactedRegion.read (α := ModuleData) sFile #[mainReg]
    opened := opened.push serverReg
    let pFile := OLeanLevel.private.adjustFileName mFile
    let (privData, privReg) ← CompactedRegion.read (α := ModuleData) pFile #[mainReg, serverReg]
    return (privData, #[mainReg, serverReg, privReg], cache)
  catch e =>
    freeRegions opened
    throw e

private def numHashShards : Nat := 128
@[inline] private def shardOfHash (h : UInt64) : Nat := (((h >>> 32) ^^^ h) &&& 0x7F).toNat

@[inline] private def pushShardEntry (ba : ByteArray) (h : UInt64) (m : UInt32) : ByteArray :=
  ba.push h.toUInt8 |>.push (h >>> 8).toUInt8 |>.push (h >>> 16).toUInt8 |>.push (h >>> 24).toUInt8
    |>.push (h >>> 32).toUInt8 |>.push (h >>> 40).toUInt8 |>.push (h >>> 48).toUInt8
    |>.push (h >>> 56).toUInt8 |>.push m.toUInt8 |>.push (m >>> 8).toUInt8
    |>.push (m >>> 16).toUInt8 |>.push (m >>> 24).toUInt8

@[inline] private def readUInt64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  (ba.get! off).toUInt64 ||| ((ba.get! (off + 1)).toUInt64 <<< 8) |||
  ((ba.get! (off + 2)).toUInt64 <<< 16) ||| ((ba.get! (off + 3)).toUInt64 <<< 24) |||
  ((ba.get! (off + 4)).toUInt64 <<< 32) ||| ((ba.get! (off + 5)).toUInt64 <<< 40) |||
  ((ba.get! (off + 6)).toUInt64 <<< 48) ||| ((ba.get! (off + 7)).toUInt64 <<< 56)

@[inline] private def readUInt32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  (ba.get! off).toUInt32 ||| ((ba.get! (off + 1)).toUInt32 <<< 8) |||
  ((ba.get! (off + 2)).toUInt32 <<< 16) ||| ((ba.get! (off + 3)).toUInt32 <<< 24)

/-- Extract direct imports (detaching only unseen module names) and write O(1) `Name` hashes
of 100% of module constants into packed radix-sharded `ByteArray`s inside a `@[noinline]` frame
strictly before freeing `.olean` regions. -/
@[noinline] private def extractModuleScanSharded (modToIdx : Std.HashMap Name Nat)
    (modIdx : UInt32) (md : ModuleData) (shards : Array ByteArray) :
    BaseIO (Array Nat × Array Name × Nat × Array ByteArray) := do
  let mut existing := Array.mkEmpty md.imports.size
  let mut fresh : Array Name := #[]
  for imp in md.imports do
    if let some idx := modToIdx[imp.module]? then existing := existing.push idx
    else fresh := fresh.push (AxiomAudit.detachName imp.module)
  let mut s := shards
  for cname in md.constNames do
    let h := hash cname
    let sid := shardOfHash h
    let buf := s[sid]!
    s := s.set! sid ByteArray.empty
    s := s.set! sid (pushShardEntry buf h modIdx)
  return (existing, fresh, md.constNames.size, s)

structure ScanResult where
  allMods     : Array Name
  modToIdx    : Std.HashMap Name Nat
  importsOf   : Array (Array Nat)
  dupHashMods : Std.HashMap UInt64 (Array Nat)
  totalConsts : Nat
  waves       : Nat
  workers     : Nat

private structure WaveWorkerOut where
  edges      : Array (Nat × Array Nat × Array Name)
  constCount : Nat
  shards     : Array ByteArray

private unsafe def scanWaveSlice (sp : SearchPath) (modSnap : Std.HashMap Name Nat)
    (items : Array (Nat × Name)) : IO WaveWorkerOut := do
  let mut cache : Std.HashMap Name System.FilePath := {}
  let mut edges : Array (Nat × Array Nat × Array Name) := Array.mkEmpty items.size
  let mut shards : Array ByteArray := Array.replicate numHashShards ByteArray.empty
  let mut constCount := 0
  for (modIdx, mod) in items do
    let (md, regions, cache') ← readModulePartsWithCache sp cache mod; cache := cache'
    let (existing, fresh, cnt, shards') ← try
      extractModuleScanSharded modSnap modIdx.toUInt32 md shards
    finally freeRegions regions
    edges := edges.push (modIdx, existing, fresh); constCount := constCount + cnt; shards := shards'
  return { edges, constCount, shards }

private def dedupShardChunks (chunks : Array ByteArray) : Array (UInt64 × Array Nat) := Id.run do
  let mut totEntries := 0
  for ba in chunks do totEntries := totEntries + ba.size / 12
  if totEntries == 0 then return #[]
  let mut first : Std.HashMap UInt64 UInt32 := Std.HashMap.emptyWithCapacity totEntries
  let mut dups : Std.HashMap UInt64 (Array Nat) := {}
  for ba in chunks do
    let mut off := 0
    while off + 12 <= ba.size do
      let h := readUInt64LE ba off
      let m := readUInt32LE ba (off + 8)
      let (prev?, first') := first.getThenInsertIfNew? h m
      first := first'
      if let some prev := prev? then
        if prev != m then
          let mNat := m.toNat
          dups := dups.alter h fun
            | none => some #[prev.toNat, mNat]
            | some arr => some (if arr.back? == some mNat then arr else arr.push mNat)
      off := off + 12
  return dups.toArray

/-- Walk the full transitive `.olean` import graph starting from `roots` using parallel frontier
waves and radix-sharded exact hash deduplication (keeping only hashes declared by `>= 2`
distinct modules). -/
unsafe def scanImportGraph (roots : Array Name) : IO ScanResult := do
  let sp ← searchPathRef.get
  let mut allMods : Array Name := Array.mkEmpty roots.size
  let mut modToIdx : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity roots.size
  let mut importsOf : Array (Array Nat) := Array.mkEmpty roots.size
  for m in roots do
    if modToIdx[m]?.isNone then
      modToIdx := modToIdx.insert m allMods.size; allMods := allMods.push m
      importsOf := importsOf.push #[]
  let mut allShardChunks : Array (Array ByteArray) := Array.replicate numHashShards #[]
  let mut totalConsts := 0; let mut waves := 0; let mut waveStart := 0
  let maxIoWorkers := AxiomAudit.ioWorkerCount
  while waveStart < allMods.size do
    waves := waves + 1
    let waveEnd := allMods.size
    if waveEnd >= 0xFFFFFFFF then
      throw <| IO.userError s!"module count {waveEnd} exceeds 32-bit index bound"
    let modSnap := modToIdx
    let waveLen := waveEnd - waveStart
    let mut waveItems : Array (Nat × Name) := Array.mkEmpty waveLen
    for i in [waveStart:waveEnd] do waveItems := waveItems.push (i, allMods[i]!)
    let workerOuts ← AxiomAudit.runStridedIO maxIoWorkers waveItems (scanWaveSlice sp modSnap)
    let mut waveEdges : Array (Array Nat × Array Name) := Array.replicate waveLen (#[], #[])
    for out in workerOuts do
      totalConsts := totalConsts + out.constCount
      for (modIdx, existing, fresh) in out.edges do
        waveEdges := waveEdges.set! (modIdx - waveStart) (existing, fresh)
      for sid in [:numHashShards] do
        let ba := out.shards[sid]!
        if !ba.isEmpty then
          let arr := allShardChunks[sid]!
          allShardChunks := allShardChunks.set! sid #[]
          allShardChunks := allShardChunks.set! sid (arr.push ba)
    for off in [:waveLen] do
      let modIdx := waveStart + off
      let (existing, fresh) := waveEdges[off]!
      let mut impIdxs := existing
      for newMod in fresh do
        let idx ← match modToIdx[newMod]? with
          | some i => pure i
          | none =>
            let i := allMods.size
            allMods := allMods.push newMod; importsOf := importsOf.push #[]
            modToIdx := modToIdx.insert newMod i; pure i
        impIdxs := impIdxs.push idx
      importsOf := importsOf.set! modIdx impIdxs
    waveStart := waveEnd
  let nonEmptyShards := allShardChunks.filter (!·.isEmpty)
  let shardDups := AxiomAudit.runStridedPure (min AxiomAudit.cpuWorkerCount numHashShards)
    nonEmptyShards fun slice => slice.foldl (init := #[]) fun acc ch => acc ++ dedupShardChunks ch
  let mut dupHashMods : Std.HashMap UInt64 (Array Nat) := {}
  for arr in shardDups do for (h, mods) in arr do dupHashMods := dupHashMods.insert h mods
  return { allMods, modToIdx, importsOf, dupHashMods, totalConsts, waves, workers := maxIoWorkers }

private inductive SubsumptionResult | subsumed | collides | axiomPair

/-- Pre-warm `Lean.findOLean`'s global root cache with heap-allocated package names from every
entry in `searchPathRef` before any `withImportModules` call executes. -/
def warmFindOLeanCacheFromSearchPath : IO Unit := do
  let sp ← searchPathRef.get
  let mut warmed : Std.HashSet Name := {}
  for dir in sp do
    if !(← dir.isDir) then continue
    let entries ← try dir.readDir catch _ => pure #[]
    for entry in entries do
      let fname := entry.fileName
      if fname.startsWith "." then continue
      let pkg? ←
        if ← entry.path.isDir then pure (some (Name.mkSimple fname))
        else if entry.path.extension == some "olean" then
          pure (some (Name.mkSimple (System.FilePath.withExtension fname "").toString))
        else pure none
      if let some pkg := pkg? then
        if !warmed.contains pkg then
          warmed := warmed.insert pkg
          try let _ ← findOLean pkg catch _ => pure ()

/-- Belt-and-suspenders: warm `Lean.findOLean`'s global root cache with heap-detached root
package names for every module in `mods` strictly before any `withImportModules` call. -/
def warmFindOLeanCacheForMods (mods : Array Name) : IO Unit := do
  let mut warmed : Std.HashSet Name := {}
  for m in mods do
    let pkg := m.getRoot
    if !warmed.contains pkg then
      warmed := warmed.insert pkg
      let _ ← findOLean (AxiomAudit.detachName pkg)

/-- Prefix-free bijective unsigned LEB128 encoding for arbitrary `Nat` (incl. `> 2^63`). -/
private def pushNatVarint (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ba
  let mut v := n
  while v >= 0x80 do
    out := out.push (((v &&& 0x7F) ||| 0x80).toUInt8)
    v := v >>> 7
  return out.push v.toUInt8

private def pushInt (ba : ByteArray) : Int → ByteArray
  | .ofNat n => pushNatVarint (ba.push 0) n
  | .negSucc n => pushNatVarint (ba.push 1) n

@[inline] private def pushBool (ba : ByteArray) (b : Bool) : ByteArray :=
  ba.push (if b then 1 else 0)

@[inline] private def pushUInt32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push v.toUInt8 |>.push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8

private def pushString (ba : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  (pushNatVarint ba bytes.size).append bytes

/-- Iterative canonical bijective encoding of `Name` (handles arbitrary depth & big-int `.num`). -/
private def pushName (ba : ByteArray) (n : Name) : ByteArray := Id.run do
  let segs := AxiomAudit.nameSegsRev n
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

private def pushBinderInfo (ba : ByteArray) : BinderInfo → ByteArray
  | .default => ba.push 0 | .implicit => ba.push 1
  | .strictImplicit => ba.push 2 | .instImplicit => ba.push 3

private def pushReducibilityHints (ba : ByteArray) : ReducibilityHints → ByteArray
  | .opaque => ba.push 0 | .abbrev => ba.push 1 | .regular h => pushUInt32LE (ba.push 2) h

private def pushDefinitionSafety (ba : ByteArray) : DefinitionSafety → ByteArray
  | .«unsafe» => ba.push 0 | .safe => ba.push 1 | .«partial» => ba.push 2

private def pushQuotKind (ba : ByteArray) : QuotKind → ByteArray
  | .type => ba.push 0 | .ctor => ba.push 1 | .lift => ba.push 2 | .ind => ba.push 3

/-- Iterative canonical encoding of `Syntax` matching `Syntax.structEq` (ignores `SourceInfo` and
normalizes `Substring.Raw` slices via `repair.toString`). -/
private def pushSyntax (ba : ByteArray) (stx : Syntax) : ByteArray := Id.run do
  let mut out := ba
  let mut work : Array Syntax := #[stx]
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

private def pushDataValue (ba : ByteArray) : DataValue → ByteArray
  | .ofString s => pushString (ba.push 0) s
  | .ofBool b => pushBool (ba.push 1) b
  | .ofName n => pushName (ba.push 2) n
  | .ofNat n => pushNatVarint (ba.push 3) n
  | .ofInt i => pushInt (ba.push 4) i
  | .ofSyntax stx => pushSyntax (ba.push 5) stx

private def pushMData (ba : ByteArray) (m : MData) : ByteArray := Id.run do
  let mut out := pushNatVarint ba m.entries.length
  for (k, v) in m.entries do out := pushDataValue (pushName out k) v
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

private structure CanonSerState where
  lvl  : CanonTable := {}
  expr : CanonTable := {}

/-- Iterative post-order content-addressed canonical DAG serializer for `Level`. -/
private unsafe def internLevel (t : CanonTable) (root : Level) : Nat × CanonTable := Id.run do
  let mut t := t
  let mut work : Array (Bool × Level) := #[(false, root)]
  let mut vals : Array Nat := #[]
  while !work.isEmpty do
    let (done, u) := work.back!; work := work.pop
    let addr := ptrAddrUnsafe u
    if !done then
      if let some id := t.ptrs[addr]? then vals := vals.push id; continue
      match u with
      | .zero => let (id, t') := t.intern (ByteArray.mk #[0]) addr; t := t'; vals := vals.push id
      | .param n =>
        let (id, t') := t.intern (pushName (ByteArray.mk #[1]) n) addr
        t := t'; vals := vals.push id
      | .mvar mid =>
        let (id, t') := t.intern (pushName (ByteArray.mk #[2]) mid.name) addr
        t := t'; vals := vals.push id
      | .succ l => work := work.push (true, u) |>.push (false, l)
      | .max l1 l2 | .imax l1 l2 =>
        work := work.push (true, u) |>.push (false, l2) |>.push (false, l1)
    else
      let mut key := ByteArray.empty
      match u with
      | .succ _ =>
        let id1 := vals.back!; vals := vals.pop
        key := pushNatVarint (ByteArray.mk #[3]) id1
      | .max _ _ =>
        let id2 := vals.back!; vals := vals.pop; let id1 := vals.back!; vals := vals.pop
        key := pushNatVarint (pushNatVarint (ByteArray.mk #[4]) id1) id2
      | .imax _ _ =>
        let id2 := vals.back!; vals := vals.pop; let id1 := vals.back!; vals := vals.pop
        key := pushNatVarint (pushNatVarint (ByteArray.mk #[5]) id1) id2
      | _ => continue
      let (id, t') := t.intern key addr; t := t'; vals := vals.push id
  return (vals.back!, t)

/-- Iterative post-order content-addressed canonical DAG serializer for `Expr`.
When `alphaEqv = true`, matches `Expr.eqv` (`BEq Expr`, ignoring binder names/infos and `letE`
declName while preserving `nondep` and ordered `mdata`); when `false`, matches `Expr.equal`. -/
private unsafe def internExpr (st : CanonSerState) (root : Expr) (alphaEqv : Bool := true) :
    Nat × CanonSerState := Id.run do
  let mut lvl := st.lvl; let mut expr := st.expr
  let mut work : Array (Bool × Expr) := #[(false, root)]
  let mut vals : Array Nat := #[]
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
        let idA := vals.back!; vals := vals.pop; let idF := vals.back!; vals := vals.pop
        key := pushNatVarint (pushNatVarint (ByteArray.mk #[5]) idF) idA
      | .lam bn _ _ bi =>
        let idB := vals.back!; vals := vals.pop; let idT := vals.back!; vals := vals.pop
        let h := if alphaEqv then ByteArray.mk #[6]
          else pushBinderInfo (pushName (ByteArray.mk #[6]) bn) bi
        key := pushNatVarint (pushNatVarint h idT) idB
      | .forallE bn _ _ bi =>
        let idB := vals.back!; vals := vals.pop; let idT := vals.back!; vals := vals.pop
        let h := if alphaEqv then ByteArray.mk #[7]
          else pushBinderInfo (pushName (ByteArray.mk #[7]) bn) bi
        key := pushNatVarint (pushNatVarint h idT) idB
      | .letE dn _ _ _ nd =>
        let idB := vals.back!; vals := vals.pop; let idV := vals.back!; vals := vals.pop
        let idT := vals.back!; vals := vals.pop
        let h := if alphaEqv then pushBool (ByteArray.mk #[8]) nd
          else pushBool (pushName (ByteArray.mk #[8]) dn) nd
        key := pushNatVarint (pushNatVarint (pushNatVarint h idT) idV) idB
      | .mdata m _ =>
        let idX := vals.back!; vals := vals.pop
        key := pushNatVarint (pushMData (ByteArray.mk #[11]) m) idX
      | .proj s i _ =>
        let idX := vals.back!; vals := vals.pop
        key := pushNatVarint (pushNatVarint (pushName (ByteArray.mk #[12]) s) i) idX
      | _ => continue
      let (id, expr') := expr.intern key addr; expr := expr'; vals := vals.push id
  return (vals.back!, ⟨lvl, expr⟩)

/-- Canonical bijective `ByteArray` encoding of `(levelParams, type)` under `Expr.eqv`. -/
private unsafe def serializeSubsumptionHeader (levelParams : List Name) (ty : Expr) : ByteArray :=
  let (tyId, st) := internExpr {} ty (alphaEqv := true)
  let out := pushNameList ByteArray.empty levelParams
  let out := (pushNatVarint out st.lvl.count).append st.lvl.out
  let out := (pushNatVarint out st.expr.count).append st.expr.out
  pushNatVarint out tyId

/-- Canonical bijective `ByteArray` encoding of any `ConstantInfo` (all 8 constructors, including
`ReducibilityHints`, `DefinitionSafety`, `QuotKind`, `RecursorRule`, and `BinderInfo`). -/
unsafe def serializeConstantInfo (ci : ConstantInfo) (alphaEqv : Bool := true) :
    ByteArray := Id.run do
  let pushVal (tag : UInt8) (v : ConstantVal) (st : CanonSerState) : ByteArray × CanonSerState :=
    let (tyId, st) := internExpr st v.type alphaEqv
    (pushNatVarint (pushNameList (pushName (ByteArray.mk #[tag]) v.name) v.levelParams) tyId, st)
  let mut st : CanonSerState := {}
  let mut body := ByteArray.empty
  match ci with
  | .axiomInfo v =>
    let (o, st1) := pushVal 0 v.toConstantVal st; st := st1; body := pushBool o v.isUnsafe
  | .defnInfo v =>
    let (o, st1) := pushVal 1 v.toConstantVal st
    let (valId, st2) := internExpr st1 v.value alphaEqv; st := st2
    body := pushNameList (pushDefinitionSafety (pushReducibilityHints
      (pushNatVarint o valId) v.hints) v.safety) v.all
  | .thmInfo v =>
    let (o, st1) := pushVal 2 v.toConstantVal st
    let (valId, st2) := internExpr st1 v.value alphaEqv; st := st2
    body := pushNameList (pushNatVarint o valId) v.all
  | .opaqueInfo v =>
    let (o, st1) := pushVal 3 v.toConstantVal st
    let (valId, st2) := internExpr st1 v.value alphaEqv; st := st2
    body := pushNameList (pushBool (pushNatVarint o valId) v.isUnsafe) v.all
  | .quotInfo v =>
    let (o, st1) := pushVal 4 v.toConstantVal st; st := st1; body := pushQuotKind o v.kind
  | .inductInfo v =>
    let (o, st1) := pushVal 5 v.toConstantVal st; st := st1
    body := pushBool (pushBool (pushBool (pushNatVarint (pushNameList (pushNameList
      (pushNatVarint (pushNatVarint o v.numParams) v.numIndices) v.all) v.ctors)
      v.numNested) v.isRec) v.isUnsafe) v.isReflexive
  | .ctorInfo v =>
    let (o, st1) := pushVal 6 v.toConstantVal st; st := st1
    body := pushBool (pushNatVarint (pushNatVarint (pushNatVarint
      (pushName o v.induct) v.cidx) v.numParams) v.numFields) v.isUnsafe
  | .recInfo v =>
    let (o0, st0) := pushVal 7 v.toConstantVal st; st := st0
    let mut o := pushNatVarint (pushNatVarint (pushNatVarint (pushNatVarint (pushNatVarint
      (pushNameList o0 v.all) v.numParams) v.numIndices) v.numMotives) v.numMinors) v.rules.length
    for rule in v.rules do
      let (rhsId, st') := internExpr st rule.rhs alphaEqv; st := st'
      o := pushNatVarint (pushNatVarint (pushName o rule.ctor) rule.nfields) rhsId
    body := pushBool (pushBool o v.k) v.isUnsafe
  let out := (pushNatVarint ByteArray.empty st.lvl.count).append st.lvl.out
  return ((pushNatVarint out st.expr.count).append st.expr.out).append body

/-- Necessary syntactic condition for `Lean.subsumesInfo`'s `isPropCheap`. -/
private def canBePropCheap (ty : Expr) : Bool := Id.run do
  let mut cur := ty
  while cur.isForall do
    let .forallE (body := body) .. := cur | return false
    cur := body
  cur.getAppFn.isConst

private inductive ConstSigKind where
  | thm (allBytes : ByteArray) (allIsSelf : Bool)
  | ax (isUnsafe : Bool) (canBeProp : Bool)
  | other
  deriving BEq, Hashable, Inhabited

private structure SigClassKey where
  kind        : ConstSigKind
  headerHash  : UInt64
  headerBytes : ByteArray
  deriving BEq, Hashable, Inhabited

private structure SerializedConstSig where
  name     : Name
  classKey : SigClassKey
  modIdx   : Nat
  deriving Inhabited

/-- Exact mirror of `Lean.subsumesInfo` over canonical serialized constant signatures. -/
private def checkSigSubsumption (k1 k2 : SigClassKey) : SubsumptionResult :=
  if k1.headerHash != k2.headerHash || k1.headerBytes != k2.headerBytes then .collides
  else match k1.kind, k2.kind with
    | .thm all1 _, .thm all2 _ => if all1 == all2 then .subsumed else .collides
    | .thm _ true, .ax false _ => .subsumed
    | .ax false _, .thm _ true => .subsumed
    | .ax u1 cp1, .ax u2 cp2 => if u1 == u2 && cp1 && cp2 then .axiomPair else .collides
    | _, _ => .collides

/-- Extract pure `ByteArray`-serialized signatures for all constants in `md` whose `Name` hash is
in `dupHashSet`, strictly inside a `@[noinline]` frame before freeing `.olean` regions. Zero
`CompactedRegion` AST objects escape. -/
@[noinline] private unsafe def extractCandidateSigsFromMod (dupHashSet : Std.HashSet UInt64)
    (modIdx : Nat) (md : ModuleData) : BaseIO (Array SerializedConstSig) := do
  let mut out : Array SerializedConstSig := #[]
  let mut seenInMod : Std.HashSet Name := {}
  for i in [:md.constNames.size] do
    let cname := md.constNames[i]!
    if dupHashSet.contains (hash cname) then
      if let some (cinfo : ConstantInfo) := md.constants[i]? then
        let dName := AxiomAudit.detachName cname
        if seenInMod.contains dName then continue
        seenInMod := seenInMod.insert dName
        let classKey : SigClassKey := match cinfo with
          | .thmInfo tv =>
            let hb := serializeSubsumptionHeader tv.levelParams tv.type
            let allBytes := pushNameList ByteArray.empty tv.all
            { kind := .thm allBytes (tv.all == [tv.name])
              headerHash := hash hb, headerBytes := hb }
          | .axiomInfo av =>
            let hb := serializeSubsumptionHeader av.levelParams av.type
            { kind := .ax av.isUnsafe (canBePropCheap av.type)
              headerHash := hash hb, headerBytes := hb }
          | _ => { kind := .other, headerHash := 0, headerBytes := ByteArray.empty }
        out := out.push { name := dName, classKey, modIdx }
  return out

private unsafe def extractCandidateSlice (sp : SearchPath) (dupHashSet : Std.HashSet UInt64)
    (items : Array (Nat × Name)) : IO (Array SerializedConstSig) := do
  let mut cache : Std.HashMap Name System.FilePath := {}
  let mut out : Array SerializedConstSig := #[]
  for (modIdx, mod) in items do
    let (md, regions, cache') ← readModulePartsWithCache sp cache mod
    cache := cache'
    let sigs ← try extractCandidateSigsFromMod dupHashSet modIdx md finally freeRegions regions
    out := out ++ sigs
  return out

private unsafe def checkAxiomPairSubsumed (modA modB : Name) : IO Bool := do
  try
    withImportModules
      #[{ module := modA, importAll := true }, { module := modB, importAll := true }]
      {} (fun _ => pure true) (trustLevel := 1024)
  catch _ => pure false

structure ClassifiedCollisions where
  /-- Non-subsumed collisions strictly between external upstream dependency modules. -/
  upstreamConflicts : Array (Name × Nat × Nat)
  /-- Subsumed duplicates where at least one owner is in `localModules`. -/
  subsumedLocalDups : Array (Name × Name × Name)
  /-- Number of unique candidate modules opened once during collision classification. -/
  inspectedMods     : Nat

private structure ClassifyAcc where
  upstreamConflicts : Array (Name × Nat × Nat) := #[]
  seenConflictPairs : Std.HashSet (Nat × Nat) := {}
  axiomPairCache    : Std.HashMap (Nat × Nat) Bool := {}
  subsumedLocalDups : Array (Name × Name × Name) := #[]

private def recordSubsumedAcc (localModules : Std.HashSet Name) (cname modA modB : Name)
    (acc : ClassifyAcc) : ClassifyAcc :=
  if localModules.contains modA || localModules.contains modB then
    { acc with subsumedLocalDups := acc.subsumedLocalDups.push (cname, modA, modB) }
  else acc

private def recordConflictAcc (allMods : Array Name) (localModules : Std.HashSet Name)
    (cname : Name) (idxA idxB : Nat) (acc : ClassifyAcc) : IO ClassifyAcc := do
  let modA := allMods[idxA]!; let modB := allMods[idxB]!
  if isOwnedPkgMod localModules modA || isOwnedPkgMod localModules modB then
    throw <| IO.userError
      s!"import {modB} failed, environment already contains '{cname}' from {modA}"
  let pair := if idxA < idxB then (idxA, idxB) else (idxB, idxA)
  if acc.seenConflictPairs.contains pair then return acc
  return { acc with
    upstreamConflicts := acc.upstreamConflicts.push (cname, idxA, idxB)
    seenConflictPairs := acc.seenConflictPairs.insert pair
  }

private unsafe def recordAxiomPairAcc (allMods : Array Name) (localModules : Std.HashSet Name)
    (cname : Name) (idxA idxB : Nat) (acc : ClassifyAcc) : IO ClassifyAcc := do
  let modA := allMods[idxA]!; let modB := allMods[idxB]!
  let pair := if idxA < idxB then (idxA, idxB) else (idxB, idxA)
  let (ok, acc) ← match acc.axiomPairCache[pair]? with
    | some b => pure (b, acc)
    | none =>
      let b ← checkAxiomPairSubsumed modA modB
      pure (b, { acc with axiomPairCache := acc.axiomPairCache.insert pair b })
  if ok then return recordSubsumedAcc localModules cname modA modB acc
  recordConflictAcc allMods localModules cname idxA idxB acc

private unsafe def recordPairByStatus (allMods : Array Name) (localModules : Std.HashSet Name)
    (cname : Name) (idxA idxB : Nat) (status : SubsumptionResult)
    (acc : ClassifyAcc) : IO ClassifyAcc :=
  match status with
  | .subsumed => pure (recordSubsumedAcc localModules cname allMods[idxA]! allMods[idxB]! acc)
  | .collides => recordConflictAcc allMods localModules cname idxA idxB acc
  | .axiomPair => recordAxiomPairAcc allMods localModules cname idxA idxB acc

/-- Verify every hash-duplicate bucket on exact `Name` and canonical serialized signatures, reading
each candidate module at most once in parallel. Any non-subsumed collision touching `localModules`,
`PaperLib`, or `Papers` fails closed immediately. -/
unsafe def classifyCollisions (scan : ScanResult) (localModules : Std.HashSet Name) :
    IO ClassifiedCollisions := do
  if scan.dupHashMods.isEmpty then
    return { upstreamConflicts := #[], subsumedLocalDups := #[], inspectedMods := 0 }
  let sp ← searchPathRef.get
  let mut dupHashSet : Std.HashSet UInt64 := Std.HashSet.emptyWithCapacity scan.dupHashMods.size
  let mut modSeen : Array Bool := Array.replicate scan.allMods.size false
  let mut candMods : Array (Nat × Name) := #[]
  for (h, modIdxs) in scan.dupHashMods do
    dupHashSet := dupHashSet.insert h
    for idx in modIdxs do
      if !modSeen[idx]! then
        modSeen := modSeen.set! idx true; candMods := candMods.push (idx, scan.allMods[idx]!)
  let sigArrays ← AxiomAudit.runStridedIO AxiomAudit.ioWorkerCount candMods
    (extractCandidateSlice sp dupHashSet)
  let mut byName : Std.HashMap Name (Array SerializedConstSig) :=
    Std.HashMap.emptyWithCapacity scan.dupHashMods.size
  for sigs in sigArrays do
    for sig in sigs do
      byName := byName.alter sig.name fun
        | some arr => some (arr.push sig)
        | none => some #[sig]
  let sortedByName := byName.toArray.qsort fun a b => Name.lt a.1 b.1
  let mut acc : ClassifyAcc := {}
  for (cname, entries) in sortedByName do
    if entries.size < 2 then continue
    let entries := entries.qsort fun a b => a.modIdx < b.modIdx
    let mut classMap : Std.HashMap SigClassKey (Array Nat) := {}
    for e in entries do
      classMap := classMap.alter e.classKey fun
        | some mods => some (mods.push e.modIdx)
        | none => some #[e.modIdx]
    let classes := classMap.toArray.qsort fun a b => a.2[0]! < b.2[0]!
    for (k, mods) in classes do
      if mods.size < 2 then continue
      match k.kind with
      | .thm _ _ =>
        let mod0 := scan.allMods[mods[0]!]!
        for j in [1 : mods.size] do
          acc := recordSubsumedAcc localModules cname mod0 scan.allMods[mods[j]!]! acc
      | .other =>
        for i in [:mods.size] do for j in [i + 1 : mods.size] do
          acc ← recordConflictAcc scan.allMods localModules cname mods[i]! mods[j]! acc
      | .ax _ canBeProp =>
        let st := if canBeProp then SubsumptionResult.axiomPair else .collides
        for i in [:mods.size] do for j in [i + 1 : mods.size] do
          acc ← recordPairByStatus scan.allMods localModules cname mods[i]! mods[j]! st acc
    for ci in [:classes.size] do
      let (kA, modsA) := classes[ci]!
      for cj in [ci + 1 : classes.size] do
        let (kB, modsB) := classes[cj]!
        match checkSigSubsumption kA kB with
        | .subsumed =>
          let modA0 := scan.allMods[modsA[0]!]!; let modB0 := scan.allMods[modsB[0]!]!
          if localModules.contains modA0 then
            for idxB in modsB do
              acc := recordSubsumedAcc localModules cname modA0 scan.allMods[idxB]! acc
          else
            for idxA in modsA do
              acc := recordSubsumedAcc localModules cname scan.allMods[idxA]! modB0 acc
            for idxB in modsB do
              acc := recordSubsumedAcc localModules cname modA0 scan.allMods[idxB]! acc
        | st =>
          for idxA in modsA do for idxB in modsB do
            acc ← recordPairByStatus scan.allMods localModules cname idxA idxB st acc
  return { upstreamConflicts := acc.upstreamConflicts, subsumedLocalDups := acc.subsumedLocalDups,
           inspectedMods := candMods.size }

/-- Partition `roots` into minimal groups whose transitive dependency closures contain no pair from
`upstreamConflicts`, using single-pass O(V + E) topological reachability and DSATUR coloring.
Fails closed if any single root transitively reaches both sides of a colliding pair. -/
def partitionModules (scan : ScanResult) (roots : Array Name)
    (upstreamConflicts : Array (Name × Nat × Nat)) : IO (Array (Array Name)) := do
  if upstreamConflicts.isEmpty then return #[roots]
  let mut conflictModToBit : Std.HashMap Nat Nat := {}
  let mut conflictMods : Array Nat := #[]
  for (_, idxA, idxB) in upstreamConflicts do
    for idx in #[idxA, idxB] do
      if conflictModToBit[idx]?.isNone then
        conflictModToBit := conflictModToBit.insert idx conflictMods.size
        conflictMods := conflictMods.push idx
  let numMods := scan.allMods.size
  let mut revAdj : Array (Array Nat) := Array.replicate numMods #[]
  let mut outDeg : Array Nat := Array.mkEmpty numMods
  for u in [:numMods] do
    let imps := scan.importsOf[u]!
    outDeg := outDeg.push imps.size
    for v in imps do revAdj := AxiomAudit.pushAdj revAdj v u
  let mut reachMask : Array Nat := Array.replicate numMods 0
  for bitPos in [:conflictMods.size] do
    reachMask := reachMask.set! conflictMods[bitPos]! ((1 : Nat) <<< bitPos)
  let mut queue : Array Nat := Array.mkEmpty numMods
  for u in [:numMods] do if outDeg[u]! == 0 then queue := queue.push u
  let mut qHead := 0
  while qHead < queue.size do
    let v := queue[qHead]!; qHead := qHead + 1
    let rv := reachMask[v]!
    for u in revAdj[v]! do
      if rv != 0 then reachMask := reachMask.set! u (reachMask[u]! ||| rv)
      let deg := outDeg[u]! - 1
      outDeg := outDeg.set! u deg
      if deg == 0 then queue := queue.push u
  if queue.size < numMods then
    for bitPos in [:conflictMods.size] do
      let startIdx := conflictMods[bitPos]!; let bit := (1 : Nat) <<< bitPos
      reachMask := reachMask.set! startIdx (reachMask[startIdx]! ||| bit)
      for u in AxiomAudit.reverseCone numMods revAdj #[startIdx] do
        reachMask := reachMask.set! u (reachMask[u]! ||| bit)
  let conflictBitPairs := upstreamConflicts.map fun (declName, idxA, idxB) =>
    (declName, scan.allMods[idxA]!, scan.allMods[idxB]!,
      (1 : Nat) <<< conflictModToBit[idxA]!, (1 : Nat) <<< conflictModToBit[idxB]!)
  let mut maskBuckets : Std.HashMap Nat (Array Name) := {}
  for m in roots do
    let mask := reachMask[scan.modToIdx[m]!]!
    for (declName, modA, modB, bitA, bitB) in conflictBitPairs do
      if (mask &&& bitA) != 0 && (mask &&& bitB) != 0 then
        throw <| IO.userError
          s!"import {modB} failed, environment already contains '{declName}' from {modA}"
    maskBuckets := maskBuckets.alter mask fun
      | some arr => some (arr.push m)
      | none => some #[m]
  let hasConflict (mask : Nat) : Bool :=
    conflictBitPairs.any fun (_, _, _, bitA, bitB) =>
      (mask &&& bitA) != 0 && (mask &&& bitB) != 0
  let neutralMods := maskBuckets[0]?.getD #[]
  let mut nzBuckets : Array (Nat × Array Name) := #[]
  for (bm, bucket) in maskBuckets do
    if bm != 0 then nzBuckets := nzBuckets.push (bm, bucket)
  nzBuckets := nzBuckets.qsort fun a b => a.1 < b.1
  maskBuckets := {}
  if nzBuckets.isEmpty then return #[neutralMods]
  -- DSATUR coloring on distinct non-zero conflict masks (exact 2-coloring on bipartite graphs).
  let nV := nzBuckets.size
  let mut adj : Array (Array Nat) := Array.replicate nV #[]
  for i in [:nV] do
    let mI := nzBuckets[i]!.1
    for j in [i + 1 : nV] do
      if hasConflict (mI ||| nzBuckets[j]!.1) then
        adj := AxiomAudit.pushAdj (AxiomAudit.pushAdj adj i j) j i
  let mut colored := Array.replicate nV false
  let mut satMask := Array.replicate nV 0; let mut satCount := Array.replicate nV 0
  let mut groups : Array (Nat × Array Name) := #[]
  for _ in [:nV] do
    let mut best := 0; let mut hasBest := false
    for v in [:nV] do
      if colored[v]! then continue
      if !hasBest ||
          (if satCount[v]! != satCount[best]! then satCount[v]! > satCount[best]!
           else if adj[v]!.size != adj[best]!.size then adj[v]!.size > adj[best]!.size
           else nzBuckets[v]!.2.size > nzBuckets[best]!.2.size) then
        best := v; hasBest := true
    let (bm, bucket) := nzBuckets[best]!
    let mut chosen := groups.size
    for g in [:groups.size] do if !hasConflict (groups[g]!.1 ||| bm) then chosen := g; break
    if chosen == groups.size then groups := groups.push (bm, bucket)
    else groups := groups.modify chosen fun (gMask, gMods) => (gMask ||| bm, gMods ++ bucket)
    colored := colored.set! best true
    let colorBit := (1 : Nat) <<< chosen
    for nb in adj[best]! do
      if !colored[nb]! && (satMask[nb]! &&& colorBit) == 0 then
        satMask := satMask.set! nb (satMask[nb]! ||| colorBit)
        satCount := satCount.set! nb (satCount[nb]! + 1)
  if !neutralMods.isEmpty then
    let mut largestIdx := 0
    for g in [1 : groups.size] do
      if groups[g]!.2.size > groups[largestIdx]!.2.size then largestIdx := g
    groups := groups.modify largestIdx fun (gMask, gMods) => (gMask, neutralMods ++ gMods)
  return groups.map (·.2)

end UpstreamPartition

structure CliConfig where
  roots             : Array Name := #[]
  explicitModules   : Array Name := #[]
  parallelThreshold : Nat := 4096

private def usage : String :=
  "usage: axioms [--root <Lib>] [--module <Mod>] [--parallel-threshold <N>] [<Lib>...]"

private partial def parseArgs (args : List String) (cfg : CliConfig := {}) :
    Except String CliConfig :=
  match args with
  | [] =>
    .ok <| if cfg.roots.isEmpty && cfg.explicitModules.isEmpty then
        { cfg with roots := #[`PaperLib] }
      else cfg
  | "--root" :: r :: rest => parseArgs rest { cfg with roots := cfg.roots.push r.toName }
  | "--module" :: m :: rest =>
    parseArgs rest { cfg with explicitModules := cfg.explicitModules.push m.toName }
  | "--parallel-threshold" :: n :: rest =>
    match n.toNat? with
    | some v => parseArgs rest { cfg with parallelThreshold := v }
    | none => .error s!"invalid --parallel-threshold value: {n}"
  | arg :: rest =>
    if arg.startsWith "-" then .error s!"unknown flag: {arg}"
    else parseArgs rest { cfg with roots := cfg.roots.push arg.toName }

private def isEnvCollisionError (err : IO.Error) : Bool :=
  ((toString err).splitOn "environment already contains").length > 1

private def buildLocalModules (cfg : CliConfig) (modules allMods : Array Name) :
    Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := Std.HashSet.emptyWithCapacity modules.size
  for m in modules do s := s.insert m
  if !cfg.explicitModules.isEmpty then
    for m in allMods do
      if cfg.explicitModules.any fun em => m == em || em.isPrefixOf m then s := s.insert m
  return s

private unsafe def runSingleEnvAudit (cfg : CliConfig) (modules : Array Name)
    (label : String) : IO UInt32 := do
  let fmt := AxiomAudit.fmtElapsedMs
  let t0 ← IO.monoMsNow
  withImportModules (modules.map ({ module := ·, importAll := true })) {} (trustLevel := 1024)
      fun env => do
    let tImp ← IO.monoMsNow
    let localModules := buildLocalModules cfg modules env.allImportedModuleNames
    let status ← DuplicateDeclarations.check env localModules
    let tDup ← IO.monoMsNow
    if status != 0 then
      AxiomAudit.logPhase s!"audit single: {modules.size} root(s) failed dups in \
        {fmt (tDup - t0)} (import={fmt (tImp - t0)}, dups={fmt (tDup - tImp)})"
      return status
    let res ← AxiomAudit.auditGroupEnv env cfg.explicitModules
      (AxiomAudit.inAuditedTarget cfg.roots cfg.explicitModules)
      (parallelThreshold := cfg.parallelThreshold)
    let tAud ← IO.monoMsNow
    AxiomAudit.logPhase s!"audit single: {modules.size} root(s) ({res.envModCount} loaded, \
      {res.auditedCount} decl(s)) in {fmt (tAud - t0)} (import={fmt (tImp - t0)}, \
      dups={fmt (tDup - tImp)}, audit={fmt (tAud - tDup)})"
    let usedAxioms := AxiomAudit.buildUsedAxioms res.stdMask res.megaThms (!res.messages.isEmpty)
    AxiomAudit.report label res.auditedCount res.megaAxs.size usedAxioms res.messages

private unsafe def runPartitionedAudit (cfg : CliConfig) (modules : Array Name)
    (label : String) : IO UInt32 := do
  let fmt := AxiomAudit.fmtElapsedMs
  let tScan0 ← IO.monoMsNow
  let scan ← UpstreamPartition.scanImportGraph modules
  let tScan1 ← IO.monoMsNow
  AxiomAudit.logPhase s!"scan: {scan.allMods.size} module(s), {scan.totalConsts} const(s), \
    {scan.dupHashMods.size} dup-hash bucket(s) in {fmt (tScan1 - tScan0)} \
    ({scan.waves} wave(s), {scan.workers} worker(s))"
  -- Warm `Lean.findOLean` with heap-detached root names strictly BEFORE `classifyCollisions`,
  -- `runSingleEnvAudit`, or any partitioned `withImportModules` call.
  UpstreamPartition.warmFindOLeanCacheForMods scan.allMods
  let localModules := buildLocalModules cfg modules scan.allMods
  let tCol0 ← IO.monoMsNow
  let classified ← UpstreamPartition.classifyCollisions scan localModules
  let tCol1 ← IO.monoMsNow
  AxiomAudit.logPhase s!"conflicts: {classified.upstreamConflicts.size} upstream collision(s), \
    {classified.subsumedLocalDups.size} subsumed local dup(s) across {classified.inspectedMods} \
    candidate module(s) in {fmt (tCol1 - tCol0)}"
  let tPart0 ← IO.monoMsNow
  let groups ← UpstreamPartition.partitionModules scan modules classified.upstreamConflicts
  let tPart1 ← IO.monoMsNow
  let groupSizes := ", ".intercalate (groups.toList.map fun g => toString g.size)
  AxiomAudit.logPhase s!"partition: {modules.size} root(s) -> {groups.size} group(s) \
    (sizes=[{groupSizes}]) in {fmt (tPart1 - tPart0)}"
  if groups.size <= 1 then return ← runSingleEnvAudit cfg modules label
  let allRootSet :=
    modules.foldl (init := Std.HashSet.emptyWithCapacity modules.size) (·.insert ·)
  let crossDupNames := classified.subsumedLocalDups.foldl
    (init := Std.HashSet.emptyWithCapacity classified.subsumedLocalDups.size)
    fun s (n, _, _) => s.insert n
  let mut alreadyAudited : Std.HashSet Name := Std.HashSet.emptyWithCapacity modules.size
  let mut totalAudited : Nat := 0; let mut combinedStdMask : UInt8 := 0
  let mut allMegaAxs : Std.HashSet String := {}; let mut allMegaThms : Std.HashSet String := {}
  let mut allMessages : Array String := #[]
  let mut explicitCross : Std.HashSet Name := {}; let mut reservedCross : Std.HashSet Name := {}
  for gIdx in [:groups.size] do
    let groupMods := groups[gIdx]!
    let groupSet :=
      groupMods.foldl (init := Std.HashSet.emptyWithCapacity groupMods.size) (·.insert ·)
    let auditedSoFar := alreadyAudited
    let shouldAudit (m : Name) : Bool :=
      !auditedSoFar.contains m && (groupSet.contains m ||
        (AxiomAudit.inAuditedTarget cfg.roots cfg.explicitModules m && !allRootSet.contains m))
    let tG0 ← IO.monoMsNow
    let (res, tImp) ← withImportModules (groupMods.map ({ module := ·, importAll := true })) {}
        (trustLevel := 1024) fun env => do
      let tImp ← IO.monoMsNow
      let r ← AxiomAudit.auditGroupEnv env cfg.explicitModules shouldAudit crossDupNames
        (computeMask := allMessages.isEmpty && combinedStdMask != 7)
        (parallelThreshold := cfg.parallelThreshold)
      return (r, tImp)
    let tG1 ← IO.monoMsNow
    AxiomAudit.logPhase s!"audit group {gIdx + 1}/{groups.size}: {groupMods.size} root(s) \
      ({res.envModCount} loaded, {res.auditedCount} decl(s)) in {fmt (tG1 - tG0)} \
      (import={fmt (tImp - tG0)}, audit={fmt (tG1 - tImp)})"
    totalAudited := totalAudited + res.auditedCount
    allMegaAxs := res.megaAxs.foldl (·.insert ·) allMegaAxs
    allMegaThms := res.megaThms.foldl (·.insert ·) allMegaThms
    combinedStdMask := combinedStdMask ||| res.stdMask
    allMessages := allMessages ++ res.messages
    alreadyAudited := res.auditedMods.foldl (·.insert ·) alreadyAudited
    explicitCross := res.explicitCrossDups.foldl (·.insert ·) explicitCross
    reservedCross := res.reservedCrossDups.foldl (·.insert ·) reservedCross
  let mut badDups := 0
  for (name, prev, mod) in classified.subsumedLocalDups do
    if explicitCross.contains name || !reservedCross.contains name then
      IO.eprintln s!"duplicate-declarations: {name} is declared in both {prev} and {mod}"
      badDups := badDups + 1
  if badDups != 0 then
    IO.eprintln "Keep one canonical declaration and import its module from the other files."
    return 1
  let depCount := scan.allMods.size - localModules.size
  IO.println s!"duplicate-declarations: checked {localModules.size} local modules and \
    {depCount} dependency modules; no duplicate declarations."
  IO.println s!"axioms: partitioned {modules.size} module(s) into {groups.size} collision-free \
    group(s) across {classified.upstreamConflicts.size} upstream dependency collision(s)."
  let usedAxioms :=
    AxiomAudit.buildUsedAxioms combinedStdMask allMegaThms.toArray (!allMessages.isEmpty)
  AxiomAudit.report label totalAudited allMegaAxs.size usedAxioms allMessages

private def fastSingleEnvThreshold : Nat := 64

unsafe def main (args : List String) : IO UInt32 := do
  if args.any fun a => a == "-h" || a == "--help" then IO.println usage; return 0
  let cfg ← match parseArgs args with
    | .ok v => pure v | .error err => IO.eprintln s!"axioms: {err}\n{usage}"; return 2
  try
    let tDisc0 ← IO.monoMsNow
    initSearchPath (← findSysroot)
    UpstreamPartition.warmFindOLeanCacheFromSearchPath
    let mut modules : Array Name := #[]
    let mut seen : Std.HashSet Name := {}
    for m in (← AxiomAudit.auditedModules cfg.roots) ++ cfg.explicitModules do
      if !seen.contains m then seen := seen.insert m; modules := modules.push m
    if modules.isEmpty then
      throw <| IO.userError
        s!"no modules found for roots={cfg.roots.toList} modules={cfg.explicitModules.toList}"
    let tDisc1 ← IO.monoMsNow
    AxiomAudit.logPhase
      s!"discover: {modules.size} root module(s) in {AxiomAudit.fmtElapsedMs (tDisc1 - tDisc0)}"
    let label := ", ".intercalate ((cfg.roots ++ cfg.explicitModules).toList.map toString)
    if modules.size <= 1 then return ← runSingleEnvAudit cfg modules label
    if modules.size <= fastSingleEnvThreshold then
      try return ← runSingleEnvAudit cfg modules label
      catch e =>
        if isEnvCollisionError e then return ← runPartitionedAudit cfg modules label
        throw e
    return ← runPartitionedAudit cfg modules label
  catch e => IO.eprintln s!"axioms: {e}"; return 1
