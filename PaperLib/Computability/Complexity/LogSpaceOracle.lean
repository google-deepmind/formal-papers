module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Logspace Oracle Turing Machines, `L^{Mod_k L}`, and Promise Logspace

This module formalizes deterministic logarithmic-space multi-tape oracle Turing machines (`L^B`),
the modular-counting oracle class `L^{Mod_k L}`, and their promise-problem lifts (`PromiseL` and
`PromiseL^{Mod_k L}`) on deterministic, oracle, and counting multi-tape Turing machines under
standard Lean axioms.

## Main definitions

* `PaperLib.Computability.stepOracle`, `PaperLib.Computability.runOracle`,
  `PaperLib.Computability.spaceOracle`: deterministic single-channel oracle machine step, iterated
  run, and work-tape cell count on `OracleTM k State`.
* `PaperLib.Computability.DecidesInLogSpaceWithOracle`: certification that a finite-control
  deterministic multi-tape oracle machine decides a language `A` relative to oracle `B` within
  logarithmic workspace `c * (Nat.log2 (enc a).length + 1)`.
* `PaperLib.Computability.LWithOracle`: the relativized deterministic logspace class `L^B`.
* `PaperLib.Computability.LWithModLOracle`: languages decidable in deterministic logspace with
  access to an oracle in `ModL k encBits`.
* `PaperLib.Computability.PromiseL`, `PaperLib.Computability.PromiseLWithModLOracle`: lifts of `L`
  and `L^{Mod_k L}` to `LogPromiseProblem` via `logPromiseClass`.

## Main results

* `PaperLib.Computability.L_subset_LWithOracle`: `LogSpaceClass enc ⊆ LWithOracle B enc` for
  every oracle `B`.
* `PaperLib.Computability.oracle_mem_LWithOracle`: `B ∈ LWithOracle B encBits` via a zero-workspace
  input-copying query machine.
* `PaperLib.Computability.compl_mem_LWithOracle`: `LWithOracle B` is closed under complement.
* `PaperLib.Computability.L_subset_LWithModLOracle`:
  `LogSpaceClass enc ⊆ LWithModLOracle k enc` for every `k`.
* `PaperLib.Computability.ModL_subset_LWithModLOracle`:
  `ModL k encBits ⊆ LWithModLOracle k encBits`.
* `PaperLib.Computability.mem_PromiseL_iff`: Goldreich's `SolvedBy` characterization of `PromiseL`.
* `PaperLib.Computability.PromiseL_subset_PromiseLWithModLOracle`,
  `PaperLib.Computability.PromiseL_subset_PromiseP`: promise-class inclusions
  `PromiseL ⊆ PromiseL^{Mod_k L}` and `PromiseL ⊆ LogPromiseP`.

## References

* G. Buntrock, C. Damm, U. Hertrampf, and C. Meinel, "Structure and importance of logspace-MOD
  class", *Mathematical Systems Theory* **25** (1992), no. 3, 223-237, `doi:10.1007/BF01374526`.
* W. L. Ruzzo, J. Simon, and M. Tompa, "Space-bounded hierarchies and probabilistic computations",
  *Journal of Computer and System Sciences* **28** (1984), no. 2, 216-230,
  `doi:10.1016/0022-0000(84)90066-7`.
* O. Goldreich, "On promise problems: a survey", in *Theoretical Computer Science: Essays in
  Memory of Shimon Even*, Lecture Notes in Computer Science, vol. 3895, Springer, 2006, 254-290,
  `doi:10.1007/11685654_10`.
-/

public section

namespace PaperLib

namespace Computability

section BaseMachine

/-- Head movement direction on a Turing machine tape. -/
inductive OracleTapeDir where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer displacement of a tape head movement direction. -/
@[expose] def OracleTapeDir.toInt : OracleTapeDir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Clamped movement on a read-only input tape of length `n` with sentinels `0` and `n + 1`. -/
@[expose] def moveInputPos {n : ℕ} (pos : Fin (n + 2)) : OracleTapeDir → Fin (n + 2)
  | .stay => pos
  | .right => if h : pos.val < n + 1 then ⟨pos.val + 1, by omega⟩ else pos
  | .left => if h : 0 < pos.val then ⟨pos.val - 1, by omega⟩ else pos

/-- Clamped movement on a nonnegative answer-tape position. -/
@[expose] def moveNatPos (pos : ℕ) : OracleTapeDir → ℕ
  | .stay => pos
  | .right => pos + 1
  | .left => pos - 1

/-- Instantaneous tape configuration of a `k`-work-tape Turing machine on binary input `input`. -/
structure BaseCfg (k : ℕ) (State : Type*) (input : List Bool) where
  /-- Current control state (`none` when halted). -/
  state : Option State
  /-- Head position on the read-only input tape (`1 .. input.length` are input cells). -/
  inputPos : Fin (input.length + 2)
  /-- Bi-infinite work-tape contents (`none` is blank). -/
  workTapes : Fin k → ℤ → Option Bool
  /-- Work-tape head positions. -/
  workTapePos : Fin k → ℤ
  /-- Write-only output tape contents. -/
  output : List Bool

/-- Initial tape configuration starting at state `q₀` with input head at cell `1`. -/
@[expose] def BaseCfg.init {k : ℕ} {State : Type*} (q₀ : State) (input : List Bool) :
    BaseCfg k State input where
  state := some q₀
  inputPos := ⟨1, by omega⟩
  workTapes _ _ := none
  workTapePos _ := 0
  output := []

/-- Symbol scanned on the read-only input tape (`none` at sentinels `0` and `input.length + 1`). -/
@[expose] def BaseCfg.inputSymbol {k : ℕ} {State : Type*} {input : List Bool}
    (cfg : BaseCfg k State input) : Option Bool :=
  if 1 ≤ cfg.inputPos.val then
    if h : cfg.inputPos.val - 1 < input.length then some input[cfg.inputPos.val - 1] else none
  else none

/-- Symbols currently scanned on each of the `k` work tapes. -/
@[expose] def BaseCfg.workTapeSymbols {k : ℕ} {State : Type*} {input : List Bool}
    (cfg : BaseCfg k State input) : Fin k → Option Bool :=
  fun i ↦ cfg.workTapes i (cfg.workTapePos i)

/-- Single-step tape action of a `k`-work-tape Turing machine. -/
structure BaseAction (k : ℕ) (State : Type*) where
  /-- Input head movement direction. -/
  inputMove : OracleTapeDir
  /-- Symbol written on each work tape. -/
  workWrite : Fin k → Option Bool
  /-- Movement direction on each work tape. -/
  workMove : Fin k → OracleTapeDir
  /-- Optional bit appended to the write-only output tape. -/
  output : Option Bool
  /-- Next control state (`none` halts). -/
  nextState : Option State

/-- Apply a `BaseAction` to a tape configuration. -/
@[expose] def BaseAction.apply {k : ℕ} {State : Type*} {input : List Bool}
    (act : BaseAction k State) (cfg : BaseCfg k State input) : BaseCfg k State input where
  state := act.nextState
  inputPos := moveInputPos cfg.inputPos act.inputMove
  workTapes i z := if z = cfg.workTapePos i then act.workWrite i else cfg.workTapes i z
  workTapePos i := cfg.workTapePos i + (act.workMove i).toInt
  output := cfg.output ++ act.output.toList

/-- Deterministic `k`-work-tape Turing machine. -/
structure DetTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  q₀ : State
  /-- Deterministic transition function. -/
  tr : State → Option Bool → (Fin k → Option Bool) → BaseAction k State

/-- One deterministic step of `M : DetTM k State` (halted configurations are fixed points). -/
@[expose] def DetTM.stepCfg {k : ℕ} {State : Type*} (M : DetTM k State) {input : List Bool}
    (cfg : BaseCfg k State input) : BaseCfg k State input :=
  match cfg.state with
  | none => cfg
  | some q => (M.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg

/-- Configuration of `M : DetTM k State` on `input` after `n` steps. -/
@[expose] def DetTM.run {k : ℕ} {State : Type*} (M : DetTM k State) (input : List Bool) (n : ℕ) :
    BaseCfg k State input :=
  (M.stepCfg)^[n] (BaseCfg.init M.q₀ input)

/-- Number of distinct work-tape cells visited during the first `t` steps of `M`. -/
def DetTM.space {k : ℕ} {State : Type*} (M : DetTM k State) (input : List Bool) (t : ℕ) : ℕ :=
  ∑ i : Fin k, ((Finset.range (t + 1)).image fun n ↦ (M.run input n).workTapePos i).card

/-- Function computability in deterministic logarithmic space (and polynomial time). -/
@[expose] def ComputableInLogSpace {α β : Type} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : DetTM k State) (c : ℕ) (p : Polynomial ℕ),
    ∀ a : α,
      (∃ u ≤ p.eval (encIn a).length,
        (M.run (encIn a) u).state = none ∧ (M.run (encIn a) u).output = encOut (f a)) ∧
      ∀ t : ℕ, M.space (encIn a) t ≤ c * (Nat.log2 (encIn a).length + 1)

/-- Deterministic logarithmic space (`L`) relative to binary encoding `enc`. -/
@[expose] def LogSpaceClass {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f : α → Bool, ComputableInLogSpace f enc encBool ∧ ∀ a, a ∈ A ↔ f a = true}

/-- Deterministic polynomial time (`P`) on `DetTM` relative to binary encoding `enc`. -/
@[expose] def PolyTimeClass {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (f : α → Bool) (k : ℕ) (State : Type) (_ : Finite State) (M : DetTM k State)
      (p : Polynomial ℕ),
    (∀ a, a ∈ A ↔ f a = true) ∧
    ∀ a : α, ∃ u ≤ p.eval (enc a).length,
      (M.run (enc a) u).state = none ∧ (M.run (enc a) u).output = encBool (f a)}

/-- Every deterministic logspace language lies in deterministic polynomial time. -/
theorem L_subset_P {α : Type} {enc : α ↪ List Bool} :
    LogSpaceClass enc ⊆ PolyTimeClass enc := by
  rintro A ⟨f, ⟨k, State, hFin, M, _, p, hM⟩, hA⟩
  exact ⟨f, k, State, hFin, M, p, hA, fun a ↦ (hM a).1⟩

private def negateOutputDetTM {k : ℕ} {State : Type*} (M : DetTM k State) : DetTM k State where
  q₀ := M.q₀
  tr q inp work :=
    let act := M.tr q inp work
    { act with output := act.output.map Bool.not }

private lemma run_negateOutputDetTM {k : ℕ} {State : Type*} (M : DetTM k State)
    (input : List Bool) (n : ℕ) :
    ((negateOutputDetTM M).run input n).state = (M.run input n).state ∧
    ((negateOutputDetTM M).run input n).inputPos = (M.run input n).inputPos ∧
    ((negateOutputDetTM M).run input n).workTapes = (M.run input n).workTapes ∧
    ((negateOutputDetTM M).run input n).workTapePos = (M.run input n).workTapePos ∧
    ((negateOutputDetTM M).run input n).output = ((M.run input n).output).map Bool.not := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hst, hpos, hwt, hwpos, hout⟩ := ih
    simp only [DetTM.run, Function.iterate_succ_apply'] at hst hpos hwt hwpos hout ⊢
    change ((negateOutputDetTM M).stepCfg^[n] (BaseCfg.init M.q₀ input)).state = _ at hst
    change ((negateOutputDetTM M).stepCfg^[n] (BaseCfg.init M.q₀ input)).inputPos = _ at hpos
    change ((negateOutputDetTM M).stepCfg^[n] (BaseCfg.init M.q₀ input)).workTapes = _ at hwt
    change ((negateOutputDetTM M).stepCfg^[n] (BaseCfg.init M.q₀ input)).workTapePos = _ at hwpos
    change ((negateOutputDetTM M).stepCfg^[n] (BaseCfg.init M.q₀ input)).output = _ at hout
    cases hs : ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).state with
    | none =>
      have hs' : (((negateOutputDetTM M).stepCfg)^[n]
          (BaseCfg.init M.q₀ input)).state = none := hst.trans hs
      have hstep_l : (negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input)) =
          ((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input) := by
        simp only [DetTM.stepCfg, hs']
      have hstep_r : M.stepCfg ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)) =
          (M.stepCfg)^[n] (BaseCfg.init M.q₀ input) := by
        simp only [DetTM.stepCfg, hs]
      change ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).state = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).inputPos = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).workTapes = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).workTapePos = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).output = _
      rw [hstep_l, hstep_r]
      exact ⟨hst, hpos, hwt, hwpos, hout⟩
    | some q =>
      have hs' : (((negateOutputDetTM M).stepCfg)^[n]
          (BaseCfg.init M.q₀ input)).state = some q := hst.trans hs
      have hinp : (((negateOutputDetTM M).stepCfg)^[n]
          (BaseCfg.init M.q₀ input)).inputSymbol =
          ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).inputSymbol := by
        simp [BaseCfg.inputSymbol, hpos]
      have hws : (((negateOutputDetTM M).stepCfg)^[n]
          (BaseCfg.init M.q₀ input)).workTapeSymbols =
          ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).workTapeSymbols := by
        ext i; simp [BaseCfg.workTapeSymbols, hwt, hwpos]
      have hstep_l : (negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input)) =
          (let act := M.tr q ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).inputSymbol
            ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).workTapeSymbols
           { act with output := act.output.map Bool.not }.apply
            (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))) := by
        rw [DetTM.stepCfg, hs', hinp, hws]; rfl
      have hstep_r : M.stepCfg ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)) =
          (M.tr q ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).inputSymbol
            ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).workTapeSymbols).apply
            ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)) := by
        simp only [DetTM.stepCfg, hs]
      change ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).state = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).inputPos = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).workTapes = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).workTapePos = _ ∧
        ((negateOutputDetTM M).stepCfg
          (((negateOutputDetTM M).stepCfg)^[n] (BaseCfg.init M.q₀ input))).output = _
      rw [hstep_l, hstep_r]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [BaseAction.apply, hpos]
      · ext i z; simp [BaseAction.apply, hwt, hwpos]
      · ext i; simp [BaseAction.apply, hwpos]
      · dsimp only [BaseAction.apply]
        rw [hout, List.map_append]
        cases (M.tr q ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).inputSymbol
          ((M.stepCfg)^[n] (BaseCfg.init M.q₀ input)).workTapeSymbols).output <;> rfl

/-- Deterministic logspace is closed under complement. -/
theorem compl_mem_L {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ LogSpaceClass enc) : Aᶜ ∈ LogSpaceClass enc := by
  obtain ⟨f, ⟨k, State, hFin, M, c, p, hM⟩, hfA⟩ := hA
  refine ⟨fun a ↦ !(f a), ⟨k, State, hFin, negateOutputDetTM M, c, p, fun a ↦ ?_⟩, fun a ↦ by
    simp [hfA a]⟩
  obtain ⟨⟨u, hu_le, hu_halt, hu_out⟩, hspace⟩ := hM a
  have hneg := run_negateOutputDetTM M (enc a) u
  refine ⟨⟨u, hu_le, hneg.1.trans hu_halt, ?_⟩, fun t ↦ ?_⟩
  · rw [hneg.2.2.2.2, hu_out]; rfl
  · have hsp : (negateOutputDetTM M).space (enc a) t = M.space (enc a) t := by
      unfold DetTM.space
      congr 1; funext i; congr 1; congr 1; funext n
      exact congrFun (run_negateOutputDetTM M (enc a) n).2.2.2.1 i
    rw [hsp]
    exact hspace t

/-- Nondeterministic counting `k`-work-tape Turing machine. -/
structure CountingTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  q₀ : State
  /-- Finite list of nondeterministic transitions. -/
  tr : State → Option Bool → (Fin k → Option Bool) → List (BaseAction k State)

/-- Number of halting accepting branches (`output = [true]`) within `t` steps from `cfg`. -/
@[expose] def CountingTM.branchAccepts {k : ℕ} {State : Type*} (M : CountingTM k State)
    {input : List Bool} : ℕ → BaseCfg k State input → ℕ
  | 0, cfg => if cfg.state.isNone && decide (cfg.output = [true]) then 1 else 0
  | t + 1, cfg =>
    match cfg.state with
    | none => if decide (cfg.output = [true]) then 1 else 0
    | some q =>
      ((M.tr q cfg.inputSymbol cfg.workTapeSymbols).map fun act ↦
        M.branchAccepts t (act.apply cfg)).sum

/-- All branches from `cfg` halt within `t` steps and stay within work-tape radius `S`. -/
@[expose] def CountingTM.Bounded {k : ℕ} {State : Type*} (M : CountingTM k State)
    {input : List Bool} (S : ℕ) : ℕ → BaseCfg k State input → Prop
  | 0, cfg => cfg.state = none ∧ ∀ i : Fin k, Int.natAbs (cfg.workTapePos i) ≤ S
  | t + 1, cfg =>
    (∀ i : Fin k, Int.natAbs (cfg.workTapePos i) ≤ S) ∧
    match cfg.state with
    | none => True
    | some q => ∀ act ∈ M.tr q cfg.inputSymbol cfg.workTapeSymbols,
        M.Bounded S t (act.apply cfg)

/-- Counting logspace class `#L`: functions counting accepting paths of a logspace `CountingTM`. -/
@[expose] def SharpL {α : Type} (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {g | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CountingTM k State)
      (c : ℕ) (p : Polynomial ℕ),
    ∀ a : α,
      let S := c * (Nat.log2 (enc a).length + 1)
      let T := p.eval (enc a).length
      M.Bounded S T (BaseCfg.init M.q₀ (enc a)) ∧
      g a = M.branchAccepts T (BaseCfg.init M.q₀ (enc a))}

/-- Modular counting logspace class `Mod_k L`: languages where a `#L` count is nonzero mod `k`. -/
@[expose] def ModL (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ g ∈ SharpL enc, ∀ a : α, a ∈ A ↔ g a % k ≠ 0}

end BaseMachine

section OracleMachine

variable {k : ℕ} {State : Type*}

/-- Single-channel oracle action: either perform a tape step (writing optionally to the query
buffer and moving the answer-tape head) or invoke the oracle and transition to `next`. -/
inductive OracleAction (k : ℕ) (State : Type*) where
  | step (act : BaseAction k State) (qSym : Option Bool) (aMove : OracleTapeDir)
  | query (next : State)

/-- Single-channel deterministic `k`-work-tape oracle Turing machine. -/
structure OracleTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  initial : State
  /-- Transition function reading input symbol, work symbols, and scanned answer-tape symbol. -/
  tr : State → Option Bool → (Fin k → Option Bool) → Option Bool → OracleAction k State

/-- Full configuration of a single-channel oracle Turing machine on `input`. -/
structure OracleConfig (k : ℕ) (State : Type*) (input : List Bool) where
  /-- Underlying input/work/output tape configuration. -/
  tapes : BaseCfg k State input
  /-- Write-only oracle query buffer. -/
  queryBuffer : List Bool
  /-- Read-only oracle answer tape. -/
  answerTape : List Bool
  /-- Head position on the answer tape. -/
  answerPos : ℕ

/-- Initial oracle machine configuration. -/
@[expose] def OracleTM.initialConfig (M : OracleTM k State) (input : List Bool) :
    OracleConfig k State input where
  tapes := BaseCfg.init M.initial input
  queryBuffer := []
  answerTape := []
  answerPos := 0

/-- Symbol currently scanned on the oracle answer tape. -/
@[expose] def OracleConfig.answerSymbol {input : List Bool}
    (cfg : OracleConfig k State input) : Option Bool :=
  cfg.answerTape[cfg.answerPos]?

/-- Apply a non-query step action to an `OracleConfig`. -/
@[expose] def OracleConfig.step {input : List Bool} (cfg : OracleConfig k State input)
    (act : BaseAction k State) (qSym : Option Bool) (aMove : OracleTapeDir) :
    OracleConfig k State input where
  tapes := act.apply cfg.tapes
  queryBuffer := cfg.queryBuffer ++ qSym.toList
  answerTape := cfg.answerTape
  answerPos := moveNatPos cfg.answerPos aMove

/-- Receive an oracle reply on the answer tape, clearing the query buffer and resetting
`answerPos := 0`. -/
@[expose] def OracleConfig.receive {input : List Bool} (cfg : OracleConfig k State input)
    (next : State) (reply : List Bool) : OracleConfig k State input where
  tapes := { cfg.tapes with state := some next }
  queryBuffer := []
  answerTape := reply
  answerPos := 0

/-- One deterministic transition of a single-channel multi-tape oracle Turing machine `M` against
an oracle language `B : Set (List Bool)`. Halted configurations are fixed points; `.query next`
submits the current write-only query buffer, installs the 1-bit reply `[decide (buf ∈ B)]` on the
answer tape at position `0`, clears the query buffer, and moves to `some next`. -/
noncomputable def stepOracle (M : OracleTM k State) (B : Set (List Bool)) (input : List Bool)
    (cfg : OracleConfig k State input) : OracleConfig k State input :=
  match cfg.tapes.state with
  | none => cfg
  | some state =>
    match M.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbol with
    | .step action symbol move => cfg.step action symbol move
    | .query next =>
      cfg.receive next [@decide (cfg.queryBuffer ∈ B) (Classical.propDecidable _)]

/-- Configuration of `M` against oracle `B` on `input` after `n` deterministic steps. -/
noncomputable def runOracle (M : OracleTM k State) (B : Set (List Bool)) (input : List Bool)
    (n : ℕ) : OracleConfig k State input :=
  (stepOracle M B input)^[n] (M.initialConfig input)

@[simp]
theorem runOracle_zero (M : OracleTM k State) (B : Set (List Bool)) (input : List Bool) :
    runOracle M B input 0 = M.initialConfig input := by
  unfold runOracle
  rfl

theorem runOracle_succ (M : OracleTM k State) (B : Set (List Bool)) (input : List Bool) (n : ℕ) :
    runOracle M B input (n + 1) = stepOracle M B input (runOracle M B input n) :=
  Function.iterate_succ_apply' _ _ _

private theorem stepOracle_of_none {M : OracleTM k State} {B : Set (List Bool)}
    {input : List Bool} {cfg : OracleConfig k State input} (h : cfg.tapes.state = none) :
    stepOracle M B input cfg = cfg := by
  simp [stepOracle, h]

private theorem stepOracle_of_state {M : OracleTM k State} {B : Set (List Bool)}
    {input : List Bool} {cfg : OracleConfig k State input} {q : State}
    (hq : cfg.tapes.state = some q) :
    stepOracle M B input cfg =
      match M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbol with
      | .step action symbol move => cfg.step action symbol move
      | .query next =>
        cfg.receive next [@decide (cfg.queryBuffer ∈ B) (Classical.propDecidable _)] := by
  simp [stepOracle, hq]

/-- Halted oracle configurations remain unchanged under further steps. -/
theorem runOracle_add_of_halted {M : OracleTM k State} {B : Set (List Bool)}
    {input : List Bool} {u : ℕ} (h : (runOracle M B input u).tapes.state = none) (m : ℕ) :
    runOracle M B input (u + m) = runOracle M B input u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, runOracle_succ, ih, stepOracle, h]

/-- Number of distinct work-tape cells visited across all work tapes during the first `t` steps of
`M` against oracle `B` on `input`. In accordance with the Ruzzo-Simon-Tompa / Buntrock et al.
unobstructed logspace oracle model, the read-only input tape, write-only output tape, write-only
query buffer, and read-only answer tape are not charged to work-tape space. -/
noncomputable def spaceOracle (M : OracleTM k State) (B : Set (List Bool)) (input : List Bool)
    (t : ℕ) : ℕ :=
  ∑ i : Fin k,
    ((Finset.range (t + 1)).image fun n ↦ (runOracle M B input n).tapes.workTapePos i).card

/-- A machine with zero work tapes (`k = 0`) visits zero work-tape cells on every prefix. -/
@[simp]
theorem spaceOracle_zero_tapes {State : Type*} (M : OracleTM 0 State)
    (B : Set (List Bool)) (input : List Bool) (t : ℕ) :
    spaceOracle M B input t = 0 := by
  simp [spaceOracle]

/-- A finite-state deterministic multi-tape oracle machine `M` **decides `A` in logarithmic space
relative to `B`** when there is a constant `c` such that on every encoded instance `enc a`, `M`
halts with output `[decide (a ∈ A)]` and every prefix of its execution visits at most
`c * (Nat.log2 (enc a).length + 1)` work-tape cells. -/
@[expose]
def DecidesInLogSpaceWithOracle {α : Type*} (M : OracleTM k State)
    (B : Set (List Bool)) (enc : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ c : ℕ, ∀ a : α,
    (∃ u : ℕ, (runOracle M B (enc a) u).tapes.state = none ∧
      (runOracle M B (enc a) u).tapes.output = [@decide (a ∈ A) (Classical.propDecidable _)]) ∧
    ∀ t : ℕ, spaceOracle M B (enc a) t ≤ c * (Nat.log2 (enc a).length + 1)

/-- The relativized deterministic logarithmic-space class `L^B`: problems decided by a finite-state
deterministic multi-tape oracle Turing machine in logarithmic workspace relative to `B`. -/
@[expose]
def LWithOracle {α : Type} (B : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : OracleTM k State),
    DecidesInLogSpaceWithOracle M B enc A}

/-- Embed an ordinary deterministic `DetTM` into a single-channel oracle machine that never
queries the oracle. -/
def liftTM (tm : DetTM k State) : OracleTM k State where
  initial := tm.q₀
  tr state sym work _ := .step (tm.tr state sym work) none .stay

private theorem runOracle_liftTM_tapes (tm : DetTM k State) (B : Set (List Bool))
    (input : List Bool) (n : ℕ) :
    (runOracle (liftTM tm) B input n).tapes = tm.run input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runOracle_succ]
    simp only [DetTM.run, Function.iterate_succ_apply'] at ih ⊢
    cases hs : (runOracle (liftTM tm) B input n).tapes.state with
    | none =>
      have hs' : ((tm.stepCfg)^[n] (BaseCfg.init tm.q₀ input)).state = none := ih ▸ hs
      rw [stepOracle_of_none hs, ih]
      simp [DetTM.stepCfg, hs']
    | some q =>
      have hs' : ((tm.stepCfg)^[n] (BaseCfg.init tm.q₀ input)).state = some q := ih ▸ hs
      rw [stepOracle_of_state hs]
      change ((tm.tr q (runOracle (liftTM tm) B input n).tapes.inputSymbol
        (runOracle (liftTM tm) B input n).tapes.workTapeSymbols).apply
        (runOracle (liftTM tm) B input n).tapes) = _
      rw [ih]
      simp [DetTM.stepCfg, hs']

private theorem spaceOracle_liftTM_eq (tm : DetTM k State) (B : Set (List Bool))
    (input : List Bool) (t : ℕ) :
    spaceOracle (liftTM tm) B input t = tm.space input t := by
  unfold spaceOracle DetTM.space
  congr 1; funext i; congr 1; congr 1; funext n
  rw [runOracle_liftTM_tapes]

/-- **Deterministic logspace is contained in `L^B`** for every oracle language `B`. -/
theorem L_subset_LWithOracle {α : Type} (B : Set (List Bool)) (enc : α ↪ List Bool) :
    LogSpaceClass enc ⊆ LWithOracle B enc := by
  classical
  rintro A ⟨f, ⟨k, State, hFin, tm, c, _, htm⟩, hA⟩
  refine ⟨k, State, hFin, liftTM tm, c, fun a ↦ ?_⟩
  obtain ⟨⟨u, _, hu_halt, hu_out⟩, hspace⟩ := htm a
  refine ⟨⟨u, ?_, ?_⟩, fun t ↦ ?_⟩
  · rw [runOracle_liftTM_tapes]; exact hu_halt
  · rw [runOracle_liftTM_tapes, hu_out]
    have hdec : f a = @decide (a ∈ A) (Classical.propDecidable _) := by
      by_cases ha : a ∈ A
      · simp [ha, (hA a).mp ha]
      · have hf : f a = false := by
          cases hfa : f a
          · rfl
          · exact (ha ((hA a).mpr hfa)).elim
        simp [ha, hf]
    exact congrArg (fun b ↦ [b]) hdec
  · rw [spaceOracle_liftTM_eq]; exact hspace t

/-- Zero-workspace oracle machine (`Bool` state: `false` = copy input to query buffer, `true` =
emit 1-bit oracle reply and halt) that forwards `input` directly to the oracle. -/
private def oracleForwardMachine : OracleTM 0 Bool where
  initial := false
  tr state inputSym _ ansSym :=
    match state, inputSym with
    | false, some b =>
      .step ⟨.right, Fin.elim0, Fin.elim0, none, some false⟩ (some b) .stay
    | false, none =>
      .query true
    | true, _ =>
      .step ⟨.stay, Fin.elim0, Fin.elim0, some (ansSym.getD false), none⟩ none .stay

private theorem runOracle_oracleForwardMachine_copy (B : Set (List Bool)) (input : List Bool) :
    ∀ j ≤ input.length,
      (runOracle oracleForwardMachine B input j).tapes.state = some false ∧
      (runOracle oracleForwardMachine B input j).tapes.inputPos.val = 1 + j ∧
      (runOracle oracleForwardMachine B input j).tapes.output = [] ∧
      (runOracle oracleForwardMachine B input j).queryBuffer = input.take j := by
  intro j hj
  induction j with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨hst, hpos, hout, hbuf⟩ := ih (Nat.le_of_succ_le hj)
    have hlt : j < input.length := hj
    have hsym : (runOracle oracleForwardMachine B input j).tapes.inputSymbol = some input[j] := by
      unfold BaseCfg.inputSymbol
      have h1 : 1 ≤ (runOracle oracleForwardMachine B input j).tapes.inputPos.val := by omega
      have h2 : (runOracle oracleForwardMachine B input j).tapes.inputPos.val - 1 < input.length :=
        by omega
      simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
      have hidx : (runOracle oracleForwardMachine B input j).tapes.inputPos.val - 1 = j := by omega
      simp [hidx]
    rw [runOracle_succ, stepOracle_of_state hst, hsym]
    have htr : oracleForwardMachine.tr false (some input[j])
        (runOracle oracleForwardMachine B input j).tapes.workTapeSymbols
        (runOracle oracleForwardMachine B input j).answerSymbol =
        .step ⟨.right, Fin.elim0, Fin.elim0, none, some false⟩ (some input[j]) .stay := rfl
    rw [htr]
    dsimp only [OracleConfig.step, BaseAction.apply, moveInputPos]
    have hlt1 : (runOracle oracleForwardMachine B input j).tapes.inputPos.val < input.length + 1 :=
      by omega
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [hlt1, ↓reduceDIte]; omega
    · simp [hout]
    · simp only [Option.toList_some, hbuf]
      exact (List.take_succ_eq_append_getElem hlt).symm

/-- **Every oracle language `B` belongs to `L^B` on raw bit strings `encBits`.** -/
theorem oracle_mem_LWithOracle (B : Set (List Bool)) :
    B ∈ LWithOracle B encBits := by
  classical
  refine ⟨0, Bool, inferInstance, oracleForwardMachine, 0, fun w ↦ ?_⟩
  refine ⟨⟨w.length + 2, ?_⟩, fun t ↦ by simp⟩
  change (runOracle oracleForwardMachine B w (w.length + 2)).tapes.state = none ∧
    (runOracle oracleForwardMachine B w (w.length + 2)).tapes.output =
      [@decide (w ∈ B) (Classical.propDecidable _)]
  obtain ⟨hst, hpos, hout, hbuf⟩ := runOracle_oracleForwardMachine_copy B w w.length le_rfl
  rw [List.take_length] at hbuf
  have hsym_end : (runOracle oracleForwardMachine B w w.length).tapes.inputSymbol = none := by
    unfold BaseCfg.inputSymbol
    have h1 : 1 ≤ (runOracle oracleForwardMachine B w w.length).tapes.inputPos.val := by omega
    have h2 : ¬ (runOracle oracleForwardMachine B w w.length).tapes.inputPos.val - 1 < w.length :=
      by omega
    simp [h1, h2]
  have hstep1 : runOracle oracleForwardMachine B w (w.length + 1) =
      (runOracle oracleForwardMachine B w w.length).receive true
        [@decide (w ∈ B) (Classical.propDecidable _)] := by
    rw [runOracle_succ, stepOracle_of_state hst, hsym_end, hbuf]
    rfl
  have hst1 : (runOracle oracleForwardMachine B w (w.length + 1)).tapes.state = some true := by
    rw [hstep1]; rfl
  have hout1 : (runOracle oracleForwardMachine B w (w.length + 1)).tapes.output = [] := by
    rw [hstep1]; exact hout
  have hans1 : (runOracle oracleForwardMachine B w (w.length + 1)).answerSymbol =
      some (@decide (w ∈ B) (Classical.propDecidable _)) := by
    rw [hstep1]; rfl
  rw [show w.length + 2 = (w.length + 1) + 1 by omega, runOracle_succ, stepOracle_of_state hst1]
  have htr2 : oracleForwardMachine.tr true
      (runOracle oracleForwardMachine B w (w.length + 1)).tapes.inputSymbol
      (runOracle oracleForwardMachine B w (w.length + 1)).tapes.workTapeSymbols
      (runOracle oracleForwardMachine B w (w.length + 1)).answerSymbol =
      .step ⟨.stay, Fin.elim0, Fin.elim0,
        some ((runOracle oracleForwardMachine B w (w.length + 1)).answerSymbol.getD false),
        none⟩ none .stay := rfl
  rw [htr2]
  simp [OracleConfig.step, BaseAction.apply, hans1, hout1]

private def negateOutputMachine (M : OracleTM k State) : OracleTM k State where
  initial := M.initial
  tr state inputSym workSym ansSym :=
    match M.tr state inputSym workSym ansSym with
    | .step act qSym aMove =>
      .step { act with output := act.output.map Bool.not } qSym aMove
    | .query next => .query next

private theorem runOracle_negateOutputMachine (M : OracleTM k State) (B : Set (List Bool))
    (input : List Bool) (n : ℕ) :
    (runOracle (negateOutputMachine M) B input n).tapes.state =
        (runOracle M B input n).tapes.state ∧
      (runOracle (negateOutputMachine M) B input n).tapes.inputPos =
        (runOracle M B input n).tapes.inputPos ∧
      (runOracle (negateOutputMachine M) B input n).tapes.workTapes =
        (runOracle M B input n).tapes.workTapes ∧
      (runOracle (negateOutputMachine M) B input n).tapes.workTapePos =
        (runOracle M B input n).tapes.workTapePos ∧
      (runOracle (negateOutputMachine M) B input n).queryBuffer =
        (runOracle M B input n).queryBuffer ∧
      (runOracle (negateOutputMachine M) B input n).answerTape =
        (runOracle M B input n).answerTape ∧
      (runOracle (negateOutputMachine M) B input n).answerPos =
        (runOracle M B input n).answerPos ∧
      (runOracle (negateOutputMachine M) B input n).tapes.output =
        ((runOracle M B input n).tapes.output).map Bool.not := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hst, hpos, hwt, hwpos, hqb, hat, hap, hout⟩ := ih
    rw [runOracle_succ, runOracle_succ]
    cases hs : (runOracle M B input n).tapes.state with
    | none =>
      rw [stepOracle_of_none (hst.trans hs), stepOracle_of_none hs]
      exact ⟨hst, hpos, hwt, hwpos, hqb, hat, hap, hout⟩
    | some q =>
      rw [stepOracle_of_state (hst.trans hs), stepOracle_of_state hs]
      have hinp : (runOracle (negateOutputMachine M) B input n).tapes.inputSymbol =
          (runOracle M B input n).tapes.inputSymbol := by
        simp [BaseCfg.inputSymbol, hpos]
      have hwsym : (runOracle (negateOutputMachine M) B input n).tapes.workTapeSymbols =
          (runOracle M B input n).tapes.workTapeSymbols := by
        ext i; simp [BaseCfg.workTapeSymbols, hwt, hwpos]
      have hasym : (runOracle (negateOutputMachine M) B input n).answerSymbol =
          (runOracle M B input n).answerSymbol := by
        simp [OracleConfig.answerSymbol, hat, hap]
      rw [hinp, hwsym, hasym]
      have htr : (negateOutputMachine M).tr q (runOracle M B input n).tapes.inputSymbol
          (runOracle M B input n).tapes.workTapeSymbols
          (runOracle M B input n).answerSymbol =
          match M.tr q (runOracle M B input n).tapes.inputSymbol
            (runOracle M B input n).tapes.workTapeSymbols
            (runOracle M B input n).answerSymbol with
          | .step act qSym aMove =>
            .step { act with output := act.output.map Bool.not } qSym aMove
          | .query next => .query next := rfl
      rw [htr]
      cases M.tr q (runOracle M B input n).tapes.inputSymbol
          (runOracle M B input n).tapes.workTapeSymbols
          (runOracle M B input n).answerSymbol with
      | step act qSym aMove =>
        dsimp only [OracleConfig.step, BaseAction.apply]
        refine ⟨rfl, ?_, ?_, ?_, ?_, hat, ?_, ?_⟩
        · simp [hpos]
        · ext i z; simp [hwt, hwpos]
        · ext i; simp [hwpos]
        · rw [hqb]
        · rw [hap]
        · rw [hout, List.map_append]
          cases act.output <;> rfl
      | query next =>
        dsimp only [OracleConfig.receive]
        refine ⟨rfl, hpos, hwt, hwpos, rfl, ?_, rfl, hout⟩
        congr 1
        by_cases h : (runOracle M B input n).queryBuffer ∈ B <;> simp [hqb, h]

/-- **`L^B` is closed under complement** for every oracle language `B`. -/
theorem compl_mem_LWithOracle {α : Type} {B : Set (List Bool)} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ LWithOracle B enc) : Aᶜ ∈ LWithOracle B enc := by
  classical
  obtain ⟨k, State, hFin, M, c, hM⟩ := hA
  refine ⟨k, State, hFin, negateOutputMachine M, c, fun a ↦ ?_⟩
  obtain ⟨⟨u, hu_halt, hu_out⟩, hspace⟩ := hM a
  have hneg := runOracle_negateOutputMachine M B (enc a) u
  refine ⟨⟨u, hneg.1.trans hu_halt, ?_⟩, fun t ↦ ?_⟩
  · rw [hneg.2.2.2.2.2.2.2, hu_out]
    by_cases ha : a ∈ A <;> simp [ha]
  · have hsp : spaceOracle (negateOutputMachine M) B (enc a) t = spaceOracle M B (enc a) t := by
      unfold spaceOracle
      congr 1; funext i; congr 1; congr 1; funext n
      exact congrFun (runOracle_negateOutputMachine M B (enc a) n).2.2.2.1 i
    rw [hsp]
    exact hspace t

/-- **`L^{Mod_k L}`**: languages decidable in deterministic logarithmic space relative to some
oracle language `B ∈ ModL k encBits`. -/
@[expose]
def LWithModLOracle {α : Type} (k : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ B ∈ ModL k encBits, A ∈ LWithOracle B enc}

/-- `ModL k` on any encoding is nonempty for every `k`: the empty language has zero `#L` count. -/
theorem empty_mem_ModL (k : ℕ) {α : Type} (enc : α ↪ List Bool) :
    (∅ : Set α) ∈ ModL k enc := by
  let M : CountingTM 0 Unit :=
    { q₀ := ()
      tr := fun _ _ _ ↦ [⟨.stay, Fin.elim0, Fin.elim0, some false, none⟩] }
  have hzero : (fun _ : α ↦ 0) ∈ SharpL enc := by
    refine ⟨0, Unit, inferInstance, M, 0, Polynomial.C 1, fun a ↦ ⟨?_, ?_⟩⟩
    · simp only [Polynomial.eval_C, CountingTM.Bounded, M]
      refine ⟨fun i ↦ Fin.elim0 i, fun act hact ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hact
      exact ⟨rfl, fun i ↦ Fin.elim0 i⟩
    · simp [CountingTM.branchAccepts, M, BaseCfg.init, BaseAction.apply]
  exact ⟨fun _ ↦ 0, hzero, fun _ ↦ by simp⟩

/-- **Deterministic logspace is contained in `L^{Mod_k L}`** for every modulus `k`. -/
theorem L_subset_LWithModLOracle {α : Type} (k : ℕ) (enc : α ↪ List Bool) :
    LogSpaceClass enc ⊆ LWithModLOracle k enc := fun _ hA ↦
  ⟨∅, empty_mem_ModL k encBits, L_subset_LWithOracle ∅ enc hA⟩

/-- **`Mod_k L` on bit strings is contained in `L^{Mod_k L}`.** -/
theorem ModL_subset_LWithModLOracle (k : ℕ) :
    ModL k encBits ⊆ LWithModLOracle k encBits := fun B hB ↦
  ⟨B, hB, oracle_mem_LWithOracle B⟩

/-- **`L^{Mod_k L}` is closed under complement.** -/
theorem compl_mem_LWithModLOracle {α : Type} {k : ℕ} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ LWithModLOracle k enc) : Aᶜ ∈ LWithModLOracle k enc := by
  obtain ⟨B, hB, hAB⟩ := hA
  exact ⟨B, hB, compl_mem_LWithOracle hAB⟩

end OracleMachine

section PromiseLogSpace

/-- A promise problem over `α` consists of disjoint `yes` and `no` instance sets
(Goldreich 2006). -/
structure LogPromiseProblem (α : Type*) where
  /-- Yes instances. -/
  yes : Set α
  /-- No instances. -/
  no : Set α
  /-- Disjointness of `yes` and `no` instances. -/
  disjoint : Disjoint yes no

/-- Complement of a promise problem swaps its `yes` and `no` sets. -/
@[expose] def LogPromiseProblem.compl {α : Type*} (Q : LogPromiseProblem α) : LogPromiseProblem α
  where
  yes := Q.no
  no := Q.yes
  disjoint := Q.disjoint.symm

/-- Embed an ordinary language `A : Set α` as a total promise problem `(A, Aᶜ)`. -/
@[expose] def LogPromiseProblem.ofSet {α : Type*} (A : Set α) : LogPromiseProblem α where
  yes := A
  no := Aᶜ
  disjoint := disjoint_compl_right

/-- A Boolean decider `f : α → Bool` solves a promise problem `Q` if `f = true` on `Q.yes` and
`f = false` on `Q.no`. -/
@[expose] def LogPromiseProblem.SolvedBy {α : Type*} (Q : LogPromiseProblem α) (f : α → Bool) :
  Prop :=
  (∀ a ∈ Q.yes, f a = true) ∧ (∀ a ∈ Q.no, f a = false)

/-- Goldreich's lift of a decision complexity class `C` to promise problems: `Q ∈ logPromiseClass C`
when some separating language `A ∈ C` satisfies `Q.yes ⊆ A` and `Disjoint Q.no A`. -/
@[expose] def logPromiseClass {α : Type*} (C : Set (Set α)) : Set (LogPromiseProblem α) :=
  {Q | ∃ A ∈ C, Q.yes ⊆ A ∧ Disjoint Q.no A}

/-- **Promise-L**: promise problems solved in deterministic logarithmic space, defined as the lift
`logPromiseClass (LogSpaceClass enc)` following Goldreich. -/
@[expose]
def PromiseL {α : Type} (enc : α ↪ List Bool) : Set (LogPromiseProblem α) :=
  logPromiseClass (LogSpaceClass enc)

/-- **Promise-P**: promise problems solved in deterministic polynomial time. -/
@[expose]
def LogPromiseP {α : Type} (enc : α ↪ List Bool) : Set (LogPromiseProblem α) :=
  logPromiseClass (PolyTimeClass enc)

/-- **Promise-`L^{Mod_k L}`**: promise problems solved by a deterministic logspace Turing machine
with access to an oracle in `ModL k`. -/
@[expose]
def PromiseLWithModLOracle {α : Type} (k : ℕ) (enc : α ↪ List Bool) :
    Set (LogPromiseProblem α) :=
  logPromiseClass (LWithModLOracle k enc)

/-- **Goldreich's characterization of `PromiseL`**: a promise problem `Q` belongs to `PromiseL enc`
if and only if some Boolean function `f : α → Bool` computable in logarithmic space solves `Q`. -/
theorem mem_PromiseL_iff {α : Type} {enc : α ↪ List Bool} {Q : LogPromiseProblem α} :
    Q ∈ PromiseL enc ↔ ∃ f : α → Bool, ComputableInLogSpace f enc encBool ∧ Q.SolvedBy f := by
  constructor
  · rintro ⟨A, ⟨f, hf, hA⟩, hyes, hno⟩
    refine ⟨f, hf, fun a ha ↦ (hA a).mp (hyes ha), fun a ha ↦ ?_⟩
    cases hfa : f a
    · rfl
    · exact (Set.disjoint_left.mp hno ha ((hA a).mpr hfa)).elim
  · rintro ⟨f, hf, hyes, hno⟩
    refine ⟨{a | f a = true}, ⟨f, hf, fun _ ↦ Iff.rfl⟩, fun a ha ↦ hyes a ha,
      Set.disjoint_left.mpr fun a ha hfa ↦ Bool.false_ne_true ((hno a ha).symm.trans hfa)⟩

@[simp]
theorem ofSet_mem_PromiseL {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    LogPromiseProblem.ofSet A ∈ PromiseL enc ↔ A ∈ LogSpaceClass enc := by
  constructor
  · rintro ⟨B, hB, hyes, hno⟩
    have hAB : B = A := Set.Subset.antisymm
      (fun a ha ↦ Classical.byContradiction fun hna ↦ Set.disjoint_left.mp hno hna ha) hyes
    exact hAB ▸ hB
  · intro hA
    exact ⟨A, hA, Set.Subset.rfl, disjoint_compl_left⟩

/-- **`PromiseL` is contained in `PromiseLWithModLOracle k`** for every modulus `k`. -/
theorem PromiseL_subset_PromiseLWithModLOracle {α : Type} (k : ℕ) (enc : α ↪ List Bool) :
    PromiseL enc ⊆ PromiseLWithModLOracle k enc :=
  fun _ ⟨A, hA, hyes, hno⟩ ↦ ⟨A, L_subset_LWithModLOracle k enc hA, hyes, hno⟩

/-- **`PromiseL` is contained in `LogPromiseP`.** -/
theorem PromiseL_subset_PromiseP {α : Type} (enc : α ↪ List Bool) :
    PromiseL enc ⊆ LogPromiseP enc :=
  fun _ ⟨A, hA, hyes, hno⟩ ↦ ⟨A, L_subset_P hA, hyes, hno⟩

/-- **`PromiseL` is closed under complement.** -/
theorem compl_mem_PromiseL {α : Type} {enc : α ↪ List Bool} {Q : LogPromiseProblem α}
    (hQ : Q ∈ PromiseL enc) : Q.compl ∈ PromiseL enc := by
  obtain ⟨A, hA, hyes, hno⟩ := hQ
  exact ⟨Aᶜ, compl_mem_L hA, hno.subset_compl_right,
    Set.disjoint_left.mpr fun a ha hna ↦ hna (hyes ha)⟩

end PromiseLogSpace

/-! ### Multi-stack (`FinTM2`) to multi-tape (`DetTM`) polynomial-time simulation -/

section FinTM2ToDetTM

open Turing

private def subStmts {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | s@(.push _ _ q) | s@(.peek _ _ q) | s@(.pop _ _ q) | s@(.load _ q) => s :: subStmts q
  | s@(.branch _ q₁ q₂) => s :: (subStmts q₁ ++ subStmts q₂)
  | s@(.goto _) | s@.halt => [s]
private lemma mem_subStmts_self {K Λ σ : Type} {Γ : K → Type} (s : TM2.Stmt Γ Λ σ) :
    s ∈ subStmts s := by cases s <;> simp [subStmts]
private lemma subStmts_subset {K Λ σ : Type} {Γ : K → Type} :
    ∀ {s t : TM2.Stmt Γ Λ σ}, t ∈ subStmts s → ∀ u ∈ subStmts t, u ∈ subStmts s
  | .push _ _ _, _, ht, u, hu | .peek _ _ _, _, ht, u, hu | .pop _ _ _, _, ht, u, hu
  | .load _ _, _, ht, u, hu => by
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hu
    · exact List.mem_cons_of_mem _ (subStmts_subset ht' u hu)
  | .branch _ _ _, _, ht, u, hu => by
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hu
    · rcases List.mem_append.mp ht' with h1 | h2 <;>
        [exact List.mem_cons_of_mem _ (List.mem_append_left _ (subStmts_subset h1 u hu));
         exact List.mem_cons_of_mem _ (List.mem_append_right _ (subStmts_subset h2 u hu))]
  | .goto _, _, ht, _, hu | .halt, _, ht, _, hu => by
    rcases List.mem_singleton.mp ht with rfl; exact hu
private def stmtCost {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .load _ q => 1 + stmtCost q
  | .peek _ _ q | .pop _ _ q => 2 + stmtCost q
  | .branch _ q₁ q₂ => 1 + max (stmtCost q₁) (stmtCost q₂)
  | .goto _ | .halt => 1
private inductive SimState (S σ : Type) where
  | scanEnd | loadBack | exec (s : S) (v : σ) | readTop (s : S) (v : σ) | emitMove | emitOut
private instance instFiniteSimState {S σ : Type} [Finite S] [Finite σ] :
    Finite (SimState S σ) := by
  let e : SimState S σ → Option (Option (Option (Option (S × σ ⊕ S × σ))))
    | .scanEnd => none | .loadBack => some none | .emitMove => some (some none)
    | .emitOut => some (some (some none))
    | .exec s v => some (some (some (some (Sum.inl (s, v)))))
    | .readTop s v => some (some (some (some (Sum.inr (s, v)))))
  exact Finite.of_injective e fun a b h => by
    cases a <;> cases b <;> dsimp only [e] at h <;> cases h <;> rfl

/-- Every `ComputableInPolyTime` Boolean decider places a promise problem in `LogPromiseP` via
polynomial-time simulation of `Turing.FinTM2` on `DetTM`. -/
theorem mem_promiseP_of_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {Q : LogPromiseProblem α} (f : α → Bool)
    (hf : _root_.Computability.ComputableInPolyTime enc _root_.Computability.encodeBool f)
    (hsol : Q.SolvedBy f) :
    Q ∈ LogPromiseP enc := by
  classical
  rcases _root_.Computability.computableInPolyTime_iff.mp hf with ⟨M⟩
  let tm := M.tm; let _ : DecidableEq tm.K := tm.kDecidableEq; let _ : Fintype tm.K := tm.kFin
  let _ : Fintype tm.Λ := tm.ΛFin; let _ : Fintype tm.σ := tm.σFin
  let nK := Fintype.card tm.K; let eK : tm.K ≃ Fin nK := Fintype.equivFin tm.K
  let allStmts : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
    (Finset.univ.toList).flatMap fun l : tm.Λ => subStmts (tm.m l)
  let StmtSub := {s : TM2.Stmt tm.Γ tm.Λ tm.σ // s ∈ allStmts}
  have : Finite StmtSub := (allStmts.finite_toSet).to_subtype
  have hmem_entry : ∀ l : tm.Λ, tm.m l ∈ allStmts := fun l =>
    List.mem_flatMap.mpr ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), mem_subStmts_self _⟩
  have hmem_sub : ∀ {s : StmtSub} {q : TM2.Stmt tm.Γ tm.Λ tm.σ},
      q ∈ subStmts s.val → q ∈ allStmts := fun {s} {q} hq => by
    rcases List.mem_flatMap.mp s.property with ⟨l, hl, hsl⟩
    exact List.mem_flatMap.mpr ⟨l, hl, subStmts_subset hsl q hq⟩
  let pushSyms (k : tm.K) (s : TM2.Stmt tm.Γ tm.Λ tm.σ) : List (tm.Γ k) :=
    match s with
    | .push k' g _ => if h : k' = k then Finset.univ.toList.map fun v => h ▸ g v else []
    | _ => []
  let reachableSyms (k : tm.K) : List (tm.Γ k) :=
    (if h : k = tm.k₀ then [h ▸ M.inputAlphabet.symm false, h ▸ M.inputAlphabet.symm true] else [])
    ++ allStmts.flatMap (pushSyms k)
  have hmem_inp : ∀ b : Bool, M.inputAlphabet.symm b ∈ reachableSyms tm.k₀ := fun b => by
    apply List.mem_append_left; rw [dite_eq_left_of_eq_true (eq_true rfl)]; cases b <;> simp
  have hmem_push : ∀ (k : tm.K) (g : tm.σ → tm.Γ k) (q : TM2.Stmt tm.Γ tm.Λ tm.σ),
      TM2.Stmt.push k g q ∈ allStmts → ∀ v : tm.σ, g v ∈ reachableSyms k := fun k g q hs v => by
    apply List.mem_append_right; refine List.mem_flatMap.mpr ⟨.push k g q, hs, ?_⟩
    simp only [pushSyms, ↓reduceDIte]
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
  let W := Finset.univ.sup (fun k : tm.K => (reachableSyms k).length) + 1
  have hW_pos : 0 < W := Nat.succ_pos _
  have hW_lt : ∀ k : tm.K, (reachableSyms k).length < W := fun k =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (reachableSyms k).length) (Finset.mem_univ k))
  let numT := nK * W
  let tIdx (k : tm.K) (j : Fin W) : Fin numT :=
    ⟨(eK k).val * W + j.val, by
      have hk := (eK k).isLt; have hj := j.isLt
      have h1 : (eK k).val * W + W ≤ nK * W := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W hk
      omega⟩
  have htIdx_inj : ∀ {k₁ k₂ j₁ j₂}, tIdx k₁ j₁ = tIdx k₂ j₂ → k₁ = k₂ ∧ j₁ = j₂ := by
    intro k₁ k₂ j₁ j₂ h
    have hv : (eK k₁).val * W + j₁.val = (eK k₂).val * W + j₂.val := congrArg Fin.val h
    have hdiv : (eK k₁).val = (eK k₂).val := by
      have h1 := congrArg (· / W) hv
      rw [Nat.mul_comm (eK k₁).val W, Nat.mul_comm (eK k₂).val W, Nat.mul_add_div hW_pos,
        Nat.mul_add_div hW_pos, Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt] at h1
      simpa using h1
    exact ⟨eK.injective (Fin.ext hdiv), Fin.ext (by rw [hdiv] at hv; omega)⟩
  let encSym (k : tm.K) (c : tm.Γ k) (j : Fin W) : Option Bool :=
    some (decide (j.val = (reachableSyms k).idxOf c))
  let decSym (k : tm.K) (ws : Fin W → Option Bool) : Option (tm.Γ k) :=
    if ws ⟨0, hW_pos⟩ = none then none
    else match (List.finRange W).find? (fun j => decide (ws j = some true)) with
      | some j => (reachableSyms k)[j.val]? | none => none
  have hdec_none : ∀ k, decSym k (fun _ => none) = none := fun k => by simp [decSym]
  have hdec_enc : ∀ {k c}, c ∈ reachableSyms k → decSym k (encSym k c) = some c := by
    intro k c hc
    have hidx_lt : (reachableSyms k).idxOf c < (reachableSyms k).length :=
      List.idxOf_lt_length_iff.mpr hc
    have hidxW : (reachableSyms k).idxOf c < W := lt_trans hidx_lt (hW_lt k)
    have hne : encSym k c ⟨0, hW_pos⟩ ≠ none := by simp [encSym]
    have hfind : (List.finRange W).find? (fun j => decide (encSym k c j = some true)) =
        some ⟨(reachableSyms k).idxOf c, hidxW⟩ := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [encSym], (reachableSyms k).idxOf c, by simp [hidxW], by simp, fun j hj => ?_⟩
      dsimp only [encSym]
      rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h; exact Nat.ne_of_lt hj (by simpa using h)
    simp only [decSym, hne, ↓reduceIte, hfind, List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf]
  let stayAct (mv : OracleTapeDir) (ws : Fin numT → Option Bool)
      (nxt : Option (SimState StmtSub tm.σ)) : BaseAction numT (SimState StmtSub tm.σ) :=
    ⟨mv, ws, fun _ => .stay, none, nxt⟩
  let pushAct (mv : OracleTapeDir) (k : tm.K) (c : tm.Γ k) (ws : Fin numT → Option Bool)
      (nxt : Option (SimState StmtSub tm.σ)) : BaseAction numT (SimState StmtSub tm.σ) :=
    ⟨mv, fun t => if h : ∃ j : Fin W, t = tIdx k j then encSym k c h.choose else ws t,
      fun t => if ∃ j : Fin W, t = tIdx k j then .right else .stay, none, nxt⟩
  let moveKAct (k : tm.K) (d : OracleTapeDir) (clear : Bool) (ws : Fin numT → Option Bool)
      (nxt : Option (SimState StmtSub tm.σ)) : BaseAction numT (SimState StmtSub tm.σ) :=
    ⟨.stay, fun t => if (∃ j : Fin W, t = tIdx k j) ∧ clear then none else ws t,
      fun t => if ∃ j : Fin W, t = tIdx k j then d else .stay, none, nxt⟩
  let simTM : DetTM numT (SimState StmtSub tm.σ) :=
    { q₀ := .scanEnd
      tr := fun st inp ws =>
        match st with
        | .scanEnd => match inp with
          | some _ => stayAct .right ws (some .scanEnd)
          | none => stayAct .left ws (some .loadBack)
        | .loadBack => match inp with
          | some b => pushAct .left tm.k₀ (M.inputAlphabet.symm b) ws (some .loadBack)
          | none => stayAct .stay ws
              (some (.exec ⟨tm.m tm.main, hmem_entry tm.main⟩ tm.initialState))
        | .exec s v => match hs : s.val with
          | .push k g q => pushAct .stay k (g v) ws (some (.exec ⟨q, hmem_sub
              (by rw [hs]; exact List.mem_cons_of_mem _ (mem_subStmts_self q))⟩ v))
          | .peek k _ _ | .pop k _ _ => moveKAct k .left false ws (some (.readTop s v))
          | .load g q => stayAct .stay ws (some (.exec ⟨q, hmem_sub
              (by rw [hs]; exact List.mem_cons_of_mem _ (mem_subStmts_self q))⟩ (g v)))
          | .branch g q₁ q₂ =>
            let q1Sub : StmtSub := ⟨q₁, hmem_sub (by
              rw [hs]; exact List.mem_cons_of_mem _
                (List.mem_append_left _ (mem_subStmts_self q₁)))⟩
            let q2Sub : StmtSub := ⟨q₂, hmem_sub (by
              rw [hs]; exact List.mem_cons_of_mem _
                (List.mem_append_right _ (mem_subStmts_self q₂)))⟩
            stayAct .stay ws (some (.exec (if g v then q1Sub else q2Sub) v))
          | .goto g => stayAct .stay ws (some (.exec ⟨tm.m (g v), hmem_entry (g v)⟩ v))
          | .halt => stayAct .stay ws (some .emitMove)
        | .readTop s v =>
          match hs : s.val with
          | .peek k g q =>
            let o := decSym k fun j => ws (tIdx k j)
            moveKAct k .right false ws (some (.exec ⟨q, hmem_sub
              (by rw [hs]; exact List.mem_cons_of_mem _ (mem_subStmts_self q))⟩ (g v o)))
          | .pop k g q =>
            let o := decSym k fun j => ws (tIdx k j)
            let qSub : StmtSub := ⟨q, hmem_sub
              (by rw [hs]; exact List.mem_cons_of_mem _ (mem_subStmts_self q))⟩
            match o with
            | none => moveKAct k .right false ws (some (.exec qSub (g v none)))
            | some c => moveKAct k .stay true ws (some (.exec qSub (g v (some c))))
          | _ => stayAct .stay ws none
        | .emitMove => moveKAct tm.k₁ .left false ws (some .emitOut)
        | .emitOut =>
          let b := match decSym tm.k₁ fun j => ws (tIdx tm.k₁ j) with
            | some c => M.outputAlphabet c | none => false
          ⟨.stay, ws, fun _ => .stay, some b, none⟩ }
  let TapesOk {inp : List Bool} (S : ∀ k : tm.K, List (tm.Γ k))
      (cfg : BaseCfg numT (SimState StmtSub tm.σ) inp) : Prop :=
    cfg.output = [] ∧ (∀ k c, c ∈ S k → c ∈ reachableSyms k) ∧ ∀ (k : tm.K) (j : Fin W),
      cfg.workTapePos (tIdx k j) = ((S k).length : ℤ) ∧
      ∀ z : ℤ, cfg.workTapes (tIdx k j) z =
        if h : 0 ≤ z ∧ z < ((S k).length : ℤ) then
          encSym k ((S k).reverse[z.toNat]'(by simp; omega)) j
        else none
  have hstep_stay : ∀ {inp : List Bool} {S} {cfg : BaseCfg numT (SimState StmtSub tm.σ) inp}
      {mv nxt}, TapesOk S cfg → TapesOk S ((stayAct mv cfg.workTapeSymbols nxt).apply cfg) := by
    intro inp S cfg mv nxt ⟨ho, hreach, hS⟩
    refine ⟨by simp [stayAct, BaseAction.apply, ho], hreach, fun k j => ⟨by simp [stayAct,
      BaseAction.apply, OracleTapeDir.toInt, (hS k j).1], fun z => by
        simp only [stayAct, BaseAction.apply, BaseCfg.workTapeSymbols]
        by_cases hz : z = cfg.workTapePos (tIdx k j)
        · subst hz; simp [(hS k j).2]
        · simp [hz, (hS k j).2 z]⟩⟩
  have hstep_push : ∀ {inp : List Bool} {S} {cfg : BaseCfg numT (SimState StmtSub tm.σ) inp}
      {mv k c nxt}, c ∈ reachableSyms k → TapesOk S cfg →
      TapesOk (Function.update S k (c :: S k))
        ((pushAct mv k c cfg.workTapeSymbols nxt).apply cfg) := by
    intro inp S cfg mv k c nxt hc ⟨ho, hreach, hS⟩
    refine ⟨by simp [pushAct, BaseAction.apply, ho], fun k' c' hc' => ?_, fun k' j' => ?_⟩
    · by_cases hkk : k' = k
      · subst hkk; simp only [Function.update_self, List.mem_cons] at hc'
        rcases hc' with rfl | hc' <;> [exact hc; exact hreach k' c' hc']
      · simp only [Function.update_of_ne hkk] at hc'; exact hreach k' c' hc'
    · by_cases hkk : k' = k
      · subst hkk; have hex : ∃ j : Fin W, tIdx k' j' = tIdx k' j := ⟨j', rfl⟩
        have hch : hex.choose = j' := (htIdx_inj hex.choose_spec).2.symm
        refine ⟨by simp [pushAct, BaseAction.apply, hex, OracleTapeDir.toInt, (hS k' j').1],
          fun z => ?_⟩
        simp only [pushAct, BaseAction.apply, hex, ↓reduceDIte, hch, (hS k' j').1,
          Function.update_self, List.length_cons, List.reverse_cons]
        by_cases hzeq : z = ((S k').length : ℤ)
        · subst hzeq; simp [show 0 ≤ ((S k').length : ℤ) ∧
            ((S k').length : ℤ) < ((S k').length + 1 : ℕ) by omega]
        · simp only [hzeq, ↓reduceIte]; rw [(hS k' j').2 z]
          by_cases hz : 0 ≤ z ∧ z < ((S k').length : ℤ)
          · have hz' : 0 ≤ z ∧ z < ((S k').length + 1 : ℕ) := by omega
            rw [dite_eq_left_of_eq_true (eq_true hz), dite_eq_left_of_eq_true (eq_true hz'),
              List.getElem_append_left (by simp; omega)]
          · have hz' : ¬ (0 ≤ z ∧ z < ((S k').length + 1 : ℕ)) := by omega
            rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_right_of_eq_false (eq_false hz')]
      · have hnex : ¬ ∃ j : Fin W, tIdx k' j' = tIdx k j := fun ⟨j, hj⟩ => hkk (htIdx_inj hj).1
        refine ⟨by simp [pushAct, BaseAction.apply, hnex, OracleTapeDir.toInt, (hS k' j').1,
          Function.update_of_ne hkk], fun z => ?_⟩
        simp only [pushAct, BaseAction.apply, hnex, ↓reduceDIte, Function.update_of_ne hkk,
          BaseCfg.workTapeSymbols]
        by_cases hz : z = cfg.workTapePos (tIdx k' j')
        · subst hz; simp [(hS k' j').2]
        · simp [hz, (hS k' j').2 z]
  have hmoveLeft_read : ∀ {inp : List Bool} {S} {cfg : BaseCfg numT (SimState StmtSub tm.σ) inp}
      (k : tm.K) {nxt}, TapesOk S cfg →
      decSym k (fun j => ((moveKAct k .left false cfg.workTapeSymbols nxt).apply
        cfg).workTapeSymbols (tIdx k j)) = (S k).head? := by
    intro inp S cfg k nxt ⟨_, hreach, hS⟩
    have hread : ∀ j, ((moveKAct k .left false cfg.workTapeSymbols nxt).apply cfg).workTapeSymbols
        (tIdx k j) = match (S k).head? with | none => none | some c => encSym k c j := fun j => by
      have hex : ∃ j' : Fin W, tIdx k j = tIdx k j' := ⟨j, rfl⟩
      simp only [BaseCfg.workTapeSymbols, moveKAct, BaseAction.apply, hex, ↓reduceIte,
        OracleTapeDir.toInt, (hS k j).1]
      have hne : ((S k).length : ℤ) + -1 ≠ ((S k).length : ℤ) := by omega
      simp only [hne, ↓reduceIte]; rw [(hS k j).2]
      have haux : ∀ l : List (tm.Γ k),
          (if h : 0 ≤ (l.length : ℤ) + -1 ∧ (l.length : ℤ) + -1 < (l.length : ℤ) then
            encSym k (l.reverse[((l.length : ℤ) + -1).toNat]'(by simp; omega)) j else none) =
          match l.head? with | none => none | some c => encSym k c j := fun l => by
        cases l with
        | nil => simp
        | cons c cs =>
          have hlt : 0 ≤ ((c :: cs).length : ℤ) + -1 ∧
              ((c :: cs).length : ℤ) + -1 < ((c :: cs).length : ℤ) := by simp
          rw [dite_eq_left_of_eq_true (eq_true hlt)]; simp [List.reverse_cons]
      exact haux (S k)
    cases hSk : S k with
    | nil =>
      rw [show (fun j => ((moveKAct k .left false cfg.workTapeSymbols nxt).apply
        cfg).workTapeSymbols (tIdx k j)) = fun _ => none from
        funext fun j => by simpa [hSk] using hread j, hdec_none]; rfl
    | cons c cs =>
      have hc : c ∈ reachableSyms k := hreach k c (by rw [hSk]; exact List.mem_cons_self)
      rw [show (fun j => ((moveKAct k .left false cfg.workTapeSymbols nxt).apply
        cfg).workTapeSymbols (tIdx k j)) = encSym k c from
        funext fun j => by simpa [hSk] using hread j, hdec_enc hc]; rfl
  have hwt_move : ∀ {inp : List Bool} (c : BaseCfg numT (SimState StmtSub tm.σ) inp)
      (k : tm.K) (d : OracleTapeDir) (nxt : Option (SimState StmtSub tm.σ)) (i : Fin numT) (z : ℤ),
      ((moveKAct k d false c.workTapeSymbols nxt).apply c).workTapes i z = c.workTapes i z :=
    fun c k d nxt i z => by
      simp only [moveKAct, BaseAction.apply, Bool.false_eq_true, and_false, ↓reduceIte]
      by_cases h : z = c.workTapePos i <;> [ (subst h; simp [BaseCfg.workTapeSymbols]); simp [h] ]
  have hmoveLR_ok : ∀ {inp : List Bool} {S} {cfg : BaseCfg numT (SimState StmtSub tm.σ) inp}
      (k : tm.K) {nxt₁ nxt₂}, TapesOk S cfg →
      let c1 := (moveKAct k .left false cfg.workTapeSymbols nxt₁).apply cfg
      TapesOk S ((moveKAct k .right false c1.workTapeSymbols nxt₂).apply c1) := by
    intro inp S cfg k nxt₁ nxt₂ ⟨ho, hreach, hS⟩
    refine ⟨by simp [moveKAct, BaseAction.apply, ho], hreach, fun k' j' => ?_⟩
    by_cases hkk : k' = k
    · subst hkk; have hex : ∃ j : Fin W, tIdx k' j' = tIdx k' j := ⟨j', rfl⟩
      exact ⟨by simp [moveKAct, BaseAction.apply, hex, OracleTapeDir.toInt, (hS k' j').1],
        fun z => by rw [hwt_move, hwt_move]; exact (hS k' j').2 z⟩
    · have hnex : ¬ ∃ j : Fin W, tIdx k' j' = tIdx k j := fun ⟨j, hj⟩ => hkk (htIdx_inj hj).1
      exact ⟨by simp [moveKAct, BaseAction.apply, hnex, OracleTapeDir.toInt, (hS k' j').1],
        fun z => by rw [hwt_move, hwt_move]; exact (hS k' j').2 z⟩
  have hrun_succ : ∀ inp n, simTM.run inp (n + 1) = simTM.stepCfg (simTM.run inp n) :=
    fun inp n => Function.iterate_succ_apply' _ n _
  have hstep_load : ∀ (inp : List Bool),
      (simTM.run inp (2 * inp.length + 2)).state =
        some (.exec ⟨tm.m tm.main, hmem_entry tm.main⟩ tm.initialState) ∧
      TapesOk (fun k => if h : k = tm.k₀ then h ▸ inp.map M.inputAlphabet.symm else [])
        (simTM.run inp (2 * inp.length + 2)) := by
    intro inp
    have hscan : ∀ (m : ℕ) (hm : m ≤ inp.length), (simTM.run inp m).state = some .scanEnd ∧
        (simTM.run inp m).inputPos = ⟨m + 1, by omega⟩ ∧
        TapesOk (fun _ => []) (simTM.run inp m) := by
      intro m; induction m with
      | zero =>
        intro _; exact ⟨rfl, rfl, rfl, fun _ _ h => by simp at h, fun k j => ⟨rfl, fun z => by
          dsimp only [DetTM.run, Function.iterate_zero, id_eq, BaseCfg.init]; simp⟩⟩
      | succ m ih =>
        intro hm; obtain ⟨hst, hpos, hok⟩ := ih (by omega)
        have hmlt : m < inp.length := hm
        have hinp : (simTM.run inp m).inputSymbol = some (inp[m]'hmlt) := by
          simp [BaseCfg.inputSymbol, hpos, hmlt]
        have h1 : simTM.run inp (m + 1) = (stayAct .right (simTM.run inp m).workTapeSymbols
            (some .scanEnd)).apply (simTM.run inp m) := by
          rw [hrun_succ, DetTM.stepCfg, hst, hinp]
        rw [h1]
        have hlt1 : m + 1 < inp.length + 1 := by omega
        exact ⟨rfl, by simp [stayAct, BaseAction.apply, moveInputPos, hpos, hlt1], hstep_stay hok⟩
    obtain ⟨hst0, hpos0, hok0⟩ := hscan inp.length le_rfl
    have hmid : (simTM.run inp (inp.length + 1)).state = some .loadBack ∧
        (simTM.run inp (inp.length + 1)).inputPos = ⟨inp.length, by omega⟩ ∧
        TapesOk (fun _ => []) (simTM.run inp (inp.length + 1)) := by
      have hnone : (simTM.run inp inp.length).inputSymbol = none := by
        simp [BaseCfg.inputSymbol, hpos0]
      have h1 : simTM.run inp (inp.length + 1) =
          (stayAct .left (simTM.run inp inp.length).workTapeSymbols (some .loadBack)).apply
            (simTM.run inp inp.length) := by rw [hrun_succ, DetTM.stepCfg, hst0, hnone]
      rw [h1]
      exact ⟨rfl, by simp [stayAct, BaseAction.apply, moveInputPos, hpos0], hstep_stay hok0⟩
    have hback : ∀ (m : ℕ) (hm : m ≤ inp.length),
        (simTM.run inp (inp.length + 1 + m)).state = some .loadBack ∧
        (simTM.run inp (inp.length + 1 + m)).inputPos = ⟨inp.length - m, by omega⟩ ∧
        TapesOk (fun k => if h : k = tm.k₀ then
            h ▸ (inp.drop (inp.length - m)).map M.inputAlphabet.symm else [])
          (simTM.run inp (inp.length + 1 + m)) := by
      intro m; induction m with
      | zero =>
        intro _
        have hzero : (fun k : tm.K => if h : k = tm.k₀ then
            h ▸ (inp.drop (inp.length - 0)).map M.inputAlphabet.symm else []) = fun _ => [] := by
          funext k; by_cases hk : k = tm.k₀
          · subst hk; simp
          · simp [hk]
        rw [hzero]; simpa using hmid
      | succ m ih =>
        intro hm; obtain ⟨hst, hpos, hok⟩ := ih (by omega)
        have hlt : inp.length - (m + 1) < inp.length := by omega
        have hpos_gt : 1 ≤ inp.length - m := by omega
        have hsub : inp.length - m - 1 = inp.length - (m + 1) := by omega
        have hinp : (simTM.run inp (inp.length + 1 + m)).inputSymbol =
            some (inp[inp.length - (m + 1)]'hlt) := by
          simp [BaseCfg.inputSymbol, hpos, hpos_gt, hsub, hlt]
        have h1 : simTM.run inp (inp.length + 1 + (m + 1)) =
            (pushAct .left tm.k₀ (M.inputAlphabet.symm (inp[inp.length - (m + 1)]'hlt))
              (simTM.run inp (inp.length + 1 + m)).workTapeSymbols (some .loadBack)).apply
              (simTM.run inp (inp.length + 1 + m)) := by
          rw [show inp.length + 1 + (m + 1) = (inp.length + 1 + m) + 1 by omega, hrun_succ,
            DetTM.stepCfg, hst, hinp]
        rw [h1]
        have hupd : Function.update (fun k => if h : k = tm.k₀ then
              h ▸ (inp.drop (inp.length - m)).map M.inputAlphabet.symm else []) tm.k₀
            (M.inputAlphabet.symm (inp[inp.length - (m + 1)]'hlt) ::
              (if h : tm.k₀ = tm.k₀ then
                h ▸ (inp.drop (inp.length - m)).map M.inputAlphabet.symm else [])) =
            fun k => if h : k = tm.k₀ then
              h ▸ (inp.drop (inp.length - (m + 1))).map M.inputAlphabet.symm else [] := by
          funext k; by_cases hk : k = tm.k₀
          · subst hk; simp only [Function.update_self, ↓reduceDIte]
            have hdrop : inp.drop (inp.length - (m + 1)) =
                inp[inp.length - (m + 1)]'hlt :: inp.drop (inp.length - m) := by
              rw [List.drop_eq_getElem_cons hlt,
                show inp.length - (m + 1) + 1 = inp.length - m by omega]
            simp [hdrop]
          · simp [hk]
        have hpos_pos : 0 < inp.length - m := by omega
        exact ⟨rfl, by simp [pushAct, BaseAction.apply, moveInputPos, hpos, hpos_pos, hsub],
          hupd ▸ hstep_push (hmem_inp _) hok⟩
    obtain ⟨hstL, hposL, hokL⟩ := hback inp.length le_rfl
    have hnoneL : (simTM.run inp (inp.length + 1 + inp.length)).inputSymbol = none := by
      simp [BaseCfg.inputSymbol, hposL]
    have hfin : simTM.run inp (2 * inp.length + 2) =
        (stayAct .stay (simTM.run inp (inp.length + 1 + inp.length)).workTapeSymbols
          (some (.exec ⟨tm.m tm.main, hmem_entry tm.main⟩ tm.initialState))).apply
          (simTM.run inp (inp.length + 1 + inp.length)) := by
      rw [show 2 * inp.length + 2 = (inp.length + 1 + inp.length) + 1 by omega, hrun_succ,
        DetTM.stepCfg, hstL, hnoneL]
    rw [hfin]; exact ⟨rfl, by simpa using hstep_stay hokL⟩
  have hsim_stmt : ∀ {inp : List Bool} (s : StmtSub) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
      (cfg : BaseCfg numT (SimState StmtSub tm.σ) inp),
      cfg.state = some (.exec s v) → TapesOk S cfg →
      ∃ u ≤ stmtCost s.val,
        let r := TM2.stepAux s.val v S
        TapesOk r.stk (simTM.stepCfg^[u] cfg) ∧
        match r.l with
        | some l' => (simTM.stepCfg^[u] cfg).state = some (.exec ⟨tm.m l', hmem_entry l'⟩ r.var)
        | none => (simTM.stepCfg^[u] cfg).state = some .emitMove := by
    intro inp ⟨s, hs⟩
    induction s with
    | push k g q ih =>
      intro v S cfg hst hok
      have h1 : simTM.stepCfg cfg =
          (pushAct .stay k (g v) cfg.workTapeSymbols (some (.exec ⟨q, hmem_sub
            (s := ⟨.push k g q, hs⟩)
            (List.mem_cons_of_mem _ (mem_subStmts_self q))⟩ v))).apply cfg := by
        simp [DetTM.stepCfg, hst, simTM]
      obtain ⟨u, hu, hok2, hst2⟩ := ih _ v (Function.update S k (g v :: S k)) (simTM.stepCfg cfg)
        (by rw [h1]; rfl) (by rw [h1]; exact hstep_push (hmem_push k g q hs v) hok)
      refine ⟨u + 1, by dsimp only at hu ⊢; simp only [stmtCost]; omega, ?_⟩
      simpa [Function.iterate_succ_apply, TM2.stepAux] using And.intro hok2 hst2
    | load g q ih =>
      intro v S cfg hst hok
      have h1 : simTM.stepCfg cfg = (stayAct .stay cfg.workTapeSymbols
          (some (.exec ⟨q, hmem_sub (s := ⟨.load g q, hs⟩)
            (List.mem_cons_of_mem _ (mem_subStmts_self q))⟩ (g v)))).apply cfg := by
        simp [DetTM.stepCfg, hst, simTM]
      obtain ⟨u, hu, hok2, hst2⟩ := ih _ (g v) S (simTM.stepCfg cfg) (by rw [h1]; rfl)
        (by rw [h1]; exact hstep_stay hok)
      refine ⟨u + 1, by dsimp only at hu ⊢; simp only [stmtCost]; omega, ?_⟩
      simpa [Function.iterate_succ_apply, TM2.stepAux] using And.intro hok2 hst2
    | branch g q₁ q₂ ih₁ ih₂ =>
      intro v S cfg hst hok
      cases hgv : g v with
      | true =>
        have h1 : simTM.stepCfg cfg = (stayAct .stay cfg.workTapeSymbols (some (.exec ⟨q₁, hmem_sub
            (s := ⟨.branch g q₁ q₂, hs⟩) (List.mem_cons_of_mem _
              (List.mem_append_left _ (mem_subStmts_self q₁)))⟩ v))).apply cfg := by
          simp [DetTM.stepCfg, hst, simTM, hgv]
        obtain ⟨u, hu, hok2, hst2⟩ := ih₁ _ v S (simTM.stepCfg cfg) (by rw [h1]; rfl)
          (by rw [h1]; exact hstep_stay hok)
        refine ⟨u + 1, by dsimp only at hu ⊢; simp only [stmtCost]; omega, ?_⟩
        simpa [Function.iterate_succ_apply, TM2.stepAux, hgv] using And.intro hok2 hst2
      | false =>
        have h1 : simTM.stepCfg cfg = (stayAct .stay cfg.workTapeSymbols (some (.exec ⟨q₂, hmem_sub
            (s := ⟨.branch g q₁ q₂, hs⟩) (List.mem_cons_of_mem _
              (List.mem_append_right _ (mem_subStmts_self q₂)))⟩ v))).apply cfg := by
          simp [DetTM.stepCfg, hst, simTM, hgv]
        obtain ⟨u, hu, hok2, hst2⟩ := ih₂ _ v S (simTM.stepCfg cfg) (by rw [h1]; rfl)
          (by rw [h1]; exact hstep_stay hok)
        refine ⟨u + 1, by dsimp only at hu ⊢; simp only [stmtCost]; omega, ?_⟩
        simpa [Function.iterate_succ_apply, TM2.stepAux, hgv] using And.intro hok2 hst2
    | goto g =>
      intro v S cfg hst hok
      have h1 : simTM.stepCfg cfg = (stayAct .stay cfg.workTapeSymbols
          (some (.exec ⟨tm.m (g v), hmem_entry (g v)⟩ v))).apply cfg := by
        simp [DetTM.stepCfg, hst, simTM]
      exact ⟨1, by simp [stmtCost], by rw [Function.iterate_one, h1]; exact hstep_stay hok,
        by simp [h1, stayAct, BaseAction.apply, TM2.stepAux]⟩
    | halt =>
      intro v S cfg hst hok
      have h1 : simTM.stepCfg cfg =
          (stayAct .stay cfg.workTapeSymbols (some .emitMove)).apply cfg := by
        simp [DetTM.stepCfg, hst, simTM]
      exact ⟨1, by simp [stmtCost], by rw [Function.iterate_one, h1]; exact hstep_stay hok,
        by simp [h1, stayAct, BaseAction.apply, TM2.stepAux]⟩
    | peek k g q ih =>
      intro v S cfg hst hok
      have h1 : simTM.stepCfg cfg = (moveKAct k .left false cfg.workTapeSymbols
          (some (.readTop ⟨.peek k g q, hs⟩ v))).apply cfg := by simp [DetTM.stepCfg, hst, simTM]
      have hdec_top : decSym k (fun j => (simTM.stepCfg cfg).workTapeSymbols (tIdx k j)) =
          (S k).head? := by rw [h1]; exact hmoveLeft_read k hok
      have h2 : simTM.stepCfg (simTM.stepCfg cfg) =
          (moveKAct k .right false (simTM.stepCfg cfg).workTapeSymbols (some (.exec ⟨q, hmem_sub
            (s := ⟨.peek k g q, hs⟩) (List.mem_cons_of_mem _ (mem_subStmts_self q))⟩
            (g v (S k).head?)))).apply (simTM.stepCfg cfg) := by
        have hst1 : (simTM.stepCfg cfg).state = some (.readTop ⟨.peek k g q, hs⟩ v) := by
          rw [h1]; rfl
        rw [DetTM.stepCfg, hst1]; dsimp only [simTM]; rw [hdec_top]
      obtain ⟨u, hu, hok3, hst3⟩ := ih _ (g v (S k).head?) S (simTM.stepCfg (simTM.stepCfg cfg))
        (by rw [h2]; rfl) (by rw [h2, h1]; exact hmoveLR_ok k hok)
      refine ⟨u + 2, by dsimp only at hu ⊢; simp only [stmtCost]; omega, ?_⟩
      simpa [show u + 2 = (u + 1) + 1 by omega, Function.iterate_succ_apply, TM2.stepAux] using
        And.intro hok3 hst3
    | pop k g q ih =>
      intro v S cfg hst hok
      have h1 : simTM.stepCfg cfg = (moveKAct k .left false cfg.workTapeSymbols
          (some (.readTop ⟨.pop k g q, hs⟩ v))).apply cfg := by simp [DetTM.stepCfg, hst, simTM]
      have hdec_top : decSym k (fun j => (simTM.stepCfg cfg).workTapeSymbols (tIdx k j)) =
          (S k).head? := by rw [h1]; exact hmoveLeft_read k hok
      have hst1 : (simTM.stepCfg cfg).state = some (.readTop ⟨.pop k g q, hs⟩ v) := by
        rw [h1]; rfl
      have hok2 : (simTM.stepCfg (simTM.stepCfg cfg)).state =
          some (.exec ⟨q, hmem_sub (s := ⟨.pop k g q, hs⟩)
            (List.mem_cons_of_mem _ (mem_subStmts_self q))⟩ (g v (S k).head?)) ∧
          TapesOk (Function.update S k (S k).tail) (simTM.stepCfg (simTM.stepCfg cfg)) := by
        cases hSk : S k with
        | nil =>
          have h2 : simTM.stepCfg (simTM.stepCfg cfg) =
              (moveKAct k .right false (simTM.stepCfg cfg).workTapeSymbols (some (.exec ⟨q, hmem_sub
                (s := ⟨.pop k g q, hs⟩) (List.mem_cons_of_mem _ (mem_subStmts_self q))⟩
                (g v none)))).apply (simTM.stepCfg cfg) := by
            rw [DetTM.stepCfg, hst1]; dsimp only [simTM]; rw [hdec_top, hSk]; rfl
          have hupd : Function.update S k [].tail = S := by
            funext k'; by_cases hk : k' = k
            · subst hk; simp [hSk]
            · simp [Function.update_of_ne hk]
          rw [h2, h1, hupd]; exact ⟨rfl, hmoveLR_ok k hok⟩
        | cons c cs =>
          have h2 : simTM.stepCfg (simTM.stepCfg cfg) =
              (moveKAct k .stay true (simTM.stepCfg cfg).workTapeSymbols (some (.exec ⟨q, hmem_sub
                (s := ⟨.pop k g q, hs⟩) (List.mem_cons_of_mem _ (mem_subStmts_self q))⟩
                (g v (some c))))).apply (simTM.stepCfg cfg) := by
            rw [DetTM.stepCfg, hst1]; dsimp only [simTM]; rw [hdec_top, hSk]; rfl
          rcases hok with ⟨ho, hreach, hS⟩; rw [h2, h1]
          refine ⟨rfl, by simp [moveKAct, BaseAction.apply, ho],
            fun k' c' hc' => ?_, fun k' j' => ?_⟩
          · by_cases hkk : k' = k
            · subst hkk; simp only [Function.update_self, List.tail_cons] at hc'
              exact hreach k' c' (hSk ▸ List.mem_cons_of_mem c hc')
            · simp only [Function.update_of_ne hkk] at hc'; exact hreach k' c' hc'
          · by_cases hkk : k' = k
            · subst hkk; have hex : ∃ j : Fin W, tIdx k' j' = tIdx k' j := ⟨j', rfl⟩
              refine ⟨by simp [moveKAct, BaseAction.apply, hex, OracleTapeDir.toInt, (hS k' j').1,
                  hSk], fun z => ?_⟩
              simp only [moveKAct, BaseAction.apply, hex, and_self, ↓reduceIte, OracleTapeDir.toInt,
                BaseCfg.workTapeSymbols, (hS k' j').1, hSk, Function.update_self, List.tail_cons,
                List.length_cons]
              by_cases hzeq : z = ((cs.length + 1 : ℕ) : ℤ) + -1
              · subst hzeq; simp
              · simp only [hzeq, ↓reduceIte]
                by_cases hz2 : z = ((cs.length + 1 : ℕ) : ℤ)
                · subst hz2; rw [(hS k' j').2]; simp [hSk]
                · simp only [hz2, ↓reduceIte]; rw [(hS k' j').2 z]
                  simp only [hSk, List.length_cons, List.reverse_cons]
                  by_cases hlt : 0 ≤ z ∧ z < (cs.length : ℤ)
                  · have hlt' : 0 ≤ z ∧ z < ((cs.length + 1 : ℕ) : ℤ) := by omega
                    rw [dite_eq_left_of_eq_true (eq_true hlt'),
                      dite_eq_left_of_eq_true (eq_true hlt),
                      List.getElem_append_left (by simp; omega)]
                  · have hlt' : ¬ (0 ≤ z ∧ z < ((cs.length + 1 : ℕ) : ℤ)) := by omega
                    rw [dite_eq_right_of_eq_false (eq_false hlt'),
                      dite_eq_right_of_eq_false (eq_false hlt)]
            · have hnex : ¬ ∃ j : Fin W, tIdx k' j' = tIdx k j :=
                fun ⟨j, hj⟩ => hkk (htIdx_inj hj).1
              refine ⟨by simp [moveKAct, BaseAction.apply, hnex, OracleTapeDir.toInt, (hS k' j').1,
                  Function.update_of_ne hkk], fun z => ?_⟩
              set c1 := (moveKAct k .left false cfg.workTapeSymbols
                (some (.readTop ⟨.pop k g q, hs⟩ v))).apply cfg
              simp only [moveKAct, BaseAction.apply, hnex, false_and, ↓reduceIte,
                Function.update_of_ne hkk]
              by_cases hz : z = c1.workTapePos (tIdx k' j')
              · subst hz; simp only [↓reduceIte, BaseCfg.workTapeSymbols]
                rw [hwt_move]; exact (hS k' j').2 _
              · simp only [hz, ↓reduceIte]; rw [hwt_move]; exact (hS k' j').2 z
      obtain ⟨u, hu, hok3, hst3⟩ := ih _ (g v (S k).head?) (Function.update S k (S k).tail)
        (simTM.stepCfg (simTM.stepCfg cfg)) hok2.1 hok2.2
      refine ⟨u + 2, by dsimp only at hu ⊢; simp only [stmtCost]; omega, ?_⟩
      simpa [show u + 2 = (u + 1) + 1 by omega, Function.iterate_succ_apply, TM2.stepAux] using
        And.intro hok3 hst3
  let Kstep := 1 + Finset.univ.sup (fun l : tm.Λ => stmtCost (tm.m l))
  have hKstep : ∀ l : tm.Λ, stmtCost (tm.m l) ≤ Kstep := fun l =>
    le_trans (Finset.le_sup (f := fun l => stmtCost (tm.m l)) (Finset.mem_univ l))
      (Nat.le_add_left _ 1)
  have hsim_steps : ∀ {inp : List Bool} (t : ℕ) (c₀ c₁ : TM2.Cfg tm.Γ tm.Λ tm.σ),
      c₁.l = none → (flip bind (TM2.step tm.m))^[t] (some c₀) = some c₁ →
      ∀ (cfg : BaseCfg numT (SimState StmtSub tm.σ) inp), TapesOk c₀.stk cfg →
        (match c₀.l with
         | some l₀ => cfg.state = some (.exec ⟨tm.m l₀, hmem_entry l₀⟩ c₀.var)
         | none => cfg.state = some .emitMove) →
      ∃ u ≤ Kstep * t, TapesOk c₁.stk (simTM.stepCfg^[u] cfg) ∧
          (simTM.stepCfg^[u] cfg).state = some .emitMove := by
    intro inp t; induction t with
    | zero =>
      intro c₀ c₁ hc₁ hrun cfg hok hst
      obtain rfl := Option.some.inj hrun; rw [hc₁] at hst; exact ⟨0, Nat.zero_le _, hok, hst⟩
    | succ t ih =>
      intro c₀ c₁ hc₁ hrun cfg hok hst; rw [Function.iterate_succ_apply] at hrun
      rcases c₀ with ⟨cl, cvar, cstk⟩; cases cl with
      | none =>
        change (flip bind (TM2.step tm.m))^[t] none = some c₁ at hrun
        have hnil : ∀ m, (flip bind (TM2.step tm.m))^[m] none = none := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm => simp only [Function.iterate_succ_apply, flip]; exact ihm
        rw [hnil] at hrun; cases hrun
      | some l₀ =>
        dsimp only at hst
        change (flip bind (TM2.step tm.m))^[t] (some (TM2.stepAux (tm.m l₀) cvar cstk)) =
          some c₁ at hrun
        obtain ⟨u₁, hu₁, hok₁, hst₁⟩ := hsim_stmt ⟨tm.m l₀, hmem_entry l₀⟩ cvar cstk cfg hst hok
        obtain ⟨u₂, hu₂, hok₂, hst₂⟩ := ih (TM2.stepAux (tm.m l₀) cvar cstk) c₁ hc₁ hrun
          (simTM.stepCfg^[u₁] cfg) hok₁ hst₁
        refine ⟨u₂ + u₁, ?_, by rwa [Function.iterate_add_apply],
          by rwa [Function.iterate_add_apply]⟩
        dsimp only at hu₁; have := hKstep l₀; rw [Nat.mul_succ]; omega
  let P : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C Kstep * M.time + Polynomial.C 4
  refine ⟨{a | f a = true}, ⟨f, numT, SimState StmtSub tm.σ, inferInstance, simTM, P,
      fun _ => Iff.rfl, fun a => ?_⟩, fun a ha => hsol.1 a ha,
    Set.disjoint_left.mpr fun a ha hfa => Bool.false_ne_true ((hsol.2 a ha).symm.trans hfa)⟩
  obtain ⟨⟨t, ht⟩, htb⟩ := M.outputsFun a
  obtain ⟨hst₀, hok₀⟩ := hstep_load (enc a)
  have hstk₀ : (Turing.initList tm ((enc a).map M.inputAlphabet.symm)).stk =
      (fun k => if h : k = tm.k₀ then h ▸ (enc a).map M.inputAlphabet.symm else []) := by
    funext k; by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  obtain ⟨u₁, hu₁, hok₁, hst₁⟩ := hsim_steps t
    (Turing.initList tm ((enc a).map M.inputAlphabet.symm))
    (Turing.haltList tm ([f a].map M.outputAlphabet.symm)) rfl ht
    (simTM.run (enc a) (2 * (enc a).length + 2)) (hstk₀.symm ▸ hok₀) hst₀
  set cfgH := simTM.stepCfg^[u₁] (simTM.run (enc a) (2 * (enc a).length + 2))
  have hst_e1 : (simTM.stepCfg cfgH).state = some .emitOut := by
    simp [DetTM.stepCfg, hst₁, simTM, moveKAct, BaseAction.apply]
  have hread_out : decSym tm.k₁ (fun j => (simTM.stepCfg cfgH).workTapeSymbols (tIdx tm.k₁ j)) =
      some (M.outputAlphabet.symm (f a)) := by
    have h1 : simTM.stepCfg cfgH =
        (moveKAct tm.k₁ .left false cfgH.workTapeSymbols (some .emitOut)).apply cfgH := by
      simp [DetTM.stepCfg, hst₁, simTM]
    rw [h1, hmoveLeft_read tm.k₁ hok₁]; simp [Turing.haltList]
  have hrunEq : simTM.run (enc a) (2 * (enc a).length + 2 + u₁ + 2) =
      simTM.stepCfg (simTM.stepCfg cfgH) := by
    simp only [DetTM.run, cfgH, show 2 * (enc a).length + 2 + u₁ + 2 =
      2 + (u₁ + (2 * (enc a).length + 2)) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  have hout_e1 : (simTM.stepCfg cfgH).output = [] := by
    simp [DetTM.stepCfg, hst₁, simTM, moveKAct, BaseAction.apply, hok₁.1]
  refine ⟨2 * (enc a).length + 2 + u₁ + 2, ?_,
    by rw [hrunEq, DetTM.stepCfg, hst_e1]; rfl,
    by rw [hrunEq, DetTM.stepCfg, hst_e1]; dsimp only [simTM, BaseAction.apply]
       rw [hread_out, hout_e1]; simp; rfl⟩
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hmul : Kstep * t ≤ Kstep * M.time.eval (enc a).length := Nat.mul_le_mul_left Kstep htb
  omega

end FinTM2ToDetTM
end Computability
end PaperLib
