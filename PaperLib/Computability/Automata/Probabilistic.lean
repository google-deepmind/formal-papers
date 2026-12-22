module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Probabilistic Finite Automata, Determinism, Useful States, and Path Semantics

This module develops useful-state and finite-language acyclicity infrastructure for Mathlib's
deterministic finite automata (`DFA`) together with the core definitions of probabilistic
finite-state automata (`Automata.PFA`), deterministic probabilistic finite automata
(`Automata.PFA.IsDPFA`), path probabilities, valid paths, useful states, and consistency:

1. **Useful states and acyclicity of finite-language DFAs**: `DFA.IsReachable`, `DFA.CanAccept`,
   `DFA.IsUseful`, `DFA.usefulStates`, acyclicity of extended transitions on useful states when
   `(M.accepts : Set (List α)).Finite` (`DFA.not_evalFrom_self_of_finite_accepts_of_isUseful`),
   and finiteness of suffix languages from useful states
   (`DFA.finite_acceptsFrom_of_finite_accepts_of_isUseful`).
2. **Probabilistic finite automata (`Automata.PFA`) and `IsDPFA`**: finite-state transition
   models `Automata.PFA` with normalized initial probabilities (`sum_init`) and statewise exit
   plus transition sums (`sum_step`), deterministic specialization (`Automata.PFA.IsDPFA`),
   total-function constructor `Automata.PFA.ofDet`, and partial-run evaluators (`evalOpt`,
   `detPrefixProd`, `detWordWeight`).
3. **Paths, word probabilities, and consistency**: state-sequence and edge-respecting path
   probabilities (`Automata.PFA.stateSeqProb`, `Automata.PFA.Path`, `Automata.PFA.wordProb`),
   valid paths (`Automata.PFA.PositiveStateSeq`), useful states (`Automata.PFA.IsUseful`),
   consistency (`Automata.PFA.IsConsistent`), and path uniqueness in DPFAs
   (`Automata.PFA.stateSeqProb_eq_of_isDPFA`).

## Main declarations

* `DFA.IsReachable`, `DFA.CanAccept`, `DFA.IsUseful`, `DFA.usefulStates`,
  `DFA.not_evalFrom_self_of_finite_accepts_of_isUseful`,
  `DFA.finite_acceptsFrom_of_finite_accepts_of_isUseful`: useful states and finite-language
  acyclicity on `DFA`.
* `Automata.PFA`, `Automata.PFA.IsDPFA`, `Automata.PFA.ofDet`: probabilistic finite automata and
  their deterministic specialization.
* `Automata.PFA.evalOpt`, `Automata.PFA.detPrefixProd`, `Automata.PFA.detWordWeight`: partial
  deterministic transition run and word-weight evaluators.
* `Automata.PFA.stateSeqProb`, `Automata.PFA.Path`, `Automata.PFA.wordProb`,
  `Automata.PFA.PositiveStateSeq`, `Automata.PFA.IsUseful`, `Automata.PFA.IsConsistent`:
  path semantics, word generation distribution, valid paths, useful states, and consistency.

## References

* MohammadJavad Vaez, Marjan Kaedi, Mahdi Kalbasi, *Random generation of group elements using
  combinatorial group theory and automata theory, along with a hardware example*,
  arXiv:2311.16347 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace DFA

section UsefulStates

variable {α Q : Type*}

/-- A state `q` of a `DFA` `M` is reachable if some word drives `M.start` to `q`. -/
def IsReachable (M : DFA α Q) (q : Q) : Prop :=
  ∃ u : List α, M.eval u = q

/-- Definitional unfolding of `DFA.IsReachable`. -/
theorem isReachable_def (M : DFA α Q) (q : Q) :
    M.IsReachable q = (∃ u : List α, M.eval u = q) := by rfl

/-- Characterization of `DFA.IsReachable`. -/
@[simp, grind =]
theorem isReachable_iff (M : DFA α Q) (q : Q) :
    M.IsReachable q ↔ ∃ u : List α, M.eval u = q := by rfl

/-- The initial state of any `DFA` is reachable. -/
theorem isReachable_start (M : DFA α Q) : M.IsReachable M.start :=
  ⟨[], M.eval_nil⟩

/-- Reachability is preserved under single-letter transitions. -/
theorem IsReachable.step {M : DFA α Q} {q : Q} (hq : M.IsReachable q) (a : α) :
    M.IsReachable (M.step q a) := by
  obtain ⟨u, rfl⟩ := hq
  exact ⟨u ++ [a], M.eval_append_singleton u a⟩

/-- Reachability is preserved under extended word transitions. -/
theorem IsReachable.evalFrom {M : DFA α Q} {q : Q} (hq : M.IsReachable q) (w : List α) :
    M.IsReachable (M.evalFrom q w) := by
  obtain ⟨u, rfl⟩ := hq
  exact ⟨u ++ w, by simp [DFA.eval, DFA.evalFrom_of_append]⟩

/-- A state `q` of a `DFA` `M` can reach an accepting state (`M.CanAccept q`) if some word
starting from `q` lands in `M.accept`. -/
def CanAccept (M : DFA α Q) (q : Q) : Prop :=
  ∃ v : List α, M.evalFrom q v ∈ M.accept

/-- Definitional unfolding of `DFA.CanAccept`. -/
theorem canAccept_def (M : DFA α Q) (q : Q) :
    M.CanAccept q = (∃ v : List α, M.evalFrom q v ∈ M.accept) := by rfl

/-- Characterization of `DFA.CanAccept`. -/
@[simp, grind =]
theorem canAccept_iff (M : DFA α Q) (q : Q) :
    M.CanAccept q ↔ ∃ v : List α, M.evalFrom q v ∈ M.accept := by rfl

/-- Every accepting state satisfies `DFA.CanAccept`. -/
theorem canAccept_of_mem_accept {M : DFA α Q} {q : Q} (hq : q ∈ M.accept) :
    M.CanAccept q :=
  ⟨[], by simpa⟩

/-- If `M.step q a` can accept, then `q` can accept. -/
theorem CanAccept.of_step {M : DFA α Q} {q : Q} {a : α} (h : M.CanAccept (M.step q a)) :
    M.CanAccept q := by
  obtain ⟨v, hv⟩ := h
  exact ⟨a :: v, hv⟩

/-- If `M.evalFrom q w` can accept, then `q` can accept. -/
theorem CanAccept.of_evalFrom {M : DFA α Q} {q : Q} {w : List α}
    (h : M.CanAccept (M.evalFrom q w)) : M.CanAccept q := by
  obtain ⟨v, hv⟩ := h
  exact ⟨w ++ v, by simpa [DFA.evalFrom_of_append] using hv⟩

/-- A state `q` of a `DFA` `M` is *useful* if it is reachable from `M.start` and can reach an
accepting state. -/
def IsUseful (M : DFA α Q) (q : Q) : Prop :=
  M.IsReachable q ∧ M.CanAccept q

/-- Definitional unfolding of `DFA.IsUseful`. -/
theorem isUseful_def (M : DFA α Q) (q : Q) :
    M.IsUseful q = (M.IsReachable q ∧ M.CanAccept q) := by rfl

/-- Characterization of `DFA.IsUseful`. -/
@[simp, grind =]
theorem isUseful_iff (M : DFA α Q) (q : Q) :
    M.IsUseful q ↔ M.IsReachable q ∧ M.CanAccept q := by rfl

/-- The set of useful states of a `DFA` `M`. -/
def usefulStates (M : DFA α Q) : Set Q := {q | M.IsUseful q}

/-- Definitional unfolding of `DFA.usefulStates`. -/
theorem usefulStates_def (M : DFA α Q) : M.usefulStates = {q | M.IsUseful q} := by rfl

/-- Membership characterization for `DFA.usefulStates`. -/
@[simp, grind =]
theorem mem_usefulStates_iff (M : DFA α Q) (q : Q) : q ∈ M.usefulStates ↔ M.IsUseful q := by
  rfl

/-- The initial state of `M` is useful if and only if `M.accepts` is nonempty. -/
theorem isUseful_start_iff (M : DFA α Q) :
    M.IsUseful M.start ↔ (M.accepts : Set (List α)).Nonempty := by
  refine ⟨fun ⟨_, v, hv⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨M.isReachable_start, v, hv⟩⟩

/-- If `q` is reachable and `M.step q a` can accept, then `M.step q a` is useful. -/
theorem isUseful_step_of_canAccept {M : DFA α Q} {q : Q} {a : α}
    (hq : M.IsReachable q) (ha : M.CanAccept (M.step q a)) : M.IsUseful (M.step q a) :=
  ⟨hq.step a, ha⟩

private lemma evalFrom_flatten_replicate {M : DFA α Q} {q : Q} {w : List α}
    (hloop : M.evalFrom q w = q) :
    ∀ k : ℕ, M.evalFrom q (List.replicate k w).flatten = q
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, DFA.evalFrom_of_append, hloop]
    exact evalFrom_flatten_replicate hloop k

/-- In a `DFA` recognizing a finite language, no nonempty word maps a useful state back to
itself. -/
theorem not_evalFrom_self_of_finite_accepts_of_isUseful {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q : Q} (hq : M.IsUseful q)
    {w : List α} (hw : w ≠ []) : M.evalFrom q w ≠ q := by
  intro hloop
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hq
  let f : ℕ → List α := fun k ↦ u ++ (List.replicate k w).flatten ++ v
  have hmem : ∀ k : ℕ, f k ∈ (M.accepts : Set (List α)) := fun k ↦ by
    change M.eval (f k) ∈ M.accept
    dsimp only [f]
    rw [DFA.eval, List.append_assoc, DFA.evalFrom_of_append, ← DFA.eval, hu,
      DFA.evalFrom_of_append, evalFrom_flatten_replicate hloop k]
    exact hv
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hlen := congrArg List.length heq
    have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
    simp only [f, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hlen
    nlinarith
  exact Set.not_infinite.mpr hfin (Set.infinite_of_injective_forall_mem hinj hmem)

/-- In a `DFA` recognizing a finite language, no useful state has a self-loop transition. -/
theorem step_ne_self_of_finite_accepts_of_isUseful {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q : Q} (hq : M.IsUseful q) (a : α) :
    M.step q a ≠ q := by
  simpa using not_evalFrom_self_of_finite_accepts_of_isUseful hfin hq (w := [a]) (by simp)

/-- In a `DFA` recognizing a finite language, if there is a transition from a useful state `q₁` to
`q₂`, there can be no transition back from `q₂` to `q₁`. -/
theorem not_step_step_of_finite_accepts_of_isUseful {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q₁ q₂ : Q} (hq₁ : M.IsUseful q₁)
    {a b : α} (hab : M.step q₁ a = q₂) : M.step q₂ b ≠ q₁ := by
  intro hba
  have hloop : M.evalFrom q₁ [a, b] = q₁ := by simp [hab, hba]
  exact not_evalFrom_self_of_finite_accepts_of_isUseful hfin hq₁ (w := [a, b]) (by simp) hloop

/-- In a `DFA` accepting a finite language, the language accepted from any reachable state `q` is
also finite. -/
theorem finite_acceptsFrom_of_finite_accepts_of_isReachable {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q : Q} (hq : M.IsReachable q) :
    (M.acceptsFrom q : Set (List α)).Finite := by
  obtain ⟨u, hu⟩ := hq
  refine (hfin.preimage (f := fun v ↦ u ++ v) fun v₁ _ v₂ _ h ↦
    List.append_cancel_left h).subset ?_
  intro v hv
  change M.eval (u ++ v) ∈ M.accept
  rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, hu]
  exact hv

/-- In a `DFA` accepting a finite language, the language accepted from any useful state `q` is
finite (and nonempty). -/
theorem finite_acceptsFrom_of_finite_accepts_of_isUseful {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q : Q} (hq : M.IsUseful q) :
    (M.acceptsFrom q : Set (List α)).Finite :=
  finite_acceptsFrom_of_finite_accepts_of_isReachable hfin hq.1

end UsefulStates

end DFA

namespace Automata

/-- A probabilistic finite-state automaton (PFA) over finite input alphabet `α` and finite state
space `Q`: consists of transition relation `delta`, initial distribution `init`, transition
probabilities `trans` supported on `delta`, and final halting probabilities `final`, summing to `1`
initially and at every state. -/
@[ext]
structure PFA (α : Type*) (Q : Type*) [Fintype α] [Fintype Q] where
  /-- Allowed transition relation `delta q a q'`. -/
  delta : Q → α → Q → Prop
  /-- Initial-state probability assignment `I(q)`. -/
  init : Q → ℝ
  /-- Transition probability assignment `P(q, a, q')`. -/
  trans : Q → α → Q → ℝ
  /-- Final (halting) probability assignment `F(q)`. -/
  final : Q → ℝ
  /-- Nonnegativity of initial probabilities. -/
  init_nonneg : ∀ q, 0 ≤ init q
  /-- Nonnegativity of transition probabilities. -/
  trans_nonneg : ∀ q a q', 0 ≤ trans q a q'
  /-- Nonnegativity of final probabilities. -/
  final_nonneg : ∀ q, 0 ≤ final q
  /-- Transitions outside `delta` have probability `0`. -/
  trans_eq_zero_of_not_delta : ∀ q a q', ¬ delta q a q' → trans q a q' = 0
  /-- Initial probabilities sum to `1`. -/
  sum_init : ∑ q : Q, init q = 1
  /-- At every state `q`, halting plus all outgoing transitions sum to `1`. -/
  sum_step : ∀ q : Q, final q + ∑ a : α, ∑ q' : Q, trans q a q' = 1

namespace PFA

section Basic

variable {α Q : Type*} [Fintype α] [Fintype Q]

/-- Any `PFA` has a nonempty state space because `∑ q, A.init q = 1`. -/
theorem nonempty_state (A : PFA α Q) : Nonempty Q := by
  by_contra h
  have : IsEmpty Q := not_nonempty_iff.mp h
  have hs := A.sum_init
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  exact zero_ne_one hs

/-- Every initial probability is at most `1`. -/
theorem init_le_one (A : PFA α Q) (q : Q) : A.init q ≤ 1 := by
  rw [← A.sum_init]
  exact Finset.single_le_sum (fun r _ ↦ A.init_nonneg r) (Finset.mem_univ q)

/-- Every final halting probability is at most `1`. -/
theorem final_le_one (A : PFA α Q) (q : Q) : A.final q ≤ 1 := by
  have hs := A.sum_step q
  have hsum : 0 ≤ ∑ a : α, ∑ q' : Q, A.trans q a q' :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun q' _ ↦ A.trans_nonneg q a q'
  linarith

/-- Every transition probability is at most `1`. -/
theorem trans_le_one (A : PFA α Q) (q : Q) (a : α) (q' : Q) : A.trans q a q' ≤ 1 := by
  have hs := A.sum_step q
  have h1 : A.trans q a q' ≤ ∑ r : Q, A.trans q a r :=
    Finset.single_le_sum (fun r _ ↦ A.trans_nonneg q a r) (Finset.mem_univ q')
  have h2 : ∑ r : Q, A.trans q a r ≤ ∑ b : α, ∑ r : Q, A.trans q b r :=
    Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun r _ ↦ A.trans_nonneg q b r)
      (Finset.mem_univ a)
  linarith [A.final_nonneg q]

/-- A `PFA` is a deterministic probabilistic finite automaton (`IsDPFA`) if some initial state
`q₀` has `init q₀ = 1` and for every `(q, a)` there is at most one `q'` with `delta q a q'`. -/
def IsDPFA (A : PFA α Q) : Prop :=
  (∃ q₀ : Q, A.init q₀ = 1) ∧ ∀ q : Q, ∀ a : α, Set.Subsingleton {q' : Q | A.delta q a q'}

/-- Definitional unfolding of `PFA.IsDPFA`. -/
theorem isDPFA_def (A : PFA α Q) :
    A.IsDPFA =
      ((∃ q₀ : Q, A.init q₀ = 1) ∧ ∀ q : Q, ∀ a : α, Set.Subsingleton {q' : Q | A.delta q a q'}) :=
  by rfl

/-- Characterization of `PFA.IsDPFA`. -/
@[simp, grind =]
theorem isDPFA_iff (A : PFA α Q) :
    A.IsDPFA ↔
      (∃ q₀ : Q, A.init q₀ = 1) ∧ ∀ q : Q, ∀ a : α, Set.Subsingleton {q' : Q | A.delta q a q'} :=
  by rfl

/-- If `A.init q₀ = 1`, then `A.init q = 0` for all `q ≠ q₀`. -/
theorem init_eq_zero_of_ne (A : PFA α Q) {q₀ q : Q} (hq₀ : A.init q₀ = 1) (hq : q ≠ q₀) :
    A.init q = 0 := by
  classical
  have hsum := A.sum_init
  rw [← Finset.add_sum_erase Finset.univ A.init (Finset.mem_univ q₀), hq₀] at hsum
  have hrest : ∑ r ∈ Finset.univ.erase q₀, A.init r = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ A.init_nonneg r).mp hrest q
    (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)

/-- Canonical constructor for a deterministic probabilistic finite automaton (`DPFA`) from a
partial deterministic transition function `step : Q → α → Option Q`, start state `start`,
transition probabilities `transProb`, and halting probabilities `finalProb`. -/
noncomputable def ofDet (step : Q → α → Option Q) (start : Q)
    (transProb : Q → α → ℝ) (finalProb : Q → ℝ)
    (htrans_nonneg : ∀ q a, 0 ≤ transProb q a)
    (htrans_none : ∀ q a, step q a = none → transProb q a = 0)
    (hfinal_nonneg : ∀ q, 0 ≤ finalProb q)
    (hsum : ∀ q, finalProb q + ∑ a : α, transProb q a = 1) : PFA α Q where
  delta q a q' := step q a = some q'
  init q := @ite ℝ (q = start) (Classical.propDecidable _) 1 0
  trans q a q' := @ite ℝ (step q a = some q') (Classical.propDecidable _) (transProb q a) 0
  final := finalProb
  init_nonneg q := by split_ifs <;> norm_num
  trans_nonneg q a q' := by split_ifs; exacts [htrans_nonneg q a, le_rfl]
  final_nonneg := hfinal_nonneg
  trans_eq_zero_of_not_delta q a q' h := by simp [h]
  sum_init := by
    rw [Finset.sum_eq_single start]
    · simp
    · intro q _ hq
      split_ifs <;> [exact False.elim (hq ‹_›); rfl]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ start))
  sum_step q := by
    have hrow : ∀ a : α,
        (∑ q' : Q, @ite ℝ (step q a = some q') (Classical.propDecidable _) (transProb q a) 0) =
          transProb q a := by
      intro a
      cases hqa : step q a with
      | none =>
        rw [htrans_none q a hqa]
        exact Finset.sum_eq_zero fun q' _ ↦ by split_ifs <;> simp_all
      | some r =>
        rw [Finset.sum_eq_single r]
        · split_ifs with h
          · rfl
          · exact False.elim (h rfl)
        · intro q' _ hne
          split_ifs with h
          · exact False.elim (hne (Option.some.inj h).symm)
          · rfl
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ r))
    simp_rw [hrow]
    exact hsum q

/-- `PFA.ofDet` always satisfies `PFA.IsDPFA`. -/
theorem isDPFA_ofDet (step : Q → α → Option Q) (start : Q)
    (transProb : Q → α → ℝ) (finalProb : Q → ℝ)
    (htrans_nonneg : ∀ q a, 0 ≤ transProb q a)
    (htrans_none : ∀ q a, step q a = none → transProb q a = 0)
    (hfinal_nonneg : ∀ q, 0 ≤ finalProb q)
    (hsum : ∀ q, finalProb q + ∑ a : α, transProb q a = 1) :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).IsDPFA := by
  refine ⟨⟨start, by
    dsimp [ofDet]
    split_ifs with h
    · rfl
    · exact False.elim (h rfl)⟩, ?_⟩
  intro q a q₁ h₁ q₂ h₂
  simp only [ofDet, Set.mem_ofPred_eq] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Evaluation of `trans` on `(ofDet ...)` when `step q a = some q'`. -/
theorem trans_ofDet_eq_some {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg htrans_none hfinal_nonneg hsum} {q q' : Q} {a : α}
    (h : step q a = some q') :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).trans
      q a q' = transProb q a := by
  dsimp [ofDet]
  rw [h]
  split_ifs with h'
  · rfl
  · exact False.elim (h' rfl)

/-- Evaluation of `final` on `(ofDet ...)`. -/
@[simp, grind =]
theorem final_ofDet {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg htrans_none hfinal_nonneg hsum} (q : Q) :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).final q =
      finalProb q := by rfl

/-- Transition relation on `(ofDet ...)`. -/
@[simp, grind =]
theorem delta_ofDet {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg htrans_none hfinal_nonneg hsum} (q : Q) (a : α) (q' : Q) :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).delta
      q a q' ↔ step q a = some q' := by rfl

/-- Initial probability at `start` on `(ofDet ...)`. -/
@[simp, grind =]
theorem init_ofDet_self {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg htrans_none hfinal_nonneg hsum} :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).init
      start = 1 := by
  dsimp [ofDet]
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

/-- Initial probability off `start` on `(ofDet ...)`. -/
theorem init_ofDet_of_ne {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg htrans_none hfinal_nonneg hsum} {q : Q} (hq : q ≠ start) :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).init q =
      0 := by
  dsimp [ofDet]
  split_ifs with h
  · exact False.elim (hq h)
  · rfl

/-- Evaluation of `trans` on `(ofDet ...)` when `step q a = none`. -/
theorem trans_ofDet_eq_none {step : Q → α → Option Q} {start : Q}
    {transProb : Q → α → ℝ} {finalProb : Q → ℝ}
    {htrans_nonneg htrans_none hfinal_nonneg hsum} {q q' : Q} {a : α}
    (h : step q a = none) :
    (ofDet step start transProb finalProb htrans_nonneg htrans_none hfinal_nonneg hsum).trans
      q a q' = 0 := by
  dsimp [ofDet]
  rw [h]
  split_ifs <;> simp at *

end Basic

section DetEval

variable {α Q : Type*}

/-- Extended partial transition evaluation for a partial deterministic automaton `step`. -/
def evalOpt (step : Q → α → Option Q) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: x => (step q a).bind fun r ↦ evalOpt step r x

/-- Base-case evaluation of `evalOpt` on the empty word. -/
@[simp, grind =]
theorem evalOpt_nil (step : Q → α → Option Q) (q : Q) : evalOpt step q [] = some q := by rfl

/-- Step equation for `evalOpt` on `a :: x`. -/
@[simp, grind =]
theorem evalOpt_cons (step : Q → α → Option Q) (q : Q) (a : α) (x : List α) :
    evalOpt step q (a :: x) = (step q a).bind fun r ↦ evalOpt step r x := by rfl

/-- Concatenation law for `evalOpt`. -/
theorem evalOpt_append (step : Q → α → Option Q) (q : Q) (u v : List α) :
    evalOpt step q (u ++ v) = (evalOpt step q u).bind fun r ↦ evalOpt step r v := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    cases h : step q a <;> simp [h, ih]

/-- Product of transition weights along a partial deterministic run, returning `0` if any step
yields `none`. -/
def detPrefixProd (step : Q → α → Option Q) (transProb : Q → α → ℝ) : Q → List α → ℝ
  | _, [] => 1
  | q, a :: x =>
    match step q a with
    | none => 0
    | some r => transProb q a * detPrefixProd step transProb r x

/-- Base-case evaluation of `detPrefixProd` on the empty word. -/
@[simp, grind =]
theorem detPrefixProd_nil (step : Q → α → Option Q) (transProb : Q → α → ℝ) (q : Q) :
    detPrefixProd step transProb q [] = 1 := by rfl

/-- Cons step for `detPrefixProd` when `step q a = none`. -/
theorem detPrefixProd_cons_none {step : Q → α → Option Q} (transProb : Q → α → ℝ)
    {q : Q} {a : α} (h : step q a = none) (x : List α) :
    detPrefixProd step transProb q (a :: x) = 0 := by
  simp [detPrefixProd, h]

/-- Cons step for `detPrefixProd` when `step q a = some r`. -/
theorem detPrefixProd_cons_some {step : Q → α → Option Q} (transProb : Q → α → ℝ)
    {q r : Q} {a : α} (h : step q a = some r) (x : List α) :
    detPrefixProd step transProb q (a :: x) =
      transProb q a * detPrefixProd step transProb r x := by
  simp [detPrefixProd, h]

/-- Multiplicativity of `detPrefixProd` along word concatenation when the prefix run succeeds. -/
theorem detPrefixProd_append_of_evalOpt {step : Q → α → Option Q} (transProb : Q → α → ℝ)
    {q r : Q} {u : List α} (hu : evalOpt step q u = some r) (v : List α) :
    detPrefixProd step transProb q (u ++ v) =
      detPrefixProd step transProb q u * detPrefixProd step transProb r v := by
  induction u generalizing q with
  | nil =>
    simp only [evalOpt_nil, Option.some.injEq] at hu
    subst hu
    simp
  | cons a u ih =>
    cases h : step q a with
    | none => simp [h] at hu
    | some q₁ =>
      simp only [evalOpt_cons, h, Option.bind_some] at hu
      simp [detPrefixProd, h, ih hu, mul_assoc]

/-- Word probability weight induced by a partial deterministic transition step, transition
weights `transProb`, and halting weights `finalProb`. -/
def detWordWeight (step : Q → α → Option Q) (transProb : Q → α → ℝ)
    (finalProb : Q → ℝ) : Q → List α → ℝ
  | q, [] => finalProb q
  | q, a :: x =>
    match step q a with
    | none => 0
    | some r => transProb q a * detWordWeight step transProb finalProb r x

/-- Base-case evaluation of `detWordWeight` on the empty word. -/
@[simp, grind =]
theorem detWordWeight_nil (step : Q → α → Option Q) (transProb : Q → α → ℝ)
    (finalProb : Q → ℝ) (q : Q) :
    detWordWeight step transProb finalProb q [] = finalProb q := by rfl

/-- Cons step for `detWordWeight` when `step q a = none`. -/
theorem detWordWeight_cons_none {step : Q → α → Option Q} (transProb : Q → α → ℝ)
    (finalProb : Q → ℝ) {q : Q} {a : α} (h : step q a = none) (x : List α) :
    detWordWeight step transProb finalProb q (a :: x) = 0 := by
  simp [detWordWeight, h]

/-- Cons step for `detWordWeight` when `step q a = some r`. -/
theorem detWordWeight_cons_some {step : Q → α → Option Q} (transProb : Q → α → ℝ)
    (finalProb : Q → ℝ) {q r : Q} {a : α} (h : step q a = some r) (x : List α) :
    detWordWeight step transProb finalProb q (a :: x) =
      transProb q a * detWordWeight step transProb finalProb r x := by
  simp [detWordWeight, h]

/-- If `evalOpt step q x = none`, then `detWordWeight` vanishes on `x`. -/
theorem detWordWeight_eq_zero_of_evalOpt_none {step : Q → α → Option Q}
    (transProb : Q → α → ℝ) (finalProb : Q → ℝ) {q : Q} {x : List α}
    (hx : evalOpt step q x = none) :
    detWordWeight step transProb finalProb q x = 0 := by
  induction x generalizing q with
  | nil => simp at hx
  | cons a x ih =>
    cases h : step q a with
    | none => simp [detWordWeight, h]
    | some r =>
      simp only [evalOpt_cons, h, Option.bind_some] at hx
      simp [detWordWeight, h, ih hx]

/-- When `evalOpt step q x = some r`, `detWordWeight` factors as `detPrefixProd * finalProb r`. -/
theorem detWordWeight_eq_detPrefixProd_mul_finalProb {step : Q → α → Option Q}
    (transProb : Q → α → ℝ) (finalProb : Q → ℝ) {q r : Q} {x : List α}
    (hx : evalOpt step q x = some r) :
    detWordWeight step transProb finalProb q x =
      detPrefixProd step transProb q x * finalProb r := by
  induction x generalizing q with
  | nil =>
    simp only [evalOpt_nil, Option.some.injEq] at hx
    subst hx
    simp
  | cons a x ih =>
    cases h : step q a with
    | none => simp [h] at hx
    | some q₁ =>
      simp only [evalOpt_cons, h, Option.bind_some] at hx
      simp [detWordWeight, detPrefixProd, h, ih hx, mul_assoc]

end DetEval

section PathsAndProbabilities

variable {α Q : Type*} [Fintype α] [Fintype Q] (A : PFA α Q)

/-- An explicit transition-respecting path in `A` spelling a word `x : List α`. -/
@[ext]
structure Path (x : List α) where
  /-- Sequence of visited states `(s₀, s₁, ..., sₖ)`. -/
  states : Fin (x.length + 1) → Q
  /-- Every consecutive step `(sⱼ, x[j], sⱼ₊₁)` belongs to `A.delta`. -/
  mem_delta : ∀ j : Fin x.length, A.delta (states j.castSucc) (x[j]) (states j.succ)

/-- Finite-type instance on `A.Path x` induced by `Fin (x.length + 1) → Q`. -/
noncomputable instance instFintypePath (x : List α) : Fintype (A.Path x) := by
  classical
  let e : {s : Fin (x.length + 1) → Q //
      ∀ j : Fin x.length, A.delta (s j.castSucc) (x[j]) (s j.succ)} ≃ A.Path x :=
    { toFun := fun s ↦ ⟨s.val, s.property⟩
      invFun := fun θ ↦ ⟨θ.states, θ.mem_delta⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.ofEquiv _ e

/-- Probability `Pr_A(θ)` of generating a path `θ` in `A`. -/
def Path.prob {x : List α} (θ : A.Path x) : ℝ :=
  A.init (θ.states 0) *
    (∏ j : Fin x.length, A.trans (θ.states j.castSucc) (x[j]) (θ.states j.succ)) *
    A.final (θ.states (Fin.last x.length))

/-- Definitional unfolding of `Path.prob`. -/
theorem Path.prob_def {x : List α} (θ : A.Path x) :
    θ.prob = A.init (θ.states 0) *
      (∏ j : Fin x.length, A.trans (θ.states j.castSucc) (x[j]) (θ.states j.succ)) *
      A.final (θ.states (Fin.last x.length)) := by rfl

/-- Path probability of any sequence of states `s : Fin (x.length + 1) → Q` spelling `x : List α`.
Entries off `A.delta` automatically yield `0`. -/
def stateSeqProb (x : List α) (s : Fin (x.length + 1) → Q) : ℝ :=
  A.init (s 0) *
    (∏ j : Fin x.length, A.trans (s j.castSucc) (x[j]) (s j.succ)) *
    A.final (s (Fin.last x.length))

/-- Definitional unfolding of `PFA.stateSeqProb`. -/
theorem stateSeqProb_def (x : List α) (s : Fin (x.length + 1) → Q) :
    A.stateSeqProb x s =
      A.init (s 0) *
        (∏ j : Fin x.length, A.trans (s j.castSucc) (x[j]) (s j.succ)) *
        A.final (s (Fin.last x.length)) := by rfl

/-- `stateSeqProb` agrees with `Path.prob` on any `Path`. -/
@[simp, grind =]
theorem Path.prob_eq_stateSeqProb {x : List α} (θ : A.Path x) :
    θ.prob = A.stateSeqProb x θ.states := by rfl

/-- Every `stateSeqProb` is nonnegative. -/
theorem stateSeqProb_nonneg (x : List α) (s : Fin (x.length + 1) → Q) :
    0 ≤ A.stateSeqProb x s := by
  refine mul_nonneg (mul_nonneg (A.init_nonneg _) ?_) (A.final_nonneg _)
  exact Finset.prod_nonneg fun j _ ↦ A.trans_nonneg _ _ _

/-- If `s` violates `A.delta` at some step, `A.stateSeqProb x s = 0`. -/
theorem stateSeqProb_eq_zero_of_not_delta {x : List α} {s : Fin (x.length + 1) → Q}
    {j : Fin x.length} (hj : ¬ A.delta (s j.castSucc) (x[j]) (s j.succ)) :
    A.stateSeqProb x s = 0 := by
  have hprod : ∏ i : Fin x.length, A.trans (s i.castSucc) (x[i]) (s i.succ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (A.trans_eq_zero_of_not_delta _ _ _ hj)
  rw [stateSeqProb_def, hprod, mul_zero, zero_mul]

/-- Total probability assigned by `A` to generating a finite word `x : List α`. -/
def wordProb (x : List α) : ℝ :=
  ∑ s : Fin (x.length + 1) → Q, A.stateSeqProb x s

/-- Definitional unfolding of `PFA.wordProb`. -/
theorem wordProb_def (x : List α) :
    A.wordProb x = ∑ s : Fin (x.length + 1) → Q, A.stateSeqProb x s := by rfl

/-- `wordProb` is nonnegative on every word. -/
theorem wordProb_nonneg (x : List α) : 0 ≤ A.wordProb x :=
  Finset.sum_nonneg fun s _ ↦ A.stateSeqProb_nonneg x s

/-- Summing `θ.prob` over transition-respecting paths `θ : A.Path x` equals `A.wordProb x`. -/
theorem sum_path_prob_eq_wordProb (x : List α) :
    ∑ θ : A.Path x, θ.prob = A.wordProb x := by
  classical
  let filt := Finset.univ.filter (fun s : Fin (x.length + 1) → Q ↦
    ∀ j : Fin x.length, A.delta (s j.castSucc) (x[j]) (s j.succ))
  let e : A.Path x ≃ filt :=
    { toFun := fun θ ↦ ⟨θ.states, Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ.mem_delta⟩⟩
      invFun := fun s ↦ ⟨s.val, (Finset.mem_filter.mp s.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp_rw [Path.prob_eq_stateSeqProb]
  rw [Fintype.sum_equiv e (fun θ ↦ A.stateSeqProb x θ.states)
      (fun s ↦ A.stateSeqProb x s.val) (fun _ ↦ rfl)]
  change ∑ s ∈ filt.attach, A.stateSeqProb x s.val = A.wordProb x
  rw [Finset.sum_attach filt (fun s ↦ A.stateSeqProb x s), wordProb_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin (x.length + 1) → Q ↦
        ∀ j : Fin x.length, A.delta (s j.castSucc) (x[j]) (s j.succ))]
  have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin (x.length + 1) → Q ↦
      ¬ ∀ j : Fin x.length, A.delta (s j.castSucc) (x[j]) (s j.succ)),
      A.stateSeqProb x s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hnot : ∃ j : Fin x.length, ¬ A.delta (s j.castSucc) (x[j]) (s j.succ) := by
      simpa using (Finset.mem_filter.mp hs).2
    obtain ⟨j, hj⟩ := hnot
    exact A.stateSeqProb_eq_zero_of_not_delta hj
  rw [hzero, add_zero]

/-- A state sequence `s` for `x : List α` is a *valid (positive-probability) path* in `A` if
`0 < A.stateSeqProb x s`. -/
def PositiveStateSeq (x : List α) (s : Fin (x.length + 1) → Q) : Prop :=
  0 < A.stateSeqProb x s

/-- Definitional unfolding of `PFA.PositiveStateSeq`. -/
theorem positiveStateSeq_def (x : List α) (s : Fin (x.length + 1) → Q) :
    A.PositiveStateSeq x s = (0 < A.stateSeqProb x s) := by rfl

/-- Characterization of `PFA.PositiveStateSeq` in terms of positive initial, transition, and
final probabilities and `A.delta` membership. -/
theorem positiveStateSeq_iff {x : List α} {s : Fin (x.length + 1) → Q} :
    A.PositiveStateSeq x s ↔
      0 < A.init (s 0) ∧
      (∀ j : Fin x.length, A.delta (s j.castSucc) (x[j]) (s j.succ) ∧
        0 < A.trans (s j.castSucc) (x[j]) (s j.succ)) ∧
      0 < A.final (s (Fin.last x.length)) := by
  rw [positiveStateSeq_def, stateSeqProb_def]
  constructor
  · intro hpos
    have hprod_nn : 0 ≤ ∏ j : Fin x.length, A.trans (s j.castSucc) (x[j]) (s j.succ) :=
      Finset.prod_nonneg fun j _ ↦ A.trans_nonneg _ _ _
    have h12 : 0 < A.init (s 0) *
        (∏ j : Fin x.length, A.trans (s j.castSucc) (x[j]) (s j.succ)) :=
      pos_of_mul_pos_left hpos (A.final_nonneg _)
    have hf : 0 < A.final (s (Fin.last x.length)) :=
      pos_of_mul_pos_right hpos (mul_nonneg (A.init_nonneg _) hprod_nn)
    have hi : 0 < A.init (s 0) := pos_of_mul_pos_left h12 hprod_nn
    have hprod_pos : 0 < ∏ j : Fin x.length, A.trans (s j.castSucc) (x[j]) (s j.succ) :=
      pos_of_mul_pos_right h12 (A.init_nonneg _)
    refine ⟨hi, fun j ↦ ?_, hf⟩
    have htj : 0 < A.trans (s j.castSucc) (x[j]) (s j.succ) := by
      by_contra hle
      have h0 : A.trans (s j.castSucc) (x[j]) (s j.succ) = 0 :=
        le_antisymm (not_lt.mp hle) (A.trans_nonneg _ _ _)
      have hz : ∏ i : Fin x.length, A.trans (s i.castSucc) (x[i]) (s i.succ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) h0
      linarith
    have hdel : A.delta (s j.castSucc) (x[j]) (s j.succ) := by
      by_contra hnot
      have h0 := A.trans_eq_zero_of_not_delta _ _ _ hnot
      linarith
    exact ⟨hdel, htj⟩
  · rintro ⟨hi, hstep, hf⟩
    exact mul_pos (mul_pos hi (Finset.prod_pos fun j _ ↦ (hstep j).2)) hf

/-- A state `q : Q` of `A` is *useful* if it appears in at least one positive-probability path of
`A`. -/
def IsUseful (q : Q) : Prop :=
  ∃ (x : List α) (s : Fin (x.length + 1) → Q),
    A.PositiveStateSeq x s ∧ ∃ i : Fin (x.length + 1), s i = q

/-- Definitional unfolding of `PFA.IsUseful`. -/
theorem isUseful_def (q : Q) :
    A.IsUseful q =
      (∃ (x : List α) (s : Fin (x.length + 1) → Q),
        A.PositiveStateSeq x s ∧ ∃ i : Fin (x.length + 1), s i = q) := by rfl

/-- Characterization of `PFA.IsUseful`. -/
@[simp, grind =]
theorem isUseful_iff (q : Q) :
    A.IsUseful q ↔
      ∃ (x : List α) (s : Fin (x.length + 1) → Q),
        A.PositiveStateSeq x s ∧ ∃ i : Fin (x.length + 1), s i = q := by rfl

/-- A `PFA` `A` is *consistent* if `A.wordProb` is summable over `List α` and its total probability
mass equals `1`. -/
def IsConsistent : Prop :=
  Summable A.wordProb ∧ ∑' x : List α, A.wordProb x = 1

/-- Definitional unfolding of `PFA.IsConsistent`. -/
theorem isConsistent_def :
    A.IsConsistent = (Summable A.wordProb ∧ ∑' x : List α, A.wordProb x = 1) := by rfl

/-- Characterization of `PFA.IsConsistent`. -/
@[simp, grind =]
theorem isConsistent_iff :
    A.IsConsistent ↔ Summable A.wordProb ∧ ∑' x : List α, A.wordProb x = 1 := by rfl

/-- In a deterministic `PFA` (`A.IsDPFA`), any two positive-probability paths for the same word
`x` coincide. -/
theorem stateSeqProb_eq_of_isDPFA {A : PFA α Q} (hdet : A.IsDPFA) {x : List α}
    {s₁ s₂ : Fin (x.length + 1) → Q} (h₁ : A.PositiveStateSeq x s₁)
    (h₂ : A.PositiveStateSeq x s₂) : s₁ = s₂ := by
  have h1' := A.positiveStateSeq_iff.mp h₁
  have h2' := A.positiveStateSeq_iff.mp h₂
  obtain ⟨q₀, hq₀⟩ := hdet.1
  have hzero : s₁ 0 = s₂ 0 := by
    have hs1 : s₁ 0 = q₀ := by
      by_contra hne
      have h0 := A.init_eq_zero_of_ne hq₀ hne
      linarith [h1'.1]
    have hs2 : s₂ 0 = q₀ := by
      by_contra hne
      have h0 := A.init_eq_zero_of_ne hq₀ hne
      linarith [h2'.1]
    exact hs1.trans hs2.symm
  ext i
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact hzero
  | succ k ih =>
    have hklt : k < x.length := by omega
    have hind : s₁ ⟨k, Nat.lt_succ_of_lt hklt⟩ = s₂ ⟨k, Nat.lt_succ_of_lt hklt⟩ :=
      ih (Nat.lt_succ_of_lt hklt)
    have hd1 : A.delta (s₁ ⟨k, Nat.lt_succ_of_lt hklt⟩) (x[k]) (s₁ ⟨k + 1, hk⟩) :=
      (h1'.2.1 ⟨k, hklt⟩).1
    have hd2 : A.delta (s₂ ⟨k, Nat.lt_succ_of_lt hklt⟩) (x[k]) (s₂ ⟨k + 1, hk⟩) :=
      (h2'.2.1 ⟨k, hklt⟩).1
    rw [← hind] at hd2
    exact hdet.2 _ _ hd1 hd2

/-- In a `DPFA`, if `s` is a positive-probability path for `x`, then
`A.wordProb x = A.stateSeqProb x s`. -/
theorem wordProb_eq_stateSeqProb_of_isDPFA {A : PFA α Q} (hdet : A.IsDPFA) {x : List α}
    {s : Fin (x.length + 1) → Q} (hs : A.PositiveStateSeq x s) :
    A.wordProb x = A.stateSeqProb x s := by
  rw [wordProb_def, Finset.sum_eq_single s]
  · intro s' _ hne
    by_contra hnz
    have hpos : A.PositiveStateSeq x s' :=
      lt_of_le_of_ne (A.stateSeqProb_nonneg x s') (Ne.symm hnz)
    exact hne (stateSeqProb_eq_of_isDPFA hdet hpos hs)
  · intro hmem; exact False.elim (hmem (Finset.mem_univ s))

/-- If `A.wordProb x` is positive, then there exists a positive-probability state sequence for
`x`. -/
theorem exists_positiveStateSeq_of_wordProb_pos {A : PFA α Q} {x : List α}
    (hx : 0 < A.wordProb x) : ∃ s : Fin (x.length + 1) → Q, A.PositiveStateSeq x s := by
  by_contra h
  push Not at h
  have hzero : A.wordProb x = 0 := by
    rw [wordProb_def]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    exact le_antisymm (not_lt.mp (h s)) (A.stateSeqProb_nonneg x s)
  linarith

end PathsAndProbabilities

end PFA

end Automata
