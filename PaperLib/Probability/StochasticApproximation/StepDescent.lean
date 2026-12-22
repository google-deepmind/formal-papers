module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Expanding-Truncation Recursions and Closed-Set Step-Descent Convergence

Chen's expanding-truncation stochastic approximation state-and-index recursion, finite-reset
stabilization under bounded truncation indices, Andrieu–Moulines–Priouret closed-set and
finite-interval step-descent localization lemmas, and convergence of bounded small-step sequences
whose cluster sets have empty interior.

## Main declarations

* `ProbabilityTheory.expandingTruncationPair`, `ProbabilityTheory.expandingTruncationIter`,
  `ProbabilityTheory.expandingTruncationIndex`, `ProbabilityTheory.expandingTruncationReset`:
  recursive state-and-index pair, state iterate, cumulative reset counter, and reset event.
* `ProbabilityTheory.expandingTruncationIndex_mono`,
  `ProbabilityTheory.expandingTruncationIter_mem`,
  `ProbabilityTheory.expandingTruncation_eventually_const_of_bddAbove`: monotonicity, truncation-set
  invariance, and eventual stabilization when the reset counter is bounded above.
* `ProbabilityTheory.tendsto_closed_of_step_descent_near_closed`,
  `ProbabilityTheory.tendsto_finiteIcc_of_step_descent`: Andrieu–Moulines–Priouret closed-set and
  finite-interval step-descent localization.
* `ProbabilityTheory.tendsto_of_bdd_of_step_tendsto_zero_of_interior_empty`: convergence of bounded
  small-step real sequences whose cluster sets have empty interior.

## References

* Ashwin Verma, Soheil Mohajer, Behrouz Touri, *Multi-Agent Fact Checking*, arXiv:2503.02116
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Expanding-truncation state and reset counter -/

section ExpandingTruncationDef

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Recursive state-and-index pair `(x_n, q_n)` for Chen's expanding-truncation stochastic
approximation with truncation sets `K : ℕ → Set E`, reset point `init : E`, drift `F : E → E`,
step sizes `a : ℕ → ℝ`, perturbations `ξ : ℕ → E`, and initial point `x₀ : E`. -/
noncomputable def expandingTruncationPair (K : ℕ → Set E) (init : E) (F : E → E)
    (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ : E) : ℕ → E × ℕ
  | 0 => (x₀, 0)
  | n + 1 => by
    classical
    let p := expandingTruncationPair K init F a ξ x₀ n
    let cand := p.1 + a n • (F p.1 + ξ n)
    exact if cand ∈ K p.2 then (cand, p.2) else (init, p.2 + 1)

variable (K : ℕ → Set E) (init : E) (F : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ : E)

/-- Pattern-matching definitional equality for `ProbabilityTheory.expandingTruncationPair`. -/
theorem expandingTruncationPair_def (n : ℕ) : expandingTruncationPair K init F a ξ x₀ n =
    match n with
    | 0 => (x₀, 0)
    | m + 1 => by
      classical
      let p := expandingTruncationPair K init F a ξ x₀ m
      let cand := p.1 + a m • (F p.1 + ξ m)
      exact if cand ∈ K p.2 then (cand, p.2) else (init, p.2 + 1) := by
  cases n <;> rfl

/-- At step `0`, `ProbabilityTheory.expandingTruncationPair` equals `(x₀, 0)`. -/
@[simp, grind =] theorem expandingTruncationPair_zero :
    expandingTruncationPair K init F a ξ x₀ 0 = (x₀, 0) := rfl

/-- One-step recursion for `ProbabilityTheory.expandingTruncationPair`. -/
@[simp, grind =] theorem expandingTruncationPair_succ (n : ℕ) :
    expandingTruncationPair K init F a ξ x₀ (n + 1) = by
      classical
      let p := expandingTruncationPair K init F a ξ x₀ n
      let cand := p.1 + a n • (F p.1 + ξ n)
      exact if cand ∈ K p.2 then (cand, p.2) else (init, p.2 + 1) := rfl

/-- State iterate `x_n = (expandingTruncationPair K init F a ξ x₀ n).1`. -/
noncomputable def expandingTruncationIter (n : ℕ) : E :=
  (expandingTruncationPair K init F a ξ x₀ n).1

/-- Definitional equality for `ProbabilityTheory.expandingTruncationIter`. -/
theorem expandingTruncationIter_def (n : ℕ) :
    expandingTruncationIter K init F a ξ x₀ n =
      (expandingTruncationPair K init F a ξ x₀ n).1 := rfl

/-- At step `0`, `ProbabilityTheory.expandingTruncationIter` equals `x₀`. -/
@[simp, grind =] theorem expandingTruncationIter_zero :
    expandingTruncationIter K init F a ξ x₀ 0 = x₀ := rfl

/-- Cumulative truncation-index counter `q_n = (expandingTruncationPair K init F a ξ x₀ n).2`. -/
noncomputable def expandingTruncationIndex (n : ℕ) : ℕ :=
  (expandingTruncationPair K init F a ξ x₀ n).2

/-- Definitional equality for `ProbabilityTheory.expandingTruncationIndex`. -/
theorem expandingTruncationIndex_def (n : ℕ) :
    expandingTruncationIndex K init F a ξ x₀ n =
      (expandingTruncationPair K init F a ξ x₀ n).2 := rfl

/-- At step `0`, `ProbabilityTheory.expandingTruncationIndex` equals `0`. -/
@[simp, grind =] theorem expandingTruncationIndex_zero :
    expandingTruncationIndex K init F a ξ x₀ 0 = 0 := rfl

/-- One-step recursion for `ProbabilityTheory.expandingTruncationIter`. -/
@[simp, grind =] theorem expandingTruncationIter_succ (n : ℕ) :
    expandingTruncationIter K init F a ξ x₀ (n + 1) = by
      classical
      exact if expandingTruncationIter K init F a ξ x₀ n +
          a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∈
          K (expandingTruncationIndex K init F a ξ x₀ n)
        then expandingTruncationIter K init F a ξ x₀ n +
          a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n)
        else init := by
  rw [expandingTruncationIter_def, expandingTruncationPair_succ]
  by_cases h : expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∈
      K (expandingTruncationIndex K init F a ξ x₀ n)
  · have h' : (expandingTruncationPair K init F a ξ x₀ n).1 +
        a n • (F (expandingTruncationPair K init F a ξ x₀ n).1 + ξ n) ∈
        K (expandingTruncationPair K init F a ξ x₀ n).2 := h
    rw [ite_eq_left h', ite_eq_left h]; rfl
  · have h' : (expandingTruncationPair K init F a ξ x₀ n).1 +
        a n • (F (expandingTruncationPair K init F a ξ x₀ n).1 + ξ n) ∉
        K (expandingTruncationPair K init F a ξ x₀ n).2 := h
    rw [ite_eq_right h', ite_eq_right h]

/-- One-step recursion for `ProbabilityTheory.expandingTruncationIndex`. -/
@[simp, grind =] theorem expandingTruncationIndex_succ (n : ℕ) :
    expandingTruncationIndex K init F a ξ x₀ (n + 1) = by
      classical
      exact if expandingTruncationIter K init F a ξ x₀ n +
          a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∈
          K (expandingTruncationIndex K init F a ξ x₀ n)
        then expandingTruncationIndex K init F a ξ x₀ n
        else expandingTruncationIndex K init F a ξ x₀ n + 1 := by
  rw [expandingTruncationIndex_def, expandingTruncationPair_succ]
  by_cases h : expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∈
      K (expandingTruncationIndex K init F a ξ x₀ n)
  · have h' : (expandingTruncationPair K init F a ξ x₀ n).1 +
        a n • (F (expandingTruncationPair K init F a ξ x₀ n).1 + ξ n) ∈
        K (expandingTruncationPair K init F a ξ x₀ n).2 := h
    rw [ite_eq_left h', ite_eq_left h]; rfl
  · have h' : (expandingTruncationPair K init F a ξ x₀ n).1 +
        a n • (F (expandingTruncationPair K init F a ξ x₀ n).1 + ξ n) ∉
        K (expandingTruncationPair K init F a ξ x₀ n).2 := h
    rw [ite_eq_right h', ite_eq_right h]; rfl

/-- Predicate holding at step `n` when the candidate update exits `K (q_n)` and resets to
`init`. -/
def expandingTruncationReset (n : ℕ) : Prop :=
  expandingTruncationIter K init F a ξ x₀ n +
    a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∉
    K (expandingTruncationIndex K init F a ξ x₀ n)

/-- Definitional equality for `ProbabilityTheory.expandingTruncationReset`. -/
theorem expandingTruncationReset_def (n : ℕ) :
    expandingTruncationReset K init F a ξ x₀ n = (expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∉
      K (expandingTruncationIndex K init F a ξ x₀ n)) := rfl

/-- Characterization of `ProbabilityTheory.expandingTruncationReset` via candidate exit. -/
@[simp, grind =] theorem expandingTruncationReset_iff (n : ℕ) :
    expandingTruncationReset K init F a ξ x₀ n ↔ expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∉
      K (expandingTruncationIndex K init F a ξ x₀ n) := Iff.rfl

/-- Evaluation of `ProbabilityTheory.expandingTruncationReset` at step `0`. -/
theorem expandingTruncationReset_zero :
    expandingTruncationReset K init F a ξ x₀ 0 ↔ x₀ + a 0 • (F x₀ + ξ 0) ∉ K 0 := by simp

/-- Evaluation of `ProbabilityTheory.expandingTruncationReset` at step `n + 1`. -/
theorem expandingTruncationReset_succ (n : ℕ) :
    expandingTruncationReset K init F a ξ x₀ (n + 1) ↔
      expandingTruncationIter K init F a ξ x₀ (n + 1) +
        a (n + 1) • (F (expandingTruncationIter K init F a ξ x₀ (n + 1)) + ξ (n + 1)) ∉
        K (expandingTruncationIndex K init F a ξ x₀ (n + 1)) := Iff.rfl

/-- When the candidate update stays in `K (q_n)`, `expandingTruncationIter` advances normally. -/
theorem expandingTruncationIter_succ_eq_add {n : ℕ}
    (h : expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∈
      K (expandingTruncationIndex K init F a ξ x₀ n)) :
    expandingTruncationIter K init F a ξ x₀ (n + 1) = expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) := by
  rw [expandingTruncationIter_succ, ite_eq_left h]

/-- When no reset occurs at step `n`, `expandingTruncationIter` advances normally. -/
theorem expandingTruncationIter_succ_eq_add_of_not_reset {n : ℕ}
    (h : ¬ expandingTruncationReset K init F a ξ x₀ n) :
    expandingTruncationIter K init F a ξ x₀ (n + 1) = expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) :=
  expandingTruncationIter_succ_eq_add K init F a ξ x₀ (not_not.mp h)

/-- When the candidate update exits `K (q_n)`, `expandingTruncationIter` resets to `init`. -/
theorem expandingTruncationIter_succ_eq_init {n : ℕ}
    (h : expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∉
      K (expandingTruncationIndex K init F a ξ x₀ n)) :
    expandingTruncationIter K init F a ξ x₀ (n + 1) = init := by
  rw [expandingTruncationIter_succ, ite_eq_right h]

/-- When a reset occurs at step `n`, `expandingTruncationIter` resets to `init`. -/
theorem expandingTruncationIter_succ_eq_init_of_reset {n : ℕ}
    (h : expandingTruncationReset K init F a ξ x₀ n) :
    expandingTruncationIter K init F a ξ x₀ (n + 1) = init :=
  expandingTruncationIter_succ_eq_init K init F a ξ x₀ h

/-- When the candidate update stays in `K (q_n)`, `expandingTruncationIndex` stays at `q_n`. -/
theorem expandingTruncationIndex_succ_eq_self {n : ℕ}
    (h : expandingTruncationIter K init F a ξ x₀ n +
      a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n) ∈
      K (expandingTruncationIndex K init F a ξ x₀ n)) :
    expandingTruncationIndex K init F a ξ x₀ (n + 1) =
      expandingTruncationIndex K init F a ξ x₀ n := by
  rw [expandingTruncationIndex_succ, ite_eq_left h]

/-- Equivalence between a reset at step `n` and `q_{n+1} = q_n + 1`. -/
theorem expandingTruncationReset_iff_index_succ (n : ℕ) :
    expandingTruncationReset K init F a ξ x₀ n ↔ expandingTruncationIndex K init F a ξ x₀ (n + 1) =
      expandingTruncationIndex K init F a ξ x₀ n + 1 := by
  classical rw [expandingTruncationReset_iff, expandingTruncationIndex_succ]
  split_ifs with h <;>
    [exact ⟨fun hnot ↦ absurd h hnot, fun heq ↦ by omega⟩; exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩]

/-- Equivalence between no reset at step `n` and `q_{n+1} = q_n`. -/
theorem not_expandingTruncationReset_iff_index_succ (n : ℕ) :
    ¬ expandingTruncationReset K init F a ξ x₀ n ↔
      expandingTruncationIndex K init F a ξ x₀ (n + 1) =
        expandingTruncationIndex K init F a ξ x₀ n := by
  classical rw [expandingTruncationReset_iff, not_not, expandingTruncationIndex_succ]
  split_ifs with h <;>
    [exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩; exact ⟨fun hmem ↦ absurd hmem h, fun heq ↦ by omega⟩]

/-- One-step upper bound `q_{n+1} ≤ q_n + 1` on `expandingTruncationIndex`. -/
theorem expandingTruncationIndex_succ_le (n : ℕ) :
    expandingTruncationIndex K init F a ξ x₀ (n + 1) ≤
      expandingTruncationIndex K init F a ξ x₀ n + 1 := by
  classical rw [expandingTruncationIndex_succ]; split_ifs <;> omega

/-- One-step lower bound `q_n ≤ q_{n+1}` on `expandingTruncationIndex`. -/
theorem expandingTruncationIndex_le_succ (n : ℕ) : expandingTruncationIndex K init F a ξ x₀ n ≤
    expandingTruncationIndex K init F a ξ x₀ (n + 1) := by
  classical rw [expandingTruncationIndex_succ]; split_ifs <;> omega

/-- Monotonicity of `expandingTruncationIndex` in the step `n`. -/
theorem expandingTruncationIndex_mono : Monotone (expandingTruncationIndex K init F a ξ x₀) :=
  monotone_nat_of_le_succ (expandingTruncationIndex_le_succ K init F a ξ x₀)

/-- For every positive step `n + 1`, `x_{n+1} ∈ K (q_{n+1})` whenever `init ∈ K (m + 1)`. -/
theorem expandingTruncationIter_mem_succ (hinit : ∀ m : ℕ, init ∈ K (m + 1)) (n : ℕ) :
    expandingTruncationIter K init F a ξ x₀ (n + 1) ∈
      K (expandingTruncationIndex K init F a ξ x₀ (n + 1)) := by
  classical
  rw [expandingTruncationIter_succ, expandingTruncationIndex_succ]
  split_ifs with hmem
  · exact hmem
  · exact hinit _

/-- For every step `n : ℕ`, `x_n ∈ K (q_n)` whenever `x₀ ∈ K 0` and `init ∈ K (m + 1)`. -/
theorem expandingTruncationIter_mem (hx₀ : x₀ ∈ K 0) (hinit : ∀ m : ℕ, init ∈ K (m + 1))
    (n : ℕ) : expandingTruncationIter K init F a ξ x₀ n ∈
      K (expandingTruncationIndex K init F a ξ x₀ n) := by
  cases n with
  | zero => simpa using hx₀
  | succ m => exact expandingTruncationIter_mem_succ K init F a ξ x₀ hinit m

/-- If `q_n` is bounded above, then `q_n` is eventually constant, `x_n` eventually remains in the
final truncation set, and no further resets occur. -/
theorem expandingTruncation_eventually_const_of_bddAbove (hinit : ∀ m : ℕ, init ∈ K (m + 1))
    {B : ℕ} (hbdd : ∀ n : ℕ, expandingTruncationIndex K init F a ξ x₀ n ≤ B) :
    ∃ T_q ≥ 1, ∃ q_max : ℕ,
      (∀ n : ℕ, expandingTruncationIndex K init F a ξ x₀ n ≤ q_max) ∧
      (∀ n ≥ T_q, expandingTruncationIndex K init F a ξ x₀ n = q_max ∧
        expandingTruncationIter K init F a ξ x₀ n ∈ K q_max ∧
        expandingTruncationIter K init F a ξ x₀ (n + 1) =
          expandingTruncationIter K init F a ξ x₀ n +
            a n • (F (expandingTruncationIter K init F a ξ x₀ n) + ξ n)) := by
  classical
  let q := expandingTruncationIndex K init F a ξ x₀
  have hbdd_set : BddAbove (Set.range q) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  obtain ⟨T₀, hT₀⟩ := Nat.sSup_mem (s := Set.range q) ⟨q 0, 0, rfl⟩ hbdd_set
  let q_max := sSup (Set.range q); let T_q := max T₀ 1
  have hq_le : ∀ n : ℕ, q n ≤ q_max := fun n ↦ le_csSup hbdd_set ⟨n, rfl⟩
  have hq_const : ∀ n ≥ T_q, q n = q_max := fun n hn ↦ le_antisymm (hq_le n) (by
    change q_max ≤ q n; dsimp only [q_max]; rw [← hT₀]
    exact expandingTruncationIndex_mono K init F a ξ x₀ ((le_max_left T₀ 1).trans hn))
  refine ⟨T_q, le_max_right T₀ 1, q_max, hq_le, fun n hn ↦ ?_⟩
  have hqn : q n = q_max := hq_const n hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  refine ⟨hqn, ?_, expandingTruncationIter_succ_eq_add_of_not_reset K init F a ξ x₀
    ((not_expandingTruncationReset_iff_index_succ K init F a ξ x₀ n).mpr
      ((hq_const (n + 1) (Nat.le_succ_of_le hn)).trans hqn.symm))⟩
  have hmem := expandingTruncationIter_mem_succ K init F a ξ x₀ hinit m
  change expandingTruncationIter K init F a ξ x₀ (m + 1) ∈ K (q (m + 1)) at hmem
  rwa [← hm, hqn] at hmem

end ExpandingTruncationDef

/-! ### Closed-set and finite-interval step-descent convergence -/

section ClosedSetDescent

private lemma step_trap_of_disjoint_ball {A : Set ℝ} {u : ℕ → ℝ} {J : ℕ} {b r : ℝ}
    (hr : 0 < r) (hdisj : ∀ y ∈ A, y ≤ b - r ∨ b + 2 * r ≤ y)
    (hstep_out : ∀ j ≥ J, u j ∉ A → u (j + 1) ≤ u j)
    (hstep_in : ∀ j ≥ J, u j ∈ A → u (j + 1) ≤ u j + r)
    {j₀ : ℕ} (hj₀ : J ≤ j₀) (hinit : u j₀ ≤ b) : ∀ k : ℕ, u (j₀ + k) ≤ b := fun k ↦ by
  induction k with
  | zero => simpa using hinit
  | succ m ih =>
    rw [← add_assoc]
    by_cases hmA : u (j₀ + m) ∈ A
    · rcases hdisj (u (j₀ + m)) hmA with hle | hge <;>
        [linarith [hstep_in (j₀ + m) (hj₀.trans (Nat.le_add_right j₀ m)) hmA]; linarith]
    · exact (hstep_out (j₀ + m) (hj₀.trans (Nat.le_add_right j₀ m)) hmA).trans ih

/-- **Closed-set step-descent localization**: if `A ⊆ ℝ` is closed, `u : ℕ → ℝ` is bounded below,
`a : ℕ → ℝ` is nonnegative and not summable, `0 < ε`, and for every `η > 0` eventually
`u (j + 1) ≤ u j - a j * ε + (η + a j * ε) * Set.indicator A (fun _ ↦ (1 : ℝ)) (u j)`, then every
cluster point `x` of `u` at `atTop` belongs to `A`. -/
theorem tendsto_closed_of_step_descent_near_closed
    {A : Set ℝ} (hA : IsClosed A) {u a : ℕ → ℝ} {ε : ℝ}
    (hu_bdd : BddBelow (Set.range u)) (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_not_sum : ¬ Summable a) (hε : 0 < ε)
    (hstep : ∀ η > 0, ∃ J : ℕ, ∀ j ≥ J, u (j + 1) ≤ u j - a j * ε +
      (η + a j * ε) * Set.indicator A (fun _ ↦ (1 : ℝ)) (u j))
    {x : ℝ} (hx : MapClusterPt x atTop u) : x ∈ A := by
  by_contra hxA; obtain ⟨r₂, hr₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hA.isOpen_compl x hxA
  let r : ℝ := r₂ / 2; have hr_pos : 0 < r := half_pos hr₂_pos
  have hdisj : ∀ y ∈ A, y ≤ x - 2 * r ∨ x + 2 * r ≤ y := fun y hyA ↦ by
    have hy_not : y ∉ Metric.ball x r₂ := fun hyb ↦ hball₂ hyb hyA
    rw [Metric.mem_ball, Real.dist_eq, show r₂ = 2 * r by dsimp only [r]; ring, not_lt] at hy_not
    rcases le_abs.mp hy_not with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  obtain ⟨J, hJ⟩ := hstep (r / 2) (half_pos hr_pos)
  have hstep_out : ∀ j ≥ J, u j ∉ A → u (j + 1) ≤ u j - a j * ε := fun j hj hjA ↦ by
    have h := hJ j hj; rwa [Set.indicator_of_notMem hjA, mul_zero, add_zero] at h
  have hstep_in : ∀ j ≥ J, u j ∈ A → u (j + 1) ≤ u j + r / 2 := fun j hj hjA ↦ by
    have h := hJ j hj; rw [Set.indicator_of_mem hjA, mul_one] at h; linarith
  have hstep_le : ∀ j ≥ J, u j ∉ A → u (j + 1) ≤ u j := fun j hj hjA ↦
    by linarith [hstep_out j hj hjA, mul_nonneg (ha_nonneg j) hε.le]
  have hfreq := frequently_atTop.mp
    ((mapClusterPt_iff_frequently.mp hx) (Metric.ball x r) (Metric.ball_mem_nhds x hr_pos))
  obtain ⟨j₀, hj₀_ge, hj₀_ball⟩ := hfreq J; rw [Metric.mem_ball, Real.dist_eq] at hj₀_ball
  have h_upper : ∀ k : ℕ, u (j₀ + k) ≤ x + r := step_trap_of_disjoint_ball (half_pos hr_pos)
    (fun y hy ↦ by
      rcases hdisj y hy with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)])
    hstep_le hstep_in hj₀_ge (by linarith [(abs_lt.mp hj₀_ball).2])
  have h_lower : ∀ k : ℕ, x - r < u (j₀ + k) := fun k ↦ by
    by_contra! hle; obtain ⟨j₂, hj₂_ge, hj₂_ball⟩ := hfreq (j₀ + k)
    rw [Metric.mem_ball, Real.dist_eq] at hj₂_ball
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj₂_ge
    linarith [(abs_lt.mp hj₂_ball).1, step_trap_of_disjoint_ball (half_pos hr_pos)
      (fun y hy ↦ by
        rcases hdisj y hy with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)])
      hstep_le hstep_in (hj₀_ge.trans (Nat.le_add_right j₀ k)) hle m]
  obtain ⟨M, hM⟩ := hu_bdd
  refine ha_not_sum ((summable_nat_add_iff j₀).mp
    (summable_of_sum_range_le (c := (u j₀ - M) / ε) (fun m ↦ ha_nonneg (m + j₀))
      (fun k ↦ (le_div_iff₀' hε).mpr (by
        have h_tele : u (j₀ + k) ≤ u j₀ - ε * ∑ m ∈ Finset.range k, a (m + j₀) := by
          induction k with
          | zero => simp
          | succ m ih =>
            have hm_notA : u (j₀ + m) ∉ A := fun hmA ↦ by
              rcases hdisj (u (j₀ + m)) hmA with hle | hge <;> linarith [h_upper m, h_lower m]
            rw [← add_assoc, Finset.sum_range_succ, Nat.add_comm m j₀, mul_add]
            linarith [hstep_out (j₀ + m) (hj₀_ge.trans (Nat.le_add_right j₀ m)) hm_notA]
        have hMu : M ≤ u (j₀ + k) := hM ⟨j₀ + k, rfl⟩; linarith))))

/-- **Finite-interval step-descent localization**: specialization of
`ProbabilityTheory.tendsto_closed_of_step_descent_near_closed` to finite unions of closed intervals
`A = ⋃ i ∈ Finset.range m, Set.Icc (c i) (d i)`. -/
theorem tendsto_finiteIcc_of_step_descent
    (m : ℕ) (c d : ℕ → ℝ) {u a : ℕ → ℝ} {ε : ℝ}
    (hu_bdd : BddBelow (Set.range u)) (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_not_sum : ¬ Summable a) (hε : 0 < ε)
    (hstep : ∀ η > 0, ∃ J : ℕ, ∀ j ≥ J, u (j + 1) ≤ u j - a j * ε +
      (η + a j * ε) * Set.indicator (⋃ i ∈ Finset.range m, Set.Icc (c i) (d i))
        (fun _ ↦ (1 : ℝ)) (u j))
    {x : ℝ} (hx : MapClusterPt x atTop u) : x ∈ ⋃ i ∈ Finset.range m, Set.Icc (c i) (d i) :=
  tendsto_closed_of_step_descent_near_closed
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc) hu_bdd ha_nonneg ha_not_sum hε hstep hx

/-- **Convergence of bounded small-step sequences with empty-interior cluster set**: if
`u : ℕ → ℝ` is bounded below and above, `|u (j + 1) - u j| → 0`, every cluster point of `u` at
`atTop` lies in `S : Set ℝ`, and `interior S = ∅`, then `u` converges to a finite limit `L`. -/
theorem tendsto_of_bdd_of_step_tendsto_zero_of_interior_empty
    {u : ℕ → ℝ} {S : Set ℝ} (hu_below : BddBelow (Set.range u)) (hu_above : BddAbove (Set.range u))
    (hdiff : Tendsto (fun j ↦ |u (j + 1) - u j|) atTop (𝓝 0))
    (hcluster : ∀ x, MapClusterPt x atTop u → x ∈ S)
    (hS_empty : interior S = ∅) : ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  obtain ⟨m, hm⟩ := hu_below; obtain ⟨M, hM⟩ := hu_above
  have hu_mem : ∀ j : ℕ, u j ∈ Set.Icc m M := fun j ↦ ⟨hm ⟨j, rfl⟩, hM ⟨j, rfl⟩⟩
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hu_mem; refine ⟨L, ?_⟩
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hnot_ev⟩ := hnot; choose g hg_ge hg_dist using hnot_ev
  let ψ : ℕ → ℕ := Nat.rec (g 0) (fun _ prev ↦ g (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hg_ge (ψ k + 1))
  obtain ⟨L', _, χ, hχ_mono, hχ_lim⟩ := isCompact_Icc.tendsto_subseq fun k ↦ hu_mem (ψ k)
  have hLL'_ne : L' ≠ L := fun heq ↦ by
    have hdist : δ ≤ dist L' L := ge_of_tendsto (hχ_lim.dist tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ by
        rcases h : χ k with _ | k'
        · simpa [h, ψ] using hg_dist 0
        · simpa [h, ψ] using hg_dist (ψ k' + 1))
    rw [heq, dist_self] at hdist; linarith
  let a : ℝ := min L L'; let b : ℝ := max L L'; have ha_cl : MapClusterPt a atTop u := by
    rcases le_or_gt L L' with hle | hlt
    · simpa [a, min_eq_left hle] using hφ_lim.mapClusterPt.of_comp hφ_mono.tendsto_atTop
    · simpa [a, min_eq_right hlt.le] using
        hχ_lim.mapClusterPt.of_comp (hψ_mono.comp hχ_mono).tendsto_atTop
  have hb_cl : MapClusterPt b atTop u := by
    rcases le_or_gt L L' with hle | hlt
    · simpa [b, max_eq_right hle] using
        hχ_lim.mapClusterPt.of_comp (hψ_mono.comp hχ_mono).tendsto_atTop
    · simpa [b, max_eq_left hlt.le] using hφ_lim.mapClusterPt.of_comp hφ_mono.tendsto_atTop
  have hIoo_sub : Set.Ioo a b ⊆ S := fun y hy ↦ by
    refine hcluster y ?_; rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]; intro ε hε
    rw [frequently_atTop]; intro N; obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdiff ε hε
    obtain ⟨j₁, hj₁_ge, hj₁_lt⟩ := (frequently_atTop.mp
      ((mapClusterPt_iff_frequently.mp ha_cl) (Set.Iio y) (Iio_mem_nhds hy.1))) (max N N₁)
    obtain ⟨j₂, hj₂_ge, hj₂_gt⟩ := (frequently_atTop.mp
      ((mapClusterPt_iff_frequently.mp hb_cl) (Set.Ioi y) (Ioi_mem_nhds hy.2))) j₁
    classical
    have hex : ∃ j : ℕ, j₁ ≤ j ∧ y ≤ u j := ⟨j₂, hj₂_ge, hj₂_gt.le⟩
    obtain ⟨hjstar_ge, hjstar_le⟩ := Nat.find_spec hex
    obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by
      intro heq; rw [heq] at hjstar_le hjstar_ge
      have hj₁_eq : j₁ = 0 := by omega
      rw [hj₁_eq] at hj₁_lt; exact absurd hjstar_le (not_le_of_gt hj₁_lt) : Nat.find hex ≠ 0)
    rw [Nat.succ_eq_add_one] at hj_eq; have hj_ge_j₁ : j₁ ≤ j := by
      rcases eq_or_lt_of_le (hj_eq ▸ hjstar_ge : j₁ ≤ j + 1) with rfl | hlt
      · rw [hj_eq] at hjstar_le; exact absurd hjstar_le (not_le_of_gt hj₁_lt)
      · omega
    have hj_lt_y : u j < y := by by_contra! hle; exact Nat.find_min hex (by omega) ⟨hj_ge_j₁, hle⟩
    have hdiff_j : |u (j + 1) - u j| < ε := by
      simpa [Real.dist_eq] using hN₁ j ((le_max_right N N₁).trans (hj₁_ge.trans hj_ge_j₁))
    refine ⟨j, (le_max_left N N₁).trans (hj₁_ge.trans hj_ge_j₁), ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [(abs_lt.mp hdiff_j).2,
      (by simpa [hj_eq] using hjstar_le : y ≤ u (j + 1))]
  have hmid : (a + b) / 2 ∈ interior S := interior_mono hIoo_sub
    ((isOpen_Ioo (a := a) (b := b)).interior_eq.symm ▸ ⟨by linarith [min_lt_max.mpr hLL'_ne.symm],
      by linarith [min_lt_max.mpr hLL'_ne.symm]⟩)
  rw [hS_empty] at hmid; exact hmid

end ClosedSetDescent

end ProbabilityTheory
