module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Implicit

/-!
# Partial $\ell_1$ Exact Penalty Functions and Slack-Variable Reformulations

Partial weighted $\ell_1$ exact penalty theory for nonlinear programs in real Banach spaces and
slack-variable reformulations of inequality constraints:

1. **Program combinators & weighted $\ell_1$ penalty**: `NonlinearProgram.neg`,
   `NonlinearProgram.combine`, `weightedL1Penalty`, `exactPenaltyMinObj`, and `exactPenaltyMaxObj`,
   with `_def`/`@[simp, grind =]` APIs, nonnegativity, feasibility vanishing, continuity, and
   `l1Violation`/`l1Merit` bridges.
2. **Banach-space partial $\ell_1$ exact penalty theorem under LICQ**: local optimality transfers
   from `P.combine hPen gPen` to `exactPenaltyMinObj` (and via `neg` to `exactPenaltyMaxObj`) when
   penalty weights strictly exceed the KKT multiplier magnitudes (`|μ*| < μPen`, `λ* < νPen`).
3. **Slack-variable exact penalty reformulation**: `ineqSlackPenaltyMaxProgram` converting
   penalized inequalities `0 ≤ gPen j x` into `0 ≤ s j`, `0 ≤ gPen j x + s j` with optimal slack
   `s j = max (-gPen j x) 0`, local maximization at `(x, 0)` under LICQ and strict multiplier
   threshold, and universal failure of local minimization at every feasible point when any slack
   penalty weight is strictly positive.
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: positive `min`/`max`/slack witness under
   LICQ, sharpness counterexample below the multiplier threshold `λ*`, and failure without LICQ.

## Main declarations

- `Optimization.NonlinearProgram.neg`, `Optimization.NonlinearProgram.combine`,
  `Optimization.NonlinearProgram.isLocalMaxOn_iff_isLocalMinOn_neg`,
  `Optimization.weightedL1Penalty`, `Optimization.exactPenaltyMinObj`,
  `Optimization.exactPenaltyMaxObj`, `Optimization.exactPenaltyMaxObj_eq_neg_min`.
- `Optimization.isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ`,
  `Optimization.isLocalMinOn_exactPenaltyMinObj_of_hasLICQ`,
  `Optimization.isLocalMinOn_exactPenaltyMinObj_of_contDiffAt_hasLICQ`,
  `Optimization.isLocalMaxOn_exactPenaltyMaxObj_of_isKKTPoint_hasLICQ`,
  `Optimization.isLocalMaxOn_exactPenaltyMaxObj_of_hasLICQ`,
  `Optimization.isLocalMaxOn_exactPenaltyMaxObj_of_contDiffAt_hasLICQ`.
- `Optimization.ineqSlackPenaltyMaxProgram`,
  `Optimization.isFeasible_ineqSlackPenaltyMaxProgram_iff`,
  `Optimization.ineqSlackPenaltyMaxProgram_obj_le_exactPenaltyMaxObj`,
  `Optimization.isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_isLocalMaxOn_exactPenaltyMaxObj`,
  `Optimization.isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_isKKTPoint_hasLICQ`,
  `Optimization.isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_contDiffAt_hasLICQ`,
  `Optimization.not_isLocalMinOn_ineqSlackPenaltyMaxProgram`.
- `Optimization.exists_exactPenalty_min_max_slack_witness_fin2`,
  `Optimization.exists_exactPenalty_below_threshold_not_isLocalMinOn_fin2`,
  `Optimization.exists_exactPenalty_not_hasLICQ_not_isLocalMinOn_fin2`.

## References

* Wei-Yang Zhang, Feng-Lian Dong, Zhi-Wei Wei, Yan-Ru Wang, Ze-Jin Xu, et al., *Distributed
  Recursion Revisited*, arXiv:2411.09554 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators ContDiff NNReal

namespace Optimization

private lemma isLocalMinOn_neg_iff {E : Type*} [TopologicalSpace E] (f : E → ℝ) (s : Set E)
    (x : E) : IsLocalMinOn (-f) s x ↔ IsLocalMaxOn f s x := by
  simp only [IsLocalMinOn, IsMinFilter, IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff,
    Pi.neg_apply, neg_le_neg_iff]

private lemma isLocalMaxOn_neg_iff {E : Type*} [TopologicalSpace E] (f : E → ℝ) (s : Set E)
    (x : E) : IsLocalMaxOn (-f) s x ↔ IsLocalMinOn f s x := by
  simp only [IsLocalMinOn, IsMinFilter, IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff,
    Pi.neg_apply, neg_le_neg_iff]

/-! ### 1. Program Combinators and Weighted $\ell_1$ Exact Penalty -/

namespace NonlinearProgram

section Combinators
variable {E ιEq ιIneq : Type*}

/-- Negate the objective of a nonlinear program while preserving all constraints. -/
def neg (P : NonlinearProgram E ιEq ιIneq) : NonlinearProgram E ιEq ιIneq where
  obj := -P.obj; eqCon := P.eqCon; ineqCon := P.ineqCon

theorem neg_def (P : NonlinearProgram E ιEq ιIneq) : P.neg = ⟨-P.obj, P.eqCon, P.ineqCon⟩ := rfl

@[simp, grind =] theorem neg_obj (P : NonlinearProgram E ιEq ιIneq) : P.neg.obj = -P.obj := rfl

@[simp, grind =] theorem neg_eqCon (P : NonlinearProgram E ιEq ιIneq) : P.neg.eqCon = P.eqCon := rfl

@[simp, grind =] theorem neg_ineqCon (P : NonlinearProgram E ιEq ιIneq) :
    P.neg.ineqCon = P.ineqCon := rfl

@[simp, grind =] theorem neg_neg (P : NonlinearProgram E ιEq ιIneq) : P.neg.neg = P := by
  ext <;> simp

@[grind =] theorem isFeasible_neg_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.neg.IsFeasible x ↔ P.IsFeasible x := Iff.rfl

@[simp, grind =] theorem feasibleSet_neg (P : NonlinearProgram E ιEq ιIneq) :
    P.neg.feasibleSet = P.feasibleSet := rfl

@[simp, grind =] theorem activeSet_neg (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.neg.activeSet x = P.activeSet x := rfl

@[grind =] theorem hasLICQ_neg_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) : P.neg.HasLICQ x ↔ P.HasLICQ x := Iff.rfl

/-- Local maximization of `P` on `P.feasibleSet` equals local minimization of `P.neg`. -/
theorem isLocalMaxOn_iff_isLocalMinOn_neg [TopologicalSpace E]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    IsLocalMaxOn P.obj P.feasibleSet x ↔ IsLocalMinOn P.neg.obj P.neg.feasibleSet x := by
  rw [neg_obj, feasibleSet_neg, isLocalMinOn_neg_iff]

/-- Combine a base nonlinear program `P` with additional equality constraints `hPen` and
inequality constraints `gPen`. -/
def combine {ιEqH ιIneqH ιEqP ιIneqP : Type*} (P : NonlinearProgram E ιEqH ιIneqH)
    (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) :
    NonlinearProgram E (ιEqH ⊕ ιEqP) (ιIneqH ⊕ ιIneqP) where
  obj := P.obj; eqCon := Sum.elim P.eqCon hPen; ineqCon := Sum.elim P.ineqCon gPen

theorem combine_def {ιEqH ιIneqH ιEqP ιIneqP : Type*} (P : NonlinearProgram E ιEqH ιIneqH)
    (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) :
    P.combine hPen gPen = ⟨P.obj, Sum.elim P.eqCon hPen, Sum.elim P.ineqCon gPen⟩ := rfl

@[simp, grind =] theorem combine_obj {ιEqH ιIneqH ιEqP ιIneqP : Type*}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) :
    (P.combine hPen gPen).obj = P.obj := rfl

@[simp, grind =] theorem combine_eqCon {ιEqH ιIneqH ιEqP ιIneqP : Type*}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) :
    (P.combine hPen gPen).eqCon = Sum.elim P.eqCon hPen := rfl

@[simp, grind =] theorem combine_ineqCon {ιEqH ιIneqH ιEqP ιIneqP : Type*}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) :
    (P.combine hPen gPen).ineqCon = Sum.elim P.ineqCon gPen := rfl

@[simp, grind =] theorem combine_neg {ιEqH ιIneqH ιEqP ιIneqP : Type*}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) :
    (P.combine hPen gPen).neg = P.neg.combine hPen gPen := rfl

@[grind =] theorem isFeasible_combine_iff {ιEqH ιIneqH ιEqP ιIneqP : Type*}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) (x : E) :
    (P.combine hPen gPen).IsFeasible x ↔
      P.IsFeasible x ∧ (∀ i, hPen i x = 0) ∧ (∀ j, 0 ≤ gPen j x) := by
  simp only [isFeasible_iff, combine_eqCon, combine_ineqCon, Sum.forall]; tauto

/-- Every point feasible for `P.combine hPen gPen` is feasible for `P`. -/
theorem feasibleSet_combine_subset {ιEqH ιIneqH ιEqP ιIneqP : Type*}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ) :
    (P.combine hPen gPen).feasibleSet ⊆ P.feasibleSet := fun _ hx ↦
  ((isFeasible_combine_iff P hPen gPen _).1 hx).1

end Combinators

end NonlinearProgram

section WeightedL1Penalty
variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Weighted $\ell_1$ penalty $\sum_i \mu_i |h_i(x)| + \sum_j \nu_j \max(-g_j(x), 0)$
penalizing violations of $h_i(x) = 0$ and $g_j(x) \ge 0$. -/
def weightedL1Penalty (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (x : E) : ℝ :=
  (∑ i, μ i * |h i x|) + ∑ j, ν j * max (-g j x) 0

theorem weightedL1Penalty_def (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ) (μ : ιEq → ℝ)
    (ν : ιIneq → ℝ) :
    weightedL1Penalty h g μ ν = fun x ↦ (∑ i, μ i * |h i x|) + ∑ j, ν j * max (-g j x) 0 := rfl

@[simp, grind =] theorem weightedL1Penalty_apply (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (x : E) :
    weightedL1Penalty h g μ ν x = (∑ i, μ i * |h i x|) + ∑ j, ν j * max (-g j x) 0 := rfl

/-- Nonnegativity of `Optimization.weightedL1Penalty` under nonnegative weights. -/
theorem weightedL1Penalty_nonneg (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    {μ : ιEq → ℝ} {ν : ιIneq → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (x : E) :
    0 ≤ weightedL1Penalty h g μ ν x :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (abs_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (le_max_right _ _))

/-- Vanishing of `Optimization.weightedL1Penalty` when `h = 0` and `0 ≤ g`. -/
theorem weightedL1Penalty_eq_zero_of_feasible (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {x : E} (hEq : ∀ i, h i x = 0) (hIneq : ∀ j, 0 ≤ g j x) :
    weightedL1Penalty h g μ ν x = 0 := by
  rw [weightedL1Penalty_apply, Finset.sum_eq_zero fun i _ ↦ by simp [hEq i],
    Finset.sum_eq_zero fun j _ ↦ by simp [max_eq_right (neg_nonpos.2 (hIneq j))], add_zero]

/-- Under positive weights, `Optimization.weightedL1Penalty` vanishes iff `h = 0` and `0 ≤ g`. -/
theorem weightedL1Penalty_eq_zero_iff (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    {μ : ιEq → ℝ} {ν : ιIneq → ℝ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (x : E) :
    weightedL1Penalty h g μ ν x = 0 ↔ (∀ i, h i x = 0) ∧ (∀ j, 0 ≤ g j x) := by
  refine ⟨fun hz ↦ ?_, fun ⟨hEq, hIneq⟩ ↦ weightedL1Penalty_eq_zero_of_feasible h g μ ν hEq hIneq⟩
  rw [weightedL1Penalty_apply, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i).le (abs_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j).le (le_max_right _ _))] at hz
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hμ i).le (abs_nonneg _)).1 hz.1
  have h2 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hν j).le (le_max_right _ _)).1 hz.2
  exact ⟨fun i ↦ abs_eq_zero.1 ((mul_eq_zero.1 (h1 i (Finset.mem_univ i))).resolve_left
    (hμ i).ne'), fun j ↦ by
      linarith [max_eq_right_iff.1 ((mul_eq_zero.1 (h2 j (Finset.mem_univ j))).resolve_left
        (hν j).ne')]⟩

/-- Equal-weight bridge between `Optimization.weightedL1Penalty` and `Optimization.l1Violation`. -/
theorem weightedL1Penalty_const_eq_mul_l1Violation (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) :
    weightedL1Penalty h g (fun _ ↦ ρ) (fun _ ↦ ρ) x =
      ρ * l1Violation h (fun j y ↦ -g j y) x := by
  simp only [weightedL1Penalty_apply, l1Violation_apply, ← Finset.mul_sum, mul_add]

theorem continuousAt_weightedL1Penalty [TopologicalSpace E] {h : ιEq → E → ℝ} {g : ιIneq → E → ℝ}
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {x : E} (hh : ∀ i, ContinuousAt (h i) x)
    (hg : ∀ j, ContinuousAt (g j) x) : ContinuousAt (weightedL1Penalty h g μ ν) x := by
  rw [weightedL1Penalty_def]; fun_prop

theorem continuousOn_weightedL1Penalty [TopologicalSpace E] {h : ιEq → E → ℝ} {g : ιIneq → E → ℝ}
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {S : Set E} (hh : ∀ i, ContinuousOn (h i) S)
    (hg : ∀ j, ContinuousOn (g j) S) : ContinuousOn (weightedL1Penalty h g μ ν) S := by
  rw [weightedL1Penalty_def]; fun_prop

theorem continuous_weightedL1Penalty [TopologicalSpace E] {h : ιEq → E → ℝ} {g : ιIneq → E → ℝ}
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (hh : ∀ i, Continuous (h i)) (hg : ∀ j, Continuous (g j)) :
    Continuous (weightedL1Penalty h g μ ν) := by rw [weightedL1Penalty_def]; fun_prop

/-- Exact $\ell_1$-penalized minimization objective $f(x) + \sum_i \mu_i |h_i(x)| +
\sum_j \nu_j \max(-g_j(x), 0)$. -/
def exactPenaltyMinObj (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (x : E) : ℝ := f x + weightedL1Penalty h g μ ν x

theorem exactPenaltyMinObj_def (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) :
    exactPenaltyMinObj f h g μ ν = fun x ↦ f x + weightedL1Penalty h g μ ν x := rfl

@[simp, grind =] theorem exactPenaltyMinObj_apply (f : E → ℝ) (h : ιEq → E → ℝ)
    (g : ιIneq → E → ℝ) (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (x : E) :
    exactPenaltyMinObj f h g μ ν x = f x + weightedL1Penalty h g μ ν x := rfl

theorem exactPenaltyMinObj_eq_of_feasible (f : E → ℝ) {h : ιEq → E → ℝ} {g : ιIneq → E → ℝ}
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {x : E} (hEq : ∀ i, h i x = 0) (hIneq : ∀ j, 0 ≤ g j x) :
    exactPenaltyMinObj f h g μ ν x = f x := by
  rw [exactPenaltyMinObj_apply, weightedL1Penalty_eq_zero_of_feasible h g μ ν hEq hIneq, add_zero]

theorem le_exactPenaltyMinObj_of_nonneg (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    {μ : ιEq → ℝ} {ν : ιIneq → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (x : E) :
    f x ≤ exactPenaltyMinObj f h g μ ν x :=
  le_add_of_nonneg_right (weightedL1Penalty_nonneg h g hμ hν x)

/-- Equal-weight bridge between `Optimization.exactPenaltyMinObj` and `Optimization.l1Merit`. -/
theorem exactPenaltyMinObj_const_eq_l1Merit (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) :
    exactPenaltyMinObj f h g (fun _ ↦ ρ) (fun _ ↦ ρ) x =
      l1Merit f h (fun j y ↦ -g j y) ρ x := by
  rw [exactPenaltyMinObj_apply, weightedL1Penalty_const_eq_mul_l1Violation, l1Merit_apply]

theorem continuousAt_exactPenaltyMinObj [TopologicalSpace E] {f : E → ℝ} {h : ιEq → E → ℝ}
    {g : ιIneq → E → ℝ} (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {x : E} (hf : ContinuousAt f x)
    (hh : ∀ i, ContinuousAt (h i) x) (hg : ∀ j, ContinuousAt (g j) x) :
    ContinuousAt (exactPenaltyMinObj f h g μ ν) x :=
  hf.add (continuousAt_weightedL1Penalty μ ν hh hg)

theorem continuousOn_exactPenaltyMinObj [TopologicalSpace E] {f : E → ℝ} {h : ιEq → E → ℝ}
    {g : ιIneq → E → ℝ} (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {S : Set E} (hf : ContinuousOn f S)
    (hh : ∀ i, ContinuousOn (h i) S) (hg : ∀ j, ContinuousOn (g j) S) :
    ContinuousOn (exactPenaltyMinObj f h g μ ν) S :=
  hf.add (continuousOn_weightedL1Penalty μ ν hh hg)

theorem continuous_exactPenaltyMinObj [TopologicalSpace E] {f : E → ℝ} {h : ιEq → E → ℝ}
    {g : ιIneq → E → ℝ} (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (hf : Continuous f)
    (hh : ∀ i, Continuous (h i)) (hg : ∀ j, Continuous (g j)) :
    Continuous (exactPenaltyMinObj f h g μ ν) :=
  hf.add (continuous_weightedL1Penalty μ ν hh hg)

/-- Exact $\ell_1$-penalized maximization objective $f(x) - \sum_i \mu_i |h_i(x)| -
\sum_j \nu_j \max(-g_j(x), 0)$. -/
def exactPenaltyMaxObj (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (x : E) : ℝ := f x - weightedL1Penalty h g μ ν x

theorem exactPenaltyMaxObj_def (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) :
    exactPenaltyMaxObj f h g μ ν = fun x ↦ f x - weightedL1Penalty h g μ ν x := rfl

@[simp, grind =] theorem exactPenaltyMaxObj_apply (f : E → ℝ) (h : ιEq → E → ℝ)
    (g : ιIneq → E → ℝ) (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (x : E) :
    exactPenaltyMaxObj f h g μ ν x = f x - weightedL1Penalty h g μ ν x := rfl

theorem exactPenaltyMaxObj_eq_of_feasible (f : E → ℝ) {h : ιEq → E → ℝ} {g : ιIneq → E → ℝ}
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {x : E} (hEq : ∀ i, h i x = 0) (hIneq : ∀ j, 0 ≤ g j x) :
    exactPenaltyMaxObj f h g μ ν x = f x := by
  rw [exactPenaltyMaxObj_apply, weightedL1Penalty_eq_zero_of_feasible h g μ ν hEq hIneq, sub_zero]

theorem exactPenaltyMaxObj_le_of_nonneg (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    {μ : ιEq → ℝ} {ν : ιIneq → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (x : E) :
    exactPenaltyMaxObj f h g μ ν x ≤ f x :=
  sub_le_self _ (weightedL1Penalty_nonneg h g hμ hν x)

/-- Function-level duality between `exactPenaltyMaxObj` and `exactPenaltyMinObj`. -/
theorem exactPenaltyMaxObj_eq_neg_min (f : E → ℝ) (h : ιEq → E → ℝ) (g : ιIneq → E → ℝ)
    (μ : ιEq → ℝ) (ν : ιIneq → ℝ) :
    exactPenaltyMaxObj f h g μ ν = -exactPenaltyMinObj (-f) h g μ ν := by
  ext x; simp [exactPenaltyMaxObj_apply, exactPenaltyMinObj_apply]; ring

theorem continuousAt_exactPenaltyMaxObj [TopologicalSpace E] {f : E → ℝ} {h : ιEq → E → ℝ}
    {g : ιIneq → E → ℝ} (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {x : E} (hf : ContinuousAt f x)
    (hh : ∀ i, ContinuousAt (h i) x) (hg : ∀ j, ContinuousAt (g j) x) :
    ContinuousAt (exactPenaltyMaxObj f h g μ ν) x :=
  hf.sub (continuousAt_weightedL1Penalty μ ν hh hg)

theorem continuousOn_exactPenaltyMaxObj [TopologicalSpace E] {f : E → ℝ} {h : ιEq → E → ℝ}
    {g : ιIneq → E → ℝ} (μ : ιEq → ℝ) (ν : ιIneq → ℝ) {S : Set E} (hf : ContinuousOn f S)
    (hh : ∀ i, ContinuousOn (h i) S) (hg : ∀ j, ContinuousOn (g j) S) :
    ContinuousOn (exactPenaltyMaxObj f h g μ ν) S :=
  hf.sub (continuousOn_weightedL1Penalty μ ν hh hg)

theorem continuous_exactPenaltyMaxObj [TopologicalSpace E] {f : E → ℝ} {h : ιEq → E → ℝ}
    {g : ιIneq → E → ℝ} (μ : ιEq → ℝ) (ν : ιIneq → ℝ) (hf : Continuous f)
    (hh : ∀ i, Continuous (h i)) (hg : ∀ j, Continuous (g j)) :
    Continuous (exactPenaltyMaxObj f h g μ ν) :=
  hf.sub (continuous_weightedL1Penalty μ ν hh hg)

end WeightedL1Penalty

/-! ### 2. Banach-Space Partial $\ell_1$ Exact Penalty Theorem under LICQ -/

section ExactPenaltyLICQ

private lemma max_zero_sub_self (a : ℝ) : max a 0 - a = max (-a) 0 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, sub_self, max_eq_right (neg_nonpos.2 h)]
  · rw [max_eq_right h, zero_sub, max_eq_left (neg_nonneg.2 h)]

private lemma pi_norm_le_sum_abs {κ : Type*} [Fintype κ] (u : κ → ℝ) : ‖u‖ ≤ ∑ k, |u k| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun k ↦
    Finset.single_le_sum (f := fun j ↦ |u j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)

private lemma hasStrictFDerivAt_lagrangian_kkt
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (Q : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : Q.IsKKTPoint x μ lam)
    (hObj : HasStrictFDerivAt Q.obj (fderiv ℝ Q.obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt (Q.eqCon i) (fderiv ℝ (Q.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (Q.ineqCon j) (fderiv ℝ (Q.ineqCon j) x) x) :
    HasStrictFDerivAt (fun y ↦ Q.lagrangian y μ lam) (0 : StrongDual ℝ E) x := by
  have hL : HasStrictFDerivAt (fun y ↦ Q.lagrangian y μ lam) (fderiv ℝ Q.obj x -
      (∑ i, μ i • fderiv ℝ (Q.eqCon i) x) - (∑ j, lam j • fderiv ℝ (Q.ineqCon j) x)) x := by
    simp only [NonlinearProgram.lagrangian_def]
    exact (hObj.fun_sub (HasStrictFDerivAt.fun_sum fun i _ ↦
      HasStrictFDerivAt.const_mul (hEq i) (μ i))).fun_sub
      (HasStrictFDerivAt.fun_sum fun j _ ↦ HasStrictFDerivAt.const_mul (hIneq j) (lam j))
  simpa only [hkkt.stationarity] using hL

private lemma exactPenalty_min_gap {ιEqP ιIneqP : Type*} [Finite ιEqP] [Finite ιIneqP]
    {a : ιEqP → ℝ} {b : ιIneqP → ℝ} {μPen : ιEqP → ℝ} {νPen : ιIneqP → ℝ}
    (hμ : ∀ i, a i < μPen i) (hν : ∀ j, b j < νPen j) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ μPen i - a i) ∧ (∀ j, δ ≤ νPen j - b j) := by
  classical
  let _ := Fintype.ofFinite ιEqP; let _ := Fintype.ofFinite ιIneqP
  let gaps : Finset ℝ :=
    (Finset.univ.image fun i ↦ μPen i - a i) ∪ (Finset.univ.image fun j ↦ νPen j - b j)
  by_cases hne : gaps.Nonempty
  · refine ⟨gaps.min' hne, (Finset.lt_min'_iff _ hne).2 fun r hr ↦ ?_,
      fun i ↦ Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i))),
      fun j ↦ Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ j)))⟩
    rcases Finset.mem_union.1 hr with hr1 | hr2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr1; exact sub_pos.2 (hμ i)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr2; exact sub_pos.2 (hν j)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun i ↦ ?_, fun j ↦ ?_⟩
    · exact absurd (hne ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i)) : μPen i - a i ∈ (∅ : Finset ℝ)) (Finset.notMem_empty _)
    · exact absurd (hne ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ j)) : νPen j - b j ∈ (∅ : Finset ℝ)) (Finset.notMem_empty _)

private lemma norm_target_sub_F_le {E ιEqH ιIneqH ιEqP ιIneqP : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] [Fintype ιEqP] [Fintype ιIneqP]
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x y : E} (hy_feas : y ∈ P.feasibleSet) :
    let Q := P.combine hPen gPen
    let A := {j : ιIneqH ⊕ ιIneqP // Q.ineqCon j x = 0}
    let w : (ιEqH ⊕ ιEqP) ⊕ A → ℝ := Sum.elim (fun _ ↦ 0)
      (fun j ↦ Sum.elim P.ineqCon (fun jP y ↦ max (gPen jP y) 0) j.val y)
    let Fy : (ιEqH ⊕ ιEqP) ⊕ A → ℝ := Sum.elim (fun i ↦ Q.eqCon i y) (fun j ↦ Q.ineqCon j.val y)
    ‖w - Fy‖ ≤ weightedL1Penalty hPen gPen (fun _ ↦ 1) (fun _ ↦ 1) y := by
  classical
  intro Q A w Fy
  refine (pi_norm_le_sum_abs (w - Fy)).trans ?_
  rw [Fintype.sum_sum_type]
  have hsum_eq : ∑ i : ιEqH ⊕ ιEqP, |(w - Fy) (Sum.inl i)| = ∑ i : ιEqP, |hPen i y| := by
    rw [Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero fun i _ ↦ by simp [w, Fy, Q, show P.eqCon i y = 0 from hy_feas.1 i],
      zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [w, Fy, Q]
  let f : ιIneqH ⊕ ιIneqP → ℝ := Sum.elim (fun _ ↦ 0) (fun jP ↦ max (-gPen jP y) 0)
  have hsum_ineq : ∑ j : A, |(w - Fy) (Sum.inr j)| ≤ ∑ j : ιIneqP, max (-gPen j y) 0 := calc
    ∑ j : A, |(w - Fy) (Sum.inr j)| ≤ ∑ j : A, f j.val := Finset.sum_le_sum fun j _ ↦ by
      rcases hj : j.val with jH | jP
      · simp [w, Fy, Q, f, hj]
      · simp only [Pi.sub_apply, w, Fy, Q, f, hj, Sum.elim_inr, NonlinearProgram.combine_ineqCon]
        rw [max_zero_sub_self, abs_of_nonneg (le_max_right _ _)]
    _ = ∑ j ∈ Finset.univ.filter (fun j : ιIneqH ⊕ ιIneqP ↦ Q.ineqCon j x = 0), f j :=
        (Finset.sum_subtype (Finset.univ.filter _) (fun _ ↦ by simp) f).symm
    _ ≤ ∑ j : ιIneqH ⊕ ιIneqP, f j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ by
          cases j with | inl _ => exact le_rfl | inr _ => exact le_max_right _ _
    _ = ∑ j : ιIneqP, max (-gPen j y) 0 := by rw [Fintype.sum_sum_type]; simp [f]
  rw [weightedL1Penalty_apply]; simp only [one_mul]; exact add_le_add hsum_eq.le hsum_ineq

private lemma penalty_bound_of_lagrangian_gap {E ιEqH ιIneqH ιEqP ιIneqP : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEqH] [Fintype ιIneqH] [Fintype ιEqP] [Fintype ιIneqP]
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x y yHat : E} {μKkt : ιEqH ⊕ ιEqP → ℝ} {lamKkt : ιIneqH ⊕ ιIneqP → ℝ}
    {μPen : ιEqP → ℝ} {νPen : ιIneqP → ℝ} {δ : ℝ}
    (hkkt : (P.combine hPen gPen).IsKKTPoint x μKkt lamKkt) (hy_feas : y ∈ P.feasibleSet)
    (hyHat_feas : yHat ∈ (P.combine hPen gPen).feasibleSet)
    (hIneq_yHat : ∀ j ∈ (P.combine hPen gPen).activeSet x, (P.combine hPen gPen).ineqCon j yHat =
      Sum.elim P.ineqCon (fun jP y ↦ max (gPen jP y) 0) j y)
    (hδ_eq : ∀ i, δ ≤ μPen i - |μKkt (Sum.inr i)|)
    (hδ_ineq : ∀ j, δ ≤ νPen j - lamKkt (Sum.inr j))
    (hLag_pen : (P.combine hPen gPen).lagrangian yHat μKkt lamKkt -
      (P.combine hPen gPen).lagrangian y μKkt lamKkt ≤
      δ * weightedL1Penalty hPen gPen (fun _ ↦ 1) (fun _ ↦ 1) y) :
    (P.combine hPen gPen).obj yHat - P.obj y ≤ weightedL1Penalty hPen gPen μPen νPen y := by
  let Q := P.combine hPen gPen
  have hEq_yHat : ∑ i, μKkt i * Q.eqCon i yHat = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hyHat_feas.1 i, mul_zero]
  have hEq_y : ∑ i, μKkt i * Q.eqCon i y = ∑ i : ιEqP, μKkt (Sum.inr i) * hPen i y := by
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ ↦ by
      simp [Q, show P.eqCon i y = 0 from hy_feas.1 i], zero_add]; rfl
  have hIneq_diff : (∑ j, lamKkt j * Q.ineqCon j yHat) - (∑ j, lamKkt j * Q.ineqCon j y) =
      ∑ j : ιIneqP, lamKkt (Sum.inr j) * max (-gPen j y) 0 := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_sum_type]
    have hH : ∑ j : ιIneqH, (lamKkt (Sum.inl j) * Q.ineqCon (Sum.inl j) yHat -
        lamKkt (Sum.inl j) * Q.ineqCon (Sum.inl j) y) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : Sum.inl j ∈ Q.activeSet x
      · rw [show Q.ineqCon (Sum.inl j) yHat = P.ineqCon j y from hIneq_yHat (Sum.inl j) hj,
          show Q.ineqCon (Sum.inl j) y = P.ineqCon j y from rfl, sub_self]
      · simp [hkkt.lam_eq_zero_of_not_mem_activeSet hj]
    have hP : ∑ j : ιIneqP, (lamKkt (Sum.inr j) * Q.ineqCon (Sum.inr j) yHat -
        lamKkt (Sum.inr j) * Q.ineqCon (Sum.inr j) y) =
        ∑ j : ιIneqP, lamKkt (Sum.inr j) * max (-gPen j y) 0 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : Sum.inr j ∈ Q.activeSet x
      · rw [hIneq_yHat (Sum.inr j) hj, Sum.elim_inr,
          show Q.ineqCon (Sum.inr j) y = gPen j y from rfl, ← mul_sub, max_zero_sub_self]
      · simp [hkkt.lam_eq_zero_of_not_mem_activeSet hj]
    rw [hH, zero_add, hP]
  have hobj_diff : Q.obj yHat - P.obj y =
      (Q.lagrangian yHat μKkt lamKkt - Q.lagrangian y μKkt lamKkt) -
        (∑ i : ιEqP, μKkt (Sum.inr i) * hPen i y) +
        ∑ j : ιIneqP, lamKkt (Sum.inr j) * max (-gPen j y) 0 := by
    simp only [NonlinearProgram.lagrangian_apply, hEq_yHat, hEq_y]
    have hQobj_y : Q.obj y = P.obj y := rfl
    rw [hQobj_y, ← hIneq_diff]; ring
  have hmu_bound : -(∑ i : ιEqP, μKkt (Sum.inr i) * hPen i y) ≤
      ∑ i : ιEqP, |μKkt (Sum.inr i)| * |hPen i y| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [← neg_mul]; exact (le_abs_self _).trans (by rw [abs_mul, abs_neg])
  have hsum_eq : (∑ i : ιEqP, δ * (1 * |hPen i y|)) +
      ∑ i : ιEqP, |μKkt (Sum.inr i)| * |hPen i y| ≤ ∑ i : ιEqP, μPen i * |hPen i y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      calc δ * (1 * |hPen i y|) + |μKkt (Sum.inr i)| * |hPen i y|
          = (δ + |μKkt (Sum.inr i)|) * |hPen i y| := by ring
        _ ≤ μPen i * |hPen i y| := mul_le_mul_of_nonneg_right (by linarith [hδ_eq i]) (abs_nonneg _)
  have hsum_ineq : (∑ j : ιIneqP, δ * (1 * max (-gPen j y) 0)) +
      ∑ j : ιIneqP, lamKkt (Sum.inr j) * max (-gPen j y) 0 ≤
      ∑ j : ιIneqP, νPen j * max (-gPen j y) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      calc δ * (1 * max (-gPen j y) 0) + lamKkt (Sum.inr j) * max (-gPen j y) 0
          = (δ + lamKkt (Sum.inr j)) * max (-gPen j y) 0 := by ring
        _ ≤ νPen j * max (-gPen j y) 0 :=
            mul_le_mul_of_nonneg_right (by linarith [hδ_ineq j]) (le_max_right _ _)
  rw [weightedL1Penalty_apply] at hLag_pen ⊢
  rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hLag_pen
  linarith [hobj_diff, hLag_pen, hmu_bound, hsum_eq, hsum_ineq]

variable {E ιEqH ιIneqH ιEqP ιIneqP : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Fintype ιEqH] [Fintype ιIneqH] [Fintype ιEqP] [Fintype ιIneqP]

/-- **Banach-space partial $\ell_1$ exact penalty theorem (given KKT multipliers)**: if `x` is a
local minimizer of `Q := P.combine hPen gPen` satisfying strict Fréchet differentiability, LICQ, and
KKT conditions with `(μKkt, lamKkt)`, and the penalty weights satisfy `|μKkt (Sum.inr i)| < μPen i`
and `lamKkt (Sum.inr j) < νPen j`, then `x` is a local minimizer of
`exactPenaltyMinObj P.obj hPen gPen μPen νPen` on the hard feasible set `P.feasibleSet`. -/
theorem isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x : E} {μKkt : ιEqH ⊕ ιEqP → ℝ} {lamKkt : ιIneqH ⊕ ιIneqP → ℝ}
    {μPen : ιEqP → ℝ} {νPen : ιIneqP → ℝ}
    (hkkt : (P.combine hPen gPen).IsKKTPoint x μKkt lamKkt)
    (hmin : IsLocalMinOn (P.combine hPen gPen).obj (P.combine hPen gPen).feasibleSet x)
    (hObj : HasStrictFDerivAt (P.combine hPen gPen).obj (fderiv ℝ (P.combine hPen gPen).obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt ((P.combine hPen gPen).eqCon i)
      (fderiv ℝ ((P.combine hPen gPen).eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt ((P.combine hPen gPen).ineqCon j)
      (fderiv ℝ ((P.combine hPen gPen).ineqCon j) x) x)
    (hlicq : (P.combine hPen gPen).HasLICQ x)
    (hμ : ∀ i, |μKkt (Sum.inr i)| < μPen i) (hν : ∀ j, lamKkt (Sum.inr j) < νPen j) :
    IsLocalMinOn (exactPenaltyMinObj P.obj hPen gPen μPen νPen) P.feasibleSet x := by
  classical
  let Q := P.combine hPen gPen
  have hxQ : Q.IsFeasible x := hkkt.1
  let A := {j : ιIneqH ⊕ ιIneqP // Q.ineqCon j x = 0}
  let F : E → ((ιEqH ⊕ ιEqP) ⊕ A → ℝ) := fun y ↦
    Sum.elim (fun i ↦ Q.eqCon i y) (fun j ↦ Q.ineqCon j.val y)
  let DF : E →L[ℝ] ((ιEqH ⊕ ιEqP) ⊕ A → ℝ) := ContinuousLinearMap.pi
    (Sum.elim (fun i ↦ fderiv ℝ (Q.eqCon i) x) (fun j : A ↦ fderiv ℝ (Q.ineqCon j.val) x))
  have hF : HasStrictFDerivAt F DF x :=
    hasStrictFDerivAt_pi.2 fun k ↦ match k with | Sum.inl i => hEq i | Sum.inr j => hIneq j.val
  have hFx : F x = 0 := by
      funext k; cases k with | inl i => exact hxQ.1 i | inr j => exact j.property
  obtain ⟨Pker, hPker⟩ := DF.ker_closedComplemented_of_finiteDimensional_range
  let L : E ≃L[ℝ] ((ιEqH ⊕ ιEqP) ⊕ A → ℝ) × DF.ker :=
    DF.equivProdOfSurjectiveOfIsCompl Pker ((Q.hasLICQ_iff_range_eq_top x).1 hlicq)
      (LinearMap.range_eq_of_proj hPker) (LinearMap.isCompl_of_proj hPker)
  let prodFun : E → ((ιEqH ⊕ ιEqP) ⊕ A → ℝ) × DF.ker := fun u ↦ (F u, Pker (u - x))
  have hProd : HasStrictFDerivAt prodFun (L : E →L[ℝ] ((ιEqH ⊕ ιEqP) ⊕ A → ℝ) × DF.ker) x :=
    hF.prodMk (Pker.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x))
  let inv := hProd.localInverse prodFun L x
  let w : E → ((ιEqH ⊕ ιEqP) ⊕ A → ℝ) := fun y ↦
    Sum.elim (fun _ ↦ 0) (fun j ↦ Sum.elim P.ineqCon (fun jP y ↦ max (gPen jP y) 0) j.val y)
  let z : E → ((ιEqH ⊕ ιEqP) ⊕ A → ℝ) × DF.ker := fun y ↦ (w y, Pker (y - x))
  let yHat : E → E := fun y ↦ inv (z y)
  have hwx : w x = 0 := by
    funext k; cases k with | inl _ => rfl | inr j =>
      rcases hj : j.val with jH | jP
      · simp only [w, Sum.elim_inr, hj]; simpa [Q, hj] using j.property
      · have hj0 : gPen jP x = 0 := by simpa [Q, hj] using j.property
        simp [w, hj, hj0]
  have hw_cont : ContinuousAt w x := continuousAt_pi.2 fun k ↦ match k with
    | Sum.inl _ => continuousAt_const
    | Sum.inr j => match hj : j.val with
      | Sum.inl jH => by simpa [w, Q, hj] using (hIneq (Sum.inl jH)).continuousAt
      | Sum.inr jP => by simpa [w, Q, hj, Function.comp_def] using
          (continuous_id.max continuous_const).continuousAt.comp (hIneq (Sum.inr jP)).continuousAt
  have hz_tend : Tendsto z (𝓝 x) (𝓝 (prodFun x)) := by
    rw [show prodFun x = (0, Pker (x - x)) from by simp [prodFun, hFx], ← hwx]
    exact hw_cont.prodMk
      (Pker.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))
  have hyHat_tend : Tendsto yHat (𝓝 x) (𝓝 x) := by
    have hinv_tend : Tendsto inv (𝓝 (prodFun x)) (𝓝 x) := by
      have ht := hProd.to_localInverse.continuousAt.tendsto
      rwa [hProd.localInverse_apply_image] at ht
    exact hinv_tend.comp hz_tend
  obtain ⟨K, U, hU, hinv_lip⟩ := hProd.to_localInverse.exists_lipschitzOnWith
  obtain ⟨δ, hδ_pos, hδ_eq, hδ_ineq⟩ := exactPenalty_min_gap hμ hν
  let ε : ℝ≥0 := ⟨δ / ((K : ℝ) + 1), by positivity⟩
  have hε_pos : ‖(0 : StrongDual ℝ E)‖₊ < ε := by
    rw [nnNorm_zero]
    exact NNReal.coe_pos.1 (div_pos hδ_pos (add_pos_of_nonneg_of_pos K.val_nonneg one_pos))
  obtain ⟨V, hV, hLag_lip⟩ :=
    (hasStrictFDerivAt_lagrangian_kkt Q hkkt hObj hEq hIneq).exists_lipschitzOnWith_of_nnNorm_lt
      ε hε_pos
  have hinact : ∀ᶠ y in 𝓝 x, ∀ j : ιIneqH ⊕ ιIneqP, j ∉ Q.activeSet x → 0 ≤ Q.ineqCon j (yHat y) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ Q.activeSet x
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · filter_upwards [((hIneq j).continuousAt.tendsto.comp hyHat_tend).eventually
          (Ioi_mem_nhds (hxQ.ineqCon_pos_of_not_mem_activeSet hj))] with y hy _ using hy.le
  have hmin_yHat : ∀ᶠ y in 𝓝 x, yHat y ∈ Q.feasibleSet → Q.obj x ≤ Q.obj (yHat y) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    exact hyHat_tend.eventually hmin
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hinact, hz_tend.eventually hProd.eventually_right_inverse,
    hProd.eventually_left_inverse, hz_tend.eventually hU, hProd.continuousAt.tendsto.eventually hU,
    hV, hyHat_tend.eventually hV, hmin_yHat] with
    y hy_inact hy_right hy_left hy_Uz hy_Up hy_Vy hy_VyHat hy_min hy_feas
  have hFy : F (yHat y) = w y := congr_arg Prod.fst hy_right
  have hIneq_yHat : ∀ j ∈ Q.activeSet x,
      Q.ineqCon j (yHat y) = Sum.elim P.ineqCon (fun jP y ↦ max (gPen jP y) 0) j y :=
    fun j hj ↦ by simpa [F, w] using congr_fun hFy (Sum.inr ⟨j, hj⟩)
  have hyHat_feas : yHat y ∈ Q.feasibleSet := by
    refine ⟨fun i ↦ by simpa [F, w] using congr_fun hFy (Sum.inl i), fun j ↦ ?_⟩
    by_cases hj : j ∈ Q.activeSet x
    · rw [hIneq_yHat j hj]
      cases j with | inl jH => exact hy_feas.2 jH | inr _ => exact le_max_right _ _
    · exact hy_inact j hj
  have hnorm_yHat : ‖yHat y - y‖ ≤ (K : ℝ) * ‖w y - F y‖ := by
    have h1 : ‖inv (z y) - inv (prodFun y)‖ ≤ (K : ℝ) * ‖z y - prodFun y‖ := by
      simpa only [dist_eq_norm] using hinv_lip.dist_le_mul (z y) hy_Uz (prodFun y) hy_Up
    have hzn : ‖z y - prodFun y‖ = ‖w y - F y‖ := by
      rw [show z y - prodFun y = (w y - F y, 0) from by ext <;> simp [z, prodFun], Prod.norm_def]
      simp
    have hleft' : inv (prodFun y) = y := hy_left
    calc ‖yHat y - y‖ = ‖inv (z y) - inv (prodFun y)‖ := by simp only [yHat, hleft']
      _ ≤ (K : ℝ) * ‖z y - prodFun y‖ := h1
      _ = (K : ℝ) * ‖w y - F y‖ := by rw [hzn]
  have hLag_pen : Q.lagrangian (yHat y) μKkt lamKkt - Q.lagrangian y μKkt lamKkt ≤
      δ * weightedL1Penalty hPen gPen (fun _ ↦ 1) (fun _ ↦ 1) y := by
    have hLag_diff : Q.lagrangian (yHat y) μKkt lamKkt - Q.lagrangian y μKkt lamKkt ≤
        (ε : ℝ) * ‖yHat y - y‖ := by
      have h1 := hLag_lip.dist_le_mul (yHat y) hy_VyHat y hy_Vy
      rw [Real.dist_eq, dist_eq_norm] at h1; exact (le_abs_self _).trans h1
    have hεK_le : (ε : ℝ) * (K : ℝ) ≤ δ := calc
      (ε : ℝ) * (K : ℝ) = (δ / ((K : ℝ) + 1)) * (K : ℝ) := rfl
      _ ≤ (δ / ((K : ℝ) + 1)) * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right zero_le_one) (div_nonneg hδ_pos.le (by positivity))
      _ = δ := div_mul_cancel₀ _ (by positivity)
    calc Q.lagrangian (yHat y) μKkt lamKkt - Q.lagrangian y μKkt lamKkt
        ≤ (ε : ℝ) * ‖yHat y - y‖ := hLag_diff
      _ ≤ (ε : ℝ) * ((K : ℝ) * ‖w y - F y‖) := mul_le_mul_of_nonneg_left hnorm_yHat ε.val_nonneg
      _ ≤ (ε : ℝ) * ((K : ℝ) * weightedL1Penalty hPen gPen (fun _ ↦ 1) (fun _ ↦ 1) y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
                (norm_target_sub_F_le P hPen gPen hy_feas) K.val_nonneg) ε.val_nonneg
      _ = ((ε : ℝ) * (K : ℝ)) * weightedL1Penalty hPen gPen (fun _ ↦ 1) (fun _ ↦ 1) y := by ring
      _ ≤ δ * weightedL1Penalty hPen gPen (fun _ ↦ 1) (fun _ ↦ 1) y :=
          mul_le_mul_of_nonneg_right hεK_le
            (weightedL1Penalty_nonneg hPen gPen (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) y)
  have hfinal := penalty_bound_of_lagrangian_gap P hPen gPen hkkt hy_feas hyHat_feas
    hIneq_yHat hδ_eq hδ_ineq hLag_pen
  rw [exactPenaltyMinObj_eq_of_feasible P.obj μPen νPen
    (fun i ↦ by simpa [Q] using hxQ.1 (Sum.inr i))
    (fun j ↦ by simpa [Q] using hxQ.2 (Sum.inr j)), exactPenaltyMinObj_apply]
  linarith [show P.obj x ≤ Q.obj (yHat y) from hy_min hyHat_feas, hfinal]

/-- **Banach-space partial $\ell_1$ exact penalty theorem under LICQ**: existence of unique KKT
multipliers `(μKkt, lamKkt)` and exact-penalty local minimization above the multiplier threshold. -/
theorem isLocalMinOn_exactPenaltyMinObj_of_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x : E} (hx : (P.combine hPen gPen).IsFeasible x)
    (hmin : IsLocalMinOn (P.combine hPen gPen).obj (P.combine hPen gPen).feasibleSet x)
    (hObj : HasStrictFDerivAt (P.combine hPen gPen).obj (fderiv ℝ (P.combine hPen gPen).obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt ((P.combine hPen gPen).eqCon i)
      (fderiv ℝ ((P.combine hPen gPen).eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt ((P.combine hPen gPen).ineqCon j)
      (fderiv ℝ ((P.combine hPen gPen).ineqCon j) x) x)
    (hlicq : (P.combine hPen gPen).HasLICQ x) :
    ∃! p : (ιEqH ⊕ ιEqP → ℝ) × (ιIneqH ⊕ ιIneqP → ℝ),
      (P.combine hPen gPen).IsKKTPoint x p.1 p.2 ∧
      ∀ (μPen : ιEqP → ℝ) (νPen : ιIneqP → ℝ),
        (∀ i, |p.1 (Sum.inr i)| < μPen i) → (∀ j, p.2 (Sum.inr j) < νPen j) →
        IsLocalMinOn (exactPenaltyMinObj P.obj hPen gPen μPen νPen) P.feasibleSet x := by
  obtain ⟨⟨μKkt, lamKkt⟩, hkkt, huniq⟩ :=
    (P.combine hPen gPen).existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ
      hx hmin hObj.differentiableAt hEq hIneq hlicq
  exact ⟨(μKkt, lamKkt), ⟨hkkt, fun μPen νPen hμ hν ↦
    isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ P hPen gPen
      hkkt hmin hObj hEq hIneq hlicq hμ hν⟩, fun q ⟨hq, _⟩ ↦ huniq q hq⟩

/-- $C^1$ specialization of `Optimization.isLocalMinOn_exactPenaltyMinObj_of_hasLICQ`. -/
theorem isLocalMinOn_exactPenaltyMinObj_of_contDiffAt_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x : E} (hx : (P.combine hPen gPen).IsFeasible x)
    (hmin : IsLocalMinOn (P.combine hPen gPen).obj (P.combine hPen gPen).feasibleSet x)
    (hObj : ContDiffAt ℝ 1 (P.combine hPen gPen).obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 ((P.combine hPen gPen).eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 ((P.combine hPen gPen).ineqCon j) x)
    (hlicq : (P.combine hPen gPen).HasLICQ x) :
    ∃! p : (ιEqH ⊕ ιEqP → ℝ) × (ιIneqH ⊕ ιIneqP → ℝ),
      (P.combine hPen gPen).IsKKTPoint x p.1 p.2 ∧
      ∀ (μPen : ιEqP → ℝ) (νPen : ιIneqP → ℝ),
        (∀ i, |p.1 (Sum.inr i)| < μPen i) → (∀ j, p.2 (Sum.inr j) < νPen j) →
        IsLocalMinOn (exactPenaltyMinObj P.obj hPen gPen μPen νPen) P.feasibleSet x :=
  isLocalMinOn_exactPenaltyMinObj_of_hasLICQ P hPen gPen hx hmin
    (hObj.hasStrictFDerivAt_fderiv one_ne_zero)
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).hasStrictFDerivAt_fderiv one_ne_zero) hlicq

/-- **Banach-space partial $\ell_1$ exact penalty theorem for maximization (given KKT)**:
derived via `Q.neg` from `Optimization.isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ`. -/
theorem isLocalMaxOn_exactPenaltyMaxObj_of_isKKTPoint_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x : E} {μKkt : ιEqH ⊕ ιEqP → ℝ} {lamKkt : ιIneqH ⊕ ιIneqP → ℝ}
    {μPen : ιEqP → ℝ} {νPen : ιIneqP → ℝ}
    (hkkt : (P.combine hPen gPen).neg.IsKKTPoint x μKkt lamKkt)
    (hmax : IsLocalMaxOn (P.combine hPen gPen).obj (P.combine hPen gPen).feasibleSet x)
    (hObj : HasStrictFDerivAt (P.combine hPen gPen).obj (fderiv ℝ (P.combine hPen gPen).obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt ((P.combine hPen gPen).eqCon i)
      (fderiv ℝ ((P.combine hPen gPen).eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt ((P.combine hPen gPen).ineqCon j)
      (fderiv ℝ ((P.combine hPen gPen).ineqCon j) x) x)
    (hlicq : (P.combine hPen gPen).HasLICQ x)
    (hμ : ∀ i, |μKkt (Sum.inr i)| < μPen i) (hν : ∀ j, lamKkt (Sum.inr j) < νPen j) :
    IsLocalMaxOn (exactPenaltyMaxObj P.obj hPen gPen μPen νPen) P.feasibleSet x := by
  have hmin : IsLocalMinOn (P.neg.combine hPen gPen).obj
      (P.neg.combine hPen gPen).feasibleSet x := by
    rw [← NonlinearProgram.combine_neg]
    exact (NonlinearProgram.isLocalMaxOn_iff_isLocalMinOn_neg (P.combine hPen gPen) x).1 hmax
  have hObj_neg : HasStrictFDerivAt (P.neg.combine hPen gPen).obj
      (fderiv ℝ (P.neg.combine hPen gPen).obj x) x := by
    simpa [NonlinearProgram.combine_obj, NonlinearProgram.neg_obj, fderiv_neg] using hObj.neg
  have hres := isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ P.neg hPen gPen
    (by simpa [NonlinearProgram.combine_neg] using hkkt) hmin hObj_neg
    (by simpa [NonlinearProgram.combine_neg] using hEq)
    (by simpa [NonlinearProgram.combine_neg] using hIneq)
    (by simpa [NonlinearProgram.combine_neg] using hlicq) hμ hν
  rw [exactPenaltyMaxObj_eq_neg_min]
  exact (isLocalMaxOn_neg_iff _ _ _).2 (by simpa [NonlinearProgram.neg_obj] using hres)

/-- **Banach-space partial $\ell_1$ exact penalty theorem for maximization under LICQ**: derived via
`Q.neg` from `Optimization.isLocalMinOn_exactPenaltyMinObj_of_hasLICQ`. -/
theorem isLocalMaxOn_exactPenaltyMaxObj_of_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x : E} (hx : (P.combine hPen gPen).IsFeasible x)
    (hmax : IsLocalMaxOn (P.combine hPen gPen).obj (P.combine hPen gPen).feasibleSet x)
    (hObj : HasStrictFDerivAt (P.combine hPen gPen).obj (fderiv ℝ (P.combine hPen gPen).obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt ((P.combine hPen gPen).eqCon i)
      (fderiv ℝ ((P.combine hPen gPen).eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt ((P.combine hPen gPen).ineqCon j)
      (fderiv ℝ ((P.combine hPen gPen).ineqCon j) x) x)
    (hlicq : (P.combine hPen gPen).HasLICQ x) :
    ∃! p : (ιEqH ⊕ ιEqP → ℝ) × (ιIneqH ⊕ ιIneqP → ℝ),
      (P.combine hPen gPen).neg.IsKKTPoint x p.1 p.2 ∧
      ∀ (μPen : ιEqP → ℝ) (νPen : ιIneqP → ℝ),
        (∀ i, |p.1 (Sum.inr i)| < μPen i) → (∀ j, p.2 (Sum.inr j) < νPen j) →
        IsLocalMaxOn (exactPenaltyMaxObj P.obj hPen gPen μPen νPen) P.feasibleSet x := by
  have hmin : IsLocalMinOn (P.neg.combine hPen gPen).obj
      (P.neg.combine hPen gPen).feasibleSet x := by
    rw [← NonlinearProgram.combine_neg]
    exact (NonlinearProgram.isLocalMaxOn_iff_isLocalMinOn_neg (P.combine hPen gPen) x).1 hmax
  have hObj_neg : HasStrictFDerivAt (P.neg.combine hPen gPen).obj
      (fderiv ℝ (P.neg.combine hPen gPen).obj x) x := by
    simpa [NonlinearProgram.combine_obj, NonlinearProgram.neg_obj, fderiv_neg] using hObj.neg
  obtain ⟨⟨μKkt, lamKkt⟩, ⟨hkkt, hpen⟩, huniq⟩ :=
    isLocalMinOn_exactPenaltyMinObj_of_hasLICQ P.neg hPen gPen
      (by simpa [NonlinearProgram.combine_neg] using hx) hmin hObj_neg
      (by simpa [NonlinearProgram.combine_neg] using hEq)
      (by simpa [NonlinearProgram.combine_neg] using hIneq)
      (by simpa [NonlinearProgram.combine_neg] using hlicq)
  refine ⟨(μKkt, lamKkt), ⟨by simpa [NonlinearProgram.combine_neg] using hkkt,
    fun μPen νPen hμ hν ↦ ?_⟩, fun q ⟨hq, hqpen⟩ ↦ ?_⟩
  · rw [exactPenaltyMaxObj_eq_neg_min]
    exact (isLocalMaxOn_neg_iff _ _ _).2 (by
      simpa [NonlinearProgram.neg_obj, NonlinearProgram.feasibleSet_neg] using
        hpen μPen νPen hμ hν)
  · refine huniq q ⟨by simpa [NonlinearProgram.combine_neg] using hq, fun μPen νPen hμ hν ↦ ?_⟩
    have hmaxq := hqpen μPen νPen hμ hν; rw [exactPenaltyMaxObj_eq_neg_min] at hmaxq
    exact (isLocalMaxOn_neg_iff _ _ _).1 hmaxq

/-- $C^1$ specialization of `Optimization.isLocalMaxOn_exactPenaltyMaxObj_of_hasLICQ`. -/
theorem isLocalMaxOn_exactPenaltyMaxObj_of_contDiffAt_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : ιEqP → E → ℝ) (gPen : ιIneqP → E → ℝ)
    {x : E} (hx : (P.combine hPen gPen).IsFeasible x)
    (hmax : IsLocalMaxOn (P.combine hPen gPen).obj (P.combine hPen gPen).feasibleSet x)
    (hObj : ContDiffAt ℝ 1 (P.combine hPen gPen).obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 ((P.combine hPen gPen).eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 ((P.combine hPen gPen).ineqCon j) x)
    (hlicq : (P.combine hPen gPen).HasLICQ x) :
    ∃! p : (ιEqH ⊕ ιEqP → ℝ) × (ιIneqH ⊕ ιIneqP → ℝ),
      (P.combine hPen gPen).neg.IsKKTPoint x p.1 p.2 ∧
      ∀ (μPen : ιEqP → ℝ) (νPen : ιIneqP → ℝ),
        (∀ i, |p.1 (Sum.inr i)| < μPen i) → (∀ j, p.2 (Sum.inr j) < νPen j) →
        IsLocalMaxOn (exactPenaltyMaxObj P.obj hPen gPen μPen νPen) P.feasibleSet x :=
  isLocalMaxOn_exactPenaltyMaxObj_of_hasLICQ P hPen gPen hx hmax
    (hObj.hasStrictFDerivAt_fderiv one_ne_zero)
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).hasStrictFDerivAt_fderiv one_ne_zero) hlicq

end ExactPenaltyLICQ

/-! ### 3. Slack-Variable Exact Penalty Reformulation -/

section SlackBasic
variable {E ιEqH ιIneqH ιIneqP : Type*} [Fintype ιIneqP]

/-- Smooth slack-variable maximization reformulation penalizing `gPen : ιIneqP → E → ℝ` with
weights `νPen : ιIneqP → ℝ` via objective `(x, s) ↦ P.obj x - ∑ j, νPen j * s j` and constraints
`P.eqCon i x = 0`, `0 ≤ P.ineqCon j x`, `0 ≤ s j`, and `0 ≤ gPen j x + s j`. -/
def ineqSlackPenaltyMaxProgram (P : NonlinearProgram E ιEqH ιIneqH)
    (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) :
    NonlinearProgram (E × (ιIneqP → ℝ)) ιEqH (ιIneqH ⊕ ιIneqP ⊕ ιIneqP) where
  obj := fun z ↦ P.obj z.1 - ∑ j, νPen j * z.2 j
  eqCon := fun i z ↦ P.eqCon i z.1
  ineqCon := Sum.elim (fun j z ↦ P.ineqCon j z.1)
    (Sum.elim (fun j z ↦ z.2 j) (fun j z ↦ gPen j z.1 + z.2 j))

theorem ineqSlackPenaltyMaxProgram_def (P : NonlinearProgram E ιEqH ιIneqH)
    (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) :
    ineqSlackPenaltyMaxProgram P gPen νPen =
      ⟨fun z ↦ P.obj z.1 - ∑ j, νPen j * z.2 j, fun i z ↦ P.eqCon i z.1,
       Sum.elim (fun j z ↦ P.ineqCon j z.1)
         (Sum.elim (fun j z ↦ z.2 j) (fun j z ↦ gPen j z.1 + z.2 j))⟩ := rfl

@[simp, grind =] theorem ineqSlackPenaltyMaxProgram_obj (P : NonlinearProgram E ιEqH ιIneqH)
    (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) (z : E × (ιIneqP → ℝ)) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).obj z = P.obj z.1 - ∑ j, νPen j * z.2 j := rfl

@[simp, grind =] theorem ineqSlackPenaltyMaxProgram_eqCon (P : NonlinearProgram E ιEqH ιIneqH)
    (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) (i : ιEqH) (z : E × (ιIneqP → ℝ)) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).eqCon i z = P.eqCon i z.1 := rfl

@[simp, grind =] theorem ineqSlackPenaltyMaxProgram_ineqCon (P : NonlinearProgram E ιEqH ιIneqH)
    (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).ineqCon =
      Sum.elim (fun j z ↦ P.ineqCon j z.1)
        (Sum.elim (fun j z ↦ z.2 j) (fun j z ↦ gPen j z.1 + z.2 j)) := rfl

@[grind =] theorem isFeasible_ineqSlackPenaltyMaxProgram_iff
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ)
    (z : E × (ιIneqP → ℝ)) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).IsFeasible z ↔
      P.IsFeasible z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧ (∀ j, 0 ≤ gPen j z.1 + z.2 j) := by
  simp only [NonlinearProgram.isFeasible_iff, ineqSlackPenaltyMaxProgram_eqCon,
    ineqSlackPenaltyMaxProgram_ineqCon, Sum.forall, Sum.elim_inl, Sum.elim_inr]; tauto

theorem isFeasible_ineqSlackPenaltyMaxProgram_max_neg_iff
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) (x : E) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).IsFeasible (x, fun j ↦ max (-gPen j x) 0) ↔
      P.IsFeasible x := by
  rw [isFeasible_ineqSlackPenaltyMaxProgram_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun j ↦ le_max_right _ _,
    fun j ↦ by linarith [le_max_left (-gPen j x) 0]⟩⟩

theorem ineqSlackPenaltyMaxProgram_obj_max_neg
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) (x : E) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).obj (x, fun j ↦ max (-gPen j x) 0) =
      exactPenaltyMaxObj P.obj (Empty.elim : Empty → E → ℝ) gPen Empty.elim νPen x := by
  simp [exactPenaltyMaxObj_apply, weightedL1Penalty_apply]

@[grind =] theorem ineqSlackPenaltyMaxProgram_obj_zero
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) (x : E) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).obj (x, 0) = P.obj x := by simp

@[grind =] theorem isFeasible_ineqSlackPenaltyMaxProgram_zero_iff
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) (x : E) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).IsFeasible (x, 0) ↔
      P.IsFeasible x ∧ ∀ j, 0 ≤ gPen j x := by
  rw [isFeasible_ineqSlackPenaltyMaxProgram_iff]; simp [and_assoc]

/-- Under nonnegative weights `0 ≤ νPen`, every feasible slack `(x, s)` has slack objective
bounded above by `exactPenaltyMaxObj P.obj Empty.elim gPen Empty.elim νPen x`. -/
theorem ineqSlackPenaltyMaxProgram_obj_le_exactPenaltyMaxObj
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ)
    (hν : ∀ j, 0 ≤ νPen j) {z : E × (ιIneqP → ℝ)}
    (hs0 : ∀ j, 0 ≤ z.2 j) (hsg : ∀ j, 0 ≤ gPen j z.1 + z.2 j) :
    (ineqSlackPenaltyMaxProgram P gPen νPen).obj z ≤
      exactPenaltyMaxObj P.obj (Empty.elim : Empty → E → ℝ) gPen Empty.elim νPen z.1 := by
  rw [ineqSlackPenaltyMaxProgram_obj, exactPenaltyMaxObj_apply, weightedL1Penalty_apply]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  exact sub_le_sub_left (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (max_le (by linarith [hsg j]) (hs0 j)) (hν j)) _

end SlackBasic

section SlackLocalMax
variable {E ιEqH ιIneqH ιIneqP : Type*} [TopologicalSpace E] [Fintype ιIneqP]

/-- Transfer local maximization from the nonsmooth exact penalty function to the smooth
slack-variable program `ineqSlackPenaltyMaxProgram P gPen νPen` at `(x, fun j ↦ max (-gPen j x) 0)`.
-/
theorem isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_isLocalMaxOn_exactPenaltyMaxObj
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) {x : E}
    (hν : ∀ j, 0 ≤ νPen j)
    (hmax : IsLocalMaxOn
      (exactPenaltyMaxObj P.obj (Empty.elim : Empty → E → ℝ) gPen Empty.elim νPen)
      P.feasibleSet x) :
    IsLocalMaxOn (ineqSlackPenaltyMaxProgram P gPen νPen).obj
      (ineqSlackPenaltyMaxProgram P gPen νPen).feasibleSet (x, fun j ↦ max (-gPen j x) 0) := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
  filter_upwards [(continuous_fst.continuousAt.tendsto : Tendsto Prod.fst
      (𝓝 (x, fun j ↦ max (-gPen j x) 0)) (𝓝 x)).eventually hmax] with z hz hfeas
  have hzf := (isFeasible_ineqSlackPenaltyMaxProgram_iff P gPen νPen z).1 hfeas
  calc (ineqSlackPenaltyMaxProgram P gPen νPen).obj z
      ≤ exactPenaltyMaxObj P.obj (Empty.elim : Empty → E → ℝ) gPen Empty.elim νPen z.1 :=
        ineqSlackPenaltyMaxProgram_obj_le_exactPenaltyMaxObj P gPen νPen hν hzf.2.1 hzf.2.2
    _ ≤ exactPenaltyMaxObj P.obj (Empty.elim : Empty → E → ℝ) gPen Empty.elim νPen x := hz hzf.1
    _ = (ineqSlackPenaltyMaxProgram P gPen νPen).obj (x, fun j ↦ max (-gPen j x) 0) :=
        (ineqSlackPenaltyMaxProgram_obj_max_neg P gPen νPen x).symm

/-- Specialization at `(x, 0)` when `0 ≤ gPen j x` for all `j`. -/
theorem isLocalMaxOn_ineqSlackPenaltyMaxProgram_zero_of_isLocalMaxOn_exactPenaltyMaxObj
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ) {x : E}
    (hν : ∀ j, 0 ≤ νPen j) (hg : ∀ j, 0 ≤ gPen j x)
    (hmax : IsLocalMaxOn
      (exactPenaltyMaxObj P.obj (Empty.elim : Empty → E → ℝ) gPen Empty.elim νPen)
      P.feasibleSet x) :
    IsLocalMaxOn (ineqSlackPenaltyMaxProgram P gPen νPen).obj
      (ineqSlackPenaltyMaxProgram P gPen νPen).feasibleSet (x, 0) := by
  have h0 : (fun j ↦ max (-gPen j x) 0) = 0 := funext fun j ↦ max_eq_right (neg_nonpos.2 (hg j))
  simpa only [h0] using
    isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_isLocalMaxOn_exactPenaltyMaxObj P gPen νPen hν hmax

end SlackLocalMax

section SlackLICQ

private lemma combine_empty_hasLICQ_iff {E ιEqH ιIneqH ιIneqP : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (x : E) :
    (P.combine (Empty.elim : Empty → E → ℝ) gPen).HasLICQ x ↔
      (⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩ :
        NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP)).HasLICQ x := by
  let Q1 := P.combine (Empty.elim : Empty → E → ℝ) gPen
  let Q2 : NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP) := ⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩
  let e : (ιEqH ⊕ Empty) ⊕ {j : ιIneqH ⊕ ιIneqP // Q1.ineqCon j x = 0} ≃
      ιEqH ⊕ {j : ιIneqH ⊕ ιIneqP // Q2.ineqCon j x = 0} :=
    Equiv.sumCongr (Equiv.sumEmpty ιEqH Empty) (Equiv.refl _)
  have hcomp : (Sum.elim (fun i : ιEqH ↦ fderiv ℝ (Q2.eqCon i) x)
        (fun j : {j : ιIneqH ⊕ ιIneqP // Q2.ineqCon j x = 0} ↦
          fderiv ℝ (Q2.ineqCon j.val) x)) ∘ e =
      Sum.elim (fun i : ιEqH ⊕ Empty ↦ fderiv ℝ (Q1.eqCon i) x)
        (fun j : {j : ιIneqH ⊕ ιIneqP // Q1.ineqCon j x = 0} ↦
          fderiv ℝ (Q1.ineqCon j.val) x) := by
    funext k
    rcases k with (i | i) | j
    · rfl
    · exact i.elim
    · rfl
  rw [NonlinearProgram.hasLICQ_iff, NonlinearProgram.hasLICQ_iff]
  exact linearIndependent_equiv' e hcomp

private lemma combine_empty_isKKTPoint_iff {E ιEqH ιIneqH ιIneqP : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEqH] [Fintype ιIneqH] [Fintype ιIneqP]
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (x : E) (μ : ιEqH → ℝ)
    (lam : ιIneqH ⊕ ιIneqP → ℝ) :
    (P.combine (Empty.elim : Empty → E → ℝ) gPen).neg.IsKKTPoint x (Sum.elim μ Empty.elim) lam ↔
      (⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩ :
        NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP)).neg.IsKKTPoint x μ lam := by
  simp only [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff,
    NonlinearProgram.neg_eqCon, NonlinearProgram.neg_ineqCon, NonlinearProgram.neg_obj,
    NonlinearProgram.combine_obj, NonlinearProgram.combine_eqCon, NonlinearProgram.combine_ineqCon,
    Sum.forall, Fintype.sum_sum_type, Fintype.sum_empty, add_zero, IsEmpty.forall_iff, and_true,
    Sum.elim_inl]

variable {E ιEqH ιIneqH ιIneqP : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Fintype ιEqH] [Fintype ιIneqH] [Fintype ιIneqP]

/-- **Slack-variable exact penalty theorem (given KKT multipliers)**: if `(x, μKkt, lamKkt)` is a
KKT point of the combined maximization problem satisfying LICQ and strict differentiability, and
`lamKkt (Sum.inr j) < νPen j` for every penalized inequality, then `(x, 0)` is a local maximizer
of `ineqSlackPenaltyMaxProgram P gPen νPen`. -/
theorem isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_isKKTPoint_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ)
    {x : E} {μKkt : ιEqH → ℝ} {lamKkt : ιIneqH ⊕ ιIneqP → ℝ} {νPen : ιIneqP → ℝ}
    (hkkt : (⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩ :
      NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP)).neg.IsKKTPoint x μKkt lamKkt)
    (hmax : IsLocalMaxOn P.obj {y | P.IsFeasible y ∧ ∀ j, 0 ≤ gPen j y} x)
    (hObj : HasStrictFDerivAt P.obj (fderiv ℝ P.obj x) x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneqH : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hIneqP : ∀ j, HasStrictFDerivAt (gPen j) (fderiv ℝ (gPen j) x) x)
    (hlicq : (⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩ :
      NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP)).HasLICQ x)
    (hν : ∀ j, lamKkt (Sum.inr j) < νPen j) :
    IsLocalMaxOn (ineqSlackPenaltyMaxProgram P gPen νPen).obj
      (ineqSlackPenaltyMaxProgram P gPen νPen).feasibleSet (x, 0) := by
  have hkkt' := (combine_empty_isKKTPoint_iff P gPen x μKkt lamKkt).2 hkkt
  have hfeas : P.IsFeasible x ∧ ∀ j, 0 ≤ gPen j x :=
    ⟨⟨hkkt.1.1, fun j ↦ hkkt.1.2 (Sum.inl j)⟩, fun j ↦ hkkt.1.2 (Sum.inr j)⟩
  have hmax' : IsLocalMaxOn (P.combine (Empty.elim : Empty → E → ℝ) gPen).obj
      (P.combine (Empty.elim : Empty → E → ℝ) gPen).feasibleSet x := by
    have hset : (P.combine (Empty.elim : Empty → E → ℝ) gPen).feasibleSet =
        {y | P.IsFeasible y ∧ ∀ j, 0 ≤ gPen j y} := by ext y; simp [and_assoc]
    simpa only [NonlinearProgram.combine_obj, hset] using hmax
  have hpen := isLocalMaxOn_exactPenaltyMaxObj_of_isKKTPoint_hasLICQ P Empty.elim gPen
    (μPen := fun _ ↦ 0) hkkt' hmax' hObj
    (fun i ↦ match i with | Sum.inl i => hEq i | Sum.inr i => i.elim)
    (fun j ↦ match j with | Sum.inl j => hIneqH j | Sum.inr j => hIneqP j)
    ((combine_empty_hasLICQ_iff P gPen x).2 hlicq) (fun i : Empty ↦ i.elim) hν
  exact isLocalMaxOn_ineqSlackPenaltyMaxProgram_zero_of_isLocalMaxOn_exactPenaltyMaxObj
    P gPen νPen (fun j ↦ le_trans (hkkt.2.1 (Sum.inr j)) (hν j).le) hfeas.2 hpen

/-- **Slack-variable exact penalty theorem under $C^1$ regularity and LICQ**: if `x` is a
feasible local maximizer of `P` augmented with `0 ≤ gPen j` satisfying $C^1$ regularity and LICQ,
then there exist unique KKT multipliers `(μKkt, lamKkt)`, and for every `νPen` with
`lamKkt (Sum.inr j) < νPen j`, `(x, 0)` is a local maximizer of
`ineqSlackPenaltyMaxProgram P gPen νPen`. -/
theorem isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_contDiffAt_hasLICQ
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ)
    {x : E} (hx : P.IsFeasible x) (hg : ∀ j, 0 ≤ gPen j x)
    (hmax : IsLocalMaxOn P.obj {y | P.IsFeasible y ∧ ∀ j, 0 ≤ gPen j y} x)
    (hObj : ContDiffAt ℝ 1 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneqH : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) (hIneqP : ∀ j, ContDiffAt ℝ 1 (gPen j) x)
    (hlicq : (⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩ :
      NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP)).HasLICQ x) :
    ∃! p : (ιEqH → ℝ) × (ιIneqH ⊕ ιIneqP → ℝ),
      (⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩ :
        NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP)).neg.IsKKTPoint x p.1 p.2 ∧
      ∀ νPen : ιIneqP → ℝ, (∀ j, p.2 (Sum.inr j) < νPen j) →
        IsLocalMaxOn (ineqSlackPenaltyMaxProgram P gPen νPen).obj
          (ineqSlackPenaltyMaxProgram P gPen νPen).feasibleSet (x, 0) := by
  let Q : NonlinearProgram E ιEqH (ιIneqH ⊕ ιIneqP) := ⟨P.obj, P.eqCon, Sum.elim P.ineqCon gPen⟩
  have hxQ : Q.neg.IsFeasible x :=
    ⟨hx.1, fun j ↦ match j with | Sum.inl j => hx.2 j | Sum.inr j => hg j⟩
  have hminQ : IsLocalMinOn Q.neg.obj Q.neg.feasibleSet x := by
    rw [← NonlinearProgram.isLocalMaxOn_iff_isLocalMinOn_neg]
    have hset : Q.feasibleSet = {y | P.IsFeasible y ∧ ∀ j, 0 ≤ gPen j y} := by
      ext y; simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
        Sum.forall, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq, Q]; tauto
    rwa [hset]
  obtain ⟨⟨μKkt, lamKkt⟩, hkkt, huniq⟩ :=
    Q.neg.existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ hxQ hminQ
      (hObj.differentiableAt one_ne_zero).neg (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
      (fun j ↦ match j with
        | Sum.inl j => (hIneqH j).hasStrictFDerivAt_fderiv one_ne_zero
        | Sum.inr j => (hIneqP j).hasStrictFDerivAt_fderiv one_ne_zero)
      ((NonlinearProgram.hasLICQ_neg_iff Q x).2 hlicq)
  exact ⟨(μKkt, lamKkt), ⟨hkkt, fun νPen hν ↦
    isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_isKKTPoint_hasLICQ P gPen hkkt hmax
      (hObj.hasStrictFDerivAt_fderiv one_ne_zero)
      (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
      (fun j ↦ (hIneqH j).hasStrictFDerivAt_fderiv one_ne_zero)
      (fun j ↦ (hIneqP j).hasStrictFDerivAt_fderiv one_ne_zero) hlicq hν⟩,
    fun q ⟨hq, _⟩ ↦ huniq q hq⟩

end SlackLICQ

section SlackNoMin
variable {E ιEqH ιIneqH ιIneqP : Type*} [Fintype ιIneqP]

/-- Along the feasible ray `s + t • Pi.single j₀ 1` (`t ≥ 0`) with `0 < νPen j₀`, the objective of
`ineqSlackPenaltyMaxProgram P gPen νPen` tends to `-∞`. -/
theorem tendsto_ineqSlackPenaltyMaxProgram_obj_atTop [DecidableEq ιIneqP]
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ)
    (x : E) (s : ιIneqP → ℝ) {j₀ : ιIneqP} (hν : 0 < νPen j₀) :
    Tendsto (fun t : ℝ ↦ (ineqSlackPenaltyMaxProgram P gPen νPen).obj
      (x, s + t • Pi.single j₀ (1 : ℝ))) atTop atBot := by
  have heq : (fun t : ℝ ↦ (ineqSlackPenaltyMaxProgram P gPen νPen).obj
      (x, s + t • Pi.single j₀ (1 : ℝ))) =
      fun t : ℝ ↦ (P.obj x - ∑ j, νPen j * s j) + (-νPen j₀) * t := by
    funext t
    simp only [ineqSlackPenaltyMaxProgram_obj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  rw [heq]
  exact tendsto_atBot_add_const_left _ _
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hν))

/-- **No feasible local minimizer for the slack-variable maximization reformulation**: whenever at
least one slack penalty weight `νPen j₀` is strictly positive, no feasible point `(x, s)` is a local
minimizer of `ineqSlackPenaltyMaxProgram P gPen νPen`. -/
theorem not_isLocalMinOn_ineqSlackPenaltyMaxProgram [TopologicalSpace E]
    (P : NonlinearProgram E ιEqH ιIneqH) (gPen : ιIneqP → E → ℝ) (νPen : ιIneqP → ℝ)
    (hν : ∃ j₀, 0 < νPen j₀) {x : E} {s : ιIneqP → ℝ}
    (hfeas : (ineqSlackPenaltyMaxProgram P gPen νPen).IsFeasible (x, s)) :
    ¬ IsLocalMinOn (ineqSlackPenaltyMaxProgram P gPen νPen).obj
      (ineqSlackPenaltyMaxProgram P gPen νPen).feasibleSet (x, s) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hν
  intro hmin
  let γ : ℝ → E × (ιIneqP → ℝ) := fun t ↦ (x, s + t • Pi.single j₀ (1 : ℝ))
  have hγ_cont : Continuous γ :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hγ_feas : ∀ t : ℝ, 0 ≤ t →
      γ t ∈ (ineqSlackPenaltyMaxProgram P gPen νPen).feasibleSet := fun t ht ↦ by
    have hsf := (isFeasible_ineqSlackPenaltyMaxProgram_iff P gPen νPen (x, s)).1 hfeas
    rw [NonlinearProgram.mem_feasibleSet_iff, isFeasible_ineqSlackPenaltyMaxProgram_iff]
    refine ⟨hsf.1, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hs : 0 ≤ (Pi.single j₀ (1 : ℝ) : ιIneqP → ℝ) j := by by_cases hj : j = j₀ <;> simp [hj]
      exact add_nonneg (hsf.2.1 j) (mul_nonneg ht hs)
    · have hs : 0 ≤ t * (Pi.single j₀ (1 : ℝ) : ιIneqP → ℝ) j :=
        mul_nonneg ht (by by_cases hj : j = j₀ <;> simp [hj])
      change 0 ≤ gPen j x + (s j + t * (Pi.single j₀ (1 : ℝ) : ιIneqP → ℝ) j); linarith [hsf.2.2 j]
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (x, s)) := by
    rw [show (x, s) = γ 0 from by simp [γ]]; exact hγ_cont.continuousAt.tendsto
  have htend : Tendsto γ (𝓝[>] (0 : ℝ))
      (𝓝[(ineqSlackPenaltyMaxProgram P gPen νPen).feasibleSet] (x, s)) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ_tend.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ hγ_feas t ht.le⟩
  rw [IsLocalMinOn, IsMinFilter] at hmin
  obtain ⟨t, hle, ht0⟩ := (htend.eventually hmin |>.and self_mem_nhdsWithin).exists
  have hobj_lt : (ineqSlackPenaltyMaxProgram P gPen νPen).obj (γ t) <
      (ineqSlackPenaltyMaxProgram P gPen νPen).obj (x, s) := by
    simp only [γ, ineqSlackPenaltyMaxProgram_obj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; linarith [mul_pos ht0 hj₀]
  exact not_lt_of_ge hle hobj_lt

end SlackNoMin

/-! ### 4. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_coord (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for $P$ with hard equality $y_1 = 0$ and
penalized inequality $g_0(y) = y_0 \ge 0$ at $x^* = (0, 0)$, LICQ holds with KKT multiplier
$\lambda_0^* = 1 < 2 = \nu_0$, yielding local optimality for the `min` and `max` exact penalties as
well as the slack-variable reformulation at `(0, 0)`, while no feasible point is a local minimizer
of the slack program. -/
theorem exists_exactPenalty_min_max_slack_witness_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty)
      (gPen : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (νPen : Fin 1 → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (μKkt : Fin 1 ⊕ Empty → ℝ) (lamKkt : Empty ⊕ Fin 1 → ℝ),
      (P.combine Empty.elim gPen).IsFeasible x ∧
      (P.combine Empty.elim gPen).HasLICQ x ∧
      (P.combine Empty.elim gPen).IsKKTPoint x μKkt lamKkt ∧
      lamKkt (Sum.inr 0) < νPen 0 ∧
      IsLocalMinOn (exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim νPen)
        P.feasibleSet x ∧
      IsLocalMaxOn (exactPenaltyMaxObj P.neg.obj Empty.elim gPen Empty.elim νPen)
        P.neg.feasibleSet x ∧
      IsLocalMaxOn (ineqSlackPenaltyMaxProgram P.neg gPen νPen).obj
        (ineqSlackPenaltyMaxProgram P.neg gPen νPen).feasibleSet (x, 0) ∧
      ∀ z : EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ),
        (ineqSlackPenaltyMaxProgram P.neg gPen νPen).IsFeasible z →
        ¬ IsLocalMinOn (ineqSlackPenaltyMaxProgram P.neg gPen νPen).obj
          (ineqSlackPenaltyMaxProgram P.neg gPen νPen).feasibleSet z := by
  let P : NonlinearProgram R2 (Fin 1) Empty := ⟨fun y ↦ y 0, fun _ y ↦ y 1, Empty.elim⟩
  let gPen : Fin 1 → R2 → ℝ := fun _ y ↦ y 0; let νPen : Fin 1 → ℝ := fun _ ↦ 2; let x : R2 := 0
  let μKkt : Fin 1 ⊕ Empty → ℝ := fun _ ↦ 0; let lamKkt : Empty ⊕ Fin 1 → ℝ := fun _ ↦ 1
  let Q := P.combine (Empty.elim : Empty → R2 → ℝ) gPen
  have hx : Q.IsFeasible x := by
    rw [NonlinearProgram.isFeasible_combine_iff]
    exact ⟨⟨fun _ ↦ by simp [P, x], isEmptyElim⟩, isEmptyElim, fun _ ↦ by simp [gPen, x]⟩
  have hlicq : Q.HasLICQ x := by
    rw [Q.hasLICQ_iff_forall_sum_eq_zero x]; intro μ lam _ hsum
    have hsum' : μ (Sum.inl 0) • proj2 1 + lam (Sum.inr 0) • proj2 0 = 0 := by
      simpa [Q, P, gPen, fderiv_coord, Finset.univ_unique] using hsum
    have hμ0 : μ (Sum.inl 0) = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L ↦ L e1) hsum'
    have hlam0 : lam (Sum.inr 0) = 0 := by
      simpa [proj2_apply, e0] using congr_arg (fun L ↦ L e0) hsum'
    exact ⟨funext fun i ↦ match i with
        | Sum.inl i => by fin_cases i; exact hμ0
        | Sum.inr i => i.elim,
      funext fun j ↦ match j with
        | Sum.inl j => j.elim
        | Sum.inr j => by fin_cases j; exact hlam0⟩
  have hkkt : Q.IsKKTPoint x μKkt lamKkt :=
    ⟨hx, fun _ ↦ zero_le_one,
      fun j ↦ match j with
        | Sum.inl j => j.elim
        | Sum.inr j => by simp [Q, gPen, x],
      by ext v; simp [Q, P, gPen, μKkt, lamKkt, fderiv_coord]⟩
  have hminQ : IsLocalMinOn Q.obj Q.feasibleSet x :=
    (show IsMinOn Q.obj Q.feasibleSet x from fun y hy ↦ by
      have hy0 : 0 ≤ y 0 := by simpa [Q, gPen] using hy.2 (Sum.inr 0)
      simpa [Q, P, x] using hy0).isLocalMinOn
  have hpenMin : IsLocalMinOn (exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim νPen)
      P.feasibleSet x :=
    isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ P Empty.elim gPen hkkt hminQ
      (by simpa [Q, P, fderiv_coord] using (proj2 0).hasStrictFDerivAt)
      (fun i ↦ match i with
        | Sum.inl i => by simpa [Q, P, fderiv_coord] using (proj2 1).hasStrictFDerivAt
        | Sum.inr i => i.elim)
      (fun j ↦ match j with
        | Sum.inl j => j.elim
        | Sum.inr j => by simpa [Q, gPen, fderiv_coord] using (proj2 0).hasStrictFDerivAt)
      hlicq (fun i : Empty ↦ i.elim) (fun j ↦ by fin_cases j; norm_num [lamKkt, νPen])
  have hmaxQ : IsLocalMaxOn (P.neg.combine (Empty.elim : Empty → R2 → ℝ) gPen).obj
      (P.neg.combine (Empty.elim : Empty → R2 → ℝ) gPen).feasibleSet x := by
    rw [← NonlinearProgram.combine_neg, NonlinearProgram.isLocalMaxOn_iff_isLocalMinOn_neg,
      NonlinearProgram.neg_neg]; exact hminQ
  have hkkt_neg : (P.neg.combine (Empty.elim : Empty → R2 → ℝ) gPen).neg.IsKKTPoint
      x μKkt lamKkt := by rw [← NonlinearProgram.combine_neg, NonlinearProgram.neg_neg]; exact hkkt
  have hpenMax : IsLocalMaxOn (exactPenaltyMaxObj P.neg.obj Empty.elim gPen Empty.elim νPen)
      P.neg.feasibleSet x :=
    isLocalMaxOn_exactPenaltyMaxObj_of_isKKTPoint_hasLICQ P.neg Empty.elim gPen hkkt_neg hmaxQ
      (by simpa [NonlinearProgram.combine_obj, NonlinearProgram.neg_obj, P, fderiv_neg,
        fderiv_coord] using (proj2 0).hasStrictFDerivAt.neg)
      (fun i ↦ match i with
        | Sum.inl i => by simpa [NonlinearProgram.combine_eqCon,
            NonlinearProgram.neg_eqCon, P, fderiv_coord] using (proj2 1).hasStrictFDerivAt
        | Sum.inr i => i.elim)
      (fun j ↦ match j with
        | Sum.inl j => j.elim
        | Sum.inr j => by simpa [NonlinearProgram.combine_ineqCon,
            NonlinearProgram.neg_ineqCon, gPen, fderiv_coord] using (proj2 0).hasStrictFDerivAt)
      ((Q.hasLICQ_neg_iff x).2 hlicq) (fun i : Empty ↦ i.elim)
      (fun j ↦ by fin_cases j; norm_num [lamKkt, νPen])
  have hslackMax : IsLocalMaxOn (ineqSlackPenaltyMaxProgram P.neg gPen νPen).obj
      (ineqSlackPenaltyMaxProgram P.neg gPen νPen).feasibleSet (x, 0) :=
    isLocalMaxOn_ineqSlackPenaltyMaxProgram_zero_of_isLocalMaxOn_exactPenaltyMaxObj P.neg gPen νPen
      (fun _ ↦ by norm_num [νPen]) (fun _ ↦ by simp [gPen, x]) hpenMax
  exact ⟨P, gPen, νPen, x, μKkt, lamKkt, hx, hlicq, hkkt,
    by norm_num [lamKkt, νPen], hpenMin, hpenMax, hslackMax, fun z hz ↦
      not_isLocalMinOn_ineqSlackPenaltyMaxProgram P.neg gPen νPen ⟨0, by norm_num [νPen]⟩ hz⟩

/-- Sharpness witness 1 on `EuclideanSpace ℝ (Fin 2)`: for $\min \{y_0 \mid y_0 \ge 0\}$ at
$x = (0, 0)$, LICQ holds with unique KKT multiplier $\lambda_0^* = 1$, yet for every penalty weight
$\nu < 1$, $(0, 0)$ fails to be a local minimizer of the exact penalty function. -/
theorem exists_exactPenalty_below_threshold_not_isLocalMinOn_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty Empty)
      (gPen : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (lamKkt : Empty ⊕ Fin 1 → ℝ),
      (P.combine Empty.elim gPen).HasLICQ x ∧
      (P.combine Empty.elim gPen).IsKKTPoint x isEmptyElim lamKkt ∧
      IsMinOn (P.combine Empty.elim gPen).obj (P.combine Empty.elim gPen).feasibleSet x ∧
      ∀ ν : ℝ, ν < lamKkt (Sum.inr 0) →
        ¬ IsLocalMinOn (exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim (fun _ ↦ ν))
          P.feasibleSet x := by
  let P : NonlinearProgram R2 Empty Empty := ⟨fun y ↦ y 0, Empty.elim, Empty.elim⟩
  let gPen : Fin 1 → R2 → ℝ := fun _ y ↦ y 0; let x : R2 := 0
  let lamKkt : Empty ⊕ Fin 1 → ℝ := fun _ ↦ 1
  let Q := P.combine (Empty.elim : Empty → R2 → ℝ) gPen
  have hx : Q.IsFeasible x := by
    rw [NonlinearProgram.isFeasible_combine_iff]
    exact ⟨⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, fun _ ↦ by simp [gPen, x]⟩
  have hlicq : Q.HasLICQ x := by
    rw [Q.hasLICQ_iff_forall_sum_eq_zero x]; intro _ lam _ hsum
    have hsum' : lam (Sum.inr 0) • proj2 0 = 0 := by
      simpa [Q, P, gPen, fderiv_coord, Finset.univ_unique] using hsum
    have hlam0 : lam (Sum.inr 0) = 0 := by
      simpa [proj2_apply, e0] using congr_arg (fun L ↦ L e0) hsum'
    exact ⟨funext isEmptyElim, funext fun j ↦ match j with
        | Sum.inl j => j.elim
        | Sum.inr j => by fin_cases j; exact hlam0⟩
  have hkkt : Q.IsKKTPoint x isEmptyElim lamKkt :=
    ⟨hx, fun _ ↦ zero_le_one,
      fun j ↦ match j with
        | Sum.inl j => j.elim
        | Sum.inr j => by simp [Q, gPen, x],
      by ext v; simp [Q, P, gPen, lamKkt, fderiv_coord]⟩
  refine ⟨P, gPen, x, lamKkt, hlicq, hkkt, fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := by simpa [Q, gPen] using hy.2 (Sum.inr 0)
    simpa [Q, P, x] using hy0, fun ν hν hmin ↦ ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨r, hr, hball⟩ := hmin; let y : R2 := WithLp.toLp 2 ![-(r / 2), 0]
  have hnorm : ‖y‖ = r / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_two, Real.sqrt_sq (half_pos hr).le]
  have hle := hball (by rw [dist_zero_right, hnorm]; exact half_lt_self hr)
    ⟨isEmptyElim, isEmptyElim⟩
  have hvalx : exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim (fun _ ↦ ν) x = 0 := by
    simp [exactPenaltyMinObj_apply, weightedL1Penalty_apply, P, gPen, x]
  have hvaly : exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim (fun _ ↦ ν) y =
      -(r / 2) + ν * (r / 2) := by
    simp [exactPenaltyMinObj_apply, weightedL1Penalty_apply, P, gPen, y,
      max_eq_left (half_pos hr).le]
  have hlam1 : lamKkt (Sum.inr 0) = 1 := rfl
  rw [hvalx, hvaly] at hle
  linarith [show -(r / 2) + ν * (r / 2) < 0 by nlinarith [half_pos hr, hν, hlam1]]

/-- Sharpness witness 2 on `EuclideanSpace ℝ (Fin 2)`: for $\min \{-y_0 \mid -y_0^2 \ge 0\}$ at
$x = (0, 0)$, $0$ globally minimizes the objective on the feasible set $\{y : y_0 = 0\}$, LICQ
fails ($\mathrm{D}g_0(0) = 0$), and $0$ fails to be a local minimizer of the exact penalty function
for every $\nu \ge 0$. -/
theorem exists_exactPenalty_not_hasLICQ_not_isLocalMinOn_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty Empty)
      (gPen : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (P.combine Empty.elim gPen).IsFeasible x ∧
      ¬ (P.combine Empty.elim gPen).HasLICQ x ∧
      IsMinOn (P.combine Empty.elim gPen).obj (P.combine Empty.elim gPen).feasibleSet x ∧
      ∀ ν : ℝ, 0 ≤ ν →
        ¬ IsLocalMinOn (exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim (fun _ ↦ ν))
          P.feasibleSet x := by
  let P : NonlinearProgram R2 Empty Empty := ⟨fun y ↦ -y 0, Empty.elim, Empty.elim⟩
  let gPen : Fin 1 → R2 → ℝ := fun _ y ↦ -(y 0) ^ 2; let x : R2 := 0
  let Q := P.combine (Empty.elim : Empty → R2 → ℝ) gPen
  have hx : Q.IsFeasible x := by
    rw [NonlinearProgram.isFeasible_combine_iff]
    exact ⟨⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, fun _ ↦ by simp [gPen, x]⟩
  have hnot_licq : ¬ Q.HasLICQ x := fun hlicq ↦ by
    have hderiv : fderiv ℝ (Q.ineqCon (Sum.inr 0)) x = 0 := by
      have hsq : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) ((2 * x 0) • proj2 0) x := by
        simpa [pow_one, mul_comm] using (proj2 0).hasFDerivAt.pow 2
      have hx0 : x 0 = 0 := rfl; simpa [Q, gPen, hx0] using hsq.fun_neg.fderiv
    have hres := (Q.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq (isEmptyElim : Empty ⊕ Empty → ℝ)
      (Sum.elim isEmptyElim (fun _ ↦ 1)) (fun j hj ↦ by
        rcases j with j | j
        · exact j.elim
        · exact absurd (by simp [Q, gPen, x]) hj)
      (by simp [hderiv])
    have h10 : (1 : ℝ) = 0 := congr_fun hres.2 (Sum.inr 0); norm_num at h10
  have hminQ : IsMinOn Q.obj Q.feasibleSet x := fun y hy ↦ by
    have hy0_sq : 0 ≤ -(y 0) ^ 2 := by simpa [Q, gPen] using hy.2 (Sum.inr 0)
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0)]
    simp [Q, P, x, hy0]
  refine ⟨P, gPen, x, hx, hnot_licq, hminQ, fun ν hν hmin ↦ ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨r, hr, hball⟩ := hmin
  let t : ℝ := min (r / 2) (1 / (2 * (ν + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hr) (div_pos one_pos (by linarith))
  let y : R2 := WithLp.toLp 2 ![t, 0]
  have hnorm : ‖y‖ = t := by
    rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_two, Real.sqrt_sq ht_pos.le]
  have hle := hball
    (by rw [dist_zero_right, hnorm]; exact (min_le_left _ _).trans_lt (half_lt_self hr))
    ⟨isEmptyElim, isEmptyElim⟩
  have hvalx : exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim (fun _ ↦ ν) x = 0 := by
    simp [exactPenaltyMinObj_apply, weightedL1Penalty_apply, P, gPen, x]
  have hvaly : exactPenaltyMinObj P.obj Empty.elim gPen Empty.elim (fun _ ↦ ν) y =
      -t + ν * t ^ 2 := by
    simp [exactPenaltyMinObj_apply, weightedL1Penalty_apply, P, gPen, y, max_eq_left (sq_nonneg t)]
  rw [hvalx, hvaly] at hle
  have hνt : ν * t ≤ 1 / 2 := calc
    ν * t ≤ (ν + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    _ ≤ (ν + 1) * (1 / (2 * (ν + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    _ = 1 / 2 := by field_simp
  have hneg : -t + ν * t ^ 2 < 0 := by
    rw [show -t + ν * t ^ 2 = t * (ν * t - 1) by ring]
    exact mul_neg_of_pos_of_neg ht_pos (by linarith)
  linarith

end Witnesses

end Optimization
