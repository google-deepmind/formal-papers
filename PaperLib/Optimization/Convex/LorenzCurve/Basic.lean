/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lorenz Curves, Gini Integrals, and Discrete Order-Statistic Equity Functionals

Foundational continuous and discrete theory of Lorenz curves, Gini coefficients, trapezoidal
quadrature equivalence, unweighted Gini mean difference, majorization (Schur-convexity), and
the strict Pigou--Dalton principle of transfers over canonical Mathlib/TauCeti types:

1. **Continuous Lorenz curves and Gini integral**: `PaperLib.Optimization.IsLorenzCurve`,
   `PaperLib.Optimization.IsConvexLorenzCurve`, `PaperLib.Optimization.concentratedLorenz`, and
   `PaperLib.Optimization.lorenzGini`, with integrability, simplified integral, bounds `[0, 1]`,
   order reversal, extreme concentration (`= 1`), and a monotone nonconvex witness.
2. **Discrete Lorenz curves and Gini functionals**: `PaperLib.Optimization.lorenzKnot`,
   `PaperLib.Optimization.discreteLorenzCurve`, `PaperLib.Optimization.giniEquityUtility`, and
   `PaperLib.Optimization.discreteGini`, with continuity on `ℝ` and `[0, 1]`, exact affine
   interpolation on every `[k / m, (k + 1) / m]`, pointwise-supremum formula, and
   `IsConvexLorenzCurve`.
3. **Trapezoidal quadrature and finite-population properties**: subinterval trapezoid integrals,
   trapezoid weighted order-statistic sum, `lorenzGini (discreteLorenzCurve x) = discreteGini x`,
   product identity, permutation/scale invariance, bounds `0 ≤ discreteGini x ≤ 1 - 1 / m`,
   single-coordinate concentration `discreteGini (Pi.single i₀ c) = 1 - 1 / m`, and limit `→ 1`.
4. **Mean difference, majorization, and Pigou--Dalton transfers**: unweighted Gini mean difference
   identity, `discreteGini x = 0 ↔ ∀ i j, x i = x j`, Schur-concavity of `giniEquityUtility`,
   Schur-convexity of `discreteGini` under `TauCeti.MajorizedBy`, and strict Pigou--Dalton
   transfer improvement.
5. **Non-vacuity check**: private finite-population witness on `Fin 3`.

## Main declarations

* `PaperLib.Optimization.IsLorenzCurve`, `PaperLib.Optimization.IsConvexLorenzCurve`,
  `PaperLib.Optimization.concentratedLorenz`, `PaperLib.Optimization.lorenzGini`,
  `PaperLib.Optimization.IsLorenzCurve.intervalIntegrable`,
  `PaperLib.Optimization.lorenzGini_eq_one_sub_two_integral`,
  `PaperLib.Optimization.isConvexLorenzCurve_id`, `PaperLib.Optimization.lorenzGini_id`,
  `PaperLib.Optimization.lorenzGini_nonneg`, `PaperLib.Optimization.lorenzGini_le_one`,
  `PaperLib.Optimization.lorenzGini_anti_of_le`,
  `PaperLib.Optimization.isConvexLorenzCurve_concentratedLorenz`,
  `PaperLib.Optimization.lorenzGini_concentratedLorenz`,
  `PaperLib.Optimization.exists_isLorenzCurve_not_convex`
* `PaperLib.Optimization.lorenzKnot`, `PaperLib.Optimization.discreteLorenzCurve`,
  `PaperLib.Optimization.giniEquityUtility`, `PaperLib.Optimization.discreteGini`,
  `PaperLib.Optimization.discreteLorenzCurve_eq_on_Icc`,
  `PaperLib.Optimization.continuousOn_discreteLorenzCurve`,
  `PaperLib.Optimization.isConvexLorenzCurve_discreteLorenzCurve`
* `PaperLib.Optimization.integral_discreteLorenzCurve_subinterval`,
  `PaperLib.Optimization.trapezoid_weighted_orderStat_sum`,
  `PaperLib.Optimization.lorenzGini_discreteLorenzCurve_eq_discreteGini`,
  `PaperLib.Optimization.mul_one_sub_discreteGini_eq_giniEquityUtility`,
  `PaperLib.Optimization.discreteGini_nonneg`,
  `PaperLib.Optimization.discreteGini_le_one_sub_inv`, `PaperLib.Optimization.discreteGini_le_one`,
  `PaperLib.Optimization.discreteGini_single`,
  `PaperLib.Optimization.tendsto_discreteGini_upperBound`
* `PaperLib.Optimization.discreteGini_eq_mean_diff`,
  `PaperLib.Optimization.discreteGini_eq_zero_iff`,
  `PaperLib.Optimization.giniEquityUtility_antitone_majorizedBy`,
  `PaperLib.Optimization.discreteGini_mono_majorizedBy`,
  `PaperLib.Optimization.giniEquityUtility_pigouDalton_lt`,
  `PaperLib.Optimization.discreteGini_pigouDalton_lt`

## References

* J. L. Gastwirth, *A General Definition of the Lorenz Curve*, Econometrica **39** (1971),
  1037–1039, doi:10.2307/1909675.
* J. L. Gastwirth, *The Estimation of the Lorenz Curve and Gini Index*, The Review of Economics
  and Statistics **54** (1972), 306–316, doi:10.2307/1937992.
* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer Series in Statistics, Springer, 2011,
  doi:10.1007/978-0-387-68276-1.
* Douglas Alem, Aakil M. Caunhye, Alfredo Moreno, *Revisiting Gini for equitable humanitarian
  logistics*, arXiv:2106.12686 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function MeasureTheory Set

namespace PaperLib.Optimization

/-! ### 1. Continuous Lorenz curves and Gini integral functional -/

section ContinuousLorenz

/-- A real function `L : ℝ → ℝ` is a *Lorenz curve* on `[0, 1]` when `L 0 = 0`, `L 1 = 1`,
`L` is monotone nondecreasing on `[0, 1]`, and `0 ≤ L p ≤ p` for every `p ∈ [0, 1]`. -/
def IsLorenzCurve (L : ℝ → ℝ) : Prop :=
  L 0 = 0 ∧ L 1 = 1 ∧ MonotoneOn L (Set.Icc 0 1) ∧
    ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L p ∧ L p ≤ p

/-- Definitional unfolding lemma for `IsLorenzCurve`. -/
theorem isLorenzCurve_def (L : ℝ → ℝ) :
    IsLorenzCurve L ↔
      L 0 = 0 ∧ L 1 = 1 ∧ MonotoneOn L (Set.Icc 0 1) ∧
        ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L p ∧ L p ≤ p := by
  rw [IsLorenzCurve]

/-- Equivalence characterization of `IsLorenzCurve`. -/
@[grind =]
theorem isLorenzCurve_iff {L : ℝ → ℝ} :
    IsLorenzCurve L ↔
      L 0 = 0 ∧ L 1 = 1 ∧ MonotoneOn L (Set.Icc 0 1) ∧
        ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L p ∧ L p ≤ p :=
  isLorenzCurve_def L

/-- A Lorenz curve vanishes at `0`. -/
theorem IsLorenzCurve.map_zero {L : ℝ → ℝ} (hL : IsLorenzCurve L) : L 0 = 0 :=
  ((isLorenzCurve_def L).mp hL).1

/-- A Lorenz curve takes the value `1` at `1`. -/
theorem IsLorenzCurve.map_one {L : ℝ → ℝ} (hL : IsLorenzCurve L) : L 1 = 1 :=
  ((isLorenzCurve_def L).mp hL).2.1

/-- A Lorenz curve is monotone nondecreasing on `[0, 1]`. -/
theorem IsLorenzCurve.monotoneOn {L : ℝ → ℝ} (hL : IsLorenzCurve L) :
    MonotoneOn L (Set.Icc 0 1) :=
  ((isLorenzCurve_def L).mp hL).2.2.1

/-- A Lorenz curve is nonnegative on `[0, 1]`. -/
theorem IsLorenzCurve.nonneg {L : ℝ → ℝ} (hL : IsLorenzCurve L) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ L p :=
  (((isLorenzCurve_def L).mp hL).2.2.2 p hp).1

/-- A Lorenz curve lies on or below the line of perfect equality `p ↦ p` on `[0, 1]`. -/
theorem IsLorenzCurve.le_self {L : ℝ → ℝ} (hL : IsLorenzCurve L) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : L p ≤ p :=
  (((isLorenzCurve_def L).mp hL).2.2.2 p hp).2

/-- Every Lorenz curve is interval-integrable on `[0, 1]` by monotonicity on a compact interval. -/
theorem IsLorenzCurve.intervalIntegrable {L : ℝ → ℝ} (hL : IsLorenzCurve L) :
    IntervalIntegrable L volume 0 1 := by
  refine MonotoneOn.intervalIntegrable ?_
  simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hL.monotoneOn

/-- A *convex Lorenz curve* is a Lorenz curve on `[0, 1]` that is also convex on `[0, 1]`. -/
def IsConvexLorenzCurve (L : ℝ → ℝ) : Prop :=
  IsLorenzCurve L ∧ ConvexOn ℝ (Set.Icc 0 1) L

/-- Definitional unfolding lemma for `IsConvexLorenzCurve`. -/
theorem isConvexLorenzCurve_def (L : ℝ → ℝ) :
    IsConvexLorenzCurve L ↔ IsLorenzCurve L ∧ ConvexOn ℝ (Set.Icc 0 1) L := by
  rw [IsConvexLorenzCurve]

/-- Equivalence characterization of `IsConvexLorenzCurve`. -/
@[grind =]
theorem isConvexLorenzCurve_iff {L : ℝ → ℝ} :
    IsConvexLorenzCurve L ↔ IsLorenzCurve L ∧ ConvexOn ℝ (Set.Icc 0 1) L :=
  isConvexLorenzCurve_def L

/-- Extract the underlying `IsLorenzCurve` property from `IsConvexLorenzCurve`. -/
theorem IsConvexLorenzCurve.isLorenzCurve {L : ℝ → ℝ} (hL : IsConvexLorenzCurve L) :
    IsLorenzCurve L :=
  ((isConvexLorenzCurve_def L).mp hL).1

/-- Extract convexity on `[0, 1]` from `IsConvexLorenzCurve`. -/
theorem IsConvexLorenzCurve.convexOn {L : ℝ → ℝ} (hL : IsConvexLorenzCurve L) :
    ConvexOn ℝ (Set.Icc 0 1) L :=
  ((isConvexLorenzCurve_def L).mp hL).2

/-- The extreme concentrated Lorenz curve `1_{p ≥ 1}`, representing complete concentration in a
single limit atom. -/
noncomputable def concentratedLorenz (p : ℝ) : ℝ :=
  if p < 1 then 0 else 1

/-- Definitional unfolding lemma for `concentratedLorenz`. -/
theorem concentratedLorenz_def (p : ℝ) :
    concentratedLorenz p = if p < 1 then 0 else 1 := by
  rw [concentratedLorenz]

/-- Pointwise evaluation of `concentratedLorenz`. -/
@[simp, grind =]
theorem concentratedLorenz_apply (p : ℝ) :
    concentratedLorenz p = if p < 1 then 0 else 1 :=
  concentratedLorenz_def p

/-- The continuous Gini integral functional `G(L) := 2 * ∫ p in 0..1, (p - L p)`, measuring
twice the area between the line of perfect equality and `L` on `[0, 1]`. -/
noncomputable def lorenzGini (L : ℝ → ℝ) : ℝ :=
  2 * ∫ p in (0 : ℝ)..1, (p - L p)

/-- Definitional unfolding lemma for `lorenzGini`. -/
theorem lorenzGini_def (L : ℝ → ℝ) :
    lorenzGini L = 2 * ∫ p in (0 : ℝ)..1, (p - L p) := by
  rw [lorenzGini]

/-- Pointwise evaluation of `lorenzGini`. -/
@[simp, grind =]
theorem lorenzGini_apply (L : ℝ → ℝ) :
    lorenzGini L = 2 * ∫ p in (0 : ℝ)..1, (p - L p) :=
  lorenzGini_def L

/-- For any interval-integrable function `L` on `[0, 1]`,
`lorenzGini L = 1 - 2 * ∫ p in 0..1, L p`. -/
theorem lorenzGini_eq_one_sub_two_integral {L : ℝ → ℝ}
    (hL : IntervalIntegrable L volume 0 1) :
    lorenzGini L = 1 - 2 * ∫ p in (0 : ℝ)..1, L p := by
  have hid : IntervalIntegrable (fun p : ℝ ↦ p) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [lorenzGini_def, intervalIntegral.integral_sub hid hL, integral_id]
  ring

/-- The identity map `id` is a convex Lorenz curve on `[0, 1]`, representing perfect equality. -/
theorem isConvexLorenzCurve_id : IsConvexLorenzCurve id :=
  ⟨⟨rfl, rfl, monotoneOn_id, fun _ hp ↦ ⟨hp.1, le_rfl⟩⟩, convexOn_id (convex_Icc 0 1)⟩

/-- The Gini integral of the perfect-equality Lorenz curve `id` vanishes. -/
theorem lorenzGini_id : lorenzGini id = 0 := by
  simp

/-- Every Lorenz curve has nonnegative Gini integral. -/
theorem lorenzGini_nonneg {L : ℝ → ℝ} (hL : IsLorenzCurve L) : 0 ≤ lorenzGini L := by
  rw [lorenzGini_def]
  have hint : 0 ≤ ∫ p in (0 : ℝ)..1, (p - L p) :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦ sub_nonneg.mpr (hL.le_self hp)
  linarith

/-- Every Lorenz curve has Gini integral at most `1`. -/
theorem lorenzGini_le_one {L : ℝ → ℝ} (hL : IsLorenzCurve L) : lorenzGini L ≤ 1 := by
  rw [lorenzGini_eq_one_sub_two_integral hL.intervalIntegrable]
  have hint : 0 ≤ ∫ p in (0 : ℝ)..1, L p :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦ hL.nonneg hp
  linarith

/-- Order reversal of the Gini integral under pointwise domination on `[0, 1]`. -/
theorem lorenzGini_anti_of_le {L₁ L₂ : ℝ → ℝ}
    (hL₁ : IntervalIntegrable L₁ volume 0 1) (hL₂ : IntervalIntegrable L₂ volume 0 1)
    (hle : ∀ p ∈ Set.Icc (0 : ℝ) 1, L₁ p ≤ L₂ p) :
    lorenzGini L₂ ≤ lorenzGini L₁ := by
  rw [lorenzGini_def, lorenzGini_def]
  have hid : IntervalIntegrable (fun p : ℝ ↦ p) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one (hid.sub hL₂) (hid.sub hL₁)
    fun p hp ↦ sub_le_sub_left (hle p hp) p
  linarith

/-- The extreme concentrated Lorenz curve `concentratedLorenz` is a convex Lorenz curve. -/
theorem isConvexLorenzCurve_concentratedLorenz : IsConvexLorenzCurve concentratedLorenz := by
  refine ⟨⟨by simp, by simp, ?_, ?_⟩, ⟨convex_Icc 0 1, ?_⟩⟩
  · intro p _ q _ hpq
    simp only [concentratedLorenz_apply]
    split_ifs <;> linarith
  · intro p hp
    simp only [concentratedLorenz_apply]
    split_ifs with h1
    · exact ⟨le_rfl, hp.1⟩
    · have hp1 : p = 1 := le_antisymm hp.2 (not_lt.mp h1)
      subst hp1; exact ⟨zero_le_one, le_rfl⟩
  · intro p hp q hq a b ha hb hab
    simp only [smul_eq_mul, concentratedLorenz_apply]
    by_cases hcomb : a * p + b * q < 1
    · simp only [hcomb, ↓reduceIte]
      exact add_nonneg (mul_nonneg ha (by split_ifs <;> norm_num))
        (mul_nonneg hb (by split_ifs <;> norm_num))
    · simp only [hcomb, ↓reduceIte]
      have hcomb_ge : 1 ≤ a * p + b * q := not_lt.mp hcomb
      have hap : 0 ≤ a * (1 - p) := mul_nonneg ha (sub_nonneg.mpr hp.2)
      have hbq : 0 ≤ b * (1 - q) := mul_nonneg hb (sub_nonneg.mpr hq.2)
      have ha0 : a * (1 - p) = 0 := le_antisymm (by linarith) hap
      have hb0 : b * (1 - q) = 0 := le_antisymm (by linarith) hbq
      have hpa : a * (if p < 1 then (0 : ℝ) else 1) = a := by
        rcases mul_eq_zero.mp ha0 with rfl | h1p <;> [simp; simp [show p = 1 by linarith]]
      have hqb : b * (if q < 1 then (0 : ℝ) else 1) = b := by
        rcases mul_eq_zero.mp hb0 with rfl | h1q <;> [simp; simp [show q = 1 by linarith]]
      linarith

/-- The extreme concentrated Lorenz curve has Gini integral equal to `1`. -/
theorem lorenzGini_concentratedLorenz : lorenzGini concentratedLorenz = 1 := by
  rw [lorenzGini_eq_one_sub_two_integral
    isConvexLorenzCurve_concentratedLorenz.isLorenzCurve.intervalIntegrable]
  have hzero : ∫ p in (0 : ℝ)..1, concentratedLorenz p = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun p hp ↦ by
      simp [concentratedLorenz_apply, hp.2]
  rw [hzero, intervalIntegral.integral_zero]
  ring

/-- Existence of a monotone Lorenz curve on `[0, 1]` that fails convexity. -/
theorem exists_isLorenzCurve_not_convex :
    ∃ L : ℝ → ℝ, IsLorenzCurve L ∧ ¬ ConvexOn ℝ (Set.Icc 0 1) L := by
  refine ⟨fun p ↦ if p < (1 / 2 : ℝ) then 0 else p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num
  · norm_num
  · intro p _ q hq hpq
    dsimp only; split_ifs <;> linarith [hq.1]
  · intro p hp
    dsimp only; split_ifs <;> exact ⟨by linarith [hp.1], by linarith [hp.1]⟩
  · intro hconv
    have hmid := hconv.2 (show (1 / 4 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (3 / 4 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num [smul_eq_mul] at hmid

end ContinuousLorenz

/-! ### 2. Discrete Lorenz knots, piecewise-linear interpolation, and discrete Gini -/

section DiscreteLorenz

/-- Cumulative share knot `L_x(k / m) := (∑_{j < k} x_{↑, j}) / (∑_i x_i)` of a finite tuple
`x : Fin m → ℝ` (defaulting to `0` if `∑_i x_i = 0`). -/
noncomputable def lorenzKnot {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  (∑ j : Fin m with j.val < k, TauCeti.incSort x j) / (∑ i : Fin m, x i)

/-- Definitional unfolding lemma for `lorenzKnot`. -/
theorem lorenzKnot_def {m : ℕ} (x : Fin m → ℝ) (k : ℕ) :
    lorenzKnot x k =
      (∑ j : Fin m with j.val < k, TauCeti.incSort x j) / (∑ i : Fin m, x i) := by
  rw [lorenzKnot]

/-- Express `lorenzKnot x k` using `TauCeti.prefixSum`. -/
theorem lorenzKnot_eq_prefixSum_div {m : ℕ} (x : Fin m → ℝ) (k : ℕ) :
    lorenzKnot x k = TauCeti.prefixSum k (TauCeti.incSort x) / (∑ i : Fin m, x i) := by
  rw [lorenzKnot_def, TauCeti.prefixSum_def]

/-- The `0`-th Lorenz knot is `0`. -/
@[simp, grind =]
theorem lorenzKnot_zero {m : ℕ} (x : Fin m → ℝ) : lorenzKnot x 0 = 0 := by
  simp [lorenzKnot_eq_prefixSum_div]

/-- Lorenz knots are invariant under coordinate permutations. -/
@[simp, grind =]
theorem lorenzKnot_comp_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    lorenzKnot (x ∘ σ) k = lorenzKnot x k := by
  rw [lorenzKnot_eq_prefixSum_div, lorenzKnot_eq_prefixSum_div, TauCeti.incSort_comp_perm]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ x]

/-- Any Lorenz knot at `k ≥ m` equals `1` when the total sum is nonzero. -/
theorem lorenzKnot_of_le {m : ℕ} (x : Fin m → ℝ) {k : ℕ} (hk : m ≤ k)
    (hsum : ∑ i : Fin m, x i ≠ 0) :
    lorenzKnot x k = 1 := by
  rw [lorenzKnot_eq_prefixSum_div, TauCeti.prefixSum_of_le hk, TauCeti.sum_incSort, div_self hsum]

/-- Successive difference of adjacent Lorenz knots equals the normalized `k`-th order statistic. -/
theorem lorenzKnot_succ_sub {m : ℕ} (x : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    lorenzKnot x (k + 1) - lorenzKnot x k =
      TauCeti.incSort x ⟨k, hk⟩ / (∑ i : Fin m, x i) := by
  rw [lorenzKnot_eq_prefixSum_div, lorenzKnot_eq_prefixSum_div, TauCeti.prefixSum_succ hk,
    add_div, add_sub_cancel_left]

/-- Nonnegativity of `lorenzKnot` for nonnegative tuples. -/
theorem lorenzKnot_nonneg {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ lorenzKnot x k := by
  rw [lorenzKnot_eq_prefixSum_div, TauCeti.prefixSum_def]
  refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ hx i)
  rw [TauCeti.incSort_def]; exact hx _

/-- Monotonicity of `lorenzKnot x` in the knot index `k` for nonnegative tuples. -/
theorem lorenzKnot_monotone {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (lorenzKnot x) := fun _ _ hab ↦ by
  rw [lorenzKnot_eq_prefixSum_div, lorenzKnot_eq_prefixSum_div]
  have hinc : 0 ≤ TauCeti.incSort x := fun j ↦ by rw [TauCeti.incSort_def]; exact hx _
  exact div_le_div_of_nonneg_right (TauCeti.monotone_prefixSum hinc hab)
    (Finset.sum_nonneg fun i _ ↦ hx i)

/-- Piecewise-linear interpolated discrete Lorenz curve `L_x : ℝ → ℝ` through the knots
`(k / m, lorenzKnot x k)` for `0 ≤ k ≤ m` (defined as `0` when `m = 0`). -/
noncomputable def discreteLorenzCurve {m : ℕ} (x : Fin m → ℝ) (p : ℝ) : ℝ :=
  if m = 0 then 0
  else
    let k := min (Nat.floor (p * (m : ℝ))) (m - 1)
    lorenzKnot x k + (p * (m : ℝ) - (k : ℝ)) * (lorenzKnot x (k + 1) - lorenzKnot x k)

/-- Definitional unfolding lemma for `discreteLorenzCurve`. -/
theorem discreteLorenzCurve_def {m : ℕ} (x : Fin m → ℝ) (p : ℝ) :
    discreteLorenzCurve x p =
      if m = 0 then 0
      else
        let k := min (Nat.floor (p * (m : ℝ))) (m - 1)
        lorenzKnot x k + (p * (m : ℝ) - (k : ℝ)) * (lorenzKnot x (k + 1) - lorenzKnot x k) := by
  rw [discreteLorenzCurve]

/-- On `Fin 0`, the discrete Lorenz curve is identically zero. -/
@[simp, grind =]
theorem discreteLorenzCurve_zero_dim (x : Fin 0 → ℝ) (p : ℝ) :
    discreteLorenzCurve x p = 0 := by
  simp [discreteLorenzCurve_def]

/-- The discrete Lorenz curve is invariant under coordinate permutations. -/
@[simp, grind =]
theorem discreteLorenzCurve_comp_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (p : ℝ) :
    discreteLorenzCurve (x ∘ σ) p = discreteLorenzCurve x p := by
  simp [discreteLorenzCurve_def]

/-- Exact affine formula for `discreteLorenzCurve x` on every subinterval
`[k / m, (k + 1) / m]` with `k < m`. -/
theorem discreteLorenzCurve_eq_on_Icc {m : ℕ} (x : Fin m → ℝ) {k : ℕ} (hk : k < m) {p : ℝ}
    (hp : p ∈ Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m)) :
    discreteLorenzCurve x p =
      lorenzKnot x k + (p * (m : ℝ) - (k : ℝ)) * (lorenzKnot x (k + 1) - lorenzKnot x k) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlo : (k : ℝ) ≤ p * (m : ℝ) := (div_le_iff₀ hm_pos).mp hp.1
  have hhi : p * (m : ℝ) ≤ (k : ℝ) + 1 := (le_div_iff₀ hm_pos).mp hp.2
  rw [discreteLorenzCurve_def]
  simp only [hm.ne', ↓reduceIte]
  rcases hhi.eq_or_lt with htop | hlt
  · have hfloor : Nat.floor (p * (m : ℝ)) = k + 1 := by
      rw [htop]; exact_mod_cast Nat.floor_natCast (k + 1)
    rw [hfloor]
    rcases (Nat.succ_le_of_lt hk).eq_or_lt with hlast | hk1
    · rw [show min (k + 1) (m - 1) = k by omega]
    · rw [show min (k + 1) (m - 1) = k + 1 by omega, htop]
      push_cast; ring
  · have hfloor : Nat.floor (p * (m : ℝ)) = k :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo)).mpr ⟨hlo, by exact_mod_cast hlt⟩
    rw [show min (Nat.floor (p * (m : ℝ))) (m - 1) = k by omega]

/-- Evaluation of `discreteLorenzCurve x` at every grid knot `k / m` (`k ≤ m`, `0 < m`). -/
theorem discreteLorenzCurve_knot {m : ℕ} (x : Fin m → ℝ) (hm : 0 < m) {k : ℕ} (hk : k ≤ m) :
    discreteLorenzCurve x ((k : ℝ) / m) = lorenzKnot x k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases hk.eq_or_lt with hkm | hk_lt
  · rw [hkm]
    have hk' : m - 1 < m := Nat.sub_lt hm Nat.one_pos
    have hmem : ((m : ℝ) / m) ∈ Set.Icc (((m - 1 : ℕ) : ℝ) / m)
        ((((m - 1 : ℕ) : ℝ) + 1) / m) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
      exact ⟨div_le_div_of_nonneg_right (by linarith) hm_pos.le,
        div_le_div_of_nonneg_right (by linarith) hm_pos.le⟩
    rw [discreteLorenzCurve_eq_on_Icc x hk' hmem, div_mul_cancel₀ _ hm_pos.ne',
      Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one, Nat.sub_add_cancel hm]
    ring
  · have hmem : ((k : ℝ) / m) ∈ Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hm_pos.le⟩
    rw [discreteLorenzCurve_eq_on_Icc x hk_lt hmem, div_mul_cancel₀ _ hm_pos.ne', sub_self,
      zero_mul, add_zero]

/-- The discrete Lorenz curve vanishes at `p = 0`. -/
@[simp, grind =]
theorem discreteLorenzCurve_zero {m : ℕ} (x : Fin m → ℝ) :
    discreteLorenzCurve x 0 = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact discreteLorenzCurve_zero_dim x 0
  · simpa using discreteLorenzCurve_knot x hm (Nat.zero_le m)

/-- The discrete Lorenz curve equals `1` at `p = 1` when `0 < m` and `∑ i, x i ≠ 0`. -/
theorem discreteLorenzCurve_one {m : ℕ} (x : Fin m → ℝ) (hm : 0 < m)
    (hsum : ∑ i : Fin m, x i ≠ 0) :
    discreteLorenzCurve x 1 = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (1 : ℝ) = (m : ℝ) / m := (div_self hm_ne).symm
  conv_lhs => rw [h1]
  rw [discreteLorenzCurve_knot x hm le_rfl, lorenzKnot_of_le x le_rfl hsum]

private lemma discreteLorenzCurve_continuousOn_Icc_div {m : ℕ} (x : Fin m → ℝ) (hm : 0 < m) :
    ∀ N : ℕ, N ≤ m → ContinuousOn (discreteLorenzCurve x) (Set.Icc (0 : ℝ) ((N : ℝ) / m)) := by
  intro N
  induction N with
  | zero =>
    intro _
    rw [Nat.cast_zero, zero_div, Set.Icc_self]
    exact continuousOn_singleton (discreteLorenzCurve x) (0 : ℝ)
  | succ N ih =>
    intro hNm
    have hNlt : N < m := hNm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsub : ContinuousOn (discreteLorenzCurve x)
        (Set.Icc ((N : ℝ) / m) (((N : ℝ) + 1) / m)) :=
      (by fun_prop : ContinuousOn (fun p : ℝ ↦ lorenzKnot x N +
          (p * (m : ℝ) - (N : ℝ)) * (lorenzKnot x (N + 1) - lorenzKnot x N))
          (Set.Icc ((N : ℝ) / m) (((N : ℝ) + 1) / m))).congr
        fun _ hp ↦ discreteLorenzCurve_eq_on_Icc x hNlt hp
    have hunion : Set.Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) / m) =
        Set.Icc (0 : ℝ) ((N : ℝ) / m) ∪ Set.Icc ((N : ℝ) / m) (((N : ℝ) + 1) / m) := by
      ext p
      simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
      have h0 : (0 : ℝ) ≤ (N : ℝ) / m := div_nonneg (Nat.cast_nonneg N) hm_pos.le
      have h1 : (N : ℝ) / m ≤ ((N : ℝ) + 1) / m :=
        div_le_div_of_nonneg_right (by linarith) hm_pos.le
      exact ⟨fun ⟨hp0, hp1⟩ ↦ (le_total p ((N : ℝ) / m)).imp (fun h ↦ ⟨hp0, h⟩)
        (fun h ↦ ⟨h, hp1⟩), fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.trans h1⟩)
        (fun h ↦ ⟨h0.trans h.1, h.2⟩)⟩
    rw [hunion]
    exact (ih (Nat.le_of_lt hNlt)).union_of_isClosed hsub isClosed_Icc isClosed_Icc

/-- Continuity of `discreteLorenzCurve x` on `[0, 1]`. -/
theorem continuousOn_discreteLorenzCurve {m : ℕ} (x : Fin m → ℝ) :
    ContinuousOn (discreteLorenzCurve x) (Set.Icc 0 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (continuous_const.congr fun p ↦ (discreteLorenzCurve_zero_dim x p).symm).continuousOn
  · have hm1 : (1 : ℝ) = (m : ℝ) / m := (div_self (Nat.cast_pos.mpr hm).ne').symm
    simpa [hm1] using discreteLorenzCurve_continuousOn_Icc_div x hm m le_rfl

/-- Global continuity of `discreteLorenzCurve x` on `ℝ`. -/
theorem continuous_discreteLorenzCurve {m : ℕ} (x : Fin m → ℝ) :
    Continuous (discreteLorenzCurve x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact continuous_const.congr fun p ↦ (discreteLorenzCurve_zero_dim x p).symm
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hIic : ContinuousOn (discreteLorenzCurve x) (Set.Iic 0) := by
      refine (by fun_prop : ContinuousOn (fun p : ℝ ↦ lorenzKnot x 0 +
          (p * (m : ℝ) - (0 : ℝ)) * (lorenzKnot x 1 - lorenzKnot x 0)) (Set.Iic 0)).congr
        fun p hp ↦ ?_
      have hfloor : Nat.floor (p * (m : ℝ)) = 0 :=
        Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hp hm_pos.le)
      rw [discreteLorenzCurve_def]
      simp [hm.ne', hfloor]
    have hIci : ContinuousOn (discreteLorenzCurve x) (Set.Ici 1) := by
      refine (by fun_prop : ContinuousOn (fun p : ℝ ↦ lorenzKnot x (m - 1) +
          (p * (m : ℝ) - ((m - 1 : ℕ) : ℝ)) *
            (lorenzKnot x ((m - 1) + 1) - lorenzKnot x (m - 1))) (Set.Ici 1)).congr
        fun p hp ↦ ?_
      have hm1 : m - 1 ≤ Nat.floor (p * (m : ℝ)) :=
        Nat.le_floor ((by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ m).trans
          (le_mul_of_one_le_left hm_pos.le hp))
      rw [discreteLorenzCurve_def]
      simp only [hm.ne', ↓reduceIte, min_eq_right hm1]
    have h01 : ContinuousOn (discreteLorenzCurve x) (Set.Iic 0 ∪ Set.Icc 0 1) :=
      hIic.union_of_isClosed (continuousOn_discreteLorenzCurve x) isClosed_Iic isClosed_Icc
    have hall : ContinuousOn (discreteLorenzCurve x) ((Set.Iic 0 ∪ Set.Icc 0 1) ∪ Set.Ici 1) :=
      h01.union_of_isClosed hIci (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    have huniv : (Set.Iic (0 : ℝ) ∪ Set.Icc 0 1) ∪ Set.Ici 1 = Set.univ := by
      ext p
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
      rcases le_total p 0 with h | h <;> [exact Or.inl (Or.inl h);
        rcases le_total p 1 with h1 | h1 <;> [exact Or.inl (Or.inr ⟨h, h1⟩); exact Or.inr h1]]
    rwa [huniv, continuousOn_univ] at hall

private lemma card_filter_Ico_fin {m a b : ℕ} (hb : b ≤ m) :
    #(Finset.univ.filter fun j : Fin m ↦ a ≤ j.val ∧ j.val < b) = b - a := by
  have hbij : (Finset.univ.filter fun j : Fin m ↦ a ≤ j.val ∧ j.val < b) =
      (Finset.Ico a b).attach.map
        ⟨fun i ↦ ⟨i.val, (Finset.mem_Ico.mp i.property).2.trans_le hb⟩, fun _ _ h ↦
          Subtype.ext (Fin.ext_iff.mp h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j.val, ⟨h1, h2⟩, rfl⟩,
      fun ⟨_, ⟨h1, h2⟩, hv⟩ ↦ by rw [← hv]; exact ⟨h1, h2⟩⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]

private lemma lorenzKnot_sub_eq_sum_filter {m : ℕ} (x : Fin m → ℝ) {a b : ℕ} (_hab : a ≤ b) :
    lorenzKnot x b - lorenzKnot x a =
      ∑ j : Fin m with a ≤ j.val ∧ j.val < b, (lorenzKnot x (j.val + 1) - lorenzKnot x j.val) := by
  have hknot : ∀ n : ℕ, lorenzKnot x n =
      ∑ j : Fin m with j.val < n, (lorenzKnot x (j.val + 1) - lorenzKnot x j.val) := fun n ↦ by
    rw [lorenzKnot_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ (lorenzKnot_succ_sub x j.isLt).symm
  rw [hknot b, hknot a]
  have hpart : (Finset.univ.filter fun j : Fin m ↦ j.val < b) =
      (Finset.univ.filter fun j : Fin m ↦ j.val < a) ∪
        (Finset.univ.filter fun j : Fin m ↦ a ≤ j.val ∧ j.val < b) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val < a)
      (Finset.univ.filter fun j : Fin m ↦ a ≤ j.val ∧ j.val < b) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Pointwise supremum characterization of `discreteLorenzCurve x` over its `m` affine segments
whenever `0 < m` and `0 < ∑ i, x i`. -/
theorem discreteLorenzCurve_eq_sup' {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hsum : 0 < ∑ i : Fin m, x i) (p : ℝ) :
    discreteLorenzCurve x p =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun k : Fin m ↦
        lorenzKnot x k.val + (p * (m : ℝ) - (k.val : ℝ)) *
          (lorenzKnot x (k.val + 1) - lorenzKnot x k.val)) := by
  let a : Fin m → ℝ := fun k ↦ lorenzKnot x k.val + (p * (m : ℝ) - (k.val : ℝ)) *
    (lorenzKnot x (k.val + 1) - lorenzKnot x k.val)
  let s : Fin m → ℝ := fun k ↦ lorenzKnot x (k.val + 1) - lorenzKnot x k.val
  have hs_mono : Monotone s := fun i j hij ↦ by
    dsimp only [s]
    rw [lorenzKnot_succ_sub x i.isLt, lorenzKnot_succ_sub x j.isLt]
    exact div_le_div_of_nonneg_right (TauCeti.incSort_monotone x hij) hsum.le
  let rVal : ℕ := min (Nat.floor (p * (m : ℝ))) (m - 1)
  let r : Fin m := ⟨rVal, Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm Nat.one_pos)⟩
  have hcurve_eq : discreteLorenzCurve x p = a r := by
    rw [discreteLorenzCurve_def]
    simp only [hm.ne', ↓reduceIte]
    rfl
  rw [hcurve_eq]
  refine le_antisymm (Finset.le_sup' a (Finset.mem_univ r))
    (Finset.sup'_le _ _ fun k _ ↦ ?_)
  set t := p * (m : ℝ)
  rcases lt_trichotomy k r with hkr | rfl | hrk
  · have hr_pos : 0 < rVal := lt_of_le_of_lt (Nat.zero_le k.val) hkr
    have hr_le_fl : rVal ≤ Nat.floor t := min_le_left _ _
    have hrt : (r.val : ℝ) ≤ t := by
      have : (rVal : ℝ) ≤ Nat.floor t := by exact_mod_cast hr_le_fl
      refine this.trans (Nat.floor_le ?_)
      by_contra hneg
      have h0 : Nat.floor t = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
      omega
    have hconst : ((r.val : ℝ) - (k.val : ℝ)) * s k =
        ∑ _j ∈ (Finset.univ.filter fun j : Fin m ↦ k.val ≤ j.val ∧ j.val < r.val), s k := by
      rw [Finset.sum_const, card_filter_Ico_fin r.isLt.le, nsmul_eq_mul,
        Nat.cast_sub (Fin.lt_def.mp hkr).le]
    have hdiff : lorenzKnot x r.val - lorenzKnot x k.val =
        ∑ j : Fin m with k.val ≤ j.val ∧ j.val < r.val, s j :=
      lorenzKnot_sub_eq_sum_filter x (Fin.lt_def.mp hkr).le
    have hsub : lorenzKnot x r.val - lorenzKnot x k.val - ((r.val : ℝ) - (k.val : ℝ)) * s k =
        ∑ j : Fin m with k.val ≤ j.val ∧ j.val < r.val, (s j - s k) := by
      rw [hdiff, hconst, ← Finset.sum_sub_distrib]
    have har_ak : a r - a k =
        ∑ j : Fin m with k.val ≤ j.val ∧ j.val < r.val, (s j - s k) +
          (t - (r.val : ℝ)) * (s r - s k) := by
      calc a r - a k
          = (lorenzKnot x r.val - lorenzKnot x k.val - ((r.val : ℝ) - (k.val : ℝ)) * s k) +
              (t - (r.val : ℝ)) * (s r - s k) := by dsimp only [a, s]; ring
        _ = _ := by rw [hsub]
    have hsum_nn : 0 ≤ ∑ j : Fin m with k.val ≤ j.val ∧ j.val < r.val, (s j - s k) :=
      Finset.sum_nonneg fun j hj ↦ sub_nonneg.mpr <| hs_mono <| Fin.le_def.mpr
        (Finset.mem_filter.mp hj).2.1
    linarith [mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr (hs_mono hkr.le))]
  · exact le_rfl
  · have hr_lt_m1 : rVal < m - 1 :=
      lt_of_lt_of_le (Fin.lt_def.mp hrk) (Nat.le_pred_of_lt k.isLt)
    have hfloor_eq : Nat.floor t = rVal := by
      have ht_eq : t = p * (m : ℝ) := rfl
      rw [ht_eq]
      rcases min_cases (Nat.floor (p * (m : ℝ))) (m - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have htr1 : t ≤ (r.val : ℝ) + 1 := by
      by_cases ht0 : 0 ≤ t
      · exact (Nat.lt_floor_add_one t |>.trans_eq (by rw [hfloor_eq])).le
      · linarith [show (0 : ℝ) ≤ (r.val : ℝ) + 1 by positivity]
    have hconst : ((k.val : ℝ) - (r.val : ℝ)) * s k =
        ∑ _j ∈ (Finset.univ.filter fun j : Fin m ↦ r.val ≤ j.val ∧ j.val < k.val), s k := by
      rw [Finset.sum_const, card_filter_Ico_fin k.isLt.le, nsmul_eq_mul,
        Nat.cast_sub (Fin.lt_def.mp hrk).le]
    have hdiff : lorenzKnot x k.val - lorenzKnot x r.val =
        ∑ j : Fin m with r.val ≤ j.val ∧ j.val < k.val, s j :=
      lorenzKnot_sub_eq_sum_filter x (Fin.lt_def.mp hrk).le
    have hr_mem : r ∈ Finset.univ.filter fun j : Fin m ↦ r.val ≤ j.val ∧ j.val < k.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl, Fin.lt_def.mp hrk⟩
    have hsub : ((k.val : ℝ) - (r.val : ℝ)) * s k - (lorenzKnot x k.val - lorenzKnot x r.val) =
        (s k - s r) + ∑ j ∈ (Finset.univ.filter fun j : Fin m ↦
          r.val ≤ j.val ∧ j.val < k.val).erase r, (s k - s j) := by
      rw [hdiff, hconst, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hr_mem]
    have har_ak : a r - a k = ((r.val : ℝ) + 1 - t) * (s k - s r) +
        ∑ j ∈ (Finset.univ.filter fun j : Fin m ↦
          r.val ≤ j.val ∧ j.val < k.val).erase r, (s k - s j) := by
      calc a r - a k
          = (((k.val : ℝ) - (r.val : ℝ)) * s k - (lorenzKnot x k.val - lorenzKnot x r.val)) +
              ((r.val : ℝ) + 1 - t) * (s k - s r) - (s k - s r) := by dsimp only [a, s]; ring
        _ = ((r.val : ℝ) + 1 - t) * (s k - s r) + ∑ j ∈ (Finset.univ.filter fun j : Fin m ↦
              r.val ≤ j.val ∧ j.val < k.val).erase r, (s k - s j) := by rw [hsub]; ring
    have hsum_nn : 0 ≤ ∑ j ∈ (Finset.univ.filter fun j : Fin m ↦
        r.val ≤ j.val ∧ j.val < k.val).erase r, (s k - s j) :=
      Finset.sum_nonneg fun j hj ↦ sub_nonneg.mpr <| hs_mono <| Fin.le_def.mpr
        (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2.2.le
    linarith [mul_nonneg (sub_nonneg.mpr htr1) (sub_nonneg.mpr (hs_mono hrk.le))]

/-- Convexity of `discreteLorenzCurve x` on `[0, 1]` when `0 < m` and `0 < ∑ i, x i`. -/
theorem convexOn_discreteLorenzCurve {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hsum : 0 < ∑ i : Fin m, x i) :
    ConvexOn ℝ (Set.Icc 0 1) (discreteLorenzCurve x) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let a : Fin m → ℝ → ℝ := fun k p ↦ lorenzKnot x k.val + (p * (m : ℝ) - (k.val : ℝ)) *
    (lorenzKnot x (k.val + 1) - lorenzKnot x k.val)
  have ha_conv : ∀ k : Fin m, ConvexOn ℝ (Set.Icc 0 1) (a k) := fun k ↦ by
    refine ⟨convex_Icc 0 1, fun p _ q _ u v _ _ huv ↦ ?_⟩
    simp only [smul_eq_mul, a]
    have h1 : u * (lorenzKnot x k.val + (p * (m : ℝ) - (k.val : ℝ)) *
        (lorenzKnot x (k.val + 1) - lorenzKnot x k.val)) +
        v * (lorenzKnot x k.val + (q * (m : ℝ) - (k.val : ℝ)) *
          (lorenzKnot x (k.val + 1) - lorenzKnot x k.val)) =
        (u + v) * lorenzKnot x k.val + ((u * p + v * q) * (m : ℝ) -
          (u + v) * (k.val : ℝ)) * (lorenzKnot x (k.val + 1) - lorenzKnot x k.val) := by
      ring
    rw [h1, huv, one_mul, one_mul]
  have hconv_sup : ConvexOn ℝ (Set.Icc 0 1) (fun p ↦ Finset.univ.sup' hne (fun k ↦ a k p)) := by
    refine ⟨convex_Icc 0 1, fun p hp q hq u v hu hv huv ↦ Finset.sup'_le hne _ fun k hk ↦ ?_⟩
    have hk_conv := (ha_conv k).2 hp hq hu hv huv
    simp only [smul_eq_mul] at hk_conv ⊢
    exact hk_conv.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ a j p) hk) hu)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ a j q) hk) hv))
  exact hconv_sup.congr fun p _ ↦ (discreteLorenzCurve_eq_sup' hm hsum p).symm

/-- Monotonicity of `discreteLorenzCurve x` on `[0, 1]` when `0 < m`, `∀ i, 0 ≤ x i`, and
`0 < ∑ i, x i`. -/
theorem monotoneOn_discreteLorenzCurve {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hx : ∀ i, 0 ≤ x i) (hsum : 0 < ∑ i : Fin m, x i) :
    MonotoneOn (discreteLorenzCurve x) (Set.Icc 0 1) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let a : Fin m → ℝ → ℝ := fun k p ↦ lorenzKnot x k.val + (p * (m : ℝ) - (k.val : ℝ)) *
    (lorenzKnot x (k.val + 1) - lorenzKnot x k.val)
  intro p _ q _ hpq
  rw [discreteLorenzCurve_eq_sup' hm hsum p, discreteLorenzCurve_eq_sup' hm hsum q]
  refine Finset.sup'_le hne _ fun k hk ↦ ?_
  have hslope : 0 ≤ lorenzKnot x (k.val + 1) - lorenzKnot x k.val := by
    rw [lorenzKnot_succ_sub x k.isLt]
    refine div_nonneg ?_ hsum.le
    rw [TauCeti.incSort_def]; exact hx _
  have hpm : p * (m : ℝ) ≤ q * (m : ℝ) := mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg m)
  have ha_mono : a k p ≤ a k q := by
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hpm (k.val : ℝ)) hslope]
  exact ha_mono.trans (Finset.le_sup' (fun j ↦ a j q) hk)

/-- Every discrete Lorenz curve of a nonnegative tuple with positive total sum (`0 < m`) is a
convex Lorenz curve on `[0, 1]`. -/
theorem isConvexLorenzCurve_discreteLorenzCurve {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hx : ∀ i, 0 ≤ x i) (hsum : 0 < ∑ i : Fin m, x i) :
    IsConvexLorenzCurve (discreteLorenzCurve x) := by
  have hmono := monotoneOn_discreteLorenzCurve hm hx hsum
  have hconv := convexOn_discreteLorenzCurve hm hsum
  have h0 : discreteLorenzCurve x 0 = 0 := discreteLorenzCurve_zero x
  have h1 : discreteLorenzCurve x 1 = 1 := discreteLorenzCurve_one x hm hsum.ne'
  refine ⟨⟨h0, h1, hmono, fun p hp ↦ ⟨?_, ?_⟩⟩, hconv⟩
  · simpa [h0] using hmono (Set.left_mem_Icc.mpr zero_le_one) hp hp.1
  · have hcx := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hp.2) hp.1 (by ring)
    have hp_comb : (1 - p) • (0 : ℝ) + p • (1 : ℝ) = p := by simp [smul_eq_mul]
    rw [hp_comb, h0, h1, smul_eq_mul, smul_eq_mul] at hcx
    linarith

/-- Equity-weighted order-statistic functional
`W_m(x) := (1 / m) * ∑_{j=0}^{m-1} (2m - 1 - 2j) * x_{↑, j}`. -/
noncomputable def giniEquityUtility {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * TauCeti.incSort x j

/-- Definitional unfolding lemma for `giniEquityUtility`. -/
theorem giniEquityUtility_def {m : ℕ} (x : Fin m → ℝ) :
    giniEquityUtility x =
      (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * TauCeti.incSort x j := by
  rw [giniEquityUtility]

/-- `giniEquityUtility` is invariant under coordinate permutations. -/
@[simp, grind =]
theorem giniEquityUtility_comp_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    giniEquityUtility (x ∘ σ) = giniEquityUtility x := by
  rw [giniEquityUtility_def, giniEquityUtility_def, TauCeti.incSort_comp_perm]

/-- `giniEquityUtility` is positively homogeneous of degree `1`. -/
theorem giniEquityUtility_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin m → ℝ) :
    giniEquityUtility (c • x) = c * giniEquityUtility x := by
  have hmul : TauCeti.incSort (c • x) = fun i ↦ c * TauCeti.incSort x i :=
    TauCeti.incSort_const_mul hc x
  rw [giniEquityUtility_def, giniEquityUtility_def, hmul, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Discrete Gini coefficient `G_m(x) := 1 - W_m(x) / ∑_i x_i` (with `G_m(x) = 0` when
`∑_i x_i = 0`). -/
noncomputable def discreteGini {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  if ∑ i : Fin m, x i = 0 then 0 else 1 - giniEquityUtility x / (∑ i : Fin m, x i)

/-- Definitional unfolding lemma for `discreteGini`. -/
theorem discreteGini_def {m : ℕ} (x : Fin m → ℝ) :
    discreteGini x =
      if ∑ i : Fin m, x i = 0 then 0 else 1 - giniEquityUtility x / (∑ i : Fin m, x i) := by
  rw [discreteGini]

/-- `discreteGini` is invariant under coordinate permutations. -/
@[simp, grind =]
theorem discreteGini_comp_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    discreteGini (x ∘ σ) = discreteGini x := by
  rw [discreteGini_def, discreteGini_def, giniEquityUtility_comp_perm]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ x]

/-- If the total sum of `x` vanishes, `discreteGini x = 0`. -/
theorem discreteGini_eq_zero_of_sum_eq_zero {m : ℕ} {x : Fin m → ℝ}
    (hsum : ∑ i : Fin m, x i = 0) :
    discreteGini x = 0 := by
  rw [discreteGini_def]
  simp only [hsum, ↓reduceIte]

/-- `discreteGini` is invariant under positive scalar multiplication. -/
theorem discreteGini_smul {m : ℕ} {c : ℝ} (hc : 0 < c) (x : Fin m → ℝ) :
    discreteGini (c • x) = discreteGini x := by
  have hsum_smul : ∑ i : Fin m, (c • x) i = c * ∑ i : Fin m, x i := by
    simp [smul_eq_mul, ← Finset.mul_sum]
  rw [discreteGini_def, discreteGini_def, hsum_smul]
  by_cases hsum : ∑ i : Fin m, x i = 0
  · simp [hsum]
  · have hcsum : c * ∑ i : Fin m, x i ≠ 0 := mul_ne_zero hc.ne' hsum
    simp only [hcsum, hsum, ↓reduceIte, giniEquityUtility_smul hc.le x]
    field_simp [hc.ne', hsum]

end DiscreteLorenz

/-! ### 3. Trapezoidal quadrature, integral equivalence, bounds, and concentration -/

section TrapezoidAndBounds

/-- Subinterval trapezoid integral of `discreteLorenzCurve x` over `[k / m, (k + 1) / m]`. -/
theorem integral_discreteLorenzCurve_subinterval {m : ℕ} (x : Fin m → ℝ) {k : ℕ}
    (hk : k < m) :
    ∫ p in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), discreteLorenzCurve x p =
      (lorenzKnot x k + lorenzKnot x (k + 1)) / (2 * (m : ℝ)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let a : ℝ := (k : ℝ) / m
  let b : ℝ := ((k : ℝ) + 1) / m
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hm_pos.le
  let c₁ : ℝ := (m : ℝ) * (lorenzKnot x (k + 1) - lorenzKnot x k)
  let c₀ : ℝ := lorenzKnot x k - (k : ℝ) * (lorenzKnot x (k + 1) - lorenzKnot x k)
  have hcongr : Set.EqOn (discreteLorenzCurve x) (fun p : ℝ ↦ c₁ * p + c₀) (Set.uIcc a b) := by
    intro p hp
    rw [Set.uIcc_of_le hab] at hp
    rw [discreteLorenzCurve_eq_on_Icc x hk hp]
    dsimp only [c₁, c₀]; ring
  have hadd : (∫ p in a..b, c₁ * p + c₀) = (∫ p in a..b, c₁ * p) + ∫ _p in a..b, c₀ :=
    intervalIntegral.integral_add
      ((continuous_const.mul continuous_id).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b)
  have hmul : (∫ p in a..b, c₁ * p) = c₁ * ∫ p in a..b, p :=
    intervalIntegral.integral_const_mul c₁ (fun p : ℝ ↦ p)
  rw [intervalIntegral.integral_congr hcongr, hadd, hmul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  dsimp only [a, b, c₁, c₀]
  field_simp [hm_pos.ne']
  ring

private lemma card_filter_lt_fin (m : ℕ) (i : Fin m) :
    #(Finset.univ.filter fun j : Fin m ↦ i < j) = m - 1 - i.val := by
  have hbij : (Finset.univ.filter fun j : Fin m ↦ i < j) =
      Finset.univ.filter fun j : Fin m ↦ i.val + 1 ≤ j.val ∧ j.val < m := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨fun h ↦ ⟨h, j.isLt⟩, fun h ↦ h.1⟩
  rw [hbij, card_filter_Ico_fin le_rfl, Nat.sub_add_eq, Nat.sub_right_comm]

private lemma card_filter_le_fin (m : ℕ) (i : Fin m) :
    #(Finset.univ.filter fun j : Fin m ↦ i ≤ j) = m - i.val := by
  have hbij : (Finset.univ.filter fun j : Fin m ↦ i ≤ j) =
      Finset.univ.filter fun j : Fin m ↦ i.val ≤ j.val ∧ j.val < m := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    exact ⟨fun h ↦ ⟨h, j.isLt⟩, fun h ↦ h.1⟩
  rw [hbij, card_filter_Ico_fin le_rfl]

private lemma card_filter_gt_fin (m : ℕ) (j : Fin m) :
    #(Finset.univ.filter fun i : Fin m ↦ i < j) = j.val := by
  have hbij : (Finset.univ.filter fun i : Fin m ↦ i < j) =
      Finset.univ.filter fun i : Fin m ↦ 0 ≤ i.val ∧ i.val < j.val := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Nat.zero_le]
  rw [hbij, card_filter_Ico_fin j.isLt.le, Nat.sub_zero]

private lemma sum_univ_eq_zero_add_filter_pos {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) :
    ∑ j : Fin m, g j =
      g ⟨0, hm⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < j.val), g j := by
  have hpart : (Finset.univ : Finset (Fin m)) =
      insert ⟨0, hm⟩ (Finset.univ.filter fun j : Fin m ↦ 0 < j.val) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]
    simp [Nat.eq_zero_or_pos]
  have hnot : (⟨0, hm⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ 0 < j.val) := by simp
  conv_lhs => rw [hpart, Finset.sum_insert hnot]

private lemma sum_prefixSum_add_prefixSum_succ {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    ∑ k : Fin m, (TauCeti.prefixSum k.val z + TauCeti.prefixSum (k.val + 1) z) =
      ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * z j := by
  have hlt_eq : ∀ k : Fin m, TauCeti.prefixSum k.val z = ∑ i : Fin m with i < k, z i := fun k ↦ by
    rw [TauCeti.prefixSum_def]; rfl
  have hle_eq : ∀ k : Fin m,
      TauCeti.prefixSum (k.val + 1) z = ∑ i : Fin m with i ≤ k, z i := fun k ↦ by
    rw [TauCeti.prefixSum_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [Finset.sum_add_distrib]
  have h1 : ∑ k : Fin m, TauCeti.prefixSum k.val z =
      ∑ i : Fin m, ((m - 1 - i.val : ℕ) : ℝ) * z i := by
    simp_rw [hlt_eq, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_lt_fin m i, nsmul_eq_mul]
  have h2 : ∑ k : Fin m, TauCeti.prefixSum (k.val + 1) z =
      ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) * z i := by
    simp_rw [hle_eq, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_le_fin m i, nsmul_eq_mul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_lt : i.val < m := i.isLt
  have hi1 : i.val ≤ m - 1 := by omega
  have hm1 : 1 ≤ m := hm
  rw [Nat.cast_sub hi1, Nat.cast_sub hm1, Nat.cast_sub hi_lt.le, Nat.cast_one]
  ring

private lemma sum_prefixSum_split_eq {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    z ⟨0, hm⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < j.val),
        ((∑ i : Fin m with i.val < j.val, z i) + (∑ i : Fin m with i.val ≤ j.val, z i)) =
      ∑ k : Fin m, (TauCeti.prefixSum k.val z + TauCeti.prefixSum (k.val + 1) z) := by
  let g : Fin m → ℝ := fun k ↦ TauCeti.prefixSum k.val z + TauCeti.prefixSum (k.val + 1) z
  have hg0 : g ⟨0, hm⟩ = z ⟨0, hm⟩ := by
    simp only [g, TauCeti.prefixSum_zero, zero_add]
    simpa using TauCeti.prefixSum_succ hm z
  rw [sum_univ_eq_zero_add_filter_pos hm g, hg0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [g]
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  congr 1

/-- Trapezoid numerator identity equating the cumulative-sum trapezoid sum to the equity-weighted
sum `∑ j, (2 * m - 1 - 2 * j) * z j`. -/
theorem trapezoid_weighted_orderStat_sum {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    z ⟨0, hm⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < j.val),
        ((∑ i : Fin m with i.val < j.val, z i) + (∑ i : Fin m with i.val ≤ j.val, z i)) =
      ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * z j :=
  (sum_prefixSum_split_eq hm z).trans (sum_prefixSum_add_prefixSum_succ hm z)

/-- Exact equivalence between the continuous Gini integral of `discreteLorenzCurve x` and the
discrete Gini coefficient `discreteGini x` whenever `0 < m` and `∑ i, x i ≠ 0`. -/
theorem lorenzGini_discreteLorenzCurve_eq_discreteGini {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hsum : ∑ i : Fin m, x i ≠ 0) :
    lorenzGini (discreteLorenzCurve x) = discreteGini x := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint : IntervalIntegrable (discreteLorenzCurve x) volume 0 1 :=
    (continuous_discreteLorenzCurve x).intervalIntegrable 0 1
  rw [lorenzGini_eq_one_sub_two_integral hint, discreteGini_def]
  simp only [hsum, ↓reduceIte]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) / m) (f := discreteLorenzCurve x) (n := m)
    fun k _ ↦ (continuous_discreteLorenzCurve x).intervalIntegrable _ _
  rw [show ((0 : ℕ) : ℝ) / m = 0 by simp, show ((m : ℕ) : ℝ) / m = 1 from div_self hm_pos.ne']
    at hadj
  have hsum_int :
      ∑ k ∈ Finset.range m, ∫ p in ((k : ℝ) / m)..(((k + 1 : ℕ) : ℝ) / m),
        discreteLorenzCurve x p =
      ∑ k ∈ Finset.range m, (lorenzKnot x k + lorenzKnot x (k + 1)) / (2 * (m : ℝ)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Nat.cast_add, Nat.cast_one]
      exact integral_discreteLorenzCurve_subinterval x (Finset.mem_range.mp hk)
  rw [← hadj, hsum_int, ← Fin.sum_univ_eq_sum_range]
  let z := TauCeti.incSort x
  have hknot_sum :
      ∑ k : Fin m, (lorenzKnot x k.val + lorenzKnot x (k.val + 1)) / (2 * (m : ℝ)) =
      (∑ k : Fin m, (TauCeti.prefixSum k.val z + TauCeti.prefixSum (k.val + 1) z)) /
        (2 * (m : ℝ) * ∑ i : Fin m, x i) := by
    calc ∑ k : Fin m, (lorenzKnot x k.val + lorenzKnot x (k.val + 1)) / (2 * (m : ℝ))
        = (∑ k : Fin m, (lorenzKnot x k.val + lorenzKnot x (k.val + 1))) / (2 * (m : ℝ)) := by
            rw [← Finset.sum_div]
      _ = ((∑ k : Fin m, (TauCeti.prefixSum k.val z + TauCeti.prefixSum (k.val + 1) z)) /
            ∑ i : Fin m, x i) / (2 * (m : ℝ)) := by
            congr 1
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [lorenzKnot_eq_prefixSum_div, lorenzKnot_eq_prefixSum_div, add_div]
      _ = (∑ k : Fin m, (TauCeti.prefixSum k.val z + TauCeti.prefixSum (k.val + 1) z)) /
            (2 * (m : ℝ) * ∑ i : Fin m, x i) := by
            rw [div_div, mul_comm (∑ i : Fin m, x i)]
  rw [hknot_sum, sum_prefixSum_add_prefixSum_succ hm z, giniEquityUtility_def]
  field_simp [hm_pos.ne', hsum]
  dsimp only [z]

/-- Product identity `(∑_i x_i) * (1 - G_m(x)) = W_m(x)` whenever `∑_i x_i ≠ 0`. -/
theorem mul_one_sub_discreteGini_eq_giniEquityUtility {m : ℕ} {x : Fin m → ℝ}
    (hsum : ∑ i : Fin m, x i ≠ 0) :
    (∑ i : Fin m, x i) * (1 - discreteGini x) = giniEquityUtility x := by
  rw [discreteGini_def]
  simp only [hsum, ↓reduceIte]
  field_simp [hsum]
  ring

/-- The equity-weighted order-statistic functional never exceeds the total sum:
`W_m(x) ≤ ∑_i x_i`. -/
theorem giniEquityUtility_le_sum {m : ℕ} (x : Fin m → ℝ) :
    giniEquityUtility x ≤ ∑ i : Fin m, x i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [giniEquityUtility_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let z := TauCeti.incSort x
  have hpair : 2 * ((m : ℝ) * ∑ j : Fin m, z j -
      ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * z j) =
      ∑ j : Fin m, (2 * (j.val : ℝ) + 1 - (m : ℝ)) * (z j - z j.rev) := by
    have hsub : (m : ℝ) * ∑ j : Fin m, z j -
        ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * z j =
        ∑ j : Fin m, (2 * (j.val : ℝ) + 1 - (m : ℝ)) * z j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrev_sum : ∑ j : Fin m, (2 * (j.val : ℝ) + 1 - (m : ℝ)) * z j.rev =
        - ∑ j : Fin m, (2 * (j.val : ℝ) + 1 - (m : ℝ)) * z j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩) (fun j _ ↦ ?_)
      have hj1 : j.val + 1 ≤ m := j.isLt
      rw [Fin.val_rev, Nat.cast_sub hj1, Nat.cast_add, Nat.cast_one]; ring
    rw [hsub, two_mul]
    conv_lhs =>
      rhs; rw [← neg_neg (∑ j : Fin m, (2 * (j.val : ℝ) + 1 - (m : ℝ)) * z j), ← hrev_sum]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpair_nn : 0 ≤ ∑ j : Fin m, (2 * (j.val : ℝ) + 1 - (m : ℝ)) * (z j - z j.rev) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rcases le_total j j.rev with hj | hj
    · have hval : 2 * j.val + 1 ≤ m := by
        have := Fin.le_def.mp hj; rw [Fin.val_rev] at this; omega
      have hfac1 : 2 * (j.val : ℝ) + 1 - (m : ℝ) ≤ 0 := by
        have : (2 * (j.val : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hval
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos hfac1 (sub_nonpos.mpr (TauCeti.incSort_monotone x hj))
    · have hval : m ≤ 2 * j.val + 1 := by
        have := Fin.le_def.mp hj; rw [Fin.val_rev] at this; omega
      have hfac1 : 0 ≤ 2 * (j.val : ℝ) + 1 - (m : ℝ) := by
        have : (m : ℝ) ≤ 2 * (j.val : ℝ) + 1 := by exact_mod_cast hval
        linarith
      exact mul_nonneg hfac1 (sub_nonneg.mpr (TauCeti.incSort_monotone x hj))
  rw [giniEquityUtility_def]
  have hle : ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * z j ≤
      (m : ℝ) * ∑ i : Fin m, x i := by
    rw [← TauCeti.sum_incSort x]; linarith
  have hdiv := div_le_div_of_nonneg_right hle hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  rwa [one_div, inv_mul_eq_div]

/-- Nonnegativity of `discreteGini` for nonnegative tuples. -/
theorem discreteGini_nonneg {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ discreteGini x := by
  rw [discreteGini_def]
  by_cases hsum : ∑ i : Fin m, x i = 0
  · simp [hsum]
  · simp only [hsum, ↓reduceIte, sub_nonneg]
    have hpos : 0 < ∑ i : Fin m, x i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hx i) (Ne.symm hsum)
    exact (div_le_one hpos).mpr (giniEquityUtility_le_sum x)

/-- Tight finite-population upper bound `discreteGini x ≤ 1 - 1 / m` for `0 < m` and
nonnegative tuples. -/
theorem discreteGini_le_one_sub_inv {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hx : ∀ i, 0 ≤ x i) :
    discreteGini x ≤ 1 - 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [discreteGini_def]
  by_cases hsum : ∑ i : Fin m, x i = 0
  · simp only [hsum, ↓reduceIte, sub_nonneg]
    exact div_le_one_of_le₀ hm_ge1 hm_pos.le
  · simp only [hsum, ↓reduceIte]
    have hpos : 0 < ∑ i : Fin m, x i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hx i) (Ne.symm hsum)
    have hlow : ∑ i : Fin m, x i ≤ giniEquityUtility x * (m : ℝ) := by
      rw [giniEquityUtility_def, mul_comm, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul,
        ← TauCeti.sum_incSort x]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj_nn : 0 ≤ TauCeti.incSort x j := by rw [TauCeti.incSort_def]; exact hx _
      have hj_le : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
      exact le_mul_of_one_le_left hj_nn (by linarith)
    have hdiv : 1 / (m : ℝ) ≤ giniEquityUtility x / ∑ i : Fin m, x i := by
      rw [div_le_div_iff₀ hm_pos hpos, one_mul]; exact hlow
    linarith

/-- Global upper bound `discreteGini x ≤ 1` for nonnegative tuples. -/
theorem discreteGini_le_one {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    discreteGini x ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [discreteGini_def]
  · have h1 := discreteGini_le_one_sub_inv hm hx
    have hm_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith

/-- Single-coordinate concentration: `discreteGini (Pi.single i₀ c) = 1 - 1 / m` for `0 < c`. -/
theorem discreteGini_single {m : ℕ} (i₀ : Fin m) {c : ℝ} (hc : 0 < c) :
    discreteGini (Pi.single i₀ c) = 1 - 1 / (m : ℝ) := by
  have hm : 0 < m := Fin.pos i₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let y : Fin m → ℝ := fun j ↦ if j = last then c else 0
  have hy_mono : Monotone y := fun a b hab ↦ by
    dsimp only [y]
    split_ifs with ha hb hb
    · exact le_rfl
    · subst ha
      have hb1 : b.val ≤ m - 1 := Nat.le_pred_of_lt b.isLt
      have hb2 : (last : Fin m).val ≤ b.val := Fin.le_def.mp hab
      exact absurd (Fin.ext (by simp only [last] at hb2 ⊢; omega)) hb
    · exact hc.le
    · exact le_rfl
  have hy_perm : Pi.single (M := fun _ ↦ ℝ) i₀ c = y ∘ Equiv.swap i₀ last := by
    ext j; simp only [Function.comp_apply, y]
    by_cases h1 : j = i₀
    · subst h1; simp
    · by_cases h2 : j = last
      · subst h2; simp [Equiv.swap_apply_right, Ne.symm h1]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hinc : TauCeti.incSort (Pi.single (M := fun _ ↦ ℝ) i₀ c) = y := by
    rw [hy_perm, TauCeti.incSort_comp_perm, TauCeti.incSort_eq_self_of_monotone hy_mono]
  have hw : giniEquityUtility (Pi.single (M := fun _ ↦ ℝ) i₀ c) = c / (m : ℝ) := by
    rw [giniEquityUtility_def, hinc]
    have hsum_y : ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * y j = c := by
      rw [Finset.sum_eq_single last (fun j _ hj ↦ by simp [y, hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [y, ↓reduceIte, last, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
      ring
    rw [hsum_y, one_div, inv_mul_eq_div]
  have hsum_s : ∑ i : Fin m, Pi.single (M := fun _ ↦ ℝ) i₀ c i = c := by simp
  rw [discreteGini_def, hsum_s]
  simp only [hc.ne', ↓reduceIte, hw]
  field_simp [hc.ne', hm_pos.ne']

/-- Asymptotic convergence of the finite-population Gini upper bound:
`1 - 1 / m → 1` as `m → ∞`. -/
theorem tendsto_discreteGini_upperBound :
    Filter.Tendsto (fun m : ℕ ↦ 1 - 1 / (m : ℝ)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub h0

end TrapezoidAndBounds

/-! ### 4. Gini mean difference, equality, majorization, and Pigou--Dalton transfers -/

section MeanDiffAndPigouDalton

/-- Exact identity relating the pairwise unweighted absolute mean difference to `giniEquityUtility`:
`∑ i, ∑ j, |x i - x j| = 2 * m * (∑ i, x i - giniEquityUtility x)`. -/
theorem sum_abs_sub_eq_two_mul_sum_sub_giniEquityUtility {m : ℕ} (x : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, |x i - x j| =
      2 * (m : ℝ) * (∑ i : Fin m, x i - giniEquityUtility x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [giniEquityUtility_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let z := TauCeti.incSort x
  let σ := Tuple.sort x
  have hz_perm : ∑ i : Fin m, ∑ j : Fin m, |x i - x j| =
      ∑ i : Fin m, ∑ j : Fin m, |z i - z j| := by
    rw [← Equiv.sum_comp σ (fun i ↦ ∑ j : Fin m, |x i - x j|)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp σ (fun j ↦ |x (σ i) - x j|)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [z, σ]; rw [TauCeti.incSort_def]; rfl
  have hsplit : ∀ i j : Fin m,
      |z i - z j| = (if i < j then z j - z i else 0) + (if j < i then z i - z j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, not_lt_of_gt hij, ↓reduceIte, add_zero]
      rw [abs_of_nonpos (sub_nonpos.mpr (TauCeti.incSort_monotone x hij.le)), neg_sub]
    · simp
    · simp only [not_lt_of_gt hji, hji, ↓reduceIte, zero_add]
      rw [abs_of_nonneg (sub_nonneg.mpr (TauCeti.incSort_monotone x hji.le))]
  have hdouble : ∑ i : Fin m, ∑ j : Fin m, |z i - z j| =
      2 * ∑ i : Fin m, ∑ j : Fin m, (if i < j then z j - z i else 0) := by
    simp only [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin m, ∑ j : Fin m, if j < i then z i - z j else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then z j - z i else 0 := Finset.sum_comm
    rw [hswap, two_mul]
  have hsum_tri : ∑ i : Fin m, ∑ j : Fin m, (if i < j then z j - z i else 0) =
      ∑ k : Fin m, (2 * (k.val : ℝ) + 1 - (m : ℝ)) * z k := by
    have hsub_tri :
        (∑ i : Fin m, ∑ j : Fin m, (if i < j then z j - z i else 0)) =
        (∑ i : Fin m, ∑ j : Fin m, (if i < j then z j else 0)) -
          (∑ i : Fin m, ∑ j : Fin m, (if i < j then z i else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hpos_part : (∑ i : Fin m, ∑ j : Fin m, (if i < j then z j else 0)) =
        ∑ j : Fin m, (j.val : ℝ) * z j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_gt_fin m j, nsmul_eq_mul]
    have hneg_part : (∑ i : Fin m, ∑ j : Fin m, (if i < j then z i else 0)) =
        ∑ i : Fin m, ((m - 1 - i.val : ℕ) : ℝ) * z i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_lt_fin m i, nsmul_eq_mul]
    rw [hsub_tri, hpos_part, hneg_part, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : k.val ≤ m - 1 := by omega
    have hm1 : 1 ≤ m := hm
    rw [Nat.cast_sub hk1, Nat.cast_sub hm1, Nat.cast_one]
    ring
  rw [hz_perm, hdouble, hsum_tri, giniEquityUtility_def, ← TauCeti.sum_incSort x]
  have hrhs : (m : ℝ) * (∑ i : Fin m, z i - (1 / (m : ℝ)) *
      ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * z j) =
      ∑ k : Fin m, (2 * (k.val : ℝ) + 1 - (m : ℝ)) * z k := by
    rw [mul_sub, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hrhs]
  ring

/-- Unweighted Gini mean difference identity: for `0 < m` and `∑ i, x i ≠ 0`,
`discreteGini x = (∑ i, ∑ j, |x i - x j|) / (2 * m * ∑ i, x i)`. -/
theorem discreteGini_eq_mean_diff {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hsum : ∑ i : Fin m, x i ≠ 0) :
    discreteGini x =
      (∑ i : Fin m, ∑ j : Fin m, |x i - x j|) / (2 * (m : ℝ) * ∑ i : Fin m, x i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [sum_abs_sub_eq_two_mul_sum_sub_giniEquityUtility x, discreteGini_def]
  simp only [hsum, ↓reduceIte]
  field_simp [hm_pos.ne', hsum]

/-- Characterization of perfect equality: when `0 < m` and `∑ i, x i ≠ 0`,
`discreteGini x = 0 ↔ ∀ i j, x i = x j`. -/
theorem discreteGini_eq_zero_iff {m : ℕ} {x : Fin m → ℝ} (hm : 0 < m)
    (hsum : ∑ i : Fin m, x i ≠ 0) :
    discreteGini x = 0 ↔ ∀ i j : Fin m, x i = x j := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [discreteGini_eq_mean_diff hm hsum, div_eq_zero_iff]
  have hden : 2 * (m : ℝ) * ∑ i : Fin m, x i ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hm_pos.ne') hsum
  simp only [hden, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _]
  refine ⟨fun h i j ↦ sub_eq_zero.mp (abs_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (x i - x k)).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)),
    fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ abs_eq_zero.mpr (sub_eq_zero.mpr (h i j))⟩

/-- Schur-concavity of `giniEquityUtility`: if `x ≺ y`, then
`giniEquityUtility y ≤ giniEquityUtility x`. -/
theorem giniEquityUtility_antitone_majorizedBy {m : ℕ} {x y : Fin m → ℝ}
    (h : TauCeti.MajorizedBy x y) :
    giniEquityUtility y ≤ giniEquityUtility x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [giniEquityUtility_def]
  rw [giniEquityUtility_def, giniEquityUtility_def,
    ← sum_prefixSum_add_prefixSum_succ hm (TauCeti.incSort x),
    ← sum_prefixSum_add_prefixSum_succ hm (TauCeti.incSort y)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hsup := (TauCeti.majorizedBy_iff.mp h).1
  exact add_le_add (hsup k.val) (hsup (k.val + 1))

/-- Schur-convexity of `discreteGini`: if `x ≺ y` and `0 < ∑ i, y i`, then
`discreteGini x ≤ discreteGini y`. -/
theorem discreteGini_mono_majorizedBy {m : ℕ} {x y : Fin m → ℝ}
    (h : TauCeti.MajorizedBy x y) (hsum : 0 < ∑ i : Fin m, y i) :
    discreteGini x ≤ discreteGini y := by
  have hsum_eq : ∑ i : Fin m, x i = ∑ i : Fin m, y i := (TauCeti.majorizedBy_iff.mp h).2
  rw [discreteGini_def, discreteGini_def, hsum_eq]
  simp only [hsum.ne', ↓reduceIte]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (giniEquityUtility_antitone_majorizedBy h)
    hsum.le) 1

private lemma sum_finset_split_two {α : Type*} [DecidableEq α] {s : Finset α} {p q : α}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) (g : α → ℝ) :
    ∑ i ∈ s, g i = g p + g q + ∑ i ∈ (s.erase q).erase p, g i := by
  have hp' : p ∈ s.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  rw [← Finset.add_sum_erase s g hq, ← Finset.add_sum_erase (s.erase q) g hp']
  ring

private lemma sum_robinHood_update {m : ℕ} (x : Fin m → ℝ) {p q : Fin m} (hpq : p ≠ q) (δ : ℝ) :
    ∑ i : Fin m, Function.update (Function.update x p (x p + δ)) q (x q - δ) i =
      ∑ i : Fin m, x i := by
  let x' : Fin m → ℝ := Function.update (Function.update x p (x p + δ)) q (x q - δ)
  rw [sum_finset_split_two (Finset.mem_univ p) (Finset.mem_univ q) hpq x',
    sum_finset_split_two (Finset.mem_univ p) (Finset.mem_univ q) hpq x]
  have hx'p : x' p = x p + δ := by simp [x', hpq]
  have hx'q : x' q = x q - δ := by simp [x']
  have hrest : ∑ i ∈ (Finset.univ.erase q).erase p, x' i =
      ∑ i ∈ (Finset.univ.erase q).erase p, x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 := Finset.mem_erase.mp hi
    have hi2 := Finset.mem_erase.mp hi1.2
    simp [x', hi1.1, hi2.1]
  rw [hx'p, hx'q, hrest]
  ring

/-- Strict Pigou--Dalton transfer improvement on `giniEquityUtility`: transferring mass
`0 < δ < x q - x p` from `q` to `p` (`x p < x q`) strictly increases `giniEquityUtility`. -/
theorem giniEquityUtility_pigouDalton_lt {m : ℕ} {x : Fin m → ℝ} {p q : Fin m}
    (hxpq : x p < x q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < x q - x p) :
    giniEquityUtility x <
      giniEquityUtility (Function.update (Function.update x p (x p + δ)) q (x q - δ)) := by
  have hm : 0 < m := Fin.pos p
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpq : p ≠ q := fun h ↦ by subst h; exact lt_irrefl _ hxpq
  let x' : Fin m → ℝ := Function.update (Function.update x p (x p + δ)) q (x q - δ)
  have hx'p : x' p = x p + δ := by simp [x', hpq]
  have hx'q : x' q = x q - δ := by simp [x']
  have hx'_ne : ∀ i : Fin m, i ≠ p → i ≠ q → x' i = x i := fun i hip hiq ↦ by
    simp [x', hip, hiq]
  have hsum_eq : ∑ i : Fin m, x' i = ∑ i : Fin m, x i := sum_robinHood_update x hpq δ
  have hdiff_third : ∀ c : ℝ, |x' p - c| + |x' q - c| ≤ |x p - c| + |x q - c| := by
    intro c
    have hgap : 0 < x q - x p := sub_pos.mpr hxpq
    let lam : ℝ := δ / (x q - x p)
    have hlam_nn : 0 ≤ lam := div_nonneg hδ_pos.le hgap.le
    have h1lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr (div_le_one_of_le₀ hδ_lt.le hgap.le)
    have hxp_comb : x' p - c = (1 - lam) * (x p - c) + lam * (x q - c) := by
      rw [hx'p]; dsimp only [lam]; field_simp [hgap.ne']; ring
    have hxq_comb : x' q - c = lam * (x p - c) + (1 - lam) * (x q - c) := by
      rw [hx'q]; dsimp only [lam]; field_simp [hgap.ne']; ring
    have hp_le : |x' p - c| ≤ (1 - lam) * |x p - c| + lam * |x q - c| := by
      rw [hxp_comb]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h1lam_nn, abs_of_nonneg hlam_nn]
    have hq_le : |x' q - c| ≤ lam * |x p - c| + (1 - lam) * |x q - c| := by
      rw [hxq_comb]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hlam_nn, abs_of_nonneg h1lam_nn]
    linarith
  have hdiff_pq : |x' p - x' q| < |x p - x q| := by
    rw [hx'p, hx'q, abs_sub_comm (x p) (x q), abs_of_pos (sub_pos.mpr hxpq), abs_lt]
    constructor <;> linarith
  let S : Finset (Fin m) := (Finset.univ.erase q).erase p
  let f : Fin m → Fin m → ℝ := fun i j ↦ |x i - x j| - |x' i - x' j|
  have hf_symm : ∀ i j, f i j = f j i := fun i j ↦ by simp only [f, abs_sub_comm]
  have hf_SS : ∀ i ∈ S, ∀ j ∈ S, f i j = 0 := fun i hi j hj ↦ by
    have hi1 := Finset.mem_erase.mp hi; have hi2 := Finset.mem_erase.mp hi1.2
    have hj1 := Finset.mem_erase.mp hj; have hj2 := Finset.mem_erase.mp hj1.2
    simp only [f, hx'_ne i hi1.1 hi2.1, hx'_ne j hj1.1 hj2.1, sub_self]
  have hf_row : ∀ j ∈ S, 0 ≤ f p j + f q j := fun j hj ↦ by
    have hj1 := Finset.mem_erase.mp hj; have hj2 := Finset.mem_erase.mp hj1.2
    simp only [f, hx'_ne j hj1.1 hj2.1]; linarith [hdiff_third (x j)]
  have htotal : 0 < ∑ i : Fin m, ∑ j : Fin m, f i j := by
    rw [sum_finset_split_two (Finset.mem_univ p) (Finset.mem_univ q) hpq]
    have hrow_split : (∑ j : Fin m, f p j) + (∑ j : Fin m, f q j) =
        (f p q + f q p) + ∑ j ∈ S, (f p j + f q j) := by
      rw [sum_finset_split_two (Finset.mem_univ p) (Finset.mem_univ q) hpq (f p),
        sum_finset_split_two (Finset.mem_univ p) (Finset.mem_univ q) hpq (f q),
        show f p p = 0 by simp [f], show f q q = 0 by simp [f], Finset.sum_add_distrib]
      ring
    have hS_split : ∑ i ∈ S, ∑ j : Fin m, f i j = ∑ i ∈ S, (f i p + f i q) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [sum_finset_split_two (Finset.mem_univ p) (Finset.mem_univ q) hpq (f i),
          Finset.sum_eq_zero (hf_SS i hi), add_zero]
    rw [hrow_split, hS_split]
    have hpq_pos : 0 < f p q + f q p := by rw [hf_symm q p]; dsimp only [f]; linarith
    have hcol_nn : 0 ≤ ∑ i ∈ S, (f i p + f i q) :=
      Finset.sum_nonneg fun i hi ↦ by rw [hf_symm i p, hf_symm i q]; exact hf_row i hi
    linarith [Finset.sum_nonneg hf_row]
  have hsub_abs : ∑ i : Fin m, ∑ j : Fin m, f i j =
      (∑ i : Fin m, ∑ j : Fin m, |x i - x j|) - ∑ i : Fin m, ∑ j : Fin m, |x' i - x' j| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    exact Finset.sum_sub_distrib (f := fun j ↦ |x i - x j|) (g := fun j ↦ |x' i - x' j|)
  rw [hsub_abs, sum_abs_sub_eq_two_mul_sum_sub_giniEquityUtility x,
    sum_abs_sub_eq_two_mul_sum_sub_giniEquityUtility x', hsum_eq] at htotal
  change giniEquityUtility x < giniEquityUtility x'
  nlinarith

/-- Strict Pigou--Dalton decrease on `discreteGini`: transferring mass `0 < δ < x q - x p`
from `q` to `p` (`x p < x q`) strictly decreases `discreteGini` whenever `0 < ∑ i, x i`. -/
theorem discreteGini_pigouDalton_lt {m : ℕ} {x : Fin m → ℝ} (hsum : 0 < ∑ i : Fin m, x i)
    {p q : Fin m} (hxpq : x p < x q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < x q - x p) :
    discreteGini (Function.update (Function.update x p (x p + δ)) q (x q - δ)) <
      discreteGini x := by
  have hpq : p ≠ q := fun h ↦ by subst h; exact lt_irrefl _ hxpq
  have hsum_eq := sum_robinHood_update x hpq δ
  rw [discreteGini_def, discreteGini_def, hsum_eq]
  simp only [hsum.ne', ↓reduceIte]
  exact sub_lt_sub_left
    (div_lt_div_of_pos_right (giniEquityUtility_pigouDalton_lt hxpq hδ_pos hδ_lt) hsum) 1

end MeanDiffAndPigouDalton

/-! ### 5. Non-vacuity and separation witness -/

section Witness

/-- Non-degenerate `Fin 3` witness verifying convex Lorenz regularity, exact integral
equivalence `lorenzGini (discreteLorenzCurve x) = discreteGini x`, strict finite-population
bounds `0 < discreteGini x < 1 - 1 / 3`, and strict majorization monotonicity on
`![1, 2, 6] ≺ ![0, 3, 6]`. -/
private theorem discreteGini_fin3_witness :
    let x : Fin 3 → ℝ := ![1, 2, 6]
    let y : Fin 3 → ℝ := ![0, 3, 6]
    IsConvexLorenzCurve (discreteLorenzCurve x) ∧
      lorenzGini (discreteLorenzCurve x) = discreteGini x ∧
      0 < discreteGini x ∧ discreteGini x < 1 - 1 / (3 : ℝ) ∧
      discreteGini x < discreteGini y := by
  intro x y
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_sum : 0 < ∑ i : Fin 3, x i := by simp [x, Fin.sum_univ_three]; norm_num
  have hy_sum : 0 < ∑ i : Fin 3, y i := by simp [y, Fin.sum_univ_three]; norm_num
  have hconv : IsConvexLorenzCurve (discreteLorenzCurve x) :=
    isConvexLorenzCurve_discreteLorenzCurve (by decide) hx_nn hx_sum
  have heq : lorenzGini (discreteLorenzCurve x) = discreteGini x :=
    lorenzGini_discreteLorenzCurve_eq_discreteGini (by decide) hx_sum.ne'
  have hx_gini : discreteGini x = 10 / 27 := by
    rw [discreteGini_eq_mean_diff (by decide) hx_sum.ne']
    simp only [x, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hy_gini : discreteGini y = 4 / 9 := by
    rw [discreteGini_eq_mean_diff (by decide) hy_sum.ne']
    simp only [y, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  refine ⟨hconv, heq, ?_, ?_, ?_⟩ <;> linarith

end Witness

end PaperLib.Optimization
