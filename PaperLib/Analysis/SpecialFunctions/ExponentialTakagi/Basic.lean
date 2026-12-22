/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.TakagiFunction

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exponential Takagi Functions and Nearest-Natural Distance

This module develops the nearest-natural-number distance `Real.distToNat`, the partial sums
`Real.expTakagiPartial`, the exponential Takagi function family
$$\Psi_r(x) = \sum_{n=0}^{\infty} r^n \, d_{\mathbb{Z}}(2^n x),$$
and its unit-interval graph `Real.expTakagiGraph`.

## Main declarations

- `Real.distToNat`, `Real.distToNat_def`, `Real.distToNat_eq_infDist`,
  `Real.distToNat_eq_distToInt_of_nonneg`, `Real.distToNat_eq_neg_of_nonpos`,
  `Real.distToNat_eq_max`, `Real.lipschitzWith_distToNat`, `Real.continuous_distToNat`,
  `Real.measurable_distToNat`, `Real.distToNat_eq_zero_iff`: nearest-natural-number distance and
  its metric, regularity, and zero-locus properties.
- `Real.expTakagiPartial`, `Real.expTakagi`, `Real.expTakagiPartial_def`, `Real.expTakagi_def`,
  `Real.summable_expTakagi_term`, `Real.tendsto_expTakagiPartial_uniformly`,
  `Real.continuous_expTakagi`, `Real.expTakagi_periodic`, `Real.expTakagi_neg`,
  `Real.expTakagi_one_sub`: definition, uniform Weierstrass convergence for $|r| < 1$,
  continuity, $1$-periodicity, and reflection symmetries.
- `Real.expTakagi_eq_add_mul`, `Real.expTakagi_sub_expTakagiPartial`,
  `Real.abs_expTakagi_sub_expTakagiPartial_le`, `Real.eq_expTakagi_of_bounded_functional_eq`:
  self-similar functional equation $\Psi_r(x) = d_{\mathbb{Z}}(x) + r \Psi_r(2x)$, geometric tail
  bound, and bounded uniqueness.
- `Real.takagiS_eq_two_mul_expTakagi`, `Real.expTakagi_eq_half_takagiS`,
  `Real.expTakagi_half_param_eq_half_takagiT_one`, `Real.expTakagi_quarter_eq_on_Icc`,
  `Real.integral_Icc_expTakagi`: exact bridge to `Real.takagiS` and `Real.takagiT`, parabolic
  identity at $r = 1/4$, and exact unit-interval integral $(4(1 - r))^{-1}$.
- `Real.expTakagi_dyadic_eq_expTakagiPartial`, `Real.expTakagiPartial_affine_on_dyadic`,
  `Real.expTakagi_dyadic_midpoint_excess`: dyadic rational evaluation, piecewise affinity of
  partial sums on dyadic cells, and the exact midpoint second-difference identity.
- `Real.expTakagiGraph`, `Real.expTakagiGraph_def`, `Real.mem_expTakagiGraph`,
  `Real.isCompact_expTakagiGraph`, `Real.isBounded_expTakagiGraph`: graph over $[0, 1]$ and
  compactness/boundedness for $|r| < 1$.

## References

* Javier Rodríguez-Cuadrado, Jesús San Martín, *The Takagi Curve and the $\beta$-Cantor Function
  from Mechanical Laws*, arXiv:2012.01005 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Nearest-Natural-Number Distance `Real.distToNat` -/

section DistToNat

/-- Distance from a real number `x` to the nearest natural number, defined via
`(round x).toNat`. -/
noncomputable def distToNat (x : ℝ) : ℝ := |x - ((round x).toNat : ℝ)|

/-- Definitional unfolding lemma for `Real.distToNat`. -/
theorem distToNat_def (x : ℝ) : distToNat x = |x - ((round x).toNat : ℝ)| := rfl

/-- The nearest-natural-number distance is nonnegative. -/
theorem distToNat_nonneg (x : ℝ) : 0 ≤ distToNat x := abs_nonneg _

/-- For `x ≥ 0`, `Real.distToNat x` coincides with `Real.distToInt x`. -/
theorem distToNat_eq_distToInt_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    distToNat x = distToInt x := by
  have hround : 0 ≤ round x := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith)
  have hcoe : ((round x).toNat : ℝ) = (round x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hround
  rw [distToNat_def, hcoe, distToInt_def]

/-- For `x ≤ 0`, `Real.distToNat x` equals `-x`. -/
theorem distToNat_eq_neg_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    distToNat x = -x := by
  have hround : round x ≤ 0 := by
    rw [round_eq]
    exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by linarith))
  rw [distToNat_def, Int.toNat_of_nonpos hround, Nat.cast_zero, sub_zero, abs_of_nonpos hx]

/-- Representation `distToNat x = max (-x) (distToInt x)` for all `x : ℝ`. -/
theorem distToNat_eq_max (x : ℝ) : distToNat x = max (-x) (distToInt x) := by
  rcases le_total 0 x with hx | hx
  · rw [distToNat_eq_distToInt_of_nonneg hx]
    exact (max_eq_right (by linarith [distToInt_nonneg x])).symm
  · rw [distToNat_eq_neg_of_nonpos hx]
    rcases le_or_gt x (-(1 / 2)) with hx_half | hx_half
    · exact (max_eq_left (by linarith [distToInt_le_half x])).symm
    · have hzero : round x = 0 := round_eq_zero_iff.mpr ⟨hx_half.le, by linarith⟩
      have hdist : distToInt x = -x := by
        rw [distToInt_def, hzero, Int.cast_zero, sub_zero, abs_of_nonpos hx]
      rw [hdist, max_self]

/-- The nearest-integer distance is bounded above by the nearest-natural distance. -/
theorem distToInt_le_distToNat (x : ℝ) : distToInt x ≤ distToNat x := by
  rw [distToNat_eq_max]
  exact le_max_right _ _

/-- For `x ≥ 0`, `Real.distToNat x ≤ 1 / 2`. -/
theorem distToNat_le_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) : distToNat x ≤ 1 / 2 := by
  rw [distToNat_eq_distToInt_of_nonneg hx]
  exact distToInt_le_half x

/-- Identification of `Real.distToNat x` with the metric distance from `x` to `ℕ ⊆ ℝ`. -/
theorem distToNat_eq_infDist (x : ℝ) :
    distToNat x = Metric.infDist x (Set.range (Nat.cast : ℕ → ℝ)) := by
  refine le_antisymm ?_ ?_
  · have hne : (Set.range (Nat.cast : ℕ → ℝ)).Nonempty := ⟨0, 0, Nat.cast_zero⟩
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨n, rfl⟩
    rw [Real.dist_eq]
    rcases le_total 0 x with hx | hx
    · rw [distToNat_eq_distToInt_of_nonneg hx, distToInt_def]
      exact round_le x n
    · rw [distToNat_eq_neg_of_nonpos hx]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_of_nonpos (by linarith)]
      linarith
  · simpa only [distToNat_def, Real.dist_eq] using
      Metric.infDist_le_dist_of_mem (x := x) (s := Set.range (Nat.cast : ℕ → ℝ))
        ⟨(round x).toNat, rfl⟩

@[simp]
theorem distToNat_natCast (n : ℕ) : distToNat (n : ℝ) = 0 := by
  rw [distToNat_eq_distToInt_of_nonneg (Nat.cast_nonneg n)]
  exact_mod_cast distToInt_intCast n

@[simp]
theorem distToNat_zero : distToNat 0 = 0 := by
  simpa only [Nat.cast_zero] using distToNat_natCast 0

@[simp]
theorem distToNat_one : distToNat 1 = 0 := by
  simpa only [Nat.cast_one] using distToNat_natCast 1

/-- At `1 / 2`, `Real.distToNat (1 / 2) = 1 / 2`. -/
theorem distToNat_half : distToNat (1 / 2) = 1 / 2 := by
  rw [distToNat_eq_distToInt_of_nonneg (by norm_num), distToInt_half]

/-- Translation invariance of `Real.distToNat` on `[0, ∞)` by natural numbers. -/
theorem distToNat_add_natCast {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    distToNat (x + n) = distToNat x := by
  rw [distToNat_eq_distToInt_of_nonneg (by positivity),
    distToNat_eq_distToInt_of_nonneg hx]
  exact_mod_cast distToInt_add_intCast x n

/-- On `[0, 1 / 2]`, `Real.distToNat` agrees with the identity. -/
theorem distToNat_eq_of_mem_Icc_zero_half {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    distToNat x = x := by
  rw [distToNat_eq_distToInt_of_nonneg hx.1, distToInt_eq_of_mem_Icc_zero_half hx]

/-- On `[1 / 2, 1]`, `Real.distToNat` agrees with `1 - x`. -/
theorem distToNat_eq_of_mem_Icc_half_one {x : ℝ} (hx : x ∈ Icc ((1 : ℝ) / 2) 1) :
    distToNat x = 1 - x := by
  rw [distToNat_eq_distToInt_of_nonneg (by linarith [hx.1]), distToInt_eq_of_mem_Icc_half_one hx]

/-- The nearest-natural-number distance is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_distToNat : LipschitzWith 1 distToNat := by
  have h : distToNat = fun x ↦ Metric.infDist x (Set.range (Nat.cast : ℕ → ℝ)) :=
    funext distToNat_eq_infDist
  rw [h]
  exact Metric.lipschitz_infDist_pt _

/-- The nearest-natural-number distance is continuous on `ℝ`. -/
theorem continuous_distToNat : Continuous distToNat :=
  lipschitzWith_distToNat.continuous

/-- The nearest-natural-number distance is Borel measurable on `ℝ`. -/
theorem measurable_distToNat : Measurable distToNat :=
  continuous_distToNat.measurable

/-- The nearest-natural-number distance vanishes precisely at the natural numbers. -/
theorem distToNat_eq_zero_iff {x : ℝ} : distToNat x = 0 ↔ ∃ n : ℕ, (n : ℝ) = x := by
  constructor
  · intro hx
    rw [distToNat_def, abs_eq_zero, sub_eq_zero] at hx
    exact ⟨(round x).toNat, hx.symm⟩
  · rintro ⟨n, rfl⟩
    exact distToNat_natCast n

end DistToNat

/-! ### Exponential Takagi Partial Sums and Series -/

section SeriesAndSymmetries

/-- The `N`-th partial sum of the exponential Takagi series with parameter `r`:
`expTakagiPartial r N x = ∑ n ∈ Finset.range N, r ^ n * distToInt (2 ^ n * x)`. -/
noncomputable def expTakagiPartial (r : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, r ^ n * distToInt ((2 : ℝ) ^ n * x)

/-- The exponential Takagi function with parameter `r`:
`expTakagi r x = ∑' n : ℕ, r ^ n * distToInt (2 ^ n * x)`. -/
noncomputable def expTakagi (r x : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ n * distToInt ((2 : ℝ) ^ n * x)

/-- Definitional unfolding lemma for `Real.expTakagiPartial`. -/
theorem expTakagiPartial_def (r : ℝ) (N : ℕ) (x : ℝ) :
    expTakagiPartial r N x = ∑ n ∈ Finset.range N, r ^ n * distToInt ((2 : ℝ) ^ n * x) :=
  rfl

/-- Definitional unfolding lemma for `Real.expTakagi`. -/
theorem expTakagi_def (r x : ℝ) :
    expTakagi r x = ∑' n : ℕ, r ^ n * distToInt ((2 : ℝ) ^ n * x) :=
  rfl

@[simp]
theorem expTakagiPartial_zero (r x : ℝ) : expTakagiPartial r 0 x = 0 := by
  simp [expTakagiPartial_def]

/-- Recurrence relation `expTakagiPartial r (N + 1) x` by appending the `N`-th term. -/
theorem expTakagiPartial_succ (r : ℝ) (N : ℕ) (x : ℝ) :
    expTakagiPartial r (N + 1) x =
      expTakagiPartial r N x + r ^ N * distToInt ((2 : ℝ) ^ N * x) :=
  Finset.sum_range_succ _ N

/-- Self-similar shift identity for `Real.expTakagiPartial`. -/
theorem expTakagiPartial_succ' (r : ℝ) (N : ℕ) (x : ℝ) :
    expTakagiPartial r (N + 1) x = distToInt x + r * expTakagiPartial r N (2 * x) := by
  have hsum :
      (∑ n ∈ Finset.range (N + 1), r ^ n * distToInt ((2 : ℝ) ^ n * x)) =
        distToInt x +
          ∑ n ∈ Finset.range N, r ^ (n + 1) * distToInt ((2 : ℝ) ^ (n + 1) * x) := by
    rw [Finset.sum_range_succ', add_comm, pow_zero, one_mul, pow_zero, one_mul]
  rw [expTakagiPartial_def, hsum, expTakagiPartial_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (2 : ℝ) ^ (n + 1) * x = (2 : ℝ) ^ n * (2 * x) := by rw [pow_succ]; ring
  rw [harg, pow_succ]
  ring

/-- For `x ≥ 0`, `Real.expTakagiPartial r N x` agrees with the `Real.distToNat` partial sum. -/
theorem expTakagiPartial_eq_sum_distToNat {x : ℝ} (hx : 0 ≤ x) (r : ℝ) (N : ℕ) :
    expTakagiPartial r N x = ∑ n ∈ Finset.range N, r ^ n * distToNat ((2 : ℝ) ^ n * x) := by
  rw [expTakagiPartial_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [distToNat_eq_distToInt_of_nonneg (mul_nonneg (by positivity) hx)]

/-- For `x ≥ 0`, `Real.expTakagi r x` agrees with the `Real.distToNat` series. -/
theorem expTakagi_eq_tsum_distToNat {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    expTakagi r x = ∑' n : ℕ, r ^ n * distToNat ((2 : ℝ) ^ n * x) := by
  rw [expTakagi_def]
  refine tsum_congr fun n ↦ ?_
  rw [distToNat_eq_distToInt_of_nonneg (mul_nonneg (by positivity) hx)]

private lemma norm_expTakagi_term_le (r x : ℝ) (n : ℕ) :
    ‖r ^ n * distToInt ((2 : ℝ) ^ n * x)‖ ≤ (1 / 2 : ℝ) * |r| ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (distToInt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (distToInt_le_half _) (by positivity)

private lemma summable_half_abs_pow {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) * |r| ^ n :=
  (summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left (1 / 2 : ℝ)

/-- For `|r| < 1`, the exponential Takagi series is summable at every `x : ℝ`. -/
theorem summable_expTakagi_term {r : ℝ} (hr : |r| < 1) (x : ℝ) :
    Summable fun n : ℕ ↦ r ^ n * distToInt ((2 : ℝ) ^ n * x) :=
  Summable.of_norm_bounded (summable_half_abs_pow hr) (norm_expTakagi_term_le r x)

/-- For `|r| < 1`, the partial sums `Real.expTakagiPartial r N` converge uniformly on `ℝ` to
`Real.expTakagi r` as `N → ∞`. -/
theorem tendsto_expTakagiPartial_uniformly {r : ℝ} (hr : |r| < 1) :
    TendstoUniformly (expTakagiPartial r) (expTakagi r) atTop := by
  have h := tendstoUniformly_tsum_nat (summable_half_abs_pow hr)
    (fun n x ↦ norm_expTakagi_term_le r x n)
  simpa only [← expTakagiPartial_def, ← expTakagi_def] using h

/-- Every partial sum `Real.expTakagiPartial r N` is continuous on `ℝ`. -/
theorem continuous_expTakagiPartial (r : ℝ) (N : ℕ) : Continuous (expTakagiPartial r N) := by
  induction N with
  | zero =>
    have h0 : expTakagiPartial r 0 = fun _ ↦ 0 := funext (expTakagiPartial_zero r)
    rw [h0]
    exact continuous_const
  | succ N ih =>
    have hsucc : expTakagiPartial r (N + 1) =
        fun x ↦ expTakagiPartial r N x + r ^ N * distToInt ((2 : ℝ) ^ N * x) :=
      funext (expTakagiPartial_succ r N)
    rw [hsucc]
    exact ih.add (continuous_const.mul
      (continuous_distToInt.comp (continuous_const.mul continuous_id)))

/-- For `|r| < 1`, `Real.expTakagi r` is continuous on `ℝ`. -/
theorem continuous_expTakagi {r : ℝ} (hr : |r| < 1) : Continuous (expTakagi r) :=
  (tendsto_expTakagiPartial_uniformly hr).continuous
    (Eventually.of_forall (continuous_expTakagiPartial r)).frequently

/-- For `r ≥ 0`, every partial sum `Real.expTakagiPartial r N x` is nonnegative. -/
theorem expTakagiPartial_nonneg {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (x : ℝ) :
    0 ≤ expTakagiPartial r N x := by
  rw [expTakagiPartial_def]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg hr n) (distToInt_nonneg _)

/-- For `r ≥ 0`, `Real.expTakagi r x` is nonnegative. -/
theorem expTakagi_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ expTakagi r x := by
  rw [expTakagi_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hr n) (distToInt_nonneg _)

/-- Uniform absolute bound `|expTakagi r x| ≤ 1 / (2 * (1 - |r|))` for `|r| < 1`. -/
theorem abs_expTakagi_le {r : ℝ} (hr : |r| < 1) (x : ℝ) :
    |expTakagi r x| ≤ 1 / (2 * (1 - |r|)) := by
  rw [expTakagi_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (summable_expTakagi_term hr x).norm).trans ?_
  refine ((summable_expTakagi_term hr x).norm.tsum_le_tsum (norm_expTakagi_term_le r x)
    (summable_half_abs_pow hr)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg r) hr]
  field_simp [(sub_pos.mpr hr).ne']

/-- Uniform upper bound `expTakagi r x ≤ 1 / (2 * (1 - r))` for `0 ≤ r < 1`. -/
theorem expTakagi_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    expTakagi r x ≤ 1 / (2 * (1 - r)) := by
  have hr : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h := (le_abs_self (expTakagi r x)).trans (abs_expTakagi_le hr x)
  rwa [abs_of_nonneg hr0] at h

/-- Every partial sum `Real.expTakagiPartial r N` is `1`-periodic. -/
theorem expTakagiPartial_periodic (r : ℝ) (N : ℕ) :
    Function.Periodic (expTakagiPartial r N) 1 := fun x ↦ by
  simp only [expTakagiPartial_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (2 : ℝ) ^ n * (x + 1) = (2 : ℝ) ^ n * x + (((2 ^ n : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, distToInt_add_intCast]

/-- For every `r : ℝ`, `Real.expTakagi r` is `1`-periodic. -/
theorem expTakagi_periodic (r : ℝ) : Function.Periodic (expTakagi r) 1 := fun x ↦ by
  simp only [expTakagi_def]
  refine tsum_congr fun n ↦ ?_
  have harg : (2 : ℝ) ^ n * (x + 1) = (2 : ℝ) ^ n * x + (((2 ^ n : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, distToInt_add_intCast]

@[simp]
theorem expTakagiPartial_neg (r : ℝ) (N : ℕ) (x : ℝ) :
    expTakagiPartial r N (-x) = expTakagiPartial r N x := by
  simp only [expTakagiPartial_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_neg, distToInt_neg]

@[simp]
theorem expTakagi_neg (r x : ℝ) : expTakagi r (-x) = expTakagi r x := by
  simp only [expTakagi_def]
  refine tsum_congr fun n ↦ ?_
  rw [mul_neg, distToInt_neg]

/-- Reflection symmetry of `Real.expTakagiPartial r N` about `1 / 2`. -/
theorem expTakagiPartial_one_sub (r : ℝ) (N : ℕ) (x : ℝ) :
    expTakagiPartial r N (1 - x) = expTakagiPartial r N x := by
  rw [show (1 : ℝ) - x = -x + 1 by ring, expTakagiPartial_periodic r N (-x),
    expTakagiPartial_neg]

/-- Reflection symmetry of `Real.expTakagi r` about `1 / 2`. -/
theorem expTakagi_one_sub (r x : ℝ) : expTakagi r (1 - x) = expTakagi r x := by
  rw [show (1 : ℝ) - x = -x + 1 by ring, expTakagi_periodic r (-x), expTakagi_neg]

@[simp]
theorem expTakagiPartial_zero_arg (r : ℝ) (N : ℕ) : expTakagiPartial r N 0 = 0 := by
  simp [expTakagiPartial_def]

@[simp]
theorem expTakagi_zero_arg (r : ℝ) : expTakagi r 0 = 0 := by
  simp [expTakagi_def]

@[simp]
theorem expTakagi_one (r : ℝ) : expTakagi r 1 = 0 := by
  simpa only [zero_add] using (expTakagi_periodic r 0).trans (expTakagi_zero_arg r)

/-- Evaluation at `1 / 2`: `Real.expTakagi r (1 / 2) = 1 / 2` for every `r : ℝ`. -/
theorem expTakagi_half (r : ℝ) : expTakagi r (1 / 2) = 1 / 2 := by
  rw [expTakagi_def]
  have hterm : ∀ n : ℕ,
      r ^ n * distToInt ((2 : ℝ) ^ n * (1 / 2)) = if n = 0 then 1 / 2 else 0 := by
    intro n
    have h2 := two_mul_distToInt_dyadic_half n
    split_ifs with hn
    · simp only [hn, ↓reduceIte] at h2
      simp only [hn, pow_zero, one_mul]
      linarith
    · simp only [hn, ↓reduceIte] at h2
      have h0 : distToInt ((2 : ℝ) ^ n * (1 / 2)) = 0 := by linarith
      rw [h0, mul_zero]
  simp_rw [hterm]
  simp

/-- At parameter `r = 0`, `Real.expTakagi 0` coincides with `Real.distToInt`. -/
theorem expTakagi_zero_param (x : ℝ) : expTakagi 0 x = distToInt x := by
  rw [expTakagi_def]
  have hterm : ∀ n : ℕ,
      (0 : ℝ) ^ n * distToInt ((2 : ℝ) ^ n * x) = if n = 0 then distToInt x else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  simp_rw [hterm]
  simp

end SeriesAndSymmetries

/-! ### Self-Similar Functional Equation, Tail Identity, and `takagiS` Bridge -/

section FunctionalEquationAndBridge

/-- Self-similar functional equation for `Real.expTakagi`: for `|r| < 1`,
`expTakagi r x = distToInt x + r * expTakagi r (2 * x)`. -/
theorem expTakagi_eq_add_mul {r : ℝ} (hr : |r| < 1) (x : ℝ) :
    expTakagi r x = distToInt x + r * expTakagi r (2 * x) := by
  rw [expTakagi_def, (summable_expTakagi_term hr x).tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  congr 1
  rw [expTakagi_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have harg : (2 : ℝ) ^ (n + 1) * x = (2 : ℝ) ^ n * (2 * x) := by rw [pow_succ]; ring
  rw [harg, pow_succ]
  ring

/-- Exact self-similar remainder identity for `Real.expTakagi`:
`expTakagi r x - expTakagiPartial r N x = r ^ N * expTakagi r (2 ^ N * x)`. -/
theorem expTakagi_sub_expTakagiPartial {r : ℝ} (hr : |r| < 1) (N : ℕ) (x : ℝ) :
    expTakagi r x - expTakagiPartial r N x = r ^ N * expTakagi r ((2 : ℝ) ^ N * x) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [expTakagiPartial_succ, sub_add_eq_sub_sub, ih x, expTakagi_eq_add_mul hr ((2 : ℝ) ^ N * x)]
    have harg : (2 : ℝ) ^ (N + 1) * x = 2 * ((2 : ℝ) ^ N * x) := by rw [pow_succ]; ring
    rw [harg, pow_succ]
    ring

/-- Geometric tail bound `|expTakagi r x - expTakagiPartial r N x| ≤ |r| ^ N / (2 * (1 - |r|))`. -/
theorem abs_expTakagi_sub_expTakagiPartial_le {r : ℝ} (hr : |r| < 1) (N : ℕ) (x : ℝ) :
    |expTakagi r x - expTakagiPartial r N x| ≤ |r| ^ N / (2 * (1 - |r|)) := by
  rw [expTakagi_sub_expTakagiPartial hr N x, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (abs_expTakagi_le hr _) (by positivity)).trans_eq (by ring)

/-- Bounded uniqueness for the self-similar functional equation: for `|r| < 1`, `Real.expTakagi r`
is the unique bounded function `f : ℝ → ℝ` satisfying `f x = distToInt x + r * f (2 * x)`. -/
theorem eq_expTakagi_of_bounded_functional_eq {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hfeq : ∀ x, f x = distToInt x + r * f (2 * x)) :
    f = expTakagi r := by
  have hiter : ∀ (N : ℕ) (x : ℝ),
      f x - expTakagi r x = r ^ N * (f ((2 : ℝ) ^ N * x) - expTakagi r ((2 : ℝ) ^ N * x)) := by
    intro N
    induction N with
    | zero => intro x; simp
    | succ N ih =>
      intro x
      have harg : (2 : ℝ) ^ N * (2 * x) = (2 : ℝ) ^ (N + 1) * x := by rw [pow_succ]; ring
      have hstep : f x - expTakagi r x = r * (f (2 * x) - expTakagi r (2 * x)) := by
        rw [hfeq x, expTakagi_eq_add_mul hr x]
        ring
      rw [hstep, ih (2 * x), harg, pow_succ]
      ring
  funext x
  let M : ℝ := C + 1 / (2 * (1 - |r|))
  have hbound : ∀ N : ℕ, |f x - expTakagi r x| ≤ M * |r| ^ N := fun N ↦ by
    rw [hiter N x, abs_mul, abs_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (abs_sub _ _).trans (add_le_add (hC _) (abs_expTakagi_le hr _))
  have htend : Tendsto (fun N : ℕ ↦ M * |r| ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).const_mul M
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound)))

/-- Relation between `Real.takagiS` and `Real.expTakagi`:
`takagiS q x = 2 * expTakagi (2 ^ (-q)) x`. -/
theorem takagiS_eq_two_mul_expTakagi (q x : ℝ) :
    takagiS q x = 2 * expTakagi ((2 : ℝ) ^ (-q)) x := by
  rw [takagiS_def, expTakagi_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpos : (0 : ℝ) < 2 := two_pos
  rw [rpow_sub hpos, rpow_one, div_div_eq_mul_div, div_eq_mul_inv,
    ← rpow_neg hpos.le, ← rpow_mul_natCast hpos.le]
  have hexp : -((n : ℝ) * q) = (-q) * (n : ℝ) := by ring
  rw [hexp]
  ring

private lemma two_rpow_log_div_log_two {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (Real.log r / Real.log 2) = r := by
  rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log hr]

/-- For `r > 0`, `Real.expTakagi r x = Real.takagiS (-Real.log r / Real.log 2) x / 2`. -/
theorem expTakagi_eq_half_takagiS {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expTakagi r x = takagiS (-Real.log r / Real.log 2) x / 2 := by
  rw [takagiS_eq_two_mul_expTakagi, neg_div, neg_neg, two_rpow_log_div_log_two hr]
  ring

/-- At `r = 1 / 2`, `Real.expTakagi (1 / 2)` equals `Real.takagiT 1 / 2`. -/
theorem expTakagi_half_param_eq_half_takagiT_one :
    expTakagi (1 / 2) = fun x ↦ takagiT 1 x / 2 := by
  funext x
  rw [takagiT_one_eq_takagiS_one, takagiS_eq_two_mul_expTakagi]
  norm_num

/-- At `r = 1 / 4`, `Real.expTakagi (1 / 4)` equals the quadratic parabola `2 * x * (1 - x)` on
`[0, 1]`. -/
theorem expTakagi_quarter_eq_on_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    expTakagi (1 / 4) x = 2 * x * (1 - x) := by
  have h := takagiS_two_eq_on_Icc hx
  rw [takagiS_eq_two_mul_expTakagi] at h
  have hpow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
  rw [hpow] at h
  linarith

/-- Exact unit-interval Lebesgue integral of `Real.expTakagi r`: for `|r| < 1`,
`∫ t in Icc 0 1, expTakagi r t = 1 / (4 * (1 - r))`. -/
theorem integral_Icc_expTakagi {r : ℝ} (hr : |r| < 1) :
    (∫ t in Icc (0 : ℝ) 1, expTakagi r t) = 1 / (4 * (1 - r)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  set J : ℝ := ∫ t in (0 : ℝ)..1, expTakagi r t
  have hdist : (∫ t in (0 : ℝ)..1, distToInt t) = 1 / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 : ℝ) / 2)
      (continuous_distToInt.intervalIntegrable _ _)
      (continuous_distToInt.intervalIntegrable _ _)]
    have hleft : (∫ t in (0 : ℝ)..(1 / 2), distToInt t) = 1 / 8 := by
      have hcongr : (∫ t in (0 : ℝ)..(1 / 2), distToInt t) = ∫ t in (0 : ℝ)..(1 / 2), t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        exact distToInt_eq_of_mem_Icc_zero_half ht
      rw [hcongr, integral_id]
      norm_num
    have hright : (∫ t in ((1 : ℝ) / 2)..1, distToInt t) = 1 / 8 := by
      have hcongr :
          (∫ t in ((1 : ℝ) / 2)..1, distToInt t) = ∫ t in ((1 : ℝ) / 2)..1, (1 - t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht
        exact distToInt_eq_of_mem_Icc_half_one ht
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume ((1 : ℝ) / 2) 1 :=
        intervalIntegrable_const
      have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume ((1 : ℝ) / 2) 1 :=
        continuous_id.intervalIntegrable _ _
      have hsub := intervalIntegral.integral_sub h1 hid
      have hconst : (∫ _ in ((1 : ℝ) / 2)..1, (1 : ℝ) ∂volume) = (1 - (1 : ℝ) / 2) • (1 : ℝ) :=
        intervalIntegral.integral_const (1 : ℝ)
      rw [hcongr, hsub, hconst, integral_id]
      norm_num
    rw [hleft, hright]
    norm_num
  have hcont : Continuous (expTakagi r) := continuous_expTakagi hr
  have hdouble : (∫ t in (0 : ℝ)..1, expTakagi r (2 * t)) = J := by
    rw [intervalIntegral.integral_comp_mul_left (expTakagi r) (two_ne_zero' ℝ)]
    norm_num only [mul_zero, mul_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)]
    have hshift : (∫ x in (1 : ℝ)..2, expTakagi r x) = J := by
      have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
        (expTakagi r) 1
      norm_num only [zero_add] at hcomp
      rw [← hcomp]
      simp_rw [expTakagi_periodic r _]
      rfl
    rw [hshift, smul_eq_mul]
    ring
  have hJ : J = 1 / 4 + r * J := by
    have hfeq : (fun t : ℝ ↦ expTakagi r t) = fun t ↦ distToInt t + r * expTakagi r (2 * t) :=
      funext (expTakagi_eq_add_mul hr)
    have hint_right : IntervalIntegrable (fun t : ℝ ↦ r * expTakagi r (2 * t)) volume 0 1 :=
      ((hcont.comp (continuous_const.mul continuous_id)).const_mul r).intervalIntegrable 0 1
    calc J = ∫ t in (0 : ℝ)..1, (distToInt t + r * expTakagi r (2 * t)) := by rw [← hfeq]
      _ = 1 / 4 + r * J := by
          rw [intervalIntegral.integral_add (continuous_distToInt.intervalIntegrable 0 1)
            hint_right, intervalIntegral.integral_const_mul, hdist, hdouble]
  have hsub_ne : 1 - r ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hr).2.ne'
  field_simp [hsub_ne]
  linarith

end FunctionalEquationAndBridge

/-! ### Dyadic Rational Evaluation, Piecewise Affinity, and Midpoint Excess -/

section DyadicStructure

/-- At any dyadic rational `k / 2 ^ N`, the tail for `n ≥ N` vanishes, so `Real.expTakagi r`
equals its `N`-th partial sum `Real.expTakagiPartial r N` for every `r : ℝ`. -/
theorem expTakagi_dyadic_eq_expTakagiPartial (r : ℝ) (N : ℕ) (k : ℤ) :
    expTakagi r ((k : ℝ) / (2 : ℝ) ^ N) = expTakagiPartial r N ((k : ℝ) / (2 : ℝ) ^ N) := by
  rw [expTakagi_def, expTakagiPartial_def]
  refine tsum_eq_sum fun n hn ↦ ?_
  have hle : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  have harg : (2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ N) =
      (((((2 ^ (n - N) : ℕ) : ℤ) * k) : ℤ) : ℝ) := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ N * (2 : ℝ) ^ (n - N) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    push_cast
    field_simp [(by positivity : (2 : ℝ) ^ N ≠ 0)]
  rw [harg, distToInt_intCast, mul_zero]

/-- On any level-`N` dyadic interval `[k / 2 ^ N, (k + 1) / 2 ^ N]`, each term
`distToInt (2 ^ n * x)` for `n < N` is affine with slope `± 2 ^ n`. -/
private lemma distToInt_dyadic_affine {N n : ℕ} (hn : n < N) (k : ℤ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N),
        distToInt ((2 : ℝ) ^ n * x) =
          distToInt ((2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ N)) +
            ε * (2 : ℝ) ^ n * (x - (k : ℝ) / (2 : ℝ) ^ N) := by
  let d : ℕ := N - n
  have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt hn
  let d' : ℕ := d - 1
  have hd_eq : d = d' + 1 := (Nat.succ_pred_eq_of_pos hd_pos).symm
  let M : ℤ := ((2 ^ d : ℕ) : ℤ)
  have hM_pos : 0 < M := by positivity
  let q : ℤ := k / M
  let rem : ℤ := k % M
  have hk_decomp : (k : ℝ) = (q : ℝ) * (2 : ℝ) ^ d + (rem : ℝ) := by
    have hdiv : q * M + rem = k := by
      dsimp [q, rem]
      rw [mul_comm]
      exact Int.mul_ediv_add_emod k M
    have hcast : ((q * M + rem : ℤ) : ℝ) = (k : ℝ) := congrArg Int.cast hdiv
    rw [← hcast]
    push_cast [M]
    ring
  have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg k hM_pos.ne'
  have hrem_lt : rem < M := Int.emod_lt_of_pos k hM_pos
  have hpowN : (2 : ℝ) ^ N = (2 : ℝ) ^ n * (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hn.le]
  have hshift : ∀ x : ℝ, distToInt ((2 : ℝ) ^ n * x) = distToInt ((2 : ℝ) ^ n * x - (q : ℝ)) := by
    intro x
    have heq : (2 : ℝ) ^ n * x = ((2 : ℝ) ^ n * x - (q : ℝ)) + (q : ℝ) := by ring
    conv_lhs => rw [heq, distToInt_add_intCast]
  have hu_bounds : ∀ x ∈ Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N),
      (rem : ℝ) / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n * x - (q : ℝ) ∧
        (2 : ℝ) ^ n * x - (q : ℝ) ≤ ((rem : ℝ) + 1) / (2 : ℝ) ^ d := fun x hx ↦ by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hlo : (2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ N) ≤ (2 : ℝ) ^ n * x :=
      mul_le_mul_of_nonneg_left hx.1 h2n_pos.le
    have hhi : (2 : ℝ) ^ n * x ≤ (2 : ℝ) ^ n * (((k : ℝ) + 1) / (2 : ℝ) ^ N) :=
      mul_le_mul_of_nonneg_left hx.2 h2n_pos.le
    have hleft_eq : (2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ N) - (q : ℝ) = (rem : ℝ) / (2 : ℝ) ^ d := by
      rw [hpowN, hk_decomp]
      field_simp [h2n_pos.ne', h2d_pos.ne']
      ring
    have hright_eq :
        (2 : ℝ) ^ n * (((k : ℝ) + 1) / (2 : ℝ) ^ N) - (q : ℝ) =
          ((rem : ℝ) + 1) / (2 : ℝ) ^ d := by
      rw [hpowN, hk_decomp]
      field_simp [h2n_pos.ne', h2d_pos.ne']
      ring
    exact ⟨by linarith, by linarith⟩
  have hk_mem :
      ((k : ℝ) / (2 : ℝ) ^ N) ∈ Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  rcases lt_or_ge rem ((2 ^ d' : ℕ) : ℤ) with hlt | hge
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    have hrem1 : rem + 1 ≤ ((2 ^ d' : ℕ) : ℤ) := Int.add_one_le_of_lt hlt
    have hhalf_eq : (((2 ^ d' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ d = 1 / 2 := by
      rw [hd_eq, pow_succ]
      push_cast
      field_simp [(by positivity : (2 : ℝ) ^ d' ≠ 0)]
    have hmem : ∀ y ∈ Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N),
        (2 : ℝ) ^ n * y - (q : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := fun y hy ↦ by
      obtain ⟨hlo, hhi⟩ := hu_bounds y hy
      have h0 : 0 ≤ (rem : ℝ) / (2 : ℝ) ^ d := by
        have hrem_r : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_nonneg
        positivity
      have h1 : ((rem : ℝ) + 1) / (2 : ℝ) ^ d ≤ 1 / 2 := by
        rw [← hhalf_eq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hrem1) (by positivity)
      exact ⟨h0.trans hlo, hhi.trans h1⟩
    rw [hshift x, hshift ((k : ℝ) / (2 : ℝ) ^ N),
      distToInt_eq_of_mem_Icc_zero_half (hmem x hx),
      distToInt_eq_of_mem_Icc_zero_half (hmem _ hk_mem)]
    ring
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    have hrem1 : rem + 1 ≤ M := Int.add_one_le_of_lt hrem_lt
    have hhalf_eq : (((2 ^ d' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ d = 1 / 2 := by
      rw [hd_eq, pow_succ]
      push_cast
      field_simp [(by positivity : (2 : ℝ) ^ d' ≠ 0)]
    have hone_eq : (M : ℝ) / (2 : ℝ) ^ d = 1 := by
      dsimp [M]
      push_cast
      exact div_self (by positivity)
    have hmem : ∀ y ∈ Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N),
        (2 : ℝ) ^ n * y - (q : ℝ) ∈ Icc ((1 : ℝ) / 2) 1 := fun y hy ↦ by
      obtain ⟨hlo, hhi⟩ := hu_bounds y hy
      have h0 : 1 / 2 ≤ (rem : ℝ) / (2 : ℝ) ^ d := by
        rw [← hhalf_eq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hge) (by positivity)
      have h1 : ((rem : ℝ) + 1) / (2 : ℝ) ^ d ≤ 1 := by
        have hrem1_r : (rem : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hrem1
        exact (div_le_div_of_nonneg_right hrem1_r (by positivity)).trans_eq hone_eq
      exact ⟨h0.trans hlo, hhi.trans h1⟩
    rw [hshift x, hshift ((k : ℝ) / (2 : ℝ) ^ N),
      distToInt_eq_of_mem_Icc_half_one (hmem x hx),
      distToInt_eq_of_mem_Icc_half_one (hmem _ hk_mem)]
    ring

/-- Piecewise affinity of `Real.expTakagiPartial r N` on every level-`N` dyadic interval
`[k / 2 ^ N, (k + 1) / 2 ^ N]`. -/
theorem expTakagiPartial_affine_on_dyadic (r : ℝ) (N : ℕ) (k : ℤ) :
    ∃ s : ℝ, |s| ≤ ∑ n ∈ Finset.range N, (2 * |r|) ^ n ∧
      ∀ x ∈ Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N),
        expTakagiPartial r N x =
          expTakagiPartial r N ((k : ℝ) / (2 : ℝ) ^ N) + s * (x - (k : ℝ) / (2 : ℝ) ^ N) := by
  classical
  have hterm : ∀ n ∈ Finset.range N, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ Icc ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N),
        distToInt ((2 : ℝ) ^ n * x) =
          distToInt ((2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ N)) +
            ε * (2 : ℝ) ^ n * (x - (k : ℝ) / (2 : ℝ) ^ N) :=
    fun n hn ↦ distToInt_dyadic_affine (Finset.mem_range.mp hn) k
  choose ε hε_sign hε_eq using hterm
  let s : ℝ := ∑ n : Finset.range N, r ^ (n : ℕ) * ε n n.property * (2 : ℝ) ^ (n : ℕ)
  refine ⟨s, ?_, fun x hx ↦ ?_⟩
  · have hs_eq : s = ∑ n ∈ Finset.range N,
        if hn : n ∈ Finset.range N then r ^ n * ε n hn * (2 : ℝ) ^ n else 0 := by
      dsimp [s]
      rw [← Finset.sum_attach (Finset.range N)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [dite_eq_left n.property]
    rw [hs_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [dite_eq_left hn, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    have habs_ε : |ε n hn| = 1 := by
      rcases hε_sign n hn with h1 | h1 <;> simp [h1]
    rw [habs_ε, mul_one, mul_pow, mul_comm (|r| ^ n)]
  · simp only [expTakagiPartial_def]
    have hrewrite :
        (∑ n ∈ Finset.range N, r ^ n * distToInt ((2 : ℝ) ^ n * x)) =
          ∑ n : Finset.range N, r ^ (n : ℕ) * distToInt ((2 : ℝ) ^ (n : ℕ) * x) :=
      (Finset.sum_attach (Finset.range N)
        (fun n ↦ r ^ n * distToInt ((2 : ℝ) ^ n * x))).symm
    have hrewrite0 :
        (∑ n ∈ Finset.range N, r ^ n * distToInt ((2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ N))) =
          ∑ n : Finset.range N,
            r ^ (n : ℕ) * distToInt ((2 : ℝ) ^ (n : ℕ) * ((k : ℝ) / (2 : ℝ) ^ N)) :=
      (Finset.sum_attach (Finset.range N)
        (fun n ↦ r ^ n * distToInt ((2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ N)))).symm
    rw [hrewrite, hrewrite0]
    have hsum_eq :
        (∑ n : Finset.range N, r ^ (n : ℕ) * distToInt ((2 : ℝ) ^ (n : ℕ) * x)) =
          ∑ n : Finset.range N,
            (r ^ (n : ℕ) * distToInt ((2 : ℝ) ^ (n : ℕ) * ((k : ℝ) / (2 : ℝ) ^ N)) +
              (r ^ (n : ℕ) * ε n n.property * (2 : ℝ) ^ (n : ℕ)) * (x -
                (k : ℝ) / (2 : ℝ) ^ N)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hε_eq n n.property x hx]
      ring
    rw [hsum_eq, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Exact dyadic midpoint second-difference identity: for every `r : ℝ`, `m ≥ 1`, and `k : ℤ`,
`expTakagi r ((2 * k + 1) / 2 ^ m) - (expTakagi r ((2 * k) / 2 ^ m) +`
`expTakagi r ((2 * k + 2) / 2 ^ m)) / 2 = r ^ (m - 1) / 2`. -/
theorem expTakagi_dyadic_midpoint_excess (r : ℝ) (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    expTakagi r (((2 * k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m) -
      (expTakagi r (((2 * k : ℤ) : ℝ) / (2 : ℝ) ^ m) +
        expTakagi r (((2 * k + 2 : ℤ) : ℝ) / (2 : ℝ) ^ m)) / 2 =
      r ^ (m - 1) / 2 := by
  set a : ℝ := ((2 * k : ℤ) : ℝ) / (2 : ℝ) ^ m
  set c : ℝ := ((2 * k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m
  set b : ℝ := ((2 * k + 2 : ℤ) : ℝ) / (2 : ℝ) ^ m
  have ha_def : ((2 * k : ℤ) : ℝ) / (2 : ℝ) ^ m = a := rfl
  have hc_def : ((2 * k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m = c := rfl
  have hb_def : ((2 * k + 2 : ℤ) : ℝ) / (2 : ℝ) ^ m = b := rfl
  rw [expTakagi_dyadic_eq_expTakagiPartial r m (2 * k + 1),
    expTakagi_dyadic_eq_expTakagiPartial r m (2 * k),
    expTakagi_dyadic_eq_expTakagiPartial r m (2 * k + 2), hc_def, ha_def, hb_def]
  have hm_eq : m = (m - 1) + 1 := (Nat.succ_pred_eq_of_pos hm).symm
  conv_lhs =>
    rw [hm_eq]
    simp only [expTakagiPartial_succ, Nat.add_sub_cancel]
  obtain ⟨s, _, hs⟩ := expTakagiPartial_affine_on_dyadic r (m - 1) k
  have h2m_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  have ha_eq : a = (k : ℝ) / (2 : ℝ) ^ (m - 1) := by
    dsimp [a]
    rw [hm_eq, pow_succ]
    push_cast
    field_simp [h2m_ne]
  have hb_eq : b = ((k : ℝ) + 1) / (2 : ℝ) ^ (m - 1) := by
    dsimp [b]
    rw [hm_eq, pow_succ]
    push_cast
    field_simp [h2m_ne]
  have hc_eq : c = (k : ℝ) / (2 : ℝ) ^ (m - 1) + 1 / (2 : ℝ) ^ (m - 1 + 1) := by
    dsimp [c]
    rw [hm_eq, pow_succ]
    push_cast
    field_simp [h2m_ne]
    ring
  have ha_mem : a ∈ Icc ((k : ℝ) / (2 : ℝ) ^ (m - 1)) (((k : ℝ) + 1) / (2 : ℝ) ^ (m - 1)) := by
    rw [ha_eq]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  have hb_mem : b ∈ Icc ((k : ℝ) / (2 : ℝ) ^ (m - 1)) (((k : ℝ) + 1) / (2 : ℝ) ^ (m - 1)) := by
    rw [hb_eq]
    exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), le_rfl⟩
  have hc_mem : c ∈ Icc ((k : ℝ) / (2 : ℝ) ^ (m - 1)) (((k : ℝ) + 1) / (2 : ℝ) ^ (m - 1)) := by
    rw [hc_eq]
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    have hle : (1 : ℝ) / (2 : ℝ) ^ (m - 1 + 1) ≤ 1 / (2 : ℝ) ^ (m - 1) := by
      rw [pow_succ, div_mul_eq_div_div]
      exact half_le_self (by positivity)
    rw [add_div]
    linarith
  have hpart_mid :
      expTakagiPartial r (m - 1) c =
        (expTakagiPartial r (m - 1) a + expTakagiPartial r (m - 1) b) / 2 := by
    rw [hs c hc_mem, hs a ha_mem, hs b hb_mem]
    have hmid_x : c - (k : ℝ) / (2 : ℝ) ^ (m - 1) =
        ((a - (k : ℝ) / (2 : ℝ) ^ (m - 1)) + (b - (k : ℝ) / (2 : ℝ) ^ (m - 1))) / 2 := by
      rw [ha_eq, hb_eq, hc_eq, pow_succ]
      field_simp [h2m_ne]
      ring
    rw [hmid_x]
    ring
  have hda : distToInt ((2 : ℝ) ^ (m - 1) * a) = 0 := by
    rw [ha_eq, mul_div_cancel₀ _ h2m_ne, distToInt_intCast]
  have hdb : distToInt ((2 : ℝ) ^ (m - 1) * b) = 0 := by
    rw [hb_eq, mul_div_cancel₀ _ h2m_ne]
    exact_mod_cast distToInt_intCast (k + 1)
  have hdc : distToInt ((2 : ℝ) ^ (m - 1) * c) = 1 / 2 := by
    have hmul : (2 : ℝ) ^ (m - 1) * c = (k : ℝ) + 1 / 2 := by
      rw [hc_eq, pow_succ]
      field_simp [h2m_ne]
    rw [hmul, add_comm, distToInt_add_intCast, distToInt_half]
  rw [hpart_mid, hda, hdb, hdc]
  ring

end DyadicStructure

/-! ### Unit-Interval Graph `Real.expTakagiGraph` -/

section Graph

/-- The graph of `Real.expTakagi r` over `[0, 1]` as a subset of `ℝ × ℝ`. -/
noncomputable def expTakagiGraph (r : ℝ) : Set (ℝ × ℝ) :=
  (fun x : ℝ ↦ (x, expTakagi r x)) '' Icc (0 : ℝ) 1

/-- Definitional unfolding lemma for `Real.expTakagiGraph`. -/
theorem expTakagiGraph_def (r : ℝ) :
    expTakagiGraph r = (fun x : ℝ ↦ (x, expTakagi r x)) '' Icc (0 : ℝ) 1 :=
  rfl

/-- Membership characterization for `Real.expTakagiGraph`. -/
@[simp, grind =]
theorem mem_expTakagiGraph (r : ℝ) (p : ℝ × ℝ) :
    p ∈ expTakagiGraph r ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = expTakagi r p.1 := by
  rw [expTakagiGraph_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hp2⟩
    exact ⟨p.1, hx, Prod.ext rfl hp2.symm⟩

/-- `Real.expTakagiGraph r` is nonempty for every `r : ℝ`. -/
theorem expTakagiGraph_nonempty (r : ℝ) : (expTakagiGraph r).Nonempty :=
  ⟨(0, 0), (mem_expTakagiGraph r (0, 0)).mpr ⟨⟨le_rfl, zero_le_one⟩, (expTakagi_zero_arg r).symm⟩⟩

/-- For `|r| < 1`, `Real.expTakagiGraph r` is compact in `ℝ × ℝ`. -/
theorem isCompact_expTakagiGraph {r : ℝ} (hr : |r| < 1) :
    IsCompact (expTakagiGraph r) := by
  rw [expTakagiGraph_def]
  exact isCompact_Icc.image (continuous_id.prodMk (continuous_expTakagi hr))

/-- For `|r| < 1`, `Real.expTakagiGraph r` is bounded in `ℝ × ℝ`. -/
theorem isBounded_expTakagiGraph {r : ℝ} (hr : |r| < 1) :
    Bornology.IsBounded (expTakagiGraph r) :=
  (isCompact_expTakagiGraph hr).isBounded

end Graph

end Real

end
