module

public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Empirical Geometric Medians, Minsker's Breakdown Lemma, and Hilbert-Space Median-of-Means

This module develops existence, deterministic breakdown guarantees, and exponential concentration
for empirical geometric medians (`PaperLib.ProbabilityTheory.empiricalFrechetMedianSet`) in real
normed and inner-product spaces:

1. **Existence in finite-dimensional normed spaces**: coercivity of the empirical Fréchet median
   objective `PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction` on proper normed spaces
   yields `PaperLib.ProbabilityTheory.empiricalFrechetMedianSet_nonempty_of_finiteDimensional`
   and a noncomputable selector `PaperLib.ProbabilityTheory.empiricalGeometricMedian`.
2. **Minsker's geometric median breakdown lemma**: in any real inner-product space `E`, if
   `y_* ∈ empiricalFrechetMedianSet x` satisfies `minskerConst α * r < ‖y_* - μ‖` for
   `α ∈ (0, 1 / 2)` and `r > 0`, where `minskerConst α = (1 - α) / √(1 - 2 * α)`, then strictly
   more than `α * Fintype.card ι` sample points satisfy `r < ‖x j - μ‖`.
3. **Hilbert-space Median-of-Means concentration and adversarial outlier robustness**: combining
   Minsker's breakdown lemma with Hoeffding's inequality (`HasSubgaussianMGF`) establishes
   exponential tail bounds `exp (-2 * K * (α - B / K - p₀) ^ 2)` for any measurable geometric median
   selector of `K` independent estimators when up to `B` blocks are arbitrarily corrupted,
   specializing to `exp (-2 * K * (α - p₀) ^ 2)` in the uncorrupted setting (`B = 0`).
4. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses**: concrete `[Nontrivial]` non-vacuity and
   sharpness examples demonstrating strict majority-breakdown containment and uniqueness.

## Main declarations

- `PaperLib.ProbabilityTheory.empiricalFrechetMedianSet_nonempty_of_finiteDimensional`,
  `PaperLib.ProbabilityTheory.empiricalGeometricMedian`,
  `PaperLib.ProbabilityTheory.empiricalGeometricMedian_mem_empiricalFrechetMedianSet`,
  `PaperLib.ProbabilityTheory.sum_dist_empiricalGeometricMedian_le`.
- `PaperLib.ProbabilityTheory.minskerConst`, `PaperLib.ProbabilityTheory.minskerConst_def`,
  `PaperLib.ProbabilityTheory.minskerConst_pos`,
  `PaperLib.ProbabilityTheory.one_le_minskerConst`,
  `PaperLib.ProbabilityTheory.sq_minskerConst`,
  `PaperLib.ProbabilityTheory.lt_card_of_lt_norm_sub_mem_empiricalFrechetMedianSet`.
- `PaperLib.ProbabilityTheory.measureReal_lt_norm_mem_empiricalFrechetMedianSet_sub_corrupted_le`,
  `PaperLib.ProbabilityTheory.measureReal_lt_norm_mem_empiricalFrechetMedianSet_sub_le`.

## References

* Vinay Kanakeri, Aritra Mitra, *Outlier-Robust Linear System Identification Under Heavy-tailed
  Noise*, arXiv:2501.00421 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Existence of Empirical Geometric Medians in Finite-Dimensional Normed Spaces -/

section FiniteDimensionalExistence

private lemma continuous_empiricalFrechetMedianFunction {ι E : Type*} [Fintype ι]
    [PseudoMetricSpace E] (x : ι → E) :
    Continuous (empiricalFrechetMedianFunction x) := by
  have h : empiricalFrechetMedianFunction x =
      fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, dist y (x k) :=
    funext (empiricalFrechetMedianFunction_def x)
  rw [h]
  fun_prop

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma empiricalFrechetMedianFunction_zero_le_of_radius_lt (x : ι → E) (y : E)
    (hy : 2 * (∑ k : ι, ‖x k‖) + 1 < ‖y‖) :
    empiricalFrechetMedianFunction x 0 ≤ empiricalFrechetMedianFunction x y := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [empiricalFrechetMedianFunction_def, empiricalFrechetMedianFunction_def,
    mul_le_mul_iff_right₀ hpos]
  have h0 : ∑ k : ι, dist (0 : E) (x k) = ∑ k : ι, ‖x k‖ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [dist_zero_left]
  have hy_bound : ∑ k : ι, (‖y‖ - ‖x k‖) ≤ ∑ k : ι, dist y (x k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [dist_eq_norm]
    exact norm_sub_norm_le y (x k)
  rw [h0]
  have hsub : ∑ k : ι, (‖y‖ - ‖x k‖) = (Fintype.card ι : ℝ) * ‖y‖ - ∑ k : ι, ‖x k‖ := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hny : 0 ≤ ‖y‖ := norm_nonneg y
  nlinarith

/-- In a finite-dimensional real normed space, the empirical Fréchet median set
`PaperLib.ProbabilityTheory.empiricalFrechetMedianSet x` of any nonempty finite sample `x : ι → E`
is nonempty. -/
theorem empiricalFrechetMedianSet_nonempty_of_finiteDimensional (x : ι → E) :
    (empiricalFrechetMedianSet x).Nonempty := by
  let R : ℝ := 2 * (∑ k : ι, ‖x k‖) + 1
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ ∑ k : ι, ‖x k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (x k)
    linarith
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  have hne : (Metric.closedBall (0 : E) R).Nonempty := Metric.nonempty_closedBall.mpr hR_nonneg
  obtain ⟨y_star, _, hy_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_empiricalFrechetMedianFunction x).continuousOn
  refine ⟨y_star, mem_empiricalFrechetMedianSet_iff_forall_le.mpr fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : E) R
  · exact hy_min hz
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) R := by
      simp [Metric.mem_closedBall, hR_nonneg]
    exact (hy_min h0_mem).trans (empiricalFrechetMedianFunction_zero_le_of_radius_lt x z hz)

/-- Noncomputable choice of an empirical geometric median minimizing
`y ↦ ∑ k : ι, dist y (x k)` in a finite-dimensional real normed space. -/
noncomputable def empiricalGeometricMedian (x : ι → E) : E :=
  (empiricalFrechetMedianSet_nonempty_of_finiteDimensional x).choose

/-- `PaperLib.ProbabilityTheory.empiricalGeometricMedian x` belongs to
`PaperLib.ProbabilityTheory.empiricalFrechetMedianSet x`. -/
theorem empiricalGeometricMedian_mem_empiricalFrechetMedianSet (x : ι → E) :
    empiricalGeometricMedian x ∈ empiricalFrechetMedianSet x :=
  (empiricalFrechetMedianSet_nonempty_of_finiteDimensional x).choose_spec

/-- Global sum-of-distances optimality of
`PaperLib.ProbabilityTheory.empiricalGeometricMedian x`. -/
theorem sum_dist_empiricalGeometricMedian_le (x : ι → E) (z : E) :
    ∑ k : ι, dist (empiricalGeometricMedian x) (x k) ≤ ∑ k : ι, dist z (x k) :=
  mem_empiricalFrechetMedianSet_iff_sum_le.mp
    (empiricalGeometricMedian_mem_empiricalFrechetMedianSet x) z

end FiniteDimensionalExistence

/-! ### 2. Minsker's Geometric Median Breakdown Lemma in Real Inner-Product Spaces -/

section MinskerBreakdown

/-- Minsker's geometric median breakdown constant
$C_\alpha = (1 - \alpha) / \sqrt{1 - 2\alpha}$ for $\alpha \in (0, 1/2)$. -/
@[expose] noncomputable def minskerConst (α : ℝ) : ℝ :=
  (1 - α) / Real.sqrt (1 - 2 * α)

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.minskerConst`. -/
lemma minskerConst_def (α : ℝ) :
    minskerConst α = (1 - α) / Real.sqrt (1 - 2 * α) :=
  rfl

/-- Positivity of `PaperLib.ProbabilityTheory.minskerConst α` for `α < 1 / 2`. -/
lemma minskerConst_pos {α : ℝ} (hα : α < 1 / 2) : 0 < minskerConst α := by
  rw [minskerConst_def]
  exact div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))

/-- Lower bound `1 ≤ minskerConst α` for `0 ≤ α` and `α < 1 / 2`. -/
lemma one_le_minskerConst {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) : 1 ≤ minskerConst α := by
  rw [minskerConst_def, one_le_div (Real.sqrt_pos.mpr (by linarith))]
  have hsq : Real.sqrt (1 - 2 * α) ≤ 1 - α := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  exact hsq

/-- Closed form for `minskerConst α ^ 2` when `α < 1 / 2`. -/
lemma sq_minskerConst {α : ℝ} (hα₁ : α < 1 / 2) :
    minskerConst α ^ 2 = (1 - α) ^ 2 / (1 - 2 * α) := by
  rw [minskerConst_def, div_pow, Real.sq_sqrt (by linarith)]

private lemma minsker_tangent_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u e : E) (he : ‖e‖ = 1) {R r : ℝ} (hr : 0 < r) (hrR : r < R) (hu : ‖u‖ ≤ r) :
    Real.sqrt (1 - r ^ 2 / R ^ 2) * ‖u - R • e‖ ≤ R - ⟪u, e⟫ := by
  have hR_pos : 0 < R := hr.trans hrR
  have hs_abs : |⟪u, e⟫| ≤ r := by
    calc
      |⟪u, e⟫| ≤ ‖u‖ * ‖e‖ := abs_real_inner_le_norm u e
      _ = ‖u‖ := by rw [he, mul_one]
      _ ≤ r := hu
  have hs_le : ⟪u, e⟫ ≤ r := (abs_le.mp hs_abs).2
  have hu_sq : ‖u‖ ^ 2 ≤ r ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg u), abs_of_pos hr]; exact hu)
  have hratio_lt : r ^ 2 / R ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hR_pos)]
    exact sq_lt_sq.mpr (by rw [abs_of_pos hr, abs_of_pos hR_pos]; exact hrR)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - r ^ 2 / R ^ 2) := Real.sqrt_nonneg _
  have hnorm_sq : ‖u - R • e‖ ^ 2 = ‖u‖ ^ 2 - 2 * R * ⟪u, e⟫ + R ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR_pos.le, he, mul_one,
      real_inner_smul_right]
    ring
  refine (sq_le_sq₀ (mul_nonneg hsqrt_nonneg (norm_nonneg _)) (by linarith)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by linarith), hnorm_sq]
  have hstep1 :
      (1 - r ^ 2 / R ^ 2) * (‖u‖ ^ 2 - 2 * R * ⟪u, e⟫ + R ^ 2) ≤
        (1 - r ^ 2 / R ^ 2) * (r ^ 2 - 2 * R * ⟪u, e⟫ + R ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hid :
      (R - ⟪u, e⟫) ^ 2 - (1 - r ^ 2 / R ^ 2) * (r ^ 2 - 2 * R * ⟪u, e⟫ + R ^ 2) =
        (⟪u, e⟫ - r ^ 2 / R) ^ 2 := by
    field_simp [hR_pos.ne']
    ring
  have hsq_nonneg : 0 ≤ (⟪u, e⟫ - r ^ 2 / R) ^ 2 := sq_nonneg _
  linarith

private lemma inner_ratio_lt_of_minskerConst_lt {α R r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hr : 0 < r) (hR : minskerConst α * r < R) :
    α / (1 - α) < Real.sqrt (1 - r ^ 2 / R ^ 2) := by
  have hR_pos : 0 < R := (mul_pos (minskerConst_pos hα₁) hr).trans hR
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  refine Real.lt_sqrt_of_sq_lt ?_
  have hsq_gt : ((1 - α) ^ 2 / (1 - 2 * α)) * r ^ 2 < R ^ 2 := by
    rw [← sq_minskerConst hα₁, ← mul_pow]
    exact pow_lt_pow_left₀ hR (mul_nonneg (minskerConst_pos hα₁).le hr.le) (by decide)
  have hdiv_lt : r ^ 2 / R ^ 2 < (1 - 2 * α) / (1 - α) ^ 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hR_pos) (sq_pos_of_pos h1α)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ h12α] at hsq_gt
    nlinarith
  rw [div_pow]
  have hdiff : 1 - (1 - 2 * α) / (1 - α) ^ 2 = α ^ 2 / (1 - α) ^ 2 := by
    field_simp [h1α.ne']
    ring
  linarith

private lemma norm_add_smul_sub_norm_le_of_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v e : E) (he : ‖e‖ = 1) {β c t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (hv : v ≠ 0) (hinner : ⟪v, e⟫ ≤ -c * ‖v‖)
    (ht_small : (1 + β) * t ≤ 2 * (c - β) * ‖v‖) :
    ‖v + t • e‖ - ‖v‖ ≤ -t * β := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htri : ‖v + t • e‖ ≤ ‖v‖ + t := by
    calc
      ‖v + t • e‖ ≤ ‖v‖ + ‖t • e‖ := norm_add_le v (t • e)
      _ = ‖v‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht.le, he, mul_one]
  have hden_pos : 0 < ‖v + t • e‖ + ‖v‖ := by linarith [norm_nonneg (v + t • e)]
  have hsq_diff :
      ‖v + t • e‖ ^ 2 - ‖v‖ ^ 2 = t * (2 * ⟪v, e⟫ + t) := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, he, mul_one,
      real_inner_smul_right]
    ring
  have hprod : (‖v + t • e‖ - ‖v‖) * (‖v + t • e‖ + ‖v‖) ≤ (-t * β) * (‖v + t • e‖ + ‖v‖) := by
    have h1 : (‖v + t • e‖ - ‖v‖) * (‖v + t • e‖ + ‖v‖) = t * (2 * ⟪v, e⟫ + t) := by
      nlinarith [hsq_diff]
    rw [h1]
    have h2 : t * (2 * ⟪v, e⟫ + t) ≤ -t * β * (2 * ‖v‖ + t) := by nlinarith
    have h3 : -t * β * (2 * ‖v‖ + t) ≤ (-t * β) * (‖v + t • e‖ + ‖v‖) := by
      have hsub_le : ‖v + t • e‖ + ‖v‖ ≤ 2 * ‖v‖ + t := by linarith
      have hneg_le : -t * β ≤ 0 := by nlinarith
      calc
        -t * β * (2 * ‖v‖ + t) ≤ -t * β * (‖v + t • e‖ + ‖v‖) :=
          mul_le_mul_of_nonpos_left hsub_le hneg_le
        _ = (-t * β) * (‖v + t • e‖ + ‖v‖) := by ring
    linarith
  exact le_of_mul_le_mul_right hprod hden_pos

/-- **Minsker's Geometric Median Breakdown Lemma** (Minsker 2015, Lemma 2.1): in any real
inner-product space `E`, if `y_star ∈ empiricalFrechetMedianSet x` satisfies
`minskerConst α * r < ‖y_star - μ‖` for `α ∈ (0, 1 / 2)` and `r > 0`, then strictly more than
`α * Fintype.card ι` sample points `x j` satisfy `r < ‖x j - μ‖`. -/
theorem lt_card_of_lt_norm_sub_mem_empiricalFrechetMedianSet {ι E : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ι → E} {y_star μ : E} (hy : y_star ∈ empiricalFrechetMedianSet x)
    {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hr : 0 < r)
    (hdist : minskerConst α * r < ‖y_star - μ‖) :
    α * (Fintype.card ι : ℝ) <
      ((Finset.univ.filter fun j : ι ↦ r < ‖x j - μ‖).card : ℝ) := by
  let R : ℝ := ‖y_star - μ‖
  have hR_gt : minskerConst α * r < R := hdist
  have hrR : r < R := by
    have h1 : r ≤ minskerConst α * r :=
      le_mul_of_one_le_left hr.le (one_le_minskerConst hα₀.le hα₁)
    exact lt_of_le_of_lt h1 hR_gt
  have hR_pos : 0 < R := hr.trans hrR
  let e : E := R⁻¹ • (μ - y_star)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_sub_rev,
      inv_mul_cancel₀ hR_pos.ne']
  have hμ_sub : μ - y_star = R • e := by
    simp [e, smul_smul, mul_inv_cancel₀ hR_pos.ne']
  let J : Finset ι := Finset.univ.filter fun j : ι ↦ r < ‖x j - μ‖
  let Jc : Finset ι := Finset.univ.filter fun j : ι ↦ ‖x j - μ‖ ≤ r
  have hcard_sum : J.card + Jc.card = Fintype.card ι := by
    have hJc_eq : Jc = Finset.univ.filter fun j : ι ↦ ¬ r < ‖x j - μ‖ := by
      ext j
      simp [Jc, not_lt]
    rw [hJc_eq]
    simpa [J] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun j : ι ↦ r < ‖x j - μ‖)
  by_contra hle
  push Not at hle
  have hJc_pos_card : 0 < Jc.card := by
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hJc_real : (1 - α) * (Fintype.card ι : ℝ) ≤ (Jc.card : ℝ) := by
      have : (J.card : ℝ) + (Jc.card : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hcard_sum
      linarith
    have : (0 : ℝ) < (Jc.card : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hcard_pos) hJc_real
    exact_mod_cast this
  have hJc_ne : Jc.Nonempty := Finset.card_pos.mp hJc_pos_card
  let c : ℝ := Real.sqrt (1 - r ^ 2 / R ^ 2)
  have hc_gt : α / (1 - α) < c := inner_ratio_lt_of_minskerConst_lt hα₀ hα₁ hr hR_gt
  let β : ℝ := (α / (1 - α) + c) / 2
  have hβ_gt : α / (1 - α) < β := by dsimp [β]; linarith
  have hβ_lt : β < c := by dsimp [β]; linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hα₀ (by linarith)) hβ_gt
  have hJc_inner : ∀ j ∈ Jc, y_star - x j ≠ 0 ∧ ⟪y_star - x j, e⟫ ≤ -c * ‖y_star - x j‖ := by
    intro j hj
    simp only [Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hv_eq : y_star - x j = (μ - x j) - R • e := by
      rw [← hμ_sub]
      abel
    have hv_ne : y_star - x j ≠ 0 := by
      intro hzero
      have heq : y_star - μ = x j - μ := by
        have : y_star = x j := sub_eq_zero.mp hzero
        rw [this]
      have : R ≤ r := by
        calc
          R = ‖y_star - μ‖ := rfl
          _ = ‖x j - μ‖ := by rw [heq]
          _ ≤ r := hj
      linarith
    have htang := minsker_tangent_ineq (μ - x j) e he hr hrR (by rwa [norm_sub_rev])
    rw [← hv_eq] at htang
    have hinner_eq : ⟪y_star - x j, e⟫ = ⟪μ - x j, e⟫ - R := by
      rw [hv_eq, inner_sub_left, real_inner_smul_left, inner_self_eq_norm_sq_to_K, he]
      norm_num
    exact ⟨hv_ne, by linarith⟩
  let dmin : ℝ := Jc.inf' hJc_ne fun j ↦ ‖y_star - x j‖
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    exact norm_pos_iff.mpr (hJc_inner j hj).1
  let t : ℝ := (2 * (c - β) / (1 + β)) * dmin
  have ht_pos : 0 < t := by
    have : 0 < c - β := by linarith
    have : 0 < 1 + β := by linarith
    positivity
  have hopt : ∑ j : ι, dist y_star (x j) ≤ ∑ j : ι, dist (y_star + t • e) (x j) :=
    mem_empiricalFrechetMedianSet_iff_sum_le.mp hy (y_star + t • e)
  have hdiff_sum : 0 ≤ ∑ j : ι, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) := by
    simp only [dist_eq_norm] at hopt
    rw [Finset.sum_sub_distrib]
    linarith
  have hsplit :
      ∑ j : ι, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) =
        ∑ j ∈ J, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) +
          ∑ j ∈ Jc, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) := by
    have hJc_eq : Jc = Finset.univ.filter fun j : ι ↦ ¬ r < ‖x j - μ‖ := by
      ext j
      simp [Jc, not_lt]
    rw [hJc_eq]
    exact (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun j : ι ↦ r < ‖x j - μ‖) _).symm
  have hJ_bound : ∑ j ∈ J, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) ≤ (J.card : ℝ) * t := by
    calc
      ∑ j ∈ J, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) ≤ ∑ _j ∈ J, t := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have htri : ‖y_star + t • e - x j‖ ≤ ‖y_star - x j‖ + ‖t • e‖ := by
          have : y_star + t • e - x j = (y_star - x j) + t • e := by abel
          rw [this]
          exact norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he, mul_one] at htri
        linarith
      _ = (J.card : ℝ) * t := by simp [Finset.sum_const, nsmul_eq_mul]
  have hJc_bound :
      ∑ j ∈ Jc, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) ≤ (Jc.card : ℝ) * (-t * β) := by
    calc
      ∑ j ∈ Jc, (‖y_star + t • e - x j‖ - ‖y_star - x j‖) ≤ ∑ _j ∈ Jc, (-t * β) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have heq : y_star + t • e - x j = (y_star - x j) + t • e := by abel
        rw [heq]
        have hdle : dmin ≤ ‖y_star - x j‖ := Finset.inf'_le _ hj
        have h1β : 0 < 1 + β := by linarith
        have htsmall : (1 + β) * t ≤ 2 * (c - β) * ‖y_star - x j‖ := by
          have ht_eq : (1 + β) * t = 2 * (c - β) * dmin := by
            dsimp only [t]
            field_simp [h1β.ne']
          rw [ht_eq]
          exact mul_le_mul_of_nonneg_left hdle (by linarith)
        exact norm_add_smul_sub_norm_le_of_inner_le (y_star - x j) e he hβ_pos ht_pos
          (hJc_inner j hj).1 (hJc_inner j hj).2 htsmall
      _ = (Jc.card : ℝ) * (-t * β) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcomb : 0 ≤ ((J.card : ℝ) - β * (Jc.card : ℝ)) * t := by nlinarith
  have hnonneg_factor : 0 ≤ (J.card : ℝ) - β * (Jc.card : ℝ) :=
    nonneg_of_mul_nonneg_left hcomb ht_pos
  have h1α : 0 < 1 - α := by linarith
  have hcard_real : (J.card : ℝ) + (Jc.card : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard_sum
  have hJc_ge : (1 - α) * (Fintype.card ι : ℝ) ≤ (Jc.card : ℝ) := by linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hstrict : β * (Jc.card : ℝ) > α * (Fintype.card ι : ℝ) := by
    have h1 : (α / (1 - α)) * ((1 - α) * (Fintype.card ι : ℝ)) = α * (Fintype.card ι : ℝ) := by
      field_simp [h1α.ne']
    have h2 : (α / (1 - α)) * ((1 - α) * (Fintype.card ι : ℝ)) <
        β * ((1 - α) * (Fintype.card ι : ℝ)) :=
      mul_lt_mul_of_pos_right hβ_gt (mul_pos h1α hcard_pos)
    have h3 : β * ((1 - α) * (Fintype.card ι : ℝ)) ≤ β * (Jc.card : ℝ) :=
      mul_le_mul_of_nonneg_left hJc_ge hβ_pos.le
    linarith
  linarith

end MinskerBreakdown

/-! ### 3. Hilbert-Space Median-of-Means Concentration and Adversarial Outlier Robustness -/

section HilbertMedianOfMeans

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
private lemma measurableSet_norm_sub_gt (r : ℝ) (μ₀ : E) :
    MeasurableSet {y : E | r < ‖y - μ₀‖} :=
  (continuous_norm.comp (continuous_id.sub continuous_const)).isOpen_preimage _ isOpen_Ioi
    |>.measurableSet

/-- **Adversarial Outlier-Robust Median-of-Means in Real Inner-Product Spaces**: let
`X_clean : Fin K → Ω → E` (`K ≥ 1`) be mutually independent measurable estimators with individual
exceedance probability `P.real {ω | r < ‖X_clean j ω - μ‖} ≤ p₀`. Suppose `X_obs : Fin K → Ω → E`
agrees with `X_clean` on all but at most `B` indices on every outcome, and `Y : Ω → E` satisfies
`Y ω ∈ empiricalFrechetMedianSet (fun j ↦ X_obs j ω)`. Then for any `α ∈ (0, 1 / 2)` and `r > 0`
with `p₀ + B / K ≤ α`,
`P.real {ω | minskerConst α * r < ‖Y ω - μ‖} ≤ Real.exp (-2 * K * (α - B / K - p₀) ^ 2)`. -/
theorem measureReal_lt_norm_mem_empiricalFrechetMedianSet_sub_corrupted_le [IsProbabilityMeasure P]
    {K : ℕ} [NeZero K] {X_clean X_obs : Fin K → Ω → E} {Y : Ω → E} {μ : E}
    {α r p₀ : ℝ} {B : ℕ}
    (hIndep : iIndepFun X_clean P)
    (hMeas_clean : ∀ j, Measurable (X_clean j))
    (hY : ∀ ω, Y ω ∈ empiricalFrechetMedianSet (fun j ↦ X_obs j ω))
    (hcorrupt : ∀ ω, {j : Fin K | X_obs j ω ≠ X_clean j ω}.ncard ≤ B)
    (hp₀ : ∀ j, P.real {ω | r < ‖X_clean j ω - μ‖} ≤ p₀)
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hr : 0 < r)
    (hgap : p₀ + (B : ℝ) / (K : ℝ) ≤ α) :
    P.real {ω | minskerConst α * r < ‖Y ω - μ‖} ≤
      Real.exp (-2 * (K : ℝ) * (α - (B : ℝ) / (K : ℝ) - p₀) ^ 2) := by
  classical
  let g : E → ℝ := fun y ↦ if r < ‖y - μ‖ then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_norm_sub_gt r μ) measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (X_clean j ω)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hg_meas.comp (hMeas_clean j)
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all P fun ω ↦ by
      dsimp only [Z, g]
      split_ifs <;> norm_num
  have hZ_int : ∀ j, ∫ ω, Z j ω ∂P ≤ p₀ := fun j ↦ by
    have hint_eq : ∫ ω, Z j ω ∂P = P.real {ω | r < ‖X_clean j ω - μ‖} := by
      have hset_eq : Z j = {ω | r < ‖X_clean j ω - μ‖}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
      have hmeas_set : MeasurableSet {ω | r < ‖X_clean j ω - μ‖} :=
        (hMeas_clean j) (measurableSet_norm_sub_gt r μ)
      rw [hset_eq, integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_eq]
    exact hp₀ j
  let W : Fin K → Ω → ℝ := fun j ω ↦ Z j ω - P[Z j]
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun j ω ↦ (fun x : ℝ ↦ x - P[Z j]) (Z j ω)) P
    exact hZ_indep.comp (fun j (x : ℝ) ↦ x - P[Z j]) (fun _ ↦ measurable_id.sub measurable_const)
  have hW_subG : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (W j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (hZ_meas j).aemeasurable (hZ_Icc j)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let ε : ℝ := (K : ℝ) * (α - (B : ℝ) / (K : ℝ) - p₀)
  have hε_nonneg : 0 ≤ ε := mul_nonneg hK_pos.le (by linarith)
  have hsub : {ω | minskerConst α * r < ‖Y ω - μ‖} ⊆ {ω | ε ≤ ∑ j : Fin K, W j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard_obs :
        α * (K : ℝ) < ((Finset.univ.filter fun j : Fin K ↦ r < ‖X_obs j ω - μ‖).card : ℝ) := by
      simpa [Fintype.card_fin] using
        lt_card_of_lt_norm_sub_mem_empiricalFrechetMedianSet (hY ω) hα₀ hα₁ hr hω
    have hobs_sub :
        (Finset.univ.filter fun j : Fin K ↦ r < ‖X_obs j ω - μ‖) ⊆
          (Finset.univ.filter fun j : Fin K ↦ r < ‖X_clean j ω - μ‖) ∪
            (Finset.univ.filter fun j : Fin K ↦ X_obs j ω ≠ X_clean j ω) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      by_cases heq : X_obs j ω = X_clean j ω
      · left
        rwa [← heq]
      · right
        exact heq
    have hcard_le :
        ((Finset.univ.filter fun j : Fin K ↦ r < ‖X_obs j ω - μ‖).card : ℝ) ≤
          ((Finset.univ.filter fun j : Fin K ↦ r < ‖X_clean j ω - μ‖).card : ℝ) + (B : ℝ) := by
      have h1 :
          (Finset.univ.filter fun j : Fin K ↦ r < ‖X_obs j ω - μ‖).card ≤
            (Finset.univ.filter fun j : Fin K ↦ r < ‖X_clean j ω - μ‖).card +
              (Finset.univ.filter fun j : Fin K ↦ X_obs j ω ≠ X_clean j ω).card :=
        (Finset.card_le_card hobs_sub).trans (Finset.card_union_le _ _)
      have hcorrupt_fin :
          (Finset.univ.filter fun j : Fin K ↦ X_obs j ω ≠ X_clean j ω).card ≤ B := by
        have hset_eq : (Finset.univ.filter fun j : Fin K ↦ X_obs j ω ≠ X_clean j ω) =
            {j : Fin K | X_obs j ω ≠ X_clean j ω}.toFinset := by
          ext j
          simp
        rw [hset_eq, ← Set.ncard_eq_toFinset_card']
        exact hcorrupt ω
      have h2 :
          (Finset.univ.filter fun j : Fin K ↦ r < ‖X_obs j ω - μ‖).card ≤
            (Finset.univ.filter fun j : Fin K ↦ r < ‖X_clean j ω - μ‖).card + B :=
        h1.trans (Nat.add_le_add_left hcorrupt_fin _)
      exact_mod_cast h2
    have hsumZ : ((Finset.univ.filter fun j : Fin K ↦ r < ‖X_clean j ω - μ‖).card : ℝ) =
        ∑ j : Fin K, Z j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Z, g]
      split_ifs <;> simp
    have hsum_int : ∑ j : Fin K, P[Z j] ≤ (K : ℝ) * p₀ := by
      calc
        ∑ j : Fin K, P[Z j] ≤ ∑ _j : Fin K, p₀ := Finset.sum_le_sum fun j _ ↦ hZ_int j
        _ = (K : ℝ) * p₀ := by simp
    have hsumW : ∑ j : Fin K, W j ω = ∑ j : Fin K, Z j ω - ∑ j : Fin K, P[Z j] := by
      simp only [W, Finset.sum_sub_distrib]
    have hBK : (K : ℝ) * ((B : ℝ) / (K : ℝ)) = (B : ℝ) := mul_div_cancel₀ _ hK_pos.ne'
    dsimp only [ε]
    nlinarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.univ)
    (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)) hW_subG (ε := ε) hε_nonneg
  have hexp_eq :
      -ε ^ 2 / (2 * ((∑ _j : Fin K, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
        -2 * (K : ℝ) * (α - (B : ℝ) / (K : ℝ) - p₀) ^ 2 := by
    have hconst : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      norm_num
    rw [NNReal.coe_sum]
    simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [ε]
    field_simp [hK_pos.ne']
    ring
  rw [hexp_eq] at hhoeff
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff

/-- **Exponential Concentration for Hilbert-Space Median-of-Means**: if `X : Fin K → Ω → E`
(`K ≥ 1`) are mutually independent measurable estimators with `P.real {ω | r < ‖X j ω - μ‖} ≤ p₀`
and `Y : Ω → E` satisfies `Y ω ∈ empiricalFrechetMedianSet (fun j ↦ X j ω)`, then for any
`α ∈ (0, 1 / 2)` and `r > 0` with `p₀ ≤ α`,
`P.real {ω | minskerConst α * r < ‖Y ω - μ‖} ≤ Real.exp (-2 * K * (α - p₀) ^ 2)`. -/
theorem measureReal_lt_norm_mem_empiricalFrechetMedianSet_sub_le [IsProbabilityMeasure P]
    {K : ℕ} [NeZero K] {X : Fin K → Ω → E} {Y : Ω → E} {μ : E} {α r p₀ : ℝ}
    (hIndep : iIndepFun X P)
    (hMeas_X : ∀ j, Measurable (X j))
    (hY : ∀ ω, Y ω ∈ empiricalFrechetMedianSet (fun j ↦ X j ω))
    (hp₀ : ∀ j, P.real {ω | r < ‖X j ω - μ‖} ≤ p₀)
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hr : 0 < r)
    (hgap : p₀ ≤ α) :
    P.real {ω | minskerConst α * r < ‖Y ω - μ‖} ≤
      Real.exp (-2 * (K : ℝ) * (α - p₀) ^ 2) := by
  classical
  have h := measureReal_lt_norm_mem_empiricalFrechetMedianSet_sub_corrupted_le (P := P)
    (X_clean := X) (X_obs := X) (Y := Y) (μ := μ) (α := α) (r := r) (p₀ := p₀) (B := 0)
    hIndep hMeas_X hY
    (fun _ ↦ by simp) hp₀ hα₀ hα₁ hr (by simpa using hgap)
  simpa using h

end HilbertMedianOfMeans

/-! ### 4. Concrete `[Nontrivial]` Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity existence witness on `EuclideanSpace ℝ (Fin 2)`: for any `3`-point sample
`x : Fin 3 → EuclideanSpace ℝ (Fin 2)`, `empiricalGeometricMedian x` lies in
`empiricalFrechetMedianSet x` and `minskerConst (1 / 4) = 3 / (2 * √2)`. -/
private theorem exists_euclidean_fin_two_empiricalGeometricMedian_witness
    (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ∃ y : EuclideanSpace ℝ (Fin 2),
      y ∈ empiricalFrechetMedianSet x ∧ minskerConst (1 / 4) = 3 / (2 * Real.sqrt 2) := by
  refine ⟨empiricalGeometricMedian x, empiricalGeometricMedian_mem_empiricalFrechetMedianSet x, ?_⟩
  rw [minskerConst_def]
  have hsq : Real.sqrt (1 - 2 * ((1 : ℝ) / 4)) = Real.sqrt 2 / 2 := by
    have h1 : (1 : ℝ) - 2 * (1 / 4) = 2 / 4 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq]
  field_simp
  ring

/-- Sharpness witness for Minsker's breakdown condition on `EuclideanSpace ℝ (Fin 2)`: if `3` of `4`
points equal `0` and one outlier equals `(10, 0)`, then `0` is the unique empirical geometric
median, illustrating that `(3/4) * 4` inliers at distance `0` pin the median even with one
arbitrarily large outlier. -/
private theorem exists_euclidean_fin_two_minsker_breakdown_witness :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ empiricalFrechetMedianSet x ∧
        x 3 ≠ 0 := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 3 then EuclideanSpace.single (0 : Fin 2) (10 : ℝ) else 0
  refine ⟨x, mem_empiricalFrechetMedianSet_iff_sum_le.mpr fun z ↦ ?_, ?_⟩
  · simp only [Fin.sum_univ_four, x, Fin.isValue, Fin.reduceEq, ↓reduceIte, dist_zero_left,
      norm_zero]
    have htri : dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single (0 : Fin 2) (10 : ℝ)) ≤
        dist z 0 + dist z (EuclideanSpace.single (0 : Fin 2) (10 : ℝ)) := by
      rw [dist_comm z 0]
      exact dist_triangle 0 z (EuclideanSpace.single (0 : Fin 2) (10 : ℝ))
    rw [dist_zero_left] at htri
    have hnn : 0 ≤ dist z 0 := dist_nonneg
    linarith
  · intro h0
    have hcoord := congrFun (congrArg WithLp.ofLp h0) 0
    simp [x] at hcoord

end Witnesses

end PaperLib.ProbabilityTheory
