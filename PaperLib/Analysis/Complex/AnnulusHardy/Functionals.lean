/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnnulusHardy.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Functionals, Boundary Realization, and Quadrature on $H^2(A_r)$

This module develops continuous linear functionals, boundary $L^2$ realization on the closed
annulus $\overline{A_r}$, exponential quadrature error bounds, and non-membership witnesses for
`Complex.AnnulusHardySpace r` ($0 < r < 1$):

1. **Reproducing kernel and point evaluation**:
   `Complex.AnnulusHardySpace.reproKernel`, `Complex.AnnulusHardySpace.evalCLM`, exact operator
   norm `‖evalCLM hr0 hr1 z hz‖ = √(∑' k : ℤ, ‖z‖^(2k) / (r^(2k) + r⁻¹^(2k)))`, and explicit
   geometric-series upper bound `norm_apply_le_closedForm`.
2. **Continuous boundary realization on `Complex.closedAnnulus r r⁻¹`**:
   `Complex.AnnulusHardySpace.mkOfContinuousOn`, exact boundary $L^2$ norm formula
   `‖mkOfContinuousOn hr0 hr1 f hc hd‖^2 = radialSqMean f r + radialSqMean f r⁻¹`, boundary
   supremum estimate `norm_sq_mkOfContinuousOn_le`, boundary inner-product identity
   `inner_mkOfContinuousOn`, and `Complex.AnnulusHardySpace.mkOfAnalyticOnClosedAnnulus` for
   `AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹)`.
3. **Unit-circle integration and discrete trapezoidal quadrature**:
   `Complex.AnnulusHardySpace.unitCircleMeanCLM` (`L(f) = c_0(f)`),
   `Complex.AnnulusHardySpace.quadratureFunctionalCLM`
   (`L_m(f) = m⁻¹ ∑_{l=0}^{m-1} f(exp (2π i l / m + i α))`), exact Riesz kernel representation
   of `L_m - L`, and the sharp exponential quadrature error bounds
   `‖unitCircleMeanCLM hr0 hr1 f - quadratureFunctionalCLM hr0 hr1 m hm α f‖ ≤`
   `√(2 / (1 - r ^ (2 * m))) * r ^ m * ‖f‖` and `≤ √(2 / (1 - r ^ 2)) * r ^ m * ‖f‖`.
4. **Non-membership witnesses**:
   functions holomorphic on `openAnnulus r r⁻¹` failing the Hardy radial $L^2$ bound
   (`(z - r)⁻¹`), bounded functions failing holomorphy (`star`), and interior pole obstructions
   (`(z - w)⁻¹` for `w ∈ openAnnulus r r⁻¹`).

## References

* Oscar F. Bandtlow, Wolfram Just, Julia Slipantschuk, *EDMD for expanding circle maps and their
  complex perturbations*, arXiv:2308.01467 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Complex

namespace AnnulusHardySpace

/-! ### Section 1: Reproducing Kernel and Continuous Point Evaluation -/

section ReproducingKernelAndEval

private lemma summable_reproKernel_weight {r : ℝ} (hr0 : 0 < r)
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    Summable (fun k : ℤ ↦ ‖z‖ ^ (2 * k) / annulusWeight r k) := by
  rw [mem_openAnnulus] at hz
  have hz0 : 0 < ‖z‖ := hr0.trans hz.1
  set q : ℝ := max (r * ‖z‖) (r / ‖z‖)
  have hq0 : 0 < q := lt_max_of_lt_left (mul_pos hr0 hz0)
  have hrw : r * ‖z‖ < 1 := by
    have hmul : r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz.2 hr0
    rwa [mul_inv_cancel₀ hr0.ne'] at hmul
  have hq1 : q < 1 := max_lt hrw ((div_lt_one hz0).mpr hz.1)
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (zpow_nonneg hz0.le _)
    (annulusWeight_pos hr0 k).le) (fun k ↦ ?_) (summable_zpow_two_abs hq0.le hq1)
  have hinv : (annulusWeight r k)⁻¹ ≤ r ^ (2 * |k|) := by
    have hw := zpow_neg_two_abs_le_annulusWeight hr0 k
    rw [show (-2 * |k| : ℤ) = -(2 * |k|) by ring, zpow_neg] at hw
    exact inv_le_of_inv_le₀ (zpow_pos hr0 _) hw
  calc ‖z‖ ^ (2 * k) / annulusWeight r k
      = ‖z‖ ^ (2 * k) * (annulusWeight r k)⁻¹ := div_eq_mul_inv _ _
    _ ≤ ‖z‖ ^ (2 * k) * r ^ (2 * |k|) :=
        mul_le_mul_of_nonneg_left hinv (zpow_nonneg hz0.le _)
    _ = (r ^ |k| * ‖z‖ ^ k) ^ 2 := by
        rw [mul_comm (‖z‖ ^ (2 * k)), mul_pow, ← zpow_natCast (r ^ |k|) 2,
          ← zpow_natCast (‖z‖ ^ k) 2, ← zpow_mul, ← zpow_mul]
        congr 2 <;> push_cast <;> ring
    _ ≤ (q ^ |k|) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (zpow_nonneg hr0.le _) (zpow_nonneg hz0.le _))
          (zpow_abs_mul_zpow_le hr0 (le_max_left _ _) (le_max_right _ _) hz0 k) 2
    _ = q ^ (2 * |k|) := by
        rw [← zpow_natCast (q ^ |k|) 2, ← zpow_mul]; congr 1; push_cast; ring

/-- Weighted square-summability of the reproducing-kernel Laurent coefficients at
`z ∈ openAnnulus r r⁻¹` (`0 < r < 1`). -/
theorem summable_reproKernel_coeff {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1)
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    Summable (fun k : ℤ ↦
      ‖(annulusWeight r k : ℂ)⁻¹ * star (z ^ k)‖ ^ 2 * annulusWeight r k) := by
  refine (summable_reproKernel_weight hr0 hz).congr fun k ↦ ?_
  have hw := annulusWeight_pos hr0 k
  have hexp : (‖z‖ ^ k) ^ 2 = ‖z‖ ^ (2 * k) := by
    rw [← zpow_natCast (‖z‖ ^ k) 2, ← zpow_mul]; congr 1; push_cast; ring
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le, norm_star, norm_zpow,
    mul_pow, inv_pow, hexp]
  field_simp [hw.ne']

/-- The reproducing kernel `K_z ∈ AnnulusHardySpace r` at `z ∈ openAnnulus r r⁻¹` (`0 < r < 1`),
satisfying `⟪reproKernel hr0 hr1 z hz, f⟫_ℂ = f z`. -/
def reproKernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) (hz : z ∈ openAnnulus r r⁻¹) :
    AnnulusHardySpace r :=
  mkOfLaurentCoeff hr0 hr1 (fun k ↦ (annulusWeight r k : ℂ)⁻¹ * star (z ^ k))
    (summable_reproKernel_coeff hr0 hr1 hz)

/-- Definitional formula for `AnnulusHardySpace.reproKernel`. -/
theorem reproKernel_def {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ)
    (hz : z ∈ openAnnulus r r⁻¹) :
    reproKernel hr0 hr1 z hz =
      mkOfLaurentCoeff hr0 hr1 (fun k ↦ (annulusWeight r k : ℂ)⁻¹ * star (z ^ k))
        (summable_reproKernel_coeff hr0 hr1 hz) := by rfl

@[simp]
theorem laurentCoeff_reproKernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ)
    (hz : z ∈ openAnnulus r r⁻¹) (k : ℤ) :
    (reproKernel hr0 hr1 z hz).laurentCoeff k = (annulusWeight r k : ℂ)⁻¹ * star (z ^ k) :=
  laurentCoeff_mkOfLaurentCoeff hr0 hr1 _ _ k

/-- Reproducing-kernel property: `⟪reproKernel hr0 hr1 z hz, f⟫_ℂ = f z`. -/
@[simp]
theorem inner_reproKernel_left {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ)
    (hz : z ∈ openAnnulus r r⁻¹) (f : AnnulusHardySpace r) :
    ⟪reproKernel hr0 hr1 z hz, f⟫_ℂ = f z := by
  refine ((hasSum_inner hr0 hr1 (reproKernel hr0 hr1 z hz) f).congr_fun fun k ↦ ?_).unique
    (f.hasSum_laurent hr0 hr1 hz)
  have hw : (annulusWeight r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (annulusWeight_pos hr0 k).ne'
  rw [laurentCoeff_reproKernel, star_mul', star_inv₀, star_star, Complex.star_def,
    Complex.conj_ofReal]
  field_simp [hw]

/-- Squared norm of the reproducing kernel at `z ∈ openAnnulus r r⁻¹`. -/
theorem norm_sq_reproKernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ)
    (hz : z ∈ openAnnulus r r⁻¹) :
    ‖reproKernel hr0 hr1 z hz‖ ^ 2 = ∑' k : ℤ, ‖z‖ ^ (2 * k) / annulusWeight r k := by
  rw [norm_sq_eq_tsum hr0 hr1]
  refine tsum_congr fun k ↦ ?_
  have hw := annulusWeight_pos hr0 k
  rw [laurentCoeff_reproKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le,
    norm_star, norm_zpow, mul_pow, inv_pow]
  have hexp : (‖z‖ ^ k) ^ 2 = ‖z‖ ^ (2 * k) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  rw [hexp]
  field_simp [hw.ne']

/-- Continuous point evaluation functional `f ↦ f z` on `AnnulusHardySpace r` (`0 < r < 1`)
for `z ∈ openAnnulus r r⁻¹`. -/
def evalCLM {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) (hz : z ∈ openAnnulus r r⁻¹) :
    AnnulusHardySpace r →L[ℂ] ℂ :=
  innerSL ℂ (reproKernel hr0 hr1 z hz)

/-- Definitional formula for `AnnulusHardySpace.evalCLM`. -/
theorem evalCLM_def {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) (hz : z ∈ openAnnulus r r⁻¹) :
    evalCLM hr0 hr1 z hz = innerSL ℂ (reproKernel hr0 hr1 z hz) := by rfl

@[simp]
theorem evalCLM_apply {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ)
    (hz : z ∈ openAnnulus r r⁻¹) (f : AnnulusHardySpace r) :
    evalCLM hr0 hr1 z hz f = f z := by
  rw [evalCLM_def, innerSL_apply_apply, inner_reproKernel_left]

/-- Exact operator norm of `evalCLM hr0 hr1 z hz`:
`‖evalCLM hr0 hr1 z hz‖ = Real.sqrt (∑' k : ℤ, ‖z‖ ^ (2 * k) / annulusWeight r k)`. -/
theorem norm_evalCLM_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ)
    (hz : z ∈ openAnnulus r r⁻¹) :
    ‖evalCLM hr0 hr1 z hz‖ = Real.sqrt (∑' k : ℤ, ‖z‖ ^ (2 * k) / annulusWeight r k) := by
  rw [← norm_sq_reproKernel hr0 hr1 z hz, Real.sqrt_sq (norm_nonneg _), evalCLM_def,
    innerSL_apply_norm]

/-- Sharp point-evaluation bound in `AnnulusHardySpace r` (`0 < r < 1`). -/
theorem norm_apply_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r)
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    ‖f z‖ ≤ Real.sqrt (∑' k : ℤ, ‖z‖ ^ (2 * k) / annulusWeight r k) * ‖f‖ := by
  rw [← norm_evalCLM_eq hr0 hr1 z hz, ← evalCLM_apply hr0 hr1 z hz f]
  exact (evalCLM hr0 hr1 z hz).le_opNorm f

/-- Explicit geometric-series closed-form point-evaluation bound in `AnnulusHardySpace r`
(`0 < r < 1`) at `z ∈ openAnnulus r r⁻¹`:
`‖f z‖ ≤ Real.sqrt ((1 - (r * ‖z‖) ^ 2)⁻¹ + (r / ‖z‖) ^ 2 * (1 - (r / ‖z‖) ^ 2)⁻¹) * ‖f‖`. -/
theorem norm_apply_le_closedForm {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r)
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    ‖f z‖ ≤
      Real.sqrt ((1 - (r * ‖z‖) ^ 2)⁻¹ + (r / ‖z‖) ^ 2 * (1 - (r / ‖z‖) ^ 2)⁻¹) * ‖f‖ := by
  refine (norm_apply_le hr0 hr1 f hz).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg f)
  have hzm := mem_openAnnulus.mp hz
  have hz0 : 0 < ‖z‖ := hr0.trans hzm.1
  have ha1 : (r * ‖z‖) ^ 2 < 1 := by
    have hmul : r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hzm.2 hr0
    rw [mul_inv_cancel₀ hr0.ne'] at hmul
    nlinarith [mul_pos hr0 hz0]
  have hb1 : (r / ‖z‖) ^ 2 < 1 := by
    have : r / ‖z‖ < 1 := (div_lt_one hz0).mpr hzm.1
    nlinarith [div_pos hr0 hz0]
  have hs1 : HasSum (fun n : ℕ ↦ ((r * ‖z‖) ^ 2) ^ n) (1 - (r * ‖z‖) ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg _) ha1
  have hs2 : HasSum (fun n : ℕ ↦ (r / ‖z‖) ^ 2 * ((r / ‖z‖) ^ 2) ^ n)
      ((r / ‖z‖) ^ 2 * (1 - (r / ‖z‖) ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg _) hb1).mul_left _
  set M : ℤ → ℝ := fun k ↦
    if 0 ≤ k then (r * ‖z‖) ^ (2 * k.toNat) else (r / ‖z‖) ^ (2 * (-k).toNat)
  have hs_pos : HasSum (fun n : ℕ ↦ M (n : ℤ)) (1 - (r * ‖z‖) ^ 2)⁻¹ := by
    refine hs1.congr_fun fun n ↦ ?_
    simp [M, ← pow_mul, mul_comm 2 n]
  have hs_neg : HasSum (fun n : ℕ ↦ M (-((n : ℤ) + 1)))
      ((r / ‖z‖) ^ 2 * (1 - (r / ‖z‖) ^ 2)⁻¹) := by
    refine hs2.congr_fun fun n ↦ ?_
    have hneg : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
    have hto : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
    dsimp only [M]
    simp only [hneg, ↓reduceIte]
    rw [hto, pow_mul, pow_succ']
  have hM_sum : HasSum M
      ((1 - (r * ‖z‖) ^ 2)⁻¹ + (r / ‖z‖) ^ 2 * (1 - (r / ‖z‖) ^ 2)⁻¹) :=
    hs_pos.of_nat_of_neg_add_one hs_neg
  rw [← hM_sum.tsum_eq]
  refine (summable_reproKernel_weight hr0 hz).tsum_le_tsum (fun k ↦ ?_) hM_sum.summable
  have hinv : (annulusWeight r k)⁻¹ ≤ r ^ (2 * |k|) := by
    have hw := zpow_neg_two_abs_le_annulusWeight hr0 k
    rw [show (-2 * |k| : ℤ) = -(2 * |k|) by ring, zpow_neg] at hw
    exact inv_le_of_inv_le₀ (zpow_pos hr0 _) hw
  dsimp only [M]
  rcases le_or_gt 0 k with hk | hk
  · simp only [hk, ↓reduceIte]
    rw [abs_of_nonneg hk] at hinv
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.toNat_natCast, div_eq_mul_inv]
    calc ‖z‖ ^ (2 * (n : ℤ)) * (annulusWeight r n)⁻¹
        ≤ ‖z‖ ^ (2 * (n : ℤ)) * r ^ (2 * (n : ℤ)) :=
          mul_le_mul_of_nonneg_left hinv (zpow_nonneg hz0.le _)
      _ = (r * ‖z‖) ^ (2 * n) := by
          rw [show (2 * (n : ℤ) : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
            zpow_natCast, ← mul_pow, mul_comm r]
  · have hnot : ¬ (0 : ℤ) ≤ k := not_le.mpr hk
    simp only [hnot, ↓reduceIte]
    rw [abs_of_neg hk] at hinv
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkn : k = -(n : ℤ) := by omega
    rw [hkn, neg_neg] at hinv ⊢
    rw [Int.toNat_natCast, div_eq_mul_inv]
    calc ‖z‖ ^ (2 * -(n : ℤ)) * (annulusWeight r (-(n : ℤ)))⁻¹
        ≤ ‖z‖ ^ (2 * -(n : ℤ)) * r ^ (2 * (n : ℤ)) :=
          mul_le_mul_of_nonneg_left hinv (zpow_nonneg hz0.le _)
      _ = (r / ‖z‖) ^ (2 * n) := by
          rw [show (2 * -(n : ℤ) : ℤ) = -((2 * n : ℕ) : ℤ) by push_cast; ring,
            show (2 * (n : ℤ) : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, zpow_natCast, div_pow, div_eq_mul_inv, mul_comm (r ^ (2 * n))]

end ReproducingKernelAndEval

/-! ### Section 2: Continuous Boundary Realization on $\overline{A_r}$ -/

section ContinuousBoundaryRealization

/-- Construct an element of `AnnulusHardySpace r` (`0 < r < 1`) from a function continuous on
`closedAnnulus r r⁻¹` and holomorphic on `openAnnulus r r⁻¹`. -/
def mkOfContinuousOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hc : ContinuousOn f (closedAnnulus r r⁻¹))
    (hd : DifferentiableOn ℂ f (openAnnulus r r⁻¹)) : AnnulusHardySpace r :=
  have hcomp : IsCompact (closedAnnulus r r⁻¹) := isCompact_closedAnnulus r r⁻¹
  let C : ℝ := sSup ((fun z : ℂ ↦ ‖f z‖) '' closedAnnulus r r⁻¹)
  have hbdd : ∀ z ∈ closedAnnulus r r⁻¹, ‖f z‖ ≤ C := fun z hz ↦
    le_csSup (hcomp.image_of_continuousOn hc.norm).bddAbove ⟨z, hz, rfl⟩
  mkOfDifferentiableOn r f hd ⟨2 * C ^ 2, fun ρ hρ ↦ by
    have hρ0 : 0 < ρ := hr0.trans hρ.1
    have hρ_inv := inv_mem_Ioo_of_mem_Ioc hr0 hr1 hρ
    have hmean : ∀ R : ℝ, 0 < R → r < R → R < r⁻¹ → radialSqMean f R ≤ C ^ 2 :=
        fun R hR0 hR1 hR2 ↦ by
      rw [radialSqMean_eq_circleAverage]
      refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz ↦ ?_
      · refine ((hc.mono ?_).norm.pow 2).circleIntegrable hR0.le
        exact (sphere_subset_openAnnulus_symm hR1 hR2).trans
          (openAnnulus_symm_subset_closedAnnulus r)
      · rw [abs_of_pos hR0] at hz
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hbdd z (openAnnulus_symm_subset_closedAnnulus r
            (sphere_subset_openAnnulus_symm hR1 hR2 hz))) 2
    linarith [hmean ρ hρ0 hρ.1 (hρ.2.trans_lt ((one_lt_inv₀ hr0).mpr hr1)),
      hmean ρ⁻¹ (inv_pos.mpr hρ0) hρ_inv.1 hρ_inv.2]⟩

@[simp, grind =]
theorem mkOfContinuousOn_apply_of_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hc : ContinuousOn f (closedAnnulus r r⁻¹)) (hd : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    mkOfContinuousOn hr0 hr1 f hc hd z = f z := by
  rw [mkOfContinuousOn, mkOfDifferentiableOn_apply_of_mem r f hd _ hz]

@[grind =]
theorem mkOfContinuousOn_apply_of_notMem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hc : ContinuousOn f (closedAnnulus r r⁻¹)) (hd : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    {z : ℂ} (hz : z ∉ openAnnulus r r⁻¹) :
    mkOfContinuousOn hr0 hr1 f hc hd z = 0 := by
  rw [mkOfContinuousOn, mkOfDifferentiableOn_apply_of_notMem r f hd _ hz]

/-- Exact boundary $L^2$ norm formula for `mkOfContinuousOn`:
`‖mkOfContinuousOn hr0 hr1 f hc hd‖ ^ 2 = radialSqMean f r + radialSqMean f r⁻¹`. -/
theorem norm_sq_mkOfContinuousOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hc : ContinuousOn f (closedAnnulus r r⁻¹)) (hd : DifferentiableOn ℂ f (openAnnulus r r⁻¹)) :
    ‖mkOfContinuousOn hr0 hr1 f hc hd‖ ^ 2 = radialSqMean f r + radialSqMean f r⁻¹ := by
  set F := mkOfContinuousOn hr0 hr1 f hc hd
  have ht1 : Tendsto (fun ρ ↦ radialSqMean f ρ + radialSqMean f ρ⁻¹) (𝓝[>] r) (𝓝 (‖F‖ ^ 2)) := by
    refine (tendsto_radialSqMean_add_inv hr0 hr1 F).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr1] with ρ hρ
    exact radialSqMean_add_inv_congr_openAnnulus hr0 hr1 hρ
      fun _ hz ↦ mkOfContinuousOn_apply_of_mem hr0 hr1 f hc hd hz
  have havg_cont : ContinuousOn (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0) (Set.Icc r r⁻¹) :=
    Real.ContinuousOn.circleAverage
      ((hc.norm.pow 2).mono fun z hz ↦ by
        rw [Set.mem_ofPred_eq, sub_zero] at hz
        exact mem_closedAnnulus.mpr hz)
      fun ρ hρ ↦ hr0.le.trans hρ.1
  have hinv_cont : ContinuousOn (fun ρ : ℝ ↦ ρ⁻¹) (Set.Icc r r⁻¹) :=
    continuousOn_inv₀.mono fun ρ hρ ↦ (hr0.trans_le hρ.1).ne'
  have htot_cont : ContinuousOn (fun ρ ↦ radialSqMean f ρ + radialSqMean f ρ⁻¹)
      (Set.Icc r r⁻¹) := by
    simp_rw [radialSqMean_eq_circleAverage]
    exact havg_cont.add (havg_cont.comp hinv_cont fun ρ hρ ↦ inv_mem_Icc_of_mem_Icc hr0 hρ)
  have hwithin := (htot_cont r ⟨le_rfl, hr1.le.trans ((one_lt_inv₀ hr0).mpr hr1).le⟩).tendsto
  have ht2 : Tendsto (fun ρ ↦ radialSqMean f ρ + radialSqMean f ρ⁻¹) (𝓝[>] r)
      (𝓝 (radialSqMean f r + radialSqMean f r⁻¹)) :=
    hwithin.mono_left ((nhdsWithin_Ioo_eq_nhdsGT
      (hr1.trans ((one_lt_inv₀ hr0).mpr hr1))) ▸ nhdsWithin_mono r Ioo_subset_Icc_self)
  exact tendsto_nhds_unique ht1 ht2

/-- Boundary supremum norm bound for `mkOfContinuousOn`:
if `‖f z‖ ≤ M_in` on `|z| = r` and `‖f z‖ ≤ M_out` on `|z| = r⁻¹`, then
`‖mkOfContinuousOn hr0 hr1 f hc hd‖ ^ 2 ≤ M_in ^ 2 + M_out ^ 2`. -/
theorem norm_sq_mkOfContinuousOn_le {r M_in M_out : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hc : ContinuousOn f (closedAnnulus r r⁻¹))
    (hd : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hMin0 : 0 ≤ M_in) (hMout0 : 0 ≤ M_out)
    (hin : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M_in)
    (hout : ∀ z ∈ sphere (0 : ℂ) r⁻¹, ‖f z‖ ≤ M_out) :
    ‖mkOfContinuousOn hr0 hr1 f hc hd‖ ^ 2 ≤ M_in ^ 2 + M_out ^ 2 := by
  rw [norm_sq_mkOfContinuousOn hr0 hr1 f hc hd, radialSqMean_eq_circleAverage,
    radialSqMean_eq_circleAverage]
  have hle : ∀ {R M : ℝ}, 0 < R → R ∈ Set.Icc r r⁻¹ → 0 ≤ M →
      (∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) →
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 R ≤ M ^ 2 := fun {R M} hR0 hR hM0 hbd ↦ by
    refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz ↦ ?_
    · refine ((hc.mono ?_).norm.pow 2).circleIntegrable hR0.le
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      exact mem_closedAnnulus.mpr ⟨hw.symm ▸ hR.1, hw.symm ▸ hR.2⟩
    · rw [abs_of_pos hR0] at hz
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd z hz) 2
  have h1 := hle hr0 ⟨le_rfl, hr1.le.trans ((one_lt_inv₀ hr0).mpr hr1).le⟩ hMin0 hin
  have h2 := hle (inv_pos.mpr hr0) ⟨hr1.le.trans ((one_lt_inv₀ hr0).mpr hr1).le, le_rfl⟩
    hMout0 hout
  linarith

private lemma radialInnerProd_polarization (f g : ℂ → ℂ) {r ρ : ℝ} (hr0 : 0 < r)
    (hρ : ρ ∈ Set.Icc r r⁻¹)
    (hf : ContinuousOn f (closedAnnulus r r⁻¹))
    (hg : ContinuousOn g (closedAnnulus r r⁻¹)) :
    radialInnerProd f g ρ =
      (((radialSqMean (f + g) ρ - radialSqMean (f - g) ρ : ℝ) : ℂ) +
        Complex.I * ((radialSqMean (f - Complex.I • g) ρ -
          radialSqMean (f + Complex.I • g) ρ : ℝ) : ℂ)) / 4 := by
  have hρ0 : 0 < ρ := hr0.trans_le hρ.1
  have hint : ∀ h : ℂ → ℂ, ContinuousOn h (closedAnnulus r r⁻¹) →
      IntervalIntegrable (fun θ ↦ ‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
        volume 0 (2 * Real.pi) := fun h hh ↦ by
    refine ContinuousOn.intervalIntegrable ((hh.comp (by fun_prop) fun θ _ ↦ ?_).norm.pow 2)
    refine mem_closedAnnulus.mpr ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hρ
  have hpt : ∀ θ : ℝ,
      star (f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (((‖(f + g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 -
          ‖(f - g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖(f - Complex.I • g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 -
          ‖(f + Complex.I • g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)) / 4 :=
    fun θ ↦ by
      set u := f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      set v := g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      change star u * v = (((‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖u - Complex.I * v‖ ^ 2 - ‖u + Complex.I * v‖ ^ 2 : ℝ) : ℂ)) / 4
      simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.normSq_add,
        Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.mul_re]
      rw [Complex.ext_iff]
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      constructor <;> ring
  rw [radialInnerProd_def, intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_div]
  have h1 := hint (f + g) (hf.add hg)
  have h2 := hint (f - g) (hf.sub hg)
  have h3 := hint (f - Complex.I • g) (hf.sub (hg.const_smul Complex.I))
  have h4 := hint (f + Complex.I • g) (hf.add (hg.const_smul Complex.I))
  have hcont : ∀ h : ℂ → ℂ, ContinuousOn h (closedAnnulus r r⁻¹) →
      ContinuousOn (fun θ : ℝ ↦
        ((‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)) (uIcc 0 (2 * Real.pi)) :=
    fun h hh ↦ Complex.continuous_ofReal.comp_continuousOn
      ((hh.comp (by fun_prop) fun θ _ ↦ by
        refine mem_closedAnnulus.mpr ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I,
          mul_one]
        exact hρ).norm.pow 2)
  have h12 : IntervalIntegrable (fun θ ↦
      ((‖(f + g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) -
        ((‖(f - g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    ((hcont (f + g) (hf.add hg)).sub (hcont (f - g) (hf.sub hg))).intervalIntegrable
  have h34 : IntervalIntegrable (fun θ ↦
      ((‖(f - Complex.I • g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) -
        ((‖(f + Complex.I • g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    ((hcont (f - Complex.I • g) (hf.sub (hg.const_smul Complex.I))).sub
      (hcont (f + Complex.I • g) (hf.add (hg.const_smul Complex.I)))).intervalIntegrable
  have h12' : IntervalIntegrable (fun θ ↦
      ((‖(f + g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 -
        ‖(f - g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := by
    simpa only [Complex.ofReal_sub] using h12
  have h34' : IntervalIntegrable (fun θ ↦
      ((‖(f - Complex.I • g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 -
        ‖(f + Complex.I • g) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := by
    simpa only [Complex.ofReal_sub] using h34
  rw [intervalIntegral.integral_add h12' (h34'.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_sub h3 h4]
  simp only [radialSqMean_def]
  push_cast
  ring

private lemma mkOfContinuousOn_add {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f g : ℂ → ℂ}
    (hfc : ContinuousOn f (closedAnnulus r r⁻¹)) (hfd : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hgc : ContinuousOn g (closedAnnulus r r⁻¹)) (hgd : DifferentiableOn ℂ g (openAnnulus r r⁻¹)) :
    mkOfContinuousOn hr0 hr1 f hfc hfd + mkOfContinuousOn hr0 hr1 g hgc hgd =
      mkOfContinuousOn hr0 hr1 (f + g) (hfc.add hgc) (hfd.add hgd) := by
  ext z hz; simp [hz]

private lemma mkOfContinuousOn_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f g : ℂ → ℂ}
    (hfc : ContinuousOn f (closedAnnulus r r⁻¹)) (hfd : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hgc : ContinuousOn g (closedAnnulus r r⁻¹)) (hgd : DifferentiableOn ℂ g (openAnnulus r r⁻¹)) :
    mkOfContinuousOn hr0 hr1 f hfc hfd - mkOfContinuousOn hr0 hr1 g hgc hgd =
      mkOfContinuousOn hr0 hr1 (f - g) (hfc.sub hgc) (hfd.sub hgd) := by
  ext z hz; simp [hz]

private lemma mkOfContinuousOn_smul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (c : ℂ) {f : ℂ → ℂ}
    (hfc : ContinuousOn f (closedAnnulus r r⁻¹)) (hfd : DifferentiableOn ℂ f (openAnnulus r r⁻¹)) :
    c • mkOfContinuousOn hr0 hr1 f hfc hfd =
      mkOfContinuousOn hr0 hr1 (c • f) (hfc.const_smul c) (hfd.const_smul c) := by
  ext z hz; simp [hz]

/-- Exact boundary $L^2$ inner-product formula for `mkOfContinuousOn`. -/
theorem inner_mkOfContinuousOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f g : ℂ → ℂ}
    (hfc : ContinuousOn f (closedAnnulus r r⁻¹)) (hfd : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hgc : ContinuousOn g (closedAnnulus r r⁻¹)) (hgd : DifferentiableOn ℂ g (openAnnulus r r⁻¹)) :
    ⟪mkOfContinuousOn hr0 hr1 f hfc hfd, mkOfContinuousOn hr0 hr1 g hgc hgd⟫_ℂ =
      radialInnerProd f g r + radialInnerProd f g r⁻¹ := by
  set u := mkOfContinuousOn hr0 hr1 f hfc hfd
  set v := mkOfContinuousOn hr0 hr1 g hgc hgd
  rw [← Complex.re_add_im ⟪u, v⟫_ℂ]
  change ((RCLike.re ⟪u, v⟫_ℂ : ℝ) : ℂ) + ((RCLike.im ⟪u, v⟫_ℂ : ℝ) : ℂ) * Complex.I = _
  rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
    im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four]
  have hu1 : u + v = mkOfContinuousOn hr0 hr1 (f + g) (hfc.add hgc) (hfd.add hgd) :=
    mkOfContinuousOn_add hr0 hr1 hfc hfd hgc hgd
  have hu2 : u - v = mkOfContinuousOn hr0 hr1 (f - g) (hfc.sub hgc) (hfd.sub hgd) :=
    mkOfContinuousOn_sub hr0 hr1 hfc hfd hgc hgd
  have hu3 : u - (RCLike.I : ℂ) • v =
      mkOfContinuousOn hr0 hr1 (f - Complex.I • g) (hfc.sub (hgc.const_smul Complex.I))
        (hfd.sub (hgd.const_smul Complex.I)) := by
    change u - Complex.I • v = _
    rw [mkOfContinuousOn_smul, mkOfContinuousOn_sub]
  have hu4 : u + (RCLike.I : ℂ) • v =
      mkOfContinuousOn hr0 hr1 (f + Complex.I • g) (hfc.add (hgc.const_smul Complex.I))
        (hfd.add (hgd.const_smul Complex.I)) := by
    change u + Complex.I • v = _
    rw [mkOfContinuousOn_smul, mkOfContinuousOn_add]
  have hIcc1 : r ∈ Set.Icc r r⁻¹ := ⟨le_rfl, hr1.le.trans ((one_lt_inv₀ hr0).mpr hr1).le⟩
  have hIcc2 : r⁻¹ ∈ Set.Icc r r⁻¹ := ⟨hr1.le.trans ((one_lt_inv₀ hr0).mpr hr1).le, le_rfl⟩
  simp_rw [← sq]
  rw [hu1, hu2, hu3, hu4,
    norm_sq_mkOfContinuousOn hr0 hr1 (f + g), norm_sq_mkOfContinuousOn hr0 hr1 (f - g),
    norm_sq_mkOfContinuousOn hr0 hr1 (f - Complex.I • g),
    norm_sq_mkOfContinuousOn hr0 hr1 (f + Complex.I • g),
    radialInnerProd_polarization f g hr0 hIcc1 hfc hgc,
    radialInnerProd_polarization f g hr0 hIcc2 hfc hgc]
  push_cast
  ring

/-- Any function analytic on a neighborhood of `closedAnnulus r r⁻¹` (`AnalyticOnNhd`) embeds
canonically into `AnnulusHardySpace r`. -/
def mkOfAnalyticOnClosedAnnulus {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹)) : AnnulusHardySpace r :=
  mkOfContinuousOn hr0 hr1 f hf.continuousOn
    (hf.differentiableOn.mono (openAnnulus_symm_subset_closedAnnulus r))

/-- Definitional formula for `AnnulusHardySpace.mkOfAnalyticOnClosedAnnulus`. -/
theorem mkOfAnalyticOnClosedAnnulus_def {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹)) :
    mkOfAnalyticOnClosedAnnulus hr0 hr1 f hf =
      mkOfContinuousOn hr0 hr1 f hf.continuousOn
        (hf.differentiableOn.mono (openAnnulus_symm_subset_closedAnnulus r)) := by rfl

/-- Identification of `mkOfAnalyticOnClosedAnnulus` with `mkOfContinuousOn`. -/
theorem mkOfAnalyticOnClosedAnnulus_eq_mkOfContinuousOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹)) :
    mkOfAnalyticOnClosedAnnulus hr0 hr1 f hf =
      mkOfContinuousOn hr0 hr1 f hf.continuousOn
        (hf.differentiableOn.mono (openAnnulus_symm_subset_closedAnnulus r)) := by rfl

@[simp, grind =]
theorem mkOfAnalyticOnClosedAnnulus_apply_of_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹)) {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    mkOfAnalyticOnClosedAnnulus hr0 hr1 f hf z = f z :=
  mkOfContinuousOn_apply_of_mem hr0 hr1 f _ _ hz

@[grind =]
theorem mkOfAnalyticOnClosedAnnulus_apply_of_notMem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹))
    {z : ℂ} (hz : z ∉ openAnnulus r r⁻¹) :
    mkOfAnalyticOnClosedAnnulus hr0 hr1 f hf z = 0 :=
  mkOfContinuousOn_apply_of_notMem hr0 hr1 f _ _ hz

/-- Exact boundary $L^2$ norm formula for `mkOfAnalyticOnClosedAnnulus`. -/
theorem norm_sq_mkOfAnalyticOnClosedAnnulus {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹)) :
    ‖mkOfAnalyticOnClosedAnnulus hr0 hr1 f hf‖ ^ 2 = radialSqMean f r + radialSqMean f r⁻¹ :=
  norm_sq_mkOfContinuousOn hr0 hr1 f hf.continuousOn
    (hf.differentiableOn.mono (openAnnulus_symm_subset_closedAnnulus r))

/-- Boundary supremum norm bound for `mkOfAnalyticOnClosedAnnulus`:
if `‖f z‖ ≤ M_in` on `|z| = r` and `‖f z‖ ≤ M_out` on `|z| = r⁻¹`, then
`‖mkOfAnalyticOnClosedAnnulus hr0 hr1 f hf‖ ^ 2 ≤ M_in ^ 2 + M_out ^ 2`. -/
theorem norm_sq_mkOfAnalyticOnClosedAnnulus_le {r M_in M_out : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedAnnulus r r⁻¹))
    (hMin0 : 0 ≤ M_in) (hMout0 : 0 ≤ M_out)
    (hin : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M_in)
    (hout : ∀ z ∈ sphere (0 : ℂ) r⁻¹, ‖f z‖ ≤ M_out) :
    ‖mkOfAnalyticOnClosedAnnulus hr0 hr1 f hf‖ ^ 2 ≤ M_in ^ 2 + M_out ^ 2 :=
  norm_sq_mkOfContinuousOn_le hr0 hr1 hf.continuousOn
    (hf.differentiableOn.mono (openAnnulus_symm_subset_closedAnnulus r))
    hMin0 hMout0 hin hout

end ContinuousBoundaryRealization

/-! ### Section 3: Unit-Circle Mean and Exponential Trapezoidal Quadrature -/

section UnitCircleMeanAndQuadrature

/-- The unit-circle integration functional
`L(f) = (2 * π)⁻¹ * ∫ θ in 0..2π, f (exp (θ * I))` as a continuous linear functional on
`AnnulusHardySpace r` (`0 < r < 1`). -/
def unitCircleMeanCLM {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AnnulusHardySpace r →L[ℂ] ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • innerSL ℂ (onb hr0 hr1 0)

/-- Definitional formula for `AnnulusHardySpace.unitCircleMeanCLM`. -/
theorem unitCircleMeanCLM_def {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    unitCircleMeanCLM hr0 hr1 = ((Real.sqrt 2 : ℂ)⁻¹) • innerSL ℂ (onb hr0 hr1 0) := by rfl

/-- `unitCircleMeanCLM` extracts the zeroth Laurent coefficient `f.laurentCoeff 0`. -/
@[simp]
theorem unitCircleMeanCLM_eq_laurentCoeff_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    unitCircleMeanCLM hr0 hr1 f = f.laurentCoeff 0 := by
  rw [unitCircleMeanCLM_def, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_onb_left hr0 hr1 0 f, annulusWeight_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)), one_mul]

/-- `unitCircleMeanCLM hr0 hr1 f = (Real.sqrt 2)⁻¹ * ⟪onb hr0 hr1 0, f⟫_ℂ`. -/
theorem unitCircleMeanCLM_eq_inner_onb_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    unitCircleMeanCLM hr0 hr1 f = ((Real.sqrt 2 : ℂ)⁻¹) * ⟪onb hr0 hr1 0, f⟫_ℂ := by rfl

/-- Integral representation of `unitCircleMeanCLM`:
`unitCircleMeanCLM hr0 hr1 f = (2 * π)⁻¹ * ∫ θ in 0..2π, f (exp (θ * I))`. -/
theorem unitCircleMeanCLM_apply {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    unitCircleMeanCLM hr0 hr1 f =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [unitCircleMeanCLM_eq_laurentCoeff_zero, laurentCoeff_def, TauCeti.circleLaurentCoeff_def]
  simp only [neg_zero, zero_sub, sub_zero, zpow_neg, zpow_one, smul_eq_mul, circleIntegral,
    circleMap_zero, deriv_circleMap, Complex.ofReal_one, one_mul]
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
        ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I)))) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp]
  rw [h1]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [h2pi, Complex.I_ne_zero]

/-- Operator norm of `unitCircleMeanCLM`: `‖unitCircleMeanCLM hr0 hr1‖ = (Real.sqrt 2)⁻¹`. -/
theorem norm_unitCircleMeanCLM {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖unitCircleMeanCLM hr0 hr1‖ = (Real.sqrt 2)⁻¹ := by
  rw [unitCircleMeanCLM_def, norm_smul, innerSL_apply_norm, (onb hr0 hr1).orthonormal.1 0,
    mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Quadrature node `exp ((2 * π * l / m + α) * I)` on the unit circle. -/
@[expose] def quadNode (m : ℕ) (α : ℝ) (l : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (l : ℝ) / (m : ℝ) + α : ℝ) : ℂ) * Complex.I)

/-- Every quadrature node `quadNode m α l` lies in `openAnnulus r r⁻¹` when `0 < r < 1`. -/
theorem quadNode_mem_openAnnulus {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (m : ℕ) (α : ℝ) (l : ℕ) : quadNode m α l ∈ openAnnulus r r⁻¹ := by
  rw [mem_openAnnulus, quadNode, Complex.norm_exp_ofReal_mul_I]
  exact ⟨hr1, (one_lt_inv₀ hr0).mpr hr1⟩

/-- Discrete `m`-point trapezoidal quadrature functional on the unit circle with phase offset `α`:
`L_{m, α}(f) = m⁻¹ * ∑ l ∈ Finset.range m, f (exp ((2 * π * l / m + α) * I))`. -/
def quadratureFunctionalCLM {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (_hm : 0 < m)
    (α : ℝ) : AnnulusHardySpace r →L[ℂ] ℂ :=
  ((m : ℂ)⁻¹) • ∑ l ∈ Finset.range m,
    evalCLM hr0 hr1 (quadNode m α l) (quadNode_mem_openAnnulus hr0 hr1 m α l)

/-- Definitional formula for `AnnulusHardySpace.quadratureFunctionalCLM`. -/
theorem quadratureFunctionalCLM_def {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (hm : 0 < m)
    (α : ℝ) :
    quadratureFunctionalCLM hr0 hr1 m hm α =
      ((m : ℂ)⁻¹) • ∑ l ∈ Finset.range m,
        evalCLM hr0 hr1 (Complex.exp (((2 * Real.pi * (l : ℝ) / (m : ℝ) + α : ℝ) : ℂ) *
          Complex.I)) (quadNode_mem_openAnnulus hr0 hr1 m α l) := by rfl

@[simp]
theorem quadratureFunctionalCLM_apply {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (hm : 0 < m)
    (α : ℝ) (f : AnnulusHardySpace r) :
    quadratureFunctionalCLM hr0 hr1 m hm α f =
      (m : ℂ)⁻¹ * ∑ l ∈ Finset.range m,
        f (Complex.exp (((2 * Real.pi * (l : ℝ) / (m : ℝ) + α : ℝ) : ℂ) * Complex.I)) := by
  simp only [quadratureFunctionalCLM_def, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact evalCLM_apply hr0 hr1 _ _ f

private lemma quadNode_zpow (m : ℕ) (α : ℝ) (l : ℕ) (k : ℤ) :
    (quadNode m α l) ^ k =
      Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I) *
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) ^ l := by
  rw [quadNode, ← exp_intCast_mul, ← exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma quadNode_ortho_sum {m : ℕ} (hm : 0 < m) (α : ℝ) (k : ℤ) :
    (m : ℂ)⁻¹ * ∑ l ∈ Finset.range m, (quadNode m α l) ^ k =
      if (m : ℤ) ∣ k then Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I) else 0 := by
  simp_rw [quadNode_zpow m α _ k, ← Finset.mul_sum]
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hw1 : w = 1 := by
      dsimp only [w]
      have harg : 2 * Real.pi * Complex.I * (((m : ℤ) * q : ℤ) : ℂ) / (m : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [hw1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_left_comm, inv_mul_cancel₀ hmC, mul_one]
  · have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨q, hq⟩ := hw1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have hq' : (k : ℂ) / (m : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (m : ℂ))
            = 2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hkq : (k : ℂ) = ((q * (m : ℤ) : ℤ) : ℂ) := by
        push_cast; exact (div_eq_iff hmC).mp hq'
      have hkqZ : k = q * (m : ℤ) := Int.cast_injective hkq
      exact hdiv ⟨q, by rw [hkqZ, mul_comm]⟩
    have hwm : w ^ m = 1 := by
      dsimp only [w]
      rw [← exp_natCast_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := mul_geom_sum w m
    rw [hwm, sub_self] at hgeom
    have hsum0 : ∑ l ∈ Finset.range m, w ^ l = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)
    simp [hsum0]

private lemma summable_quadErr_coeff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (_hm : 0 < m)
    (α : ℝ) :
    Summable (fun k : ℤ ↦
      ‖if k ≠ 0 ∧ (m : ℤ) ∣ k then
        (annulusWeight r k : ℂ)⁻¹ * star (Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I))
      else 0‖ ^ 2 * annulusWeight r k) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _)
    (annulusWeight_pos hr0 k).le) (fun k ↦ ?_) (summable_zpow_two_abs hr0.le hr1)
  split_ifs with hk
  · have hpos := annulusWeight_pos hr0 k
    have hexp : ‖star (Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I))‖ = 1 := by
      rw [norm_star, show ((k : ℤ) : ℂ) * (α : ℂ) * Complex.I = (((k : ℝ) * α : ℝ) : ℂ) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, hexp, mul_one,
      inv_pow]
    have hlhs : (annulusWeight r k ^ 2)⁻¹ * annulusWeight r k = (annulusWeight r k)⁻¹ := by
      field_simp [hpos.ne']
    rw [hlhs]
    have hw := zpow_neg_two_abs_le_annulusWeight hr0 k
    rw [show (-2 * |k| : ℤ) = -(2 * |k|) by ring, zpow_neg] at hw
    exact inv_le_of_inv_le₀ (zpow_pos hr0 _) hw
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact zpow_nonneg hr0.le _

private def quadErrKernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (hm : 0 < m) (α : ℝ) :
    AnnulusHardySpace r :=
  mkOfLaurentCoeff hr0 hr1
    (fun k ↦ if k ≠ 0 ∧ (m : ℤ) ∣ k then
      (annulusWeight r k : ℂ)⁻¹ * star (Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I))
    else 0)
    (summable_quadErr_coeff hr0 hr1 m hm α)

private lemma inner_quadErrKernel_left {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (hm : 0 < m)
    (α : ℝ) (f : AnnulusHardySpace r) :
    ⟪quadErrKernel hr0 hr1 m hm α, f⟫_ℂ =
      quadratureFunctionalCLM hr0 hr1 m hm α f - unitCircleMeanCLM hr0 hr1 f := by
  have hsum_quad :
      HasSum (fun k : ℤ ↦
        f.laurentCoeff k *
          (if (m : ℤ) ∣ k then Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I) else 0))
        (quadratureFunctionalCLM hr0 hr1 m hm α f) := by
    have hnodes : ∀ l ∈ Finset.range m,
        HasSum (fun k : ℤ ↦ f.laurentCoeff k * (quadNode m α l) ^ k) (f (quadNode m α l)) :=
      fun l _ ↦ f.hasSum_laurent hr0 hr1 (quadNode_mem_openAnnulus hr0 hr1 m α l)
    have hsum := (hasSum_sum hnodes).const_smul (m : ℂ)⁻¹
    simpa only [quadratureFunctionalCLM_apply, smul_eq_mul, quadNode] using
      hsum.congr_fun fun k ↦ by
        rw [smul_eq_mul, ← Finset.mul_sum, mul_left_comm, quadNode_ortho_sum hm α k]
  have h0 : HasSum (fun k : ℤ ↦ if k = 0 then f.laurentCoeff 0 else 0)
      (unitCircleMeanCLM hr0 hr1 f) := by
    rw [unitCircleMeanCLM_eq_laurentCoeff_zero]
    exact hasSum_ite_eq 0 (f.laurentCoeff 0)
  have hdiff := hsum_quad.sub h0
  refine ((hasSum_inner hr0 hr1 (quadErrKernel hr0 hr1 m hm α) f).congr_fun fun k ↦ ?_).unique
    hdiff
  rw [quadErrKernel, laurentCoeff_mkOfLaurentCoeff]
  have hw : (annulusWeight r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (annulusWeight_pos hr0 k).ne'
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hdiv : (m : ℤ) ∣ k
    · simp only [ne_eq, hk0, not_false_eq_true, hdiv, and_self, ↓reduceIte, sub_zero,
        Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply]
      field_simp [hw]
    · simp [hk0, hdiv]

private lemma norm_sq_quadErrKernel_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) (hm : 0 < m)
    (α : ℝ) :
    ‖quadErrKernel hr0 hr1 m hm α‖ ^ 2 ≤ 2 / (1 - r ^ (2 * m)) * (r ^ m) ^ 2 := by
  rw [norm_sq_eq_tsum hr0 hr1, quadErrKernel]
  simp_rw [laurentCoeff_mkOfLaurentCoeff]
  have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  have hinj : Function.Injective (fun j : ℤ ↦ j * (m : ℤ)) := fun a b h ↦
    mul_right_cancel₀ hm_ne h
  have hq : r ^ (2 * m) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
  have hgeom : HasSum (fun n : ℕ ↦ (r ^ (2 * m)) ^ (n + 1))
      (r ^ (2 * m) * (1 - r ^ (2 * m))⁻¹) := by
    have hs := (hasSum_geometric_of_lt_one (pow_nonneg hr0.le _) hq).mul_left (r ^ (2 * m))
    exact hs.congr_fun fun n ↦ (pow_succ' (r ^ (2 * m)) n)
  set G : ℤ → ℝ := fun j ↦ if j = 0 then 0 else (r ^ (2 * m)) ^ j.natAbs
  have hpos : HasSum (fun n : ℕ ↦ G ((n : ℤ) + 1)) (r ^ (2 * m) * (1 - r ^ (2 * m))⁻¹) := by
    refine hgeom.congr_fun fun n ↦ ?_
    have hne : (n : ℤ) + 1 ≠ 0 := by omega
    have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    dsimp only [G]
    simp only [hne, ↓reduceIte, habs]
  have hneg : HasSum (fun n : ℕ ↦ G (-((n : ℤ) + 1))) (r ^ (2 * m) * (1 - r ^ (2 * m))⁻¹) := by
    refine hgeom.congr_fun fun n ↦ ?_
    have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    dsimp only [G]
    simp only [hne, ↓reduceIte, habs]
  have hG_sum : HasSum G (2 / (1 - r ^ (2 * m)) * (r ^ m) ^ 2) := by
    have hsum := hpos.of_add_one_of_neg_add_one hneg
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, add_zero] at hsum
    convert hsum using 1
    rw [show (r ^ m) ^ 2 = r ^ (2 * m) by rw [← pow_mul, mul_comm m 2]]
    ring
  rw [← hG_sum.tsum_eq]
  set f : ℤ → ℝ := fun k ↦
    ‖if k ≠ 0 ∧ (m : ℤ) ∣ k then
      (annulusWeight r k : ℂ)⁻¹ * star (Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I))
    else 0‖ ^ 2 * annulusWeight r k
  have hf_eq : ∑' k : ℤ, f k = ∑' j : ℤ, f (j * (m : ℤ)) := by
    refine (hinj.tsum_eq fun k hk ↦ ?_).symm
    rw [Function.mem_support, ne_eq] at hk
    by_contra hnr
    apply hk
    have hndiv : ¬ (m : ℤ) ∣ k := fun ⟨q, hq⟩ ↦ hnr ⟨q, by rw [hq, mul_comm]⟩
    simp [f, hndiv]
  rw [show (∑' k : ℤ,
      ‖if k ≠ 0 ∧ (m : ℤ) ∣ k then
        (annulusWeight r k : ℂ)⁻¹ * star (Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I))
      else 0‖ ^ 2 * annulusWeight r k) = ∑' k : ℤ, f k from rfl, hf_eq]
  have hf_sum : Summable (fun j : ℤ ↦ f (j * (m : ℤ))) :=
    (summable_quadErr_coeff hr0 hr1 m hm α).comp_injective hinj
  refine hf_sum.tsum_le_tsum (fun j ↦ ?_) hG_sum.summable
  dsimp only [G]
  by_cases hj : j = 0
  · subst hj; simp [f]
  · have hjm : j * (m : ℤ) ≠ 0 := mul_ne_zero hj hm_ne
    have hdiv : (m : ℤ) ∣ j * (m : ℤ) := ⟨j, mul_comm _ _⟩
    have hpos := annulusWeight_pos hr0 (j * (m : ℤ))
    have hexp : ‖star (Complex.exp (((j * (m : ℤ) : ℤ) : ℂ) * (α : ℂ) * Complex.I))‖ = 1 := by
      rw [norm_star, show ((j * (m : ℤ) : ℤ) : ℂ) * (α : ℂ) * Complex.I =
        (((j * (m : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hf_val : f (j * (m : ℤ)) = (annulusWeight r (j * (m : ℤ)))⁻¹ := by
      simp only [f, ne_eq, hjm, not_false_eq_true, hdiv, and_self, ↓reduceIte, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, hexp, mul_one, inv_pow]
      field_simp [hpos.ne']
    simp only [hj, ↓reduceIte, hf_val]
    have hw := zpow_neg_two_abs_le_annulusWeight hr0 (j * (m : ℤ))
    rw [show (-2 * |j * (m : ℤ)| : ℤ) = -(2 * |j * (m : ℤ)|) by ring, zpow_neg] at hw
    refine (inv_le_of_inv_le₀ (zpow_pos hr0 _) hw).trans_eq ?_
    have hexp_eq : 2 * |j * (m : ℤ)| = ((2 * m * j.natAbs : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m), ← Int.natCast_natAbs j]
      push_cast; ring
    rw [hexp_eq, zpow_natCast, pow_mul]

/-- Sharp exponential quadrature error bound on the unit circle for `AnnulusHardySpace r`
(`0 < r < 1`, `m ≥ 1`):
`‖unitCircleMeanCLM hr0 hr1 f - quadratureFunctionalCLM hr0 hr1 m hm α f‖ ≤`
`√(2 / (1 - r^(2m))) * r^m * ‖f‖`. -/
theorem norm_unitCircleMeanCLM_sub_quadratureFunctionalCLM_le_sharp {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (m : ℕ) (hm : 0 < m) (α : ℝ) (f : AnnulusHardySpace r) :
    ‖unitCircleMeanCLM hr0 hr1 f - quadratureFunctionalCLM hr0 hr1 m hm α f‖ ≤
      Real.sqrt (2 / (1 - r ^ (2 * m))) * r ^ m * ‖f‖ := by
  rw [norm_sub_rev, ← inner_quadErrKernel_left hr0 hr1 m hm α f]
  refine (norm_inner_le_norm (quadErrKernel hr0 hr1 m hm α) f).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  have hsq := Real.sqrt_le_sqrt (norm_sq_quadErrKernel_le hr0 hr1 m hm α)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg zero_le_two
    (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))), Real.sqrt_sq (pow_nonneg hr0.le m)] at hsq
  exact hsq

/-- Exponential quadrature error bound in terms of `1 - r^2`:
`‖unitCircleMeanCLM hr0 hr1 f - quadratureFunctionalCLM hr0 hr1 m hm α f‖ ≤`
`√(2 / (1 - r^2)) * r^m * ‖f‖`. -/
theorem norm_unitCircleMeanCLM_sub_quadratureFunctionalCLM_le {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (m : ℕ) (hm : 0 < m) (α : ℝ) (f : AnnulusHardySpace r) :
    ‖unitCircleMeanCLM hr0 hr1 f - quadratureFunctionalCLM hr0 hr1 m hm α f‖ ≤
      Real.sqrt (2 / (1 - r ^ 2)) * r ^ m * ‖f‖ := by
  refine (norm_unitCircleMeanCLM_sub_quadratureFunctionalCLM_le_sharp hr0 hr1 m hm α f).trans ?_
  have h2pos : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by norm_num))
  have h2 : r ^ (2 * m) ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have hdiv : 2 / (1 - r ^ (2 * m)) ≤ 2 / (1 - r ^ 2) :=
    div_le_div_of_nonneg_left zero_le_two h2pos (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv)
    (pow_nonneg hr0.le m)) (norm_nonneg f)

/-- Operator-norm exponential quadrature error estimate:
`‖unitCircleMeanCLM hr0 hr1 - quadratureFunctionalCLM hr0 hr1 m hm α‖ ≤ √(2 / (1 - r^2)) * r^m`.
-/
theorem norm_unitCircleMeanCLM_sub_quadratureFunctionalCLM_op_le {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (m : ℕ) (hm : 0 < m) (α : ℝ) :
    ‖unitCircleMeanCLM hr0 hr1 - quadratureFunctionalCLM hr0 hr1 m hm α‖ ≤
      Real.sqrt (2 / (1 - r ^ 2)) * r ^ m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply]
  exact norm_unitCircleMeanCLM_sub_quadratureFunctionalCLM_le hr0 hr1 m hm α f

end UnitCircleMeanAndQuadrature

/-! ### Section 4: Non-Membership Witnesses -/

section NonMembershipWitnesses

/-- Analytic negative witness: for `0 < r < 1`, `f(z) = (z - r)⁻¹` is holomorphic on
`openAnnulus r r⁻¹`, yet fails uniform radial $L^2$-mean boundedness on `Set.Ioc r 1`. -/
theorem not_bdd_radialMean_sub_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - (r : ℂ))⁻¹) (openAnnulus r r⁻¹) ∧
      ¬ ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1,
        radialSqMean (fun z : ℂ ↦ (z - (r : ℂ))⁻¹) ρ +
          radialSqMean (fun z : ℂ ↦ (z - (r : ℂ))⁻¹) ρ⁻¹ ≤ M := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - (r : ℂ))⁻¹) (openAnnulus r r⁻¹) := by
    intro z hz
    rw [mem_openAnnulus] at hz
    refine ((differentiableAt_id.sub_const (r : ℂ)).inv ?_).differentiableWithinAt
    intro h0
    have hnorm : ‖z‖ = r := by
      have hz' : z = (r : ℂ) := sub_eq_zero.mp h0
      rw [hz', Complex.norm_real, Real.norm_of_nonneg hr0.le]
    linarith [hz.1]
  refine ⟨hdiff, fun ⟨M, hM⟩ ↦ ?_⟩
  let a : ℤ → ℂ := fun k ↦ if k < 0 then (r : ℂ) ^ ((-k - 1).toNat) else 0
  have hla : TauCeti.HasLaurentSeriesOnAnnulus (fun z : ℂ ↦ (z - (r : ℂ))⁻¹) a 0 r
      (ENNReal.ofReal r⁻¹) := by
    refine ⟨hr0.le, (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr0)).mpr
      (lt_trans hr1 ((one_lt_inv₀ hr0).mpr hr1)), fun {w} hw ↦ ?_⟩
    rw [← openAnnulus_symm_eq_eball_diff_closedBall hr0, mem_openAnnulus] at hw
    have hw_ne : w ≠ 0 := ne_zero_of_mem_openAnnulus hr0.le (mem_openAnnulus.mpr hw)
    have hlt : ‖(r : ℂ) / w‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one (hr0.trans hw.1)]
      exact hw.1
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left w⁻¹
    have hsum_val : w⁻¹ * (1 - (r : ℂ) / w)⁻¹ = (w - (r : ℂ))⁻¹ := by
      rw [← mul_inv]; congr 1; field_simp [hw_ne]
    rw [hsum_val] at hgeom
    have hneg : HasSum (fun k : ℕ ↦ (w - 0) ^ (-((k : ℤ) + 1)) • a (-((k : ℤ) + 1)))
        (w - (r : ℂ))⁻¹ := by
      refine hgeom.congr_fun fun k ↦ ?_
      have hk : -((k : ℤ) + 1) < 0 := by omega
      have hto : (-(-((k : ℤ) + 1)) - 1).toNat = k := by omega
      simp only [a, hk, ↓reduceIte, hto, sub_zero, smul_eq_mul, zpow_neg, zpow_add₀ hw_ne,
        zpow_one, div_pow, zpow_natCast]
      field_simp [hw_ne]
    have hpos : HasSum (fun k : ℕ ↦ (w - 0) ^ (k : ℤ) • a (k : ℤ)) 0 := by
      have h0 : ∀ k : ℕ, (w - 0) ^ (k : ℤ) • a (k : ℤ) = 0 := fun k ↦ by simp [a]
      simp_rw [h0]
      exact hasSum_zero
    have htot := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ ↦ (w - 0) ^ k • a k) hpos hneg
    rwa [zero_add] at htot
  have hcoeff := (hasLaurentSeriesOnAnnulus_of_differentiableOn hr0 hr1 hdiff).coeff_unique hla
  have hs := (summable_annulusWeight_mul_norm_sq_iff hr0 hr1 hdiff).mp ⟨M, hM⟩
  have hinj : Function.Injective (fun k : ℕ ↦ -((k : ℤ) + 1)) := fun m n h ↦
    Nat.cast_injective (R := ℤ) (by linarith)
  have hlim : Tendsto (fun k : ℕ ↦
      ‖TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (z - (r : ℂ))⁻¹) 0 1 (-((k : ℤ) + 1))‖ ^ 2 *
        annulusWeight r (-((k : ℤ) + 1))) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact (hs.comp_injective hinj).tendsto_cofinite_zero
  have hlb : ∀ k : ℕ, r⁻¹ ^ 2 ≤
      ‖TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (z - (r : ℂ))⁻¹) 0 1 (-((k : ℤ) + 1))‖ ^ 2 *
        annulusWeight r (-((k : ℤ) + 1)) := fun k ↦ by
    have hk : -((k : ℤ) + 1) < 0 := by omega
    have hto : (-(-((k : ℤ) + 1)) - 1).toNat = k := by omega
    rw [congrFun hcoeff (-((k : ℤ) + 1))]
    simp only [a, hk, ↓reduceIte, hto, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hw : r ^ (-2 * ((k : ℤ) + 1)) ≤ annulusWeight r (-((k : ℤ) + 1)) := by
      have hle := zpow_neg_two_abs_le_annulusWeight hr0 (-((k : ℤ) + 1))
      rwa [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)] at hle
    have heq : (r ^ k) ^ 2 * r ^ (-2 * ((k : ℤ) + 1)) = r⁻¹ ^ 2 := by
      rw [← pow_mul, mul_comm k 2, ← zpow_natCast r (2 * k), ← zpow_add₀ hr0.ne']
      have hexp : ((2 * k : ℕ) : ℤ) + -2 * ((k : ℤ) + 1) = -((2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast, inv_pow]
    calc r⁻¹ ^ 2 = (r ^ k) ^ 2 * r ^ (-2 * ((k : ℤ) + 1)) := heq.symm
      _ ≤ (r ^ k) ^ 2 * annulusWeight r (-((k : ℤ) + 1)) :=
          mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  have hle0 := ge_of_tendsto hlim (Eventually.of_forall hlb)
  linarith [pow_pos (inv_pos.mpr hr0) 2]

/-- Regularity negative witness: `star : ℂ → ℂ` satisfies uniform radial $L^2$ bounds on
`Set.Ioc r 1` (`0 < r < 1`), yet fails complex differentiability on `openAnnulus r r⁻¹`. -/
theorem not_differentiableOn_star {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ ρ ∈ Set.Ioc r 1, radialSqMean star ρ + radialSqMean star ρ⁻¹ ≤ r ^ 2 + r⁻¹ ^ 2) ∧
      ¬ DifferentiableOn ℂ (star : ℂ → ℂ) (openAnnulus r r⁻¹) := by
  refine ⟨fun ρ hρ ↦ ?_, fun hd ↦ ?_⟩
  · have hmean : ∀ R : ℝ, 0 < R → radialSqMean star R = R ^ 2 := fun R hR ↦ by
      rw [radialSqMean_def]
      have hc : ∀ θ : ℝ, ‖star ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 = R ^ 2 :=
        fun θ ↦ by
          rw [norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    have hρ0 : 0 < ρ := hr0.trans hρ.1
    rw [hmean ρ hρ0, hmean ρ⁻¹ (inv_pos.mpr hρ0),
      show ρ ^ 2 + ρ⁻¹ ^ 2 = annulusWeight ρ 1 by rw [annulusWeight_def]; norm_cast,
      show r ^ 2 + r⁻¹ ^ 2 = annulusWeight r 1 by rw [annulusWeight_def]; norm_cast]
    exact annulusWeight_antitone hr0 hρ.1.le hρ.2 1
  · have h1 : (1 : ℂ) ∈ openAnnulus r r⁻¹ := by
      rw [mem_openAnnulus, norm_one]
      exact ⟨hr1, (one_lt_inv₀ hr0).mpr hr1⟩
    have hda := hd.differentiableAt ((isOpen_openAnnulus r r⁻¹).mem_nhds h1)
    have hre1 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (1 : ℂ)
    have hre : HasDerivAt (fun t : ℝ ↦ star ((1 : ℂ) + (t : ℂ))) (deriv (star : ℂ → ℂ) 1) 0 := by
      simpa only [Function.comp_def, one_smul] using
        hda.hasDerivAt.scomp_of_eq (0 : ℝ) hre1 (by simp)
    have hd_re : deriv (star : ℂ → ℂ) 1 = 1 := by
      have hre' : HasDerivAt (fun t : ℝ ↦ star ((1 : ℂ) + (t : ℂ))) 1 0 :=
        hre1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
      exact hre.unique hre'
    have him1 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (1 : ℂ)
    have him : HasDerivAt (fun t : ℝ ↦ star ((1 : ℂ) + (t : ℂ) * Complex.I))
        (Complex.I * deriv (star : ℂ → ℂ) 1) 0 := by
      simpa only [Function.comp_def, smul_eq_mul] using
        hda.hasDerivAt.scomp_of_eq (0 : ℝ) him1 (by simp)
    have him' : HasDerivAt (fun t : ℝ ↦ star ((1 : ℂ) + (t : ℂ) * Complex.I))
        (-Complex.I) 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ) * Complex.I) (-Complex.I) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_sub (1 : ℂ)
      exact hpath.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg])
    have hI : Complex.I * deriv (star : ℂ → ℂ) 1 = -Complex.I := him.unique him'
    rw [hd_re, mul_one] at hI
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hI
    exact absurd (mul_eq_zero.mp h2I) (by simp [Complex.I_ne_zero])

/-- Pole obstruction witness: for any `w ∈ openAnnulus r r⁻¹`, no element `g : AnnulusHardySpace r`
can agree with `fun z ↦ (z - w)⁻¹` on `openAnnulus r r⁻¹ \ {w}`. -/
theorem not_exists_agreeOn_pole {r : ℝ} {w : ℂ} (hw : w ∈ openAnnulus r r⁻¹) :
    ¬ ∃ g : AnnulusHardySpace r, ∀ z ∈ openAnnulus r r⁻¹ \ {w}, g z = (z - w)⁻¹ := by
  rintro ⟨g, hg⟩
  have hopen : IsOpen (openAnnulus r r⁻¹) := isOpen_openAnnulus r r⁻¹
  have hcont : ContinuousAt g w := g.continuousOn.continuousAt (hopen.mem_nhds hw)
  have htend_norm : Tendsto (fun z : ℂ ↦ ‖g z‖) (𝓝[≠] w) (𝓝 ‖g w‖) :=
    hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : openAnnulus r r⁻¹ \ {w} ∈ 𝓝[≠] w :=
    inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds hw)) self_mem_nhdsWithin
  have hdiv : Tendsto (fun z : ℂ ↦ ‖z - w‖⁻¹) (𝓝[≠] w) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun z hz ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr hz)⟩
    have ht : Tendsto (fun z : ℂ ↦ ‖z - w‖) (𝓝 w) (𝓝 ‖w - w‖) :=
      (continuous_id.sub continuous_const).norm.tendsto w
    rw [sub_self, norm_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have heq : (fun z : ℂ ↦ ‖g z‖) =ᶠ[𝓝[≠] w] fun z : ℂ ↦ ‖z - w‖⁻¹ := by
    filter_upwards [hmem] with z hz
    rw [hg z hz, norm_inv]
  exact not_tendsto_atTop_of_tendsto_nhds htend_norm (hdiv.congr' heq.symm)

end NonMembershipWitnesses

end AnnulusHardySpace

end Complex
