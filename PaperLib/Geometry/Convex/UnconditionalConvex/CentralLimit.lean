module

public import PaperLib.Geometry.Convex.UnconditionalConvex.Basic
public import Mathlib.Probability.CDF

import PaperLib.Geometry.IsotropicConvex.LogConcaveMarginals
import PaperLib.Geometry.Convex.UnconditionalConvex.MomentBound
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Quantitative Normal Approximation for Unconditional Random Vectors and Convex Bodies

This module establishes the quantitative central limit theorem of Meckes and Meckes for coordinate
sign-flip invariant probability measures with pairwise nonpositive square covariances, together with
radial variance and thin-shell concentration bounds, projection density integral bridges for
log-concave measures, and normal approximation for isotropic unconditional convex bodies.

## Main declarations

- **Gaussian CDF scale stability**:
  `PaperLib.ProbabilityTheory.cdf_gaussianReal_zero_eq_cdf_std`,
  `PaperLib.ProbabilityTheory.integral_Iic_gaussianPDFReal_zero_eq_cdf`,
  `PaperLib.ProbabilityTheory.abs_cdf_gaussianReal_div_sqrt_sub_le_inv_sqrt`,
  `PaperLib.ProbabilityTheory.abs_cdf_gaussianReal_div_sqrt_sub_le`.
- **Unit-sphere `ℓ_p` bounds, weighted square variance & radial concentration**:
  `PaperLib.EuclideanSpace.unit_sphere_lp_bounds`,
  `PaperLib.ProbabilityTheory.integrable_and_abs_coord_pow_three_le`,
  `PaperLib.ProbabilityTheory.integral_sum_sq_mul_coord_sq_eq`,
  `PaperLib.ProbabilityTheory.variance_sum_sq_mul_coord_sq_le`,
  `PaperLib.ProbabilityTheory.integral_abs_sum_sq_mul_coord_sq_div_sub_one_le`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_eq_mul_sq`,
  `PaperLib.ProbabilityTheory.variance_norm_sq_le_five_mul`,
  `PaperLib.ProbabilityTheory.measureReal_abs_norm_sq_div_sub_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_norm_div_sqrt_sub_ge_le`.
- **Meckes–Meckes quantitative normal approximation**:
  `PaperLib.ProbabilityTheory.abs_measureReal_inner_le_sub_cdf_gaussianReal_le`,
  `PaperLib.ProbabilityTheory.sSup_abs_measureReal_inner_le_sub_cdf_gaussianReal_le`.
- **Projection density bridge & convex-body specialization**:
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.hasPDF_inner`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.integrableOn_Iic_pdf_inner`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.setIntegral_Iic_pdf_inner_eq_measureReal`,
  `PaperLib.Convex.sSup_abs_measureReal_inner_uniformBodyMeasure_sub_cdf_le`,
  `PaperLib.Convex.sSup_abs_setIntegral_Iic_pdf_inner_sub_gaussianPDFReal_le`,
  `PaperLib.Convex.norm_const_inv_sqrt_and_toLp_three_rpow`.

## References

* Jakub Onufry Wojtaszczyk, *The square negative correlation property for generalized Orlicz
  balls*, arXiv:0803.0433 (2008) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Gaussian CDF Rescaling and Uniform Scale Stability -/

namespace PaperLib.ProbabilityTheory

/-- For any positive scale `σ > 0` and threshold `t : ℝ`, the cumulative distribution function of
`gaussianReal 0 ⟨σ ^ 2, _⟩` equals the standard Gaussian cumulative distribution function at
`t / σ`. -/
theorem cdf_gaussianReal_zero_eq_cdf_std {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) t = cdf (gaussianReal 0 1) (t / σ) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv t, sub_zero,
    show (v : ℝ) = σ ^ 2 from rfl, Real.sqrt_sq hσ.le]

/-- For `σ > 0` and `t : ℝ`, integrating `gaussianPDFReal 0 ⟨σ ^ 2, _⟩` over `(-∞, t]` recovers
`cdf (gaussianReal 0 ⟨σ ^ 2, _⟩) t`. -/
theorem integral_Iic_gaussianPDFReal_zero_eq_cdf {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ s in Iic t, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ s =
      cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) t := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 hv (Iic t),
    ENNReal.toReal_ofReal (integral_nonneg fun s ↦ gaussianPDFReal_nonneg 0 v s)]

private lemma abs_mul_exp_neg_sq_div_two_le (w : ℝ) :
    |w| * Real.exp (-w ^ 2 / 2) ≤ (√(Real.exp 1))⁻¹ := by
  have hexp_le : |w| ≤ Real.exp ((w ^ 2 - 1) / 2) :=
    (by nlinarith [sq_abs w, sq_nonneg (|w| - 1)] : |w| ≤ (w ^ 2 - 1) / 2 + 1).trans
      (Real.add_one_le_exp ((w ^ 2 - 1) / 2))
  refine ((mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring : _ = Real.exp (-1 / 2))).trans_eq ?_
  rw [← Real.sqrt_sq (Real.exp_pos (-1 / 2)).le, ← Real.sqrt_inv]
  congr 1; rw [sq, ← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -1 by ring, Real.exp_neg]

private lemma hasDerivAt_cdf_gaussianReal_div_sqrt (u : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ cdf (gaussianReal 0 1) (u / √r))
      (gaussianPDFReal 0 1 (u / √s) * (-(u / √s) / (2 * s))) s := by
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs
  have hd_div : HasDerivAt (fun r : ℝ ↦ u / √r) (-(u / √s) / (2 * s)) s := by
    have hd_mul :=
      (((Real.hasDerivAt_sqrt hs.ne').inv hsqrt_pos.ne').const_mul u).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (div_eq_mul_inv u √r).symm)
    refine hd_mul.congr_deriv ?_
    rw [Real.sq_sqrt hs.le]; field_simp [hs.ne', hsqrt_pos.ne']
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u / √s)).comp s hd_div

/-- **Sharp uniform scale stability of the standard Gaussian CDF**: for every `u : ℝ` and every
`v ≥ 1 / 2`, `|Φ(u / √v) - Φ(u)| ≤ (√(2 * π * e))⁻¹ * |v - 1|`. -/
theorem abs_cdf_gaussianReal_div_sqrt_sub_le_inv_sqrt (u : ℝ) {v : ℝ} (hv : (1 / 2 : ℝ) ≤ v) :
    |cdf (gaussianReal 0 1) (u / √v) - cdf (gaussianReal 0 1) u| ≤
      (√(2 * Real.pi * Real.exp 1))⁻¹ * |v - 1| := by
  let F : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) (u / √s)
  let F' : ℝ → ℝ := fun s ↦ gaussianPDFReal 0 1 (u / √s) * (-(u / √s) / (2 * s))
  have hd : ∀ s ∈ Ici (1 / 2 : ℝ), HasDerivWithinAt F (F' s) (Ici (1 / 2)) s := fun s hs ↦
    (hasDerivAt_cdf_gaussianReal_div_sqrt u (by linarith [mem_Ici.mp hs])).hasDerivWithinAt
  have hbound : ∀ s ∈ Ici (1 / 2 : ℝ), ‖F' s‖ ≤ (√(2 * Real.pi * Real.exp 1))⁻¹ := by
    intro s hs
    have hs_half : (1 / 2 : ℝ) ≤ s := mem_Ici.mp hs
    set w : ℝ := u / √s
    rw [Real.norm_eq_abs]
    have hpdf : gaussianPDFReal 0 1 w = (√(2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) := by
      rw [gaussianPDFReal_def]; simp
    have hrew : |F' s| = (2 * s)⁻¹ * ((√(2 * Real.pi))⁻¹ * (|w| * Real.exp (-w ^ 2 / 2))) := by
      dsimp only [F']
      rw [show u / √s = w from rfl, hpdf, abs_mul, abs_div, abs_neg,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)),
        abs_of_pos (by linarith : 0 < 2 * s)]
      ring
    rw [hrew]
    calc (2 * s)⁻¹ * ((√(2 * Real.pi))⁻¹ * (|w| * Real.exp (-w ^ 2 / 2)))
        ≤ 1 * ((√(2 * Real.pi))⁻¹ * (√(Real.exp 1))⁻¹) :=
          mul_le_mul (inv_le_one_of_one_le₀ (by linarith))
            (mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_div_two_le w) (by positivity))
            (by positivity) zero_le_one
      _ = (√(2 * Real.pi * Real.exp 1))⁻¹ := by
          rw [one_mul, ← mul_inv, ← Real.sqrt_mul (by positivity)]
  have hmvt := _root_.Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Ici (1 / 2)) (mem_Ici.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)) (mem_Ici.mpr hv)
  simpa only [F, Real.sqrt_one, div_one, Real.norm_eq_abs] using hmvt

/-- **Uniform Kolmogorov scale stability of the standard Gaussian CDF**: for every `u : ℝ` and
every `v ≥ 1 / 2`, `|cdf (gaussianReal 0 1) (u / √v) - cdf (gaussianReal 0 1) u| ≤ 2 * |v - 1|`. -/
theorem abs_cdf_gaussianReal_div_sqrt_sub_le (u : ℝ) {v : ℝ} (hv : (1 / 2 : ℝ) ≤ v) :
    |cdf (gaussianReal 0 1) (u / √v) - cdf (gaussianReal 0 1) u| ≤ 2 * |v - 1| := by
  refine (abs_cdf_gaussianReal_div_sqrt_sub_le_inv_sqrt u hv).trans ?_
  have h1 : 1 ≤ 2 * Real.pi * Real.exp 1 := by
    nlinarith [Real.pi_gt_three, Real.one_le_exp (zero_le_one' ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)).trans (by norm_num)) (abs_nonneg _)

/-! ### 2. Unit-Sphere `ℓ_p` Inequalities, Weighted Square Variance, and Radial Concentration -/

end PaperLib.ProbabilityTheory

namespace PaperLib.EuclideanSpace

/-- **Unit-sphere `ℓ_p` inequalities**: for every Euclidean unit vector `θ` (`‖θ‖ = 1`),
`∑ i, (θ i) ^ 2 = 1`, `|θ i| ≤ 1` for all `i`,
`‖θ‖_4 ^ 4 = ∑ i, (θ i) ^ 4 ≤ ∑ i, |θ i| ^ 3 = ‖θ‖_3 ^ 3 ≤ 1`,
`‖θ‖_4 ^ 2 ≤ ‖θ‖_3 ^ (3 / 2)`, and `‖θ‖_3 ^ 3 ≤ ‖θ‖_3 ^ (3 / 2)`. -/
theorem unit_sphere_lp_bounds {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    (∑ i : Fin n, (θ i) ^ 2 = 1) ∧ (∀ i : Fin n, |θ i| ≤ 1) ∧
      (‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 4 = ∑ i : Fin n, (θ i) ^ 4) ∧
      (‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ 3 = ∑ i : Fin n, |θ i| ^ 3) ∧
      (∑ i : Fin n, (θ i) ^ 4 ≤ ∑ i : Fin n, |θ i| ^ 3) ∧
      (∑ i : Fin n, |θ i| ^ 3 ≤ 1) ∧
      (‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 2 = √(∑ i : Fin n, (θ i) ^ 4)) ∧
      (√(∑ i : Fin n, (θ i) ^ 4) ≤ ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ)) ∧
      (∑ i : Fin n, |θ i| ^ 3 ≤ ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ)) := by
  have hsum2 : ∑ i : Fin n, (θ i) ^ 2 = 1 := by
    have hsq : ‖θ‖ ^ 2 = 1 := by rw [hθ, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have hcoord_le (i : Fin n) : |θ i| ≤ 1 := (sq_le_one_iff_abs_le_one (θ i)).mp
    (hsum2 ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i))
  have hsum4_nn : 0 ≤ ∑ i : Fin n, (θ i) ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum3_nn : 0 ≤ ∑ i : Fin n, |θ i| ^ 3 :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
  have hlp4_4 : ‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 4 = ∑ i : Fin n, (θ i) ^ 4 := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (4 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    have h4_eq : ∑ i : Fin n, |θ i| ^ 4 = ∑ i : Fin n, (θ i) ^ 4 :=
      Finset.sum_congr rfl fun i _ ↦ by calc |θ i| ^ 4 = (|θ i| ^ 2) ^ 2 := by ring
        _ = (θ i) ^ 4 := by rw [sq_abs]; ring
    rw [h4_eq, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hsum4_nn]
    norm_num
  have hlp3_3 : ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ 3 = ∑ i : Fin n, |θ i| ^ 3 := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hsum3_nn]
    norm_num
  have hlp4_2 : ‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 2 = √(∑ i : Fin n, (θ i) ^ 4) := by
    refine ((Real.sqrt_eq_iff_eq_sq hsum4_nn (sq_nonneg _)).mpr ?_).symm
    calc ∑ i : Fin n, (θ i) ^ 4 = ‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 4 := hlp4_4.symm
      _ = (‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 2) ^ 2 := by ring
  have hsum4_le_3 : ∑ i : Fin n, (θ i) ^ 4 ≤ ∑ i : Fin n, |θ i| ^ 3 :=
    Finset.sum_le_sum fun i _ ↦ by
      have h4 : (θ i) ^ 4 = |θ i| ^ 3 * |θ i| := by
        calc (θ i) ^ 4 = (|θ i| ^ 2) ^ 2 := by rw [sq_abs]; ring
          _ = |θ i| ^ 3 * |θ i| := by ring
      rw [h4]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) 3) (hcoord_le i)
  have hsum3_le_1 : ∑ i : Fin n, |θ i| ^ 3 ≤ 1 := hsum2 ▸ Finset.sum_le_sum fun i _ ↦ by
    calc |θ i| ^ 3 = (θ i) ^ 2 * |θ i| := by rw [← sq_abs]; ring
      _ ≤ (θ i) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hcoord_le i)
  have hlp3_eq : ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) = √(∑ i : Fin n, |θ i| ^ 3) := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    rw [← Real.rpow_mul hsum3_nn, show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  exact ⟨hsum2, hcoord_le, hlp4_4, hlp3_3, hsum4_le_3, hsum3_le_1, hlp4_2,
    hlp3_eq ▸ Real.sqrt_le_sqrt hsum4_le_3, hlp3_eq ▸ Real.le_sqrt_of_sq_le (by nlinarith)⟩

end PaperLib.EuclideanSpace

namespace PaperLib.ProbabilityTheory

private lemma memLp_coord_sq_of_integrable_pow_four {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ) (i : Fin n) :
    MemLp (fun x ↦ (x i) ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    ((hm4 i).congr (ae_of_all _ fun _ ↦ by dsimp only; ring))

private lemma two_mul_abs_cube_le_sq_add_pow_four (r a : ℝ) :
    (2 * a) * |r| ^ 3 ≤ a ^ 2 * r ^ 2 + r ^ 4 := by
  have hsq_abs : |r| ^ 2 = r ^ 2 := sq_abs r
  have h4_abs : |r| ^ 4 = r ^ 4 := by
    calc |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
      _ = r ^ 4 := by rw [hsq_abs]; ring
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (|r| - a))]

/-- **Third absolute coordinate moment bound**: if `μ` is a probability measure on
`EuclideanSpace ℝ (Fin n)` with integrable fourth coordinate moments, common second moment `σ ^ 2`
(`σ ≥ 0`), and fourth moments bounded by `6 * σ ^ 4`, then `x ↦ |x i| ^ 3` is integrable and
`∫ x, |x i| ^ 3 ∂μ ≤ √6 * σ ^ 3` for every coordinate `i`. -/
theorem integrable_and_abs_coord_pow_three_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 ≤ σ)
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4) (i : Fin n) :
    Integrable (fun x ↦ |x i| ^ 3) μ ∧ ∫ x, |x i| ^ 3 ∂μ ≤ √6 * σ ^ 3 := by
  have hsq_int : Integrable (fun x ↦ (x i) ^ 2) μ :=
    (memLp_coord_sq_of_integrable_pow_four hm4 i).integrable one_le_two
  have hc_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| ^ 3) μ :=
    ((continuous_abs.comp (EuclideanSpace.proj i).continuous).pow 3).measurable.aestronglyMeasurable
  have hint3 : Integrable (fun x ↦ |x i| ^ 3) μ := by
    refine ((hsq_int.add (hm4 i)).div_const 2).mono' hc_meas (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
    linarith [two_mul_abs_cube_le_sq_add_pow_four (x i) 1]
  refine ⟨hint3, ?_⟩
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hmono := integral_mono (hint3.const_mul 2) (hsq_int.fun_add (hm4 i))
      fun x ↦ by simpa using two_mul_abs_cube_le_sq_add_pow_four (x i) 1
    rw [integral_const_mul, integral_add hsq_int (hm4 i), hvar i] at hmono
    have hf4 := hfour i
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hmono hf4 ⊢
    linarith
  · set a : ℝ := √6 * σ
    have ha_sq : a ^ 2 = 6 * σ ^ 2 := by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hmono := integral_mono (hint3.const_mul (2 * a))
      ((hsq_int.const_mul (a ^ 2)).fun_add (hm4 i))
      fun x ↦ two_mul_abs_cube_le_sq_add_pow_four (x i) a
    rw [integral_const_mul, integral_add (hsq_int.const_mul (a ^ 2)) (hm4 i),
      integral_const_mul, hvar i, ha_sq] at hmono
    have hbound : (2 * a) * ∫ x, |x i| ^ 3 ∂μ ≤ (2 * a) * (√6 * σ ^ 3) := by
      calc (2 * a) * ∫ x, |x i| ^ 3 ∂μ ≤ 6 * σ ^ 2 * σ ^ 2 + ∫ x, (x i) ^ 4 ∂μ := hmono
        _ ≤ 6 * σ ^ 2 * σ ^ 2 + 6 * σ ^ 4 := by linarith [hfour i]
        _ = (2 * a) * (√6 * σ ^ 3) := by
            dsimp only [a]
            calc 6 * σ ^ 2 * σ ^ 2 + 6 * σ ^ 4 = 2 * (√6) ^ 2 * σ ^ 4 := by
                  rw [Real.sq_sqrt (by norm_num)]; ring
              _ = 2 * (√6 * σ) * (√6 * σ ^ 3) := by ring
    exact le_of_mul_le_mul_left hbound (by positivity)

/-- **Expectation of weighted coordinate squares on the unit sphere**: if every coordinate has
integrable second moment `∫ x, (x i) ^ 2 ∂μ = σ ^ 2` and `‖θ‖ = 1`, then
`∫ x, ∑ i, (θ i) ^ 2 * (x i) ^ 2 ∂μ = σ ^ 2`. -/
theorem integral_sum_sq_mul_coord_sq_eq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
    (hm2 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 2) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    ∫ x, (∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2) ∂μ = σ ^ 2 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hm2 i).const_mul ((θ i) ^ 2)]
  simp_rw [integral_const_mul, hvar, ← Finset.sum_mul,
    (EuclideanSpace.unit_sphere_lp_bounds hθ).1, one_mul]

/-- **Weighted coordinate-square variance inequality**: if `μ` is a probability measure on
`EuclideanSpace ℝ (Fin n)` with integrable fourth coordinate moments, common coordinate second
moment `σ ^ 2`, fourth moments bounded by `6 * σ ^ 4`, and pairwise nonpositive square covariances
`cov(X_i^2, X_j^2) ≤ 0` for `i ≠ j`, then for every weight vector `θ : EuclideanSpace ℝ (Fin n)`,
`Var(∑ i, θ_i^2 X_i^2) ≤ 5 * σ ^ 4 * ∑ i, θ_i^4`. -/
theorem variance_sum_sq_mul_coord_sq_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {σ : ℝ}
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) μ ≤ 0)
    (θ : EuclideanSpace ℝ (Fin n)) :
    variance (fun x ↦ ∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2) μ ≤
      5 * σ ^ 4 * ∑ i : Fin n, (θ i) ^ 4 := by
  let Z : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ (θ i) ^ 2 * (x i) ^ 2
  have hLp_sq := memLp_coord_sq_of_integrable_pow_four hm4
  have hLp_Z : ∀ i : Fin n, MemLp (Z i) 2 μ := fun i ↦ (hLp_sq i).const_mul ((θ i) ^ 2)
  rw [variance_fun_sum hLp_Z, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : ∑ j : Fin n, cov[Z i, Z j; μ] ≤ cov[Z i, Z i; μ] := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    suffices ∑ j ∈ Finset.univ.erase i, cov[Z i, Z j; μ] ≤ 0 by linarith
    refine Finset.sum_nonpos fun j hj ↦ ?_
    dsimp only [Z]; rw [covariance_const_mul_left, covariance_const_mul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hcov (Finset.ne_of_mem_erase hj).symm))
  refine hrow.trans ?_
  rw [covariance_self (hLp_Z i).aemeasurable]; dsimp only [Z]
  rw [variance_const_mul, variance_eq_sub (hLp_sq i)]
  have hsq4 : ∫ x, (((fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2) ^ 2) x) ∂μ =
      ∫ x, (x i) ^ 4 ∂μ := integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Pi.pow_apply]; ring)
  change ((θ i) ^ 2) ^ 2 *
      (∫ x, (((fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2) ^ 2) x) ∂μ -
        (∫ x, (x i) ^ 2 ∂μ) ^ 2) ≤ 5 * σ ^ 4 * (θ i) ^ 4
  rw [hsq4, hvar i]; nlinarith [hfour i, show 0 ≤ (θ i) ^ 4 by positivity]

/-- **`L^1` relative deviation bound for weighted coordinate squares**: under `0 < σ`, integrable
fourth moments, `E[X_i^2] = σ ^ 2`, `E[X_i^4] ≤ 6 * σ ^ 4`, `cov(X_i^2, X_j^2) ≤ 0` (`i ≠ j`), and
`‖θ‖ = 1`, `V(x) = ∑ i, (θ i) ^ 2 * (x i) ^ 2` satisfies
`∫ x, |V x / σ ^ 2 - 1| ∂μ ≤ √5 * ‖θ‖_4 ^ 2` and `≤ √5 * ‖θ‖_3 ^ (3 / 2)`. -/
theorem integral_abs_sum_sq_mul_coord_sq_div_sub_one_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) μ ≤ 0)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    (∫ x, |(∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2) / σ ^ 2 - 1| ∂μ ≤
        √5 * ‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 2) ∧
      (∫ x, |(∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2) / σ ^ 2 - 1| ∂μ ≤
        √5 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, hlp4_2, hsqrt4_le, _⟩ := EuclideanSpace.unit_sphere_lp_bounds hθ
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2
  have hLp_sq := memLp_coord_sq_of_integrable_pow_four hm4
  have hLp_V : MemLp V 2 μ := by
    rw [show V = ∑ i : Fin n, fun x : EuclideanSpace ℝ (Fin n) ↦ (θ i) ^ 2 * (x i) ^ 2 by
      ext x; simp [V]]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ (hLp_sq i).const_mul ((θ i) ^ 2)
  have hmean_V : ∫ x, V x ∂μ = σ ^ 2 :=
    integral_sum_sq_mul_coord_sq_eq (fun i ↦ (hLp_sq i).integrable one_le_two) hvar hθ
  have hLp_absV : MemLp (fun x ↦ |V x - σ ^ 2|) 2 μ := (hLp_V.sub (memLp_const (σ ^ 2))).abs
  have hcs_sq : (∫ x, |V x - σ ^ 2| ∂μ) ^ 2 ≤ 5 * σ ^ 4 * ∑ i : Fin n, (θ i) ^ 4 := by
    have hvn := variance_nonneg (fun x ↦ |V x - σ ^ 2|) μ; rw [variance_eq_sub hLp_absV] at hvn
    have hsq_eq : ∫ x, (((fun y ↦ |V y - σ ^ 2|) ^ 2) x) ∂μ = variance V μ := by
      rw [variance_eq_integral hLp_V.aemeasurable, hmean_V]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Pi.pow_apply, sq_abs])
    linarith [variance_sum_sq_mul_coord_sq_le hm4 hvar hfour hcov θ]
  have hl1 : ∫ x, |V x - σ ^ 2| ∂μ ≤ √5 * σ ^ 2 * √(∑ i : Fin n, (θ i) ^ 4) :=
    (Real.le_sqrt_of_sq_le hcs_sq).trans_eq (by rw [Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), show σ ^ 4 = (σ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg σ)])
  have hdiv_eq : ∫ x, |V x / σ ^ 2 - 1| ∂μ = (σ ^ 2)⁻¹ * ∫ x, |V x - σ ^ 2| ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    rw [show V x / σ ^ 2 - 1 = (σ ^ 2)⁻¹ * (V x - σ ^ 2) by field_simp [hσ2.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr hσ2)]
  have hb1 : ∫ x, |V x / σ ^ 2 - 1| ∂μ ≤ √5 * ‖WithLp.toLp 4 (WithLp.ofLp θ)‖ ^ 2 := by
    rw [hdiv_eq, hlp4_2]
    exact (mul_le_mul_of_nonneg_left hl1 (by positivity)).trans_eq (by field_simp [hσ.ne'])
  exact ⟨hb1, hb1.trans (mul_le_mul_of_nonneg_left (hlp4_2 ▸ hsqrt4_le) (by positivity))⟩

/-- **Expected squared Euclidean norm**: if every coordinate has integrable second moment
`∫ x, (x i) ^ 2 ∂μ = σ ^ 2`, then `∫ x, ‖x‖ ^ 2 ∂μ = n * σ ^ 2`. -/
theorem integral_norm_sq_eq_mul_sq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
    (hm2 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 2) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2) :
    ∫ x, ‖x‖ ^ 2 ∂μ = (n : ℝ) * σ ^ 2 := by
  have hnorm_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (x i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, integral_finsetSum Finset.univ fun i _ ↦ hm2 i]
  simp [hvar]

/-- **Radial squared-norm variance bound**: under fourth-moment control `E[X_i^4] ≤ 6 * σ ^ 4` and
pairwise nonpositive square covariances `cov(X_i^2, X_j^2) ≤ 0`, the squared Euclidean norm
satisfies `Var(‖X‖^2) ≤ 5 * n * σ ^ 4`. -/
theorem variance_norm_sq_le_five_mul {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {σ : ℝ}
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) μ ≤ 0) :
    variance (fun x ↦ ‖x‖ ^ 2) μ ≤ 5 * (n : ℝ) * σ ^ 4 := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (ones i) ^ 2 * (x i) ^ 2 by
    ext x; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ones, Real.norm_eq_abs, sq_abs]]
  exact (variance_sum_sq_mul_coord_sq_le hm4 hvar hfour hcov ones).trans_eq
    (by simp [ones, mul_right_comm])

/-- **Chebyshev concentration of `‖x‖ ^ 2 / n`**: under fourth-moment control `E[X_i^4] ≤ 6 * σ ^ 4`
and pairwise nonpositive square covariances `cov(X_i^2, X_j^2) ≤ 0` in dimension `n ≥ 1`, every
`t > 0` satisfies `μ.real {x | t ≤ |‖x‖ ^ 2 / n - σ ^ 2|} ≤ 5 * σ ^ 4 / (n * t ^ 2)`. -/
theorem measureReal_abs_norm_sq_div_sub_ge_le {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {σ : ℝ}
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) μ ≤ 0)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | t ≤ |‖x‖ ^ 2 / (n : ℝ) - σ ^ 2|} ≤ 5 * σ ^ 4 / ((n : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLp_sq := memLp_coord_sq_of_integrable_pow_four hm4
  have hLp_norm : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) 2 μ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
        ∑ i : Fin n, fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 2 by
      ext x; rw [EuclideanSpace.norm_sq_eq, Finset.sum_apply]; simp [Real.norm_eq_abs, sq_abs]]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ hLp_sq i
  have hmean := integral_norm_sq_eq_mul_sq (fun i ↦ (hLp_sq i).integrable one_le_two) hvar
  have hsub : {x : EuclideanSpace ℝ (Fin n) | t ≤ |‖x‖ ^ 2 / (n : ℝ) - σ ^ 2|} ⊆
      {x | (n : ℝ) * t ≤ |‖x‖ ^ 2 - ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 ∂μ|} := fun x hx ↦ by
    change (n : ℝ) * t ≤ |‖x‖ ^ 2 - ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 ∂μ|
    rw [hmean, show ‖x‖ ^ 2 - (n : ℝ) * σ ^ 2 = (n : ℝ) * (‖x‖ ^ 2 / (n : ℝ) - σ ^ 2) by
      field_simp [hn_pos.ne'], abs_mul, abs_of_pos hn_pos]
    exact mul_le_mul_of_nonneg_left hx hn_pos.le
  have hcheb := meas_ge_le_variance_div_sq hLp_norm (mul_pos hn_pos ht)
  calc μ.real {x | t ≤ |‖x‖ ^ 2 / (n : ℝ) - σ ^ 2|}
      ≤ μ.real {x | (n : ℝ) * t ≤ |‖x‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂μ|} := measureReal_mono hsub
    _ ≤ variance (fun x ↦ ‖x‖ ^ 2) μ / ((n : ℝ) * t) ^ 2 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
          (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    _ ≤ (5 * (n : ℝ) * σ ^ 4) / ((n : ℝ) * t) ^ 2 :=
        div_le_div_of_nonneg_right (variance_norm_sq_le_five_mul hm4 hvar hfour hcov) (sq_nonneg _)
    _ = 5 * σ ^ 4 / ((n : ℝ) * t ^ 2) := by field_simp [hn_pos.ne', ht.ne']

/-- **Thin-shell concentration of `‖x‖ / √n`**: under positive coordinate standard deviation
`σ > 0`, fourth-moment control `E[X_i^4] ≤ 6 * σ ^ 4`, and pairwise nonpositive square covariances
`cov(X_i^2, X_j^2) ≤ 0` in dimension `n ≥ 1`, every `t > 0` satisfies
`μ.real {x | t ≤ |‖x‖ / √n - σ|} ≤ 5 * σ ^ 2 / (n * t ^ 2)`. -/
theorem measureReal_abs_norm_div_sqrt_sub_ge_le {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) μ ≤ 0)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | t ≤ |‖x‖ / √(n : ℝ) - σ|} ≤ 5 * σ ^ 2 / ((n : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : {x : EuclideanSpace ℝ (Fin n) | t ≤ |‖x‖ / √(n : ℝ) - σ|} ⊆
      {x | t * σ ≤ |‖x‖ ^ 2 / (n : ℝ) - σ ^ 2|} := fun x hx ↦ by
    change t * σ ≤ |‖x‖ ^ 2 / (n : ℝ) - σ ^ 2|
    have hfac : ‖x‖ ^ 2 / (n : ℝ) - σ ^ 2 = (‖x‖ / √(n : ℝ) - σ) * (‖x‖ / √(n : ℝ) + σ) := by
      have hsq : (‖x‖ / √(n : ℝ)) ^ 2 = ‖x‖ ^ 2 / (n : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]
      linarith
    rw [hfac, abs_mul]
    exact mul_le_mul hx ((le_add_of_nonneg_left (div_nonneg (norm_nonneg x)
      (Real.sqrt_nonneg _))).trans (le_abs_self _)) hσ.le (abs_nonneg _)
  exact (measureReal_mono hsub).trans
    ((measureReal_abs_norm_sq_div_sub_ge_le hn hm4 hvar hfour hcov (mul_pos ht hσ)).trans_eq
      (by field_simp [hn_pos.ne', ht.ne', hσ.ne']))

/-! ### 3. Meckes–Meckes Quantitative Normal Approximation -/

section MeckesCLT

private def rademacherSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private instance : IsProbabilityMeasure rademacherSeqMeasure := by
  dsimp [rademacherSeqMeasure]; infer_instance

private def weightedRademacherTerm {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (ω : ℕ → ℝ) : ℝ :=
  if hj : j < n then θ ⟨j, hj⟩ * x ⟨j, hj⟩ * ω j else 0

private lemma rademacherSeq_coord_props (j : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ ω j) rademacherSeqMeasure
      TauCeti.Probability.rademacherMeasure ∧
    (∫ ω, ω j ∂rademacherSeqMeasure = 0) ∧ (∫ ω, (ω j) ^ 2 ∂rademacherSeqMeasure = 1) ∧
    (∫ ω, |ω j| ^ 3 ∂rademacherSeqMeasure = 1) ∧
    (∀ᵐ ω ∂rademacherSeqMeasure, ω j = 1 ∨ ω j = -1) := by
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω j) rademacherSeqMeasure
      TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j
  have hm1 := integral_map (μ := rademacherSeqMeasure) (φ := fun ω : ℕ → ℝ ↦ ω j)
    (measurable_pi_apply j).aemeasurable (f := fun r : ℝ ↦ r) measurable_id.aestronglyMeasurable
  rw [hmp.map_eq, TauCeti.Probability.integral_id_rademacherMeasure] at hm1
  have hm2 := integral_map (μ := rademacherSeqMeasure) (φ := fun ω : ℕ → ℝ ↦ ω j)
    (measurable_pi_apply j).aemeasurable (f := fun r : ℝ ↦ r ^ 2)
    (continuous_pow 2).aestronglyMeasurable
  rw [hmp.map_eq, TauCeti.Probability.integral_pow_rademacherMeasure 2] at hm2
  simp only [Nat.even_iff, ↓reduceIte] at hm2
  have hm3 := integral_map (μ := rademacherSeqMeasure) (φ := fun ω : ℕ → ℝ ↦ ω j)
    (measurable_pi_apply j).aemeasurable (f := fun r : ℝ ↦ |r| ^ 3)
    (continuous_abs.pow 3).measurable.aestronglyMeasurable
  rw [hmp.map_eq, TauCeti.Probability.integral_rademacherMeasure] at hm3
  exact ⟨hmp, hm1.symm, hm2.symm, hm3.symm.trans (by norm_num),
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmp.map_eq⟩

private lemma rademacher_conditioning_eq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hsym : ∀ ε : Fin n → Bool, MeasurePreserving (EuclideanSpace.signFlip ε) μ μ)
    (θ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ rademacherSeqMeasure.real
        {ω | ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω ≤ t}) μ ∧
      μ.real {x | ⟪x, θ⟫ ≤ t} = ∫ x, rademacherSeqMeasure.real
        {ω | ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω ≤ t} ∂μ := by
  let S : EuclideanSpace ℝ (Fin n) × (ℕ → ℝ) → ℝ :=
    fun p ↦ ∑ j ∈ Finset.range n, weightedRademacherTerm θ p.1 j p.2
  have hterm_meas (j : ℕ) :
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × (ℕ → ℝ) ↦
        weightedRademacherTerm θ p.1 j p.2) := by
    by_cases hj : j < n
    · simp only [weightedRademacherTerm, hj, ↓reduceDIte]
      let idx : Fin n := ⟨j, hj⟩
      exact (((continuous_const (y := θ idx)).mul
        (EuclideanSpace.proj idx).continuous).measurable.comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd)
    · simp only [weightedRademacherTerm, hj, ↓reduceDIte]; exact measurable_const
  have hE_meas : MeasurableSet {p | S p ≤ t} :=
    measurableSet_le (Finset.measurable_sum (Finset.range n) fun j _ ↦ hterm_meas j)
      measurable_const
  let indE : EuclideanSpace ℝ (Fin n) × (ℕ → ℝ) → ℝ := {p | S p ≤ t}.indicator 1
  have hindE_int : Integrable indE (μ.prod rademacherSeqMeasure) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hslice_x (x : EuclideanSpace ℝ (Fin n)) :
      ∫ ω, indE (x, ω) ∂rademacherSeqMeasure = rademacherSeqMeasure.real
        {ω | ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω ≤ t} :=
    integral_indicator_one <| measurableSet_le
      (Finset.measurable_sum (Finset.range n) fun j _ ↦
        (hterm_meas j).comp (measurable_const.prodMk measurable_id)) measurable_const
  have hae_signs : ∀ᵐ ω ∂rademacherSeqMeasure, ∀ j ∈ Finset.range n, ω j = 1 ∨ ω j = -1 :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦
      (rademacherSeq_coord_props j).2.2.2.2
  have hae_slice_ω : (fun ω : ℕ → ℝ ↦ ∫ x, indE (x, ω) ∂μ) =ᵐ[rademacherSeqMeasure]
      fun _ ↦ μ.real {x | ⟪x, θ⟫ ≤ t} := by
    filter_upwards [hae_signs] with ω hω
    let ε : Fin n → Bool := fun i ↦ decide (ω i.val < 0)
    have hsum_eq (x : EuclideanSpace ℝ (Fin n)) :
        ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω =
          ⟪EuclideanSpace.signFlip ε x, θ⟫ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ weightedRademacherTerm θ x j ω), PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [weightedRademacherTerm, i.isLt, ↓reduceDIte, RCLike.inner_apply, conj_trivial,
        EuclideanSpace.signFlip_apply, ε]
      rcases hω i.val (Finset.mem_range.mpr i.isLt) with h1 | hneg1
      · simp [h1]
      · simp [hneg1]
    have hmeas_inner : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪x, θ⟫ ≤ t} :=
      measurableSet_le (continuous_id.inner continuous_const).measurable measurable_const
    have hind_ω : (fun x ↦ indE (x, ω)) =
        ((EuclideanSpace.signFlip ε) ⁻¹' {x | ⟪x, θ⟫ ≤ t}).indicator 1 := by
      ext x; by_cases hx : ⟪EuclideanSpace.signFlip ε x, θ⟫ ≤ t <;> simp [indE, S, hsum_eq, hx]
    rw [hind_ω,
      integral_indicator_one ((EuclideanSpace.signFlip ε).continuous.measurable hmeas_inner),
      measureReal_def, (hsym ε).measure_preimage hmeas_inner.nullMeasurableSet, ← measureReal_def]
  refine ⟨hindE_int.integral_prod_left.congr (ae_of_all _ hslice_x), ?_⟩
  have hfub1 := integral_prod indE hindE_int
  have hfub2 := integral_prod_symm indE hindE_int
  rw [integral_congr_ae hae_slice_ω, integral_const, probReal_univ, one_smul] at hfub2
  simp_rw [hslice_x] at hfub1
  exact hfub2.symm.trans hfub1

private lemma conditional_berryEsseen_bound {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hV : 0 < ∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2) :
    |rademacherSeqMeasure.real
        {ω | ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω ≤ t} -
      cdf (gaussianReal 0 1) (t / √(∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2))| ≤
      27 * (∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2) ^ (-(3 / 2 : ℝ)) *
        ∑ i : Fin n, |θ i| ^ 3 * |x i| ^ 3 := by
  let P := rademacherSeqMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := weightedRademacherTerm θ x
  let c : ℕ → ℝ := fun j ↦ if hj : j < n then θ ⟨j, hj⟩ * x ⟨j, hj⟩ else 0
  have hX_eq (j : ℕ) (ω : ℕ → ℝ) : X j ω = c j * ω j := by
    by_cases hj : j < n <;> simp [X, weightedRademacherTerm, c, hj]
  have hind_X : iIndepFun ((Finset.range n).restrict X) P := by
    have hind_W : iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun _ (r : ℝ) ↦ r) fun _ ↦ measurable_id
    have hc := hind_W.comp (fun j r ↦ c j * r) (fun j ↦ measurable_const_mul (c j))
    rw [show (fun j ↦ (fun r ↦ c j * r) ∘ fun ω : ℕ → ℝ ↦ ω j) = X by
      ext j ω; exact (hX_eq j ω).symm] at hc
    exact hc.restrict (Finset.range n)
  have hX_meas (j : ℕ) (_ : j < n) : AEMeasurable (X j) P :=
    (funext (hX_eq j)) ▸ (measurable_const.mul (measurable_pi_apply j)).aemeasurable
  have hint3 (j : ℕ) (_ : j < n) : Integrable (fun ω ↦ |X j ω| ^ 3) P := by
    rw [show (fun ω : ℕ → ℝ ↦ |X j ω| ^ 3) = fun ω ↦ |c j| ^ 3 * |ω j| ^ 3 by
      ext ω; rw [hX_eq, abs_mul, mul_pow]]
    exact ((integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp
      ((rademacherSeq_coord_props j).1.map_eq ▸
        TauCeti.Probability.integrable_rademacherMeasure _)).const_mul _
  have hmean (j : ℕ) (_ : j < n) : ∫ ω, X j ω ∂P = 0 := by
    simp_rw [hX_eq j]; rw [integral_const_mul, (rademacherSeq_coord_props j).2.1, mul_zero]
  have hsum2 : ∑ j ∈ Finset.range n, ∫ ω, (X j ω) ^ 2 ∂P = ∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, (X j ω) ^ 2 ∂P)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun ω : ℕ → ℝ ↦ (X i.val ω) ^ 2) =
        fun ω ↦ ((θ i) ^ 2 * (x i) ^ 2) * (ω i.val) ^ 2 by
      ext ω; rw [hX_eq]; simp only [c, i.isLt, ↓reduceDIte]; ring,
      integral_const_mul, (rademacherSeq_coord_props i.val).2.2.1, mul_one]
  have hsum3 : ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P = ∑ i : Fin n, |θ i| ^ 3 * |x i| ^ 3 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, |X j ω| ^ 3 ∂P)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun ω : ℕ → ℝ ↦ |X i.val ω| ^ 3) =
        fun ω ↦ (|θ i| ^ 3 * |x i| ^ 3) * |ω i.val| ^ 3 by
      ext ω; rw [hX_eq]; simp only [c, i.isLt, ↓reduceDIte, abs_mul, mul_pow],
      integral_const_mul, (rademacherSeq_coord_props i.val).2.2.2.1, mul_one]
  have hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, (X j ω) ^ 2 ∂P := hsum2.symm ▸ hV
  have hsqrt_pos : 0 < √(∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2) := Real.sqrt_pos.mpr hV
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX_meas hind_X hint3 hmean hB
    (t / √(∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2))
  have hset : {ω : ℕ → ℝ | (√(∑ j ∈ Finset.range n, ∫ ω', (X j ω') ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range n, X j ω ≤ t / √(∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2)} =
      {ω : ℕ → ℝ | ∑ j ∈ Finset.range n, X j ω ≤ t} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsum2, inv_mul_le_iff₀ hsqrt_pos,
      mul_div_cancel₀ _ hsqrt_pos.ne']
  rwa [hset, hsum2, hsum3] at hbe

private lemma rpow_neg_three_halves_le_of_half_sq_le {v σ : ℝ} (hσ : 0 < σ)
    (hv : σ ^ 2 / 2 ≤ v) : v ^ (-(3 / 2 : ℝ)) ≤ 2 * √2 / σ ^ 3 := by
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hv (by norm_num)).trans_eq ?_
  have hpos_div : 0 < σ / √2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  rw [show σ ^ 2 / 2 = (σ / √2) ^ 2 by rw [div_pow, Real.sq_sqrt zero_le_two],
    ← Real.rpow_natCast (σ / √2) 2, ← Real.rpow_mul hpos_div.le,
    show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hpos_div.le, Real.rpow_natCast, div_pow, inv_div,
    show (√2) ^ 3 = 2 * √2 by calc (√2) ^ 3 = (√2) ^ 2 * √2 := by ring
      _ = 2 * √2 := by rw [Real.sq_sqrt zero_le_two]]

private lemma pointwise_meckes_error_bound {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    let V : ℝ := ∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2
    |rademacherSeqMeasure.real {ω | ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω ≤ t} -
      cdf (gaussianReal 0 1) (t / σ)| ≤
      ({y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, (θ i) ^ 2 * (y i) ^ 2 < σ ^ 2 / 2}.indicator 1
        x) + (54 * √2 / σ ^ 3) * (∑ i : Fin n, |θ i| ^ 3 * |x i| ^ 3) +
      (2 / σ ^ 2) * |V - σ ^ 2| := by
  intro V
  let Bset : Set (EuclideanSpace ℝ (Fin n)) := {y | ∑ i : Fin n, (θ i) ^ 2 * (y i) ^ 2 < σ ^ 2 / 2}
  let F_x := rademacherSeqMeasure.real
    {ω | ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω ≤ t}
  have hg₂_nn : 0 ≤ (54 * √2 / σ ^ 3) * ∑ i : Fin n, |θ i| ^ 3 * |x i| ^ 3 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hg₃_nn : 0 ≤ (2 / σ ^ 2) * |V - σ ^ 2| := mul_nonneg (by positivity) (abs_nonneg _)
  by_cases hxB : x ∈ Bset
  · rw [indicator_of_mem hxB 1, Pi.one_apply]
    have hF1 : F_x ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have habs1 : |F_x - cdf (gaussianReal 0 1) (t / σ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [ (measureReal_nonneg : 0 ≤ F_x), cdf_le_one (gaussianReal 0 1) (t / σ) ],
       by linarith [ cdf_nonneg (gaussianReal 0 1) (t / σ) ]⟩
    change |F_x - cdf (gaussianReal 0 1) (t / σ)| ≤ _; linarith
  · rw [indicator_of_notMem hxB 1]
    have hVx_ge : σ ^ 2 / 2 ≤ V := not_lt.mp hxB
    have hVx_pos : 0 < V := lt_of_lt_of_le (by positivity) hVx_ge
    have hbe : |F_x - cdf (gaussianReal 0 1) (t / √V)| ≤
        (54 * √2 / σ ^ 3) * ∑ i : Fin n, |θ i| ^ 3 * |x i| ^ 3 :=
      ((conditional_berryEsseen_bound θ x t hVx_pos).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rpow_neg_three_halves_le_of_half_sq_le hσ hVx_ge) (by norm_num))
        (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans_eq (by ring)
    have hv_half : (1 / 2 : ℝ) ≤ V / σ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hσ)]; linarith
    have hu_scale : (t / σ) / √(V / σ ^ 2) = t / √V := by
      rw [Real.sqrt_div hVx_pos.le, Real.sqrt_sq hσ.le, div_div_div_cancel_right₀ hσ.ne']
    have hscale := abs_cdf_gaussianReal_div_sqrt_sub_le (t / σ) hv_half
    rw [hu_scale, show |V / σ ^ 2 - 1| = |V - σ ^ 2| / σ ^ 2 by
      rw [show V / σ ^ 2 - 1 = (V - σ ^ 2) / σ ^ 2 by field_simp [hσ.ne'], abs_div,
        abs_of_pos (sq_pos_of_pos hσ)]] at hscale
    have htri := abs_sub_le F_x (cdf (gaussianReal 0 1) (t / √V)) (cdf (gaussianReal 0 1) (t / σ))
    change |F_x - cdf (gaussianReal 0 1) (t / σ)| ≤ _
    linarith [hscale.trans_eq (by ring : 2 * (|V - σ ^ 2| / σ ^ 2) = (2 / σ ^ 2) * |V - σ ^ 2|)]

/-- **Meckes–Meckes quantitative normal approximation (pointwise form)**: let `μ` be a probability
measure on `EuclideanSpace ℝ (Fin n)` invariant under every coordinate sign reflection
`PaperLib.EuclideanSpace.signFlip ε`, with common positive coordinate variance `σ ^ 2` (`σ > 0`),
fourth moments bounded by `6 * σ ^ 4`, and pairwise nonpositive square covariances
`cov(X_i^2, X_j^2) ≤ 0` for `i ≠ j`. Then for every unit vector `θ` (`‖θ‖ = 1`) and every
threshold `t : ℝ`,
`|μ.real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 ⟨σ ^ 2, _⟩) t| ≤ 214 * ‖θ‖_3 ^ (3 / 2)`. -/
theorem abs_measureReal_inner_le_sub_cdf_gaussianReal_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hsym : ∀ ε : Fin n → Bool, MeasurePreserving (EuclideanSpace.signFlip ε) μ μ)
    {σ : ℝ} (hσ : 0 < σ)
    (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) μ ≤ 0)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) (t : ℝ) :
    |μ.real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) t| ≤
      214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨_, _, _, _, hsum4_le_3, _, _, hsqrt4_le, hsum3_le⟩ :=
    EuclideanSpace.unit_sphere_lp_bounds hθ
  set u : ℝ := t / σ; rw [cdf_gaussianReal_zero_eq_cdf_std hσ t]
  obtain ⟨hint_F, hcond_eq⟩ := rademacher_conditioning_eq hsym θ t
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    rademacherSeqMeasure.real {ω | ∑ j ∈ Finset.range n, weightedRademacherTerm θ x j ω ≤ t}
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : Fin n, (θ i) ^ 2 * (x i) ^ 2
  let Bset : Set (EuclideanSpace ℝ (Fin n)) := {x | V x < σ ^ 2 / 2}
  have hV_cont : Continuous V := by dsimp only [V]; fun_prop
  have hBset_meas : MeasurableSet Bset := measurableSet_lt hV_cont.measurable measurable_const
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := Bset.indicator 1
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (54 * √2 / σ ^ 3) * ∑ i : Fin n, |θ i| ^ 3 * |x i| ^ 3
  let g₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (2 / σ ^ 2) * |V x - σ ^ 2|
  have hLp_sq := memLp_coord_sq_of_integrable_pow_four hm4
  have hLp_V : MemLp V 2 μ := by
    rw [show V = ∑ i : Fin n, fun x : EuclideanSpace ℝ (Fin n) ↦ (θ i) ^ 2 * (x i) ^ 2 by
      ext x; simp [V]]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ (hLp_sq i).const_mul ((θ i) ^ 2)
  have hmean_V : ∫ x, V x ∂μ = σ ^ 2 :=
    integral_sum_sq_mul_coord_sq_eq (fun i ↦ (hLp_sq i).integrable one_le_two) hvar hθ
  have hint_g₁ : Integrable g₁ μ := (integrable_const (1 : ℝ)).indicator hBset_meas
  have hint_cube := fun i ↦ (integrable_and_abs_coord_pow_three_le hσ.le hm4 hvar hfour i).1
  have hint_g₂ : Integrable g₂ μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hint_cube i).const_mul (|θ i| ^ 3)).const_mul _
  have hLp_absV : MemLp (fun x ↦ |V x - σ ^ 2|) 2 μ := (hLp_V.sub (memLp_const (σ ^ 2))).abs
  have hint_g₃ : Integrable g₃ μ := (hLp_absV.integrable one_le_two).const_mul (2 / σ ^ 2)
  have hdom : |μ.real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 1) u| ≤
      (∫ x, g₁ x ∂μ) + (∫ x, g₂ x ∂μ) + ∫ x, g₃ x ∂μ := by
    rw [show μ.real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 1) u =
        ∫ x, (F x - cdf (gaussianReal 0 1) u) ∂μ by
      rw [integral_sub hint_F (integrable_const _), integral_const, probReal_univ, one_smul,
        ← hcond_eq]]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := integral_mono (hint_F.sub (integrable_const _)).norm
      ((hint_g₁.fun_add hint_g₂).fun_add hint_g₃)
      (fun x ↦ pointwise_meckes_error_bound hσ θ x t)
    rwa [integral_add (hint_g₁.fun_add hint_g₂) hint_g₃, integral_add hint_g₁ hint_g₂] at hmono
  have hI₁ : ∫ x, g₁ x ∂μ ≤ 20 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
    rw [show ∫ x, g₁ x ∂μ = μ.real Bset from integral_indicator_one hBset_meas]
    have hsub : Bset ⊆ {x | σ ^ 2 / 2 ≤ |V x - ∫ y, V y ∂μ|} := fun x hx ↦ by
      have hx' : V x < σ ^ 2 / 2 := hx; change σ ^ 2 / 2 ≤ |V x - ∫ y, V y ∂μ|; rw [hmean_V]
      exact (by linarith : σ ^ 2 / 2 ≤ -(V x - σ ^ 2)).trans (neg_le_abs _)
    have hcheb := meas_ge_le_variance_div_sq hLp_V (by positivity : 0 < σ ^ 2 / 2)
    have hstep : μ.real Bset ≤ 20 * ∑ i : Fin n, (θ i) ^ 4 := by
      calc μ.real Bset ≤ μ.real {x | σ ^ 2 / 2 ≤ |V x - ∫ y, V y ∂μ|} := measureReal_mono hsub
        _ ≤ variance V μ / (σ ^ 2 / 2) ^ 2 := by
            rw [measureReal_def]
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
              (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
        _ ≤ (5 * σ ^ 4 * ∑ i : Fin n, (θ i) ^ 4) / (σ ^ 2 / 2) ^ 2 :=
            div_le_div_of_nonneg_right (variance_sum_sq_mul_coord_sq_le hm4 hvar hfour hcov θ)
              (sq_nonneg _)
        _ = 20 * ∑ i : Fin n, (θ i) ^ 4 := by field_simp [hσ.ne']; ring
    exact hstep.trans (mul_le_mul_of_nonneg_left (hsum4_le_3.trans hsum3_le) (by norm_num))
  have hI₂ : ∫ x, g₂ x ∂μ ≤ 189 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
    dsimp only [g₂]; rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (hint_cube i).const_mul (|θ i| ^ 3)]
    simp_rw [integral_const_mul]
    have hsum_m3 : ∑ i : Fin n, |θ i| ^ 3 * ∫ x, |x i| ^ 3 ∂μ ≤
        √6 * σ ^ 3 * ∑ i : Fin n, |θ i| ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      linarith [mul_le_mul_of_nonneg_left
        (integrable_and_abs_coord_pow_three_le hσ.le hm4 hvar hfour i).2
        (pow_nonneg (abs_nonneg (θ i)) 3)]
    have hrad : (54 * √2 / σ ^ 3) * (√6 * σ ^ 3) ≤ 189 := by
      have hsq12 : √2 * √6 ≤ 7 / 2 :=
        (Real.sqrt_mul zero_le_two 6).symm ▸ Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [show (54 * √2 / σ ^ 3) * (√6 * σ ^ 3) = 54 * (√2 * √6) by field_simp [hσ.ne']]; linarith
    calc (54 * √2 / σ ^ 3) * ∑ i : Fin n, |θ i| ^ 3 * ∫ x, |x i| ^ 3 ∂μ
        ≤ ((54 * √2 / σ ^ 3) * (√6 * σ ^ 3)) * ∑ i : Fin n, |θ i| ^ 3 :=
          (mul_le_mul_of_nonneg_left hsum_m3 (by positivity)).trans_eq (by ring)
      _ ≤ 189 * ∑ i : Fin n, |θ i| ^ 3 :=
          mul_le_mul_of_nonneg_right hrad (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3)
      _ ≤ 189 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum3_le (by norm_num)
  have hI₃ : ∫ x, g₃ x ∂μ ≤ 5 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
    dsimp only [g₃]; rw [integral_const_mul]
    have hcs_sq : (∫ x, |V x - σ ^ 2| ∂μ) ^ 2 ≤ 5 * σ ^ 4 * ∑ i : Fin n, (θ i) ^ 4 := by
      have hvn := variance_nonneg (fun x ↦ |V x - σ ^ 2|) μ; rw [variance_eq_sub hLp_absV] at hvn
      have hsq_eq : ∫ x, (((fun y ↦ |V y - σ ^ 2|) ^ 2) x) ∂μ = variance V μ := by
        rw [variance_eq_integral hLp_V.aemeasurable, hmean_V]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Pi.pow_apply, sq_abs])
      linarith [variance_sum_sq_mul_coord_sq_le hm4 hvar hfour hcov θ]
    have hl1 : ∫ x, |V x - σ ^ 2| ∂μ ≤ √5 * σ ^ 2 * √(∑ i : Fin n, (θ i) ^ 4) :=
      (Real.le_sqrt_of_sq_le hcs_sq).trans_eq (by rw [Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num), show σ ^ 4 = (σ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg σ)])
    have hsqrt5 : 2 * √5 ≤ 5 := by
      linarith [show √5 ≤ 5 / 2 from Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩]
    calc (2 / σ ^ 2) * ∫ x, |V x - σ ^ 2| ∂μ
        ≤ (2 * √5) * √(∑ i : Fin n, (θ i) ^ 4) :=
          (mul_le_mul_of_nonneg_left hl1 (by positivity)).trans_eq (by field_simp [hσ.ne'])
      _ ≤ 5 * √(∑ i : Fin n, (θ i) ^ 4) := mul_le_mul_of_nonneg_right hsqrt5 (Real.sqrt_nonneg _)
      _ ≤ 5 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt4_le (by norm_num)
  linarith

/-- **Meckes–Meckes quantitative central limit theorem (Kolmogorov `sSup` form)**: under coordinate
sign-flip invariance, common positive coordinate variance `σ ^ 2` (`σ > 0`), fourth-moment control
`E[X_i^4] ≤ 6 * σ ^ 4`, and pairwise nonpositive square covariances `cov(X_i^2, X_j^2) ≤ 0`, every
unit vector `θ` (`‖θ‖ = 1`) satisfies
`sSup_t |μ.real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 ⟨σ ^ 2, _⟩) t| ≤ 214 * ‖θ‖_3 ^ (3 / 2)`. -/
theorem sSup_abs_measureReal_inner_le_sub_cdf_gaussianReal_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hsym : ∀ ε : Fin n → Bool, MeasurePreserving (EuclideanSpace.signFlip ε) μ μ)
    {σ : ℝ} (hσ : 0 < σ) (hm4 : ∀ i : Fin n, Integrable (fun x ↦ (x i) ^ 4) μ)
    (hvar : ∀ i : Fin n, ∫ x, (x i) ^ 2 ∂μ = σ ^ 2)
    (hfour : ∀ i : Fin n, ∫ x, (x i) ^ 4 ∂μ ≤ 6 * σ ^ 4)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) μ ≤ 0)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    sSup (Set.range fun t : ℝ ↦
        |μ.real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) t|) ≤
      214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦
    ht ▸ abs_measureReal_inner_le_sub_cdf_gaussianReal_le hsym hσ hm4 hvar hfour hcov hθ t

end MeckesCLT

end PaperLib.ProbabilityTheory

/-! ### 4. Projection Density Integral Bridge for Log-Concave Measures -/

namespace PaperLib.MeasureTheory

section ProjectionDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any log-concave probability measure `μ` on a finite-dimensional real inner product space
`E` and any nonzero vector `θ ≠ 0`, the linear functional `x ↦ ⟪x, θ⟫` admits a probability density
function with respect to Lebesgue measure `volume` on `ℝ`. -/
theorem IsLogConcaveMeasure.hasPDF_inner {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    {θ : E} (hθ : θ ≠ 0) : HasPDF (fun x : E ↦ ⟪x, θ⟫) μ volume := by
  obtain ⟨_, f, hf_meas, _, hmap⟩ :=
    (isLogConcaveMeasure_def _).mp (IsLogConcaveMeasure.map_inner hμ hθ)
  exact hasPDF_of_map_eq_withDensity
    (continuous_id.inner continuous_const).measurable.aemeasurable f hf_meas.aemeasurable hmap

/-- For any log-concave probability measure `μ` on `E`, nonzero direction `θ ≠ 0`, and threshold
`t : ℝ`, the real-valued marginal density `s ↦ (pdf (fun x ↦ ⟪x, θ⟫) μ volume s).toReal` is
Lebesgue integrable on `(-∞, t]`. -/
theorem IsLogConcaveMeasure.integrableOn_Iic_pdf_inner {μ : Measure E}
    (hμ : IsLogConcaveMeasure μ) {θ : E} (hθ : θ ≠ 0) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (pdf (fun x : E ↦ ⟪x, θ⟫) μ volume s).toReal) (Iic t) volume := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hpdf : HasPDF (fun x : E ↦ ⟪x, θ⟫) μ volume := IsLogConcaveMeasure.hasPDF_inner hμ hθ
  rw [← integrable_indicator_iff measurableSet_Iic]
  have heq : (Iic t).indicator (fun s : ℝ ↦ (pdf (fun x : E ↦ ⟪x, θ⟫) μ volume s).toReal) =
      fun s ↦ (pdf (fun x : E ↦ ⟪x, θ⟫) μ volume s).toReal • (Iic t).indicator (1 : ℝ → ℝ) s := by
    ext s; by_cases hs : s ∈ Iic t <;> simp [hs]
  have hf_meas : AEStronglyMeasurable ((Iic t).indicator (1 : ℝ → ℝ)) volume :=
    (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  rw [heq, pdf.integrable_pdf_smul_iff (X := fun x : E ↦ ⟪x, θ⟫) (μ := volume) hf_meas]
  exact (integrable_const (1 : ℝ)).indicator
    (measurableSet_le (continuous_id.inner continuous_const).measurable measurable_const)

/-- For any log-concave probability measure `μ` on `E`, nonzero direction `θ ≠ 0`, and threshold
`t : ℝ`, integrating `(pdf (fun x ↦ ⟪x, θ⟫) μ volume s).toReal` over `(-∞, t]` recovers the real
sublevel measure `μ.real {x | ⟪x, θ⟫ ≤ t}`. -/
theorem IsLogConcaveMeasure.setIntegral_Iic_pdf_inner_eq_measureReal {μ : Measure E}
    (hμ : IsLogConcaveMeasure μ) {θ : E} (hθ : θ ≠ 0) (t : ℝ) :
    ∫ s in Iic t, (pdf (fun x : E ↦ ⟪x, θ⟫) μ volume s).toReal = μ.real {x : E | ⟪x, θ⟫ ≤ t} := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hpdf : HasPDF (fun x : E ↦ ⟪x, θ⟫) μ volume := IsLogConcaveMeasure.hasPDF_inner hμ hθ
  rw [← integral_indicator measurableSet_Iic]
  have heq : (Iic t).indicator (fun s : ℝ ↦ (pdf (fun x : E ↦ ⟪x, θ⟫) μ volume s).toReal) =
      fun s ↦ (pdf (fun x : E ↦ ⟪x, θ⟫) μ volume s).toReal • (Iic t).indicator (1 : ℝ → ℝ) s := by
    ext s; by_cases hs : s ∈ Iic t <;> simp [hs]
  have hf_meas : AEStronglyMeasurable ((Iic t).indicator (1 : ℝ → ℝ)) volume :=
    (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  rw [heq]; dsimp only
  rw [pdf.integral_pdf_smul (X := fun x : E ↦ ⟪x, θ⟫) (μ := volume) hf_meas]
  exact integral_indicator_one
    (measurableSet_le (continuous_id.inner continuous_const).measurable measurable_const)

end ProjectionDensity

end PaperLib.MeasureTheory

/-! ### 5. Normal Approximation for Isotropic Unconditional Convex Bodies -/

namespace PaperLib.Convex

open _root_.Convex

private lemma finrank_pos_of_ne_zero {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [finrank_euclideanSpace_fin]
  by_contra hn0; obtain rfl := Nat.eq_zero_of_not_pos hn0; exact hθ (Subsingleton.elim θ 0)

private lemma integrable_coord_pow_four_of_isLogConcaveMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsLogConcaveMeasure μ) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 4) μ := by
  refine (hμ.integrable_norm_pow 4).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (x i) ^ 4)]
  calc (x i) ^ 4 = |x i| ^ 4 := by
        calc (x i) ^ 4 = (|x i| ^ 2) ^ 2 := by rw [sq_abs]; ring
          _ = |x i| ^ 4 := by ring
    _ ≤ ‖x‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x i) 4

/-- **Quantitative normal approximation for isotropic unconditional convex bodies (CDF form)**: if
`K ⊆ EuclideanSpace ℝ (Fin n)` is an unconditional full-dimensional convex body in isotropic
position whose uniform probability measure satisfies `cov(X_i^2, X_j^2) ≤ 0` for `i ≠ j`, then
for every unit vector `θ` (`‖θ‖ = 1`),
`sSup_t |(uniformBodyMeasure K).real {x | ⟪x, θ⟫ ≤ t} - Φ(t / L_K)| ≤ 214 * ‖θ‖_3 ^ (3 / 2)`. -/
theorem sSup_abs_measureReal_inner_uniformBodyMeasure_sub_cdf_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K)
    (hiso : IsIsotropic K)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j →
      covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) (uniformBodyMeasure K) ≤ 0)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    sSup (Set.range fun t : ℝ ↦
        |(uniformBodyMeasure K).real {x | ⟪x, θ⟫ ≤ t} -
          cdf (gaussianReal 0 ⟨(isotropicConstant K) ^ 2, sq_nonneg _⟩) t|) ≤
      214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
  have hθ_ne : θ ≠ 0 := fun h0 ↦ by simp [h0] at hθ
  have hlc : IsLogConcaveMeasure (uniformBodyMeasure K) :=
    isLogConcaveMeasure_uniformBodyMeasure hK.convex hK.isCompact hK.nonempty_interior
  have hprob : IsProbabilityMeasure (uniformBodyMeasure K) := hlc.isProbabilityMeasure
  have hL_pos : 0 < isotropicConstant K := lt_of_lt_of_le (by positivity)
    (inv_four_sqrt_pi_exp_le_isotropicConstant (finrank_pos_of_ne_zero hθ_ne) hK.isCompact
      hK.nonempty_interior)
  exact PaperLib.ProbabilityTheory.sSup_abs_measureReal_inner_le_sub_cdf_gaussianReal_le
    hunc.measurePreserving_signFlip_uniformBodyMeasure hL_pos
    (integrable_coord_pow_four_of_isLogConcaveMeasure hlc)
    (IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq hK.isCompact hiso)
    (hunc.integral_uniformBodyMeasure_coord_pow_four_le_six_mul hK hiso) hcov hθ

/-- **Quantitative normal approximation for isotropic unconditional convex bodies (density-integral
form)**: under the hypotheses of
`PaperLib.Convex.sSup_abs_measureReal_inner_uniformBodyMeasure_sub_cdf_le`, the integrated
difference between the marginal density of `⟪X, θ⟫` and the Gaussian density of variance
`(isotropicConstant K) ^ 2` over `(-∞, t]` is uniformly bounded by `214 * ‖θ‖_3 ^ (3 / 2)`. -/
theorem sSup_abs_setIntegral_Iic_pdf_inner_sub_gaussianPDFReal_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K)
    (hiso : IsIsotropic K)
    (hcov : ∀ ⦃i j : Fin n⦄, i ≠ j →
      covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2) (uniformBodyMeasure K) ≤ 0)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    sSup (Set.range fun t : ℝ ↦
        |∫ s in Iic t,
          ((pdf (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫)
              (uniformBodyMeasure K) volume s).toReal -
            gaussianPDFReal 0 (⟨(isotropicConstant K) ^ 2, sq_nonneg _⟩ : ℝ≥0) s)|) ≤
      214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
  have hθ_ne : θ ≠ 0 := fun h0 ↦ by simp [h0] at hθ
  have hlc := isLogConcaveMeasure_uniformBodyMeasure hK.convex hK.isCompact hK.nonempty_interior
  have hL_pos : 0 < isotropicConstant K := lt_of_lt_of_le (by positivity)
    (inv_four_sqrt_pi_exp_le_isotropicConstant (finrank_pos_of_ne_zero hθ_ne) hK.isCompact
      hK.nonempty_interior)
  set v : ℝ≥0 := ⟨(isotropicConstant K) ^ 2, sq_nonneg _⟩
  have hrange : (Set.range fun t : ℝ ↦ |∫ s in Iic t,
        ((pdf (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫)
          (uniformBodyMeasure K) volume s).toReal - gaussianPDFReal 0 v s)|) =
      Set.range fun t : ℝ ↦
        |(uniformBodyMeasure K).real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 v) t| := by
    congr 1; ext t
    rw [integral_sub
        (PaperLib.MeasureTheory.IsLogConcaveMeasure.integrableOn_Iic_pdf_inner hlc hθ_ne t)
        (integrable_gaussianPDFReal 0 v).integrableOn,
      PaperLib.MeasureTheory.IsLogConcaveMeasure.setIntegral_Iic_pdf_inner_eq_measureReal
        hlc hθ_ne t,
      PaperLib.ProbabilityTheory.integral_Iic_gaussianPDFReal_zero_eq_cdf hL_pos t]
  rw [hrange]
  exact sSup_abs_measureReal_inner_uniformBodyMeasure_sub_cdf_le hK hunc hiso hcov hθ

/-- Along the main diagonal direction `θ = (n ^ (-1 / 2), ..., n ^ (-1 / 2))` in dimension
`n ≥ 1`, one has `‖θ‖ = 1` and `‖θ‖_3 ^ (3 / 2) = n ^ (-1 / 4)`. -/
theorem norm_const_inv_sqrt_and_toLp_three_rpow {n : ℕ} (hn : 1 ≤ n) :
    let θ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (√(n : ℝ))⁻¹
    ‖θ‖ = 1 ∧ ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro θ; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [θ, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  refine ⟨by nlinarith [norm_nonneg θ], ?_⟩
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, θ, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)), Real.rpow_ofNat, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : (n : ℝ) * ((√(n : ℝ))⁻¹) ^ 3 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  rw [hsum_eq, ← Real.rpow_mul (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
  congr 1; norm_num

end PaperLib.Convex

end
