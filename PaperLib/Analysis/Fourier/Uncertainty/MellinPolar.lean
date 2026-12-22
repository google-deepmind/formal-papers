module

public import PaperLib.Analysis.Fourier.HankelTransform
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Two-Dimensional Log-Polar Angular-Mode Decomposition and Mellin–Plancherel Identities

This module develops two-dimensional polar/log-polar angular-mode decompositions and
one-dimensional Mellin–Fourier Plancherel identities for complex-valued Schwartz functions on
`EuclideanSpace ℝ (Fin 2)`, reusing the polar parameterization `MeasureTheory.polarVec2D` and polar
disintegration from `PaperLib.Analysis.Fourier.HankelTransform`.

## Main declarations

* `SchwartzMap.integrable_inv_norm_mul_finTwo`,
  `SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo`:
  integrability of `x ↦ ‖x‖⁻¹ * ‖f x‖` and `x ↦ Real.log ‖x‖ * ‖f x‖ ^ 2` for 2D Schwartz
  functions `f`.
* `SchwartzMap.logPolarLift`, `SchwartzMap.angularModeLift`, `SchwartzMap.mellinMode`:
  log-polar lift `(u, θ) ↦ e^u f(e^u cos θ, e^u sin θ)`, its `k`-th angular Fourier mode
  `c_k(f)(u)`, and its one-dimensional Mellin–Fourier mode `M_k(f)(τ)`.
* `SchwartzMap.integral_norm_sq_eq_tsum_angularModeLift`,
  `SchwartzMap.integral_log_norm_mul_norm_sq_eq_tsum_angularModeLift`:
  Parseval/Tonelli decompositions of `∫ ‖f‖²` and `∫ log ‖x‖ * ‖f x‖²` across angular modes.
* `SchwartzMap.hasDerivAt_mellinMode`, `SchwartzMap.plancherel_mellinMode_norm_sq`,
  `SchwartzMap.plancherel_mellinMode_log`:
  differentiability of `M_k(f)` and one-dimensional Mellin–Plancherel identities.
* `SchwartzMap.holoCoord`, `SchwartzMap.continuous_holoCoord`, `SchwartzMap.norm_holoCoord`,
  `SchwartzMap.hasTemperateGrowth_holoCoord_pow`, `SchwartzMap.integral_mellin_weighted`:
  complex linear coordinate `z_s(x) = x₀ + i s x₁` and weighted harmonic-polynomial Mellin
  pairing `∫ f(x) * star (z_s(x))^m * ‖x‖^{-(m + 1 + i τ)} = 2π M_k(f)(τ)`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace

namespace SchwartzMap

/-! ### Section 1: Integrability of singular weights in 2D -/

private lemma abs_log_le_add_inv {r : ℝ} (hr : 0 < r) : |Real.log r| ≤ r + r⁻¹ := by
  by_cases h1 : 1 ≤ r
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hle := Real.log_le_sub_one_of_pos hr
    have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    linarith
  · push Not at h1
    rw [abs_of_neg (Real.log_neg hr h1), ← Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    linarith

private lemma exists_bound_schwartz_finTwo (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖f x‖ ≤ C ∧ ‖x‖ ^ 2 * ‖f x‖ ≤ C ∧ ‖x‖ ^ 3 * ‖f x‖ ≤ C := by
  let C0 := SchwartzMap.seminorm ℝ 0 0 f
  let C2 := SchwartzMap.seminorm ℝ 2 0 f
  let C3 := SchwartzMap.seminorm ℝ 3 0 f
  refine ⟨max 0 (max C0 (max C2 C3)), le_max_left _ _, fun x ↦ ?_⟩
  have h0 : ‖f x‖ ≤ C0 := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 f x
  have h2 : ‖x‖ ^ 2 * ‖f x‖ ≤ C2 := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 2 0 f x
  have h3 : ‖x‖ ^ 3 * ‖f x‖ ≤ C3 := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 3 0 f x
  refine ⟨h0.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    h2.trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)),
    h3.trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))⟩

private lemma integrableOn_inv_one_add_sq_Ioi :
    IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine (ContinuousOn.integrableOn_Icc (f := fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) ?_).mono_set
      Ioc_subset_Icc_self
    refine ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl ?_
    linarith [hr.1]
  · have h := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)
    refine h.mono' ?_ ?_
    · refine (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl ?_).aestronglyMeasurable
        measurableSet_Ioi
      linarith [mem_Ioi.mp hr]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : (1 : ℝ) < r := hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

/-- For every 2D complex-valued Schwartz function `f`, `x ↦ ‖x‖⁻¹ * ‖f x‖` is integrable with
respect to Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_inv_norm_mul_finTwo (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹ * ‖f x‖) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_finTwo f
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ (4 * C) * (1 + p.1) ^ (-2 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have hmul : Integrable (fun p : ℝ × ℝ ↦ ((4 * C) * (1 + p.1) ^ (-2 : ℝ)) * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) :=
      (integrableOn_inv_one_add_sq_Ioi.const_mul (4 * C)).mul_prod
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (‖polarVec2D p.1 p.2‖⁻¹ * ‖f (polarVec2D p.1 p.2)‖))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ‖polarVec2D p.1 p.2‖⁻¹ :=
      (continuous_norm.comp continuous_polarVec2D).measurable.inv
    have h2 : Measurable fun p : ℝ × ℝ ↦ ‖f (polarVec2D p.1 p.2)‖ :=
      (continuous_norm.comp (f.continuous.comp continuous_polarVec2D)).measurable
    exact (measurable_fst.smul (h1.mul h2)).aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
    Real.norm_of_nonneg (norm_nonneg _)]
  have h0 := (hbd (polarVec2D p.1 p.2)).1
  have h2 := (hbd (polarVec2D p.1 p.2)).2.1
  rw [norm_polarVec2D_of_nonneg hr.le] at h2
  have hsq : (1 + p.1) ^ 2 * ‖f (polarVec2D p.1 p.2)‖ ≤ 4 * C := by
    have hle : (1 + p.1) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by nlinarith [sq_nonneg (p.1 - 1)]
    calc (1 + p.1) ^ 2 * ‖f (polarVec2D p.1 p.2)‖
        ≤ 2 * (1 + p.1 ^ 2) * ‖f (polarVec2D p.1 p.2)‖ := by gcongr
      _ = 2 * ‖f (polarVec2D p.1 p.2)‖ + 2 * (p.1 ^ 2 * ‖f (polarVec2D p.1 p.2)‖) := by ring
      _ ≤ 2 * C + 2 * C := by linarith
      _ = 4 * C := by ring
  have hpos : 0 < 1 + p.1 := by linarith
  rw [show (1 + p.1) ^ (-2 : ℝ) = ((1 + p.1) ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]]
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2), mul_comm]
  exact hsq

/-- For every 2D complex-valued Schwartz function `f`, `x ↦ Real.log ‖x‖ * ‖f x‖ ^ 2` is
integrable with respect to Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_log_norm_mul_norm_sq_finTwo (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖ * ‖f x‖ ^ 2) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_finTwo f
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ (8 * C ^ 2) * (1 + p.1) ^ (-2 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have hmul : Integrable (fun p : ℝ × ℝ ↦ ((8 * C ^ 2) * (1 + p.1) ^ (-2 : ℝ)) * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) :=
      (integrableOn_inv_one_add_sq_Ioi.const_mul (8 * C ^ 2)).mul_prod
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (Real.log ‖polarVec2D p.1 p.2‖ * ‖f (polarVec2D p.1 p.2)‖ ^ 2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ Real.log ‖polarVec2D p.1 p.2‖ :=
      Real.measurable_log.comp (continuous_norm.comp continuous_polarVec2D).measurable
    have h2 : Measurable fun p : ℝ × ℝ ↦ ‖f (polarVec2D p.1 p.2)‖ ^ 2 :=
      ((continuous_norm.comp (f.continuous.comp continuous_polarVec2D)).pow 2).measurable
    exact (measurable_fst.smul (h1.mul h2)).aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos hr, abs_of_nonneg (sq_nonneg ‖f (polarVec2D p.1 p.2)‖)]
  have hlog : p.1 * |Real.log p.1| ≤ p.1 ^ 2 + 1 := by
    calc p.1 * |Real.log p.1| ≤ p.1 * (p.1 + p.1⁻¹) :=
          mul_le_mul_of_nonneg_left (abs_log_le_add_inv hr) hr.le
      _ = p.1 ^ 2 + p.1 * p.1⁻¹ := by ring
      _ = p.1 ^ 2 + 1 := by rw [mul_inv_cancel₀ hr.ne']
  have h0 := (hbd (polarVec2D p.1 p.2)).1
  have h2 := (hbd (polarVec2D p.1 p.2)).2.1
  rw [norm_polarVec2D_of_nonneg hr.le] at h2
  have hpos : 0 < 1 + p.1 := by linarith
  have hpoly : (1 + p.1) ^ 2 * ((p.1 ^ 2 + 1) * ‖f (polarVec2D p.1 p.2)‖ ^ 2) ≤ 8 * C ^ 2 := by
    have h1 : (1 + p.1) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by nlinarith [sq_nonneg (p.1 - 1)]
    have h2' : (1 + p.1 ^ 2) * ‖f (polarVec2D p.1 p.2)‖ ≤ 2 * C := by linarith
    calc (1 + p.1) ^ 2 * ((p.1 ^ 2 + 1) * ‖f (polarVec2D p.1 p.2)‖ ^ 2)
        = (1 + p.1) ^ 2 * ((1 + p.1 ^ 2) * ‖f (polarVec2D p.1 p.2)‖ ^ 2) := by ring
      _ ≤ 2 * (1 + p.1 ^ 2) * ((1 + p.1 ^ 2) * ‖f (polarVec2D p.1 p.2)‖ ^ 2) := by gcongr
      _ = 2 * ((1 + p.1 ^ 2) * ‖f (polarVec2D p.1 p.2)‖) ^ 2 := by ring
      _ ≤ 2 * (2 * C) ^ 2 := by gcongr
      _ = 8 * C ^ 2 := by ring
  have hstep : p.1 * (|Real.log p.1| * ‖f (polarVec2D p.1 p.2)‖ ^ 2) ≤
      (p.1 ^ 2 + 1) * ‖f (polarVec2D p.1 p.2)‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlog (sq_nonneg _)
  refine hstep.trans ?_
  rw [show (1 + p.1) ^ (-2 : ℝ) = ((1 + p.1) ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]]
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2), mul_comm]
  exact hpoly

/-! ### Section 2: Log-polar lift, angular Fourier modes, and 1D Mellin–Fourier identities -/

/-- Log-polar lift `(u, θ) ↦ e^u * f(e^u cos θ, e^u sin θ)` of a 2D Schwartz function. -/
def logPolarLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (u θ : ℝ) : ℂ :=
  (Real.exp u : ℂ) * f (polarVec2D (Real.exp u) θ)

theorem logPolarLift_def (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    logPolarLift f = fun u θ ↦ (Real.exp u : ℂ) * f (polarVec2D (Real.exp u) θ) := by
  funext u θ; rw [logPolarLift]

@[simp, grind =] theorem logPolarLift_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (u θ : ℝ) :
    logPolarLift f u θ = (Real.exp u : ℂ) * f (polarVec2D (Real.exp u) θ) := by
  rw [logPolarLift]

/-- The `k`-th angular Fourier mode `u ↦ (2π)⁻¹ ∫₀^{2π} logPolarLift f u θ * e^{-i k θ} dθ`. -/
def angularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (u : ℝ) : ℂ :=
  AddCircle.fourierCoeffOn Real.two_pi_pos (logPolarLift f u) k

theorem angularModeLift_def (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    angularModeLift f k =
        fun u ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (logPolarLift f u) k := by
  funext u; rw [angularModeLift]

@[simp, grind =] theorem angularModeLift_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (k : ℤ) (u : ℝ) :
    angularModeLift f k u = AddCircle.fourierCoeffOn Real.two_pi_pos (logPolarLift f u) k := by
  rw [angularModeLift]

/-- The one-dimensional Mellin–Fourier mode
`τ ↦ ∫ u : ℝ, angularModeLift f k u * exp (-i τ u)`. -/
def mellinMode (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (τ : ℝ) : ℂ :=
  ∫ u : ℝ, angularModeLift f k u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))

theorem mellinMode_def (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    mellinMode f k = fun τ : ℝ ↦
      ∫ u : ℝ, angularModeLift f k u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
  funext τ; rw [mellinMode]

@[simp, grind =] theorem mellinMode_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (k : ℤ) (τ : ℝ) :
    mellinMode f k τ =
      ∫ u : ℝ, angularModeLift f k u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
  rw [mellinMode]

private lemma continuous_logPolarLift_right (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (u : ℝ) :
    Continuous (logPolarLift f u) := by
  have h1 : Continuous fun θ : ℝ ↦ f (polarVec2D (Real.exp u) θ) :=
    f.continuous.comp (continuous_polarVec2D.comp (continuous_const.prodMk continuous_id))
  exact continuous_const.mul h1

private lemma continuous_logPolarLift_left (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (θ : ℝ) :
    Continuous (fun u : ℝ ↦ logPolarLift f u θ) := by
  have h1 : Continuous fun u : ℝ ↦ f (polarVec2D (Real.exp u) θ) :=
    f.continuous.comp (continuous_polarVec2D.comp (Real.continuous_exp.prodMk continuous_const))
  exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul h1

private lemma angularModeLift_eq (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (u : ℝ) :
    angularModeLift f k u =
      (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        logPolarLift f u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [angularModeLift_apply, AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  rw [smul_eq_mul, AddCircle.fourier_coe_apply, mul_comm]
  congr 2
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]
  ring

private lemma norm_logPolarLift_le (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ u θ : ℝ, ‖logPolarLift f u θ‖ ≤ C * Real.exp (-|u|) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_finTwo f
  refine ⟨C, hC, fun u θ ↦ ?_⟩
  rw [logPolarLift_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, Real.exp_neg]
    have h2 := (hbd (polarVec2D (Real.exp u) θ)).2.1
    rw [norm_polarVec2D_of_nonneg (Real.exp_pos u).le] at h2
    have he : 0 < Real.exp u := Real.exp_pos u
    rw [← div_eq_mul_inv, le_div_iff₀ he]
    calc Real.exp u * ‖f (polarVec2D (Real.exp u) θ)‖ * Real.exp u
        = Real.exp u ^ 2 * ‖f (polarVec2D (Real.exp u) θ)‖ := by ring
      _ ≤ C := h2
  · push Not at hu
    rw [abs_of_neg hu, neg_neg]
    have h0 := (hbd (polarVec2D (Real.exp u) θ)).1
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos u).le

private lemma norm_angularModeLift_le (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ (k : ℤ) (u : ℝ), ‖angularModeLift f k u‖ ≤ C * Real.exp (-|u|) := by
  obtain ⟨C, hC, hbd⟩ := norm_logPolarLift_le f
  refine ⟨C, hC, fun k u ↦ ?_⟩
  rw [angularModeLift_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * π),
      logPolarLift f u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖ ≤
      (C * Real.exp (-|u|)) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_mul, show -Complex.I * (k : ℂ) * (θ : ℂ) = (((-(k : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hbd u θ
  calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π),
        logPolarLift f u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖
      ≤ (2 * π)⁻¹ * ((C * Real.exp (-|u|)) * |2 * π - 0|) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = C * Real.exp (-|u|) := by
        rw [sub_zero, abs_of_pos Real.two_pi_pos]
        field_simp [Real.two_pi_pos.ne']

private lemma continuous_angularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    Continuous (angularModeLift f k) := by
  obtain ⟨C, hC, hbd⟩ := norm_logPolarLift_le f
  have hfn : angularModeLift f k = fun u : ℝ ↦
      (2 * π)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * π),
        logPolarLift f u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    ext u
    rw [angularModeLift_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hfn]
  have hint_c : Continuous fun u : ℝ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π),
      logPolarLift f u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    refine continuous_of_dominated
      (F := fun (u θ : ℝ) ↦ logPolarLift f u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
      (bound := fun _ : ℝ ↦ C) (fun u ↦ ?_) (fun u ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · exact ((continuous_logPolarLift_right f u).mul (by fun_prop)).aestronglyMeasurable
    · refine ae_of_all _ fun θ ↦ ?_
      rw [norm_mul, show -Complex.I * (k : ℂ) * (θ : ℂ) = (((-(k : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖logPolarLift f u θ‖ ≤ C * Real.exp (-|u|) := hbd u θ
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))) hC
        _ = C := mul_one C
    · refine ae_of_all _ fun θ ↦ (continuous_logPolarLift_left f θ).mul continuous_const
  exact hint_c.const_smul ((2 * π)⁻¹ : ℝ)

private lemma continuous_integral_norm_logPolarLift_sq (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Continuous (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := norm_logPolarLift_le f
  have hfn : (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) =
      fun u : ℝ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), ‖logPolarLift f u θ‖ ^ 2 :=
    funext fun u ↦ intervalIntegral.integral_of_le Real.two_pi_pos.le
  rw [hfn]
  refine continuous_of_dominated
    (F := fun (u θ : ℝ) ↦ ‖logPolarLift f u θ‖ ^ 2)
    (bound := fun _ : ℝ ↦ C ^ 2) (fun u ↦ ?_) (fun u ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · exact ((continuous_logPolarLift_right f u).norm.pow 2).aestronglyMeasurable
  · refine ae_of_all _ fun θ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖logPolarLift f u θ‖ ^ 2 ≤ (C * Real.exp (-|u|)) ^ 2 := by gcongr; exact hbd u θ
      _ ≤ (C * 1) ^ 2 := by
          gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
      _ = C ^ 2 := by ring
  · refine ae_of_all _ fun θ ↦ (continuous_logPolarLift_left f θ).norm.pow 2

private lemma integral_norm_logPolarLift_sq_le (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ u : ℝ,
      ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 ≤ 2 * π * C ^ 2 * Real.exp (-|u|) := by
  obtain ⟨C, hC, hbd⟩ := norm_logPolarLift_le f
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hinner_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h1 : ‖∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2‖ ≤
      (C ^ 2 * Real.exp (-|u|)) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖logPolarLift f u θ‖ ^ 2 ≤ (C * Real.exp (-|u|)) ^ 2 := by gcongr; exact hbd u θ
      _ = C ^ 2 * (Real.exp (-|u|) * Real.exp (-|u|)) := by ring
      _ ≤ C ^ 2 * (Real.exp (-|u|) * 1) := by
          gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
      _ = C ^ 2 * Real.exp (-|u|) := by ring
  rw [Real.norm_of_nonneg hinner_nn, sub_zero, abs_of_pos Real.two_pi_pos] at h1
  linarith

private lemma integrable_abs_pow_mul_exp_neg_abs (p : ℕ) :
    Integrable (fun u : ℝ ↦ |u| ^ p * Real.exp (-|u|)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ |u| ^ p * Real.exp (-|u|)) (Ioi (0 : ℝ)) volume := by
    have hG := Real.GammaIntegral_convergent (show (0 : ℝ) < (p : ℝ) + 1 by positivity)
    refine hG.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only
    have hu0 : 0 < u := hu
    rw [abs_of_pos hu0, show (p : ℝ) + 1 - 1 = (p : ℝ) by ring, Real.rpow_natCast, mul_comm]
  have hneg : IntegrableOn (fun u : ℝ ↦ |u| ^ p * Real.exp (-|u|)) (Iic (0 : ℝ)) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))
      (f := fun u : ℝ ↦ |u| ^ p * Real.exp (-|u|))
    have hpre : (fun u : ℝ ↦ -u) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext u; simp [mem_Iio]
    rw [hpre] at hcomp
    have heq := hcomp.mpr hpos
    refine heq.congr_fun (fun u _ ↦ ?_) measurableSet_Iio
    simp
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma integrable_angularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    Integrable (angularModeLift f k) volume := by
  obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le f
  refine ((integrable_abs_pow_mul_exp_neg_abs 0).const_mul C).mono'
    (continuous_angularModeLift f k).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  simpa using hbd k u

private lemma memLp_angularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    MemLp (angularModeLift f k) 2 volume := by
  obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le f
  refine memLp_two_iff_integrable_sq_norm (continuous_angularModeLift f k).aestronglyMeasurable
    |>.mpr ?_
  refine ((integrable_abs_pow_mul_exp_neg_abs 0).const_mul (C ^ 2)).mono'
    ((continuous_angularModeLift f k).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, one_mul]
  calc ‖angularModeLift f k u‖ ^ 2 ≤ (C * Real.exp (-|u|)) ^ 2 := by
        gcongr; exact hbd k u
    _ = C ^ 2 * (Real.exp (-|u|) * Real.exp (-|u|)) := by ring
    _ ≤ C ^ 2 * (Real.exp (-|u|) * 1) := by
        gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
    _ = C ^ 2 * Real.exp (-|u|) := by ring

private lemma integrable_mul_angularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    Integrable (fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u) volume := by
  obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le f
  refine ((integrable_abs_pow_mul_exp_neg_abs 1).const_mul C).mono'
    ((Complex.continuous_ofReal.mul (continuous_angularModeLift f k)).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbd k u) (abs_nonneg u)

private lemma memLp_mul_angularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    MemLp (fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u) 2 volume := by
  obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le f
  have hc : Continuous fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u :=
    Complex.continuous_ofReal.mul (continuous_angularModeLift f k)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  refine ((integrable_abs_pow_mul_exp_neg_abs 2).const_mul (C ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  calc |u| ^ 2 * ‖angularModeLift f k u‖ ^ 2
      ≤ |u| ^ 2 * (C * Real.exp (-|u|)) ^ 2 := by gcongr; exact hbd k u
    _ = C ^ 2 * (|u| ^ 2 * Real.exp (-|u|) * Real.exp (-|u|)) := by ring
    _ ≤ C ^ 2 * (|u| ^ 2 * Real.exp (-|u|) * 1) := by
        gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
    _ = C ^ 2 * (|u| ^ 2 * Real.exp (-|u|)) := by ring

private lemma integral_polar_logPolarLift_weight (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {w : ℝ → ℝ} (hw_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      w (Real.log ‖x‖) * ‖f x‖ ^ 2) volume) :
    ∫ x : EuclideanSpace ℝ (Fin 2), w (Real.log ‖x‖) * ‖f x‖ ^ 2 =
      ∫ u : ℝ, w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 := by
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hw_int]
  have hsub := (integral_comp_exp (fun r : ℝ ↦
    r • ∫ θ in (0 : ℝ)..(2 * π), w (Real.log ‖polarVec2D r θ‖) * ‖f (polarVec2D r θ)‖ ^ 2)).symm
  rw [hsub]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [smul_eq_mul]
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hcongr : (∫ θ in (0 : ℝ)..(2 * π),
        w (Real.log ‖polarVec2D (Real.exp u) θ‖) * ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2) =
      w u * ∫ θ in (0 : ℝ)..(2 * π), ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [norm_polarVec2D_of_nonneg hexp.le, Real.log_exp]
  rw [hcongr, show Real.exp u * (Real.exp u * (w u * ∫ θ in (0 : ℝ)..(2 * π),
      ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2)) =
      w u * (Real.exp u ^ 2 * ∫ θ in (0 : ℝ)..(2 * π),
        ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2) by ring]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [logPolarLift_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp.le, mul_pow]

private lemma parseval_angularModeLift_nonneg (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ u, 0 ≤ w u)
    (hw_bd : ∃ A ≥ 0, ∀ u : ℝ, w u ≤ A * (1 + |u|)) :
    Summable (fun k : ℤ ↦ ∫ u : ℝ, w u * ‖angularModeLift f k u‖ ^ 2) ∧
      2 * π * ∑' k : ℤ, ∫ u : ℝ, w u * ‖angularModeLift f k u‖ ^ 2 =
        ∫ u : ℝ, w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 := by
  obtain ⟨C, hC, hinner_le⟩ := integral_norm_logPolarLift_sq_le f
  obtain ⟨A, hA, hAw⟩ := hw_bd
  have hparseval (u : ℝ) : HasSum (fun k : ℤ ↦ ‖angularModeLift f k u‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by
    have hcont := continuous_logPolarLift_right f u
    have hL2 : MemLp (logPolarLift f u) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
      (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
        (hcont.norm.pow 2).integrableOn_Ioc
    simpa only [angularModeLift_apply, sub_zero, smul_eq_mul] using
      AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  have hRHS_int : Integrable
      (fun u : ℝ ↦ w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) volume := by
    have hdom : Integrable (fun u : ℝ ↦ (A * (2 * π * C ^ 2)) *
        ((|u| ^ 0 * Real.exp (-|u|)) + (|u| ^ 1 * Real.exp (-|u|)))) volume :=
      ((integrable_abs_pow_mul_exp_neg_abs 0).add
        (integrable_abs_pow_mul_exp_neg_abs 1)).const_mul _
    refine hdom.mono'
      (hw_meas.aestronglyMeasurable.mul
        (continuous_integral_norm_logPolarLift_sq f).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    have hinner_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn u) hinner_nn)]
    calc w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2
        ≤ (A * (1 + |u|)) * (2 * π * C ^ 2 * Real.exp (-|u|)) :=
          mul_le_mul (hAw u) (hinner_le u) hinner_nn (by positivity)
      _ = (A * (2 * π * C ^ 2)) *
            ((|u| ^ 0 * Real.exp (-|u|)) + (|u| ^ 1 * Real.exp (-|u|))) := by simp; ring
  have hk_int (k : ℤ) : Integrable (fun u : ℝ ↦ w u * ‖angularModeLift f k u‖ ^ 2) volume := by
    refine (hRHS_int.const_mul (2 * π)⁻¹).mono'
      (hw_meas.aestronglyMeasurable.mul
        ((continuous_angularModeLift f k).norm.pow 2).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn u) (sq_nonneg _))]
    have hle := (hparseval u).summable.le_tsum k (fun j _ ↦ sq_nonneg _)
    rw [(hparseval u).tsum_eq] at hle
    calc w u * ‖angularModeLift f k u‖ ^ 2
        ≤ w u * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (hw_nn u)
      _ = (2 * π)⁻¹ * (w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by ring
  have htonelli :
      ∑' k : ℤ, ∫⁻ u : ℝ, ENNReal.ofReal (w u * ‖angularModeLift f k u‖ ^ 2) =
        ∫⁻ u : ℝ, ENNReal.ofReal
          ((2 * π)⁻¹ * (w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2)) := by
    have hm_k (k : ℤ) :
        AEMeasurable (fun u : ℝ ↦ ENNReal.ofReal (w u * ‖angularModeLift f k u‖ ^ 2)) volume :=
      (ENNReal.measurable_ofReal.comp
        (hw_meas.mul ((continuous_angularModeLift f k).norm.pow 2).measurable)).aemeasurable
    rw [← lintegral_tsum hm_k]
    refine lintegral_congr fun u ↦ ?_
    have hsum_w : HasSum (fun k : ℤ ↦ w u * ‖angularModeLift f k u‖ ^ 2)
        ((2 * π)⁻¹ * (w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2)) := by
      simpa [mul_left_comm] using (hparseval u).mul_left (w u)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (hw_nn u) (sq_nonneg _)) hsum_w.summable, hsum_w.tsum_eq]
  have hRHS_lint : ∫⁻ u : ℝ, ENNReal.ofReal
      ((2 * π)⁻¹ * (w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2)) =
      ENNReal.ofReal ((2 * π)⁻¹ * ∫ u : ℝ, w u * ∫ θ in (0 : ℝ)..(2 * π),
        ‖logPolarLift f u θ‖ ^ 2) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hRHS_int.const_mul _)]
    refine ae_of_all _ fun u ↦ mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (mul_nonneg (hw_nn u)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _))
  have hk_lint (k : ℤ) :
      ∫⁻ u : ℝ, ENNReal.ofReal (w u * ‖angularModeLift f k u‖ ^ 2) =
        ENNReal.ofReal (∫ u : ℝ, w u * ‖angularModeLift f k u‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (hk_int k)
      (ae_of_all _ fun u ↦ mul_nonneg (hw_nn u) (sq_nonneg _))).symm
  simp_rw [hk_lint] at htonelli
  rw [hRHS_lint] at htonelli
  have hsum_ne_top :
      (∑' k : ℤ, ENNReal.ofReal (∫ u : ℝ, w u * ‖angularModeLift f k u‖ ^ 2)) ≠ ⊤ := by
    rw [htonelli]; exact ENNReal.ofReal_ne_top
  have hsummable : Summable (fun k : ℤ ↦ ∫ u : ℝ, w u * ‖angularModeLift f k u‖ ^ 2) := by
    refine ENNReal.summable_toReal hsum_ne_top |>.congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal (integral_nonneg fun u ↦ mul_nonneg (hw_nn u) (sq_nonneg _))
  refine ⟨hsummable, ?_⟩
  have htsum_eq : ∑' k : ℤ, ∫ u : ℝ, w u * ‖angularModeLift f k u‖ ^ 2 =
      (2 * π)⁻¹ * ∫ u : ℝ, w u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 := by
    have htoReal := congrArg ENNReal.toReal htonelli
    rw [ENNReal.tsum_toReal_eq (fun k ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (integral_nonneg fun u ↦ mul_nonneg (hw_nn u)
          (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)))] at htoReal
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun u ↦ mul_nonneg (hw_nn u) (sq_nonneg _))]
      using htoReal
  rw [htsum_eq, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- Angular Parseval decomposition of `∫ ‖f‖²` on `EuclideanSpace ℝ (Fin 2)` in terms of
`angularModeLift f k`. -/
theorem integral_norm_sq_eq_tsum_angularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Summable (fun k : ℤ ↦ ∫ u : ℝ, ‖angularModeLift f k u‖ ^ 2) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 =
        2 * π * ∑' k : ℤ, ∫ u : ℝ, ‖angularModeLift f k u‖ ^ 2 := by
  have h1 := parseval_angularModeLift_nonneg f (w := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ ↦ zero_le_one) ⟨1, zero_le_one, fun u ↦ by linarith [abs_nonneg u]⟩
  have hpolar := integral_polar_logPolarLift_weight f (w := fun _ ↦ (1 : ℝ))
    (by simpa using (f.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero)
  simp only [one_mul] at h1 hpolar
  exact ⟨h1.1, hpolar.trans h1.2.symm⟩

/-- Angular Parseval decomposition of `∫ log ‖x‖ * ‖f x‖²` on `EuclideanSpace ℝ (Fin 2)` in
terms of `angularModeLift f k`. -/
theorem integral_log_norm_mul_norm_sq_eq_tsum_angularModeLift
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Summable (fun k : ℤ ↦ ∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2 =
        2 * π * ∑' k : ℤ, ∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2 := by
  have hpos := parseval_angularModeLift_nonneg f (w := fun u ↦ max u 0)
    (measurable_id.max measurable_const) (fun u ↦ le_max_right u 0)
    ⟨1, zero_le_one, fun u ↦ by
      rw [one_mul]; exact max_le ((le_abs_self u).trans (by linarith)) (by linarith [abs_nonneg u])⟩
  have hneg := parseval_angularModeLift_nonneg f (w := fun u ↦ max (-u) 0)
    (measurable_neg.max measurable_const) (fun u ↦ le_max_right (-u) 0)
    ⟨1, zero_le_one, fun u ↦ by
      rw [one_mul]
      exact max_le ((neg_le_abs u).trans (by linarith)) (by linarith [abs_nonneg u])⟩
  have hdiff_k (k : ℤ) : (∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2) =
      (∫ u : ℝ, max u 0 * ‖angularModeLift f k u‖ ^ 2) -
        (∫ u : ℝ, max (-u) 0 * ‖angularModeLift f k u‖ ^ 2) := by
    have hint_v (v : ℝ → ℝ) (hv_c : Continuous v) (hv_bd : ∀ u, |v u| ≤ |u|) :
        Integrable (fun u : ℝ ↦ v u * ‖angularModeLift f k u‖ ^ 2) volume := by
      obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le f
      refine ((integrable_abs_pow_mul_exp_neg_abs 1).const_mul (C ^ 2)).mono'
        (hv_c.mul ((continuous_angularModeLift f k).norm.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖angularModeLift f k u‖), pow_one]
      calc |v u| * ‖angularModeLift f k u‖ ^ 2
          ≤ |u| * (C * Real.exp (-|u|)) ^ 2 :=
            mul_le_mul (hv_bd u) (pow_le_pow_left₀ (norm_nonneg _) (hbd k u) 2)
              (sq_nonneg _) (abs_nonneg u)
        _ = C ^ 2 * (|u| * Real.exp (-|u|) * Real.exp (-|u|)) := by ring
        _ ≤ C ^ 2 * (|u| * Real.exp (-|u|) * 1) := by
            gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
        _ = C ^ 2 * (|u| * Real.exp (-|u|)) := by ring
    have hint_p := hint_v (fun u ↦ max u 0) (continuous_id.max continuous_const) fun u ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self u) (abs_nonneg u)
    have hint_n := hint_v (fun u ↦ max (-u) 0) (continuous_neg.max continuous_const) fun u ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs u) (abs_nonneg u)
    rw [← integral_sub hint_p hint_n]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hsplit : max u 0 - max (-u) 0 = u := by
      rcases le_total 0 u with hu | hu <;> simp [hu]
    linear_combination -hsplit * ‖angularModeLift f k u‖ ^ 2
  have hsum : Summable (fun k : ℤ ↦ ∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2) :=
    (hpos.1.sub hneg.1).congr fun k ↦ (hdiff_k k).symm
  refine ⟨hsum, ?_⟩
  have hpolar := integral_polar_logPolarLift_weight f (w := id)
    (integrable_log_norm_mul_norm_sq_finTwo f)
  simp only [id_eq] at hpolar
  rw [hpolar]
  have hsplit_rhs :
      (∫ u : ℝ, u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) =
        (∫ u : ℝ, max u 0 * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) -
          (∫ u : ℝ, max (-u) 0 * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by
    have h_int (v : ℝ → ℝ) (hv_c : Continuous v) (hv_bd : ∀ u, |v u| ≤ |u|) :
        Integrable (fun u : ℝ ↦
          v u * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) volume := by
      obtain ⟨C, hC, hinner_le⟩ := integral_norm_logPolarLift_sq_le f
      refine ((integrable_abs_pow_mul_exp_neg_abs 1).const_mul (2 * π * C ^ 2)).mono'
        (hv_c.mul (continuous_integral_norm_logPolarLift_sq f)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      have hinner_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 :=
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hinner_nn, pow_one]
      calc |v u| * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2
          ≤ |u| * (2 * π * C ^ 2 * Real.exp (-|u|)) :=
            mul_le_mul (hv_bd u) (hinner_le u) hinner_nn (abs_nonneg u)
        _ = 2 * π * C ^ 2 * (|u| * Real.exp (-|u|)) := by ring
    have hp_int := h_int (fun u ↦ max u 0) (continuous_id.max continuous_const) fun u ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self u) (abs_nonneg u)
    have hn_int := h_int (fun u ↦ max (-u) 0) (continuous_neg.max continuous_const) fun u ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs u) (abs_nonneg u)
    rw [← integral_sub hp_int hn_int]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hsplit : max u 0 - max (-u) 0 = u := by
      rcases le_total 0 u with hu | hu <;> simp [hu]
    linear_combination -hsplit * (∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2)
  rw [hsplit_rhs, ← hpos.2, ← hneg.2, ← mul_sub, ← hpos.1.tsum_sub hneg.1]
  congr 1
  exact tsum_congr fun k ↦ (hdiff_k k).symm

private lemma mellinMode_eq_fourier (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (ξ : ℝ) :
    mellinMode f k (2 * π * ξ) = 𝓕 (angularModeLift f k) ξ := by
  rw [mellinMode_apply, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (angularModeLift f k u)]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- The Mellin–Fourier mode `mellinMode f k` is differentiable everywhere on `ℝ`, with derivative
`-i ∫ u, u * angularModeLift f k u * exp (-i τ u)`. -/
theorem hasDerivAt_mellinMode (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (τ : ℝ) :
    HasDerivAt (mellinMode f k)
      (-Complex.I * ∫ u : ℝ, ((u : ℂ) * angularModeLift f k u) *
        Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) τ := by
  obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le f
  have hdiff : HasDerivAt
      (fun t : ℝ ↦ ∫ u : ℝ, angularModeLift f k u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))
      (∫ u : ℝ, (-Complex.I * (u : ℂ)) * angularModeLift f k u *
        Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) τ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (t u : ℝ) ↦ angularModeLift f k u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))
      (F' := fun (t u : ℝ) ↦ (-Complex.I * (u : ℂ)) * angularModeLift f k u *
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))
      (Metric.ball_mem_nhds τ zero_lt_one)
      (bound := fun u : ℝ ↦ C * (|u| ^ 1 * Real.exp (-|u|))) ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Eventually.of_forall fun t ↦ ?_
      have hc : Continuous fun u : ℝ ↦
          angularModeLift f k u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) :=
        (continuous_angularModeLift f k).mul (by fun_prop)
      exact hc.aestronglyMeasurable
    · refine (integrable_angularModeLift f k).norm.mono' ?_ (ae_of_all _ fun u ↦ ?_)
      · exact ((continuous_angularModeLift f k).mul (by fun_prop)).aestronglyMeasurable
      · rw [norm_mul, show -Complex.I * (τ : ℂ) * (u : ℂ) =
            (((-(τ * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    · have hc : Continuous fun u : ℝ ↦
          (-Complex.I * (u : ℂ)) * angularModeLift f k u *
            Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) :=
        ((continuous_const.mul Complex.continuous_ofReal).mul
          (continuous_angularModeLift f k)).mul (by fun_prop)
      exact hc.aestronglyMeasurable
    · refine ae_of_all _ fun u t _ ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, show -Complex.I * (t : ℂ) * (u : ℂ) =
          (((-(t * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, pow_one, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hbd k u) (abs_nonneg u)
    · exact (integrable_abs_pow_mul_exp_neg_abs 1).const_mul C
    · refine ae_of_all _ fun u t _ ↦ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * (u : ℂ))
          (-Complex.I * (u : ℂ)) t := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
        have h2 := h1.mul_const (u : ℂ)
        simpa using h2
      have hexp := hlin.cexp.const_mul (angularModeLift f k u)
      exact hexp.congr_deriv (by ring)
  rw [mellinMode_def]
  refine hdiff.congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  ring

private lemma deriv_mellinMode_eq_fourier (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (ξ : ℝ) :
    deriv (mellinMode f k) (2 * π * ξ) =
      -Complex.I * 𝓕 (fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u) ξ := by
  rw [(hasDerivAt_mellinMode f k (2 * π * ξ)).deriv, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm ((u : ℂ) * angularModeLift f k u)]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma memLp_star_of_memLp {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    MemLp (fun x : ℝ ↦ star (h x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ star (h x)) volume :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hh.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  simpa only [norm_star] using hh.integrable_norm_pow two_ne_zero

private lemma plancherel_L1_L2_inner {h₁ h₂ : ℝ → ℂ} (h₁₁ : Integrable h₁ volume)
    (h₁₂ : MemLp h₁ 2 volume) (h₂₁ : Integrable h₂ volume) (h₂₂ : MemLp h₂ 2 volume) :
    Integrable (fun ξ : ℝ ↦ star (𝓕 h₁ ξ) * 𝓕 h₂ ξ) volume ∧
      ∫ ξ : ℝ, star (𝓕 h₁ ξ) * 𝓕 h₂ ξ = ∫ u : ℝ, star (h₁ u) * h₂ u := by
  have hf₁ : MemLp (𝓕 h₁) 2 volume := h₁₁.memLp_fourier_two h₁₂
  have hf₂ : MemLp (𝓕 h₂) 2 volume := h₂₁.memLp_fourier_two h₂₂
  have hint : Integrable (fun ξ : ℝ ↦ star (𝓕 h₁ ξ) * 𝓕 h₂ ξ) volume :=
    (memLp_star_of_memLp hf₁).integrable_mul hf₂
  refine ⟨hint, ?_⟩
  have hinner := MeasureTheory.Lp.inner_fourier_eq (h₁₂.toLp h₁) (h₂₂.toLp h₂)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hinner
  have hlhs : (∫ ξ : ℝ, inner ℂ ((𝓕 (h₁₂.toLp h₁) : Lp ℂ 2 volume) ξ)
        ((𝓕 (h₂₂.toLp h₂) : Lp ℂ 2 volume) ξ)) =
      ∫ ξ : ℝ, star (𝓕 h₁ ξ) * 𝓕 h₂ ξ := by
    refine integral_congr_ae ?_
    filter_upwards [h₁₁.coeFn_fourier_toLp h₁₂, h₂₁.coeFn_fourier_toLp h₂₂] with ξ hξ₁ hξ₂
    rw [hξ₁, hξ₂, RCLike.inner_apply', RCLike.star_def]
  have hrhs : (∫ u : ℝ, inner ℂ ((h₁₂.toLp h₁) u) ((h₂₂.toLp h₂) u)) =
      ∫ u : ℝ, star (h₁ u) * h₂ u := by
    refine integral_congr_ae ?_
    filter_upwards [h₁₂.coeFn_toLp, h₂₂.coeFn_toLp] with u hu₁ hu₂
    rw [hu₁, hu₂, RCLike.inner_apply', RCLike.star_def]
  rw [← hlhs, ← hrhs]
  exact hinner

/-- One-dimensional Mellin–Plancherel `L²` norm identity for the `k`-th angular mode:
`2π ∫ u, ‖angularModeLift f k u‖² = ∫ τ, ‖mellinMode f k τ‖²`. -/
theorem plancherel_mellinMode_norm_sq (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    Integrable (fun τ : ℝ ↦ ‖mellinMode f k τ‖ ^ 2) volume ∧
      2 * π * ∫ u : ℝ, ‖angularModeLift f k u‖ ^ 2 = ∫ τ : ℝ, ‖mellinMode f k τ‖ ^ 2 := by
  have hp := plancherel_L1_L2_inner (integrable_angularModeLift f k) (memLp_angularModeLift f k)
    (integrable_angularModeLift f k) (memLp_angularModeLift f k)
  have hint_xi : Integrable (fun ξ : ℝ ↦ ‖mellinMode f k (2 * π * ξ)‖ ^ 2) volume := by
    refine hp.1.re.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.re_to_complex, ← mellinMode_eq_fourier, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hint_tau : Integrable (fun τ : ℝ ↦ ‖mellinMode f k τ‖ ^ 2) volume :=
    (integrable_comp_mul_left_iff
      (g := fun τ : ℝ ↦ ‖mellinMode f k τ‖ ^ 2) Real.two_pi_pos.ne').mp hint_xi
  refine ⟨hint_tau, ?_⟩
  have hint_u : Integrable
      (fun u : ℝ ↦ star (angularModeLift f k u) * angularModeLift f k u) volume :=
    (memLp_star_of_memLp (memLp_angularModeLift f k)).integrable_mul (memLp_angularModeLift f k)
  have hre : (∫ ξ : ℝ, (star (𝓕 (angularModeLift f k) ξ) * 𝓕 (angularModeLift f k) ξ).re) =
      ∫ u : ℝ, (star (angularModeLift f k u) * angularModeLift f k u).re := by
    have hc := congrArg Complex.reCLM hp.2
    rw [← Complex.reCLM.integral_comp_comm hp.1, ← Complex.reCLM.integral_comp_comm hint_u] at hc
    exact hc
  have hlhs : (∫ ξ : ℝ, (star (𝓕 (angularModeLift f k) ξ) * 𝓕 (angularModeLift f k) ξ).re) =
      ∫ ξ : ℝ, ‖mellinMode f k (2 * π * ξ)‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [← mellinMode_eq_fourier, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hrhs : (∫ u : ℝ, (star (angularModeLift f k u) * angularModeLift f k u).re) =
      ∫ u : ℝ, ‖angularModeLift f k u‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have hscale := Measure.integral_comp_mul_left (fun τ : ℝ ↦ ‖mellinMode f k τ‖ ^ 2) (2 * π)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hscale
  rw [← hre, hscale, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- One-dimensional Mellin–Plancherel logarithmic-weight identity for the `k`-th angular mode:
`2π ∫ u, u * ‖angularModeLift f k u‖² =
  ∫ τ, Re (i * star (mellinMode f k τ) * deriv (mellinMode f k) τ)`. -/
theorem plancherel_mellinMode_log (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    Integrable (fun τ : ℝ ↦
        (Complex.I * star (mellinMode f k τ) * deriv (mellinMode f k) τ).re) volume ∧
      2 * π * ∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2 =
        ∫ τ : ℝ, (Complex.I * star (mellinMode f k τ) * deriv (mellinMode f k) τ).re := by
  have hp := plancherel_L1_L2_inner (integrable_angularModeLift f k) (memLp_angularModeLift f k)
    (integrable_mul_angularModeLift f k) (memLp_mul_angularModeLift f k)
  have hpt_xi (ξ : ℝ) :
      star (𝓕 (angularModeLift f k) ξ) * 𝓕 (fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u) ξ =
        Complex.I * star (mellinMode f k (2 * π * ξ)) * deriv (mellinMode f k) (2 * π * ξ) := by
    rw [← mellinMode_eq_fourier, deriv_mellinMode_eq_fourier]
    linear_combination star (mellinMode f k (2 * π * ξ)) *
      𝓕 (fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u) ξ * Complex.I_sq
  have hint_xi : Integrable (fun ξ : ℝ ↦
      (Complex.I * star (mellinMode f k (2 * π * ξ)) *
        deriv (mellinMode f k) (2 * π * ξ)).re) volume := by
    refine hp.1.re.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.re_to_complex, hpt_xi]
  have hint_tau : Integrable (fun τ : ℝ ↦
      (Complex.I * star (mellinMode f k τ) * deriv (mellinMode f k) τ).re) volume :=
    (integrable_comp_mul_left_iff
      (g := fun τ : ℝ ↦ (Complex.I * star (mellinMode f k τ) * deriv (mellinMode f k) τ).re)
      Real.two_pi_pos.ne').mp hint_xi
  refine ⟨hint_tau, ?_⟩
  have hint_u : Integrable
      (fun u : ℝ ↦ star (angularModeLift f k u) * ((u : ℂ) * angularModeLift f k u)) volume :=
    (memLp_star_of_memLp (memLp_angularModeLift f k)).integrable_mul (memLp_mul_angularModeLift f k)
  have hre : (∫ ξ : ℝ, (star (𝓕 (angularModeLift f k) ξ) *
        𝓕 (fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u) ξ).re) =
      ∫ u : ℝ, (star (angularModeLift f k u) * ((u : ℂ) * angularModeLift f k u)).re := by
    have hc := congrArg Complex.reCLM hp.2
    rw [← Complex.reCLM.integral_comp_comm hp.1, ← Complex.reCLM.integral_comp_comm hint_u] at hc
    exact hc
  have hlhs : (∫ ξ : ℝ, (star (𝓕 (angularModeLift f k) ξ) *
        𝓕 (fun u : ℝ ↦ (u : ℂ) * angularModeLift f k u) ξ).re) =
      ∫ ξ : ℝ, (Complex.I * star (mellinMode f k (2 * π * ξ)) *
        deriv (mellinMode f k) (2 * π * ξ)).re :=
    integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [hpt_xi])
  have hrhs : (∫ u : ℝ, (star (angularModeLift f k u) *
        ((u : ℂ) * angularModeLift f k u)).re) =
      ∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [mul_left_comm, RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have hscale := Measure.integral_comp_mul_left
    (fun τ : ℝ ↦ (Complex.I * star (mellinMode f k τ) * deriv (mellinMode f k) τ).re) (2 * π)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hscale
  rw [← hre, hscale, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-! ### Section 3: Complex linear coordinate and weighted Mellin pairing -/

/-- Complex linear coordinate `x ↦ x₀ + i s x₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def holoCoord (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ)

theorem holoCoord_def (s : ℝ) :
    holoCoord s = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ) := by
  funext x; rw [holoCoord]

@[simp, grind =] theorem holoCoord_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    holoCoord s x = (x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ) := by
  rw [holoCoord]

/-- The complex linear coordinate `holoCoord s` is continuous. -/
theorem continuous_holoCoord (s : ℝ) : Continuous (holoCoord s) := by
  rw [holoCoord_def]
  exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (1 : Fin 2)).continuous))

private lemma holoCoord_polarVec2D {s : ℝ} (hs : s = 1 ∨ s = -1) (r θ : ℝ) :
    holoCoord s (polarVec2D r θ) = (r : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) := by
  rw [holoCoord_apply, polarVec2D_apply_zero, polarVec2D_apply_one,
    show Complex.I * (s : ℂ) * (θ : ℂ) = (((s * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I]
  rcases hs with rfl | rfl <;> simp <;> ring

private lemma star_holoCoord_polarVec2D {s : ℝ} (hs : s = 1 ∨ s = -1) (r θ : ℝ) :
    star (holoCoord s (polarVec2D r θ)) =
      (r : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ)) := by
  rw [holoCoord_polarVec2D hs, star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- For `s = ±1`, `‖holoCoord s x‖ = ‖x‖`. -/
theorem norm_holoCoord {s : ℝ} (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖holoCoord s x‖ = ‖x‖ := by
  have hsq : ‖holoCoord s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp only [holoCoord_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_mul, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add, Real.norm_eq_abs, sq_abs]
    rcases hs with rfl | rfl <;> ring
  nlinarith [norm_nonneg (holoCoord s x), norm_nonneg x]

/-- Every nonnegative integer power `x ↦ holoCoord s x ^ m` has temperate growth. -/
theorem hasTemperateGrowth_holoCoord_pow (m : ℕ) (s : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ holoCoord s x ^ m).HasTemperateGrowth := by
  have h0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))).hasTemperateGrowth
  have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2))).hasTemperateGrowth
  exact (h0.add ((Function.HasTemperateGrowth.const ((s : ℂ) * Complex.I)).mul h1)).pow m

/-- Weighted harmonic-polynomial Mellin pairing: for `m = |k|` and `s = ±1` matching the sign of
`k`, `∫ x, g x * star (holoCoord s x) ^ m * ‖x‖^{-(m + 1 + i τ)} = 2π * mellinMode g k τ`. -/
theorem integral_mellin_weighted (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (τ : ℝ) :
    let m : ℕ := k.natAbs
    let s : ℝ := if 0 ≤ k then 1 else -1
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        g x * (star (holoCoord s x)) ^ m *
          (‖x‖ : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ)))) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
        g x * (star (holoCoord s x)) ^ m *
          (‖x‖ : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ))) =
        (2 * (π : ℂ)) * mellinMode g k τ := by
  intro m s
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hsm : s * (m : ℝ) = (k : ℝ) := by
    dsimp [s, m]
    split_ifs with hk
    · rw [one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg hk]
    · push Not at hk
      rw [neg_one_mul, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hk.le, Int.cast_neg, neg_neg]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      g x * (star (holoCoord s x)) ^ m *
        (‖x‖ : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ)))) volume := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        g x * (star (holoCoord s x)) ^ m *
          (‖x‖ : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ)))) volume :=
      (((g.continuous.measurable.mul
        ((Complex.conjCLE.continuous.comp (continuous_holoCoord s)).pow m).measurable).mul
        ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const
          _))).aestronglyMeasurable
    refine (integrable_inv_norm_mul_finTwo g).mono' hm (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx
      have hne : -((m + 1 : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [norm_zero, Complex.ofReal_zero, Complex.zero_cpow hne]
      simp
    · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_mul, norm_mul, norm_pow, norm_star, norm_holoCoord hs,
        Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      have hre : (-((m + 1 : ℂ) + Complex.I * (τ : ℂ))).re = -((m : ℝ) + 1) := by simp
      rw [hre, show -((m : ℝ) + 1) = (-(m : ℝ)) + (-1 : ℝ) by ring,
        Real.rpow_add hnpos, Real.rpow_neg hnpos.le, Real.rpow_natCast, Real.rpow_neg_one]
      have hcancel : ‖x‖ ^ m * (‖x‖ ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m hnpos.ne')
      calc ‖g x‖ * ‖x‖ ^ m * ((‖x‖ ^ m)⁻¹ * ‖x‖⁻¹)
          = ‖g x‖ * (‖x‖ ^ m * (‖x‖ ^ m)⁻¹) * ‖x‖⁻¹ := by ring
        _ = ‖x‖⁻¹ * ‖g x‖ := by rw [hcancel]; ring
        _ ≤ ‖x‖⁻¹ * ‖g x‖ := le_rfl
  refine ⟨hint, ?_⟩
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hint]
  have hsub := (integral_comp_exp (fun r : ℝ ↦
    r • ∫ θ in (0 : ℝ)..(2 * π), g (polarVec2D r θ) * (star (holoCoord s (polarVec2D r θ))) ^ m *
      (‖polarVec2D r θ‖ : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ))))).symm
  rw [hsub, mellinMode_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp.ne'
  have hinner : (∫ θ in (0 : ℝ)..(2 * π),
        g (polarVec2D (Real.exp u) θ) * (star (holoCoord s (polarVec2D (Real.exp u) θ))) ^ m *
          (‖polarVec2D (Real.exp u) θ‖ : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ)))) =
      ((Real.exp u : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ))) *
        ∫ θ in (0 : ℝ)..(2 * π),
          g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [star_holoCoord_polarVec2D hs, norm_polarVec2D_of_nonneg hexp.le, mul_pow,
      ← Complex.exp_natCast_mul]
    have hpow_r : (Real.exp u : ℂ) ^ m *
        (Real.exp u : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ))) =
        (Real.exp u : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ)) := by
      rw [← Complex.cpow_natCast (Real.exp u : ℂ) m, ← Complex.cpow_add _ _ hexp_ne]; congr 1; ring
    have hang : (m : ℂ) * (-Complex.I * (s : ℂ) * (θ : ℂ)) = -Complex.I * (k : ℂ) * (θ : ℂ) := by
      have hsmC : (s : ℂ) * (m : ℂ) = (k : ℂ) := by exact_mod_cast hsm
      linear_combination -Complex.I * (θ : ℂ) * hsmC
    rw [hang]
    calc g (polarVec2D (Real.exp u) θ) *
          ((Real.exp u : ℂ) ^ m * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) *
          (Real.exp u : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ)))
        = ((Real.exp u : ℂ) ^ m * (Real.exp u : ℂ) ^ (-((m + 1 : ℂ) + Complex.I * (τ : ℂ)))) *
            (g (polarVec2D (Real.exp u) θ) *
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
      _ = _ := by rw [hpow_r]
  rw [hinner, angularModeLift_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  have hpull_e : (∫ θ in (0 : ℝ)..(2 * π),
        logPolarLift g u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      (Real.exp u : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
        g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [logPolarLift_apply]; ring
  rw [hpull_e]
  have hpow_u : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ)) =
      Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (Real.exp u : ℂ)]
    rw [← Complex.cpow_add _ _ hexp_ne, show (1 : ℂ) + (-(1 : ℂ) - Complex.I * (τ : ℂ)) =
      -Complex.I * (τ : ℂ) by ring, Complex.cpow_def_of_ne_zero hexp_ne,
      ← Complex.ofReal_log hexp.le, Real.log_exp]
    congr 1; ring
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc (Real.exp u : ℂ) * ((Real.exp u : ℂ) *
        ((Real.exp u : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * π),
            g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))))
      = (Real.exp u : ℂ) * ((Real.exp u : ℂ) *
          (Real.exp u : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ))) *
          ∫ θ in (0 : ℝ)..(2 * π),
            g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by ring
    _ = (Real.exp u : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * π),
            g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
        rw [hpow_u]
    _ = 2 * (π : ℂ) * (((2 * π)⁻¹ : ℝ) * ((Real.exp u : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * π),
            g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) *
          Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) := by
        push_cast; field_simp [hpi]

end SchwartzMap
