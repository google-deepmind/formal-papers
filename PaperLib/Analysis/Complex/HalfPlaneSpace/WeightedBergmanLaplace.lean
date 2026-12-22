/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneSpace.WeightedBergman
public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener

import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert

/-!
# Paley–Wiener Representation and Reproducing Kernels for Weighted Bergman Spaces

This module establishes the Paley–Wiener isometric equivalence between the weighted $L^2$ space
$L^2((0, \infty), \mu_{\alpha})$ and the right half-plane weighted Bergman space
$\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$ for $\alpha > -1$, together with explicit reproducing
kernels and the log-coordinate unitary equivalence with $L^2(\mathbb{R})$.

## Main declarations

* `Complex.bergmanLaplaceMeasure`: the weighted measure
  $\mathrm{d}\mu_{\alpha}(t) = \Gamma(\alpha + 1) (2^{\alpha} t^{\alpha + 1})^{-1} \, \mathrm{d}t$
  on $(0, \infty)$.
* `Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv`: the Paley–Wiener linear isometry
  equivalence $L^2((0, \infty), \mu_{\alpha}) \simeq_{\mathrm{li}}
  \mathcal{A}^2_{\alpha}(\mathbb{C}_+)$.
* `Complex.HalfPlaneWeightedBergmanSpace.reproducingKernelLaplace` and
  `Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel`: reproducing kernels in
  $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$ with explicit formula
  $K_u(z) = 2^{\alpha}(\alpha + 1) (z + \bar{u})^{-(\alpha + 2)}$, norm identity
  $\|K_u\|^2 = (\alpha + 1) / (4 (\mathrm{Re}\, u)^{\alpha + 2})$, and composition-operator
  adjoint action.
* `Complex.bergmanLogEquiv`: the unitary equivalence
  $L^2(\mathbb{R}) \simeq_{\mathrm{li}} L^2((0, \infty), \mu_{\alpha})$ in logarithmic
  coordinates.

## References

* Artur Blois, Osmar R. Severiano, *Dynamics for affine composition operators on weighted
  Bergman space of a half plane*, arXiv:2506.15822 (2025) (source licensed under CC BY 4.0).
-/

open scoped ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Filter Set Metric Topology

namespace Complex

noncomputable section

public section

/-! ### Weighted Laplace Measure on `(0, ∞)` -/

section BergmanLaplaceMeasure

/-- The weighted Laplace measure
`dμ_α(t) = Γ(α + 1) / (2 ^ α * t ^ (α + 1)) dt` supported on `(0, ∞)`. -/
def bergmanLaplaceMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun t : ℝ ↦ ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))))

/-- Definitional expansion of `bergmanLaplaceMeasure`. -/
theorem bergmanLaplaceMeasure_def (α : ℝ) :
    bergmanLaplaceMeasure α =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun t : ℝ ↦ ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)))) := by rfl

private lemma measurable_bergmanLaplaceDensity (α : ℝ) :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)))) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.mul (measurable_id.pow_const (α + 1))))

private lemma bergmanLaplaceDensity_pos {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    0 < Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)) :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos two_pos α) (Real.rpow_pos_of_pos ht (α + 1)))

/-- `bergmanLaplaceMeasure α` is `SigmaFinite`. -/
instance instSigmaFiniteBergmanLaplaceMeasure (α : ℝ) :
    SigmaFinite (bergmanLaplaceMeasure α) := by
  rw [bergmanLaplaceMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- Almost every point with respect to `bergmanLaplaceMeasure α` is strictly positive. -/
theorem ae_pos_bergmanLaplaceMeasure (α : ℝ) :
    ∀ᵐ t ∂bergmanLaplaceMeasure α, 0 < t := by
  rw [bergmanLaplaceMeasure_def, ae_withDensity_iff (measurable_bergmanLaplaceDensity α)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht _
  exact ht

/-- For `α > -1`, almost-everywhere equality with respect to `bergmanLaplaceMeasure α` is
equivalent to almost-everywhere equality on `(0, ∞)` with respect to Lebesgue measure. -/
theorem ae_eq_bergmanLaplaceMeasure_iff {E : Type*} {α : ℝ} (hα : -1 < α) {f g : ℝ → E} :
    f =ᵐ[bergmanLaplaceMeasure α] g ↔ f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
  change (∀ᵐ t ∂bergmanLaplaceMeasure α, f t = g t) ↔
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), f t = g t
  rw [bergmanLaplaceMeasure_def, ae_withDensity_iff (measurable_bergmanLaplaceDensity α)]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with t ht htpos
    exact ht (ENNReal.ofReal_pos.mpr (bergmanLaplaceDensity_pos hα htpos)).ne'
  · intro h
    filter_upwards [h] with t ht _
    exact ht

private lemma volume_restrict_Ioi_absolutelyContinuous_bergmanLaplaceMeasure
    {α : ℝ} (hα : -1 < α) :
    volume.restrict (Ioi (0 : ℝ)) ≪ bergmanLaplaceMeasure α := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have h1 : (fun t : ℝ ↦ t ∈ s) =ᵐ[bergmanLaplaceMeasure α] (fun _ ↦ False) := by
    filter_upwards [compl_mem_ae_iff.mpr h0] with t ht
    exact eq_false ht
  have h2 := (ae_eq_bergmanLaplaceMeasure_iff hα).mp h1
  rw [← compl_mem_ae_iff]
  filter_upwards [h2] with t ht
  exact of_eq_false ht

/-- Bochner integral formula with respect to `bergmanLaplaceMeasure α` for `α > -1`. -/
theorem integral_bergmanLaplaceMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : -1 < α) (g : ℝ → E) :
    ∫ t, g t ∂bergmanLaplaceMeasure α =
      ∫ t in Ioi (0 : ℝ), (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) • g t := by
  rw [bergmanLaplaceMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_bergmanLaplaceDensity α)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ENNReal.toReal_ofReal (bergmanLaplaceDensity_pos hα ht).le]

/-- Integrability criterion with respect to `bergmanLaplaceMeasure α` for `α > -1`. -/
theorem integrable_bergmanLaplaceMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : -1 < α) {g : ℝ → E} :
    Integrable g (bergmanLaplaceMeasure α) ↔
      IntegrableOn (fun t : ℝ ↦ (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) • g t)
        (Ioi (0 : ℝ)) volume := by
  rw [bergmanLaplaceMeasure_def,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_bergmanLaplaceDensity α).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [ENNReal.toReal_ofReal (bergmanLaplaceDensity_pos hα ht).le]

/-- Lebesgue integral formula with respect to `bergmanLaplaceMeasure α`. -/
theorem lintegral_bergmanLaplaceMeasure_eq (α : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂bergmanLaplaceMeasure α =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) * g t := by
  rw [bergmanLaplaceMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_bergmanLaplaceDensity α) hg]
  rfl

end BergmanLaplaceMeasure

/-! ### Private Gamma and Exponential Decay Lemmas -/

section GammaHelpers

private lemma rpow_mul_exp_neg_mul_le {s c t : ℝ} (hs : 0 < s) (hc : 0 < c) (ht : 0 < t) :
    t ^ s * Real.exp (-c * t) ≤ (s / c) ^ s := by
  have hu0 : 0 < c * t / s := div_pos (mul_pos hc ht) hs
  have h1 : c * t / s ≤ Real.exp (c * t / s) := by linarith [Real.add_one_le_exp (c * t / s)]
  have h2 : (c * t / s) ^ s ≤ Real.exp (c * t) := by
    calc (c * t / s) ^ s ≤ (Real.exp (c * t / s)) ^ s := Real.rpow_le_rpow hu0.le h1 hs.le
      _ = Real.exp (c * t / s * s) := (Real.exp_mul _ _).symm
      _ = Real.exp (c * t) := by rw [div_mul_cancel₀ _ hs.ne']
  have h3 : t ^ s = (s / c) ^ s * (c * t / s) ^ s := by
    rw [← Real.mul_rpow (div_nonneg hs.le hc.le) hu0.le]
    congr 1; field_simp [hc.ne', hs.ne']
  calc t ^ s * Real.exp (-c * t)
      = (s / c) ^ s * ((c * t / s) ^ s * Real.exp (-c * t)) := by rw [h3, mul_assoc]
    _ ≤ (s / c) ^ s * (Real.exp (c * t) * Real.exp (-c * t)) := by
        gcongr
    _ = (s / c) ^ s := by
        rw [← Real.exp_add]; simp

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ α * Real.exp (-c * x)) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α) (b := c) hα zero_lt_one hc
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [Real.rpow_one]

private lemma integral_rpow_mul_exp_neg_mul_Ioi_eq {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ α * Real.exp (-c * x) = Real.Gamma (α + 1) / c ^ (α + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (r := c) (by linarith) hc
  simp only [add_sub_cancel_right] at h
  have hfun : (fun x : ℝ ↦ x ^ α * Real.exp (-c * x)) =
      fun x : ℝ ↦ x ^ α * Real.exp (-(c * x)) := funext fun x ↦ by ring_nf
  rw [hfun, h, one_div, Real.inv_rpow hc.le, inv_mul_eq_div]

private lemma lintegral_two_mul_rpow_mul_exp_neg_two_mul {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (2 * x ^ α * Real.exp (-2 * x * t)) =
      ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) := by
  have hint : IntegrableOn (fun x : ℝ ↦ 2 * x ^ α * Real.exp (-2 * x * t)) (Ioi (0 : ℝ)) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_Ioi hα (mul_pos two_pos ht)).const_mul 2
    exact h.congr (ae_of_all _ fun x ↦ by dsimp only; ring_nf)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ 2 * x ^ α * Real.exp (-2 * x * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hx.le α)) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hfun : EqOn (fun x : ℝ ↦ 2 * x ^ α * Real.exp (-2 * x * t))
      (fun x : ℝ ↦ 2 * (x ^ α * Real.exp (-(2 * t) * x))) (Ioi (0 : ℝ)) := fun x _ ↦ by ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi_eq hα (mul_pos two_pos ht)]
  rw [Real.mul_rpow zero_le_two ht.le, Real.rpow_add two_pos, Real.rpow_one]
  have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
  have htα : t ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos ht (α + 1)).ne'
  field_simp [h2α, htα]

private lemma memLp_mul_exp_neg_Ioi_of_memLp_bergmanLaplace {α x : ℝ} (hα : -1 < α) (hx : 0 < x)
    {F : ℝ → ℂ} (hF : MemLp F 2 (bergmanLaplaceMeasure α)) :
    MemLp (fun t : ℝ ↦ F t * exp (-(x : ℂ) * (t : ℂ))) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hF_aesm : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
    hF.aestronglyMeasurable.mono_ac
      (volume_restrict_Ioi_absolutelyContinuous_bergmanLaplaceMeasure hα)
  have h_aesm : AEStronglyMeasurable (fun t : ℝ ↦ F t * exp (-(x : ℂ) * (t : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    hF_aesm.mul (Continuous.aestronglyMeasurable (by fun_prop))
  rw [memLp_two_iff_integrable_sq_norm h_aesm]
  have hFsq : IntegrableOn
      (fun t : ℝ ↦ (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) * ‖F t‖ ^ 2)
      (Ioi (0 : ℝ)) volume := by
    have h1 := (integrable_bergmanLaplaceMeasure_iff hα).mp (hF.norm.integrable_sq)
    simpa [smul_eq_mul] using h1
  set C : ℝ := ((α + 1) / (2 * x)) ^ (α + 1) * (2 ^ α / Real.Gamma (α + 1))
  refine (hFsq.const_mul C).mono' (h_aesm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_exp, mul_pow,
    ← Real.exp_natCast_mul]
  have hre : (-(x : ℂ) * (t : ℂ)).re = -x * t := by simp
  rw [hre, show (2 : ℕ) * (-x * t) = -(2 * x) * t by push_cast; ring]
  have hbd : t ^ (α + 1) * Real.exp (-(2 * x) * t) ≤ ((α + 1) / (2 * x)) ^ (α + 1) :=
    rpow_mul_exp_neg_mul_le (by linarith) (mul_pos two_pos hx) ht
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have htpos : 0 < t ^ (α + 1) := Real.rpow_pos_of_pos ht (α + 1)
  have hkey : Real.exp (-(2 * x) * t) ≤ C * (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) := by
    have hmul : C * (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) =
        ((α + 1) / (2 * x)) ^ (α + 1) / t ^ (α + 1) := by
      simp only [C]; field_simp [hGpos.ne', h2pos.ne', htpos.ne']
    rw [hmul, le_div_iff₀ htpos, mul_comm]
    exact hbd
  calc ‖F t‖ ^ 2 * Real.exp (-(2 * x) * t)
      ≤ ‖F t‖ ^ 2 * (C * (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)))) :=
        mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
    _ = C * ((Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) * ‖F t‖ ^ 2) := by ring

/-- For `α > -1`, `F ∈ L²(bergmanLaplaceMeasure α)`, and `w ∈ openRightHalfPlane`,
the Laplace integrand `t ↦ F t * exp (-w * t)` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_exp_neg_of_memLp_bergmanLaplace {α : ℝ} (hα : -1 < α) {F : ℝ → ℂ}
    (hF : MemLp F 2 (bergmanLaplaceMeasure α)) {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    IntegrableOn (fun t : ℝ ↦ F t * exp (-w * (t : ℂ))) (Ioi (0 : ℝ)) := by
  have hw0 : 0 < w.re := mem_openRightHalfPlane_iff.mp hw
  set x : ℝ := w.re / 2
  have hx : 0 < x := half_pos hw0
  have hσ := memLp_mul_exp_neg_Ioi_of_memLp_bergmanLaplace hα hx hF
  have hw' : w - (x : ℂ) ∈ openRightHalfPlane := by
    simp [mem_openRightHalfPlane_iff, x]; linarith
  have hint := Complex.integrableOn_mul_exp_neg_of_memLp hσ hw'
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma halfPlaneLaplace_shift_eq {F : ℝ → ℂ} (x : ℝ) (z : ℂ) :
    halfPlaneLaplace (fun t : ℝ ↦ F t * exp (-(x : ℂ) * (t : ℂ))) z =
      halfPlaneLaplace F (z + (x : ℂ)) := by
  simp only [halfPlaneLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma differentiableOn_halfPlaneLaplace_of_memLp_bergmanLaplace {α : ℝ} (hα : -1 < α)
    {F : ℝ → ℂ} (hF : MemLp F 2 (bergmanLaplaceMeasure α)) :
    DifferentiableOn ℂ (halfPlaneLaplace F) openRightHalfPlane := by
  intro w₀ hw₀
  have hw0 : 0 < w₀.re := mem_openRightHalfPlane_iff.mp hw₀
  set x : ℝ := w₀.re / 2
  have hx : 0 < x := half_pos hw0
  let σ : ℝ → ℂ := fun t ↦ F t * exp (-(x : ℂ) * (t : ℂ))
  have hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_mul_exp_neg_Ioi_of_memLp_bergmanLaplace hα hx hF
  have hdiff_σ : DifferentiableAt ℂ (fun w : ℂ ↦ halfPlaneLaplace σ (w - (x : ℂ))) w₀ := by
    have hmem : w₀ - (x : ℂ) ∈ openRightHalfPlane := by
      simp [mem_openRightHalfPlane_iff, x]; linarith
    exact DifferentiableAt.comp (g := halfPlaneLaplace σ) (f := fun w : ℂ ↦ w - (x : ℂ)) w₀
      ((differentiableOn_halfPlaneLaplace hσ).differentiableAt
        (isOpen_openRightHalfPlane.mem_nhds hmem))
      ((differentiableAt_id : DifferentiableAt ℂ id w₀).sub_const _)
  have heq : halfPlaneLaplace F =ᶠ[𝓝 w₀] fun w : ℂ ↦ halfPlaneLaplace σ (w - (x : ℂ)) :=
    Eventually.of_forall fun w ↦ by
      dsimp only
      rw [show σ = fun t ↦ F t * exp (-(x : ℂ) * (t : ℂ)) from rfl,
        halfPlaneLaplace_shift_eq, sub_add_cancel]
  exact (hdiff_σ.congr_of_eventuallyEq heq).differentiableWithinAt

private lemma lintegral_weightedArea_eq_lintegral_bergmanLaplace {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f openRightHalfPlane)
    {F : ℝ → ℂ} (hF_aesm : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))))
    (hslice : ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      IntegrableOn (fun t : ℝ ↦ ‖F t‖ ^ 2 * Real.exp (-2 * x * t)) (Ioi (0 : ℝ)) ∧
      (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2 =
        ∫ t in Ioi (0 : ℝ), ‖F t‖ ^ 2 * Real.exp (-2 * x * t)) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂weightedHalfPlaneAreaMeasure α =
      ∫⁻ t, ‖F t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α := by
  let g : ℂ → ℝ≥0∞ := openRightHalfPlane.indicator (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2))
  have hg_meas : Measurable g := by
    classical
    have hcont : ContinuousOn (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) openRightHalfPlane :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((continuous_norm.comp_continuousOn hf_cont).pow 2)
    intro s hs
    have h1 : g ⁻¹' s =
        ((fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) ⁻¹' s ∩ openRightHalfPlane) ∪
          (if (0 : ℝ≥0∞) ∈ s then openRightHalfPlaneᶜ else ∅) := by
      ext z
      by_cases hz : z ∈ openRightHalfPlane
      · simp [g, hz]
      · simp [g, hz]
    rw [h1]
    refine MeasurableSet.union ?_ (by
      split_ifs
      · exact isOpen_openRightHalfPlane.measurableSet.compl
      · exact MeasurableSet.empty)
    have hsub : MeasurableSet (((↑) : openRightHalfPlane → ℂ) ⁻¹'
        ((fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) ⁻¹' s)) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable hs
    have himg :=
      (MeasurableEmbedding.subtypeVal
        isOpen_openRightHalfPlane.measurableSet).measurableSet_image.mpr hsub
    convert himg using 1
    ext z; simp [and_comm]
  have hlhs : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂weightedHalfPlaneAreaMeasure α =
      ∫⁻ z, g z ∂weightedHalfPlaneAreaMeasure α := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_openRightHalfPlane_weightedHalfPlaneAreaMeasure α] with z hz
    simp only [g, Set.indicator_of_mem hz]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  let Fm : ℝ → ℂ := hF_aesm.mk F
  have hFm_meas : Measurable Fm := hF_aesm.stronglyMeasurable_mk.measurable
  have hFm_ae : F =ᵐ[volume.restrict (Ioi (0 : ℝ))] Fm := hF_aesm.ae_eq_mk
  have hrhs : ∫⁻ t, ‖F t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α =
      ∫⁻ t, ENNReal.ofReal (‖Fm t‖ ^ 2) ∂bergmanLaplaceMeasure α := by
    refine lintegral_congr_ae ?_
    filter_upwards [(ae_eq_bergmanLaplaceMeasure_iff hα).mpr hFm_ae] with t ht
    rw [ht, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hFm_sq_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (‖Fm t‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hFm_meas.norm.pow_const 2)
  rw [hlhs, hrhs, lintegral_weightedHalfPlaneAreaMeasure_eq α hg_meas,
    lintegral_bergmanLaplaceMeasure_eq α hFm_sq_meas]
  have hstep1 : ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ α) *
          ∫⁻ y : ℝ, g ((x : ℂ) + I * (y : ℂ)) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (‖Fm t‖ ^ 2) *
          ENNReal.ofReal (2 * x ^ α * Real.exp (-2 * x * t)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    obtain ⟨hint_y, hint_t, hpl⟩ := hslice x hx
    have hg_eq : ∀ y : ℝ, g ((x : ℂ) + I * (y : ℂ)) =
        ENNReal.ofReal (‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) := fun y ↦ by
      simp [g, mem_openRightHalfPlane_iff, hx]
    simp_rw [hg_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hmul_eq : Real.pi⁻¹ * (x ^ α * ∫ y : ℝ, ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) =
        (2 * x ^ α) * ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) := by
      field_simp [Real.pi_pos.ne']
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le α),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), hmul_eq, hpl]
    have hint_Fm : IntegrableOn (fun t : ℝ ↦ ‖Fm t‖ ^ 2 * Real.exp (-2 * x * t))
        (Ioi (0 : ℝ)) :=
      hint_t.congr (hFm_ae.mono fun t ht ↦ by dsimp only; rw [ht])
    have hint_eq : ∫ t in Ioi (0 : ℝ), ‖F t‖ ^ 2 * Real.exp (-2 * x * t) =
        ∫ t in Ioi (0 : ℝ), ‖Fm t‖ ^ 2 * Real.exp (-2 * x * t) :=
      integral_congr_ae (hFm_ae.mono fun t ht ↦ by dsimp only; rw [ht])
    rw [hint_eq, ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg hx.le α)),
      ofReal_integral_eq_lintegral_ofReal hint_Fm
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg hx.le α)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  rw [hstep1]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (‖Fm p.2‖ ^ 2) *
        ENNReal.ofReal (2 * p.1 ^ α * Real.exp (-2 * p.1 * p.2))) :=
    (ENNReal.measurable_ofReal.comp ((hFm_meas.comp measurable_snd).norm.pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (measurable_fst.pow_const α)).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_const.mul measurable_fst).mul measurable_snd))))
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_two_mul_rpow_mul_exp_neg_two_mul hα ht, mul_comm]

private lemma integral_rpow_mul_exp_neg_complex_Ioi {β : ℝ} (hβ : 0 < β) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    ∫ t in Ioi (0 : ℝ), ((t ^ β : ℝ) : ℂ) * exp (-w * (t : ℂ)) =
      (Real.Gamma (β + 1) : ℂ) / w ^ ((β + 1 : ℝ) : ℂ) := by
  let g₁ : ℂ → ℂ := fun z ↦ ∫ t in Ioi (0 : ℝ), ((t ^ β : ℝ) : ℂ) * exp (-z * (t : ℂ))
  let g₂ : ℂ → ℂ := fun z ↦ (Real.Gamma (β + 1) : ℂ) / z ^ ((β + 1 : ℝ) : ℂ)
  have hg₁_diff : DifferentiableOn ℂ g₁ openRightHalfPlane := by
    intro z₀ hz₀
    have hz0 : 0 < z₀.re := mem_openRightHalfPlane_iff.mp hz₀
    set r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz0
    let σ : ℝ → ℂ := fun t ↦ ((t ^ β : ℝ) : ℂ) * exp (-(r : ℂ) * (t : ℂ))
    have hσ_cont : Continuous σ :=
      (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hβ.le)).mul (by fun_prop)
    have hσ_mem : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := by
      rw [memLp_two_iff_integrable_sq_norm hσ_cont.aestronglyMeasurable]
      have hint := integrableOn_rpow_mul_exp_neg_mul_Ioi (α := 2 * β) (c := 2 * r)
        (by linarith) (mul_pos two_pos hr)
      refine hint.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le β),
        Complex.norm_exp, mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul ht.le]
      have hre : (-(r : ℂ) * (t : ℂ)).re = -r * t := by simp
      rw [hre]; push_cast; ring_nf
    have hdiff_σ : DifferentiableAt ℂ (fun z : ℂ ↦ halfPlaneLaplace σ (z - (r : ℂ))) z₀ := by
      have hmem : z₀ - (r : ℂ) ∈ openRightHalfPlane := by
        simp [mem_openRightHalfPlane_iff, r]; linarith
      exact DifferentiableAt.comp (g := halfPlaneLaplace σ) (f := fun z : ℂ ↦ z - (r : ℂ)) z₀
        ((differentiableOn_halfPlaneLaplace hσ_mem).differentiableAt
          (isOpen_openRightHalfPlane.mem_nhds hmem))
        ((differentiableAt_id : DifferentiableAt ℂ id z₀).sub_const _)
    have heq : g₁ =ᶠ[𝓝 z₀] fun z : ℂ ↦ halfPlaneLaplace σ (z - (r : ℂ)) :=
      Eventually.of_forall fun z ↦ by
        simp only [g₁, halfPlaneLaplace_def, σ]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    exact (hdiff_σ.congr_of_eventuallyEq heq).differentiableWithinAt
  have hg₂_diff : DifferentiableOn ℂ g₂ openRightHalfPlane := by
    intro z hz
    have hzre : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hzre)
    have hne : z ≠ 0 := fun h ↦ by simp [h] at hzre
    have hpow_diff : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ ((β + 1 : ℝ) : ℂ)) z :=
      (differentiableAt_id : DifferentiableAt ℂ id z).cpow_const hslit
    have hpow_ne : z ^ ((β + 1 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
    exact ((differentiableAt_const _).div hpow_diff hpow_ne).differentiableWithinAt
  have hg₁_ana : AnalyticOnNhd ℂ g₁ openRightHalfPlane :=
    hg₁_diff.analyticOnNhd isOpen_openRightHalfPlane
  have hg₂_ana : AnalyticOnNhd ℂ g₂ openRightHalfPlane :=
    hg₂_diff.analyticOnNhd isOpen_openRightHalfPlane
  have hpre : IsPreconnected openRightHalfPlane := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [mem_openRightHalfPlane_iff, add_re, smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hreal : ∀ x : ℝ, 0 < x → g₁ (x : ℂ) = g₂ (x : ℂ) := fun x hx ↦ by
    have hlhs : g₁ (x : ℂ) = ((∫ t in Ioi (0 : ℝ), t ^ β * Real.exp (-x * t) : ℝ) : ℂ) := by
      calc g₁ (x : ℂ)
          = ∫ t in Ioi (0 : ℝ), ((t ^ β * Real.exp (-x * t) : ℝ) : ℂ) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
              simp [Complex.ofReal_exp]
        _ = ((∫ t in Ioi (0 : ℝ), t ^ β * Real.exp (-x * t) : ℝ) : ℂ) :=
              integral_ofReal (𝕜 := ℂ)
    rw [hlhs, integral_rpow_mul_exp_neg_mul_Ioi_eq (by linarith) hx]
    simp only [g₂, Complex.ofReal_div]
    rw [← Complex.ofReal_cpow hx.le]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), g₁ z = g₂ z := by
    let u : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hu_ne : ∀ n : ℕ, u n ≠ 1 := fun n h ↦ by
      have h' := congrArg Complex.re h
      simp only [u, ofReal_re, one_re] at h'
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hu_tendsto : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hu_ne⟩
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      exact ((Complex.continuous_ofReal.tendsto 1).comp h1).congr fun n ↦ by simp [u]
    exact hu_tendsto.frequently (Frequently.of_forall fun n ↦
      hreal (1 + 1 / ((n : ℝ) + 1)) (by positivity))
  have h1mem : (1 : ℂ) ∈ openRightHalfPlane := by simp [mem_openRightHalfPlane_iff]
  exact hg₁_ana.eqOn_of_preconnected_of_frequently_eq hg₂_ana hpre h1mem hfreq hw

end GammaHelpers

/-! ### Paley–Wiener Isometric Equivalence for `HalfPlaneWeightedBergmanSpace α` -/

namespace HalfPlaneWeightedBergmanSpace

section PaleyWiener

private lemma memLp_and_eLpNorm_laplace_eq {α : ℝ} (hα : -1 < α) {F : ℝ → ℂ}
    (hF : MemLp F 2 (bergmanLaplaceMeasure α)) :
    MemLp (halfPlaneLaplace F) 2 (weightedHalfPlaneAreaMeasure α) ∧
      ∫⁻ z, ‖halfPlaneLaplace F z‖ₑ ^ 2 ∂weightedHalfPlaneAreaMeasure α =
        ∫⁻ t, ‖F t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α := by
  have hdiff := differentiableOn_halfPlaneLaplace_of_memLp_bergmanLaplace hα hF
  have hF_aesm : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
    hF.aestronglyMeasurable.mono_ac
      (volume_restrict_Ioi_absolutelyContinuous_bergmanLaplaceMeasure hα)
  have hlint : ∫⁻ z, ‖halfPlaneLaplace F z‖ₑ ^ 2 ∂weightedHalfPlaneAreaMeasure α =
      ∫⁻ t, ‖F t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α := by
    refine lintegral_weightedArea_eq_lintegral_bergmanLaplace hα hdiff.continuousOn hF_aesm ?_
    intro x hx
    set r : ℝ := x / 2
    have hr : 0 < r := half_pos hx
    let σ : ℝ → ℂ := fun t ↦ F t * exp (-(r : ℂ) * (t : ℂ))
    have hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) :=
      memLp_mul_exp_neg_Ioi_of_memLp_bergmanLaplace hα hr hF
    have hslice_eq : ∀ y : ℝ, halfPlaneLaplace F ((x : ℂ) + I * (y : ℂ)) =
        halfPlaneLaplace σ ((r : ℂ) + I * (y : ℂ)) := fun y ↦ by
      rw [halfPlaneLaplace_shift_eq]; congr 1
      have hx2 : (x : ℂ) = (r : ℂ) + (r : ℂ) := by simp [r]
      rw [hx2]; ring
    have hint_y : Integrable (fun y : ℝ ↦ ‖halfPlaneLaplace F ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
        volume := by
      have h1 := (isInHalfPlaneHardy_halfPlaneLaplaceExt hσ).integrable_sq_vertical hr
      refine h1.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hmem : (r : ℂ) + I * (y : ℂ) ∈ openRightHalfPlane := by
        simp [mem_openRightHalfPlane_iff, hr]
      rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hmem, ← hslice_eq y]
    have hnorm_σ : ∀ t : ℝ, ‖σ t‖ ^ 2 * Real.exp (-2 * r * t) =
        ‖F t‖ ^ 2 * Real.exp (-2 * x * t) := fun t ↦ by
      simp only [σ, norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_natCast_mul]
      have hre : (-(r : ℂ) * (t : ℂ)).re = -r * t := by simp
      rw [hre, mul_assoc, ← Real.exp_add]
      congr 2; simp only [Nat.cast_ofNat, r]; ring
    have hint_t : IntegrableOn (fun t : ℝ ↦ ‖F t‖ ^ 2 * Real.exp (-2 * x * t)) (Ioi (0 : ℝ)) := by
      have hσ_sq : IntegrableOn (fun t : ℝ ↦ ‖σ t‖ ^ 2) (Ioi (0 : ℝ)) := hσ.norm.integrable_sq
      refine hσ_sq.mono' ((hF_aesm.norm.pow 2).mul (Continuous.aestronglyMeasurable (by fun_prop)))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), ← hnorm_σ t]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    have hpl := integral_norm_halfPlaneLaplace_sq_vertical hσ hr
    simp_rw [← hslice_eq, hnorm_σ] at hpl
    exact ⟨hint_y, hint_t, hpl⟩
  refine ⟨?_, hlint⟩
  have haesm_w : AEStronglyMeasurable (halfPlaneLaplace F) (weightedHalfPlaneAreaMeasure α) :=
    aestronglyMeasurable_weightedHalfPlaneAreaMeasure_of_continuousOn hdiff.continuousOn
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm_w]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  have hfin : ∫⁻ t, ‖F t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α < ⊤ := by
    have h := hF.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hF.aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div] at h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl ⊤ h
  rw [hlint]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

private def laplaceMap {α : ℝ} (hα : -1 < α) :
    Lp ℂ 2 (bergmanLaplaceMeasure α) →ₗᵢ[ℂ] HalfPlaneWeightedBergmanSpace α where
  toFun F :=
    mkOfDifferentiableOn α (halfPlaneLaplace (F : ℝ → ℂ))
      (differentiableOn_halfPlaneLaplace_of_memLp_bergmanLaplace hα (Lp.memLp F))
      (memLp_and_eLpNorm_laplace_eq hα (Lp.memLp F)).1
  map_add' F G := by
    apply ext
    intro w hw
    simp only [add_apply, mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw]
    have hFG : ((F + G : Lp ℂ 2 (bergmanLaplaceMeasure α)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        (F : ℝ → ℂ) + (G : ℝ → ℂ) :=
      (ae_eq_bergmanLaplaceMeasure_iff hα).mp (Lp.coeFn_add F G)
    rw [halfPlaneLaplace_congr_ae hFG, halfPlaneLaplace_def, halfPlaneLaplace_def,
      halfPlaneLaplace_def]
    simp only [Pi.add_apply, add_mul]
    exact integral_add
      (integrableOn_mul_exp_neg_of_memLp_bergmanLaplace hα (Lp.memLp F) hw)
      (integrableOn_mul_exp_neg_of_memLp_bergmanLaplace hα (Lp.memLp G) hw)
  map_smul' c F := by
    apply ext
    intro w hw
    simp only [RingHom.id_apply, smul_apply, mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw]
    have hcF : ((c • F : Lp ℂ 2 (bergmanLaplaceMeasure α)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        c • (F : ℝ → ℂ) :=
      (ae_eq_bergmanLaplaceMeasure_iff hα).mp (Lp.coeFn_smul c F)
    rw [halfPlaneLaplace_congr_ae hcF, halfPlaneLaplace_smul]
  norm_map' F := by
    change ‖mkOfDifferentiableOn α (halfPlaneLaplace (F : ℝ → ℂ))
      (differentiableOn_halfPlaneLaplace_of_memLp_bergmanLaplace hα (Lp.memLp F))
      (memLp_and_eLpNorm_laplace_eq hα (Lp.memLp F)).1‖ = ‖F‖
    set g : HalfPlaneWeightedBergmanSpace α :=
      mkOfDifferentiableOn α (halfPlaneLaplace (F : ℝ → ℂ))
        (differentiableOn_halfPlaneLaplace_of_memLp_bergmanLaplace hα (Lp.memLp F))
        (memLp_and_eLpNorm_laplace_eq hα (Lp.memLp F)).1
    have hnorm_sq : ‖g‖ ^ 2 = ‖F‖ ^ 2 := by
      have h1 : ENNReal.ofReal (‖g‖ ^ 2) =
          ∫⁻ z, ‖halfPlaneLaplace (F : ℝ → ℂ) z‖ₑ ^ 2 ∂weightedHalfPlaneAreaMeasure α := by
        rw [ofReal_norm_sq_eq_lintegral]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mem_openRightHalfPlane_weightedHalfPlaneAreaMeasure α] with z hz
        rw [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      have h2 : ENNReal.ofReal (‖F‖ ^ 2) =
          ∫⁻ t, ‖(F : ℝ → ℂ) t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α := by
        rw [Lp.norm_def,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable F)]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
        have hfin : ∫⁻ t, ‖(F : ℝ → ℂ) t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α ≠ ⊤ := by
          have h := (Lp.memLp F).eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable F)] at h
          simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div] at h
          intro htop
          rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
          exact lt_irrefl ⊤ h
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin).ne,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      have h12 : ENNReal.ofReal (‖g‖ ^ 2) = ENNReal.ofReal (‖F‖ ^ 2) :=
        h1.trans ((memLp_and_eLpNorm_laplace_eq hα (Lp.memLp F)).2.trans h2.symm)
      exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h12
    have hnn1 : 0 ≤ ‖g‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖F‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖g‖ - ‖F‖)]

private lemma shifted_hardy_of_bergman {α : ℝ} (hα : -1 < α)
    (f : HalfPlaneWeightedBergmanSpace α) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ openRightHalfPlane, f (w + (ε : ℂ)) = halfPlaneLaplace (σ : ℝ → ℂ) w := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ f (w + (ε : ℂ))) openRightHalfPlane := by
    refine f.differentiableOn.comp (differentiableOn_id.add_const (ε : ℂ)) ?_
    intro w hw
    simp only [mem_openRightHalfPlane_iff, add_re, ofReal_re] at hw ⊢
    linarith
  set K : ℝ := max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))
  have hKnn : 0 ≤ K := le_trans (Real.rpow_nonneg (by norm_num) (-α)) (le_max_left _ _)
  have hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖f (((x : ℂ) + I * (y : ℂ)) + (ε : ℂ))‖ ^ 2) volume ∧
        ∫ y : ℝ, ‖f (((x : ℂ) + I * (y : ℂ)) + (ε : ℂ))‖ ^ 2 ≤ M := by
    refine ⟨(4 * K) * ε ^ (-(α + 1)) * ‖f‖ ^ 2, fun x hx ↦ ?_⟩
    have hslice := f.integrable_and_integral_norm_sq_vertical_slice_le (add_pos hx hε)
    have hpt : (fun y : ℝ ↦ ‖f (((x : ℂ) + I * (y : ℂ)) + (ε : ℂ))‖ ^ 2) =
        fun y : ℝ ↦ ‖f (((x + ε : ℝ) : ℂ) + I * (y : ℂ))‖ ^ 2 := by
      ext y
      have harg : ((x : ℂ) + I * (y : ℂ)) + (ε : ℂ) = ((x + ε : ℝ) : ℂ) + I * (y : ℂ) := by
        push_cast; ring
      rw [harg]
    rw [hpt]
    refine ⟨hslice.1, hslice.2.trans ?_⟩
    have hpow : (x + ε) ^ (-(α + 1)) ≤ ε ^ (-(α + 1)) :=
      Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)
    have h4K : 0 ≤ 4 * K := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow h4K) (sq_nonneg _)
  let H : HalfPlaneHardySpace := HalfPlaneHardySpace.ofHolomorphicBound hdiff hM
  refine ⟨paleyWienerEquiv.symm H, fun w hw ↦ ?_⟩
  rw [← HalfPlaneHardySpace.halfPlaneFunction_of_mem H hw]
  exact (HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound hdiff hM hw).symm

private lemma surjective_laplaceMap {α : ℝ} (hα : -1 < α) :
    Function.Surjective (laplaceMap hα) := by
  intro f
  choose σ hσ using fun ε : {r : ℝ // 0 < r} ↦ shifted_hardy_of_bergman hα f ε.property
  let σ1 : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) := σ ⟨1, one_pos⟩
  let F : ℝ → ℂ := fun t ↦ (σ1 : ℝ → ℂ) t * exp (t : ℂ)
  have hF_aesm : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
    (Lp.aestronglyMeasurable σ1).mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hσ_ae : ∀ ε : {r : ℝ // 0 < r},
      (σ ε : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ F t * exp (-(ε.val : ℂ) * (t : ℂ)) := by
    intro ε
    let g₁ : ℝ → ℂ := fun t ↦ (σ ε : ℝ → ℂ) t * exp (-(1 : ℂ) * (t : ℂ))
    let g₂ : ℝ → ℂ := fun t ↦ (σ1 : ℝ → ℂ) t * exp (-(ε.val : ℂ) * (t : ℂ))
    have hg₁ : MemLp g₁ 2 (volume.restrict (Ioi (0 : ℝ))) := by
      refine (Lp.memLp (σ ε)).mono
        ((Lp.aestronglyMeasurable (σ ε)).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(1 : ℂ) * (t : ℂ)).re = -t := by simp
      rw [hre]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
    have hg₂ : MemLp g₂ 2 (volume.restrict (Ioi (0 : ℝ))) := by
      refine (Lp.memLp σ1).mono
        ((Lp.aestronglyMeasurable σ1).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(ε.val : ℂ) * (t : ℂ)).re = -ε.val * t := by simp
      rw [hre]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [ε.property]))
    have hdiff_zero : ∀ w : ℝ, 0 < w → halfPlaneLaplace (g₁ - g₂) (w : ℂ) = 0 := by
      intro w hw
      have hwmem : (w : ℂ) ∈ openRightHalfPlane := by simp [mem_openRightHalfPlane_iff, hw]
      rw [halfPlaneLaplace_sub hg₁ hg₂ hwmem, sub_eq_zero]
      have h1 : halfPlaneLaplace g₁ (w : ℂ) =
          halfPlaneLaplace (σ ε : ℝ → ℂ) ((w : ℂ) + (1 : ℂ)) := by
        simpa [g₁] using halfPlaneLaplace_shift_eq (F := (σ ε : ℝ → ℂ)) 1 (w : ℂ)
      have h2 : halfPlaneLaplace g₂ (w : ℂ) =
          halfPlaneLaplace (σ1 : ℝ → ℂ) ((w : ℂ) + (ε.val : ℂ)) :=
        halfPlaneLaplace_shift_eq (F := (σ1 : ℝ → ℂ)) ε.val (w : ℂ)
      rw [h1, h2, ← hσ ε _ (by simp [mem_openRightHalfPlane_iff]; linarith),
        ← hσ ⟨1, one_pos⟩ _ (by simp [mem_openRightHalfPlane_iff]; linarith [ε.property])]
      congr 1; push_cast; ring
    have hae_sub := ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero (hg₁.sub hg₂) hdiff_zero
    filter_upwards [hae_sub] with t ht
    have hgt : g₁ t = g₂ t := sub_eq_zero.mp ht
    have hmul := congrArg (fun z : ℂ ↦ z * exp (t : ℂ)) hgt
    dsimp only [g₁, g₂, F] at hmul ⊢
    calc (σ ε : ℝ → ℂ) t
        = (σ ε : ℝ → ℂ) t * (exp (-(1 : ℂ) * (t : ℂ)) * exp (t : ℂ)) := by
            rw [← Complex.exp_add]; simp
      _ = (σ ε : ℝ → ℂ) t * exp (-(1 : ℂ) * (t : ℂ)) * exp (t : ℂ) := by ring
      _ = (σ1 : ℝ → ℂ) t * exp (-(ε.val : ℂ) * (t : ℂ)) * exp (t : ℂ) := hmul
      _ = (σ1 : ℝ → ℂ) t * exp (t : ℂ) * exp (-(ε.val : ℂ) * (t : ℂ)) := by ring
  have hlint : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂weightedHalfPlaneAreaMeasure α =
      ∫⁻ t, ‖F t‖ₑ ^ 2 ∂bergmanLaplaceMeasure α := by
    refine lintegral_weightedArea_eq_lintegral_bergmanLaplace hα f.continuousOn hF_aesm ?_
    intro x hx
    set r : ℝ := x / 2
    have hr : 0 < r := half_pos hx
    let σr := σ ⟨r, hr⟩
    have hslice_eq : ∀ y : ℝ, f ((x : ℂ) + I * (y : ℂ)) =
        halfPlaneLaplace (σr : ℝ → ℂ) ((r : ℂ) + I * (y : ℂ)) := fun y ↦ by
      have hmem : (r : ℂ) + I * (y : ℂ) ∈ openRightHalfPlane := by
        simp [mem_openRightHalfPlane_iff, hr]
      have hsum : ((r : ℂ) + I * (y : ℂ)) + (r : ℂ) = (x : ℂ) + I * (y : ℂ) := by
        have hx2 : (x : ℂ) = (r : ℂ) + (r : ℂ) := by simp [r]
        rw [hx2]; ring
      rw [← hsum]; exact hσ ⟨r, hr⟩ _ hmem
    have hae_norm : (fun t : ℝ ↦ ‖(σr : ℝ → ℂ) t‖ ^ 2 * Real.exp (-2 * r * t)) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ ‖F t‖ ^ 2 * Real.exp (-2 * x * t) := by
      filter_upwards [hσ_ae ⟨r, hr⟩] with t ht
      rw [ht, norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_natCast_mul, mul_assoc,
        ← Real.exp_add]
      have hre : (-(r : ℂ) * (t : ℂ)).re = -r * t := by simp
      rw [hre]; congr 2; simp only [Nat.cast_ofNat, r]; ring
    have hint_t : IntegrableOn (fun t : ℝ ↦ ‖F t‖ ^ 2 * Real.exp (-2 * x * t)) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ ‖(σr : ℝ → ℂ) t‖ ^ 2 * Real.exp (-2 * r * t))
          (Ioi (0 : ℝ)) := by
        refine (Lp.memLp σr).norm.integrable_sq.mono'
          (((Lp.aestronglyMeasurable σr).norm.pow 2).mul
            (Continuous.aestronglyMeasurable (by fun_prop))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
      exact h1.congr hae_norm
    have hpl := integral_norm_halfPlaneLaplace_sq_vertical (Lp.memLp σr) hr
    simp_rw [← hslice_eq] at hpl
    rw [integral_congr_ae hae_norm] at hpl
    exact ⟨(f.integrable_and_integral_norm_sq_vertical_slice_le hx).1, hint_t, hpl⟩
  have hF_mem : MemLp F 2 (bergmanLaplaceMeasure α) := by
    have hF_bm : AEStronglyMeasurable F (bergmanLaplaceMeasure α) :=
      hF_aesm.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF_bm]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    have hf_fin : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂weightedHalfPlaneAreaMeasure α < ⊤ := by
      have h := f.memLp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        f.memLp.aestronglyMeasurable] at h
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div] at h
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
      exact lt_irrefl ⊤ h
    rw [← hlint]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf_fin.ne
  refine ⟨hF_mem.toLp F, ?_⟩
  apply ext
  intro w hw
  simp only [laplaceMap, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw]
  have hw0 : 0 < w.re := mem_openRightHalfPlane_iff.mp hw
  set ε : ℝ := w.re / 2
  have hε : 0 < ε := half_pos hw0
  have htoLp : ((hF_mem.toLp F : Lp ℂ 2 (bergmanLaplaceMeasure α)) : ℝ → ℂ) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] F :=
    (ae_eq_bergmanLaplaceMeasure_iff hα).mp (hF_mem.coeFn_toLp)
  rw [halfPlaneLaplace_congr_ae htoLp]
  have hw' : w - (ε : ℂ) ∈ openRightHalfPlane := by
    simp [mem_openRightHalfPlane_iff, ε]; linarith
  have hfw := hσ ⟨ε, hε⟩ (w - (ε : ℂ)) hw'
  rw [sub_add_cancel] at hfw
  rw [hfw, halfPlaneLaplace_congr_ae (hσ_ae ⟨ε, hε⟩), halfPlaneLaplace_shift_eq, sub_add_cancel]

/-- The Paley–Wiener linear isometry equivalence
`Lp ℂ 2 (bergmanLaplaceMeasure α) ≃ₗᵢ[ℂ] HalfPlaneWeightedBergmanSpace α` for `α > -1`. -/
def laplaceEquiv {α : ℝ} (hα : -1 < α) :
    Lp ℂ 2 (bergmanLaplaceMeasure α) ≃ₗᵢ[ℂ] HalfPlaneWeightedBergmanSpace α :=
  LinearIsometryEquiv.ofSurjective (laplaceMap hα) (surjective_laplaceMap hα)

/-- Evaluation formula for `laplaceEquiv hα F` at `w ∈ openRightHalfPlane`. -/
theorem laplaceEquiv_apply {α : ℝ} (hα : -1 < α) (F : Lp ℂ 2 (bergmanLaplaceMeasure α))
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    laplaceEquiv hα F w = halfPlaneLaplace (F : ℝ → ℂ) w := by
  change (laplaceMap hα F) w = halfPlaneLaplace (F : ℝ → ℂ) w
  exact mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw

/-- Laplace representation of `f : HalfPlaneWeightedBergmanSpace α` via `(laplaceEquiv hα).symm`. -/
theorem apply_eq_halfPlaneLaplace_symm {α : ℝ} (hα : -1 < α)
    (f : HalfPlaneWeightedBergmanSpace α) {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    f w = halfPlaneLaplace ((laplaceEquiv hα).symm f : ℝ → ℂ) w := by
  have h := laplaceEquiv_apply hα ((laplaceEquiv hα).symm f) hw
  simpa using h

/-- `laplaceEquiv hα` preserves inner products. -/
theorem inner_laplaceEquiv {α : ℝ} (hα : -1 < α)
    (F G : Lp ℂ 2 (bergmanLaplaceMeasure α)) :
    ⟪laplaceEquiv hα F, laplaceEquiv hα G⟫_ℂ = ⟪F, G⟫_ℂ :=
  (laplaceEquiv hα).inner_map_map F G

end PaleyWiener

/-! ### Reproducing Kernels in `HalfPlaneWeightedBergmanSpace α` -/

section ReproducingKernel

private def reproducingKernelLaplaceFun (α : ℝ) (u : openRightHalfPlane) (t : ℝ) : ℂ :=
  ((2 ^ α / Real.Gamma (α + 1) * t ^ (α + 1) : ℝ) : ℂ) * exp (-star (u : ℂ) * (t : ℂ))

private lemma memLp_reproducingKernelLaplaceFun {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane) :
    MemLp (reproducingKernelLaplaceFun α u) 2 (bergmanLaplaceMeasure α) := by
  have hcont : Continuous (reproducingKernelLaplaceFun α u) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_rpow_const (by linarith)))).mul (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
    integrable_bergmanLaplaceMeasure_iff hα]
  have hu : 0 < (u : ℂ).re := mem_openRightHalfPlane_iff.mp u.property
  have hint : IntegrableOn
      (fun t : ℝ ↦ (2 ^ α / Real.Gamma (α + 1)) * (t ^ (α + 1) * Real.exp (-(2 * (u : ℂ).re) * t)))
      (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (α := α + 1) (c := 2 * (u : ℂ).re)
      (by linarith) (mul_pos two_pos hu)).const_mul (2 ^ α / Real.Gamma (α + 1))
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have htpos : 0 < t ^ (α + 1) := Real.rpow_pos_of_pos ht (α + 1)
  have hnn : 0 ≤ 2 ^ α / Real.Gamma (α + 1) * t ^ (α + 1) := by positivity
  simp only [reproducingKernelLaplaceFun, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hnn, Complex.norm_exp, mul_pow, ← Real.exp_natCast_mul]
  have hre : (-star (u : ℂ) * (t : ℂ)).re = -(u : ℂ).re * t := by simp
  rw [hre]
  have hexp : (2 : ℕ) * (-(u : ℂ).re * t) = -(2 * (u : ℂ).re) * t := by push_cast; ring
  rw [hexp]
  field_simp [hGpos.ne', h2pos.ne', htpos.ne']

/-- The Laplace-side reproducing kernel in `Lp ℂ 2 (bergmanLaplaceMeasure α)` associated to
`u ∈ openRightHalfPlane`, represented a.e. by
`t ↦ (2 ^ α / Γ(α + 1) * t ^ (α + 1)) * exp (-star u * t)`. -/
def reproducingKernelLaplace {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane) :
    Lp ℂ 2 (bergmanLaplaceMeasure α) :=
  (memLp_reproducingKernelLaplaceFun hα u).toLp (reproducingKernelLaplaceFun α u)

/-- Almost-everywhere formula for `reproducingKernelLaplace hα u` with respect to
`bergmanLaplaceMeasure α`. -/
theorem reproducingKernelLaplace_coeFn_ae {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane) :
    (reproducingKernelLaplace hα u : ℝ → ℂ) =ᵐ[bergmanLaplaceMeasure α]
      fun t : ℝ ↦ ((2 ^ α / Real.Gamma (α + 1) * t ^ (α + 1) : ℝ) : ℂ) *
        exp (-star (u : ℂ) * (t : ℂ)) :=
  (memLp_reproducingKernelLaplaceFun hα u).coeFn_toLp

/-- The reproducing kernel `K_u ∈ HalfPlaneWeightedBergmanSpace α` at `u ∈ openRightHalfPlane`. -/
def reproducingKernel {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane) :
    HalfPlaneWeightedBergmanSpace α :=
  laplaceEquiv hα (reproducingKernelLaplace hα u)

/-- Definitional expansion of `reproducingKernel`. -/
theorem reproducingKernel_def {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane) :
    reproducingKernel hα u = laplaceEquiv hα (reproducingKernelLaplace hα u) := by rfl

/-- Reproducing property `⟪reproducingKernel hα u, f⟫_ℂ = f u`. -/
@[simp] theorem inner_reproducingKernel {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane)
    (f : HalfPlaneWeightedBergmanSpace α) :
    ⟪reproducingKernel hα u, f⟫_ℂ = f u := by
  let F : Lp ℂ 2 (bergmanLaplaceMeasure α) := (laplaceEquiv hα).symm f
  have h1 : ⟪reproducingKernel hα u, f⟫_ℂ = ⟪reproducingKernelLaplace hα u, F⟫_ℂ := by
    have hf : f = laplaceEquiv hα F := ((laplaceEquiv hα).apply_symm_apply f).symm
    rw [reproducingKernel_def, hf, inner_laplaceEquiv]
  rw [h1, L2.inner_def, integral_bergmanLaplaceMeasure_eq hα]
  have hae : (reproducingKernelLaplace hα u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      reproducingKernelLaplaceFun α u :=
    (ae_eq_bergmanLaplaceMeasure_iff hα).mp (reproducingKernelLaplace_coeFn_ae hα u)
  rw [apply_eq_halfPlaneLaplace_symm hα f u.property, halfPlaneLaplace_def]
  refine integral_congr_ae ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht (htpos : 0 < t)
  rw [ht, RCLike.inner_apply, Complex.real_smul]
  simp only [reproducingKernelLaplaceFun, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_neg, RCLike.star_def]
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have htpos' : 0 < t ^ (α + 1) := Real.rpow_pos_of_pos htpos (α + 1)
  have hcancel : (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) *
      (2 ^ α / Real.Gamma (α + 1) * t ^ (α + 1)) = 1 := by
    field_simp [hGpos.ne', h2pos.ne', htpos'.ne']
  have hcancelC : ((Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)) : ℝ) : ℂ) *
      ((2 ^ α / Real.Gamma (α + 1) * t ^ (α + 1) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hcancel
  have hconj_u : (starRingEnd ℂ) ((starRingEnd ℂ) (u : ℂ)) = (u : ℂ) :=
    Complex.conj_conj (u : ℂ)
  rw [hconj_u]
  calc ((Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)) : ℝ) : ℂ) *
        ((F : ℝ → ℂ) t * (((2 ^ α / Real.Gamma (α + 1) * t ^ (α + 1) : ℝ) : ℂ) *
          exp (-(u : ℂ) * (t : ℂ))))
      = (((Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)) : ℝ) : ℂ) *
          ((2 ^ α / Real.Gamma (α + 1) * t ^ (α + 1) : ℝ) : ℂ)) *
          ((F : ℝ → ℂ) t * exp (-(u : ℂ) * (t : ℂ))) := by ring
    _ = (F : ℝ → ℂ) t * exp (-(u : ℂ) * (t : ℂ)) := by rw [hcancelC, one_mul]

/-- Characterization of `reproducingKernel hα u` by its reproducing property. -/
theorem eq_reproducingKernel_iff {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane)
    (k : HalfPlaneWeightedBergmanSpace α) :
    k = reproducingKernel hα u ↔ ∀ f : HalfPlaneWeightedBergmanSpace α, ⟪k, f⟫_ℂ = f u := by
  constructor
  · rintro rfl f; exact inner_reproducingKernel hα u f
  · intro h
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [h f, inner_reproducingKernel]

/-- Explicit closed-form formula for the reproducing kernel:
`K_u(z) = 2 ^ α * (α + 1) / (z + star u) ^ (α + 2)`. -/
theorem reproducingKernel_apply {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane)
    {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    reproducingKernel hα u z =
      ((2 ^ α * (α + 1) : ℝ) : ℂ) / (z + star (u : ℂ)) ^ ((α + 2 : ℝ) : ℂ) := by
  rw [reproducingKernel_def, laplaceEquiv_apply hα _ hz]
  have hae : (reproducingKernelLaplace hα u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      reproducingKernelLaplaceFun α u :=
    (ae_eq_bergmanLaplaceMeasure_iff hα).mp (reproducingKernelLaplace_coeFn_ae hα u)
  rw [halfPlaneLaplace_congr_ae hae, halfPlaneLaplace_def]
  have hfun : EqOn
      (fun t : ℝ ↦ reproducingKernelLaplaceFun α u t * exp (-z * (t : ℂ)))
      (fun t : ℝ ↦ ((2 ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) *
        (((t ^ (α + 1) : ℝ) : ℂ) * exp (-(z + star (u : ℂ)) * (t : ℂ))))
      (Ioi (0 : ℝ)) := fun t _ ↦ by
    simp only [reproducingKernelLaplaceFun, Complex.ofReal_mul]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add]
    congr 3; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
  have hzu : z + star (u : ℂ) ∈ openRightHalfPlane := by
    simp only [mem_openRightHalfPlane_iff, add_re, star_def, conj_re]
    linarith [mem_openRightHalfPlane_iff.mp hz, mem_openRightHalfPlane_iff.mp u.property]
  rw [integral_rpow_mul_exp_neg_complex_Ioi (by linarith : 0 < α + 1) hzu]
  have hG : Real.Gamma (α + 1 + 1) = (α + 1) * Real.Gamma (α + 1) :=
    Real.Gamma_add_one (by linarith)
  have hGpos : (Real.Gamma (α + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hα2 : α + 1 + 1 = α + 2 := by ring
  rw [hα2] at hG ⊢
  rw [hG, mul_div_assoc']
  congr 1
  push_cast
  field_simp [hGpos]

/-- Exact squared norm formula for the reproducing kernel:
`‖reproducingKernel hα u‖ ^ 2 = (α + 1) / (4 * u.re ^ (α + 2))`. -/
@[simp] theorem norm_reproducingKernel_sq {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane) :
    ‖reproducingKernel hα u‖ ^ 2 = (α + 1) / (4 * (u : ℂ).re ^ (α + 2)) := by
  have hinner : ((‖reproducingKernel hα u‖ ^ 2 : ℝ) : ℂ) =
      reproducingKernel hα u u := by
    rw [← inner_reproducingKernel hα u (reproducingKernel hα u)]
    simp [Complex.ofReal_pow]
  have hre := congrArg Complex.re hinner
  rw [Complex.ofReal_re, reproducingKernel_apply hα u u.property] at hre
  rw [hre]
  have hu : 0 < (u : ℂ).re := mem_openRightHalfPlane_iff.mp u.property
  have hsum : (u : ℂ) + star (u : ℂ) = ((2 * (u : ℂ).re : ℝ) : ℂ) := by
    rw [star_def, Complex.add_conj]
  rw [hsum, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div, Complex.ofReal_re,
    Real.mul_rpow zero_le_two hu.le, Real.rpow_add two_pos]
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
  have huα : (u : ℂ).re ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos hu (α + 2)).ne'
  rw [h22]
  field_simp [h2α, huα]

/-- Every reproducing kernel `reproducingKernel hα u` is nonzero. -/
@[simp] theorem reproducingKernel_ne_zero {α : ℝ} (hα : -1 < α) (u : openRightHalfPlane) :
    reproducingKernel hα u ≠ 0 := by
  intro h
  have hsq := norm_reproducingKernel_sq hα u
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < (α + 1) / (4 * (u : ℂ).re ^ (α + 2)) :=
    div_pos (by linarith)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mem_openRightHalfPlane_iff.mp u.property) _))
  linarith

/-- Adjoint action of a bounded composition operator on reproducing kernels:
`T† (K_u) = K_{φ(u)}`. -/
theorem adjoint_compOp_reproducingKernel {α : ℝ} (hα : -1 < α) {φ : ℂ → ℂ}
    {T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α}
    (hT : IsCompositionOp φ T) (u : openRightHalfPlane) (hφu : φ u ∈ openRightHalfPlane) :
    ContinuousLinearMap.adjoint T (reproducingKernel hα u) =
      reproducingKernel hα ⟨φ u, hφu⟩ := by
  rw [eq_reproducingKernel_iff hα ⟨φ u, hφu⟩]
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
    (isCompositionOp_iff.mp hT) f u u.property]

/-- For `α > -1`, `HalfPlaneWeightedBergmanSpace α` is nontrivial, witnessed by
`reproducingKernel hα ⟨1, _⟩ ≠ 0`. -/
theorem nontrivial_of_neg_one_lt {α : ℝ} (hα : -1 < α) :
    Nontrivial (HalfPlaneWeightedBergmanSpace α) :=
  ⟨⟨reproducingKernel hα ⟨1, by simp [mem_openRightHalfPlane_iff]⟩, 0,
    reproducingKernel_ne_zero hα _⟩⟩

end ReproducingKernel

end HalfPlaneWeightedBergmanSpace

/-! ### Log-Coordinate Unitary Equivalence `L²(ℝ) ≃ₗᵢ[ℂ] L²((0, ∞), μ_α)` -/

section LogCoordinateEquiv

private lemma lintegral_Ioi_eq_lintegral_comp_exp (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g t = ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u) * g (Real.exp u) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g,
    Measure.restrict_univ]
  refine lintegral_congr fun u ↦ ?_
  rw [abs_of_pos (Real.exp_pos u)]

private lemma quasiMeasurePreserving_log :
    QuasiMeasurePreserving Real.log (volume.restrict (Ioi (0 : ℝ))) volume := by
  refine ⟨Real.measurable_log.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply Real.measurable_log hs,
    Measure.restrict_apply (Real.measurable_log hs)]
  have h1 : volume (Real.log ⁻¹' s ∩ Ioi (0 : ℝ)) =
      ∫⁻ t in Ioi (0 : ℝ), (Real.log ⁻¹' s).indicator (fun _ ↦ 1) t := by
    rw [lintegral_indicator (Real.measurable_log hs), setLIntegral_one,
      Measure.restrict_apply (Real.measurable_log hs)]
  rw [h1, lintegral_Ioi_eq_lintegral_comp_exp]
  have h2 : (fun u : ℝ ↦ ENNReal.ofReal (Real.exp u) *
      (Real.log ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.exp u)) =
      s.indicator (fun u : ℝ ↦ ENNReal.ofReal (Real.exp u)) := by
    ext u
    by_cases hu : u ∈ s
    · have hu' : Real.exp u ∈ Real.log ⁻¹' s := by simp [hu]
      simp [hu, hu']
    · have hu' : Real.exp u ∉ Real.log ⁻¹' s := by simp [hu]
      simp [hu, hu']
  rw [h2, lintegral_indicator hs, setLIntegral_measure_zero s _ hs0]

private lemma quasiMeasurePreserving_exp :
    QuasiMeasurePreserving Real.exp volume (volume.restrict (Ioi (0 : ℝ))) := by
  refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply Real.measurable_exp hs]
  have hvol0 : volume (s ∩ Ioi (0 : ℝ)) = 0 := by
    simpa [Measure.restrict_apply hs] using hs0
  have h1 : ∫⁻ t in Ioi (0 : ℝ), s.indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) t = 0 := by
    rw [lintegral_indicator hs, Measure.restrict_restrict hs]
    exact setLIntegral_measure_zero _ _ hvol0
  rw [lintegral_Ioi_eq_lintegral_comp_exp] at h1
  have h2 : (fun u : ℝ ↦ ENNReal.ofReal (Real.exp u) *
      s.indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) (Real.exp u)) =
      (Real.exp ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext u
    by_cases hu : Real.exp u ∈ s
    · have hu' : u ∈ Real.exp ⁻¹' s := hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu',
        ← ENNReal.ofReal_mul (Real.exp_pos u).le, mul_inv_cancel₀ (Real.exp_pos u).ne',
        ENNReal.ofReal_one]
    · have hu' : u ∉ Real.exp ⁻¹' s := hu
      simp [hu, hu']
  rw [h2, lintegral_indicator (Real.measurable_exp hs), setLIntegral_one] at h1
  exact h1

private def bergmanLogForwardFun (α : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * t ^ (α / 2) : ℝ) : ℂ) * g (Real.log t)

private def bergmanLogInverseFun (α : ℝ) (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) : ℝ) : ℂ) * F (Real.exp u)

private lemma eLpNorm_bergmanLogForwardFun {α : ℝ} (hα : -1 < α) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (bergmanLogForwardFun α g) (bergmanLaplaceMeasure α) ∧
      eLpNorm (bergmanLogForwardFun α g) 2 (bergmanLaplaceMeasure α) = eLpNorm g 2 volume := by
  have hcomp_Ioi : AEStronglyMeasurable (fun t : ℝ ↦ g (Real.log t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    hg.comp_quasiMeasurePreserving quasiMeasurePreserving_log
  have hwt_meas : Measurable
      (fun t : ℝ ↦ ((Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * t ^ (α / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_id.pow_const (α / 2)))
  have h_aesm_Ioi : AEStronglyMeasurable (bergmanLogForwardFun α g)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hwt_meas.aestronglyMeasurable.mul hcomp_Ioi
  have h_aesm : AEStronglyMeasurable (bergmanLogForwardFun α g) (bergmanLaplaceMeasure α) :=
    h_aesm_Ioi.mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨h_aesm, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) h_aesm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  congr 1
  rw [bergmanLaplaceMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_bergmanLaplaceDensity α).aemeasurable
      (h_aesm_Ioi.eNorm.pow_const 2)]
  rw [lintegral_Ioi_eq_lintegral_comp_exp]
  refine lintegral_congr fun u ↦ ?_
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have hepos : 0 < Real.exp u := Real.exp_pos u
  have hnn : 0 ≤ Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u) ^ (α / 2) := by positivity
  simp only [Pi.mul_apply, bergmanLogForwardFun, Real.log_exp]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg h2pos.le hGpos.le), ← Real.rpow_natCast,
    ← Real.rpow_mul hepos.le, show α / 2 * (2 : ℕ) = α by push_cast; ring]
  rw [← ENNReal.ofReal_mul (bergmanLaplaceDensity_pos hα hepos).le,
    ← ENNReal.ofReal_mul hepos.le]
  congr 1
  have hexp_pow : (Real.exp u) ^ (α + 1) = (Real.exp u) ^ α * Real.exp u := by
    rw [Real.rpow_add hepos, Real.rpow_one]
  rw [hexp_pow]
  have heα : (Real.exp u) ^ α ≠ 0 := (Real.rpow_pos_of_pos hepos α).ne'
  field_simp [hGpos.ne', h2pos.ne', hepos.ne', heα]

private lemma eLpNorm_bergmanLogInverseFun {α : ℝ} (hα : -1 < α) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (bergmanLaplaceMeasure α)) :
    AEStronglyMeasurable (bergmanLogInverseFun α F) volume ∧
      eLpNorm (bergmanLogInverseFun α F) 2 volume = eLpNorm F 2 (bergmanLaplaceMeasure α) := by
  have hF_Ioi : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
    hF.mono_ac (volume_restrict_Ioi_absolutelyContinuous_bergmanLaplaceMeasure hα)
  have hcomp : AEStronglyMeasurable (fun u : ℝ ↦ F (Real.exp u)) volume :=
    hF_Ioi.comp_quasiMeasurePreserving quasiMeasurePreserving_exp
  have hwt_cont : Continuous
      (fun u : ℝ ↦ ((Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) : ℝ) : ℂ)) :=
    by fun_prop
  have h_aesm : AEStronglyMeasurable (bergmanLogInverseFun α F) volume :=
    hwt_cont.aestronglyMeasurable.mul hcomp
  refine ⟨h_aesm, ?_⟩
  have hfwd := (eLpNorm_bergmanLogForwardFun hα h_aesm).2
  rw [← hfwd]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_pos_bergmanLaplaceMeasure α] with t (ht : 0 < t)
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  simp only [bergmanLogForwardFun, bergmanLogInverseFun, Real.exp_log ht]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have hsqrt : Real.sqrt (2 ^ α / Real.Gamma (α + 1)) *
      Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg h2pos.le hGpos.le)]
    have h1 : 2 ^ α / Real.Gamma (α + 1) * (Real.Gamma (α + 1) / 2 ^ α) = 1 := by
      field_simp [hGpos.ne', h2pos.ne']
    rw [h1, Real.sqrt_one]
  have hrpow : t ^ (α / 2) * Real.exp (-α * Real.log t / 2) = 1 := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
    have h0 : Real.log t * (α / 2) + -α * Real.log t / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  have h1 : Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * t ^ (α / 2) *
      (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * Real.log t / 2)) = 1 := by
    calc Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * t ^ (α / 2) *
          (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * Real.log t / 2))
        = (Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * Real.sqrt (Real.Gamma (α + 1) / 2 ^ α)) *
            (t ^ (α / 2) * Real.exp (-α * Real.log t / 2)) := by ring
      _ = 1 * 1 := by rw [hsqrt, hrpow]
      _ = 1 := mul_one 1
  rw [h1, Complex.ofReal_one, one_mul]

private lemma memLp_bergmanLogForwardFun {α : ℝ} (hα : -1 < α)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (bergmanLogForwardFun α (g : ℝ → ℂ)) 2 (bergmanLaplaceMeasure α) := by
  have ⟨_, heq⟩ := eLpNorm_bergmanLogForwardFun hα (Lp.aestronglyMeasurable g)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (heq.symm ▸ (Lp.memLp g).eLpNorm_lt_top)

private lemma memLp_bergmanLogInverseFun {α : ℝ} (hα : -1 < α)
    (F : Lp ℂ 2 (bergmanLaplaceMeasure α)) :
    MemLp (bergmanLogInverseFun α (F : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
  have ⟨_, heq⟩ := eLpNorm_bergmanLogInverseFun hα (Lp.aestronglyMeasurable F)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (heq.symm ▸ (Lp.memLp F).eLpNorm_lt_top)

/-- The log-coordinate unitary equivalence
`Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 (bergmanLaplaceMeasure α)` for `α > -1`, mapping
`g ↦ (t ↦ √(2 ^ α / Γ(α + 1)) * t ^ (α / 2) * g (log t))` with inverse
`F ↦ (u ↦ √(Γ(α + 1) / 2 ^ α) * exp (-α * u / 2) * F (exp u))`. -/
def bergmanLogEquiv {α : ℝ} (hα : -1 < α) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (bergmanLaplaceMeasure α) where
  toFun g := (memLp_bergmanLogForwardFun hα g).toLp (bergmanLogForwardFun α (g : ℝ → ℂ))
  invFun F := (memLp_bergmanLogInverseFun hα F).toLp (bergmanLogInverseFun α (F : ℝ → ℂ))
  map_add' g₁ g₂ := by
    apply Lp.ext
    have hadd : ((g₁ + g₂ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] (g₁ : ℝ → ℂ) + (g₂ : ℝ → ℂ) :=
      Lp.coeFn_add g₁ g₂
    have hcomp : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ((g₁ + g₂ : Lp ℂ 2 volume) : ℝ → ℂ) (Real.log t) =
          (g₁ : ℝ → ℂ) (Real.log t) + (g₂ : ℝ → ℂ) (Real.log t) :=
      hadd.comp_tendsto quasiMeasurePreserving_log.tendsto_ae
    filter_upwards [(memLp_bergmanLogForwardFun hα (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_bergmanLogForwardFun hα g₁).toLp _)
        ((memLp_bergmanLogForwardFun hα g₂).toLp _),
      (memLp_bergmanLogForwardFun hα g₁).coeFn_toLp,
      (memLp_bergmanLogForwardFun hα g₂).coeFn_toLp,
      (ae_eq_bergmanLaplaceMeasure_iff hα).mpr hcomp] with t ht0 htadd ht1 ht2 htc
    rw [ht0, htadd, Pi.add_apply, ht1, ht2]
    simp only [bergmanLogForwardFun, htc, mul_add]
  map_smul' c g := by
    apply Lp.ext
    have hsmul : ((c • g : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] c • (g : ℝ → ℂ) :=
      Lp.coeFn_smul c g
    have hcomp : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ((c • g : Lp ℂ 2 volume) : ℝ → ℂ) (Real.log t) = c * (g : ℝ → ℂ) (Real.log t) :=
      hsmul.comp_tendsto quasiMeasurePreserving_log.tendsto_ae
    filter_upwards [(memLp_bergmanLogForwardFun hα (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_bergmanLogForwardFun hα g).toLp _),
      (memLp_bergmanLogForwardFun hα g).coeFn_toLp,
      (ae_eq_bergmanLaplaceMeasure_iff hα).mpr hcomp] with t ht0 hts ht1 htc
    simp only [RingHom.id_apply] at hts ⊢
    rw [ht0, hts, Pi.smul_apply, smul_eq_mul, ht1]
    simp only [bergmanLogForwardFun, htc]; ring
  left_inv g := by
    apply Lp.ext
    have hae_fwd := (ae_eq_bergmanLaplaceMeasure_iff hα).mp
      (memLp_bergmanLogForwardFun hα g).coeFn_toLp
    have hcomp : ∀ᵐ u ∂volume,
        ((memLp_bergmanLogForwardFun hα g).toLp _ : ℝ → ℂ) (Real.exp u) =
          bergmanLogForwardFun α (g : ℝ → ℂ) (Real.exp u) :=
      hae_fwd.comp_tendsto quasiMeasurePreserving_exp.tendsto_ae
    filter_upwards [(memLp_bergmanLogInverseFun hα _).coeFn_toLp, hcomp] with u hu hcu
    rw [hu]
    simp only [bergmanLogInverseFun, hcu, bergmanLogForwardFun, Real.log_exp]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
    have hsqrt : Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) *
        Real.sqrt (2 ^ α / Real.Gamma (α + 1)) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hGpos.le h2pos.le)]
      have h1 : Real.Gamma (α + 1) / 2 ^ α * (2 ^ α / Real.Gamma (α + 1)) = 1 := by
        field_simp [hGpos.ne', h2pos.ne']
      rw [h1, Real.sqrt_one]
    have hexp : Real.exp (-α * u / 2) * (Real.exp u) ^ (α / 2) = 1 := by
      rw [← Real.exp_mul, ← Real.exp_add]
      have h0 : -α * u / 2 + u * (α / 2) = 0 := by ring
      rw [h0, Real.exp_zero]
    have h1 : Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) *
        (Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u) ^ (α / 2)) = 1 := by
      calc Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) *
            (Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u) ^ (α / 2))
          = (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.sqrt (2 ^ α / Real.Gamma (α + 1))) *
              (Real.exp (-α * u / 2) * (Real.exp u) ^ (α / 2)) := by ring
        _ = 1 * 1 := by rw [hsqrt, hexp]
        _ = 1 := mul_one 1
    rw [h1, Complex.ofReal_one, one_mul]
  right_inv F := by
    apply Lp.ext
    have hae_inv := (memLp_bergmanLogInverseFun hα F).coeFn_toLp
    have hcomp_Ioi : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ((memLp_bergmanLogInverseFun hα F).toLp _ : ℝ → ℂ) (Real.log t) =
          bergmanLogInverseFun α (F : ℝ → ℂ) (Real.log t) :=
      hae_inv.comp_tendsto quasiMeasurePreserving_log.tendsto_ae
    have hcomp := (ae_eq_bergmanLaplaceMeasure_iff hα).mpr hcomp_Ioi
    filter_upwards [(memLp_bergmanLogForwardFun hα _).coeFn_toLp, hcomp,
      ae_pos_bergmanLaplaceMeasure α] with t ht hct (htpos : 0 < t)
    rw [ht]
    simp only [bergmanLogForwardFun, hct, bergmanLogInverseFun, Real.exp_log htpos]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
    have hsqrt : Real.sqrt (2 ^ α / Real.Gamma (α + 1)) *
        Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg h2pos.le hGpos.le)]
      have h1 : 2 ^ α / Real.Gamma (α + 1) * (Real.Gamma (α + 1) / 2 ^ α) = 1 := by
        field_simp [hGpos.ne', h2pos.ne']
      rw [h1, Real.sqrt_one]
    have hrpow : t ^ (α / 2) * Real.exp (-α * Real.log t / 2) = 1 := by
      rw [Real.rpow_def_of_pos htpos, ← Real.exp_add]
      have h0 : Real.log t * (α / 2) + -α * Real.log t / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    have h1 : Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * t ^ (α / 2) *
        (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * Real.log t / 2)) = 1 := by
      calc Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * t ^ (α / 2) *
            (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * Real.log t / 2))
          = (Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * Real.sqrt (Real.Gamma (α + 1) / 2 ^ α)) *
              (t ^ (α / 2) * Real.exp (-α * Real.log t / 2)) := by ring
        _ = 1 * 1 := by rw [hsqrt, hrpow]
        _ = 1 := mul_one 1
    rw [h1, Complex.ofReal_one, one_mul]
  norm_map' g := by
    change ‖(memLp_bergmanLogForwardFun hα g).toLp (bergmanLogForwardFun α (g : ℝ → ℂ))‖ = ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def, (eLpNorm_bergmanLogForwardFun hα (Lp.aestronglyMeasurable g)).2]

/-- Almost-everywhere formula for `bergmanLogEquiv hα g` with respect to
`bergmanLaplaceMeasure α`. -/
theorem bergmanLogEquiv_coeFn_ae {α : ℝ} (hα : -1 < α) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (bergmanLogEquiv hα g : ℝ → ℂ) =ᵐ[bergmanLaplaceMeasure α]
      fun t : ℝ ↦ ((Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * t ^ (α / 2) : ℝ) : ℂ) *
        g (Real.log t) :=
  (memLp_bergmanLogForwardFun hα g).coeFn_toLp

/-- Almost-everywhere formula for `(bergmanLogEquiv hα).symm F` with respect to `volume`. -/
theorem bergmanLogEquiv_symm_coeFn_ae {α : ℝ} (hα : -1 < α)
    (F : Lp ℂ 2 (bergmanLaplaceMeasure α)) :
    ((bergmanLogEquiv hα).symm F : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ((Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) : ℝ) : ℂ) *
        F (Real.exp u) :=
  (memLp_bergmanLogInverseFun hα F).coeFn_toLp

end LogCoordinateEquiv

end

end

end Complex
