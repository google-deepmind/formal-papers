module

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.NumberTheory.ZetaValues

/-!
# Paley–Wiener $L^\infty$–$L^2$ Embedding, Riesz Derivative Interpolation, and Bernstein Inequality

This module establishes the sharp pointwise $L^\infty$–$L^2$ Nikolskii–Plancherel bound, Riesz's
discrete derivative interpolation series, and Bernstein's inequalities for continuous band-limited
functions on $\mathbb{R}$ in both angular frequency (`MeasureTheory.IsBandLimited`,
`MeasureTheory.IsRealBandLimited`) and ordinary frequency (`MeasureTheory.IsPaleyWiener`).

## Main declarations

* `MeasureTheory.Lp.isPaleyWiener_iff_isBandLimited`,
  `MeasureTheory.isPaleyWiener_iff_isBandLimited`,
  `MeasureTheory.isBandLimited_iff_isPaleyWienerOfAngular`,
  `MeasureTheory.IsBandLimited.comp_add_right`,
  `MeasureTheory.IsBandLimited.comp_add_left`, `MeasureTheory.IsRealBandLimited.comp_add_right`,
  `MeasureTheory.IsRealBandLimited.comp_add_left`
* `MeasureTheory.IsBandLimited.norm_le_sqrt_mul_lpNorm`,
  `MeasureTheory.IsRealBandLimited.abs_le_sqrt_mul_lpNorm`
* `MeasureTheory.IsBandLimited.isBandLimited_deriv`,
  `MeasureTheory.IsRealBandLimited.isRealBandLimited_deriv`,
  `MeasureTheory.IsBandLimited.hasSum_riesz_deriv`,
  `MeasureTheory.IsBandLimited.deriv_eq_tsum_riesz`,
  `MeasureTheory.IsRealBandLimited.hasSum_riesz_deriv`,
  `MeasureTheory.IsRealBandLimited.deriv_eq_tsum_riesz`
* `MeasureTheory.IsBandLimited.norm_deriv_le_of_riesz`,
  `MeasureTheory.IsBandLimited.norm_iteratedDeriv_le_of_riesz`,
  `MeasureTheory.IsBandLimited.norm_fwdDiff_iter_le`,
  `MeasureTheory.IsRealBandLimited.abs_deriv_le`,
  `MeasureTheory.IsRealBandLimited.abs_iteratedDeriv_le`,
  `MeasureTheory.IsRealBandLimited.abs_fwdDiff_iter_le`,
  `MeasureTheory.IsPaleyWiener.isPaleyWiener_deriv`, `MeasureTheory.IsPaleyWiener.norm_deriv_le`,
  `MeasureTheory.IsPaleyWiener.norm_iteratedDeriv_le`,
  `MeasureTheory.IsPaleyWiener.norm_fwdDiff_iter_le`
* `MeasureTheory.abs_sinc_zero_eq_sqrt_inv_pi_mul_lpNorm`, `MeasureTheory.abs_deriv_sinc_le_one`,
  `MeasureTheory.abs_iteratedDeriv_sinc_le_one`,
  `MeasureTheory.exists_isRealBandLimited_gt_mul_bound`

## References

* Dorian Florescu, Ayush Bhandari, *Multi-Dimensional Unlimited Sampling and Robust
  Reconstruction*, arXiv:2209.06426 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### 1. Ordinary-to-Angular Paley–Wiener Bridge and Translation Invariance -/

section PaleyWienerBridge

/-- On $L^2(\mathbb{R}, \mathbb{C})$, ordinary-frequency Paley–Wiener band-limitation at bandwidth
`B` is equivalent to angular-frequency band-limitation at bandwidth `2 * Real.pi * B`. -/
theorem Lp.isPaleyWiener_iff_isBandLimited {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    Lp.IsPaleyWiener B f ↔ Lp.IsBandLimited (2 * Real.pi * B) f := by
  rw [Lp.isPaleyWiener_iff, Lp.isBandLimited_iff, Lp.bochnerPlancherelEquiv_def,
    LinearIsometryEquiv.trans_apply]
  set g : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hc' : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hscale_ne : |(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc g
  constructor
  · intro hg
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
    filter_upwards [hdil, hqmp.ae hg] with ξ hξ1 hξ2 hlt
    simp only [smul_eq_mul, Complex.real_smul] at hξ1 hξ2
    rw [Real.norm_eq_abs] at hlt
    have hlt' : B < |(2 * Real.pi)⁻¹ * ξ| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      exact (lt_inv_mul_iff₀ Real.two_pi_pos).mpr hlt
    rw [hξ1, hξ2 hlt', mul_zero]
  · intro hbl
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc'
    filter_upwards [hqmp.ae hdil, hqmp.ae hbl] with η hη1 hη2 hlt
    simp only [smul_eq_mul, Complex.real_smul, inv_mul_cancel_left₀ hc'] at hη1 hη2
    have h0 := hη2 (by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_lt_mul_of_pos_left hlt Real.two_pi_pos)
    rw [hη1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hscale_ne)

/-- Ordinary-frequency `IsPaleyWiener B f` is equivalent to angular-frequency
`IsBandLimited (2 * Real.pi * B) f`. -/
theorem isPaleyWiener_iff_isBandLimited {B : ℝ} {f : ℝ → ℂ} :
    IsPaleyWiener B f ↔ IsBandLimited (2 * Real.pi * B) f := by
  rw [isPaleyWiener_def, isBandLimited_iff_memLp_and_ae]
  exact exists_congr fun _ ↦ Lp.isPaleyWiener_iff_isBandLimited

/-- Angular-frequency `IsBandLimited σ f` is equivalent to ordinary-frequency
`IsPaleyWiener (σ / (2 * Real.pi)) f`. -/
theorem isBandLimited_iff_isPaleyWienerOfAngular {σ : ℝ} {f : ℝ → ℂ} :
    IsBandLimited σ f ↔ IsPaleyWiener (σ / (2 * Real.pi)) f := by
  rw [isPaleyWiener_iff_isBandLimited, mul_div_cancel₀ σ Real.two_pi_pos.ne']

/-- Right spatial translation `x ↦ f (x + y)` preserves `IsBandLimited σ`. -/
theorem IsBandLimited.comp_add_right {σ : ℝ} {f : ℝ → ℂ} (hf : IsBandLimited σ f) (y : ℝ) :
    IsBandLimited σ (fun x : ℝ ↦ f (x + y)) := by
  rw [isBandLimited_iff_isPaleyWienerOfAngular] at hf ⊢
  exact (hf.lp_isPaleyWiener.translate (-y)).isPaleyWiener_coeFn.of_ae_eq
    ((Gabor.coeFn_translateLp_toLp (-y) hf.memLp_two).trans
      (.of_forall fun x ↦ by simp [Gabor.translateFun_apply, sub_neg_eq_add]))

/-- Left spatial translation `x ↦ f (y + x)` preserves `IsBandLimited σ`. -/
theorem IsBandLimited.comp_add_left {σ : ℝ} {f : ℝ → ℂ} (hf : IsBandLimited σ f) (y : ℝ) :
    IsBandLimited σ (fun x : ℝ ↦ f (y + x)) := by
  simpa only [add_comm y] using hf.comp_add_right y

/-- Right spatial translation `x ↦ f (x + y)` preserves `IsRealBandLimited σ`. -/
theorem IsRealBandLimited.comp_add_right {σ : ℝ} {f : ℝ → ℝ} (hf : IsRealBandLimited σ f)
    (y : ℝ) : IsRealBandLimited σ (fun x : ℝ ↦ f (x + y)) := by
  rw [isRealBandLimited_iff]; exact hf.toIsBandLimited.comp_add_right y

/-- Left spatial translation `x ↦ f (y + x)` preserves `IsRealBandLimited σ`. -/
theorem IsRealBandLimited.comp_add_left {σ : ℝ} {f : ℝ → ℝ} (hf : IsRealBandLimited σ f)
    (y : ℝ) : IsRealBandLimited σ (fun x : ℝ ↦ f (y + x)) := by
  rw [isRealBandLimited_iff]; exact hf.toIsBandLimited.comp_add_left y

end PaleyWienerBridge

/-! ### 2. Sharp $L^\infty$–$L^2$ Nikolskii–Plancherel Bound -/

section UniformBound

/-- **Sharp $L^\infty$–$L^2$ Paley–Wiener bound**: for `0 ≤ σ`, every continuous `σ`-band-limited
function `f : ℝ → ℂ` satisfies `‖f x‖ ≤ Real.sqrt (σ / Real.pi) * ‖hf.memLp_two.toLp f‖`. -/
theorem IsBandLimited.norm_le_sqrt_mul_lpNorm {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (x : ℝ) :
    ‖f x‖ ≤ Real.sqrt (σ / Real.pi) * ‖hf.memLp_two.toLp f‖ := by
  have hpw : IsPaleyWiener (σ / (2 * Real.pi)) f := isBandLimited_iff_isPaleyWienerOfAngular.mp hf
  obtain ⟨F, _, hFx, hFbd⟩ := hpw.exists_entire_extension (div_nonneg hσ Real.two_pi_pos.le) hf_cont
  have h0 := hFbd (x : ℂ)
  rw [hFx x, Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
    show 2 * (σ / (2 * Real.pi)) = σ / Real.pi by field_simp [Real.pi_ne_zero]] at h0
  have hnorm_eq : ‖hpw.memLp_two.toLp f‖ = ‖hf.memLp_two.toLp f‖ := by rw [Lp.norm_toLp]
  rwa [hnorm_eq] at h0

private lemma norm_toLp_ofReal_eq {f : ℝ → ℝ} (hR : MemLp f 2 (volume : Measure ℝ))
    (hC : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 (volume : Measure ℝ)) :
    ‖hC.toLp (fun x : ℝ ↦ (f x : ℂ))‖ = ‖hR.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp,
    eLpNorm_congr_norm_ae hC.aestronglyMeasurable hR.aestronglyMeasurable
      (.of_forall fun x ↦ Complex.norm_real (f x))]

/-- **Sharp real $L^\infty$–$L^2$ Paley–Wiener bound**: for `0 ≤ σ`, every continuous real
`σ`-band-limited function satisfies `|f x| ≤ Real.sqrt (σ / Real.pi) * ‖hf.memLp_two.toLp f‖`. -/
theorem IsRealBandLimited.abs_le_sqrt_mul_lpNorm {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (x : ℝ) :
    |f x| ≤ Real.sqrt (σ / Real.pi) * ‖hf.memLp_two.toLp f‖ := by
  have hc_cont : Continuous fun t : ℝ ↦ (f t : ℂ) := Complex.continuous_ofReal.comp hf_cont
  have h := hf.toIsBandLimited.norm_le_sqrt_mul_lpNorm hσ hc_cont x
  rwa [Complex.norm_real, Real.norm_eq_abs,
    norm_toLp_ofReal_eq hf.memLp_two hf.toIsBandLimited.memLp_two] at h

end UniformBound

/-! ### 3. Spectral Differentiation and Riesz's Discrete Interpolation Formula -/

section RieszInterpolation

private lemma hasDerivAt_angularInvFourier_real {σ : ℝ} {F : ℝ → ℂ}
    (hF_int : Integrable F volume) (hsupp : ∀ᵐ k ∂volume, σ < |k| → F k = 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ angularInvFourier F (t : ℂ))
      (angularInvFourier (fun k : ℝ ↦ Complex.I * (k : ℂ) * F k) (x : ℂ)) x := by
  let R : ℝ := max σ 0
  let G : ℝ → ℝ → ℂ := fun t k ↦ F k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  let G' : ℝ → ℝ → ℂ :=
    fun t k ↦ (Complex.I * (k : ℂ) * F k) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hG_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (G t) volume :=
    Eventually.of_forall fun _ ↦
      hF_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable
  have hG_int : Integrable (G x) volume := hF_int.norm.mono'
    (hF_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
    (.of_forall fun k ↦ by
      rw [norm_mul, show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hG'_meas : AEStronglyMeasurable (G' x) volume :=
    ((by fun_prop : Continuous fun k : ℝ ↦ Complex.I * (k : ℂ)).aestronglyMeasurable.mul
      hF_int.aestronglyMeasurable).mul (by fun_prop : Continuous _).aestronglyMeasurable
  have h_bound : ∀ᵐ k ∂volume, ∀ t ∈ Metric.ball x 1, ‖G' t k‖ ≤ R * ‖F k‖ := by
    filter_upwards [hsupp] with k hk t _
    by_cases hle : |k| ≤ σ
    · dsimp only [G']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, show Complex.I * (k : ℂ) * (t : ℂ) = ((k * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left σ 0)) (norm_nonneg (F k))
    · simp [G', hk (lt_of_not_ge hle)]
  have h_diff : ∀ᵐ k ∂volume, ∀ t ∈ Metric.ball x 1, HasDerivAt (G · k) (G' t k) t :=
    Eventually.of_forall fun k t _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (k : ℂ) * (u : ℂ)) (Complex.I * k) t := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (k : ℂ))
      simpa [G, G', mul_assoc, mul_left_comm, mul_comm] using hlin.cexp.const_mul (F k)
  simpa only [angularInvFourier_apply, G, G'] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      hG_meas hG_int hG'_meas h_bound (hF_int.norm.const_mul R) h_diff).2

private lemma isBandLimited_hasDerivAt_spectral {σ : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) :
    let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 (hf.memLp_two.toLp f)
    (∀ᵐ k ∂volume, σ < |k| → (F : ℝ → ℂ) k = 0) ∧ Integrable (F : ℝ → ℂ) volume ∧
      (∀ x : ℝ, f x = angularInvFourier (F : ℝ → ℂ) (x : ℂ)) ∧
      (∀ x : ℝ, HasDerivAt f
        (angularInvFourier (fun k : ℝ ↦ Complex.I * (k : ℂ) * (F : ℝ → ℂ) k) (x : ℂ)) x) := by
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 fLp
  have hsupp : ∀ᵐ k ∂volume, σ < |k| → (F : ℝ → ℂ) k = 0 := by
    filter_upwards [Lp.isBandLimited_iff.mp hf.lp_isBandLimited,
      Lp.coeFn_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) (Lp.bochnerPlancherelEquiv ℝ ℂ fLp)]
      with k hk1 hk2 hlt
    dsimp only [F]; rw [angularFourierL2_apply, hk2, Pi.smul_apply, smul_eq_mul,
      hk1 (by simpa [Real.norm_eq_abs] using hlt), mul_zero]
  have hF_int : Integrable (F : ℝ → ℂ) volume := Lp.integrable_of_ae_eq_zero_of_lt_norm F (by
    filter_upwards [hsupp] with k hk hlt; exact hk (by simpa [Real.norm_eq_abs] using hlt))
  have hF_eq : ∀ x : ℝ, f x = angularInvFourier (F : ℝ → ℂ) (x : ℂ) := fun x ↦ by
    have hsymm := coeFn_angularFourierL2_symm_toLp hF_int (Lp.memLp F)
    rw [Lp.toLp_coeFn F (Lp.memLp F), angularFourierL2.symm_apply_apply] at hsymm
    have hcont_inv : Continuous fun u : ℝ ↦ angularInvFourier (F : ℝ → ℂ) (u : ℂ) :=
      (differentiable_angularInvFourier_of_support hF_int hsupp).continuous.comp
        Complex.continuous_ofReal
    exact congrFun ((hf_cont.ae_eq_iff_eq volume hcont_inv).mp
      (hf.memLp_two.coeFn_toLp.symm.trans hsymm)) x
  exact ⟨hsupp, hF_int, hF_eq, fun x ↦
    (hasDerivAt_angularInvFourier_real hF_int hsupp x).congr_of_eventuallyEq (.of_forall hF_eq)⟩

private lemma deriv_isBandLimited_and_continuous {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) :
    IsBandLimited σ (deriv f) ∧ Continuous (deriv f) := by
  obtain ⟨hsupp, hF_int, _, hderiv⟩ := isBandLimited_hasDerivAt_spectral hf_cont hf
  set F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 (hf.memLp_two.toLp f)
  let F' : ℝ → ℂ := fun k ↦ Complex.I * (k : ℂ) * (F : ℝ → ℂ) k
  have hF'_supp : ∀ᵐ k ∂volume, σ < |k| → F' k = 0 := by
    filter_upwards [hsupp] with k hk hlt; simp [F', hk hlt]
  have hF'_meas : AEStronglyMeasurable F' volume :=
    (by fun_prop : Continuous fun k : ℝ ↦ Complex.I * (k : ℂ)).aestronglyMeasurable.mul
      (Lp.memLp F).aestronglyMeasurable
  have hF'_bd : ∀ᵐ k ∂volume, ‖F' k‖ ≤ σ * ‖(F : ℝ → ℂ) k‖ := by
    filter_upwards [hsupp] with k hk
    by_cases hle : |k| ≤ σ
    · simp only [F', norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg (F k))
    · rw [show F' k = 0 by simp [F', hk (lt_of_not_ge hle)], norm_zero]
      exact mul_nonneg hσ (norm_nonneg (F k))
  rw [show deriv f = fun x : ℝ ↦ angularInvFourier F' (x : ℂ) from funext fun x ↦ (hderiv x).deriv]
  exact ⟨isBandLimited_angularInvFourier_of_support
      (MemLp.mono' ((Lp.memLp F).norm.const_mul σ) hF'_meas hF'_bd) hF'_supp,
    (differentiable_angularInvFourier_of_support
      ((hF_int.norm.const_mul σ).mono' hF'_meas hF'_bd) hF'_supp).continuous.comp
      Complex.continuous_ofReal⟩

/-- Differentiation preserves `IsBandLimited σ` (`0 ≤ σ`) for continuous band-limited functions. -/
theorem IsBandLimited.isBandLimited_deriv {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) : IsBandLimited σ (deriv f) :=
  (deriv_isBandLimited_and_continuous hσ hf_cont hf).1

private lemma differentiable_of_isBandLimited {σ : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) : Differentiable ℝ f :=
  fun x ↦ ((isBandLimited_hasDerivAt_spectral hf_cont hf).2.2.2 x).differentiableAt

private lemma deriv_ofReal_comp_of_isRealBandLimited {σ : ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) :
    deriv (Complex.ofReal ∘ f) = fun x : ℝ ↦ ((deriv f x : ℝ) : ℂ) :=
  funext fun x ↦
    (((hf.contDiff_of_continuous hf_cont 1).differentiable one_ne_zero) x).hasDerivAt
      |>.ofReal_comp.deriv

/-- Differentiation preserves `IsRealBandLimited σ` (`0 ≤ σ`) for continuous real band-limited
functions. -/
theorem IsRealBandLimited.isRealBandLimited_deriv {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) : IsRealBandLimited σ (deriv f) := by
  rw [isRealBandLimited_iff, ← deriv_ofReal_comp_of_isRealBandLimited hf_cont hf]
  exact hf.toIsBandLimited.isBandLimited_deriv hσ (Complex.continuous_ofReal.comp hf_cont)

private def rieszTriangle (σ k : ℝ) : ℝ := |k + σ| - |k - σ| - k

private lemma rieszTriangle_neg (σ k : ℝ) : rieszTriangle σ (-k) = -rieszTriangle σ k := by
  simp only [rieszTriangle, show -k + σ = -(k - σ) by ring, show -k - σ = -(k + σ) by ring, abs_neg]
  ring

private lemma rieszTriangle_of_abs_le {σ k : ℝ} (hk : |k| ≤ σ) : rieszTriangle σ k = k := by
  obtain ⟨h1, h2⟩ := abs_le.mp hk
  simp only [rieszTriangle, abs_of_nonneg (by linarith : 0 ≤ k + σ),
    abs_of_nonpos (by linarith : k - σ ≤ 0)]; ring

private lemma rieszTriangle_two_mul_sub {σ u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * σ) :
    rieszTriangle σ (2 * σ - u) = rieszTriangle σ u := by
  simp only [rieszTriangle, show 2 * σ - u + σ = 3 * σ - u by ring,
    show 2 * σ - u - σ = σ - u by ring, abs_of_nonneg (by linarith : 0 ≤ 3 * σ - u),
    abs_of_nonneg (by linarith : 0 ≤ u + σ), abs_sub_comm σ u]; ring

private lemma integral_mul_sin_eq {σ a : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..σ, u * Real.sin (a * u) =
      Real.sin (a * σ) / a ^ 2 - σ * Real.cos (a * σ) / a := by
  let H : ℝ → ℝ := fun u ↦ Real.sin (a * u) / a ^ 2 - u * Real.cos (a * u) / a
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) σ, HasDerivAt H (u * Real.sin (a * u)) u := fun u _ ↦ by
    refine (((((hasDerivAt_id' u).const_mul a).sin).div_const (a ^ 2)).sub
      (((hasDerivAt_id' u).mul (((hasDerivAt_id' u).const_mul a).cos)).div_const a)).congr_deriv ?_
    field_simp [ha]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ u * Real.sin (a * u)).intervalIntegrable 0 σ)]
  simp [H]

private lemma riesz_triangle_interval_integral {σ : ℝ} (hσ : 0 < σ) (n : ℤ) :
    ∫ k in (-2 * σ)..(2 * σ),
        Complex.I * (rieszTriangle σ k : ℂ) *
          Complex.exp (Complex.I * (((n : ℝ) * Real.pi / (2 * σ) : ℝ) : ℂ) * (k : ℂ)) =
      -((2 : ℂ) * ↑(∫ u in (0 : ℝ)..σ,
        u * (Real.sin ((n : ℝ) * Real.pi / (2 * σ) * u) +
          Real.sin ((n : ℝ) * Real.pi - (n : ℝ) * Real.pi / (2 * σ) * u)))) := by
  set ω : ℝ := (n : ℝ) * Real.pi / (2 * σ)
  let g : ℝ → ℂ :=
    fun k ↦ Complex.I * (rieszTriangle σ k : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))
  have hg_cont : Continuous g := by dsimp only [g, rieszTriangle]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-2 * σ) 0) (hg_cont.intervalIntegrable 0 (2 * σ)),
    show (∫ k in (-2 * σ)..(0 : ℝ), g k) = ∫ k in (0 : ℝ)..(2 * σ), g (-k) by simp,
    ← intervalIntegral.integral_add (f := fun k ↦ g (-k)) (g := g)
      ((hg_cont.comp continuous_neg).intervalIntegrable 0 (2 * σ))
      (hg_cont.intervalIntegrable 0 (2 * σ))]
  have hpt : ∀ k : ℝ, g (-k) + g k =
      -((2 : ℂ) * ((rieszTriangle σ k * Real.sin (ω * k) : ℝ) : ℂ)) := fun k ↦ by
    dsimp only [g]; rw [rieszTriangle_neg, Complex.ofReal_neg, Complex.ofReal_mul,
      show Complex.I * (ω : ℂ) * ((-k : ℝ) : ℂ) = ((-(ω * k) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * (ω : ℂ) * (k : ℂ) = ((ω * k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hpt, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  congr 3
  have hreal_cont : Continuous (fun k : ℝ ↦ rieszTriangle σ k * Real.sin (ω * k)) := by
    dsimp only [rieszTriangle]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hreal_cont.intervalIntegrable 0 σ) (hreal_cont.intervalIntegrable σ (2 * σ))]
  have hleft : ∫ u in (0 : ℝ)..σ, rieszTriangle σ u * Real.sin (ω * u) =
      ∫ u in (0 : ℝ)..σ, u * Real.sin (ω * u) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hσ.le] at hu
      rw [rieszTriangle_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun k : ℝ ↦ rieszTriangle σ k * Real.sin (ω * k)) (2 * σ) (a := 0) (b := σ)
  simp only [sub_zero, show 2 * σ - σ = σ by ring] at hsub
  have hright : ∫ k in σ..(2 * σ), rieszTriangle σ k * Real.sin (ω * k) =
      ∫ u in (0 : ℝ)..σ, u * Real.sin ((n : ℝ) * Real.pi - ω * u) := by
    rw [← hsub]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hσ.le] at hu
    rw [rieszTriangle_two_mul_sub hu.1 (by linarith [hu.2]),
      rieszTriangle_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)]
    congr 2; dsimp only [ω]; field_simp [hσ.ne']
  rw [hleft, hright, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable 0 σ)
    ((by fun_prop : Continuous _).intervalIntegrable 0 σ)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma riesz_circle_inner {σ : ℝ} (hσ : 0 < σ) [Fact (0 < 4 * σ)]
    {Ψ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 4 * σ))}
    (hΨ : (Ψ : AddCircle (4 * σ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.liftIoc (4 * σ) (-2 * σ) (fun k : ℝ ↦ -Complex.I * (rieszTriangle σ k : ℂ)))
    (n : ℤ) :
    ⟪Ψ, AddCircle.fourierLp (T := 4 * σ) 2 n⟫_ℂ =
      (4 * σ : ℝ)⁻¹ • (-((2 : ℂ) * ↑(∫ u in (0 : ℝ)..σ,
        u * (Real.sin ((n : ℝ) * Real.pi / (2 * σ) * u) +
          Real.sin ((n : ℝ) * Real.pi - (n : ℝ) * Real.pi / (2 * σ) * u))))) := by
  rw [L2.inner_def]
  have hint : ∫ t : AddCircle (4 * σ), ⟪Ψ t, AddCircle.fourierLp (T := 4 * σ) 2 n t⟫_ℂ
        ∂AddCircle.haarAddCircle =
      ∫ t : AddCircle (4 * σ), AddCircle.liftIoc (4 * σ) (-2 * σ)
        (fun k : ℝ ↦ Complex.I * (rieszTriangle σ k : ℂ) * AddCircle.fourier n (k : AddCircle
            (4 * σ))) t
        ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ, AddCircle.coeFn_fourierLp 2 n] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    dsimp only [AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
    have hcoe : (((AddCircle.equivIoc (4 * σ) (-2 * σ) t : ℝ) : AddCircle (4 * σ))) = t :=
      (AddCircle.equivIoc (4 * σ) (-2 * σ)).symm_apply_apply t
    rw [hcoe]
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    ring
  rw [hint, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
    show -2 * σ + 4 * σ = 2 * σ by ring,
    show (∫ k in (-2 * σ)..(2 * σ),
        Complex.I * (rieszTriangle σ k : ℂ) * AddCircle.fourier n (k : AddCircle (4 * σ))) =
      ∫ k in (-2 * σ)..(2 * σ), Complex.I * (rieszTriangle σ k : ℂ) *
        Complex.exp (Complex.I * (((n : ℝ) * Real.pi / (2 * σ) : ℝ) : ℂ) * (k : ℂ)) from
      intervalIntegral.integral_congr fun k _ ↦ by
        rw [AddCircle.fourier_coe_apply]; congr 2
        have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
        push_cast; field_simp [hσc]; ring,
    riesz_triangle_interval_integral hσ n]

private lemma riesz_circle_inner_odd {σ : ℝ} (hσ : 0 < σ) [Fact (0 < 4 * σ)]
    {Ψ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 4 * σ))}
    (hΨ : (Ψ : AddCircle (4 * σ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.liftIoc (4 * σ) (-2 * σ) (fun k : ℝ ↦ -Complex.I * (rieszTriangle σ k : ℂ)))
    (m : ℤ) :
    ⟪Ψ, AddCircle.fourierLp (T := 4 * σ) 2 (-(2 * m + 1))⟫_ℂ =
      ((4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
  set n : ℤ := -(2 * m + 1)
  rw [riesz_circle_inner hσ hΨ n]
  set a : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (2 * σ)
  have h2m1_ne : (2 * (m : ℝ) + 1 : ℝ) ≠ 0 := fun h0 ↦ by
    have hodd : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have ha_ne : a ≠ 0 := div_ne_zero (mul_ne_zero h2m1_ne Real.pi_ne_zero) (by positivity)
  have hsin_sum : ∀ u : ℝ, Real.sin ((n : ℝ) * Real.pi / (2 * σ) * u) +
      Real.sin ((n : ℝ) * Real.pi - (n : ℝ) * Real.pi / (2 * σ) * u) = -2 * Real.sin (a * u) :=
    fun u ↦ by
      rw [show (n : ℝ) * Real.pi - (n : ℝ) * Real.pi / (2 * σ) * u =
          (a * u - Real.pi) + (-m : ℤ) * (2 * Real.pi) by dsimp only [n, a]; push_cast; ring,
        show (n : ℝ) * Real.pi / (2 * σ) * u = -(a * u) by dsimp only [n, a]; push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_sub_pi, Real.sin_neg]; ring
  have hint_eval : ∫ u in (0 : ℝ)..σ, u * (Real.sin ((n : ℝ) * Real.pi / (2 * σ) * u) +
        Real.sin ((n : ℝ) * Real.pi - (n : ℝ) * Real.pi / (2 * σ) * u)) =
      -2 * ((-1 : ℝ) ^ m / a ^ 2) := by
    rw [show (fun u : ℝ ↦ u * (Real.sin ((n : ℝ) * Real.pi / (2 * σ) * u) +
          Real.sin ((n : ℝ) * Real.pi - (n : ℝ) * Real.pi / (2 * σ) * u))) =
        fun u : ℝ ↦ -2 * (u * Real.sin (a * u)) from funext fun u ↦ by rw [hsin_sum u]; ring,
      intervalIntegral.integral_const_mul, integral_mul_sin_eq ha_ne,
      show a * σ = Real.pi / 2 + (m : ℝ) * Real.pi by dsimp only [a]; field_simp [hσ.ne']; ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
    ring
  rw [hint_eval, Complex.real_smul]; dsimp only [a]
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2m1c : ((2 * (m : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2m1_ne
  push_cast at h2m1c ⊢; field_simp [hσc, hpic, h2m1c]; ring

private lemma hasSum_riesz_deriv_zero {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) :
    HasSum (fun m : ℤ ↦
      ((4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
        f ((2 * (m : ℝ) + 1) * Real.pi / (2 * σ))) (deriv f 0) := by
  obtain ⟨hsupp, _, hF_eq, hderiv⟩ := isBandLimited_hasDerivAt_spectral hf_cont hf
  set F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 (hf.memLp_two.toLp f)
  let T : ℝ := 4 * σ
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hT_fact : Fact (0 < T) := ⟨hT_pos⟩
  have hT_add : -2 * σ + T = 2 * σ := by dsimp only [T]; ring
  have hF_2σ_eq : ∀ t : ℝ, f t = ∫ k in (-(2 * σ))..(2 * σ),
      (F : ℝ → ℂ) k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [hF_eq t, angularInvFourier_apply, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with k hk
    by_cases hk_mem : k ∈ Icc (-(2 * σ)) (2 * σ)
    · rw [Set.indicator_of_mem hk_mem]
    · rw [Set.indicator_of_notMem hk_mem]; rw [mem_Icc, ← abs_le, not_le] at hk_mem
      rw [hk (by linarith), zero_mul]
  have hderiv0_eq : deriv f 0 = ∫ k in (-2 * σ)..(2 * σ),
      Complex.I * (rieszTriangle σ k : ℂ) * (F : ℝ → ℂ) k := by
    rw [(hderiv 0).deriv, angularInvFourier_apply, show -2 * σ = -(2 * σ) by ring,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with k hk
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    by_cases hle : |k| ≤ σ
    · have hk_mem : k ∈ Icc (-(2 * σ)) (2 * σ) :=
        ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
      rw [Set.indicator_of_mem hk_mem, rieszTriangle_of_abs_le hle]
    · by_cases hk_mem : k ∈ Icc (-(2 * σ)) (2 * σ) <;> simp [hk_mem, hk (lt_of_not_ge hle)]
  have hF_Ioc_mem : MemLp (F : ℝ → ℂ) 2 (volume.restrict (Ioc (-2 * σ) (-2 * σ + T))) := by
    rw [hT_add]; exact (Lp.memLp F).restrict _
  let G₀ : AddCircle T → ℂ := AddCircle.liftIoc T (-2 * σ) (F : ℝ → ℂ)
  have hG₀_mem : MemLp G₀ 2 (AddCircle.haarAddCircle (T := T)) :=
    hF_Ioc_mem.memLp_liftIoc.haarAddCircle
  let G : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := hG₀_mem.toLp G₀
  let ψFun : ℝ → ℂ := fun k ↦ -Complex.I * (rieszTriangle σ k : ℂ)
  let Ψ₀ : AddCircle T → ℂ := AddCircle.liftIoc T (-2 * σ) ψFun
  have hΨ₀_mem : MemLp Ψ₀ 2 (AddCircle.haarAddCircle (T := T)) := by
    have : Fact (volume (Ioc (-2 * σ) (-2 * σ + T)) < ⊤) := ⟨measure_Ioc_lt_top⟩
    refine (MemLp.of_bound (by dsimp only [ψFun, rieszTriangle]; fun_prop) (8 * σ) ?_)
      |>.memLp_liftIoc.haarAddCircle
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun k hk ↦ ?_
    rw [hT_add] at hk; dsimp only [ψFun, rieszTriangle]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |k + σ| ≤ 3 * σ := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have h2 : |k - σ| ≤ 3 * σ := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have h3 : |k| ≤ 2 * σ := abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
    have h4 : |(|k + σ| - |k - σ|) - k| ≤ |(|k + σ| - |k - σ|)| + |k| := abs_sub _ _
    have h5 : |(|k + σ| - |k - σ|)| ≤ |k + σ| + |k - σ| := by
      simpa only [abs_abs] using abs_sub (|k + σ|) (|k - σ|)
    linarith
  let Ψ : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := hΨ₀_mem.toLp Ψ₀
  have h_sum_inner := (innerSL ℂ Ψ).hasSum (AddCircle.hasSum_fourier_series_L2 G)
  simp only [innerSL_apply_apply] at h_sum_inner
  have h_LHS : ⟪Ψ, G⟫_ℂ = ((T : ℂ)⁻¹) * deriv f 0 := by
    rw [L2.inner_def, show (∫ t : AddCircle T, ⟪Ψ t, G t⟫_ℂ ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle T, star (Ψ₀ t) * G₀ t ∂AddCircle.haarAddCircle from integral_congr_ae (by
          filter_upwards [hΨ₀_mem.coeFn_toLp, hG₀_mem.coeFn_toLp] with t hΨt hGt
          rw [hΨt, hGt, RCLike.inner_apply, mul_comm, ← Complex.star_def]),
      AddCircle.integral_haarAddCircle, Complex.real_smul, Complex.ofReal_inv,
      show (fun t : AddCircle T ↦ star (Ψ₀ t) * G₀ t) =
        AddCircle.liftIoc T (-2 * σ) (fun k : ℝ ↦ star (ψFun k) * (F : ℝ → ℂ) k) from rfl,
      AddCircle.integral_liftIoc_eq_intervalIntegral, hT_add, hderiv0_eq]
    congr 1; exact intervalIntegral.integral_congr fun k _ ↦ by simp [ψFun, Complex.conj_ofReal]
  have h_coeff : ∀ m : ℤ, AddCircle.fourierCoeff G (-(2 * m + 1)) =
      ((T : ℂ)⁻¹) * f ((2 * (m : ℝ) + 1) * Real.pi / (2 * σ)) := fun m ↦ by
    rw [AddCircle.fourierCoeff_congr_ae hG₀_mem.coeFn_toLp, AddCircle.fourierCoeff_liftIoc_eq,
      AddCircle.fourierCoeffOn_eq_integral, hT_add, Complex.real_smul,
      show 2 * σ - -2 * σ = T by dsimp only [T]; ring, one_div, Complex.ofReal_inv,
      hF_2σ_eq ((2 * (m : ℝ) + 1) * Real.pi / (2 * σ)), show -(2 * σ) = -2 * σ by ring]
    congr 1; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [neg_neg, smul_eq_mul, AddCircle.fourier_coe_apply, mul_comm _ ((F : ℝ → ℂ) k)]
    congr 2; dsimp only [T]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast; field_simp [hσc]; ring
  let ι : ℤ → ℤ := fun m ↦ -(2 * m + 1)
  have hι_inj : Function.Injective ι := fun _ _ hab ↦ by dsimp only [ι] at hab; omega
  have h_vanish : ∀ n ∉ Set.range ι, ⟪Ψ, AddCircle.fourierCoeff G n • AddCircle.fourierLp 2 n⟫_ℂ =
      0 := by
    intro n hn; rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [inner_smul_right, show m + m = 2 * m by ring,
        riesz_circle_inner hσ hΨ₀_mem.coeFn_toLp (2 * m)]
      have hzero : ∀ u : ℝ, Real.sin (((2 * m : ℤ) : ℝ) * Real.pi / (2 * σ) * u) +
          Real.sin (((2 * m : ℤ) : ℝ) * Real.pi - ((2 * m : ℤ) : ℝ) * Real.pi / (2 * σ) * u) =
            0 := fun u ↦ by
        set θ : ℝ := ((2 * m : ℤ) : ℝ) * Real.pi / (2 * σ) * u
        have hper : Real.sin (((2 * m : ℤ) : ℝ) * Real.pi - θ) = -Real.sin θ := by
          rw [sub_eq_neg_add,
            show ((2 * m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_two_pi (-θ) m, Real.sin_neg]
        linarith
      simp_rw [hzero, mul_zero, intervalIntegral.integral_zero]; simp
    · exact False.elim (hn ⟨-m - 1, by dsimp only [ι]; omega⟩)
  have h_odd_sum : HasSum (fun m : ℤ ↦ ⟪Ψ, AddCircle.fourierCoeff G (ι m) • AddCircle.fourierLp 2
      (ι m)⟫_ℂ)
      (((T : ℂ)⁻¹) * deriv f 0) := h_LHS ▸ (hι_inj.hasSum_iff h_vanish).mpr h_sum_inner
  rw [show (fun m : ℤ ↦ ⟪Ψ, AddCircle.fourierCoeff G (ι m) • AddCircle.fourierLp 2 (ι m)⟫_ℂ) =
      fun m : ℤ ↦ ((T : ℂ)⁻¹) *
        (((4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
          f ((2 * (m : ℝ) + 1) * Real.pi / (2 * σ))) from funext fun m ↦ by
      dsimp only [ι]; rw [inner_smul_right, h_coeff m, riesz_circle_inner_odd hσ hΨ₀_mem.coeFn_toLp]
      ring] at h_odd_sum
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
  simpa [← mul_assoc, mul_inv_cancel₀ hT_ne] using h_odd_sum.mul_left (T : ℂ)

/-- **Riesz's discrete derivative interpolation identity**: for `0 < σ`, every continuous
`σ`-band-limited function `f : ℝ → ℂ` satisfies
`f'(x) = ∑_{m ∈ ℤ} (4 σ / π²) ((-1)^m / (2m + 1)²) f(x + (2m + 1)π / (2σ))` unconditionally. -/
theorem IsBandLimited.hasSum_riesz_deriv {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (x : ℝ) :
    HasSum (fun m : ℤ ↦
      ((4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
        f (x + (2 * (m : ℝ) + 1) * Real.pi / (2 * σ))) (deriv f x) := by
  let g : ℝ → ℂ := fun t ↦ f (x + t)
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by simpa using (hasDerivAt_id' 0).const_add x
  have h2 := (differentiable_of_isBandLimited hf_cont hf (x + 0)).hasDerivAt
  have hg_deriv : deriv g 0 = deriv f x := by
    simpa [g, Function.comp_def] using (h2.scomp 0 h1).deriv
  rw [← hg_deriv]
  exact hasSum_riesz_deriv_zero hσ (hf_cont.comp (continuous_const.add continuous_id))
    (hf.comp_add_left x)

/-- `tsum` form of Riesz's discrete derivative interpolation identity (`IsBandLimited`). -/
theorem IsBandLimited.deriv_eq_tsum_riesz {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (x : ℝ) :
    deriv f x = ∑' m : ℤ,
      ((4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
        f (x + (2 * (m : ℝ) + 1) * Real.pi / (2 * σ)) :=
  (hf.hasSum_riesz_deriv hσ hf_cont x).tsum_eq.symm

/-- Real-valued **Riesz discrete derivative interpolation identity** for continuous
`IsRealBandLimited σ` functions (`0 < σ`). -/
theorem IsRealBandLimited.hasSum_riesz_deriv {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (x : ℝ) :
    HasSum (fun m : ℤ ↦
      (4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2) *
        f (x + (2 * (m : ℝ) + 1) * Real.pi / (2 * σ))) (deriv f x) := by
  have hc := hf.toIsBandLimited.hasSum_riesz_deriv hσ (Complex.continuous_ofReal.comp hf_cont) x
  rw [deriv_ofReal_comp_of_isRealBandLimited hf_cont hf] at hc
  simpa only [Function.comp_apply, ← Complex.ofReal_mul, Complex.hasSum_ofReal] using hc

/-- Real-valued `tsum` form of Riesz's discrete derivative interpolation identity. -/
theorem IsRealBandLimited.deriv_eq_tsum_riesz {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (x : ℝ) :
    deriv f x = ∑' m : ℤ,
      (4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2) *
        f (x + (2 * (m : ℝ) + 1) * Real.pi / (2 * σ)) :=
  (hf.hasSum_riesz_deriv hσ hf_cont x).tsum_eq.symm

end RieszInterpolation

/-! ### 4. Sharp Bernstein Inequalities for Derivatives and Forward Differences -/

section BernsteinInequality

private lemma hasSum_inv_two_mul_add_one_sq_int :
    HasSum (fun m : ℤ ↦ 1 / (2 * (m : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 4) := by
  let g : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2
  have hg : HasSum g (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun k : ℕ ↦ g (2 * k)) ((1 / 4) * (Real.pi ^ 2 / 6)) :=
    (hg.mul_left (1 / 4)).congr_fun fun k ↦ by dsimp only [g]; push_cast; ring
  have ho_sum : Summable (fun k : ℕ ↦ g (2 * k + 1)) :=
    hg.summable.comp_injective fun _ _ hab ↦ by omega
  have hval : ∑' k : ℕ, g (2 * k + 1) = Real.pi ^ 2 / 8 := by
    linarith [hg.unique (he.even_add_odd ho_sum.hasSum)]
  have ho : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) :=
    (hval ▸ ho_sum.hasSum).congr_fun fun k ↦ by dsimp only [g]; push_cast; rfl
  have hint := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ ↦ 1 / (2 * (m : ℝ) + 1) ^ 2)
    (by simpa only [Int.cast_natCast] using ho)
    (ho.congr_fun fun k ↦ by congr 1; push_cast; ring)
  simpa only [show Real.pi ^ 2 / 8 + Real.pi ^ 2 / 8 = Real.pi ^ 2 / 4 by ring] using hint

/-- **Bernstein's inequality** via Riesz interpolation for continuous `σ`-band-limited functions
(`0 ≤ σ`): if `‖f x‖ ≤ M` for all `x : ℝ`, then `‖deriv f x‖ ≤ σ * M` for all `x : ℝ`. -/
theorem IsBandLimited.norm_deriv_le_of_riesz {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (hbd : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖deriv f x‖ ≤ σ * M := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hf0 : f = 0 := funext fun t ↦ by
      simpa only [zero_div, Real.sqrt_zero, zero_mul, norm_le_zero_iff, Pi.zero_apply] using
        hf.norm_le_sqrt_mul_lpNorm le_rfl hf_cont t
    rw [hf0, deriv_zero, Pi.zero_apply, norm_zero]; exact mul_nonneg le_rfl hM
  · rw [hf.deriv_eq_tsum_riesz hσ_pos hf_cont x]
    set C : ℝ := 4 * σ / Real.pi ^ 2 * M
    have hmaj : HasSum (fun m : ℤ ↦ C * (1 / (2 * (m : ℝ) + 1) ^ 2)) (σ * M) := by
      have hm := hasSum_inv_two_mul_add_one_sq_int.mul_left C
      rwa [show C * (Real.pi ^ 2 / 4) = σ * M by dsimp only [C]; field_simp [Real.pi_ne_zero]]
        at hm
    have hterm_le : ∀ m : ℤ,
        ‖((4 * σ / Real.pi ^ 2 * (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
            f (x + (2 * (m : ℝ) + 1) * Real.pi / (2 * σ))‖ ≤
          C * (1 / (2 * (m : ℝ) + 1) ^ 2) := fun m ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 4 * σ / Real.pi ^ 2), abs_zpow, abs_neg, abs_one, one_zpow,
        mul_one, abs_sq]
      calc 4 * σ / Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 *
            ‖f (x + (2 * (m : ℝ) + 1) * Real.pi / (2 * σ))‖
          ≤ 4 * σ / Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 * M := by gcongr; exact hbd _
        _ = C * (1 / (2 * (m : ℝ) + 1) ^ 2) := by dsimp only [C]; ring
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj.summable
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hterm_le hmaj.summable).trans hmaj.tsum_eq.le)

/-- **Iterated Bernstein's inequality** via Riesz interpolation for continuous `σ`-band-limited
functions (`0 ≤ σ`): `‖iteratedDeriv n f x‖ ≤ σ ^ n * M` for all `n : ℕ` and `x : ℝ`. -/
theorem IsBandLimited.norm_iteratedDeriv_le_of_riesz {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandLimited σ f) (hbd : ∀ x : ℝ, ‖f x‖ ≤ M)
    (n : ℕ) (x : ℝ) : ‖iteratedDeriv n f x‖ ≤ σ ^ n * M := by
  induction n generalizing f M with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, one_mul] using hbd x
  | succ n ih =>
    rw [iteratedDeriv_succ']
    obtain ⟨hbl, hcont⟩ := deriv_isBandLimited_and_continuous hσ hf_cont hf
    calc ‖iteratedDeriv n (deriv f) x‖
        ≤ σ ^ n * (σ * M) :=
          ih (mul_nonneg hσ hM) hcont hbl (hf.norm_deriv_le_of_riesz hσ hM hf_cont hbd)
      _ = σ ^ (n + 1) * M := by rw [pow_succ']; ring

/-- **Bernstein forward-difference inequality** for continuous `σ`-band-limited functions (`0 ≤ σ`):
`‖((fwdDiff T)^[n] f) x‖ ≤ (|T| * σ) ^ n * M` for every step `T : ℝ`, order `n : ℕ`, and `x : ℝ`. -/
theorem IsBandLimited.norm_fwdDiff_iter_le {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (hbd : ∀ x : ℝ, ‖f x‖ ≤ M)
    (T : ℝ) (n : ℕ) (x : ℝ) : ‖((fwdDiff T)^[n] f) x‖ ≤ (|T| * σ) ^ n * M := by
  induction n generalizing f M with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hbd x
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    let g : ℝ → ℂ := fwdDiff T f
    have hg_bd : ∀ y : ℝ, ‖g y‖ ≤ (|T| * σ) * M := fun y ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
        (fun z _ ↦ differentiable_of_isBandLimited hf_cont hf z)
        (fun z _ ↦ hf.norm_deriv_le_of_riesz hσ hM hf_cont hbd z) convex_univ (mem_univ y)
        (mem_univ (y + T))
      rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt; dsimp only [g, fwdDiff]; linarith
    calc ‖((fwdDiff T)^[n] g) x‖
        ≤ (|T| * σ) ^ n * ((|T| * σ) * M) := ih (mul_nonneg (mul_nonneg (abs_nonneg T) hσ) hM)
            ((hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont)
            ((hf.comp_add_right T).sub hf) hg_bd
      _ = (|T| * σ) ^ (n + 1) * M := by rw [pow_succ']; ring

/-- **Real Bernstein's inequality** for continuous `IsRealBandLimited σ` functions (`0 ≤ σ`). -/
theorem IsRealBandLimited.abs_deriv_le {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (hbd : ∀ x : ℝ, |f x| ≤ M) (x : ℝ) :
    |deriv f x| ≤ σ * M := by
  have hc := hf.toIsBandLimited.norm_deriv_le_of_riesz hσ hM
    (Complex.continuous_ofReal.comp hf_cont) (fun y ↦ by simpa [Complex.norm_real] using hbd y) x
  rwa [deriv_ofReal_comp_of_isRealBandLimited hf_cont hf, Complex.norm_real, Real.norm_eq_abs] at hc

/-- **Real iterated Bernstein's inequality** for continuous `IsRealBandLimited σ` functions
(`0 ≤ σ`): `|iteratedDeriv n f x| ≤ σ ^ n * M`. -/
theorem IsRealBandLimited.abs_iteratedDeriv_le {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (hbd : ∀ x : ℝ, |f x| ≤ M)
    (n : ℕ) (x : ℝ) : |iteratedDeriv n f x| ≤ σ ^ n * M := by
  induction n generalizing f M with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, one_mul] using hbd x
  | succ n ih =>
    rw [iteratedDeriv_succ']
    calc |iteratedDeriv n (deriv f) x|
        ≤ σ ^ n * (σ * M) := ih (mul_nonneg hσ hM)
            ((hf.contDiff_of_continuous hf_cont 1).continuous_deriv le_rfl)
            (hf.isRealBandLimited_deriv hσ hf_cont) (hf.abs_deriv_le hσ hM hf_cont hbd)
      _ = σ ^ (n + 1) * M := by rw [pow_succ']; ring

private lemma ofReal_fwdDiff_iter (T : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ((fwdDiff T)^[n] (Complex.ofReal ∘ f)) = fun x : ℝ ↦ (((fwdDiff T)^[n] f) x : ℂ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih (fwdDiff T f)]
    congr 1; ext t; simp [fwdDiff]

/-- **Real Bernstein forward-difference inequality** for continuous `IsRealBandLimited σ`
functions (`0 ≤ σ`): `|((fwdDiff T)^[n] f) x| ≤ (|T| * σ) ^ n * M`. -/
theorem IsRealBandLimited.abs_fwdDiff_iter_le {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (hbd : ∀ x : ℝ, |f x| ≤ M)
    (T : ℝ) (n : ℕ) (x : ℝ) : |((fwdDiff T)^[n] f) x| ≤ (|T| * σ) ^ n * M := by
  have hc := hf.toIsBandLimited.norm_fwdDiff_iter_le hσ hM (Complex.continuous_ofReal.comp hf_cont)
    (fun y ↦ by simpa [Complex.norm_real] using hbd y) T n x
  rwa [ofReal_fwdDiff_iter T n f, Complex.norm_real, Real.norm_eq_abs] at hc

/-- Differentiation preserves ordinary-frequency `IsPaleyWiener B` (`0 ≤ B`) for continuous
functions. -/
theorem IsPaleyWiener.isPaleyWiener_deriv {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsPaleyWiener B f) : IsPaleyWiener B (deriv f) :=
  isPaleyWiener_iff_isBandLimited.mpr ((isPaleyWiener_iff_isBandLimited.mp hf).isBandLimited_deriv
    (mul_nonneg Real.two_pi_pos.le hB) hf_cont)

/-- **Ordinary-frequency Bernstein's inequality** for continuous `IsPaleyWiener B` functions
(`0 ≤ B`): `‖deriv f x‖ ≤ (2 * Real.pi * B) * M`. -/
theorem IsPaleyWiener.norm_deriv_le {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsPaleyWiener B f) (hbd : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖deriv f x‖ ≤ (2 * Real.pi * B) * M :=
  (isPaleyWiener_iff_isBandLimited.mp hf).norm_deriv_le_of_riesz (mul_nonneg Real.two_pi_pos.le hB)
    hM hf_cont hbd x

/-- **Ordinary-frequency iterated Bernstein's inequality** for continuous `IsPaleyWiener B`
functions (`0 ≤ B`): `‖iteratedDeriv n f x‖ ≤ (2 * Real.pi * B) ^ n * M`. -/
theorem IsPaleyWiener.norm_iteratedDeriv_le {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsPaleyWiener B f) (hbd : ∀ x : ℝ, ‖f x‖ ≤ M)
    (n : ℕ) (x : ℝ) : ‖iteratedDeriv n f x‖ ≤ (2 * Real.pi * B) ^ n * M :=
  (isPaleyWiener_iff_isBandLimited.mp hf).norm_iteratedDeriv_le_of_riesz
    (mul_nonneg Real.two_pi_pos.le hB) hM hf_cont hbd n x

/-- **Ordinary-frequency Bernstein forward-difference inequality** for continuous `IsPaleyWiener B`
functions (`0 ≤ B`): `‖((fwdDiff T)^[n] f) x‖ ≤ (|T| * (2 * Real.pi * B)) ^ n * M`. -/
theorem IsPaleyWiener.norm_fwdDiff_iter_le {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsPaleyWiener B f) (hbd : ∀ x : ℝ, ‖f x‖ ≤ M)
    (T : ℝ) (n : ℕ) (x : ℝ) : ‖((fwdDiff T)^[n] f) x‖ ≤ (|T| * (2 * Real.pi * B)) ^ n * M :=
  (isPaleyWiener_iff_isBandLimited.mp hf).norm_fwdDiff_iter_le (mul_nonneg Real.two_pi_pos.le hB)
    hM hf_cont hbd T n x

end BernsteinInequality

/-! ### 5. Concrete `sinc` Witnesses and Asymptotic Sharpness -/

section SharpnessWitnesses

/-- **Exact sharpness of the $L^\infty$–$L^2$ Paley–Wiener bound on `Real.sinc`**:
at `x = 0` with bandwidth `σ = 1`, `|Real.sinc 0| = 1 = √(1 / π) * ‖Real.sinc‖_{L²}`. -/
theorem abs_sinc_zero_eq_sqrt_inv_pi_mul_lpNorm :
    |Real.sinc 0| =
      Real.sqrt (1 / Real.pi) * ‖isRealBandLimited_sinc.memLp_two.toLp Real.sinc‖ := by
  have hnorm : ‖isRealBandLimited_sinc.memLp_two.toLp Real.sinc‖ = Real.sqrt Real.pi := by
    rw [Lp.norm_toLp, isRealBandLimited_sinc.memLp_two.eLpNorm_eq_integral_rpow_norm
      two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, integral_sinc_sq]
    rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  rw [Real.sinc_zero, abs_one, hnorm, ← Real.sqrt_mul (by positivity),
    one_div_mul_cancel Real.pi_ne_zero, Real.sqrt_one]

/-- Concrete Bernstein bound on `Real.sinc`: `|deriv Real.sinc x| ≤ 1` for every `x : ℝ`. -/
theorem abs_deriv_sinc_le_one (x : ℝ) : |deriv Real.sinc x| ≤ 1 := by
  simpa only [one_mul] using isRealBandLimited_sinc.abs_deriv_le zero_le_one zero_le_one
    Real.continuous_sinc Real.abs_sinc_le_one x

/-- Concrete iterated Bernstein bound on `Real.sinc`:
`|iteratedDeriv n Real.sinc x| ≤ 1` for every `n : ℕ` and `x : ℝ`. -/
theorem abs_iteratedDeriv_sinc_le_one (n : ℕ) (x : ℝ) : |iteratedDeriv n Real.sinc x| ≤ 1 := by
  simpa only [one_pow, one_mul] using isRealBandLimited_sinc.abs_iteratedDeriv_le zero_le_one
    zero_le_one Real.continuous_sinc Real.abs_sinc_le_one n x

private lemma isBandLimited_exp_mul_sinc {σ b ε : ℝ} (hε : 0 < ε) (hb : |b| + ε ≤ σ) :
    IsBandLimited σ
      (fun t : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) * (Real.sinc (ε * t) : ℂ)) := by
  let s : Set ℝ := Set.Icc (b - ε) (b + ε)
  let F : ℝ → ℂ := s.indicator (fun _ ↦ ((2 * ε : ℝ)⁻¹ : ℂ))
  have hs_lt : volume s < ⊤ := (isCompact_Icc (a := b - ε) (b := b + ε)).measure_lt_top
  have hF_int : Integrable F volume :=
    (integrableOn_const (s := s) (hs := hs_lt.ne)).integrable_indicator measurableSet_Icc
  have hF_sq : Integrable (fun k : ℝ ↦ ‖F k‖ ^ 2) volume :=
    ((integrableOn_const (s := s) (hs := hs_lt.ne)
      (C := ((2 * ε)⁻¹) ^ 2)).integrable_indicator measurableSet_Icc).congr
      (.of_forall fun k ↦ by by_cases hk : k ∈ s <;> simp [F, hk, abs_of_pos hε])
  have hF_mem : MemLp F 2 volume :=
    (memLp_two_iff_integrable_sq_norm hF_int.aestronglyMeasurable).mpr hF_sq
  have hF_supp : ∀ᵐ k ∂volume, σ < |k| → F k = 0 :=
    .of_forall fun k hlt ↦ Set.indicator_of_notMem (fun hk ↦ by
      have habs : |k| ≤ |b| + ε :=
        abs_le.mpr ⟨by linarith [neg_abs_le b, hk.1], by linarith [le_abs_self b, hk.2]⟩
      linarith) _
  have hinv_eq : (fun t : ℝ ↦ angularInvFourier F (t : ℂ)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) * (Real.sinc (ε * t) : ℂ) := by
    ext t
    rw [angularInvFourier_apply, show (fun k : ℝ ↦ F k * Complex.exp (Complex.I * (k : ℂ) * t)) =
        s.indicator (fun k : ℝ ↦ ((2 * ε : ℝ)⁻¹ : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) from
        funext fun k ↦ by by_cases hk : k ∈ s <;> simp [F, hk],
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) b (a := -ε) (b := ε)
    simp only [neg_add_eq_sub, show ε + b = b + ε by ring] at hshift
    rw [← hshift, show (fun u : ℝ ↦ Complex.exp (Complex.I * ((u + b : ℝ) : ℂ) * (t : ℂ))) =
        fun u : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) from
        funext fun u ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring,
      intervalIntegral.integral_const_mul]
    have hscale := intervalIntegral.smul_integral_comp_mul_left ε
      (f := fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (a := -1) (b := 1)
    simp only [mul_neg, mul_one, Complex.real_smul] at hscale
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * ((ε * x : ℝ) : ℂ) * (t : ℂ))) =
        fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * ((ε * t : ℝ) : ℂ)) from
        funext fun x ↦ by congr 1; push_cast; ring] at hscale
    have hsinc := Complex.sinc_eq_half_integral_exp ((ε * t : ℝ) : ℂ)
    rw [PaperLib.Complex.sinc_ofReal] at hsinc
    rw [show (∫ u in (-ε)..ε, Complex.exp (Complex.I * (u : ℂ) * (t : ℂ))) =
        (2 * ε : ℂ) * (Real.sinc (ε * t) : ℂ) by
      rw [← hscale]; linear_combination -((2 * (ε : ℂ)) * hsinc)]
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast; field_simp [hεc]
  rw [← hinv_eq]; exact isBandLimited_angularInvFourier_of_support hF_mem hF_supp

/-- **Asymptotic sharpness of Bernstein's constant `σ`**: for every `0 < σ` and `c < σ`, there
exists a continuous real `σ`-band-limited function `f : ℝ → ℝ` bounded globally by `1`
(`∀ x : ℝ, |f x| ≤ 1`) whose derivative at the origin satisfies `c < |deriv f 0|`. Thus the factor
`σ` in Bernstein's inequality cannot be replaced by any strictly smaller constant `c < σ`. -/
theorem exists_isRealBandLimited_gt_mul_bound {σ c : ℝ} (hσ : 0 < σ) (hc : c < σ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ IsRealBandLimited σ f ∧
      (∀ x : ℝ, |f x| ≤ 1) ∧ c < |deriv f 0| := by
  let ε : ℝ := min (σ / 2) ((σ - c) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  let a : ℝ := σ - ε
  have ha_pos : 0 < a := by dsimp only [a]; linarith [min_le_left (σ / 2) ((σ - c) / 2)]
  have ha_gt_c : c < a := by dsimp only [a]; linarith [min_le_right (σ / 2) ((σ - c) / 2)]
  let f : ℝ → ℝ := fun t ↦ Real.sin (a * t) * Real.sinc (ε * t)
  have hf_bl : IsRealBandLimited σ f := by
    rw [isRealBandLimited_iff]
    have hab : |a| + ε ≤ σ := by rw [abs_of_pos ha_pos]; dsimp only [a]; linarith
    have hnab : |-a| + ε ≤ σ := by rw [abs_neg]; exact hab
    refine (((isBandLimited_exp_mul_sinc hε_pos hab).sub
      (isBandLimited_exp_mul_sinc hε_pos hnab)).smul ((2 * Complex.I)⁻¹)).of_ae_eq
      (.of_forall fun t ↦ ?_)
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, f, Complex.ofReal_mul]
    rw [show Complex.I * (a : ℂ) * (t : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * ((-a : ℝ) : ℂ) * (t : ℂ) = ((-(a * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; field_simp [Complex.I_ne_zero]; ring
  have hf_bd : ∀ x : ℝ, |f x| ≤ 1 := fun x ↦ by
    dsimp only [f]; rw [abs_mul]; simpa only [mul_one] using
      mul_le_mul (Real.abs_sin_le_one (a * x)) (Real.abs_sinc_le_one (ε * x))
        (abs_nonneg _) zero_le_one
  have hf_deriv : deriv f 0 = a := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * 0) * (a * 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul a).sin
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sinc (ε * t))
        (deriv Real.sinc (ε * 0) * (ε * 1)) 0 := by
      simpa only [Function.comp_def] using HasDerivAt.comp (0 : ℝ)
        (PaperLib.Real.contDiff_sinc.differentiable
          (by simp : (⊤ : WithTop ℕ∞) ≠ 0) (ε * 0)).hasDerivAt
        ((hasDerivAt_id' (0 : ℝ)).const_mul ε)
    have hd := (hd1.mul hd2).deriv
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.sinc_zero,
      PaperLib.Real.deriv_sinc_zero, mul_one, one_mul, zero_mul, add_zero] at hd
    exact hd
  exact ⟨f, (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)),
    hf_bl, hf_bd, by rw [hf_deriv, abs_of_pos ha_pos]; exact ha_gt_c⟩

end SharpnessWitnesses

end MeasureTheory
