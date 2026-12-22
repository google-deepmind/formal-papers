module

public import PaperLib.Analysis.Fourier.BandLimited

import PaperLib.Analysis.Fourier.PaleyWienerEntire
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spectral Differentiation and the $L^2$ Plancherel–Bernstein Inequality

This module establishes derivative closure, $C^n$ smoothness, and the $L^2$ Plancherel–Bernstein
derivative inequalities for continuous $\sigma$-band-limited functions on $\mathbb{R}$
(`MeasureTheory.IsBandLimited` and `MeasureTheory.IsRealBandLimited`):

1. **Smoothness and derivative closure**:
   Every continuous $\sigma$-band-limited function ($\sigma \ge 0$) has continuous derivative
   given by the spectral integral $\int_{-\sigma}^{\sigma} ik\,\widehat{f}_{\mathrm{ang}}(k)
   e^{ikx}\,dk$, so differentiation preserves `IsBandLimited σ` and `IsRealBandLimited σ` to all
   orders (`IsBandLimited.deriv`, `IsBandLimited.iteratedDeriv`, `IsBandLimited.contDiff`,
   `IsRealBandLimited.deriv`, `IsRealBandLimited.iteratedDeriv`).
2. **$L^2$ Bernstein inequality**:
   Multiplication by $ik$ on $[-\sigma, \sigma]$ together with `angularFourierL2` Plancherel
   scaling yields $\|f'\|_{L^2} \le \sigma \|f\|_{L^2}$ and
   $\|f^{(n)}\|_{L^2} \le \sigma^n \|f\|_{L^2}$ (`IsBandLimited.norm_deriv_lp_le`,
   `IsBandLimited.norm_iteratedDeriv_lp_le`, `IsRealBandLimited.norm_deriv_lp_le`,
   `IsRealBandLimited.norm_iteratedDeriv_lp_le`).

## Main declarations

* `MeasureTheory.IsBandLimited.deriv`, `MeasureTheory.IsBandLimited.contDiff`,
  `MeasureTheory.IsBandLimited.iteratedDeriv`
* `MeasureTheory.IsRealBandLimited.deriv`, `MeasureTheory.IsRealBandLimited.iteratedDeriv`
* `MeasureTheory.IsBandLimited.norm_deriv_lp_le`,
  `MeasureTheory.IsBandLimited.norm_iteratedDeriv_lp_le`,
  `MeasureTheory.IsRealBandLimited.norm_deriv_lp_le`,
  `MeasureTheory.IsRealBandLimited.norm_iteratedDeriv_lp_le`

## References

* Dorian Florescu, Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and
  Hardware Validation*, arXiv:2208.10234 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### 1. Spectral Differentiation and Derivative Closure -/

section SpectralDerivative

private theorem isBandLimited_lp_iff_angularFourierL2' {σ : ℝ}
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.IsBandLimited σ f ↔ ∀ᵐ k ∂volume, σ < |k| → (angularFourierL2 f) k = 0 := by
  rw [Lp.isBandLimited_iff]
  have hne : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  have hcoe := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
    (Lp.bochnerPlancherelEquiv ℝ ℂ f)
  constructor
  · intro hf
    filter_upwards [hf, hcoe] with k hk1 hk2 hlt
    rw [angularFourierL2_apply, hk2, Pi.smul_apply, smul_eq_mul, hk1 (by simpa using hlt),
      mul_zero]
  · intro hf
    filter_upwards [hf, hcoe] with k hk1 hk2 hlt
    have hmul :
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) k = 0 := by
      have h0 := hk1 (by simpa using hlt)
      rwa [angularFourierL2_apply, hk2, Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp hmul).resolve_left hne

private def derivSpectrum (σ : ℝ) (F : ℝ → ℂ) : ℝ → ℂ :=
  Set.indicator (Set.Icc (-σ) σ) (fun k ↦ Complex.I * (k : ℂ) * F k)

private lemma norm_derivSpectrum_le {σ : ℝ} (hσ : 0 ≤ σ) (F : ℝ → ℂ) (k : ℝ) :
    ‖derivSpectrum σ F k‖ ≤ σ * ‖F k‖ := by
  dsimp only [derivSpectrum]
  by_cases hk : k ∈ Set.Icc (-σ) σ
  · rw [Set.indicator_of_mem hk, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hk) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hk, norm_zero]
    exact mul_nonneg hσ (norm_nonneg _)

private lemma derivSpectrum_supp {σ : ℝ} (F : ℝ → ℂ) :
    ∀ᵐ k ∂(volume : Measure ℝ), σ < |k| → derivSpectrum σ F k = 0 :=
  .of_forall fun _ hk ↦ Set.indicator_of_notMem
    (fun hmem ↦ hk.not_ge (abs_le.mpr hmem)) _

private lemma aestronglyMeasurable_derivSpectrum (σ : ℝ) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (derivSpectrum σ F) volume :=
  (((by fun_prop : Continuous fun k : ℝ ↦ Complex.I * (k : ℂ)).aestronglyMeasurable).mul
    hF).indicator measurableSet_Icc

private lemma integrable_and_memLp_derivSpectrum {σ : ℝ} (hσ : 0 ≤ σ) {F : ℝ → ℂ}
    (hF_int : Integrable F volume) (hF_mem : MemLp F 2 volume) :
    Integrable (derivSpectrum σ F) volume ∧ MemLp (derivSpectrum σ F) 2 volume := by
  have hmeas := aestronglyMeasurable_derivSpectrum σ hF_mem.aestronglyMeasurable
  have hint : Integrable (derivSpectrum σ F) volume :=
    (hF_int.norm.const_mul σ).mono' hmeas (.of_forall (norm_derivSpectrum_le hσ F))
  have hmem : MemLp (derivSpectrum σ F) 2 volume :=
    MemLp.mono (hF_mem.const_smul (σ : ℂ)) hmeas (.of_forall fun k ↦ by
      rw [Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hσ]
      exact norm_derivSpectrum_le hσ F k)
  exact ⟨hint, hmem⟩

private lemma eq_angularInvFourier_of_isBandLimited {σ : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) :
    let F := angularFourierL2 (hf.memLp_two.toLp f)
    (∀ᵐ k ∂volume, σ < |k| → (F : ℝ → ℂ) k = 0) ∧
      Integrable (F : ℝ → ℂ) volume ∧
      ∀ t : ℝ, f t = angularInvFourier (F : ℝ → ℂ) (t : ℂ) := by
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 fLp
  have hsupp : ∀ᵐ k ∂volume, σ < |k| → (F : ℝ → ℂ) k = 0 :=
    (isBandLimited_lp_iff_angularFourierL2' fLp).mp hf.lp_isBandLimited
  have hsupp_norm : ∀ᵐ k ∂volume, σ < ‖k‖ → F k = 0 := by
    filter_upwards [hsupp] with k hk hlt
    exact hk (by simpa [Real.norm_eq_abs] using hlt)
  have hF_int : Integrable (F : ℝ → ℂ) volume :=
    Lp.integrable_of_ae_eq_zero_of_lt_norm F hsupp_norm
  have hF_mem : MemLp (F : ℝ → ℂ) 2 volume := Lp.memLp F
  refine ⟨hsupp, hF_int, fun t ↦ ?_⟩
  have hae : f =ᵐ[volume] fun u : ℝ ↦ angularInvFourier (F : ℝ → ℂ) (u : ℂ) := by
    have hsymm := coeFn_angularFourierL2_symm_toLp hF_int hF_mem
    rw [Lp.toLp_coeFn F hF_mem, angularFourierL2.symm_apply_apply] at hsymm
    exact hf.memLp_two.coeFn_toLp.symm.trans hsymm
  have hcont_inv : Continuous fun u : ℝ ↦ angularInvFourier (F : ℝ → ℂ) (u : ℂ) :=
    (differentiable_angularInvFourier_of_support hF_int hsupp).continuous.comp
      Complex.continuous_ofReal
  exact congrFun ((hf_cont.ae_eq_iff_eq volume hcont_inv).mp hae) t

private lemma hasDerivAt_angularInvFourier_derivSpectrum {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (x : ℝ) :
    HasDerivAt f
      (angularInvFourier (derivSpectrum σ (angularFourierL2 (hf.memLp_two.toLp f) : ℝ → ℂ))
        (x : ℂ)) x := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 (hf.memLp_two.toLp f)
  obtain ⟨hsupp, hF_int, hF_eq⟩ := eq_angularInvFourier_of_isBandLimited hf_cont hf
  obtain ⟨hF₁_int, -⟩ := integrable_and_memLp_derivSpectrum hσ hF_int (Lp.memLp F)
  let F₁ : ℝ → ℂ := derivSpectrum σ (F : ℝ → ℂ)
  let H : ℝ → ℝ → ℂ := fun t k ↦ (F : ℝ → ℂ) k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  let H' : ℝ → ℝ → ℂ := fun t k ↦ F₁ k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hH_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (H t) volume :=
    Eventually.of_forall fun t ↦
      hF_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable
  have hH_int : Integrable (H x) volume := by
    refine hF_int.norm.mono'
      (hF_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun k ↦ ?_)
    dsimp only [H]
    rw [norm_mul, show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hH'_meas : AEStronglyMeasurable (H' x) volume :=
    hF₁_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable
  have h_bound : ∀ᵐ k ∂volume, ∀ t ∈ Metric.ball x 1, ‖H' t k‖ ≤ ‖F₁ k‖ :=
    .of_forall fun k t _ ↦ by
      dsimp only [H']
      rw [norm_mul, show Complex.I * (k : ℂ) * (t : ℂ) = ((k * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h_diff : ∀ᵐ k ∂volume, ∀ t ∈ Metric.ball x 1, HasDerivAt (H · k) (H' t k) t := by
    filter_upwards [hsupp] with k hk t _
    by_cases hk_mem : k ∈ Set.Icc (-σ) σ
    · have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (k : ℂ) * (u : ℂ))
          (Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
      have hexp : HasDerivAt (H · k)
          ((F : ℝ → ℂ) k * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            (Complex.I * (k : ℂ)))) t :=
        hlin.cexp.const_mul ((F : ℝ → ℂ) k)
      have heq : (F : ℝ → ℂ) k * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            (Complex.I * (k : ℂ))) = H' t k := by
        dsimp only [H', F₁, derivSpectrum]
        rw [Set.indicator_of_mem hk_mem]
        ring
      rwa [heq] at hexp
    · have hlt : σ < |k| := by
        rw [mem_Icc, ← abs_le] at hk_mem
        exact lt_of_not_ge hk_mem
      have hFk : (F : ℝ → ℂ) k = 0 := hk hlt
      have hF₁k : F₁ k = 0 := Set.indicator_of_notMem hk_mem _
      have hH0 : (H · k) = fun _ ↦ 0 := by ext u; simp [H, hFk]
      rw [hH0]
      simpa [H', hF₁k] using hasDerivAt_const t (0 : ℂ)
  have h_int_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) hH_meas hH_int hH'_meas h_bound hF₁_int.norm h_diff).2
  exact h_int_deriv.congr_of_eventuallyEq (.of_forall hF_eq)

private lemma deriv_eq_angularInvFourier_derivSpectrum {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (x : ℝ) :
    deriv f x =
      angularInvFourier (derivSpectrum σ (angularFourierL2 (hf.memLp_two.toLp f) : ℝ → ℂ))
        (x : ℂ) :=
  (hasDerivAt_angularInvFourier_derivSpectrum hσ hf_cont hf x).deriv

private lemma continuous_deriv_of_isBandLimited {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) : Continuous (deriv f) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 (hf.memLp_two.toLp f)
  obtain ⟨-, hF_int, -⟩ := eq_angularInvFourier_of_isBandLimited hf_cont hf
  obtain ⟨hF₁_int, -⟩ := integrable_and_memLp_derivSpectrum hσ hF_int (Lp.memLp F)
  have hcont : Continuous fun x : ℝ ↦
      angularInvFourier (derivSpectrum σ (F : ℝ → ℂ)) (x : ℂ) :=
    (differentiable_angularInvFourier_of_support hF₁_int
      (derivSpectrum_supp (F : ℝ → ℂ))).continuous.comp Complex.continuous_ofReal
  rwa [← funext (deriv_eq_angularInvFourier_derivSpectrum hσ hf_cont hf)] at hcont

/-- **Derivative closure of `IsBandLimited`**: for `0 ≤ σ`, the derivative of any continuous
`σ`-band-limited function `f : ℝ → ℂ` is again `σ`-band-limited. -/
theorem IsBandLimited.deriv {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandLimited σ f) : IsBandLimited σ (_root_.deriv f) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 (hf.memLp_two.toLp f)
  obtain ⟨-, hF_int, -⟩ := eq_angularInvFourier_of_isBandLimited hf_cont hf
  obtain ⟨-, hF₁_mem⟩ := integrable_and_memLp_derivSpectrum hσ hF_int (Lp.memLp F)
  have hbl := isBandLimited_angularInvFourier_of_support hF₁_mem (derivSpectrum_supp (F : ℝ → ℂ))
  have heq : _root_.deriv f = fun x : ℝ ↦
      angularInvFourier (derivSpectrum σ (F : ℝ → ℂ)) (x : ℂ) :=
    funext (deriv_eq_angularInvFourier_derivSpectrum hσ hf_cont hf)
  rwa [← heq] at hbl

/-- Every continuous `σ`-band-limited function `f : ℝ → ℂ` (`0 ≤ σ`) is `C^n` on `ℝ` for every
`n : ℕ`. -/
theorem IsBandLimited.contDiff {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandLimited σ f) (n : ℕ) : ContDiff ℝ n f := by
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr hf_cont
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_angularInvFourier_derivSpectrum hσ hf_cont hf x).differentiableAt,
      by simp, ih (continuous_deriv_of_isBandLimited hσ hf_cont hf) (hf.deriv hσ hf_cont)⟩

/-- **Iterated derivative closure of `IsBandLimited`**: for `0 ≤ σ` and `n : ℕ`,
`iteratedDeriv n f` is `σ`-band-limited whenever `f : ℝ → ℂ` is continuous and
`σ`-band-limited. -/
theorem IsBandLimited.iteratedDeriv {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandLimited σ f) (n : ℕ) : IsBandLimited σ (_root_.iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcont_n : Continuous (_root_.iteratedDeriv n f) :=
      (hf.contDiff hσ hf_cont n).continuous_iteratedDeriv n le_rfl
    exact ih.deriv hσ hcont_n

private lemma deriv_ofReal_comp_eq {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f) :
    _root_.deriv (fun x : ℝ ↦ (f x : ℂ)) = fun x : ℝ ↦ ((_root_.deriv f x : ℝ) : ℂ) := by
  ext x
  exact ((hf_diff x).hasDerivAt.ofReal_comp).deriv

/-- **Derivative closure of `IsRealBandLimited`**: for `0 ≤ σ`, the derivative of any continuous
real `σ`-band-limited function `f : ℝ → ℝ` is again real `σ`-band-limited. -/
theorem IsRealBandLimited.deriv {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : IsRealBandLimited σ f) : IsRealBandLimited σ (_root_.deriv f) := by
  rw [isRealBandLimited_iff]
  have hf_diff : Differentiable ℝ f :=
    (hf.contDiff_of_continuous hf_cont 1).differentiable one_ne_zero
  rw [← deriv_ofReal_comp_eq hf_diff]
  exact hf.toIsBandLimited.deriv hσ (Complex.continuous_ofReal.comp hf_cont)

/-- **Iterated derivative closure of `IsRealBandLimited`**: for `0 ≤ σ` and `n : ℕ`,
`iteratedDeriv n f` is real `σ`-band-limited whenever `f : ℝ → ℝ` is continuous and real
`σ`-band-limited. -/
theorem IsRealBandLimited.iteratedDeriv {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : IsRealBandLimited σ f) (n : ℕ) : IsRealBandLimited σ (_root_.iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcont_n : Continuous (_root_.iteratedDeriv n f) :=
      (hf.contDiff_of_continuous hf_cont n).continuous_iteratedDeriv n le_rfl
    exact ih.deriv hσ hcont_n

end SpectralDerivative

/-! ### 2. $L^2$ Plancherel–Bernstein Inequality -/

section L2Bernstein

private lemma norm_lp_eq_sqrt_two_pi_mul_norm_angularFourierL2
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ = Real.sqrt (2 * Real.pi) * ‖angularFourierL2 g‖ := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  rw [angularFourierL2_def, norm_smul, norm_inv, Complex.norm_of_nonneg hpos.le,
    LinearIsometryEquiv.norm_map, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- **$L^2$ Bernstein inequality**: for `0 ≤ σ` and continuous `σ`-band-limited `f : ℝ → ℂ`,
`‖deriv f‖_{L²} ≤ σ * ‖f‖_{L²}`. -/
theorem IsBandLimited.norm_deriv_lp_le {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandLimited σ f) :
    ‖(hf.deriv hσ hf_cont).memLp_two.toLp (_root_.deriv f)‖ ≤ σ * ‖hf.memLp_two.toLp f‖ := by
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let F : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 fLp
  let dfLp : Lp ℂ 2 (volume : Measure ℝ) :=
    (hf.deriv hσ hf_cont).memLp_two.toLp (_root_.deriv f)
  obtain ⟨-, hF_int, -⟩ := eq_angularInvFourier_of_isBandLimited hf_cont hf
  obtain ⟨hF₁_int, hF₁_mem⟩ := integrable_and_memLp_derivSpectrum hσ hF_int (Lp.memLp F)
  let F₁ : ℝ → ℂ := derivSpectrum σ (F : ℝ → ℂ)
  have hdf_eq : dfLp = angularFourierL2.symm (hF₁_mem.toLp F₁) := by
    apply Lp.ext
    have hsymm := coeFn_angularFourierL2_symm_toLp hF₁_int hF₁_mem
    have hderiv := deriv_eq_angularInvFourier_derivSpectrum hσ hf_cont hf
    filter_upwards [(hf.deriv hσ hf_cont).memLp_two.coeFn_toLp, hsymm] with x hx1 hx2
    rw [hx1, hx2, hderiv x]
  have hdf_hat : angularFourierL2 dfLp = hF₁_mem.toLp F₁ := by
    rw [hdf_eq, angularFourierL2.apply_symm_apply]
  have hbd_ae : ∀ᵐ k ∂volume, ‖F₁ k‖ ≤ ‖(σ • (F : ℝ → ℂ)) k‖ :=
    .of_forall fun k ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hσ]
      exact norm_derivSpectrum_le hσ (F : ℝ → ℂ) k
  have hel_le : eLpNorm F₁ 2 volume ≤ ENNReal.ofReal σ * eLpNorm (F : ℝ → ℂ) 2 volume :=
    (eLpNorm_mono_ae hF₁_mem.aestronglyMeasurable hbd_ae).trans_eq (by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hσ])
  have hF₁_norm : ‖hF₁_mem.toLp F₁‖ ≤ σ * ‖F‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hF₁_mem.coeFn_toLp]
    conv_rhs => rw [← ENNReal.toReal_ofReal hσ, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top F)) hel_le
  rw [norm_lp_eq_sqrt_two_pi_mul_norm_angularFourierL2 dfLp,
    norm_lp_eq_sqrt_two_pi_mul_norm_angularFourierL2 fLp, hdf_hat]
  calc Real.sqrt (2 * Real.pi) * ‖hF₁_mem.toLp F₁‖
      ≤ Real.sqrt (2 * Real.pi) * (σ * ‖F‖) :=
        mul_le_mul_of_nonneg_left hF₁_norm (Real.sqrt_nonneg _)
    _ = σ * (Real.sqrt (2 * Real.pi) * ‖F‖) := by ring

/-- **Iterated $L^2$ Bernstein inequality**: for `0 ≤ σ`, `n : ℕ`, and continuous `σ`-band-limited
`f : ℝ → ℂ`, `‖iteratedDeriv n f‖_{L²} ≤ σ ^ n * ‖f‖_{L²}`. -/
theorem IsBandLimited.norm_iteratedDeriv_lp_le {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (n : ℕ) :
    ‖(hf.iteratedDeriv hσ hf_cont n).memLp_two.toLp (_root_.iteratedDeriv n f)‖ ≤
      σ ^ n * ‖hf.memLp_two.toLp f‖ := by
  induction n with
  | zero =>
    have heq : (hf.iteratedDeriv hσ hf_cont 0).memLp_two.toLp (_root_.iteratedDeriv 0 f) =
        hf.memLp_two.toLp f := by
      apply Lp.ext
      filter_upwards [(hf.iteratedDeriv hσ hf_cont 0).memLp_two.coeFn_toLp,
        hf.memLp_two.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, iteratedDeriv_zero]
    rw [heq, pow_zero, one_mul]
  | succ n ih =>
    have hcont_n : Continuous (_root_.iteratedDeriv n f) :=
      (hf.contDiff hσ hf_cont n).continuous_iteratedDeriv n le_rfl
    let hbl_n := hf.iteratedDeriv hσ hf_cont n
    have heq :
        (hf.iteratedDeriv hσ hf_cont (n + 1)).memLp_two.toLp (_root_.iteratedDeriv (n + 1) f) =
          (hbl_n.deriv hσ hcont_n).memLp_two.toLp (_root_.deriv (_root_.iteratedDeriv n f)) := by
      apply Lp.ext
      filter_upwards [(hf.iteratedDeriv hσ hf_cont (n + 1)).memLp_two.coeFn_toLp,
        (hbl_n.deriv hσ hcont_n).memLp_two.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, iteratedDeriv_succ]
    rw [heq, pow_succ', mul_assoc]
    exact (hbl_n.norm_deriv_lp_le hσ hcont_n).trans (mul_le_mul_of_nonneg_left ih hσ)

private lemma norm_toLp_ofReal_eq {g : ℝ → ℝ} (hgr : MemLp g 2 (volume : Measure ℝ))
    (hgc : MemLp (fun x : ℝ ↦ (g x : ℂ)) 2 (volume : Measure ℝ)) :
    ‖hgr.toLp g‖ = ‖hgc.toLp (fun x : ℝ ↦ (g x : ℂ))‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgr.coeFn_toLp,
    eLpNorm_congr_ae hgc.coeFn_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae hgr.aestronglyMeasurable hgc.aestronglyMeasurable
    (.of_forall fun x ↦ (Complex.norm_real (g x)).symm)

/-- **$L^2$ Bernstein inequality for real band-limited functions**: for `0 ≤ σ` and continuous
real `σ`-band-limited `f : ℝ → ℝ`, `‖deriv f‖_{L²} ≤ σ * ‖f‖_{L²}`. -/
theorem IsRealBandLimited.norm_deriv_lp_le {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) :
    ‖(hf.deriv hσ hf_cont).memLp_two.toLp (_root_.deriv f)‖ ≤ σ * ‖hf.memLp_two.toLp f‖ := by
  have hf_diff : Differentiable ℝ f :=
    (hf.contDiff_of_continuous hf_cont 1).differentiable one_ne_zero
  have hfc_cont : Continuous (fun x : ℝ ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf_cont
  have hbl_c := hf.toIsBandLimited.deriv hσ hfc_cont
  have hmem_dc : MemLp (fun x : ℝ ↦ ((_root_.deriv f x : ℝ) : ℂ)) 2 volume := by
    rw [← deriv_ofReal_comp_eq hf_diff]
    exact hbl_c.memLp_two
  have hto_eq : hmem_dc.toLp (fun x : ℝ ↦ ((_root_.deriv f x : ℝ) : ℂ)) =
      hbl_c.memLp_two.toLp (_root_.deriv (fun x : ℝ ↦ (f x : ℂ))) := by
    apply Lp.ext
    filter_upwards [hmem_dc.coeFn_toLp, hbl_c.memLp_two.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, deriv_ofReal_comp_eq hf_diff]
  rw [norm_toLp_ofReal_eq (hf.deriv hσ hf_cont).memLp_two hmem_dc, hto_eq,
    norm_toLp_ofReal_eq hf.memLp_two hf.toIsBandLimited.memLp_two]
  exact hf.toIsBandLimited.norm_deriv_lp_le hσ hfc_cont

/-- **Iterated $L^2$ Bernstein inequality for real band-limited functions**: for `0 ≤ σ`,
`n : ℕ`, and continuous real `σ`-band-limited `f : ℝ → ℝ`,
`‖iteratedDeriv n f‖_{L²} ≤ σ ^ n * ‖f‖_{L²}`. -/
theorem IsRealBandLimited.norm_iteratedDeriv_lp_le {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (n : ℕ) :
    ‖(hf.iteratedDeriv hσ hf_cont n).memLp_two.toLp (_root_.iteratedDeriv n f)‖ ≤
      σ ^ n * ‖hf.memLp_two.toLp f‖ := by
  induction n with
  | zero =>
    have heq : (hf.iteratedDeriv hσ hf_cont 0).memLp_two.toLp (_root_.iteratedDeriv 0 f) =
        hf.memLp_two.toLp f := by
      apply Lp.ext
      filter_upwards [(hf.iteratedDeriv hσ hf_cont 0).memLp_two.coeFn_toLp,
        hf.memLp_two.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, iteratedDeriv_zero]
    rw [heq, pow_zero, one_mul]
  | succ n ih =>
    have hcont_n : Continuous (_root_.iteratedDeriv n f) :=
      (hf.contDiff_of_continuous hf_cont n).continuous_iteratedDeriv n le_rfl
    let hbl_n := hf.iteratedDeriv hσ hf_cont n
    have heq :
        (hf.iteratedDeriv hσ hf_cont (n + 1)).memLp_two.toLp (_root_.iteratedDeriv (n + 1) f) =
          (hbl_n.deriv hσ hcont_n).memLp_two.toLp (_root_.deriv (_root_.iteratedDeriv n f)) := by
      apply Lp.ext
      filter_upwards [(hf.iteratedDeriv hσ hf_cont (n + 1)).memLp_two.coeFn_toLp,
        (hbl_n.deriv hσ hcont_n).memLp_two.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, iteratedDeriv_succ]
    rw [heq, pow_succ', mul_assoc]
    exact (hbl_n.norm_deriv_lp_le hσ hcont_n).trans (mul_le_mul_of_nonneg_left ih hσ)

end L2Bernstein

end MeasureTheory
