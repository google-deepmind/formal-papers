module

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import PaperLib.Analysis.Fourier.PaleyWienerSampling

/-!
# Interval Paley–Wiener Spaces, Imaginary Shifts, and Orthogonal Sinc Bases

On $\mathbb{R}$ equipped with Lebesgue measure, the Paley–Wiener subspace
$\mathrm{PW}([a, b]) \subseteq L^2(\mathbb{R}, \mathbb{C})$ (`MeasureTheory.Lp.IsPaleyWienerOn`
and `MeasureTheory.Lp.paleyWienerSubmodule` from `PaperLib.Analysis.Fourier.PaleyWienerConvex`)
consists of square-integrable functions whose unitary $L^2$ Fourier transform vanishes almost
everywhere outside the compact frequency interval $[a, b]$.

This module develops:
1. **Interval Paley–Wiener entire extension (`MeasureTheory.Lp.intervalPaleyWienerExt`)**:
   analytic continuation $z \mapsto \int_a^b (\mathcal{F}f)(\xi)\,e^{2\pi i z \xi}\,\mathrm{d}\xi$,
   the centering bridge relating $[a, b]$ to $[-B, B]$ via frequency modulation
   (`Gabor.modulateLp`), holomorphy, spectral $L^1$ integrability, real-axis inversion, the sharp
   exponential-type growth bound
   $\|E_{[a,b]}f(z)\| \le \sqrt{b - a}\,\|f\|_{L^2} \max(e^{-2\pi a\,\mathrm{Im}\,z},
   e^{-2\pi b\,\mathrm{Im}\,z})$, and uniqueness from real-axis values.
2. **Imaginary translation (`MeasureTheory.Lp.intervalPaleyWienerShift`)**:
   exponential Fourier multipliers $\xi \mapsto \mathbf{1}_{[a, b]}(\xi)\,e^{2\pi w \xi}\,
   (\mathcal{F}f)(\xi)$ realizing $x \mapsto (E_{[a, b]} f)(x - i w)$ on $\mathrm{PW}([a, b])$,
   together with sharp $L^2$ norm comparison bounds
   $e^{2\pi w a}\|f\| \le \|S_{[a,b], w} f\| \le e^{2\pi w b}\|f\|$ ($w \ge 0$).
3. **Parseval sampling and orthogonal sinc-modulated Hilbert basis on $\mathrm{PW}([0, a])$**:
   the Parseval sampling identity
   $\sum_{m \in \mathbb{Z}} a^{-1} \|(E_{[0, a]} f)(m/a)\|^2 = \|f\|_{L^2}^2$, the modulated sinc
   kernels `MeasureTheory.pwKernel` and `MeasureTheory.pwKernelLp` with exact spectrum on $[0, a]$,
   reproducing kernel pairings, orthogonality, completeness as a `HilbertBasis`
   (`MeasureTheory.pwOrthonormalBasis`), and $L^2$ cardinal sampling expansions.
4. **Non-vacuity and sharpness witnesses**: unit-norm witness `pwKernelLp 1 zero_lt_one 0`,
   exact shifted norm formula and strict growth for $w > 0$, Gaussian exclusion from
   $\mathrm{PW}([0, a])$, and a sub-Nyquist witness vanishing on $2\mathbb{Z}$.

## Main declarations

* `MeasureTheory.Lp.intervalPaleyWienerExt`, `MeasureTheory.Lp.intervalPaleyWienerExt_def`,
  `MeasureTheory.Lp.intervalPaleyWienerExt_apply`,
  `MeasureTheory.Lp.intervalPaleyWienerExt_eq_exp_mul_paleyWienerExt`,
  `MeasureTheory.Lp.isPaleyWienerOn_Icc_iff_isPaleyWiener`,
  `MeasureTheory.Lp.differentiable_intervalPaleyWienerExt`,
  `MeasureTheory.Lp.IsPaleyWienerOn.integrable_fourier_Icc`,
  `MeasureTheory.Lp.IsPaleyWienerOn.coeFn_ae_eq_intervalPaleyWienerExt`,
  `MeasureTheory.Lp.IsPaleyWienerOn.norm_intervalPaleyWienerExt_le`,
  `MeasureTheory.Lp.IsPaleyWienerOn.eq_of_intervalPaleyWienerExt_eq`
* `MeasureTheory.Lp.intervalPaleyWienerShift`,
  `MeasureTheory.Lp.intervalPaleyWienerShift_isPaleyWienerOn`,
  `MeasureTheory.Lp.coeFn_fourier_intervalPaleyWienerShift`,
  `MeasureTheory.Lp.coeFn_ae_eq_intervalPaleyWienerExt_shift`,
  `MeasureTheory.Lp.IsPaleyWienerOn.le_norm_intervalPaleyWienerShift`,
  `MeasureTheory.Lp.IsPaleyWienerOn.norm_intervalPaleyWienerShift_le`
* `MeasureTheory.Lp.IsPaleyWienerOn.hasSum_norm_sq_intervalPaleyWienerExt_div`,
  `MeasureTheory.pwKernel`, `MeasureTheory.pwKernelLp`,
  `MeasureTheory.coeFn_fourier_pwKernelLp`, `MeasureTheory.mem_paleyWienerSubmodule_pwKernelLp`,
  `MeasureTheory.inner_pwKernelLp`, `MeasureTheory.inner_pwKernelLp_eq_eval`,
  `MeasureTheory.pwOrthonormalBasis`, `MeasureTheory.Lp.IsPaleyWienerOn.hasSum_pwKernelLp`
* `MeasureTheory.norm_pwKernelLp_one_zero`,
  `MeasureTheory.norm_sq_intervalPaleyWienerShift_pwKernelLp_one_zero`,
  `MeasureTheory.not_isPaleyWienerOn_Icc_gaussian`,
  `MeasureTheory.exists_mem_paleyWienerSubmodule_subNyquist_ne`

## References

* Yurii Belov, Aleksei Kulikov, Yurii Lyubarskii, *Gabor frame operator for the Cauchy kernel*,
  arXiv:2212.08915 (2022) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace MeasureTheory

section Helpers

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma isPaleyWienerOn_ae_fourier {Ω : Set ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.IsPaleyWienerOn Ω f) :
    ∀ᵐ ξ ∂volume, ξ ∉ Ω → Lp.fourierTransformₗᵢ ℝ ℂ f ξ = 0 :=
  (Lp.isPaleyWienerOn_iff.mp hf)

private lemma integrableOn_fourier_Icc_interval (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) (Icc a b) volume := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).restrict (Icc a b)).integrable one_le_two

private lemma norm_exp_two_pi_I_mul_re (z : ℂ) (ξ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ =
      Real.exp (-(2 * Real.pi * z.im * ξ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_two_pi_I_mul_le_max {a b : ℝ} {z : ℂ} {ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ ≤
      max (Real.exp (-2 * Real.pi * a * z.im)) (Real.exp (-2 * Real.pi * b * z.im)) := by
  rw [norm_exp_two_pi_I_mul_re]
  rcases le_total 0 z.im with hz | hz
  · refine le_max_of_le_left (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ 2 * Real.pi * z.im := by positivity
    nlinarith [hξ.1]
  · refine le_max_of_le_right (Real.exp_le_exp.mpr ?_)
    have hnp : 2 * Real.pi * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
    nlinarith [hξ.2]

private lemma integrableOn_fourier_Icc_mul_exp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (z : ℂ) :
    IntegrableOn (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) (Icc a b) volume := by
  have hf := integrableOn_fourier_Icc_interval a b f
  let M : ℝ := max (Real.exp (-2 * Real.pi * a * z.im)) (Real.exp (-2 * Real.pi * b * z.im))
  refine (hf.norm.const_mul M).mono'
    (hf.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [norm_mul, mul_comm M]
  gcongr
  exact norm_exp_two_pi_I_mul_le_max hξ

private lemma fourierInv_apply_eq_integral (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, g ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma coeFn_fourierInv_toLp_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    (⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  change ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg hg₂.coeFn_toLp φ

private lemma norm_exp_two_pi_mul (w ξ : ℝ) :
    ‖Complex.exp (2 * Real.pi * w * ξ)‖ = Real.exp (2 * Real.pi * w * ξ) := by
  rw [show 2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ) = ((2 * Real.pi * w * ξ : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_exp, Complex.ofReal_re]

private lemma norm_exp_two_pi_mul_le_max {a b w ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    ‖Complex.exp (2 * Real.pi * w * ξ)‖ ≤
      max (Real.exp (2 * Real.pi * w * a)) (Real.exp (2 * Real.pi * w * b)) := by
  rw [norm_exp_two_pi_mul]
  rcases le_total 0 w with hw | hw
  · refine le_max_of_le_right (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ 2 * Real.pi * w := by positivity
    nlinarith [hξ.2]
  · refine le_max_of_le_left (Real.exp_le_exp.mpr ?_)
    have hnp : 2 * Real.pi * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw
    nlinarith [hξ.1]

private lemma complex_exp_pi_I_intCast (m : ℤ) :
    Complex.exp (Real.pi * Complex.I * (m : ℂ)) = (-1 : ℂ) ^ m := by
  rw [show Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_self_mul (m : ℤ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

private lemma fourier_modulate_neg_coeFn (c : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp (-c) f)) : ℝ → ℂ) =ᵐ[volume]
      fun η : ℝ ↦ Lp.fourierTransformₗᵢ ℝ ℂ f (η + c) := by
  have hFmod : Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp (-c) f) =
      Gabor.translateLp (-c) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
    have h := Gabor.fourierTransform_timeFreqShiftLp 0 (-c) f
    simpa [Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero, Gabor.modulateLp_zero] using h
  rw [hFmod]
  filter_upwards [Gabor.coeFn_translateLp (-c) (Lp.fourierTransformₗᵢ ℝ ℂ f)] with η hη
  simpa [Gabor.translateFun_apply, sub_neg_eq_add] using hη

private lemma interval_norm_le_of_ae_mul {g h : Lp ℂ 2 (volume : Measure ℝ)}
    {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ᵐ ξ ∂volume, ‖g ξ‖ ≤ C * ‖h ξ‖) :
    ‖g‖ ≤ C * ‖h‖ := by
  have hg_int : Integrable (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hh_int : Integrable (fun ξ : ℝ ↦ ‖h ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  have hsq : ‖g‖ ^ 2 ≤ (C * ‖h‖) ^ 2 := by
    rw [lp_norm_sq_eq_integral_norm_sq g, mul_pow, lp_norm_sq_eq_integral_norm_sq h,
      ← integral_const_mul]
    refine integral_mono_ae hg_int (hh_int.const_mul (C ^ 2)) (hpt.mono fun ξ hξ ↦ ?_)
    calc ‖g ξ‖ ^ 2 ≤ (C * ‖h ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
      _ = C ^ 2 * ‖h ξ‖ ^ 2 := by ring
  nlinarith [norm_nonneg g, mul_nonneg hC (norm_nonneg h)]

end Helpers

/-! ### 1. Interval Paley–Wiener Entire Extension -/

namespace Lp

/-- Canonical entire extension of an element `f ∈ L²(ℝ, ℂ)` truncated to the frequency interval
`[a, b]`: `z ↦ ∫ ξ in Icc a b, (𝓕 f)(ξ) * exp (2π i z ξ)`. -/
def intervalPaleyWienerExt (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) : ℂ :=
  ∫ ξ in Set.Icc a b,
    (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))

theorem intervalPaleyWienerExt_def (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    intervalPaleyWienerExt a b f = fun z : ℂ ↦ ∫ ξ in Set.Icc a b,
      (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
  unfold intervalPaleyWienerExt; rfl

@[simp, grind =]
theorem intervalPaleyWienerExt_apply (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    intervalPaleyWienerExt a b f z = ∫ ξ in Set.Icc a b,
      (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
  unfold intervalPaleyWienerExt; rfl

theorem intervalPaleyWienerExt_zero (a b : ℝ) (z : ℂ) :
    intervalPaleyWienerExt a b 0 z = 0 := by
  rw [intervalPaleyWienerExt_apply, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with ξ hξ
  rw [hξ, Pi.zero_apply, zero_mul]

/-- `intervalPaleyWienerExt a b · z` is additive in `f`. -/
theorem intervalPaleyWienerExt_add (a b : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    intervalPaleyWienerExt a b (f + g) z =
      intervalPaleyWienerExt a b f z + intervalPaleyWienerExt a b g z := by
  rw [intervalPaleyWienerExt_apply, intervalPaleyWienerExt_apply, intervalPaleyWienerExt_apply,
    ← integral_add (integrableOn_fourier_Icc_mul_exp a b f z)
      (integrableOn_fourier_Icc_mul_exp a b g z)]
  refine integral_congr_ae ?_
  have hadd := Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ f) (Lp.fourierTransformₗᵢ ℝ ℂ g)
  filter_upwards [ae_restrict_of_ae hadd] with ξ hξ
  rw [map_add, hξ, Pi.add_apply, add_mul]

/-- `intervalPaleyWienerExt a b · z` is homogeneous in `f`. -/
theorem intervalPaleyWienerExt_smul (a b : ℝ) (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (z : ℂ) :
    intervalPaleyWienerExt a b (c • f) z = c * intervalPaleyWienerExt a b f z := by
  rw [intervalPaleyWienerExt_apply, intervalPaleyWienerExt_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hsmul := Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ f)
  filter_upwards [ae_restrict_of_ae hsmul] with ξ hξ
  rw [map_smul, hξ, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- `intervalPaleyWienerExt a b · z` preserves negation. -/
theorem intervalPaleyWienerExt_neg (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    intervalPaleyWienerExt a b (-f) z = -intervalPaleyWienerExt a b f z := by
  simpa using intervalPaleyWienerExt_smul a b (-1) f z

/-- `intervalPaleyWienerExt a b · z` preserves subtraction. -/
theorem intervalPaleyWienerExt_sub (a b : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    intervalPaleyWienerExt a b (f - g) z =
      intervalPaleyWienerExt a b f z - intervalPaleyWienerExt a b g z := by
  rw [sub_eq_add_neg, intervalPaleyWienerExt_add, intervalPaleyWienerExt_neg, sub_eq_add_neg]

/-- **Centering bridge**: shifting `[a, b]` by `c = (a + b) / 2` to `[-B, B]` with
`B = (b - a) / 2` expresses `Lp.intervalPaleyWienerExt a b f` in terms of
`Lp.paleyWienerExt B (Gabor.modulateLp (-c) f)`. -/
theorem intervalPaleyWienerExt_eq_exp_mul_paleyWienerExt (a b : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    intervalPaleyWienerExt a b f z =
      Complex.exp (2 * Real.pi * Complex.I * ((a + b) / 2 : ℝ) * z) *
        paleyWienerExt ((b - a) / 2) (Gabor.modulateLp (-((a + b) / 2)) f) z := by
  let c : ℝ := (a + b) / 2
  let B : ℝ := (b - a) / 2
  have hpre : (fun η : ℝ ↦ η + c) ⁻¹' Icc a b = Icc (-B) B := by
    ext η; simp only [mem_preimage, mem_Icc, c, B]; constructor <;> intro ⟨_, _⟩ <;>
      constructor <;> linarith
  have hcov := (measurePreserving_add_right (volume : Measure ℝ) c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c)
    (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) (Icc a b)
  rw [intervalPaleyWienerExt_apply, ← hcov, hpre, paleyWienerExt_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (fourier_modulate_neg_coeFn c f)] with η hη
  rw [hη, show Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * z) *
      (Lp.fourierTransformₗᵢ ℝ ℂ f (η + c) * Complex.exp (2 * Real.pi * Complex.I * z * (η : ℂ))) =
      Lp.fourierTransformₗᵢ ℝ ℂ f (η + c) *
        (Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * z) *
          Complex.exp (2 * Real.pi * Complex.I * z * (η : ℂ))) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Centering equivalence between interval Paley–Wiener space `PW([a, b])` and symmetric
Paley–Wiener space `PW²_{(b - a) / 2}` under modulation by `-(a + b) / 2`. -/
theorem isPaleyWienerOn_Icc_iff_isPaleyWiener (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsPaleyWienerOn (Set.Icc a b) f ↔
      IsPaleyWiener ((b - a) / 2) (Gabor.modulateLp (-((a + b) / 2)) f) := by
  let c : ℝ := (a + b) / 2
  let B : ℝ := (b - a) / 2
  have hFcoe := fourier_modulate_neg_coeFn c f
  rw [isPaleyWienerOn_iff, isPaleyWiener_iff]
  constructor
  · intro hf
    have hqmp := (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving
    filter_upwards [hFcoe, hqmp.ae hf] with η hη1 hη2 hlt
    rw [hη1]
    refine hη2 fun hmem ↦ ?_
    dsimp only [c] at hmem
    have habs : |η| ≤ (b - a) / 2 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith
  · intro hf
    have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) c).quasiMeasurePreserving
    filter_upwards [hqmp.ae hFcoe, hqmp.ae hf] with ξ hξ1 hξ2 hnot
    change Lp.fourierTransformₗᵢ ℝ ℂ f ξ = 0
    rw [show ξ = ξ - c + c by ring, ← hξ1]
    refine hξ2 ?_
    by_contra! hle
    dsimp only [c] at hle
    exact hnot ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩

/-- For every `a, b : ℝ` and `f ∈ L²(ℝ, ℂ)`, `Lp.intervalPaleyWienerExt a b f` is entire. -/
theorem differentiable_intervalPaleyWienerExt (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Differentiable ℂ (intervalPaleyWienerExt a b f) := by
  have heq : intervalPaleyWienerExt a b f = fun z : ℂ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((a + b) / 2 : ℝ) * z) *
        paleyWienerExt ((b - a) / 2) (Gabor.modulateLp (-((a + b) / 2)) f) z :=
    funext (intervalPaleyWienerExt_eq_exp_mul_paleyWienerExt a b f)
  rw [heq]
  exact ((differentiable_id.const_mul _).cexp).mul (differentiable_paleyWienerExt _ _)

/-- Every `f ∈ PW([a, b])` has an integrable `L²` Fourier transform on `ℝ`. -/
theorem IsPaleyWienerOn.integrable_fourier_Icc {a b : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWienerOn (Set.Icc a b) f) :
    Integrable (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) volume := by
  have hintOn := integrableOn_fourier_Icc_interval a b f
  refine (hintOn.integrable_indicator measurableSet_Icc).congr ?_
  filter_upwards [isPaleyWienerOn_ae_fourier hf] with ξ hξ
  by_cases hmem : ξ ∈ Icc a b
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]; exact (hξ hmem).symm

/-- On `PW([a, b])`, `intervalPaleyWienerExt a b f z` equals the global Fourier integral over
`ℝ`. -/
theorem IsPaleyWienerOn.intervalPaleyWienerExt_eq_integral_fourier {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f) (z : ℂ) :
    intervalPaleyWienerExt a b f z =
      ∫ ξ : ℝ, (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
        Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
  rw [intervalPaleyWienerExt_apply, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [isPaleyWienerOn_ae_fourier hf] with ξ hξ
  by_cases hmem : ξ ∈ Icc a b
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem, hξ hmem, zero_mul]

/-- On the real axis, `Lp.intervalPaleyWienerExt a b f` agrees with the pointwise inverse Fourier
integral of `Lp.fourierTransformₗᵢ ℝ ℂ f` whenever `f ∈ PW([a, b])`. -/
theorem IsPaleyWienerOn.intervalPaleyWienerExt_real_eq_fourierInv {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f) (x : ℝ) :
    intervalPaleyWienerExt a b f (x : ℂ) = 𝓕⁻ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) x := by
  rw [hf.intervalPaleyWienerExt_eq_integral_fourier (x : ℂ), fourierInv_apply_eq_integral]

/-- Every `f ∈ PW([a, b])` agrees almost everywhere on `ℝ` with the real restriction of
`Lp.intervalPaleyWienerExt a b f`. -/
theorem IsPaleyWienerOn.coeFn_ae_eq_intervalPaleyWienerExt {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f) :
    (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ intervalPaleyWienerExt a b f (x : ℂ) := by
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  have hinv := coeFn_fourierInv_toLp_of_integrable hf.integrable_fourier_Icc (Lp.memLp fHat)
  rw [Lp.toLp_coeFn fHat (Lp.memLp fHat), (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply] at hinv
  exact hinv.trans (.of_forall fun x ↦ (hf.intervalPaleyWienerExt_real_eq_fourierInv x).symm)

/-- For `f ∈ PW([a, b])`, the `L²([a, b])` norm of `𝓕 f` equals `‖f‖`. -/
theorem IsPaleyWienerOn.setIntegral_norm_fourier_sq_eq {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f) :
    ∫ ξ in Set.Icc a b, ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2 = ‖f‖ ^ 2 := by
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f, lp_norm_sq_eq_integral_norm_sq fHat,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [isPaleyWienerOn_ae_fourier hf] with ξ hξ
  by_cases hmem : ξ ∈ Icc a b
  · rw [Set.indicator_of_mem hmem]
  · dsimp only [fHat]
    rw [Set.indicator_of_notMem hmem, hξ hmem, _root_.norm_zero, zero_pow two_ne_zero]

/-- Sharp asymmetric exponential-type bound on `PW([a, b])`:
`‖intervalPaleyWienerExt a b f z‖ ≤ √(b - a) * ‖f‖ * max (exp (-2π a Im z)) (exp (-2π b Im z))`. -/
theorem IsPaleyWienerOn.norm_intervalPaleyWienerExt_le {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f) (z : ℂ) :
    ‖intervalPaleyWienerExt a b f z‖ ≤
      Real.sqrt (b - a) * ‖f‖ *
        max (Real.exp (-2 * Real.pi * a * z.im)) (Real.exp (-2 * Real.pi * b * z.im)) := by
  by_cases hab : a ≤ b
  · set μ : Measure ℝ := volume.restrict (Icc a b)
    set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
    let M : ℝ := max (Real.exp (-2 * Real.pi * a * z.im)) (Real.exp (-2 * Real.pi * b * z.im))
    have hM_nn : 0 ≤ M := le_max_of_le_left (Real.exp_nonneg _)
    have h1 : ‖intervalPaleyWienerExt a b f z‖ ≤ M * ∫ ξ in Icc a b, ‖fHat ξ‖ := by
      rw [intervalPaleyWienerExt_apply, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (integrableOn_fourier_Icc_mul_exp a b f z).norm
        ((integrableOn_fourier_Icc_interval a b f).norm.const_mul M) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      rw [norm_mul, mul_comm M]; gcongr; exact norm_exp_two_pi_I_mul_le_max hξ
    have hcs : ∫ ξ in Icc a b, ‖fHat ξ‖ ≤ Real.sqrt (b - a) * ‖f‖ := by
      have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _)
        (by simpa using memLp_const (μ := μ) (p := 2) (1 : ℝ))
        (by simpa using (Lp.memLp fHat).norm.restrict (Icc a b))
      simp only [one_mul, one_rpow, integral_const, smul_eq_mul, mul_one] at hH
      have hμ : μ.real univ = b - a := by
        simp only [μ, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_real_Icc]
        exact max_eq_left (sub_nonneg.mpr hab)
      rw [hμ, ← Real.sqrt_eq_rpow] at hH
      have hsq : ∫ ξ in Icc a b, ‖fHat ξ‖ ^ (2 : ℝ) = ‖f‖ ^ 2 := by
        have hcast : (fun ξ : ℝ ↦ ‖fHat ξ‖ ^ (2 : ℝ)) = fun ξ : ℝ ↦ ‖fHat ξ‖ ^ 2 := by
          ext ξ; exact Real.rpow_two ‖fHat ξ‖
        rw [hcast]; exact hf.setIntegral_norm_fourier_sq_eq
      calc ∫ ξ in Icc a b, ‖fHat ξ‖
          ≤ Real.sqrt (b - a) * (∫ ξ in Icc a b, ‖fHat ξ‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hH
        _ = Real.sqrt (b - a) * (‖f‖ ^ 2) ^ ((1 : ℝ) / 2) := by rw [hsq]
        _ = Real.sqrt (b - a) * ‖f‖ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f)]
    calc ‖intervalPaleyWienerExt a b f z‖
        ≤ M * ∫ ξ in Icc a b, ‖fHat ξ‖ := h1
      _ ≤ M * (Real.sqrt (b - a) * ‖f‖) := by gcongr
      _ = Real.sqrt (b - a) * ‖f‖ * M := by ring
  · have hsqrt : Real.sqrt (b - a) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [intervalPaleyWienerExt_apply, Icc_eq_empty hab, setIntegral_empty, hsqrt]
    simp

/-- Two elements of `PW([a, b])` whose canonical entire extensions agree on `ℝ` are equal in
`L²`. -/
theorem IsPaleyWienerOn.eq_of_intervalPaleyWienerExt_eq {a b : ℝ}
    {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWienerOn (Set.Icc a b) f) (hg : IsPaleyWienerOn (Set.Icc a b) g)
    (h : ∀ x : ℝ, intervalPaleyWienerExt a b f (x : ℂ) = intervalPaleyWienerExt a b g (x : ℂ)) :
    f = g :=
  Lp.ext (hf.coeFn_ae_eq_intervalPaleyWienerExt.trans
    ((Filter.EventuallyEq.of_eq (funext h)).trans hg.coeFn_ae_eq_intervalPaleyWienerExt.symm))

end Lp

/-! ### 2. Imaginary Translation on `PW([a, b])` -/

namespace Lp

/-- The exponentially weighted spectrum `ξ ↦ 1_{[a, b]}(ξ) * exp (2π w ξ) * (𝓕 f)(ξ)` lies in
`L²(ℝ, ℂ)` for every `a, b, w : ℝ` and `f ∈ L²(ℝ, ℂ)`. -/
theorem memLp_shift_spectrum (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (w : ℝ) :
    MemLp (Set.indicator (Icc a b)
      (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * w * ξ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ))
      2 volume := by
  let M : ℝ := max (Real.exp (2 * Real.pi * w * a)) (Real.exp (2 * Real.pi * w * b))
  have hmeas : AEStronglyMeasurable
      (Set.indicator (Icc a b)
        (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * w * ξ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ))
      volume :=
    (((by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * w * ξ)).aestronglyMeasurable
      ).mul (Lp.aestronglyMeasurable _)).indicator measurableSet_Icc
  refine ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).const_mul M).mono hmeas (.of_forall fun ξ ↦ ?_)
  change ‖(Icc a b).indicator _ ξ‖ ≤ ‖(M : ℂ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_of_le_left (Real.exp_nonneg _))]
  by_cases hξ : ξ ∈ Icc a b
  · rw [indicator_of_mem hξ, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_exp_two_pi_mul_le_max hξ) (norm_nonneg _)
  · rw [indicator_of_notMem hξ, _root_.norm_zero]
    positivity

/-- Imaginary translation operator on `PW([a, b])`:
`intervalPaleyWienerShift a b f w` is the inverse `L²` Fourier transform of
`ξ ↦ Set.indicator (Set.Icc a b) (fun ξ ↦ exp (2π w ξ) * (𝓕 f)(ξ))`, realizing
`x ↦ intervalPaleyWienerExt a b f (x - i w)` for `f ∈ PW([a, b])`. -/
def intervalPaleyWienerShift (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (w : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((memLp_shift_spectrum a b f w).toLp
    (Set.indicator (Icc a b)
      (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * w * ξ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ)))

theorem intervalPaleyWienerShift_def (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (w : ℝ) :
    intervalPaleyWienerShift a b f w = (Lp.fourierTransformₗᵢ ℝ ℂ).symm
      ((memLp_shift_spectrum a b f w).toLp (Set.indicator (Icc a b)
        (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * w * ξ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ))) := by
  unfold intervalPaleyWienerShift; rfl

/-- Almost-everywhere Fourier formula for `intervalPaleyWienerShift a b f w` for arbitrary
`f ∈ L²(ℝ, ℂ)`. -/
theorem coeFn_fourier_intervalPaleyWienerShift_indicator (a b : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (w : ℝ) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b f w)) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Icc a b)
        (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * w * ξ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ) := by
  rw [intervalPaleyWienerShift_def, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  exact (memLp_shift_spectrum a b f w).coeFn_toLp

/-- `intervalPaleyWienerShift a b f w` always belongs to `PW([a, b])`. -/
@[simp]
theorem intervalPaleyWienerShift_isPaleyWienerOn (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : ℝ) :
    IsPaleyWienerOn (Set.Icc a b) (intervalPaleyWienerShift a b f w) := by
  rw [isPaleyWienerOn_iff]
  filter_upwards [coeFn_fourier_intervalPaleyWienerShift_indicator a b f w] with ξ hξ hnot
  exact hξ.trans (Set.indicator_of_notMem hnot _)

/-- `intervalPaleyWienerShift a b f w` lies in `Lp.paleyWienerSubmodule (Set.Icc a b)`. -/
theorem intervalPaleyWienerShift_mem_paleyWienerSubmodule (a b : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (w : ℝ) :
    intervalPaleyWienerShift a b f w ∈ paleyWienerSubmodule (Set.Icc a b) :=
  mem_paleyWienerSubmodule.mpr (intervalPaleyWienerShift_isPaleyWienerOn a b f w)

/-- When `f ∈ PW([a, b])`, `𝓕 (intervalPaleyWienerShift a b f w)` equals
`ξ ↦ exp (2π w ξ) * (𝓕 f)(ξ)` almost everywhere on `ℝ`. -/
theorem coeFn_fourier_intervalPaleyWienerShift {a b : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWienerOn (Set.Icc a b) f) (w : ℝ) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b f w)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * w * ξ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ := by
  filter_upwards [coeFn_fourier_intervalPaleyWienerShift_indicator a b f w,
    isPaleyWienerOn_ae_fourier hf] with ξ h1 h2
  rw [h1]
  by_cases hmem : ξ ∈ Icc a b
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem, h2 hmem, mul_zero]

@[simp]
theorem intervalPaleyWienerShift_zero_left (a b w : ℝ) :
    intervalPaleyWienerShift a b 0 w = 0 := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_fourier_intervalPaleyWienerShift_indicator a b 0 w,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2
  rw [h1, h2, map_zero]
  by_cases hmem : ξ ∈ Icc a b
  · simp [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem]

/-- `intervalPaleyWienerShift a b · w` is additive in `f`. -/
theorem intervalPaleyWienerShift_add (a b : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) (w : ℝ) :
    intervalPaleyWienerShift a b (f + g) w =
      intervalPaleyWienerShift a b f w + intervalPaleyWienerShift a b g w := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_add]
  refine Lp.ext ?_
  have h1 := coeFn_fourier_intervalPaleyWienerShift_indicator a b (f + g) w
  rw [map_add] at h1
  filter_upwards [h1,
    Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b f w))
      (Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b g w)),
    coeFn_fourier_intervalPaleyWienerShift_indicator a b f w,
    coeFn_fourier_intervalPaleyWienerShift_indicator a b g w,
    Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ f) (Lp.fourierTransformₗᵢ ℝ ℂ g)] with
    ξ hfg hadd hf hg hFadd
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  by_cases hmem : ξ ∈ Icc a b
  · simp only [Set.indicator_of_mem hmem, hFadd, Pi.add_apply, mul_add]
  · simp [Set.indicator_of_notMem hmem]

/-- `intervalPaleyWienerShift a b · w` is homogeneous in `f`. -/
theorem intervalPaleyWienerShift_smul (a b : ℝ) (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (w : ℝ) :
    intervalPaleyWienerShift a b (c • f) w = c • intervalPaleyWienerShift a b f w := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_smul]
  refine Lp.ext ?_
  have h1 := coeFn_fourier_intervalPaleyWienerShift_indicator a b (c • f) w
  rw [map_smul] at h1
  filter_upwards [h1,
    Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b f w)),
    coeFn_fourier_intervalPaleyWienerShift_indicator a b f w,
    Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ f)] with ξ hcf hsmul hf hFsmul
  rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf]
  by_cases hmem : ξ ∈ Icc a b
  · simp only [Set.indicator_of_mem hmem, hFsmul, Pi.smul_apply, smul_eq_mul]; ring
  · simp [Set.indicator_of_notMem hmem]

/-- Imaginary shift at `w = 0` acts as the identity on `PW([a, b])`. -/
theorem IsPaleyWienerOn.intervalPaleyWienerShift_zero {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f) :
    intervalPaleyWienerShift a b f 0 = f := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  refine Lp.ext ?_
  filter_upwards [coeFn_fourier_intervalPaleyWienerShift hf 0] with ξ hξ
  simpa using hξ

/-- Semigroup composition law for imaginary translations on `[a, b]`. -/
theorem intervalPaleyWienerShift_intervalPaleyWienerShift (a b : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (w₁ w₂ : ℝ) :
    intervalPaleyWienerShift a b (intervalPaleyWienerShift a b f w₁) w₂ =
      intervalPaleyWienerShift a b f (w₁ + w₂) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  refine Lp.ext ?_
  filter_upwards [coeFn_fourier_intervalPaleyWienerShift
      (intervalPaleyWienerShift_isPaleyWienerOn a b f w₁) w₂,
    coeFn_fourier_intervalPaleyWienerShift_indicator a b f w₁,
    coeFn_fourier_intervalPaleyWienerShift_indicator a b f (w₁ + w₂)] with ξ h12 h1 hsum
  rw [h12, h1, hsum]
  by_cases hmem : ξ ∈ Icc a b
  · simp only [Set.indicator_of_mem hmem, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp [Set.indicator_of_notMem hmem]

/-- When `f ∈ PW([a, b])`, `intervalPaleyWienerShift a b f w` agrees almost everywhere on `ℝ`
with the shifted entire extension `x ↦ intervalPaleyWienerExt a b f (x - i w)`. -/
theorem coeFn_ae_eq_intervalPaleyWienerExt_shift {a b : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWienerOn (Set.Icc a b) f) (w : ℝ) :
    (⇑(intervalPaleyWienerShift a b f w) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ intervalPaleyWienerExt a b f ((x : ℂ) - Complex.I * w) := by
  have hg := intervalPaleyWienerShift_isPaleyWienerOn a b f w
  filter_upwards [hg.coeFn_ae_eq_intervalPaleyWienerExt] with x hx
  rw [hx, intervalPaleyWienerExt_apply, intervalPaleyWienerExt_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (coeFn_fourier_intervalPaleyWienerShift hf w)] with ξ hξ
  rw [hξ, show Complex.exp (2 * Real.pi * w * ξ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ *
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      Lp.fourierTransformₗᵢ ℝ ℂ f ξ *
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
          Complex.exp (2 * Real.pi * w * ξ)) by ring,
    ← Complex.exp_add]
  congr 2
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ)
      = 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ) -
          2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (w : ℂ) * (ξ : ℂ) := by
        rw [hI]; ring
    _ = 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - Complex.I * (w : ℂ)) * (ξ : ℂ) := by ring

/-- Upper `L²` norm bound for `intervalPaleyWienerShift a b f w` when `0 ≤ w`. -/
theorem norm_intervalPaleyWienerShift_le {a b : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ))
    {w : ℝ} (hw : 0 ≤ w) :
    ‖intervalPaleyWienerShift a b f w‖ ≤ Real.exp (2 * Real.pi * w * b) * ‖f‖ := by
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (intervalPaleyWienerShift a b f w),
    ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f]
  refine interval_norm_le_of_ae_mul (Real.exp_nonneg _) ?_
  filter_upwards [coeFn_fourier_intervalPaleyWienerShift_indicator a b f w] with ξ hξ
  rw [hξ]
  by_cases hmem : ξ ∈ Icc a b
  · rw [Set.indicator_of_mem hmem, norm_mul, norm_exp_two_pi_mul]
    have hnn : 0 ≤ 2 * Real.pi * w := by positivity
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hmem.2]))
      (norm_nonneg _)
  · rw [Set.indicator_of_notMem hmem, _root_.norm_zero]
    positivity

/-- Lower `L²` norm comparison bound for `intervalPaleyWienerShift a b f w` when `f ∈ PW([a, b])`
and `0 ≤ w`: `exp (2π w a) * ‖f‖ ≤ ‖intervalPaleyWienerShift a b f w‖`. -/
theorem IsPaleyWienerOn.le_norm_intervalPaleyWienerShift {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f)
    {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (2 * Real.pi * w * a) * ‖f‖ ≤ ‖intervalPaleyWienerShift a b f w‖ := by
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (intervalPaleyWienerShift a b f w),
    ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f]
  have hf_int : Integrable (fun ξ : ℝ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hg_int : Integrable (fun ξ : ℝ ↦
      ‖(Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b f w) : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hsq : (Real.exp (2 * Real.pi * w * a) * ‖Lp.fourierTransformₗᵢ ℝ ℂ f‖) ^ 2 ≤
      ‖Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b f w)‖ ^ 2 := by
    rw [mul_pow, lp_norm_sq_eq_integral_norm_sq, lp_norm_sq_eq_integral_norm_sq,
      ← integral_const_mul]
    refine integral_mono_ae (hf_int.const_mul _) hg_int ?_
    filter_upwards [coeFn_fourier_intervalPaleyWienerShift hf w,
      isPaleyWienerOn_ae_fourier hf] with ξ hshift hvan
    rw [hshift]
    by_cases hmem : ξ ∈ Icc a b
    · rw [norm_mul, norm_exp_two_pi_mul, mul_pow]
      have hnn : 0 ≤ 2 * Real.pi * w := by positivity
      have hexp : Real.exp (2 * Real.pi * w * a) ≤ Real.exp (2 * Real.pi * w * ξ) :=
        Real.exp_le_exp.mpr (by nlinarith [hmem.1])
      gcongr
    · rw [hvan hmem]
      simp
  nlinarith [norm_nonneg (Lp.fourierTransformₗᵢ ℝ ℂ (intervalPaleyWienerShift a b f w)),
    mul_nonneg (Real.exp_nonneg (2 * Real.pi * w * a))
      (norm_nonneg (Lp.fourierTransformₗᵢ ℝ ℂ f))]

/-- Upper `L²` norm comparison bound for `intervalPaleyWienerShift a b f w` when `f ∈ PW([a, b])`
and `0 ≤ w`: `‖intervalPaleyWienerShift a b f w‖ ≤ exp (2π w b) * ‖f‖`. -/
theorem IsPaleyWienerOn.norm_intervalPaleyWienerShift_le {a b : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc a b) f)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖intervalPaleyWienerShift a b f w‖ ≤ Real.exp (2 * Real.pi * w * b) * ‖f‖ := by
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (intervalPaleyWienerShift a b f w),
    ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f]
  refine interval_norm_le_of_ae_mul (Real.exp_nonneg _) ?_
  filter_upwards [coeFn_fourier_intervalPaleyWienerShift hf w,
    isPaleyWienerOn_ae_fourier hf] with ξ hshift hvan
  rw [hshift]
  by_cases hmem : ξ ∈ Icc a b
  · rw [norm_mul, norm_exp_two_pi_mul]
    have hnn : 0 ≤ 2 * Real.pi * w := by positivity
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hmem.2]))
      (norm_nonneg _)
  · rw [hvan hmem, mul_zero, _root_.norm_zero]
    positivity

/-- Lower `L²` norm comparison on `[0, 1]` for `0 ≤ w`:
`‖f‖ ≤ ‖intervalPaleyWienerShift 0 1 f w‖`. -/
theorem IsPaleyWienerOn.norm_le_norm_intervalPaleyWienerShift_zero_one
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc 0 1) f)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖f‖ ≤ ‖intervalPaleyWienerShift 0 1 f w‖ := by
  simpa using hf.le_norm_intervalPaleyWienerShift hw

/-- Upper `L²` norm comparison on `[0, 1]` for `0 ≤ w`:
`‖intervalPaleyWienerShift 0 1 f w‖ ≤ exp (2π w) * ‖f‖`. -/
theorem IsPaleyWienerOn.norm_intervalPaleyWienerShift_zero_one_le
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc 0 1) f)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖intervalPaleyWienerShift 0 1 f w‖ ≤ Real.exp (2 * Real.pi * w) * ‖f‖ := by
  simpa using hf.norm_intervalPaleyWienerShift_le hw

end Lp

/-! ### 3. Parseval Sampling Identity and Orthogonal Sinc-Modulated Basis on `PW([0, a])` -/

namespace Lp

/-- **Parseval sampling identity on `PW([0, a])`** (`0 < a`):
`∑' m : ℤ, a⁻¹ * ‖intervalPaleyWienerExt 0 a f (m / a)‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem IsPaleyWienerOn.hasSum_norm_sq_intervalPaleyWienerExt_div {a : ℝ} (ha : 0 < a)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc 0 a) f) :
    HasSum (fun m : ℤ ↦ a⁻¹ * ‖intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ)‖ ^ 2)
      (‖f‖ ^ 2) := by
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ)
  have hL2 : MemLp fHat 2 (volume.restrict (Ioc 0 a)) :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).restrict (Ioc 0 a)
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn ha hL2
  have hcoeff : ∀ m : ℤ,
      AddCircle.fourierCoeffOn ha fHat (-m) =
        (a⁻¹ : ℂ) * intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ) := fun m ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    rw [intervalIntegral.integral_of_le (E := ℂ) ha.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, intervalPaleyWienerExt_apply]
    simp only [sub_zero, smul_eq_mul, Complex.real_smul, one_div, Complex.ofReal_inv]
    congr 1
    refine integral_congr_ae (G := ℂ) (.of_forall fun ξ ↦ ?_)
    dsimp only [fHat]
    rw [AddCircle.fourier_coe_apply, neg_neg, mul_comm ((Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ)]
    congr 2
    push_cast
    ring
  have hrhs : a * ((a - 0)⁻¹ • ∫ ξ in (0 : ℝ)..a, ‖fHat ξ‖ ^ 2) = ‖f‖ ^ 2 := by
    rw [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
      intervalIntegral.integral_of_le ha.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hf.setIntegral_norm_fourier_sq_eq
  have hscaled := hparseval.mul_left a
  rw [hrhs] at hscaled
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hscaled
  refine hneg.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, hcoeff, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le, mul_pow]
  field_simp [ha.ne']

/-- Summability of the Parseval sampling series on `PW([0, a])` (`0 < a`). -/
theorem IsPaleyWienerOn.summable_norm_sq_intervalPaleyWienerExt_div {a : ℝ} (ha : 0 < a)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc 0 a) f) :
    Summable (fun m : ℤ ↦ a⁻¹ * ‖intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ)‖ ^ 2) :=
  (hf.hasSum_norm_sq_intervalPaleyWienerExt_div ha).summable

/-- `tsum` form of the Parseval sampling identity on `PW([0, a])` (`0 < a`). -/
theorem IsPaleyWienerOn.tsum_norm_sq_intervalPaleyWienerExt_div {a : ℝ} (ha : 0 < a)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWienerOn (Set.Icc 0 a) f) :
    ∑' m : ℤ, a⁻¹ * ‖intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ)‖ ^ 2 = ‖f‖ ^ 2 :=
  (hf.hasSum_norm_sq_intervalPaleyWienerExt_div ha).tsum_eq

end Lp

/-- Sinc-modulated reproducing kernel on `PW([0, a])`:
`pwKernel a m t = exp (π i a t) * sinc (π a (t - m / a))`. -/
def pwKernel (a : ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * a * t) * (Real.sinc (Real.pi * a * (t - (m : ℝ) / a)) : ℂ)

theorem pwKernel_def (a : ℝ) (m : ℤ) :
    pwKernel a m = fun t : ℝ ↦
      Complex.exp (Real.pi * Complex.I * a * t) *
        (Real.sinc (Real.pi * a * (t - (m : ℝ) / a)) : ℂ) := by
  unfold pwKernel; rfl

@[simp, grind =]
theorem pwKernel_apply (a : ℝ) (m : ℤ) (t : ℝ) :
    pwKernel a m t =
      Complex.exp (Real.pi * Complex.I * a * t) *
        (Real.sinc (Real.pi * a * (t - (m : ℝ) / a)) : ℂ) := by
  unfold pwKernel; rfl

/-- `pwKernel a m` is continuous on `ℝ`. -/
theorem continuous_pwKernel (a : ℝ) (m : ℤ) : Continuous (pwKernel a m) := by
  simp only [pwKernel_def]
  fun_prop

/-- Nodal evaluation of `pwKernel a m` on the Nyquist lattice `a⁻¹ ℤ`:
`pwKernel a m (n / a) = (-1) ^ n` when `n = m`, and `0` when `n ≠ m`. -/
theorem pwKernel_eval_div {a : ℝ} (ha : 0 < a) (m n : ℤ) :
    pwKernel a m ((n : ℝ) / a) = if n = m then (-1 : ℂ) ^ n else 0 := by
  rw [pwKernel_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte, sub_self, mul_zero, Real.sinc_zero, Complex.ofReal_one, mul_one]
    rw [show Real.pi * Complex.I * (a : ℂ) * (((n : ℝ) / a : ℝ) : ℂ) =
        Real.pi * Complex.I * (n : ℂ) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne'],
      complex_exp_pi_I_intCast]
  · simp only [hnm, ↓reduceIte]
    have hdiff : ((n - m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hnm)
    have harg : Real.pi * a * ((n : ℝ) / a - (m : ℝ) / a) = Real.pi * ((n - m : ℤ) : ℝ) := by
      push_cast; field_simp [ha.ne']
    have hsinc : Real.sinc (Real.pi * ((n - m : ℤ) : ℝ)) = 0 := by
      rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hdiff),
        show Real.pi * ((n - m : ℤ) : ℝ) = ((n - m : ℤ) : ℝ) * Real.pi by ring,
        Real.sin_int_mul_pi, zero_div]
    rw [harg, hsinc, Complex.ofReal_zero, mul_zero]

/-- Exact inverse Fourier integral of the spectrum `1_{[0, a]}(ξ) * (-1)^m * a⁻¹ *
exp (-2π i (m/a) ξ)` equals `pwKernel a m t` at every `t : ℝ`. -/
theorem fourierInv_pwKernelSpectrum {a : ℝ} (ha : 0 < a) (m : ℤ) (t : ℝ) :
    𝓕⁻ (Set.indicator (Set.Icc 0 a)
      (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ)))) t =
      pwKernel a m t := by
  rw [fourierInv_apply_eq_integral]
  have hind : (fun ξ : ℝ ↦ Set.indicator (Icc 0 a)
      (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ))) ξ *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) =
      Set.indicator (Icc 0 a) (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((t - (m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ))) := by
    ext ξ
    by_cases hξ : ξ ∈ Icc 0 a
    · simp only [Set.indicator_of_mem hξ, mul_assoc]
      congr 2; rw [← Complex.exp_add]; congr 1; push_cast; ring
    · simp [Set.indicator_of_notMem hξ]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul]
  let u : ℝ := t - (m : ℝ) / a
  change (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
      ∫ ξ in (0 : ℝ)..a, Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) =
    pwKernel a m t
  rw [pwKernel_apply]
  by_cases hu : u = 0
  · have ht : t = (m : ℝ) / a := sub_eq_zero.mp hu
    have hexp : ∀ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) = 1 :=
      fun ξ ↦ by simp [hu]
    simp_rw [hexp, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    rw [mul_assoc ((-1 : ℂ) ^ m), inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), mul_one,
      ht, show Real.pi * a * ((m : ℝ) / a - (m : ℝ) / a) = 0 by ring, Real.sinc_zero,
      Complex.ofReal_one, mul_one,
      show Real.pi * Complex.I * (a : ℂ) * (((m : ℝ) / a : ℝ) : ℂ) =
        Real.pi * Complex.I * (m : ℂ) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne'],
      complex_exp_pi_I_intCast]
  · let c : ℂ := 2 * Real.pi * Complex.I * (u : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, hu, or_self, not_false_eq_true]
    let F : ℝ → ℂ := fun ξ ↦ Complex.exp (c * (ξ : ℂ)) / c
    have hderiv : ∀ ξ ∈ Set.uIcc 0 a, HasDerivAt F (Complex.exp (c * (ξ : ℂ))) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
      simpa [F, mul_div_cancel_right₀ _ hc] using
        ((Complex.hasDerivAt_exp _).comp ξ hlin).div_const c
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 a)
    change (-1 : ℂ) ^ m * (a⁻¹ : ℂ) * ∫ ξ in (0 : ℝ)..a, Complex.exp (c * (ξ : ℂ)) = _
    rw [hint]
    dsimp only [F]
    rw [← sub_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hhalf : Complex.exp (c * (a : ℂ)) - 1 =
        Complex.exp (c * (a : ℂ) / 2) *
          (Complex.exp (c * (a : ℂ) / 2) - Complex.exp (-(c * (a : ℂ) / 2))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; simp [add_halves]
    have hsin : Complex.exp (c * (a : ℂ) / 2) - Complex.exp (-(c * (a : ℂ) / 2)) =
        2 * Complex.I * Complex.sin ((Real.pi * a * u : ℝ) : ℂ) := by
      have hhalf_eq : c * (a : ℂ) / 2 = ((Real.pi * a * u : ℝ) : ℂ) * Complex.I := by
        dsimp only [c]; push_cast; ring
      rw [hhalf_eq, Complex.sin]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      simp only [neg_mul]
      linear_combination -(Complex.exp (-(↑(Real.pi * a * u) * Complex.I)) -
        Complex.exp (↑(Real.pi * a * u) * Complex.I)) * hI2
    have hphase : Complex.exp (c * (a : ℂ) / 2) =
        Complex.exp (Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) * (-1 : ℂ) ^ m := by
      have heq : c * (a : ℂ) / 2 =
          Real.pi * Complex.I * (a : ℂ) * (t : ℂ) + -(Real.pi * Complex.I * (m : ℂ)) := by
        dsimp only [c, u]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring
      rw [heq, Complex.exp_add, Complex.exp_neg, complex_exp_pi_I_intCast]
      congr 1
      exact inv_eq_of_mul_eq_one_left (neg_one_zpow_self_mul m)
    rw [hhalf, hsin, hphase, ← Complex.ofReal_sin,
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha.ne') hu)]
    dsimp only [c, u]
    push_cast
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have huC : (t : ℂ) - (m : ℂ) / (a : ℂ) ≠ 0 := by exact_mod_cast hu
    calc (-1 : ℂ) ^ m * (a : ℂ)⁻¹ *
          ((Complex.exp (Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) * (-1 : ℂ) ^ m *
            (2 * Complex.I * Complex.sin (Real.pi * a * ((t : ℂ) - (m : ℂ) / a)))) /
            (2 * Real.pi * Complex.I * ((t : ℂ) - (m : ℂ) / (a : ℂ))))
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
            Complex.exp (Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) *
            (Complex.sin (Real.pi * a * ((t : ℂ) - (m : ℂ) / a)) /
              (Real.pi * (a : ℂ) * ((t : ℂ) - (m : ℂ) / (a : ℂ)))) := by
          field_simp [haC, huC, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      _ = Complex.exp (Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) *
            (Complex.sin (Real.pi * a * ((t : ℂ) - (m : ℂ) / a)) /
              (Real.pi * (a : ℂ) * ((t : ℂ) - (m : ℂ) / (a : ℂ)))) := by
          rw [neg_one_zpow_self_mul m, one_mul]

private lemma pwKernelSpectrum_integrable_and_memLp {a : ℝ} (ha : 0 < a) (m : ℤ) :
    let g : ℝ → ℂ := Set.indicator (Set.Icc 0 a)
      (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ)))
    Integrable g volume ∧ MemLp g 2 volume := by
  intro g
  have hmeas : AEStronglyMeasurable g volume :=
    ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable).indicator
      measurableSet_Icc
  have hnorm_le : ∀ ξ : ℝ, ‖g ξ‖ ≤ (Set.Icc 0 a).indicator (fun _ : ℝ ↦ a⁻¹) ξ := fun ξ ↦ by
    by_cases hξ : ξ ∈ Icc 0 a
    · simp only [g, Set.indicator_of_mem hξ, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
        one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ) =
          ((-2 * Real.pi * ((m : ℝ) / a) * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · simp [g, Set.indicator_of_notMem hξ]
  have hint_ind : Integrable ((Set.Icc 0 a).indicator (fun _ : ℝ ↦ a⁻¹)) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hsq_ind : Integrable ((Set.Icc 0 a).indicator (fun _ : ℝ ↦ a⁻¹ ^ 2)) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine ⟨hint_ind.mono' hmeas (.of_forall hnorm_le),
    (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_⟩
  refine hsq_ind.mono' (hmeas.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hξ : ξ ∈ Icc 0 a
  · rw [Set.indicator_of_mem hξ]
    have h1 := hnorm_le ξ
    rw [Set.indicator_of_mem hξ] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · simp [g, Set.indicator_of_notMem hξ]

/-- `pwKernel a m` is square-integrable on `ℝ` for every `0 < a` and `m : ℤ`. -/
theorem memLp_pwKernel {a : ℝ} (ha : 0 < a) (m : ℤ) : MemLp (pwKernel a m) 2 volume := by
  obtain ⟨hg_int, hg_mem⟩ := pwKernelSpectrum_integrable_and_memLp ha m
  have hae := coeFn_fourierInv_toLp_of_integrable hg_int hg_mem
  have heq : 𝓕⁻ (Set.indicator (Set.Icc 0 a) (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ)))) =
      pwKernel a m := funext (fourierInv_pwKernelSpectrum ha m)
  rw [heq] at hae
  exact (Lp.memLp _).ae_eq hae

/-- The `L²` element corresponding to the sinc-modulated reproducing kernel `pwKernel a m`
for `0 < a`. -/
def pwKernelLp (a : ℝ) (ha : 0 < a) (m : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_pwKernel ha m).toLp (pwKernel a m)

theorem pwKernelLp_def (a : ℝ) (ha : 0 < a) (m : ℤ) :
    pwKernelLp a ha m = (memLp_pwKernel ha m).toLp (pwKernel a m) := by
  unfold pwKernelLp; rfl

/-- Pointwise a.e. equality `(pwKernelLp a ha m : ℝ → ℂ) =ᵐ pwKernel a m`. -/
theorem coeFn_pwKernelLp {a : ℝ} (ha : 0 < a) (m : ℤ) :
    (⇑(pwKernelLp a ha m) : ℝ → ℂ) =ᵐ[volume] pwKernel a m :=
  (memLp_pwKernel ha m).coeFn_toLp

/-- Exact `L²` Fourier transform of `pwKernelLp a ha m`:
`𝓕 (pwKernelLp a ha m) =ᵐ 1_{[0, a]}(ξ) * (-1)^m * a⁻¹ * exp (-2π i (m/a) ξ)`. -/
theorem coeFn_fourier_pwKernelLp {a : ℝ} (ha : 0 < a) (m : ℤ) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (pwKernelLp a ha m)) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Icc 0 a) (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ))) := by
  obtain ⟨hg_int, hg_mem⟩ := pwKernelSpectrum_integrable_and_memLp ha m
  set gHat := hg_mem.toLp (Set.indicator (Set.Icc 0 a) (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ))))
  have hae := coeFn_fourierInv_toLp_of_integrable hg_int hg_mem
  have heq : 𝓕⁻ (Set.indicator (Set.Icc 0 a) (fun ξ : ℝ ↦ (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ)))) =
      pwKernel a m := funext (fourierInv_pwKernelSpectrum ha m)
  rw [heq] at hae
  have hlp : pwKernelLp a ha m = (Lp.fourierTransformₗᵢ ℝ ℂ).symm gHat :=
    Lp.ext ((coeFn_pwKernelLp ha m).trans hae.symm)
  rw [hlp, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  exact hg_mem.coeFn_toLp

/-- `pwKernelLp a ha m` lies in `PW([0, a])`. -/
theorem isPaleyWienerOn_pwKernelLp {a : ℝ} (ha : 0 < a) (m : ℤ) :
    Lp.IsPaleyWienerOn (Set.Icc 0 a) (pwKernelLp a ha m) := by
  rw [Lp.isPaleyWienerOn_iff]
  filter_upwards [coeFn_fourier_pwKernelLp ha m] with ξ hξ hnot
  exact hξ.trans (Set.indicator_of_notMem hnot _)

/-- `pwKernelLp a ha m` belongs to `Lp.paleyWienerSubmodule (Set.Icc 0 a)`. -/
theorem mem_paleyWienerSubmodule_pwKernelLp {a : ℝ} (ha : 0 < a) (m : ℤ) :
    pwKernelLp a ha m ∈ Lp.paleyWienerSubmodule (Set.Icc 0 a) :=
  Lp.mem_paleyWienerSubmodule.mpr (isPaleyWienerOn_pwKernelLp ha m)

/-- Everywhere on `ℝ`, the canonical entire extension of `pwKernelLp a ha m` agrees with
`pwKernel a m`. -/
theorem intervalPaleyWienerExt_pwKernelLp_real {a : ℝ} (ha : 0 < a) (m : ℤ) (t : ℝ) :
    Lp.intervalPaleyWienerExt 0 a (pwKernelLp a ha m) (t : ℂ) = pwKernel a m t := by
  have hcont_ext : Continuous
      (fun x : ℝ ↦ Lp.intervalPaleyWienerExt 0 a (pwKernelLp a ha m) (x : ℂ)) :=
    (Lp.differentiable_intervalPaleyWienerExt 0 a _).continuous.comp Complex.continuous_ofReal
  have hae : (fun x : ℝ ↦ Lp.intervalPaleyWienerExt 0 a (pwKernelLp a ha m) (x : ℂ)) =ᵐ[volume]
      pwKernel a m :=
    (isPaleyWienerOn_pwKernelLp ha m).coeFn_ae_eq_intervalPaleyWienerExt.symm.trans
      (coeFn_pwKernelLp ha m)
  exact congrFun ((hcont_ext.ae_eq_iff_eq volume (continuous_pwKernel a m)).mp hae) t

/-- **Reproducing kernel property on `PW([0, a])`**: for every
`f ∈ Lp.paleyWienerSubmodule (Set.Icc 0 a)`,
`⟪pwKernelLp a ha m, f⟫_ℂ = (-1) ^ m * a⁻¹ * intervalPaleyWienerExt 0 a f (m / a)`. -/
theorem inner_pwKernelLp_eq_eval {a : ℝ} (ha : 0 < a) (m : ℤ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ Lp.paleyWienerSubmodule (Set.Icc 0 a)) :
    ⟪pwKernelLp a ha m, f⟫_ℂ =
      (-1 : ℂ) ^ m * (a⁻¹ : ℂ) *
        Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ) := by
  have hfpw : Lp.IsPaleyWienerOn (Set.Icc 0 a) f := Lp.mem_paleyWienerSubmodule.mp hf
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map (pwKernelLp a ha m) f, L2.inner_def,
    hfpw.intervalPaleyWienerExt_eq_integral_fourier (((m : ℝ) / a : ℝ) : ℂ),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_pwKernelLp ha m, isPaleyWienerOn_ae_fourier hfpw] with ξ hker hvan
  simp only [RCLike.inner_apply']
  rw [hker]
  by_cases hξ : ξ ∈ Icc 0 a
  · simp only [Set.indicator_of_mem hξ, map_mul, map_inv₀, map_zpow₀, map_neg, map_one,
      Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_ofNat]
    have harg : -2 * (Real.pi : ℂ) * -Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / a : ℝ) : ℂ) * (ξ : ℂ) := by ring
    rw [harg]
    ring
  · rw [Set.indicator_of_notMem hξ, map_zero, zero_mul, hvan hξ, zero_mul, mul_zero]

/-- **Orthogonality and `L²` norm of the sinc-modulated kernels**:
`⟪pwKernelLp a ha m, pwKernelLp a ha n⟫_ℂ = if m = n then a⁻¹ else 0`. -/
theorem inner_pwKernelLp {a : ℝ} (ha : 0 < a) (m n : ℤ) :
    ⟪pwKernelLp a ha m, pwKernelLp a ha n⟫_ℂ = if m = n then (a⁻¹ : ℂ) else 0 := by
  rw [inner_pwKernelLp_eq_eval ha m (mem_paleyWienerSubmodule_pwKernelLp ha n),
    intervalPaleyWienerExt_pwKernelLp_real ha n ((m : ℝ) / a), pwKernel_eval_div ha n m]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte,
      show (-1 : ℂ) ^ m * (a⁻¹ : ℂ) * (-1 : ℂ) ^ m = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (a⁻¹ : ℂ)
        by ring,
      neg_one_zpow_self_mul m, one_mul]
  · simp [hmn]

/-- Norm of `pwKernelLp a ha m` in `L²(ℝ, ℂ)`: `‖pwKernelLp a ha m‖ = √(a⁻¹)`. -/
theorem norm_pwKernelLp {a : ℝ} (ha : 0 < a) (m : ℤ) :
    ‖pwKernelLp a ha m‖ = Real.sqrt a⁻¹ := by
  have hsq : ‖pwKernelLp a ha m‖ ^ 2 = a⁻¹ := by
    have hre : ‖pwKernelLp a ha m‖ ^ 2 = RCLike.re ⟪pwKernelLp a ha m, pwKernelLp a ha m⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (pwKernelLp a ha m)).symm
    rw [hre, inner_pwKernelLp ha m m]
    simp
  rw [← Real.sqrt_sq (norm_nonneg (pwKernelLp a ha m)), hsq]

private def pwNormalizedFamily (a : ℝ) (ha : 0 < a) (m : ℤ) :
    Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) a) :=
  ⟨(Real.sqrt a : ℂ) • pwKernelLp a ha m,
    Submodule.smul_mem _ _ (mem_paleyWienerSubmodule_pwKernelLp ha m)⟩

private lemma orthonormal_pwNormalizedFamily {a : ℝ} (ha : 0 < a) :
    Orthonormal ℂ (pwNormalizedFamily a ha) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [Submodule.coe_inner]
  change ⟪(Real.sqrt a : ℂ) • pwKernelLp a ha m, (Real.sqrt a : ℂ) • pwKernelLp a ha n⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_pwKernelLp ha m n]
  by_cases hmn : m = n
  · simp only [hmn, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  · simp [hmn]

private lemma orthogonal_span_pwNormalizedFamily_eq_bot {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℂ (Set.range (pwNormalizedFamily a ha)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  have hzero : ∀ m : ℤ,
      Lp.intervalPaleyWienerExt 0 a (g : Lp ℂ 2 (volume : Measure ℝ)) (((m : ℝ) / a : ℝ) : ℂ) =
        0 := fun m ↦ by
    have hin : ⟪pwNormalizedFamily a ha m, g⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span (Set.mem_range_self m))
    rw [Submodule.coe_inner] at hin
    change ⟪(Real.sqrt a : ℂ) • pwKernelLp a ha m, (g : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ = 0 at hin
    rw [inner_smul_left, Complex.conj_ofReal, inner_pwKernelLp_eq_eval ha m g.property] at hin
    have hsqrt_ne : (Real.sqrt a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ha)
    have hpow_ne : (-1 : ℂ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)
    have ha_inv_ne : (a⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
    simp only [mul_eq_zero, hsqrt_ne, hpow_ne, ha_inv_ne, false_or] at hin
    exact hin
  have hpw : Lp.IsPaleyWienerOn (Set.Icc 0 a) g.val := Lp.mem_paleyWienerSubmodule.mp g.property
  have hsum := hpw.hasSum_norm_sq_intervalPaleyWienerExt_div ha
  simp_rw [hzero, _root_.norm_zero, zero_pow two_ne_zero, mul_zero] at hsum
  have hnorm0 : ‖(g : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 = 0 := (hasSum_zero.unique hsum).symm
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- **Orthonormal Hilbert basis of `PW([0, a])` (`0 < a`)** formed by the normalized modulated
sinc kernels `m ↦ √a • pwKernelLp a ha m`. -/
def pwOrthonormalBasis (a : ℝ) (ha : 0 < a) :
    HilbertBasis ℤ ℂ (Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) a)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_pwNormalizedFamily ha)
    (orthogonal_span_pwNormalizedFamily_eq_bot ha)

@[simp]
theorem pwOrthonormalBasis_apply (a : ℝ) (ha : 0 < a) (m : ℤ) :
    ((pwOrthonormalBasis a ha m : Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) a)) :
      Lp ℂ 2 (volume : Measure ℝ)) = (Real.sqrt a : ℂ) • pwKernelLp a ha m := by
  change ((HilbertBasis.mkOfOrthogonalEqBot (orthonormal_pwNormalizedFamily ha)
    (orthogonal_span_pwNormalizedFamily_eq_bot ha) m :
      Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) a)) : Lp ℂ 2 (volume : Measure ℝ)) = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

/-- Coordinate representation in `pwOrthonormalBasis a ha`:
`(pwOrthonormalBasis a ha).repr f m = (-1)^m * (√a)⁻¹ * intervalPaleyWienerExt 0 a f (m / a)`. -/
theorem pwOrthonormalBasis_repr_apply (a : ℝ) (ha : 0 < a)
    (f : Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) a)) (m : ℤ) :
    (pwOrthonormalBasis a ha).repr f m =
      (-1 : ℂ) ^ m * (Real.sqrt a : ℂ)⁻¹ *
        Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ) := by
  rw [(pwOrthonormalBasis a ha).repr_apply_apply f m, Submodule.coe_inner,
    pwOrthonormalBasis_apply a ha m, inner_smul_left, Complex.conj_ofReal,
    inner_pwKernelLp_eq_eval ha m f.property]
  have hsqrt : (Real.sqrt a : ℂ) * (a⁻¹ : ℂ) = (Real.sqrt a : ℂ)⁻¹ := by
    have hsq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
    have hs : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ha)
    rw [← hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  calc (Real.sqrt a : ℂ) *
        ((-1 : ℂ) ^ m * (a⁻¹ : ℂ) * Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ))
      = (-1 : ℂ) ^ m * ((Real.sqrt a : ℂ) * (a⁻¹ : ℂ)) *
          Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ) := by ring
    _ = (-1 : ℂ) ^ m * (Real.sqrt a : ℂ)⁻¹ *
          Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ) := by rw [hsqrt]

/-- **Cardinal sampling expansion in `L²` on `PW([0, a])`** (`0 < a`):
`f = ∑' m : ℤ, ((-1)^m * intervalPaleyWienerExt 0 a f (m / a)) • pwKernelLp a ha m`. -/
theorem Lp.IsPaleyWienerOn.hasSum_pwKernelLp {a : ℝ} (ha : 0 < a)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWienerOn (Set.Icc 0 a) f) :
    HasSum (fun m : ℤ ↦
      ((-1 : ℂ) ^ m * Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ)) •
        pwKernelLp a ha m) f := by
  let fSub : Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) a) :=
    ⟨f, Lp.mem_paleyWienerSubmodule.mpr hf⟩
  have hrepr := (pwOrthonormalBasis a ha).hasSum_repr fSub
  have hmap := hrepr.mapL (Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) a)).subtypeL
  refine hmap.congr_fun fun m ↦ ?_
  simp only [Submodule.subtypeL_apply, SetLike.val_smul,
    pwOrthonormalBasis_repr_apply, pwOrthonormalBasis_apply]
  have hs : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ha)
  rw [smul_smul]
  dsimp only [fSub]
  congr 1
  calc (-1 : ℂ) ^ m * Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ)
      = (-1 : ℂ) ^ m * Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ) *
          ((Real.sqrt a : ℂ)⁻¹ * (Real.sqrt a : ℂ)) := by
        rw [inv_mul_cancel₀ hs, mul_one]
    _ = (-1 : ℂ) ^ m * (Real.sqrt a : ℂ)⁻¹ *
          Lp.intervalPaleyWienerExt 0 a f (((m : ℝ) / a : ℝ) : ℂ) * (Real.sqrt a : ℂ) := by ring

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness in `PW([0, 1])`: `pwKernelLp 1 zero_lt_one 0` has exact `L²` norm `1`. -/
theorem norm_pwKernelLp_one_zero : ‖pwKernelLp 1 zero_lt_one 0‖ = 1 := by
  rw [norm_pwKernelLp zero_lt_one 0, inv_one, Real.sqrt_one]

/-- Positive nonzero witness in `PW([0, 1])`. -/
theorem pwKernelLp_one_zero_ne_zero : pwKernelLp 1 zero_lt_one 0 ≠ 0 := by
  intro h0
  have h1 := norm_pwKernelLp_one_zero
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Exact squared `L²` norm of the imaginary shift of `pwKernelLp 1 zero_lt_one 0` on `[0, 1]`
for `w ≠ 0`: `‖intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w‖ ^ 2 =
(exp (4π w) - 1) / (4π w)`. -/
theorem norm_sq_intervalPaleyWienerShift_pwKernelLp_one_zero {w : ℝ} (hw : w ≠ 0) :
    ‖Lp.intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w‖ ^ 2 =
      (Real.exp (4 * Real.pi * w) - 1) / (4 * Real.pi * w) := by
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map _, lp_norm_sq_eq_integral_norm_sq]
  have hae : (fun ξ : ℝ ↦
      ‖(Lp.fourierTransformₗᵢ ℝ ℂ
        (Lp.intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w) : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[
      volume]
      (Set.Icc (0 : ℝ) 1).indicator (fun ξ : ℝ ↦ Real.exp (4 * Real.pi * w * ξ)) := by
    filter_upwards [Lp.coeFn_fourier_intervalPaleyWienerShift_indicator 0 1
        (pwKernelLp 1 zero_lt_one 0) w,
      coeFn_fourier_pwKernelLp zero_lt_one 0] with ξ h1 h2
    rw [h1]
    by_cases hξ : ξ ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h2, Set.indicator_of_mem hξ]
      simp only [zpow_zero, Complex.ofReal_one, inv_one, Int.cast_zero, zero_div,
        Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [norm_exp_two_pi_mul, ← exp_natCast_mul]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, norm_zero, sq, mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hc : 4 * Real.pi * w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.exp (4 * Real.pi * w * x) / (4 * Real.pi * w))
        (Real.exp (4 * Real.pi * w * ξ)) ξ := fun ξ _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (4 * Real.pi * w) * x) (4 * Real.pi * w) ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul (4 * Real.pi * w)
    simpa [mul_div_cancel_right₀ _ hc] using (hlin.exp).div_const (4 * Real.pi * w)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp [sub_div]

/-- Strict shift-growth witness on `[0, 1]` for `0 < w`:
`1 < ‖intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w‖ < Real.exp (2 * Real.pi * w)`. -/
theorem norm_lt_norm_intervalPaleyWienerShift_pwKernelLp_one_zero {w : ℝ} (hw : 0 < w) :
    1 < ‖Lp.intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w‖ ∧
      ‖Lp.intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w‖ <
        Real.exp (2 * Real.pi * w) := by
  have hc : 0 < 4 * Real.pi * w := by positivity
  have hsq := norm_sq_intervalPaleyWienerShift_pwKernelLp_one_zero hw.ne'
  have hlt1 : 1 < (Real.exp (4 * Real.pi * w) - 1) / (4 * Real.pi * w) := by
    rw [one_lt_div hc]; linarith [Real.add_one_lt_exp hc.ne']
  have hlt2 : (Real.exp (4 * Real.pi * w) - 1) / (4 * Real.pi * w) <
      (Real.exp (2 * Real.pi * w)) ^ 2 := by
    rw [div_lt_iff₀ hc]
    have hexp_neg : 1 - 4 * Real.pi * w < Real.exp (-(4 * Real.pi * w)) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hc.ne')]
    have hexp_sq : (Real.exp (2 * Real.pi * w)) ^ 2 = Real.exp (4 * Real.pi * w) := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    have hmul : Real.exp (4 * Real.pi * w) * (1 - 4 * Real.pi * w) <
        Real.exp (4 * Real.pi * w) * Real.exp (-(4 * Real.pi * w)) :=
      mul_lt_mul_of_pos_left hexp_neg (Real.exp_pos _)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    rw [hexp_sq]; linarith
  rw [← hsq] at hlt1 hlt2
  refine ⟨?_, ?_⟩
  · nlinarith [norm_nonneg (Lp.intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w)]
  · nlinarith [norm_nonneg (Lp.intervalPaleyWienerShift 0 1 (pwKernelLp 1 zero_lt_one 0) w),
      Real.exp_pos (2 * Real.pi * w)]

/-- Negative witness: the Gaussian `x ↦ exp (-π x²)` in `L²(ℝ, ℂ)` does not belong to
`PW([0, a])` for any `a : ℝ`. -/
theorem not_isPaleyWienerOn_Icc_gaussian (a : ℝ) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), ¬ Lp.IsPaleyWienerOn (Set.Icc 0 a) f := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))
  have hg_int : Integrable g volume := by
    refine (integrable_cexp_quadratic (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0).congr
      (.of_forall fun x ↦ ?_)
    simp [g]
  have hg_mem : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr ?_
    refine (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 * Real.pi)).congr
      (.of_forall fun x ↦ ?_)
    simp only [g, Complex.norm_exp, ← exp_natCast_mul]
    congr 1; rw [← Complex.ofReal_neg, Complex.ofReal_re]; push_cast; ring
  have hFg : 𝓕 g = fun ξ : ℝ ↦ Complex.exp (-(Real.pi * ξ ^ 2 : ℝ)) := by
    have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
    have h' : (fun x : ℝ ↦ Complex.exp (-↑Real.pi * 1 * (x : ℂ) ^ 2)) = g := by
      ext x; simp [g]
    rw [h'] at h; ext ξ
    simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow] using congrFun h ξ
  refine ⟨hg_mem.toLp g, fun hpw ↦ ?_⟩
  have hvan : ∀ᵐ ξ ∂volume, ξ ∉ Icc 0 a → 𝓕 g ξ = 0 := by
    filter_upwards [hg_int.coeFn_fourier_toLp hg_mem, isPaleyWienerOn_ae_fourier hpw] with
      ξ h1 h2 hnot
    exact h1.symm.trans (h2 hnot)
  rw [hFg] at hvan
  let R : ℝ := max a 0 + 1
  have hnull : volume (Ioi R) = 0 := by
    refine measure_mono_null (fun ξ (hξ : R < ξ) ↦ ?_) (ae_iff.mp hvan)
    change ¬ (ξ ∉ Icc 0 a → Complex.exp (-(Real.pi * ξ ^ 2 : ℝ)) = 0)
    push Not
    refine ⟨fun hm ↦ ?_, Complex.exp_ne_zero _⟩
    linarith [hm.2, le_max_left a 0]
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) ⟨R + 1, by simp⟩).ne' hnull

/-- The kernel `pwKernelLp 1 zero_lt_one 1` vanishes at every even integer `(2 : ℝ) * m`. -/
theorem subNyquist_pwKernelLp_one_one_eq_zero (m : ℤ) :
    Lp.intervalPaleyWienerExt 0 1 (pwKernelLp 1 zero_lt_one 1) (((2 : ℝ) * (m : ℝ) : ℝ) : ℂ) =
      0 := by
  rw [show (2 : ℝ) * (m : ℝ) = (((2 * m : ℤ) : ℝ) / 1 : ℝ) by push_cast; ring,
    intervalPaleyWienerExt_pwKernelLp_real zero_lt_one 1 _, pwKernel_eval_div zero_lt_one 1 (2 * m)]
  simp [show 2 * m ≠ 1 by omega]

/-- Negative sub-Nyquist witness: `pwKernelLp 1 zero_lt_one 1 ∈ PW([0, 1])` is nonzero of unit
norm, vanishes on the sub-Nyquist lattice `2ℤ`, and fails both the unweighted and step-weighted
Parseval sampling equalities on `2ℤ`. -/
theorem exists_mem_paleyWienerSubmodule_subNyquist_ne :
    ∃ f ∈ Lp.paleyWienerSubmodule (Set.Icc (0 : ℝ) 1), f ≠ 0 ∧
      (∀ m : ℤ, Lp.intervalPaleyWienerExt 0 1 f (((2 : ℝ) * (m : ℝ) : ℝ) : ℂ) = 0) ∧
      (∑' m : ℤ, ‖Lp.intervalPaleyWienerExt 0 1 f (((2 : ℝ) * (m : ℝ) : ℝ) : ℂ)‖ ^ 2) ≠
        ‖f‖ ^ 2 ∧
      (∑' m : ℤ, (2 : ℝ) * ‖Lp.intervalPaleyWienerExt 0 1 f (((2 : ℝ) * (m : ℝ) : ℝ) : ℂ)‖ ^ 2) ≠
        ‖f‖ ^ 2 := by
  refine ⟨pwKernelLp 1 zero_lt_one 1, mem_paleyWienerSubmodule_pwKernelLp zero_lt_one 1, ?_,
    subNyquist_pwKernelLp_one_one_eq_zero, ?_, ?_⟩
  · intro h0
    have hnorm := norm_pwKernelLp zero_lt_one 1
    rw [h0, norm_zero, inv_one, Real.sqrt_one] at hnorm
    exact zero_ne_one hnorm
  · simp_rw [subNyquist_pwKernelLp_one_one_eq_zero]
    simp [norm_pwKernelLp zero_lt_one 1]
  · simp_rw [subNyquist_pwKernelLp_one_one_eq_zero]
    simp [norm_pwKernelLp zero_lt_one 1]

end MeasureTheory
