module

public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.Fourier.IntegrableUniqueness

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution

/-!
# `L^p` Paley–Wiener Spaces of Tempered Distributions and Sampling Sets

For a bandwidth parameter $B \in \mathbb{R}$ and exponent $p \in [1, \infty]$, a complex-valued
tempered distribution $f \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ belongs to the *$L^p$
Paley–Wiener space* $\mathrm{PW}_B^p$ (`MeasureTheory.IsPaleyWienerLp B p f`) if there exists
$F \in L^p(\mathbb{R}, \mathbb{C})$ vanishing almost everywhere on $\{\xi : |\xi| > B\}$ such
that
$$f(\varphi) = \int_{\mathbb{R}} (\mathcal{F}\varphi)(\xi)\,F(\xi)\,\mathrm{d}\xi
  \qquad (\forall \varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})).$$
When $1 \le p$, compact support on $[-B, B]$ implies $F \in L^1(\mathbb{R}, \mathbb{C})$, so
$f$ is represented by the entire function of exponential type $2\pi B$
$$\mathrm{paleyWienerRep}_{B,p}(f)(z)
  = \int_{-B}^B F(\xi)\,e^{-2\pi i \xi z}\,\mathrm{d}\xi,$$
which is independent of the spectral representative $F$ by $L^1$ Fourier uniqueness, vanishes at
infinity on $\mathbb{R}$ by the Riemann–Lebesgue lemma, and satisfies
$|f(z)| \le C\,e^{2\pi B |\mathrm{Im}\, z|}$.

## Main declarations

* `MeasureTheory.IsPaleyWienerLp`, `MeasureTheory.IsPaleyWienerLp.mono`,
  `MeasureTheory.IsPaleyWienerLp.mono_exponent`, `MeasureTheory.IsPaleyWienerLp.eq_zero_of_lt_zero`:
  `L^p` Paley–Wiener spaces, bandwidth monotonicity, exponent inclusion $\mathrm{PW}_B^q
  \subseteq \mathrm{PW}_B^p$ for $1 \le p \le q$, and negative-bandwidth triviality.
* `MeasureTheory.paleyWienerRep`, `MeasureTheory.paleyWienerRep_eq_integral`,
  `MeasureTheory.paleyWienerRep_eq_of_isPaleyWienerLp`,
  `MeasureTheory.differentiable_paleyWienerRep`, `MeasureTheory.norm_paleyWienerRep_le`,
  `MeasureTheory.toTemperedDistribution_paleyWienerRep_eq`,
  `MeasureTheory.paleyWienerRep_eq_zero_iff`, `MeasureTheory.tendsto_paleyWienerRep_cocompact`:
  canonical entire representative, spectral uniqueness, exponential-type bound, Schwartz pairing,
  zero characterization, and Riemann–Lebesgue decay at infinity.
* `MeasureTheory.exists_isPaleyWienerLp_translate`, `MeasureTheory.exists_isPaleyWienerLp_dilate`,
  `MeasureTheory.exists_isPaleyWienerLp_sinc_shift`, `MeasureTheory.exists_isPaleyWienerLp_mul`:
  stability of $\mathrm{PW}_B^p$ under translation, dilation, `Real.sinc` windows, and
  pointwise multiplication.
* `MeasureTheory.IsPaleyWienerUniquenessSet`, `MeasureTheory.IsPaleyWienerSamplingSet`,
  `MeasureTheory.IsPaleyWienerSamplingSet.isPaleyWienerUniquenessSet`: uniqueness sets in
  $\mathrm{PW}_B^p$, $L^\infty$ sampling sets in $\mathrm{PW}_B^1$, and the implication from
  $\mathrm{PW}_B^1$ sampling to $\mathrm{PW}_B^p$ uniqueness ($1 \le p$).
* `MeasureTheory.exists_nonzero_isPaleyWienerLp`, `MeasureTheory.isPaleyWienerSamplingSet_univ`,
  `MeasureTheory.not_isPaleyWienerSamplingSet_empty`: non-vacuity and sharpness witnesses.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform SchwartzMap Convolution Topology

namespace MeasureTheory

section Helpers

private lemma lt_abs_of_not_mem_Icc {B ξ : ℝ} (hξ : ξ ∉ Icc (-B) B) : B < |ξ| := by
  by_cases hB : 0 ≤ B
  · rw [mem_Icc, ← abs_le] at hξ
    exact lt_of_not_ge hξ
  · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)

private lemma norm_exp_neg_two_pi_I_mul (ξ : ℝ) (z : ℂ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)‖ =
      Real.exp (2 * Real.pi * ξ * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_neg_two_pi_I_mul_le {B : ℝ} {ξ : ℝ} (hξ : ξ ∈ Icc (-B) B) (z : ℂ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)‖ ≤
      Real.exp (2 * Real.pi * B * |z.im|) := by
  rw [norm_exp_neg_two_pi_I_mul]
  refine Real.exp_le_exp.mpr ?_
  have habs : |ξ| ≤ B := abs_le.mpr hξ
  have h1 : 2 * Real.pi * ξ * z.im ≤ |2 * Real.pi * ξ * z.im| := le_abs_self _
  have h2 : |2 * Real.pi * ξ * z.im| = 2 * Real.pi * |ξ| * |z.im| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  calc 2 * Real.pi * ξ * z.im ≤ 2 * Real.pi * |ξ| * |z.im| := h2 ▸ h1
    _ ≤ 2 * Real.pi * B * |z.im| := by gcongr

private lemma integrable_of_memLp_of_ae_eq_zero_gt {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : ℝ → ℂ} (hFp : MemLp F p volume) (hsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) :
    Integrable F volume := by
  have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hintOn : IntegrableOn F (Icc (-B) B) volume :=
    (hFp.restrict (Icc (-B) B)).integrable hp
  refine (hintOn.integrable_indicator measurableSet_Icc).congr ?_
  filter_upwards [hsupp] with ξ hξ
  by_cases hmem : ξ ∈ Icc (-B) B
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]
    exact (hξ (lt_abs_of_not_mem_Icc hmem)).symm

private lemma integral_fourier_mul_eq_flip {F : ℝ → ℂ} (hF : Integrable F volume)
    (φ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, (𝓕 φ x) * F x = ∫ x : ℝ, φ x * (𝓕 F x) := by
  have hL : Continuous fun p : ℝ × ℝ ↦ (innerₗ ℝ) p.1 p.2 := by
    simp only [innerₗ_apply_apply]
    fun_prop
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hF
  rw [flip_innerₗ] at h
  simp only [smul_eq_mul] at h
  exact h

private lemma fourier_apply_eq_integral_Icc {B : ℝ} {F : ℝ → ℂ}
    (hsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) (x : ℝ) :
    𝓕 F x =
      ∫ ξ in Icc (-B) B, F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  rw [Real.fourier_eq, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with ξ hξ
  by_cases hmem : ξ ∈ Icc (-B) B
  · simp only [Set.indicator_of_mem hmem, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · rw [Set.indicator_of_notMem hmem, hξ (lt_abs_of_not_mem_Icc hmem), smul_zero]

private lemma integrable_mul_exp_neg_two_pi_I {B : ℝ} {F : ℝ → ℂ}
    (hF : IntegrableOn F (Icc (-B) B) volume) (z : ℂ) :
    Integrable (fun ξ : ℝ ↦ F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z))
      (volume.restrict (Icc (-B) B)) := by
  refine (hF.norm.const_mul (Real.exp (2 * Real.pi * B * |z.im|))).mono'
    (hF.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [norm_mul, mul_comm (Real.exp _)]
  gcongr
  exact norm_exp_neg_two_pi_I_mul_le hξ z

private lemma differentiable_integral_Icc_mul_exp (B : ℝ) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Icc (-B) B) volume) :
    Differentiable ℂ fun z : ℂ ↦
      ∫ ξ in Icc (-B) B, F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
  by_cases hB : 0 ≤ B
  · intro z₀
    set μ : Measure ℝ := volume.restrict (Icc (-B) B)
    set Φ : ℂ → ℝ → ℂ := fun z ξ ↦ F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)
    set Φ' : ℂ → ℝ → ℂ := fun z ξ ↦
      F ξ * (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z) *
        (-2 * Real.pi * Complex.I * (ξ : ℂ)))
    have hΦ_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (Φ z) μ :=
      Filter.Eventually.of_forall fun z ↦
        (integrable_mul_exp_neg_two_pi_I hF z).aestronglyMeasurable
    have hΦ_int : Integrable (Φ z₀) μ := integrable_mul_exp_neg_two_pi_I hF z₀
    have hΦ'_meas : AEStronglyMeasurable (Φ' z₀) μ :=
      hF.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
    let C : ℝ := 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖z₀‖ + 1))
    have h_bound : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖Φ' z ξ‖ ≤ C * ‖F ξ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ z hz
      have hξ_le : |ξ| ≤ B := abs_le.mpr hξ
      have hzim : |z.im| ≤ ‖z₀‖ + 1 := by
        have hd : dist z z₀ < 1 := Metric.mem_ball.mp hz
        calc |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
          _ = dist z 0 := (dist_zero_right z).symm
          _ ≤ dist z z₀ + dist z₀ 0 := dist_triangle z z₀ 0
          _ ≤ ‖z₀‖ + 1 := by rw [dist_zero_right]; linarith
      have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)‖ ≤
          Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) :=
        (norm_exp_neg_two_pi_I_mul_le hξ z).trans (Real.exp_le_exp.mpr (by gcongr))
      have hcoeff : ‖(-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))‖ ≤ 2 * Real.pi * B := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        gcongr
      dsimp only [Φ', C]
      rw [norm_mul, norm_mul]
      calc ‖F ξ‖ * (‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)‖ *
              ‖-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖)
          ≤ ‖F ξ‖ * (Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) * (2 * Real.pi * B)) := by
            gcongr
        _ = 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) * ‖F ξ‖ := by ring
    have h_diff : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (Φ · ξ) (Φ' z ξ) z := by
      refine Filter.Eventually.of_forall fun ξ z _ ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ -2 * Real.pi * Complex.I * (ξ : ℂ) * w)
          (-2 * Real.pi * Complex.I * (ξ : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
      exact (hlin.cexp).const_mul (F ξ)
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      hΦ_meas hΦ_int hΦ'_meas h_bound (hF.norm.const_mul C) h_diff).2).differentiableAt
  · have hempty : Icc (-B) B = ∅ := Icc_eq_empty (by linarith)
    have hzero : (fun z : ℂ ↦ ∫ ξ in Icc (-B) B,
        F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)) = 0 := by
      ext z; simp [hempty]
    rw [hzero]
    exact differentiable_const 0

private def temperedDistributionOfIntegrable (F : ℝ → ℂ) (hF : Integrable F volume) :
    TemperedDistribution ℝ ℂ :=
  𝓕 ((hF.toL1 F : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))

private lemma temperedDistributionOfIntegrable_apply {F : ℝ → ℂ} (hF : Integrable F volume)
    (φ : 𝓢(ℝ, ℂ)) :
    temperedDistributionOfIntegrable F hF φ = ∫ x : ℝ, (𝓕 φ x) * F x := by
  dsimp only [temperedDistributionOfIntegrable]
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hF.coeFn_toL1.mono fun x hx ↦ ?_)
  simp only [hx, smul_eq_mul]

end Helpers

/-! ### 1. `L^p` Paley–Wiener Spaces on `TemperedDistribution ℝ ℂ` -/

/-- A tempered distribution `f : TemperedDistribution ℝ ℂ` belongs to the `L^p` Paley–Wiener space
`PW_B^p` if there exists `F ∈ L^p(ℝ, ℂ)` vanishing almost everywhere on `{ξ : ℝ | B < |ξ|}` such
that `f φ = ∫ x : ℝ, (𝓕 φ x) * F x` for every Schwartz test function `φ : 𝓢(ℝ, ℂ)`. -/
def IsPaleyWienerLp (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) : Prop :=
  ∃ F : ℝ → ℂ, MemLp F p volume ∧ (∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) ∧
    ∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ x : ℝ, (𝓕 φ x) * F x

/-- Definitional unfolding of `MeasureTheory.IsPaleyWienerLp`. -/
theorem isPaleyWienerLp_def (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) :
    IsPaleyWienerLp B p f =
      (∃ F : ℝ → ℂ, MemLp F p volume ∧ (∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) ∧
        ∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ x : ℝ, (𝓕 φ x) * F x) := rfl

/-- Characterization of `MeasureTheory.IsPaleyWienerLp`. -/
@[grind =]
theorem isPaleyWienerLp_iff {B : ℝ} {p : ℝ≥0∞} {f : TemperedDistribution ℝ ℂ} :
    IsPaleyWienerLp B p f ↔
      ∃ F : ℝ → ℂ, MemLp F p volume ∧ (∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) ∧
        ∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ x : ℝ, (𝓕 φ x) * F x := Iff.rfl

/-- The zero tempered distribution lies in `PW_B^p` for every `B` and `p`. -/
theorem isPaleyWienerLp_zero (B : ℝ) (p : ℝ≥0∞) :
    IsPaleyWienerLp B p (0 : TemperedDistribution ℝ ℂ) :=
  ⟨0, MemLp.zero, .of_forall fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- `IsPaleyWienerLp` is closed under negation. -/
theorem IsPaleyWienerLp.neg {B : ℝ} {p : ℝ≥0∞} {f : TemperedDistribution ℝ ℂ}
    (hf : IsPaleyWienerLp B p f) : IsPaleyWienerLp B p (-f) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  refine ⟨-F, hFp.neg, ?_, fun φ ↦ ?_⟩
  · filter_upwards [hFsupp] with ξ h1 hlt
    simp [h1 hlt]
  · simp only [neg_apply, hFf φ, Pi.neg_apply, mul_neg, integral_neg]

/-- `IsPaleyWienerLp` is closed under scalar multiplication. -/
theorem IsPaleyWienerLp.smul {B : ℝ} {p : ℝ≥0∞} (c : ℂ) {f : TemperedDistribution ℝ ℂ}
    (hf : IsPaleyWienerLp B p f) : IsPaleyWienerLp B p (c • f) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  refine ⟨c • F, hFp.const_smul c, ?_, fun φ ↦ ?_⟩
  · filter_upwards [hFsupp] with ξ h1 hlt
    simp [h1 hlt]
  · simp only [smul_apply, hFf φ, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring

/-- `IsPaleyWienerLp` is closed under addition for `1 ≤ p`. -/
theorem IsPaleyWienerLp.add {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : TemperedDistribution ℝ ℂ}
    (hf : IsPaleyWienerLp B p f) (hg : IsPaleyWienerLp B p g) :
    IsPaleyWienerLp B p (f + g) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  obtain ⟨G, hGp, hGsupp, hGg⟩ := hg
  have hF1 : Integrable F volume := integrable_of_memLp_of_ae_eq_zero_gt hp hFp hFsupp
  have hG1 : Integrable G volume := integrable_of_memLp_of_ae_eq_zero_gt hp hGp hGsupp
  refine ⟨F + G, hFp.add hGp, ?_, fun φ ↦ ?_⟩
  · filter_upwards [hFsupp, hGsupp] with ξ h1 h2 hlt
    simp [h1 hlt, h2 hlt]
  · have hφF : Integrable (fun x : ℝ ↦ 𝓕 φ x * F x) volume := by
      have h1 := hF1.smul_of_top_left ((𝓕 φ).memLp ⊤ ENNReal.top_ne_zero)
      exact h1.congr (.of_forall fun x ↦ mul_comm _ _)
    have hφG : Integrable (fun x : ℝ ↦ 𝓕 φ x * G x) volume := by
      have h1 := hG1.smul_of_top_left ((𝓕 φ).memLp ⊤ ENNReal.top_ne_zero)
      exact h1.congr (.of_forall fun x ↦ mul_comm _ _)
    simp only [add_apply, hFf φ, hGg φ, Pi.add_apply, mul_add]
    exact (integral_add hφF hφG).symm

/-- `IsPaleyWienerLp` is closed under subtraction for `1 ≤ p`. -/
theorem IsPaleyWienerLp.sub {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : TemperedDistribution ℝ ℂ}
    (hf : IsPaleyWienerLp B p f) (hg : IsPaleyWienerLp B p g) :
    IsPaleyWienerLp B p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hp hg.neg

/-- `IsPaleyWienerLp` is monotone in the bandwidth parameter `B`. -/
theorem IsPaleyWienerLp.mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {p : ℝ≥0∞}
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B₁ p f) :
    IsPaleyWienerLp B₂ p f := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  exact ⟨F, hFp, hFsupp.mono fun _ hξ hlt ↦ hξ (lt_of_le_of_lt hB hlt), hFf⟩

/-- Exponent inclusion `PW_B^q ⊆ PW_B^p` for `0 < B` and `1 ≤ p ≤ q`: on the compact interval
`[-B, B]`, `L^q` embeds into `L^p`. -/
theorem IsPaleyWienerLp.mono_exponent {B : ℝ} (_hB : 0 < B) {p q : ℝ≥0∞}
    (_hp : 1 ≤ p) (hpq : p ≤ q) {f : TemperedDistribution ℝ ℂ}
    (hf : IsPaleyWienerLp B q f) : IsPaleyWienerLp B p f := by
  obtain ⟨F, hFq, hFsupp, hFf⟩ := hf
  have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let F' : ℝ → ℂ := (Icc (-B) B).indicator F
  have hF'p : MemLp F' p volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      ((hFq.restrict (Icc (-B) B)).mono_exponent hpq)
  have hae : F' =ᵐ[volume] F := by
    filter_upwards [hFsupp] with ξ hξ
    dsimp only [F']
    by_cases hmem : ξ ∈ Icc (-B) B
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      exact (hξ (lt_abs_of_not_mem_Icc hmem)).symm
  refine ⟨F', hF'p, ?_, fun φ ↦ ?_⟩
  · filter_upwards [hFsupp, hae] with ξ h1 h2 hlt
    rw [h2, h1 hlt]
  · rw [hFf φ]
    refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]

/-- Any `f ∈ PW_B^p` (`1 ≤ p`) with negative bandwidth `B < 0` is zero. -/
theorem IsPaleyWienerLp.eq_zero_of_lt_zero {B : ℝ} (hB : B < 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) : f = 0 := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  have hF1 : Integrable F volume := integrable_of_memLp_of_ae_eq_zero_gt hp hFp hFsupp
  have hzero : F =ᵐ[volume] 0 := by
    filter_upwards [hFsupp] with ξ hξ
    exact hξ (lt_of_lt_of_le hB (abs_nonneg ξ))
  ext φ
  rw [hFf φ, zero_apply]
  refine (integral_congr_ae (hzero.mono fun x hx ↦ by simp [hx])).trans
    (integral_zero (μ := volume) (G := ℂ))

/-! ### 2. Canonical Entire Representative and Exponential-Type Bounds -/

/-- Canonical entire representative of `f ∈ PW_B^p`, defined for `z : ℂ` by
`∫ ξ in Set.Icc (-B) B, F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)`
where `F` is a spectral witness for `IsPaleyWienerLp B p f` (and `0` outside `PW_B^p`). -/
def paleyWienerRep (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : IsPaleyWienerLp B p f then
    ∫ ξ in Set.Icc (-B) B,
      (Classical.choose h) ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)
  else 0

/-- Definitional unfolding of `MeasureTheory.paleyWienerRep`. -/
theorem paleyWienerRep_def (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) (z : ℂ) :
    paleyWienerRep B p f z = by
      classical
      exact if h : IsPaleyWienerLp B p f then
        ∫ ξ in Set.Icc (-B) B,
          (Classical.choose h) ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)
      else 0 := rfl

/-- When `1 ≤ p`, `paleyWienerRep B p f z` agrees with the Fourier–Laplace integral over `[-B, B]`
for *any* valid spectral representative `F` of `f ∈ PW_B^p`. -/
theorem paleyWienerRep_eq_integral {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TemperedDistribution ℝ ℂ} {F : ℝ → ℂ}
    (hFp : MemLp F p volume) (hsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0)
    (hf : ∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ x : ℝ, (𝓕 φ x) * F x) (z : ℂ) :
    paleyWienerRep B p f z =
      ∫ ξ in Icc (-B) B, F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
  classical
  have hex : IsPaleyWienerLp B p f := ⟨F, hFp, hsupp, hf⟩
  rw [paleyWienerRep_def]
  simp only [hex, ↓reduceDIte]
  set F₀ : ℝ → ℂ := Classical.choose hex
  obtain ⟨hF₀p, hF₀supp, hF₀f⟩ := Classical.choose_spec hex
  have hF₀1 : Integrable F₀ volume := integrable_of_memLp_of_ae_eq_zero_gt hp hF₀p hF₀supp
  have hF1 : Integrable F volume := integrable_of_memLp_of_ae_eq_zero_gt hp hFp hsupp
  have hpair : ∀ φ : 𝓢(ℝ, ℂ), ∫ x : ℝ, φ x * (𝓕 F₀ x) = ∫ x : ℝ, φ x * (𝓕 F x) := fun φ ↦ by
    rw [← integral_fourier_mul_eq_flip hF₀1 φ, ← hF₀f φ, hf φ, integral_fourier_mul_eq_flip hF1 φ]
  have hsubF : 𝓕 (F₀ - F) = 0 := by
    ext x
    have hae0 : 𝓕 (F₀ - F) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hF₀1.sub hF1).continuous_fourier.locallyIntegrable fun ψ hψc hψ ↦ ?_
      have h1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψ.comp_left rfl
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
      have hp' := hpair (h1.toSchwartzMap h2)
      have hsub_int : ∫ ξ : ℝ, ψ ξ • 𝓕 (F₀ - F) ξ =
          (∫ ξ : ℝ, ψ ξ • 𝓕 F₀ ξ) - (∫ ξ : ℝ, ψ ξ • 𝓕 F ξ) := by
        have hcs0 : HasCompactSupport (fun ξ : ℝ ↦ ψ ξ • 𝓕 F₀ ξ) := hψ.smul_right
        have hcs1 : HasCompactSupport (fun ξ : ℝ ↦ ψ ξ • 𝓕 F ξ) := hψ.smul_right
        have hF0_int : Integrable (fun ξ : ℝ ↦ ψ ξ • 𝓕 F₀ ξ) volume :=
          (hψc.continuous.smul hF₀1.continuous_fourier).integrable_of_hasCompactSupport hcs0
        have hF_int : Integrable (fun ξ : ℝ ↦ ψ ξ • 𝓕 F ξ) volume :=
          (hψc.continuous.smul hF1.continuous_fourier).integrable_of_hasCompactSupport hcs1
        rw [← integral_sub hF0_int hF_int]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [hF₀1.fourier_sub hF1, Pi.sub_apply, smul_sub]
      rw [hsub_int]
      have hp'' : (∫ ξ : ℝ, ψ ξ • 𝓕 F₀ ξ) = ∫ ξ : ℝ, ψ ξ • 𝓕 F ξ := by
        simpa [Complex.real_smul, HasCompactSupport.toSchwartzMap_toFun] using hp'
      exact sub_eq_zero.mpr hp''
    exact congrFun
      (((hF₀1.sub hF1).continuous_fourier.ae_eq_iff_eq volume continuous_const).mp hae0) x
  have heqF : 𝓕 F₀ = 𝓕 F := sub_eq_zero.mp ((hF₀1.fourier_sub hF1) ▸ hsubF)
  have hae : F₀ =ᵐ[volume] F := hF₀1.ae_eq_of_fourier_eq hF1 heqF
  refine setIntegral_congr_ae measurableSet_Icc (hae.mono fun ξ hξ _ ↦ ?_)
  rw [hξ]

/-- Independence of `paleyWienerRep B p f` from the exponent `p` when `1 ≤ p₁` and `1 ≤ p₂`. -/
theorem paleyWienerRep_eq_of_isPaleyWienerLp {B : ℝ} {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) {f : TemperedDistribution ℝ ℂ}
    (hf₁ : IsPaleyWienerLp B p₁ f) (hf₂ : IsPaleyWienerLp B p₂ f) (z : ℂ) :
    paleyWienerRep B p₁ f z = paleyWienerRep B p₂ f z := by
  obtain ⟨F₁, hF₁p, hF₁supp, hF₁f⟩ := hf₁
  obtain ⟨F₂, hF₂p, hF₂supp, hF₂f⟩ := hf₂
  rw [paleyWienerRep_eq_integral hp₁ hF₁p hF₁supp hF₁f z,
    paleyWienerRep_eq_integral hp₂ hF₂p hF₂supp hF₂f z]
  have hF₁1 : Integrable F₁ volume := integrable_of_memLp_of_ae_eq_zero_gt hp₁ hF₁p hF₁supp
  have hF₂1 : Integrable F₂ volume := integrable_of_memLp_of_ae_eq_zero_gt hp₂ hF₂p hF₂supp
  have hpair : ∀ φ : 𝓢(ℝ, ℂ),
      ∫ x : ℝ, φ x * (𝓕 F₁ x) = ∫ x : ℝ, φ x * (𝓕 F₂ x) := fun φ ↦ by
    rw [← integral_fourier_mul_eq_flip hF₁1 φ, ← hF₁f φ, hF₂f φ,
      integral_fourier_mul_eq_flip hF₂1 φ]
  have hsubF : 𝓕 (F₁ - F₂) = 0 := by
    ext x
    have hae0 : 𝓕 (F₁ - F₂) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hF₁1.sub hF₂1).continuous_fourier.locallyIntegrable fun ψ hψc hψ ↦ ?_
      have h1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψ.comp_left rfl
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
      have hp' := hpair (h1.toSchwartzMap h2)
      have hsub_int : ∫ ξ : ℝ, ψ ξ • 𝓕 (F₁ - F₂) ξ =
          (∫ ξ : ℝ, ψ ξ • 𝓕 F₁ ξ) - (∫ ξ : ℝ, ψ ξ • 𝓕 F₂ ξ) := by
        have hcs1 : HasCompactSupport (fun ξ : ℝ ↦ ψ ξ • 𝓕 F₁ ξ) := hψ.smul_right
        have hcs2 : HasCompactSupport (fun ξ : ℝ ↦ ψ ξ • 𝓕 F₂ ξ) := hψ.smul_right
        have hF1_int : Integrable (fun ξ : ℝ ↦ ψ ξ • 𝓕 F₁ ξ) volume :=
          (hψc.continuous.smul hF₁1.continuous_fourier).integrable_of_hasCompactSupport hcs1
        have hF2_int : Integrable (fun ξ : ℝ ↦ ψ ξ • 𝓕 F₂ ξ) volume :=
          (hψc.continuous.smul hF₂1.continuous_fourier).integrable_of_hasCompactSupport hcs2
        rw [← integral_sub hF1_int hF2_int]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [hF₁1.fourier_sub hF₂1, Pi.sub_apply, smul_sub]
      rw [hsub_int]
      have hp'' : (∫ ξ : ℝ, ψ ξ • 𝓕 F₁ ξ) = ∫ ξ : ℝ, ψ ξ • 𝓕 F₂ ξ := by
        simpa [Complex.real_smul, HasCompactSupport.toSchwartzMap_toFun] using hp'
      exact sub_eq_zero.mpr hp''
    exact congrFun
      (((hF₁1.sub hF₂1).continuous_fourier.ae_eq_iff_eq volume continuous_const).mp hae0) x
  have heqF : 𝓕 F₁ = 𝓕 F₂ := sub_eq_zero.mp ((hF₁1.fourier_sub hF₂1) ▸ hsubF)
  have hae : F₁ =ᵐ[volume] F₂ := hF₁1.ae_eq_of_fourier_eq hF₂1 heqF
  refine setIntegral_congr_ae measurableSet_Icc (hae.mono fun ξ hξ _ ↦ ?_)
  rw [hξ]

/-- The canonical representative `paleyWienerRep B p f` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_paleyWienerRep (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) :
    Differentiable ℂ (paleyWienerRep B p f) := by
  classical
  by_cases h : IsPaleyWienerLp B p f
  · set F : ℝ → ℂ := Classical.choose h
    have hfn : paleyWienerRep B p f = fun z : ℂ ↦ ∫ ξ in Icc (-B) B,
        F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
      ext z; simp only [paleyWienerRep_def, h, ↓reduceDIte, F]
    rw [hfn]
    by_cases hint : IntegrableOn F (Icc (-B) B) volume
    · exact differentiable_integral_Icc_mul_exp B hint
    · have hzero : (fun z : ℂ ↦ ∫ ξ in Icc (-B) B,
          F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)) = 0 := by
        ext z
        refine integral_undef fun hprod ↦ hint ?_
        have hinv : Integrable (fun ξ : ℝ ↦
            (F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)) *
              Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z))
            (volume.restrict (Icc (-B) B)) := by
          refine (hprod.norm.const_mul (Real.exp (2 * Real.pi * B * |z.im|))).mono'
            (hprod.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
          rw [norm_mul, mul_comm (Real.exp _)]
          gcongr
          have hneg : -ξ ∈ Icc (-B) B := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
          simpa [Complex.ofReal_neg] using norm_exp_neg_two_pi_I_mul_le hneg z
        refine hinv.congr (.of_forall fun ξ ↦ ?_)
        have hexp1 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z) = 1 := by
          rw [← Complex.exp_add]; simp
        dsimp only
        rw [mul_assoc, hexp1, mul_one]
      rw [hzero]
      exact differentiable_const 0
  · have hfn : paleyWienerRep B p f = 0 := by
      ext z; simp only [paleyWienerRep_def, h, ↓reduceDIte, Pi.zero_apply]
    rw [hfn]
    exact differentiable_const 0

/-- Exponential-type bound `‖paleyWienerRep B p f z‖ ≤ C * exp (2π B |Im z|)` on `ℂ`. -/
theorem norm_paleyWienerRep_le (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, ‖paleyWienerRep B p f z‖ ≤ C * Real.exp (2 * Real.pi * B * |z.im|) := by
  classical
  by_cases h : IsPaleyWienerLp B p f
  · set F : ℝ → ℂ := Classical.choose h
    refine ⟨∫ ξ in Icc (-B) B, ‖F ξ‖, integral_nonneg fun _ ↦ norm_nonneg _, fun z ↦ ?_⟩
    have hrep : paleyWienerRep B p f z = ∫ ξ in Icc (-B) B,
        F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
      simp only [paleyWienerRep_def, h, ↓reduceDIte, F]
    rw [hrep]
    by_cases hint : IntegrableOn F (Icc (-B) B) volume
    · rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (integrable_mul_exp_neg_two_pi_I hint z).norm (hint.norm.mul_const _) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      rw [norm_mul]
      gcongr
      exact norm_exp_neg_two_pi_I_mul_le hξ z
    · have h0 : ∫ ξ in Icc (-B) B,
          F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z) = 0 := by
        refine integral_undef fun hprod ↦ hint ?_
        have hinv : Integrable (fun ξ : ℝ ↦
            (F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)) *
              Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z))
            (volume.restrict (Icc (-B) B)) := by
          refine (hprod.norm.const_mul (Real.exp (2 * Real.pi * B * |z.im|))).mono'
            (hprod.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
          rw [norm_mul, mul_comm (Real.exp _)]
          gcongr
          have hneg : -ξ ∈ Icc (-B) B := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
          simpa [Complex.ofReal_neg] using norm_exp_neg_two_pi_I_mul_le hneg z
        refine hinv.congr (.of_forall fun ξ ↦ ?_)
        have hexp1 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z) = 1 := by
          rw [← Complex.exp_add]; simp
        dsimp only
        rw [mul_assoc, hexp1, mul_one]
      rw [h0, norm_zero]
      exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.exp_pos _).le
  · refine ⟨0, le_rfl, fun z ↦ ?_⟩
    simp only [paleyWienerRep_def, h, ↓reduceDIte, norm_zero, zero_mul, le_rfl]

/-- Pairing identity: for `1 ≤ p` and `f ∈ PW_B^p`, the tempered distribution `f` acts on every
Schwartz function `φ : 𝓢(ℝ, ℂ)` by integration against the real restriction of `paleyWienerRep`. -/
theorem toTemperedDistribution_paleyWienerRep_eq {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (φ : 𝓢(ℝ, ℂ)) :
    f φ = ∫ x : ℝ, φ x * paleyWienerRep B p f (x : ℂ) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  have hF1 : Integrable F volume := integrable_of_memLp_of_ae_eq_zero_gt hp hFp hFsupp
  rw [hFf φ, integral_fourier_mul_eq_flip hF1 φ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [paleyWienerRep_eq_integral hp hFp hFsupp hFf (x : ℂ), fourier_apply_eq_integral_Icc hFsupp x]

/-- A tempered distribution `f ∈ PW_B^p` (`1 ≤ p`) vanishes iff its canonical entire representative
vanishes identically on `ℝ`. -/
theorem paleyWienerRep_eq_zero_iff {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) :
    f = 0 ↔ ∀ x : ℝ, paleyWienerRep B p f (x : ℂ) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · subst h0
    have hcont : Continuous fun x : ℝ ↦
        paleyWienerRep B p (0 : TemperedDistribution ℝ ℂ) (x : ℂ) :=
      (differentiable_paleyWienerRep B p 0).continuous.comp Complex.continuous_ofReal
    have hae : (fun x : ℝ ↦
        paleyWienerRep B p (0 : TemperedDistribution ℝ ℂ) (x : ℂ)) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable
        fun ψ hψc hψ ↦ ?_
      have h1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψ.comp_left rfl
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
      have hp' := toTemperedDistribution_paleyWienerRep_eq hp hf (h1.toSchwartzMap h2)
      simpa [Complex.real_smul, HasCompactSupport.toSchwartzMap_toFun] using hp'.symm
    intro x
    exact congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hae) x
  · ext φ
    rw [toTemperedDistribution_paleyWienerRep_eq hp hf φ, zero_apply]
    simp [h0]

/-- Riemann–Lebesgue decay at infinity: along `ℝ`, `paleyWienerRep B p f x → 0` as `|x| → ∞`. -/
theorem tendsto_paleyWienerRep_cocompact (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) :
    Tendsto (fun x : ℝ ↦ paleyWienerRep B p f (x : ℂ)) (cocompact ℝ) (𝓝 0) := by
  classical
  by_cases h : IsPaleyWienerLp B p f
  · set F : ℝ → ℂ := Classical.choose h
    set G : ℝ → ℂ := (Icc (-B) B).indicator F
    have heq : (fun x : ℝ ↦ paleyWienerRep B p f (x : ℂ)) = 𝓕 G := by
      ext x
      simp only [paleyWienerRep_def, h, ↓reduceDIte]
      rw [Real.fourier_eq, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      by_cases hmem : ξ ∈ Icc (-B) B
      · simp only [G, Set.indicator_of_mem hmem, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
        rw [mul_comm]
        congr 2
        push_cast
        ring
      · simp [G, Set.indicator_of_notMem hmem]
    rw [heq]
    exact Real.zero_at_infty_fourier G
  · have hfn : (fun x : ℝ ↦ paleyWienerRep B p f (x : ℂ)) = 0 := by
      ext x; simp only [paleyWienerRep_def, h, ↓reduceDIte, Pi.zero_apply]
    rw [hfn]
    exact tendsto_const_nhds

/-! ### 3. Algebraic, Symmetry, and Sinc-Window Operations on `PW_B^p` -/

/-- `paleyWienerRep` of `0` is identically `0` for `1 ≤ p`. -/
@[simp]
theorem paleyWienerRep_zero {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (z : ℂ) :
    paleyWienerRep B p (0 : TemperedDistribution ℝ ℂ) z = 0 := by
  simpa using paleyWienerRep_eq_integral hp (F := 0) MemLp.zero
    (.of_forall fun _ _ ↦ rfl) (fun _ ↦ by simp) z

/-- `paleyWienerRep` is homogeneous under scalar multiplication for `1 ≤ p`. -/
@[simp]
theorem paleyWienerRep_smul {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℂ)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (z : ℂ) :
    paleyWienerRep B p (c • f) z = c * paleyWienerRep B p f z := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  have hsmul : ∀ φ : 𝓢(ℝ, ℂ), (c • f) φ = ∫ x : ℝ, (𝓕 φ x) * (c • F) x := fun φ ↦ by
    simp only [smul_apply, hFf φ, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [paleyWienerRep_eq_integral hp (hFp.const_smul c)
      (hFsupp.mono fun _ hξ hlt ↦ by simp [hξ hlt]) hsmul z,
    paleyWienerRep_eq_integral hp hFp hFsupp hFf z, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp [mul_assoc]

/-- `paleyWienerRep` is additive for `1 ≤ p`. -/
@[simp]
theorem paleyWienerRep_add {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f)
    (hg : IsPaleyWienerLp B p g) (z : ℂ) :
    paleyWienerRep B p (f + g) z = paleyWienerRep B p f z + paleyWienerRep B p g z := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  obtain ⟨G, hGp, hGsupp, hGg⟩ := hg
  have hF1 : Integrable F volume := integrable_of_memLp_of_ae_eq_zero_gt hp hFp hFsupp
  have hG1 : Integrable G volume := integrable_of_memLp_of_ae_eq_zero_gt hp hGp hGsupp
  have hadd_f : ∀ φ : 𝓢(ℝ, ℂ), (f + g) φ = ∫ x : ℝ, (𝓕 φ x) * (F + G) x := fun φ ↦ by
    have hφF : Integrable (fun x : ℝ ↦ 𝓕 φ x * F x) volume := by
      have h1 := hF1.smul_of_top_left ((𝓕 φ).memLp ⊤ ENNReal.top_ne_zero)
      exact h1.congr (.of_forall fun x ↦ mul_comm _ _)
    have hφG : Integrable (fun x : ℝ ↦ 𝓕 φ x * G x) volume := by
      have h1 := hG1.smul_of_top_left ((𝓕 φ).memLp ⊤ ENNReal.top_ne_zero)
      exact h1.congr (.of_forall fun x ↦ mul_comm _ _)
    simp only [add_apply, hFf φ, hGg φ, Pi.add_apply, mul_add]
    exact (integral_add hφF hφG).symm
  rw [paleyWienerRep_eq_integral hp (hFp.add hGp)
      (by filter_upwards [hFsupp, hGsupp] with ξ h1 h2 hlt; simp [h1 hlt, h2 hlt]) hadd_f z,
    paleyWienerRep_eq_integral hp hFp hFsupp hFf z,
    paleyWienerRep_eq_integral hp hGp hGsupp hGg z]
  simp only [Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_exp_neg_two_pi_I hF1.integrableOn z)
    (integrable_mul_exp_neg_two_pi_I hG1.integrableOn z)

/-- `paleyWienerRep` preserves negation for `1 ≤ p`. -/
@[simp]
theorem paleyWienerRep_neg {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (z : ℂ) :
    paleyWienerRep B p (-f) z = -paleyWienerRep B p f z := by
  have h := paleyWienerRep_smul hp (-1) hf z
  simpa [neg_one_smul] using h

/-- `paleyWienerRep` preserves subtraction for `1 ≤ p`. -/
@[simp]
theorem paleyWienerRep_sub {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f)
    (hg : IsPaleyWienerLp B p g) (z : ℂ) :
    paleyWienerRep B p (f - g) z = paleyWienerRep B p f z - paleyWienerRep B p g z := by
  rw [sub_eq_add_neg, paleyWienerRep_add hp hf hg.neg z, paleyWienerRep_neg hp hg z,
    ← sub_eq_add_neg]

/-- Translation invariance of `PW_B^p` (`1 ≤ p`): shifting `z ↦ paleyWienerRep B p f (z + a)`
for `a : ℝ` remains in `PW_B^p`. -/
theorem exists_isPaleyWienerLp_translate {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (a : ℝ) :
    ∃ g : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B p g ∧
      ∀ z : ℂ, paleyWienerRep B p g z = paleyWienerRep B p f (z + (a : ℂ)) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  let m : ℝ → ℂ := fun ξ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ))
  have hm_norm : ∀ ξ : ℝ, ‖m ξ‖ = 1 := fun ξ ↦ by
    rw [norm_exp_neg_two_pi_I_mul, Complex.ofReal_im, mul_zero, Real.exp_zero]
  have hm_meas : AEStronglyMeasurable m volume := Continuous.aestronglyMeasurable (by fun_prop)
  let G : ℝ → ℂ := fun ξ ↦ m ξ * F ξ
  have hGp : MemLp G p volume :=
    hFp.mono (hm_meas.mul hFp.aestronglyMeasurable) (.of_forall fun ξ ↦ by
      rw [norm_mul, hm_norm, one_mul])
  have hGsupp : ∀ᵐ ξ ∂volume, B < |ξ| → G ξ = 0 :=
    hFsupp.mono fun ξ hξ hlt ↦ by simp [G, hξ hlt]
  have hG1 : Integrable G volume := integrable_of_memLp_of_ae_eq_zero_gt hp hGp hGsupp
  refine ⟨temperedDistributionOfIntegrable G hG1,
    ⟨G, hGp, hGsupp, temperedDistributionOfIntegrable_apply hG1⟩, fun z ↦ ?_⟩
  rw [paleyWienerRep_eq_integral hp hGp hGsupp (temperedDistributionOfIntegrable_apply hG1) z,
    paleyWienerRep_eq_integral hp hFp hFsupp hFf (z + (a : ℂ))]
  refine setIntegral_congr_ae measurableSet_Icc (.of_forall fun ξ _ ↦ ?_)
  dsimp only [G, m]
  rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Dilation covariance of `PW_B^1`: for `c ≠ 0`, `z ↦ paleyWienerRep B 1 f (c * z)` belongs to
`PW_{|c| * B}^1`. -/
theorem exists_isPaleyWienerLp_dilate {B : ℝ}
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B 1 f) {c : ℝ} (hc : c ≠ 0) :
    ∃ g : TemperedDistribution ℝ ℂ, IsPaleyWienerLp (|c| * B) 1 g ∧
      ∀ z : ℂ, paleyWienerRep (|c| * B) 1 g z = paleyWienerRep B 1 f ((c : ℂ) * z) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  have hF1 : Integrable F volume := memLp_one_iff_integrable.mp hFp
  let c_inv_r : ℝ := (|c|)⁻¹
  let G : ℝ → ℂ := fun η ↦ (c_inv_r : ℂ) * F (c⁻¹ * η)
  have hG1 : Integrable G volume :=
    (hF1.comp_mul_left' (inv_ne_zero hc)).const_mul (c_inv_r : ℂ)
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)
  have hGsupp : ∀ᵐ η ∂volume, |c| * B < |η| → G η = 0 := by
    filter_upwards [hqmp.ae hFsupp] with η hη hlt
    have hlt' : B < |c⁻¹ • η| := by
      rw [smul_eq_mul, abs_mul, abs_inv]
      exact (lt_inv_mul_iff₀ (abs_pos.mpr hc)).mpr hlt
    change (c_inv_r : ℂ) * F (c⁻¹ • η) = 0
    rw [hη hlt', mul_zero]
  refine ⟨temperedDistributionOfIntegrable G hG1,
    ⟨G, memLp_one_iff_integrable.mpr hG1, hGsupp, temperedDistributionOfIntegrable_apply hG1⟩,
    fun z ↦ ?_⟩
  rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hG1) hGsupp
      (temperedDistributionOfIntegrable_apply hG1) z,
    paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf ((c : ℂ) * z)]
  have hreal : ∀ x : ℝ,
      paleyWienerRep (|c| * B) 1 (temperedDistributionOfIntegrable G hG1) (x : ℂ) =
        paleyWienerRep B 1 f ((c * x : ℝ) : ℂ) := fun x ↦ by
    rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hG1) hGsupp
        (temperedDistributionOfIntegrable_apply hG1) (x : ℂ),
      paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf ((c * x : ℝ) : ℂ),
      ← fourier_apply_eq_integral_Icc hGsupp x, ← fourier_apply_eq_integral_Icc hFsupp (c * x)]
    have hcomp := TauCeti.fourier_comp_smul F c⁻¹ x
    simp only [Module.finrank_self, pow_one, smul_eq_mul, abs_inv, inv_inv] at hcomp
    have hFG : 𝓕 G x = (c_inv_r : ℂ) * 𝓕 (fun η : ℝ ↦ F (c⁻¹ * η)) x := by
      simp only [G, Real.fourier_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      ring
    rw [hFG, hcomp]
    have habs : ((|c| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hc).ne'
    dsimp only [c_inv_r]
    rw [Complex.real_smul, Complex.ofReal_inv]
    field_simp [habs]
  have hd1 : Differentiable ℂ fun w : ℂ ↦
      ∫ η in Icc (-(|c| * B)) (|c| * B),
        G η * Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * w) :=
    differentiable_integral_Icc_mul_exp (|c| * B) hG1.integrableOn
  have hd2 : Differentiable ℂ fun w : ℂ ↦
      ∫ ξ in Icc (-B) B,
        F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((c : ℂ) * w)) :=
    (differentiable_integral_Icc_mul_exp B hF1.integrableOn).comp (differentiable_id.const_mul _)
  refine congrFun (Differentiable.eq_of_ofReal_eq hd1 hd2 fun x ↦ ?_) z
  have hx := hreal x
  rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hG1) hGsupp
      (temperedDistributionOfIntegrable_apply hG1) (x : ℂ),
    paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf ((c * x : ℝ) : ℂ)] at hx
  simpa [Complex.ofReal_mul] using hx

/-- Shifted `Real.sinc` window: for `0 < δ` and `a : ℝ`, there exists `g ∈ PW_{δ / 2}^1` whose
canonical entire representative restricts on `ℝ` to `x ↦ (Real.sinc (Real.pi * δ * (x - a)) : ℂ)`
and satisfies `‖paleyWienerRep (δ / 2) 1 g (x : ℂ)‖ ≤ 1` for all `x : ℝ`. -/
theorem exists_isPaleyWienerLp_sinc_shift {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∃ g : TemperedDistribution ℝ ℂ, IsPaleyWienerLp (δ / 2) 1 g ∧
      (∀ x : ℝ, paleyWienerRep (δ / 2) 1 g (x : ℂ) =
        (Real.sinc (Real.pi * δ * (x - a)) : ℂ)) ∧
      (∀ z : ℂ, ‖paleyWienerRep (δ / 2) 1 g z‖ ≤ Real.exp (Real.pi * δ * |z.im|)) := by
  let b : ℝ := δ / 2
  have hb : 0 < b := half_pos hδ
  let δ_inv : ℝ := δ⁻¹
  let F : ℝ → ℂ := (Icc (-b) b).indicator fun ξ : ℝ ↦
    (δ_inv : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ))
  have hF1 : Integrable F volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝ ↦ (δ_inv : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)))
        (volume.restrict (Icc (-b) b)) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const))).aestronglyMeasurable
    have hon : IntegrableOn
        (fun ξ : ℝ ↦ (δ_inv : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)))
        (Icc (-b) b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := δ⁻¹)).mono' hmeas ?_
      filter_upwards with ξ
      dsimp only [δ_inv]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
      rw [hexp, mul_one]
    exact hon.integrable_indicator measurableSet_Icc
  have hFsupp : ∀ᵐ ξ ∂volume, b < |ξ| → F ξ = 0 := .of_forall fun ξ hlt ↦ by
    apply Set.indicator_of_notMem
    intro hmem
    exact not_le_of_gt hlt (abs_le.mpr hmem)
  refine ⟨temperedDistributionOfIntegrable F hF1,
    ⟨F, memLp_one_iff_integrable.mpr hF1, hFsupp, temperedDistributionOfIntegrable_apply hF1⟩,
    fun x ↦ ?_, fun z ↦ ?_⟩
  · rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hF1) hFsupp
      (temperedDistributionOfIntegrable_apply hF1) (x : ℂ)]
    have hcongr : EqOn
        (fun ξ : ℝ ↦ F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
        (fun ξ : ℝ ↦ (δ_inv : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((x - a : ℝ) : ℂ) * (ξ : ℂ)))
        (Icc (-b) b) := fun ξ hξ ↦ by
      simp only [F, Set.indicator_of_mem hξ, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
    rcases eq_or_ne (x - a) 0 with hxa | hxa
    · have hxa' : x = a := sub_eq_zero.mp hxa
      subst hxa'
      dsimp only [δ_inv, b]
      simp [Real.sinc_zero]
      field_simp [hδ.ne']
    · set u : ℝ := Real.pi * δ * (x - a)
      have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hδ.ne') hxa
      have hc : -2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hxa)
        · norm_num
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      let G : ℝ → ℂ := fun ξ ↦
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ) * (ξ : ℂ)) /
          (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ))
      have hG : ∀ ξ ∈ Set.uIcc (-b) b, HasDerivAt G
          (Complex.exp (-2 * Real.pi * Complex.I * ((x - a : ℝ) : ℂ) * (ξ : ℂ))) ξ := fun ξ _ ↦ by
        have hlin : HasDerivAt
            (fun s : ℝ ↦ -2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ) * (s : ℂ))
            (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ)) ξ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul
            (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ))
        have hderiv := (hlin.cexp).div_const
          (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ))
        have hsimp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ) * (ξ : ℂ)) *
            (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ)) /
            (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ)) =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ) * (ξ : ℂ)) :=
          mul_div_cancel_right₀ _ hc
        dsimp only [G]
        rwa [hsimp] at hderiv
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp only [G, δ_inv]
      rw [← sub_div, Real.sinc_of_ne_zero hu]
      have harg1 : -2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ) * (b : ℂ) =
          (-(u : ℂ)) * Complex.I := by
        dsimp only [u, b]; push_cast; ring
      have harg2 : -2 * (Real.pi : ℂ) * Complex.I * ((x - a : ℝ) : ℂ) * ((-b : ℝ) : ℂ) =
          (u : ℂ) * Complex.I := by
        dsimp only [u, b]; push_cast; ring
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg]
      rw [show (Complex.cos u + -Complex.sin u * Complex.I) -
          (Complex.cos u + Complex.sin u * Complex.I) = -2 * Complex.I * Complex.sin u by ring,
        ← Complex.ofReal_sin, Complex.ofReal_inv]
      dsimp only [u]
      push_cast
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hδ.ne', hxa]
  · rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hF1) hFsupp
      (temperedDistributionOfIntegrable_apply hF1) z]
    have hbd : ∀ ξ ∈ Icc (-b) b,
        ‖F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)‖ ≤
          δ⁻¹ * Real.exp (2 * Real.pi * b * |z.im|) := fun ξ hξ ↦ by
      rw [norm_mul]
      have hFξ : ‖F ξ‖ = δ⁻¹ := by
        simp only [F, δ_inv, Set.indicator_of_mem hξ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
        rw [hexp, mul_one]
      rw [hFξ]
      exact mul_le_mul_of_nonneg_left (norm_exp_neg_two_pi_I_mul_le hξ z) (inv_nonneg.mpr hδ.le)
    calc ‖∫ ξ in Icc (-b) b, F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)‖
        ≤ (δ⁻¹ * Real.exp (2 * Real.pi * b * |z.im|)) *
            (volume : Measure ℝ).real (Icc (-b) b) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const
            (isCompact_Icc (a := -b) (b := b)).measure_lt_top hbd
      _ = Real.exp (Real.pi * δ * |z.im|) := by
          rw [Real.volume_real_Icc_of_le (by linarith)]
          dsimp only [b]
          field_simp [hδ.ne']
          ring

/-- Pointwise multiplication in `PW_B^1`: if `f₁ ∈ PW_{B₁}^1` and `f₂ ∈ PW_{B₂}^1` with
`0 ≤ B₁` and `0 ≤ B₂`, then the pointwise product of their entire representatives belongs to
`PW_{B₁ + B₂}^1`. -/
theorem exists_isPaleyWienerLp_mul {B₁ B₂ : ℝ} (_hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂)
    {f₁ f₂ : TemperedDistribution ℝ ℂ}
    (hf₁ : IsPaleyWienerLp B₁ 1 f₁) (hf₂ : IsPaleyWienerLp B₂ 1 f₂) :
    ∃ g : TemperedDistribution ℝ ℂ, IsPaleyWienerLp (B₁ + B₂) 1 g ∧
      ∀ z : ℂ, paleyWienerRep (B₁ + B₂) 1 g z =
        paleyWienerRep B₁ 1 f₁ z * paleyWienerRep B₂ 1 f₂ z := by
  obtain ⟨F₁, hF₁p, hF₁supp, hF₁f⟩ := hf₁
  obtain ⟨F₂, hF₂p, hF₂supp, hF₂f⟩ := hf₂
  have hF₁1 : Integrable F₁ volume := memLp_one_iff_integrable.mp hF₁p
  have hF₂1 : Integrable F₂ volume := memLp_one_iff_integrable.mp hF₂p
  let G : ℝ → ℂ := F₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] F₂
  have hG1 : Integrable G volume :=
    hF₁1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hF₂1
  have hGsupp : ∀ᵐ ξ ∂volume, B₁ + B₂ < |ξ| → G ξ = 0 := by
    refine .of_forall fun ξ hlt ↦ ?_
    have hsub_qmp :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ).quasiMeasurePreserving
    have hzero_ae : (fun t : ℝ ↦ F₁ t * F₂ (ξ - t)) =ᵐ[volume] 0 := by
      filter_upwards [hF₁supp, hsub_qmp.ae hF₂supp] with t ht1 ht2
      have htri : |ξ| ≤ |t| + |ξ - t| := by
        calc |ξ| = |t + (ξ - t)| := by ring_nf
          _ ≤ |t| + |ξ - t| := abs_add_le _ _
      by_cases ht : B₁ < |t|
      · simp only [Pi.zero_apply, ht1 ht, zero_mul]
      · have hst : B₂ < |ξ - t| := by linarith
        simp only [Pi.zero_apply, ht2 hst, mul_zero]
    simpa only [G, convolution_def, ContinuousLinearMap.mul_apply', Pi.zero_apply,
      integral_zero] using integral_congr_ae hzero_ae
  refine ⟨temperedDistributionOfIntegrable G hG1,
    ⟨G, memLp_one_iff_integrable.mpr hG1, hGsupp, temperedDistributionOfIntegrable_apply hG1⟩,
    fun z ↦ ?_⟩
  have hreal : ∀ x : ℝ,
      paleyWienerRep (B₁ + B₂) 1 (temperedDistributionOfIntegrable G hG1) (x : ℂ) =
        paleyWienerRep B₁ 1 f₁ (x : ℂ) * paleyWienerRep B₂ 1 f₂ (x : ℂ) := fun x ↦ by
    rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hG1) hGsupp
        (temperedDistributionOfIntegrable_apply hG1) (x : ℂ),
      paleyWienerRep_eq_integral le_rfl hF₁p hF₁supp hF₁f (x : ℂ),
      paleyWienerRep_eq_integral le_rfl hF₂p hF₂supp hF₂f (x : ℂ),
      ← fourier_apply_eq_integral_Icc hGsupp x,
      ← fourier_apply_eq_integral_Icc hF₁supp x,
      ← fourier_apply_eq_integral_Icc hF₂supp x]
    exact Real.fourier_mul_convolution_eq hF₁1 hF₂1 x
  refine congrFun (Differentiable.eq_of_ofReal_eq
    (differentiable_paleyWienerRep (B₁ + B₂) 1 (temperedDistributionOfIntegrable G hG1))
    ((differentiable_paleyWienerRep B₁ 1 f₁).mul (differentiable_paleyWienerRep B₂ 1 f₂))
    hreal) z

/-! ### 4. Uniqueness Sets and Sampling Sets for Paley–Wiener Spaces -/

/-- A subset `X ⊆ ℝ` is a *uniqueness set* for `PW_B^p` if every `f ∈ PW_B^p` whose canonical
entire representative vanishes on `X` is the zero distribution. -/
def IsPaleyWienerUniquenessSet (B : ℝ) (p : ℝ≥0∞) (X : Set ℝ) : Prop :=
  ∀ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B p f →
    (∀ x ∈ X, paleyWienerRep B p f (x : ℂ) = 0) → f = 0

/-- Definitional unfolding of `MeasureTheory.IsPaleyWienerUniquenessSet`. -/
theorem isPaleyWienerUniquenessSet_def (B : ℝ) (p : ℝ≥0∞) (X : Set ℝ) :
    IsPaleyWienerUniquenessSet B p X =
      (∀ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B p f →
        (∀ x ∈ X, paleyWienerRep B p f (x : ℂ) = 0) → f = 0) := rfl

/-- Characterization of `MeasureTheory.IsPaleyWienerUniquenessSet`. -/
@[simp, grind =]
theorem isPaleyWienerUniquenessSet_iff {B : ℝ} {p : ℝ≥0∞} {X : Set ℝ} :
    IsPaleyWienerUniquenessSet B p X ↔
      ∀ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B p f →
        (∀ x ∈ X, paleyWienerRep B p f (x : ℂ) = 0) → f = 0 := Iff.rfl

/-- A subset `X ⊆ ℝ` is a *sampling set* for `PW_B^1` if there exists `K > 0` such that
`‖paleyWienerRep B 1 f t‖ ≤ K * sSup ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f x‖) '' X)` for all
`f ∈ PW_B^1` and `t ∈ ℝ`. -/
def IsPaleyWienerSamplingSet (B : ℝ) (X : Set ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 f →
    ∀ t : ℝ, ‖paleyWienerRep B 1 f (t : ℂ)‖ ≤
      K * sSup ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f (x : ℂ)‖) '' X)

/-- Definitional unfolding of `MeasureTheory.IsPaleyWienerSamplingSet`. -/
theorem isPaleyWienerSamplingSet_def (B : ℝ) (X : Set ℝ) :
    IsPaleyWienerSamplingSet B X =
      (∃ K : ℝ, 0 < K ∧ ∀ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 f →
        ∀ t : ℝ, ‖paleyWienerRep B 1 f (t : ℂ)‖ ≤
          K * sSup ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f (x : ℂ)‖) '' X)) := rfl

/-- Characterization of `MeasureTheory.IsPaleyWienerSamplingSet`. -/
@[simp, grind =]
theorem isPaleyWienerSamplingSet_iff {B : ℝ} {X : Set ℝ} :
    IsPaleyWienerSamplingSet B X ↔
      ∃ K : ℝ, 0 < K ∧ ∀ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 f →
        ∀ t : ℝ, ‖paleyWienerRep B 1 f (t : ℂ)‖ ≤
          K * sSup ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f (x : ℂ)‖) '' X) := Iff.rfl

/-- Every `PW_B^1` sampling set (`0 < B`) is a uniqueness set for `PW_B^p` for all `1 ≤ p`. -/
theorem IsPaleyWienerSamplingSet.isPaleyWienerUniquenessSet {B : ℝ} (hB : 0 < B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {X : Set ℝ} (hX : IsPaleyWienerSamplingSet B X) :
    IsPaleyWienerUniquenessSet B p X := by
  obtain ⟨K, _, hK⟩ := hX
  intro f hf h0
  have hf1 : IsPaleyWienerLp B 1 f := hf.mono_exponent hB le_rfl hp
  have hrep_eq : ∀ x : ℝ, paleyWienerRep B 1 f (x : ℂ) = paleyWienerRep B p f (x : ℂ) :=
    fun x ↦ paleyWienerRep_eq_of_isPaleyWienerLp le_rfl hp hf1 hf (x : ℂ)
  have hsup0 : sSup ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f (x : ℂ)‖) '' X) = 0 := by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · rw [Set.image_empty, Real.sSup_empty]
    · refine le_antisymm ?_ ?_
      · refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [hrep_eq x, h0 x hx, norm_zero]
      · refine le_csSup ?_ ⟨x₀, hx₀, ?_⟩
        · refine ⟨0, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hrep_eq x, h0 x hx, norm_zero]
        · dsimp only
          rw [hrep_eq x₀, h0 x₀ hx₀, norm_zero]
  refine (paleyWienerRep_eq_zero_iff hp hf).mpr fun t ↦ ?_
  have hle := hK f hf1 t
  rw [hsup0, mul_zero] at hle
  rw [← hrep_eq t]
  exact norm_le_zero_iff.mp hle

/-- Every superset of a `PW_B^1` sampling set is a `PW_B^1` sampling set. -/
theorem IsPaleyWienerSamplingSet.mono_set {B : ℝ} {X Y : Set ℝ} (hXY : X ⊆ Y)
    (hX : IsPaleyWienerSamplingSet B X) : IsPaleyWienerSamplingSet B Y := by
  obtain ⟨K, hKpos, hK⟩ := hX
  refine ⟨K, hKpos, fun f hf t ↦ (hK f hf t).trans ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Set.image_empty, Real.sSup_empty, mul_zero]
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp
    · refine mul_nonneg hKpos.le ((norm_nonneg _).trans (le_csSup ?_ ⟨y₀, hy₀, rfl⟩))
      obtain ⟨C, _, hC⟩ := norm_paleyWienerRep_le B 1 f
      refine ⟨C, ?_⟩
      rintro _ ⟨y, _, rfl⟩
      simpa using hC (y : ℂ)
  · obtain ⟨C, _, hC⟩ := norm_paleyWienerRep_le B 1 f
    have hbddY : BddAbove ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f (x : ℂ)‖) '' Y) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨y, _, rfl⟩
      simpa using hC (y : ℂ)
    exact mul_le_mul_of_nonneg_left
      (csSup_le_csSup hbddY (Set.Nonempty.image _ ⟨x₀, hx₀⟩) (Set.image_mono hXY)) hKpos.le

/-- Monotonicity in bandwidth: any `PW_{B₂}^1` sampling set is a `PW_{B₁}^1` sampling set for
`B₁ ≤ B₂`. -/
theorem IsPaleyWienerSamplingSet.anti_bandwidth {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {X : Set ℝ}
    (hX : IsPaleyWienerSamplingSet B₂ X) : IsPaleyWienerSamplingSet B₁ X := by
  obtain ⟨K, hKpos, hK⟩ := hX
  refine ⟨K, hKpos, fun f hf t ↦ ?_⟩
  have hf₂ : IsPaleyWienerLp B₂ 1 f := hf.mono hB
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  have hrep : ∀ x : ℝ, paleyWienerRep B₁ 1 f (x : ℂ) = paleyWienerRep B₂ 1 f (x : ℂ) := fun x ↦ by
    rw [paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf (x : ℂ),
      paleyWienerRep_eq_integral le_rfl hFp
        (hFsupp.mono fun _ hξ hlt ↦ hξ (lt_of_le_of_lt hB hlt)) hFf (x : ℂ),
      ← fourier_apply_eq_integral_Icc hFsupp x,
      ← fourier_apply_eq_integral_Icc
        (hFsupp.mono fun _ hξ hlt ↦ hξ (lt_of_le_of_lt hB hlt)) x]
  simpa only [hrep] using hK f hf₂ t

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: for every `0 < B` and `1 ≤ p`, there exists a nonzero tempered
distribution `f ∈ PW_B^p`. -/
theorem exists_nonzero_isPaleyWienerLp {B : ℝ} (hB : 0 < B) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ f : TemperedDistribution ℝ ℂ, f ≠ 0 ∧ IsPaleyWienerLp B p f := by
  let F : ℝ → ℂ := (Icc (-B) B).indicator (fun _ : ℝ ↦ (1 : ℂ))
  have hFp : MemLp F p volume := by
    have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (memLp_const (1 : ℂ))
  have hFsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0 := .of_forall fun ξ hlt ↦ by
    apply Set.indicator_of_notMem
    intro hmem
    exact not_le_of_gt hlt (abs_le.mpr hmem)
  have hF1 : Integrable F volume := integrable_of_memLp_of_ae_eq_zero_gt hp hFp hFsupp
  let f : TemperedDistribution ℝ ℂ := temperedDistributionOfIntegrable F hF1
  have hf : IsPaleyWienerLp B p f := ⟨F, hFp, hFsupp, temperedDistributionOfIntegrable_apply hF1⟩
  refine ⟨f, fun hf0 ↦ ?_, hf⟩
  have h0 : paleyWienerRep B p f 0 = 0 := by
    have h1 := (paleyWienerRep_eq_zero_iff hp hf).mp hf0 0
    simpa using h1
  rw [paleyWienerRep_eq_integral hp hFp hFsupp (temperedDistributionOfIntegrable_apply hF1) 0] at h0
  have hval : ∫ ξ in Icc (-B) B, F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * 0) =
      ((2 * B : ℝ) : ℂ) := by
    have hcongr : EqOn
        (fun ξ : ℝ ↦ F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * 0))
        (fun _ : ℝ ↦ (1 : ℂ)) (Icc (-B) B) := fun ξ hξ ↦ by
      simp [F, Set.indicator_of_mem hξ]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const, Complex.real_smul, mul_one,
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    push_cast
    ring
  rw [hval] at h0
  have h2B : (2 * B : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0
  linarith

/-- Positive witness: `Set.univ` is a sampling set for `PW_B^1` for every `0 < B`. -/
theorem isPaleyWienerSamplingSet_univ {B : ℝ} (_hB : 0 < B) :
    IsPaleyWienerSamplingSet B Set.univ := by
  refine ⟨1, zero_lt_one, fun f _ t ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := norm_paleyWienerRep_le B 1 f
  have hbdd : BddAbove ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f (x : ℂ)‖) '' Set.univ) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    simpa using hC (x : ℂ)
  rw [one_mul]
  exact le_csSup hbdd ⟨t, Set.mem_univ t, rfl⟩

/-- Negative witness: `∅` is not a sampling set for `PW_B^1` for any `0 < B`. -/
theorem not_isPaleyWienerSamplingSet_empty {B : ℝ} (hB : 0 < B) :
    ¬ IsPaleyWienerSamplingSet B ∅ := by
  rintro ⟨K, _, hK⟩
  obtain ⟨f, hfne, hf⟩ := exists_nonzero_isPaleyWienerLp hB le_rfl
  apply hfne
  refine (paleyWienerRep_eq_zero_iff le_rfl hf).mpr fun t ↦ ?_
  have hle := hK f hf t
  rw [Set.image_empty, Real.sSup_empty, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

end MeasureTheory


