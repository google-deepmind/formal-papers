module

public import PaperLib.Analysis.Fourier.BandLimited
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Whittaker–Shannon–Kotelnikov Sampling Theorem

On $\mathbb{R}$ equipped with Lebesgue measure, the angular-frequency Bochner–Plancherel unitary
equivalence `Lp.bochnerPlancherelEquiv ℝ ℂ` defines the $\Omega$-band-limited subspace
`Lp.bandLimitedSubspace ℝ ℂ Ω` of functions whose $L^2$ spectrum vanishes almost everywhere on
$\{\xi \in \mathbb{R} : |\xi| > \Omega\}$.

For $\Omega > 0$, this module constructs the orthonormal sinc sampling system
$\varphi_{\Omega,n}(x) = \sqrt{\Omega/\pi}\,\mathrm{sinc}(\Omega x - n\pi)$ ($n \in \mathbb{Z}$)
whose Bochner–Fourier spectra
$(2\Omega)^{-1/2} e^{-i n\pi \xi / \Omega} \mathbf{1}_{[-\Omega,\Omega]}(\xi)$
form the trigonometric orthonormal basis of $L^2([-\Omega, \Omega], \mathbb{C})$. Using this
Hilbert basis and the canonical continuous representative on $[-\Omega, \Omega]$, we establish the
$L^2$ and pointwise Whittaker–Shannon–Kotelnikov sampling expansions together with the Parseval
sample energy identity.

## Main declarations

* `MeasureTheory.sincSampleFun`, `MeasureTheory.sincSampleSpectrum`, `MeasureTheory.sincSampleLp`:
  sinc sampling functions, their compactly supported exponential spectra, and their `L²` classes.
* `MeasureTheory.bochnerFourierInv_sincSampleSpectrum`,
  `MeasureTheory.integrable_sincSampleSpectrum`,
  `MeasureTheory.memLp_two_sincSampleSpectrum`, `MeasureTheory.coeFn_sincSampleLp`,
  `MeasureTheory.coeFn_bochnerPlancherelEquiv_sincSampleLp`,
  `MeasureTheory.memLp_two_sincSampleFun`:
  spectral inversion, integrability, and `L²` representative identities.
* `MeasureTheory.orthonormal_sincSampleLp`, `MeasureTheory.sincSampleLp_mem_bandLimitedSubspace`,
  `MeasureTheory.isClosed_bandLimitedSubspace`, `MeasureTheory.completeSpace_bandLimitedSubspace`,
  `MeasureTheory.shannonHilbertBasis`, `MeasureTheory.coe_shannonHilbertBasis`:
  orthonormality, closedness/completeness of `Lp.bandLimitedSubspace ℝ ℂ Ω`, and the Shannon
  Hilbert basis.
* `MeasureTheory.bandLimitedContRep`, `MeasureTheory.continuous_bandLimitedContRep`,
  `MeasureTheory.norm_bandLimitedContRep_le`, `MeasureTheory.bandLimitedEvalCLM`,
  `MeasureTheory.Lp.IsBandLimited.coeFn_ae_eq_bandLimitedContRep`,
  `MeasureTheory.IsBandLimited.eq_bandLimitedContRep_of_continuous`:
  canonical continuous representative, uniform Cauchy–Schwarz bound, and bounded point evaluation.
* `MeasureTheory.inner_sincSampleLp_eq_bandLimitedContRep`,
  `MeasureTheory.Lp.IsBandLimited.hasSum_shannon_L2`,
  `MeasureTheory.Lp.IsBandLimited.hasSum_shannon_pointwise`,
  `MeasureTheory.IsBandLimited.hasSum_shannon`, `MeasureTheory.IsBandLimited.eq_tsum_shannon`,
  `MeasureTheory.Lp.IsBandLimited.hasSum_norm_sq_samples`:
  sample inner-product formula, `L²` and pointwise Whittaker–Shannon–Kotelnikov sampling
  expansions, and Parseval sample energy identity.
* `MeasureTheory.sincSampleFun_zero_bandLimited`, `MeasureTheory.sincSampleLp_ne_zero`:
  concrete non-vacuity witnesses.

## References

* Vikash K. Sahu, Waseem Z. Lone, Amit K. Verma, *Special-Affine Wavelets: Multi-Resolution
  Analysis and Function Approximation in L^2(R)*, arXiv:2510.09612 (2025) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

section Helpers

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma lt_norm_of_not_mem_Icc {Ω ξ : ℝ} (hξ : ξ ∉ Icc (-Ω) Ω) : Ω < ‖ξ‖ := by
  rw [Real.norm_eq_abs]
  by_cases hΩ : 0 ≤ Ω
  · rw [mem_Icc, ← abs_le] at hξ
    exact lt_of_not_ge hξ
  · exact lt_of_lt_of_le (lt_of_not_ge hΩ) (abs_nonneg ξ)

private lemma integrableOn_bochnerPlancherelEquiv_Icc (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) (Icc (-Ω) Ω) volume := by
  have : Fact (volume (Icc (-Ω) Ω) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact ((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ f)).restrict (Icc (-Ω) Ω)).integrable one_le_two

private lemma integrableOn_exp_mul_bochnerPlancherelEquiv (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    IntegrableOn
      (fun ξ : ℝ ↦ Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ)
      (Icc (-Ω) Ω) volume := by
  have hf := integrableOn_bochnerPlancherelEquiv_Icc Ω f
  refine hf.norm.mono'
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
        continuous_const)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma inv_sqrt_two_mul_mul_sqrt_two_div_pi_mul {Ω : ℝ} (hΩ : 0 < Ω) :
    (Real.sqrt (2 * Ω))⁻¹ * (Real.sqrt (2 / Real.pi) * Ω) = Real.sqrt (Ω / Real.pi) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_div hΩ.le]
  have hsq : Real.sqrt Ω * Real.sqrt Ω = Ω := Real.mul_self_sqrt hΩ.le
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hΩs : Real.sqrt Ω ≠ 0 := (Real.sqrt_pos.mpr hΩ).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [h2, hΩs, hpi]
  nlinarith

private lemma two_pi_rpow_neg_half_mul_sqrt_two_mul {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.sqrt (2 * Ω) = Real.sqrt (Ω / Real.pi) := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_div hΩ]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [h2, hpi]

private lemma sqrt_pi_div_mul_two_pi_rpow_neg_half {Ω : ℝ} (hΩ : 0 < Ω) :
    Real.sqrt (Real.pi / Ω) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Ω))⁻¹ := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity)]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hΩs : Real.sqrt Ω ≠ 0 := (Real.sqrt_pos.mpr hΩ).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [h2, hΩs, hpi]

private lemma intervalIntegral_exp_int_mul_pi_div {Ω : ℝ} (hΩ : 0 < Ω) (k : ℤ) :
    (∫ ξ in (-Ω)..Ω, Complex.exp (((ξ * ((k : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I)) =
      if k = 0 then ((2 * Ω : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, zero_div, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · set c : ℝ := (k : ℝ) * Real.pi / Ω
    have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) hΩ.ne'
    have hcI_ne : (c : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_ne) Complex.I_ne_zero
    let F : ℝ → ℂ := fun ξ ↦ Complex.exp (((ξ * c : ℝ) : ℂ) * Complex.I) / ((c : ℂ) * Complex.I)
    have hderiv : ∀ ξ ∈ Set.uIcc (-Ω) Ω,
        HasDerivAt F (Complex.exp (((ξ * c : ℝ) : ℂ) * Complex.I)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (((t * c : ℝ) : ℂ) * Complex.I))
          ((c : ℂ) * Complex.I) ξ := by
        simpa [Complex.ofReal_mul] using
          ((Complex.ofRealCLM.hasDerivAt).mul_const (c : ℂ)).mul_const Complex.I
      simpa [F, mul_div_cancel_right₀ _ hcI_ne] using
        ((Complex.hasDerivAt_exp _).comp ξ hlin).div_const ((c : ℂ) * Complex.I)
    have hcont : Continuous fun ξ : ℝ ↦ Complex.exp (((ξ * c : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-Ω) Ω)]
    dsimp only [F]
    rw [← sub_div]
    have hpos : Ω * c = (k : ℝ) * Real.pi := by
      dsimp only [c]; field_simp [hΩ.ne']
    have hneg : (-Ω) * c = -((k : ℝ) * Real.pi) := by
      dsimp only [c]; field_simp [hΩ.ne']
    rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.sin_int_mul_pi, neg_zero, zero_mul, add_zero, sub_self,
      zero_div]

end Helpers

/-! ### 1. Sinc Sampling Functions and `L²` Basis Elements -/

section SincSample

/-- The `n`-th normalized sinc sampling function for angular bandwidth `Ω`:
`x ↦ √(Ω / π) * Real.sinc (Ω * x - n * π)`. -/
def sincSampleFun (Ω : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  ((Real.sqrt (Ω / Real.pi) * Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ)

/-- Definitional unfolding of `sincSampleFun`. -/
theorem sincSampleFun_def (Ω : ℝ) (n : ℤ) (x : ℝ) :
    sincSampleFun Ω n x =
      ((Real.sqrt (Ω / Real.pi) * Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ) := by
  unfold sincSampleFun; rfl

/-- Evaluation formula for `sincSampleFun`. -/
@[simp, grind =]
theorem sincSampleFun_apply (Ω : ℝ) (n : ℤ) (x : ℝ) :
    sincSampleFun Ω n x =
      ((Real.sqrt (Ω / Real.pi) * Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ) := by
  unfold sincSampleFun; rfl

/-- Each sinc sampling function `sincSampleFun Ω n` is continuous on `ℝ`. -/
theorem continuous_sincSampleFun (Ω : ℝ) (n : ℤ) : Continuous (sincSampleFun Ω n) := by
  unfold sincSampleFun
  exact Complex.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_sinc.comp ((continuous_const.mul continuous_id).sub
      continuous_const)))

/-- The angular-frequency spectrum of `sincSampleFun Ω n`, supported on `[-Ω, Ω]`:
`ξ ↦ 1_{[-Ω, Ω]}(ξ) * (2Ω)^{-1/2} * exp (-i ξ (nπ / Ω))`. -/
def sincSampleSpectrum (Ω : ℝ) (n : ℤ) (ξ : ℝ) : ℂ :=
  (Set.Icc (-Ω) Ω).indicator
    (fun t ↦ (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(((t * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I))) ξ

/-- Definitional unfolding of `sincSampleSpectrum`. -/
theorem sincSampleSpectrum_def (Ω : ℝ) (n : ℤ) (ξ : ℝ) :
    sincSampleSpectrum Ω n ξ =
      (Set.Icc (-Ω) Ω).indicator
        (fun t ↦ (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(((t * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I))) ξ := by
  unfold sincSampleSpectrum; rfl

/-- Evaluation formula for `sincSampleSpectrum`. -/
@[simp, grind =]
theorem sincSampleSpectrum_apply (Ω : ℝ) (n : ℤ) (ξ : ℝ) :
    sincSampleSpectrum Ω n ξ =
      (Set.Icc (-Ω) Ω).indicator
        (fun t ↦ (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(((t * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I))) ξ := by
  unfold sincSampleSpectrum; rfl

/-- Exact inverse Bochner–Fourier integral of `sincSampleSpectrum Ω n`: for `0 < Ω`,
`bochnerFourierInv (sincSampleSpectrum Ω n) x = sincSampleFun Ω n x`. -/
theorem bochnerFourierInv_sincSampleSpectrum {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) (x : ℝ) :
    bochnerFourierInv (sincSampleSpectrum Ω n) x = sincSampleFun Ω n x := by
  have hshift : bochnerFourierInv (sincSampleSpectrum Ω n) x =
      (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
        bochnerFourierInv ((Set.Icc (-Ω) Ω).indicator (fun _ : ℝ ↦ (1 : ℂ)))
          (x - (n : ℝ) * Real.pi / Ω) := by
    rw [bochnerFourierInv_def, bochnerFourierInv_def, Complex.real_smul, Complex.real_smul,
      mul_left_comm (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ)]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Icc (-Ω) Ω
    · simp only [sincSampleSpectrum_apply, Set.indicator_of_mem hξ, smul_eq_mul, mul_one,
        RCLike.inner_apply, conj_trivial]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [sincSampleSpectrum_apply, Set.indicator_of_notMem hξ]
  rw [hshift, bochnerFourierInv_indicator_Icc hΩ.le (x - (n : ℝ) * Real.pi / Ω),
    ← Complex.ofReal_mul, sincSampleFun_apply]
  congr 1
  have harg : Ω * (x - (n : ℝ) * Real.pi / Ω) = Ω * x - (n : ℝ) * Real.pi := by
    field_simp [hΩ.ne']
  rw [harg, ← mul_assoc, ← mul_assoc, mul_assoc (Real.sqrt (2 * Ω))⁻¹,
    inv_sqrt_two_mul_mul_sqrt_two_div_pi_mul hΩ]

/-- The sinc sampling spectrum `sincSampleSpectrum Ω n` is integrable on `ℝ` for every `Ω : ℝ`. -/
theorem integrable_sincSampleSpectrum (Ω : ℝ) (n : ℤ) :
    Integrable (sincSampleSpectrum Ω n) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(((t * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I))) := by
    fun_prop
  have hfin : volume (Icc (-Ω) Ω) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hbd : ∀ t ∈ Icc (-Ω) Ω,
      ‖(((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(((t * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I))‖ ≤
        (Real.sqrt (2 * Ω))⁻¹ := fun t _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      show -(((t * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I) =
        ((-(t * ((n : ℝ) * Real.pi / Ω)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hintOn : IntegrableOn
      (fun t : ℝ ↦ (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(((t * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I)))
      (Icc (-Ω) Ω) volume :=
    (integrableOn_const (hs := hfin) (C := (Real.sqrt (2 * Ω))⁻¹)).mono'
      hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hbd)
  exact hintOn.integrable_indicator measurableSet_Icc

/-- The sinc sampling spectrum `sincSampleSpectrum Ω n` belongs to `L²(ℝ, ℂ)` for `0 < Ω`. -/
theorem memLp_two_sincSampleSpectrum {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) :
    MemLp (sincSampleSpectrum Ω n) 2 volume := by
  have hint := integrable_sincSampleSpectrum Ω n
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  have hconst : Integrable ((Icc (-Ω) Ω).indicator (fun _ : ℝ ↦ (2 * Ω)⁻¹)) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine hconst.congr (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc (-Ω) Ω
  · simp only [Set.indicator_of_mem hξ, sincSampleSpectrum_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rw [show -(((ξ * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I) =
      ((-(ξ * ((n : ℝ) * Real.pi / Ω)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Ω)]
  · simp [Set.indicator_of_notMem hξ, sincSampleSpectrum_apply]

/-- The `n`-th normalized sinc sampling element in `L²(ℝ, ℂ)` for angular bandwidth `Ω > 0`,
defined as the inverse Bochner–Plancherel image of `sincSampleSpectrum Ω n`. -/
def sincSampleLp (Ω : ℝ) (hΩ : 0 < Ω) (n : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.bochnerPlancherelEquiv ℝ ℂ).symm
    ((memLp_two_sincSampleSpectrum hΩ n).toLp (sincSampleSpectrum Ω n))

/-- Definitional unfolding of `sincSampleLp`. -/
theorem sincSampleLp_def (Ω : ℝ) (hΩ : 0 < Ω) (n : ℤ) :
    sincSampleLp Ω hΩ n =
      (Lp.bochnerPlancherelEquiv ℝ ℂ).symm
        ((memLp_two_sincSampleSpectrum hΩ n).toLp (sincSampleSpectrum Ω n)) := by
  unfold sincSampleLp; rfl

/-- The Bochner–Plancherel transform of `sincSampleLp Ω hΩ n` agrees almost everywhere with
`sincSampleSpectrum Ω n`. -/
theorem coeFn_bochnerPlancherelEquiv_sincSampleLp {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) :
    (Lp.bochnerPlancherelEquiv ℝ ℂ (sincSampleLp Ω hΩ n) : ℝ → ℂ) =ᵐ[volume]
      sincSampleSpectrum Ω n := by
  rw [sincSampleLp_def, (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply]
  exact (memLp_two_sincSampleSpectrum hΩ n).coeFn_toLp

/-- Almost-everywhere representative formula: `sincSampleLp Ω hΩ n` agrees almost everywhere with
`sincSampleFun Ω n`. -/
theorem coeFn_sincSampleLp {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) :
    (sincSampleLp Ω hΩ n : ℝ → ℂ) =ᵐ[volume] sincSampleFun Ω n := by
  rw [sincSampleLp_def]
  exact ((integrable_sincSampleSpectrum Ω n).coeFn_bochnerPlancherelEquiv_symm_toLp
    (memLp_two_sincSampleSpectrum hΩ n)).trans
    (.of_forall (bochnerFourierInv_sincSampleSpectrum hΩ n))

/-- Each normalized sinc sampling function `sincSampleFun Ω n` belongs to `L²(ℝ, ℂ)` for `0 < Ω`. -/
theorem memLp_two_sincSampleFun {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) :
    MemLp (sincSampleFun Ω n) 2 volume :=
  (Lp.memLp (sincSampleLp Ω hΩ n)).ae_eq (coeFn_sincSampleLp hΩ n)

end SincSample

/-! ### 2. Orthonormality and Hilbert Basis of `Lp.bandLimitedSubspace ℝ ℂ Ω` -/

section HilbertBasis

/-- The family `n ↦ sincSampleLp Ω hΩ n` is orthonormal in `L²(ℝ, ℂ)` for every `0 < Ω`. -/
theorem orthonormal_sincSampleLp {Ω : ℝ} (hΩ : 0 < Ω) : Orthonormal ℂ (sincSampleLp Ω hΩ) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [← Lp.inner_bochnerPlancherelEquiv, L2.inner_def]
  have hcongr :
      (∫ ξ : ℝ,
        ⟪(Lp.bochnerPlancherelEquiv ℝ ℂ (sincSampleLp Ω hΩ m)) ξ,
          (Lp.bochnerPlancherelEquiv ℝ ℂ (sincSampleLp Ω hΩ n)) ξ⟫_ℂ) =
      ∫ ξ : ℝ, (Icc (-Ω) Ω).indicator
        (fun t : ℝ ↦ (((2 * Ω)⁻¹ : ℝ) : ℂ) *
          Complex.exp (((t * (((m - n : ℤ) : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I)) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bochnerPlancherelEquiv_sincSampleLp hΩ m,
      coeFn_bochnerPlancherelEquiv_sincSampleLp hΩ n] with ξ hξm hξn
    rw [hξm, hξn]
    by_cases hmem : ξ ∈ Icc (-Ω) Ω
    · simp only [sincSampleSpectrum_apply, Set.indicator_of_mem hmem, RCLike.inner_apply,
        map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj_arg :
          (starRingEnd ℂ) (-(((ξ * ((m : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I)) =
            (((ξ * ((m : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I) := by
        simp [Complex.conj_ofReal]
      rw [hconj_arg]
      have hinv : (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) =
          (((2 * Ω)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Ω)]
      calc
        (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(((ξ * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I)) *
            ((((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
              Complex.exp (((ξ * ((m : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I))
          = ((((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (((ξ * ((m : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-(((ξ * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I))) := by
            ring
        _ = (((2 * Ω)⁻¹ : ℝ) : ℂ) *
              Complex.exp (((ξ * (((m - n : ℤ) : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I) := by
            rw [hinv, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    · simp [sincSampleSpectrum_apply, Set.indicator_of_notMem hmem]
  rw [hcongr, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Ω ≤ Ω),
    intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_pi_div hΩ (m - n)]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity : (2 * Ω : ℝ) ≠ 0), Complex.ofReal_one]
  · have hsub : m - n ≠ 0 := sub_ne_zero.mpr hmn
    simp [hmn, hsub]

/-- Every sinc sampling vector `sincSampleLp Ω hΩ n` belongs to `Lp.bandLimitedSubspace ℝ ℂ Ω`. -/
theorem sincSampleLp_mem_bandLimitedSubspace {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) :
    sincSampleLp Ω hΩ n ∈ Lp.bandLimitedSubspace ℝ ℂ Ω := by
  rw [Lp.mem_bandLimitedSubspace, Lp.isBandLimited_iff]
  filter_upwards [coeFn_bochnerPlancherelEquiv_sincSampleLp hΩ n] with ξ hξ hlt
  rw [hξ, sincSampleSpectrum_apply, Set.indicator_of_notMem]
  intro hmem
  have habs : ‖ξ‖ ≤ Ω := by
    rw [Real.norm_eq_abs, abs_le]
    exact hmem
  linarith

/-- The `Ω`-band-limited subspace `Lp.bandLimitedSubspace ℝ ℂ Ω` is closed in `L²(ℝ, ℂ)`. -/
theorem isClosed_bandLimitedSubspace (Ω : ℝ) :
    IsClosed (Lp.bandLimitedSubspace ℝ ℂ Ω : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  set A : Set ℝ := {ξ : ℝ | Ω < ‖ξ‖}
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ f
  have hint_le : ∫ ξ in A, ‖fHat ξ‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    set ε : ℝ := Real.sqrt δ
    have hε : 0 < ε := Real.sqrt_pos.mpr hδ
    obtain ⟨g, hg_mem, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
    set gHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ g
    have hfg_ae : ∀ᵐ ξ ∂(volume.restrict A), ‖fHat ξ‖ ^ 2 = ‖(fHat - gHat) ξ‖ ^ 2 := by
      rw [ae_restrict_iff' hA]
      have hg_bl : ∀ᵐ ξ ∂volume, Ω < ‖ξ‖ → gHat ξ = 0 :=
        Lp.isBandLimited_iff.mp (Lp.mem_bandLimitedSubspace.mp hg_mem)
      filter_upwards [hg_bl, Lp.coeFn_sub fHat gHat] with ξ hξg hsub hξA
      rw [hsub, Pi.sub_apply, hξg hξA, sub_zero]
    have h1 : ∫ ξ in A, ‖fHat ξ‖ ^ 2 = ∫ ξ in A, ‖(fHat - gHat) ξ‖ ^ 2 :=
      integral_congr_ae hfg_ae
    have h2 : ∫ ξ in A, ‖(fHat - gHat) ξ‖ ^ 2 ≤ ∫ ξ : ℝ, ‖(fHat - gHat) ξ‖ ^ 2 :=
      setIntegral_le_integral (Lp.memLp (fHat - gHat)).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
    have h3 : ∫ ξ : ℝ, ‖(fHat - gHat) ξ‖ ^ 2 = ‖f - g‖ ^ 2 := by
      rw [← lp_norm_sq_eq_integral_norm_sq (fHat - gHat),
        show fHat - gHat = Lp.bochnerPlancherelEquiv ℝ ℂ (f - g) from (map_sub _ f g).symm,
        Lp.norm_bochnerPlancherelEquiv]
    have h4 : ‖f - g‖ ^ 2 ≤ δ := by
      have hnorm : ‖f - g‖ < ε := by simpa [dist_eq_norm] using hdist
      calc ‖f - g‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (f - g)]) hnorm.le
        _ = δ := Real.sq_sqrt hδ.le
    linarith
  have hint_eq : ∫ ξ in A, ‖fHat ξ‖ ^ 2 = 0 :=
    le_antisymm hint_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hzero_on : (fun ξ : ℝ ↦ ‖fHat ξ‖ ^ 2) =ᵐ[volume.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (Lp.memLp fHat).norm.integrable_sq.integrableOn).mp hint_eq
  rw [SetLike.mem_coe, Lp.mem_bandLimitedSubspace, Lp.isBandLimited_iff]
  have hzero' := (ae_restrict_iff' hA).mp hzero_on
  filter_upwards [hzero'] with ξ hξ hlt
  have hsq0 : ‖fHat ξ‖ ^ 2 = 0 := hξ hlt
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- The `Ω`-band-limited subspace `Lp.bandLimitedSubspace ℝ ℂ Ω` is a complete Hilbert space. -/
instance completeSpace_bandLimitedSubspace (Ω : ℝ) :
    CompleteSpace (Lp.bandLimitedSubspace ℝ ℂ Ω) :=
  (isClosed_bandLimitedSubspace Ω).completeSpace_coe

private def sincSampleSubspace (Ω : ℝ) (hΩ : 0 < Ω) (n : ℤ) : Lp.bandLimitedSubspace ℝ ℂ Ω :=
  ⟨sincSampleLp Ω hΩ n, sincSampleLp_mem_bandLimitedSubspace hΩ n⟩

private theorem orthonormal_sincSampleSubspace {Ω : ℝ} (hΩ : 0 < Ω) :
    Orthonormal ℂ (sincSampleSubspace Ω hΩ) := by
  rw [orthonormal_iff_ite]
  intro m n
  exact orthonormal_iff_ite.mp (orthonormal_sincSampleLp hΩ) m n

private theorem orthogonal_span_range_sincSampleSubspace {Ω : ℝ} (hΩ : 0 < Ω) :
    (Submodule.span ℂ (Set.range (sincSampleSubspace Ω hΩ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ (f : Lp ℂ 2 volume)
  have hnegΩ : -Ω < Ω := by linarith
  have hlen : Ω - -Ω = 2 * Ω := by ring
  have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeffOn hnegΩ (fHat : ℝ → ℂ) k = 0 := fun k ↦ by
    have horth : ⟪sincSampleLp Ω hΩ (-k), (f : Lp ℂ 2 volume)⟫_ℂ = 0 := by
      have hmem : sincSampleSubspace Ω hΩ (-k) ∈
          Submodule.span ℂ (Set.range (sincSampleSubspace Ω hΩ)) :=
        Submodule.subset_span ⟨-k, rfl⟩
      exact (Submodule.mem_orthogonal _ f).mp hf _ hmem
    rw [← Lp.inner_bochnerPlancherelEquiv, L2.inner_def] at horth
    have hinner_eq :
        (∫ ξ : ℝ,
          ⟪(Lp.bochnerPlancherelEquiv ℝ ℂ (sincSampleLp Ω hΩ (-k))) ξ, fHat ξ⟫_ℂ) =
        (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) *
          ∫ ξ in Icc (-Ω) Ω, AddCircle.fourier (-k) (ξ : AddCircle (Ω - -Ω)) • fHat ξ := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_bochnerPlancherelEquiv_sincSampleLp hΩ (-k)] with ξ hξ
      rw [hξ]
      by_cases hmem : ξ ∈ Icc (-Ω) Ω
      · simp only [sincSampleSpectrum_apply, Set.indicator_of_mem hmem, RCLike.inner_apply,
          map_mul, Complex.conj_ofReal, ← Complex.exp_conj, smul_eq_mul,
              AddCircle.fourier_coe_apply, hlen]
        have hconj_arg :
            (starRingEnd ℂ) (-(((ξ * (((-k : ℤ) : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I)) =
              2 * ↑Real.pi * Complex.I * ↑(-k) * ↑ξ / ↑(2 * Ω) := by
          simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
          push_cast
          have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
          field_simp [hΩc]
        rw [hconj_arg]
        ring
      · simp [sincSampleSpectrum_apply, Set.indicator_of_notMem hmem]
    rw [hinner_eq, mul_eq_zero] at horth
    have hscale_ne : (((Real.sqrt (2 * Ω))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
    have hint0 : (∫ ξ in Icc (-Ω) Ω, AddCircle.fourier (-k) (ξ : AddCircle (Ω - -Ω)) • fHat ξ) =
        0 :=
      horth.resolve_left hscale_ne
    rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hnegΩ.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, hint0, smul_zero]
  have hzero_Ioc : (fHat : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (-Ω) Ω)] 0 :=
    IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero hnegΩ
      (((Lp.memLp fHat).restrict (Ioc (-Ω) Ω)).integrable one_le_two) hcoeff
  have hzero_Icc : (fHat : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-Ω) Ω)] 0 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hfHat_zero : fHat = 0 := by
    refine Lp.ext ?_
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hzero_Icc
    have hf_out := Lp.isBandLimited_iff.mp (Lp.mem_bandLimitedSubspace.mp f.property)
    filter_upwards [h1, hf_out, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ_in hξ_out h0
    rw [h0]
    by_cases hmem : ξ ∈ Icc (-Ω) Ω
    · exact hξ_in hmem
    · exact hξ_out (lt_norm_of_not_mem_Icc hmem)
  ext1
  rw [Submodule.coe_zero]
  exact (Lp.bochnerPlancherelEquiv ℝ ℂ).injective (by rw [map_zero]; exact hfHat_zero)

/-- The **Shannon Hilbert basis** of `Lp.bandLimitedSubspace ℝ ℂ Ω` indexed by `ℤ` for `0 < Ω`,
consisting of the normalized sinc sampling vectors `sincSampleLp Ω hΩ n`. -/
def shannonHilbertBasis (Ω : ℝ) (hΩ : 0 < Ω) :
    HilbertBasis ℤ ℂ (Lp.bandLimitedSubspace ℝ ℂ Ω) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sincSampleSubspace hΩ)
    (orthogonal_span_range_sincSampleSubspace hΩ)

/-- Coercing the `n`-th vector of `shannonHilbertBasis Ω hΩ` to `L²(ℝ, ℂ)` yields
`sincSampleLp Ω hΩ n`. -/
@[simp]
theorem coe_shannonHilbertBasis (Ω : ℝ) (hΩ : 0 < Ω) (n : ℤ) :
    (shannonHilbertBasis Ω hΩ n : Lp ℂ 2 (volume : Measure ℝ)) = sincSampleLp Ω hΩ n := by
  have h := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_sincSampleSubspace hΩ)
    (orthogonal_span_range_sincSampleSubspace hΩ)) n
  exact congrArg Subtype.val h

end HilbertBasis

/-! ### 3. Canonical Continuous Representative and Whittaker–Shannon–Kotelnikov Sampling -/

section SamplingTheorem

/-- Canonical continuous representative of an `L²` function truncated to angular bandwidth `Ω`:
`x ↦ (2π)^{-1/2} ∫ ξ in [-Ω, Ω], exp (i ξ x) * (bochnerPlancherelEquiv ℝ ℂ f) ξ`. -/
def bandLimitedContRep (Ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) : ℂ :=
  ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
    ∫ ξ in Set.Icc (-Ω) Ω,
      Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ

/-- Definitional unfolding of `bandLimitedContRep`. -/
theorem bandLimitedContRep_def (Ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    bandLimitedContRep Ω f x =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ ξ in Set.Icc (-Ω) Ω,
          Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ := by
  unfold bandLimitedContRep; rfl

/-- Evaluation formula for `bandLimitedContRep`. -/
@[simp, grind =]
theorem bandLimitedContRep_apply (Ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    bandLimitedContRep Ω f x =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ ξ in Set.Icc (-Ω) Ω,
          Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ := by
  unfold bandLimitedContRep; rfl

private theorem bandLimitedContRep_eq_bochnerFourierInv_indicator (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    bandLimitedContRep Ω f x =
      bochnerFourierInv
        ((Set.Icc (-Ω) Ω).indicator (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ)) x := by
  rw [bandLimitedContRep_def, bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one,
    ← integral_indicator measurableSet_Icc]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc (-Ω) Ω
  · simp [Set.indicator_of_mem hξ, RCLike.inner_apply, mul_comm]
  · simp [Set.indicator_of_notMem hξ]

/-- The canonical band-limited representative `bandLimitedContRep Ω f` is continuous on `ℝ` for
every `Ω : ℝ` and `f ∈ L²(ℝ, ℂ)`. -/
theorem continuous_bandLimitedContRep (Ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (bandLimitedContRep Ω f) := by
  have hint : Integrable
      ((Set.Icc (-Ω) Ω).indicator (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ)) volume :=
    (integrableOn_bochnerPlancherelEquiv_Icc Ω f).integrable_indicator measurableSet_Icc
  have heq : bandLimitedContRep Ω f =
      bochnerFourierInv
        ((Set.Icc (-Ω) Ω).indicator (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ)) :=
    funext (bandLimitedContRep_eq_bochnerFourierInv_indicator Ω f)
  rw [heq, funext (bochnerFourierInv_eq_smul_fourierInv _)]
  exact (hint.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _

/-- Uniform pointwise Cauchy–Schwarz bound on `bandLimitedContRep`: for `0 ≤ Ω`,
`‖bandLimitedContRep Ω f x‖ ≤ √(Ω / π) * ‖f‖`. -/
theorem norm_bandLimitedContRep_le {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    ‖bandLimitedContRep Ω f x‖ ≤ Real.sqrt (Ω / Real.pi) * ‖f‖ := by
  set μ : Measure ℝ := volume.restrict (Icc (-Ω) Ω)
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ f
  have h1 : ‖∫ ξ in Icc (-Ω) Ω, Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * fHat ξ‖ ≤
      ∫ ξ in Icc (-Ω) Ω, ‖fHat ξ‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ξ ↦ ?_))
    dsimp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcs : ∫ ξ in Icc (-Ω) Ω, ‖fHat ξ‖ ≤ Real.sqrt (2 * Ω) * ‖f‖ := by
    have : Fact (volume (Icc (-Ω) Ω) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hconj : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
    have hmem1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
      simpa using memLp_const (μ := μ) (p := 2) (1 : ℝ)
    have hmem2 : MemLp (fun ξ : ℝ ↦ ‖fHat ξ‖) (ENNReal.ofReal 2) μ := by
      simpa using (Lp.memLp fHat).norm.restrict (Icc (-Ω) Ω)
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _) hmem1 hmem2
    simp only [one_mul, one_rpow, integral_const, smul_eq_mul, mul_one] at hH
    have hμ : μ.real univ = 2 * Ω := by
      simp only [μ, measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc]
      rw [max_eq_left (by linarith)]
      ring
    rw [hμ, ← Real.sqrt_eq_rpow] at hH
    have hsq_le : ∫ ξ in Icc (-Ω) Ω, ‖fHat ξ‖ ^ (2 : ℝ) ≤ ‖f‖ ^ 2 := by
      have hcast : (fun ξ : ℝ ↦ ‖fHat ξ‖ ^ (2 : ℝ)) = fun ξ : ℝ ↦ ‖fHat ξ‖ ^ 2 := by
        ext ξ; exact Real.rpow_two ‖fHat ξ‖
      rw [hcast, ← Lp.norm_bochnerPlancherelEquiv f, lp_norm_sq_eq_integral_norm_sq fHat]
      exact setIntegral_le_integral (Lp.memLp fHat).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
    calc ∫ ξ in Icc (-Ω) Ω, ‖fHat ξ‖
        ≤ Real.sqrt (2 * Ω) * (∫ ξ in Icc (-Ω) Ω, ‖fHat ξ‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hH
      _ ≤ Real.sqrt (2 * Ω) * (‖f‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
      _ = Real.sqrt (2 * Ω) * ‖f‖ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f)]
  rw [bandLimitedContRep_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        ‖∫ ξ in Icc (-Ω) Ω, Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * fHat ξ‖
      ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ ξ in Icc (-Ω) Ω, ‖fHat ξ‖ := by gcongr
    _ ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.sqrt (2 * Ω) * ‖f‖) := by gcongr
    _ = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.sqrt (2 * Ω)) * ‖f‖ := by ring
    _ = Real.sqrt (Ω / Real.pi) * ‖f‖ := by rw [two_pi_rpow_neg_half_mul_sqrt_two_mul hΩ]

/-- Bounded `ℂ`-linear point-evaluation functional `f ↦ bandLimitedContRep Ω f x` on `L²(ℝ, ℂ)`
for `0 ≤ Ω` and `x ∈ ℝ`. -/
def bandLimitedEvalCLM (Ω : ℝ) (hΩ : 0 ≤ Ω) (x : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ bandLimitedContRep Ω f x
      map_add' := fun f g ↦ by
        simp only [bandLimitedContRep_apply, map_add, ← smul_add]
        congr 1
        rw [← integral_add (integrableOn_exp_mul_bochnerPlancherelEquiv Ω f x)
          (integrableOn_exp_mul_bochnerPlancherelEquiv Ω g x)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (Lp.bochnerPlancherelEquiv ℝ ℂ f)
          (Lp.bochnerPlancherelEquiv ℝ ℂ g))] with ξ hξ
        rw [hξ, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        simp only [bandLimitedContRep_apply, map_smul, RingHom.id_apply, Complex.real_smul,
          smul_eq_mul]
        rw [mul_left_comm c]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (Lp.bochnerPlancherelEquiv ℝ ℂ f))]
          with ξ hξ
        simp only [hξ, Pi.smul_apply, smul_eq_mul]
        ring }
    (Real.sqrt (Ω / Real.pi))
    (fun f ↦ norm_bandLimitedContRep_le hΩ f x)

/-- Definitional unfolding of `bandLimitedEvalCLM`. -/
theorem bandLimitedEvalCLM_def (Ω : ℝ) (hΩ : 0 ≤ Ω) (x : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bandLimitedEvalCLM Ω hΩ x f = bandLimitedContRep Ω f x := by
  unfold bandLimitedEvalCLM; rfl

/-- Evaluation formula for `bandLimitedEvalCLM`. -/
@[simp, grind =]
theorem bandLimitedEvalCLM_apply (Ω : ℝ) (hΩ : 0 ≤ Ω) (x : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bandLimitedEvalCLM Ω hΩ x f = bandLimitedContRep Ω f x := by
  unfold bandLimitedEvalCLM; rfl

private theorem Lp.IsBandLimited.bandLimitedContRep_eq_bochnerFourierInv {Ω : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsBandLimited Ω f) (x : ℝ) :
    bandLimitedContRep Ω f x =
      bochnerFourierInv ((Lp.bochnerPlancherelEquiv ℝ ℂ f : Lp ℂ 2 volume) : ℝ → ℂ) x := by
  rw [bandLimitedContRep_eq_bochnerFourierInv_indicator, bochnerFourierInv_def,
    bochnerFourierInv_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.isBandLimited_iff.mp hf] with ξ hξ
  by_cases hmem : ξ ∈ Icc (-Ω) Ω
  · simp [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem, hξ (lt_norm_of_not_mem_Icc hmem)]

/-- Every `Ω`-band-limited `L²` function agrees almost everywhere on `ℝ` with its canonical
continuous representative `bandLimitedContRep Ω f`. -/
theorem Lp.IsBandLimited.coeFn_ae_eq_bandLimitedContRep {Ω : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsBandLimited Ω f) :
    (f : ℝ → ℂ) =ᵐ[volume] bandLimitedContRep Ω f :=
  hf.coeFn_ae_eq_bochnerFourierInv.trans
    (.of_forall fun x ↦ (hf.bandLimitedContRep_eq_bochnerFourierInv x).symm)

/-- Every continuous `Ω`-band-limited function coincides everywhere on `ℝ` with the canonical
continuous representative of its `L²` class. -/
theorem IsBandLimited.eq_bandLimitedContRep_of_continuous {Ω : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited Ω f) (x : ℝ) :
    f x = bandLimitedContRep Ω (hf.memLp_two.toLp f) x := by
  have hae : f =ᵐ[volume] bandLimitedContRep Ω (hf.memLp_two.toLp f) :=
    hf.memLp_two.coeFn_toLp.symm.trans hf.lp_isBandLimited.coeFn_ae_eq_bandLimitedContRep
  exact congrFun ((hf_cont.ae_eq_iff_eq volume (continuous_bandLimitedContRep Ω _)).mp hae) x

private theorem bandLimitedContRep_sincSampleLp {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) (x : ℝ) :
    bandLimitedContRep Ω (sincSampleLp Ω hΩ n) x = sincSampleFun Ω n x := by
  have hbl : Lp.IsBandLimited Ω (sincSampleLp Ω hΩ n) :=
    Lp.mem_bandLimitedSubspace.mp (sincSampleLp_mem_bandLimitedSubspace hΩ n)
  have hae : bandLimitedContRep Ω (sincSampleLp Ω hΩ n) =ᵐ[volume] sincSampleFun Ω n :=
    hbl.coeFn_ae_eq_bandLimitedContRep.symm.trans (coeFn_sincSampleLp hΩ n)
  exact congrFun (((continuous_bandLimitedContRep Ω _).ae_eq_iff_eq volume
    (continuous_sincSampleFun Ω n)).mp hae) x

/-- Exact inner-product sample formula: for `0 < Ω` and `Ω`-band-limited `f ∈ L²(ℝ, ℂ)`,
`⟪sincSampleLp Ω hΩ n, f⟫_ℂ = √(π / Ω) * bandLimitedContRep Ω f (nπ / Ω)`. -/
theorem inner_sincSampleLp_eq_bandLimitedContRep {Ω : ℝ} (hΩ : 0 < Ω)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsBandLimited Ω f) (n : ℤ) :
    ⟪sincSampleLp Ω hΩ n, f⟫_ℂ =
      ((Real.sqrt (Real.pi / Ω) : ℝ) : ℂ) * bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω) := by
  rw [hf.bandLimitedContRep_eq_bochnerFourierInv, ← Lp.inner_bochnerPlancherelEquiv, L2.inner_def,
    bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, sqrt_pi_div_mul_two_pi_rpow_neg_half hΩ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bochnerPlancherelEquiv_sincSampleLp hΩ n,
    Lp.isBandLimited_iff.mp hf] with ξ hξ hvan
  rw [hξ]
  by_cases hmem : ξ ∈ Icc (-Ω) Ω
  · simp only [sincSampleSpectrum_apply, Set.indicator_of_mem hmem, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, smul_eq_mul, conj_trivial]
    have hconj_arg :
        (starRingEnd ℂ) (-(((ξ * ((n : ℝ) * Real.pi / Ω) : ℝ) : ℂ) * Complex.I)) =
          ((((n : ℝ) * Real.pi / Ω * ξ : ℝ) : ℂ) * Complex.I) := by
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
      push_cast
      ring
    rw [hconj_arg]
    ring
  · simp [sincSampleSpectrum_apply, Set.indicator_of_notMem hmem,
      hvan (lt_norm_of_not_mem_Icc hmem)]

/-- **`L²` Whittaker–Shannon–Kotelnikov sampling expansion**: every `Ω`-band-limited `f ∈ L²(ℝ, ℂ)`
(`0 < Ω`) expands unconditionally in `L²(ℝ, ℂ)` over the sinc sampling basis with coefficients
`√(π / Ω) * bandLimitedContRep Ω f (nπ / Ω)`. -/
theorem Lp.IsBandLimited.hasSum_shannon_L2 {Ω : ℝ} (hΩ : 0 < Ω)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsBandLimited Ω f) :
    HasSum
      (fun n : ℤ ↦
        (((Real.sqrt (Real.pi / Ω) : ℝ) : ℂ) *
          bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω)) • sincSampleLp Ω hΩ n)
      f := by
  let b := shannonHilbertBasis Ω hΩ
  let fSub : Lp.bandLimitedSubspace ℝ ℂ Ω := ⟨f, Lp.mem_bandLimitedSubspace.mpr hf⟩
  have hsub := ((Lp.bandLimitedSubspace ℝ ℂ Ω).subtypeL).hasSum (b.hasSum_repr fSub)
  refine hsub.congr_fun fun n ↦ ?_
  simp only [map_smul, Submodule.subtypeL_apply, HilbertBasis.repr_apply_apply,
    Submodule.coe_inner]
  have hb : (b n : Lp ℂ 2 (volume : Measure ℝ)) = sincSampleLp Ω hΩ n :=
    coe_shannonHilbertBasis Ω hΩ n
  rw [hb, inner_sincSampleLp_eq_bandLimitedContRep hΩ hf n]

/-- **Pointwise Whittaker–Shannon–Kotelnikov sampling expansion** for the canonical continuous
representative of any `Ω`-band-limited `f ∈ L²(ℝ, ℂ)` (`0 < Ω`). -/
theorem Lp.IsBandLimited.hasSum_shannon_pointwise {Ω : ℝ} (hΩ : 0 < Ω)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsBandLimited Ω f) (x : ℝ) :
    HasSum
      (fun n : ℤ ↦
        bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω) *
          ((Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ))
      (bandLimitedContRep Ω f x) := by
  have heval := (bandLimitedEvalCLM Ω hΩ.le x).hasSum (hf.hasSum_shannon_L2 hΩ)
  have hsqrt : Real.sqrt (Real.pi / Ω) * Real.sqrt (Ω / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (Real.pi / Ω) * (Ω / Real.pi) = 1 by field_simp [Real.pi_ne_zero, hΩ.ne'],
      Real.sqrt_one]
  refine heval.congr_fun fun n ↦ ?_
  simp only [map_smul, bandLimitedEvalCLM_apply, smul_eq_mul,
    bandLimitedContRep_sincSampleLp hΩ n x, sincSampleFun_apply, Complex.ofReal_mul]
  symm
  calc
    (((Real.sqrt (Real.pi / Ω) : ℝ) : ℂ) * bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω)) *
        (((Real.sqrt (Ω / Real.pi) : ℝ) : ℂ) *
          ((Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ))
      = bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω) *
          (((Real.sqrt (Real.pi / Ω) * Real.sqrt (Ω / Real.pi) : ℝ) : ℂ) *
            ((Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ)) := by
        push_cast; ring
    _ = bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω) *
          ((Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ) := by
        rw [hsqrt, Complex.ofReal_one, one_mul]

/-- **Whittaker–Shannon–Kotelnikov sampling theorem** (`HasSum` form): for `0 < Ω`, every
continuous `Ω`-band-limited function `f : ℝ → ℂ` is reconstructed unconditionally at every `x ∈ ℝ`
from its samples at `nπ / Ω` (`n ∈ ℤ`). -/
theorem IsBandLimited.hasSum_shannon {Ω : ℝ} (hΩ : 0 < Ω) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited Ω f) (x : ℝ) :
    HasSum
      (fun n : ℤ ↦
        f ((n : ℝ) * Real.pi / Ω) * ((Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ))
      (f x) := by
  have h := hf.lp_isBandLimited.hasSum_shannon_pointwise hΩ x
  rw [← hf.eq_bandLimitedContRep_of_continuous hf_cont x] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← hf.eq_bandLimitedContRep_of_continuous hf_cont ((n : ℝ) * Real.pi / Ω)]

/-- **Whittaker–Shannon–Kotelnikov sampling theorem** (`tsum` form): for `0 < Ω`, every continuous
`Ω`-band-limited function `f : ℝ → ℂ` satisfies
`f x = ∑' n : ℤ, f (nπ / Ω) * Real.sinc (Ω * x - n * π)` at every `x ∈ ℝ`. -/
theorem IsBandLimited.eq_tsum_shannon {Ω : ℝ} (hΩ : 0 < Ω) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited Ω f) (x : ℝ) :
    f x = ∑' n : ℤ,
      f ((n : ℝ) * Real.pi / Ω) * ((Real.sinc (Ω * x - (n : ℝ) * Real.pi) : ℝ) : ℂ) :=
  (hf.hasSum_shannon hΩ hf_cont x).tsum_eq.symm

/-- **Parseval sample energy identity**: for `0 < Ω` and `Ω`-band-limited `f ∈ L²(ℝ, ℂ)`, the
squared sample norms at `nπ / Ω` sum to `(Ω / π) * ‖f‖ ^ 2`. -/
theorem Lp.IsBandLimited.hasSum_norm_sq_samples {Ω : ℝ} (hΩ : 0 < Ω)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsBandLimited Ω f) :
    HasSum
      (fun n : ℤ ↦ ‖bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω)‖ ^ 2)
      ((Ω / Real.pi) * ‖f‖ ^ 2) := by
  let b := shannonHilbertBasis Ω hΩ
  let fSub : Lp.bandLimitedSubspace ℝ ℂ Ω := ⟨f, Lp.mem_bandLimitedSubspace.mpr hf⟩
  have hparseval := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner fSub fSub)
  have hre_rhs : Complex.reCLM ⟪fSub, fSub⟫_ℂ = ‖f‖ ^ 2 := by
    change RCLike.re ⟪fSub, fSub⟫_ℂ = ‖f‖ ^ 2
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) fSub]
    rfl
  rw [hre_rhs] at hparseval
  have hscaled := hparseval.mul_left (Ω / Real.pi)
  refine hscaled.congr_fun fun n ↦ ?_
  have hterm : Complex.reCLM (⟪fSub, b n⟫_ℂ * ⟪b n, fSub⟫_ℂ) =
      (Real.pi / Ω) * ‖bandLimitedContRep Ω f ((n : ℝ) * Real.pi / Ω)‖ ^ 2 := by
    have hconj : ⟪fSub, b n⟫_ℂ = (starRingEnd ℂ) ⟪b n, fSub⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change (((‖⟪b n, fSub⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re = _
    have hb : (b n : Lp ℂ 2 (volume : Measure ℝ)) = sincSampleLp Ω hΩ n :=
      coe_shannonHilbertBasis Ω hΩ n
    rw [Complex.ofReal_re, Submodule.coe_inner, hb,
      inner_sincSampleLp_eq_bandLimitedContRep hΩ hf n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi / Ω)]
  rw [hterm, ← mul_assoc,
    show (Ω / Real.pi) * (Real.pi / Ω) = 1 by field_simp [hΩ.ne', Real.pi_ne_zero], one_mul]

end SamplingTheorem

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness: for every `0 < Ω`, the central sinc sampling function
`sincSampleFun Ω 0` is `Ω`-band-limited on `ℝ`. -/
theorem sincSampleFun_zero_bandLimited {Ω : ℝ} (hΩ : 0 < Ω) :
    IsBandLimited Ω (sincSampleFun Ω 0) :=
  (Lp.mem_bandLimitedSubspace.mp
    (sincSampleLp_mem_bandLimitedSubspace hΩ 0)).isBandLimited_coeFn.of_ae_eq
    (coeFn_sincSampleLp hΩ 0)

/-- Concrete non-vacuity witness: for every `0 < Ω` and `n : ℤ`, the sinc basis vector
`sincSampleLp Ω hΩ n` is nonzero in `L²(ℝ, ℂ)`. -/
theorem sincSampleLp_ne_zero {Ω : ℝ} (hΩ : 0 < Ω) (n : ℤ) :
    sincSampleLp Ω hΩ n ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [(orthonormal_sincSampleLp hΩ).1 n]; exact one_ne_zero)

end Witnesses

end MeasureTheory
