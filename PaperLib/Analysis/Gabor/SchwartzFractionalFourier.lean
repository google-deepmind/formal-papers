module

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Mathlib.Analysis.Distribution.TemperedDistribution

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fractional Fourier Transform on Schwartz Space and Tempered Distributions

The one-dimensional fractional Fourier transform $\mathcal{F}_\theta$ of angle
$\theta \in \mathbb{R}$ interpolates continuously between the identity ($\theta = 2k\pi$), the
Fourier transform ($\theta = \pi/2$), parity reflection ($\theta = (2k+1)\pi$), and the inverse
Fourier transform ($\theta = -\pi/2$) as a continuous linear automorphism on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ and by duality on $\mathcal{S}'(\mathbb{R}, \mathbb{C})$.
In time-frequency phase space, $\mathcal{F}_\theta$ acts covariantly on Gaussian Gabor atoms via
planar rotation
$R_\theta(x, \omega) = (x \cos\theta - \omega \sin\theta,\, x \sin\theta + \omega \cos\theta)$,
rotating the distributional Gabor spectrogram of every tempered distribution.

## Main declarations

- Planar phase-space rotation (`Gabor`): `planarRotation`, `planarRotation_def`,
  `planarRotation_apply`, `planarRotation_zero`, `planarRotation_add`, `planarRotation_neg_comp`,
  `planarRotation_comp_neg`.
- Principal-branch normalization (`Gabor`): `frftCoeff`, `frftCoeff_def`, `frftCoeff_sq`,
  `frftCoeff_re_pos`, `frftCoeff_ne_zero`, `frftCoeff_pi_div_two`, `frftCoeff_neg_pi_div_two`.
- Fractional Fourier transform on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ (`Gabor`):
  `fractionalFourierSchwartz`, `fractionalFourierSchwartz_apply_of_sin_ne_zero`,
  `fractionalFourierSchwartz_two_mul_pi`, `fractionalFourierSchwartz_two_mul_add_one_pi`,
  `fractionalFourierSchwartz_pi_div_two`, `fractionalFourierSchwartz_neg_pi_div_two`,
  `integral_fractionalFourierSchwartz_mul`, `fractionalFourierSchwartz_neg_comp`,
  `fractionalFourierSchwartz_comp_neg`.
- Distributional fractional Fourier transform and Gabor phase-space covariance (`Gabor`):
  `fractionalFourierDist`, `fractionalFourierDist_def`, `fractionalFourierDist_apply`,
  `fractionalFourierDist_pi_div_two_eq_fourier`,
  `fractionalFourierDist_neg_pi_div_two_eq_fourierInv`, `fractionalFourierDist_neg_comp`,
  `fractionalFourierDist_comp_neg`, `fractionalFourierDist_toTemperedDistributionCLM`,
  `gaborAtomSchwartz`, `gaborAtomSchwartz_def`, `gaborAtomSchwartz_apply`,
  `coe_gaborAtomSchwartz`, `gaborAtomSchwartz_zero_zero`,
  `fractionalFourierSchwartz_modulate_neg_translate_gaussianWindow`,
  `fractionalFourierSchwartz_gaussianWindowSchwartz`, `gaborDist`, `gaborDist_def`,
  `gaborDist_apply`, `gaborDist_fractionalFourierDist`, `norm_gaborDist_fractionalFourierDist`,
  `gaborDist_toTemperedDistribution_eq_stftFun`, `gaborDist_lpToTemperedDistribution_eq_stftFun`,
  `gaborDist_schwartzToTemperedDistribution_eq_stftFun`, and non-vacuity witnesses.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

namespace Gabor

/-! ### Planar phase-space rotation -/

/-- Counterclockwise rotation by angle `θ` in the time-frequency plane `ℝ × ℝ`. -/
def planarRotation (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

/-- Definitional unfolding of `planarRotation`. -/
theorem planarRotation_def (θ : ℝ) (p : ℝ × ℝ) :
    planarRotation θ p =
      (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ) := by
  rfl

/-- Componentwise evaluation of `planarRotation`. -/
@[simp, grind =]
theorem planarRotation_apply (θ : ℝ) (p : ℝ × ℝ) :
    planarRotation θ p =
      (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ) := by
  rfl

/-- Rotation by angle `0` is the identity on `ℝ × ℝ`. -/
theorem planarRotation_zero (p : ℝ × ℝ) : planarRotation 0 p = p := by
  ext <;> simp

/-- Planar rotations satisfy the angle-addition law `R_{θ₁ + θ₂} = R_{θ₁} ∘ R_{θ₂}`. -/
theorem planarRotation_add (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    planarRotation (θ₁ + θ₂) p = planarRotation θ₁ (planarRotation θ₂ p) := by
  ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Rotation by `-θ` is a left inverse to rotation by `θ`. -/
theorem planarRotation_neg_comp (θ : ℝ) (p : ℝ × ℝ) :
    planarRotation (-θ) (planarRotation θ p) = p := by
  rw [← planarRotation_add, neg_add_cancel, planarRotation_zero]

/-- Rotation by `-θ` is a right inverse to rotation by `θ`. -/
theorem planarRotation_comp_neg (θ : ℝ) (p : ℝ × ℝ) :
    planarRotation θ (planarRotation (-θ) p) = p := by
  rw [← planarRotation_add, add_neg_cancel, planarRotation_zero]

/-! ### Trigonometric classification and principal-branch normalization -/

private lemma sin_two_mul_int_mul_pi (k : ℤ) : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
  have h : 2 * (k : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h]
  exact Real.sin_int_mul_pi (2 * k)

private lemma cos_two_mul_int_mul_pi (k : ℤ) : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
  have h : 2 * (k : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.cos_int_mul_pi]
  exact (even_two_mul k).neg_one_zpow

private lemma sin_two_mul_add_one_int_mul_pi (k : ℤ) :
    Real.sin ((2 * (k : ℝ) + 1) * Real.pi) = 0 := by
  have h : (2 * (k : ℝ) + 1) * Real.pi = ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h]
  exact Real.sin_int_mul_pi (2 * k + 1)

private lemma cos_two_mul_add_one_int_mul_pi (k : ℤ) :
    Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
  have h : (2 * (k : ℝ) + 1) * Real.pi = ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.cos_int_mul_pi]
  exact (odd_two_mul_add_one k).neg_one_zpow

private lemma not_exists_two_mul_add_one_of_two_mul {θ : ℝ}
    (h : ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi) :
    ¬ ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi := by
  rintro ⟨k₂, hk₂⟩
  obtain ⟨k₁, hk₁⟩ := h
  have hmul : ((2 * k₁ : ℤ) : ℝ) * Real.pi = ((2 * k₂ + 1 : ℤ) : ℝ) * Real.pi := by
    push_cast
    linarith
  have hint : (2 * k₁ : ℤ) = 2 * k₂ + 1 := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
  omega

private lemma sin_ne_zero_of_not_int_mul_pi {θ : ℝ}
    (h₁ : ¬ ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi)
    (h₂ : ¬ ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi) : Real.sin θ ≠ 0 := by
  intro hsin
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine h₁ ⟨k, ?_⟩
    rw [← hn, hk]
    push_cast
    ring
  · refine h₂ ⟨k, ?_⟩
    rw [← hn, hk]
    push_cast
    ring

/-- Principal-branch fractional Fourier normalization amplitude
`(1 - i cot θ)^{1/2}` for `θ ∈ ℝ`. -/
def frftCoeff (θ : ℝ) : ℂ :=
  (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `frftCoeff`. -/
theorem frftCoeff_def (θ : ℝ) :
    frftCoeff θ = (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
  rfl

private def frftBase (θ : ℝ) : ℂ :=
  1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)

private lemma frftBase_re (θ : ℝ) : (frftBase θ).re = 1 := by
  simp only [frftBase, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frftBase_ne_zero (θ : ℝ) : frftBase θ ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [frftBase_re, Complex.zero_re] at hre
  exact one_ne_zero hre

/-- Squaring `frftCoeff θ` recovers `1 - i cot θ`. -/
theorem frftCoeff_sq (θ : ℝ) (_hθ : Real.sin θ ≠ 0) :
    (frftCoeff θ) ^ 2 = 1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) := by
  change (frftBase θ ^ (1 / 2 : ℂ)) ^ 2 = frftBase θ
  rw [Complex.cpow_def_of_ne_zero (frftBase_ne_zero θ), ← Complex.exp_natCast_mul]
  have hexp : ((2 : ℕ) : ℂ) * (Complex.log (frftBase θ) * (1 / 2 : ℂ)) =
      Complex.log (frftBase θ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_log (frftBase_ne_zero θ)]

/-- For `sin θ ≠ 0`, the principal-branch normalization `frftCoeff θ` lies in the open right
half-plane: `0 < (frftCoeff θ).re`. -/
theorem frftCoeff_re_pos (θ : ℝ) (_hθ : Real.sin θ ≠ 0) : 0 < (frftCoeff θ).re := by
  change 0 < (frftBase θ ^ (1 / 2 : ℂ)).re
  rw [Complex.cpow_def_of_ne_zero (frftBase_ne_zero θ), Complex.exp_re]
  have hlog_re : (Complex.log (frftBase θ) * (1 / 2 : ℂ)).re =
      Real.log ‖frftBase θ‖ / 2 := by
    simp [Complex.log_re, div_eq_mul_inv]
  have hlog_im : (Complex.log (frftBase θ) * (1 / 2 : ℂ)).im =
      Complex.arg (frftBase θ) / 2 := by
    simp [Complex.log_im, div_eq_mul_inv]
  rw [hlog_re, hlog_im]
  have habs_arg : |Complex.arg (frftBase θ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [frftBase_re]))
  rw [abs_lt] at habs_arg
  have hcos : 0 < Real.cos (Complex.arg (frftBase θ) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact mul_pos (Real.exp_pos _) hcos

/-- For `sin θ ≠ 0`, `frftCoeff θ` is nonzero. -/
theorem frftCoeff_ne_zero (θ : ℝ) (hθ : Real.sin θ ≠ 0) : frftCoeff θ ≠ 0 := by
  intro h
  have hpos := frftCoeff_re_pos θ hθ
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- At the quarter-turn `θ = π / 2`, `frftCoeff (π / 2) = 1`. -/
@[simp]
theorem frftCoeff_pi_div_two : frftCoeff (Real.pi / 2) = 1 := by
  simp [frftCoeff, Real.cos_pi_div_two]

/-- At the negative quarter-turn `θ = -π / 2`, `frftCoeff (-π / 2) = 1`. -/
@[simp]
theorem frftCoeff_neg_pi_div_two : frftCoeff (-(Real.pi / 2)) = 1 := by
  simp [frftCoeff, Real.cos_pi_div_two]

private lemma frftCoeff_neg (θ : ℝ) : frftCoeff (-θ) = star (frftCoeff θ) := by
  have hbase : frftBase (-θ) = starRingEnd ℂ (frftBase θ) := by
    simp only [frftBase, Real.cos_neg, Real.sin_neg, div_neg, Complex.ofReal_neg, mul_neg,
      sub_neg_eq_add, map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hstar_ne : starRingEnd ℂ (frftBase θ) ≠ 0 := by
    simpa [Complex.star_def] using star_ne_zero.mpr (frftBase_ne_zero θ)
  have habs_arg : |Complex.arg (frftBase θ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [frftBase_re]))
  have harg_ne_pi : Complex.arg (frftBase θ) ≠ Real.pi := by
    linarith [(abs_lt.mp habs_arg).2, Real.pi_pos]
  change frftBase (-θ) ^ (1 / 2 : ℂ) = starRingEnd ℂ (frftBase θ ^ (1 / 2 : ℂ))
  rw [hbase, Complex.cpow_def_of_ne_zero hstar_ne,
    Complex.cpow_def_of_ne_zero (frftBase_ne_zero θ), ← Complex.exp_conj,
    Complex.log_conj (frftBase θ) harg_ne_pi, map_mul, map_div₀, map_one, map_ofNat]

private lemma frftCoeff_mul_neg {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    frftCoeff θ * frftCoeff (-θ) = ((|Real.sin θ|⁻¹ : ℝ) : ℂ) := by
  rw [frftCoeff_neg, Complex.star_def, Complex.mul_conj]
  congr 1
  have hnonneg : 0 ≤ Complex.normSq (frftCoeff θ) := Complex.normSq_nonneg _
  have hinv_nonneg : 0 ≤ |Real.sin θ|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hsq_c : ((Complex.normSq (frftCoeff θ) : ℝ) : ℂ) ^ 2 =
      (((|Real.sin θ|⁻¹) ^ 2 : ℝ) : ℂ) := by
    calc ((Complex.normSq (frftCoeff θ) : ℝ) : ℂ) ^ 2
        = (frftCoeff θ * star (frftCoeff θ)) ^ 2 := by rw [Complex.star_def, Complex.mul_conj]
      _ = (frftCoeff θ) ^ 2 * star ((frftCoeff θ) ^ 2) := by
          rw [mul_pow, ← star_pow]
      _ = (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
            star (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) := by
          rw [frftCoeff_sq θ hθ]
      _ = ((1 + (Real.cos θ / Real.sin θ) ^ 2 : ℝ) : ℂ) := by
          simp only [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_I,
            Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
          linear_combination -(((Real.cos θ / Real.sin θ : ℝ) : ℂ) ^ 2) * Complex.I_sq
      _ = (((|Real.sin θ|⁻¹) ^ 2 : ℝ) : ℂ) := by
          congr 1
          rw [inv_pow, sq_abs]
          have hsc := Real.sin_sq_add_cos_sq θ
          field_simp [hθ]
          linarith
  have hsq_r : Complex.normSq (frftCoeff θ) ^ 2 = (|Real.sin θ|⁻¹) ^ 2 := by
    exact_mod_cast hsq_c
  nlinarith

/-! ### Chirp, scaling, and fractional Fourier transform on `𝓢(ℝ, ℂ)` -/

private def frftChirp (r : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (t : ℂ) ^ 2 * (r : ℂ))

private lemma hasTemperateGrowth_frftChirp (r : ℝ) : (frftChirp r).HasTemperateGrowth := by
  have heq : frftChirp r = fun t : ℝ ↦
      Complex.exp (((Real.pi * r * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
    funext t
    simp only [frftChirp]
    congr 1
    push_cast
    ring
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

private def frftChirpCLM (r : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (frftChirp r)

private lemma frftChirpCLM_apply (r : ℝ) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    frftChirpCLM r f t = frftChirp r t * f t := by
  rw [frftChirpCLM, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_frftChirp r),
    smul_eq_mul]

private lemma frftChirpCLM_neg_comp (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    frftChirpCLM (-r) (frftChirpCLM r f) = f := by
  ext t
  rw [frftChirpCLM_apply, frftChirpCLM_apply, ← mul_assoc]
  have h1 : frftChirp (-r) t * frftChirp r t = 1 := by
    simp only [frftChirp, ← Complex.exp_add]
    have hzero : Real.pi * Complex.I * (t : ℂ) ^ 2 * ((-r : ℝ) : ℂ) +
        Real.pi * Complex.I * (t : ℂ) ^ 2 * (r : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  rw [h1, one_mul]

private def frftScaleCLE {s : ℝ} (hs : s ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  { LinearEquiv.smulOfNeZero ℝ ℝ s⁻¹ (inv_ne_zero hs) with
    continuous_toFun := continuous_const_smul s⁻¹
    continuous_invFun := continuous_const_smul (s⁻¹)⁻¹ }

private def frftScaleCLM {s : ℝ} (hs : s ≠ 0) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (frftScaleCLE hs)

private lemma frftScaleCLM_apply {s : ℝ} (hs : s ≠ 0) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    frftScaleCLM hs f ξ = f (s⁻¹ * ξ) := rfl

private def fractionalFourierSchwartzOfSinNeZero (θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ
      (fun ξ : ℝ ↦ frftCoeff θ *
        Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)))) ∘L
    ((frftScaleCLM hθ) ∘L
      ((SchwartzMap.fourierTransformCLM ℂ) ∘L
        (frftChirpCLM (Real.cos θ / Real.sin θ))))

private lemma hasTemperateGrowth_frftPostMultiplier (θ : ℝ) :
    (fun ξ : ℝ ↦ frftCoeff θ *
      Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
        ((Real.cos θ / Real.sin θ : ℝ) : ℂ))).HasTemperateGrowth := by
  change (fun ξ : ℝ ↦ frftCoeff θ * frftChirp (Real.cos θ / Real.sin θ) ξ).HasTemperateGrowth
  exact (Function.HasTemperateGrowth.const (frftCoeff θ)).mul
    (hasTemperateGrowth_frftChirp (Real.cos θ / Real.sin θ))

private lemma fractionalFourierSchwartzOfSinNeZero_apply (θ : ℝ) (hθ : Real.sin θ ≠ 0)
    (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fractionalFourierSchwartzOfSinNeZero θ hθ f ξ =
      frftCoeff θ *
        Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
        (𝓕 (frftChirpCLM (Real.cos θ / Real.sin θ) f)) ((Real.sin θ)⁻¹ * ξ) := by
  simp only [fractionalFourierSchwartzOfSinNeZero, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_frftPostMultiplier θ),
    smul_eq_mul, frftScaleCLM_apply, SchwartzMap.fourierTransformCLM_apply]

/-- The fractional Fourier transform `𝓕_θ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` of angle `θ : ℝ`. -/
def fractionalFourierSchwartz (θ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := by
  classical
  exact if _ : ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi then
    ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)
  else if _ : ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi then
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv
  else
    fractionalFourierSchwartzOfSinNeZero θ (sin_ne_zero_of_not_int_mul_pi ‹_› ‹_›)

private lemma fractionalFourierSchwartz_eq_id {θ : ℝ}
    (h : ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi) :
    fractionalFourierSchwartz θ = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  unfold fractionalFourierSchwartz
  split_ifs with heven
  · rfl
  · exact absurd h heven

private lemma fractionalFourierSchwartz_eq_neg {θ : ℝ}
    (h₁ : ¬ ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi)
    (h₂ : ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi) :
    fractionalFourierSchwartz θ =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv := by
  unfold fractionalFourierSchwartz
  split_ifs with heven
  · exact absurd heven h₁
  · rfl

private lemma fractionalFourierSchwartz_eq_of_sin_ne_zero {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    fractionalFourierSchwartz θ = fractionalFourierSchwartzOfSinNeZero θ hθ := by
  have h₁ : ¬ ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi := by
    rintro ⟨k, rfl⟩
    exact hθ (sin_two_mul_int_mul_pi k)
  have h₂ : ¬ ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi := by
    rintro ⟨k, rfl⟩
    exact hθ (sin_two_mul_add_one_int_mul_pi k)
  unfold fractionalFourierSchwartz
  split_ifs with heven
  · exact absurd heven h₁
  · rfl

/-- At `θ = 2 * k * π`, the fractional Fourier transform is the identity. -/
theorem fractionalFourierSchwartz_two_mul_pi (k : ℤ) (f : 𝓢(ℝ, ℂ)) :
    fractionalFourierSchwartz (2 * (k : ℝ) * Real.pi) f = f := by
  rw [fractionalFourierSchwartz_eq_id ⟨k, rfl⟩, ContinuousLinearMap.id_apply]

/-- At `θ = (2 * k + 1) * π`, the fractional Fourier transform is spatial reflection
`ξ ↦ f (-ξ)`. -/
theorem fractionalFourierSchwartz_two_mul_add_one_pi (k : ℤ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fractionalFourierSchwartz ((2 * (k : ℝ) + 1) * Real.pi) f ξ = f (-ξ) := by
  have hk : ∃ m : ℤ, (2 * (k : ℝ) + 1) * Real.pi = (2 * (m : ℝ) + 1) * Real.pi := ⟨k, rfl⟩
  have hnot : ¬ ∃ m : ℤ, (2 * (k : ℝ) + 1) * Real.pi = 2 * (m : ℝ) * Real.pi :=
    fun h ↦ not_exists_two_mul_add_one_of_two_mul h hk
  rw [fractionalFourierSchwartz_eq_neg hnot hk]
  rfl

/-- For `sin θ ≠ 0`, `fractionalFourierSchwartz θ` is given by the oscillatory quadratic-phase
integral formula. -/
theorem fractionalFourierSchwartz_apply_of_sin_ne_zero {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fractionalFourierSchwartz θ f ξ =
      frftCoeff θ *
        ∫ t : ℝ, f t *
          Complex.exp (Real.pi * Complex.I *
            (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
              2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹)) := by
  rw [fractionalFourierSchwartz_eq_of_sin_ne_zero hθ, fractionalFourierSchwartzOfSinNeZero_apply,
    SchwartzMap.fourier_coe, Real.fourier_eq, mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [frftChirpCLM_apply]
  change Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
      (𝐞 (-inner ℝ t ((Real.sin θ)⁻¹ * ξ)) • (frftChirp (Real.cos θ / Real.sin θ) t * f t)) =
    f t * Complex.exp (Real.pi * Complex.I *
      (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
        2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
  simp only [frftChirp]
  calc Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
        (Complex.exp (((2 * Real.pi * (-((Real.sin θ)⁻¹ * ξ * t)) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Real.pi * Complex.I * (t : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
            f t))
      = f t * (Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
            ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
          Complex.exp (((2 * Real.pi * (-((Real.sin θ)⁻¹ * ξ * t)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Real.pi * Complex.I * (t : ℂ) ^ 2 *
            ((Real.cos θ / Real.sin θ : ℝ) : ℂ))) := by ring
    _ = _ := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- At `θ = π / 2`, `fractionalFourierSchwartz (π / 2)` coincides with the Fourier transform `𝓕`. -/
theorem fractionalFourierSchwartz_pi_div_two (f : 𝓢(ℝ, ℂ)) :
    fractionalFourierSchwartz (Real.pi / 2) f = 𝓕 f := by
  ext ξ
  rw [fractionalFourierSchwartz_apply_of_sin_ne_zero (by simp), frftCoeff_pi_div_two, one_mul,
    SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_comm (f t)]
  congr 2
  push_cast
  ring

/-- At `θ = -π / 2`, `fractionalFourierSchwartz (-π / 2)` coincides with the inverse Fourier
transform `𝓕⁻`. -/
theorem fractionalFourierSchwartz_neg_pi_div_two (f : 𝓢(ℝ, ℂ)) :
    fractionalFourierSchwartz (-(Real.pi / 2)) f = 𝓕⁻ f := by
  ext ξ
  rw [fractionalFourierSchwartz_apply_of_sin_ne_zero (by simp), frftCoeff_neg_pi_div_two, one_mul,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
    Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, mul_comm (f t)]
  congr 2
  push_cast
  ring

private lemma norm_frftKernel (θ ξ t : ℝ) :
    ‖Complex.exp (Real.pi * Complex.I *
      (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
        2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))‖ = 1 := by
  have hexp : Real.pi * Complex.I *
      (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
        2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹) =
      ((Real.pi * (((ξ ^ 2 + t ^ 2) * (Real.cos θ / Real.sin θ) -
        2 * t * ξ * (Real.sin θ)⁻¹) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Symmetry (bilinear self-adjointness) of `fractionalFourierSchwartz θ` on `𝓢(ℝ, ℂ)`:
`∫ ξ, fractionalFourierSchwartz θ f ξ * g ξ = ∫ t, f t * fractionalFourierSchwartz θ g t`. -/
theorem integral_fractionalFourierSchwartz_mul (θ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ∫ ξ : ℝ, fractionalFourierSchwartz θ f ξ * g ξ =
      ∫ t : ℝ, f t * fractionalFourierSchwartz θ g t := by
  by_cases h₁ : ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi
  · obtain ⟨k, rfl⟩ := h₁
    simp [fractionalFourierSchwartz_two_mul_pi]
  · by_cases h₂ : ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi
    · obtain ⟨k, rfl⟩ := h₂
      simp only [fractionalFourierSchwartz_two_mul_add_one_pi]
      rw [← integral_neg_eq_self (fun t : ℝ ↦ f t * g (-t))]
      simp
    · have hθ : Real.sin θ ≠ 0 := sin_ne_zero_of_not_int_mul_pi h₁ h₂
      simp_rw [fractionalFourierSchwartz_apply_of_sin_ne_zero hθ]
      set K : ℝ → ℝ → ℂ := fun ξ t ↦
        Complex.exp (Real.pi * Complex.I *
          (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
            2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))
      have hint_prod : Integrable (fun p : ℝ × ℝ ↦ f p.2 * K p.1 p.2 * g p.1)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        refine (g.integrable.norm.mul_prod f.integrable.norm).mono'
          (by fun_prop) (.of_forall fun p ↦ ?_)
        dsimp only [K]
        simp only [norm_mul, norm_frftKernel, mul_one, mul_comm ‖f p.2‖ ‖g p.1‖]
        exact le_rfl
      calc ∫ ξ : ℝ, (frftCoeff θ * ∫ t : ℝ, f t * K ξ t) * g ξ
          = frftCoeff θ * ∫ ξ : ℝ, ∫ t : ℝ, f t * K ξ t * g ξ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
            dsimp only
            rw [mul_assoc, ← integral_mul_const]
        _ = frftCoeff θ * ∫ t : ℝ, ∫ ξ : ℝ, f t * K ξ t * g ξ := by
            rw [integral_integral_swap hint_prod]
        _ = ∫ t : ℝ, f t * (frftCoeff θ * ∫ ξ : ℝ, g ξ * K t ξ) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            dsimp only
            have hK_symm : ∀ ξ : ℝ, f t * K ξ t * g ξ = (f t) * (g ξ * K t ξ) := fun ξ ↦ by
              have hK : K ξ t = K t ξ := by
                simp only [K]
                congr 2
                ring
              rw [hK]
              ring
            simp_rw [hK_symm, integral_const_mul]
            ring

/-! ### Inversion on `𝓢(ℝ, ℂ)` -/

private lemma fourier_frftScaleCLM {s : ℝ} (hs : s ≠ 0) (h : 𝓢(ℝ, ℂ)) (η : ℝ) :
    (𝓕 (frftScaleCLM hs h)) η = ((|s| : ℝ) : ℂ) * (𝓕 h) (s * η) := by
  have hfn : (⇑(frftScaleCLM hs h) : ℝ → ℂ) = fun x : ℝ ↦ h (s⁻¹ • x) := by
    funext x
    rw [frftScaleCLM_apply, smul_eq_mul]
  rw [SchwartzMap.fourier_coe, hfn, TauCeti.fourier_comp_smul (h : ℝ → ℂ) s⁻¹ η]
  simp only [Module.finrank_self, pow_one, abs_inv, inv_inv, Complex.real_smul, smul_eq_mul,
    ← SchwartzMap.fourier_coe]

/-- Left inversion of the fractional Fourier transform on Schwartz space:
`fractionalFourierSchwartz (-θ) (fractionalFourierSchwartz θ f) = f`. -/
theorem fractionalFourierSchwartz_neg_comp (θ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    fractionalFourierSchwartz (-θ) (fractionalFourierSchwartz θ f) = f := by
  by_cases h₁ : ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi
  · obtain ⟨k, rfl⟩ := h₁
    have hneg : -(2 * (k : ℝ) * Real.pi) = 2 * ((-k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [fractionalFourierSchwartz_two_mul_pi, hneg, fractionalFourierSchwartz_two_mul_pi]
  · by_cases h₂ : ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi
    · obtain ⟨k, rfl⟩ := h₂
      have hneg : -((2 * (k : ℝ) + 1) * Real.pi) = (2 * ((-k - 1 : ℤ) : ℝ) + 1) * Real.pi := by
        push_cast; ring
      ext ξ
      rw [hneg, fractionalFourierSchwartz_two_mul_add_one_pi,
        fractionalFourierSchwartz_two_mul_add_one_pi, neg_neg]
    · have hθ : Real.sin θ ≠ 0 := sin_ne_zero_of_not_int_mul_pi h₁ h₂
      have hneg_θ : Real.sin (-θ) ≠ 0 := by rw [Real.sin_neg]; exact neg_ne_zero.mpr hθ
      have hcot : Real.cos (-θ) / Real.sin (-θ) = -(Real.cos θ / Real.sin θ) := by
        rw [Real.cos_neg, Real.sin_neg, div_neg]
      ext x
      rw [fractionalFourierSchwartz_eq_of_sin_ne_zero hθ,
        fractionalFourierSchwartz_eq_of_sin_ne_zero hneg_θ,
        fractionalFourierSchwartzOfSinNeZero_apply]
      have hchirp_cancel :
          frftChirpCLM (Real.cos (-θ) / Real.sin (-θ))
            (fractionalFourierSchwartzOfSinNeZero θ hθ f) =
          (frftCoeff θ) •
            (frftScaleCLM hθ (SchwartzMap.fourierTransformCLM ℂ
              (frftChirpCLM (Real.cos θ / Real.sin θ) f))) := by
        ext ξ
        rw [hcot, frftChirpCLM_apply, fractionalFourierSchwartzOfSinNeZero_apply,
          smul_apply, smul_eq_mul]
        have h1 : frftChirp (-(Real.cos θ / Real.sin θ)) ξ *
            (frftCoeff θ *
              Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                ((Real.cos θ / Real.sin θ : ℝ) : ℂ))) = frftCoeff θ := by
          simp only [frftChirp]
          calc Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                ((-(Real.cos θ / Real.sin θ) : ℝ) : ℂ)) *
                (frftCoeff θ * Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                  ((Real.cos θ / Real.sin θ : ℝ) : ℂ)))
              = frftCoeff θ * (Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                  ((-(Real.cos θ / Real.sin θ) : ℝ) : ℂ)) *
                  Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                    ((Real.cos θ / Real.sin θ : ℝ) : ℂ))) := by ring
            _ = frftCoeff θ := by
                rw [← Complex.exp_add]
                have hz : Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                    ((-(Real.cos θ / Real.sin θ) : ℝ) : ℂ) +
                    Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                      ((Real.cos θ / Real.sin θ : ℝ) : ℂ) = 0 := by
                  push_cast
                  ring
                rw [hz, Complex.exp_zero, mul_one]
        calc frftChirp (-(Real.cos θ / Real.sin θ)) ξ *
              (frftCoeff θ *
                Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                  ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
                (𝓕 (frftChirpCLM (Real.cos θ / Real.sin θ) f)) ((Real.sin θ)⁻¹ * ξ))
            = (frftChirp (-(Real.cos θ / Real.sin θ)) ξ *
                (frftCoeff θ *
                  Complex.exp (Real.pi * Complex.I * (ξ : ℂ) ^ 2 *
                    ((Real.cos θ / Real.sin θ : ℝ) : ℂ)))) *
                (𝓕 (frftChirpCLM (Real.cos θ / Real.sin θ) f)) ((Real.sin θ)⁻¹ * ξ) := by ring
          _ = frftCoeff θ *
                (𝓕 (frftChirpCLM (Real.cos θ / Real.sin θ) f)) ((Real.sin θ)⁻¹ * ξ) := by
              rw [h1]
          _ = _ := rfl
      rw [hchirp_cancel, FourierTransform.fourier_smul, smul_apply, smul_eq_mul,
        fourier_frftScaleCLM hθ, SchwartzMap.fourierTransformCLM_apply]
      have harg_eq : Real.sin θ * ((Real.sin (-θ))⁻¹ * x) = -x := by
        rw [Real.sin_neg]
        field_simp [hθ]
      have hinv : (𝓕 (𝓕 (frftChirpCLM (Real.cos θ / Real.sin θ) f))) (-x) =
          (𝓕⁻ (𝓕 (frftChirpCLM (Real.cos θ / Real.sin θ) f))) x := rfl
      rw [harg_eq, hinv, FourierTransform.fourierInv_fourier_eq]
      have hpost_chirp :
          Complex.exp (Real.pi * Complex.I * (x : ℂ) ^ 2 *
            ((Real.cos (-θ) / Real.sin (-θ) : ℝ) : ℂ)) *
            (frftChirpCLM (Real.cos θ / Real.sin θ) f x) = f x := by
        have hstep := DFunLike.congr_fun
          (frftChirpCLM_neg_comp (Real.cos θ / Real.sin θ) f) x
        rw [frftChirpCLM_apply, ← hcot] at hstep
        exact hstep
      calc frftCoeff (-θ) *
            Complex.exp (Real.pi * Complex.I * (x : ℂ) ^ 2 *
              ((Real.cos (-θ) / Real.sin (-θ) : ℝ) : ℂ)) *
            (frftCoeff θ *
              (((|Real.sin θ| : ℝ) : ℂ) * (frftChirpCLM (Real.cos θ / Real.sin θ) f x)))
          = ((frftCoeff θ * frftCoeff (-θ)) * ((|Real.sin θ| : ℝ) : ℂ)) *
              (Complex.exp (Real.pi * Complex.I * (x : ℂ) ^ 2 *
                ((Real.cos (-θ) / Real.sin (-θ) : ℝ) : ℂ)) *
                (frftChirpCLM (Real.cos θ / Real.sin θ) f x)) := by ring
        _ = (1 : ℂ) * f x := by
            rw [frftCoeff_mul_neg hθ, hpost_chirp, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (abs_pos.mpr hθ).ne', Complex.ofReal_one]
        _ = f x := one_mul _

/-- Right inversion of the fractional Fourier transform on Schwartz space:
`fractionalFourierSchwartz θ (fractionalFourierSchwartz (-θ) f) = f`. -/
theorem fractionalFourierSchwartz_comp_neg (θ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    fractionalFourierSchwartz θ (fractionalFourierSchwartz (-θ) f) = f := by
  simpa using fractionalFourierSchwartz_neg_comp (-θ) f

/-! ### Action on Gaussian Gabor atoms -/

private lemma hasTemperateGrowth_negMod (ω : ℝ) :
    (fun t : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))).HasTemperateGrowth := by
  have heq : (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))) =
      fun t : ℝ ↦ Complex.exp (((-2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    congr 1
    push_cast
    ring
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- Time-frequency shifted Gaussian Gabor atom
`t ↦ exp(-2π i t ω) * gaussianWindow (t - x)` in `𝓢(ℝ, ℂ)`. -/
def gaborAtomSchwartz (x ω : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)))
    (gaussianWindowSchwartz.compSubConstCLM ℂ x)

/-- Definitional unfolding of `gaborAtomSchwartz`. -/
theorem gaborAtomSchwartz_def (x ω : ℝ) :
    gaborAtomSchwartz x ω =
      SchwartzMap.smulLeftCLM ℂ
        (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)))
        (gaussianWindowSchwartz.compSubConstCLM ℂ x) := by
  rfl

/-- Pointwise evaluation of `gaborAtomSchwartz`. -/
@[simp, grind =]
theorem gaborAtomSchwartz_apply (x ω t : ℝ) :
    gaborAtomSchwartz x ω t =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) * gaussianWindow (t - x) := by
  rw [gaborAtomSchwartz_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_negMod ω),
    smul_eq_mul, SchwartzMap.compSubConstCLM_apply, coe_gaussianWindowSchwartz]

/-- Coercion of `gaborAtomSchwartz x ω` to `ℝ → ℂ`. -/
theorem coe_gaborAtomSchwartz (x ω : ℝ) :
    ((gaborAtomSchwartz x ω : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) *
        gaussianWindow (t - x) :=
  funext (gaborAtomSchwartz_apply x ω)

/-- At `(x, ω) = (0, 0)`, the Gaussian Gabor atom reduces to `gaussianWindowSchwartz`. -/
@[simp]
theorem gaborAtomSchwartz_zero_zero : gaborAtomSchwartz 0 0 = gaussianWindowSchwartz := by
  ext t
  simp [gaborAtomSchwartz_apply]

private lemma frftCoeff_mul_inv_cpow_half (θ : ℝ) :
    frftCoeff θ * ((Real.pi : ℂ) /
      ((Real.pi : ℂ) * (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)))) ^ (1 / 2 : ℂ) =
      1 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdiv : (Real.pi : ℂ) / ((Real.pi : ℂ) * frftBase θ) = (frftBase θ)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
  change frftBase θ ^ (1 / 2 : ℂ) *
    ((Real.pi : ℂ) / ((Real.pi : ℂ) * frftBase θ)) ^ (1 / 2 : ℂ) = 1
  rw [hdiv, Complex.cpow_def_of_ne_zero (frftBase_ne_zero θ),
    Complex.cpow_def_of_ne_zero (inv_ne_zero (frftBase_ne_zero θ)), ← Complex.exp_add]
  have habs_arg : |Complex.arg (frftBase θ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [frftBase_re]))
  have harg_ne_pi : Complex.arg (frftBase θ) ≠ Real.pi := by
    linarith [(abs_lt.mp habs_arg).2, Real.pi_pos]
  rw [Complex.log_inv (frftBase θ) harg_ne_pi]
  have hzero : Complex.log (frftBase θ) * (1 / 2 : ℂ) +
      (-Complex.log (frftBase θ)) * (1 / 2 : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

private lemma inv_one_sub_I_mul_cos_div_sin {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (1 - Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)))⁻¹ =
      (Real.sin θ : ℂ) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) := by
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  have htrig : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  refine inv_eq_of_mul_eq_one_right ?_
  calc (1 - Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ))) *
        ((Real.sin θ : ℂ) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)))
      = ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) *
          ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) := by
        field_simp [hsin_ne]
    _ = (Real.sin θ : ℂ) ^ 2 - Complex.I ^ 2 * (Real.cos θ : ℂ) ^ 2 := by ring
    _ = 1 := by linear_combination htrig - (Real.cos θ : ℂ) ^ 2 * Complex.I_sq

private lemma frft_gaussian_atom_exponent {θ : ℝ} (hθ : Real.sin θ ≠ 0) (x ω ξ : ℝ) :
    let b : ℂ := -(Real.pi : ℂ) * (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ))
    let c : ℂ := 2 * (Real.pi : ℂ) *
      ((x : ℂ) - Complex.I * ((ω : ℂ) + (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))
    let d : ℂ := -(Real.pi : ℂ) * (x : ℂ) ^ 2 +
      (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)
    d - c ^ 2 / (4 * b) =
      (Real.pi * Complex.I * ((x : ℂ) ^ 2 - (ω : ℂ) ^ 2) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) -
        2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) * (Real.sin θ : ℂ) ^ 2) +
      (-2 * Real.pi * Complex.I * (ξ : ℂ) * (((planarRotation θ (x, ω)).2 : ℝ) : ℂ) +
        (-(Real.pi : ℂ) * (((ξ : ℂ) - (((planarRotation θ (x, ω)).1 : ℝ) : ℂ)) ^ 2))) := by
  intro b c d
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hquot : c ^ 2 / (4 * b) =
      -(Real.pi : ℂ) *
        ((x : ℂ) - Complex.I * ((ω : ℂ) + (ξ : ℂ) * ((Real.sin θ : ℂ))⁻¹)) ^ 2 *
        ((Real.sin θ : ℂ) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))) := by
    simp only [b, c, Complex.ofReal_div]
    rw [div_eq_mul_inv, mul_inv, mul_inv, ← inv_one_sub_I_mul_cos_div_sin hθ]
    field_simp [hpi_ne]
    ring
  rw [hquot]
  simp only [d, planarRotation_apply, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]
  field_simp [hsin_ne]
  have htrig : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, hI2]
    ring
  linear_combination
    (-2 * (x : ℂ) * (Real.sin θ : ℂ) * (ξ : ℂ) * (Real.cos θ : ℂ) -
      2 * (x : ℂ) * (Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ) * (ω : ℂ) +
      (Real.sin θ : ℂ) * (ξ : ℂ) ^ 2 +
      2 * (Real.sin θ : ℂ) ^ 2 * (ξ : ℂ) * (ω : ℂ) +
      (Real.sin θ : ℂ) ^ 3 * (ω : ℂ) ^ 2) * hI2 +
    (2 * (Real.sin θ : ℂ) * (ξ : ℂ) * (Real.cos θ : ℂ) * (ω : ℂ) +
      (Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ) * (ω : ℂ) ^ 2 +
      (ξ : ℂ) ^ 2 * (Real.cos θ : ℂ)) * hI3 +
    ((x : ℂ) ^ 2 * (Real.sin θ : ℂ)) * htrig

/-- Exact phase-space covariance of `fractionalFourierSchwartz θ` on Gaussian Gabor atoms
`t ↦ exp(-2π i t ω) * gaussianWindow (t - x)`. -/
theorem fractionalFourierSchwartz_modulate_neg_translate_gaussianWindow (θ x ω ξ : ℝ) :
    fractionalFourierSchwartz θ (gaborAtomSchwartz x ω) ξ =
      Complex.exp (Real.pi * Complex.I * (x ^ 2 - ω ^ 2) * Real.sin θ * Real.cos θ -
        2 * Real.pi * Complex.I * x * ω * Real.sin θ ^ 2) *
        (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) *
          ((planarRotation θ (x, ω)).2 : ℝ)) *
          gaussianWindow (ξ - (planarRotation θ (x, ω)).1)) := by
  by_cases h₁ : ∃ k : ℤ, θ = 2 * (k : ℝ) * Real.pi
  · obtain ⟨k, rfl⟩ := h₁
    rw [fractionalFourierSchwartz_two_mul_pi]
    simp [gaborAtomSchwartz_apply, sin_two_mul_int_mul_pi, cos_two_mul_int_mul_pi]
  · by_cases h₂ : ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi
    · obtain ⟨k, rfl⟩ := h₂
      rw [fractionalFourierSchwartz_two_mul_add_one_pi]
      simp only [gaborAtomSchwartz_apply, planarRotation_apply,
        sin_two_mul_add_one_int_mul_pi, cos_two_mul_add_one_int_mul_pi]
      have hphase : Real.pi * Complex.I * ((x : ℂ) ^ 2 - (ω : ℂ) ^ 2) *
          ((0 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) -
          2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) * ((0 : ℝ) : ℂ) ^ 2 = 0 := by
        simp
      have harg : -2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (ω : ℂ) =
          -2 * Real.pi * Complex.I * (ξ : ℂ) * ((x * 0 + ω * -1 : ℝ) : ℂ) := by
        push_cast
        ring
      have hsub : -ξ - x = -(ξ - (x * -1 - ω * 0)) := by ring
      rw [hphase, Complex.exp_zero, one_mul, harg, hsub, gaussianWindow_neg]
    · have hθ : Real.sin θ ≠ 0 := sin_ne_zero_of_not_int_mul_pi h₁ h₂
      rw [fractionalFourierSchwartz_apply_of_sin_ne_zero hθ]
      set b : ℂ := -(Real.pi : ℂ) * (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ))
      set c : ℂ := 2 * (Real.pi : ℂ) *
        ((x : ℂ) - Complex.I * ((ω : ℂ) + (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))
      set d : ℂ := -(Real.pi : ℂ) * (x : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)
      have hb_re : b.re < 0 := by
        simp only [b, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul,
          mul_one]
        linarith [Real.pi_pos]
      have hint_eq :
          (∫ t : ℝ, gaborAtomSchwartz x ω t *
            Complex.exp (Real.pi * Complex.I *
              (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
                2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))) =
          (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            ∫ t : ℝ, Complex.exp (b * (t : ℂ) ^ 2 + c * (t : ℂ) + d) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [gaborAtomSchwartz_apply, gaussianWindow_apply]
        calc (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) *
              ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
                Complex.exp (-((Real.pi * (t - x) ^ 2 : ℝ) : ℂ)))) *
              Complex.exp (Real.pi * Complex.I *
                (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
                  2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))
            = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
                (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) *
                  Complex.exp (-((Real.pi * (t - x) ^ 2 : ℝ) : ℂ)) *
                  Complex.exp (Real.pi * Complex.I *
                    (((ξ : ℂ) ^ 2 + (t : ℂ) ^ 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) -
                      2 * (t : ℂ) * (ξ : ℂ) * ((Real.sin θ : ℝ) : ℂ)⁻¹))) := by ring
          _ = _ := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 2
              simp only [b, c, d]
              push_cast
              ring
      rw [hint_eq, integral_cexp_quadratic hb_re c d]
      have hcoeff : frftCoeff θ * (((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)) = 1 := by
        have hnegb : -b =
            (Real.pi : ℂ) * (1 - Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) := by
          simp [b]
        rw [hnegb]
        exact frftCoeff_mul_inv_cpow_half θ
      calc frftCoeff θ *
            ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
              (((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) * Complex.exp (d - c ^ 2 / (4 * b))))
          = (frftCoeff θ * (((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ))) *
              (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (d - c ^ 2 / (4 * b)) := by ring
        _ = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (d - c ^ 2 / (4 * b)) := by
            rw [hcoeff, one_mul]
        _ = _ := by
            rw [frft_gaussian_atom_exponent hθ x ω ξ, Complex.exp_add, Complex.exp_add,
              gaussianWindow_apply]
            have hexp_eq :
                Complex.exp (-(Real.pi : ℂ) *
                  (((ξ : ℂ) - (((planarRotation θ (x, ω)).1 : ℝ) : ℂ)) ^ 2)) =
                Complex.exp (-((Real.pi * (ξ - (planarRotation θ (x, ω)).1) ^ 2 : ℝ) : ℂ)) := by
              congr 1
              push_cast
              ring
            rw [hexp_eq]
            ring

/-- The normalized Gaussian window is an eigenfunction of `fractionalFourierSchwartz θ` with
eigenvalue `1` for every `θ : ℝ`. -/
theorem fractionalFourierSchwartz_gaussianWindowSchwartz (θ : ℝ) :
    fractionalFourierSchwartz θ gaussianWindowSchwartz = gaussianWindowSchwartz := by
  ext ξ
  rw [← gaborAtomSchwartz_zero_zero,
    fractionalFourierSchwartz_modulate_neg_translate_gaussianWindow]
  simp

/-! ### Fractional Fourier transform on tempered distributions and Gabor covariance -/

/-- The fractional Fourier transform `𝓕_θ : TemperedDistribution ℝ ℂ →L[ℂ] TemperedDistribution ℝ ℂ`
defined by duality `(𝓕_θ u)(f) = u(𝓕_θ f)`. -/
def fractionalFourierDist (θ : ℝ) : TemperedDistribution ℝ ℂ →L[ℂ] TemperedDistribution ℝ ℂ :=
  PointwiseConvergenceCLM.precomp ℂ (fractionalFourierSchwartz θ)

/-- Definitional unfolding of `fractionalFourierDist`. -/
theorem fractionalFourierDist_def (θ : ℝ) :
    fractionalFourierDist θ = PointwiseConvergenceCLM.precomp ℂ (fractionalFourierSchwartz θ) := by
  rfl

/-- Evaluation of `fractionalFourierDist θ u` on a Schwartz test function `f`. -/
@[simp, grind =]
theorem fractionalFourierDist_apply (θ : ℝ) (u : TemperedDistribution ℝ ℂ) (f : 𝓢(ℝ, ℂ)) :
    fractionalFourierDist θ u f = u (fractionalFourierSchwartz θ f) := by
  rfl

/-- At `θ = π / 2`, `fractionalFourierDist (π / 2)` coincides with the distributional Fourier
transform `𝓕`. -/
theorem fractionalFourierDist_pi_div_two_eq_fourier (u : TemperedDistribution ℝ ℂ) :
    fractionalFourierDist (Real.pi / 2) u = 𝓕 u := by
  ext f
  simp [fractionalFourierSchwartz_pi_div_two]

/-- At `θ = -π / 2`, `fractionalFourierDist (-π / 2)` coincides with the distributional inverse
Fourier transform `𝓕⁻`. -/
theorem fractionalFourierDist_neg_pi_div_two_eq_fourierInv (u : TemperedDistribution ℝ ℂ) :
    fractionalFourierDist (-(Real.pi / 2)) u = 𝓕⁻ u := by
  ext f
  simp [fractionalFourierSchwartz_neg_pi_div_two]

/-- Left inversion of `fractionalFourierDist θ` on `TemperedDistribution ℝ ℂ`. -/
theorem fractionalFourierDist_neg_comp (θ : ℝ) (u : TemperedDistribution ℝ ℂ) :
    fractionalFourierDist (-θ) (fractionalFourierDist θ u) = u := by
  ext f
  simp [fractionalFourierSchwartz_comp_neg]

/-- Right inversion of `fractionalFourierDist θ` on `TemperedDistribution ℝ ℂ`. -/
theorem fractionalFourierDist_comp_neg (θ : ℝ) (u : TemperedDistribution ℝ ℂ) :
    fractionalFourierDist θ (fractionalFourierDist (-θ) u) = u := by
  ext f
  simp [fractionalFourierSchwartz_neg_comp]

/-- Compatibility of `fractionalFourierDist θ` with the canonical embedding of `𝓢(ℝ, ℂ)` into
`TemperedDistribution ℝ ℂ`. -/
theorem fractionalFourierDist_toTemperedDistributionCLM (θ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    fractionalFourierDist θ (f.toTemperedDistributionCLM ℝ ℂ volume) =
      (fractionalFourierSchwartz θ f).toTemperedDistributionCLM ℝ ℂ volume := by
  ext g
  simp only [fractionalFourierDist_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply,
    smul_eq_mul]
  exact integral_fractionalFourierSchwartz_mul θ g f

/-- Distributional Gabor transform `V_φ u (x, ω)` evaluating a tempered distribution
`u : TemperedDistribution ℝ ℂ` on the time-frequency shifted Gaussian atom
`gaborAtomSchwartz x ω`. -/
def gaborDist (u : TemperedDistribution ℝ ℂ) (x ω : ℝ) : ℂ :=
  u (gaborAtomSchwartz x ω)

/-- Definitional unfolding of `gaborDist`. -/
theorem gaborDist_def (u : TemperedDistribution ℝ ℂ) (x ω : ℝ) :
    gaborDist u x ω = u (gaborAtomSchwartz x ω) := by
  rfl

/-- Pointwise evaluation of `gaborDist`. -/
@[simp, grind =]
theorem gaborDist_apply (u : TemperedDistribution ℝ ℂ) (x ω : ℝ) :
    gaborDist u x ω = u (gaborAtomSchwartz x ω) := by
  rfl

/-- Exact phase-space covariance of the distributional Gabor transform under
`fractionalFourierDist`:
`V_φ (𝓕_θ u) (x, ω)` equals a unimodular phase times `V_φ u (R_θ (x, ω))`. -/
theorem gaborDist_fractionalFourierDist (θ : ℝ) (u : TemperedDistribution ℝ ℂ) (x ω : ℝ) :
    gaborDist (fractionalFourierDist θ u) x ω =
      Complex.exp (Real.pi * Complex.I * (x ^ 2 - ω ^ 2) * Real.sin θ * Real.cos θ -
        2 * Real.pi * Complex.I * x * ω * Real.sin θ ^ 2) *
        gaborDist u (planarRotation θ (x, ω)).1 (planarRotation θ (x, ω)).2 := by
  set α : ℂ := Complex.exp (Real.pi * Complex.I * (x ^ 2 - ω ^ 2) * Real.sin θ * Real.cos θ -
    2 * Real.pi * Complex.I * x * ω * Real.sin θ ^ 2)
  have hatom : fractionalFourierSchwartz θ (gaborAtomSchwartz x ω) =
      α • gaborAtomSchwartz (planarRotation θ (x, ω)).1 (planarRotation θ (x, ω)).2 := by
    ext ξ
    rw [fractionalFourierSchwartz_modulate_neg_translate_gaussianWindow, smul_apply,
      smul_eq_mul, gaborAtomSchwartz_apply]
  rw [gaborDist_apply, fractionalFourierDist_apply, hatom, map_smul, smul_eq_mul, gaborDist_apply]

/-- Magnitude invariance of the distributional Gabor spectrogram under planar phase-space rotation:
`‖V_φ (𝓕_θ u) (x, ω)‖ = ‖V_φ u (R_θ (x, ω))‖`. -/
theorem norm_gaborDist_fractionalFourierDist (θ : ℝ) (u : TemperedDistribution ℝ ℂ) (x ω : ℝ) :
    ‖gaborDist (fractionalFourierDist θ u) x ω‖ =
      ‖gaborDist u (planarRotation θ (x, ω)).1 (planarRotation θ (x, ω)).2‖ := by
  rw [gaborDist_fractionalFourierDist, norm_mul]
  have hphase : ‖Complex.exp (Real.pi * Complex.I * (x ^ 2 - ω ^ 2) * Real.sin θ * Real.cos θ -
      2 * Real.pi * Complex.I * x * ω * Real.sin θ ^ 2)‖ = 1 := by
    have hexp : Real.pi * Complex.I * ((x : ℂ) ^ 2 - (ω : ℂ) ^ 2) * (Real.sin θ : ℂ) *
          (Real.cos θ : ℂ) -
        2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) * (Real.sin θ : ℂ) ^ 2 =
        ((Real.pi * (x ^ 2 - ω ^ 2) * Real.sin θ * Real.cos θ -
          2 * Real.pi * x * ω * Real.sin θ ^ 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [hphase, one_mul]

/-- Agreement of `gaborDist` on temperate-growth functions `f : ℝ → ℂ` with
`stftFun gaussianWindow`. -/
theorem gaborDist_toTemperedDistribution_eq_stftFun {f : ℝ → ℂ} (hf : f.HasTemperateGrowth)
    (x ω : ℝ) :
    gaborDist (hf.toTemperedDistribution volume) x ω = stftFun gaussianWindow f x ω := by
  simp only [gaborDist_apply, Function.HasTemperateGrowth.toTemperedDistribution_apply,
    stftFun_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [gaborAtomSchwartz_apply, smul_eq_mul, star_gaussianWindow]
  ring

/-- Agreement of `gaborDist` on `Lp ℂ p volume` (`1 ≤ p`) with `stftFun gaussianWindow`. -/
theorem gaborDist_lpToTemperedDistribution_eq_stftFun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure ℝ)) (x ω : ℝ) :
    gaborDist (Lp.toTemperedDistribution f) x ω = stftFun gaussianWindow (f : ℝ → ℂ) x ω := by
  simp only [gaborDist_apply, Lp.toTemperedDistribution_apply, stftFun_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [gaborAtomSchwartz_apply, smul_eq_mul, star_gaussianWindow]
  ring

/-- Agreement of `gaborDist` on Schwartz functions `f : 𝓢(ℝ, ℂ)` with `stftFun gaussianWindow`. -/
theorem gaborDist_schwartzToTemperedDistribution_eq_stftFun (f : 𝓢(ℝ, ℂ)) (x ω : ℝ) :
    gaborDist (f.toTemperedDistributionCLM ℝ ℂ volume) x ω = stftFun gaussianWindow f x ω := by
  simp only [gaborDist_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply, stftFun_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [gaborAtomSchwartz_apply, smul_eq_mul, star_gaussianWindow]
  ring

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness: `fractionalFourierSchwartz θ` acts non-trivially on
`gaussianWindowSchwartz`. -/
theorem fractionalFourierSchwartz_gaussianWindowSchwartz_ne_zero (θ : ℝ) :
    fractionalFourierSchwartz θ gaussianWindowSchwartz ≠ 0 := by
  rw [fractionalFourierSchwartz_gaussianWindowSchwartz]
  intro h
  have h0 := congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ φ 0) h
  simp only [coe_gaussianWindowSchwartz, zero_apply] at h0
  exact gaussianWindow_ne_zero 0 h0

/-- Non-vacuity witness: the distributional Gabor transform of `gaussianWindowSchwartz` at
`(0, 0)` equals `1`. -/
theorem gaborDist_gaussianWindow_zero_zero :
    gaborDist (gaussianWindowSchwartz.toTemperedDistributionCLM ℝ ℂ volume) 0 0 = 1 := by
  rw [gaborDist_schwartzToTemperedDistribution_eq_stftFun, stftFun_apply,
    coe_gaussianWindowSchwartz]
  have hpt : (fun t : ℝ ↦ gaussianWindow t * star (gaussianWindow (t - 0)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((Real.sqrt 2 * Real.exp (-(2 * Real.pi) * t ^ 2) : ℝ) : ℂ) := by
    funext t
    rw [sub_zero, star_gaussianWindow]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, gaussianWindow_apply,
      Complex.ofReal_mul]
    have hsqrt : (((Real.sqrt 2 : ℝ) : ℂ)) =
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two,
        show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hexp : -(↑Real.pi * ↑(t ^ 2)) + -(↑Real.pi * ↑(t ^ 2)) =
        ((-(2 * Real.pi) * t ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(↑Real.pi * ↑(t ^ 2))) *
          ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(↑Real.pi * ↑(t ^ 2))))
        = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (Complex.exp (-(↑Real.pi * ↑(t ^ 2))) *
              Complex.exp (-(↑Real.pi * ↑(t ^ 2)))) := by ring
      _ = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((-(2 * Real.pi) * t ^ 2 : ℝ) : ℂ) := by
          rw [← hsqrt, ← Complex.exp_add, hexp]
      _ = _ := by
          rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [hpt, integral_complex_ofReal]
  rw [integral_const_mul, integral_gaussian (2 * Real.pi),
    show Real.pi / (2 * Real.pi) = 2⁻¹ by field_simp [Real.pi_ne_zero],
    Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', Complex.ofReal_one]

/-- Non-vacuity witness on a singular tempered distribution: the distributional Gabor transform
of the Dirac mass `δ₀` evaluates to `gaussianWindow (-x)`. -/
theorem gaborDist_delta_zero (x ω : ℝ) :
    gaborDist (TemperedDistribution.delta (0 : ℝ)) x ω = gaussianWindow (-x) := by
  simp [gaborDist_apply, gaborAtomSchwartz_apply]

/-- Non-vacuity witness: the Gabor spectrogram of `𝓕_θ δ₀` at `(x, ω)` equals the Gaussian profile
evaluated at the first rotated coordinate `-(planarRotation θ (x, ω)).1`. -/
theorem norm_gaborDist_fractionalFourierDist_delta_zero (θ x ω : ℝ) :
    ‖gaborDist (fractionalFourierDist θ (TemperedDistribution.delta (0 : ℝ))) x ω‖ =
      ‖gaussianWindow (-(planarRotation θ (x, ω)).1)‖ := by
  rw [norm_gaborDist_fractionalFourierDist, gaborDist_delta_zero]

end Gabor
