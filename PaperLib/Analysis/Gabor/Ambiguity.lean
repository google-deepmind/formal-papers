module

public import PaperLib.Analysis.Gabor.Moyal

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Ambiguity Function, Sussman Phase Uniqueness, and Multidimensional Gaussian Windows

Symmetric Woodward--Wigner cross-ambiguity function $A(g, f)(x, \omega)$ on an arbitrary
finite-dimensional real inner product space $E$: Weyl half-phase correspondence with the short-time
Fourier transform, phase-free Hermitian swap symmetry, phase-free $90^\circ$ symplectic Fourier
rotation invariance, radar peak inequality, phase-space cocompact decay, uniform continuity, Moyal
orthogonality, Sussman's theorem characterizing auto-ambiguity and self-STFT equality on
$L^2(E, \mathbb{C})$ up to a global unimodular phase factor $e^{i\theta}$, the canonical
$L^2$-normalized multidimensional Gaussian window $g_0(t) = 2^{d/4} e^{-\pi \|t\|^2}$ with closed
phase-space forms and exact $L^1(E \times E)$ norm $2^d$, one-dimensional compatibility bridges to
`Gabor`, and positive/negative sharpness witnesses.

## Main declarations

- Symmetric cross-ambiguity function (`Gabor.Euclidean`): `ambiguityFun`,
  `ambiguityFun_eq_fourier`, `ambiguityFun_eq_exp_mul_stftFun`, `ambiguity`,
  `ambiguity_zero_zero`, `ambiguity_self_zero_zero`, `ambiguity_eq_integral`,
  `ambiguity_toLp_eq_ambiguityFun`, `norm_ambiguity`, `norm_ambiguity_le`,
  `norm_ambiguity_self_le_zero_zero`, `ambiguity_swap`, `ambiguity_fourierTransform`,
  `ambiguity_timeFreqShiftLp_right`, `ambiguity_timeFreqShiftLp_left`,
  `ambiguity_self_timeFreqShiftLp`, `continuous_ambiguity`, `tendsto_ambiguity_cocompact`,
  `uniformContinuous_ambiguity`, `memLp_ambiguity`, `integrable_norm_ambiguity_sq`,
  `integral_norm_ambiguity_sq`, `integrable_ambiguity_mul_star`, `integral_ambiguity_mul_star`.
- Sussman's radar phase-uniqueness theorem (`Gabor.Euclidean`): `stft_self_of_lpPhaseEquiv`,
  `ambiguity_self_of_lpPhaseEquiv`, `lpPhaseEquiv_of_stft_self_eq`,
  `stft_self_eq_iff_lpPhaseEquiv`, `lpPhaseEquiv_of_ambiguity_self_eq`,
  `ambiguity_self_eq_iff_lpPhaseEquiv`, `ambiguityFun_self_eq_iff_phase_eq`.
- Multidimensional Gaussian window, 1D compatibility bridges, and sharpness witnesses
  (`Gabor.Euclidean`): `gaussianWindow`, `gaussianWindowSchwartz`, `coe_gaussianWindowSchwartz`,
  `continuous_gaussianWindow`, `integrable_gaussianWindow`, `memLp_two_gaussianWindow`,
  `gaussianWindowLp`, `norm_gaussianWindowLp`, `gaussianWindowLp_ne_zero`,
  `fourier_gaussianWindow`, `fourierTransform_gaussianWindowLp`, `ambiguity_gaussianWindowLp`,
  `stft_gaussianWindowLp`, `norm_stft_gaussianWindowLp`, `norm_ambiguity_gaussianWindowLp`,
  `stft_gaussianWindowLp_ne_zero`, `ambiguity_gaussianWindowLp_ne_zero`,
  `integrable_stft_gaussianWindowLp`, `integral_norm_stft_gaussianWindowLp`,
  `stftSynthesisFun_gaussianWindow_eq_of_continuous`, `translateFun_real`, `modulateFun_real`,
  `timeFreqShiftFun_real`, `translateLp_real`, `modulateLp_real`, `timeFreqShiftLp_real`,
  `stftFun_real`, `stft_real`, `gaussianWindow_real`, `gaussianWindowLp_real`,
  `exists_ne_ambiguity_self_eq`, `exists_norm_ambiguity_self_eq_not_lpPhaseEquiv`,
  `exists_orthogonal_windows_stftSynthesis_zero`.

## References

* Philipp Grohs, Lukas Liehr, *Phaseless sampling on square-root lattices*, arXiv:2209.11127
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Real SchwartzMap

namespace Gabor.Euclidean

section Ambiguity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_exp_pi_I_inner (x ω : E) :
    ‖Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))‖ = 1 := by
  rw [show (Real.pi : ℂ) * Complex.I * (⟪x, ω⟫_ℝ : ℂ) =
    ((Real.pi * ⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma star_exp_pi_I_inner (x ω : E) :
    star (Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) =
      Complex.exp (-Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Pointwise symmetric Woodward--Wigner cross-ambiguity integral
`A(g, f)(x, ω) = ∫ t : E, f(t + x/2) * star(g(t - x/2)) * exp (-2π i ⟪t, ω⟫)`. -/
def ambiguityFun (g f : E → ℂ) (x ω : E) : ℂ :=
  ∫ t : E, f (t + (1 / 2 : ℝ) • x) * star (g (t - (1 / 2 : ℝ) • x)) *
    Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ))

theorem ambiguityFun_def (g f : E → ℂ) (x ω : E) : ambiguityFun g f x ω =
    ∫ t : E, f (t + (1 / 2 : ℝ) • x) * star (g (t - (1 / 2 : ℝ) • x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem ambiguityFun_apply (g f : E → ℂ) (x ω : E) : ambiguityFun g f x ω =
    ∫ t : E, f (t + (1 / 2 : ℝ) • x) * star (g (t - (1 / 2 : ℝ) • x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) := by rfl

/-- Frequency-slice Fourier representation of `ambiguityFun`. -/
theorem ambiguityFun_eq_fourier (g f : E → ℂ) (x ω : E) :
    ambiguityFun g f x ω =
      𝓕 (fun t : E ↦ f (t + (1 / 2 : ℝ) • x) * star (g (t - (1 / 2 : ℝ) • x))) ω := by
  rw [ambiguityFun_apply, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, show Complex.exp (↑(-2 * Real.pi * ⟪t, ω⟫_ℝ) * Complex.I) =
    Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) by congr 1; push_cast; ring, mul_comm]

/-- Pointwise Weyl half-phase bridge `ambiguityFun g f x ω = exp (π i ⟪x, ω⟫) * stftFun g f x ω`.
-/
theorem ambiguityFun_eq_exp_mul_stftFun (g f : E → ℂ) (x ω : E) :
    ambiguityFun g f x ω =
      Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * stftFun g f x ω := by
  rw [ambiguityFun_apply, stftFun_apply,
    ← integral_sub_right_eq_self (μ := (volume : Measure E)) _ ((1 / 2 : ℝ) • x),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have h1 : t - (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = t := sub_add_cancel _ _
  have h2 : t - (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • x = t - x := by
    rw [sub_sub, ← add_smul]; norm_num
  rw [h1, h2]
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (⟪t - (1 / 2 : ℝ) • x, ω⟫_ℝ : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_left, real_inner_smul_left]
    push_cast; ring
  rw [hexp]; ring

/-- Hilbert-space symmetric cross-ambiguity function
`A(g, f)(x, ω) = exp (π i ⟪x, ω⟫) * stft g f x ω` on `L²(E, ℂ)`. -/
def ambiguity (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * stft g f x ω

theorem ambiguity_def (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g f x ω = Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * stft g f x ω := by rfl

@[simp, grind =]
theorem ambiguity_apply (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g f x ω = Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) * stft g f x ω := by rfl

/-- Value of `ambiguity` at `(0, 0)` equals the `L²` inner product `⟪g, f⟫_ℂ`. -/
@[grind =]
theorem ambiguity_zero_zero (g f : Lp ℂ 2 (volume : Measure E)) :
    ambiguity g f 0 0 = ⟪g, f⟫_ℂ := by simp [ambiguity_apply]

/-- Auto-ambiguity value at the origin `A(f, f)(0, 0) = ‖f‖²`. -/
@[grind =]
theorem ambiguity_self_zero_zero (f : Lp ℂ 2 (volume : Measure E)) :
    ambiguity f f 0 0 = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [ambiguity_zero_zero, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Symmetric integral representation of `ambiguity` on `L²(E, ℂ)`. -/
theorem ambiguity_eq_integral (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g f x ω =
      ∫ t : E, (f : E → ℂ) (t + (1 / 2 : ℝ) • x) *
        star ((g : E → ℂ) (t - (1 / 2 : ℝ) • x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) := by
  rw [ambiguity_apply, stft_eq_integral, ← stftFun_apply, ← ambiguityFun_eq_exp_mul_stftFun,
    ambiguityFun_apply]

/-- Agreement of `ambiguity` on `MemLp.toLp` representatives with `ambiguityFun`. -/
theorem ambiguity_toLp_eq_ambiguityFun {g f : E → ℂ} (hg : MemLp g 2 (volume : Measure E))
    (hf : MemLp f 2 (volume : Measure E)) (x ω : E) :
    ambiguity (hg.toLp g) (hf.toLp f) x ω = ambiguityFun g f x ω := by
  rw [ambiguity_apply, stft_toLp_eq_stftFun hg hf, ambiguityFun_eq_exp_mul_stftFun]

/-- Modulus coincidence `‖ambiguity g f x ω‖ = ‖stft g f x ω‖`. -/
@[grind =]
theorem norm_ambiguity (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ‖ambiguity g f x ω‖ = ‖stft g f x ω‖ := by
  rw [ambiguity_apply, norm_mul, norm_exp_pi_I_inner, one_mul]

/-- Uniform Cauchy--Schwarz bound `‖ambiguity g f x ω‖ ≤ ‖g‖ * ‖f‖`. -/
theorem norm_ambiguity_le (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ‖ambiguity g f x ω‖ ≤ ‖g‖ * ‖f‖ := by
  rw [norm_ambiguity]; exact norm_stft_le g f x ω

/-- **Radar peak inequality**: the auto-ambiguity modulus everywhere on phase space is bounded by
its real value at the origin, `‖ambiguity f f x ω‖ ≤ (ambiguity f f 0 0).re`. -/
theorem norm_ambiguity_self_le_zero_zero (f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ‖ambiguity f f x ω‖ ≤ (ambiguity f f 0 0).re := by
  rw [ambiguity_self_zero_zero, Complex.ofReal_re, sq]
  exact norm_ambiguity_le f f x ω

/-- Additivity of `ambiguity` in the signal `f`. -/
theorem ambiguity_add_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g (f₁ + f₂) x ω = ambiguity g f₁ x ω + ambiguity g f₂ x ω := by
  rw [ambiguity_apply, stft_add_right, mul_add, ← ambiguity_apply, ← ambiguity_apply]

/-- Homogeneity of `ambiguity` in the signal `f`. -/
theorem ambiguity_smul_right (g : Lp ℂ 2 (volume : Measure E)) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g (c • f) x ω = c * ambiguity g f x ω := by
  rw [ambiguity_apply, stft_smul_right, mul_left_comm, ← ambiguity_apply]

/-- Evaluation of `ambiguity` at the zero signal. -/
@[grind =]
theorem ambiguity_zero_right (g : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g 0 x ω = 0 := by simp [ambiguity_apply]

/-- Subtraction linearity of `ambiguity` in the signal `f`. -/
theorem ambiguity_sub_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g (f₁ - f₂) x ω = ambiguity g f₁ x ω - ambiguity g f₂ x ω := by
  rw [ambiguity_apply, stft_sub_right, mul_sub, ← ambiguity_apply, ← ambiguity_apply]

/-- Additivity of `ambiguity` in the window `g`. -/
theorem ambiguity_add_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity (g₁ + g₂) f x ω = ambiguity g₁ f x ω + ambiguity g₂ f x ω := by
  rw [ambiguity_apply, stft_add_left, mul_add, ← ambiguity_apply, ← ambiguity_apply]

/-- Conjugate-homogeneity of `ambiguity` in the window `g`. -/
theorem ambiguity_smul_left (c : ℂ) (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity (c • g) f x ω = star c * ambiguity g f x ω := by
  rw [ambiguity_apply, stft_smul_left, mul_left_comm, ← ambiguity_apply]

/-- Evaluation of `ambiguity` at the zero window. -/
@[grind =]
theorem ambiguity_zero_left (f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity 0 f x ω = 0 := by simp [ambiguity_apply]

/-- Subtraction linearity of `ambiguity` in the window `g`. -/
theorem ambiguity_sub_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity (g₁ - g₂) f x ω = ambiguity g₁ f x ω - ambiguity g₂ f x ω := by
  rw [ambiguity_apply, stft_sub_left, mul_sub, ← ambiguity_apply, ← ambiguity_apply]

/-- Phase-free Hermitian reflection symmetry `A(g, f)(x, ω) = star (A(f, g)(-x, -ω))`. -/
theorem ambiguity_swap (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity g f x ω = star (ambiguity f g (-x) (-ω)) := by
  rw [ambiguity_apply, stft_swap g f x ω, ambiguity_apply, star_mul', inner_neg_left,
    inner_neg_right, neg_neg, star_exp_pi_I_inner, ← mul_assoc, ← Complex.exp_add]
  congr 1; congr 1; ring

/-- **Phase-free symplectic Fourier rotation invariance**:
`A(𝓕 g, 𝓕 f)(x, ω) = A(g, f)(-ω, x)`. -/
theorem ambiguity_fourierTransform (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ambiguity (Lp.fourierTransformₗᵢ E ℂ g) (Lp.fourierTransformₗᵢ E ℂ f) x ω =
      ambiguity g f (-ω) x := by
  rw [ambiguity_apply, stft_fourierTransform, ambiguity_apply, inner_neg_left,
    real_inner_comm ω x, ← mul_assoc, ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

/-- Covariance of `ambiguity` under a time-frequency shift of the right argument:
`A(g, M_η T_y f)(x, ω) = exp (π i (⟪x, η⟫ - ⟪y, ω - η⟫)) * A(g, f)(x - y, ω - η)`. -/
theorem ambiguity_timeFreqShiftLp_right (g f : Lp ℂ 2 (volume : Measure E)) (y η x ω : E) :
    ambiguity g (timeFreqShiftLp y η f) x ω =
      Complex.exp (Real.pi * Complex.I * ((⟪x, η⟫_ℝ : ℂ) - (⟪y, ω - η⟫_ℝ : ℂ))) *
        ambiguity g f (x - y) (ω - η) := by
  rw [ambiguity_apply, stft_timeFreqShiftLp_right, ambiguity_apply]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_sub_left, inner_sub_right]
  push_cast; ring

/-- Covariance of `ambiguity` under a time-frequency shift of the left argument:
`A(M_η T_y g, f)(x, ω) = exp (π i (⟪x, η⟫ - ⟪y, ω + η⟫)) * A(g, f)(x + y, ω + η)`. -/
theorem ambiguity_timeFreqShiftLp_left (g f : Lp ℂ 2 (volume : Measure E)) (y η x ω : E) :
    ambiguity (timeFreqShiftLp y η g) f x ω =
      Complex.exp (Real.pi * Complex.I * ((⟪x, η⟫_ℝ : ℂ) - (⟪y, ω + η⟫_ℝ : ℂ))) *
        ambiguity g f (x + y) (ω + η) := by
  rw [ambiguity_apply, stft_timeFreqShiftLp_left, ambiguity_apply]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_add_left, inner_add_right]
  push_cast; ring

/-- Symplectic character modulation of the auto-ambiguity under a time-frequency shift:
`A(M_η T_y f, M_η T_y f)(x, ω) = exp (2π i (⟪x, η⟫ - ⟪y, ω⟫)) * A(f, f)(x, ω)`. -/
theorem ambiguity_self_timeFreqShiftLp (f : Lp ℂ 2 (volume : Measure E)) (y η x ω : E) :
    ambiguity (timeFreqShiftLp y η f) (timeFreqShiftLp y η f) x ω =
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x, η⟫_ℝ : ℂ) - (⟪y, ω⟫_ℝ : ℂ))) *
        ambiguity f f x ω := by
  rw [ambiguity_timeFreqShiftLp_right, ambiguity_timeFreqShiftLp_left]
  have hx : x - y + y = x := sub_add_cancel x y
  have hω : ω - η + η = ω := sub_add_cancel ω η
  rw [hx, hω, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_sub_left, inner_sub_right]
  push_cast; ring

/-- Joint continuity of `(x, ω) ↦ ambiguity g f x ω` on `E × E`. -/
theorem continuous_ambiguity (g f : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun p : E × E ↦ ambiguity g f p.1 p.2 :=
  (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.inner continuous_snd)))).mul (continuous_stft g f)

/-- Phase-space Riemann--Lebesgue cocompact decay of `ambiguity g f` on `E × E`. -/
theorem tendsto_ambiguity_cocompact (g f : Lp ℂ 2 (volume : Measure E)) :
    Tendsto (fun p : E × E ↦ ambiguity g f p.1 p.2) (cocompact (E × E)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_ambiguity, norm_zero] using (tendsto_stft_cocompact g f).norm

/-- Uniform continuity of `(x, ω) ↦ ambiguity g f x ω` on `E × E`. -/
theorem uniformContinuous_ambiguity (g f : Lp ℂ 2 (volume : Measure E)) :
    UniformContinuous fun p : E × E ↦ ambiguity g f p.1 p.2 :=
  (continuous_ambiguity g f).uniformContinuous_of_tendsto_cocompact
    (tendsto_ambiguity_cocompact g f)

/-- `ambiguity g f` belongs to `L²(E × E, ℂ)` for all `g, f ∈ L²(E, ℂ)`. -/
theorem memLp_ambiguity (g f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun p : E × E ↦ ambiguity g f p.1 p.2) 2 (volume : Measure (E × E)) :=
  (memLp_stft g f).norm.mono' (continuous_ambiguity g f).aestronglyMeasurable
    (.of_forall fun p ↦ (norm_ambiguity g f p.1 p.2).le)

/-- Integrability of `p ↦ ‖ambiguity g f p.1 p.2‖ ^ 2` on `E × E`. -/
theorem integrable_norm_ambiguity_sq (g f : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun p : E × E ↦ ‖ambiguity g f p.1 p.2‖ ^ 2) (volume : Measure (E × E)) := by
  simpa only [norm_ambiguity] using integrable_norm_stft_sq g f

/-- Moyal's Plancherel identity for `ambiguity`:
`∫ p : E × E, ‖ambiguity g f p.1 p.2‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2`. -/
theorem integral_norm_ambiguity_sq (g f : Lp ℂ 2 (volume : Measure E)) :
    (∫ p : E × E, ‖ambiguity g f p.1 p.2‖ ^ 2) = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  simpa only [norm_ambiguity] using integral_norm_stft_sq g f

private lemma ambiguity_mul_star_eq (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure E)) (p : E × E) :
    ambiguity g₁ f₁ p.1 p.2 * star (ambiguity g₂ f₂ p.1 p.2) =
      stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2) := by
  rw [ambiguity_apply, ambiguity_apply, star_mul', star_exp_pi_I_inner]
  calc (Complex.exp (Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * stft g₁ f₁ p.1 p.2) *
        (Complex.exp (-Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * star (stft g₂ f₂ p.1 p.2))
      = (Complex.exp (Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))) *
          (stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2)) := by ring
    _ = stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2) := by
        rw [← Complex.exp_add, show Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) +
          -Real.pi * Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]

/-- Integrability of `p ↦ ambiguity g₁ f₁ p.1 p.2 * star (ambiguity g₂ f₂ p.1 p.2)` on `E × E`. -/
theorem integrable_ambiguity_mul_star (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun p : E × E ↦ ambiguity g₁ f₁ p.1 p.2 * star (ambiguity g₂ f₂ p.1 p.2))
      (volume : Measure (E × E)) := by
  simpa only [ambiguity_mul_star_eq] using integrable_stft_mul_star g₁ f₁ g₂ f₂

/-- **Moyal's orthogonality relation for the cross-ambiguity function**:
`∫ p : E × E, ambiguity g₁ f₁ p.1 p.2 * star (ambiguity g₂ f₂ p.1 p.2) = ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ`.
-/
theorem integral_ambiguity_mul_star (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure E)) :
    (∫ p : E × E, ambiguity g₁ f₁ p.1 p.2 * star (ambiguity g₂ f₂ p.1 p.2)) =
      ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  simpa only [ambiguity_mul_star_eq] using integral_stft_mul_star g₁ f₁ g₂ f₂

/-! ### Sussman's radar phase-uniqueness theorem -/

/-- Global phase invariance of the self-STFT `V_f f` on `L²(E, ℂ)`. -/
theorem stft_self_of_lpPhaseEquiv {f h : Lp ℂ 2 (volume : Measure E)}
    (hfh : Gabor.LpPhaseEquiv f h) : stft f f = stft h h := by
  rw [Gabor.lpPhaseEquiv_iff] at hfh
  obtain ⟨θ, rfl⟩ := hfh
  funext x ω
  rw [stft_smul_left, stft_smul_right, ← mul_assoc]
  have h1 : star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [h1, one_mul]

/-- Global phase invariance of the auto-ambiguity function `A(f, f)` on `L²(E, ℂ)`. -/
theorem ambiguity_self_of_lpPhaseEquiv {f h : Lp ℂ 2 (volume : Measure E)}
    (hfh : Gabor.LpPhaseEquiv f h) : ambiguity f f = ambiguity h h := by
  funext x ω
  rw [ambiguity_apply, ambiguity_apply, stft_self_of_lpPhaseEquiv hfh]

/-- **Sussman's phase-uniqueness theorem for the self-STFT**: if `V_f f = V_h h` on `E × E` for
`f, h ∈ L²(E, ℂ)`, then `f` and `h` differ by a global unimodular phase factor `e^{iθ}`. -/
theorem lpPhaseEquiv_of_stft_self_eq {f h : Lp ℂ 2 (volume : Measure E)}
    (heq : stft f f = stft h h) : Gabor.LpPhaseEquiv f h := by
  have h00 : stft f f 0 0 = stft h h 0 0 := congrFun (congrFun heq 0) 0
  rw [stft_zero_zero, stft_zero_zero, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h00
  have hnorm_sq : ‖f‖ ^ 2 = ‖h‖ ^ 2 := by exact_mod_cast h00
  have hnorm : ‖f‖ = ‖h‖ :=
    (sq_eq_sq₀ (norm_nonneg f) (norm_nonneg h)).mp hnorm_sq
  by_cases hf0 : f = 0
  · subst hf0
    have hh0 : h = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    subst hh0
    exact Gabor.lpPhaseEquiv_refl 0
  · have hfnz : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
    have hsq_nz : (‖f‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hfnz
    have hsq_cnz : (((‖f‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_nz
    have hclm : stftCLM f f = stftCLM h h := Lp.ext (by
      filter_upwards [coeFn_stftCLM f f, coeFn_stftCLM h h] with p h1 h2
      rw [h1, h2, heq])
    have hsyn := congrArg (stftSynthesis f) hclm
    rw [stftSynthesis_stftCLM_apply, stftSynthesis_stftCLM_apply,
      inner_self_eq_norm_sq_to_K] at hsyn
    have hc_eq : f = (⟪h, f⟫_ℂ / ((‖f‖ ^ 2 : ℝ) : ℂ)) • h := by
      have h1 := congrArg (fun u : Lp ℂ 2 (volume : Measure E) ↦
        (((‖f‖ ^ 2 : ℝ) : ℂ))⁻¹ • u) hsyn
      have hcast : (RCLike.ofReal ‖f‖ : ℂ) ^ 2 = ((‖f‖ ^ 2 : ℝ) : ℂ) := by simp
      rw [hcast, inv_smul_smul₀ hsq_cnz, smul_smul, ← div_eq_inv_mul] at h1
      exact h1
    let c : ℂ := ⟪h, f⟫_ℂ / ((‖f‖ ^ 2 : ℝ) : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      have hnorm_eq := congrArg norm hc_eq
      rw [norm_smul, ← hnorm] at hnorm_eq
      exact mul_right_cancel₀ hfnz (by simpa only [one_mul] using hnorm_eq.symm)
    rw [Gabor.lpPhaseEquiv_iff]
    refine ⟨Complex.arg c, ?_⟩
    have hc_polar : Complex.exp (Complex.I * (Complex.arg c : ℂ)) = c := by
      rw [mul_comm Complex.I]
      have hp := Complex.norm_mul_exp_arg_mul_I c
      rwa [hc_norm, Complex.ofReal_one, one_mul] at hp
    rw [hc_polar]
    exact hc_eq

/-- Exact characterization `stft f f = stft h h ↔ LpPhaseEquiv f h` on `L²(E, ℂ)`. -/
theorem stft_self_eq_iff_lpPhaseEquiv (f h : Lp ℂ 2 (volume : Measure E)) :
    stft f f = stft h h ↔ Gabor.LpPhaseEquiv f h :=
  ⟨lpPhaseEquiv_of_stft_self_eq, stft_self_of_lpPhaseEquiv⟩

/-- **Sussman's radar phase-uniqueness theorem** (1962): if `ambiguity f f = ambiguity h h` on
`E × E` for `f, h ∈ L²(E, ℂ)`, then `f` and `h` differ by a global unimodular phase factor. -/
theorem lpPhaseEquiv_of_ambiguity_self_eq {f h : Lp ℂ 2 (volume : Measure E)}
    (heq : ambiguity f f = ambiguity h h) : Gabor.LpPhaseEquiv f h := by
  refine lpPhaseEquiv_of_stft_self_eq (funext fun x ↦ funext fun ω ↦ ?_)
  have hpt := congrFun (congrFun heq x) ω
  rw [ambiguity_apply, ambiguity_apply] at hpt
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hpt

/-- **Sussman's theorem (iff form)**: two signals in `L²(E, ℂ)` have the same auto-ambiguity
function on `E × E` if and only if they differ by a global unimodular phase factor `e^{iθ}`. -/
theorem ambiguity_self_eq_iff_lpPhaseEquiv (f h : Lp ℂ 2 (volume : Measure E)) :
    ambiguity f f = ambiguity h h ↔ Gabor.LpPhaseEquiv f h :=
  ⟨lpPhaseEquiv_of_ambiguity_self_eq, ambiguity_self_of_lpPhaseEquiv⟩

/-- Everywhere pointwise Sussman phase-uniqueness equivalence for continuous square-integrable
signals `f₀, h₀ : E → ℂ`: `ambiguityFun f₀ f₀ = ambiguityFun h₀ h₀` if and only if there exists
`θ : ℝ` such that `f₀ t = exp (i θ) * h₀ t` for every `t : E`. -/
theorem ambiguityFun_self_eq_iff_phase_eq {f₀ h₀ : E → ℂ}
    (hf₀ : MemLp f₀ 2 (volume : Measure E)) (hf₀_cont : Continuous f₀)
    (hh₀ : MemLp h₀ 2 (volume : Measure E)) (hh₀_cont : Continuous h₀) :
    ambiguityFun f₀ f₀ = ambiguityFun h₀ h₀ ↔
      ∃ θ : ℝ, ∀ t : E, f₀ t = Complex.exp (Complex.I * (θ : ℂ)) * h₀ t := by
  have hamb_eq : ambiguityFun f₀ f₀ = ambiguityFun h₀ h₀ ↔
      ambiguity (hf₀.toLp f₀) (hf₀.toLp f₀) = ambiguity (hh₀.toLp h₀) (hh₀.toLp h₀) := by
    constructor <;> intro h <;> funext x ω
    · rw [ambiguity_toLp_eq_ambiguityFun hf₀ hf₀, ambiguity_toLp_eq_ambiguityFun hh₀ hh₀, h]
    · rw [← ambiguity_toLp_eq_ambiguityFun hf₀ hf₀, ← ambiguity_toLp_eq_ambiguityFun hh₀ hh₀, h]
  rw [hamb_eq, ambiguity_self_eq_iff_lpPhaseEquiv, Gabor.lpPhaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    have hae : f₀ =ᵐ[volume] fun t : E ↦ Complex.exp (Complex.I * (θ : ℂ)) * h₀ t := by
      filter_upwards [hf₀.coeFn_toLp.symm,
        Lp.coeFn_smul (Complex.exp (Complex.I * (θ : ℂ))) (hh₀.toLp h₀),
        hh₀.coeFn_toLp] with t hf hsmul hh
      have ht : (hf₀.toLp f₀ : E → ℂ) t =
          (Complex.exp (Complex.I * (θ : ℂ)) • hh₀.toLp h₀ : Lp ℂ 2 (volume : Measure E)) t :=
        congrArg (fun u : Lp ℂ 2 (volume : Measure E) ↦ (u : E → ℂ) t) hθ
      rw [hf, ht, hsmul, Pi.smul_apply, smul_eq_mul, hh]
    exact fun t ↦ congrFun
      ((hf₀_cont.ae_eq_iff_eq volume (continuous_const.mul hh₀_cont)).mp hae) t
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, Lp.ext ?_⟩
    filter_upwards [hf₀.coeFn_toLp,
      Lp.coeFn_smul (Complex.exp (Complex.I * (θ : ℂ))) (hh₀.toLp h₀),
      hh₀.coeFn_toLp] with t hf hsmul hh
    rw [hf, hsmul, Pi.smul_apply, smul_eq_mul, hh, hθ t]

end Ambiguity

/-! ### Canonical `L²`-normalized multidimensional Gaussian window -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical `L²(E, ℂ)`-normalized multidimensional Gaussian window
`g₀(t) = 2^{d/4} * exp (-π ‖t‖²)` where `d = Module.finrank ℝ E`. -/
def gaussianWindow (t : E) : ℂ :=
  (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-(Real.pi * ‖t‖ ^ 2 : ℝ))

theorem gaussianWindow_def (t : E) :
    gaussianWindow t =
      (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * ‖t‖ ^ 2 : ℝ)) := by rfl

@[simp, grind =]
theorem gaussianWindow_apply (t : E) :
    gaussianWindow t =
      (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * ‖t‖ ^ 2 : ℝ)) := by rfl

/-- Value of `gaussianWindow` at the origin `0`. -/
@[grind =]
theorem gaussianWindow_zero :
    gaussianWindow (0 : E) = (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) := by
  simp [gaussianWindow_apply]

/-- Evenness of `gaussianWindow`: `gaussianWindow (-t) = gaussianWindow t`. -/
@[grind =]
theorem gaussianWindow_neg (t : E) : gaussianWindow (-t) = gaussianWindow t := by
  simp [gaussianWindow_apply]

/-- Real-valuedness of `gaussianWindow`: `star (gaussianWindow t) = gaussianWindow t`. -/
@[grind =]
theorem star_gaussianWindow (t : E) : star (gaussianWindow t) = gaussianWindow t := by
  rw [gaussianWindow_apply, star_mul', ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]

/-- Nonvanishing of `gaussianWindow` everywhere on `E`. -/
theorem gaussianWindow_ne_zero (t : E) : gaussianWindow t ≠ 0 := by
  rw [gaussianWindow_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne')
    (Complex.exp_ne_zero _)

/-- Pointwise norm formula for `gaussianWindow`. -/
@[grind =]
theorem norm_gaussianWindow (t : E) :
    ‖gaussianWindow t‖ =
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) * Real.exp (-Real.pi * ‖t‖ ^ 2) := by
  rw [gaussianWindow_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul]

/-- Uniform upper bound `‖gaussianWindow t‖ ≤ 2^{d/4}`. -/
theorem norm_gaussianWindow_le (t : E) :
    ‖gaussianWindow t‖ ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) := by
  rw [norm_gaussianWindow]
  refine mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _) ?_
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖t‖])

variable (E) in
/-- Canonical multidimensional Gaussian window packaged in `𝓢(E, ℂ)`. -/
def gaussianWindowSchwartz : 𝓢(E, ℂ) :=
  (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
    SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

/-- Coercion of `gaussianWindowSchwartz E` to `E → ℂ` is `gaussianWindow`. -/
@[simp]
theorem coe_gaussianWindowSchwartz :
    (⇑(gaussianWindowSchwartz E) : E → ℂ) = gaussianWindow := by
  funext t
  simp only [gaussianWindowSchwartz, smul_apply, SchwartzMap.gaussian_apply,
    smul_eq_mul, gaussianWindow_apply]
  congr 2; push_cast; ring

/-- Continuity of `gaussianWindow` on `E`. -/
theorem continuous_gaussianWindow : Continuous (gaussianWindow (E := E)) := by
  rw [← coe_gaussianWindowSchwartz]; exact (gaussianWindowSchwartz E).continuous

section GaussianMeasure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue integrability of `gaussianWindow` on `E`. -/
theorem integrable_gaussianWindow : Integrable (gaussianWindow (E := E)) volume := by
  rw [← coe_gaussianWindowSchwartz]; exact (gaussianWindowSchwartz E).integrable

/-- `L²(E, ℂ)` membership of `gaussianWindow`. -/
theorem memLp_two_gaussianWindow : MemLp (gaussianWindow (E := E)) 2 volume := by
  rw [← coe_gaussianWindowSchwartz]
  exact (gaussianWindowSchwartz E).memLp 2 (by norm_num) volume

variable (E) in
/-- Canonical `L²(E, ℂ)`-normalized multidimensional Gaussian window in `Lp ℂ 2 volume`. -/
def gaussianWindowLp : Lp ℂ 2 (volume : Measure E) :=
  (memLp_two_gaussianWindow (E := E)).toLp gaussianWindow

/-- Definitional unfolding of `gaussianWindowLp`. -/
theorem gaussianWindowLp_def :
    gaussianWindowLp E = (memLp_two_gaussianWindow (E := E)).toLp gaussianWindow := by rfl

/-- Almost-everywhere representative of `gaussianWindowLp E` is `gaussianWindow`. -/
theorem coeFn_gaussianWindowLp :
    (⇑(gaussianWindowLp E) : E → ℂ) =ᵐ[volume] gaussianWindow :=
  (memLp_two_gaussianWindow (E := E)).coeFn_toLp

/-- Exact unit `L²(E, ℂ)` norm of `gaussianWindowLp E`. -/
@[simp, grind =]
theorem norm_gaussianWindowLp : ‖gaussianWindowLp E‖ = 1 := by
  have hsq : ‖gaussianWindowLp E‖ ^ 2 = 1 ^ 2 := by
    have hinner := L2.inner_def (𝕜 := ℂ) (gaussianWindowLp E) (gaussianWindowLp E)
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hae : (fun t : E ↦ ⟪(gaussianWindowLp E : E → ℂ) t,
        (gaussianWindowLp E : E → ℂ) t⟫_ℂ) =ᵐ[volume]
        fun t : E ↦ (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(2 * (Real.pi : ℂ)) * (‖t‖ : ℂ) ^ 2) := by
      filter_upwards [coeFn_gaussianWindowLp (E := E)] with t ht
      rw [ht, RCLike.inner_apply, starRingEnd_apply, star_gaussianWindow, gaussianWindow_apply]
      have hr : (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
          (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) =
          (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]
        congr 1; congr 1; ring
      calc ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (-(Real.pi * ‖t‖ ^ 2 : ℝ))) *
            ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (-(Real.pi * ‖t‖ ^ 2 : ℝ)))
          = ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
              (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ)) *
            (Complex.exp (-(Real.pi * ‖t‖ ^ 2 : ℝ)) *
              Complex.exp (-(Real.pi * ‖t‖ ^ 2 : ℝ))) := by ring
        _ = _ := by
            rw [hr, ← Complex.exp_add]
            congr 1; congr 1; push_cast; ring
    rw [integral_congr_ae hae, integral_const_mul,
      GaussianFourier.integral_cexp_neg_mul_sq_norm (V := E) (b := 2 * (Real.pi : ℂ))
        (by simp [Real.pi_pos])] at hinner
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hratio : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hpi]
    have hexp_d : (Module.finrank ℝ E / 2 : ℂ) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hratio, hexp_d, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Complex.ofReal_mul, ← Real.mul_rpow zero_le_two (by norm_num),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow, Complex.ofReal_one] at hinner
    have h1 : ((‖gaussianWindowLp E‖ ^ 2 : ℝ) : ℂ) = ((1 ^ 2 : ℝ) : ℂ) := by simpa using hinner
    exact Complex.ofReal_injective h1
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Nonvanishing of the canonical unit-norm Gaussian window in `L²(E, ℂ)`. -/
theorem gaussianWindowLp_ne_zero : gaussianWindowLp E ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_gaussianWindowLp]; exact one_ne_zero)

/-- Pointwise Fourier fixed-point property `𝓕 gaussianWindow ξ = gaussianWindow ξ` on `E`. -/
theorem fourier_gaussianWindow (ξ : E) :
    𝓕 (gaussianWindow (E := E)) ξ = gaussianWindow ξ := by
  have hfun : (gaussianWindow : E → ℂ) = fun t : E ↦
      (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
        Complex.exp (-(Real.pi : ℂ) * (‖t‖ : ℂ) ^ 2) := by
    funext t; simp only [gaussianWindow_apply, smul_eq_mul]; congr 2; push_cast; ring
  rw [hfun, show 𝓕 (fun t : E ↦ (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
      Complex.exp (-(Real.pi : ℂ) * (‖t‖ : ℂ) ^ 2)) ξ =
      (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
        𝓕 (fun t : E ↦ Complex.exp (-(Real.pi : ℂ) * (‖t‖ : ℂ) ^ 2)) ξ from by
        simp only [Real.fourier_eq, smul_comm (𝐞 _), integral_smul],
    fourier_gaussian_innerProductSpace (V := E) (b := (Real.pi : ℂ)) (by simp [Real.pi_pos]) ξ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only; rw [div_self hpi, Complex.one_cpow, one_mul, smul_eq_mul, smul_eq_mul]
  congr 2; field_simp [hpi]

/-- Unitary `L²(E, ℂ)` Fourier fixed-point property
`𝓕 (gaussianWindowLp E) = gaussianWindowLp E`. -/
@[simp, grind =]
theorem fourierTransform_gaussianWindowLp :
    Lp.fourierTransformₗᵢ E ℂ (gaussianWindowLp E) = gaussianWindowLp E :=
  Lp.ext (by
    filter_upwards [(integrable_gaussianWindow (E := E)).coeFn_fourier_toLp
        memLp_two_gaussianWindow, coeFn_gaussianWindowLp (E := E)] with ξ h1 h2
    change ⇑(𝓕 ((memLp_two_gaussianWindow (E := E)).toLp gaussianWindow) :
      Lp ℂ 2 (volume : Measure E)) ξ = _
    rw [h1, h2, fourier_gaussianWindow])

/-- **Exact closed-form multidimensional Gaussian auto-ambiguity**:
`A(g₀, g₀)(x, ω) = exp (-(π / 2) * (‖x‖² + ‖ω‖²))`. -/
theorem ambiguity_gaussianWindowLp (x ω : E) :
    ambiguity (gaussianWindowLp E) (gaussianWindowLp E) x ω =
      Complex.exp (-(Real.pi / 2 * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ)) := by
  rw [gaussianWindowLp_def,
    ambiguity_toLp_eq_ambiguityFun memLp_two_gaussianWindow memLp_two_gaussianWindow,
    ambiguityFun_apply]
  have hpar : ∀ t : E, ‖t + (1 / 2 : ℝ) • x‖ ^ 2 + ‖t - (1 / 2 : ℝ) • x‖ ^ 2 =
      2 * ‖t‖ ^ 2 + 1 / 2 * ‖x‖ ^ 2 := fun t ↦ by
    have hs : ‖(1 / 2 : ℝ) • x‖ = (1 / 2 : ℝ) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_sq_real t ((1 / 2 : ℝ) • x), norm_sub_sq_real t ((1 / 2 : ℝ) • x),
      sq_nonneg ‖x‖, congrArg (· ^ 2) hs]
  have hint_eq : (fun t : E ↦
      gaussianWindow (t + (1 / 2 : ℝ) • x) * star (gaussianWindow (t - (1 / 2 : ℝ) • x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ))) =
      fun t : E ↦
        ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi / 2 * ‖x‖ ^ 2 : ℝ))) *
          Complex.exp (-(2 * (Real.pi : ℂ)) * (‖t‖ : ℂ) ^ 2 +
            (-2 * (Real.pi : ℂ) * Complex.I) * (⟪ω, t⟫_ℝ : ℂ)) := by
    funext t; rw [star_gaussianWindow, gaussianWindow_apply, gaussianWindow_apply]
    have hrpow : (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
        (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) =
        (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]; congr 1; congr 1; ring
    calc ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi * ‖t + (1 / 2 : ℝ) • x‖ ^ 2 : ℝ)) *
          ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi * ‖t - (1 / 2 : ℝ) • x‖ ^ 2 : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)))
        = ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
            (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ)) *
          (Complex.exp (-(Real.pi * ‖t + (1 / 2 : ℝ) • x‖ ^ 2 : ℝ)) *
            Complex.exp (-(Real.pi * ‖t - (1 / 2 : ℝ) • x‖ ^ 2 : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ))) := by ring
      _ = _ := by
          rw [hrpow, mul_assoc ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)),
            ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; congr 1
          have hp := congrArg (fun u : ℝ ↦ ((Real.pi * u : ℝ) : ℂ)) (hpar t)
          push_cast at hp ⊢; rw [real_inner_comm t ω]; linear_combination -hp
  rw [hint_eq, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := 2 * (Real.pi : ℂ))
      (by simp [Real.pi_pos]) (-2 * (Real.pi : ℂ) * Complex.I) ω]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hratio : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hpi]
  have hexp_d : (Module.finrank ℝ E / 2 : ℂ) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hpref : (((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (2 * (Real.pi : ℂ))) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
    rw [hratio, hexp_d, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Complex.ofReal_mul, ← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
  have hquad : (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖ω‖ : ℂ) ^ 2 / (4 * (2 * (Real.pi : ℂ))) =
      -((Real.pi / 2 * ‖ω‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, Complex.I_sq]; field_simp [hpi]; ring
  calc ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi / 2 * ‖x‖ ^ 2 : ℝ))) *
        (((Real.pi : ℂ) / (2 * (Real.pi : ℂ))) ^ (Module.finrank ℝ E / 2 : ℂ) *
          Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖ω‖ : ℂ) ^ 2 /
            (4 * (2 * (Real.pi : ℂ)))))
      = ((((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.pi : ℂ) / (2 * (Real.pi : ℂ))) ^ (Module.finrank ℝ E / 2 : ℂ)) *
        (Complex.exp (-(Real.pi / 2 * ‖x‖ ^ 2 : ℝ)) *
          Complex.exp (-((Real.pi / 2 * ‖ω‖ ^ 2 : ℝ) : ℂ))) := by rw [hquad]; ring
    _ = Complex.exp (-(Real.pi / 2 * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ)) := by
        rw [hpref, one_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **Exact closed-form multidimensional Gaussian self-STFT**:
`V_{g₀} g₀(x, ω) = exp (-π i ⟪x, ω⟫) * exp (-(π / 2) * (‖x‖² + ‖ω‖²))`. -/
theorem stft_gaussianWindowLp (x ω : E) :
    stft (gaussianWindowLp E) (gaussianWindowLp E) x ω =
      Complex.exp (-Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        Complex.exp (-(Real.pi / 2 * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ)) := by
  have h := ambiguity_gaussianWindowLp (E := E) x ω; rw [ambiguity_apply] at h
  calc stft (gaussianWindowLp E) (gaussianWindowLp E) x ω
      = Complex.exp (-Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
            stft (gaussianWindowLp E) (gaussianWindowLp E) x ω) := by
          rw [← mul_assoc, ← Complex.exp_add, show -Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ) +
            Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
    _ = _ := by rw [h]

/-- Gaussian spectrogram amplitude `‖stft g₀ g₀ x ω‖ = exp (-(π / 2) * (‖x‖² + ‖ω‖²))`. -/
@[grind =]
theorem norm_stft_gaussianWindowLp (x ω : E) :
    ‖stft (gaussianWindowLp E) (gaussianWindowLp E) x ω‖ =
      Real.exp (-(Real.pi / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
  rw [← norm_ambiguity, ambiguity_gaussianWindowLp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul]

/-- Gaussian auto-ambiguity amplitude `‖ambiguity g₀ g₀ x ω‖ = exp (-(π / 2) * (‖x‖² + ‖ω‖²))`. -/
@[grind =]
theorem norm_ambiguity_gaussianWindowLp (x ω : E) :
    ‖ambiguity (gaussianWindowLp E) (gaussianWindowLp E) x ω‖ =
      Real.exp (-(Real.pi / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
  rw [norm_ambiguity, norm_stft_gaussianWindowLp]

/-- Strict nonvanishing of the Gaussian self-STFT everywhere on phase space `E × E`. -/
theorem stft_gaussianWindowLp_ne_zero (x ω : E) :
    stft (gaussianWindowLp E) (gaussianWindowLp E) x ω ≠ 0 := by
  rw [stft_gaussianWindowLp]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Strict nonvanishing of the Gaussian auto-ambiguity everywhere on phase space `E × E`. -/
theorem ambiguity_gaussianWindowLp_ne_zero (x ω : E) :
    ambiguity (gaussianWindowLp E) (gaussianWindowLp E) x ω ≠ 0 := by
  rw [ambiguity_gaussianWindowLp]; exact Complex.exp_ne_zero _

/-- Phase-space `L¹(E × E)` integrability of the Gaussian self-STFT. -/
theorem integrable_stft_gaussianWindowLp :
    Integrable (fun p : E × E ↦ stft (gaussianWindowLp E) (gaussianWindowLp E) p.1 p.2)
      (volume : Measure (E × E)) := by
  have h1 : Integrable (fun u : E ↦ Real.exp (-(Real.pi / 2) * ‖u‖ ^ 2)) volume := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := ((Real.pi / 2 : ℝ) : ℂ)) (by simp [Real.pi_pos]) 0 0
    refine hc.norm.congr (.of_forall fun u ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero, show -((Real.pi / 2 : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 =
      ((-(Real.pi / 2) * ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
      Complex.ofReal_re]
  rw [Measure.volume_eq_prod]
  refine (h1.mul_prod h1).mono' (continuous_stft _ _).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [norm_stft_gaussianWindowLp, mul_add, Real.exp_add]

/-- **Exact `L¹(E × E)` norm of the multidimensional Gaussian STFT**:
`∫ p : E × E, ‖stft g₀ g₀ p.1 p.2‖ = 2 ^ (Module.finrank ℝ E)`. -/
theorem integral_norm_stft_gaussianWindowLp :
    (∫ p : E × E, ‖stft (gaussianWindowLp E) (gaussianWindowLp E) p.1 p.2‖) =
      (2 : ℝ) ^ (Module.finrank ℝ E) := by
  have hsplit : (fun p : E × E ↦ ‖stft (gaussianWindowLp E) (gaussianWindowLp E) p.1 p.2‖) =
      fun p : E × E ↦
        Real.exp (-(Real.pi / 2) * ‖p.1‖ ^ 2) * Real.exp (-(Real.pi / 2) * ‖p.2‖ ^ 2) := by
    funext p; rw [norm_stft_gaussianWindowLp, mul_add, Real.exp_add]
  rw [hsplit, Measure.volume_eq_prod,
    integral_prod_mul (fun x : E ↦ Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2))
      (fun ω : E ↦ Real.exp (-(Real.pi / 2) * ‖ω‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : (0 : ℝ) < Real.pi / 2),
    show Real.pi / (Real.pi / 2) = (2 : ℝ) by field_simp [Real.pi_ne_zero],
    ← Real.rpow_add zero_lt_two, add_halves, Real.rpow_natCast]

/-- Everywhere pointwise continuous STFT reconstruction with the canonical Gaussian window `g₀`:
for any continuous `f₀ : E → ℂ` in `L²(E, ℂ)` with `stft g₀ f ∈ L¹(E × E)`,
`stftSynthesisFun gaussianWindow (stft g₀ f) t = f₀ t` for every `t : E`. -/
theorem stftSynthesisFun_gaussianWindow_eq_of_continuous {f₀ : E → ℂ}
    (hf₀ : MemLp f₀ 2 (volume : Measure E)) (hf₀_cont : Continuous f₀)
    (hint : Integrable (fun p : E × E ↦ stft (gaussianWindowLp E) (hf₀.toLp f₀) p.1 p.2)
      (volume : Measure (E × E))) (t : E) :
    stftSynthesisFun gaussianWindow
      (fun p ↦ stft (gaussianWindowLp E) (hf₀.toLp f₀) p.1 p.2) t = f₀ t := by
  have hinner : ⟪gaussianWindowLp E, memLp_two_gaussianWindow.toLp gaussianWindow⟫_ℂ = 1 := by
    rw [← gaussianWindowLp_def, inner_self_eq_norm_sq_to_K, norm_gaussianWindowLp]; simp
  have hrec := stftSynthesisFun_stft_eq_of_continuous (g := gaussianWindowLp E) hf₀ hf₀_cont
    memLp_two_gaussianWindow continuous_gaussianWindow
    ⟨(2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 4), norm_gaussianWindow_le⟩
    (by rw [hinner]; exact one_ne_zero) hint t
  rwa [hinner, inv_one, one_mul] at hrec

end GaussianMeasure

end Gaussian

/-! ### Exact 1D (`E = ℝ`) compatibility bridges to `Gabor` -/

section RealBridge

/-- One-dimensional specialization of `translateFun` to `Gabor.translateFun`. -/
theorem translateFun_real (x : ℝ) (g : ℝ → ℂ) :
    translateFun x g = Gabor.translateFun x g := by
  funext t; rw [translateFun_apply, Gabor.translateFun_apply]

/-- One-dimensional specialization of `modulateFun` to `Gabor.modulateFun`. -/
theorem modulateFun_real (ω : ℝ) (g : ℝ → ℂ) :
    modulateFun ω g = Gabor.modulateFun ω g := by
  funext t
  rw [modulateFun_apply, Gabor.modulateFun_apply, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

/-- One-dimensional specialization of `timeFreqShiftFun` to `Gabor.timeFreqShiftFun`. -/
theorem timeFreqShiftFun_real (x ω : ℝ) (g : ℝ → ℂ) :
    timeFreqShiftFun x ω g = Gabor.timeFreqShiftFun x ω g := by
  funext t
  rw [timeFreqShiftFun_apply, Gabor.timeFreqShiftFun_apply, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

/-- One-dimensional specialization of `translateLp` to `Gabor.translateLp`. -/
theorem translateLp_real (x : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp x f = Gabor.translateLp x f :=
  Lp.ext (by
    filter_upwards [coeFn_translateLp x f, Gabor.coeFn_translateLp x f] with t h1 h2
    rw [h1, h2, translateFun_real])

/-- One-dimensional specialization of `modulateLp` to `Gabor.modulateLp`. -/
theorem modulateLp_real (ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modulateLp ω f = Gabor.modulateLp ω f :=
  Lp.ext (by
    filter_upwards [coeFn_modulateLp ω f, Gabor.coeFn_modulateLp ω f] with t h1 h2
    rw [h1, h2, modulateFun_real])

/-- One-dimensional specialization of `timeFreqShiftLp` to `Gabor.timeFreqShiftLp`. -/
theorem timeFreqShiftLp_real (x ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp x ω f = Gabor.timeFreqShiftLp x ω f := by
  rw [timeFreqShiftLp_apply, Gabor.timeFreqShiftLp_apply, translateLp_real, modulateLp_real]

/-- One-dimensional specialization of `stftFun` to `Gabor.stftFun`. -/
theorem stftFun_real (g f : ℝ → ℂ) (x ω : ℝ) :
    stftFun g f x ω = Gabor.stftFun g f x ω := by
  rw [stftFun_apply, Gabor.stftFun_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

/-- One-dimensional specialization of `stft` to `Gabor.stft`. -/
theorem stft_real (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g f x ω = Gabor.stft g f x ω := by
  rw [stft_apply, Gabor.stft_apply, timeFreqShiftLp_real]

/-- One-dimensional specialization of `gaussianWindow` to `Gabor.gaussianWindow`. -/
theorem gaussianWindow_real (t : ℝ) :
    gaussianWindow t = Gabor.gaussianWindow t := by
  rw [gaussianWindow_apply, Gabor.gaussianWindow_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs]

/-- One-dimensional specialization of `gaussianWindowLp` to `Gabor.gaussianWindowLp`. -/
theorem gaussianWindowLp_real :
    gaussianWindowLp ℝ = Gabor.gaussianWindowLp :=
  Lp.ext (by
    filter_upwards [coeFn_gaussianWindowLp (E := ℝ), Gabor.coeFn_gaussianWindowLp] with t h1 h2
    rw [h1, h2, gaussianWindow_real])

end RealBridge

/-! ### Positive and negative sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Positive phase-uniqueness witness**: `Complex.I • gaussianWindowLp E` and `gaussianWindowLp E`
are distinct nonzero signals in `L²(E, ℂ)` with identical auto-ambiguity functions on `E × E`,
showing Sussman's phase-uniqueness conclusion `LpPhaseEquiv f h` cannot be strengthened to strict
equality `f = h`. -/
theorem exists_ne_ambiguity_self_eq :
    ∃ f h : Lp ℂ 2 (volume : Measure E), f ≠ h ∧ ambiguity f f = ambiguity h h := by
  refine ⟨Complex.I • gaussianWindowLp E, gaussianWindowLp E, ?_, ?_⟩
  · intro heq
    have h0 : (Complex.I - 1) • gaussianWindowLp E = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    rcases smul_eq_zero.mp h0 with hI | hg
    · have him := congrArg Complex.im hI
      simp at him
    · exact gaussianWindowLp_ne_zero hg
  · refine ambiguity_self_of_lpPhaseEquiv (Gabor.lpPhaseEquiv_iff.mpr ⟨Real.pi / 2, ?_⟩)
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp]

/-- **Negative sharpness witness for Sussman's theorem**: on any nontrivial finite-dimensional real
inner product space `E`, there exist `f, h ∈ L²(E, ℂ)` whose auto-ambiguity moduli coincide
everywhere (`∀ x ω, ‖ambiguity f f x ω‖ = ‖ambiguity h h x ω‖`) yet `¬ LpPhaseEquiv f h`. Thus
complex auto-ambiguity equality in `ambiguity_self_eq_iff_lpPhaseEquiv` cannot be weakened to
radar ambiguity-surface modulus equality. -/
theorem exists_norm_ambiguity_self_eq_not_lpPhaseEquiv [Nontrivial E] :
    ∃ f h : Lp ℂ 2 (volume : Measure E),
      (∀ x ω : E, ‖ambiguity f f x ω‖ = ‖ambiguity h h x ω‖) ∧ ¬ Gabor.LpPhaseEquiv f h := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  let h : Lp ℂ 2 (volume : Measure E) := gaussianWindowLp E
  let f : Lp ℂ 2 (volume : Measure E) := timeFreqShiftLp y 0 h
  refine ⟨f, h, fun x ω ↦ ?_, fun hph ↦ ?_⟩
  · rw [ambiguity_self_timeFreqShiftLp, norm_mul, inner_zero_right, Complex.ofReal_zero, zero_sub,
      mul_neg, show -(2 * Real.pi * Complex.I * (⟪y, ω⟫_ℝ : ℂ)) =
        ((-2 * Real.pi * ⟪y, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  · have hamb := ambiguity_self_of_lpPhaseEquiv hph
    let ω₀ : E := ((2 * ‖y‖ ^ 2)⁻¹ : ℝ) • y
    have hy_norm : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
    have hinner_y : ⟪y, ω₀⟫_ℝ = 1 / 2 := by
      dsimp only [ω₀]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hy_norm]
    have hpt := congrFun (congrFun hamb 0) ω₀
    rw [ambiguity_self_timeFreqShiftLp, inner_zero_left, hinner_y] at hpt
    have hexp : Complex.exp (2 * Real.pi * Complex.I *
        (((0 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ))) = -1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((0 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ)) =
          -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, neg_one_mul] at hpt
    have h20 : (2 : ℂ) * ambiguity h h 0 ω₀ = 0 := by linear_combination -hpt
    exact (mul_ne_zero two_ne_zero (ambiguity_gaussianWindowLp_ne_zero 0 ω₀)) h20

/-- **Negative sharpness witness for two-window STFT inversion (`stftSynthesis_stftCLM_inv`)**:
there exist unit-norm windows `g, γ ∈ L²(ℝ, ℂ)` with `⟪g, γ⟫_ℂ = 0` and a nonzero signal `f` such
that `stftSynthesis γ (stftCLM g f) = 0 ≠ f`, showing the non-orthogonality hypothesis
`⟪g, γ⟫_ℂ ≠ 0` is essential even when both windows have unit norm. -/
theorem exists_orthogonal_windows_stftSynthesis_zero :
    ∃ g γ f : Lp ℂ 2 (volume : Measure ℝ),
      ‖g‖ = 1 ∧ ‖γ‖ = 1 ∧ f ≠ 0 ∧ ⟪g, γ⟫_ℂ = 0 ∧ stftSynthesis γ (stftCLM g f) = 0 := by
  let γ : Lp ℂ 2 (volume : Measure ℝ) :=
    (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) • Gabor.hermiteWindowOneLp
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hγ_norm : ‖γ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      Gabor.norm_hermiteWindowOneLp, inv_mul_cancel₀ hsqrt_pos.ne']
  have horth : ⟪Gabor.gaussianWindowLp, γ⟫_ℂ = 0 := by
    rw [inner_smul_right, Gabor.inner_gaussianWindowLp_hermiteWindowOneLp, mul_zero]
  refine ⟨Gabor.gaussianWindowLp, γ, Gabor.gaussianWindowLp,
    Gabor.norm_gaussianWindowLp, hγ_norm, Gabor.gaussianWindowLp_ne_zero, horth, ?_⟩
  rw [stftSynthesis_stftCLM_apply, horth, zero_smul]

end Witnesses

end Gabor.Euclidean
