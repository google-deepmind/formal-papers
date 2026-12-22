module

public import PaperLib.Analysis.FunctionalSpaces.BesselLift

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Homogeneous `L²` Sobolev Spaces, Interpolation, and Critical Besov Embeddings

This module develops homogeneous `L²` Sobolev spaces `\dot{H}^s(E, F)` on any finite-dimensional
real inner product space `E` valued in a complex Hilbert space `F`, built directly on Mathlib's
`Lp F 2 (volume : Measure E)` and `L²` Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ`
(`𝓕`). Using the frequency weight `(2π ‖ξ‖)^s` aligned with Mathlib's Fourier convention
`𝓕 (∂_v u)(ξ) = 2πi ⟪ξ, v⟫ 𝓕 u(ξ)`, we establish the basic linear and seminorm API, the
homogeneous Sobolev interpolation inequality `‖f‖² ≤ ‖f‖_{\dot{H}^{-s}} ‖f‖_{\dot{H}^s}`, the
exact identification `L² ∩ \dot{H}^s = H^s` with Mathlib's `BesselPotentialSpace` for `s ≥ 0`
(with explicit two-sided norm bounds), the orthonormal-basis derivative characterization of
`\dot{H}^1` on Schwartz functions, the critical Besov embedding
`H^{n/2}(E, F) →L[ℂ] B^0_{∞,2}(E, F)` and its two-dimensional specialization
`H^1(E, F) →L[ℂ] B^0_{∞,2}(E, F)`, together with positive and negative non-vacuity witnesses.

## Main declarations

* `MeasureTheory.Lp.MemHomSobolev`, `MeasureTheory.Lp.homSobolevNorm`: membership predicate and
  homogeneous Sobolev norm `‖f‖_{\dot{H}^s} = ‖(2π ‖ξ‖)^s 𝓕 f‖_{L²}`.
* `MeasureTheory.Lp.memHomSobolev_iff`, `MeasureTheory.Lp.homSobolevNorm_sq_eq_integral`,
  `MeasureTheory.Lp.homSobolevNorm_eq_zero_iff`: integral characterization and definiteness for
  `0 < Module.finrank ℝ E`.
* `MeasureTheory.Lp.norm_sq_le_homSobolevNorm_neg_mul`,
  `MeasureTheory.Lp.norm_sq_le_homSobolevNorm_neg_one_mul_one`: homogeneous Sobolev interpolation
  inequalities `‖f‖² ≤ ‖f‖_{\dot{H}^{-s}} ‖f‖_{\dot{H}^s}` and `s = 1`.
* `MeasureTheory.Lp.memHomSobolev_iff_memSobolev`, `MeasureTheory.Lp.toBesselPotentialSpace`,
  `MeasureTheory.Lp.norm_toBesselPotentialSpace_two_sided`: equivalence with Mathlib's
  `BesselPotentialSpace` `H^{s}(E, F)` for `s ≥ 0` with explicit two-sided norm bounds.
* `SchwartzMap.memHomSobolev_of_nonneg`,
  `SchwartzMap.homSobolevNorm_one_sq_eq_sum_norm_lineDerivOp_sq`: derivative identity
  `‖u‖_{\dot{H}^1}^2 = ∑ i, ‖∂_{b i} u‖_{L²}^2` on Schwartz functions.
* `BesselPotentialSpace.toBesovZeroInftyTwoCLM`,
  `BesselPotentialSpace.toBesovZeroInftyTwoOfFinrankTwoCLM`,
  `MeasureTheory.Lp.besovZeroInftyTwoOfMemHomSobolevOne`,
  `MeasureTheory.Lp.exists_norm_besovZeroInftyTwoOfMemHomSobolevOne_le`: critical
  `H^{n/2} ↪ B^0_{∞,2}` and 2D `H^1 ↪ B^0_{∞,2}` embeddings.
* `MeasureTheory.Lp.exists_schwartz_memHomSobolev_all_and_pos`,
  `MeasureTheory.Lp.exists_gaussian_memHomSobolev_one_and_not_neg_one_of_finrank_two`,
  `MeasureTheory.Lp.not_memHomSobolev_neg_one_gaussian_finTwo`: positive annulus-supported
  Schwartz witness in `\dot{H}^s` for all `s : ℝ` and 2D Gaussian witness in
  `\dot{H}^1 \ \dot{H}^{-1}`.

## References

* Gaspard Ohlmann, *Scattering of Rational Solutions to the Half-Wave Maps Equation*,
  arXiv:2502.08604 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric TemperedDistribution Topology
open scoped BesselPotentialSpace ENNReal LineDeriv Real SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-! ### 1. Homogeneous `L²` Sobolev Membership and Norm -/

namespace MeasureTheory.Lp

/-- The weighted Fourier function `ξ ↦ (2π ‖ξ‖)^s • (𝓕 f) ξ` defining `\dot{H}^s(E, F)`. -/
private abbrev homSobolevWeighted (s : ℝ) (f : Lp F 2 (volume : Measure E)) (ξ : E) : F :=
  (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ

private lemma aestronglyMeasurable_homSobolevWeighted (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    AEStronglyMeasurable (homSobolevWeighted s f) (volume : Measure E) := by
  have hmeas : Measurable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_const.mul continuous_norm).measurable.pow_const s)
  exact hmeas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 f))

private lemma norm_homSobolevWeighted_sq (s : ℝ) (f : Lp F 2 (volume : Measure E)) (ξ : E) :
    ‖homSobolevWeighted s f ξ‖ ^ 2 =
      (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  have hnonneg : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
  rw [homSobolevWeighted, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hnonneg s), mul_pow,
    ← Real.rpow_two ((2 * Real.pi * ‖ξ‖) ^ s), ← Real.rpow_mul hnonneg, mul_comm s 2]

omit [CompleteSpace F] in
private lemma norm_sq_eq_integral_norm_sq (f : Lp F 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

private lemma ae_ne_zero_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) :
    ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  exact compl_mem_ae_iff.2 (measure_singleton (0 : E))

/-- Membership of an `L²` function `f : Lp F 2 volume` in the homogeneous `L²` Sobolev space
`\dot{H}^s(E, F)` of real order `s`: the frequency-weighted Fourier transform
`ξ ↦ (2π ‖ξ‖)^s • (𝓕 f) ξ` belongs to `L²(E, F)`. -/
def MemHomSobolev (s : ℝ) (f : Lp F 2 (volume : Measure E)) : Prop :=
  MemLp (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
    (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)

/-- The homogeneous `L²` Sobolev norm `‖f‖_{\dot{H}^s}` of `f : Lp F 2 volume`, defined as the
`L²` norm of `ξ ↦ (2π ‖ξ‖)^s • (𝓕 f) ξ`. -/
def homSobolevNorm (s : ℝ) (f : Lp F 2 (volume : Measure E)) : ℝ :=
  (eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
    (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)).toReal

/-- Definitional unfolding of `MeasureTheory.Lp.MemHomSobolev`. -/
theorem memHomSobolev_def (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    MemHomSobolev s f ↔
      MemLp (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) := by
  rfl

/-- Definitional unfolding of `MeasureTheory.Lp.homSobolevNorm`. -/
theorem homSobolevNorm_def (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    homSobolevNorm s f =
      (eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)).toReal := by
  rfl

/-- Integral characterization of `MemHomSobolev`: `f ∈ \dot{H}^s(E, F)` if and only if
`ξ ↦ (2π ‖ξ‖)^{2s} ‖(𝓕 f) ξ‖²` is integrable on `E`. -/
theorem memHomSobolev_iff {s : ℝ} {f : Lp F 2 (volume : Measure E)} :
    MemHomSobolev s f ↔
      Integrable (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) (volume : Measure E) := by
  rw [memHomSobolev_def,
    memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_homSobolevWeighted s f)]
  exact integrable_congr (Eventually.of_forall fun ξ ↦ norm_homSobolevWeighted_sq s f ξ)

/-- The homogeneous Sobolev norm is nonnegative. -/
theorem homSobolevNorm_nonneg (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    0 ≤ homSobolevNorm s f := by
  rw [homSobolevNorm_def]
  exact ENNReal.toReal_nonneg

@[simp]
theorem memHomSobolev_zero (s : ℝ) :
    MemHomSobolev s (0 : Lp F 2 (volume : Measure E)) := by
  rw [memHomSobolev_def]
  refine (MemLp.zero (p := 2) (μ := (volume : Measure E)) (ε := F)).ae_eq ?_
  filter_upwards [Lp.coeFn_zero F 2 (volume : Measure E)] with ξ hξ
  simp only [Pi.zero_apply, FourierTransform.fourier_zero, hξ, smul_zero]

@[simp]
theorem homSobolevNorm_zero (s : ℝ) :
    homSobolevNorm s (0 : Lp F 2 (volume : Measure E)) = 0 := by
  rw [homSobolevNorm_def]
  have hae : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
      (𝓕 (0 : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ) =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure E)] with ξ hξ
    simp only [Pi.zero_apply, FourierTransform.fourier_zero, hξ, smul_zero]
  rw [eLpNorm_congr_ae hae, eLpNorm_zero, ENNReal.toReal_zero]

/-- `\dot{H}^s(E, F)` is closed under addition. -/
theorem MemHomSobolev.add {s : ℝ} {f g : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev s f) (hg : MemHomSobolev s g) : MemHomSobolev s (f + g) := by
  rw [memHomSobolev_def] at hf hg ⊢
  refine (hf.add hg).ae_eq ?_
  filter_upwards [Lp.coeFn_add (𝓕 f) (𝓕 g)] with ξ hξ
  simp only [Pi.add_apply, FourierTransform.fourier_add, hξ, smul_add]

/-- `\dot{H}^s(E, F)` is closed under negation. -/
theorem MemHomSobolev.neg {s : ℝ} {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    MemHomSobolev s (-f) := by
  rw [memHomSobolev_def] at hf ⊢
  refine hf.neg.ae_eq ?_
  filter_upwards [Lp.coeFn_neg (𝓕 f)] with ξ hξ
  simp only [Pi.neg_apply, FourierTransform.fourier_neg, hξ, smul_neg]

/-- `\dot{H}^s(E, F)` is closed under subtraction. -/
theorem MemHomSobolev.sub {s : ℝ} {f g : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev s f) (hg : MemHomSobolev s g) : MemHomSobolev s (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `\dot{H}^s(E, F)` is closed under complex scalar multiplication. -/
theorem MemHomSobolev.smul {s : ℝ} (c : ℂ) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev s f) : MemHomSobolev s (c • f) := by
  rw [memHomSobolev_def] at hf ⊢
  refine (hf.const_smul c).ae_eq ?_
  filter_upwards [Lp.coeFn_smul c (𝓕 f)] with ξ hξ
  simp only [Pi.smul_apply, FourierTransform.fourier_smul, hξ]
  exact smul_comm c _ _

@[simp]
theorem homSobolevNorm_neg (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    homSobolevNorm s (-f) = homSobolevNorm s f := by
  rw [homSobolevNorm_def, homSobolevNorm_def]
  have hae : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 (-f) : Lp F 2 (volume : Measure E)) ξ) =ᵐ[volume]
      -(fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) := by
    filter_upwards [Lp.coeFn_neg (𝓕 f)] with ξ hξ
    simp only [Pi.neg_apply, FourierTransform.fourier_neg, hξ, smul_neg]
  rw [eLpNorm_congr_ae hae, eLpNorm_neg]

@[simp]
theorem homSobolevNorm_smul (s : ℝ) (c : ℂ) (f : Lp F 2 (volume : Measure E)) :
    homSobolevNorm s (c • f) = ‖c‖ * homSobolevNorm s f := by
  rw [homSobolevNorm_def, homSobolevNorm_def]
  have hae : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 (c • f) : Lp F 2 (volume : Measure E)) ξ) =ᵐ[volume]
      c • (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) := by
    filter_upwards [Lp.coeFn_smul c (𝓕 f)] with ξ hξ
    simp only [Pi.smul_apply, FourierTransform.fourier_smul, hξ]
    exact smul_comm _ c _
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Triangle inequality for the homogeneous Sobolev norm on `\dot{H}^s(E, F)`. -/
theorem homSobolevNorm_add_le {s : ℝ} {f g : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev s f) (hg : MemHomSobolev s g) :
    homSobolevNorm s (f + g) ≤ homSobolevNorm s f + homSobolevNorm s g := by
  have hf' : MemLp (homSobolevWeighted s f) 2 (volume : Measure E) := (memHomSobolev_def s f).1 hf
  have hg' : MemLp (homSobolevWeighted s g) 2 (volume : Measure E) := (memHomSobolev_def s g).1 hg
  rw [homSobolevNorm_def, homSobolevNorm_def, homSobolevNorm_def]
  have hae : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 (f + g) : Lp F 2 (volume : Measure E)) ξ) =ᵐ[volume]
      (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) +
      (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 g : Lp F 2 (volume : Measure E)) ξ) := by
    filter_upwards [Lp.coeFn_add (𝓕 f) (𝓕 g)] with ξ hξ
    simp only [Pi.add_apply, FourierTransform.fourier_add, hξ, smul_add]
  rw [eLpNorm_congr_ae hae, ← ENNReal.toReal_add hf'.eLpNorm_ne_top hg'.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf'.eLpNorm_ne_top, hg'.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

/-- Squared homogeneous Sobolev norm as a Fourier-side Bochner integral:
`‖f‖_{\dot{H}^s}² = ∫ ξ, (2π ‖ξ‖)^{2s} ‖(𝓕 f) ξ‖²`. -/
theorem homSobolevNorm_sq_eq_integral {s : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev s f) :
    homSobolevNorm s f ^ 2 =
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  have hf' : MemLp (homSobolevWeighted s f) 2 (volume : Measure E) := (memHomSobolev_def s f).1 hf
  have hnorm : homSobolevNorm s f = ‖hf'.toLp _‖ := by
    rw [homSobolevNorm_def, Lp.norm_toLp]
  rw [hnorm, norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf'.coeFn_toLp] with ξ hξ
  rw [hξ, norm_homSobolevWeighted_sq]

/-- Every `L²` function belongs to the order-zero homogeneous Sobolev space `\dot{H}^0(E, F)`. -/
@[simp]
theorem memHomSobolev_zero_order (f : Lp F 2 (volume : Measure E)) :
    MemHomSobolev 0 f := by
  rw [memHomSobolev_def]
  have hfun : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (0 : ℝ) : ℝ) : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) = (𝓕 f : Lp F 2 (volume : Measure E)) := by
    ext ξ
    simp
  rw [hfun]
  exact Lp.memLp (𝓕 f)

/-- At order `0`, the homogeneous Sobolev norm equals the `L²` norm (by Plancherel). -/
@[simp]
theorem homSobolevNorm_zero_order (f : Lp F 2 (volume : Measure E)) :
    homSobolevNorm 0 f = ‖f‖ := by
  rw [homSobolevNorm_def]
  have hfun : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (0 : ℝ) : ℝ) : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) = (𝓕 f : Lp F 2 (volume : Measure E)) := by
    ext ξ
    simp
  rw [hfun, ← Lp.norm_def, Lp.norm_fourier_eq]

/-- **Definiteness of the homogeneous Sobolev norm.** On any positive-dimensional inner product
space `E`, a function `f ∈ \dot{H}^s(E, F)` has zero `\dot{H}^s` norm if and only if `f = 0`. -/
theorem homSobolevNorm_eq_zero_iff (hdim : 0 < Module.finrank ℝ E) {s : ℝ}
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    homSobolevNorm s f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, homSobolevNorm_zero]⟩
  have hf' : MemLp (homSobolevWeighted s f) 2 (volume : Measure E) := (memHomSobolev_def s f).1 hf
  rw [homSobolevNorm_def, ENNReal.toReal_eq_zero_iff] at h0
  have heLp : eLpNorm (homSobolevWeighted s f) 2 (volume : Measure E) = 0 :=
    h0.resolve_right hf'.eLpNorm_ne_top
  have hae0 := (eLpNorm_eq_zero_iff two_ne_zero).1 heLp
  have hF0 : 𝓕 f = 0 := Lp.ext <| by
    filter_upwards [hae0, ae_ne_zero_of_finrank_pos hdim, Lp.coeFn_zero F 2 (volume : Measure E)]
      with ξ hξ hne hzero
    rw [hzero]
    have hpos : (0 : ℝ) < (2 * Real.pi * ‖ξ‖) ^ s :=
      Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.2 hne)) s
    have hc : ((((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact (smul_eq_zero.1 hξ).resolve_left hc
  exact (Lp.fourierTransformₗᵢ E F).injective (hF0.trans (map_zero _).symm)

/-! ### 2. Homogeneous Sobolev Interpolation Inequality -/

/-- **Homogeneous Sobolev interpolation inequality.** On any positive-dimensional inner product
space `E`, every `f ∈ L²(E, F) ∩ \dot{H}^{-s}(E, F) ∩ \dot{H}^s(E, F)` satisfies
`‖f‖² ≤ ‖f‖_{\dot{H}^{-s}} ‖f‖_{\dot{H}^s}`. -/
theorem norm_sq_le_homSobolevNorm_neg_mul (hdim : 0 < Module.finrank ℝ E) {s : ℝ}
    {f : Lp F 2 (volume : Measure E)} (hf_neg : MemHomSobolev (-s) f)
    (hf_pos : MemHomSobolev s f) :
    ‖f‖ ^ 2 ≤ homSobolevNorm (-s) f * homSobolevNorm s f := by
  let u : E → ℝ := fun ξ ↦ ‖homSobolevWeighted (-s) f ξ‖
  let v : E → ℝ := fun ξ ↦ ‖homSobolevWeighted s f ξ‖
  have hu : MemLp u (ENNReal.ofReal 2) (volume : Measure E) := by
    rw [ENNReal.ofReal_ofNat]
    exact ((memHomSobolev_def (-s) f).1 hf_neg).norm
  have hv : MemLp v (ENNReal.ofReal 2) (volume : Measure E) := by
    rw [ENNReal.ofReal_ofNat]
    exact ((memHomSobolev_def s f).1 hf_pos).norm
  have hinner : ‖f‖ ^ 2 = ∫ ξ, u ξ * v ξ := by
    rw [← Lp.norm_fourier_eq f, norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_of_finrank_pos hdim] with ξ hne
    have hpos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hne)
    have hmul : (2 * Real.pi * ‖ξ‖) ^ (-s) * (2 * Real.pi * ‖ξ‖) ^ s = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    have huξ : u ξ = (2 * Real.pi * ‖ξ‖) ^ (-s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ := by
      simp only [u, homSobolevWeighted, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    have hvξ : v ξ = (2 * Real.pi * ‖ξ‖) ^ s * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ := by
      simp only [v, homSobolevWeighted, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    rw [huξ, hvξ]
    calc ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2
        = 1 * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := (one_mul _).symm
      _ = ((2 * Real.pi * ‖ξ‖) ^ (-s) * (2 * Real.pi * ‖ξ‖) ^ s) *
            ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by rw [hmul]
      _ = (2 * Real.pi * ‖ξ‖) ^ (-s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ *
            ((2 * Real.pi * ‖ξ‖) ^ s * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖) := by ring
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun ξ ↦ norm_nonneg (homSobolevWeighted (-s) f ξ))
    (Eventually.of_forall fun ξ ↦ norm_nonneg (homSobolevWeighted s f ξ))
    hu hv
  rw [hinner]
  refine hcs.trans_eq ?_
  have hrhs (t : ℝ) (ht : MemHomSobolev t f) :
      (∫ ξ, ‖homSobolevWeighted t f ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = homSobolevNorm t f := by
    have hsq : ∫ ξ, ‖homSobolevWeighted t f ξ‖ ^ (2 : ℝ) = homSobolevNorm t f ^ 2 := by
      rw [homSobolevNorm_sq_eq_integral ht]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Real.rpow_two, norm_homSobolevWeighted_sq]
    rw [hsq, ← Real.rpow_two, ← Real.rpow_mul (homSobolevNorm_nonneg t f)]
    norm_num
  rw [hrhs (-s) hf_neg, hrhs s hf_pos]

/-- **First-order homogeneous Sobolev interpolation inequality.** On any positive-dimensional inner
product space `E`, every `f ∈ L²(E, F) ∩ \dot{H}^{-1}(E, F) ∩ \dot{H}^1(E, F)` satisfies
`‖f‖² ≤ ‖f‖_{\dot{H}^{-1}} ‖f‖_{\dot{H}^1}`. -/
theorem norm_sq_le_homSobolevNorm_neg_one_mul_one (hdim : 0 < Module.finrank ℝ E)
    {f : Lp F 2 (volume : Measure E)} (hf_neg : MemHomSobolev (-1) f)
    (hf_pos : MemHomSobolev 1 f) :
    ‖f‖ ^ 2 ≤ homSobolevNorm (-1) f * homSobolevNorm 1 f :=
  norm_sq_le_homSobolevNorm_neg_mul hdim hf_neg hf_pos

/-! ### 3. Equivalence with `BesselPotentialSpace` for `s ≥ 0`
-/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma besselWeight_le_two_rpow_mul_one_add {s : ℝ} (hs : 0 ≤ s) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) * (1 + (2 * Real.pi * ‖ξ‖) ^ s) := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  rcases le_total ‖ξ‖ 1 with hξ | hξ
  · have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg ξ]
    calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
        ≤ 2 ^ (s / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 2 ^ (s / 2) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (s / 2) * (1 + (2 * Real.pi * ‖ξ‖) ^ s) := by
          gcongr; linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * ‖ξ‖) s]
  · have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
    have hpow : (‖ξ‖ ^ 2) ^ (s / 2) = ‖ξ‖ ^ s := by
      rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ)]
      ring_nf
    calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
        ≤ (2 * ‖ξ‖ ^ 2) ^ (s / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 2 ^ (s / 2) * (‖ξ‖ ^ 2) ^ (s / 2) := Real.mul_rpow zero_le_two (sq_nonneg _)
      _ = 2 ^ (s / 2) * ‖ξ‖ ^ s := by rw [hpow]
      _ ≤ 2 ^ (s / 2) * (2 * Real.pi * ‖ξ‖) ^ s := by
          gcongr
          exact le_mul_of_one_le_left (norm_nonneg ξ) h2pi
      _ ≤ 2 ^ (s / 2) * (1 + (2 * Real.pi * ‖ξ‖) ^ s) := by gcongr; linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma homWeight_le_mul_besselWeight {s : ℝ} (hs : 0 ≤ s) (ξ : E) :
    (2 * Real.pi * ‖ξ‖) ^ s ≤ (2 * Real.pi) ^ s * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
  have hpow : ‖ξ‖ ^ s = (‖ξ‖ ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ)]
    ring_nf
  rw [Real.mul_rpow (by positivity) (norm_nonneg ξ), hpow]
  gcongr
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_besselWeight (s : ℝ) :
    Continuous (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)))

private lemma aestronglyMeasurable_besselWeight_smul_fourier (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    AEStronglyMeasurable
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) (volume : Measure E) :=
  (continuous_besselWeight (E := E) s).aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 f))

private lemma memLp_besselWeight_smul_fourier {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) := by
  have hdom : MemLp (fun ξ : E ↦ 2 ^ (s / 2) *
      (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ + ‖homSobolevWeighted s f ξ‖)) 2
      (volume : Measure E) :=
    ((Lp.memLp (𝓕 f)).norm.add ((memHomSobolev_def s f).1 hf).norm).const_mul (2 ^ (s / 2))
  refine hdom.mono' (aestronglyMeasurable_besselWeight_smul_fourier s f)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖
      ≤ (2 ^ (s / 2) * (1 + (2 * Real.pi * ‖ξ‖) ^ s)) *
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ :=
        mul_le_mul_of_nonneg_right (besselWeight_le_two_rpow_mul_one_add hs ξ) (norm_nonneg _)
    _ = 2 ^ (s / 2) * (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ + ‖homSobolevWeighted s f ξ‖) := by
        rw [homSobolevWeighted, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]
        ring

private lemma smulLeftCLM_besselWeight_fourier_eq_toLp {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 (f : 𝓢'(E, F))) =
      ((memLp_besselWeight_smul_fourier hs hf).toLp _ : 𝓢'(E, F)) := by
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [Lp.fourier_toTemperedDistribution_eq f]
  ext φ
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_besselWeight_smul_fourier hs hf).coeFn_toLp] with ξ hξ
  rw [hξ]

/-- **Identification `L² ∩ \dot{H}^s = H^s` for `s ≥ 0`.** A function `f ∈ L²(E, F)` belongs to
the homogeneous Sobolev space `\dot{H}^s(E, F)` if and only if its tempered distribution belongs
to Mathlib's Bessel-potential Sobolev space `H^{s,2}(E, F)`. -/
theorem memHomSobolev_iff_memSobolev {s : ℝ} (hs : 0 ≤ s) {f : Lp F 2 (volume : Measure E)} :
    MemHomSobolev s f ↔ (f : 𝓢'(E, F)).MemSobolev s 2 := by
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨fun hf ↦ ⟨(memLp_besselWeight_smul_fourier hs hf).toLp _,
    smulLeftCLM_besselWeight_fourier_eq_toLp hs hf⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hloc : LocallyIntegrable
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) (volume : Measure E) :=
    ((Lp.memLp (𝓕 f)).locallyIntegrable one_le_two).continuous_smul (continuous_besselWeight s)
  have hgae : g =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq g hloc fun φ ↦ ?_
    rw [← hg, Lp.fourier_toTemperedDistribution_eq f,
      Lp.smulLeftCLM_toTemperedDistribution_apply hw]
  rw [memHomSobolev_def]
  refine ((Lp.memLp g).norm.const_mul ((2 * Real.pi) ^ s)).mono'
    (aestronglyMeasurable_homSobolevWeighted s f) ?_
  filter_upwards [hgae] with ξ hξ
  rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), hξ, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (homWeight_le_mul_besselWeight hs ξ) (norm_nonneg _)

/-- Construct the element of Mathlib's `BesselPotentialSpace` `H^{s}(E, F)` associated to
`f ∈ L²(E, F) ∩ \dot{H}^s(E, F)` for `s ≥ 0`. -/
def toBesselPotentialSpace {s : ℝ} (hs : 0 ≤ s) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev s f) : H^{s}(E, F) where
  toDistr := (f : 𝓢'(E, F))
  toLp := 𝓕⁻ ((memLp_besselWeight_smul_fourier hs hf).toLp _)
  bessel_toDistr_eq_toLp := by
    rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply]
    have h := smulLeftCLM_besselWeight_fourier_eq_toLp hs hf
    apply_fun 𝓕⁻ at h
    rw [h, Lp.fourierInv_toTemperedDistribution_eq]

/-- `toBesselPotentialSpace` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_toBesselPotentialSpace {s : ℝ} (hs : 0 ≤ s) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev s f) :
    (toBesselPotentialSpace hs hf).toDistr = (f : 𝓢'(E, F)) := by
  rfl

/-- The `H^s` norm of `toBesselPotentialSpace hs hf` equals the `L²` norm of the Bessel-weighted
Fourier transform. -/
private lemma norm_toBesselPotentialSpace_eq_eLpNorm {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    ‖toBesselPotentialSpace hs hf‖ =
      (eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)).toReal := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toBesselPotentialSpace,
    ← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq, Lp.norm_toLp]

/-- Lower bound: the `L²` norm is bounded by the `H^s` norm for `s ≥ 0`. -/
theorem norm_le_norm_toBesselPotentialSpace {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    ‖f‖ ≤ ‖toBesselPotentialSpace hs hf‖ := by
  rw [norm_toBesselPotentialSpace_eq_eLpNorm hs hf, ← Lp.norm_fourier_eq f, Lp.norm_def]
  refine ENNReal.toReal_mono (memLp_besselWeight_smul_fourier hs hf).eLpNorm_ne_top
    (eLpNorm_mono (Lp.aestronglyMeasurable (𝓕 f)) fun ξ ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) (by positivity)
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- Lower bound: the `\dot{H}^s` norm is bounded by `(2π)^s` times the `H^s` norm for `s ≥ 0`. -/
theorem homSobolevNorm_le_mul_norm_toBesselPotentialSpace {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    homSobolevNorm s f ≤ (2 * Real.pi) ^ s * ‖toBesselPotentialSpace hs hf‖ := by
  rw [homSobolevNorm_def, norm_toBesselPotentialSpace_eq_eLpNorm hs hf]
  have hC : (0 : ℝ) ≤ (2 * Real.pi) ^ s := by positivity
  rw [← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memLp_besselWeight_smul_fourier hs hf).eLpNorm_ne_top) ?_
  let besselF : E → F := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ
  have hle : eLpNorm (homSobolevWeighted s f) 2 (volume : Measure E) ≤
      eLpNorm ((((2 * Real.pi) ^ s : ℝ) : ℂ) • besselF) 2 (volume : Measure E) := by
    refine eLpNorm_mono (aestronglyMeasurable_homSobolevWeighted s f) fun ξ ↦ ?_
    simp only [homSobolevWeighted, besselF, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hC, ← mul_assoc]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) (s / 2))]
    exact mul_le_mul_of_nonneg_right (homWeight_le_mul_besselWeight hs ξ) (norm_nonneg _)
  refine hle.trans_eq ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC]

/-- Upper bound: `‖toBesselPotentialSpace hs hf‖ ≤ 2^(s/2) (‖f‖ + ‖f‖_{\dot{H}^s})` for `s ≥ 0`. -/
theorem norm_toBesselPotentialSpace_le {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    ‖toBesselPotentialSpace hs hf‖ ≤ 2 ^ (s / 2) * (‖f‖ + homSobolevNorm s f) := by
  have hf' : MemLp (homSobolevWeighted s f) 2 (volume : Measure E) := (memHomSobolev_def s f).1 hf
  rw [norm_toBesselPotentialSpace_eq_eLpNorm hs hf, homSobolevNorm_def, ← Lp.norm_fourier_eq f,
    Lp.norm_def]
  have hC : (0 : ℝ) ≤ 2 ^ (s / 2) := by positivity
  have h1 : eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) ≤
      ENNReal.ofReal (2 ^ (s / 2)) *
        (eLpNorm (𝓕 f : Lp F 2 (volume : Measure E)) 2 (volume : Measure E) +
          eLpNorm (homSobolevWeighted s f) 2 (volume : Measure E)) := by
    have hmono : eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
          (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) ≤
        eLpNorm (fun ξ : E ↦ 2 ^ (s / 2) *
          (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ + ‖homSobolevWeighted s f ξ‖)) 2
          (volume : Measure E) := by
      refine eLpNorm_mono (aestronglyMeasurable_besselWeight_smul_fourier s f) fun ξ ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖
          ≤ (2 ^ (s / 2) * (1 + (2 * Real.pi * ‖ξ‖) ^ s)) *
              ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ :=
            mul_le_mul_of_nonneg_right (besselWeight_le_two_rpow_mul_one_add hs ξ) (norm_nonneg _)
        _ = 2 ^ (s / 2) *
              (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ + ‖homSobolevWeighted s f ξ‖) := by
            rw [homSobolevWeighted, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]
            ring
    refine hmono.trans ?_
    have hsmul : (fun ξ : E ↦ 2 ^ (s / 2) *
          (‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ + ‖homSobolevWeighted s f ξ‖)) =
        (2 ^ (s / 2) : ℝ) • ((fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖) +
          fun ξ ↦ ‖homSobolevWeighted s f ξ‖) := rfl
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
    refine mul_le_mul_right ?_ _
    refine (eLpNorm_add_le one_le_two).trans_eq ?_
    rw [eLpNorm_norm (hf := Lp.aestronglyMeasurable (𝓕 f)),
      eLpNorm_norm (hf := aestronglyMeasurable_homSobolevWeighted s f)]
  rw [← ENNReal.toReal_add (Lp.eLpNorm_ne_top (𝓕 f)) hf'.eLpNorm_ne_top, ← ENNReal.toReal_ofReal hC,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top (𝓕 f), hf'.eLpNorm_ne_top⟩)) h1

/-- Combined lower bound: `‖f‖ + ‖f‖_{\dot{H}^s} ≤ (1 + (2π)^s) ‖toBesselPotentialSpace hs hf‖`. -/
theorem norm_add_homSobolevNorm_le_mul_norm_toBesselPotentialSpace {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    ‖f‖ + homSobolevNorm s f ≤ (1 + (2 * Real.pi) ^ s) * ‖toBesselPotentialSpace hs hf‖ := by
  have h1 := norm_le_norm_toBesselPotentialSpace hs hf
  have h2 := homSobolevNorm_le_mul_norm_toBesselPotentialSpace hs hf
  linarith

/-- **Explicit two-sided norm equivalence between `H^s(E, F)` and `L² ∩ \dot{H}^s(E, F)`** for
`s ≥ 0`: `(1 + (2π)^s)⁻¹ (‖f‖ + ‖f‖_{\dot{H}^s}) ≤ ‖toBesselPotentialSpace hs hf‖` and
`‖toBesselPotentialSpace hs hf‖ ≤ 2^(s/2) (‖f‖ + ‖f‖_{\dot{H}^s})`. -/
theorem norm_toBesselPotentialSpace_two_sided {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev s f) :
    (1 + (2 * Real.pi) ^ s)⁻¹ * (‖f‖ + homSobolevNorm s f) ≤ ‖toBesselPotentialSpace hs hf‖ ∧
      ‖toBesselPotentialSpace hs hf‖ ≤ 2 ^ (s / 2) * (‖f‖ + homSobolevNorm s f) := by
  refine ⟨?_, norm_toBesselPotentialSpace_le hs hf⟩
  have hpos : (0 : ℝ) < 1 + (2 * Real.pi) ^ s := by positivity
  rw [inv_mul_le_iff₀ hpos]
  exact norm_add_homSobolevNorm_le_mul_norm_toBesselPotentialSpace hs hf

end MeasureTheory.Lp

/-! ### 4. Derivative Characterization of `\dot{H}^1` -/

namespace SchwartzMap

/-- Every Schwartz function belongs to `\dot{H}^s(E, F)` for all nonnegative orders `s ≥ 0`. -/
theorem memHomSobolev_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u : 𝓢(E, F)) :
    Lp.MemHomSobolev s (u.toLp 2) := by
  rw [Lp.memHomSobolev_iff_memSobolev hs, Lp.toTemperedDistribution_toLp_eq]
  exact u.memSobolev

/-- **Derivative characterization of `\dot{H}^1` on Schwartz functions.** For any Schwartz function
`u : 𝓢(E, F)` and any finite orthonormal basis `b` of `E`,
`‖u‖_{\dot{H}^1}² = ∑ i, ‖∂_{b i} u‖_{L²}²`. -/
theorem homSobolevNorm_one_sq_eq_sum_norm_lineDerivOp_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : 𝓢(E, F)) :
    Lp.homSobolevNorm 1 (u.toLp 2) ^ 2 = ∑ i, ‖(∂_{b i} u).toLp 2‖ ^ 2 := by
  have hF (g : 𝓢(E, F)) : ‖g.toLp 2‖ ^ 2 = ∫ ξ, ‖𝓕 g ξ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, toLp_fourier_eq, norm_toLp' two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← Real.rpow_two,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have hint (g : 𝓢(E, F)) : Integrable (fun ξ ↦ ‖𝓕 g ξ‖ ^ 2) :=
    ((𝓕 g).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  rw [Lp.homSobolevNorm_sq_eq_integral (memHomSobolev_of_nonneg zero_le_one u)]
  simp_rw [hF]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint (∂_{b i} u)]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 u).coeFn_toLp (p := 2) two_ne_zero] with ξ hξ
  rw [SchwartzMap.toLp_fourier_eq, hξ]
  have hsum : ∑ i : ι, ‖𝓕 (∂_{b i} u) ξ‖ ^ 2 =
      (2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    have hterm (i : ι) : ‖𝓕 (∂_{b i} u) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * (inner ℝ ξ (b i)) ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
      rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, mul_pow, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_I, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs, mul_one, mul_pow, mul_pow,
        sq_abs]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left, mul_pow]
  rw [hsum]
  norm_num

end SchwartzMap

/-! ### 5. Critical Besov Embedding `H^{n/2} ↪ B^0_{∞,2}` and 2D `H^1 ↪ B^0_{∞,2}`
-/

namespace TemperedDistribution

/-- **Critical Sobolev–Besov membership `H^{n/2}(E, F) ⊆ B^0_{∞,2}(E, F)`.** -/
theorem MemSobolev.memBesov_zero_infty_two (φ : ContDiffBump (0 : E)) {u : 𝓢'(E, F)}
    (hu : u.MemSobolev ((Module.finrank ℝ E : ℝ) / 2) 2) :
    u.MemBesov φ 0 (∞ : ℝ≥0∞) 2 := by
  have h1 : u.MemBesov φ ((Module.finrank ℝ E : ℝ) / 2) 2 2 :=
    (memBesov_two_two_iff_memSobolev φ).2 hu
  have h2 := h1.mono_exponent (r := (∞ : ℝ≥0∞)) le_top
  have hs : (Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 0 := by
    simp [div_eq_mul_inv]
  rwa [hs] at h2

end TemperedDistribution

namespace BesselPotentialSpace

variable (E F) in
private def copyEquiv {s s' : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hs : s = s') :
    H^{s, p}(E, F) ≃ₗᵢ[ℂ] H^{s', p}(E, F) where
  toFun u := u.copy s' hs
  invFun v := v.copy s hs.symm
  map_add' _ _ := ext (by
    rw [toDistr_copy _ hs, toDistr_add, toDistr_add, toDistr_copy _ hs, toDistr_copy _ hs])
  map_smul' _ _ := ext (by
    rw [toDistr_copy _ hs, toDistr_smul, RingHom.id_apply, toDistr_smul, toDistr_copy _ hs])
  left_inv _ := ext (by rw [toDistr_copy _ hs.symm, toDistr_copy _ hs])
  right_inv _ := ext (by rw [toDistr_copy _ hs, toDistr_copy _ hs.symm])
  norm_map' u := by
    rw [← norm_toLp_eq, ← norm_toLp_eq]
    change ‖(u.copy s' hs).toLp‖ = ‖u.toLp‖
    rw [toLp_copy _ hs]

variable (F) in
/-- **Critical Sobolev–Besov embedding `H^{n/2}(E, F) →L[ℂ] B^0_{∞,2}(E, F)`.** Combining the
Hilbert–Plancherel isomorphism `H^{n/2}(E, F) ≃L[ℂ] B^{n/2}_{2,2}(E, F)` with Bernstein's
embedding `B^{n/2}_{2,2}(E, F) →L[ℂ] B^0_{∞,2}(E, F)` yields an injective continuous `ℂ`-linear
map preserving the underlying tempered distribution. -/
def toBesovZeroInftyTwoCLM (φ : ContDiffBump (0 : E)) :
    H^{(Module.finrank ℝ E : ℝ) / 2}(E, F) →L[ℂ] TauCeti.BesovSpace F φ 0 (∞ : ℝ≥0∞) 2 :=
  let hs : (Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 0 := by
    simp [div_eq_mul_inv]
  (TauCeti.BesovSpace.copyEquiv F φ (∞ : ℝ≥0∞) 2 hs).toContinuousLinearEquiv.toContinuousLinearMap
    ∘L TauCeti.BesovSpace.inclusionOfExponentLE F φ 2 (le_top : (2 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) ∘L
      (TauCeti.BesovSpace.equivBesselPotentialSpace F φ
        ((Module.finrank ℝ E : ℝ) / 2)).symm.toContinuousLinearMap

/-- `toBesovZeroInftyTwoCLM` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_toBesovZeroInftyTwoCLM (φ : ContDiffBump (0 : E))
    (u : H^{(Module.finrank ℝ E : ℝ) / 2}(E, F)) :
    (toBesovZeroInftyTwoCLM F φ u).toDistr = u.toDistr := by
  simp only [toBesovZeroInftyTwoCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    TauCeti.BesovSpace.toDistr_copyEquiv, TauCeti.BesovSpace.toDistr_inclusionOfExponentLE,
    TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace_symm]

/-- **Injectivity of the critical embedding `H^{n/2}(E, F) →L[ℂ] B^0_{∞,2}(E, F)`.** -/
theorem toBesovZeroInftyTwoCLM_injective (φ : ContDiffBump (0 : E)) :
    Function.Injective (toBesovZeroInftyTwoCLM (E := E) F φ) := fun u v huv ↦
  ext (by rw [← toDistr_toBesovZeroInftyTwoCLM φ u, ← toDistr_toBesovZeroInftyTwoCLM φ v, huv])

variable (F) in
/-- **Two-dimensional critical embedding `H^1(E, F) →L[ℂ] B^0_{∞,2}(E, F)`.** Specialization of
`toBesovZeroInftyTwoCLM` to any two-dimensional real inner product space (`Module.finrank ℝ E = 2`),
in particular `EuclideanSpace ℝ (Fin 2)`. -/
def toBesovZeroInftyTwoOfFinrankTwoCLM (hdim : Module.finrank ℝ E = 2) (φ : ContDiffBump (0 : E)) :
    H^{1}(E, F) →L[ℂ] TauCeti.BesovSpace F φ 0 (∞ : ℝ≥0∞) 2 :=
  let hs : (1 : ℝ) = (Module.finrank ℝ E : ℝ) / 2 := by rw [hdim]; norm_num
  toBesovZeroInftyTwoCLM F φ ∘L
    (copyEquiv E F 2 hs).toContinuousLinearEquiv.toContinuousLinearMap

/-- `toBesovZeroInftyTwoOfFinrankTwoCLM` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_toBesovZeroInftyTwoOfFinrankTwoCLM (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) (u : H^{1}(E, F)) :
    (toBesovZeroInftyTwoOfFinrankTwoCLM F hdim φ u).toDistr = u.toDistr := by
  simp only [toBesovZeroInftyTwoOfFinrankTwoCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    toDistr_toBesovZeroInftyTwoCLM]
  exact toDistr_copy u (by rw [hdim]; norm_num)

/-- **Injectivity of the two-dimensional embedding `H^1(E, F) →L[ℂ] B^0_{∞,2}(E, F)`.** -/
theorem toBesovZeroInftyTwoOfFinrankTwoCLM_injective (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) :
    Function.Injective (toBesovZeroInftyTwoOfFinrankTwoCLM (E := E) F hdim φ) := fun u v huv ↦
  ext (by
    rw [← toDistr_toBesovZeroInftyTwoOfFinrankTwoCLM hdim φ u,
      ← toDistr_toBesovZeroInftyTwoOfFinrankTwoCLM hdim φ v, huv])

end BesselPotentialSpace

namespace MeasureTheory.Lp

/-- In dimension `2`, every `f ∈ L²(E, F) ∩ \dot{H}^1(E, F)` belongs to `B^0_{∞,2}(E, F)`. -/
theorem MemHomSobolev.memBesov_zero_infty_two_of_finrank_two (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev 1 f) :
    (f : 𝓢'(E, F)).MemBesov φ 0 (∞ : ℝ≥0∞) 2 := by
  have h1 : (f : 𝓢'(E, F)).MemSobolev 1 2 := (memHomSobolev_iff_memSobolev zero_le_one).1 hf
  have hdim' : (Module.finrank ℝ E : ℝ) / 2 = 1 := by rw [hdim]; norm_num
  exact (hdim'.symm ▸ h1).memBesov_zero_infty_two φ

/-- The element of `B^0_{∞,2}(E, F)` represented by `f ∈ L²(E, F) ∩ \dot{H}^1(E, F)` in
dimension `2`. -/
def besovZeroInftyTwoOfMemHomSobolevOne (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) (f : Lp F 2 (volume : Measure E)) (hf : MemHomSobolev 1 f) :
    TauCeti.BesovSpace F φ 0 (∞ : ℝ≥0∞) 2 :=
  BesselPotentialSpace.toBesovZeroInftyTwoOfFinrankTwoCLM F hdim φ
    (toBesselPotentialSpace zero_le_one hf)

/-- Definitional unfolding of `MeasureTheory.Lp.besovZeroInftyTwoOfMemHomSobolevOne`. -/
theorem besovZeroInftyTwoOfMemHomSobolevOne_def (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) (f : Lp F 2 (volume : Measure E)) (hf : MemHomSobolev 1 f) :
    besovZeroInftyTwoOfMemHomSobolevOne hdim φ f hf =
      BesselPotentialSpace.toBesovZeroInftyTwoOfFinrankTwoCLM F hdim φ
        (toBesselPotentialSpace zero_le_one hf) := by
  rfl

/-- `besovZeroInftyTwoOfMemHomSobolevOne` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_besovZeroInftyTwoOfMemHomSobolevOne (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) (f : Lp F 2 (volume : Measure E)) (hf : MemHomSobolev 1 f) :
    (besovZeroInftyTwoOfMemHomSobolevOne hdim φ f hf).toDistr = (f : 𝓢'(E, F)) := by
  simp [besovZeroInftyTwoOfMemHomSobolevOne]

/-- Quantitative two-dimensional `L² ∩ \dot{H}^1 ↪ B^0_{∞,2}` bound with explicit operator-norm
constant. -/
theorem norm_besovZeroInftyTwoOfMemHomSobolevOne_le (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) (f : Lp F 2 (volume : Measure E)) (hf : MemHomSobolev 1 f) :
    ‖besovZeroInftyTwoOfMemHomSobolevOne hdim φ f hf‖ ≤
      ‖BesselPotentialSpace.toBesovZeroInftyTwoOfFinrankTwoCLM F hdim φ‖ * √2 *
        (‖f‖ + homSobolevNorm 1 f) := by
  set T := BesselPotentialSpace.toBesovZeroInftyTwoOfFinrankTwoCLM F hdim φ
  calc ‖besovZeroInftyTwoOfMemHomSobolevOne hdim φ f hf‖
      ≤ ‖T‖ * ‖toBesselPotentialSpace zero_le_one hf‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (2 ^ ((1 : ℝ) / 2) * (‖f‖ + homSobolevNorm 1 f)) :=
        mul_le_mul_of_nonneg_left (norm_toBesselPotentialSpace_le zero_le_one hf) (norm_nonneg T)
    _ = ‖T‖ * √2 * (‖f‖ + homSobolevNorm 1 f) := by rw [← Real.sqrt_eq_rpow, mul_assoc]

/-- **Two-dimensional `L² ∩ \dot{H}^1 ↪ B^0_{∞,2}` norm estimate.** There exists `C ≥ 0`
(depending only on `E`, `F`, and `φ`) such that every `f ∈ L²(E, F) ∩ \dot{H}^1(E, F)` satisfies
`‖f‖_{B^0_{∞,2}} ≤ C (‖f‖_{L²} + ‖f‖_{\dot{H}^1})`. -/
theorem exists_norm_besovZeroInftyTwoOfMemHomSobolevOne_le (hdim : Module.finrank ℝ E = 2)
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp F 2 (volume : Measure E)) (hf : MemHomSobolev 1 f),
      ‖besovZeroInftyTwoOfMemHomSobolevOne hdim φ f hf‖ ≤ C * (‖f‖ + homSobolevNorm 1 f) :=
  ⟨‖BesselPotentialSpace.toBesovZeroInftyTwoOfFinrankTwoCLM F hdim φ‖ * √2, by positivity,
    fun f hf ↦ norm_besovZeroInftyTwoOfMemHomSobolevOne_le hdim φ f hf⟩

/-! ### 6. Non-Vacuity Positive and Negative Witnesses -/

private lemma memHomSobolev_fourierInv_of_support_annulus {h : 𝓢(E, ℂ)}
    (hsupp : ∀ ξ : E, h ξ ≠ 0 → 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3) (s : ℝ) :
    MemHomSobolev s ((𝓕⁻ h).toLp 2) := by
  rw [memHomSobolev_def]
  let M : ℝ := max ((2 * Real.pi * 1) ^ s) ((2 * Real.pi * 3) ^ s)
  refine ((h.memLp 2 two_ne_zero).norm.const_mul M).mono'
    (aestronglyMeasurable_homSobolevWeighted s ((𝓕⁻ h).toLp 2)) ?_
  have hFae : (𝓕 ((𝓕⁻ h).toLp 2) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] h := by
    rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
    exact h.coeFn_toLp two_ne_zero
  filter_upwards [hFae] with ξ hξ
  rw [homSobolevWeighted, hξ, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]
  by_cases h0 : h ξ = 0
  · simp [h0]
  · obtain ⟨hlo, hhi⟩ := hsupp ξ h0
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt 0 s with hs | hs
    · exact (Real.rpow_le_rpow (by positivity) (by gcongr) hs).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hs.le).trans
        (le_max_left _ _)

private lemma toLp_two_ne_zero_of_ne_zero {h : 𝓢(E, ℂ)} {x : E} (hx : h x ≠ 0) :
    h.toLp 2 ≠ 0 := by
  intro h0
  have hzero : (0 : 𝓢(E, ℂ)).toLp 2 = 0 := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero]
  have hh0 : h = 0 :=
    SchwartzMap.injective_toLp (E := E) (F := ℂ) two_ne_zero volume (h0.trans hzero.symm)
  exact hx (by simp [hh0])

/-- **Positive non-vacuity witness.** On every positive-dimensional real inner product space `E`,
there exists a nonzero Schwartz function `g : 𝓢(E, ℂ)` (whose Fourier transform is compactly
supported in an annulus away from `0`) belonging to `\dot{H}^s(E, ℂ)` for every `s : ℝ`, with
strictly positive `L²`, `\dot{H}^s`, `\dot{H}^{-1}`, and `\dot{H}^1` norms. -/
theorem exists_schwartz_memHomSobolev_all_and_pos (hdim : 0 < Module.finrank ℝ E) :
    ∃ g : 𝓢(E, ℂ), (∀ s : ℝ, MemHomSobolev s (g.toLp 2)) ∧ 0 < ‖g.toLp 2‖ ∧
      (∀ s : ℝ, 0 < homSobolevNorm s (g.toLp 2)) ∧
      0 < homSobolevNorm (-1) (g.toLp 2) ∧ 0 < homSobolevNorm 1 (g.toLp 2) := by
  let b := stdOrthonormalBasis ℝ E
  let e : E := b ⟨0, hdim⟩
  have he : ‖e‖ = 1 := b.orthonormal.1 ⟨0, hdim⟩
  let χ : ContDiffBump ((2 : ℝ) • e) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let h : 𝓢(E, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hh_supp : ∀ ξ : E, h ξ ≠ 0 → 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 := fun ξ hξ ↦ by
    have hχ0 : χ ξ ≠ 0 := fun h0 ↦ hξ (by change ((χ ξ : ℝ) : ℂ) = 0; simp [h0])
    have hdist : dist ξ ((2 : ℝ) • e) < 1 := lt_of_not_ge fun hle ↦ hχ0 (χ.zero_of_le_dist hle)
    rw [_root_.dist_eq_norm] at hdist
    have h2e : ‖(2 : ℝ) • e‖ = 2 := by rw [norm_smul, Real.norm_of_nonneg zero_le_two, he, mul_one]
    have hlo : 1 ≤ ‖ξ‖ := by
      have := norm_sub_norm_le ((2 : ℝ) • e) ξ
      rw [norm_sub_rev, h2e] at this
      linarith
    have hhi : ‖ξ‖ ≤ 3 := by
      have := norm_le_insert' ξ ((2 : ℝ) • e)
      rw [h2e] at this
      linarith
    exact ⟨hlo, hhi⟩
  have hmem : ∀ s : ℝ, MemHomSobolev s ((𝓕⁻ h).toLp 2) :=
    memHomSobolev_fourierInv_of_support_annulus hh_supp
  have hg_ne : (𝓕⁻ h).toLp 2 ≠ 0 := fun h0 ↦ by
    have hF0 : h.toLp 2 = 0 := by
      have hinv : 𝓕 (𝓕⁻ h) = h := FourierTransform.fourier_fourierInv_eq h
      rw [← hinv, ← SchwartzMap.toLp_fourier_eq, h0, FourierTransform.fourier_zero]
    have h1 : h ((2 : ℝ) • e) = 1 := by
      change ((χ ((2 : ℝ) • e) : ℝ) : ℂ) = 1
      rw [χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), Complex.ofReal_one]
    exact toLp_two_ne_zero_of_ne_zero (h1 ▸ one_ne_zero) hF0
  have hpos_all : ∀ s : ℝ, 0 < homSobolevNorm s ((𝓕⁻ h).toLp 2) := fun s ↦
    lt_of_le_of_ne (homSobolevNorm_nonneg s _)
      (Ne.symm (mt (homSobolevNorm_eq_zero_iff hdim (hmem s)).1 hg_ne))
  exact ⟨𝓕⁻ h, hmem, norm_pos_iff.2 hg_ne, hpos_all, hpos_all (-1), hpos_all 1⟩

private lemma not_integrable_of_dyadic_annulus_bound_of_finrank_two
    (hdim : Module.finrank ℝ E = 2) {G : E → ℝ}
    (hG_nonneg : ∀ ξ, 0 ≤ G ξ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbound : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 → ‖ξ‖ ≤ 1 → c₀ * ‖ξ‖ ^ (-2 : ℝ) ≤ G ξ) :
    ¬ Integrable G (volume : Measure E) := by
  intro hint
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let A : ℕ → Set E :=
    fun k ↦ closedBall (0 : E) ((2 : ℝ)⁻¹ ^ k) \ closedBall (0 : E) ((2 : ℝ)⁻¹ ^ (k + 1))
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.1 hlt) hjk.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro ξ hξj hξk
    have hle : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hξj.2 (mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hξk.1).trans hle))
  have hdim2 : Module.finrank ℝ E = 2 * 1 := by omega
  have hvol_ball (r : ℝ) (hr : 0 ≤ r) :
      volume (closedBall (0 : E) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    rw [InnerProductSpace.volume_closedBall_of_dim_even hdim2, hdim2]
    simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr]
  have hvol_A (k : ℕ) : volume.real (A k) = (3 / 4 : ℝ) * Real.pi * (4 : ℝ)⁻¹ ^ k := by
    have hsub : closedBall (0 : E) ((2 : ℝ)⁻¹ ^ (k + 1)) ⊆ closedBall (0 : E) ((2 : ℝ)⁻¹ ^ k) :=
      closedBall_subset_closedBall (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have hfin : volume (closedBall (0 : E) ((2 : ℝ)⁻¹ ^ (k + 1))) ≠ ⊤ := by
      rw [hvol_ball _ (by positivity)]
      exact ENNReal.ofReal_ne_top
    have hpow4 : ((2 : ℝ)⁻¹ ^ k) ^ 2 = (4 : ℝ)⁻¹ ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow4' : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
      rw [pow_succ (2 : ℝ)⁻¹, mul_pow, hpow4]; ring
    have hle : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 * Real.pi ≤ ((2 : ℝ)⁻¹ ^ k) ^ 2 * Real.pi := by
      rw [hpow4, hpow4']
      have hpos4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k := by positivity
      nlinarith [Real.pi_pos]
    rw [Measure.real, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet hfin,
      hvol_ball _ (by positivity), hvol_ball _ (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity), ENNReal.toReal_ofReal (sub_nonneg.2 hle),
      hpow4, hpow4']
    ring
  set δ : ℝ := c₀ * ((3 / 4 : ℝ) * Real.pi)
  have hδ_pos : 0 < δ := by positivity
  have hG_annulus (k : ℕ) : δ ≤ ∫ ξ in A k, G ξ := by
    have hae : ∀ᵐ ξ ∂volume.restrict (A k), c₀ * (4 : ℝ) ^ k ≤ G ξ := by
      filter_upwards [ae_restrict_of_ae hbound, ae_restrict_mem (hA_meas k)] with ξ hξ hξA
      have hhi : ‖ξ‖ ≤ (2 : ℝ)⁻¹ ^ k := mem_closedBall_zero_iff.1 hξA.1
      have hlo : (2 : ℝ)⁻¹ ^ (k + 1) < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξA.2)
      have hξ_pos : 0 < ‖ξ‖ := lt_trans (by positivity) hlo
      have hhi1 : ‖ξ‖ ≤ 1 := hhi.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hpow_ge : (4 : ℝ) ^ k ≤ ‖ξ‖ ^ (-2 : ℝ) := by
        have h1 : ‖ξ‖ ^ 2 ≤ (4 : ℝ)⁻¹ ^ k := by
          calc ‖ξ‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ k) ^ 2 :=
                sq_le_sq.2 (by
                  rw [abs_of_nonneg hξ_pos.le, abs_of_nonneg (by positivity)]; exact hhi)
            _ = (4 : ℝ)⁻¹ ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [Real.rpow_neg hξ_pos.le, Real.rpow_two]
        calc (4 : ℝ) ^ k = ((4 : ℝ)⁻¹ ^ k)⁻¹ := by rw [inv_pow, inv_inv]
          _ ≤ (‖ξ‖ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hξ_pos) h1
      exact (mul_le_mul_of_nonneg_left hpow_ge hc₀.le).trans (hξ (norm_pos_iff.1 hξ_pos) hhi1)
    have hfinA : volume (A k) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset)
        (by rw [hvol_ball _ (by positivity)]; exact ENNReal.ofReal_lt_top)
    have hint_const : IntegrableOn (fun _ : E ↦ c₀ * (4 : ℝ) ^ k) (A k) volume :=
      integrableOn_const hfinA.ne
    have hle := setIntegral_mono_ae_restrict hint_const hint.integrableOn hae
    rw [setIntegral_const, smul_eq_mul, hvol_A k] at hle
    refine le_trans ?_ hle
    have hcancel : (4 : ℝ)⁻¹ ^ k * (4 : ℝ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    exact le_of_eq (by
      calc δ = (3 / 4 * Real.pi) * ((4 : ℝ)⁻¹ ^ k * (4 : ℝ) ^ k) * c₀ := by
              rw [hcancel]; dsimp only [δ]; ring
        _ = 3 / 4 * Real.pi * (4 : ℝ)⁻¹ ^ k * (c₀ * (4 : ℝ) ^ k) := by ring)
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ ξ, G ξ) / δ)
  have hsum_le : (N : ℝ) * δ ≤ ∫ ξ, G ξ := by
    calc (N : ℝ) * δ
        = ∑ _k ∈ Finset.range N, δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫ ξ in A k, G ξ :=
          Finset.sum_le_sum fun k _ ↦ hG_annulus k
      _ = ∫ ξ in ⋃ k ∈ Finset.range N, A k, G ξ :=
          (integral_biUnion_finset (Finset.range N) (fun k _ ↦ hA_meas k)
            (fun i _ j _ hij ↦ hA_disj hij) (fun _ _ ↦ hint.integrableOn)).symm
      _ ≤ ∫ ξ, G ξ := setIntegral_le_integral hint (Eventually.of_forall hG_nonneg)
  have hlt : ∫ ξ, G ξ < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hN
  linarith

private lemma fourier_gaussian_pi (g : 𝓢(E, ℂ))
    (hg : ∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ))) (ξ : E) :
    𝓕 g ξ = Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
  rw [SchwartzMap.fourier_coe]
  have hfun : (g : E → ℂ) = fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [hg x]; push_cast; rfl
  rw [hfun, fourier_gaussian_innerProductSpace (V := E) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) ξ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  congr 1
  rw [neg_mul, sq, mul_assoc, neg_div, mul_div_cancel_left₀ _ hpi, neg_mul]
  push_cast
  rfl

private lemma norm_toLp_pos_of_gaussian (g : 𝓢(E, ℂ))
    (hg : ∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ))) :
    0 < ‖g.toLp 2‖ :=
  norm_pos_iff.2 (toLp_two_ne_zero_of_ne_zero (x := 0) (by simp [hg 0]))

private lemma fourier_toLp_two_ae_eq (g : 𝓢(E, F)) :
    (𝓕 (g.toLp 2) : Lp F 2 (volume : Measure E)) =ᵐ[volume] ⇑(𝓕 g : 𝓢(E, F)) := by
  rw [SchwartzMap.toLp_fourier_eq]
  exact (𝓕 g : 𝓢(E, F)).coeFn_toLp (p := 2) two_ne_zero

private lemma not_memHomSobolev_neg_one_of_gaussian_of_finrank_two
    (hdim : Module.finrank ℝ E = 2) (g : 𝓢(E, ℂ))
    (hg : ∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ))) :
    ¬ MemHomSobolev (-1) (g.toLp 2) := by
  intro hneg
  have hint : Integrable
      (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) *
        ‖(𝓕 (g.toLp 2) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) (volume : Measure E) :=
    memHomSobolev_iff.1 hneg
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hc₀_pos : 0 < (2 * Real.pi) ^ (-2 : ℝ) * Real.exp (-2 * Real.pi) :=
    mul_pos (Real.rpow_pos_of_pos h2pi_pos _) (Real.exp_pos _)
  have hG_nonneg (ξ : E) :
      0 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) *
        ‖(𝓕 (g.toLp 2) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg h2pi_pos.le (norm_nonneg ξ)) _) (sq_nonneg _)
  have hFae : (𝓕 (g.toLp 2) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] ⇑(𝓕 g : 𝓢(E, ℂ)) :=
    fourier_toLp_two_ae_eq g
  have hbound : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 → ‖ξ‖ ≤ 1 →
      ((2 * Real.pi) ^ (-2 : ℝ) * Real.exp (-2 * Real.pi)) * ‖ξ‖ ^ (-2 : ℝ) ≤
        (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) *
          ‖(𝓕 (g.toLp 2) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    filter_upwards [hFae] with ξ hξ hne hle1
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hne
    have hsq_le : ‖ξ‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hξ_pos.le hle1 2
    have hexp : Real.exp (-2 * Real.pi) ≤
        ‖(𝓕 (g.toLp 2) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
      rw [hξ, fourier_gaussian_pi g hg ξ, Complex.norm_exp, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have hre : (-(Real.pi : ℂ) * (‖ξ‖ ^ 2 : ℝ)).re = -Real.pi * ‖ξ‖ ^ 2 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre, Nat.cast_ofNat]
      have hmul : Real.pi * ‖ξ‖ ^ 2 ≤ Real.pi * 1 :=
        mul_le_mul_of_nonneg_left hsq_le Real.pi_pos.le
      linarith
    have hweight : (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) =
        (2 * Real.pi) ^ (-2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ) := by
      have htwo : (2 : ℝ) * (-1 : ℝ) = -2 := by norm_num
      rw [htwo, Real.mul_rpow h2pi_pos.le hξ_pos.le]
    rw [hweight, mul_right_comm]
    exact mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (Real.rpow_nonneg h2pi_pos.le _) (Real.rpow_nonneg hξ_pos.le _))
  exact not_integrable_of_dyadic_annulus_bound_of_finrank_two hdim hG_nonneg hc₀_pos hbound hint

/-- **Two-dimensional Gaussian negative witness (general 2D inner product space).** On any
two-dimensional real inner product space `E`, the standard Gaussian `g(x) = exp(-π ‖x‖²)` is
nonzero in `L²`, belongs to `\dot{H}^1` and `H^1`, yet fails to belong to `\dot{H}^{-1}` because
`∫_{‖ξ‖ ≤ 1} ‖ξ‖^{-2} dξ = ∞` in dimension `2`. -/
theorem exists_gaussian_memHomSobolev_one_and_not_neg_one_of_finrank_two
    (hdim : Module.finrank ℝ E = 2) :
    ∃ g : 𝓢(E, ℂ),
      (∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ))) ∧
      0 < ‖g.toLp 2‖ ∧ MemHomSobolev 1 (g.toLp 2) ∧
      (g.toLp 2 : 𝓢'(E, ℂ)).MemSobolev 1 2 ∧
      ¬ MemHomSobolev (-1) (g.toLp 2) := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have hg : ∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ)) := fun x ↦ by simp [g]
  have hmem1 : MemHomSobolev 1 (g.toLp 2) := SchwartzMap.memHomSobolev_of_nonneg zero_le_one g
  exact ⟨g, hg, norm_toLp_pos_of_gaussian g hg, hmem1,
    (memHomSobolev_iff_memSobolev zero_le_one).1 hmem1,
    not_memHomSobolev_neg_one_of_gaussian_of_finrank_two hdim g hg⟩

/-- **Two-dimensional Gaussian negative witness on `EuclideanSpace ℝ (Fin 2)`.** The standard
Gaussian `g(x) = exp(-π ‖x‖²)` on `ℝ²` is nonzero in `L²`, belongs to `\dot{H}^1` and `H^1`, yet
fails to belong to `\dot{H}^{-1}`. -/
theorem not_memHomSobolev_neg_one_gaussian_finTwo :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      (∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ))) ∧
      0 < ‖g.toLp 2‖ ∧ MemHomSobolev 1 (g.toLp 2) ∧
      (g.toLp 2 : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)).MemSobolev 1 2 ∧
      ¬ MemHomSobolev (-1) (g.toLp 2) :=
  exists_gaussian_memHomSobolev_one_and_not_neg_one_of_finrank_two
    (E := EuclideanSpace ℝ (Fin 2)) (by simp)

end MeasureTheory.Lp
