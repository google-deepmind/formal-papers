module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Heat Extension of Schwartz Functions

This module defines the Euclidean heat kernel and the heat extension `heatExt F t` of a
Schwartz function `F : 𝓢(EuclideanSpace ℝ (Fin d), H)` valued in a real Banach space `H`, and
establishes their analytic, Fourier-analytic, $L^p$, regularity, and discrete-step approximation
properties under standard Lean axioms.

## Main definitions

* `PaperLib.HarmonicAnalysis.heatKernel`: the normalized Euclidean heat kernel
  $K_t(x) = (4\pi t)^{-d/2} \exp(-\|x\|^2 / (4t))$ for $t > 0$ (and $0$ for $t \le 0$).
* `PaperLib.HarmonicAnalysis.heatExt`: the heat extension
  $u(t, x) = (K_t * F)(x)$ for $t > 0$ and $u(t, x) = F(x)$ for $t \le 0$.
* `PaperLib.HarmonicAnalysis.signVec`: the Rademacher sign vector in $\mathbb{R}^d$ associated
  to `s : Fin d → Bool`, with coordinates $\pm 1$.

## Main results

* `PaperLib.HarmonicAnalysis.heatKernel_nonneg`, `integrable_heatKernel`,
  `integral_heatKernel_eq_one`, `fourier_heatKernel_eq`: nonnegativity, integrability, unit mass,
  and Fourier transform $\widehat{K_t}(\xi) = e^{-4\pi^2 t \|\xi\|^2}$.
* `PaperLib.HarmonicAnalysis.heatExt_zero`, `heatExt_eq_fourierInv`,
  `coe_heatExt_eq_fourierInv`: initial-value and Fourier-inversion representations.
* `PaperLib.HarmonicAnalysis.eLpNorm_heatExt_le`, `memLp_heatExt_any_time_comp_add`,
  `norm_heatExt_le_L1`, `norm_heatExt_le_seminorm`, `tendsto_eLpNorm_heatExt_top`:
  $L^p$ contraction ($1 \le p \le \infty$), shifted $L^p$ membership, dispersive and $L^\infty$
  bounds, and $L^p$ decay as $t \to \infty$ ($1 < p < \infty$, $1 \le d$).
* `PaperLib.HarmonicAnalysis.hasFDerivAt_heatExt`, `fderiv_heatExt_apply`,
  `hasDerivAt_heatExt_time`, `hasDerivWithinAt_heatExt_time`: spatial Fréchet differentiability
  and the heat equation $\partial_t u = \Delta u$ on $[0, \infty)$.
* `PaperLib.HarmonicAnalysis.heatExt_taylor_second`, `heatExt_expected_step_error`: second-order
  parabolic Taylor bound and $O(h^2)$ $L^p$ error for the symmetric Rademacher step average.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Ch. 1–2;
  E. M. Stein & R. Shakarchi, *Fourier Analysis*, Princeton Univ. Press, 2003;
  L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Ch. 2.3.
-/

public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology
namespace PaperLib.HarmonicAnalysis
/-! ### Heat kernel and basic Gaussian properties -/
/-- The normalized Euclidean heat kernel at time `t`, extended by `0` for `t ≤ 0`. -/
def heatKernel (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t ≤ 0 then 0 else (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))
/-- Evaluation of `heatKernel` at nonpositive times. -/
@[simp] theorem heatKernel_of_nonpos {d : ℕ} {t : ℝ} (ht : t ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    heatKernel d t x = 0 := by simp [heatKernel, ht]
/-- Evaluation of `heatKernel` at positive times. -/
theorem heatKernel_of_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    heatKernel d t x = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  simp [heatKernel, not_le.mpr ht]
/-- The heat kernel is everywhere nonnegative. -/
theorem heatKernel_nonneg (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ heatKernel d t x := by
  by_cases ht : t ≤ 0
  · simp [heatKernel_of_nonpos ht]
  · have ht' := lt_of_not_ge ht; rw [heatKernel_of_pos ht']; positivity
private def heatKernelSchwartz (d : ℕ) {t : ℝ} (ht : 0 < t) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) := ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) : ℝ) •
    SchwartzMap.postcompCLM Complex.reCLM
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d))
        (b := (((4 * t)⁻¹ : ℝ) : ℂ)) (by simpa using inv_pos.mpr (by linarith : 0 < 4 * t)))
private lemma coe_heatKernelSchwartz {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ⇑(heatKernelSchwartz d ht) = heatKernel d t := by
  ext x; rw [heatKernelSchwartz, smul_apply, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    SchwartzMap.coe_gaussian_ofReal (c := (4 * t)⁻¹)
      (by simpa using inv_pos.mpr (by linarith : 0 < 4 * t)), heatKernel_of_pos ht]
  simp only [Complex.ofReal_re, smul_eq_mul]; congr 2; ring
/-- The heat kernel is integrable on `EuclideanSpace ℝ (Fin d)` for every `t : ℝ`. -/
theorem integrable_heatKernel (d : ℕ) (t : ℝ) :
    Integrable (heatKernel d t) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  by_cases ht : t ≤ 0
  · rw [show heatKernel d t = 0 from funext (heatKernel_of_nonpos ht)]; exact integrable_zero _ _ _
  · rw [← coe_heatKernelSchwartz (lt_of_not_ge ht)]; exact (heatKernelSchwartz d _).integrable

/-- The heat kernel has unit integral at every positive time `t > 0`. -/
theorem integral_heatKernel_eq_one {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), heatKernel d t x = 1 := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ heatKernel d t x) =
      fun x ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) from
    funext (fun x ↦ by rw [heatKernel_of_pos ht]; ring_nf), integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin,
    show Real.pi / (4 * t)⁻¹ = 4 * Real.pi * t by field_simp, ← Real.rpow_add (by positivity),
    show (-(d : ℝ) / 2 + (d : ℝ) / 2) = 0 by ring, Real.rpow_zero]

/-- The $L^1$ `eLpNorm` of the heat kernel at positive time `t > 0` is `1`. -/
theorem eLpNorm_heatKernel_one {d : ℕ} {t : ℝ} (ht : 0 < t) :
    eLpNorm (heatKernel d t) 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_heatKernel d t).aestronglyMeasurable,
    show ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖heatKernel d t x‖ₑ =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d), heatKernel d t x) by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel d t)
        (Eventually.of_forall (heatKernel_nonneg d t))]
      exact lintegral_congr (fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (heatKernel_nonneg d t x)]),
    integral_heatKernel_eq_one ht, ENNReal.ofReal_one]

/-- The Fourier transform of `heatKernel d t` at frequency `ξ` is
`Complex.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2 : ℝ))`. -/
theorem fourier_heatKernel_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (heatKernel d t x : ℂ)) ξ =
      Complex.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ)) := by
  rw [Real.fourier_eq, show (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (-inner ℝ v ξ) • (heatKernel d t v : ℂ)) =
      fun v ↦ (((4 * Real.pi * t) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        (Real.fourierChar (-inner ℝ v ξ) • Complex.exp (-((4 * t)⁻¹ : ℂ) * (‖v‖ : ℂ) ^ 2)) from
    funext (fun v ↦ by
      rw [heatKernel_of_pos ht]; push_cast
      rw [← smul_eq_mul, smul_comm (Real.fourierChar (-inner ℝ v ξ))]; congr 3; ring),
    integral_smul, ← Real.fourier_eq,
    fourier_gaussian_innerProductSpace (by simpa using inv_pos.mpr (by linarith : 0 < 4 * t)) ξ,
    finrank_euclideanSpace_fin]
  have hcoeff : (((4 * Real.pi * t) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / ((4 * t)⁻¹ : ℂ)) ^ ((d : ℂ) / 2) = 1 := by
    rw [show (Real.pi : ℂ) / ((4 * t)⁻¹ : ℂ) = ((4 * Real.pi * t : ℝ) : ℂ) by push_cast; field_simp,
      show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl]
    have hpos : 0 < 4 * Real.pi * t := by positivity
    rw [← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
      show (-(d : ℝ) / 2 + (d : ℝ) / 2) = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [smul_eq_mul, ← mul_assoc, hcoeff, one_mul,
    show -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((4 * t)⁻¹ : ℂ) =
      ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ)) : ℂ) by push_cast; rw [div_inv_eq_mul]; ring]

/-! ### Heat extension of Schwartz functions and Fourier representation -/

/-- The heat extension of a Schwartz function `F` at time `t` and spatial point `x`.
For `t > 0`, `heatExt F t x = ∫ y, heatKernel d t y • F (x - y)`; for `t ≤ 0`,
`heatExt F t x = F x`. -/
def heatExt {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : H :=
  if t ≤ 0 then F x else ∫ y : EuclideanSpace ℝ (Fin d), heatKernel d t y • F (x - y)

/-- For `t ≤ 0`, `heatExt F t` equals `F`. -/
theorem heatExt_of_nonpos {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : t ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) : heatExt F t x = F x := by simp [heatExt, ht]

/-- At `t = 0`, `heatExt F 0` equals `F`. -/
@[simp]
theorem heatExt_zero {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (x : EuclideanSpace ℝ (Fin d)) :
    heatExt F 0 x = F x := heatExt_of_nonpos F le_rfl x

/-- At positive times `t > 0`, `heatExt F t x` is the convolution integral with
`heatKernel d t`. -/
theorem heatExt_of_pos {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    heatExt F t x = ∫ y : EuclideanSpace ℝ (Fin d), heatKernel d t y • F (x - y) := by
  simp [heatExt, not_le.mpr ht]

private lemma integrable_heatKernel_smul_sub {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel d t y • F (x - y)) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel d t y • F (x - y)) := by
    by_cases ht : t ≤ 0
    · simp only [heatKernel_of_nonpos ht, zero_smul]; exact continuous_const
    · rw [← coe_heatKernelSchwartz (lt_of_not_ge ht)]
      exact (heatKernelSchwartz d (lt_of_not_ge ht)).continuous.smul
        (F.continuous.comp (continuous_const.sub continuous_id))
  refine ((integrable_heatKernel d t).mul_const ((SchwartzMap.seminorm ℝ 0 0) F)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall (fun y ↦ ?_))
  rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg d t y)]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ F (x - y))
    (heatKernel_nonneg d t y)

private lemma integral_comp_smul_euclidean {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : EuclideanSpace ℝ (Fin d) → H)
    (hg : AEStronglyMeasurable g (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {c : ℝ} (hc : c ≠ 0) : ∫ z : EuclideanSpace ℝ (Fin d), g (c • z) =
      |c ^ d|⁻¹ • ∫ y : EuclideanSpace ℝ (Fin d), g y := by
  have hmap : Measure.map (fun z : EuclideanSpace ℝ (Fin d) ↦ c • z) volume =
      ENNReal.ofReal |c ^ d|⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [Measure.map_addHaar_smul volume hc, finrank_euclideanSpace_fin, abs_inv]
  rw [← integral_map (continuous_const_smul c).measurable.aemeasurable
    (by rw [hmap]; exact hg.smul_measure _), hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

/-- Rescaled unit-kernel integral representation of `heatExt F t` valid uniformly for all `t ≥ 0`:
`heatExt F t x = ∫ z, heatKernel d 1 z • F (x - Real.sqrt t • z)`. -/
theorem heatExt_eq_integral_unit {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : heatExt F t x =
      ∫ z : EuclideanSpace ℝ (Fin d), heatKernel d 1 z • F (x - Real.sqrt t • z) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [heatExt_zero, integral_smul_const, integral_heatKernel_eq_one zero_lt_one]
  · rw [heatExt_of_pos F ht_pos]
    set c : ℝ := Real.sqrt t; have hc : 0 < c := Real.sqrt_pos.mpr ht_pos
    have hc_pow_pos : 0 < c ^ d := pow_pos hc d
    rw [show ∫ y, heatKernel d t y • F (x - y) =
        c ^ d • ∫ z, heatKernel d t (c • z) • F (x - c • z) by
      rw [integral_comp_smul_euclidean
        (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel d t y • F (x - y))
        (integrable_heatKernel_smul_sub F t x).aestronglyMeasurable hc.ne',
        abs_of_pos hc_pow_pos, smul_smul, mul_inv_cancel₀ hc_pow_pos.ne', one_smul],
          ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall (fun z ↦ ?_))
    dsimp only; rw [smul_smul]; congr 1
    rw [heatKernel_of_pos ht_pos, heatKernel_of_pos zero_lt_one, norm_smul,
      Real.norm_of_nonneg hc.le, mul_pow, Real.sq_sqrt ht,
      show -(t * ‖z‖ ^ 2) / (4 * t) = -‖z‖ ^ 2 / (4 * 1) by field_simp [ht_pos.ne'], ← mul_assoc]
    congr 1; rw [show c ^ d = t ^ ((d : ℝ) / 2) by
      dsimp only [c]; rw [← Real.rpow_natCast (Real.sqrt t) d, Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht]; congr 1; ring,
      show (4 * Real.pi * t) ^ (-(d : ℝ) / 2) =
        (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) by
        rw [mul_one, Real.mul_rpow (by positivity) ht], ← mul_assoc,
      mul_comm (t ^ ((d : ℝ) / 2)), mul_assoc, ← Real.rpow_add ht_pos,
      show ((d : ℝ) / 2 + -(d : ℝ) / 2) = 0 by ring, Real.rpow_zero, mul_one]

/-- `heatExt` is additive in the Schwartz function. -/
theorem heatExt_add {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : heatExt (F + G) t x = heatExt F t x + heatExt G t x := by
  by_cases ht : t ≤ 0 <;> [simp [heatExt_of_nonpos, ht];
    exact (by simp only [heatExt_of_pos _ (lt_of_not_ge ht), add_apply, smul_add]; exact
      integral_add (integrable_heatKernel_smul_sub F t x) (integrable_heatKernel_smul_sub G t x))]

/-- `heatExt` commutes with real scalar multiplication. -/
theorem heatExt_smul {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ℝ) (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : heatExt (a • F) t x = a • heatExt F t x := by
  by_cases ht : t ≤ 0 <;> [simp [heatExt_of_nonpos, ht]; exact (by
    simp only [heatExt_of_pos _ (lt_of_not_ge ht), smul_apply]
    simp_rw [smul_comm (heatKernel d t _) a]
    exact integral_smul a (fun y ↦ heatKernel d t y • F (x - y)))]

/-- `heatExt` commutes with negation. -/
theorem heatExt_neg {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : heatExt (-F) t x = -heatExt F t x := by
  simpa using heatExt_smul (-1 : ℝ) F t x

/-- `heatExt` commutes with subtraction. -/
theorem heatExt_sub {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : heatExt (F - G) t x = heatExt F t x - heatExt G t x := by
  rw [sub_eq_add_neg, heatExt_add, heatExt_neg, sub_eq_add_neg]

/-- `heatExt` commutes with finite sums of Schwartz functions. -/
theorem heatExt_sum {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} (s : Finset ι)
    (F : ι → 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    heatExt (∑ i ∈ s, F i) t x = ∑ i ∈ s, heatExt (F i) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => by_cases ht : t ≤ 0 <;> simp [heatExt, ht]
  | @insert a s ha ih => rw [Finset.sum_insert ha, heatExt_add, ih, Finset.sum_insert ha]

/-- `heatExt` commutes with postcomposition by a continuous `ℝ`-linear map. -/
theorem clm_heatExt_eq {d : ℕ} {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']
    (L : H →L[ℝ] H') (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    L (heatExt F t x) = heatExt (SchwartzMap.postcompCLM L F) t x := by
  by_cases ht : t ≤ 0 <;> [simp [heatExt_of_nonpos, ht, SchwartzMap.postcompCLM_apply]; exact (by
    simp only [heatExt_of_pos _ (lt_of_not_ge ht), SchwartzMap.postcompCLM_apply]
    rw [← L.integral_comp_comm (integrable_heatKernel_smul_sub F t x)]
    exact integral_congr_ae (Eventually.of_forall (fun y ↦ L.map_smul _ _)))]

/-- Fourier-inversion representation of `heatExt F t` for complex Banach-space-valued
Schwartz functions at all times `t ≥ 0`. -/
theorem heatExt_eq_fourierInv {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : heatExt F t x = 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ)) • 𝓕 (⇑F) ξ) x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul]
    rw [heatExt_zero, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierPair.fourierInv_fourier_eq]
  · let b : ℂ := ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)
    have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
    let σ := SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d)) (b := b) hb
    have hinv_σ : ∀ y : EuclideanSpace ℝ (Fin d), (𝓕⁻ σ) y = (heatKernel d t y : ℂ) := fun y ↦ by
      rw [SchwartzMap.fourierInv_gaussian hb y, finrank_euclideanSpace_fin,
        heatKernel_of_pos ht_pos]
      have hpinz : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hpow : ((Real.pi : ℂ) / b) ^ ((d : ℂ) / 2) =
          (((4 * Real.pi * t) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
        rw [show (Real.pi : ℂ) / b = (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) by
            dsimp only [b]; push_cast; field_simp [hpinz],
          show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl]
        have hpos : 0 < 4 * Real.pi * t := by positivity
        rw [← Complex.ofReal_cpow (inv_nonneg.mpr hpos.le), Complex.ofReal_inj,
          Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]; congr 1; ring
      rw [hpow, show -(Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 / b = ((-‖y‖ ^ 2 / (4 * t) : ℝ) : ℂ) by
        dsimp only [b]; push_cast; field_simp [hpinz]]; push_cast; rfl
    have hfn : ⇑((SchwartzMap.smulLeftCLM H (⇑σ)) (𝓕 F)) = fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ)) • 𝓕 (⇑F) ξ := by
      ext ξ; rw [SchwartzMap.smulLeftCLM_apply σ.hasTemperateGrowth, SchwartzMap.fourier_coe]
      dsimp only; rw [SchwartzMap.gaussian_apply]; congr 2; dsimp only [b]; push_cast; ring
    rw [← hfn, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierMultiplierCLM_apply,
      SchwartzMap.fourierMultiplierCLM_apply_eq_integral (F := H) σ F x,
      (integral_congr_ae (Eventually.of_forall (fun y ↦ by rw [sub_sub_cancel x y]))).trans
        (integral_sub_left_eq_self (fun y ↦ (𝓕⁻ σ) y • F (x - y)) volume x),
      heatExt_of_pos F ht_pos]
    exact integral_congr_ae (Eventually.of_forall (fun y ↦ by
      dsimp only; rw [hinv_σ y, ← algebraMap_smul ℂ (heatKernel d t y) (F (x - y)),
        Complex.coe_algebraMap]))

/-- Fourier-inversion representation of `heatExt F t` for real-valued Schwartz functions at all
times `t ≥ 0`. -/
theorem coe_heatExt_eq_fourierInv {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) : ((heatExt F t x : ℝ) : ℂ) =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ)) • 𝓕 (fun y ↦ (F y : ℂ)) ξ) x := by
  have hclm := clm_heatExt_eq Complex.ofRealCLM F t x; rw [Complex.ofRealCLM_apply] at hclm
  rw [hclm, heatExt_eq_fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM F) ht x]; rfl

/-! ### Continuity and $L^p$ bounds -/

/-- Joint continuity of `(t, x) ↦ heatExt F t x` on `[0, ∞) × EuclideanSpace ℝ (Fin d)`. -/
theorem continuousOn_heatExt {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatExt F p.1 p.2)
      ((Set.Ici (0 : ℝ)) ×ˢ Set.univ) := by
  rw [continuousOn_congr (show Set.EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatExt F p.1 p.2)
      (fun p ↦ ∫ z : EuclideanSpace ℝ (Fin d), heatKernel d 1 z • F (p.2 - Real.sqrt p.1 • z))
      ((Set.Ici (0 : ℝ)) ×ˢ Set.univ) from fun p hp ↦ heatExt_eq_integral_unit F hp.1 p.2)]
  refine continuousOn_of_dominated
    (bound := fun z : EuclideanSpace ℝ (Fin d) ↦ heatKernel d 1 z * (SchwartzMap.seminorm ℝ 0 0) F)
    (fun _ _ ↦ Continuous.aestronglyMeasurable (by
      rw [← coe_heatKernelSchwartz zero_lt_one]
      exact (heatKernelSchwartz d zero_lt_one).continuous.smul
        (F.continuous.comp (continuous_const.sub (continuous_const_smul _)))))
    (fun _ _ ↦ Eventually.of_forall (fun z ↦ by
      rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg d 1 z)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ F _)
        (heatKernel_nonneg d 1 z))) ((integrable_heatKernel d 1).mul_const _)
    (Eventually.of_forall (fun _ ↦ Continuous.continuousOn (continuous_const.smul
      (F.continuous.comp (continuous_snd.sub ((Real.continuous_sqrt.comp continuous_fst).smul
        continuous_const))))))

private lemma continuous_heatExt {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (heatExt F t) :=
  (continuousOn_heatExt F).comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ ↦ ⟨ht, trivial⟩)

private lemma continuousOn_heatExt_time {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (x : EuclideanSpace ℝ (Fin d)) : ContinuousOn (fun t : ℝ ↦ heatExt F t x) (Set.Ici 0) :=
  (continuousOn_heatExt F).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht ↦ ⟨ht, trivial⟩)

/-- The heat semigroup is an $L^p$ contraction for every `1 ≤ p ≤ ∞` and `0 ≤ t`. -/
theorem eLpNorm_heatExt_le {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {p : ENNReal} (hp : 1 ≤ p)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (heatExt F t) p (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
      eLpNorm F p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [show heatExt F 0 = F from funext (heatExt_zero F)]
  · by_cases hp_top : p = ⊤
    · subst hp_top
      set M : ℝ := (eLpNorm F ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal
      have hM_eq : ENNReal.ofReal M = eLpNorm F ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        ENNReal.ofReal_toReal (F.memLp ⊤ ENNReal.top_ne_zero volume).eLpNorm_lt_top.ne
      rw [eLpNorm_exponent_top (continuous_heatExt F ht).aestronglyMeasurable, ← hM_eq]
      refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun x ↦ ?_))
      have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume, ‖F (x - y)‖ ≤ M := by
        have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) volume volume := by
          rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) = (fun z ↦ x + z) ∘ Neg.neg by
            ext y; simp [sub_eq_add_neg]]
          exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
        refine (hmp.quasiMeasurePreserving.ae (ae_le_eLpNormEssSup (f := ⇑F)
          (μ := volume))).mono (fun y hy ↦ ?_)
        rw [← eLpNorm_exponent_top F.continuous.aestronglyMeasurable] at hy
        rwa [← hM_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hy
      rw [heatExt_of_pos F ht_pos]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ((integrable_heatKernel d t).mul_const M)
        (hae.mono (fun y hy ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg d t y)]
          exact mul_le_mul_of_nonneg_left hy (heatKernel_nonneg d t y)))).trans_eq (by
        rw [integral_mul_const, integral_heatKernel_eq_one ht_pos, one_mul]))
    · let _inst : Fact (1 ≤ p) := ⟨hp⟩
      have hF : MemLp F p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        F.memLp p (zero_lt_one.trans_le hp).ne' volume
      let convOp := TauCeti.convolutionLp (F := H) hp_top (heatKernel d t) volume
      let G := convOp (hF.toLp F)
      have hae : (G : EuclideanSpace ℝ (Fin d) → H) =ᵐ[volume] heatExt F t :=
        (TauCeti.convolutionLp_ae_eq_convolution hp_top (integrable_heatKernel d t) hF).mono
          (fun x hx ↦ by rw [hx, convolution_def, heatExt_of_pos F ht_pos]; rfl)
      rw [← eLpNorm_congr_ae hae,
        ← show ENNReal.ofReal ‖G‖ = eLpNorm (G : EuclideanSpace ℝ (Fin d) → H) p volume by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top G).ne],
        ← eLpNorm_congr_ae hF.coeFn_toLp, ← show ENNReal.ofReal ‖hF.toLp F‖ =
          eLpNorm (hF.toLp F : EuclideanSpace ℝ (Fin d) → H) p volume by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (hF.toLp F)).ne]]
      exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm convOp _).trans
        ((mul_le_mul_of_nonneg_right (TauCeti.norm_convolutionLp_le hp_top (heatKernel d t))
          (norm_nonneg _)).trans_eq (by
          simp_rw [Real.norm_of_nonneg (heatKernel_nonneg d t _)]
          rw [integral_heatKernel_eq_one ht_pos, one_mul])))

/-- The heat extension `heatExt F t` belongs to $L^p$ for every `1 ≤ p ≤ ∞` and `0 ≤ t`. -/
theorem memLp_heatExt {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {p : ENNReal} (hp : 1 ≤ p)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (heatExt F t) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  (memLp_iff_eLpNorm_of_ne_zero hp0).mpr <|
    lt_of_le_of_lt (eLpNorm_heatExt_le F hp ht) (F.memLp p hp0 volume).eLpNorm_lt_top

/-- $L^p$ membership of spatially shifted heat extensions at arbitrary times. -/
theorem memLp_heatExt_any_time_comp_add {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {p : ENNReal}
    (hp : 1 ≤ p) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ heatExt F t (x + v)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  by_cases ht : 0 ≤ t
  · exact (memLp_heatExt F hp ht).comp_measurePreserving (measurePreserving_add_right volume v)
  · have hfn : (fun x ↦ heatExt F t (x + v)) = fun x ↦ F (x + v) := by
      ext x; exact heatExt_of_nonpos F (le_of_not_ge ht) (x + v)
    rw [hfn]
    exact (F.memLp p (zero_lt_one.trans_le hp).ne').comp_measurePreserving
      (measurePreserving_add_right volume v)

/-- Pointwise $L^1 \to L^\infty$ dispersive decay estimate for `heatExt` at `t > 0`. -/
theorem norm_heatExt_le_L1 {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) : ‖heatExt F t x‖ ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∫ y : EuclideanSpace ℝ (Fin d), ‖F y‖ := by
  rw [heatExt_of_pos F ht]; refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ norm_nonneg _))
      (F.integrable.norm.comp_sub_left x |>.const_mul _) (Eventually.of_forall (fun y ↦ by
        dsimp only; rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg d t y),
          heatKernel_of_pos ht]
        exact mul_le_mul_of_nonneg_right (by
          have hexp : Real.exp (-‖y‖ ^ 2 / (4 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          simpa using mul_le_mul_of_nonneg_left hexp (by positivity))
            (norm_nonneg _)))).trans_eq (by
      rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ ‖F y‖) volume x]))

/-- For `1 < p < ∞` and `1 ≤ d`, the $L^p$ norm of `heatExt F T` tends to `0` as `T → ∞`. -/
theorem tendsto_eLpNorm_heatExt_top {d : ℕ} (hd : 1 ≤ d) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    {p : ENNReal} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    Tendsto (fun T : ℝ ↦ eLpNorm (heatExt F T) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 0) := by
  have hp_pos : p ≠ 0 := (zero_lt_one.trans hp1).ne'; set q : ℝ := p.toReal
  have hq1 : 1 < q := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  set L1 : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖F y‖; let bound : ℝ → ENNReal := fun T ↦
    (ENNReal.ofReal ((4 * Real.pi * T) ^ (-(d : ℝ) / 2) * L1) ^ (q - 1) *
      eLpNorm F 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / q)
  have hle : ∀ᶠ T : ℝ in atTop,
      eLpNorm (heatExt F T) p (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤ bound T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos hp_top
      (continuous_heatExt F hT.le).aestronglyMeasurable]
    have hpt : ∫⁻ x, ‖heatExt F T x‖ₑ ^ q ∂volume ≤
        ∫⁻ x, ENNReal.ofReal ((4 * Real.pi * T) ^ (-(d : ℝ) / 2) * L1) ^ (q - 1) *
          ‖heatExt F T x‖ₑ ∂volume := lintegral_mono (fun x ↦ by
      rw [show ‖heatExt F T x‖ₑ ^ q = ‖heatExt F T x‖ₑ ^ (q - 1) * ‖heatExt F T x‖ₑ by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg (q - 1) 1 hq_sub.le zero_le_one, ENNReal.rpow_one]]
      refine mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow ?_ hq_sub.le) bot_le
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_heatExt_le_L1 F hT x))
    refine ENNReal.rpow_le_rpow (hpt.trans ?_) (by positivity)
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq_sub.le ENNReal.ofReal_ne_top).ne]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [← eLpNorm_one_eq_lintegral_eNorm (continuous_heatExt F hT.le).aestronglyMeasurable]
    exact eLpNorm_heatExt_le F le_rfl hT.le
  have hpow_tend : Tendsto (fun T : ℝ ↦ (4 * Real.pi * T) ^ (-(d : ℝ) / 2)) atTop (𝓝 0) := by
    rw [show (fun T : ℝ ↦ (4 * Real.pi * T) ^ (-(d : ℝ) / 2)) =
        fun T ↦ (4 * Real.pi * T) ^ (-((d : ℝ) / 2)) from funext (fun _ ↦ by congr 1; ring)]
    exact (tendsto_rpow_neg_atTop (div_pos (Nat.cast_pos.mpr hd) two_pos)).comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  have hbound_tend : Tendsto bound atTop (𝓝 0) := by
    have hrpow := (ENNReal.continuous_rpow_const (y := q - 1) |>.tendsto 0).comp
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hpow_tend.mul_const L1))
    rw [ENNReal.zero_rpow_of_pos hq_sub] at hrpow
    have h2 := ENNReal.Tendsto.mul_const hrpow
      (Or.inr (F.memLp 1 one_ne_zero volume).eLpNorm_lt_top.ne)
    rw [zero_mul] at h2
    have h3 := (ENNReal.continuous_rpow_const (y := 1 / q) |>.tendsto 0).comp h2
    rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q)] at h3
    simpa only [bound, Function.comp_def] using h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Eventually.of_forall (fun _ ↦ bot_le)) hle

/-! ### Spatial derivatives and the heat equation -/

/-- Spatial Fréchet differentiability of `heatExt F t` for every `t : ℝ`. -/
theorem hasFDerivAt_heatExt {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (heatExt F t)
      (heatExt (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) H F) t x) x := by
  by_cases ht : t ≤ 0
  · rw [show heatExt F t = F from funext (heatExt_of_nonpos F ht),
      heatExt_of_nonpos _ ht, SchwartzMap.fderivCLM_apply]; exact F.hasFDerivAt x
  · have ht_pos := lt_of_not_ge ht
    rw [show heatExt F t = fun z ↦ ∫ y : EuclideanSpace ℝ (Fin d),
        heatKernel d t y • F (z - y) from funext (heatExt_of_pos F ht_pos),
      heatExt_of_pos _ ht_pos]
    let dF := SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) H F
    simpa [dF, SchwartzMap.fderivCLM_apply] using hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z (y : EuclideanSpace ℝ (Fin d)) ↦ heatKernel d t y • F (z - y))
      (F' := fun z (y : EuclideanSpace ℝ (Fin d)) ↦ heatKernel d t y • fderiv ℝ F (z - y))
      (bound := fun y ↦ heatKernel d t y * (SchwartzMap.seminorm ℝ 0 0) dF)
      (x₀ := x) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall (fun z ↦ (integrable_heatKernel_smul_sub F t z).aestronglyMeasurable))
      (integrable_heatKernel_smul_sub F t x)
      (integrable_heatKernel_smul_sub dF t x).aestronglyMeasurable
      (Eventually.of_forall (fun y z _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg d t y)]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ dF (z - y))
          (heatKernel_nonneg d t y)))
      ((integrable_heatKernel d t).mul_const _)
      (Eventually.of_forall (fun y z _ ↦ by
        have hcomp := (F.hasFDerivAt (z - y)).comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)
        rw [ContinuousLinearMap.comp_id] at hcomp; exact hcomp.const_smul (heatKernel d t y)))

/-- Directional derivative formula for `heatExt F t` valid for all `t : ℝ`:
`fderiv ℝ (heatExt F t) x v = heatExt (LineDeriv.lineDerivOp v F) t x`. -/
theorem fderiv_heatExt_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (heatExt F t) x v = heatExt (LineDeriv.lineDerivOp v F) t x := by
  rw [(hasFDerivAt_heatExt F t x).fderiv]
  by_cases ht : t ≤ 0
  · simp [heatExt_of_nonpos, ht, SchwartzMap.fderivCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
  · have ht_pos := lt_of_not_ge ht
    rw [heatExt_of_pos _ ht_pos, heatExt_of_pos _ ht_pos, ContinuousLinearMap.integral_apply
      (integrable_heatKernel_smul_sub (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) H F)
        t x) v]
    exact integral_congr_ae (Eventually.of_forall (fun y ↦ by
      simp [SchwartzMap.fderivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]))

private lemma hasDerivAt_heatExt_line {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : HasDerivAt (fun s : ℝ ↦ heatExt F t (x + s • v))
      (heatExt (LineDeriv.lineDerivOp v F) t (x + τ • v)) τ := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add x
  have hcomp := (hasFDerivAt_heatExt F t (x + τ • v)).comp_hasDerivAt τ hline
  dsimp only [Function.comp_def] at hcomp
  rwa [← (hasFDerivAt_heatExt F t (x + τ • v)).fderiv, fderiv_heatExt_apply] at hcomp

private lemma laplacian_heatKernelSchwartz {d : ℕ} {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin d)) : (Laplacian.laplacian (heatKernelSchwartz d ht)) y =
      (-(d : ℝ) / (2 * t) + ‖y‖ ^ 2 / (4 * t ^ 2)) * heatKernel d t y := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [SchwartzMap.laplacian_eq_sum b (heatKernelSchwartz d ht), sum_apply]
  have hderiv1 : ∀ (i : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      (LineDeriv.lineDerivOp (b i) (heatKernelSchwartz d ht)) z =
        (-(z.ofLp i) / (2 * t)) * heatKernel d t z := fun i z ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, coe_heatKernelSchwartz ht]
    have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w‖ ^ 2 / (4 * t))
        ((-(2 * t)⁻¹) • (innerSL ℝ z)) z := by
      convert ((hasFDerivAt_id z).norm_sq).const_mul (-(4 * t)⁻¹) using 1 <;>
        [ext w; ext v] <;> simp [smul_eq_mul] <;> ring
    have hexp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * t)))
        (((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))) •
          ((-(2 * t)⁻¹) • (innerSL ℝ z))) z := by
      convert (hnorm.exp).const_mul ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) using 1; ext v; simp; ring
    rw [show heatKernel d t = fun w ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (4 * t)) from funext (heatKernel_of_pos ht), hexp.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t)) *
        (-(2 * t)⁻¹ * ⟪z, b i⟫_ℝ) = _; rw [EuclideanSpace.inner_basisFun_real]; ring
  have hderiv2 : ∀ i : Fin d,
      (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) (heatKernelSchwartz d ht))) y =
        (-1 / (2 * t) + (y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatKernel d t y := fun i ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, show ⇑(LineDeriv.lineDerivOp (b i)
      (heatKernelSchwartz d ht)) = fun z ↦ -(z.ofLp i) / (2 * t) * heatKernel d t z from
      funext (hderiv1 i)]
    have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ -(z.ofLp i) / (2 * t))
        ((-(2 * t)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) i)) y := by
      convert ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).const_mul (-(2 * t)⁻¹) using 1
      ext z; simp only [PiLp.proj_apply]; ring
    have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ heatKernel d t z)
        (fderiv ℝ (heatKernel d t) y) y := by
      rw [← coe_heatKernelSchwartz ht]; exact (heatKernelSchwartz d ht).hasFDerivAt y
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ -(z.ofLp i) / (2 * t) * heatKernel d t z) =
        (fun z ↦ -(z.ofLp i) / (2 * t)) * fun z ↦ heatKernel d t z from rfl, (hf1.mul hf2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    rw [show fderiv ℝ (heatKernel d t) y (b i) = (-(y.ofLp i) / (2 * t)) * heatKernel d t y by
      rw [← coe_heatKernelSchwartz ht, ← SchwartzMap.lineDerivOp_apply_eq_fderiv, hderiv1 i y,
        coe_heatKernelSchwartz ht],
      show (b i).ofLp i = 1 by simp [b, EuclideanSpace.basisFun_apply]]; ring
  simp_rw [hderiv2, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  congr 1; rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div]; ring

private lemma laplacian_reflect_sub {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (x : EuclideanSpace ℝ (Fin d)) :
    let F_x := (SchwartzMap.compSubConstCLM ℝ x)
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ)) F)
    ∀ y : EuclideanSpace ℝ (Fin d),
      F_x y = F (x - y) ∧ (Laplacian.laplacian F_x) y = (Laplacian.laplacian F) (x - y) := by
  intro F_x y; refine ⟨by simp [F_x, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, neg_sub], ?_⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [SchwartzMap.laplacian_eq_sum b F_x, SchwartzMap.laplacian_eq_sum b F, sum_apply, sum_apply]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have hneg : ∀ (G : 𝓢(EuclideanSpace ℝ (Fin d), H)) (v : EuclideanSpace ℝ (Fin d)),
      LineDeriv.lineDerivOp v
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ)) G) =
      -(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ))
        (LineDeriv.lineDerivOp v G) := fun G v ↦ by
    ext z; rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rw [show LineDeriv.lineDerivOp (b i) F_x = -(SchwartzMap.compSubConstCLM ℝ x)
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ))
        (LineDeriv.lineDerivOp (b i) F)) by
    dsimp only [F_x]; rw [SchwartzMap.lineDerivOp_compSubConstCLM, hneg F (b i), map_neg],
    show ∀ (v : EuclideanSpace ℝ (Fin d)) (G : 𝓢(EuclideanSpace ℝ (Fin d), H)),
      LineDeriv.lineDerivOp v (-G) = -LineDeriv.lineDerivOp v G from fun v G ↦ by
      ext z; simp [SchwartzMap.lineDerivOp_apply_eq_fderiv],
    SchwartzMap.lineDerivOp_compSubConstCLM, hneg, map_neg, neg_neg]
  simp [SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, neg_sub]

/-- At positive times `t > 0`, `heatExt F t x` satisfies the heat equation
`HasDerivAt (fun s ↦ heatExt F s x) (heatExt (Laplacian.laplacian F) t x) t`. -/
theorem hasDerivAt_heatExt_time {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ heatExt F s x) (heatExt (Laplacian.laplacian F) t x) t := by
  let s : Set ℝ := Set.Ioo (t / 2) (2 * t)
  have hs_mem : s ∈ 𝓝 t := IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
  let K' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦
    (-(d : ℝ) / (2 * r) + ‖y‖ ^ 2 / (4 * r ^ 2)) * heatKernel d r y
  let G : ℝ → EuclideanSpace ℝ (Fin d) → H := fun r y ↦ heatKernel d r y • F (x - y)
  let G' : ℝ → EuclideanSpace ℝ (Fin d) → H := fun r y ↦ K' r y • F (x - y)
  let h0 := heatKernelSchwartz d (by linarith : 0 < 2 * t); let M := (SchwartzMap.seminorm ℝ 0 0) F
  have hbound_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ((d : ℝ) / t + ‖y‖ ^ 2 / t ^ 2) *
      (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * M * Real.exp (-‖y‖ ^ 2 / (8 * t))) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((d : ℝ) / t + ‖y‖ ^ 2 / t ^ 2) *
        (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * M * Real.exp (-‖y‖ ^ 2 / (8 * t))) = fun y ↦
        (((d : ℝ) / t * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * (8 * Real.pi * t) ^ ((d : ℝ) / 2) *
          M) * ‖h0 y‖) + ((t ^ 2)⁻¹ * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          (8 * Real.pi * t) ^ ((d : ℝ) / 2) * M) * (‖y‖ ^ 2 * ‖h0 y‖) := by
      ext y; have hh0 : h0 y = (8 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖y‖ ^ 2 / (8 * t)) := by
        dsimp only [h0]; rw [coe_heatKernelSchwartz, heatKernel_of_pos (by linarith)]; ring_nf
      have hh0_pos : 0 ≤ h0 y := by
        dsimp only [h0]; rw [coe_heatKernelSchwartz]; exact heatKernel_nonneg d (2 * t) y
      rw [show Real.exp (-‖y‖ ^ 2 / (8 * t)) = (8 * Real.pi * t) ^ ((d : ℝ) / 2) * ‖h0 y‖ by
        rw [Real.norm_of_nonneg hh0_pos, hh0, ← mul_assoc, ← Real.rpow_add (by positivity),
          show ((d : ℝ) / 2 + -(d : ℝ) / 2) = 0 by ring, Real.rpow_zero, one_mul]]; ring
    rw [heq]
    exact (h0.integrable.norm.const_mul _).add ((h0.integrable_pow_mul volume 2).const_mul _)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (F := G) (F' := G')
    (x₀ := t) hs_mem (by filter_upwards [hs_mem] with r _
                         exact (integrable_heatKernel_smul_sub F r x).aestronglyMeasurable)
    (integrable_heatKernel_smul_sub F t x) (Continuous.aestronglyMeasurable (by
      dsimp only [G', K']; rw [← coe_heatKernelSchwartz ht]
      exact ((continuous_const.add ((continuous_norm.pow 2).div_const _)).mul
        (heatKernelSchwartz d ht).continuous).smul
        (F.continuous.comp (continuous_const.sub continuous_id))))
    (Eventually.of_forall (fun y r hr ↦ by
      have hr0 : 0 < r := by linarith [hr.1]
      dsimp only [G', K']
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, heatKernel_of_pos hr0]
      have habs : |-(d : ℝ) / (2 * r) + ‖y‖ ^ 2 / (4 * r ^ 2)| ≤
          (d : ℝ) / t + ‖y‖ ^ 2 / t ^ 2 := (abs_add_le _ _).trans (by
        rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg d),
          abs_of_pos (by positivity : 0 < 2 * r), abs_div,
          abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < 4 * r ^ 2)]
        exact add_le_add (by gcongr; linarith [hr.1]) (by gcongr; nlinarith [hr.1]))
      have hk_le : |((4 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * r)))| ≤
          (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (8 * t)) := by
        rw [abs_of_nonneg (by positivity)]; refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
            (by nlinarith [Real.pi_pos, hr.1]) (by positivity))
        · refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hr.2])
      exact (mul_le_mul (mul_le_mul habs hk_le (abs_nonneg _) (by positivity))
        (SchwartzMap.norm_le_seminorm ℝ F (x - y)) (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [M]; ring))) hbound_int
    (Eventually.of_forall (fun y r hr ↦ by
      have hr0 : 0 < r := by linarith [hr.1]
      dsimp only [G, G', K']
      have hf1 : HasDerivAt (fun s : ℝ ↦ (4 * Real.pi * s) ^ (-(d : ℝ) / 2))
          ((-(d : ℝ) / (2 * r)) * (4 * Real.pi * r) ^ (-(d : ℝ) / 2)) r := by
        have hpos : 0 < 4 * Real.pi * r := by positivity
        convert ((hasDerivAt_id r).const_mul (4 * Real.pi)).rpow_const (p := -(d : ℝ) / 2)
          (Or.inl hpos.ne') using 1
        · rfl
        · change -(d : ℝ) / (2 * r) * (4 * Real.pi * r) ^ (-(d : ℝ) / 2) = 4 * Real.pi * 1 *
            (-(d : ℝ) / 2) * (4 * Real.pi * r) ^ (-(d : ℝ) / 2 - 1)
          rw [show -(d : ℝ) / 2 - 1 = -(d : ℝ) / 2 + -1 by ring,
            Real.rpow_add hpos (-(d : ℝ) / 2) (-1), Real.rpow_neg_one]
          field_simp [Real.pi_ne_zero, hr0.ne']
      have hf2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-‖y‖ ^ 2 / (4 * s)))
          ((‖y‖ ^ 2 / (4 * r ^ 2)) * Real.exp (-‖y‖ ^ 2 / (4 * r))) r := by
        have hdiv : HasDerivAt (fun s : ℝ ↦ -‖y‖ ^ 2 / (4 * s)) (‖y‖ ^ 2 / (4 * r ^ 2)) r := by
          convert (hasDerivAt_inv hr0.ne').const_mul (-‖y‖ ^ 2 / 4) using 1 <;>
            [ext s; skip] <;> ring
        simpa [mul_comm] using hdiv.exp
      exact ((hf1.mul hf2).congr_of_eventuallyEq (Eventually.mono (IsOpen.mem_nhds isOpen_Ioi hr0)
        (fun _ hs ↦ heatKernel_of_pos hs y)) |>.congr_deriv (by
        rw [heatKernel_of_pos hr0]; ring)).smul_const (F (x - y))))
  have hint_eq : ∫ y : EuclideanSpace ℝ (Fin d), G' t y = heatExt (Laplacian.laplacian F) t x := by
    let F_x := (SchwartzMap.compSubConstCLM ℝ x)
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ)) F)
    have hFx := laplacian_reflect_sub F x
    rw [show ∫ y, G' t y = ∫ y, (Laplacian.laplacian (heatKernelSchwartz d ht)) y • F_x y from
        integral_congr_ae (Eventually.of_forall (fun y ↦ by
          dsimp only [G', K']; rw [laplacian_heatKernelSchwartz ht y, (hFx y).1])),
      ← SchwartzMap.integral_smul_laplacian_right_eq_left (heatKernelSchwartz d ht) F_x,
      heatExt_of_pos _ ht]
    exact integral_congr_ae (Eventually.of_forall (fun y ↦ by
      rw [coe_heatKernelSchwartz ht]; exact congrArg (heatKernel d t y • ·) (hFx y).2))
  rw [← hint_eq]
  exact hdiff.2.congr_of_eventuallyEq (Eventually.mono (IsOpen.mem_nhds isOpen_Ioi ht)
    (fun _ hr ↦ heatExt_of_pos F hr x))

private lemma heatExt_sub_eq_integral_laplacian {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : EuclideanSpace ℝ (Fin d)) :
    heatExt F b x - heatExt F a x = ∫ r in a..b, heatExt (Laplacian.laplacian F) r x := by
  let lapF := Laplacian.laplacian F
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hab with rfl | hb_pos
    · simp
    · have hint_on : IntegrableOn (fun r : ℝ ↦ heatExt lapF r x) (Set.uIcc 0 b) volume := by
        rw [Set.uIcc_of_le hb_pos.le]
        exact ((continuousOn_heatExt_time lapF x).mono Set.Icc_subset_Ici_self).integrableOn_Icc
      have hprim : ContinuousOn (fun a' : ℝ ↦ ∫ r in a'..b, heatExt lapF r x) (Set.Icc 0 b) := by
        simpa [Set.uIcc_of_le hb_pos.le] using
          intervalIntegral.continuousOn_primitive_interval_left hint_on
      have hLHS : Tendsto (fun a' : ℝ ↦ heatExt F b x - heatExt F a' x)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (heatExt F b x - heatExt F 0 x)) :=
        tendsto_const_nhds.sub ((continuousOn_heatExt_time F x).continuousWithinAt le_rfl |>.mono
          Set.Ioi_subset_Ici_self)
      have hRHS : Tendsto (fun a' : ℝ ↦ ∫ r in a'..b, heatExt lapF r x)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ r in (0 : ℝ)..b, heatExt lapF r x)) :=
        (hprim.continuousWithinAt ⟨le_rfl, hb_pos.le⟩).mono_left (nhdsWithin_le_iff.mpr
          (mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hb_pos, fun _ hz ↦ ⟨hz.2.le, hz.1.le⟩⟩))
      have hev : (fun a' : ℝ ↦ heatExt F b x - heatExt F a' x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun a' : ℝ ↦ ∫ r in a'..b, heatExt lapF r x) := by
        filter_upwards [Ioo_mem_nhdsGT hb_pos] with a' ha'
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ heatExt F s x)
          (f' := fun r ↦ heatExt lapF r x) (fun r hr ↦ ?_) ?_).symm
        · rw [Set.uIcc_of_le ha'.2.le] at hr
          exact hasDerivAt_heatExt_time F (lt_of_lt_of_le ha'.1 hr.1) x
        · exact ((continuousOn_heatExt_time lapF x).mono (by
            rw [Set.uIcc_of_le ha'.2.le]
            exact fun r hr ↦ le_trans ha'.1.le hr.1)).intervalIntegrable
      exact tendsto_nhds_unique hLHS (hRHS.congr' hev.symm)
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ heatExt F s x)
      (f' := fun r ↦ heatExt lapF r x) (fun r hr ↦ ?_) ?_).symm
    · rw [Set.uIcc_of_le hab] at hr; exact hasDerivAt_heatExt_time F (lt_of_lt_of_le ha_pos hr.1) x
    · exact ((continuousOn_heatExt_time lapF x).mono
        (by rw [Set.uIcc_of_le hab]; exact fun r hr ↦ ha.trans hr.1)).intervalIntegrable

/-- Time derivative of `heatExt F t x` on `[0, ∞)` (including the right derivative at `t = 0`):
`HasDerivWithinAt (fun s ↦ heatExt F s x) (heatExt (Laplacian.laplacian F) t x) (Set.Ici 0) t`. -/
theorem hasDerivWithinAt_heatExt_time {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : HasDerivWithinAt (fun s : ℝ ↦ heatExt F s x)
      (heatExt (Laplacian.laplacian F) t x) (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let lapF := Laplacian.laplacian F
    rcases Metric.continuousWithinAt_iff.mp
      ((continuousOn_heatExt_time lapF x).continuousWithinAt le_rfl) (ε / 2) (half_pos hε) with
      ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs.2)
    have hs_lt : s < δ := by simpa [Real.dist_eq, abs_of_pos hs_pos] using hdist
    have hslope : slope (fun r ↦ heatExt F r x) 0 s - heatExt lapF 0 x =
        s⁻¹ • ∫ r in (0 : ℝ)..s, (heatExt lapF r x - heatExt lapF 0 x) := by
      rw [slope_def_module, sub_zero, heatExt_sub_eq_integral_laplacian F le_rfl hs_pos.le x]
      conv_lhs => rhs; rw [show heatExt lapF 0 x = s⁻¹ • ∫ _ in (0 : ℝ)..s, heatExt lapF 0 x by
        rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hs_pos.ne',
          one_smul]]
      rw [← smul_sub, ← intervalIntegral.integral_sub ?_ intervalIntegrable_const]
      exact ((continuousOn_heatExt_time lapF x).mono
        (by rw [Set.uIcc_of_le hs_pos.le]; exact fun r hr ↦ hr.1)).intervalIntegrable
    rw [dist_eq_norm, hslope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := s) (f := fun r ↦ heatExt lapF r x - heatExt lapF 0 x) (C := ε / 2)
      (fun r hr ↦ by
        rw [Set.uIoc_of_le hs_pos.le] at hr; rw [← dist_eq_norm]; exact (hball hr.1.le (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact lt_of_le_of_lt hr.2 hs_lt)).le)
      ).trans_eq (by rw [sub_zero, abs_of_pos hs_pos]))
      (inv_nonneg.mpr hs_pos.le)).trans_lt
      (by rw [show s⁻¹ * (ε / 2 * s) = ε / 2 by field_simp [hs_pos.ne']]; exact half_lt_self hε)
  · exact (hasDerivAt_heatExt_time F ht_pos x).hasDerivWithinAt

/-! ### Taylor expansion and Rademacher discrete step error -/

/-- Uniform $L^\infty$ bound for the heat extension of a Schwartz function. -/
theorem norm_heatExt_le_seminorm {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖heatExt F t x‖ ≤ (SchwartzMap.seminorm ℝ 0 0) F := by
  by_cases ht : t ≤ 0
  · rw [heatExt_of_nonpos F ht]; exact SchwartzMap.norm_le_seminorm ℝ F x
  · have ht_pos := lt_of_not_ge ht; rw [heatExt_of_pos F ht_pos]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ((integrable_heatKernel d t).mul_const _)
      (Eventually.of_forall (fun y ↦ by
        dsimp only; rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg d t y)]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ F (x - y))
          (heatKernel_nonneg d t y)))).trans_eq
      (by rw [integral_mul_const, integral_heatKernel_eq_one ht_pos, one_mul]))

private lemma heatExt_sub_time_norm_le {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : EuclideanSpace ℝ (Fin d)) :
    ‖heatExt F b x - heatExt F a x‖ ≤
      (b - a) * (SchwartzMap.seminorm ℝ 0 0) (Laplacian.laplacian F) := by
  rw [heatExt_sub_eq_integral_laplacian F ha hab x]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun r ↦ heatExt (Laplacian.laplacian F) r x)
    (C := (SchwartzMap.seminorm ℝ 0 0) (Laplacian.laplacian F))
    (fun r _ ↦ norm_heatExt_le_seminorm (Laplacian.laplacian F) r x)
  rwa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hle

private lemma taylor_second_remainder_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {ϕ ϕ' ϕ'' : ℝ → H} (h1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' τ) τ)
    (h2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ' (ϕ'' τ) τ)
    (hc2 : ContinuousOn ϕ'' (Set.Icc 0 1)) :
    ϕ 1 - ϕ 0 - ϕ' 0 = ∫ τ in (0 : ℝ)..1, (1 - τ) • ϕ'' τ := by
  let G : ℝ → H := fun τ ↦ ϕ 1 - ϕ τ - (1 - τ) • ϕ' τ
  have hG_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (-((1 - τ) • ϕ'' τ)) τ := by
    intro τ hτ; rw [Set.uIcc_of_le zero_le_one] at hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    convert ((h1 τ hτ).const_sub (ϕ 1)).sub (hlin.smul (h2 τ hτ)) using 1
    simp only [neg_one_smul]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; exact
      (((continuous_const.sub continuous_id).continuousOn).smul hc2).neg))
  simp only [G, sub_self, zero_smul, sub_zero, one_smul, zero_sub,
    intervalIntegral.integral_neg] at hftc
  exact neg_inj.mp hftc.symm

/-- Second-order parabolic Taylor bound for `heatExt F`: for all `0 ≤ h ≤ t` and all `x, v`,
`‖heatExt F (t - h) (x + v) - heatExt F t x - fderiv ℝ (heatExt F t) x v‖ ≤ C * (‖v‖ ^ 2 + h)`
for a constant `C ≥ 0` depending only on `F`. -/
theorem heatExt_taylor_second {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃t h : ℝ⦄ (x v : EuclideanSpace ℝ (Fin d)), 0 ≤ h → h ≤ t →
        ‖heatExt F (t - h) (x + v) - heatExt F t x - fderiv ℝ (heatExt F t) x v‖ ≤
          C * (‖v‖ ^ 2 + h) := by
  let dF := SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) H F
  let d2F := SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] H) dF
  let M1 := (SchwartzMap.seminorm ℝ 0 0) dF; let M2 := (SchwartzMap.seminorm ℝ 0 0) d2F
  let M1_lap := (SchwartzMap.seminorm ℝ 0 0) (Laplacian.laplacian dF)
  let M_lap := (SchwartzMap.seminorm ℝ 0 0) (Laplacian.laplacian F)
  let C : ℝ := (1 / 2 : ℝ) * M2 + M_lap + max (2 * M1) M1_lap
  refine ⟨C, by positivity, fun t h x v hh hht ↦ ?_⟩; have htr : 0 ≤ t - h := sub_nonneg.mpr hht
  have hterm1 : ‖heatExt F (t - h) (x + v) - heatExt F (t - h) x -
      fderiv ℝ (heatExt F (t - h)) x v‖ ≤ (1 / 2 : ℝ) * M2 * ‖v‖ ^ 2 := by
    let ϕ : ℝ → H := fun τ ↦ heatExt F (t - h) (x + τ • v)
    let ϕ' : ℝ → H := fun τ ↦ (heatExt dF (t - h) (x + τ • v)) v
    let ϕ'' : ℝ → H := fun τ ↦ (heatExt d2F (t - h) (x + τ • v) v) v
    have hrem := taylor_second_remainder_integral (ϕ := ϕ) (ϕ' := ϕ') (ϕ'' := ϕ'')
      (fun τ _ ↦ by
        have hline := hasDerivAt_heatExt_line F (t - h) x v τ
        rwa [← fderiv_heatExt_apply, (hasFDerivAt_heatExt F (t - h) (x + τ • v)).fderiv] at hline)
      (fun τ _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v τ := by
          simpa using ((hasDerivAt_id τ).smul_const v).const_add x
        simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
          (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt τ
            ((hasFDerivAt_heatExt dF (t - h) (x + τ • v)).comp_hasDerivAt τ hline))
      ((ContinuousLinearMap.apply ℝ H v).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] H) v).continuous
          |>.comp_continuousOn ((continuousOn_heatExt d2F).comp (continuous_const.prodMk
            (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
            (fun _ _ ↦ ⟨htr, trivial⟩))))
    rw [show ϕ 1 = heatExt F (t - h) (x + v) by simp [ϕ],
      show ϕ 0 = heatExt F (t - h) x by simp [ϕ], show ϕ' 0 = fderiv ℝ (heatExt F (t - h)) x v by
        simp [ϕ', dF, (hasFDerivAt_heatExt F (t - h) x).fderiv]] at hrem
    rw [hrem]; have hbound : ‖∫ τ in (0 : ℝ)..1, (1 - τ) • ϕ'' τ‖ ≤
        ∫ τ in (0 : ℝ)..1, (1 - τ) * (M2 * ‖v‖ ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall (fun τ hτ ↦ ?_))
        (((continuous_const.sub continuous_id).mul continuous_const).continuousOn
          |>.intervalIntegrable)
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hτ.2)
      exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_heatExt_le_seminorm d2F (t - h) _) (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)))
    have h12 : ∫ τ in (0 : ℝ)..1, (1 - τ) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (g := fun τ ↦ τ) intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 1), intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, one_mul, integral_id, zero_pow two_ne_zero, one_pow]; norm_num
    refine hbound.trans_eq ?_; rw [intervalIntegral.integral_mul_const, h12]; ring
  have hterm2 : ‖heatExt F (t - h) x - heatExt F t x‖ ≤ M_lap * h := by
    rw [norm_sub_rev]
    simpa [M_lap, mul_comm] using heatExt_sub_time_norm_le F htr (by linarith : t - h ≤ t) x
  have hterm3 : ‖fderiv ℝ (heatExt F (t - h)) x v - fderiv ℝ (heatExt F t) x v‖ ≤
      max (2 * M1) M1_lap * (‖v‖ ^ 2 + h) := by
    rw [(hasFDerivAt_heatExt F (t - h) x).fderiv, (hasFDerivAt_heatExt F t x).fderiv, ← sub_apply]
    have hle_op := ContinuousLinearMap.le_opNorm (heatExt dF (t - h) x - heatExt dF t x) v
    by_cases hv : 1 ≤ ‖v‖
    · have hdiff_le : ‖heatExt dF (t - h) x - heatExt dF t x‖ ≤ 2 * M1 := (norm_sub_le _ _).trans
        (by linarith [norm_heatExt_le_seminorm dF (t - h) x, norm_heatExt_le_seminorm dF t x])
      calc _ ≤ 2 * M1 * ‖v‖ := hle_op.trans (mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg _))
        _ ≤ 2 * M1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ ≤ max (2 * M1) M1_lap * (‖v‖ ^ 2 + h) :=
          mul_le_mul (le_max_left _ _) (by linarith) (sq_nonneg _) (by positivity)
    · have htime_le : ‖heatExt dF (t - h) x - heatExt dF t x‖ ≤ M1_lap * h := by
        rw [norm_sub_rev]
        simpa [M1_lap, mul_comm] using heatExt_sub_time_norm_le dF htr (by linarith : t - h ≤ t) x
      calc _ ≤ (M1_lap * h) * ‖v‖ := hle_op.trans (mul_le_mul_of_nonneg_right htime_le
            (norm_nonneg _))
        _ ≤ (M1_lap * h) * 1 := mul_le_mul_of_nonneg_left (le_of_not_ge hv) (by positivity)
        _ ≤ max (2 * M1) M1_lap * (‖v‖ ^ 2 + h) := by
            rw [mul_one]
            exact mul_le_mul (le_max_right _ _) (by linarith [sq_nonneg ‖v‖]) hh (by positivity)
  have htri : ‖heatExt F (t - h) (x + v) - heatExt F t x - fderiv ℝ (heatExt F t) x v‖ ≤
      ‖heatExt F (t - h) (x + v) - heatExt F (t - h) x - fderiv ℝ (heatExt F (t - h)) x v‖ +
        ‖heatExt F (t - h) x - heatExt F t x‖ +
        ‖fderiv ℝ (heatExt F (t - h)) x v - fderiv ℝ (heatExt F t) x v‖ := by
    rw [show heatExt F (t - h) (x + v) - heatExt F t x - fderiv ℝ (heatExt F t) x v =
      (heatExt F (t - h) (x + v) - heatExt F (t - h) x - fderiv ℝ (heatExt F (t - h)) x v) +
        (heatExt F (t - h) x - heatExt F t x) +
        (fderiv ℝ (heatExt F (t - h)) x v - fderiv ℝ (heatExt F t) x v) by abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine htri.trans (by
    have hM2 : 0 ≤ M2 := apply_nonneg _ d2F
    have hMlap : 0 ≤ M_lap := apply_nonneg _ (Laplacian.laplacian F)
    dsimp only [C]; nlinarith [sq_nonneg ‖v‖, hh, hM2, hMlap])

/-- The Rademacher sign vector in `EuclideanSpace ℝ (Fin d)` associated to `s : Fin d → Bool`,
with coordinates `±1`. -/
@[expose] def signVec {d : ℕ} (s : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun m ↦ if s m then (1 : ℝ) else -1

private def signCoord {d : ℕ} (s : Fin d → Bool) (i : Fin d) : ℝ := if s i then 1 else -1

private lemma signVec_eq_sum {d : ℕ} (s : Fin d → Bool) :
    signVec s = ∑ i : Fin d, signCoord s i • EuclideanSpace.basisFun (Fin d) ℝ i :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (signVec s)).symm.trans (Finset.sum_congr rfl
    (fun i _ ↦ by rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]; rfl))

private lemma signVec_neg {d : ℕ} (s : Fin d → Bool) :
    signVec (fun m ↦ !(s m)) = -signVec s := by ext m; cases h : s m <;> simp [signVec, h]

private lemma sum_signCoord_mul {d : ℕ} (i j : Fin d) :
    ∑ s : Fin d → Bool, signCoord s i * signCoord s j = if i = j then (2 ^ d : ℝ) else 0 := by
  split_ifs with hij
  · subst hij; simp_rw [show ∀ s : Fin d → Bool, signCoord s i * signCoord s i = 1 from
      fun s ↦ by cases h : s i <;> simp [signCoord, h], Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · let σ : (Fin d → Bool) → (Fin d → Bool) := fun s ↦ Function.update s i (!(s i))
    have hσ_inv : Function.Involutive σ := fun s ↦ by
      ext k; simp only [σ, Function.update_apply]; split_ifs <;> simp [*]
    have hsum : ∑ s : Fin d → Bool, signCoord s i * signCoord s j =
        ∑ s : Fin d → Bool, -(signCoord s i * signCoord s j) :=
      (Equiv.sum_comp (Function.Involutive.toPerm σ hσ_inv) _).symm.trans (Finset.sum_congr rfl
        (fun s _ ↦ by
          change signCoord (σ s) i * signCoord (σ s) j = -(signCoord s i * signCoord s j)
          rw [show signCoord (σ s) i = -signCoord s i by cases h : s i <;> simp [σ, signCoord, h],
            show signCoord (σ s) j = signCoord s j by simp [σ, signCoord, Ne.symm hij]]; ring))
    rw [Finset.sum_neg_distrib] at hsum; linarith

private lemma lineDerivOp_smul_dir {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    LineDeriv.lineDerivOp (a • v) F = a • LineDeriv.lineDerivOp v F := by
  ext x; simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, map_smul]

private lemma lineDerivOp_sum_dir {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin d))
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    LineDeriv.lineDerivOp (∑ i ∈ s, v i) F = ∑ i ∈ s, LineDeriv.lineDerivOp (v i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, show ∀ w₁ w₂, LineDeriv.lineDerivOp (w₁ + w₂) F =
        LineDeriv.lineDerivOp w₁ F + LineDeriv.lineDerivOp w₂ F from fun _ _ ↦ by
        ext x; simp [SchwartzMap.lineDerivOp_apply_eq_fderiv], ih, Finset.sum_insert ha]

private lemma lineDerivOp_smul_fun {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : EuclideanSpace ℝ (Fin d)) (a : ℝ) (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    LineDeriv.lineDerivOp v (a • F) = a • LineDeriv.lineDerivOp v F := by
  ext x; simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_apply]
  exact congrArg (· v) (fderiv_const_smul (F.differentiable x) a)

private lemma lineDerivOp_sum_fun {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : EuclideanSpace ℝ (Fin d)) {ι : Type*} (s : Finset ι)
    (F : ι → 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    LineDeriv.lineDerivOp v (∑ i ∈ s, F i) = ∑ i ∈ s, LineDeriv.lineDerivOp v (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, show ∀ G₁ G₂ : 𝓢(EuclideanSpace ℝ (Fin d), H),
        LineDeriv.lineDerivOp v (G₁ + G₂) =
          LineDeriv.lineDerivOp v G₁ + LineDeriv.lineDerivOp v G₂ from fun G₁ G₂ ↦ by
        ext x; simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, add_apply]
        exact congrArg (· v) (fderiv_add (G₁.differentiable x) (G₂.differentiable x)),
      ih, Finset.sum_insert ha]

private lemma sum_eq_zero_of_involutive_neg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α : Type*} [Fintype α] (σ : α → α) (hσ : Function.Involutive σ) (f : α → H)
    (hf : ∀ a, f (σ a) = -f a) : ∑ a : α, f a = 0 := by
  have h1 : ∑ a : α, f a = -∑ a : α, f a :=
    (Equiv.sum_comp (Function.Involutive.toPerm σ hσ) f).symm.trans
      ((Finset.sum_congr rfl (fun a _ ↦ hf a)).trans (Finset.sum_neg_distrib (f := f)))
  have h2 : (2 : ℝ) • ∑ a : α, f a = 0 := by rw [two_smul]; nth_rw 2 [h1]; exact add_neg_cancel _
  simpa using congrArg ((2 : ℝ)⁻¹ • ·) h2

private lemma intervalIntegral_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → H} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]; simp_rw [Finset.sum_insert hi]
    rw [show (fun τ ↦ f i τ + ∑ j ∈ s, f j τ) = fun τ ↦ f i τ + (∑ j ∈ s, f j) τ by ext τ; simp,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))),
      show (fun τ ↦ (∑ j ∈ s, f j) τ) = fun τ ↦ ∑ j ∈ s, f j τ by ext τ; simp,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma taylor_fourth_remainder_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {ϕ ϕ1 ϕ2 ϕ3 ϕ4 : ℝ → H}
    (h1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ1 τ) τ)
    (h2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ1 (ϕ2 τ) τ)
    (h3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ2 (ϕ3 τ) τ)
    (h4 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ3 (ϕ4 τ) τ)
    (hc4 : ContinuousOn ϕ4 (Set.Icc 0 1)) :
    ϕ 1 - ϕ 0 - ϕ1 0 - (1 / 2 : ℝ) • ϕ2 0 - (1 / 6 : ℝ) • ϕ3 0 =
      (1 / 6 : ℝ) • ∫ τ in (0 : ℝ)..1, (1 - τ) ^ 3 • ϕ4 τ := by
  let G : ℝ → H := fun τ ↦
    ϕ 1 - ϕ τ - (1 - τ) • ϕ1 τ - ((1 - τ) ^ 2 / 2) • ϕ2 τ - ((1 - τ) ^ 3 / 6) • ϕ3 τ
  have hG_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (-(((1 - τ) ^ 3 / 6) • ϕ4 τ)) τ := by
    intro τ hτ; rw [Set.uIcc_of_le zero_le_one] at hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    convert (((((h1 τ hτ).const_sub (ϕ 1)).sub (hlin.smul (h2 τ hτ))).sub
      ((by convert (hlin.pow 2).div_const 2 using 1; ring :
        HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - τ)) τ).smul (h3 τ hτ))).sub
      ((by convert (hlin.pow 3).div_const 6 using 1; ring :
        HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3 / 6) (-((1 - τ) ^ 2 / 2)) τ).smul
        (h4 τ hτ))) using 1
    simp only [neg_smul, one_smul]; abel
  have hneg : -(ϕ 1 - ϕ 0 - ϕ1 0 - (1 / 2 : ℝ) • ϕ2 0 - (1 / 6 : ℝ) • ϕ3 0) =
      -∫ τ in (0 : ℝ)..1, ((1 - τ) ^ 3 / 6) • ϕ4 τ := by
    simpa [G] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le zero_le_one]
        exact (((((continuous_const.sub continuous_id).pow 3).div_const 6).continuousOn).smul
          hc4).neg))).symm
  rw [neg_inj.mp hneg, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr (fun τ _ ↦ by rw [smul_smul]; congr 1; ring)

private lemma eLpNorm_intervalIntegral_le_finite {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {a b : ℝ} (hab : a ≤ b)
    (G : ℝ → EuclideanSpace ℝ (Fin d) → H)
    (hG_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ G p.1 p.2)
      ((Set.Icc a b) ×ˢ Set.univ))
    {p : ENNReal} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {B : ENNReal}
    (hB : ∀ r ∈ Set.Icc a b, eLpNorm (G r) p (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤ B) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ r in a..b, G r x) p
      (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (b - a) * B := by
  set q : ℝ := p.toReal; have hq1 : 1 ≤ q := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1; have hp_pos : p ≠ 0 :=
    (zero_lt_one.trans_le hp).ne'
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hmeas_prod : AEMeasurable
      (Function.uncurry (fun (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) ↦ ‖G r x‖ₑ))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν) := by
    rw [show ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν) =
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).restrict
          (Set.univ ×ˢ Set.Ioc a b) by rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact ((continuous_eNorm.comp_continuousOn (hG_cont.comp
      (continuous_snd.prodMk continuous_fst).continuousOn (fun ⟨_, r⟩ h ↦ ⟨h.2, trivial⟩))).mono
      (Set.prod_mono_right Set.Ioc_subset_Icc_self)).aemeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hcont_int : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ r in a..b, G r x) := by
    rw [continuous_iff_continuousAt]; intro x₀
    rcases (isCompact_Icc.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
      (hG_cont.mono (Set.prod_mono_right (fun _ _ ↦ trivial))) with ⟨M, hM⟩
    have hcon_ball : ContinuousOn (fun x ↦ ∫ r in Set.Ioc a b, G r x) (Metric.closedBall x₀ 1) :=
      continuousOn_of_dominated
        (fun x _ ↦ ((hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr ↦ ⟨hr, trivial⟩)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc)
        (fun x hx ↦ by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall (fun r hr ↦ hM (r, x) ⟨Set.Ioc_subset_Icc_self hr, hx⟩))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall (fun r hr ↦
            hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun _ _ ↦ ⟨Set.Ioc_subset_Icc_self hr, trivial⟩)))
    simpa only [intervalIntegral.integral_of_le hab] using
      (hcon_ball.continuousWithinAt (Metric.mem_closedBall_self zero_le_one)).continuousAt
        (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖∫ r in a..b, G r x‖ₑ ≤ ∫⁻ r in Set.Ioc a b, ‖G r x‖ₑ := fun x ↦ by
    rw [intervalIntegral.integral_of_le hab, ← ofReal_norm]
    have hint_x : IntegrableOn (fun r ↦ G r x) (Set.Ioc a b) volume :=
      (hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr ↦ ⟨hr, trivial⟩)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_x.norm
      (Eventually.of_forall (fun _ ↦ norm_nonneg _))]
    exact lintegral_congr (fun r ↦ ofReal_norm _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos hp_top hcont_int.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow (lintegral_mono (fun x ↦ ENNReal.rpow_le_rpow (hpt_le x)
    hq_pos.le)) (by positivity)).trans ((TauCeti.lintegral_Lp_lintegral_le hmeas_prod hq1).trans ?_)
  refine (lintegral_mono_ae (g := fun _ : ℝ ↦ B) (by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall (fun r hr ↦ ?_)
    have hGr_cont : Continuous (G r) := continuousOn_univ.mp (hG_cont.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨Set.Ioc_subset_Icc_self hr, trivial⟩))
    rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos hp_top hGr_cont.aestronglyMeasurable]
    exact hB r (Set.Ioc_subset_Icc_self hr))).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, mul_comm]

private def iterLineDeriv {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {n : ℕ}, 𝓢(EuclideanSpace ℝ (Fin d), H) → (Fin n → Fin d) → 𝓢(EuclideanSpace ℝ (Fin d), H)
  | 0, F, _ => F
  | _ + 1, F, α =>
    LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ (α 0))
      (iterLineDeriv F (fun i ↦ α i.succ))

private def iterLineDir {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : EuclideanSpace ℝ (Fin d)) :
    ℕ → 𝓢(EuclideanSpace ℝ (Fin d), H) → 𝓢(EuclideanSpace ℝ (Fin d), H)
  | 0, F => F
  | n + 1, F => LineDeriv.lineDerivOp v (iterLineDir v n F)

private lemma iterLineDir_rademacher {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) (h : ℝ) (s : Fin d → Bool) (n : ℕ) :
    iterLineDir (Real.sqrt (2 * h) • signVec s) n F = Real.sqrt (2 * h) ^ n • ∑ α : Fin n → Fin d,
        (∏ k : Fin n, signCoord s (α k)) • iterLineDeriv F α := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ; let δ := Real.sqrt (2 * h) • signVec s
  have hδ : δ = ∑ i : Fin d, (Real.sqrt (2 * h) * signCoord s i) • b i := by
    dsimp only [δ]; rw [signVec_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [smul_smul])
  induction n with
  | zero => simp [iterLineDir, iterLineDeriv]
  | succ n ih =>
    change LineDeriv.lineDerivOp δ (iterLineDir δ n F) = _
    rw [ih, lineDerivOp_smul_fun, lineDerivOp_sum_fun δ Finset.univ]
    have hstep : ∀ β : Fin n → Fin d,
        LineDeriv.lineDerivOp δ ((∏ k : Fin n, signCoord s (β k)) • iterLineDeriv F β) =
          Real.sqrt (2 * h) • ∑ i : Fin d, (signCoord s i * ∏ k : Fin n, signCoord s (β k)) •
              iterLineDeriv F (Fin.cons (α := fun _ ↦ Fin d) i β) := by
      intro β; have hdir := lineDerivOp_sum_dir Finset.univ
        (fun i ↦ (Real.sqrt (2 * h) * signCoord s i) • b i) (iterLineDeriv F β)
      rw [lineDerivOp_smul_fun, hδ, hdir]; simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [lineDerivOp_smul_dir, smul_smul, smul_smul]; congr 1; ring
    simp_rw [hstep]
    rw [show (∑ β : Fin n → Fin d, Real.sqrt (2 * h) • ∑ i : Fin d,
          (signCoord s i * ∏ k : Fin n, signCoord s (β k)) •
            iterLineDeriv F (Fin.cons (α := fun _ ↦ Fin d) i β)) =
        Real.sqrt (2 * h) • ∑ β : Fin n → Fin d, ∑ i : Fin d,
          (signCoord s i * ∏ k : Fin n, signCoord s (β k)) •
            iterLineDeriv F (Fin.cons (α := fun _ ↦ Fin d) i β) from Finset.smul_sum.symm,
      smul_smul, pow_succ', mul_comm (Real.sqrt (2 * h)) _]; congr 1
    rw [Finset.sum_comm, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin d)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun β _ ↦ ?_))
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma rademacher_step_identity {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H))
    {t h : ℝ} (hh : 0 < h) (hht : h ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (2 ^ d : ℝ)⁻¹ • ∑ s : Fin d → Bool,
      heatExt F (t - h) (x + Real.sqrt (2 * h) • signVec s) - heatExt F t x =
    (((1 / 6 : ℝ) * (2 ^ d : ℝ)⁻¹ * (2 * h) ^ 2) •
      ∑ s : Fin d → Bool, ∑ α : Fin 4 → Fin d, (∏ k : Fin 4, signCoord s (α k)) •
        ∫ τ in (0 : ℝ)..1, (1 - τ) ^ 3 •
          heatExt (iterLineDeriv F α) (t - h) (x + τ • (Real.sqrt (2 * h) • signVec s))) +
    (heatExt F (t - h) x + h • heatExt (Laplacian.laplacian F) (t - h) x - heatExt F t x) := by
  have htr : 0 ≤ t - h := sub_nonneg.mpr hht; have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let δ : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.sqrt (2 * h) • signVec s
  have htay : ∀ s : Fin d → Bool, heatExt F (t - h) (x + δ s) - heatExt F (t - h) x -
      heatExt (iterLineDir (δ s) 1 F) (t - h) x - (1 / 2 : ℝ) •
      heatExt (iterLineDir (δ s) 2 F) (t - h) x - (1 / 6 : ℝ) •
      heatExt (iterLineDir (δ s) 3 F) (t - h) x = (1 / 6 : ℝ) • ∫ τ in (0 : ℝ)..1,
        (1 - τ) ^ 3 • heatExt (iterLineDir (δ s) 4 F) (t - h) (x + τ • δ s) := fun s ↦ by
    simpa only [iterLineDir, one_smul, zero_smul, add_zero] using taylor_fourth_remainder_integral
      (fun τ _ ↦ hasDerivAt_heatExt_line F (t - h) x (δ s) τ)
      (fun τ _ ↦ hasDerivAt_heatExt_line (iterLineDir (δ s) 1 F) (t - h) x (δ s) τ)
      (fun τ _ ↦ hasDerivAt_heatExt_line (iterLineDir (δ s) 2 F) (t - h) x (δ s) τ)
      (fun τ _ ↦ hasDerivAt_heatExt_line (iterLineDir (δ s) 3 F) (t - h) x (δ s) τ)
      ((continuousOn_heatExt (iterLineDir (δ s) 4 F)).comp (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
        (fun _ _ ↦ ⟨htr, trivial⟩))
  let σ : (Fin d → Bool) → (Fin d → Bool) := fun s m ↦ !(s m)
  have hσ : Function.Involutive σ := fun s ↦ funext (fun m ↦ Bool.not_not _)
  have hsum1 : ∑ s : Fin d → Bool, heatExt (iterLineDir (δ s) 1 F) (t - h) x = 0 :=
    sum_eq_zero_of_involutive_neg σ hσ _ (fun s ↦ by
      simp [iterLineDir, show δ (σ s) = -δ s by simp [δ, σ, signVec_neg, smul_neg], heatExt_neg])
  have hsum3 : ∑ s : Fin d → Bool, heatExt (iterLineDir (δ s) 3 F) (t - h) x = 0 :=
    sum_eq_zero_of_involutive_neg σ hσ _ (fun s ↦ by
      simp [iterLineDir, show δ (σ s) = -δ s by simp [δ, σ, signVec_neg, smul_neg],
        heatExt_neg, neg_neg])
  let D2 : Fin d → Fin d → H := fun i j ↦
    heatExt (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) F)) (t - h) x
  have hsum2 : (2 ^ d : ℝ)⁻¹ • ∑ s : Fin d → Bool,
      (1 / 2 : ℝ) • heatExt (iterLineDir (δ s) 2 F) (t - h) x =
      h • heatExt (Laplacian.laplacian F) (t - h) x := by
    have hD2_exp : ∀ s : Fin d → Bool, heatExt (iterLineDir (δ s) 2 F) (t - h) x =
        (2 * h) • ∑ i : Fin d, ∑ j : Fin d, (signCoord s i * signCoord s j) • D2 i j := fun s ↦ by
      rw [show iterLineDir (δ s) 2 F = iterLineDir (Real.sqrt (2 * h) • signVec s) 2 F from rfl,
        iterLineDir_rademacher F h s 2, Real.sq_sqrt (by linarith), heatExt_smul, heatExt_sum]
      congr 1; rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 ↦ Fin d)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_); dsimp only [Fin.consEquiv_apply]
      simp_rw [show ∀ β : Fin 1 → Fin d, heatExt ((∏ k : Fin 2, signCoord s
          (Fin.cons (α := fun _ ↦ Fin d) i β k)) • iterLineDeriv F
          (Fin.cons (α := fun _ ↦ Fin d) i β)) (t - h) x =
          (signCoord s i * signCoord s (β 0)) • D2 i (β 0) from fun β ↦ by
        rw [Fin.prod_univ_succ, Fin.prod_univ_one, Fin.cons_zero, Fin.cons_succ, heatExt_smul]; rfl]
      exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin d))
        (fun j ↦ (signCoord s i * signCoord s j) • D2 i j)
    simp_rw [hD2_exp, ← Finset.smul_sum, smul_smul]
    rw [show (∑ s : Fin d → Bool, ∑ i : Fin d, ∑ j : Fin d,
          (signCoord s i * signCoord s j) • D2 i j) = ∑ i : Fin d, ∑ j : Fin d,
            (∑ s : Fin d → Bool, signCoord s i * signCoord s j) • D2 i j from
        Finset.sum_comm.trans ((Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)).trans
          (Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl
            (fun _ _ ↦ by rw [Finset.sum_smul]))))]
    simp only [sum_signCoord_mul, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]; rw [← Finset.smul_sum, smul_smul, SchwartzMap.laplacian_eq_sum b F, heatExt_sum]
    congr 1; field_simp [h2d]
  have hrem_sum : (2 ^ d : ℝ)⁻¹ • ∑ s : Fin d → Bool, (heatExt F (t - h) (x + δ s) -
      heatExt F (t - h) x - heatExt (iterLineDir (δ s) 1 F) (t - h) x - (1 / 2 : ℝ) •
      heatExt (iterLineDir (δ s) 2 F) (t - h) x - (1 / 6 : ℝ) •
      heatExt (iterLineDir (δ s) 3 F) (t - h) x) = ((1 / 6 : ℝ) * (2 ^ d : ℝ)⁻¹ * (2 * h) ^ 2) •
      ∑ s : Fin d → Bool, ∑ α : Fin 4 → Fin d, (∏ k : Fin 4, signCoord s (α k)) •
        ∫ τ in (0 : ℝ)..1, (1 - τ) ^ 3 • heatExt (iterLineDeriv F α) (t - h) (x + τ • δ s) := by
    have hint_s : ∀ s : Fin d → Bool, (1 / 6 : ℝ) • ∫ τ in (0 : ℝ)..1,
        (1 - τ) ^ 3 • heatExt (iterLineDir (δ s) 4 F) (t - h) (x + τ • δ s) =
        ((1 / 6 : ℝ) * (2 * h) ^ 2) • ∑ α : Fin 4 → Fin d, (∏ k : Fin 4, signCoord s (α k)) •
          ∫ τ in (0 : ℝ)..1, (1 - τ) ^ 3 • heatExt (iterLineDeriv F α) (t - h) (x + τ • δ s) := by
      intro s
      have hsq : Real.sqrt (2 * h) ^ 4 = (2 * h) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by linarith)]
      rw [show (fun τ : ℝ ↦ (1 - τ) ^ 3 •
            heatExt (iterLineDir (δ s) 4 F) (t - h) (x + τ • δ s)) = fun τ ↦ (2 * h) ^ 2 •
            ∑ α : Fin 4 → Fin d, (∏ k : Fin 4, signCoord s (α k)) • ((1 - τ) ^ 3 •
              heatExt (iterLineDeriv F α) (t - h) (x + τ • δ s)) from funext (fun τ ↦ by
        rw [show iterLineDir (δ s) 4 F = iterLineDir (Real.sqrt (2 * h) • signVec s) 4 F from rfl,
          iterLineDir_rademacher F h s 4, hsq, heatExt_smul, heatExt_sum,
          smul_comm ((1 - τ) ^ 3), Finset.smul_sum]
        exact congrArg ((2 * h) ^ 2 • ·) (Finset.sum_congr rfl (fun α _ ↦ by
          rw [heatExt_smul, smul_comm ((1 - τ) ^ 3)]))), intervalIntegral.integral_smul,
        smul_smul]; congr 1
      rw [intervalIntegral_sum Finset.univ (f := fun α τ ↦ (∏ k : Fin 4, signCoord s (α k)) •
          ((1 - τ) ^ 3 • heatExt (iterLineDeriv F α) (t - h) (x + τ • δ s))) (fun α _ ↦
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le zero_le_one]; exact ((continuous_const.sub continuous_id).pow
            3).continuousOn.smul ((continuousOn_heatExt (iterLineDeriv F α)).comp
            (continuous_const.prodMk (continuous_const.add
              (continuous_id.smul continuous_const))).continuousOn
            (fun _ _ ↦ ⟨htr, trivial⟩)))).smul _)]
      exact Finset.sum_congr rfl (fun α _ ↦ intervalIntegral.integral_smul _ _)
    simp_rw [htay, hint_s, ← Finset.smul_sum, smul_smul]; congr 1; ring
  rw [← hrem_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, smul_sub, smul_sub, smul_sub, smul_sub,
    show (2 ^ d : ℝ)⁻¹ • ∑ _s : Fin d → Bool, heatExt F (t - h) x = heatExt F (t - h) x by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel₀ h2d, one_smul],
    hsum1, smul_zero, sub_zero, hsum2, show (2 ^ d : ℝ)⁻¹ • ∑ s : Fin d → Bool, (1 / 6 : ℝ) •
      heatExt (iterLineDir (δ s) 3 F) (t - h) x = 0 by
      rw [← Finset.smul_sum, hsum3, smul_zero, smul_zero], sub_zero]; abel

private lemma rademacher_time_bound {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {t h : ℝ} (_hh : 0 < h) (hht : h ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖heatExt F (t - h) x + h • heatExt (Laplacian.laplacian F) (t - h) x - heatExt F t x‖ ≤
      h * ∫ r in (t - h)..t, ‖heatExt (Laplacian.laplacian (Laplacian.laplacian F)) r x‖ := by
  have htr : 0 ≤ t - h := sub_nonneg.mpr hht; have hle_t : t - h ≤ t := by linarith
  let lapF := Laplacian.laplacian F; let lap2F := Laplacian.laplacian lapF
  have hsub1 : heatExt F (t - h) x + h • heatExt lapF (t - h) x - heatExt F t x =
      ∫ s in (t - h)..t, (heatExt lapF (t - h) x - heatExt lapF s x) := by
    rw [show heatExt F (t - h) x + h • heatExt lapF (t - h) x - heatExt F t x =
        h • heatExt lapF (t - h) x - (heatExt F t x - heatExt F (t - h) x) by abel,
      show h • heatExt lapF (t - h) x = ∫ _ in (t - h)..t, heatExt lapF (t - h) x by
        rw [intervalIntegral.integral_const, sub_sub_cancel],
      heatExt_sub_eq_integral_laplacian F htr hle_t x,
      ← intervalIntegral.integral_sub intervalIntegrable_const]
    exact ((continuousOn_heatExt_time lapF x).mono
      (by rw [Set.uIcc_of_le hle_t]; exact fun r hr ↦ htr.trans hr.1)).intervalIntegrable
  have hint_lhs : IntervalIntegrable (fun s ↦ ‖heatExt lapF (t - h) x - heatExt lapF s x‖)
      volume (t - h) t := (ContinuousOn.norm (continuousOn_const.sub
    ((continuousOn_heatExt_time lapF x).mono
      (by rw [Set.uIcc_of_le hle_t]; exact fun r hr ↦ htr.trans hr.1)))).intervalIntegrable
  rw [hsub1]; refine (intervalIntegral.norm_integral_le_integral_norm hle_t).trans
    ((intervalIntegral.integral_mono_on hle_t hint_lhs intervalIntegrable_const (fun s hs ↦ by
      rw [norm_sub_rev, heatExt_sub_eq_integral_laplacian lapF htr hs.1 x]
      exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (((continuousOn_heatExt_time lap2F x).mono
            (by rw [Set.uIcc_of_le hle_t]
                exact fun r hr ↦ htr.trans hr.1)).norm.intervalIntegrable)))).trans_eq
      (by rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]))

/-- Fourth-order spatial / second-order time cancellation for the Rademacher discrete step average:
for `1 ≤ p ≤ ∞`, there exists `C ≥ 0` such that for all `0 < h ≤ t`, the $L^p(\mathrm{d}x)$
norm of `(2^d)⁻¹ • ∑ s, heatExt F (t - h) (x + √(2h) • signVec s) - heatExt F t x`
is at most `C * h ^ 2`. -/
theorem heatExt_expected_step_error {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (F : 𝓢(EuclideanSpace ℝ (Fin d), H)) {p : ENNReal} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃t h : ℝ⦄, 0 < h → h ≤ t → eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
        (2 ^ d : ℝ)⁻¹ • ∑ s : Fin d → Bool,
          heatExt F (t - h) (x + Real.sqrt (2 * h) • signVec s) - heatExt F t x) p volume ≤
        ENNReal.ofReal (C * h ^ 2) := by
  let lap2F := Laplacian.laplacian (Laplacian.laplacian F)
  let C_inf : ℝ := (2 / 3 : ℝ) * ∑ α : Fin 4 → Fin d,
      (SchwartzMap.seminorm ℝ 0 0) (iterLineDeriv F α) + (SchwartzMap.seminorm ℝ 0 0) lap2F
  let C_fin : ℝ := (2 / 3 : ℝ) * ∑ α : Fin 4 → Fin d,
      (eLpNorm (iterLineDeriv F α) p volume).toReal + (eLpNorm lap2F p volume).toReal
  let C : ℝ := if p = ⊤ then C_inf else C_fin
  refine ⟨C, by dsimp only [C, C_inf, C_fin]; split_ifs <;> positivity, fun t h hh hht ↦ ?_⟩
  have htr : 0 ≤ t - h := sub_nonneg.mpr hht; have hle_t : t - h ≤ t := by linarith
  have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
  let I : (Fin d → Bool) → (Fin 4 → Fin d) → EuclideanSpace ℝ (Fin d) → H := fun s α x ↦
    ∫ τ in (0 : ℝ)..1, (1 - τ) ^ 3 •
      heatExt (iterLineDeriv F α) (t - h) (x + τ • (Real.sqrt (2 * h) • signVec s))
  let Rsp : EuclideanSpace ℝ (Fin d) → H := fun x ↦ ((1 / 6 : ℝ) * (2 ^ d : ℝ)⁻¹ * (2 * h) ^ 2) •
    ∑ s : Fin d → Bool, ∑ α : Fin 4 → Fin d, (∏ k : Fin 4, signCoord s (α k)) • I s α x
  let Rtm : EuclideanSpace ℝ (Fin d) → H := fun x ↦
    heatExt F (t - h) x + h • heatExt (Laplacian.laplacian F) (t - h) x - heatExt F t x
  have hsc : ∀ s (α : Fin 4 → Fin d), |∏ k : Fin 4, signCoord s (α k)| = 1 := fun s α ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun k _ ↦ by cases h : s (α k) <;> simp [signCoord, h])
  have hfun_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 ^ d : ℝ)⁻¹ • ∑ s : Fin d → Bool,
      heatExt F (t - h) (x + Real.sqrt (2 * h) • signVec s) - heatExt F t x) = Rsp + Rtm :=
    funext (fun x ↦ by rw [Pi.add_apply]; exact rademacher_step_identity F hh hht x)
  have hmeas_lhs : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 ^ d : ℝ)⁻¹ •
      ∑ s : Fin d → Bool, heatExt F (t - h) (x + Real.sqrt (2 * h) • signVec s) - heatExt F t x)
      volume := ((Finset.aestronglyMeasurable_fun_sum Finset.univ (fun s _ ↦
        ((continuous_heatExt F htr).comp (continuous_id.add
          continuous_const)).aestronglyMeasurable)).const_smul _).sub
      (continuous_heatExt F (htr.trans hle_t)).aestronglyMeasurable
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [show C = C_inf from ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl)),
      eLpNorm_exponent_top hmeas_lhs, hfun_eq]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun x ↦ ?_))
    have hsum_le : ∀ s α, ‖(∏ k : Fin 4, signCoord s (α k)) • I s α x‖ ≤
        (SchwartzMap.seminorm ℝ 0 0) (iterLineDeriv F α) := fun s α ↦ by
      rw [norm_smul, Real.norm_eq_abs, hsc s α, one_mul]; dsimp only [I]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun τ ↦ (1 - τ) ^ 3 •
          heatExt (iterLineDeriv F α) (t - h) (x + τ • (Real.sqrt (2 * h) • signVec s)))
        (C := (SchwartzMap.seminorm ℝ 0 0) (iterLineDeriv F α)) (fun τ hτ ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hτ
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hτ.2) 3)]
          exact (mul_le_mul (pow_le_one₀ (sub_nonneg.mpr hτ.2) (by linarith [hτ.1]))
            (norm_heatExt_le_seminorm (iterLineDeriv F α) (t - h) _) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _))
    have hsp_pt : ‖Rsp x‖ ≤ ((2 / 3 : ℝ) * ∑ α : Fin 4 → Fin d,
        (SchwartzMap.seminorm ℝ 0 0) (iterLineDeriv F α)) * h ^ 2 := by
      dsimp only [Rsp]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ ↦ hsum_le s α)))).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])))
        (by positivity)).trans_eq (by field_simp [h2d]; ring)
    have htm_pt : ‖Rtm x‖ ≤ (SchwartzMap.seminorm ℝ 0 0) lap2F * h ^ 2 := by
      refine (rademacher_time_bound F hh hht x).trans ?_
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - h) (b := t)
        (f := fun r ↦ ‖heatExt lap2F r x‖) (C := (SchwartzMap.seminorm ℝ 0 0) lap2F)
        (fun r _ ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using
          norm_heatExt_le_seminorm lap2F r x)
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hle_t (fun _ _ ↦ norm_nonneg _)),
        abs_of_nonneg (by linarith : 0 ≤ t - (t - h)), show t - (t - h) = h by ring] at hint_le
      nlinarith
    exact ((norm_add_le _ _).trans (add_le_add hsp_pt htm_pt)).trans_eq
      (by dsimp only [C_inf]; ring)
  · rw [show C = C_fin from ite_eq_right_iff.mpr (fun heq ↦ False.elim (hp_top heq)), hfun_eq]
    refine (eLpNorm_add_le hp).trans ?_
    have hsp_lp : eLpNorm Rsp p volume ≤ ENNReal.ofReal (((2 / 3 : ℝ) * ∑ α : Fin 4 → Fin d,
        (eLpNorm (iterLineDeriv F α) p volume).toReal) * h ^ 2) := by
      dsimp only [Rsp]; refine (eLpNorm_const_smul_le).trans ?_
      have hterm_lp : ∀ s α, eLpNorm (fun x ↦ (∏ k : Fin 4, signCoord s (α k)) • I s α x) p
          volume ≤ eLpNorm (iterLineDeriv F α) p volume := fun s α ↦ by
        refine (eLpNorm_const_smul_le).trans ?_
        rw [show ‖∏ k : Fin 4, signCoord s (α k)‖ₑ = 1 by
          rw [← ofReal_norm, Real.norm_eq_abs, hsc s α, ENNReal.ofReal_one], one_mul]
        simpa [I] using eLpNorm_intervalIntegral_le_finite zero_le_one
          (fun τ x ↦ (1 - τ) ^ 3 • heatExt (iterLineDeriv F α) (t - h)
            (x + τ • (Real.sqrt (2 * h) • signVec s)))
          (((continuous_const.sub continuous_fst).pow 3).continuousOn.smul
            ((continuousOn_heatExt (iterLineDeriv F α)).comp (continuous_const.prodMk
              (continuous_snd.add (continuous_fst.smul continuous_const))).continuousOn
              (fun _ _ ↦ ⟨htr, trivial⟩))) hp hp_top (fun τ hτ ↦ by
          refine (eLpNorm_const_smul_le).trans ?_
          have hpow1 : ‖(1 - τ) ^ 3‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hτ.2) 3)]
            exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (sub_nonneg.mpr hτ.2) (by linarith [hτ.1]))
          rw [show (fun x ↦ heatExt (iterLineDeriv F α) (t - h)
              (x + τ • (Real.sqrt (2 * h) • signVec s))) = heatExt (iterLineDeriv F α) (t - h) ∘
                fun x ↦ x + τ • (Real.sqrt (2 * h) • signVec s) from rfl,
            eLpNorm_comp_measurePreserving
              (continuous_heatExt (iterLineDeriv F α) htr).aestronglyMeasurable
              (measurePreserving_add_right volume _)]
          exact (mul_le_mul_of_nonneg_right hpow1 bot_le).trans
            ((one_mul _).trans_le (eLpNorm_heatExt_le _ hp htr)))
      refine (mul_le_mul_of_nonneg_left ((show eLpNorm (fun x ↦ ∑ s : Fin d → Bool,
          ∑ α : Fin 4 → Fin d, (∏ k : Fin 4, signCoord s (α k)) • I s α x) p volume ≤
          (2 ^ d : ℝ≥0∞) * ∑ α : Fin 4 → Fin d, eLpNorm (iterLineDeriv F α) p volume by
        rw [show (fun x ↦ ∑ s : Fin d → Bool, ∑ α : Fin 4 → Fin d,
            (∏ k : Fin 4, signCoord s (α k)) • I s α x) = ∑ s : Fin d → Bool,
            ∑ α : Fin 4 → Fin d, fun x ↦ (∏ k : Fin 4, signCoord s (α k)) • I s α x by
          ext x; simp only [Finset.sum_apply]]
        refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum (fun s _ ↦ (eLpNorm_sum_le hp).trans
          (Finset.sum_le_sum (fun α _ ↦ hterm_lp s α)))).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])))) bot_le).trans ?_
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      rw [show ∑ α : Fin 4 → Fin d, eLpNorm (iterLineDeriv F α) p volume = ENNReal.ofReal
          (∑ α : Fin 4 → Fin d, (eLpNorm (iterLineDeriv F α) p volume).toReal) by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl (fun α _ ↦
          (ENNReal.ofReal_toReal ((iterLineDeriv F α).memLp p hp0 volume).eLpNorm_lt_top.ne).symm),
        ← ofReal_norm, Real.norm_of_nonneg (by positivity),
        show (2 ^ d : ℝ≥0∞) = ENNReal.ofReal (2 ^ d : ℝ) by norm_cast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_; field_simp [h2d]; ring_nf; exact le_rfl
    have htm_lp : eLpNorm Rtm p volume ≤
        ENNReal.ofReal ((eLpNorm lap2F p volume).toReal * h ^ 2) := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hmono : eLpNorm Rtm p volume ≤
          eLpNorm (fun x ↦ h * ∫ r in (t - h)..t, ‖heatExt lap2F r x‖) p volume :=
        eLpNorm_mono (p := p) (((continuous_heatExt F htr).aestronglyMeasurable.add
          ((continuous_heatExt (Laplacian.laplacian F) htr).aestronglyMeasurable.const_smul h)).sub
          (continuous_heatExt F (htr.trans hle_t)).aestronglyMeasurable) (fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hh.le (intervalIntegral.integral_nonneg hle_t
            (fun _ _ ↦ norm_nonneg _)))]
          exact rademacher_time_bound F hh hht x)
      refine hmono.trans (((eLpNorm_const_smul_le (c := h) (f := fun x ↦
        ∫ r in (t - h)..t, ‖heatExt lap2F r x‖)).trans_eq (by rw [← ofReal_norm,
        Real.norm_of_nonneg hh.le])).trans ((mul_le_mul_of_nonneg_left
        (eLpNorm_intervalIntegral_le_finite hle_t (fun r x ↦ ‖heatExt lap2F r x‖)
          (continuous_norm.comp_continuousOn ((continuousOn_heatExt lap2F).mono
            (Set.prod_mono_left (fun r hr ↦ htr.trans hr.1)))) hp hp_top
          (fun r hr ↦ (eLpNorm_mono (continuous_heatExt lap2F
            (htr.trans hr.1)).norm.aestronglyMeasurable (fun x ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)])).trans
            (eLpNorm_heatExt_le lap2F hp (htr.trans hr.1)))) bot_le).trans_eq (by
        rw [show t - (t - h) = h by ring, ← ENNReal.ofReal_toReal
          (lap2F.memLp p hp0 volume).eLpNorm_lt_top.ne, ← ENNReal.ofReal_mul hh.le,
          ← ENNReal.ofReal_mul hh.le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; congr 1; ring)))
    refine (add_le_add hsp_lp htm_lp).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp only [C_fin]; ring
end PaperLib.HarmonicAnalysis
