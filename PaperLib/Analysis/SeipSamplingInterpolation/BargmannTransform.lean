module

public import PaperLib.Analysis.Gabor.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# The Canonical Bargmann Transform

This module constructs the canonical unitary Bargmann transform
`Complex.bargmannTransform : Lp ℂ 2 volume ≃ₗᵢ[ℂ] BargmannFockSpace (1 : ℝ)` and establishes its
integral representation, inversion formula, time-frequency / Weyl intertwining, and `Lᵖ → Fᵖ`
boundedness for `2 ≤ p ≤ ∞`:
1. **Scaled Hermite orthonormal basis (`scaledHermiteFunction`, `scaledHermiteHilbertBasis`)**:
   transports `TauCeti.hermiteHilbertBasis ℂ` by the unitary dilation `D_{√2}` to obtain the
   rescaled Hermite basis `h_n(x) = 2^{1/4} ψ_n(√2 x)` of `L²(ℝ, ℂ)` whose zeroth mode is the
   normalized Gaussian `(2 / π)^{1/4} exp (-x²)`.
2. **Bargmann kernel and integral operator (`bargmannKernel`, `bargmannIntegral`)**:
   defines `K_B(z, x) = (2 / π)^{1/4} exp (2 x z - x² - z² / 2)`, proves `K_B(z, ·) ∈ Lᵖ(ℝ)` for
   all nonzero `p : ℝ≥0∞` with exact `L¹` and `L²` norms, proves entireness of `bargmannIntegral f`
   for every `f ∈ Lᵖ(ℝ)` (`1 ≤ p ≤ ∞`), and evaluates
   `bargmannIntegral (scaledHermiteFunction n) z = z ^ n / √(n!)` by ladder integration by parts.
3. **Unitary Bargmann transform and inversion (`bargmannTransform`, `bargmannInverseIntegral`)**:
   constructs `bargmannTransform : Lp ℂ 2 volume ≃ₗᵢ[ℂ] BargmannFockSpace (1 : ℝ)` sending
   `scaledHermiteHilbertBasis n` to `fockMonomialBasis 1 n`, identifies its pointwise evaluation
   with `bargmannIntegral`, evaluates `bargmannTransform.symm (fockKernel 1 z)`, and proves the
   integral inversion formula for every `g ∈ BargmannFockSpace 1` with `g(z) exp (-|z|² / 2) ∈ L¹`.
4. **Weyl / time-frequency intertwining**: proves `B T_a = W_a B`, `B M_b = W_{-π i b} B`,
   `B (M_b T_a) = exp (π i a b) W_{a - π i b} B`, `B (T_a M_b) = exp (-π i a b) W_{a - π i b} B`,
   and the coherent-state image `B (M_b T_a h₀) = exp (π i a b) k̃_{a - π i b}`.
5. **Banach Bargmann–Fock spaces `Fᵖ` and Riesz–Thorin `Lᵖ → Fᵖ` (`2 ≤ p ≤ ∞`)**: defines
   `fockWeighted`, `MemBargmannFockLp`, and `fockLpNorm` matching Zhu's normalization, proves the
   `L∞ → F∞` bound with constant `(2π)^{1/4}`, and interpolates against the `L² → F²` isometry via
   `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top` to obtain boundedness `Lᵖ → Fᵖ` for all
   `2 ≤ p ≤ ∞`.

## Main declarations

- `Complex.scaledHermiteFunction`, `Complex.scaledHermiteFunction_zero`,
  `Complex.scaledHermiteHilbertBasis`, `Complex.coeFn_scaledHermiteHilbertBasis`
- `Complex.bargmannKernel`, `Complex.norm_bargmannKernel`, `Complex.bargmannKernel_memLp`,
  `Complex.integral_norm_bargmannKernel`, `Complex.integral_norm_bargmannKernel_sq`,
  `Complex.bargmannIntegral`, `Complex.differentiable_bargmannIntegral`,
  `Complex.bargmannIntegral_scaledHermiteFunction`
- `Complex.bargmannTransform`, `Complex.bargmannTransform_scaledHermiteHilbertBasis`,
  `Complex.bargmannTransform_apply`, `Complex.bargmannTransform_symm_fockKernel`,
  `Complex.bargmannInverseIntegral`,
  `Complex.coeFn_bargmannTransform_symm_eq_bargmannInverseIntegral`,
  `Complex.integrable_fockWeighted_fockMonomial`,
  `Complex.bargmannInverseIntegral_fockMonomial_ae_eq`
- `Complex.bargmannTransform_translateLp`, `Complex.bargmannTransform_modulateLp`,
  `Complex.bargmannTransform_timeFreqShiftLp`, `Complex.bargmannTransform_translateLp_modulateLp`,
  `Complex.bargmannTransform_timeFreqShiftLp_gauss`
- `Complex.fockWeighted`, `Complex.MemBargmannFockLp`, `Complex.fockLpNorm`,
  `Complex.norm_bargmannIntegral_mul_exp_le_of_memLp_top`,
  `Complex.eLpNorm_fockWeighted_bargmannIntegral_le`, `Complex.memBargmannFockLp_bargmannIntegral`,
  `Complex.fockLpNorm_bargmannIntegral_le`
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-- Positivity of the canonical Bargmann–Fock Gaussian scale parameter `α = 1`. -/
scoped instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Scaled Hermite Functions and Orthonormal Basis of `L²(ℝ, ℂ)` -/

private lemma rpow_quarter_eq_sqrt_sqrt {a : ℝ} (ha : 0 ≤ a) :
    a ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt a) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; norm_num

private lemma rpow_two_div_pi_quarter :
    (2 / π) ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt 2) / Real.sqrt (Real.sqrt π) := by
  rw [Real.div_rpow zero_le_two Real.pi_pos.le, rpow_quarter_eq_sqrt_sqrt zero_le_two,
    rpow_quarter_eq_sqrt_sqrt Real.pi_pos.le]

/-- Rescaled Hermite functions `h_n(x) = 2^{1/4} ψ_n(√2 x)` in `ℂ`, forming an orthonormal basis of
`L²(ℝ, ℂ)` whose zeroth mode is the normalized Gaussian `(2 / π)^{1/4} exp (-x²)`. -/
def scaledHermiteFunction (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt 2) * TauCeti.hermiteFunction n (Real.sqrt 2 * x) : ℝ) : ℂ)

/-- Definitional equation for `Complex.scaledHermiteFunction`. -/
theorem scaledHermiteFunction_def (n : ℕ) (x : ℝ) :
    scaledHermiteFunction n x =
      ((Real.sqrt (Real.sqrt 2) * TauCeti.hermiteFunction n (Real.sqrt 2 * x) : ℝ) : ℂ) := rfl

/-- The zeroth scaled Hermite function is the normalized Gaussian `(2 / π)^{1/4} exp (-x²)`. -/
@[simp, grind =] theorem scaledHermiteFunction_zero (x : ℝ) :
    scaledHermiteFunction 0 x =
      (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-(x : ℂ) ^ 2) := by
  rw [scaledHermiteFunction_def, TauCeti.hermiteFunction_zero, rpow_two_div_pi_quarter,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  rw [mul_pow, Real.sq_sqrt zero_le_two, show -(2 * x ^ 2 / 2) = -x ^ 2 by ring]; ring

/-- Parity of `scaledHermiteFunction`: `h_n(-x) = (-1)^n h_n(x)`. -/
@[simp] theorem scaledHermiteFunction_neg (n : ℕ) (x : ℝ) :
    scaledHermiteFunction n (-x) = (-1 : ℂ) ^ n * scaledHermiteFunction n x := by
  rw [scaledHermiteFunction_def, scaledHermiteFunction_def, mul_neg, TauCeti.hermiteFunction_neg]
  push_cast; ring

/-- Continuity of `Complex.scaledHermiteFunction n`. -/
@[fun_prop] theorem continuous_scaledHermiteFunction (n : ℕ) :
    Continuous (scaledHermiteFunction n) := by
  change Continuous fun x : ℝ ↦
    ((Real.sqrt (Real.sqrt 2) * TauCeti.hermiteFunction n (Real.sqrt 2 * x) : ℝ) : ℂ)
  exact Complex.continuous_ofReal.comp
    (continuous_const.mul
      ((TauCeti.continuous_hermiteFunction n).comp (continuous_const.mul continuous_id)))

/-- `scaledHermiteFunction n` is Lebesgue integrable on `ℝ`. -/
theorem integrable_scaledHermiteFunction (n : ℕ) :
    Integrable (scaledHermiteFunction n) (volume : Measure ℝ) :=
  (((TauCeti.integrable_hermiteFunction n).comp_mul_left'
    (Real.sqrt_pos.mpr zero_lt_two).ne').const_mul (Real.sqrt (Real.sqrt 2))).ofReal

/-- `scaledHermiteFunction n` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_scaledHermiteFunction (n : ℕ) :
    MemLp (scaledHermiteFunction n) 2 (volume : Measure ℝ) := by
  have h1 : MemLp (fun x : ℝ ↦ ((TauCeti.hermiteFunction n x : ℝ) : ℂ)) 2 volume :=
    (TauCeti.memLp_two_hermiteFunction n).ofReal (K := ℂ)
  refine (h1.unitaryDilate (Real.sqrt_pos.mpr zero_lt_two).ne').ae_eq (.of_forall fun x ↦ ?_)
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  simp only [scaledHermiteFunction_def, smul_eq_mul, Complex.real_smul, hfin,
    abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_eq_rpow, Complex.ofReal_mul]

/-- The scaled Hermite orthonormal `HilbertBasis` of `L²(ℝ, ℂ)`, obtained by transporting
`TauCeti.hermiteHilbertBasis ℂ` under the unitary dilation `D_{√2}`. -/
def scaledHermiteHilbertBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.ofRepr
    ((Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.sqrt 2) (Real.sqrt_pos.mpr zero_lt_two).ne').symm.trans
      (TauCeti.hermiteHilbertBasis ℂ).repr)

/-- Each basis vector `scaledHermiteHilbertBasis n` is the `D_{√2}`-image of the `n`-th Hermite
basis vector. -/
theorem scaledHermiteHilbertBasis_apply (n : ℕ) :
    scaledHermiteHilbertBasis n =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.sqrt 2) (Real.sqrt_pos.mpr zero_lt_two).ne'
        (TauCeti.hermiteHilbertBasis ℂ n) := by
  have h := scaledHermiteHilbertBasis.repr_self n
  simp only [scaledHermiteHilbertBasis, LinearIsometryEquiv.trans_apply] at h
  have h2 := congrArg (TauCeti.hermiteHilbertBasis ℂ).repr.symm h
  rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_symm_single] at h2
  exact (LinearIsometryEquiv.symm_apply_eq _).mp h2

/-- Almost-everywhere representative of `scaledHermiteHilbertBasis n`. -/
theorem coeFn_scaledHermiteHilbertBasis (n : ℕ) :
    (⇑(scaledHermiteHilbertBasis n) : ℝ → ℂ) =ᵐ[volume] scaledHermiteFunction n := by
  rw [scaledHermiteHilbertBasis_apply, TauCeti.coe_hermiteHilbertBasis]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (Real.sqrt 2) hs2
      (TauCeti.hermiteFunctionLp ℂ n),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hs2).ae_eq_comp
      (TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n)] with x h1 h2
  simp only [Function.comp_apply, RCLike.algebraMap_eq_ofReal, smul_eq_mul, Complex.real_smul,
    hfin, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_eq_rpow] at h1 h2
  rw [h1, h2, scaledHermiteFunction_def, Complex.ofReal_mul]
  rfl

/-- `scaledHermiteHilbertBasis n` equals `(memLp_two_scaledHermiteFunction n).toLp`. -/
theorem scaledHermiteHilbertBasis_eq_toLp (n : ℕ) :
    scaledHermiteHilbertBasis n =
      (memLp_two_scaledHermiteFunction n).toLp (scaledHermiteFunction n) :=
  Lp.ext ((coeFn_scaledHermiteHilbertBasis n).trans
    (memLp_two_scaledHermiteFunction n).coeFn_toLp.symm)

/-! ### 2. Bargmann Kernel, Integral Operator, and Hermite Evaluation -/

/-- The canonical Bargmann kernel `K_B(z, x) = (2 / π)^{1/4} exp (2 x z - x² - z² / 2)`. -/
def bargmannKernel (z : ℂ) (x : ℝ) : ℂ :=
  (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2)

/-- Definitional equation for `Complex.bargmannKernel`. -/
theorem bargmannKernel_def (z : ℂ) :
    bargmannKernel z = fun x : ℝ ↦
      (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2) := rfl

/-- Pointwise evaluation of `Complex.bargmannKernel`. -/
@[simp, grind =] theorem bargmannKernel_apply (z : ℂ) (x : ℝ) :
    bargmannKernel z x =
      (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2) := rfl

/-- Continuity of `x ↦ bargmannKernel z x`. -/
@[fun_prop] theorem continuous_bargmannKernel (z : ℂ) : Continuous (bargmannKernel z) := by
  change Continuous fun x : ℝ ↦
    (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2)
  fun_prop

/-- Exact pointwise modulus of the Bargmann kernel:
`‖K_B(z, x)‖ = (2 / π)^{1/4} exp (‖z‖² / 2) exp (-(x - Re z)²)`. -/
theorem norm_bargmannKernel (z : ℂ) (x : ℝ) :
    ‖bargmannKernel z x‖ =
      (2 / π) ^ ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(x - z.re) ^ 2) := by
  rw [bargmannKernel_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp, mul_assoc ((2 / π) ^ ((1 : ℝ) / 4)),
    ← Real.exp_add]
  congr 2
  have hre : (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2).re =
      2 * x * z.re - x ^ 2 - (z.re ^ 2 - z.im ^ 2) / 2 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, sq, Complex.div_ofNat_re]; ring
  rw [hre, Complex.sq_norm, normSq_apply]; ring

/-- For every nonzero `p : ℝ≥0∞` and `z : ℂ`, `bargmannKernel z` belongs to `Lᵖ(ℝ, ℂ)`. -/
theorem bargmannKernel_memLp (p : ℝ≥0∞) (hp0 : p ≠ 0) (z : ℂ) :
    MemLp (bargmannKernel z) p (volume : Measure ℝ) := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine memLp_top_of_bound (continuous_bargmannKernel z).aestronglyMeasurable
      ((2 / π) ^ ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2)) (.of_forall fun x ↦ ?_)
    rw [norm_bargmannKernel]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  refine (integrable_norm_rpow_iff (continuous_bargmannKernel z).aestronglyMeasurable
    hp0 hptop).mp ?_
  have hfun : (fun x : ℝ ↦ ‖bargmannKernel z x‖ ^ p.toReal) =
      fun x : ℝ ↦ ((2 / π) ^ ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2)) ^ p.toReal *
        Real.exp (-p.toReal * (x - z.re) ^ 2) := by
    ext x
    rw [norm_bargmannKernel, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  rw [hfun]
  exact ((integrable_exp_neg_mul_sq hp_pos).comp_sub_right z.re).const_mul _

/-- Exact `L¹` norm of `bargmannKernel z`: `∫ x, ‖K_B(z, x)‖ = (2π)^{1/4} exp (‖z‖² / 2)`. -/
theorem integral_norm_bargmannKernel (z : ℂ) :
    ∫ x : ℝ, ‖bargmannKernel z x‖ = (2 * π) ^ ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2) := by
  simp_rw [norm_bargmannKernel]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-x ^ 2)) z.re,
    show (fun x : ℝ ↦ Real.exp (-x ^ 2)) = fun x : ℝ ↦ Real.exp (-1 * x ^ 2) by
      ext x; simp only [neg_mul, one_mul],
    integral_gaussian, div_one, mul_right_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.div_rpow zero_le_two Real.pi_pos.le,
    Real.mul_rpow zero_le_two Real.pi_pos.le, div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]; norm_num

/-- Exact squared `L²` norm of `bargmannKernel z`: `∫ x, ‖K_B(z, x)‖² = exp (‖z‖²)`. -/
theorem integral_norm_bargmannKernel_sq (z : ℂ) :
    ∫ x : ℝ, ‖bargmannKernel z x‖ ^ 2 = Real.exp (‖z‖ ^ 2) := by
  have hfun : (fun x : ℝ ↦ ‖bargmannKernel z x‖ ^ 2) =
      fun x : ℝ ↦ (Real.sqrt (2 / π) * Real.exp (‖z‖ ^ 2)) * Real.exp (-2 * (x - z.re) ^ 2) := by
    ext x
    rw [norm_bargmannKernel, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      Nat.cast_ofNat, ← Real.rpow_natCast ((2 / π) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (1 : ℝ) / 4 * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show 2 * (‖z‖ ^ 2 / 2) = ‖z‖ ^ 2 by ring,
      show 2 * (-(x - z.re) ^ 2) = -2 * (x - z.re) ^ 2 by ring]
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) z.re,
    integral_gaussian, mul_right_comm, ← Real.sqrt_mul (by positivity),
    div_mul_div_cancel₀ Real.pi_pos.ne', div_self two_ne_zero, Real.sqrt_one, one_mul]

/-- Exact `L²` `eLpNorm` of `bargmannKernel z`:
`eLpNorm (K_B z) 2 volume = ofReal (exp (‖z‖² / 2))`. -/
theorem eLpNorm_bargmannKernel_two (z : ℂ) :
    eLpNorm (bargmannKernel z) 2 (volume : Measure ℝ) =
      ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / 2)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (continuous_bargmannKernel z).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hint : Integrable (fun x : ℝ ↦ ‖bargmannKernel z x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (continuous_bargmannKernel z).aestronglyMeasurable).mp
      (bargmannKernel_memLp 2 two_ne_zero z)
  have hl : ∫⁻ x : ℝ, ‖bargmannKernel z x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (‖z‖ ^ 2)) := by
    rw [← integral_norm_bargmannKernel_sq z,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  rw [hl, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2

/-- The conjugate Bargmann kernel `x ↦ conj (K_B(z, x))` belongs to `L²(ℝ, ℂ)`. -/
theorem bargmannKernel_conj_memLp (z : ℂ) :
    MemLp (fun x : ℝ ↦ conj (bargmannKernel z x)) 2 (volume : Measure ℝ) :=
  (bargmannKernel_memLp 2 two_ne_zero z).mono
    ((continuous_conj.comp (continuous_bargmannKernel z) : Continuous fun x : ℝ ↦
      conj (bargmannKernel z x)).aestronglyMeasurable)
    (.of_forall fun x ↦ by simp)

/-- The `L²(ℝ, ℂ)` class of the conjugate Bargmann kernel `x ↦ conj (K_B(z, x))`. -/
def bargmannKernelConjLp (z : ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (bargmannKernel_conj_memLp z).toLp (fun x : ℝ ↦ conj (bargmannKernel z x))

/-- Almost-everywhere representative of `Complex.bargmannKernelConjLp z`. -/
theorem coeFn_bargmannKernelConjLp (z : ℂ) :
    (⇑(bargmannKernelConjLp z) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ conj (bargmannKernel z x) :=
  (bargmannKernel_conj_memLp z).coeFn_toLp

/-- Norm of `bargmannKernelConjLp z`: `‖bargmannKernelConjLp z‖ = exp (‖z‖² / 2)`. -/
@[simp] theorem norm_bargmannKernelConjLp (z : ℂ) :
    ‖bargmannKernelConjLp z‖ = Real.exp (‖z‖ ^ 2 / 2) := by
  have hmc : AEStronglyMeasurable (fun x : ℝ ↦ conj (bargmannKernel z x)) volume :=
    (continuous_conj.comp (continuous_bargmannKernel z) : Continuous fun x : ℝ ↦
      conj (bargmannKernel z x)).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_bargmannKernelConjLp z),
    eLpNorm_congr_norm_ae hmc (continuous_bargmannKernel z).aestronglyMeasurable
      (.of_forall fun x ↦ by simp),
    eLpNorm_bargmannKernel_two, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The Bargmann integral operator `B f (z) = ∫ x, f x * K_B(z, x) dx`. -/
def bargmannIntegral (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, f x * bargmannKernel z x

/-- Definitional equation for `Complex.bargmannIntegral`. -/
theorem bargmannIntegral_def (f : ℝ → ℂ) :
    bargmannIntegral f = fun z : ℂ ↦ ∫ x : ℝ, f x * bargmannKernel z x := rfl

/-- Pointwise evaluation of `Complex.bargmannIntegral`. -/
@[simp, grind =] theorem bargmannIntegral_apply (f : ℝ → ℂ) (z : ℂ) :
    bargmannIntegral f z = ∫ x : ℝ, f x * bargmannKernel z x := rfl

/-- Almost-everywhere equal functions have identical Bargmann integrals. -/
theorem bargmannIntegral_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (z : ℂ) :
    bargmannIntegral f z = bargmannIntegral g z :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Integrability of `x ↦ f x * bargmannKernel z x` for any `f ∈ Lᵖ(ℝ)` with `1 ≤ p ≤ ∞`. -/
theorem integrable_mul_bargmannKernel_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) (z : ℂ) :
    Integrable (fun x : ℝ ↦ f x * bargmannKernel z x) (volume : Measure ℝ) := by
  have : ENNReal.HolderConjugate p p.conjExponent := ENNReal.HolderConjugate.conjExponent hp
  exact memLp_one_iff_integrable.mp <|
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 hf
      (bargmannKernel_memLp p.conjExponent (by simp [ENNReal.conjExponent]) z)

/-- Hölder bound on `‖bargmannIntegral f z‖ₑ` for `f ∈ Lᵖ(ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem enorm_bargmannIntegral_le_mul_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) (z : ℂ) :
    ‖bargmannIntegral f z‖ₑ ≤
      eLpNorm f p (volume : Measure ℝ) * eLpNorm (bargmannKernel z) p.conjExponent volume := by
  have : ENNReal.HolderConjugate p p.conjExponent := ENNReal.HolderConjugate.conjExponent hp
  have hmul : AEStronglyMeasurable (fun x : ℝ ↦ f x * bargmannKernel z x) volume :=
    hf.aestronglyMeasurable.mul (continuous_bargmannKernel z).aestronglyMeasurable
  calc ‖∫ x : ℝ, f x * bargmannKernel z x‖ₑ
      ≤ ∫⁻ x : ℝ, ‖f x * bargmannKernel z x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun x : ℝ ↦ ContinuousLinearMap.mul ℂ ℂ (f x) (bargmannKernel z x)) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm hmul).symm
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm f p volume *
          eLpNorm (bargmannKernel z) p.conjExponent volume :=
        eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℂ ℂ)
          hf.aestronglyMeasurable (continuous_bargmannKernel z).aestronglyMeasurable
    _ ≤ 1 * eLpNorm f p volume * eLpNorm (bargmannKernel z) p.conjExponent volume := by
        gcongr
        rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe]
        exact_mod_cast ContinuousLinearMap.opNorm_mul_le (𝕜 := ℂ) (R := ℂ)
    _ = eLpNorm f p volume * eLpNorm (bargmannKernel z) p.conjExponent volume := by rw [one_mul]

/-- Additivity of `bargmannIntegral` on `Lᵖ(ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem bargmannIntegral_add {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) (hg : MemLp g p (volume : Measure ℝ)) (z : ℂ) :
    bargmannIntegral (f + g) z = bargmannIntegral f z + bargmannIntegral g z := by
  simp only [bargmannIntegral_apply, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_bargmannKernel_of_memLp hp hf z)
    (integrable_mul_bargmannKernel_of_memLp hp hg z)

/-- Homogeneity of `bargmannIntegral` under complex scalar multiplication. -/
theorem bargmannIntegral_const_mul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    bargmannIntegral (fun x ↦ c * f x) z = c * bargmannIntegral f z := by
  simp only [bargmannIntegral_apply, mul_assoc, integral_const_mul]

private lemma memLp_abs_add_mul_exp_neg_half_sq (R : ℝ) (q : ℝ≥0∞) (hq0 : q ≠ 0) :
    MemLp (fun x : ℝ ↦ (2 * |x| + R) * Real.exp (-(x ^ 2 / 2))) q (volume : Measure ℝ) := by
  have hcont : Continuous fun x : ℝ ↦ (2 * |x| + R) * Real.exp (-(x ^ 2 / 2)) := by fun_prop
  have hbound : ∀ x : ℝ, ‖(2 * |x| + R) * Real.exp (-(x ^ 2 / 2))‖ ≤
      (2 + |R|) * Real.exp (-(1 / 4) * x ^ 2) := fun x ↦ by
    have h1 : |x| ≤ Real.exp (x ^ 2 / 4) :=
      (by nlinarith [sq_abs x, sq_nonneg (|x| - 2)] : |x| ≤ x ^ 2 / 4 + 1).trans
        (Real.add_one_le_exp _)
    have h2 : (1 : ℝ) ≤ Real.exp (x ^ 2 / 4) := Real.one_le_exp (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |2 * |x| + R| * Real.exp (-(x ^ 2 / 2))
        ≤ (2 * |x| + |R|) * Real.exp (-(x ^ 2 / 2)) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two, abs_abs])
      _ ≤ (2 * Real.exp (x ^ 2 / 4) + |R| * Real.exp (x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 2)) := by
          gcongr; exact le_mul_of_one_le_right (abs_nonneg R) h2
      _ = (2 + |R|) * Real.exp (-(1 / 4) * x ^ 2) := by
          rw [← add_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases eq_or_ne q ∞ with rfl | hqtop
  · exact memLp_top_of_bound hcont.aestronglyMeasurable (2 + |R|) (.of_forall fun x ↦
      (hbound x).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith))))
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  refine (integrable_norm_rpow_iff hcont.aestronglyMeasurable hq0 hqtop).mp ?_
  refine ((integrable_exp_neg_mul_sq (b := q.toReal / 4) (by positivity)).const_mul
    ((2 + |R|) ^ q.toReal)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖(2 * |x| + R) * Real.exp (-(x ^ 2 / 2))‖ ^ q.toReal
      ≤ ((2 + |R|) * Real.exp (-(1 / 4) * x ^ 2)) ^ q.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) (hbound x) hq_pos.le
    _ = (2 + |R|) ^ q.toReal * Real.exp (-(q.toReal / 4) * x ^ 2) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

/-- Complex differentiation under the integral sign for `bargmannIntegral f` (`f ∈ Lᵖ(ℝ)`,
`1 ≤ p ≤ ∞`): `(B f)'(z) = ∫ x, f x * (2 x - z) * K_B(z, x) dx`. -/
theorem hasDerivAt_bargmannIntegral {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) (z₀ : ℂ) :
    HasDerivAt (bargmannIntegral f)
      (∫ x : ℝ, f x * ((2 * (x : ℂ) - z₀) * bargmannKernel z₀ x)) z₀ := by
  have : ENNReal.HolderConjugate p p.conjExponent := ENNReal.HolderConjugate.conjExponent hp
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let c : ℝ := (2 / π) ^ ((1 : ℝ) / 4) * Real.exp (3 / 2 * R ^ 2)
  let bound : ℝ → ℝ := fun x ↦ ‖f x‖ * (c * ((2 * |x| + R) * Real.exp (-(x ^ 2 / 2))))
  have hbound_int : Integrable bound volume :=
    memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf.norm
      ((memLp_abs_add_mul_exp_neg_half_sq R p.conjExponent
        (by simp [ENNReal.conjExponent])).const_mul c)
  have hdiff : ∀ x : ℝ, ∀ z : ℂ,
      HasDerivAt (fun w : ℂ ↦ f x * bargmannKernel w x)
        (f x * ((2 * (x : ℂ) - z) * bargmannKernel z x)) z := fun x z ↦ by
    have he : HasDerivAt (fun w : ℂ ↦ 2 * (x : ℂ) * w - (x : ℂ) ^ 2 - w ^ 2 / 2)
        (2 * (x : ℂ) - z) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 2 * (x : ℂ) * w - (x : ℂ) ^ 2) (2 * (x : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 * (x : ℂ))).sub_const ((x : ℂ) ^ 2)
      have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
        simpa using (hasDerivAt_pow 2 z).div_const 2
      exact h1.sub h2
    have hk : HasDerivAt (fun w : ℂ ↦ bargmannKernel w x)
        ((2 * (x : ℂ) - z) * bargmannKernel z x) z := by
      refine (he.cexp.const_mul (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)).congr_deriv ?_
      rw [bargmannKernel_apply]; ring
    exact hk.const_mul (f x)
  have hle : ∀ x : ℝ, ∀ z ∈ Metric.ball z₀ 1,
      ‖f x * ((2 * (x : ℂ) - z) * bargmannKernel z x)‖ ≤ bound x := fun x z hz ↦ by
    have hzR : ‖z‖ ≤ R := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [norm_le_insert' z z₀]
    have hreR : z.re ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hR]; exact (Complex.abs_re_le_norm z).trans hzR)
    have hns : ‖z‖ ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hR]; exact hzR)
    have hxz : ‖2 * (x : ℂ) - z‖ ≤ 2 * |x| + R :=
      (norm_sub_le _ _).trans (by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hk_le : ‖bargmannKernel z x‖ ≤ c * Real.exp (-(x ^ 2 / 2)) := by
      rw [norm_bargmannKernel, mul_assoc ((2 / π) ^ ((1 : ℝ) / 4)), ← Real.exp_add]
      dsimp only [c]
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 2 * z.re)])) (by positivity)
    rw [norm_mul, norm_mul]; dsimp only [bound]
    calc ‖f x‖ * (‖2 * (x : ℂ) - z‖ * ‖bargmannKernel z x‖)
        ≤ ‖f x‖ * ((2 * |x| + R) * (c * Real.exp (-(x ^ 2 / 2)))) := by gcongr
      _ = ‖f x‖ * (c * ((2 * |x| + R) * Real.exp (-(x ^ 2 / 2)))) := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (.of_forall fun z ↦
      hf.aestronglyMeasurable.mul (continuous_bargmannKernel z).aestronglyMeasurable)
    (integrable_mul_bargmannKernel_of_memLp hp hf z₀)
    (hf.aestronglyMeasurable.mul ((by fun_prop : Continuous fun x : ℝ ↦
      (2 * (x : ℂ) - z₀) * bargmannKernel z₀ x).aestronglyMeasurable))
    (.of_forall hle) hbound_int (.of_forall fun x z _ ↦ hdiff x z)).2

/-- For every `f ∈ Lᵖ(ℝ)` (`1 ≤ p ≤ ∞`), `bargmannIntegral f` is an entire function on `ℂ`. -/
theorem differentiable_bargmannIntegral {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) : Differentiable ℂ (bargmannIntegral f) :=
  fun z ↦ (hasDerivAt_bargmannIntegral hp hf z).differentiableAt

private lemma hasDerivAt_scaledHermiteFunction_mul_bargmannKernel (n : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ scaledHermiteFunction n t * bargmannKernel z t)
      ((2 * z * scaledHermiteFunction n x -
        2 * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * scaledHermiteFunction (n + 1) x) *
          bargmannKernel z x) x := by
  have hh_real : HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (Real.sqrt 2) * TauCeti.hermiteFunction n (Real.sqrt 2 * t))
      (Real.sqrt (Real.sqrt 2) * (deriv (TauCeti.hermiteFunction n) (Real.sqrt 2 * x) *
        Real.sqrt 2)) x := by
    have hψ := (TauCeti.hasDerivAt_hermiteFunction n (Real.sqrt 2 * x)).comp x
      ((hasDerivAt_id x).const_mul (Real.sqrt 2))
    simpa [TauCeti.deriv_hermiteFunction, Function.comp_def, mul_one] using
      hψ.const_mul (Real.sqrt (Real.sqrt 2))
  have hk_exp : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2)
      (2 * z - 2 * (x : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) * z) (2 * z) x := by
      have h0 : HasDerivAt (fun t : ℝ ↦ (2 * z) * (t : ℂ)) (2 * z) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * z)
      exact h0.congr_of_eventuallyEq (.of_forall fun t ↦ by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal
    exact (h1.sub h2).sub_const (z ^ 2 / 2)
  have hk : HasDerivAt (bargmannKernel z) ((2 * z - 2 * (x : ℂ)) * bargmannKernel z x) x := by
    refine (hk_exp.cexp.const_mul (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)).congr_deriv ?_
    rw [bargmannKernel_apply]; ring
  have hreal : 2 * x * (Real.sqrt (Real.sqrt 2) * TauCeti.hermiteFunction n (Real.sqrt 2 * x)) -
      Real.sqrt (Real.sqrt 2) * (deriv (TauCeti.hermiteFunction n) (Real.sqrt 2 * x) *
        Real.sqrt 2) =
      2 * Real.sqrt ((n : ℝ) + 1) *
        (Real.sqrt (Real.sqrt 2) * TauCeti.hermiteFunction (n + 1) (Real.sqrt 2 * x)) := by
    have hcr := TauCeti.mul_sub_deriv_hermiteFunction n (Real.sqrt 2 * x)
    rw [Real.sqrt_mul zero_le_two] at hcr
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    linear_combination Real.sqrt (Real.sqrt 2) * Real.sqrt 2 * hcr
      - Real.sqrt (Real.sqrt 2) * x * TauCeti.hermiteFunction n (Real.sqrt 2 * x) * hsq2
      + Real.sqrt (Real.sqrt 2) * Real.sqrt ((n : ℝ) + 1) *
          TauCeti.hermiteFunction (n + 1) (Real.sqrt 2 * x) * hsq2
  have hC : 2 * (x : ℂ) * scaledHermiteFunction n x -
      (((Real.sqrt (Real.sqrt 2) * (deriv (TauCeti.hermiteFunction n) (Real.sqrt 2 * x) *
        Real.sqrt 2) : ℝ) : ℂ)) =
      2 * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * scaledHermiteFunction (n + 1) x := by
    simp only [scaledHermiteFunction_def]; exact_mod_cast hreal
  exact (hh_real.ofReal_comp.mul hk).congr_deriv (by
    simp only [scaledHermiteFunction_def] at hC ⊢
    linear_combination -hC * bargmannKernel z x)

/-- Exact Bargmann evaluation on scaled Hermite functions:
`B h_n (z) = z ^ n / √(n!)` for every `n : ℕ` and `z : ℂ`. -/
theorem bargmannIntegral_scaledHermiteFunction (n : ℕ) (z : ℂ) :
    bargmannIntegral (scaledHermiteFunction n) z =
      z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    simp only [bargmannIntegral_apply, scaledHermiteFunction_zero, bargmannKernel_apply,
      pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one]
    have hfun : (fun x : ℝ ↦
        (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-(x : ℂ) ^ 2) *
          ((((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2))) =
        fun x : ℝ ↦ ((Real.sqrt (2 / π) : ℝ) : ℂ) *
          Complex.exp ((-2 : ℂ) * (x : ℂ) ^ 2 + (2 * z) * (x : ℂ) + (-z ^ 2 / 2)) := by
      ext x
      have hsq : ((2 / π) ^ ((1 : ℝ) / 4)) * ((2 / π) ^ ((1 : ℝ) / 4)) = Real.sqrt (2 / π) := by
        rw [← Real.rpow_add (by positivity), show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
      calc _ = ((((2 / π) ^ ((1 : ℝ) / 4) * (2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)) *
              (Complex.exp (-(x : ℂ) ^ 2) *
                Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2)) := by push_cast; ring
        _ = _ := by rw [hsq, ← Complex.exp_add]; congr 2; ring
    rw [hfun, integral_const_mul, integral_cexp_quadratic (by norm_num : (-2 : ℂ).re < 0)]
    have hexp0 : -z ^ 2 / 2 - (2 * z) ^ 2 / (4 * (-2 : ℂ)) = 0 := by ring
    have hhalf : (1 : ℂ) / 2 = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp0, Complex.exp_zero, mul_one, neg_neg, hhalf,
      show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ Real.pi_pos.ne', div_self two_ne_zero,
      Real.sqrt_one, Complex.ofReal_one]
  | succ n ih =>
    have hint_n := integrable_mul_bargmannKernel_of_memLp one_le_two
      (memLp_two_scaledHermiteFunction n) z
    have hint_succ := integrable_mul_bargmannKernel_of_memLp one_le_two
      (memLp_two_scaledHermiteFunction (n + 1)) z
    have hdecomp : (fun x : ℝ ↦ (2 * z * scaledHermiteFunction n x -
          2 * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * scaledHermiteFunction (n + 1) x) *
            bargmannKernel z x) =
        fun x : ℝ ↦ (2 * z) * (scaledHermiteFunction n x * bargmannKernel z x) -
          (2 * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) *
            (scaledHermiteFunction (n + 1) x * bargmannKernel z x) := by ext x; ring
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_scaledHermiteFunction_mul_bargmannKernel n z)
      (by rw [hdecomp]; exact (hint_n.const_mul _).sub (hint_succ.const_mul _)) hint_n
    rw [hdecomp, integral_sub (hint_n.const_mul _) (hint_succ.const_mul _),
      integral_const_mul, integral_const_mul, sub_eq_zero] at hzero
    have hs1 : ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfac : Real.sqrt (((n + 1).factorial : ℝ)) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]; push_cast; rfl
    have hstep : bargmannIntegral (scaledHermiteFunction (n + 1)) z =
        z * bargmannIntegral (scaledHermiteFunction n) z / ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs1)
      simp only [bargmannIntegral_apply]
      rw [← hzero]; field_simp [hs1]
    rw [hstep, ih, hfac, Complex.ofReal_mul, pow_succ]; ring

/-! ### 3. The Unitary Bargmann Transform and Inversion Formula -/

/-- The canonical unitary Bargmann transform
`B : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] BargmannFockSpace (1 : ℝ)`, defined as the unique unitary equivalence
mapping `scaledHermiteHilbertBasis` to `fockMonomialBasis 1`. -/
def bargmannTransform :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] BargmannFockSpace (1 : ℝ) :=
  scaledHermiteHilbertBasis.repr.trans (fockMonomialBasis (1 : ℝ)).repr.symm

/-- `bargmannTransform` sends the `n`-th scaled Hermite basis vector to `fockMonomialBasis 1 n`. -/
@[simp] theorem bargmannTransform_scaledHermiteHilbertBasis (n : ℕ) :
    bargmannTransform (scaledHermiteHilbertBasis n) = fockMonomialBasis (1 : ℝ) n := by
  simp [bargmannTransform, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]

/-- `bargmannTransform` sends `scaledHermiteHilbertBasis n` to `fockMonomial 1 n`. -/
theorem bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial (n : ℕ) :
    bargmannTransform (scaledHermiteHilbertBasis n) = fockMonomial (1 : ℝ) n := by
  rw [bargmannTransform_scaledHermiteHilbertBasis, coe_fockMonomialBasis]

/-- `bargmannTransform.symm` sends `fockMonomial 1 n` to `scaledHermiteHilbertBasis n`. -/
@[simp] theorem bargmannTransform_symm_fockMonomial (n : ℕ) :
    bargmannTransform.symm (fockMonomial (1 : ℝ) n) = scaledHermiteHilbertBasis n := by
  apply bargmannTransform.injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial]

/-- The inverse Bargmann transform maps `fockKernel 1 z` to `bargmannKernelConjLp z`. -/
@[simp] theorem bargmannTransform_symm_fockKernel (z : ℂ) :
    bargmannTransform.symm (fockKernel (1 : ℝ) z) = bargmannKernelConjLp z := by
  refine scaledHermiteHilbertBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  simp only [HilbertBasis.repr_apply_apply]
  have hlhs : ⟪scaledHermiteHilbertBasis n, bargmannTransform.symm (fockKernel (1 : ℝ) z)⟫_ℂ =
      conj (z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
    rw [← bargmannTransform.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial, ← inner_conj_symm,
      inner_fockKernel_left, fockMonomial_apply, one_pow, one_div, Real.sqrt_inv,
      Complex.ofReal_inv, inv_mul_eq_div]
  have hrhs : ⟪scaledHermiteHilbertBasis n, bargmannKernelConjLp z⟫_ℂ =
      conj (z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
    rw [← inner_conj_symm, L2.inner_def,
      show (∫ x : ℝ, ⟪(bargmannKernelConjLp z : ℝ → ℂ) x,
          (scaledHermiteHilbertBasis n : ℝ → ℂ) x⟫_ℂ) =
          bargmannIntegral (scaledHermiteFunction n) z from integral_congr_ae (by
        filter_upwards [coeFn_bargmannKernelConjLp z, coeFn_scaledHermiteHilbertBasis n]
          with x hk hh
        rw [hk, hh, RCLike.inner_apply, RCLike.conj_conj]),
      bargmannIntegral_scaledHermiteFunction]
  rw [hlhs, hrhs]

/-- `bargmannTransform` maps `bargmannKernelConjLp z` to `fockKernel 1 z`. -/
@[simp] theorem bargmannTransform_bargmannKernelConjLp (z : ℂ) :
    bargmannTransform (bargmannKernelConjLp z) = fockKernel (1 : ℝ) z := by
  rw [← bargmannTransform_symm_fockKernel z, LinearIsometryEquiv.apply_symm_apply]

/-- Pointwise integral formula for `Complex.bargmannTransform`:
for every `f : Lp ℂ 2 volume` and `z : ℂ`,
`(bargmannTransform f) z = ∫ x, f x * K_B(z, x) dx`. -/
theorem bargmannTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    (bargmannTransform f : ℂ → ℂ) z = ∫ x : ℝ, (f : ℝ → ℂ) x * bargmannKernel z x := by
  rw [← inner_fockKernel_left z (bargmannTransform f),
    ← bargmannTransform.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    bargmannTransform_symm_fockKernel, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bargmannKernelConjLp z] with x hk
  rw [hk, RCLike.inner_apply, RCLike.conj_conj]

/-- Pointwise integral formula for `bargmannTransform` in terms of `bargmannIntegral`. -/
theorem bargmannTransform_apply_eq_bargmannIntegral (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    (bargmannTransform f : ℂ → ℂ) z = bargmannIntegral (f : ℝ → ℂ) z :=
  bargmannTransform_apply f z

/-- Pointwise evaluation of `bargmannTransform (hf.toLp f)` agrees with `bargmannIntegral f`. -/
theorem bargmannTransform_toLp_apply {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ)) (z : ℂ) :
    (bargmannTransform (hf.toLp f) : ℂ → ℂ) z = bargmannIntegral f z :=
  (bargmannTransform_apply_eq_bargmannIntegral (hf.toLp f) z).trans
    (bargmannIntegral_congr_ae hf.coeFn_toLp z)

/-- The Bargmann transform maps the normalized Gaussian `scaledHermiteHilbertBasis 0` to `1`. -/
theorem bargmannTransform_scaledHermiteHilbertBasis_zero_apply (z : ℂ) :
    bargmannTransform (scaledHermiteHilbertBasis 0) z = 1 := by
  rw [bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial, fockMonomial_apply]; simp

/-- The inverse Bargmann integral operator
`B⁻¹ g (x) = ∫ z, g z * conj (K_B(z, x)) dμ₁(z)`. -/
def bargmannInverseIntegral (g : ℂ → ℂ) (x : ℝ) : ℂ :=
  ∫ z : ℂ, g z * conj (bargmannKernel z x) ∂gaussianPlanarMeasure 1

/-- Definitional equation for `Complex.bargmannInverseIntegral`. -/
theorem bargmannInverseIntegral_def (g : ℂ → ℂ) :
    bargmannInverseIntegral g =
      fun x : ℝ ↦ ∫ z : ℂ, g z * conj (bargmannKernel z x) ∂gaussianPlanarMeasure 1 := rfl

/-- Pointwise evaluation of `Complex.bargmannInverseIntegral`. -/
@[simp, grind =] theorem bargmannInverseIntegral_apply (g : ℂ → ℂ) (x : ℝ) :
    bargmannInverseIntegral g x =
      ∫ z : ℂ, g z * conj (bargmannKernel z x) ∂gaussianPlanarMeasure 1 := rfl

private lemma exp_neg_one_mul_sq_mul_half (r : ℝ) :
    Real.exp (-1 * r) * Real.exp (r / 2) = Real.exp (-(r / 2)) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Integrability of the inverse Bargmann integrand for every `g` with
`z ↦ g z * exp (-‖z‖² / 2)` integrable on `ℂ`. -/
theorem integrable_mul_conj_bargmannKernel {g : ℂ → ℂ}
    (hg : Integrable (fun z : ℂ ↦ g z * Real.exp (-(‖z‖ ^ 2 / 2))) (volume : Measure ℂ)) (x : ℝ) :
    Integrable (fun z : ℂ ↦ g z * conj (bargmannKernel z x)) (gaussianPlanarMeasure 1) := by
  rw [integrable_gaussianPlanarMeasure_iff zero_le_one]
  have hK : Continuous fun z : ℂ ↦ bargmannKernel z x := by
    change Continuous fun z : ℂ ↦
      (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2)
    fun_prop
  refine (hg.norm.const_mul ((1 / π) * (2 / π) ^ ((1 : ℝ) / 4))).mono' ?_ (.of_forall fun z ↦ ?_)
  · have hmul_meas : AEStronglyMeasurable
        (fun z : ℂ ↦ (g z * Real.exp (-(‖z‖ ^ 2 / 2))) *
          ((((1 / π) * Real.exp (-1 * ‖z‖ ^ 2) : ℝ) : ℂ) *
            (conj (bargmannKernel z x) * Real.exp (‖z‖ ^ 2 / 2)))) volume :=
      hg.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : ℂ ↦
        ((((1 / π) * Real.exp (-1 * ‖z‖ ^ 2) : ℝ) : ℂ) *
          (conj (bargmannKernel z x) * Real.exp (‖z‖ ^ 2 / 2)))).aestronglyMeasurable
    refine hmul_meas.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_exp]
    have hcancel : Complex.exp ((-(‖z‖ ^ 2 / 2) : ℝ) : ℂ) * Complex.exp ((‖z‖ ^ 2 / 2 : ℝ) : ℂ) =
        1 := by rw [← Complex.exp_add]; simp
    linear_combination
      (((1 / π) * Real.exp (-1 * ‖z‖ ^ 2) : ℝ) : ℂ) * (g z * conj (bargmannKernel z x)) * hcancel
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, RCLike.norm_conj,
      norm_bargmannKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc (1 / π) * Real.exp (-1 * ‖z‖ ^ 2) *
          (‖g z‖ * ((2 / π) ^ ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(x - z.re) ^ 2)))
        = (1 / π) * (2 / π) ^ ((1 : ℝ) / 4) * (‖g z‖ * Real.exp (-(‖z‖ ^ 2 / 2))) *
            Real.exp (-(x - z.re) ^ 2) := by rw [← exp_neg_one_mul_sq_mul_half]; ring
      _ ≤ (1 / π) * (2 / π) ^ ((1 : ℝ) / 4) * (‖g z‖ * Real.exp (-(‖z‖ ^ 2 / 2))) :=
          mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Almost-everywhere inversion integral formula for `bargmannTransform.symm`:
if `g ∈ BargmannFockSpace 1` satisfies `z ↦ g z * exp (-‖z‖² / 2) ∈ L¹(ℂ, volume)`, then
`(bargmannTransform.symm g) x = ∫ z, g z * conj (K_B(z, x)) dμ₁(z)` for a.e. `x : ℝ`. -/
theorem coeFn_bargmannTransform_symm_eq_bargmannInverseIntegral (g : BargmannFockSpace (1 : ℝ))
    (hg : Integrable (fun z : ℂ ↦ (g : ℂ → ℂ) z * Real.exp (-(‖z‖ ^ 2 / 2))) (volume : Measure ℂ)) :
    (⇑(bargmannTransform.symm g) : ℝ → ℂ) =ᵐ[volume] bargmannInverseIntegral (g : ℂ → ℂ) := by
  have hmeas_g : Continuous (g : ℂ → ℂ) := g.continuous
  have hmeas_K : Continuous fun p : ℝ × ℂ ↦ bargmannKernel p.2 p.1 := by
    change Continuous fun p : ℝ × ℂ ↦
      (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (2 * (p.1 : ℂ) * p.2 - (p.1 : ℂ) ^ 2 - p.2 ^ 2 / 2)
    fun_prop
  have hF_int : ∀ (s : Set ℝ), MeasurableSet s → volume s < ∞ →
      Integrable (Function.uncurry fun (x : ℝ) (z : ℂ) ↦
        s.indicator (fun _ ↦ (1 : ℂ)) x * ((g : ℂ → ℂ) z * conj (bargmannKernel z x)))
        ((volume : Measure ℝ).prod (gaussianPlanarMeasure 1)) := fun s hs hs_fin ↦ by
    have hprod_meas : Measurable (Function.uncurry fun (x : ℝ) (z : ℂ) ↦
        s.indicator (fun _ ↦ (1 : ℂ)) x * ((g : ℂ → ℂ) z * conj (bargmannKernel z x))) :=
      ((measurable_const.indicator hs).comp measurable_fst).mul
        (((hmeas_g.comp continuous_snd).mul (continuous_conj.comp hmeas_K)).measurable)
    rw [integrable_prod_iff' hprod_meas.aestronglyMeasurable]
    have hind_mem : MemLp (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
      memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hs_fin.ne)
    refine ⟨.of_forall fun z ↦ ?_, ?_⟩
    · refine ((integrable_mul_bargmannKernel_of_memLp one_le_two hind_mem z).norm.const_mul
          ‖(g : ℂ → ℂ) z‖).mono'
        (hprod_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul]; ring_nf; rfl
    · have hint_z : Integrable (fun z : ℂ ↦ ‖(g : ℂ → ℂ) z‖ * Real.exp (‖z‖ ^ 2 / 2))
          (gaussianPlanarMeasure 1) := by
        rw [integrable_gaussianPlanarMeasure_iff zero_le_one]
        refine (hg.norm.const_mul (1 / π)).congr (.of_forall fun z ↦ ?_)
        dsimp only [smul_eq_mul]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← exp_neg_one_mul_sq_mul_half]; ring
      refine (hint_z.const_mul (eLpNorm (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 volume).toReal).mono'
        hprod_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcs : ∫ x : ℝ, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ * ‖bargmannKernel z x‖ ≤
          (eLpNorm (s.indicator (fun _ ↦ (1 : ℂ))) 2 volume).toReal * Real.exp (‖z‖ ^ 2 / 2) := by
        have h3 : ‖∫ x : ℝ, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ * ‖bargmannKernel z x‖‖ₑ ≤
            eLpNorm (s.indicator (fun _ ↦ (1 : ℂ))) 2 volume *
              ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / 2)) := by
          have hm : AEStronglyMeasurable (fun x : ℝ ↦ ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ *
              ‖bargmannKernel z x‖) volume :=
            hind_mem.norm.aestronglyMeasurable.mul
              (continuous_bargmannKernel z).norm.aestronglyMeasurable
          refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
          rw [← eLpNorm_one_eq_lintegral_eNorm hm]
          refine (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
            (ContinuousLinearMap.mul ℝ ℝ)
            hind_mem.norm.aestronglyMeasurable
            (continuous_bargmannKernel z).norm.aestronglyMeasurable).trans ?_
          rw [eLpNorm_norm _ hind_mem.aestronglyMeasurable,
            eLpNorm_norm _ (continuous_bargmannKernel z).aestronglyMeasurable,
            eLpNorm_bargmannKernel_two z]
          calc _ ≤ 1 * eLpNorm (s.indicator (fun _ ↦ (1 : ℂ))) 2 volume *
                ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / 2)) := by
                gcongr; rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe]
                exact_mod_cast ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ)
            _ = _ := by rw [one_mul]
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hind_mem.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top) h3
        rwa [toReal_eNorm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
      have heq : (fun x : ℝ ↦ ‖Function.uncurry (fun (x : ℝ) (z : ℂ) ↦
            s.indicator (fun _ ↦ (1 : ℂ)) x *
              ((g : ℂ → ℂ) z * conj (bargmannKernel z x))) (x, z)‖) =
          fun x : ℝ ↦ ‖(g : ℂ → ℂ) z‖ *
            (‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ * ‖bargmannKernel z x‖) := by
        ext x; dsimp only [Function.uncurry]; simp only [norm_mul, RCLike.norm_conj]; ring
      rw [heq, integral_const_mul]
      calc ‖(g : ℂ → ℂ) z‖ * ∫ x : ℝ, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ * ‖bargmannKernel z x‖
          ≤ ‖(g : ℂ → ℂ) z‖ * ((eLpNorm (s.indicator (fun _ ↦ (1 : ℂ))) 2 volume).toReal *
              Real.exp (‖z‖ ^ 2 / 2)) := mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
        _ = _ := by ring
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs_fin ↦ by
      have : IsFiniteMeasure ((volume : Measure ℝ).restrict s) :=
        isFiniteMeasure_restrict.mpr hs_fin.ne
      exact memLp_one_iff_integrable.mp
        (((Lp.memLp (bargmannTransform.symm g)).restrict s).mono_exponent one_le_two))
    (fun s hs hs_fin ↦ by
      rw [← integrable_indicator_iff hs]
      refine (hF_int s hs hs_fin).integral_prod_left.congr (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s <;> simp [hx, bargmannInverseIntegral_apply])
    fun s hs hs_fin ↦ ?_
  let φ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs hs_fin.ne (1 : ℂ)
  have hφ_ae : (⇑φ : ℝ → ℂ) =ᵐ[volume] s.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  have hlhs : ∫ x in s, (bargmannTransform.symm g : ℝ → ℂ) x = ⟪φ, bargmannTransform.symm g⟫_ℂ := by
    rw [L2.inner_def, ← integral_indicator hs]
    refine integral_congr_ae (hφ_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, RCLike.inner_apply]; by_cases hxs : x ∈ s <;> simp [hxs]
  have hrhs : ∫ x in s, bargmannInverseIntegral (g : ℂ → ℂ) x = ⟪bargmannTransform φ, g⟫_ℂ := by
    rw [← integral_indicator hs,
      show (∫ x : ℝ, s.indicator (bargmannInverseIntegral (g : ℂ → ℂ)) x) =
        ∫ x : ℝ, ∫ z : ℂ, s.indicator (fun _ ↦ (1 : ℂ)) x *
          ((g : ℂ → ℂ) z * conj (bargmannKernel z x)) ∂gaussianPlanarMeasure 1 from
        integral_congr_ae (.of_forall fun x ↦ by
          by_cases hxs : x ∈ s <;> simp [hxs, bargmannInverseIntegral_apply]),
      integral_integral_swap (hF_int s hs hs_fin), BargmannFockSpace.inner_eq_integral]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hBφ : (bargmannTransform φ : ℂ → ℂ) z =
        ∫ x : ℝ, s.indicator (fun _ ↦ (1 : ℂ)) x * bargmannKernel z x :=
      (bargmannTransform_apply φ z).trans
        (integral_congr_ae (hφ_ae.mono fun _ hx ↦ by dsimp only; rw [hx]))
    have hconj : conj (∫ x : ℝ, s.indicator (fun _ ↦ (1 : ℂ)) x * bargmannKernel z x) =
        ∫ x : ℝ, s.indicator (fun _ ↦ (1 : ℂ)) x * conj (bargmannKernel z x) := by
      rw [← integral_conj]
      exact integral_congr_ae (.of_forall fun x ↦ by by_cases hxs : x ∈ s <;> simp [hxs])
    dsimp only; rw [hBφ, hconj, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [hlhs, hrhs, ← bargmannTransform.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- Almost-everywhere evaluation of `bargmannTransform.symm (fockKernel 1 w)`. -/
theorem coeFn_bargmannTransform_symm_fockKernel (w : ℂ) :
    (⇑(bargmannTransform.symm (fockKernel (1 : ℝ) w)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ conj (bargmannKernel w x) := by
  rw [bargmannTransform_symm_fockKernel]; exact coeFn_bargmannKernelConjLp w

/-- Every monomial basis element `fockMonomial 1 n` satisfies the `L¹` hypothesis of
`coeFn_bargmannTransform_symm_eq_bargmannInverseIntegral`. -/
theorem integrable_fockWeighted_fockMonomial (n : ℕ) :
    Integrable (fun z : ℂ ↦ (fockMonomial (1 : ℝ) n : ℂ → ℂ) z * Real.exp (-(‖z‖ ^ 2 / 2)))
      (volume : Measure ℂ) := by
  have hint : Integrable (fun z : ℂ ↦ ((1 / 2) / π) * Real.exp (-(1 / 2) * ‖z‖ ^ 2) * ‖z‖ ^ n)
      volume := by
    simpa [smul_eq_mul, mul_assoc] using
      (integrable_gaussianPlanarMeasure_iff (α := 1 / 2) (by positivity)).mp
        (integrable_norm_pow_gaussianPlanarMeasure (α := 1 / 2) (by positivity) n)
  have hc : Continuous fun z : ℂ ↦
      (fockMonomial (1 : ℝ) n : ℂ → ℂ) z * Real.exp (-(‖z‖ ^ 2 / 2)) :=
    (fockMonomial (1 : ℝ) n).continuous.mul (by fun_prop)
  refine (hint.const_mul (Real.sqrt (1 / (n.factorial : ℝ)) / ((1 / 2) / π))).mono'
    hc.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [fockMonomial_apply, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_pow, show -(‖z‖ ^ 2 / 2) = -(1 / 2) * ‖z‖ ^ 2 by
      ring]
  have hpi : (1 / 2 : ℝ) / π ≠ 0 := by positivity
  field_simp [hpi]; exact le_rfl

/-- Integral inversion identity on Fock monomials: `bargmannInverseIntegral (fockMonomial 1 n)`
agrees a.e. with `scaledHermiteFunction n`. -/
theorem bargmannInverseIntegral_fockMonomial_ae_eq (n : ℕ) :
    bargmannInverseIntegral (fockMonomial (1 : ℝ) n : ℂ → ℂ) =ᵐ[volume]
      scaledHermiteFunction n := by
  refine (coeFn_bargmannTransform_symm_eq_bargmannInverseIntegral (fockMonomial (1 : ℝ) n)
    (integrable_fockWeighted_fockMonomial n)).symm.trans ?_
  rw [bargmannTransform_symm_fockMonomial]
  exact coeFn_scaledHermiteHilbertBasis n

/-! ### 4. Weyl / Time-Frequency Intertwining -/

/-- Bargmann intertwining of `L²` translation with real Weyl translation:
`B (T_a f) = W_a (B f)`. -/
theorem bargmannTransform_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransform (Gabor.translateLp a f) =
      weylTranslation (1 : ℝ) (a : ℂ) (bargmannTransform f) := by
  ext z
  rw [bargmannTransform_apply, weylTranslation_apply, bargmannTransform_apply]
  have htr : ∫ x : ℝ, (Gabor.translateLp a f : ℝ → ℂ) x * bargmannKernel z x =
      ∫ x : ℝ, (f : ℝ → ℂ) (x - a) * bargmannKernel z x :=
    integral_congr_ae ((Gabor.coeFn_translateLp a f).mono fun _ hx ↦ by
      dsimp only; rw [hx, Gabor.translateFun_apply])
  rw [htr, ← integral_add_right_eq_self _ a, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [add_sub_cancel_right, bargmannKernel_apply, Complex.conj_ofReal, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.ofReal_one, one_mul]
  rw [mul_assoc ((f : ℝ → ℂ) x), mul_assoc (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ),
    ← Complex.exp_add]
  congr 3; push_cast; ring

/-- Bargmann intertwining of `L²` modulation with imaginary Weyl translation:
`B (M_b f) = W_{-π i b} (B f)`. -/
theorem bargmannTransform_modulateLp (b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransform (Gabor.modulateLp b f) =
      weylTranslation (1 : ℝ) (-(((π * b : ℝ) : ℂ) * I)) (bargmannTransform f) := by
  ext z
  rw [bargmannTransform_apply, weylTranslation_apply, bargmannTransform_apply]
  have hmod : ∫ x : ℝ, (Gabor.modulateLp b f : ℝ → ℂ) x * bargmannKernel z x =
      ∫ x : ℝ, Complex.exp (2 * Real.pi * I * (b : ℂ) * (x : ℂ)) * (f : ℝ → ℂ) x *
        bargmannKernel z x :=
    integral_congr_ae ((Gabor.coeFn_modulateLp b f).mono fun _ hx ↦ by
      dsimp only; rw [hx, Gabor.modulateFun_apply])
  rw [hmod, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [bargmannKernel_apply, sub_neg_eq_add, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Complex.ofReal_one, one_mul]
  have hexp : 2 * (π : ℂ) * I * (b : ℂ) * (x : ℂ) +
      (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2) =
      (2 * (x : ℂ) * (z + ((π * b : ℝ) : ℂ) * I) - (x : ℂ) ^ 2 -
          (z + ((π * b : ℝ) : ℂ) * I) ^ 2 / 2) +
        (-(((π * b : ℝ) : ℂ) * -I) * z - ((1 / 2 * |π * b| ^ 2 : ℝ) : ℂ)) := by
    rw [sq_abs]; push_cast
    linear_combination ((π : ℂ) ^ 2 * (b : ℂ) ^ 2 / 2) * Complex.I_sq
  calc Complex.exp (2 * (π : ℂ) * I * (b : ℂ) * (x : ℂ)) * (f : ℝ → ℂ) x *
        ((((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2))
      = (f : ℝ → ℂ) x * (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          (Complex.exp (2 * (π : ℂ) * I * (b : ℂ) * (x : ℂ)) *
            Complex.exp (2 * (x : ℂ) * z - (x : ℂ) ^ 2 - z ^ 2 / 2)) := by ring
    _ = (f : ℝ → ℂ) x * (((2 / π) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          (Complex.exp (2 * (x : ℂ) * (z + ((π * b : ℝ) : ℂ) * I) - (x : ℂ) ^ 2 -
              (z + ((π * b : ℝ) : ℂ) * I) ^ 2 / 2) *
            Complex.exp (-(((π * b : ℝ) : ℂ) * -I) * z - ((1 / 2 * |π * b| ^ 2 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hexp]
    _ = _ := by rw [abs_mul, mul_pow]; ring

/-- Bargmann intertwining of `Gabor.timeFreqShiftLp a b` (`M_b T_a`):
`B (M_b T_a f) = exp (π i a b) • W_{a - π i b} (B f)`. -/
theorem bargmannTransform_timeFreqShiftLp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransform (Gabor.timeFreqShiftLp a b f) =
      Complex.exp (((π * a * b : ℝ) : ℂ) * I) •
        weylTranslation (1 : ℝ) ((a : ℂ) - ((π * b : ℝ) : ℂ) * I) (bargmannTransform f) := by
  rw [Gabor.timeFreqShiftLp_apply, bargmannTransform_modulateLp, bargmannTransform_translateLp,
    weylTranslation_apply_weylTranslation]
  have him : (conj (-(((π * b : ℝ) : ℂ) * I)) * (a : ℂ)).im = π * a * b := by
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [him, show -(((π * b : ℝ) : ℂ) * I) + (a : ℂ) = (a : ℂ) - ((π * b : ℝ) : ℂ) * I by ring,
    Complex.ofReal_one, mul_one, mul_comm I]

/-- Bargmann intertwining of `T_a M_b`:
`B (T_a M_b f) = exp (-π i a b) • W_{a - π i b} (B f)`. -/
theorem bargmannTransform_translateLp_modulateLp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransform (Gabor.translateLp a (Gabor.modulateLp b f)) =
      Complex.exp (-(((π * a * b : ℝ) : ℂ) * I)) •
        weylTranslation (1 : ℝ) ((a : ℂ) - ((π * b : ℝ) : ℂ) * I) (bargmannTransform f) := by
  rw [Gabor.translateLp_modulateLp_comm, map_smul, bargmannTransform_timeFreqShiftLp, smul_smul,
    ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Bargmann coherent-state image of the time-frequency shifted normalized Gaussian:
`B (M_b T_a h₀) = exp (π i a b) • k̃_{a - π i b}`. -/
theorem bargmannTransform_timeFreqShiftLp_gauss (a b : ℝ) :
    bargmannTransform (Gabor.timeFreqShiftLp a b (scaledHermiteHilbertBasis 0)) =
      Complex.exp (((π * a * b : ℝ) : ℂ) * I) •
        fockNormKernel (1 : ℝ) ((a : ℂ) - ((π * b : ℝ) : ℂ) * I) := by
  have h0 : bargmannTransform (scaledHermiteHilbertBasis 0) = fockNormKernel (1 : ℝ) 0 := by
    ext z; rw [bargmannTransform_scaledHermiteHilbertBasis_zero_apply, fockNormKernel_apply]; simp
  rw [bargmannTransform_timeFreqShiftLp, h0, weylTranslation_fockNormKernel]; simp

/-! ### 5. Banach Bargmann–Fock Spaces `Fᵖ` and Riesz–Thorin `Lᵖ → Fᵖ` (`2 ≤ p ≤ ∞`) -/

/-- Gaussian-weighted evaluation `z ↦ F z * exp (-‖z‖² / 2)` underlying the Banach Bargmann–Fock
spaces `Fᵖ`. -/
def fockWeighted (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F z * Real.exp (-(‖z‖ ^ 2 / 2))

/-- Definitional equation for `Complex.fockWeighted`. -/
theorem fockWeighted_def (F : ℂ → ℂ) :
    fockWeighted F = fun z : ℂ ↦ F z * Real.exp (-(‖z‖ ^ 2 / 2)) := rfl

/-- Pointwise evaluation of `Complex.fockWeighted`. -/
@[simp, grind =] theorem fockWeighted_apply (F : ℂ → ℂ) (z : ℂ) :
    fockWeighted F z = F z * Real.exp (-(‖z‖ ^ 2 / 2)) := rfl

/-- Membership in the Banach Bargmann–Fock space `Fᵖ`: `F : ℂ → ℂ` is entire and
`z ↦ F z * exp (-‖z‖² / 2)` belongs to `Lᵖ(ℂ, volume)`. -/
def MemBargmannFockLp (F : ℂ → ℂ) (p : ℝ≥0∞) : Prop :=
  Differentiable ℂ F ∧ MemLp (fockWeighted F) p (volume : Measure ℂ)

/-- Definitional equation for `Complex.MemBargmannFockLp`. -/
theorem memBargmannFockLp_def (F : ℂ → ℂ) (p : ℝ≥0∞) :
    MemBargmannFockLp F p = (Differentiable ℂ F ∧ MemLp (fockWeighted F) p (volume : Measure ℂ)) :=
  rfl

/-- Characterization of `Complex.MemBargmannFockLp`. -/
@[simp, grind =] theorem memBargmannFockLp_iff {F : ℂ → ℂ} {p : ℝ≥0∞} :
    MemBargmannFockLp F p ↔
      Differentiable ℂ F ∧ MemLp (fockWeighted F) p (volume : Measure ℂ) := Iff.rfl

/-- Normalized Bargmann–Fock `Fᵖ` extended norm:
`(p / (2π))^{1/p} * eLpNorm (fockWeighted F) p volume` for `0 < p < ∞`, agreeing continuously at
`p = ∞` with `eLpNorm (fockWeighted F) ∞ volume` and at `p = 2` with the `BargmannFockSpace 1`
norm. -/
def fockLpNorm (F : ℂ → ℂ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((p.toReal / (2 * π)) ^ (1 / p.toReal)) *
    eLpNorm (fockWeighted F) p (volume : Measure ℂ)

/-- Definitional equation for `Complex.fockLpNorm`. -/
theorem fockLpNorm_def (F : ℂ → ℂ) (p : ℝ≥0∞) :
    fockLpNorm F p =
      ENNReal.ofReal ((p.toReal / (2 * π)) ^ (1 / p.toReal)) *
        eLpNorm (fockWeighted F) p (volume : Measure ℂ) := rfl

/-- At `p = ∞`, `fockLpNorm F ∞ = eLpNorm (fockWeighted F) ∞ volume`. -/
@[simp] theorem fockLpNorm_top (F : ℂ → ℂ) :
    fockLpNorm F ∞ = eLpNorm (fockWeighted F) ∞ (volume : Measure ℂ) := by
  simp [fockLpNorm_def]

private lemma continuous_fockWeighted {F : ℂ → ℂ} (hF : Continuous F) :
    Continuous (fockWeighted F) := by
  change Continuous fun z : ℂ ↦ F z * Real.exp (-(‖z‖ ^ 2 / 2)); fun_prop

/-- For continuous `F : ℂ → ℂ`, `fockLpNorm F ∞` equals the pointwise supremum
`⨆ z, ‖F z * exp (-‖z‖² / 2)‖ₑ`. -/
theorem fockLpNorm_top_eq_iSup {F : ℂ → ℂ} (hF : Continuous F) :
    fockLpNorm F ∞ = ⨆ z : ℂ, ‖fockWeighted F z‖ₑ := by
  rw [fockLpNorm_top, eLpNorm_exponent_top (continuous_fockWeighted hF).aestronglyMeasurable,
    eLpNormEssSup]
  refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun z ↦
      le_iSup (fun w : ℂ ↦ ‖fockWeighted F w‖ₑ) z)) (iSup_le fun z ↦ ?_)
  by_contra hlt; push Not at hlt
  set M := essSup (fun w : ℂ ↦ ‖fockWeighted F w‖ₑ) (volume : Measure ℂ)
  have hopen : IsOpen {w : ℂ | M < ‖fockWeighted F w‖ₑ} :=
    isOpen_lt continuous_const (continuous_eNorm.comp (continuous_fockWeighted hF))
  have hae : ∀ᵐ w ∂(volume : Measure ℂ), ‖fockWeighted F w‖ₑ ≤ M := ae_le_essSup
  rw [ae_iff] at hae
  exact (hopen.measure_pos volume ⟨z, hlt⟩).ne' (by simpa [not_le] using hae)

/-- Bridge between `L²(ℂ, volume)` weighted norm and `L²(ℂ, gaussianPlanarMeasure 1)` norm. -/
theorem eLpNorm_fockWeighted_two {F : ℂ → ℂ} (hF : AEStronglyMeasurable F (volume : Measure ℂ)) :
    eLpNorm (fockWeighted F) 2 (volume : Measure ℂ) =
      ENNReal.ofReal (Real.sqrt π) * eLpNorm F 2 (gaussianPlanarMeasure 1) := by
  have hm1 : AEStronglyMeasurable (fockWeighted F) volume :=
    hF.mul (by
      fun_prop : Continuous fun z : ℂ ↦ (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable F (gaussianPlanarMeasure 1) :=
    hF.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm2]
  simp only [ENNReal.toReal_ofNat, one_div]
  conv_rhs =>
    rw [← setLIntegral_univ, setLIntegral_gaussianPlanarMeasure 1 _ MeasurableSet.univ,
      setLIntegral_univ]
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_pos Real.pi_pos, one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [fockWeighted_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    gaussianPlanarDensity_apply, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
    show π * ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) = Real.exp (-‖z‖ ^ 2) by
      field_simp [Real.pi_pos.ne'],
    ← ofReal_norm ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    show -(‖z‖ ^ 2 / 2) * 2 = -‖z‖ ^ 2 by ring, mul_comm]

/-- At `p = 2`, `fockLpNorm F 2` equals `eLpNorm F 2 (gaussianPlanarMeasure 1)` for a.e. strongly
measurable `F`. -/
@[simp] theorem fockLpNorm_two {F : ℂ → ℂ} (hF : AEStronglyMeasurable F (volume : Measure ℂ)) :
    fockLpNorm F 2 = eLpNorm F 2 (gaussianPlanarMeasure 1) := by
  rw [fockLpNorm_def, eLpNorm_fockWeighted_two hF]
  simp only [ENNReal.toReal_ofNat, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), show (2 : ℝ) / (2 * π) = π⁻¹ by field_simp,
    ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne',
    ENNReal.ofReal_one, one_mul]

/-- At `p = 2`, `MemBargmannFockLp F 2` is equivalent to being entire and in
`L²(ℂ, gaussianPlanarMeasure 1)`. -/
theorem memBargmannFockLp_two_iff (F : ℂ → ℂ) :
    MemBargmannFockLp F 2 ↔ Differentiable ℂ F ∧ MemLp F 2 (gaussianPlanarMeasure 1) := by
  simp only [memBargmannFockLp_iff]
  refine and_congr_right fun hF ↦ ?_
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_fockWeighted_two hF.continuous.aestronglyMeasurable]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt⟩
  refine lt_of_le_of_lt ?_ hlt
  calc eLpNorm F 2 (gaussianPlanarMeasure 1)
      = 1 * eLpNorm F 2 (gaussianPlanarMeasure 1) := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.sqrt π) * eLpNorm F 2 (gaussianPlanarMeasure 1) := by
        gcongr; rw [ENNReal.one_le_ofReal]
        exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])

/-- Every element of `BargmannFockSpace 1` belongs to `F²`. -/
theorem BargmannFockSpace.memBargmannFockLp_two (f : BargmannFockSpace (1 : ℝ)) :
    MemBargmannFockLp (f : ℂ → ℂ) 2 :=
  (memBargmannFockLp_two_iff (f : ℂ → ℂ)).mpr ⟨f.differentiable, f.memLp⟩

/-- For `f : BargmannFockSpace 1`, `fockLpNorm f 2 = ENNReal.ofReal ‖f‖`. -/
@[simp] theorem BargmannFockSpace.fockLpNorm_two_eq (f : BargmannFockSpace (1 : ℝ)) :
    fockLpNorm (f : ℂ → ℂ) 2 = ENNReal.ofReal ‖f‖ := by
  rw [fockLpNorm_two f.continuous.aestronglyMeasurable, ← BargmannFockSpace.norm_toLp 1 f,
    Lp.norm_def, eLpNorm_congr_ae f.coeFn_ae_eq.symm, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- Constant `1` belongs to `Fᵖ` for every `1 ≤ p ≤ ∞`. -/
theorem memBargmannFockLp_const_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemBargmannFockLp (fun _ : ℂ ↦ (1 : ℂ)) p := by
  refine ⟨differentiable_const 1, ?_⟩
  have hcont : Continuous (fockWeighted (fun _ : ℂ ↦ (1 : ℂ))) :=
    continuous_fockWeighted continuous_const
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall fun z ↦ ?_)
    rw [fockWeighted_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  refine (integrable_norm_rpow_iff hcont.aestronglyMeasurable hp0 hptop).mp ?_
  have heq : (fun z : ℂ ↦ ‖fockWeighted (fun _ : ℂ ↦ (1 : ℂ)) z‖ ^ p.toReal) =
      fun z : ℂ ↦ ((p.toReal / 2) / π)⁻¹ * (((p.toReal / 2) / π) *
        Real.exp (-(p.toReal / 2) * ‖z‖ ^ 2)) := by
    ext z
    rw [fockWeighted_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_mul, inv_mul_cancel_left₀ (by positivity)]
    congr 1; ring
  rw [heq]
  have hint : Integrable (fun z : ℂ ↦ ((p.toReal / 2) / π) *
      Real.exp (-(p.toReal / 2) * ‖z‖ ^ 2)) volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff (α := p.toReal / 2) (by positivity)).mp
      (integrable_norm_pow_gaussianPlanarMeasure (α := p.toReal / 2) (by positivity) 0)
  exact hint.const_mul _

/-- Negative witness: `z ↦ exp (z ^ 2)` does not belong to `F^∞`. -/
theorem not_memBargmannFockLp_exp_sq_top :
    ¬ MemBargmannFockLp (fun z : ℂ ↦ Complex.exp (z ^ 2)) ∞ := by
  intro ⟨_, hm⟩
  have hlt := hm.eLpNorm_lt_top
  rw [← fockLpNorm_top, fockLpNorm_top_eq_iSup (by fun_prop)] at hlt
  have htop : (⨆ z : ℂ, ‖fockWeighted (fun w : ℂ ↦ Complex.exp (w ^ 2)) z‖ₑ) = ∞ := by
    rw [iSup_eq_top]; intro b hb
    obtain ⟨t, ht⟩ := exists_nat_gt (Real.log (b.toReal + 1) * 2)
    refine ⟨(t : ℂ), ?_⟩
    rw [fockWeighted_apply, ← ofReal_norm, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    have hre : ((t : ℂ) ^ 2).re = (t : ℝ) ^ 2 := by simp [sq]
    rw [hre, show ‖(t : ℂ)‖ = (t : ℝ) by simp, ← ENNReal.ofReal_toReal hb.ne,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    have hsq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
      exact_mod_cast (show t ≤ t ^ 2 by rw [sq]; exact Nat.le_mul_self t)
    exact (by rw [Real.exp_log (by positivity)]; linarith :
      b.toReal < Real.exp (Real.log (b.toReal + 1))).trans (Real.exp_lt_exp.mpr (by linarith))
  exact hlt.ne htop

/-- Exact `L∞ → F∞` pointwise bound for the Bargmann transform:
`‖B f (z)‖ * exp (-‖z‖² / 2) ≤ (2π)^{1/4} * (eLpNorm f ∞ volume).toReal`. -/
theorem norm_bargmannIntegral_mul_exp_le_of_memLp_top {f : ℝ → ℂ}
    (hf : MemLp f ∞ (volume : Measure ℝ)) (z : ℂ) :
    ‖bargmannIntegral f z‖ * Real.exp (-(‖z‖ ^ 2 / 2)) ≤
      (2 * π) ^ ((1 : ℝ) / 4) * (eLpNorm f ∞ (volume : Measure ℝ)).toReal := by
  have h1 := enorm_bargmannIntegral_le_mul_eLpNorm le_top hf z
  have hconj : (∞ : ℝ≥0∞).conjExponent = 1 :=
    ENNReal.HolderConjugate.conjExponent_eq (p := ∞) (q := 1)
  rw [hconj,
    eLpNorm_one_eq_lintegral_eNorm (continuous_bargmannKernel z).aestronglyMeasurable] at h1
  have hl : ∫⁻ x : ℝ, ‖bargmannKernel z x‖ₑ =
      ENNReal.ofReal ((2 * π) ^ ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2)) := by
    rw [← integral_norm_bargmannKernel z,
      ofReal_integral_eq_lintegral_ofReal
        (memLp_one_iff_integrable.mp (bargmannKernel_memLp 1 one_ne_zero z)).norm
        (.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun x ↦ by rw [ofReal_norm]
  rw [hl] at h1
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top) h1
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  calc ‖bargmannIntegral f z‖ * Real.exp (-(‖z‖ ^ 2 / 2))
      ≤ ((eLpNorm f ∞ volume).toReal * ((2 * π) ^ ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2))) *
          Real.exp (-(‖z‖ ^ 2 / 2)) := mul_le_mul_of_nonneg_right htr (Real.exp_pos _).le
    _ = (2 * π) ^ ((1 : ℝ) / 4) * (eLpNorm f ∞ volume).toReal *
          (Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(‖z‖ ^ 2 / 2))) := by ring
    _ = (2 * π) ^ ((1 : ℝ) / 4) * (eLpNorm f ∞ volume).toReal := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `L∞ → F∞` `eLpNorm` bound for `fockWeighted (bargmannIntegral f)`. -/
theorem eLpNorm_fockWeighted_bargmannIntegral_top_le {f : ℝ → ℂ}
    (hf : MemLp f ∞ (volume : Measure ℝ)) :
    eLpNorm (fockWeighted (bargmannIntegral f)) ∞ (volume : Measure ℂ) ≤
      ENNReal.ofReal ((2 * π) ^ ((1 : ℝ) / 4)) * eLpNorm f ∞ (volume : Measure ℝ) := by
  rw [← fockLpNorm_top,
    fockLpNorm_top_eq_iSup (differentiable_bargmannIntegral le_top hf).continuous]
  refine iSup_le fun z ↦ ?_
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm, fockWeighted_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (norm_bargmannIntegral_mul_exp_le_of_memLp_top hf z)

/-- Exact `L²` weighted identity for `fockWeighted (bargmannIntegral f)`. -/
theorem eLpNorm_fockWeighted_bargmannIntegral_two_eq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    eLpNorm (fockWeighted (bargmannIntegral f)) 2 (volume : Measure ℂ) =
      ENNReal.ofReal (Real.sqrt π) * eLpNorm f 2 (volume : Measure ℝ) := by
  have heq : bargmannIntegral f = (bargmannTransform (hf.toLp f) : ℂ → ℂ) :=
    funext fun z ↦ (bargmannTransform_toLp_apply hf z).symm
  rw [heq, eLpNorm_fockWeighted_two (bargmannTransform (hf.toLp f)).continuous.aestronglyMeasurable,
    ← fockLpNorm_two (bargmannTransform (hf.toLp f)).continuous.aestronglyMeasurable,
    BargmannFockSpace.fockLpNorm_two_eq, bargmannTransform.norm_map, Lp.norm_toLp,
    ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]

private def bargmannSimpleOp : SimpleFunc ℝ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ) where
  toFun s := AEEqFun.mk (fockWeighted (bargmannIntegral s))
    (continuous_fockWeighted
      (differentiable_bargmannIntegral le_top (s.memLp_top volume)).continuous).aestronglyMeasurable
  map_add' s₁ s₂ := AEEqFun.ext <| by
    filter_upwards [AEEqFun.coeFn_mk (fockWeighted (bargmannIntegral ⇑(s₁ + s₂))) _,
      AEEqFun.coeFn_add (AEEqFun.mk (fockWeighted (bargmannIntegral s₁)) _)
        (AEEqFun.mk (fockWeighted (bargmannIntegral s₂)) _),
      AEEqFun.coeFn_mk (fockWeighted (bargmannIntegral s₁)) _,
      AEEqFun.coeFn_mk (fockWeighted (bargmannIntegral s₂)) _] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, fockWeighted_apply, fockWeighted_apply, fockWeighted_apply]
    change bargmannIntegral (⇑s₁ + ⇑s₂) z * Real.exp (-(‖z‖ ^ 2 / 2)) = _
    rw [bargmannIntegral_add le_top (s₁.memLp_top volume) (s₂.memLp_top volume), add_mul]
  map_smul' c s := AEEqFun.ext <| by
    filter_upwards [AEEqFun.coeFn_mk (fockWeighted (bargmannIntegral ⇑(c • s))) _,
      AEEqFun.coeFn_smul c (AEEqFun.mk (fockWeighted (bargmannIntegral s)) _),
      AEEqFun.coeFn_mk (fockWeighted (bargmannIntegral s)) _] with z h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, fockWeighted_apply, fockWeighted_apply,
      smul_eq_mul]
    change bargmannIntegral (fun x ↦ c * s x) z * Real.exp (-(‖z‖ ^ 2 / 2)) = _
    rw [bargmannIntegral_const_mul, mul_assoc]

private lemma coeFn_bargmannSimpleOp (s : SimpleFunc ℝ ℂ) :
    (⇑(bargmannSimpleOp s) : ℂ → ℂ) =ᵐ[volume] fockWeighted (bargmannIntegral s) :=
  AEEqFun.coeFn_mk _ _

/-- Riesz–Thorin `Lᵖ → Fᵖ` `eLpNorm` bound for `bargmannIntegral` on `2 ≤ p ≤ ∞`:
`eLpNorm (fockWeighted (bargmannIntegral f)) p volume ≤
  π^{1/p} (2π)^{(1 - 2/p)/4} * eLpNorm f p volume`. -/
theorem eLpNorm_fockWeighted_bargmannIntegral_le {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) :
    eLpNorm (fockWeighted (bargmannIntegral f)) p (volume : Measure ℂ) ≤
      ENNReal.ofReal (π ^ (1 / p.toReal) * (2 * π) ^ ((1 - 2 / p.toReal) / 4)) *
        eLpNorm f p (volume : Measure ℝ) := by
  rcases hp.eq_or_lt with rfl | hp2
  · rw [eLpNorm_fockWeighted_bargmannIntegral_two_eq hf]
    have hconst : π ^ (1 / (2 : ℝ≥0∞).toReal) * (2 * π) ^ ((1 - 2 / (2 : ℝ≥0∞).toReal) / 4) =
        Real.sqrt π := by
      simp only [ENNReal.toReal_ofNat, div_self (two_ne_zero : (2 : ℝ) ≠ 0), sub_self, zero_div,
        Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow]
    rw [hconst]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (eLpNorm_fockWeighted_bargmannIntegral_top_le hf).trans_eq (by simp)
  have hp1 : 1 ≤ p := one_le_two.trans hp2.le
  have hp_real_gt : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hptop hp2
  have hp_real_pos : 0 < p.toReal := by linarith
  set θ : ℝ := 1 - 2 / p.toReal
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [θ]; rw [sub_pos, div_lt_one hp_real_pos]; exact hp_real_gt,
      by dsimp only [θ]; linarith [div_pos zero_lt_two hp_real_pos]⟩
  let M₀ : ℝ≥0 := ⟨Real.sqrt π, Real.sqrt_nonneg _⟩
  let M₁ : ℝ≥0 := ⟨(2 * π) ^ ((1 : ℝ) / 4), by positivity⟩
  have hM_eq : (↑(M₀ ^ (1 - θ) * M₁ ^ θ) : ℝ≥0∞) =
      ENNReal.ofReal (π ^ (1 / p.toReal) * (2 * π) ^ ((1 - 2 / p.toReal) / 4)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity), ENNReal.coe_inj]
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
    change Real.sqrt π ^ (1 - θ) * ((2 * π) ^ ((1 : ℝ) / 4)) ^ θ = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul (by positivity)]
    congr 2 <;> (dsimp only [θ]; ring)
  have hinv : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    simp only [ENNReal.inv_top, mul_zero, add_zero,
      show 1 - θ = 2 / p.toReal by dsimp only [θ]; ring]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_right_comm,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.ofReal_inv_of_pos hp_real_pos, ENNReal.ofReal_toReal hptop]
  have hRT : ∀ s : SimpleFunc ℝ ℂ,
      eLpNorm (fockWeighted (bargmannIntegral s)) p (volume : Measure ℂ) ≤
        ENNReal.ofReal (π ^ (1 / p.toReal) * (2 * π) ^ ((1 - 2 / p.toReal) / 4)) *
          eLpNorm s p (volume : Measure ℝ) := fun s ↦ by
    have hkey := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := bargmannSimpleOp)
      (μ := volume) (ν := volume) one_le_two le_top hθ hinv hinv hptop (M₀ := M₀) (M₁ := M₁)
      (fun g ↦ ?_) (fun g ↦ ?_) s
    · rwa [eLpNorm_congr_ae (coeFn_bargmannSimpleOp s), hM_eq] at hkey
    · rw [eLpNorm_congr_ae (coeFn_bargmannSimpleOp g)]
      by_cases hg2 : MemLp g 2 (volume : Measure ℝ)
      · rw [eLpNorm_fockWeighted_bargmannIntegral_two_eq hg2,
          ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
        exact le_rfl
      · have htop : eLpNorm (g : ℝ → ℂ) 2 (volume : Measure ℝ) = ∞ :=
          by_contra fun hne ↦
            hg2 ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (lt_top_iff_ne_top.mpr hne))
        have hM₀_ne : (M₀ : ℝ≥0∞) ≠ 0 := by
          rw [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
          exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
        rw [htop, ENNReal.mul_top hM₀_ne]
        exact le_top
    · rw [eLpNorm_congr_ae (coeFn_bargmannSimpleOp g)]
      exact (eLpNorm_fockWeighted_bargmannIntegral_top_le (g.memLp_top volume)).trans_eq (by
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl)
  have happrox : ∀ n : ℕ, ∃ s : SimpleFunc ℝ ℂ,
      eLpNorm (f - ⇑s) p (volume : Measure ℝ) < ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ∧
        MemLp s p (volume : Measure ℝ) := fun n ↦
    hf.exists_simpleFunc_eLpNorm_sub_lt hptop (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose s hs_dist hs_mem using happrox
  have hlim_sub : Tendsto (fun n : ℕ ↦ eLpNorm (f - ⇑(s n)) p (volume : Measure ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero, one_div, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun _ ↦ bot_le) (fun n ↦ (hs_dist n).le)
  have hlim_norm : Tendsto (fun n : ℕ ↦ eLpNorm (⇑(s n)) p (volume : Measure ℝ)) atTop
      (𝓝 (eLpNorm f p (volume : Measure ℝ))) := by
    have : Fact (1 ≤ p) := ⟨hp1⟩
    have htoLp : Tendsto (fun n : ℕ ↦ (hs_mem n).toLp (s n)) atTop (𝓝 (hf.toLp f)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      have hsub : eLpNorm (f - ⇑(s n)) p volume =
          ENNReal.ofReal (dist ((hs_mem n).toLp (s n)) (hf.toLp f)) := by
        rw [dist_comm, dist_eq_norm, Lp.norm_def,
          eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (hf.coeFn_toLp.sub (hs_mem n).coeFn_toLp)),
          ENNReal.ofReal_toReal (hf.sub (hs_mem n)).eLpNorm_lt_top.ne]
      have hlt := hs_dist n
      rw [hsub, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
      simpa only [one_div] using hlt.le
    have hrew : (fun n : ℕ ↦ ENNReal.ofReal ‖(hs_mem n).toLp (s n)‖) =
        fun n : ℕ ↦ eLpNorm (⇑(s n)) p volume := funext fun n ↦ by
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hs_mem n).eLpNorm_lt_top.ne]
    rw [← hrew, ← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← Lp.norm_toLp f hf]
    exact (ENNReal.continuous_ofReal.tendsto _).comp htoLp.norm
  have hpt : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ fockWeighted (bargmannIntegral (s n)) z) atTop
      (𝓝 (fockWeighted (bargmannIntegral f) z)) := fun z ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hzero_mul : Tendsto (fun n : ℕ ↦ eLpNorm (f - ⇑(s n)) p volume *
        eLpNorm (bargmannKernel z) p.conjExponent volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hlim_sub
        (Or.inr (bargmannKernel_memLp p.conjExponent
          (by simp [ENNReal.conjExponent]) z).eLpNorm_lt_top.ne)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hzero_mul) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hB : bargmannIntegral f z - bargmannIntegral (s n) z =
        bargmannIntegral (f - ⇑(s n)) z := by
      rw [show f - ⇑(s n) = f + (-1 : ℂ) • ⇑(s n) by ext x; simp [sub_eq_add_neg],
        bargmannIntegral_add hp1 hf ((hs_mem n).const_smul (-1 : ℂ)),
        show ((-1 : ℂ) • (s n : ℝ → ℂ)) = fun x ↦ (-1 : ℂ) * s n x from rfl,
        bargmannIntegral_const_mul]; ring
    have hle : ‖fockWeighted (bargmannIntegral f) z - fockWeighted (bargmannIntegral (s n)) z‖ₑ ≤
        ENNReal.ofReal (ε / 2) := by
      rw [fockWeighted_apply, fockWeighted_apply, ← sub_mul, eNorm_mul, hB]
      calc ‖bargmannIntegral (f - ⇑(s n)) z‖ₑ * ‖(Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ)‖ₑ
          ≤ ‖bargmannIntegral (f - ⇑(s n)) z‖ₑ * 1 := by
            gcongr; rw [← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
        _ = ‖bargmannIntegral (f - ⇑(s n)) z‖ₑ := mul_one _
        _ ≤ eLpNorm (f - ⇑(s n)) p volume * eLpNorm (bargmannKernel z) p.conjExponent volume :=
            enorm_bargmannIntegral_le_mul_eLpNorm hp1 (hf.sub (hs_mem n)) z
        _ ≤ ENNReal.ofReal (ε / 2) := hN n hn
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [toReal_eNorm, ENNReal.toReal_ofReal (half_pos hε).le] at htr; linarith
  let C : ℝ≥0∞ := ENNReal.ofReal (π ^ (1 / p.toReal) * (2 * π) ^ ((1 - 2 / p.toReal) / 4))
  calc eLpNorm (fockWeighted (bargmannIntegral f)) p (volume : Measure ℂ)
      ≤ atTop.liminf fun n : ℕ ↦ eLpNorm (fockWeighted (bargmannIntegral (s n))) p volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun n ↦ (continuous_fockWeighted
            (differentiable_bargmannIntegral hp1 (hs_mem n)).continuous).aestronglyMeasurable)
          (fockWeighted (bargmannIntegral f))
          (continuous_fockWeighted
            (differentiable_bargmannIntegral hp1 hf).continuous).aestronglyMeasurable
          (.of_forall hpt)
    _ ≤ atTop.liminf fun n : ℕ ↦ C * eLpNorm (⇑(s n)) p volume :=
        liminf_le_liminf (.of_forall fun n ↦ hRT (s n))
    _ = C * eLpNorm f p volume :=
        (ENNReal.Tendsto.const_mul hlim_norm (Or.inr ENNReal.ofReal_ne_top)).liminf_eq

/-- For every `2 ≤ p ≤ ∞` and `f ∈ Lᵖ(ℝ)`, `bargmannIntegral f` belongs to the Banach
Bargmann–Fock space `Fᵖ`. -/
theorem memBargmannFockLp_bargmannIntegral {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) :
    MemBargmannFockLp (bargmannIntegral f) p :=
  ⟨differentiable_bargmannIntegral (one_le_two.trans hp) hf,
    (memLp_iff_eLpNorm_of_pos (zero_lt_two.trans_le hp)).mpr <|
      (eLpNorm_fockWeighted_bargmannIntegral_le hp hf).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩

/-- Normalized `Lᵖ → Fᵖ` boundedness of `bargmannIntegral` for every `2 ≤ p ≤ ∞`:
`fockLpNorm (bargmannIntegral f) p ≤ (p / 2)^{1/p} (2π)^{(1 - 2/p)/4} * eLpNorm f p volume`. -/
theorem fockLpNorm_bargmannIntegral_le {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) :
    fockLpNorm (bargmannIntegral f) p ≤
      ENNReal.ofReal ((p.toReal / 2) ^ (1 / p.toReal) * (2 * π) ^ ((1 - 2 / p.toReal) / 4)) *
        eLpNorm f p (volume : Measure ℝ) := by
  rw [fockLpNorm_def]
  calc ENNReal.ofReal ((p.toReal / (2 * π)) ^ (1 / p.toReal)) *
        eLpNorm (fockWeighted (bargmannIntegral f)) p volume
      ≤ ENNReal.ofReal ((p.toReal / (2 * π)) ^ (1 / p.toReal)) *
          (ENNReal.ofReal (π ^ (1 / p.toReal) * (2 * π) ^ ((1 - 2 / p.toReal) / 4)) *
            eLpNorm f p volume) := by gcongr; exact eLpNorm_fockWeighted_bargmannIntegral_le hp hf
    _ = ENNReal.ofReal ((p.toReal / 2) ^ (1 / p.toReal) * (2 * π) ^ ((1 - 2 / p.toReal) / 4)) *
          eLpNorm f p volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rcases eq_or_ne p ∞ with rfl | hptop
        · simp
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) Real.pi_pos.le]
        congr 2; field_simp [Real.pi_pos.ne']

end Complex
