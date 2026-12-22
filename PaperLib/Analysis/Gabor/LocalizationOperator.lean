module

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Daubechies Time-Frequency Localization Operators and Radial Spectral Theorem

This module develops Daubechies' time-frequency localization operators on $L^2(\mathbb{R},
\mathbb{C})$ and proves Daubechies' 1988 spectral theorem for spherically symmetric phase-space
weights with the canonical $L^2$-normalized Gaussian window (I. Daubechies, *Time-frequency
localization operators: A geometric phase space approach*, IEEE Trans. Inform. Theory 34(4),
1988, 605--612), entirely under standard Lean axioms.

1. **$\pi$-normalized Hermite functions and Hilbert basis**: connects TauCeti's
   `TauCeti.twoPiHermiteFunction` and `TauCeti.twoPiHermiteHilbertBasis ℂ` to `dilateFun`,
   `gaussianWindow`, the Rodrigues iterated-derivative representation, and the $\pi$-scaled
   Bargmann transform `bargmannTransformPi` on `Complex.fockMonomial Real.pi`.
2. **Time-frequency localization operators**: defines `localizationOperator F φ` for any
   integrable weight $F \in L^1(\mathbb{R}^2, \mathbb{C})$ and window $\varphi \in L^2(\mathbb{R},
   \mathbb{C})$ by Riesz representation of the bounded sesquilinear form
   $(g, f) \mapsto \iint_{\mathbb{R}^2} F(x, \omega)\, V_\varphi f(x, \omega)\,
   \overline{V_\varphi g(x, \omega)}\, dx\, d\omega$, establishing its operator-norm bound,
   self-adjointness for real weights, and almost-everywhere invariance in the weight.
3. **Daubechies' radial spectral theorem**: for any radial profile $\mathcal{F} \in L^1((0,
   \infty))$ and Gaussian window $h_0$, proves that `localizationOperator (radialLocalizationWeight
   ℱ) gaussianWindowLp` is diagonalized by `TauCeti.twoPiHermiteHilbertBasis ℂ` with explicit
   eigenvalues `radialLocalizationEigenvalue ℱ k` converging to $0$, deduces compactness and exact
   operator norm formulas (including attainment of the supremum for nonnegative profiles), and
   evaluates measurable radial-indicator profiles and the disk benchmark $E = [0, R^2]$.

## Main declarations

- $\pi$-normalized Hermite identities (`Gabor`): `twoPiHermiteFunction_eq_dilateFun`,
  `twoPiHermiteFunction_zero_eq_gaussianWindow`, `twoPiHermiteFunction_eq_iteratedDeriv`,
  `bargmannTransformPi_twoPiHermiteHilbertBasis`, `twoPiHermiteHilbertBasis_zero`.
- General localization operators (`Gabor`): `localizationOperator`,
  `inner_localizationOperator_right`, `inner_localizationOperator_left`,
  `opNorm_localizationOperator_le`, `isSelfAdjoint_localizationOperator`,
  `localizationOperator_congr_ae`, `localizationOperator_zero`.
- Radial spectral theorem and indicator benchmarks (`Gabor`): `radialLocalizationWeight`,
  `radialLocalizationWeight_def`, `radialLocalizationWeight_apply`,
  `radialLocalizationEigenvalue`, `radialLocalizationEigenvalue_def`,
  `radialLocalizationEigenvalue_apply`, `integrable_radialLocalizationWeight`,
  `localizationOperator_radial_apply_twoPiHermiteHilbertBasis`,
  `tendsto_radialLocalizationEigenvalue_zero`, `isCompactOperator_localizationOperator_radial`,
  `opNorm_localizationOperator_radial`, `opNorm_localizationOperator_radial_nonneg`,
  `exists_eq_opNorm_localizationOperator_radial_nonneg`,
  `radialLocalizationEigenvalue_indicator`, `radialLocalizationEigenvalue_indicator_Icc_zero`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Real Pointwise symmDiff

namespace Gabor

/-! ### 1. Daubechies' π-Normalized Hermite Identities -/

/-- `(TauCeti.twoPiHermiteFunction k t : ℂ)` is the `D_{(√π)⁻¹}` dilation of
`Complex.scaledHermiteFunction k`. -/
theorem twoPiHermiteFunction_eq_dilateFun (k : ℕ) (t : ℝ) :
    ((TauCeti.twoPiHermiteFunction k t : ℝ) : ℂ) =
      dilateFun (Real.sqrt Real.pi)⁻¹ (Complex.scaledHermiteFunction k) t := by
  rw [TauCeti.twoPiHermiteFunction_def, dilateFun_apply, Complex.scaledHermiteFunction_def,
    div_inv_eq_mul, mul_comm t, Real.sqrt_inv, Complex.ofReal_inv, inv_inv, Complex.ofReal_mul]
  have h1 : Real.sqrt (Real.sqrt (2 * Real.pi)) =
      Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt 2) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Real.sqrt_nonneg 2), mul_comm]
  have h2 : Real.sqrt (2 * Real.pi) * t = Real.sqrt 2 * (Real.sqrt Real.pi * t) := by
    rw [Real.sqrt_mul zero_le_two, mul_assoc]
  rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]

/-- The zeroth `TauCeti.twoPiHermiteFunction` equals the canonical `L²`-normalized Gaussian window
after casting to `ℂ`. -/
theorem twoPiHermiteFunction_zero_eq_gaussianWindow (t : ℝ) :
    ((TauCeti.twoPiHermiteFunction 0 t : ℝ) : ℂ) = gaussianWindow t := by
  rw [TauCeti.twoPiHermiteFunction_zero, gaussianWindow_apply]
  have h1 : Real.sqrt (Real.sqrt (2 * Real.pi)) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.sqrt Real.pi) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Real.sqrt_nonneg 2), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
    norm_num
  have hpi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  rw [h1]
  field_simp [hpi]

private lemma iteratedDeriv_exp_neg_half_sq (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) x =
      (-1 : ℝ) ^ k * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)) := by
  induction k generalizing x with
  | zero => simp [Polynomial.hermite_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) =
      fun u : ℝ ↦ (-1 : ℝ) ^ k * Polynomial.aeval u (Polynomial.hermite k) *
        Real.exp (-(u ^ 2 / 2)) from funext ih]
    have hp : HasDerivAt (fun u : ℝ ↦ Polynomial.aeval u (Polynomial.hermite k))
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k))) x := by
      have hmap : (fun u : ℝ ↦ Polynomial.aeval u (Polynomial.hermite k)) =
          fun u : ℝ ↦ (Polynomial.map (Int.castRingHom ℝ) (Polynomial.hermite k)).eval u := by
        funext u; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [hmap]
      have hd := (Polynomial.map (Int.castRingHom ℝ) (Polynomial.hermite k)).hasDerivAt x
      rw [Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map] at hd
      exact hd
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))
        (-x * Real.exp (-(x ^ 2 / 2))) x := by
      have hq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-x) x := by
        convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).neg using 1
        ring
      simpa [mul_comm] using hq.exp
    have hprod : HasDerivAt
        (fun u : ℝ ↦ (-1 : ℝ) ^ k * Polynomial.aeval u (Polynomial.hermite k) *
          Real.exp (-(u ^ 2 / 2)))
        ((-1 : ℝ) ^ k * Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k)) *
          Real.exp (-(x ^ 2 / 2)) +
          (-1 : ℝ) ^ k * Polynomial.aeval x (Polynomial.hermite k) *
            (-x * Real.exp (-(x ^ 2 / 2)))) x :=
      (hp.const_mul ((-1 : ℝ) ^ k)).mul he
    rw [hprod.deriv]
    have hrec : Polynomial.aeval x (Polynomial.hermite (k + 1)) =
        x * Polynomial.aeval x (Polynomial.hermite k) -
          Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k)) := by
      cases k with
      | zero => simp [Polynomial.hermite_zero]
      | succ m =>
        rw [Polynomial.hermite_add_two, Polynomial.derivative_hermite_add_one]
        simp [map_sub, map_mul]
    rw [hrec, pow_succ]
    ring

private lemma iteratedDeriv_comp_const_mul (k : ℕ) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ f (c * u)) t = c ^ k * iteratedDeriv k f (c * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun u : ℝ ↦ f (c * u)) =
      fun u : ℝ ↦ c ^ k * iteratedDeriv k f (c * u) from funext ih]
    have hd : HasDerivAt (fun u : ℝ ↦ iteratedDeriv k f (c * u))
        (deriv (iteratedDeriv k f) (c * t) * c) t := by
      have hf' : DifferentiableAt ℝ (iteratedDeriv k f) (c * t) :=
        (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (c * t)
      have hcomp := hf'.hasDerivAt.comp t ((hasDerivAt_id t).const_mul c)
      simpa [Function.comp_def, mul_one] using hcomp
    rw [(hd.const_mul (c ^ k)).deriv, iteratedDeriv_succ, pow_succ]
    ring

/-- Rodrigues iterated-derivative formula for `TauCeti.twoPiHermiteFunction`:
`Φ_k(t) = 2^{1/4} / √(k!) * (-(1 / (2 √π)))^k * exp (π t²) * (d/dt)^k exp (-2π t²)`. -/
theorem twoPiHermiteFunction_eq_iteratedDeriv (k : ℕ) (t : ℝ) :
    TauCeti.twoPiHermiteFunction k t =
      (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (k.factorial : ℝ) *
        (-(1 / (2 * Real.sqrt Real.pi))) ^ k * Real.exp (Real.pi * t ^ 2) *
        iteratedDeriv k (fun u : ℝ ↦ Real.exp (-2 * Real.pi * u ^ 2)) t := by
  rw [TauCeti.twoPiHermiteFunction_def, TauCeti.hermiteFunction_def]
  have hc_pos : 0 < 2 * Real.sqrt Real.pi := by positivity
  have hfun : (fun u : ℝ ↦ Real.exp (-2 * Real.pi * u ^ 2)) =
      fun u : ℝ ↦ Real.exp (-((2 * Real.sqrt Real.pi * u) ^ 2 / 2)) := by
    funext u
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) := by
    fun_prop
  rw [hfun, iteratedDeriv_comp_const_mul k (2 * Real.sqrt Real.pi) hsmooth t,
    iteratedDeriv_exp_neg_half_sq]
  have harg : Real.sqrt (2 * Real.pi) * t * Real.sqrt 2 = 2 * Real.sqrt Real.pi * t := by
    rw [Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    linear_combination Real.sqrt Real.pi * t * h2
  have hexp_l : -((Real.sqrt (2 * Real.pi) * t) ^ 2 / 2) = -(Real.pi * t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hexp_r : Real.exp (Real.pi * t ^ 2) *
      Real.exp (-((2 * Real.sqrt Real.pi * t) ^ 2 / 2)) = Real.exp (-(Real.pi * t ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hcoeff : Real.sqrt (Real.sqrt (2 * Real.pi)) /
      Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) =
      (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (k.factorial : ℝ) := by
    have h1 : Real.sqrt (Real.sqrt (2 * Real.pi)) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.sqrt Real.pi) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Real.sqrt_nonneg 2), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      norm_num
    have h2 : Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (k.factorial : ℝ) * Real.sqrt (Real.sqrt Real.pi) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [h1, h2, mul_div_mul_right _ _
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne']
  have hpow : (-(1 / (2 * Real.sqrt Real.pi))) ^ k *
      ((2 * Real.sqrt Real.pi) ^ k * (-1 : ℝ) ^ k) = 1 := by
    rw [← mul_assoc, ← mul_pow, ← mul_pow]
    have h1 : -(1 / (2 * Real.sqrt Real.pi)) * (2 * Real.sqrt Real.pi) * (-1 : ℝ) = 1 := by
      field_simp [hc_pos.ne']
    rw [h1, one_pow]
  rw [harg, hexp_l]
  calc Real.sqrt (Real.sqrt (2 * Real.pi)) *
        (Polynomial.aeval (2 * Real.sqrt Real.pi * t) (Polynomial.hermite k) *
          Real.exp (-(Real.pi * t ^ 2)) / Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))
      = (Real.sqrt (Real.sqrt (2 * Real.pi)) /
          Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi)) *
          (Polynomial.aeval (2 * Real.sqrt Real.pi * t) (Polynomial.hermite k) *
            Real.exp (-(Real.pi * t ^ 2))) := by ring
    _ = ((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (k.factorial : ℝ)) *
          ((-(1 / (2 * Real.sqrt Real.pi))) ^ k * ((2 * Real.sqrt Real.pi) ^ k * (-1 : ℝ) ^ k)) *
          Polynomial.aeval (2 * Real.sqrt Real.pi * t) (Polynomial.hermite k) *
          (Real.exp (Real.pi * t ^ 2) *
            Real.exp (-((2 * Real.sqrt Real.pi * t) ^ 2 / 2))) := by
        rw [hcoeff, hpow, hexp_r]; ring
    _ = _ := by ring

private lemma bargmannTransformPi_dilateLp_scaledHermite (k : ℕ) :
    bargmannTransformPi
      (dilateLp (Real.sqrt Real.pi)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
        (Complex.scaledHermiteHilbertBasis k)) = Complex.fockMonomial Real.pi k := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  ext z
  rw [bargmannTransformPi_apply, Complex.fockMonomial_apply]
  have hae : (⇑(dilateLp (Real.sqrt Real.pi)⁻¹ (inv_pos.mpr hs_pos)
      (Complex.scaledHermiteHilbertBasis k)) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (Real.sqrt (Real.sqrt Real.pi) : ℂ) *
        Complex.scaledHermiteFunction k (Real.sqrt Real.pi * t) := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hs_pos.ne'
    filter_upwards [coeFn_dilateLp (inv_pos.mpr hs_pos) (Complex.scaledHermiteHilbertBasis k),
      hqmp.ae_eq_comp (Complex.coeFn_scaledHermiteHilbertBasis k)] with t h1 h2
    simp only [Function.comp_apply, smul_eq_mul] at h2
    rw [h1, dilateFun_apply, Real.sqrt_inv, Complex.ofReal_inv, inv_inv, div_inv_eq_mul,
      mul_comm t, h2]
  have hint_eq : ∫ t : ℝ, (dilateLp (Real.sqrt Real.pi)⁻¹ (inv_pos.mpr hs_pos)
      (Complex.scaledHermiteHilbertBasis k) : ℝ → ℂ) t *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) =
      ∫ t : ℝ, (Real.sqrt (Real.sqrt Real.pi) : ℂ) *
        Complex.scaledHermiteFunction k (Real.sqrt Real.pi * t) *
        Complex.exp (2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
          ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2) := by
    refine integral_congr_ae (hae.mono fun t ht ↦ ?_)
    have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have hexp : 2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2 =
        2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
          ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2 := by
      push_cast
      linear_combination -(2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2) * hsq
    dsimp only
    rw [ht, hexp]
  rw [hint_eq]
  have hcov := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ (Real.sqrt (Real.sqrt Real.pi) : ℂ) *
      Complex.scaledHermiteFunction k x *
      Complex.exp (2 * (x : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
        (x : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2)) (Real.sqrt Real.pi)
  rw [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul, Complex.ofReal_inv] at hcov
  rw [hcov, ← mul_assoc, ← integral_const_mul]
  have hconst : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)⁻¹ *
      (Real.sqrt (Real.sqrt Real.pi) : ℂ) = (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow zero_le_two Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
      mul_assoc, ← Real.rpow_add Real.pi_pos]
    have hexp : -(1 / 2 : ℝ) + 1 / 2 * (1 / 2) = -(1 / 4 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg Real.pi_pos.le, ← div_eq_mul_inv]
  have hbg : ∫ x : ℝ, (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)⁻¹ *
      ((Real.sqrt (Real.sqrt Real.pi) : ℂ) * Complex.scaledHermiteFunction k x *
        Complex.exp (2 * (x : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
          (x : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2)) =
      Complex.bargmannIntegral (Complex.scaledHermiteFunction k) ((Real.sqrt Real.pi : ℂ) * z) := by
    rw [Complex.bargmannIntegral_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.bargmannKernel_apply, ← hconst]
    ring
  rw [hbg, Complex.bargmannIntegral_scaledHermiteFunction, mul_pow, div_eq_mul_inv,
    mul_right_comm]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div (by positivity), div_eq_mul_inv]
  congr 1
  exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    (by rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt Real.pi_pos.le])).symm

/-- `bargmannTransformPi` maps `TauCeti.twoPiHermiteHilbertBasis ℂ k` to
`Complex.fockMonomial Real.pi k`. -/
@[simp]
theorem bargmannTransformPi_twoPiHermiteHilbertBasis (k : ℕ) :
    bargmannTransformPi (TauCeti.twoPiHermiteHilbertBasis ℂ k) =
      Complex.fockMonomial Real.pi k := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have heq : TauCeti.twoPiHermiteHilbertBasis ℂ k =
      dilateLp (Real.sqrt Real.pi)⁻¹ (inv_pos.mpr hs_pos)
        (Complex.scaledHermiteHilbertBasis k) := by
    apply Lp.ext
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hs_pos.ne'
    have hcoe : (⇑(TauCeti.twoPiHermiteHilbertBasis ℂ k) : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦ ((TauCeti.twoPiHermiteFunction k t : ℝ) : ℂ) := by
      simpa [TauCeti.coe_twoPiHermiteHilbertBasis] using TauCeti.coeFn_twoPiHermiteFunctionLp ℂ k
    filter_upwards [hcoe, coeFn_dilateLp (inv_pos.mpr hs_pos) (Complex.scaledHermiteHilbertBasis k),
      hqmp.ae_eq_comp (Complex.coeFn_scaledHermiteHilbertBasis k)] with t h0 h1 h2
    simp only [Function.comp_apply, smul_eq_mul] at h2
    rw [h0, twoPiHermiteFunction_eq_dilateFun, h1, dilateFun_apply, dilateFun_apply,
      div_inv_eq_mul, mul_comm t, h2]
  rw [heq, bargmannTransformPi_dilateLp_scaledHermite]

/-- The zeroth `TauCeti.twoPiHermiteHilbertBasis ℂ` vector is `gaussianWindowLp`. -/
@[simp]
theorem twoPiHermiteHilbertBasis_zero :
    TauCeti.twoPiHermiteHilbertBasis ℂ 0 = gaussianWindowLp := by
  apply Lp.ext
  have hcoe : (⇑(TauCeti.twoPiHermiteHilbertBasis ℂ 0) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((TauCeti.twoPiHermiteFunction 0 t : ℝ) : ℂ) := by
    simpa [TauCeti.coe_twoPiHermiteHilbertBasis] using TauCeti.coeFn_twoPiHermiteFunctionLp ℂ 0
  filter_upwards [hcoe, coeFn_gaussianWindowLp] with t h1 h2
  rw [h1, h2, twoPiHermiteFunction_zero_eq_gaussianWindow]

/-! ### 2. Daubechies' Localization Operator (Weak Definition and General Properties) -/

private lemma integrable_locIntegrand {F : ℝ × ℝ → ℂ} (hF : Integrable F (volume : Measure (ℝ × ℝ)))
    (φ f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦
      star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2) (volume : Measure (ℝ × ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2) volume :=
    ((continuous_star.comp_aestronglyMeasurable hF.aestronglyMeasurable).mul
      (continuous_star.comp (continuous_stft φ f)).aestronglyMeasurable).mul
        (continuous_stft φ g).aestronglyMeasurable
  refine (hF.norm.mul_const (‖φ‖ * ‖f‖ * (‖φ‖ * ‖g‖))).mono' hmeas (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, norm_star, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (norm_stft_le φ f p.1 p.2) (norm_stft_le φ g p.1 p.2) (norm_nonneg _)
      (by positivity)) (norm_nonneg _)

private def locDual {F : ℝ × ℝ → ℂ} (hF : Integrable F (volume : Measure (ℝ × ℝ)))
    (φ f : Lp ℂ 2 (volume : Measure ℝ)) : StrongDual ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ∫ p : ℝ × ℝ, star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [stft_add_right, mul_add]
        exact integral_add (integrable_locIntegrand hF φ f g₁) (integrable_locIntegrand hF φ f g₂)
      map_smul' := fun c g ↦ by
        simp_rw [stft_smul_right, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        congr 1
        ext p
        ring }
    ((∫ p : ℝ × ℝ, ‖F p‖) * ‖φ‖ ^ 2 * ‖f‖)
    (fun g ↦ by
      have hbd : ∀ p : ℝ × ℝ,
          ‖star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2‖ ≤
            ‖F p‖ * (‖φ‖ ^ 2 * ‖f‖ * ‖g‖) := fun p ↦ by
        rw [norm_mul, norm_mul, norm_star, norm_star, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖stft φ f p.1 p.2‖ * ‖stft φ g p.1 p.2‖
            ≤ (‖φ‖ * ‖f‖) * (‖φ‖ * ‖g‖) :=
              mul_le_mul (norm_stft_le φ f p.1 p.2) (norm_stft_le φ g p.1 p.2) (norm_nonneg _)
                (by positivity)
          _ = ‖φ‖ ^ 2 * ‖f‖ * ‖g‖ := by ring
      calc ‖∫ p : ℝ × ℝ, star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2‖
          ≤ ∫ p : ℝ × ℝ, ‖star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × ℝ, ‖F p‖ * (‖φ‖ ^ 2 * ‖f‖ * ‖g‖) :=
            integral_mono (integrable_locIntegrand hF φ f g).norm
              (hF.norm.mul_const _) hbd
        _ = (∫ p : ℝ × ℝ, ‖F p‖) * ‖φ‖ ^ 2 * ‖f‖ * ‖g‖ := by
            rw [integral_mul_const]; ring)

private lemma locDual_apply {F : ℝ × ℝ → ℂ} (hF : Integrable F (volume : Measure (ℝ × ℝ)))
    (φ f g : Lp ℂ 2 (volume : Measure ℝ)) :
    locDual hF φ f g =
      ∫ p : ℝ × ℝ, star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2 := rfl

private def localizationOperatorAux {F : ℝ × ℝ → ℂ}
    (hF : Integrable F (volume : Measure (ℝ × ℝ))) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure ℝ))).symm
        (locDual hF φ f)
      map_add' := fun f₁ f₂ ↦ by
        refine ext_inner_right ℂ fun g ↦ ?_
        simp only [InnerProductSpace.toDual_symm_apply, inner_add_left]
        rw [locDual_apply, locDual_apply, locDual_apply]
        have hpt : (fun p : ℝ × ℝ ↦
              star (F p) * star (stft φ (f₁ + f₂) p.1 p.2) * stft φ g p.1 p.2) =
            fun p : ℝ × ℝ ↦
              star (F p) * star (stft φ f₁ p.1 p.2) * stft φ g p.1 p.2 +
              star (F p) * star (stft φ f₂ p.1 p.2) * stft φ g p.1 p.2 := by
          ext p; rw [stft_add_right, star_add]; ring
        rw [hpt]
        exact integral_add (integrable_locIntegrand hF φ f₁ g) (integrable_locIntegrand hF φ f₂ g)
      map_smul' := fun c f ↦ by
        refine ext_inner_right ℂ fun g ↦ ?_
        simp only [InnerProductSpace.toDual_symm_apply, inner_smul_left, starRingEnd_apply,
          RingHom.id_apply]
        rw [locDual_apply, locDual_apply]
        have hpt : (fun p : ℝ × ℝ ↦
              star (F p) * star (stft φ (c • f) p.1 p.2) * stft φ g p.1 p.2) =
            fun p : ℝ × ℝ ↦ star c * (star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2) := by
          ext p; rw [stft_smul_right, star_mul']; ring
        rw [hpt]
        exact integral_const_mul (star c) _ }
    ((∫ p : ℝ × ℝ, ‖F p‖) * ‖φ‖ ^ 2)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _
        (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (sq_nonneg _))
          (norm_nonneg _)) _)

/-- Daubechies' time-frequency localization operator `localizationOperator F φ` on `L²(ℝ, ℂ)`,
defined via Riesz representation when `F ∈ L¹(ℝ × ℝ, ℂ)` and `0` otherwise. -/
def localizationOperator (F : ℝ × ℝ → ℂ) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := by
  classical
  exact if hF : Integrable F (volume : Measure (ℝ × ℝ)) then
    localizationOperatorAux hF φ
  else 0

/-- Weak-form inner product identity `⟪localizationOperator F φ f, g⟫_ℂ`. -/
theorem inner_localizationOperator_left {F : ℝ × ℝ → ℂ}
    (hF : Integrable F (volume : Measure (ℝ × ℝ))) (φ f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪localizationOperator F φ f, g⟫_ℂ =
      ∫ p : ℝ × ℝ, star (F p) * star (stft φ f p.1 p.2) * stft φ g p.1 p.2 := by
  classical
  simp only [localizationOperator, hF, ↓reduceDIte, localizationOperatorAux,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    InnerProductSpace.toDual_symm_apply]
  exact locDual_apply hF φ f g

/-- Weak-form inner product identity `⟪g, localizationOperator F φ f⟫_ℂ`. -/
theorem inner_localizationOperator_right {F : ℝ × ℝ → ℂ}
    (hF : Integrable F (volume : Measure (ℝ × ℝ))) (φ f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪g, localizationOperator F φ f⟫_ℂ =
      ∫ p : ℝ × ℝ, F p * stft φ f p.1 p.2 * star (stft φ g p.1 p.2) := by
  rw [← inner_conj_symm, inner_localizationOperator_left hF, ← integral_conj]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Operator-norm bound `‖localizationOperator F φ‖ ≤ (∫ p, ‖F p‖) * ‖φ‖ ^ 2`. -/
theorem opNorm_localizationOperator_le {F : ℝ × ℝ → ℂ}
    (hF : Integrable F (volume : Measure (ℝ × ℝ))) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖localizationOperator F φ‖ ≤ (∫ p : ℝ × ℝ, ‖F p‖) * ‖φ‖ ^ 2 := by
  classical
  simp only [localizationOperator, hF, ↓reduceDIte, localizationOperatorAux]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (sq_nonneg _)) _

/-- Self-adjointness of `localizationOperator F φ` for real-valued integrable weights `F`. -/
theorem isSelfAdjoint_localizationOperator {F : ℝ × ℝ → ℂ}
    (hF : Integrable F (volume : Measure (ℝ × ℝ))) (hreal : ∀ p, star (F p) = F p)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsSelfAdjoint (localizationOperator F φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.ext
  intro f
  refine ext_inner_right ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_localizationOperator_right hF,
    inner_localizationOperator_left hF]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [hreal p]
  ring

/-- Almost-everywhere equality of weights implies equality of localization operators. -/
theorem localizationOperator_congr_ae {F₁ F₂ : ℝ × ℝ → ℂ} (h : F₁ =ᵐ[volume] F₂)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    localizationOperator F₁ φ = localizationOperator F₂ φ := by
  classical
  by_cases hF₁ : Integrable F₁ (volume : Measure (ℝ × ℝ))
  · have hF₂ : Integrable F₂ (volume : Measure (ℝ × ℝ)) := hF₁.congr h
    apply ContinuousLinearMap.ext
    intro f
    refine ext_inner_left ℂ fun g ↦ ?_
    rw [inner_localizationOperator_right hF₁, inner_localizationOperator_right hF₂]
    exact integral_congr_ae (h.mono fun p hp ↦ by dsimp only; rw [hp])
  · have hF₂ : ¬ Integrable F₂ (volume : Measure (ℝ × ℝ)) := fun h2 ↦ hF₁ (h2.congr h.symm)
    simp only [localizationOperator, hF₁, hF₂, ↓reduceDIte]

/-- The localization operator with zero weight vanishes identically. -/
@[simp]
theorem localizationOperator_zero (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    localizationOperator 0 φ = 0 := by
  have h0 : Integrable (0 : ℝ × ℝ → ℂ) (volume : Measure (ℝ × ℝ)) := integrable_zero _ _ _
  apply ContinuousLinearMap.ext
  intro f
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [inner_localizationOperator_right h0]
  simp

/-! ### 3. Daubechies' 1988 Spectral Theorem for Spherically Symmetric Weights -/

/-- Spherically symmetric phase-space weight `(x, ω) ↦ ℱ (x ^ 2 + ω ^ 2)` valued in `ℂ`. -/
def radialLocalizationWeight (ℱ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((ℱ (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `radialLocalizationWeight`. -/
theorem radialLocalizationWeight_def (ℱ : ℝ → ℝ) :
    radialLocalizationWeight ℱ = fun p : ℝ × ℝ ↦ ((ℱ (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `radialLocalizationWeight`. -/
@[simp, grind =]
theorem radialLocalizationWeight_apply (ℱ : ℝ → ℝ) (p : ℝ × ℝ) :
    radialLocalizationWeight ℱ p = ((ℱ (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) := by
  rfl

/-- The `k`-th Daubechies eigenvalue associated with a radial profile `ℱ`:
`λ_k(ℱ) = ∫ r in (0, ∞), ℱ (r / π) * (r ^ k / k! * exp (-r)) dr`. -/
def radialLocalizationEigenvalue (ℱ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r))

/-- Definitional unfolding of `radialLocalizationEigenvalue`. -/
theorem radialLocalizationEigenvalue_def (ℱ : ℝ → ℝ) :
    radialLocalizationEigenvalue ℱ = fun k : ℕ ↦
      ∫ r in Set.Ioi (0 : ℝ), ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r)) := by
  rfl

/-- Pointwise evaluation of `radialLocalizationEigenvalue`. -/
theorem radialLocalizationEigenvalue_apply (ℱ : ℝ → ℝ) (k : ℕ) :
    radialLocalizationEigenvalue ℱ k =
      ∫ r in Set.Ioi (0 : ℝ), ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r)) := by
  rfl

private lemma image_sq_Ioi_zero : (fun r : ℝ ↦ r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact sq_pos_of_pos hr
  · intro hy
    exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt (le_of_lt hy)⟩

private lemma image_pi_mul_sq_Ioi_zero :
    (fun r : ℝ ↦ Real.pi * r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact mul_pos Real.pi_pos (sq_pos_of_pos hr)
  · intro hy
    refine ⟨Real.sqrt (y / Real.pi), Real.sqrt_pos.mpr (div_pos hy Real.pi_pos), ?_⟩
    dsimp only
    rw [Real.sq_sqrt (div_nonneg hy.le Real.pi_pos.le), mul_div_cancel₀ _ Real.pi_ne_zero]

private lemma integrableOn_mul_comp_sq {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun r : ℝ ↦ r * ℱ (r ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
  have hsq_inj : InjOn (fun r : ℝ ↦ r ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp hab
  have hsq_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r)
      (Set.Ioi (0 : ℝ)) r := fun r _ ↦ by
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hrad : IntegrableOn (fun r : ℝ ↦ |2 * r| • ℱ (r ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hsq_deriv hsq_inj,
      image_sq_Ioi_zero]
    exact hℱ
  have hrad_half : IntegrableOn (fun r : ℝ ↦ (2 : ℝ)⁻¹ • (|2 * r| • ℱ (r ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := hrad.smul (2 : ℝ)⁻¹
  refine hrad_half.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  simp only [Set.mem_Ioi] at hr
  simp only [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two hr)]
  ring

private lemma polarCoord_target_eq :
    polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
  Complex.polarCoord_target

private lemma aestronglyMeasurable_comp_norm_sq {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    AEStronglyMeasurable (fun z : ℂ ↦ ℱ (‖z‖ ^ 2)) (volume : Measure ℂ) := by
  let g : ℝ → ℝ := hℱ.aestronglyMeasurable.mk ℱ
  have hg_meas : StronglyMeasurable g := hℱ.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae : ℱ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := hℱ.aestronglyMeasurable.ae_eq_mk
  have hS_null : volume ({y : ℝ | ℱ y ≠ g y} ∩ Set.Ioi (0 : ℝ)) = 0 := by
    have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) {y : ℝ | ℱ y ≠ g y} = 0 := hg_ae
    rwa [Measure.restrict_apply' measurableSet_Ioi] at h1
  let N : Set ℝ := toMeasurable volume ({y : ℝ | ℱ y ≠ g y} ∩ Set.Ioi (0 : ℝ))
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_sub : {y : ℝ | ℱ y ≠ g y} ∩ Set.Ioi (0 : ℝ) ⊆ N := subset_toMeasurable _ _
  have hN_null : volume N = 0 := by rw [measure_toMeasurable, hS_null]
  have hsq_inj : InjOn (fun r : ℝ ↦ r ^ 2) (Set.Ioi (0 : ℝ)) := fun a ha b hb hab ↦
    (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp hab
  have hsq_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r)
      (Set.Ioi (0 : ℝ)) r := fun r _ ↦ by
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hrad_zero : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * Set.indicator N (fun _ ↦ (1 : ℝ≥0∞)) (r ^ 2) = 0 := by
    have hle : ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal r * Set.indicator N (fun _ ↦ (1 : ℝ≥0∞)) (r ^ 2) ≤
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |2 * r| * Set.indicator N (fun _ ↦ (1 : ℝ≥0∞)) (r ^ 2) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      simp only [Set.mem_Ioi] at hr
      gcongr
      rw [abs_of_pos (mul_pos zero_lt_two hr)]
      linarith
    have heq := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hsq_deriv hsq_inj
      (Set.indicator N (fun _ ↦ (1 : ℝ≥0∞)))
    rw [image_sq_Ioi_zero] at heq
    have hzero : ∫⁻ y in Set.Ioi (0 : ℝ), Set.indicator N (fun _ ↦ (1 : ℝ≥0∞)) y = 0 := by
      rw [setLIntegral_indicator hN_meas, setLIntegral_one]
      exact measure_mono_null Set.inter_subset_left hN_null
    exact le_antisymm (hle.trans (heq.symm.trans_le hzero.le)) bot_le
  have hpre_null : volume ((fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' N) = 0 := by
    have hmeas_pre : MeasurableSet ((fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' N) :=
      hN_meas.preimage (by fun_prop)
    rw [← lintegral_indicator_one hmeas_pre, ← Complex.lintegral_comp_polarCoord_symm]
    rw [polarCoord_target_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas_ind : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * Set.indicator N (fun _ ↦ (1 : ℝ≥0∞)) (p.1 ^ 2)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator hN_meas).comp (measurable_fst.pow_const 2))
    have hcongr' : ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal p.1 •
            Set.indicator ((fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' N) 1 (Complex.polarCoord.symm p)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal p.1 * Set.indicator N (fun _ ↦ (1 : ℝ≥0∞)) (p.1 ^ 2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      refine lintegral_congr fun p ↦ ?_
      rw [smul_eq_mul]
      by_cases h : p.1 ^ 2 ∈ N <;> simp [h]
    rw [hcongr', lintegral_prod _ hmeas_ind.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_mul_const _ (by
      exact (ENNReal.measurable_ofReal.mul
        ((measurable_const.indicator hN_meas).comp (measurable_id.pow_const 2)))),
      hrad_zero, zero_mul]
  have hae_C : (fun z : ℂ ↦ ℱ (‖z‖ ^ 2)) =ᵐ[volume] fun z : ℂ ↦ g (‖z‖ ^ 2) := by
    have hsub : {z : ℂ | ℱ (‖z‖ ^ 2) ≠ g (‖z‖ ^ 2)} ⊆
        ({0} : Set ℂ) ∪ (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' N := by
      intro z hz
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr (hN_sub ⟨hz, sq_pos_of_pos (norm_pos_iff.mpr hz0)⟩)
    exact measure_mono_null hsub (measure_union_null (by simp) hpre_null)
  exact (hg_meas.comp_measurable (by fun_prop)).aestronglyMeasurable.congr hae_C.symm

/-- Integrability of `radialLocalizationWeight ℱ` on `ℝ × ℝ` when `ℱ ∈ L¹((0, ∞))`. -/
theorem integrable_radialLocalizationWeight {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    Integrable (radialLocalizationWeight ℱ) (volume : Measure (ℝ × ℝ)) := by
  have hrad' : IntegrableOn (fun r : ℝ ↦ r * ℱ (r ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_mul_comp_sq hℱ
  have hmeas_C : AEStronglyMeasurable (fun z : ℂ ↦ ℱ (‖z‖ ^ 2)) (volume : Measure ℂ) :=
    aestronglyMeasurable_comp_norm_sq hℱ
  have hfin_C : HasFiniteIntegral (fun z : ℂ ↦ ℱ (‖z‖ ^ 2)) (volume : Measure ℂ) := by
    rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target_eq,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hcongr : ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal p.1 • ‖ℱ (‖Complex.polarCoord.symm p‖ ^ 2)‖ₑ
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
        ∫⁻ p : ℝ × ℝ, ‖p.1 * ℱ (p.1 ^ 2)‖ₑ
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      refine lintegral_congr_ae ?_
      have h1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))), p.1 ∈ Set.Ioi (0 : ℝ) := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
        exact hp.1
      filter_upwards [h1] with p hp
      simp only [Set.mem_Ioi] at hp
      rw [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, eNorm_mul,
        Real.eNorm_eq_ofReal hp.le]
    rw [hcongr, lintegral_prod _ (hrad'.aestronglyMeasurable.eNorm.comp_fst)]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_mul_const'' _ hrad'.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top hrad'.hasFiniteIntegral ENNReal.ofReal_lt_top
  have hC : Integrable (fun z : ℂ ↦ ℱ (‖z‖ ^ 2)) (volume : Measure ℂ) := ⟨hmeas_C, hfin_C⟩
  have hC_ofReal : Integrable (fun z : ℂ ↦ ((ℱ (‖z‖ ^ 2) : ℝ) : ℂ)) (volume : Measure ℂ) :=
    hC.ofReal
  have heq : (fun z : ℂ ↦ radialLocalizationWeight ℱ (Complex.equivRealProdCLM z)) =
      fun z : ℂ ↦ ((ℱ (‖z‖ ^ 2) : ℝ) : ℂ) := by
    funext z
    rw [radialLocalizationWeight_apply, Complex.equivRealProdCLM_apply, Complex.sq_norm,
      Complex.normSq_apply]
    simp [sq]
  rw [← heq] at hC_ofReal
  exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hC_ofReal

private def conjRealProdEquivLoc : ℂ ≃ᵐ ℝ × ℝ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ))).toMeasurableEquiv

private lemma measurePreserving_conjRealProdEquivLoc :
    MeasurePreserving conjRealProdEquivLoc (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) := by
  have h1 := Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  rw [← Measure.volume_eq_prod] at h2
  exact h2.comp h1

private lemma integral_exp_int_mul_I_neg_pi_pi (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, ↓reduceIte]
    push_cast
    ring
  · simp only [hn, ↓reduceIte]
    have hnc : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) /
            ((n : ℂ) * Complex.I))
          (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((n : ℂ) * Complex.I) * (t : ℂ))
          ((n : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((n : ℂ) * Complex.I)
      have h2 : HasDerivAt (fun t : ℝ ↦ (n : ℂ) * (t : ℂ) * Complex.I)
          ((n : ℂ) * Complex.I) θ :=
        h1.congr_of_eventuallyEq (.of_forall fun t ↦ by ring)
      have h3 := (h2.cexp).div_const ((n : ℂ) * Complex.I)
      refine h3.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hnc]
    have hcont : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have hexp_eq : Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (n : ℂ) * (Real.pi : ℂ) * Complex.I =
          (n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self]

/-- **Daubechies' 1988 radial spectral theorem**: for any radial profile `ℱ ∈ L¹((0, ∞))` and the
canonical Gaussian window `gaussianWindowLp`, the localization operator
`localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp` is diagonalized by the
rescaled Hermite basis `TauCeti.twoPiHermiteHilbertBasis ℂ` with eigenvalues
`radialLocalizationEigenvalue ℱ k`. -/
theorem localizationOperator_radial_apply_twoPiHermiteHilbertBasis {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) (k : ℕ) :
    localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp
      (TauCeti.twoPiHermiteHilbertBasis ℂ k) =
      ((radialLocalizationEigenvalue ℱ k : ℝ) : ℂ) •
        TauCeti.twoPiHermiteHilbertBasis ℂ k := by
  have hW := integrable_radialLocalizationWeight hℱ
  refine (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective (lp.ext (funext fun m ↦ ?_))
  simp only [HilbertBasis.repr_apply_apply, inner_smul_right]
  rw [inner_localizationOperator_right hW,
    ← measurePreserving_conjRealProdEquivLoc.integral_comp'
      (g := fun p : ℝ × ℝ ↦ radialLocalizationWeight ℱ p *
        stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ k) p.1 p.2 *
        star (stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ m) p.1 p.2))]
  have hpt : ∀ z : ℂ,
      radialLocalizationWeight ℱ (conjRealProdEquivLoc z) *
        stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ k) (conjRealProdEquivLoc z).1
          (conjRealProdEquivLoc z).2 *
        star (stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ m)
          (conjRealProdEquivLoc z).1 (conjRealProdEquivLoc z).2) =
      ((ℱ (‖z‖ ^ 2) : ℝ) : ℂ) *
        (Complex.fockMonomial Real.pi k z * star (Complex.fockMonomial Real.pi m z) *
          ((Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ)) := fun z ↦ by
    have hre : (conjRealProdEquivLoc z).1 = z.re := rfl
    have him : (conjRealProdEquivLoc z).2 = -z.im := rfl
    rw [radialLocalizationWeight_apply, hre, him, neg_sq,
      show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    have hk : stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ k) z.re (-z.im) =
        Complex.fockMonomial Real.pi k z / bargmannEta z := by
      rw [eq_div_iff (bargmannEta_ne_zero z), stft_gaussianWindowLp_mul_bargmannEta,
        bargmannTransformPi_twoPiHermiteHilbertBasis]
    have hm : stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ m) z.re (-z.im) =
        Complex.fockMonomial Real.pi m z / bargmannEta z := by
      rw [eq_div_iff (bargmannEta_ne_zero z), stft_gaussianWindowLp_mul_bargmannEta,
        bargmannTransformPi_twoPiHermiteHilbertBasis]
    have heta : bargmannEta z * star (bargmannEta z) =
        ((Real.exp (Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', norm_bargmannEta, ← Complex.ofReal_pow,
        ← Real.exp_natCast_mul]
      congr 2; ring
    have hexp_inv : ((Real.exp (Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ =
        ((Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_mul]
    rw [hk, hm, star_div₀, mul_assoc, div_mul_div_comm, heta, div_eq_mul_inv, hexp_inv]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ radialLocalizationWeight ℱ p *
      stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ k) p.1 p.2 *
      star (stft gaussianWindowLp (TauCeti.twoPiHermiteHilbertBasis ℂ m) p.1 p.2))
      (volume : Measure (ℝ × ℝ)) := by
    have h1 := Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_locIntegrand hW gaussianWindowLp
        (TauCeti.twoPiHermiteHilbertBasis ℂ k) (TauCeti.twoPiHermiteHilbertBasis ℂ m))
    refine h1.congr (.of_forall fun p ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.star_def, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hint_C : Integrable (fun z : ℂ ↦ ((ℱ (‖z‖ ^ 2) : ℝ) : ℂ) *
      (Complex.fockMonomial Real.pi k z * star (Complex.fockMonomial Real.pi m z) *
        ((Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ))) (volume : Measure ℂ) := by
    have h := (measurePreserving_conjRealProdEquivLoc.integrable_comp_emb
      conjRealProdEquivLoc.measurableEmbedding).mpr hint_prod
    exact h.congr (.of_forall hpt)
  let F_C : ℂ → ℂ := fun z ↦ ((ℱ (‖z‖ ^ 2) : ℝ) : ℂ) *
    (Complex.fockMonomial Real.pi k z * star (Complex.fockMonomial Real.pi m z) *
      ((Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ))
  have hpolar_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F_C (Complex.polarCoord.symm p))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hrad' := integrableOn_mul_comp_sq hℱ
    have hmeas_F : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ p.1 • F_C (Complex.polarCoord.symm p))
        ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
      have hmeas_rad : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((p.1 * ℱ (p.1 ^ 2) : ℝ) : ℂ))
          ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
        rw [← Measure.prod_restrict]
        exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hrad'.aestronglyMeasurable).comp_fst
      have hcont_rest : Continuous (fun p : ℝ × ℝ ↦
          Complex.fockMonomial Real.pi k (Complex.polarCoord.symm p) *
            star (Complex.fockMonomial Real.pi m (Complex.polarCoord.symm p)) *
            ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ)) := by
        have hpc : Continuous Complex.polarCoord.symm := by
          have : Complex.polarCoord.symm = fun p : ℝ × ℝ ↦
              (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
            funext p; exact Complex.polarCoord_symm_apply p
          rw [this]; fun_prop
        have hfk : Continuous (Complex.fockMonomial Real.pi k) :=
          (Complex.fockMonomial Real.pi k).continuous
        have hfm : Continuous (Complex.fockMonomial Real.pi m) :=
          (Complex.fockMonomial Real.pi m).continuous
        exact ((hfk.comp hpc).mul (continuous_star.comp (hfm.comp hpc))).mul
          (Complex.continuous_ofReal.comp (by fun_prop))
      refine (hmeas_rad.mul hcont_rest.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p _
      simp only [Pi.mul_apply, F_C, Complex.real_smul, Complex.norm_polarCoord_symm, sq_abs,
        Complex.ofReal_mul]
      ring
    have hfin_F : HasFiniteIntegral (fun p : ℝ × ℝ ↦ p.1 • F_C (Complex.polarCoord.symm p))
        ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
      rw [HasFiniteIntegral]
      have heq : ∫⁻ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
            ‖p.1 • F_C (Complex.polarCoord.symm p)‖ₑ ∂(volume.prod volume) =
          ∫⁻ p : ℝ × ℝ in polarCoord.target,
            ENNReal.ofReal p.1 • ‖F_C (Complex.polarCoord.symm p)‖ₑ := by
        rw [polarCoord_target_eq, Measure.volume_eq_prod]
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
        rw [eNorm_smul, Real.eNorm_eq_ofReal hp.1.le, smul_eq_mul]
      rw [heq]
      exact (Complex.lintegral_comp_polarCoord_symm (fun z ↦ ‖F_C z‖ₑ)).trans_lt
        hint_C.hasFiniteIntegral
    exact ⟨hmeas_F, hfin_F⟩
  have hpolar_eq : ∫ z : ℂ, F_C z =
      ∫ r in Set.Ioi (0 : ℝ), r • ∫ θ in (-Real.pi)..Real.pi, F_C (circleMap 0 r θ) := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target_eq,
      Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hpolar_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [integral_smul, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
      rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
      simp
    rw [hcm]
  rw [integral_congr_ae (.of_forall hpt)]
  change ∫ z : ℂ, F_C z = _
  rw [hpolar_eq]
  have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
      r • ∫ θ in (-Real.pi)..Real.pi, F_C (circleMap 0 r θ) =
      if m = k then
        ((ℱ (r ^ 2) * ((Real.pi * r ^ 2) ^ k / (k.factorial : ℝ) *
          Real.exp (-(Real.pi * r ^ 2))) * (2 * Real.pi * r) : ℝ) : ℂ)
      else 0 := fun r hr ↦ by
    simp only [Set.mem_Ioi] at hr
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
      simp [circleMap, abs_of_pos hr]
    have hintegrand : ∀ θ : ℝ,
        F_C (circleMap 0 r θ) =
        (((ℱ (r ^ 2) * Real.sqrt (Real.pi ^ k / (k.factorial : ℝ)) *
            Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) * r ^ (k + m) *
            Real.exp (-Real.pi * r ^ 2) : ℝ) : ℂ)) *
          Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
      simp only [F_C]
      rw [hnorm θ, Complex.fockMonomial_apply, Complex.fockMonomial_apply, circleMap, zero_add,
        mul_pow, mul_pow, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
        map_pow, Complex.conj_ofReal, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
      have hexp_mul : Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
          Complex.exp ((m : ℂ) * ((θ : ℂ) * -Complex.I)) =
          Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [pow_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
      calc ((ℱ (r ^ 2) : ℝ) : ℂ) *
            (((Real.sqrt (Real.pi ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) *
              ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) *
              (((Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) *
                ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * -Complex.I)))) *
              ((Real.exp (-Real.pi * r ^ 2) : ℝ) : ℂ))
          = ((ℱ (r ^ 2) : ℝ) : ℂ) * ((Real.sqrt (Real.pi ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) *
              ((r : ℂ) ^ k * (r : ℂ) ^ m) * ((Real.exp (-Real.pi * r ^ 2) : ℝ) : ℂ) *
              (Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp ((m : ℂ) * ((θ : ℂ) * -Complex.I))) := by ring
        _ = _ := by rw [hexp_mul]
    simp_rw [hintegrand, intervalIntegral.integral_const_mul, integral_exp_int_mul_I_neg_pi_pi]
    by_cases hmk : m = k
    · subst hmk
      simp only [sub_self, ↓reduceIte, Complex.real_smul]
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) *
          Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) = Real.pi ^ m / (m.factorial : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      rw [mul_pow, ← pow_mul, two_mul m, neg_mul]
      calc r * (ℱ (r ^ 2) * Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) *
            Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) * r ^ (m + m) *
            Real.exp (-(Real.pi * r ^ 2)) * (2 * Real.pi))
          = ℱ (r ^ 2) * ((Real.sqrt (Real.pi ^ m / (m.factorial : ℝ)) *
              Real.sqrt (Real.pi ^ m / (m.factorial : ℝ))) * r ^ (m + m) *
              Real.exp (-(Real.pi * r ^ 2))) * (2 * Real.pi * r) := by ring
        _ = _ := by rw [hsq]; ring
    · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmk)
      simp [hmk, hne]
  rw [setIntegral_congr_fun measurableSet_Ioi hslice]
  have horth : ⟪TauCeti.twoPiHermiteHilbertBasis ℂ m, TauCeti.twoPiHermiteHilbertBasis ℂ k⟫_ℂ =
      if m = k then 1 else 0 :=
    orthonormal_iff_ite.mp (TauCeti.twoPiHermiteHilbertBasis ℂ).orthonormal m k
  rw [horth]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte, mul_one]
    have hofReal := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun r : ℝ ↦ ℱ (r ^ 2) * ((Real.pi * r ^ 2) ^ m / (m.factorial : ℝ) *
        Real.exp (-(Real.pi * r ^ 2))) * (2 * Real.pi * r))
    rw [show (∫ r in Set.Ioi (0 : ℝ), ((ℱ (r ^ 2) * ((Real.pi * r ^ 2) ^ m / (m.factorial : ℝ) *
          Real.exp (-(Real.pi * r ^ 2))) * (2 * Real.pi * r) : ℝ) : ℂ)) =
        ((∫ r in Set.Ioi (0 : ℝ), ℱ (r ^ 2) * ((Real.pi * r ^ 2) ^ m / (m.factorial : ℝ) *
          Real.exp (-(Real.pi * r ^ 2))) * (2 * Real.pi * r) : ℝ) : ℂ) from hofReal]
    congr 1
    rw [radialLocalizationEigenvalue_apply]
    have hcov_inj : InjOn (fun r : ℝ ↦ Real.pi * r ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro a ha b hb hab
      have h1 : a ^ 2 = b ^ 2 := mul_left_cancel₀ Real.pi_ne_zero hab
      exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp h1
    have hcov_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ ↦ Real.pi * x ^ 2) (2 * Real.pi * r)
          (Set.Ioi (0 : ℝ)) r := fun r _ ↦ by
      have hd := ((hasDerivAt_pow 2 r).const_mul Real.pi).hasDerivWithinAt
        (s := Set.Ioi (0 : ℝ))
      convert hd using 1
      ring
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hcov_deriv hcov_inj
      (fun u : ℝ ↦ ℱ (u / Real.pi) * (u ^ m / (m.factorial : ℝ) * Real.exp (-u)))
    rw [image_pi_mul_sq_Ioi_zero] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    simp only [Set.mem_Ioi] at hr
    rw [smul_eq_mul, abs_of_pos (by positivity), mul_div_cancel_left₀ _ Real.pi_ne_zero]
    ring
  · simp [hmk]

private lemma pow_div_factorial_mul_exp_neg_le_one (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ k / (k.factorial : ℝ) * Real.exp (-r) ≤ 1 := by
  have hle : r ^ k / (k.factorial : ℝ) ≤ Real.exp r := by
    have hsum := Real.sum_le_exp_of_nonneg hr (k + 1)
    exact (Finset.single_le_sum (f := fun i ↦ r ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
  calc r ^ k / (k.factorial : ℝ) * Real.exp (-r)
      ≤ Real.exp r * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma pow_div_factorial_mul_exp_neg_le_inv_sqrt {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    r ^ k / (k.factorial : ℝ) * Real.exp (-r) ≤ 1 / Real.sqrt (2 * Real.pi * k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmax : r ^ k * Real.exp (-r) ≤ (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
    have h1 : r / (k : ℝ) ≤ Real.exp (r / (k : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (r / (k : ℝ) - 1)]
    have h2 : (r / (k : ℝ)) ^ k ≤ (Real.exp (r / (k : ℝ) - 1)) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    rw [← Real.exp_natCast_mul, mul_sub, mul_div_cancel₀ _ hk_pos.ne', mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (k : ℝ) ^ k * Real.exp (-r) by positivity)
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hk_pos.ne')] at h3
    refine h3.trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have hst := Stirling.le_factorial_stirling k
  have hst' : Real.sqrt (2 * Real.pi * k) * ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) ≤
      (k.factorial : ℝ) := by
    refine hst.trans_eq' ?_
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg]
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * k) := Real.sqrt_pos.mpr (by positivity)
  calc r ^ k / (k.factorial : ℝ) * Real.exp (-r)
      = (r ^ k * Real.exp (-r)) / (k.factorial : ℝ) := by ring
    _ ≤ ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right hmax hfac_pos.le
    _ ≤ 1 / Real.sqrt (2 * Real.pi * k) := by
        rw [div_le_div_iff₀ hfac_pos hsqrt_pos, one_mul, mul_comm]
        exact hst'

private lemma integrableOn_comp_div_pi {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun r : ℝ ↦ ℱ (r / Real.pi)) (Set.Ioi (0 : ℝ)) volume := by
  have hinj : InjOn (fun r : ℝ ↦ r / Real.pi) (Set.Ioi (0 : ℝ)) := fun a _ b _ hab ↦
    mul_right_cancel₀ (inv_ne_zero Real.pi_ne_zero) (by simpa [div_eq_mul_inv] using hab)
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x / Real.pi)
      (1 / Real.pi) (Set.Ioi (0 : ℝ)) r := fun r _ ↦
    ((hasDerivAt_id r).div_const Real.pi).hasDerivWithinAt
  have himg : (fun r : ℝ ↦ r / Real.pi) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact div_pos hr Real.pi_pos
    · intro hy
      exact ⟨Real.pi * y, mul_pos Real.pi_pos hy, mul_div_cancel_left₀ y Real.pi_ne_zero⟩
  have h1 : IntegrableOn (fun r : ℝ ↦ |1 / Real.pi| • ℱ (r / Real.pi))
      (Set.Ioi (0 : ℝ)) volume := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj, himg]
    exact hℱ
  have h2 : IntegrableOn (fun r : ℝ ↦ Real.pi • (|1 / Real.pi| • ℱ (r / Real.pi)))
      (Set.Ioi (0 : ℝ)) volume := h1.smul Real.pi
  refine h2.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, abs_of_pos (div_pos one_pos Real.pi_pos), ← mul_assoc,
    mul_one_div_cancel Real.pi_ne_zero, one_mul]

private lemma abs_radialLocalizationEigenvalue_le {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) (k : ℕ) :
    |radialLocalizationEigenvalue ℱ k| ≤ ∫ r in Set.Ioi (0 : ℝ), |ℱ (r / Real.pi)| := by
  rw [radialLocalizationEigenvalue_apply, ← Real.norm_eq_abs]
  have hint : IntegrableOn (fun r : ℝ ↦
      ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r))) (Set.Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_comp_div_pi hℱ).norm).mono'
      ((integrableOn_comp_div_pi hℱ).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun r : ℝ ↦
          r ^ k / (k.factorial : ℝ) * Real.exp (-r)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp only [Set.mem_Ioi] at hr
    have hnn : 0 ≤ r ^ k / (k.factorial : ℝ) * Real.exp (-r) := by positivity
    rw [norm_mul, Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_div_factorial_mul_exp_neg_le_one k hr.le)
  calc ‖∫ r in Set.Ioi (0 : ℝ), ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r))‖
      ≤ ∫ r in Set.Ioi (0 : ℝ),
          ‖ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), |ℱ (r / Real.pi)| := by
        refine setIntegral_mono_on hint.norm (integrableOn_comp_div_pi hℱ).norm measurableSet_Ioi
          fun r hr ↦ ?_
        simp only [Set.mem_Ioi] at hr
        have hnn : 0 ≤ r ^ k / (k.factorial : ℝ) * Real.exp (-r) := by positivity
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hnn]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_div_factorial_mul_exp_neg_le_one k hr.le)

/-- Daubechies' eigenvalues converge to `0` as `k → ∞` for every `ℱ ∈ L¹((0, ∞))`. -/
theorem tendsto_radialLocalizationEigenvalue_zero {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    Filter.Tendsto (radialLocalizationEigenvalue ℱ) Filter.atTop (nhds 0) := by
  let C : ℝ := ∫ r in Set.Ioi (0 : ℝ), |ℱ (r / Real.pi)|
  have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
  have hbd : ∀ᶠ k : ℕ in atTop,
      ‖radialLocalizationEigenvalue ℱ k‖ ≤ C * (1 / Real.sqrt (2 * Real.pi * k)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [radialLocalizationEigenvalue_apply]
    have hint : IntegrableOn (fun r : ℝ ↦
        ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r)))
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((integrableOn_comp_div_pi hℱ).norm).mono'
        ((integrableOn_comp_div_pi hℱ).aestronglyMeasurable.mul
          (by fun_prop : Continuous fun r : ℝ ↦
            r ^ k / (k.factorial : ℝ) * Real.exp (-r)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      simp only [Set.mem_Ioi] at hr
      have hnn : 0 ≤ r ^ k / (k.factorial : ℝ) * Real.exp (-r) := by positivity
      rw [norm_mul, Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_div_factorial_mul_exp_neg_le_one k hr.le)
    calc ‖∫ r in Set.Ioi (0 : ℝ), ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r))‖
        ≤ ∫ r in Set.Ioi (0 : ℝ),
            ‖ℱ (r / Real.pi) * (r ^ k / (k.factorial : ℝ) * Real.exp (-r))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Set.Ioi (0 : ℝ), |ℱ (r / Real.pi)| * (1 / Real.sqrt (2 * Real.pi * k)) := by
          refine setIntegral_mono_on hint.norm
            ((integrableOn_comp_div_pi hℱ).norm.mul_const _) measurableSet_Ioi fun r hr ↦ ?_
          simp only [Set.mem_Ioi] at hr
          have hnn : 0 ≤ r ^ k / (k.factorial : ℝ) * Real.exp (-r) := by positivity
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left
            (pow_div_factorial_mul_exp_neg_le_inv_sqrt hk hr) (abs_nonneg _)
      _ = C * (1 / Real.sqrt (2 * Real.pi * k)) := integral_mul_const _ _
  have hlim : Tendsto (fun k : ℕ ↦ C * (1 / Real.sqrt (2 * Real.pi * k))) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * Real.pi * (k : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    simpa [one_div, mul_zero] using
      (tendsto_inv_atTop_zero.comp hsqrt).const_mul C
  exact squeeze_zero_norm' hbd hlim

private def radialEigenvalueSeq {ℱ : ℝ → ℝ} (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun k ↦ ((radialLocalizationEigenvalue ℱ k : ℝ) : ℂ),
    memℓp_infty ⟨∫ r in Set.Ioi (0 : ℝ), |ℱ (r / Real.pi)|, by
      rintro _ ⟨k, rfl⟩
      simpa [Complex.norm_real, Real.norm_eq_abs] using abs_radialLocalizationEigenvalue_le hℱ k⟩⟩

private lemma localizationOperator_radial_eq_conj_diagonal {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp =
      ((TauCeti.twoPiHermiteHilbertBasis ℂ).repr.symm.toLinearIsometry.toContinuousLinearMap.comp
        (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ))).comp
        (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.toLinearIsometry.toContinuousLinearMap := by
  let b := TauCeti.twoPiHermiteHilbertBasis ℂ
  let P := localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp
  let Q := (b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
      (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ))).comp
      b.repr.toLinearIsometry.toContinuousLinearMap
  have hbasis : ∀ k : ℕ, P (b k) = Q (b k) := fun k ↦ by
    change localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp (b k) =
      b.repr.symm (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ) (b.repr (b k)))
    rw [localizationOperator_radial_apply_twoPiHermiteHilbertBasis hℱ, HilbertBasis.repr_self,
      lp.diagonalCLM_single, mul_one,
      show (radialEigenvalueSeq hℱ : ℕ → ℂ) k = ((radialLocalizationEigenvalue ℱ k : ℝ) : ℂ) • 1
        from by simp [radialEigenvalueSeq],
      lp.single_smul, map_smul, HilbertBasis.repr_symm_single]
  apply ContinuousLinearMap.ext
  intro f
  have hsum := b.hasSum_repr f
  have hP := hsum.map P P.continuous
  have hQ := hsum.map Q Q.continuous
  refine hP.unique ?_
  simpa only [Function.comp_def, map_smul, hbasis] using hQ

/-- Compactness of Daubechies' radial localization operator with Gaussian window. -/
theorem isCompactOperator_localizationOperator_radial {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    IsCompactOperator (localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp) := by
  rw [localizationOperator_radial_eq_conj_diagonal hℱ]
  have hlim : Tendsto (fun k : ℕ ↦ ‖radialEigenvalueSeq hℱ k‖) cofinite (nhds 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa [radialEigenvalueSeq, Complex.norm_real] using
      (tendsto_radialLocalizationEigenvalue_zero hℱ).norm
  have hcomp : IsCompactOperator (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ)) :=
    lp.isCompactOperator_diagonalCLM (radialEigenvalueSeq hℱ) hlim
  let b := TauCeti.twoPiHermiteHilbertBasis ℂ
  exact (hcomp.clm_comp b.repr.symm.toLinearIsometry.toContinuousLinearMap).comp_clm
    b.repr.toLinearIsometry.toContinuousLinearMap

/-- Exact operator norm of Daubechies' radial localization operator with Gaussian window:
`‖localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp‖ = ⨆ k, |λ_k(ℱ)|`. -/
theorem opNorm_localizationOperator_radial {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    ‖localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp‖ =
      ⨆ k : ℕ, |radialLocalizationEigenvalue ℱ k| := by
  let b := TauCeti.twoPiHermiteHilbertBasis ℂ
  have hnorm_eq :
      ‖(b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
          (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ))).comp
          b.repr.toLinearIsometry.toContinuousLinearMap‖ =
        ‖lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ)‖ := by
    have h1 := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
      (b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
        (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ)))
      b.repr
    have h2 :
        ‖b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
          (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ))‖ =
        ‖lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ)‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        simpa using ContinuousLinearMap.le_opNorm
          (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ)) x
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        simpa using ContinuousLinearMap.le_opNorm
          (b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
            (lp.diagonalCLM (p := 2) (radialEigenvalueSeq hℱ))) x
    exact h1.trans h2
  rw [localizationOperator_radial_eq_conj_diagonal hℱ, hnorm_eq, lp.norm_diagonalCLM,
    lp.norm_eq_ciSup]
  simp [radialEigenvalueSeq, Complex.norm_real, Real.norm_eq_abs]

private lemma radialLocalizationEigenvalue_nonneg {ℱ : ℝ → ℝ}
    (hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ ℱ r) (k : ℕ) :
    0 ≤ radialLocalizationEigenvalue ℱ k := by
  rw [radialLocalizationEigenvalue_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
  simp only [Set.mem_Ioi] at hr
  have hr' : r / Real.pi ∈ Set.Ioi (0 : ℝ) := div_pos hr Real.pi_pos
  exact mul_nonneg (hnn _ hr') (by positivity)

/-- Operator norm formula for nonnegative radial profiles `ℱ ≥ 0` on `(0, ∞)`. -/
theorem opNorm_localizationOperator_radial_nonneg {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) (hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ ℱ r) :
    ‖localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp‖ =
      ⨆ k : ℕ, radialLocalizationEigenvalue ℱ k := by
  rw [opNorm_localizationOperator_radial hℱ]
  congr 1
  ext k
  exact abs_of_nonneg (radialLocalizationEigenvalue_nonneg hnn k)

/-- For a nonnegative profile `ℱ ∈ L¹((0, ∞))`, the operator norm of the radial localization
operator is attained at some Daubechies--Hermite eigenmode `k`. -/
theorem exists_eq_opNorm_localizationOperator_radial_nonneg {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) (hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ ℱ r) :
    ∃ k : ℕ, ‖localizationOperator (radialLocalizationWeight ℱ) gaussianWindowLp‖ =
      radialLocalizationEigenvalue ℱ k := by
  rw [opNorm_localizationOperator_radial_nonneg hℱ hnn]
  let a : ℕ → ℝ := radialLocalizationEigenvalue ℱ
  have ha_nn : ∀ k, 0 ≤ a k := radialLocalizationEigenvalue_nonneg hnn
  by_cases hzero : ∀ k, a k = 0
  · exact ⟨0, by simp [a, hzero]⟩
  · push Not at hzero
    obtain ⟨k₀, hk₀⟩ := hzero
    have hpos : 0 < a k₀ := lt_of_le_of_ne (ha_nn k₀) (Ne.symm hk₀)
    have hev : ∀ᶠ k : ℕ in atTop, a k < a k₀ :=
      (tendsto_radialLocalizationEigenvalue_zero hℱ).eventually (gt_mem_nhds hpos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let s : Finset ℕ := Finset.range (max N (k₀ + 1))
    have hk₀_mem : k₀ ∈ s := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀)
      (le_max_right N (k₀ + 1)))
    obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image s a ⟨k₀, hk₀_mem⟩
    have hle : ∀ n : ℕ, a n ≤ a k := fun n ↦ by
      by_cases hn : n ∈ s
      · exact hk_max n hn
      · have hge : N ≤ n := by
          simp only [s, Finset.mem_range, not_lt, max_le_iff] at hn
          exact hn.1
        exact (hN n hge).le.trans (hk_max k₀ hk₀_mem)
    exact ⟨k, le_antisymm (ciSup_le hle) (le_ciSup ⟨a k, by rintro _ ⟨n, rfl⟩; exact hle n⟩ k)⟩

/-- Eigenvalue formula for radial indicator profiles `1_E` (`E ⊆ [0, ∞)` measurable):
`λ_k(1_E) = ∫ r in π • E, r^k / k! * exp (-r) dr`. -/
theorem radialLocalizationEigenvalue_indicator {E : Set ℝ} (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ici (0 : ℝ)) (k : ℕ) :
    radialLocalizationEigenvalue (Set.indicator E (fun _ ↦ (1 : ℝ))) k =
      ∫ r in (Real.pi • E), r ^ k / (k.factorial : ℝ) * Real.exp (-r) := by
  rw [radialLocalizationEigenvalue_apply]
  have hmem : ∀ r : ℝ, r / Real.pi ∈ E ↔ r ∈ Real.pi • E := fun r ↦ by
    constructor
    · intro hr
      exact ⟨r / Real.pi, hr, mul_div_cancel₀ r Real.pi_ne_zero⟩
    · rintro ⟨x, hx, rfl⟩
      dsimp only [smul_eq_mul]
      rwa [mul_div_cancel_left₀ x Real.pi_ne_zero]
  have hind : ∀ r : ℝ,
      Set.indicator E (fun _ ↦ (1 : ℝ)) (r / Real.pi) *
        (r ^ k / (k.factorial : ℝ) * Real.exp (-r)) =
      Set.indicator (Real.pi • E)
        (fun u ↦ u ^ k / (k.factorial : ℝ) * Real.exp (-u)) r := fun r ↦ by
    by_cases hr : r ∈ Real.pi • E
    · rw [Set.indicator_of_mem ((hmem r).mpr hr), Set.indicator_of_mem hr, one_mul]
    · rw [Set.indicator_of_notMem (mt (hmem r).mp hr), Set.indicator_of_notMem hr, zero_mul]
  have hmeas : MeasurableSet (Real.pi • E) := by
    have heq : Real.pi • E = (fun r : ℝ ↦ r / Real.pi) ⁻¹' E := by
      ext r; exact (hmem r).symm
    rw [heq]
    exact hE.preimage (measurable_id.div_const Real.pi)
  simp_rw [hind]
  rw [setIntegral_indicator hmeas]
  refine setIntegral_congr_set ?_
  have hdiff : ((Set.Ioi (0 : ℝ) ∩ (Real.pi • E) : Set ℝ) ∆ (Real.pi • E)) ⊆ {0} := by
    intro r hr
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_singleton_iff] at hr ⊢
    rcases hr with ⟨⟨_, h2⟩, h3⟩ | ⟨⟨x, hx, rfl⟩, hnot⟩
    · exact False.elim (h3 h2)
    · have hx0 : 0 ≤ x := hsub hx
      have hle : ¬ 0 < Real.pi * x := fun hpos ↦ hnot ⟨hpos, ⟨x, hx, rfl⟩⟩
      exact le_antisymm (not_lt.mp hle) (mul_nonneg Real.pi_pos.le hx0)
  rw [ae_eq_set]
  have hnull : volume ((Set.Ioi (0 : ℝ) ∩ (Real.pi • E) : Set ℝ) ∆ (Real.pi • E)) = 0 :=
    measure_mono_null hdiff (by simp)
  exact ⟨measure_mono_null Set.subset_union_left hnull,
    measure_mono_null Set.subset_union_right hnull⟩

/-- Concrete disk benchmark: for a disk of radius `R` in phase space (`E = [0, R²]`), the
principal Gaussian localization eigenvalue equals `1 - exp (-π R²)`. -/
theorem radialLocalizationEigenvalue_indicator_Icc_zero (R : ℝ) :
    radialLocalizationEigenvalue
      (Set.indicator (Set.Icc (0 : ℝ) (R ^ 2)) (fun _ ↦ (1 : ℝ))) 0 =
      1 - Real.exp (-(Real.pi * R ^ 2)) := by
  rw [radialLocalizationEigenvalue_indicator measurableSet_Icc Set.Icc_subset_Ici_self 0]
  have hsmul : Real.pi • Set.Icc (0 : ℝ) (R ^ 2) = Set.Icc (0 : ℝ) (Real.pi * R ^ 2) := by
    ext r
    simp only [Set.mem_smul_set, Set.mem_Icc, smul_eq_mul]
    constructor
    · rintro ⟨x, ⟨hx0, hxR⟩, rfl⟩
      exact ⟨mul_nonneg Real.pi_pos.le hx0, mul_le_mul_of_nonneg_left hxR Real.pi_pos.le⟩
    · rintro ⟨hr0, hrR⟩
      exact ⟨r / Real.pi, ⟨div_nonneg hr0 Real.pi_pos.le,
        (div_le_iff₀ Real.pi_pos).mpr (by linarith)⟩, mul_div_cancel₀ r Real.pi_ne_zero⟩
  rw [hsmul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi * R ^ 2)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (Real.pi * R ^ 2),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-r)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) r := (hasDerivAt_id r).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-r) * (-1)) r := h1.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (-(Real.exp (-r) * (-1))) r := h2.neg
    simpa using h3
  have hcont : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-r)) volume 0 (Real.pi * R ^ 2) :=
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-r)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp
  ring

end Gabor
