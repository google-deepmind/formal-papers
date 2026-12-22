module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Trigonometric Expectations and Stein–Wick Identities

Unconditional closed-form expectations of trigonometric and polynomial-trigonometric functionals
of jointly Gaussian real random variables, built on Mathlib's `HasGaussianLaw` and
`TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal`.

## Main declarations

- **First-order trigonometric expectations**: `ProbabilityTheory.integral_cos_of_hasGaussianLaw`,
  `integral_cos_of_hasGaussianLaw_centered`, `integral_sin_of_hasGaussianLaw`,
  `integral_sin_of_hasGaussianLaw_centered`.
- **Bivariate sine-product expectations**:
  `ProbabilityTheory.integral_sin_mul_sin_of_hasGaussianLaw`,
  `integral_sin_mul_sin_of_hasGaussianLaw_eq_sinh`,
  `integral_sin_mul_sin_of_hasGaussianLaw_cov`.
- **Stein–Wick trigonometric identities**:
  `ProbabilityTheory.integrable_mul_sin_of_hasGaussianLaw`,
  `integral_mul_sin_of_hasGaussianLaw`, `integrable_mul_mul_cos_of_hasGaussianLaw`,
  `integral_mul_mul_cos_of_hasGaussianLaw`,
  `integrable_mul_mul_sin_mul_sin_of_hasGaussianLaw`,
  `integral_mul_mul_sin_mul_sin_of_hasGaussianLaw`,
  `integral_mul_mul_sin_mul_sin_of_hasGaussianLaw_cov`.
- **Non-degenerate correlated witness**:
  `ProbabilityTheory.exists_nontrivial_gaussianTrigonometric_witness`.

## References

* Humberto C. F. Lemos, Emmanuel Pereira, *Heat Current Properties of a Rotor Chain Type Model
  with Next-Nearest-Neighbor Interactions*, arXiv:2309.03328 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. First-Order Gaussian Trigonometric Expectations -/

section FirstOrder

private lemma integrable_cexp_mul_I_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    Integrable (fun ω ↦ Complex.exp ((Z ω : ℂ) * Complex.I)) P := by
  have := hZ.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun ω ↦ Complex.exp ((Z ω : ℂ) * Complex.I)) P :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
      continuous_const)).measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm (.of_forall fun ω ↦ ?_)
  rw [Complex.norm_exp]; simp

private lemma integral_cexp_mul_I_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    ∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂P =
      Complex.exp ((-Var[Z; P] / 2 : ℝ) + (∫ ω, Z ω ∂P : ℝ) * Complex.I) := by
  have := hZ.isProbabilityMeasure
  have h1 : ∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂P = charFun (P.map Z) 1 := by
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]; simp [one_mul]
  rw [h1, hZ.map_eq_gaussianReal, charFun_gaussianReal]
  have hvar : (Var[Z; P].toNNReal : ℝ) = Var[Z; P] := Real.coe_toNNReal _ (variance_nonneg Z P)
  congr 1; simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, hvar]; push_cast; ring

/-- Expectation of `Real.cos (Z ω)` for a real Gaussian random variable `Z`:
`∫ ω, Real.cos (Z ω) ∂P = Real.cos (∫ ω, Z ω ∂P) * Real.exp (-Var[Z; P] / 2)`. -/
theorem integral_cos_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    ∫ ω, Real.cos (Z ω) ∂P = Real.cos (∫ ω, Z ω ∂P) * Real.exp (-Var[Z; P] / 2) := by
  have hre : (∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂P).re = ∫ ω, Real.cos (Z ω) ∂P := by
    simpa [Complex.exp_re] using (integral_re (integrable_cexp_mul_I_of_hasGaussianLaw hZ)).symm
  rw [← hre, integral_cexp_mul_I_of_hasGaussianLaw hZ, Complex.exp_re]; simp [mul_comm]

/-- Expectation of `Real.cos (Z ω)` for a centered real Gaussian random variable `Z`. -/
theorem integral_cos_of_hasGaussianLaw_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, Real.cos (Z ω) ∂P = Real.exp (-Var[Z; P] / 2) := by
  rw [integral_cos_of_hasGaussianLaw hZ, hmean, Real.cos_zero, one_mul]

/-- Expectation of `Real.sin (Z ω)` for a real Gaussian random variable `Z`:
`∫ ω, Real.sin (Z ω) ∂P = Real.sin (∫ ω, Z ω ∂P) * Real.exp (-Var[Z; P] / 2)`. -/
theorem integral_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    ∫ ω, Real.sin (Z ω) ∂P = Real.sin (∫ ω, Z ω ∂P) * Real.exp (-Var[Z; P] / 2) := by
  have him : (∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂P).im = ∫ ω, Real.sin (Z ω) ∂P := by
    simpa [Complex.exp_im] using (integral_im (integrable_cexp_mul_I_of_hasGaussianLaw hZ)).symm
  rw [← him, integral_cexp_mul_I_of_hasGaussianLaw hZ, Complex.exp_im]; simp [mul_comm]

/-- Expectation of `Real.sin (Z ω)` vanishes for a centered real Gaussian random variable `Z`. -/
theorem integral_sin_of_hasGaussianLaw_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, Real.sin (Z ω) ∂P = 0 := by
  rw [integral_sin_of_hasGaussianLaw hZ, hmean, Real.sin_zero, zero_mul]

end FirstOrder

/-! ### 2. Bivariate Sine-Product Expectations -/

section SineProduct

private lemma integrable_cos_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    Integrable (fun ω ↦ Real.cos (Z ω)) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) hZ.cos.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (Z ω)

private lemma integral_sub_zero_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hYmean : ∫ ω, Y ω ∂P = 0) : ∫ ω, (X ω - Y ω) ∂P = 0 := by
  rw [integral_sub hXY.fst.integrable hXY.snd.integrable, hXmean, hYmean, sub_zero]

private lemma integral_add_zero_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hYmean : ∫ ω, Y ω ∂P = 0) : ∫ ω, (X ω + Y ω) ∂P = 0 := by
  rw [integral_add hXY.fst.integrable hXY.snd.integrable, hXmean, hYmean, add_zero]

/-- Expectation of `Real.sin (X ω) * Real.sin (Y ω)` for centered jointly Gaussian `(X, Y)`,
expressed in terms of `Var[X - Y; P]` and `Var[X + Y; P]`. -/
theorem integral_sin_mul_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hYmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P =
      (1 / 2 : ℝ) * (Real.exp (-Var[X - Y; P] / 2) - Real.exp (-Var[X + Y; P] / 2)) := by
  have := hXY.isProbabilityMeasure
  have hfun : (fun ω ↦ Real.sin (X ω) * Real.sin (Y ω)) =
      fun ω ↦ (1 / 2 : ℝ) * (Real.cos (X ω - Y ω) - Real.cos (X ω + Y ω)) := by
    ext ω; linarith [Real.two_mul_sin_mul_sin (X ω) (Y ω)]
  rw [hfun, integral_const_mul, integral_sub
    (integrable_cos_of_aemeasurable hXY.fun_sub.aemeasurable)
    (integrable_cos_of_aemeasurable hXY.fun_add.aemeasurable),
    integral_cos_of_hasGaussianLaw_centered hXY.fun_sub
      (integral_sub_zero_of_hasGaussianLaw hXY hXmean hYmean),
    integral_cos_of_hasGaussianLaw_centered hXY.fun_add
      (integral_add_zero_of_hasGaussianLaw hXY hXmean hYmean)]
  rfl

/-- Hyperbolic-sine formula for `∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P` of centered jointly
Gaussian `(X, Y)`. -/
theorem integral_sin_mul_sin_of_hasGaussianLaw_eq_sinh {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hYmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P =
      Real.exp (-(Var[X; P] + Var[Y; P]) / 2) * Real.sinh (cov[X, Y; P]) := by
  have := hXY.isProbabilityMeasure
  have hX2 : MemLp X 2 P := hXY.fst.memLp_two
  have hY2 : MemLp Y 2 P := hXY.snd.memLp_two
  rw [integral_sin_mul_sin_of_hasGaussianLaw hXY hXmean hYmean,
    variance_sub hX2 hY2, variance_add hX2 hY2, Real.sinh_eq]
  have hsub : -(Var[X; P] - 2 * cov[X, Y; P] + Var[Y; P]) / 2 =
      -(Var[X; P] + Var[Y; P]) / 2 + cov[X, Y; P] := by ring
  have hadd : -(Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P]) / 2 =
      -(Var[X; P] + Var[Y; P]) / 2 + (-cov[X, Y; P]) := by ring
  rw [hsub, hadd, Real.exp_add, Real.exp_add]; ring

/-- Expanded variance/covariance formula for `∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P` of
centered jointly Gaussian `(X, Y)`. -/
theorem integral_sin_mul_sin_of_hasGaussianLaw_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXmean : ∫ ω, X ω ∂P = 0) (hYmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P =
      (1 / 2 : ℝ) *
        (Real.exp (-(Var[X; P] - 2 * cov[X, Y; P] + Var[Y; P]) / 2) -
          Real.exp (-(Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P]) / 2)) := by
  have := hXY.isProbabilityMeasure
  rw [integral_sin_mul_sin_of_hasGaussianLaw hXY hXmean hYmean,
    variance_sub hXY.fst.memLp_two hXY.snd.memLp_two,
    variance_add hXY.fst.memLp_two hXY.snd.memLp_two]

end SineProduct

/-! ### 3. Stein–Wick Gaussian Trigonometric Identities -/

section SteinWick

private lemma integral_cos_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, Real.cos x ∂(gaussianReal 0 v) = Real.exp (-(v : ℝ) / 2) := by
  simpa [integral_id_gaussianReal, variance_id_gaussianReal] using
    integral_cos_of_hasGaussianLaw_centered (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v))
      (by simp)

private lemma integrable_id_mul_sin_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x * Real.sin x) (gaussianReal 0 v) := by
  refine (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono' (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one x)

private lemma integral_id_mul_sin_gaussianReal (v : ℝ≥0) :
    ∫ x, x * Real.sin x ∂(gaussianReal 0 v) = (v : ℝ) * Real.exp (-(v : ℝ) / 2) := by
  have hxf : Integrable (fun x : ℝ ↦ (x - 0) * Real.sin x) (gaussianReal 0 v) := by
    simpa using integrable_id_mul_sin_gaussianReal v
  have hdf : Integrable (deriv Real.sin) (gaussianReal 0 v) := by
    rw [Real.deriv_sin]; exact integrable_cos_of_aemeasurable measurable_id'.aemeasurable
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 v Real.sin Real.differentiable_sin hxf hdf
  simp only [sub_zero, Real.deriv_sin] at hibp
  rw [hibp, integral_cos_gaussianReal_zero v]

private lemma integral_sq_mul_cos_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 2 * Real.cos x ∂(gaussianReal 0 v) =
      ((v : ℝ) - (v : ℝ) ^ 2) * Real.exp (-(v : ℝ) / 2) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.cos x
  have hderiv : deriv f = fun x ↦ Real.cos x - x * Real.sin x := by
    ext x
    have hd : HasDerivAt f (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    convert hd.deriv using 1; ring
  have hxf : Integrable (fun x : ℝ ↦ (x - 0) * f x) (gaussianReal 0 v) := by
    refine ((memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq).mono' (by fun_prop)
      (.of_forall fun x ↦ ?_)
    simp only [f, sub_zero, Real.norm_eq_abs, abs_mul]
    calc |x| * (|x| * |Real.cos x|) ≤ |x| * (|x| * 1) := by gcongr; exact Real.abs_cos_le_one x
      _ = x ^ 2 := by rw [mul_one, ← sq, sq_abs]
  have hcos_int :=
    integrable_cos_of_aemeasurable (P := gaussianReal 0 v) measurable_id'.aemeasurable
  have hdf : Integrable (deriv f) (gaussianReal 0 v) := by
    rw [hderiv]; exact hcos_int.sub (integrable_id_mul_sin_gaussianReal v)
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 v f (by fun_prop) hxf hdf
  have hlhs : (fun x : ℝ ↦ (x - 0) * f x) = fun x ↦ x ^ 2 * Real.cos x := by
    ext x; simp [f, pow_two, mul_assoc]
  rw [hlhs, hderiv, integral_sub hcos_int (integrable_id_mul_sin_gaussianReal v),
    integral_cos_gaussianReal_zero v, integral_id_mul_sin_gaussianReal v] at hibp
  rw [hibp]; ring

private lemma ae_eq_zero_of_variance_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hZmean : ∫ ω, Z ω ∂P = 0)
    (hvar : Var[Z; P] = 0) : Z =ᵐ[P] fun _ ↦ (0 : ℝ) := by
  have := hZ.isProbabilityMeasure
  filter_upwards [ae_eq_integral_of_variance_eq_zero hZ.memLp_two hvar] with ω hω
  simpa [hZmean] using hω

private lemma covariance_eq_zero_of_ae_eq_zero_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U Z : Ω → ℝ} (hZmean : ∫ ω, Z ω ∂P = 0)
    (hZ0 : Z =ᵐ[P] fun _ ↦ (0 : ℝ)) : cov[U, Z; P] = 0 := by
  rw [covariance, hZmean]
  have h0 : (fun ω ↦ (U ω - ∫ ω', U ω' ∂P) * (Z ω - 0)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hZ0] with ω hω; simp [hω]
  rw [integral_congr_ae h0, integral_zero]

private lemma strongDual_prod_apply (L : StrongDual ℝ (ℝ × ℝ)) (x y : ℝ) :
    L (x, y) = L (1, 0) * x + L (0, 1) * y := by
  have hxy : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by ext <;> simp
  rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y]

private lemma strongDual_real_apply (L : StrongDual ℝ ℝ) (z : ℝ) :
    L z = L 1 * z := by
  have hz : z = z • (1 : ℝ) := by simp
  conv_lhs => rw [hz, map_smul, smul_eq_mul, mul_comm]

private lemma cov_orthogonal_proj_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℝ} (hU : HasGaussianLaw U P) (hZ : HasGaussianLaw Z P) (hvar : Var[Z; P] ≠ 0) :
    cov[fun ω ↦ U ω - (cov[U, Z; P] / Var[Z; P]) * Z ω, Z; P] = 0 := by
  have := hZ.isProbabilityMeasure
  rw [show (fun ω ↦ U ω - (cov[U, Z; P] / Var[Z; P]) * Z ω) =
      U - fun ω ↦ (cov[U, Z; P] / Var[Z; P]) * Z ω from rfl,
    covariance_sub_left hU.memLp_two (hZ.memLp_two.const_mul _) hZ.memLp_two,
    covariance_const_mul_left, covariance_self hZ.aemeasurable, div_mul_cancel₀ _ hvar, sub_self]

private lemma integral_sub_const_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℝ} (hU : HasGaussianLaw U P) (hZ : HasGaussianLaw Z P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hZmean : ∫ ω, Z ω ∂P = 0) (c : ℝ) :
    ∫ ω, (U ω - c * Z ω) ∂P = 0 := by
  rw [integral_sub hU.integrable (hZ.integrable.const_mul c), integral_const_mul,
    hUmean, hZmean, mul_zero, sub_zero]

/-- Integrability of `U ω * Real.sin (Z ω)` when `U` is Gaussian and `Z` is a.e. measurable. -/
theorem integrable_mul_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℝ} (hU : HasGaussianLaw U P) (hZ : AEMeasurable Z P) :
    Integrable (fun ω ↦ U ω * Real.sin (Z ω)) P := by
  have := hU.isProbabilityMeasure
  refine hU.integrable.norm.mono' (hU.aemeasurable.mul hZ.sin).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Stein trigonometric identity: for centered jointly Gaussian `(U, Z)`,
`∫ ω, U ω * Real.sin (Z ω) ∂P = cov[U, Z; P] * Real.exp (-Var[Z; P] / 2)`. -/
theorem integral_mul_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℝ} (hUZ : HasGaussianLaw (fun ω ↦ (U ω, Z ω)) P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hZmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, U ω * Real.sin (Z ω) ∂P = cov[U, Z; P] * Real.exp (-Var[Z; P] / 2) := by
  have := hUZ.isProbabilityMeasure
  have hU : HasGaussianLaw U P := hUZ.fst
  have hZ : HasGaussianLaw Z P := hUZ.snd
  by_cases hvar : Var[Z; P] = 0
  · have hZ0 : Z =ᵐ[P] fun _ ↦ (0 : ℝ) := ae_eq_zero_of_variance_eq_zero hZ hZmean hvar
    have hcov0 : cov[U, Z; P] = 0 := covariance_eq_zero_of_ae_eq_zero_right hZmean hZ0
    have hlhs0 : (fun ω ↦ U ω * Real.sin (Z ω)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hZ0] with ω hω
      simp [hω]
    rw [integral_congr_ae hlhs0, integral_zero, hcov0, zero_mul]
  · let a : ℝ := cov[U, Z; P] / Var[Z; P]
    let Uperp : Ω → ℝ := fun ω ↦ U ω - a * Z ω
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hUpZ : HasGaussianLaw (fun ω ↦ (Uperp ω, Z ω)) P := by
      simpa [L, Uperp] using hUZ.map_fun L
    have hUp : HasGaussianLaw Uperp P := hUpZ.fst
    have hcovUp : cov[Uperp, Z; P] = 0 := cov_orthogonal_proj_eq_zero hU hZ hvar
    have hUp_mean : ∫ ω, Uperp ω ∂P = 0 :=
      integral_sub_const_mul_eq_zero hU hZ hUmean hZmean a
    have hindep : IndepFun Uperp (fun ω ↦ Real.sin (Z ω)) P :=
      (hUpZ.indepFun_of_covariance_eq_zero hcovUp).comp measurable_id Real.measurable_sin
    have hperp_int : ∫ ω, Uperp ω * Real.sin (Z ω) ∂P = 0 := by
      rw [show (fun ω ↦ Uperp ω * Real.sin (Z ω)) = Uperp * (fun ω ↦ Real.sin (Z ω)) from rfl,
        hindep.integral_mul_eq_mul_integral hUp.aemeasurable.aestronglyMeasurable
          hZ.aemeasurable.sin.aestronglyMeasurable,
        hUp_mean, zero_mul]
    have hZsin_int :
        ∫ ω, Z ω * Real.sin (Z ω) ∂P = Var[Z; P] * Real.exp (-Var[Z; P] / 2) := by
      have hmap : ∫ ω, Z ω * Real.sin (Z ω) ∂P = ∫ x, x * Real.sin x ∂(P.map Z) := by
        rw [integral_map hZ.aemeasurable (by fun_prop)]
      rw [hmap, hZ.map_eq_gaussianReal, hZmean, integral_id_mul_sin_gaussianReal,
        Real.coe_toNNReal _ (variance_nonneg Z P)]
    have hsplit : (fun ω ↦ U ω * Real.sin (Z ω)) =
        fun ω ↦ Uperp ω * Real.sin (Z ω) + a * (Z ω * Real.sin (Z ω)) := by
      ext ω; simp [Uperp]; ring
    rw [hsplit, integral_add (integrable_mul_sin_of_hasGaussianLaw hUp hZ.aemeasurable)
      ((integrable_mul_sin_of_hasGaussianLaw hZ hZ.aemeasurable).const_mul a),
      integral_const_mul, hperp_int, zero_add, hZsin_int]
    simp only [a]; rw [← mul_assoc, div_mul_cancel₀ _ hvar]

/-- Integrability of `U ω * V ω * Real.cos (Z ω)` when `U, V` are Gaussian and `Z` is a.e.
measurable. -/
theorem integrable_mul_mul_cos_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V Z : Ω → ℝ} (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P)
    (hZ : AEMeasurable Z P) :
    Integrable (fun ω ↦ U ω * V ω * Real.cos (Z ω)) P := by
  have := hU.isProbabilityMeasure
  refine (hU.memLp_two.integrable_mul hV.memLp_two).norm.mono'
    ((hU.aemeasurable.mul hV.aemeasurable).mul hZ.cos).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma integral_perp_mul_Z_cos_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W Z : Ω → ℝ} (hW : HasGaussianLaw W P) (hZ : HasGaussianLaw Z P)
    (hWmean : ∫ ω, W ω ∂P = 0) (hindep : IndepFun W Z P) :
    ∫ ω, W ω * (Z ω * Real.cos (Z ω)) ∂P = 0 := by
  have hind := hindep.comp (φ := id) (ψ := fun z : ℝ ↦ z * Real.cos z) measurable_id (by fun_prop)
  have hm : ∫ ω, W ω * (Z ω * Real.cos (Z ω)) ∂P =
      (∫ ω, W ω ∂P) * ∫ ω, Z ω * Real.cos (Z ω) ∂P := by
    simpa [Function.comp_def] using hind.integral_mul_eq_mul_integral
      hW.aemeasurable.aestronglyMeasurable
      (hZ.aemeasurable.mul hZ.aemeasurable.cos).aestronglyMeasurable
  rw [hm, hWmean, zero_mul]

/-- Second-order Gaussian Stein–Wick identity: for centered jointly Gaussian `(U, V, Z)`,
`∫ ω, U ω * V ω * Real.cos (Z ω) ∂P =
(cov[U, V; P] - cov[U, Z; P] * cov[V, Z; P]) * Real.exp (-Var[Z; P] / 2)`. -/
theorem integral_mul_mul_cos_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V Z : Ω → ℝ} (hUVZ : HasGaussianLaw (fun ω ↦ (U ω, V ω, Z ω)) P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hVmean : ∫ ω, V ω ∂P = 0) (hZmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, U ω * V ω * Real.cos (Z ω) ∂P =
      (cov[U, V; P] - cov[U, Z; P] * cov[V, Z; P]) * Real.exp (-Var[Z; P] / 2) := by
  have := hUVZ.isProbabilityMeasure
  have hU : HasGaussianLaw U P := hUVZ.fst
  have hV : HasGaussianLaw V P := hUVZ.snd.fst
  have hZ : HasGaussianLaw Z P := hUVZ.snd.snd
  by_cases hvar : Var[Z; P] = 0
  · have hZ0 : Z =ᵐ[P] fun _ ↦ (0 : ℝ) := ae_eq_zero_of_variance_eq_zero hZ hZmean hvar
    have hcovU0 : cov[U, Z; P] = 0 := covariance_eq_zero_of_ae_eq_zero_right hZmean hZ0
    have hlhs : (fun ω ↦ U ω * V ω * Real.cos (Z ω)) =ᵐ[P] fun ω ↦ U ω * V ω := by
      filter_upwards [hZ0] with ω hω; simp [hω]
    have hcovUV : cov[U, V; P] = ∫ ω, U ω * V ω ∂P := by
      rw [covariance_eq_sub hU.memLp_two hV.memLp_two, hUmean, hVmean, mul_zero, sub_zero]; rfl
    rw [integral_congr_ae hlhs, hcovU0, zero_mul, sub_zero, hvar, hcovUV]; simp
  · let a : ℝ := cov[U, Z; P] / Var[Z; P]
    let b : ℝ := cov[V, Z; P] / Var[Z; P]
    let Uperp : Ω → ℝ := fun ω ↦ U ω - a * Z ω
    let Vperp : Ω → ℝ := fun ω ↦ V ω - b * Z ω
    let pU := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let pV := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let pZ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hUVpZ : HasGaussianLaw (fun ω ↦ ((Uperp ω, Vperp ω), Z ω)) P := by
      simpa [pU, pV, pZ, Uperp, Vperp] using
        hUVZ.map_fun (((pU - a • pZ).prod (pV - b • pZ)).prod pZ)
    have hUp : HasGaussianLaw Uperp P := hUVpZ.fst.fst
    have hVp : HasGaussianLaw Vperp P := hUVpZ.fst.snd
    have hcovUp : cov[Uperp, Z; P] = 0 := cov_orthogonal_proj_eq_zero hU hZ hvar
    have hcovVp : cov[Vperp, Z; P] = 0 := cov_orthogonal_proj_eq_zero hV hZ hvar
    have hindep : IndepFun (fun ω ↦ (Uperp ω, Vperp ω)) Z P := by
      refine hUVpZ.indepFun_of_covariance_strongDual fun L₁ L₂ ↦ ?_
      have hL1 : L₁ ∘ (fun ω ↦ (Uperp ω, Vperp ω)) =
          (fun ω ↦ L₁ (1, 0) * Uperp ω) + (fun ω ↦ L₁ (0, 1) * Vperp ω) := by
        ext ω; exact strongDual_prod_apply L₁ (Uperp ω) (Vperp ω)
      have hL2 : L₂ ∘ Z = fun ω ↦ L₂ 1 * Z ω := by
        ext ω; exact strongDual_real_apply L₂ (Z ω)
      rw [hL1, hL2, covariance_add_left (hUp.memLp_two.const_mul _)
        (hVp.memLp_two.const_mul _) (hZ.memLp_two.const_mul _),
        covariance_const_mul_left, covariance_const_mul_left,
        covariance_const_mul_right, covariance_const_mul_right, hcovUp, hcovVp]
      ring
    have hUp_mean : ∫ ω, Uperp ω ∂P = 0 :=
      integral_sub_const_mul_eq_zero hU hZ hUmean hZmean a
    have hVp_mean : ∫ ω, Vperp ω ∂P = 0 :=
      integral_sub_const_mul_eq_zero hV hZ hVmean hZmean b
    have hterm1 : ∫ ω, Uperp ω * Vperp ω * Real.cos (Z ω) ∂P =
        (cov[U, V; P] - cov[U, Z; P] * cov[V, Z; P] / Var[Z; P]) *
          Real.exp (-Var[Z; P] / 2) := by
      have hindep_prod :=
        hindep.comp (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) (ψ := Real.cos) (by fun_prop)
          Real.measurable_cos
      have hm : ∫ ω, (Uperp ω * Vperp ω) * Real.cos (Z ω) ∂P =
          (∫ ω, Uperp ω * Vperp ω ∂P) * ∫ ω, Real.cos (Z ω) ∂P := by
        simpa [Function.comp_def] using hindep_prod.integral_mul_eq_mul_integral
          (hUp.aemeasurable.aestronglyMeasurable.mul hVp.aemeasurable.aestronglyMeasurable)
          hZ.aemeasurable.cos.aestronglyMeasurable
      rw [hm, integral_cos_of_hasGaussianLaw_centered hZ hZmean]
      have hcov_prod : ∫ ω, Uperp ω * Vperp ω ∂P = cov[Uperp, Vperp; P] := by
        rw [covariance_eq_sub hUp.memLp_two hVp.memLp_two, hUp_mean, hVp_mean, mul_zero, sub_zero]
        rfl
      have hcov_expand : cov[Uperp, Vperp; P] =
          cov[U, V; P] - cov[U, Z; P] * cov[V, Z; P] / Var[Z; P] := by
        rw [show Uperp = U - fun ω ↦ a * Z ω from rfl,
          show Vperp = V - fun ω ↦ b * Z ω from rfl,
          covariance_sub_sub hU.memLp_two (hZ.memLp_two.const_mul a) hV.memLp_two
            (hZ.memLp_two.const_mul b),
          covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
          covariance_const_mul_right, covariance_self hZ.aemeasurable, covariance_comm Z V]
        simp only [a, b]; field_simp [hvar]; ring
      rw [hcov_prod, hcov_expand]
    have hterm2 :=
      integral_perp_mul_Z_cos_eq_zero hUp hZ hUp_mean (hindep.comp measurable_fst measurable_id)
    have hterm3 :=
      integral_perp_mul_Z_cos_eq_zero hVp hZ hVp_mean (hindep.comp measurable_snd measurable_id)
    have hterm4 : ∫ ω, Z ω ^ 2 * Real.cos (Z ω) ∂P =
        (Var[Z; P] - Var[Z; P] ^ 2) * Real.exp (-Var[Z; P] / 2) := by
      have hmap : ∫ ω, Z ω ^ 2 * Real.cos (Z ω) ∂P = ∫ x, x ^ 2 * Real.cos x ∂(P.map Z) := by
        rw [integral_map hZ.aemeasurable (by fun_prop)]
      rw [hmap, hZ.map_eq_gaussianReal, hZmean, integral_sq_mul_cos_gaussianReal,
        Real.coe_toNNReal _ (variance_nonneg Z P)]
    have hi1 := integrable_mul_mul_cos_of_hasGaussianLaw hUp hVp hZ.aemeasurable
    have hi2 : Integrable (fun ω ↦ b * (Uperp ω * (Z ω * Real.cos (Z ω)))) P :=
      ((integrable_mul_mul_cos_of_hasGaussianLaw hUp hZ hZ.aemeasurable).const_mul b).congr
        (.of_forall fun ω ↦ by ring)
    have hi3 : Integrable (fun ω ↦ a * (Vperp ω * (Z ω * Real.cos (Z ω)))) P :=
      ((integrable_mul_mul_cos_of_hasGaussianLaw hVp hZ hZ.aemeasurable).const_mul a).congr
        (.of_forall fun ω ↦ by ring)
    have hi4 : Integrable (fun ω ↦ (a * b) * (Z ω ^ 2 * Real.cos (Z ω))) P :=
      ((integrable_mul_mul_cos_of_hasGaussianLaw hZ hZ hZ.aemeasurable).const_mul
        (a * b)).congr (.of_forall fun ω ↦ by ring)
    have hi12 : Integrable (fun ω ↦ Uperp ω * Vperp ω * Real.cos (Z ω) +
        b * (Uperp ω * (Z ω * Real.cos (Z ω)))) P := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ (Uperp ω * Vperp ω * Real.cos (Z ω) +
        b * (Uperp ω * (Z ω * Real.cos (Z ω)))) +
        a * (Vperp ω * (Z ω * Real.cos (Z ω)))) P := hi12.add hi3
    have hsplit : (fun ω ↦ U ω * V ω * Real.cos (Z ω)) = fun ω ↦
        ((Uperp ω * Vperp ω * Real.cos (Z ω) + b * (Uperp ω * (Z ω * Real.cos (Z ω)))) +
          a * (Vperp ω * (Z ω * Real.cos (Z ω)))) + (a * b) * (Z ω ^ 2 * Real.cos (Z ω)) := by
      ext ω; simp only [Uperp, Vperp]; ring
    rw [hsplit, integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hterm1, hterm2, hterm3, hterm4]
    simp only [mul_zero, add_zero, a, b]; field_simp [hvar]; ring

/-- Integrability of `U ω * V ω * Real.sin (X ω) * Real.sin (Y ω)` when `U, V` are Gaussian and
`X, Y` are a.e. measurable. -/
theorem integrable_mul_mul_sin_mul_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V X Y : Ω → ℝ} (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    Integrable (fun ω ↦ U ω * V ω * Real.sin (X ω) * Real.sin (Y ω)) P := by
  have := hU.isProbabilityMeasure
  refine (hU.memLp_two.integrable_mul hV.memLp_two).norm.mono'
    (((hU.aemeasurable.mul hV.aemeasurable).mul hX.sin).mul hY.sin).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
  calc
    |U ω * V ω| * |Real.sin (X ω)| * |Real.sin (Y ω)| ≤ |U ω * V ω| * 1 * 1 := by
      gcongr
      · exact Real.abs_sin_le_one _
      · exact Real.abs_sin_le_one _
    _ = |U ω * V ω| := by ring

private lemma hasGaussianLaw_triple_lincomb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V X Y : Ω → ℝ} (hUVXY : HasGaussianLaw (fun ω ↦ ((U ω, V ω), (X ω, Y ω))) P)
    (c : ℝ) :
    HasGaussianLaw (fun ω ↦ (U ω, V ω, X ω + c * Y ω)) P := by
  let pU := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let pV := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let pX := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let pY := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  simpa [pU, pV, pX, pY] using hUVXY.map_fun (pU.prod (pV.prod (pX + c • pY)))

/-- Second-order Gaussian Stein–Wick identity for `U * V * sin X * sin Y`, expressed via the
difference `X - Y` and sum `X + Y`. -/
theorem integral_mul_mul_sin_mul_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V X Y : Ω → ℝ}
    (hUVXY : HasGaussianLaw (fun ω ↦ ((U ω, V ω), (X ω, Y ω))) P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hVmean : ∫ ω, V ω ∂P = 0)
    (hXmean : ∫ ω, X ω ∂P = 0) (hYmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, U ω * V ω * Real.sin (X ω) * Real.sin (Y ω) ∂P =
      (1 / 2 : ℝ) *
        ((cov[U, V; P] - cov[U, X - Y; P] * cov[V, X - Y; P]) *
            Real.exp (-Var[X - Y; P] / 2) -
          (cov[U, V; P] - cov[U, X + Y; P] * cov[V, X + Y; P]) *
            Real.exp (-Var[X + Y; P] / 2)) := by
  have hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P := hUVXY.fst
  have hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P := hUVXY.snd
  have hU : HasGaussianLaw U P := hUV.fst
  have hV : HasGaussianLaw V P := hUV.snd
  have hsub : HasGaussianLaw (fun ω ↦ (U ω, V ω, X ω - Y ω)) P := by
    simpa [sub_eq_add_neg] using hasGaussianLaw_triple_lincomb hUVXY (-1)
  have hadd : HasGaussianLaw (fun ω ↦ (U ω, V ω, X ω + Y ω)) P := by
    simpa using hasGaussianLaw_triple_lincomb hUVXY 1
  have hfun : (fun ω ↦ U ω * V ω * Real.sin (X ω) * Real.sin (Y ω)) = fun ω ↦
      (1 / 2 : ℝ) * (U ω * V ω * Real.cos (X ω - Y ω) - U ω * V ω * Real.cos (X ω + Y ω)) := by
    ext ω
    calc
      U ω * V ω * Real.sin (X ω) * Real.sin (Y ω)
        = (U ω * V ω) * ((1 / 2 : ℝ) * (2 * Real.sin (X ω) * Real.sin (Y ω))) := by ring
      _ = (1 / 2 : ℝ) *
            (U ω * V ω * Real.cos (X ω - Y ω) - U ω * V ω * Real.cos (X ω + Y ω)) := by
          rw [Real.two_mul_sin_mul_sin (X ω) (Y ω)]; ring
  rw [hfun, integral_const_mul, integral_sub
    (integrable_mul_mul_cos_of_hasGaussianLaw hU hV hXY.fun_sub.aemeasurable)
    (integrable_mul_mul_cos_of_hasGaussianLaw hU hV hXY.fun_add.aemeasurable),
    integral_mul_mul_cos_of_hasGaussianLaw hsub hUmean hVmean
      (integral_sub_zero_of_hasGaussianLaw hXY hXmean hYmean),
    integral_mul_mul_cos_of_hasGaussianLaw hadd hUmean hVmean
      (integral_add_zero_of_hasGaussianLaw hXY hXmean hYmean)]
  rfl

/-- Expanded variance/covariance form of `integral_mul_mul_sin_mul_sin_of_hasGaussianLaw`. -/
theorem integral_mul_mul_sin_mul_sin_of_hasGaussianLaw_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V X Y : Ω → ℝ}
    (hUVXY : HasGaussianLaw (fun ω ↦ ((U ω, V ω), (X ω, Y ω))) P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hVmean : ∫ ω, V ω ∂P = 0)
    (hXmean : ∫ ω, X ω ∂P = 0) (hYmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, U ω * V ω * Real.sin (X ω) * Real.sin (Y ω) ∂P =
      (1 / 2 : ℝ) *
        ((cov[U, V; P] - (cov[U, X; P] - cov[U, Y; P]) * (cov[V, X; P] - cov[V, Y; P])) *
            Real.exp (-(Var[X; P] - 2 * cov[X, Y; P] + Var[Y; P]) / 2) -
          (cov[U, V; P] - (cov[U, X; P] + cov[U, Y; P]) * (cov[V, X; P] + cov[V, Y; P])) *
            Real.exp (-(Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P]) / 2)) := by
  have := hUVXY.isProbabilityMeasure
  have hU2 : MemLp U 2 P := hUVXY.fst.fst.memLp_two
  have hV2 : MemLp V 2 P := hUVXY.fst.snd.memLp_two
  have hX2 : MemLp X 2 P := hUVXY.snd.fst.memLp_two
  have hY2 : MemLp Y 2 P := hUVXY.snd.snd.memLp_two
  rw [integral_mul_mul_sin_mul_sin_of_hasGaussianLaw hUVXY hUmean hVmean hXmean hYmean,
    covariance_sub_right hU2 hX2 hY2, covariance_sub_right hV2 hX2 hY2,
    covariance_add_right hU2 hX2 hY2, covariance_add_right hV2 hX2 hY2,
    variance_sub hX2 hY2, variance_add hX2 hY2]

end SteinWick

/-! ### 4. Non-Degenerate Correlated Witness -/

section Witness

private lemma integral_lincomb_stdProd (a b : ℝ) :
    ∫ p : ℝ × ℝ, (a * p.1 + b * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hp1_law : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal 0 1) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hp2_law : HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal 0 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  rw [integral_add (hp1_law.hasGaussianLaw.integrable.const_mul a)
      (hp2_law.hasGaussianLaw.integrable.const_mul b),
    integral_const_mul, integral_const_mul, hp1_law.integral_eq, hp2_law.integral_eq]
  simp

private lemma cov_lincomb_stdProd (a₁ b₁ a₂ b₂ : ℝ) :
    cov[fun p : ℝ × ℝ ↦ a₁ * p.1 + b₁ * p.2, fun p : ℝ × ℝ ↦ a₂ * p.1 + b₂ * p.2;
      (gaussianReal 0 1).prod (gaussianReal 0 1)] = a₁ * a₂ + b₁ * b₂ := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have h_indep := indepFun_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    measurable_id measurable_id
  have hp1_law : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal 0 1) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hp2_law : HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal 0 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hp1 := hp1_law.hasGaussianLaw
  have hp2 := hp2_law.hasGaussianLaw
  have hvar1 : Var[fun p : ℝ × ℝ ↦ p.1; P] = 1 := by simp [hp1_law.variance_eq]
  have hvar2 : Var[fun p : ℝ × ℝ ↦ p.2; P] = 1 := by simp [hp2_law.variance_eq]
  have hcov12 : cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.2; P] = 0 :=
    h_indep.covariance_eq_zero hp1.memLp_two hp2.memLp_two
  have hcov21 : cov[fun p : ℝ × ℝ ↦ p.2, fun p : ℝ × ℝ ↦ p.1; P] = 0 := by
    rw [covariance_comm]; exact hcov12
  rw [show (fun p : ℝ × ℝ ↦ a₁ * p.1 + b₁ * p.2) =
      (fun p ↦ a₁ * p.1) + (fun p ↦ b₁ * p.2) from rfl,
    show (fun p : ℝ × ℝ ↦ a₂ * p.1 + b₂ * p.2) =
      (fun p ↦ a₂ * p.1) + (fun p ↦ b₂ * p.2) from rfl,
    covariance_add_left (hp1.memLp_two.const_mul a₁) (hp2.memLp_two.const_mul b₁)
      ((hp1.memLp_two.const_mul a₂).add (hp2.memLp_two.const_mul b₂)),
    covariance_add_right (hp1.memLp_two.const_mul a₁)
      (hp1.memLp_two.const_mul a₂) (hp2.memLp_two.const_mul b₂),
    covariance_add_right (hp2.memLp_two.const_mul b₁)
      (hp1.memLp_two.const_mul a₂) (hp2.memLp_two.const_mul b₂)]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_self hp1.aemeasurable, covariance_self hp2.aemeasurable,
    hvar1, hvar2, hcov12, hcov21]
  ring

/-- Concrete non-degenerate correlated witness on `(gaussianReal 0 1).prod (gaussianReal 0 1)`
verifying strict positivity of covariances and exact values of all trigonometric expectations. -/
theorem exists_nontrivial_gaussianTrigonometric_witness :
    ∃ (P : Measure (ℝ × ℝ)) (U V X Y : (ℝ × ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      HasGaussianLaw (fun ω ↦ ((U ω, V ω), (X ω, Y ω))) P ∧
      (∫ ω, U ω ∂P = 0) ∧ (∫ ω, V ω ∂P = 0) ∧
      (∫ ω, X ω ∂P = 0) ∧ (∫ ω, Y ω ∂P = 0) ∧
      0 < Var[X; P] ∧ 0 < Var[Y; P] ∧
      0 < cov[X, Y; P] ∧ 0 < cov[U, V; P] ∧
      0 < cov[U, Y; P] ∧ 0 < cov[V, Y; P] ∧
      (∫ ω, Real.cos (Y ω) ∂P = Real.exp (-1)) ∧
      (∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P =
        (1 / 2 : ℝ) * (Real.exp (-(1 : ℝ) / 2) - Real.exp (-(5 : ℝ) / 2))) ∧
      0 < ∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P ∧
      (∫ ω, U ω * Real.sin (Y ω) ∂P = 3 * Real.exp (-1)) ∧
      (∫ ω, U ω * V ω * Real.cos (Y ω) ∂P = -5 * Real.exp (-1)) ∧
      (∫ ω, U ω * V ω * Real.sin (X ω) * Real.sin (Y ω) ∂P =
        Real.exp (-(1 : ℝ) / 2) + 8 * Real.exp (-(5 : ℝ) / 2)) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let X : ℝ × ℝ → ℝ := fun p ↦ 1 * p.1 + 0 * p.2
  let Y : ℝ × ℝ → ℝ := fun p ↦ 1 * p.1 + 1 * p.2
  let U : ℝ × ℝ → ℝ := fun p ↦ 1 * p.1 + 2 * p.2
  let V : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 1 * p.2
  let p1 := ContinuousLinearMap.fst ℝ ℝ ℝ
  let p2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    ((p1 + (2 : ℝ) • p2).prod ((2 : ℝ) • p1 + p2)).prod (p1.prod (p1 + p2))
  have hGauss : HasGaussianLaw (fun ω ↦ ((U ω, V ω), (X ω, Y ω))) P := by
    simpa [L, p1, p2, U, V, X, Y] using (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  refine ⟨P, U, V, X, Y, inferInstance, hGauss, ?_⟩
  have hUmean : ∫ ω, U ω ∂P = 0 := integral_lincomb_stdProd 1 2
  have hVmean : ∫ ω, V ω ∂P = 0 := integral_lincomb_stdProd 2 1
  have hXmean : ∫ ω, X ω ∂P = 0 := integral_lincomb_stdProd 1 0
  have hYmean : ∫ ω, Y ω ∂P = 0 := integral_lincomb_stdProd 1 1
  have hvarX : Var[X; P] = 1 := by
    rw [← covariance_self hGauss.snd.fst.aemeasurable, cov_lincomb_stdProd]; norm_num
  have hvarY : Var[Y; P] = 2 := by
    rw [← covariance_self hGauss.snd.snd.aemeasurable, cov_lincomb_stdProd]; norm_num
  have hcovXY : cov[X, Y; P] = 1 := by rw [cov_lincomb_stdProd]; norm_num
  have hcovUX : cov[U, X; P] = 1 := by rw [cov_lincomb_stdProd]; norm_num
  have hcovUY : cov[U, Y; P] = 3 := by rw [cov_lincomb_stdProd]; norm_num
  have hcovUV : cov[U, V; P] = 4 := by rw [cov_lincomb_stdProd]; norm_num
  have hcovVX : cov[V, X; P] = 2 := by rw [cov_lincomb_stdProd]; norm_num
  have hcovVY : cov[V, Y; P] = 3 := by rw [cov_lincomb_stdProd]; norm_num
  let q1 := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let q2 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hUY_gauss : HasGaussianLaw (fun ω ↦ (U ω, Y ω)) P := by
    simpa [U, Y, q1, q2, p1, p2] using hGauss.map_fun ((p1.comp q1).prod (p2.comp q2))
  have hUVY_gauss : HasGaussianLaw (fun ω ↦ (U ω, V ω, Y ω)) P := by
    simpa [U, V, Y, q1, q2, p1, p2] using
      hGauss.map_fun ((p1.comp q1).prod ((p2.comp q1).prod (p2.comp q2)))
  have hcos : ∫ ω, Real.cos (Y ω) ∂P = Real.exp (-1) := by
    rw [integral_cos_of_hasGaussianLaw_centered hGauss.snd.snd hYmean, hvarY]; norm_num
  have hss : ∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P =
      (1 / 2 : ℝ) * (Real.exp (-(1 : ℝ) / 2) - Real.exp (-(5 : ℝ) / 2)) := by
    rw [integral_sin_mul_sin_of_hasGaussianLaw_cov hGauss.snd hXmean hYmean,
      hvarX, hvarY, hcovXY]; norm_num
  have hss_pos : 0 < ∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P := by
    rw [hss]; linarith [Real.exp_lt_exp.mpr (by norm_num : -(5 : ℝ) / 2 < -(1 : ℝ) / 2)]
  have husin : ∫ ω, U ω * Real.sin (Y ω) ∂P = 3 * Real.exp (-1) := by
    rw [integral_mul_sin_of_hasGaussianLaw hUY_gauss hUmean hYmean, hcovUY, hvarY]; norm_num
  have huvcos : ∫ ω, U ω * V ω * Real.cos (Y ω) ∂P = -5 * Real.exp (-1) := by
    rw [integral_mul_mul_cos_of_hasGaussianLaw hUVY_gauss hUmean hVmean hYmean,
      hcovUV, hcovUY, hcovVY, hvarY]; norm_num
  have huvss : ∫ ω, U ω * V ω * Real.sin (X ω) * Real.sin (Y ω) ∂P =
      Real.exp (-(1 : ℝ) / 2) + 8 * Real.exp (-(5 : ℝ) / 2) := by
    rw [integral_mul_mul_sin_mul_sin_of_hasGaussianLaw_cov hGauss hUmean hVmean hXmean hYmean,
      hcovUV, hcovUX, hcovUY, hcovVX, hcovVY, hcovXY, hvarX, hvarY]; norm_num; ring
  refine ⟨hUmean, hVmean, hXmean, hYmean, ?_, ?_, ?_, ?_, ?_, ?_, hcos, hss, hss_pos,
    husin, huvcos, huvss⟩ <;> linarith [hvarX, hvarY, hcovXY, hcovUV, hcovUY, hcovVY]

end Witness

end ProbabilityTheory
