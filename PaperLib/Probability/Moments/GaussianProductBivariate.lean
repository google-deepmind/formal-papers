module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bivariate Gaussian Product Moments, Nabeya's Formula, and Karlin--Rinott Inequalities

This module develops fractional absolute moments of centered one-dimensional and bivariate
Gaussian distributions, Nabeya's Gauss hypergeometric representation of joint absolute moments
of correlated bivariate normal vectors, and the resulting two-sided bivariate Gaussian product
inequalities (Karlin--Rinott).

## Main declarations

* `ProbabilityTheory.integrable_abs_rpow_gaussianReal_of_neg_one_lt`,
  `ProbabilityTheory.integral_abs_rpow_gaussianReal_eq_mul`, and
  `ProbabilityTheory.integral_abs_rpow_gaussianReal_pos`: integrability, scaling, and positivity
  of `∫ x, |x| ^ α ∂gaussianReal 0 v` for `v ≠ 0` and `-1 < α`.
* `ProbabilityTheory.HasGaussianLaw.integral_abs_rpow_eq_var_rpow_mul` and
  `ProbabilityTheory.HasGaussianLaw.integral_abs_rpow_eq_var_rpow_mul_of_pos`: scaling law
  expressing `𝔼[|X| ^ α]` via `Var[X; P] ^ (α / 2)` for centered real Gaussian random variables.
* `ProbabilityTheory.bivariateGaussianMomentBound`: the sharp upper constant
  `Γ(1 / 2) Γ(1 / 2 + (α₁ + α₂) / 2) / (Γ(1 / 2 + α₁ / 2) Γ(1 / 2 + α₂ / 2))`.
* `ProbabilityTheory.hasDerivAt_ordinaryHypergeometric_neg_half`,
  `ProbabilityTheory.monotoneOn_ordinaryHypergeometric_neg_half`,
  `ProbabilityTheory.one_le_ordinaryHypergeometric_neg_half`, and
  `ProbabilityTheory.ordinaryHypergeometric_neg_half_le_bound`: monotonicity and sharp `[0, 1)`
  bounds for `₂F₁(-α₁ / 2, -α₂ / 2; 1 / 2; h)`.
* `ProbabilityTheory.integral_abs_rpow_mul_bivariateGaussian_eq_hypergeometric`: Nabeya's
  hypergeometric identity for `𝔼[|X₁| ^ α₁ * |X₂| ^ α₂]` under unit-variance correlation
  `|ρ| < 1`.
* `ProbabilityTheory.integral_abs_rpow_mul_ge_mul_multivariateGaussian` and
  `ProbabilityTheory.integral_abs_rpow_mul_le_bound_multivariateGaussian`: lower and upper
  bivariate Gaussian product inequalities for arbitrary positive-semidefinite covariance matrices.
* `ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian`,
  `ProbabilityTheory.HasGaussianLaw.integral_abs_rpow_mul_ge_mul`, and
  `ProbabilityTheory.HasGaussianLaw.integral_abs_rpow_mul_le_bound`: versions for arbitrary
  centered bivariate Gaussian random vectors.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped NNReal ENNReal Real RealInnerProductSpace Nat Matrix
open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-! ### Part 1: One-Dimensional Centered Gaussian Absolute Moments -/

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {a α : ℝ} (ha : 0 < a) (hα : -1 < α) :
    Integrable (fun x : ℝ ↦ |x| ^ α * Real.exp (-(a * x ^ 2))) volume := by
  have h := (TauCeti.integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff
    (p := 2) (q := α) (b := a) (by norm_num)).mpr ⟨hα, ha⟩
  refine h.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, neg_mul]

/-- For a nondegenerate centered real Gaussian measure `gaussianReal 0 v` (`v ≠ 0`) and any
exponent `-1 < α`, the fractional absolute moment integrand `x ↦ |x| ^ α` is integrable. -/
theorem integrable_abs_rpow_gaussianReal_of_neg_one_lt {v : ℝ≥0} (hv : v ≠ 0)
    {α : ℝ} (hα : -1 < α) :
    Integrable (fun x : ℝ ↦ |x| ^ α) (gaussianReal 0 v) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have ha : 0 < (2 * (v : ℝ))⁻¹ := by positivity
  have hint := (integrable_abs_rpow_mul_exp_neg_mul_sq ha hα).const_mul (√(2 * π * v))⁻¹
  refine hint.congr (.of_forall fun x ↦ ?_)
  simp only [gaussianPDFReal_def, sub_zero, smul_eq_mul]
  have hexp : -(x ^ 2) / (2 * (v : ℝ)) = -((2 * (v : ℝ))⁻¹ * x ^ 2) := by ring
  rw [hexp]
  ring

/-- Scaling identity for fractional absolute moments of centered real Gaussian distributions:
`𝔼[|X| ^ α] = v ^ (α / 2) * 𝔼[|Z| ^ α]` for `X ~ N(0, v)` (`-1 < α`) and `Z ~ N(0, 1)`,
including at zero variance. -/
theorem integral_abs_rpow_gaussianReal_eq_mul {v : ℝ≥0} {α : ℝ} (hα : -1 < α) :
    ∫ x : ℝ, |x| ^ α ∂gaussianReal 0 v =
      (v : ℝ) ^ (α / 2) * ∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1 := by
  have hvpos : (0 : ℝ) ≤ v := v.coe_nonneg
  have h1 := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 v hα
  have h2 := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 1 hα
  simp only [sub_zero, NNReal.coe_one, mul_one] at h1 h2
  rw [h1, h2, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hvpos]
  ring

/-- Positivity of the `α`-th absolute moment of a nondegenerate centered real Gaussian
distribution (`v ≠ 0`, `-1 < α`). -/
theorem integral_abs_rpow_gaussianReal_pos {v : ℝ≥0} (hv : v ≠ 0) {α : ℝ} (hα : -1 < α) :
    0 < ∫ x : ℝ, |x| ^ α ∂gaussianReal 0 v := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 v hα
  simp only [sub_zero] at h
  rw [h]
  have hG : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : 0 < (2 * (v : ℝ)) ^ (α / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Scaling identity for fractional absolute moments of a nondegenerate centered real Gaussian
random variable (`0 < Var[X; P]`, `-1 < α`). -/
theorem HasGaussianLaw.integral_abs_rpow_eq_var_rpow_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hvar : 0 < Var[X; P]) {α : ℝ} (hα : -1 < α) :
    ∫ ω, |X ω| ^ α ∂P = Var[X; P] ^ (α / 2) * ∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1 := by
  have hmap : P.map X = gaussianReal 0 Var[X; P].toNNReal := by
    simpa [hmean] using hX.map_eq_gaussianReal
  have hm : Measurable (fun x : ℝ ↦ |x| ^ α) := by fun_prop
  have hint : ∫ ω, |X ω| ^ α ∂P = ∫ x : ℝ, |x| ^ α ∂(P.map X) :=
    (integral_map hX.aemeasurable hm.aestronglyMeasurable).symm
  rw [hint, hmap, integral_abs_rpow_gaussianReal_eq_mul hα, Real.coe_toNNReal _ hvar.le]

/-- Scaling identity for positive-exponent absolute moments of any centered real Gaussian
random variable (`0 < α`), including the degenerate zero-variance case. -/
theorem HasGaussianLaw.integral_abs_rpow_eq_var_rpow_mul_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {α : ℝ} (hα : 0 < α) :
    ∫ ω, |X ω| ^ α ∂P = Var[X; P] ^ (α / 2) * ∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1 := by
  rcases eq_or_lt_of_le (variance_nonneg X P) with h0 | hpos
  · have hmap : P.map X = gaussianReal 0 0 := by
      simpa [hmean, ← h0] using hX.map_eq_gaussianReal
    have hm : Measurable (fun x : ℝ ↦ |x| ^ α) := by fun_prop
    rw [(integral_map hX.aemeasurable hm.aestronglyMeasurable).symm, hmap, gaussianReal_zero_var,
      integral_dirac' _ _ hm.stronglyMeasurable, ← h0, abs_zero,
      Real.zero_rpow hα.ne', Real.zero_rpow (by positivity), zero_mul]
  · exact hX.integral_abs_rpow_eq_var_rpow_mul hmean hpos (by linarith)

/-! ### Part 2: Hypergeometric Monotonicity and Sharp Moment Bounds -/

/-- The sharp upper constant in the bivariate Gaussian product inequality:
`Γ(1 / 2) Γ(1 / 2 + (α₁ + α₂) / 2) / (Γ(1 / 2 + α₁ / 2) Γ(1 / 2 + α₂ / 2))`,
equal to `𝔼[|Z| ^ (α₁ + α₂)] / (𝔼[|Z| ^ α₁] 𝔼[|Z| ^ α₂])` for `Z ~ N(0, 1)`. -/
noncomputable def bivariateGaussianMomentBound (α₁ α₂ : ℝ) : ℝ :=
  Real.Gamma (1 / 2) * Real.Gamma (1 / 2 + (α₁ + α₂) / 2) /
    (Real.Gamma (1 / 2 + α₁ / 2) * Real.Gamma (1 / 2 + α₂ / 2))

theorem bivariateGaussianMomentBound_def :
    bivariateGaussianMomentBound = fun α₁ α₂ ↦
      Real.Gamma (1 / 2) * Real.Gamma (1 / 2 + (α₁ + α₂) / 2) /
        (Real.Gamma (1 / 2 + α₁ / 2) * Real.Gamma (1 / 2 + α₂ / 2)) := by
  rfl

theorem bivariateGaussianMomentBound_apply (α₁ α₂ : ℝ) :
    bivariateGaussianMomentBound α₁ α₂ =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 2 + (α₁ + α₂) / 2) /
        (Real.Gamma (1 / 2 + α₁ / 2) * Real.Gamma (1 / 2 + α₂ / 2)) := by
  rfl

theorem bivariateGaussianMomentBound_symm (α₁ α₂ : ℝ) :
    bivariateGaussianMomentBound α₁ α₂ = bivariateGaussianMomentBound α₂ α₁ := by
  rw [bivariateGaussianMomentBound_apply, bivariateGaussianMomentBound_apply,
    add_comm α₁ α₂, mul_comm (Real.Gamma (1 / 2 + α₁ / 2))]

@[simp]
theorem bivariateGaussianMomentBound_zero_left {α₂ : ℝ} (hα₂ : -1 < α₂) :
    bivariateGaussianMomentBound 0 α₂ = 1 := by
  rw [bivariateGaussianMomentBound_apply]
  have h1 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2 : Real.Gamma (1 / 2 + α₂ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have heq : (0 : ℝ) + α₂ = α₂ := zero_add α₂
  rw [heq, zero_div, add_zero]
  exact div_self (mul_ne_zero h1 h2)

@[simp]
theorem bivariateGaussianMomentBound_zero_right {α₁ : ℝ} (hα₁ : -1 < α₁) :
    bivariateGaussianMomentBound α₁ 0 = 1 := by
  rw [bivariateGaussianMomentBound_symm, bivariateGaussianMomentBound_zero_left hα₁]

/-- Positivity of `bivariateGaussianMomentBound α₁ α₂` when `-1 < α₁`, `-1 < α₂`, and
`-1 < α₁ + α₂`. -/
theorem bivariateGaussianMomentBound_pos {α₁ α₂ : ℝ} (hα₁ : -1 < α₁) (hα₂ : -1 < α₂)
    (hsum : -1 < α₁ + α₂) :
    0 < bivariateGaussianMomentBound α₁ α₂ := by
  rw [bivariateGaussianMomentBound_apply]
  have h0 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 : 0 < Real.Gamma (1 / 2 + α₁ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (1 / 2 + α₂ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h12 : 0 < Real.Gamma (1 / 2 + (α₁ + α₂) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Euler-transformed derivative of `h ↦ ₂F₁(-α₁ / 2, -α₂ / 2; 1 / 2; h)` on `|h| < 1`. -/
theorem hasDerivAt_ordinaryHypergeometric_neg_half (α₁ α₂ : ℝ) {h : ℝ} (hh : |h| < 1) :
    HasDerivAt (ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2))
      (α₁ * α₂ / 2 * (1 - h) ^ ((α₁ + α₂ - 1) / 2) *
        ordinaryHypergeometric (1 / 2 + α₁ / 2) (1 / 2 + α₂ / 2) (3 / 2) h) h := by
  have hc1 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc3 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hd := hasDerivAt_ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) hc1
    (z := h) (by simpa [Real.norm_eq_abs] using hh)
  refine hd.congr_deriv ?_
  have heuler := Real.ordinaryHypergeometric_euler_transform
    (-α₁ / 2 + 1) (-α₂ / 2 + 1) (c := (3 / 2 : ℝ)) hc3 hh
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h32, heuler]
  have hexp : (3 / 2 : ℝ) - (-α₁ / 2 + 1) - (-α₂ / 2 + 1) = (α₁ + α₂ - 1) / 2 := by ring
  have ha : (3 / 2 : ℝ) - (-α₁ / 2 + 1) = 1 / 2 + α₁ / 2 := by ring
  have hb : (3 / 2 : ℝ) - (-α₂ / 2 + 1) = 1 / 2 + α₂ / 2 := by ring
  rw [hexp, ha, hb]
  ring

private lemma ordinaryHypergeometric_nonneg_of_pos_params {a b c h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    0 ≤ ordinaryHypergeometric a b c h := by
  have hsum := hasSum_ordinaryHypergeometric a b c (z := h)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hh0]; exact hh1)
  refine hsum.nonneg fun n ↦ ?_
  simp only [ordinaryHypergeometricCoefficient]
  have hpa : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_pos n a ha
  have hpb : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos n b hb
  have hpc : 0 < (ascPochhammer ℝ n).eval c := ascPochhammer_pos n c hc
  positivity

/-- Monotonicity of `h ↦ ₂F₁(-α₁ / 2, -α₂ / 2; 1 / 2; h)` on `[0, 1)` for `0 ≤ α₁` and
`0 ≤ α₂`. -/
theorem monotoneOn_ordinaryHypergeometric_neg_half {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    MonotoneOn (ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2)) (Set.Ico (0 : ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
  · intro h hh
    have habs : |h| < 1 := by rw [abs_of_nonneg hh.1]; exact hh.2
    exact (hasDerivAt_ordinaryHypergeometric_neg_half α₁ α₂ habs).continuousAt.continuousWithinAt
  · intro h hh
    rw [interior_Ico] at hh
    have habs : |h| < 1 := by rw [abs_of_nonneg hh.1.le]; exact hh.2
    exact (hasDerivAt_ordinaryHypergeometric_neg_half α₁ α₂
      habs).differentiableAt.differentiableWithinAt
  · intro h hh
    rw [interior_Ico] at hh
    have habs : |h| < 1 := by rw [abs_of_nonneg hh.1.le]; exact hh.2
    rw [(hasDerivAt_ordinaryHypergeometric_neg_half α₁ α₂ habs).deriv]
    have hf : 0 ≤ ordinaryHypergeometric (1 / 2 + α₁ / 2) (1 / 2 + α₂ / 2) (3 / 2) h :=
      ordinaryHypergeometric_nonneg_of_pos_params (by linarith) (by linarith) (by norm_num)
        hh.1.le hh.2
    have hpow : 0 ≤ (1 - h) ^ ((α₁ + α₂ - 1) / 2) := Real.rpow_nonneg (by linarith [hh.2]) _
    positivity

/-- Lower bound `1 ≤ ₂F₁(-α₁ / 2, -α₂ / 2; 1 / 2; h)` for `0 ≤ α₁`, `0 ≤ α₂`, and
`h ∈ [0, 1)`. -/
theorem one_le_ordinaryHypergeometric_neg_half {α₁ α₂ h : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    1 ≤ ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) h := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hle := monotoneOn_ordinaryHypergeometric_neg_half hα₁ hα₂ h0 hh hh.1
  rwa [ordinaryHypergeometric_zero] at hle

private lemma tendsto_ordinaryHypergeometric_neg_half_one_left {α₁ α₂ : ℝ}
    (hsum : -1 < α₁ + α₂) :
    Tendsto (ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2)) (𝓝[<] 1)
      (𝓝 (bivariateGaussianMomentBound α₁ α₂)) := by
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < (1 / 2 : ℝ) - (-α₁ / 2) - (-α₂ / 2) := by linarith
  have ht := Real.tendsto_ordinaryHypergeometric_one_left hc hcab
  have hlim : Real.Gamma (1 / 2) * Real.Gamma (1 / 2 - -α₁ / 2 - -α₂ / 2) /
      (Real.Gamma (1 / 2 - -α₁ / 2) * Real.Gamma (1 / 2 - -α₂ / 2)) =
      bivariateGaussianMomentBound α₁ α₂ := by
    rw [bivariateGaussianMomentBound_apply]
    congr 1
    · congr 2; ring
    · congr 1 <;> congr 1 <;> ring
  rwa [hlim] at ht

/-- Sharp upper bound `₂F₁(-α₁ / 2, -α₂ / 2; 1 / 2; h) ≤ bivariateGaussianMomentBound α₁ α₂`
for `0 ≤ α₁`, `0 ≤ α₂`, and `h ∈ [0, 1)`. -/
theorem ordinaryHypergeometric_neg_half_le_bound {α₁ α₂ h : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) h ≤
      bivariateGaussianMomentBound α₁ α₂ := by
  have ht := tendsto_ordinaryHypergeometric_neg_half_one_left (α₁ := α₁) (α₂ := α₂) (by linarith)
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) h ≤
        ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) t := by
    filter_upwards [Ioo_mem_nhdsLT hh.2] with t ht'
    exact monotoneOn_ordinaryHypergeometric_neg_half hα₁ hα₂ hh ⟨hh.1.trans ht'.1.le, ht'.2⟩
      ht'.1.le
  exact ge_of_tendsto ht hev

/-- The sharp bivariate Gaussian moment bound is at least `1` for `0 ≤ α₁` and `0 ≤ α₂`. -/
theorem one_le_bivariateGaussianMomentBound {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    1 ≤ bivariateGaussianMomentBound α₁ α₂ := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  calc
    (1 : ℝ) ≤ ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) 0 :=
      one_le_ordinaryHypergeometric_neg_half hα₁ hα₂ h0
    _ ≤ bivariateGaussianMomentBound α₁ α₂ :=
      ordinaryHypergeometric_neg_half_le_bound hα₁ hα₂ h0

/-! ### Part 3: Nabeya's Formula and Karlin--Rinott Bivariate Product Inequalities -/

private def corrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

private lemma corrMatrix_isHermitian (ρ : ℝ) : (corrMatrix ρ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrMatrix]

private lemma corrMatrix_det (ρ : ℝ) : (corrMatrix ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [corrMatrix, sq]

private lemma sq_lt_one_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : ρ ^ 2 < 1 := by
  have h0 : 0 ≤ |ρ| := abs_nonneg ρ
  have h1 : |ρ| * |ρ| < 1 * 1 := mul_lt_mul'' hρ hρ h0 h0
  simpa [sq, abs_mul_abs_self] using h1

private lemma abs_lt_one_of_sq_lt_one {ρ : ℝ} (hρ : ρ ^ 2 < 1) : |ρ| < 1 := by
  by_contra h
  push Not at h
  have h1 : 1 * 1 ≤ |ρ| * |ρ| := mul_le_mul h h zero_le_one (by linarith)
  rw [abs_mul_abs_self, ← sq, one_pow] at h1
  linarith

private lemma corrMatrix_posDef {ρ : ℝ} (hρ : |ρ| < 1) : (corrMatrix ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨corrMatrix_isHermitian ρ, fun x hx ↦ ?_⟩
  have h1 : 0 < 1 - ρ ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hρ)
  have hquad : star x ⬝ᵥ (corrMatrix ρ).mulVec x =
      (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, corrMatrix,
      Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact hx1
    simp only [hx1, mul_zero, add_zero, zero_pow two_ne_zero]
    positivity
  · have hpos : 0 < (1 - ρ ^ 2) * x 1 ^ 2 := by positivity
    linarith [sq_nonneg (x 0 + ρ * x 1)]

private lemma corrMatrix_inv {ρ : ℝ} (hρ : |ρ| < 1) :
    (corrMatrix ρ)⁻¹ =
      (1 - ρ ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -ρ := by
  have hdet : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_one_of_abs_lt_one hρ)).ne'
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hdet] <;> ring

private lemma corrMatrix_inv_quad {ρ : ℝ} (hρ : |ρ| < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (corrMatrix ρ)⁻¹.toEuclideanLin x⟫ =
      (1 - ρ ^ 2)⁻¹ * (x 0 ^ 2 - 2 * ρ * x 0 * x 1 + x 1 ^ 2) := by
  rw [corrMatrix_inv hρ]
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
    Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.of_apply, smul_eq_mul]
  norm_num
  ring

private lemma integral_abs_rpow_mul_exp_neg_half_sq {β : ℝ} (hβ : -1 < β) :
    ∫ u : ℝ, |u| ^ β * Real.exp (-(u ^ 2 / 2)) =
      (2 : ℝ) ^ ((β + 1) / 2) * Real.Gamma ((β + 1) / 2) := by
  have h := TauCeti.integral_abs_rpow_mul_exp_neg_mul_abs_rpow
    (p := 2) (q := β) (b := (2 : ℝ)⁻¹) (by norm_num) hβ (by norm_num)
  have heq : (fun u : ℝ ↦ |u| ^ β * Real.exp (-(u ^ 2 / 2))) =
      fun u : ℝ ↦ |u| ^ β * Real.exp (-(2 : ℝ)⁻¹ * |u| ^ (2 : ℝ)) := by
    ext u
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    congr 2
    ring
  rw [heq, h, div_self two_ne_zero, one_mul, Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two]
  congr 2
  ring

private lemma ascPochhammer_half_mul_factorial (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2) * (4 : ℝ) ^ k * (k ! : ℝ) = ((2 * k)! : ℝ) := by
  have hx : ∀ j : ℕ, (1 / 2 : ℝ) ≠ -(j : ℝ) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := k) (1 / 2 : ℝ) hx
  have hfac := Real.Gamma_nat_add_half_eq_factorial k
  rw [add_comm (k : ℝ) (1 / 2 : ℝ)] at hfac
  have hGhalf : Real.Gamma (1 / 2) = √π := Real.Gamma_one_half_eq
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hpoch, hfac, hGhalf]
  field_simp [hpi, h4k, hkf]

private lemma tsum_eq_tsum_even_of_odd_eq_zero {f : ℕ → ℝ} (hodd : ∀ k : ℕ, f (2 * k + 1) = 0) :
    ∑' n : ℕ, f n = ∑' k : ℕ, f (2 * k) := by
  symm
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
  refine hinj.tsum_eq fun n hn ↦ ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ⟨k, rfl⟩
  · exact absurd (hodd k) hn

private lemma integral_abs_rpow_mul_pow_even_exp {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ u : ℝ, |u| ^ α * u ^ (2 * k) * Real.exp (-(u ^ 2 / 2)) =
      (2 : ℝ) ^ ((α + 1) / 2) * Real.Gamma ((α + 1) / 2) *
        (2 : ℝ) ^ k * (ascPochhammer ℝ k).eval ((1 + α) / 2) := by
  have hae : (fun u : ℝ ↦ |u| ^ α * u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) =ᵐ[volume]
      fun u : ℝ ↦ |u| ^ (α + (2 * k : ℝ)) * Real.exp (-(u ^ 2 / 2)) := by
    have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne0] with u hu
    have habs : |u| ^ (α + (2 * k : ℝ)) = |u| ^ α * u ^ (2 * k) := by
      rw [Real.rpow_add (abs_pos.mpr hu),
        show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    rw [habs]
  have hβ : -1 < α + (2 * k : ℝ) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [integral_congr_ae hae, integral_abs_rpow_mul_exp_neg_half_sq hβ]
  have harg : (α + 2 * (k : ℝ) + 1) / 2 = (α + 1) / 2 + k := by ring
  rw [harg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  have hx : ∀ j : ℕ, (α + 1) / 2 ≠ -(j : ℝ) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := k) ((α + 1) / 2) hx
  have hGpos : Real.Gamma ((α + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGeq : Real.Gamma ((α + 1) / 2 + k) =
      Real.Gamma ((α + 1) / 2) * (ascPochhammer ℝ k).eval ((1 + α) / 2) := by
    have hcomm : (α + 1) / 2 = (1 + α) / 2 := by ring
    rw [← hcomm, ← hpoch]
    field_simp [hGpos]
  rw [hGeq]
  ring

private lemma lintegral_tsum_bivariate_exp_ne_top {ρ α₁ α₂ : ℝ} (hρ : |ρ| < 1)
    (hα₁ : -1 < α₁) (hα₂ : -1 < α₂) :
    ∑' n : ℕ, ∫⁻ p : ℝ × ℝ,
      ‖|p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
        ((ρ * p.1 * p.2) ^ n / (n ! : ℝ))‖ₑ ∂volume ≠ ∞ := by
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    |p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
      ((ρ * p.1 * p.2) ^ n / (n ! : ℝ))
  have hm_enorm : ∀ n : ℕ, AEMeasurable (fun p : ℝ × ℝ ↦ ‖F n p‖ₑ) volume := fun n ↦
    (by dsimp only [F]; fun_prop : Measurable (F n)).aestronglyMeasurable.eNorm
  change ∑' n : ℕ, ∫⁻ p : ℝ × ℝ, ‖F n p‖ₑ ∂volume ≠ ∞
  rw [← lintegral_tsum hm_enorm]
  have hδ : 0 < (1 - |ρ|) / 2 := by linarith
  have hint1 : Integrable (fun u : ℝ ↦ |u| ^ α₁ * Real.exp (-((1 - |ρ|) / 2 * u ^ 2))) volume :=
    integrable_abs_rpow_mul_exp_neg_mul_sq hδ hα₁
  have hint2 : Integrable (fun v : ℝ ↦ |v| ^ α₂ * Real.exp (-((1 - |ρ|) / 2 * v ^ 2))) volume :=
    integrable_abs_rpow_mul_exp_neg_mul_sq hδ hα₂
  have hintG : Integrable (fun p : ℝ × ℝ ↦
      (|p.1| ^ α₁ * Real.exp (-((1 - |ρ|) / 2 * p.1 ^ 2))) *
        (|p.2| ^ α₂ * Real.exp (-((1 - |ρ|) / 2 * p.2 ^ 2)))) volume := by
    simpa [Measure.volume_eq_prod] using hint1.mul_prod hint2
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hintG.2)
  have hnorm_eq : ∀ n : ℕ, ‖F n p‖ =
      |p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
        ((|ρ| * |p.1| * |p.2|) ^ n / (n ! : ℝ)) := fun n ↦ by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg p.1) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg p.2) _),
      abs_of_pos (Real.exp_pos _), Nat.abs_cast]
  have hhas : HasSum (fun n : ℕ ↦ ‖F n p‖)
      (|p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + |ρ| * |p.1| * |p.2|)) := by
    have hexp : HasSum (fun n : ℕ ↦ (|ρ| * |p.1| * |p.2|) ^ n / (n ! : ℝ))
        (Real.exp (|ρ| * |p.1| * |p.2|)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (|ρ| * |p.1| * |p.2|)
    have hmul := hexp.mul_left (|p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
    have hsum_eq :
        |p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
          Real.exp (|ρ| * |p.1| * |p.2|) =
        |p.1| ^ α₁ * |p.2| ^ α₂ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + |ρ| * |p.1| * |p.2|) := by
      rw [Real.exp_add]; ring
    rw [hsum_eq] at hmul
    exact hmul.congr_fun fun n ↦ hnorm_eq n
  have hsum_enorm : ∑' n : ℕ, ‖F n p‖ₑ = ENNReal.ofReal (∑' n : ℕ, ‖F n p‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _) hhas.summable]
    exact tsum_congr fun n ↦ (ofReal_norm _).symm
  rw [hsum_enorm, hhas.tsum_eq, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hGnonneg : 0 ≤ (|p.1| ^ α₁ * Real.exp (-((1 - |ρ|) / 2 * p.1 ^ 2))) *
      (|p.2| ^ α₂ * Real.exp (-((1 - |ρ|) / 2 * p.2 ^ 2))) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hGnonneg]
  have hexp_le : -(p.1 ^ 2 + p.2 ^ 2) / 2 + |ρ| * |p.1| * |p.2| ≤
      -((1 - |ρ|) / 2 * p.1 ^ 2) + -((1 - |ρ|) / 2 * p.2 ^ 2) := by
    have hsq : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
    have hsq_eq : (|p.1| - |p.2|) ^ 2 = p.1 ^ 2 - 2 * (|p.1| * |p.2|) + p.2 ^ 2 := by
      rw [sub_sq, sq_abs, sq_abs]; ring
    have habs2 : |p.1| * |p.2| ≤ (p.1 ^ 2 + p.2 ^ 2) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left habs2 (abs_nonneg ρ)
    linarith [mul_assoc |ρ| |p.1| |p.2|]
  calc
    |p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + |ρ| * |p.1| * |p.2|)
        ≤ |p.1| ^ α₁ * |p.2| ^ α₂ *
          Real.exp (-((1 - |ρ|) / 2 * p.1 ^ 2) + -((1 - |ρ|) / 2 * p.2 ^ 2)) := by gcongr
    _ = (|p.1| ^ α₁ * Real.exp (-((1 - |ρ|) / 2 * p.1 ^ 2))) *
          (|p.2| ^ α₂ * Real.exp (-((1 - |ρ|) / 2 * p.2 ^ 2))) := by rw [Real.exp_add]; ring

private lemma integral_prod_abs_rpow_exp_mul {ρ α₁ α₂ : ℝ} (hρ : |ρ| < 1)
    (hα₁ : -1 < α₁) (hα₂ : -1 < α₂) :
    ∫ p : ℝ × ℝ, |p.1| ^ α₁ * |p.2| ^ α₂ *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + ρ * p.1 * p.2) =
      (2 : ℝ) ^ ((α₁ + 1) / 2) * Real.Gamma ((α₁ + 1) / 2) *
        ((2 : ℝ) ^ ((α₂ + 1) / 2) * Real.Gamma ((α₂ + 1) / 2)) *
        ordinaryHypergeometric ((1 + α₁) / 2) ((1 + α₂) / 2) (1 / 2) (ρ ^ 2) := by
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    |p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
      ((ρ * p.1 * p.2) ^ n / (n ! : ℝ))
  have hsum_pt : ∀ p : ℝ × ℝ,
      ∑' n : ℕ, F n p =
        |p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + ρ * p.1 * p.2) := by
    intro p
    have hexp : HasSum (fun n : ℕ ↦ (ρ * p.1 * p.2) ^ n / (n ! : ℝ))
        (Real.exp (ρ * p.1 * p.2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (ρ * p.1 * p.2)
    have hmul := hexp.mul_left (|p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
    rw [hmul.tsum_eq, mul_assoc, ← Real.exp_add]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    (by dsimp only [F]; fun_prop : Measurable (F n)).aestronglyMeasurable
  have hswap : ∫ p : ℝ × ℝ, |p.1| ^ α₁ * |p.2| ^ α₂ *
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + ρ * p.1 * p.2) =
      ∑' n : ℕ, ∫ p : ℝ × ℝ, F n p := by
    simp_rw [← hsum_pt]
    exact integral_tsum hF_meas (lintegral_tsum_bivariate_exp_ne_top hρ hα₁ hα₂)
  rw [hswap]
  have hterm : ∀ n : ℕ, ∫ p : ℝ × ℝ, F n p =
      (ρ ^ n / (n ! : ℝ)) *
        (∫ u : ℝ, |u| ^ α₁ * u ^ n * Real.exp (-(u ^ 2 / 2))) *
        (∫ v : ℝ, |v| ^ α₂ * v ^ n * Real.exp (-(v ^ 2 / 2))) := by
    intro n
    have hfac : ∀ p : ℝ × ℝ, F n p =
        (ρ ^ n / (n ! : ℝ)) *
          ((|p.1| ^ α₁ * p.1 ^ n * Real.exp (-(p.1 ^ 2 / 2))) *
            (|p.2| ^ α₂ * p.2 ^ n * Real.exp (-(p.2 ^ 2 / 2)))) := by
      intro p
      dsimp only [F]
      have hexp : -(p.1 ^ 2 + p.2 ^ 2) / 2 = -(p.1 ^ 2 / 2) + -(p.2 ^ 2 / 2) := by ring
      rw [hexp, Real.exp_add, mul_pow, mul_pow]
      ring
    simp_rw [hfac]
    rw [integral_const_mul, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul
        (fun u : ℝ ↦ |u| ^ α₁ * u ^ n * Real.exp (-(u ^ 2 / 2)))
        (fun v : ℝ ↦ |v| ^ α₂ * v ^ n * Real.exp (-(v ^ 2 / 2))),
      mul_assoc]
  simp_rw [hterm]
  have hodd : ∀ k : ℕ,
      (ρ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) *
        (∫ u : ℝ, |u| ^ α₁ * u ^ (2 * k + 1) * Real.exp (-(u ^ 2 / 2))) *
        (∫ v : ℝ, |v| ^ α₂ * v ^ (2 * k + 1) * Real.exp (-(v ^ 2 / 2))) = 0 := by
    intro k
    have hodd_fun : Function.Odd
        (fun u : ℝ ↦ |u| ^ α₁ * u ^ (2 * k + 1) * Real.exp (-(u ^ 2 / 2))) := by
      intro u
      simp only [abs_neg, neg_sq, Odd.neg_pow ⟨k, rfl⟩]
      ring
    have h0 : ∫ u : ℝ, |u| ^ α₁ * u ^ (2 * k + 1) * Real.exp (-(u ^ 2 / 2)) = 0 :=
      integral_eq_zero_of_odd (.of_forall hodd_fun)
    rw [h0, mul_zero, zero_mul]
  rw [tsum_eq_tsum_even_of_odd_eq_zero hodd]
  have heven_term : ∀ k : ℕ,
      (ρ ^ (2 * k) / ((2 * k)! : ℝ)) *
        (∫ u : ℝ, |u| ^ α₁ * u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) *
        (∫ v : ℝ, |v| ^ α₂ * v ^ (2 * k) * Real.exp (-(v ^ 2 / 2))) =
      ((2 : ℝ) ^ ((α₁ + 1) / 2) * Real.Gamma ((α₁ + 1) / 2) *
          ((2 : ℝ) ^ ((α₂ + 1) / 2) * Real.Gamma ((α₂ + 1) / 2))) *
        (ordinaryHypergeometricCoefficient ((1 + α₁) / 2) ((1 + α₂) / 2) (1 / 2) k *
          (ρ ^ 2) ^ k) := by
    intro k
    rw [integral_abs_rpow_mul_pow_even_exp hα₁ k, integral_abs_rpow_mul_pow_even_exp hα₂ k]
    simp only [ordinaryHypergeometricCoefficient]
    have h2k : ((2 * k)! : ℝ) = (ascPochhammer ℝ k).eval (1 / 2) * (4 : ℝ) ^ k * (k ! : ℝ) :=
      (ascPochhammer_half_mul_factorial k).symm
    have h24 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hρ2 : ρ ^ (2 * k) = (ρ ^ 2) ^ k := pow_mul ρ 2 k
    have hph : (ascPochhammer ℝ k).eval (1 / 2) ≠ 0 :=
      (ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)).ne'
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [h2k, hρ2]
    have hcomb : (2 : ℝ) ^ ((α₁ + 1) / 2) * Real.Gamma ((α₁ + 1) / 2) * (2 : ℝ) ^ k *
        (ascPochhammer ℝ k).eval ((1 + α₁) / 2) *
        ((2 : ℝ) ^ ((α₂ + 1) / 2) * Real.Gamma ((α₂ + 1) / 2) * (2 : ℝ) ^ k *
          (ascPochhammer ℝ k).eval ((1 + α₂) / 2)) =
        ((2 : ℝ) ^ ((α₁ + 1) / 2) * Real.Gamma ((α₁ + 1) / 2) *
          ((2 : ℝ) ^ ((α₂ + 1) / 2) * Real.Gamma ((α₂ + 1) / 2))) *
          ((4 : ℝ) ^ k * (ascPochhammer ℝ k).eval ((1 + α₁) / 2) *
            (ascPochhammer ℝ k).eval ((1 + α₂) / 2)) := by rw [← h24]; ring
    rw [mul_assoc, hcomb]
    field_simp [hph, h4k, hkf]
  simp_rw [heven_term]
  rw [tsum_mul_left]
  have hρ2 : ‖ρ ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ρ)]
    exact sq_lt_one_of_abs_lt_one hρ
  rw [(hasSum_ordinaryHypergeometric ((1 + α₁) / 2) ((1 + α₂) / 2) (1 / 2) hρ2).tsum_eq]

/-- **Nabeya's formula (1951)**: for a centered unit-variance bivariate Gaussian vector with
correlation `|ρ| < 1` and exponents `-1 < α₁`, `-1 < α₂`, the joint fractional absolute moment is
expressed via the Gauss hypergeometric function `₂F₁(-α₁ / 2, -α₂ / 2; 1 / 2; ρ²)`. -/
theorem integral_abs_rpow_mul_bivariateGaussian_eq_hypergeometric {ρ α₁ α₂ : ℝ}
    (hρ : |ρ| < 1) (hα₁ : -1 < α₁) (hα₂ : -1 < α₂) :
    ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂
        ∂multivariateGaussian 0 (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else ρ) =
      (∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1) *
        (∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1) *
        ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) (ρ ^ 2) := by
  change ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂
      ∂multivariateGaussian 0 (corrMatrix ρ) = _
  have hS : (corrMatrix ρ).PosDef := corrMatrix_posDef hρ
  have h1ρ : 0 < 1 - ρ ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hρ)
  set c : ℝ := √(1 - ρ ^ 2) with hc_def
  have hcpos : 0 < c := Real.sqrt_pos.mpr h1ρ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 (corrMatrix ρ))
      (.of_forall fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 (corrMatrix ρ) x)]
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul]
  have hscale : ∫ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal 0 (corrMatrix ρ) x *
        (|x 0| ^ α₁ * |x 1| ^ α₂) =
      (1 - ρ ^ 2) * ∫ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.Probability.multivariateGaussianPDFReal 0 (corrMatrix ρ) (c • x) *
          (|(c • x) 0| ^ α₁ * |(c • x) 1| ^ α₂) := by
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 (corrMatrix ρ) x *
          (|x 0| ^ α₁ * |x 1| ^ α₂)) c (hR := hcpos.le)
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, hc_def, Real.sq_sqrt h1ρ.le] at hsmul
    rw [hsmul, ← mul_assoc, mul_inv_cancel₀ h1ρ.ne', one_mul]
  rw [hscale]
  have hsimp : (1 - ρ ^ 2) * ∫ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal 0 (corrMatrix ρ) (c • x) *
        (|(c • x) 0| ^ α₁ * |(c • x) 1| ^ α₂) =
      (2 * π)⁻¹ * (1 - ρ ^ 2) ^ ((1 + α₁ + α₂) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ *
          Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2 + ρ * x 0 * x 1) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    ext x
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero, Fintype.card_fin, Nat.cast_ofNat, corrMatrix_det, corrMatrix_inv_quad hρ,
      PiLp.smul_apply, smul_eq_mul]
    have h2pi : (2 * π) ^ (-(2 : ℝ) / 2) = (2 * π)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hdet : (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) = c⁻¹ := by
      rw [hc_def, Real.sqrt_eq_rpow, ← Real.rpow_neg h1ρ.le]
      congr 1; ring
    have h1 : |c * x 0| ^ α₁ = c ^ α₁ * |x 0| ^ α₁ := by
      rw [abs_mul, abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg _)]
    have h2 : |c * x 1| ^ α₂ = c ^ α₂ * |x 1| ^ α₂ := by
      rw [abs_mul, abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg _)]
    have hc_pow : (1 - ρ ^ 2) * c⁻¹ * c ^ α₁ * c ^ α₂ =
        (1 - ρ ^ 2) ^ ((1 + α₁ + α₂) / 2) := by
      have hcinv : (1 - ρ ^ 2) * c⁻¹ = c := by
        rw [← div_eq_mul_inv, div_eq_iff hcpos.ne', hc_def, Real.mul_self_sqrt h1ρ.le]
      calc
        (1 - ρ ^ 2) * c⁻¹ * c ^ α₁ * c ^ α₂
            = c * c ^ α₁ * c ^ α₂ := by rw [hcinv]
        _ = c ^ (1 : ℝ) * c ^ α₁ * c ^ α₂ := by rw [Real.rpow_one]
        _ = c ^ (1 + α₁ + α₂) := by rw [← Real.rpow_add hcpos, ← Real.rpow_add hcpos]
        _ = (1 - ρ ^ 2) ^ ((1 + α₁ + α₂) / 2) := by
              rw [hc_def, Real.sqrt_eq_rpow, ← Real.rpow_mul h1ρ.le]; congr 1; ring
    have hexp : -((1 - ρ ^ 2)⁻¹ * ((c * x 0) ^ 2 - 2 * ρ * (c * x 0) * (c * x 1) +
        (c * x 1) ^ 2)) / 2 = -(x 0 ^ 2 + x 1 ^ 2) / 2 + ρ * x 0 * x 1 := by
      have hc2 : c ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
      have hnum : (c * x 0) ^ 2 - 2 * ρ * (c * x 0) * (c * x 1) + (c * x 1) ^ 2 =
          c ^ 2 * (x 0 ^ 2 - 2 * ρ * x 0 * x 1 + x 1 ^ 2) := by ring
      rw [hnum, hc2]
      field_simp [h1ρ.ne']
      ring
    rw [h2pi, hdet, h1, h2, hexp]
    calc
      (1 - ρ ^ 2) * ((2 * π)⁻¹ * c⁻¹ * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2 + ρ * x 0 * x 1) *
          (c ^ α₁ * |x 0| ^ α₁ * (c ^ α₂ * |x 1| ^ α₂)))
          = (2 * π)⁻¹ * ((1 - ρ ^ 2) * c⁻¹ * c ^ α₁ * c ^ α₂) *
              (|x 0| ^ α₁ * |x 1| ^ α₂ *
                Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2 + ρ * x 0 * x 1)) := by ring
      _ = (2 * π)⁻¹ * (1 - ρ ^ 2) ^ ((1 + α₁ + α₂) / 2) *
            (|x 0| ^ α₁ * |x 1| ^ α₂ *
              Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2 + ρ * x 0 * x 1)) := by rw [hc_pow]
  rw [hsimp]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hto_prod : ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ *
      Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2 + ρ * x 0 * x 1) =
      ∫ p : ℝ × ℝ, |p.1| ^ α₁ * |p.2| ^ α₂ *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + ρ * p.1 * p.2) :=
    he.integral_comp' (g := fun p : ℝ × ℝ ↦
      |p.1| ^ α₁ * |p.2| ^ α₂ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + ρ * p.1 * p.2))
  rw [hto_prod, integral_prod_abs_rpow_exp_mul hρ hα₁ hα₂]
  have heuler := Real.ordinaryHypergeometric_euler_transform (-α₁ / 2) (-α₂ / 2)
    (c := (1 / 2 : ℝ)) (fun n ↦ by positivity) (x := ρ ^ 2)
    (by rw [abs_of_nonneg (sq_nonneg ρ)]; exact sq_lt_one_of_abs_lt_one hρ)
  have hc1 : (1 / 2 : ℝ) - (-α₁ / 2) - (-α₂ / 2) = (1 + α₁ + α₂) / 2 := by ring
  have hca : (1 / 2 : ℝ) - (-α₁ / 2) = (1 + α₁) / 2 := by ring
  have hcb : (1 / 2 : ℝ) - (-α₂ / 2) = (1 + α₂) / 2 := by ring
  rw [hc1, hca, hcb] at heuler
  have hg1 := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 1 hα₁
  have hg2 := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 1 hα₂
  simp only [sub_zero, NNReal.coe_one, mul_one] at hg1 hg2
  rw [hg1, hg2]
  have h2fac : (2 * π)⁻¹ * ((2 : ℝ) ^ ((α₁ + 1) / 2) * Real.Gamma ((α₁ + 1) / 2) *
        ((2 : ℝ) ^ ((α₂ + 1) / 2) * Real.Gamma ((α₂ + 1) / 2))) =
      ((2 : ℝ) ^ (α₁ / 2) * Real.Gamma ((α₁ + 1) / 2) / √π) *
        ((2 : ℝ) ^ (α₂ / 2) * Real.Gamma ((α₂ + 1) / 2) / √π) := by
    have h2split1 : (2 : ℝ) ^ ((α₁ + 1) / 2) = (2 : ℝ) ^ (α₁ / 2) * √2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have h2split2 : (2 : ℝ) ^ ((α₂ + 1) / 2) = (2 : ℝ) ^ (α₂ / 2) * √2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqpi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [h2split1, h2split2]
    calc
      (2 * π)⁻¹ * ((2 : ℝ) ^ (α₁ / 2) * √2 * Real.Gamma ((α₁ + 1) / 2) *
          ((2 : ℝ) ^ (α₂ / 2) * √2 * Real.Gamma ((α₂ + 1) / 2)))
          = (√2 * √2) / (2 * (√π * √π)) *
              ((2 : ℝ) ^ (α₁ / 2) * Real.Gamma ((α₁ + 1) / 2) *
                ((2 : ℝ) ^ (α₂ / 2) * Real.Gamma ((α₂ + 1) / 2))) := by
              rw [hsqpi]; ring
      _ = ((2 : ℝ) ^ (α₁ / 2) * Real.Gamma ((α₁ + 1) / 2) / √π) *
            ((2 : ℝ) ^ (α₂ / 2) * Real.Gamma ((α₂ + 1) / 2) / √π) := by
            rw [hsq2]; field_simp [hpi]
  calc
    (2 * π)⁻¹ * (1 - ρ ^ 2) ^ ((1 + α₁ + α₂) / 2) *
        ((2 : ℝ) ^ ((α₁ + 1) / 2) * Real.Gamma ((α₁ + 1) / 2) *
          ((2 : ℝ) ^ ((α₂ + 1) / 2) * Real.Gamma ((α₂ + 1) / 2)) *
          ordinaryHypergeometric ((1 + α₁) / 2) ((1 + α₂) / 2) (1 / 2) (ρ ^ 2))
        = ((2 * π)⁻¹ * ((2 : ℝ) ^ ((α₁ + 1) / 2) * Real.Gamma ((α₁ + 1) / 2) *
            ((2 : ℝ) ^ ((α₂ + 1) / 2) * Real.Gamma ((α₂ + 1) / 2)))) *
          ((1 - ρ ^ 2) ^ ((1 + α₁ + α₂) / 2) *
            ordinaryHypergeometric ((1 + α₁) / 2) ((1 + α₂) / 2) (1 / 2) (ρ ^ 2)) := by ring
    _ = ((2 : ℝ) ^ (α₁ / 2) * Real.Gamma ((α₁ + 1) / 2) / √π) *
          ((2 : ℝ) ^ (α₂ / 2) * Real.Gamma ((α₂ + 1) / 2) / √π) *
          ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) (ρ ^ 2) := by
          rw [h2fac, ← heuler]

private lemma integral_abs_rpow_eval_multivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i : Fin 2) (α : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), |x i| ^ α ∂multivariateGaussian 0 S =
      ∫ u : ℝ, |u| ^ α ∂gaussianReal 0 (S i i).toNNReal := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) i = 0 := rfl
  rw [h0] at hmp
  have hm : Measurable (fun u : ℝ ↦ |u| ^ α) := by fun_prop
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]

private lemma ae_eval_eq_zero_of_diag_eq_zero {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i : Fin 2) (hii : S i i = 0) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂multivariateGaussian 0 S, x i = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) i = 0 := rfl
  rw [h0, hii, Real.toNNReal_zero, gaussianReal_zero_var] at hmp
  rw [ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ¬ x i = 0} =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
  rw [hset, hmp.measure_preimage (MeasurableSet.singleton 0).compl.nullMeasurableSet]
  simp

private lemma map_diag_multivariateGaussian_corr {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h0 : 0 < S 0 0) (h1 : 0 < S 1 1)
    {ρ : ℝ} (hρ_eq : ρ = S 0 1 / (√(S 0 0) * √(S 1 1))) (hρ_lt : |ρ| < 1) :
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then √(S 0 0) else √(S 1 1)) else 0)
    (multivariateGaussian 0 (corrMatrix ρ)).map D = multivariateGaussian 0 S := by
  intro D
  have hR : (corrMatrix ρ).PosSemidef := (corrMatrix_posDef hρ_lt).posSemidef
  have hSsym : S 1 0 = S 0 1 := by
    have := congr_fun (congr_fun hS.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have hρ_mul : ρ * √(S 0 0) * √(S 1 1) = S 0 1 := by
    rw [hρ_eq]
    have h0' : √(S 0 0) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have h1' : √(S 1 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    field_simp [h0', h1']
  refine Measure.ext_of_charFun ?_
  ext t
  have hD_apply : ∀ y : EuclideanSpace ℝ (Fin 2),
      D y 0 = √(S 0 0) * y 0 ∧ D y 1 = √(S 1 1) * y 1 := by
    intro y
    constructor <;>
      simp [D, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪t, D y⟫ = ⟪D t, y⟫ := by
    intro y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      (hD_apply y).1, (hD_apply y).2, (hD_apply t).1, (hD_apply t).2]
    ring
  rw [charFun_apply, integral_map D.continuous.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (⟪x, t⟫ * Complex.I)) _)]
  have hinner' : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪D y, t⟫ = ⟪y, D t⟫ := fun y ↦ by
    rw [real_inner_comm, hinner y, real_inner_comm]
  simp_rw [hinner']
  rw [← charFun_apply, charFun_multivariateGaussian hR, charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 2
  have hquad : (D t) ⬝ᵥ corrMatrix ρ *ᵥ (D t) = t ⬝ᵥ S *ᵥ t := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, corrMatrix, Matrix.of_apply,
      (hD_apply t).1, (hD_apply t).2]
    norm_num
    have hs0 : √(S 0 0) * √(S 0 0) = S 0 0 := Real.mul_self_sqrt h0.le
    have hs1 : √(S 1 1) * √(S 1 1) = S 1 1 := Real.mul_self_sqrt h1.le
    rw [hSsym]
    calc
      √(S 0 0) * t 0 * (√(S 0 0) * t 0 + ρ * (√(S 1 1) * t 1)) +
          √(S 1 1) * t 1 * (ρ * (√(S 0 0) * t 0) + √(S 1 1) * t 1)
          = (√(S 0 0) * √(S 0 0)) * t 0 * t 0 +
            2 * (ρ * √(S 0 0) * √(S 1 1)) * t 0 * t 1 +
            (√(S 1 1) * √(S 1 1)) * t 1 * t 1 := by ring
      _ = S 0 0 * t 0 * t 0 + 2 * S 0 1 * t 0 * t 1 + S 1 1 * t 1 * t 1 := by
            rw [hs0, hs1, hρ_mul]
      _ = t 0 * (S 0 0 * t 0 + S 0 1 * t 1) + t 1 * (S 0 1 * t 0 + S 1 1 * t 1) := by ring
  rw [hquad]

private lemma map_collinear_gaussianReal {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h0 : 0 < S 0 0) (h1 : 0 < S 1 1)
    {ρ : ℝ} (hρ_eq : ρ = S 0 1 / (√(S 0 0) * √(S 1 1))) (hρ_sq : ρ ^ 2 = 1) :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√(S 0 0), ρ * √(S 1 1)]
    (gaussianReal 0 1).map (fun z : ℝ ↦ z • v) = multivariateGaussian 0 S := by
  intro v
  have hSsym : S 1 0 = S 0 1 := by
    have := congr_fun (congr_fun hS.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have hρ_mul : ρ * √(S 0 0) * √(S 1 1) = S 0 1 := by
    rw [hρ_eq]
    have h0' : √(S 0 0) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have h1' : √(S 1 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    field_simp [h0', h1']
  refine Measure.ext_of_charFun ?_
  ext t
  have hmeas : Measurable (fun z : ℝ ↦ z • v) := by fun_prop
  rw [charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (⟪x, t⟫ * Complex.I)) _)]
  have hinner : ∀ z : ℝ, ⟪z • v, t⟫ = ⟪t, v⟫ * z := fun z ↦ by
    rw [real_inner_comm, inner_smul_right, mul_comm]
  simp_rw [hinner]
  have hcf : ∫ z : ℝ, Complex.exp ((⟪t, v⟫ * z : ℝ) * Complex.I) ∂gaussianReal 0 1 =
      charFun (gaussianReal 0 1) ⟪t, v⟫ := by
    rw [charFun_apply_real]
    congr 1
    ext z
    simp [mul_comm]
  rw [hcf, charFun_gaussianReal, charFun_multivariateGaussian hS]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, mul_zero, Complex.ofReal_zero,
    zero_mul, zero_sub, inner_zero_right]
  congr 2
  have hquad : ⟪t, v⟫ ^ 2 = t ⬝ᵥ S *ᵥ t := by
    have htv : ⟪t, v⟫ = t 0 * √(S 0 0) + t 1 * (ρ * √(S 1 1)) := by
      simp [v, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [htv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hs0 : √(S 0 0) ^ 2 = S 0 0 := Real.sq_sqrt h0.le
    have hs1 : √(S 1 1) ^ 2 = S 1 1 := Real.sq_sqrt h1.le
    rw [hSsym]
    calc
      (t 0 * √(S 0 0) + t 1 * (ρ * √(S 1 1))) ^ 2
          = t 0 ^ 2 * √(S 0 0) ^ 2 + 2 * (ρ * √(S 0 0) * √(S 1 1)) * t 0 * t 1 +
            ρ ^ 2 * √(S 1 1) ^ 2 * t 1 ^ 2 := by ring
      _ = t 0 ^ 2 * S 0 0 + 2 * S 0 1 * t 0 * t 1 + 1 * S 1 1 * t 1 ^ 2 := by
            rw [hs0, hs1, hρ_mul, hρ_sq]
      _ = t 0 * (S 0 0 * t 0 + S 0 1 * t 1) + t 1 * (S 0 1 * t 0 + S 1 1 * t 1) := by ring
  rw [← Complex.ofReal_pow, hquad]

private lemma integral_abs_rpow_add_gaussianReal_one {α₁ α₂ : ℝ} (hα₁ : -1 < α₁)
    (hα₂ : -1 < α₂) (hsum : -1 < α₁ + α₂) :
    ∫ z : ℝ, |z| ^ (α₁ + α₂) ∂gaussianReal 0 1 =
      bivariateGaussianMomentBound α₁ α₂ *
        (∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1) *
        (∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1) := by
  have hg12 := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 1 hsum
  have hg1 := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 1 hα₁
  have hg2 := TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 1 hα₂
  simp only [sub_zero, NNReal.coe_one, mul_one] at hg12 hg1 hg2
  rw [hg12, hg1, hg2, bivariateGaussianMomentBound_apply, Real.Gamma_one_half_eq]
  have h2sum : (2 : ℝ) ^ ((α₁ + α₂) / 2) = (2 : ℝ) ^ (α₁ / 2) * (2 : ℝ) ^ (α₂ / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hG1 : Real.Gamma ((α₁ + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((α₂ + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha1 : 1 / 2 + α₁ / 2 = (α₁ + 1) / 2 := by ring
  have ha2 : 1 / 2 + α₂ / 2 = (α₂ + 1) / 2 := by ring
  have ha12 : 1 / 2 + (α₁ + α₂) / 2 = (α₁ + α₂ + 1) / 2 := by ring
  rw [h2sum, ha1, ha2, ha12]
  field_simp [hG1, hG2, hpi]

private lemma bivariateGaussian_product_bounds_of_diag_pos {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h0_pos : 0 < S 0 0) (h1_pos : 0 < S 1 1)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S ∧
    ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S ≤
      bivariateGaussianMomentBound α₁ α₂ *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) := by
  set σ₀ : ℝ := √(S 0 0) with hσ₀_def
  set σ₁ : ℝ := √(S 1 1) with hσ₁_def
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr h0_pos
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr h1_pos
  set ρ : ℝ := S 0 1 / (σ₀ * σ₁) with hρ_def
  have hSsym : S 1 0 = S 0 1 := by
    have := congr_fun (congr_fun hS.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have hdet : 0 ≤ S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    have hdn := hS.det_nonneg
    rw [Matrix.det_fin_two, hSsym, ← sq] at hdn
    exact hdn
  have hρ_sq_le : ρ ^ 2 ≤ 1 := by
    rw [hρ_def, div_pow, mul_pow, hσ₀_def, hσ₁_def, Real.sq_sqrt h0_pos.le,
      Real.sq_sqrt h1_pos.le, div_le_one (by positivity)]
    linarith
  have hm0 : ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S =
      σ₀ ^ α₁ * ∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1 := by
    rw [integral_abs_rpow_eval_multivariateGaussian hS 0 α₁,
      integral_abs_rpow_gaussianReal_eq_mul (by linarith),
      Real.coe_toNNReal _ h0_pos.le, hσ₀_def, Real.sqrt_eq_rpow, ← Real.rpow_mul h0_pos.le]
    congr 2; ring
  have hm1 : ∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S =
      σ₁ ^ α₂ * ∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1 := by
    rw [integral_abs_rpow_eval_multivariateGaussian hS 1 α₂,
      integral_abs_rpow_gaussianReal_eq_mul (by linarith),
      Real.coe_toNNReal _ h1_pos.le, hσ₁_def, Real.sqrt_eq_rpow, ← Real.rpow_mul h1_pos.le]
    congr 2; ring
  have hZ1 : 0 ≤ ∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1 :=
    (integral_abs_rpow_gaussianReal_pos one_ne_zero (by linarith)).le
  have hZ2 : 0 ≤ ∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1 :=
    (integral_abs_rpow_gaussianReal_pos one_ne_zero (by linarith)).le
  have hm_prod_nonneg : 0 ≤ (σ₀ ^ α₁ * ∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1) *
      (σ₁ ^ α₂ * ∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1) := by positivity
  have hm_g : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁ * |x 1| ^ α₂) := by
    fun_prop
  rcases eq_or_lt_of_le hρ_sq_le with hρ_eq1 | hρ_lt1
  · have hmap := map_collinear_gaussianReal hS h0_pos h1_pos hρ_def hρ_eq1
    set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![σ₀, ρ * σ₁] with hv_def
    have hint : ∫ x : EuclideanSpace ℝ (Fin 2),
        |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S =
        σ₀ ^ α₁ * σ₁ ^ α₂ * ∫ z : ℝ, |z| ^ (α₁ + α₂) ∂gaussianReal 0 1 := by
      have hmv : Measurable (fun z : ℝ ↦ z • v) := by fun_prop
      rw [← hmap, integral_map hmv.aemeasurable hm_g.aestronglyMeasurable, ← integral_const_mul]
      congr 1
      ext z
      have hv0 : (z • v) 0 = z * σ₀ := by simp [hv_def]
      have hv1 : (z • v) 1 = z * (ρ * σ₁) := by simp [hv_def]
      have hρabs : |ρ| = 1 := by
        have h1 : |ρ| ^ 2 = 1 := by rw [sq_abs, hρ_eq1]
        rcases sq_eq_one_iff.mp h1 with h | h
        · exact h
        · linarith [abs_nonneg ρ]
      rw [hv0, hv1, abs_mul, abs_mul, abs_mul, abs_of_pos hσ₀, abs_of_pos hσ₁, hρabs, one_mul,
        Real.mul_rpow (abs_nonneg z) hσ₀.le, Real.mul_rpow (abs_nonneg z) hσ₁.le]
      have hzpow : |z| ^ α₁ * |z| ^ α₂ = |z| ^ (α₁ + α₂) := by
        by_cases hz : z = 0
        · simp [hz, Real.zero_rpow hα₁.ne', Real.zero_rpow (by linarith : α₁ + α₂ ≠ 0)]
        · exact (Real.rpow_add (abs_pos.mpr hz) α₁ α₂).symm
      calc
        |z| ^ α₁ * σ₀ ^ α₁ * (|z| ^ α₂ * σ₁ ^ α₂)
            = σ₀ ^ α₁ * σ₁ ^ α₂ * (|z| ^ α₁ * |z| ^ α₂) := by ring
        _ = σ₀ ^ α₁ * σ₁ ^ α₂ * |z| ^ (α₁ + α₂) := by rw [hzpow]
    rw [hint, integral_abs_rpow_add_gaussianReal_one (by linarith) (by linarith) (by linarith),
      hm0, hm1]
    have heq : σ₀ ^ α₁ * σ₁ ^ α₂ *
        (bivariateGaussianMomentBound α₁ α₂ * (∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1) *
          (∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1)) =
        bivariateGaussianMomentBound α₁ α₂ *
          (σ₀ ^ α₁ * ∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1) *
          (σ₁ ^ α₂ * ∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1) := by ring
    rw [heq]
    refine ⟨?_, le_rfl⟩
    have hge1 := one_le_bivariateGaussianMomentBound hα₁.le hα₂.le
    rw [mul_assoc (bivariateGaussianMomentBound α₁ α₂)]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 hm_prod_nonneg
  · have hρ_abs : |ρ| < 1 := abs_lt_one_of_sq_lt_one hρ_lt1
    have hmap := map_diag_multivariateGaussian_corr hS h0_pos h1_pos hρ_def hρ_abs
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then σ₀ else σ₁) else 0)
    have hD_apply : ∀ y : EuclideanSpace ℝ (Fin 2), D y 0 = σ₀ * y 0 ∧ D y 1 = σ₁ * y 1 := by
      intro y
      constructor <;> simp [D, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
    have hint : ∫ x : EuclideanSpace ℝ (Fin 2),
        |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S =
        (σ₀ ^ α₁ * ∫ u : ℝ, |u| ^ α₁ ∂gaussianReal 0 1) *
          (σ₁ ^ α₂ * ∫ v : ℝ, |v| ^ α₂ ∂gaussianReal 0 1) *
          ordinaryHypergeometric (-α₁ / 2) (-α₂ / 2) (1 / 2) (ρ ^ 2) := by
      rw [← hmap, integral_map D.continuous.aemeasurable hm_g.aestronglyMeasurable]
      have hfactor : ∫ y : EuclideanSpace ℝ (Fin 2),
          |D y 0| ^ α₁ * |D y 1| ^ α₂ ∂multivariateGaussian 0 (corrMatrix ρ) =
          σ₀ ^ α₁ * σ₁ ^ α₂ *
            ∫ y : EuclideanSpace ℝ (Fin 2),
              |y 0| ^ α₁ * |y 1| ^ α₂ ∂multivariateGaussian 0 (corrMatrix ρ) := by
        rw [← integral_const_mul]
        congr 1
        ext y
        rw [(hD_apply y).1, (hD_apply y).2, abs_mul, abs_mul, abs_of_pos hσ₀, abs_of_pos hσ₁,
          Real.mul_rpow hσ₀.le (abs_nonneg _), Real.mul_rpow hσ₁.le (abs_nonneg _)]
        ring
      rw [hfactor]
      have hnab := integral_abs_rpow_mul_bivariateGaussian_eq_hypergeometric hρ_abs
        (by linarith : -1 < α₁) (by linarith : -1 < α₂)
      change σ₀ ^ α₁ * σ₁ ^ α₂ *
          ∫ y : EuclideanSpace ℝ (Fin 2),
            |y 0| ^ α₁ * |y 1| ^ α₂ ∂multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else ρ) = _
      rw [hnab]
      ring
    rw [hint, hm0, hm1]
    have hmem : ρ ^ 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨sq_nonneg ρ, hρ_lt1⟩
    have hlo := one_le_ordinaryHypergeometric_neg_half hα₁.le hα₂.le hmem
    have hhi := ordinaryHypergeometric_neg_half_le_bound hα₁.le hα₂.le hmem
    constructor
    · simpa [mul_one] using mul_le_mul_of_nonneg_left hlo hm_prod_nonneg
    · rw [mul_assoc (bivariateGaussianMomentBound α₁ α₂),
        mul_comm (bivariateGaussianMomentBound α₁ α₂)]
      exact mul_le_mul_of_nonneg_left hhi hm_prod_nonneg

private lemma bivariateGaussian_product_bounds_aux {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S ∧
    ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S ≤
      bivariateGaussianMomentBound α₁ α₂ *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · simp [bivariateGaussianMomentBound_zero_left (by linarith : -1 < α₂)]
  rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
  · simp [bivariateGaussianMomentBound_zero_right (by linarith : -1 < α₁)]
  rcases eq_or_lt_of_le (hS.diag_nonneg (i := 0)) with h0_eq | h0_pos
  · have hae := ae_eval_eq_zero_of_diag_eq_zero hS 0 h0_eq.symm
    have h1 : ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S = 0 := by
      have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁) =ᵐ[multivariateGaussian 0 S]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        simp [hx, Real.zero_rpow hα₁_pos.ne']
      rw [integral_congr_ae this, integral_zero]
    have h12 : ∫ x : EuclideanSpace ℝ (Fin 2),
        |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S = 0 := by
      have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁ * |x 1| ^ α₂) =ᵐ[
          multivariateGaussian 0 S] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        simp [hx, Real.zero_rpow hα₁_pos.ne']
      rw [integral_congr_ae this, integral_zero]
    simp [h1, h12]
  rcases eq_or_lt_of_le (hS.diag_nonneg (i := 1)) with h1_eq | h1_pos
  · have hae := ae_eval_eq_zero_of_diag_eq_zero hS 1 h1_eq.symm
    have h2 : ∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S = 0 := by
      have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| ^ α₂) =ᵐ[multivariateGaussian 0 S]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        simp [hx, Real.zero_rpow hα₂_pos.ne']
      rw [integral_congr_ae this, integral_zero]
    have h12 : ∫ x : EuclideanSpace ℝ (Fin 2),
        |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S = 0 := by
      have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁ * |x 1| ^ α₂) =ᵐ[
          multivariateGaussian 0 S] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        simp [hx, Real.zero_rpow hα₂_pos.ne']
      rw [integral_congr_ae this, integral_zero]
    simp [h2, h12]
  exact bivariateGaussian_product_bounds_of_diag_pos hS h0_pos h1_pos hα₁_pos hα₂_pos

/-- **Bivariate Gaussian product lower inequality (Karlin--Rinott 1981)**: for any centered
bivariate Gaussian law `multivariateGaussian 0 S` with positive-semidefinite covariance `S` and
nonnegative exponents `α₁, α₂`, `𝔼[|X₁| ^ α₁] 𝔼[|X₂| ^ α₂] ≤ 𝔼[|X₁| ^ α₁ |X₂| ^ α₂]`. -/
theorem integral_abs_rpow_mul_ge_mul_multivariateGaussian
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S :=
  (bivariateGaussian_product_bounds_aux hS hα₁ hα₂).1

/-- **Bivariate Gaussian product upper inequality**: for any centered bivariate Gaussian law
`multivariateGaussian 0 S` with positive-semidefinite covariance `S` and nonnegative exponents
`α₁, α₂`, `𝔼[|X₁| ^ α₁ |X₂| ^ α₂]` is bounded above by
`bivariateGaussianMomentBound α₁ α₂ * 𝔼[|X₁| ^ α₁] * 𝔼[|X₂| ^ α₂]`. -/
theorem integral_abs_rpow_mul_le_bound_multivariateGaussian
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂multivariateGaussian 0 S ≤
      bivariateGaussianMomentBound α₁ α₂ *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) :=
  (bivariateGaussian_product_bounds_aux hS hα₁ hα₂).2

/-- Identification of the law of a finite-dimensional Gaussian random vector `X` with
`multivariateGaussian (∫ ω, X ω ∂P) (TauCeti.covMatrix (P.map X))`. -/
theorem HasGaussianLaw.map_eq_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) :
    P.map X = multivariateGaussian (∫ ω, X ω ∂P) (TauCeti.covMatrix (P.map X)) := by
  have _ : IsGaussian (P.map X) := hX.isGaussian_map
  have hmean : ∫ x : EuclideanSpace ℝ ι, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable measurable_id.aestronglyMeasurable
  rw [← hmean]
  exact TauCeti.Probability.eq_multivariateGaussian_covMatrix (P.map X)

/-- **Bivariate Gaussian product lower inequality for random vectors**: for any centered
Gaussian random vector `X : Ω → EuclideanSpace ℝ (Fin 2)` and exponents `0 ≤ α₁`, `0 ≤ α₂`,
`𝔼[|X 0| ^ α₁] 𝔼[|X 1| ^ α₂] ≤ 𝔼[|X 0| ^ α₁ |X 1| ^ α₂]`. -/
theorem HasGaussianLaw.integral_abs_rpow_mul_ge_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    (∫ ω, |X ω 0| ^ α₁ ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) ≤
      ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P := by
  have hG : IsGaussian (P.map X) := hX.isGaussian_map
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  have hmap : P.map X = multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
    simpa [hmean] using hX.map_eq_multivariateGaussian
  have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁) := by fun_prop
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| ^ α₂) := by fun_prop
  have hm01 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁ * |x 1| ^ α₂) := by
    fun_prop
  have h0 : ∫ ω, |X ω 0| ^ α₁ ∂P =
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂(P.map X) :=
    (integral_map hX.aemeasurable hm0.aestronglyMeasurable).symm
  have h1 : ∫ ω, |X ω 1| ^ α₂ ∂P =
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂(P.map X) :=
    (integral_map hX.aemeasurable hm1.aestronglyMeasurable).symm
  have h01 : ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P =
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂(P.map X) :=
    (integral_map hX.aemeasurable hm01.aestronglyMeasurable).symm
  rw [h0, h1, h01, hmap]
  exact integral_abs_rpow_mul_ge_mul_multivariateGaussian hS hα₁ hα₂

/-- **Bivariate Gaussian product upper inequality for random vectors**: for any centered
Gaussian random vector `X : Ω → EuclideanSpace ℝ (Fin 2)` and exponents `0 ≤ α₁`, `0 ≤ α₂`,
`𝔼[|X 0| ^ α₁ |X 1| ^ α₂]` is bounded above by
`bivariateGaussianMomentBound α₁ α₂ * 𝔼[|X 0| ^ α₁] * 𝔼[|X 1| ^ α₂]`. -/
theorem HasGaussianLaw.integral_abs_rpow_mul_le_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P ≤
      bivariateGaussianMomentBound α₁ α₂ *
        (∫ ω, |X ω 0| ^ α₁ ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) := by
  have hG : IsGaussian (P.map X) := hX.isGaussian_map
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  have hmap : P.map X = multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
    simpa [hmean] using hX.map_eq_multivariateGaussian
  have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁) := by fun_prop
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| ^ α₂) := by fun_prop
  have hm01 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ α₁ * |x 1| ^ α₂) := by
    fun_prop
  have h0 : ∫ ω, |X ω 0| ^ α₁ ∂P =
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ ∂(P.map X) :=
    (integral_map hX.aemeasurable hm0.aestronglyMeasurable).symm
  have h1 : ∫ ω, |X ω 1| ^ α₂ ∂P =
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂(P.map X) :=
    (integral_map hX.aemeasurable hm1.aestronglyMeasurable).symm
  have h01 : ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P =
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ α₁ * |x 1| ^ α₂ ∂(P.map X) :=
    (integral_map hX.aemeasurable hm01.aestronglyMeasurable).symm
  rw [h0, h1, h01, hmap]
  exact integral_abs_rpow_mul_le_bound_multivariateGaussian hS hα₁ hα₂

end ProbabilityTheory
