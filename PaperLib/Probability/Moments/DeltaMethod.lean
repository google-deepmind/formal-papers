module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Second-Order Delta-Method Approximations and Comonotone Covariance

This module develops second-order Taylor (delta-method) mean and variance approximations for
real-valued transformations of random variables, a quantitative third-order Lagrange remainder
bound on expectations, closed-form delta-method specializations (`r⁻¹`, `(c * r)⁻¹`, `r ^ p`,
`log (1 + x)`, `logb 2 (1 + x)`), and Chebyshev's comonotone covariance inequality with strict
positivity for non-degenerate random variables.

## Main declarations

- `ProbabilityTheory.taylorMeanApprox`, `ProbabilityTheory.taylorMeanApprox_def`,
  `ProbabilityTheory.taylorVarApprox`, `ProbabilityTheory.taylorVarApprox_def`,
  `ProbabilityTheory.taylorVarCrossTerm`, `ProbabilityTheory.taylorVarCrossTerm_def`,
  `ProbabilityTheory.taylorVarCrossTerm_self`, `ProbabilityTheory.taylorVarCrossTerm_comm`.
- `ProbabilityTheory.taylorMeanApprox_const`, `ProbabilityTheory.taylorMeanApprox_const_mul`,
  `ProbabilityTheory.taylorMeanApprox_add`, `ProbabilityTheory.taylorMeanApprox_sub`,
  `ProbabilityTheory.taylorMeanApprox_linear_comb`, `ProbabilityTheory.taylorVarApprox_const`,
  `ProbabilityTheory.taylorVarApprox_const_mul`, `ProbabilityTheory.taylorVarApprox_add_const`,
  `ProbabilityTheory.taylorVarApprox_linear_comb`.
- `ProbabilityTheory.integral_quadratic_eq_taylorMeanApprox`,
  `ProbabilityTheory.integral_taylorPolyTwo_eq_taylorMeanApprox`,
  `ProbabilityTheory.variance_taylorPolyTwo_eq`.
- `ProbabilityTheory.abs_integral_sub_taylorMeanApprox_le_of_contDiffOn`,
  `ProbabilityTheory.abs_integral_sub_taylorMeanApprox_le_of_Ioi`.
- `ProbabilityTheory.taylorMeanApprox_inv`, `ProbabilityTheory.taylorVarApprox_inv`,
  `ProbabilityTheory.taylorMeanApprox_inv_eq_moment`,
  `ProbabilityTheory.taylorVarApprox_inv_eq_moment`,
  `ProbabilityTheory.taylorMeanApprox_const_mul_inv`,
  `ProbabilityTheory.taylorVarApprox_const_mul_inv`,
  `ProbabilityTheory.taylorMeanApprox_rpow`, `ProbabilityTheory.taylorVarApprox_rpow`,
  `ProbabilityTheory.taylorMeanApprox_log_one_add`,
  `ProbabilityTheory.taylorVarApprox_log_one_add`,
  `ProbabilityTheory.taylorMeanApprox_logb_two_one_add`,
  `ProbabilityTheory.taylorVarApprox_logb_two_one_add`.
- `ProbabilityTheory.covariance_eq_half_integral_prod_sub_mul_sub`,
  `ProbabilityTheory.covariance_nonneg_of_monotoneOn`,
  `ProbabilityTheory.covariance_nonneg_of_antitoneOn`,
  `ProbabilityTheory.prod_ne_pos_of_split`, `ProbabilityTheory.prod_ne_pos_of_not_ae_const`,
  `ProbabilityTheory.prod_ne_pos_of_hasLaw_nullSingleton`,
  `ProbabilityTheory.covariance_pos_of_strictMonoOn`,
  `ProbabilityTheory.covariance_pos_of_strictAntiOn`,
  `ProbabilityTheory.variance_const_mul_add_const_mul`,
  `ProbabilityTheory.variance_const_mul_add_const_mul_gt_of_strictMonoOn`.
- `ProbabilityTheory.exists_bernoulli_delta_method_and_comonotone_witness`,
  `ProbabilityTheory.exists_const_rv_covariance_zero_witness`.

## References

* Düring Bertram, Fischer Michael, Wolfram Marie-Therese, *An Elo-type rating model for players
  and teams of variable strength*, arXiv:2109.15046 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Second-order Taylor (delta-method) mean and variance operators -/

/-- Second-order delta-method mean approximation of `f(X)` at mean `μ` and variance `σSq`:
`f μ + (1 / 2) * deriv^[2] f μ * σSq`. -/
noncomputable def taylorMeanApprox (f : ℝ → ℝ) (μ σSq : ℝ) : ℝ :=
  f μ + (1 / 2 : ℝ) * (deriv^[2] f μ) * σSq

/-- Definitional expansion of `taylorMeanApprox`. -/
theorem taylorMeanApprox_def (f : ℝ → ℝ) (μ σSq : ℝ) :
    taylorMeanApprox f μ σSq = f μ + (1 / 2 : ℝ) * (deriv^[2] f μ) * σSq :=
  rfl

/-- Second-order delta-method variance approximation of `f(X)` at mean `μ` and variance `σSq`:
`(deriv f μ) ^ 2 * σSq - (1 / 4) * (deriv^[2] f μ) ^ 2 * σSq ^ 2`. -/
noncomputable def taylorVarApprox (f : ℝ → ℝ) (μ σSq : ℝ) : ℝ :=
  (deriv f μ) ^ 2 * σSq - (1 / 4 : ℝ) * (deriv^[2] f μ) ^ 2 * σSq ^ 2

/-- Definitional expansion of `taylorVarApprox`. -/
theorem taylorVarApprox_def (f : ℝ → ℝ) (μ σSq : ℝ) :
    taylorVarApprox f μ σSq =
      (deriv f μ) ^ 2 * σSq - (1 / 4 : ℝ) * (deriv^[2] f μ) ^ 2 * σSq ^ 2 :=
  rfl

/-- Cross-term appearing in the bilinear expansion of `taylorVarApprox` for a linear
combination of two functions `f` and `g`:
`deriv f μ * deriv g μ * σSq - (1 / 4) * deriv^[2] f μ * deriv^[2] g μ * σSq ^ 2`. -/
noncomputable def taylorVarCrossTerm (f g : ℝ → ℝ) (μ σSq : ℝ) : ℝ :=
  deriv f μ * deriv g μ * σSq - (1 / 4 : ℝ) * (deriv^[2] f μ) * (deriv^[2] g μ) * σSq ^ 2

/-- Definitional expansion of `taylorVarCrossTerm`. -/
theorem taylorVarCrossTerm_def (f g : ℝ → ℝ) (μ σSq : ℝ) :
    taylorVarCrossTerm f g μ σSq =
      deriv f μ * deriv g μ * σSq -
        (1 / 4 : ℝ) * (deriv^[2] f μ) * (deriv^[2] g μ) * σSq ^ 2 :=
  rfl

@[simp, grind =]
theorem taylorVarCrossTerm_self (f : ℝ → ℝ) (μ σSq : ℝ) :
    taylorVarCrossTerm f f μ σSq = taylorVarApprox f μ σSq := by
  simp only [taylorVarCrossTerm_def, taylorVarApprox_def]
  ring

theorem taylorVarCrossTerm_comm (f g : ℝ → ℝ) (μ σSq : ℝ) :
    taylorVarCrossTerm f g μ σSq = taylorVarCrossTerm g f μ σSq := by
  simp only [taylorVarCrossTerm_def]
  ring

@[simp, grind =]
theorem taylorMeanApprox_zero_var (f : ℝ → ℝ) (μ : ℝ) :
    taylorMeanApprox f μ 0 = f μ := by
  simp [taylorMeanApprox_def]

@[simp, grind =]
theorem taylorVarApprox_zero_var (f : ℝ → ℝ) (μ : ℝ) :
    taylorVarApprox f μ 0 = 0 := by
  simp [taylorVarApprox_def]

/-- Constant functions have exact `taylorMeanApprox` equal to the constant. -/
theorem taylorMeanApprox_const (c μ σSq : ℝ) :
    taylorMeanApprox (fun _ ↦ c) μ σSq = c := by
  simp [taylorMeanApprox_def]

/-- Constant functions have vanishing `taylorVarApprox`. -/
theorem taylorVarApprox_const (c μ σSq : ℝ) :
    taylorVarApprox (fun _ ↦ c) μ σSq = 0 := by
  simp [taylorVarApprox_def]

private lemma deriv_two_const_mul (c : ℝ) (f : ℝ → ℝ) (μ : ℝ) :
    deriv^[2] (fun x ↦ c * f x) μ = c * deriv^[2] f μ := by
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_const_mul_field c f

private lemma deriv_two_add (f g : ℝ → ℝ) {μ : ℝ}
    (hf : ContDiffAt ℝ 2 f μ) (hg : ContDiffAt ℝ 2 g μ) :
    deriv^[2] (fun x ↦ f x + g x) μ = deriv^[2] f μ + deriv^[2] g μ := by
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_fun_add hf hg

/-- Scalar homogeneity of `taylorMeanApprox`. -/
theorem taylorMeanApprox_const_mul (c : ℝ) (f : ℝ → ℝ) (μ σSq : ℝ) :
    taylorMeanApprox (fun x ↦ c * f x) μ σSq = c * taylorMeanApprox f μ σSq := by
  simp only [taylorMeanApprox_def, deriv_two_const_mul]
  ring

/-- Quadratic homogeneity of `taylorVarApprox` under scalar multiplication. -/
theorem taylorVarApprox_const_mul (c : ℝ) (f : ℝ → ℝ) (μ σSq : ℝ) :
    taylorVarApprox (fun x ↦ c * f x) μ σSq = c ^ 2 * taylorVarApprox f μ σSq := by
  simp only [taylorVarApprox_def, deriv_const_mul_field, deriv_two_const_mul]
  ring

/-- Additive shift equivariance of `taylorMeanApprox`. -/
theorem taylorMeanApprox_add_const (f : ℝ → ℝ) (c μ σSq : ℝ) :
    taylorMeanApprox (fun x ↦ f x + c) μ σSq = taylorMeanApprox f μ σSq + c := by
  simp only [taylorMeanApprox_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
    deriv_add_const']
  ring

/-- Constant shift invariance of `taylorVarApprox`. -/
theorem taylorVarApprox_add_const (f : ℝ → ℝ) (c μ σSq : ℝ) :
    taylorVarApprox (fun x ↦ f x + c) μ σSq = taylorVarApprox f μ σSq := by
  simp only [taylorVarApprox_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
    deriv_add_const']

/-- Additivity of `taylorMeanApprox` for `C²` functions at `μ`. -/
theorem taylorMeanApprox_add (f g : ℝ → ℝ) {μ : ℝ} (σSq : ℝ)
    (hf : ContDiffAt ℝ 2 f μ) (hg : ContDiffAt ℝ 2 g μ) :
    taylorMeanApprox (fun x ↦ f x + g x) μ σSq =
      taylorMeanApprox f μ σSq + taylorMeanApprox g μ σSq := by
  simp only [taylorMeanApprox_def, deriv_two_add f g hf hg]
  ring

/-- Subtractivity of `taylorMeanApprox` for `C²` functions at `μ`. -/
theorem taylorMeanApprox_sub (f g : ℝ → ℝ) {μ : ℝ} (σSq : ℝ)
    (hf : ContDiffAt ℝ 2 f μ) (hg : ContDiffAt ℝ 2 g μ) :
    taylorMeanApprox (fun x ↦ f x - g x) μ σSq =
      taylorMeanApprox f μ σSq - taylorMeanApprox g μ σSq := by
  have hfn : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by ext x; ring
  rw [hfn, taylorMeanApprox_add f (fun x ↦ (-1 : ℝ) * g x) σSq hf (contDiffAt_const.mul hg),
    taylorMeanApprox_const_mul]
  ring

/-- Linearity of `taylorMeanApprox` for arbitrary linear combinations `c₁ * f + c₂ * g`
of `C²` functions at `μ`. -/
theorem taylorMeanApprox_linear_comb (c₁ c₂ : ℝ) (f g : ℝ → ℝ) {μ : ℝ} (σSq : ℝ)
    (hf : ContDiffAt ℝ 2 f μ) (hg : ContDiffAt ℝ 2 g μ) :
    taylorMeanApprox (fun x ↦ c₁ * f x + c₂ * g x) μ σSq =
      c₁ * taylorMeanApprox f μ σSq + c₂ * taylorMeanApprox g μ σSq := by
  rw [taylorMeanApprox_add (fun x ↦ c₁ * f x) (fun x ↦ c₂ * g x) σSq
      (contDiffAt_const.mul hf) (contDiffAt_const.mul hg),
    taylorMeanApprox_const_mul, taylorMeanApprox_const_mul]

/-- Bilinear expansion of `taylorVarApprox` for a linear combination `c₁ * f + c₂ * g`
of `C²` functions at `μ`. -/
theorem taylorVarApprox_linear_comb (c₁ c₂ : ℝ) (f g : ℝ → ℝ) {μ : ℝ} (σSq : ℝ)
    (hf : ContDiffAt ℝ 2 f μ) (hg : ContDiffAt ℝ 2 g μ) :
    taylorVarApprox (fun x ↦ c₁ * f x + c₂ * g x) μ σSq =
      c₁ ^ 2 * taylorVarApprox f μ σSq + c₂ ^ 2 * taylorVarApprox g μ σSq +
        2 * c₁ * c₂ * taylorVarCrossTerm f g μ σSq := by
  have hd1 : deriv (fun x ↦ c₁ * f x + c₂ * g x) μ =
      c₁ * deriv f μ + c₂ * deriv g μ := by
    rw [deriv_fun_add ((hf.differentiableAt (by norm_num)).const_mul c₁)
      ((hg.differentiableAt (by norm_num)).const_mul c₂),
      deriv_const_mul_field, deriv_const_mul_field]
  have hd2 : deriv^[2] (fun x ↦ c₁ * f x + c₂ * g x) μ =
      c₁ * deriv^[2] f μ + c₂ * deriv^[2] g μ := by
    rw [deriv_two_add (fun x ↦ c₁ * f x) (fun x ↦ c₂ * g x)
        (contDiffAt_const.mul hf) (contDiffAt_const.mul hg),
      deriv_two_const_mul, deriv_two_const_mul]
  simp only [taylorVarApprox_def, taylorVarCrossTerm_def, hd1, hd2]
  ring

/-! ### Exactness on quadratic polynomials and second-order Taylor polynomials -/

private lemma deriv_quadratic (a b c x : ℝ) :
    deriv (fun t ↦ a * t ^ 2 + b * t + c) x = 2 * a * x + b := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1; norm_num
  have h2 : HasDerivAt (fun t ↦ a * t ^ 2 + b * t + c) (a * (2 * x) + b * 1 + 0) x :=
    ((hp.const_mul a).add ((hasDerivAt_id x).const_mul b)).add (hasDerivAt_const x c)
  rw [h2.deriv]; ring

private lemma deriv_two_quadratic (a b c x : ℝ) :
    deriv^[2] (fun t ↦ a * t ^ 2 + b * t + c) x = 2 * a := by
  change deriv (deriv fun t ↦ a * t ^ 2 + b * t + c) x = 2 * a
  rw [show (deriv fun t ↦ a * t ^ 2 + b * t + c) = fun t ↦ 2 * a * t + b from
    funext (deriv_quadratic a b c)]
  have h : HasDerivAt (fun t ↦ 2 * a * t + b) (2 * a * 1 + 0) x :=
    ((hasDerivAt_id x).const_mul (2 * a)).add (hasDerivAt_const x b)
  rw [h.deriv]; ring

/-- Exactness of `taylorMeanApprox` on quadratic polynomials: for `X ∈ L²(P)` under a
probability measure `P`,
`𝔼[a X^2 + b X + c] = taylorMeanApprox (fun x ↦ a * x^2 + b * x + c) 𝔼[X] Var(X)`. -/
theorem integral_quadratic_eq_taylorMeanApprox {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (a b c : ℝ) :
    ∫ ω, (a * X ω ^ 2 + b * X ω + c) ∂P =
      taylorMeanApprox (fun x ↦ a * x ^ 2 + b * x + c) (∫ ω, X ω ∂P) (variance X P) := by
  have hX1 : Integrable X P := hX.integrable (by simp)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have h1 : Integrable (fun ω ↦ a * X ω ^ 2) P := hX2.const_mul a
  have h2 : Integrable (fun ω ↦ b * X ω) P := hX1.const_mul b
  have h12 : Integrable (fun ω ↦ a * X ω ^ 2 + b * X ω) P := h1.add h2
  have h_int : ∫ ω, (a * X ω ^ 2 + b * X ω + c) ∂P =
      a * ∫ ω, X ω ^ 2 ∂P + b * ∫ ω, X ω ∂P + c := by
    rw [integral_add h12 (integrable_const c), integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hvar : variance X P = ∫ ω, X ω ^ 2 ∂P - (∫ ω, X ω ∂P) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hX
  rw [h_int, taylorMeanApprox_def, deriv_two_quadratic, hvar]; ring

/-- The second-order Taylor polynomial of `f` centered at `μ` evaluates as
`f μ + deriv f μ * (x - μ) + (1 / 2) * deriv^[2] f μ * (x - μ) ^ 2`, and its expectation equals
`taylorMeanApprox f μ (variance X P)` for any `X ∈ L²(P)` under a probability measure `P`. -/
theorem integral_taylorPolyTwo_eq_taylorMeanApprox {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (f : ℝ → ℝ) :
    ∫ ω, (f (∫ ω', X ω' ∂P) +
        deriv f (∫ ω', X ω' ∂P) * (X ω - ∫ ω', X ω' ∂P) +
        (1 / 2 : ℝ) * deriv^[2] f (∫ ω', X ω' ∂P) * (X ω - ∫ ω', X ω' ∂P) ^ 2) ∂P =
      taylorMeanApprox f (∫ ω', X ω' ∂P) (variance X P) := by
  set μ : ℝ := ∫ ω', X ω' ∂P
  have hX1 : Integrable X P := hX.integrable (by simp)
  have hsub1 : Integrable (fun ω ↦ X ω - μ) P := hX1.sub (integrable_const μ)
  have hsub2 : Integrable (fun ω ↦ (X ω - μ) ^ 2) P :=
    (hX.sub (memLp_const μ)).integrable_sq
  have h01 : Integrable (fun ω ↦ f μ + deriv f μ * (X ω - μ)) P :=
    (integrable_const _).add (hsub1.const_mul _)
  rw [integral_add h01 (hsub2.const_mul _), integral_add (integrable_const _) (hsub1.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_sub hX1 (integrable_const μ), integral_const, probReal_univ, one_smul, sub_self,
    mul_zero, add_zero, taylorMeanApprox_def, variance_eq_integral hX.aemeasurable]

/-- Exact variance of the second-order Taylor polynomial `T₂(X)` around `μ = 𝔼[X]`:
for `X ∈ L⁴(P)` under a probability measure `P`, `Var(T₂(X))` equals
`taylorVarApprox f μ (Var(X)) + f'(μ) f''(μ) μ₃(X) + (1 / 4) f''(μ)^2 μ₄(X)`. -/
theorem variance_taylorPolyTwo_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 4 P)
    (f : ℝ → ℝ) :
    variance (fun ω ↦ f (∫ ω', X ω' ∂P) +
        deriv f (∫ ω', X ω' ∂P) * (X ω - ∫ ω', X ω' ∂P) +
        (1 / 2 : ℝ) * deriv^[2] f (∫ ω', X ω' ∂P) * (X ω - ∫ ω', X ω' ∂P) ^ 2) P =
      taylorVarApprox f (∫ ω', X ω' ∂P) (variance X P) +
        deriv f (∫ ω', X ω' ∂P) * deriv^[2] f (∫ ω', X ω' ∂P) * centralMoment X 3 P +
        (1 / 4 : ℝ) * deriv^[2] f (∫ ω', X ω' ∂P) ^ 2 * centralMoment X 4 P := by
  set μ : ℝ := ∫ ω', X ω' ∂P
  set d1 : ℝ := deriv f μ
  set d2 : ℝ := deriv^[2] f μ
  have hmSub : MemLp (fun ω ↦ X ω - μ) 4 P := hX.sub (memLp_const μ)
  have hX2 : MemLp X 2 P := hX.mono_exponent (by norm_num)
  have hmSub2 : MemLp (fun ω ↦ X ω - μ) 2 P := hmSub.mono_exponent (by norm_num)
  have hmSub_meas : AEStronglyMeasurable (fun ω ↦ X ω - μ) P := hmSub.aestronglyMeasurable
  have hpow1 : Integrable (fun ω ↦ X ω - μ) P := hmSub.integrable (by norm_num)
  have hpow2 : Integrable (fun ω ↦ (X ω - μ) ^ 2) P := hmSub2.integrable_sq
  have h4_abs : Integrable (fun ω ↦ |X ω - μ| ^ 4) P := by
    simpa [Real.norm_eq_abs] using hmSub.integrable_norm_rpow (by norm_num) (by norm_num)
  have hpow3 : Integrable (fun ω ↦ (X ω - μ) ^ 3) P := by
    have h3 : Integrable (fun ω ↦ |X ω - μ| ^ 3) P := by
      refine (h4_abs.add (integrable_const 1)).mono'
        ((continuous_pow 3).comp_aestronglyMeasurable
          (continuous_abs.comp_aestronglyMeasurable hmSub_meas)) ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hle : |X ω - μ| ≤ 1
      · exact (pow_le_one₀ (abs_nonneg _) hle).trans (le_add_of_nonneg_left (by positivity))
      · push Not at hle
        exact (by calc |X ω - μ| ^ 3 = |X ω - μ| ^ 3 * 1 := (mul_one _).symm
            _ ≤ |X ω - μ| ^ 3 * |X ω - μ| := by gcongr
            _ = |X ω - μ| ^ 4 := by ring :
          |X ω - μ| ^ 3 ≤ |X ω - μ| ^ 4).trans (le_add_of_nonneg_right zero_le_one)
    refine h3.mono ((continuous_pow 3).comp_aestronglyMeasurable hmSub_meas) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity)]
  have hpow4 : Integrable (fun ω ↦ (X ω - μ) ^ 4) P := by
    refine h4_abs.mono ((continuous_pow 4).comp_aestronglyMeasurable hmSub_meas) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity)]
  set T₂ : Ω → ℝ := fun ω ↦ f μ + d1 * (X ω - μ) + (1 / 2 : ℝ) * d2 * (X ω - μ) ^ 2
  have hT2_meas : AEMeasurable T₂ P := by fun_prop
  have hT2_int : ∫ ω, T₂ ω ∂P = f μ + (1 / 2 : ℝ) * d2 * variance X P := by
    rw [integral_taylorPolyTwo_eq_taylorMeanApprox hX2 f, taylorMeanApprox_def]
  rw [variance_eq_integral hT2_meas, hT2_int]
  have h_eq : (fun ω ↦ (T₂ ω - (f μ + (1 / 2 : ℝ) * d2 * variance X P)) ^ 2) =
      fun ω ↦ (d1 ^ 2 * (X ω - μ) ^ 2 + d1 * d2 * (X ω - μ) ^ 3 -
        d1 * d2 * variance X P * (X ω - μ) + (1 / 4 : ℝ) * d2 ^ 2 * (X ω - μ) ^ 4 -
        (1 / 2 : ℝ) * d2 ^ 2 * variance X P * (X ω - μ) ^ 2) +
        (1 / 4 : ℝ) * d2 ^ 2 * variance X P ^ 2 := by
    ext ω; dsimp [T₂]; ring
  rw [h_eq]
  have hp1 : Integrable (fun ω ↦ d1 ^ 2 * (X ω - μ) ^ 2) P := hpow2.const_mul _
  have hp2 : Integrable (fun ω ↦ d1 * d2 * (X ω - μ) ^ 3) P := hpow3.const_mul _
  have hp3 : Integrable (fun ω ↦ d1 * d2 * variance X P * (X ω - μ)) P := hpow1.const_mul _
  have hp4 : Integrable (fun ω ↦ (1 / 4 : ℝ) * d2 ^ 2 * (X ω - μ) ^ 4) P := hpow4.const_mul _
  have hp5 : Integrable (fun ω ↦ (1 / 2 : ℝ) * d2 ^ 2 * variance X P * (X ω - μ) ^ 2) P :=
    hpow2.const_mul _
  have hp12 : Integrable (fun ω ↦ d1 ^ 2 * (X ω - μ) ^ 2 + d1 * d2 * (X ω - μ) ^ 3) P :=
    hp1.add hp2
  have hp123 : Integrable (fun ω ↦ d1 ^ 2 * (X ω - μ) ^ 2 + d1 * d2 * (X ω - μ) ^ 3 -
      d1 * d2 * variance X P * (X ω - μ)) P := hp12.sub hp3
  have hp1234 : Integrable (fun ω ↦ d1 ^ 2 * (X ω - μ) ^ 2 + d1 * d2 * (X ω - μ) ^ 3 -
      d1 * d2 * variance X P * (X ω - μ) + (1 / 4 : ℝ) * d2 ^ 2 * (X ω - μ) ^ 4) P :=
    hp123.add hp4
  have hp12345 : Integrable (fun ω ↦ d1 ^ 2 * (X ω - μ) ^ 2 + d1 * d2 * (X ω - μ) ^ 3 -
      d1 * d2 * variance X P * (X ω - μ) + (1 / 4 : ℝ) * d2 ^ 2 * (X ω - μ) ^ 4 -
      (1 / 2 : ℝ) * d2 ^ 2 * variance X P * (X ω - μ) ^ 2) P := hp1234.sub hp5
  rw [integral_add hp12345 (integrable_const _), integral_sub hp1234 hp5, integral_add hp123 hp4,
    integral_sub hp12 hp3, integral_add hp1 hp2]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  have h1_zero : ∫ ω, (X ω - μ) ∂P = 0 := by
    rw [integral_sub (hX2.integrable (by simp)) (integrable_const μ),
      integral_const, probReal_univ, one_smul, sub_self]
  have h2_var : ∫ ω, (X ω - μ) ^ 2 ∂P = variance X P :=
    (variance_eq_integral hX.aemeasurable).symm
  rw [h1_zero, h2_var, show ∫ ω, (X ω - μ) ^ 3 ∂P = centralMoment X 3 P from rfl,
    show ∫ ω, (X ω - μ) ^ 4 ∂P = centralMoment X 4 P from rfl, taylorVarApprox_def]
  ring

/-! ### Quantitative third-order Lagrange remainder expectation bound -/

private lemma abs_sub_taylorPolyTwo_le_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hs_open : IsOpen s) (hf : ContDiffOn ℝ 3 f s) {M : ℝ}
    (hM : ∀ x ∈ s, |deriv^[3] f x| ≤ M) {μ x : ℝ} (hμ : μ ∈ s) (hx : x ∈ s) :
    |f x - (f μ + deriv f μ * (x - μ) + (1 / 2 : ℝ) * deriv^[2] f μ * (x - μ) ^ 2)| ≤
      (M / 6 : ℝ) * |x - μ| ^ 3 := by
  by_cases hxeq : μ = x
  · subst hxeq; simp
  have hseg : uIcc μ x ⊆ s := by
    rw [← segment_eq_uIcc]
    exact hs.segment_subset hμ hx
  have hf_uIcc : ContDiffOn ℝ (2 + 1 : ℕ) f (uIcc μ x) := by simpa using hf.mono hseg
  obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxeq hf_uIcc
  have hξ_s : ξ ∈ s := hseg (Ioo_subset_Icc_self hξ_mem)
  have hf_at : ContDiffAt ℝ 3 f μ := hf.contDiffAt (hs_open.mem_nhds hμ)
  have hu : UniqueDiffOn ℝ (uIcc μ x) := uniqueDiffOn_uIcc hxeq
  have h_poly : taylorWithinEval f 2 (uIcc μ x) μ x =
      f μ + deriv f μ * (x - μ) + (1 / 2 : ℝ) * deriv^[2] f μ * (x - μ) ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : iteratedDerivWithin 0 f (uIcc μ x) μ = f μ := by simp
    have h1 : iteratedDerivWithin 1 f (uIcc μ x) μ = deriv f μ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf_at.of_le (by norm_num)) left_mem_uIcc,
        iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 f (uIcc μ x) μ = deriv^[2] f μ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf_at.of_le (by norm_num)) left_mem_uIcc,
        iteratedDeriv_eq_iterate]
    rw [h0, h1, h2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
      one_mul, Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    ring
  rw [← h_poly, hrem, iteratedDeriv_eq_iterate]
  have hbound : |deriv^[3] f ξ| ≤ M := hM ξ hξ_s
  calc |deriv^[3] f ξ * (x - μ) ^ (2 + 1) / ((Nat.factorial (2 + 1) : ℕ) : ℝ)|
      = |deriv^[3] f ξ| * |x - μ| ^ 3 / 6 := by
        rw [abs_div, abs_mul, abs_pow]
        norm_num [Nat.factorial]
    _ ≤ M * |x - μ| ^ 3 / 6 := by gcongr
    _ = (M / 6 : ℝ) * |x - μ| ^ 3 := by ring

/-- Quantitative third-order Lagrange remainder bound for the delta-method mean approximation:
if `X` takes values a.e. in an open convex set `s ⊆ ℝ` with mean `μ = 𝔼[X] ∈ s`,
`f` is `C³` on `s` with `|deriv^[3] f| ≤ M` on `s`, `X ∈ L²(P)`, `|X - μ| ^ 3` is integrable,
and `f ∘ X` is integrable, then
`|𝔼[f(X)] - taylorMeanApprox f μ (Var(X))| ≤ (M / 6) * 𝔼[|X - μ|^3]`. -/
theorem abs_integral_sub_taylorMeanApprox_le_of_contDiffOn {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {f : ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hs : Convex ℝ s) (hs_open : IsOpen s) (hXs : ∀ᵐ ω ∂P, X ω ∈ s)
    (hμ : (∫ ω, X ω ∂P) ∈ s) (hf : ContDiffOn ℝ 3 f s)
    (hM : ∀ x ∈ s, |deriv^[3] f x| ≤ M) (hX : MemLp X 2 P)
    (hX3 : Integrable (fun ω ↦ |X ω - ∫ ω', X ω' ∂P| ^ 3) P)
    (hfX : Integrable (fun ω ↦ f (X ω)) P) :
    |∫ ω, f (X ω) ∂P - taylorMeanApprox f (∫ ω, X ω ∂P) (variance X P)| ≤
      (M / 6 : ℝ) * ∫ ω, |X ω - ∫ ω', X ω' ∂P| ^ 3 ∂P := by
  set μ : ℝ := ∫ ω', X ω' ∂P
  set T₂ : Ω → ℝ := fun ω ↦ f μ + deriv f μ * (X ω - μ) +
    (1 / 2 : ℝ) * deriv^[2] f μ * (X ω - μ) ^ 2
  have hX1 : Integrable X P := hX.integrable (by simp)
  have hsub1 : Integrable (fun ω ↦ X ω - μ) P := hX1.sub (integrable_const μ)
  have hsub2 : Integrable (fun ω ↦ (X ω - μ) ^ 2) P :=
    (hX.sub (memLp_const μ)).integrable_sq
  have hT2_int : Integrable T₂ P :=
    ((integrable_const _).add (hsub1.const_mul _)).add (hsub2.const_mul _)
  have hT2_exp : ∫ ω, T₂ ω ∂P = taylorMeanApprox f μ (variance X P) :=
    integral_taylorPolyTwo_eq_taylorMeanApprox hX f
  rw [← hT2_exp, ← integral_sub hfX hT2_int]
  calc |∫ ω, (f (X ω) - T₂ ω) ∂P|
      ≤ ∫ ω, |f (X ω) - T₂ ω| ∂P := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ f (X ω) - T₂ ω)
    _ ≤ ∫ ω, (M / 6 : ℝ) * |X ω - μ| ^ 3 ∂P := by
        refine integral_mono_ae (hfX.sub hT2_int).abs (hX3.const_mul _) ?_
        filter_upwards [hXs] with ω hω
        exact abs_sub_taylorPolyTwo_le_of_contDiffOn hs hs_open hf hM hμ hω
    _ = (M / 6 : ℝ) * ∫ ω, |X ω - μ| ^ 3 ∂P := integral_const_mul _ _

/-- Specialization of `abs_integral_sub_taylorMeanApprox_le_of_contDiffOn` to open rays
`Set.Ioi a = (a, ∞)` with `MemLp X 3 P` in place of explicit `|X - μ|^3` integrability. -/
theorem abs_integral_sub_taylorMeanApprox_le_of_Ioi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {a M : ℝ}
    (hXs : ∀ᵐ ω ∂P, a < X ω) (hμ : a < ∫ ω, X ω ∂P) (hf : ContDiffOn ℝ 3 f (Ioi a))
    (hM : ∀ x ∈ Ioi a, |deriv^[3] f x| ≤ M) (hX : MemLp X 3 P)
    (hfX : Integrable (fun ω ↦ f (X ω)) P) :
    |∫ ω, f (X ω) ∂P - taylorMeanApprox f (∫ ω, X ω ∂P) (variance X P)| ≤
      (M / 6 : ℝ) * ∫ ω, |X ω - ∫ ω', X ω' ∂P| ^ 3 ∂P := by
  set μ : ℝ := ∫ ω', X ω' ∂P
  have hX2 : MemLp X 2 P := hX.mono_exponent (by norm_num)
  have hmSub : MemLp (fun ω ↦ X ω - μ) 3 P := hX.sub (memLp_const μ)
  have hX3 : Integrable (fun ω ↦ |X ω - μ| ^ 3) P := by
    have h3 : Integrable (fun ω ↦ ‖X ω - μ‖ ^ (3 : ℝ)) P :=
      hmSub.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs] using h3
  exact abs_integral_sub_taylorMeanApprox_le_of_contDiffOn (convex_Ioi a) isOpen_Ioi
    hXs hμ hf hM hX2 hX3 hfX

/-! ### Closed-form delta-method specializations -/

/-- Closed-form second-order delta-method mean approximation for `r ↦ r⁻¹` at `μ ≠ 0`. -/
theorem taylorMeanApprox_inv {μ : ℝ} (hμ : μ ≠ 0) (σSq : ℝ) :
    taylorMeanApprox (fun r ↦ r⁻¹) μ σSq = μ⁻¹ + σSq / μ ^ 3 := by
  have hd2 : deriv^[2] (fun r : ℝ ↦ r⁻¹) μ = 2 * μ ^ (-3 : ℤ) := by
    rw [iter_deriv_inv]; norm_num [Nat.factorial]
  rw [taylorMeanApprox_def, hd2, show μ ^ (-3 : ℤ) = (μ ^ 3)⁻¹ by
    rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]]
  field_simp

/-- Closed-form second-order delta-method variance approximation for `r ↦ r⁻¹`
at `μ ≠ 0`. -/
theorem taylorVarApprox_inv {μ : ℝ} (hμ : μ ≠ 0) (σSq : ℝ) :
    taylorVarApprox (fun r ↦ r⁻¹) μ σSq = σSq / μ ^ 4 - σSq ^ 2 / μ ^ 6 := by
  have hd2 : deriv^[2] (fun r : ℝ ↦ r⁻¹) μ = 2 * μ ^ (-3 : ℤ) := by
    rw [iter_deriv_inv]; norm_num [Nat.factorial]
  rw [taylorVarApprox_def, deriv_inv, hd2, show μ ^ (-3 : ℤ) = (μ ^ 3)⁻¹ by
    rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]]
  field_simp; ring

/-- Raw second-moment form of `taylorMeanApprox (·⁻¹) μ (m₂ - μ ^ 2)`:
equals `m₂ / μ ^ 3` when `μ ≠ 0`. -/
theorem taylorMeanApprox_inv_eq_moment {μ m₂ : ℝ} (hμ : μ ≠ 0) :
    taylorMeanApprox (fun r ↦ r⁻¹) μ (m₂ - μ ^ 2) = m₂ / μ ^ 3 := by
  rw [taylorMeanApprox_inv hμ]; field_simp; ring

/-- Raw second-moment form of `taylorVarApprox (·⁻¹) μ (m₂ - μ ^ 2)`:
equals `-m₂ ^ 2 / μ ^ 6 + 3 * m₂ / μ ^ 4 - 2 / μ ^ 2` when `μ ≠ 0`. -/
theorem taylorVarApprox_inv_eq_moment {μ m₂ : ℝ} (hμ : μ ≠ 0) :
    taylorVarApprox (fun r ↦ r⁻¹) μ (m₂ - μ ^ 2) =
      -m₂ ^ 2 / μ ^ 6 + 3 * m₂ / μ ^ 4 - 2 / μ ^ 2 := by
  rw [taylorVarApprox_inv hμ]; field_simp; ring

/-- Closed-form second-order delta-method mean approximation for the scaled reciprocal
`r ↦ (c * r)⁻¹` at `μ ≠ 0` and `c ≠ 0`. -/
theorem taylorMeanApprox_const_mul_inv {c μ : ℝ} (hc : c ≠ 0) (hμ : μ ≠ 0) (σSq : ℝ) :
    taylorMeanApprox (fun r ↦ (c * r)⁻¹) μ σSq = (c * μ)⁻¹ + σSq / (c * μ ^ 3) := by
  have hfn : (fun r : ℝ ↦ (c * r)⁻¹) = fun r ↦ c⁻¹ * r⁻¹ := by
    ext r; rw [mul_inv, mul_comm]
  rw [hfn, taylorMeanApprox_const_mul, taylorMeanApprox_inv hμ]
  field_simp

/-- Closed-form second-order delta-method variance approximation for the scaled reciprocal
`r ↦ (c * r)⁻¹` at `μ ≠ 0` and `c ≠ 0`. -/
theorem taylorVarApprox_const_mul_inv {c μ : ℝ} (hc : c ≠ 0) (hμ : μ ≠ 0) (σSq : ℝ) :
    taylorVarApprox (fun r ↦ (c * r)⁻¹) μ σSq =
      σSq / (c ^ 2 * μ ^ 4) - σSq ^ 2 / (c ^ 2 * μ ^ 6) := by
  have hfn : (fun r : ℝ ↦ (c * r)⁻¹) = fun r ↦ c⁻¹ * r⁻¹ := by
    ext r; rw [mul_inv, mul_comm]
  rw [hfn, taylorVarApprox_const_mul, taylorVarApprox_inv hμ]
  field_simp

private lemma deriv_two_rpow_const (p : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    deriv^[2] (fun r : ℝ ↦ r ^ p) μ = p * (p - 1) * μ ^ (p - 2) := by
  have hfeq : deriv (fun r : ℝ ↦ r ^ p) =ᶠ[nhds μ] fun r ↦ p * r ^ (p - 1) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hμ) fun r (hr : 0 < r) ↦
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')).deriv
  change deriv (deriv fun r : ℝ ↦ r ^ p) μ = p * (p - 1) * μ ^ (p - 2)
  rw [hfeq.deriv_eq,
    ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hμ.ne')).const_mul p).deriv]
  ring_nf

/-- Closed-form second-order delta-method mean approximation for the real power map `r ↦ r ^ p`
at `0 < μ`. -/
theorem taylorMeanApprox_rpow (p : ℝ) {μ : ℝ} (hμ : 0 < μ) (σSq : ℝ) :
    taylorMeanApprox (fun r ↦ r ^ p) μ σSq =
      μ ^ p + (1 / 2 : ℝ) * p * (p - 1) * μ ^ (p - 2) * σSq := by
  rw [taylorMeanApprox_def, deriv_two_rpow_const p hμ]
  ring

/-- Closed-form second-order delta-method variance approximation for the real power map
`r ↦ r ^ p` at `0 < μ`. -/
theorem taylorVarApprox_rpow (p : ℝ) {μ : ℝ} (hμ : 0 < μ) (σSq : ℝ) :
    taylorVarApprox (fun r ↦ r ^ p) μ σSq =
      p ^ 2 * μ ^ (2 * p - 2) * σSq -
        (1 / 4 : ℝ) * (p * (p - 1)) ^ 2 * μ ^ (2 * p - 4) * σSq ^ 2 := by
  have hd1 : deriv (fun r : ℝ ↦ r ^ p) μ = p * μ ^ (p - 1) :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hμ.ne')).deriv
  have hr1 : (μ ^ (p - 1)) ^ 2 = μ ^ (2 * p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; congr 1; ring
  have hr2 : (μ ^ (p - 2)) ^ 2 = μ ^ (2 * p - 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; congr 1; ring
  rw [taylorVarApprox_def, hd1, deriv_two_rpow_const p hμ, mul_pow, mul_pow, hr1, hr2]; ring

private lemma deriv_log_one_add (x : ℝ) :
    deriv (fun t ↦ Real.log (1 + t)) x = (1 + x)⁻¹ := by
  rw [show (fun t ↦ Real.log (1 + t)) = fun t ↦ Real.log (t + 1) from by ext t; ring_nf,
    deriv_comp_add_const Real.log 1 x, Real.deriv_log, add_comm]

private lemma deriv_two_log_one_add (x : ℝ) :
    deriv^[2] (fun t ↦ Real.log (1 + t)) x = -((1 + x) ^ 2)⁻¹ := by
  change deriv (deriv fun t ↦ Real.log (1 + t)) x = -((1 + x) ^ 2)⁻¹
  rw [funext deriv_log_one_add,
    show (fun t : ℝ ↦ (1 + t)⁻¹) = fun t ↦ (t + 1)⁻¹ from by ext t; ring_nf,
    deriv_comp_add_const (fun t : ℝ ↦ t⁻¹) 1 x, deriv_inv, add_comm]

/-- Closed-form second-order delta-method mean approximation for `x ↦ Real.log (1 + x)` at
`-1 < μ`. -/
theorem taylorMeanApprox_log_one_add {μ : ℝ} (hμ : -1 < μ) (σSq : ℝ) :
    taylorMeanApprox (fun x ↦ Real.log (1 + x)) μ σSq =
      Real.log (1 + μ) - σSq / (2 * (1 + μ) ^ 2) := by
  have h1μ : 1 + μ ≠ 0 := by linarith
  rw [taylorMeanApprox_def, deriv_two_log_one_add]; field_simp; ring

/-- Closed-form second-order delta-method variance approximation for `x ↦ Real.log (1 + x)` at
`-1 < μ`. -/
theorem taylorVarApprox_log_one_add {μ : ℝ} (hμ : -1 < μ) (σSq : ℝ) :
    taylorVarApprox (fun x ↦ Real.log (1 + x)) μ σSq =
      σSq / (1 + μ) ^ 2 - σSq ^ 2 / (4 * (1 + μ) ^ 4) := by
  have h1μ : 1 + μ ≠ 0 := by linarith
  rw [taylorVarApprox_def, deriv_log_one_add, deriv_two_log_one_add]; field_simp

/-- Closed-form second-order delta-method mean approximation for `x ↦ Real.logb 2 (1 + x)` at
`-1 < μ`. -/
theorem taylorMeanApprox_logb_two_one_add {μ : ℝ} (hμ : -1 < μ) (σSq : ℝ) :
    taylorMeanApprox (fun x ↦ Real.logb 2 (1 + x)) μ σSq =
      Real.logb 2 (1 + μ) - σSq / (2 * Real.log 2 * (1 + μ) ^ 2) := by
  have h1μ : 1 + μ ≠ 0 := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (fun x ↦ Real.logb 2 (1 + x)) = fun x ↦ (Real.log 2)⁻¹ * Real.log (1 + x) from by
      ext x; rw [← Real.log_div_log, div_eq_inv_mul],
    taylorMeanApprox_const_mul, taylorMeanApprox_log_one_add hμ, ← Real.log_div_log]
  field_simp

/-- Closed-form second-order delta-method variance approximation for `x ↦ Real.logb 2 (1 + x)`
at `-1 < μ`. -/
theorem taylorVarApprox_logb_two_one_add {μ : ℝ} (hμ : -1 < μ) (σSq : ℝ) :
    taylorVarApprox (fun x ↦ Real.logb 2 (1 + x)) μ σSq =
      σSq / ((Real.log 2) ^ 2 * (1 + μ) ^ 2) -
        σSq ^ 2 / (4 * (Real.log 2) ^ 2 * (1 + μ) ^ 4) := by
  have h1μ : 1 + μ ≠ 0 := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (fun x ↦ Real.logb 2 (1 + x)) = fun x ↦ (Real.log 2)⁻¹ * Real.log (1 + x) from by
      ext x; rw [← Real.log_div_log, div_eq_inv_mul],
    taylorVarApprox_const_mul, taylorVarApprox_log_one_add hμ]
  field_simp

/-! ### Chebyshev's comonotone covariance inequality -/

/-- Symmetrization identity for covariance on a probability space: for `X, Y ∈ L²(P)`,
`cov[X, Y; P] = (1 / 2) * ∫ p, (X p.1 - X p.2) * (Y p.1 - Y p.2) ∂(P.prod P)`. -/
theorem covariance_eq_half_integral_prod_sub_mul_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] =
      (1 / 2 : ℝ) * ∫ p : Ω × Ω, (X p.1 - X p.2) * (Y p.1 - Y p.2) ∂(P.prod P) := by
  have hX1 : Integrable X P := hX.integrable (by simp)
  have hY1 : Integrable Y P := hY.integrable (by simp)
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have h11 : Integrable (fun p : Ω × Ω ↦ X p.1 * Y p.1) (P.prod P) := hXY.comp_fst P
  have h22 : Integrable (fun p : Ω × Ω ↦ X p.2 * Y p.2) (P.prod P) := hXY.comp_snd P
  have h12 : Integrable (fun p : Ω × Ω ↦ X p.1 * Y p.2) (P.prod P) := hX1.mul_prod hY1
  have h21 : Integrable (fun p : Ω × Ω ↦ X p.2 * Y p.1) (P.prod P) :=
    (hY1.mul_prod hX1).congr (Eventually.of_forall fun p ↦ mul_comm _ _)
  have h_eq : (fun p : Ω × Ω ↦ (X p.1 - X p.2) * (Y p.1 - Y p.2)) =
      fun p ↦ ((X p.1 * Y p.1 - X p.1 * Y p.2) - X p.2 * Y p.1) + X p.2 * Y p.2 := by
    ext p; ring
  have h12' : Integrable (fun p : Ω × Ω ↦ X p.1 * Y p.1 - X p.1 * Y p.2) (P.prod P) :=
    h11.sub h12
  have h123 : Integrable (fun p : Ω × Ω ↦ (X p.1 * Y p.1 - X p.1 * Y p.2) - X p.2 * Y p.1)
      (P.prod P) := h12'.sub h21
  rw [h_eq, integral_add h123 h22, integral_sub h12' h21, integral_sub h11 h12]
  have i11 : ∫ p : Ω × Ω, X p.1 * Y p.1 ∂(P.prod P) = ∫ ω, X ω * Y ω ∂P := by
    simpa using integral_fun_fst (μ := P) (ν := P) (fun ω ↦ X ω * Y ω)
  have i22 : ∫ p : Ω × Ω, X p.2 * Y p.2 ∂(P.prod P) = ∫ ω, X ω * Y ω ∂P := by
    simpa using integral_fun_snd (μ := P) (ν := P) (fun ω ↦ X ω * Y ω)
  have i12 : ∫ p : Ω × Ω, X p.1 * Y p.2 ∂(P.prod P) =
      (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) := integral_prod_mul X Y
  have i21 : ∫ p : Ω × Ω, X p.2 * Y p.1 ∂(P.prod P) =
      (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P) := by
    have hswap : (fun p : Ω × Ω ↦ X p.2 * Y p.1) = fun p ↦ Y p.1 * X p.2 := by ext p; ring
    rw [hswap, integral_prod_mul Y X]
  rw [i11, i22, i12, i21, covariance_eq_sub hX hY]
  have hprod : ∫ ω, (X * Y) ω ∂P = ∫ ω, X ω * Y ω ∂P := rfl
  rw [hprod]
  ring

private lemma ae_prod_mem_of_ae_mem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {s : Set ℝ}
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) :
    ∀ᵐ p : Ω × Ω ∂(P.prod P), X p.1 ∈ s ∧ X p.2 ∈ s := by
  have h1 : ∀ᵐ p : Ω × Ω ∂(P.prod P), X p.1 ∈ s :=
    measurePreserving_fst.quasiMeasurePreserving.ae hXs
  have h2 : ∀ᵐ p : Ω × Ω ∂(P.prod P), X p.2 ∈ s :=
    measurePreserving_snd.quasiMeasurePreserving.ae hXs
  exact h1.and h2

/-- Chebyshev's comonotone covariance inequality (monotone case): if `X` takes values a.e. in `s`
and `f, g` are both `MonotoneOn` on `s` with `f ∘ X, g ∘ X ∈ L²(P)`, then
`0 ≤ cov[f ∘ X, g ∘ X; P]`. -/
theorem covariance_nonneg_of_monotoneOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) (hf : MonotoneOn f s) (hg : MonotoneOn g s)
    (hfX : MemLp (f ∘ X) 2 P) (hgX : MemLp (g ∘ X) 2 P) :
    0 ≤ cov[f ∘ X, g ∘ X; P] := by
  rw [covariance_eq_half_integral_prod_sub_mul_sub hfX hgX]
  refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_prod_mem_of_ae_mem hXs] with p ⟨hp1, hp2⟩
  rcases le_total (X p.1) (X p.2) with h12 | h21
  · have hfd : f (X p.1) - f (X p.2) ≤ 0 := sub_nonpos.mpr (hf hp1 hp2 h12)
    have hgd : g (X p.1) - g (X p.2) ≤ 0 := sub_nonpos.mpr (hg hp1 hp2 h12)
    exact mul_nonneg_of_nonpos_of_nonpos hfd hgd
  · have hfd : 0 ≤ f (X p.1) - f (X p.2) := sub_nonneg.mpr (hf hp2 hp1 h21)
    have hgd : 0 ≤ g (X p.1) - g (X p.2) := sub_nonneg.mpr (hg hp2 hp1 h21)
    exact mul_nonneg hfd hgd

/-- Chebyshev's comonotone covariance inequality (antitone case): if `X` takes values a.e. in `s`
and `f, g` are both `AntitoneOn` on `s` with `f ∘ X, g ∘ X ∈ L²(P)`, then
`0 ≤ cov[f ∘ X, g ∘ X; P]`. -/
theorem covariance_nonneg_of_antitoneOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) (hf : AntitoneOn f s) (hg : AntitoneOn g s)
    (hfX : MemLp (f ∘ X) 2 P) (hgX : MemLp (g ∘ X) 2 P) :
    0 ≤ cov[f ∘ X, g ∘ X; P] := by
  have hneg : cov[f ∘ X, g ∘ X; P] = cov[(-f) ∘ X, (-g) ∘ X; P] := by
    have h1 : (-f) ∘ X = -(f ∘ X) := rfl
    have h2 : (-g) ∘ X = -(g ∘ X) := rfl
    rw [h1, h2, covariance_neg_left, covariance_neg_right, neg_neg]
  rw [hneg]
  exact covariance_nonneg_of_monotoneOn hXs hf.neg hg.neg hfX.neg hgX.neg

/-- Helper deriving positive off-diagonal product measure `0 < (P.prod P) {p | X p.1 ≠ X p.2}`
from a separating threshold `c` with `0 < P {ω | X ω < c}` and `0 < P {ω | c < X ω}`. -/
theorem prod_ne_pos_of_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (c : ℝ)
    (hlt : 0 < P {ω | X ω < c}) (hgt : 0 < P {ω | c < X ω}) :
    0 < (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2} := by
  have hsub : {ω | X ω < c} ×ˢ {ω | c < X ω} ⊆ {p : Ω × Ω | X p.1 ≠ X p.2} := by
    rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩
    exact ne_of_lt (lt_trans h₁ h₂)
  calc 0 < P {ω | X ω < c} * P {ω | c < X ω} := ENNReal.mul_pos hlt.ne' hgt.ne'
    _ = (P.prod P) ({ω | X ω < c} ×ˢ {ω | c < X ω}) := (Measure.prod_prod _ _).symm
    _ ≤ (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2} := measure_mono hsub

/-- Helper deriving positive off-diagonal product measure from `¬ ∃ c, X =ᵐ[P] fun _ ↦ c`. -/
theorem prod_ne_pos_of_not_ae_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hXnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c) :
    0 < (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2} := by
  by_contra hle
  push Not at hle
  have hzero : (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2} = 0 := nonpos_iff_eq_zero.mp hle
  have h_ae : ∀ᵐ p : Ω × Ω ∂(P.prod P), X p.1 = X p.2 := by
    rw [ae_iff]
    simpa [not_not] using hzero
  have h_ae2 : ∀ᵐ ω₁ ∂P, ∀ᵐ ω₂ ∂P, X ω₁ = X ω₂ :=
    Measure.ae_ae_of_ae_prod h_ae
  obtain ⟨ω₁, hω₁⟩ := h_ae2.exists
  refine hXnc ⟨X ω₁, ?_⟩
  filter_upwards [hω₁] with ω₂ hω₂
  exact hω₂.symm

/-- Helper deriving positive off-diagonal product measure from `HasLaw X μ P` with an atomless
law `[NullSingletonClass μ]` on a probability space. -/
theorem prod_ne_pos_of_hasLaw_nullSingleton {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : Measure ℝ}
    [NullSingletonClass μ] (hX : HasLaw X μ P) :
    0 < (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2} := by
  refine prod_ne_pos_of_not_ae_const ?_
  rintro ⟨c, hc⟩
  have hne : P {ω | X ω ≠ c} = 0 := ae_iff.mp hc
  have heq : P {ω | X ω = c} = 0 := by
    have hm : MeasurableSet {x : ℝ | x = c} := by simp [Set.ofPred_eq_eq_singleton]
    rw [hX.measure_eq hm]
    simp [Set.ofPred_eq_eq_singleton]
  have huniv : P Set.univ ≤ P {ω | X ω ≠ c} + P {ω | X ω = c} := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω _
    exact (em (X ω = c)).symm
  rw [hne, heq, add_zero, measure_univ] at huniv
  exact one_ne_zero (nonpos_iff_eq_zero.mp huniv)

/-- Strict positivity in Chebyshev's comonotone covariance inequality (strictly monotone case):
if `X` takes values a.e. in `s`, `f, g` are both `StrictMonoOn` on `s`,
`f ∘ X, g ∘ X ∈ L²(P)`, and `0 < (P.prod P) {p | X p.1 ≠ X p.2}`, then
`0 < cov[f ∘ X, g ∘ X; P]`. -/
theorem covariance_pos_of_strictMonoOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) (hf : StrictMonoOn f s) (hg : StrictMonoOn g s)
    (hfX : MemLp (f ∘ X) 2 P) (hgX : MemLp (g ∘ X) 2 P)
    (hnd : 0 < (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2}) :
    0 < cov[f ∘ X, g ∘ X; P] := by
  rw [covariance_eq_half_integral_prod_sub_mul_sub hfX hgX]
  refine mul_pos (by norm_num) ?_
  have hf1 : Integrable (f ∘ X) P := hfX.integrable (by simp)
  have hg1 : Integrable (g ∘ X) P := hgX.integrable (by simp)
  have hfg : Integrable (fun ω ↦ f (X ω) * g (X ω)) P := hfX.integrable_mul hgX
  have h_int : Integrable (fun p : Ω × Ω ↦
      ((f ∘ X) p.1 - (f ∘ X) p.2) * ((g ∘ X) p.1 - (g ∘ X) p.2)) (P.prod P) := by
    have h_eq : (fun p : Ω × Ω ↦ ((f ∘ X) p.1 - (f ∘ X) p.2) *
        ((g ∘ X) p.1 - (g ∘ X) p.2)) = fun p ↦
        f (X p.1) * g (X p.1) - f (X p.1) * g (X p.2) - f (X p.2) * g (X p.1) +
          f (X p.2) * g (X p.2) := by
      ext p; simp [Function.comp_apply]; ring
    rw [h_eq]
    have h11 : Integrable (fun p : Ω × Ω ↦ f (X p.1) * g (X p.1)) (P.prod P) := hfg.comp_fst P
    have h22 : Integrable (fun p : Ω × Ω ↦ f (X p.2) * g (X p.2)) (P.prod P) := hfg.comp_snd P
    have h12 : Integrable (fun p : Ω × Ω ↦ f (X p.1) * g (X p.2)) (P.prod P) :=
      hf1.mul_prod hg1
    have h21 : Integrable (fun p : Ω × Ω ↦ f (X p.2) * g (X p.1)) (P.prod P) :=
      (hg1.mul_prod hf1).congr (Eventually.of_forall fun p ↦ mul_comm _ _)
    exact ((h11.sub h12).sub h21).add h22
  have h_nonneg : 0 ≤ᵐ[P.prod P]
      fun p : Ω × Ω ↦ ((f ∘ X) p.1 - (f ∘ X) p.2) * ((g ∘ X) p.1 - (g ∘ X) p.2) := by
    filter_upwards [ae_prod_mem_of_ae_mem hXs] with p ⟨hp1, hp2⟩
    rcases le_total (X p.1) (X p.2) with h12 | h21
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf.monotoneOn hp1 hp2 h12))
        (sub_nonpos.mpr (hg.monotoneOn hp1 hp2 h12))
    · exact mul_nonneg
        (sub_nonneg.mpr (hf.monotoneOn hp2 hp1 h21))
        (sub_nonneg.mpr (hg.monotoneOn hp2 hp1 h21))
  rw [integral_pos_iff_support_of_nonneg_ae h_nonneg h_int]
  have hsub : {p : Ω × Ω | X p.1 ≠ X p.2 ∧ X p.1 ∈ s ∧ X p.2 ∈ s} ⊆
      Function.support (fun p : Ω × Ω ↦
        ((f ∘ X) p.1 - (f ∘ X) p.2) * ((g ∘ X) p.1 - (g ∘ X) p.2)) := by
    rintro p ⟨hne, hp1, hp2⟩
    rw [Function.mem_support]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mul_pos_of_neg_of_neg (sub_neg.mpr (hf hp1 hp2 hlt))
        (sub_neg.mpr (hg hp1 hp2 hlt))).ne'
    · exact (mul_pos (sub_pos.mpr (hf hp2 hp1 hgt)) (sub_pos.mpr (hg hp2 hp1 hgt))).ne'
  have hdiff : {p : Ω × Ω | X p.1 ≠ X p.2} \
      {p : Ω × Ω | ¬ (X p.1 ∈ s ∧ X p.2 ∈ s)} ⊆
      {p : Ω × Ω | X p.1 ≠ X p.2 ∧ X p.1 ∈ s ∧ X p.2 ∈ s} := by
    rintro p ⟨hp1, hp2⟩
    simp only [Set.mem_ofPred_eq, not_not] at hp2
    exact ⟨hp1, hp2.1, hp2.2⟩
  have hnull : (P.prod P) {p : Ω × Ω | ¬ (X p.1 ∈ s ∧ X p.2 ∈ s)} = 0 := by
    rw [← ae_iff]
    exact ae_prod_mem_of_ae_mem hXs
  refine lt_of_lt_of_le (lt_of_lt_of_le ?_ (measure_mono hdiff)) (measure_mono hsub)
  rwa [measure_sdiff_null hnull]

/-- Strict positivity in Chebyshev's comonotone covariance inequality (strictly antitone case):
if `X` takes values a.e. in `s`, `f, g` are both `StrictAntiOn` on `s`,
`f ∘ X, g ∘ X ∈ L²(P)`, and `0 < (P.prod P) {p | X p.1 ≠ X p.2}`, then
`0 < cov[f ∘ X, g ∘ X; P]`. -/
theorem covariance_pos_of_strictAntiOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) (hf : StrictAntiOn f s) (hg : StrictAntiOn g s)
    (hfX : MemLp (f ∘ X) 2 P) (hgX : MemLp (g ∘ X) 2 P)
    (hnd : 0 < (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2}) :
    0 < cov[f ∘ X, g ∘ X; P] := by
  have hneg : cov[f ∘ X, g ∘ X; P] = cov[(-f) ∘ X, (-g) ∘ X; P] := by
    have h1 : (-f) ∘ X = -(f ∘ X) := rfl
    have h2 : (-g) ∘ X = -(g ∘ X) := rfl
    rw [h1, h2, covariance_neg_left, covariance_neg_right, neg_neg]
  rw [hneg]
  exact covariance_pos_of_strictMonoOn hXs hf.neg hg.neg hfX.neg hgX.neg hnd

/-- Variance bilinear expansion for weighted linear combinations `c₁ * Y₁ + c₂ * Y₂`. -/
theorem variance_const_mul_add_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) (c₁ c₂ : ℝ) :
    Var[fun ω ↦ c₁ * Y₁ ω + c₂ * Y₂ ω; P] =
      c₁ ^ 2 * Var[Y₁; P] + c₂ ^ 2 * Var[Y₂; P] + 2 * c₁ * c₂ * cov[Y₁, Y₂; P] := by
  rw [variance_fun_add (hY₁.const_mul c₁) (hY₂.const_mul c₂),
    variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Strict super-additivity of variance for positive-weight linear combinations of strictly
comonotone transformations of a non-degenerate random variable `X`. -/
theorem variance_const_mul_add_const_mul_gt_of_strictMonoOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) (hf : StrictMonoOn f s) (hg : StrictMonoOn g s)
    (hfX : MemLp (f ∘ X) 2 P) (hgX : MemLp (g ∘ X) 2 P)
    (hnd : 0 < (P.prod P) {p : Ω × Ω | X p.1 ≠ X p.2})
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    c₁ ^ 2 * Var[f ∘ X; P] + c₂ ^ 2 * Var[g ∘ X; P] <
      Var[fun ω ↦ c₁ * f (X ω) + c₂ * g (X ω); P] := by
  have hcov : 0 < cov[f ∘ X, g ∘ X; P] :=
    covariance_pos_of_strictMonoOn hXs hf hg hfX hgX hnd
  have hvar : Var[fun ω ↦ c₁ * f (X ω) + c₂ * g (X ω); P] =
      c₁ ^ 2 * Var[f ∘ X; P] + c₂ ^ 2 * Var[g ∘ X; P] +
        2 * c₁ * c₂ * cov[f ∘ X, g ∘ X; P] :=
    variance_const_mul_add_const_mul hfX hgX c₁ c₂
  rw [hvar]
  have hpos : 0 < 2 * c₁ * c₂ * cov[f ∘ X, g ∘ X; P] := by positivity
  linarith

/-! ### Non-vacuity and separation witnesses -/

/-- Non-vacuity witness on `ℝ` with the symmetric two-point Bernoulli measure on `{1, 3}`:
1. Exact equality for the quadratic polynomial `x ↦ 2 * x ^ 2 - x + 1`;
2. Strict non-quadratic gap between `𝔼[X⁻¹]` (`2 / 3`) and `taylorMeanApprox (·⁻¹) 2 1`
   (`5 / 8`);
3. Strict positive comonotone covariance `0 < cov[id, fun x ↦ x ^ 2; ν]` (`4 > 0`). -/
theorem exists_bernoulli_delta_method_and_comonotone_witness :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∫ x, (2 * x ^ 2 - x + 1) ∂ν =
        taylorMeanApprox (fun x ↦ 2 * x ^ 2 - x + 1) (∫ x, x ∂ν) (variance id ν)) ∧
      (∫ x, x⁻¹ ∂ν ≠
        taylorMeanApprox (fun x ↦ x⁻¹) (∫ x, x ∂ν) (variance id ν)) ∧
      (0 < cov[id, fun x : ℝ ↦ x ^ 2; ν]) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ν : Measure ℝ := Ber((1 : ℝ), (3 : ℝ), p)
  have hint_id : Integrable (id : ℝ → ℝ) ν := integrable_bernoulliMeasure 1 3 p id
  have hmem2 : MemLp (id : ℝ → ℝ) 2 ν := by
    rw [memLp_two_iff_integrable_sq hint_id.aestronglyMeasurable]
    exact integrable_bernoulliMeasure 1 3 p (fun x ↦ x ^ 2)
  have hmean : ∫ x : ℝ, x ∂ν = 2 := by
    change ∫ x : ℝ, id x ∂ν = 2
    rw [integral_bernoulliMeasure]
    norm_num [p]
  have hvar : variance id ν = 1 := by
    rw [variance_eq_sub hmem2]
    have h1 : ∫ x : ℝ, id x ∂ν = 2 := hmean
    have hsq : ∫ x : ℝ, (id ^ 2) x ∂ν = 5 := by
      change ∫ x : ℝ, x ^ 2 ∂ν = 5
      rw [integral_bernoulliMeasure]
      norm_num [p]
    rw [h1, hsq]
    norm_num
  have hquad : ∫ x, (2 * x ^ 2 - x + 1) ∂ν =
      taylorMeanApprox (fun x ↦ 2 * x ^ 2 - x + 1) (∫ x, x ∂ν) (variance id ν) := by
    simpa [sub_eq_add_neg] using integral_quadratic_eq_taylorMeanApprox hmem2 2 (-1) 1
  have hinv_gap : ∫ x, x⁻¹ ∂ν ≠
      taylorMeanApprox (fun x ↦ x⁻¹) (∫ x, x ∂ν) (variance id ν) := by
    have hlhs : ∫ x : ℝ, x⁻¹ ∂ν = 2 / 3 := by
      rw [integral_bernoulliMeasure]
      norm_num [p]
    have hrhs : taylorMeanApprox (fun x ↦ x⁻¹) (∫ x, x ∂ν) (variance id ν) = 5 / 8 := by
      rw [hmean, hvar, taylorMeanApprox_inv (by norm_num)]
      norm_num
    rw [hlhs, hrhs]
    norm_num
  have hcov : 0 < cov[id, fun x : ℝ ↦ x ^ 2; ν] := by
    have hXs : ∀ᵐ x ∂ν, (x : ℝ) ∈ Ioi (0 : ℝ) := by
      rw [ae_iff]
      have hcompl : {x : ℝ | ¬ (0 < x)} ⊆ ({1, 3} : Set ℝ)ᶜ := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl) <;> norm_num at hx
      have hm13 : MeasurableSet ({1, 3} : Set ℝ) :=
        (measurableSet_singleton (3 : ℝ)).insert (1 : ℝ)
      have hzero : ν ({1, 3} : Set ℝ)ᶜ = 0 := by
        rw [bernoulliMeasure_apply p hm13.compl]
        simp
      exact measure_mono_null hcompl hzero
    have hf : StrictMonoOn (id : ℝ → ℝ) (Ioi 0) := fun _ _ _ _ h ↦ h
    have hg : StrictMonoOn (fun x : ℝ ↦ x ^ 2) (Ioi 0) := fun x hx y hy hxy ↦
      pow_lt_pow_left₀ hxy hx.le (by norm_num)
    have hmem_sq : MemLp (fun x : ℝ ↦ x ^ 2) 2 ν := by
      rw [memLp_two_iff_integrable_sq ((continuous_pow 2).aestronglyMeasurable)]
      exact integrable_bernoulliMeasure 1 3 p (fun x ↦ (x ^ 2) ^ 2)
    have hlt : 0 < ν {x : ℝ | x < 2} := by
      have hsub : ({1} : Set ℝ) ⊆ {x : ℝ | x < 2} := by
        intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [bernoulliMeasure_apply p (measurableSet_singleton 1)]
      have hp_pos : (0 : ℝ≥0) < unitInterval.toNNReal p := by
        rw [← NNReal.coe_pos]; norm_num [p]
      simp [hp_pos]
    have hgt : 0 < ν {x : ℝ | 2 < x} := by
      have hsub : ({3} : Set ℝ) ⊆ {x : ℝ | 2 < x} := by
        intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [bernoulliMeasure_apply p (measurableSet_singleton 3)]
      have hsp_pos : (0 : ℝ≥0) < unitInterval.toNNReal (unitInterval.symm p) := by
        rw [← NNReal.coe_pos]; norm_num [p]
      simp [hsp_pos]
    exact covariance_pos_of_strictMonoOn hXs hf hg hmem2 hmem_sq
      (prod_ne_pos_of_split 2 hlt hgt)
  exact ⟨ν, inferInstance, hquad, hinv_gap, hcov⟩

/-- Negative witness on the nontrivial carrier `ℝ` equipped with `Measure.dirac 1`:
a deterministic (constant a.s.) random variable fails the non-degeneracy hypothesis and yields
`cov[id, fun x ↦ x ^ 2; Measure.dirac 1] = 0`. -/
theorem exists_const_rv_covariance_zero_witness :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (ν.prod ν) {p : ℝ × ℝ | p.1 ≠ p.2} = 0 ∧
      cov[id, fun x : ℝ ↦ x ^ 2; ν] = 0 := by
  refine ⟨Measure.dirac (1 : ℝ), inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_prod_dirac]; simp
  · rw [covariance_eq_half_integral_prod_sub_mul_sub]
    · rw [Measure.dirac_prod_dirac, integral_dirac]; norm_num
    · rw [memLp_two_iff_integrable_sq (measurable_id.aestronglyMeasurable)]
      exact integrable_dirac (by simp)
    · rw [memLp_two_iff_integrable_sq ((continuous_pow 2).aestronglyMeasurable)]
      exact integrable_dirac (by simp)

end ProbabilityTheory
