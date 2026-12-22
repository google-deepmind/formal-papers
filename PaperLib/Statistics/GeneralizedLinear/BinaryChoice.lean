module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Binary Logistic Choice, Bernoulli Log-Likelihood Convexity, and Ridge Regularization

This module develops foundational convex-analytic and statistical properties of binary logistic
choice models and ridge-penalized empirical Bernoulli risk over real inner product spaces:

1. **Binary logit log-odds and scalarization parameterization**: exact log-odds shift and
   symmetry formulas for `Real.sigmoid`, characterization of vanishing additive offsets, and a
   two-weight scale-and-convex-combination factorization of linear differences.
2. **Bernoulli negative log-likelihood (`PaperLib.ProbabilityTheory.bernoulliNLL`)**: exact
   equivalence with `-y * η + Real.log (1 + Real.exp η)` and `Finset.logSumExp`, strict positivity
   on `y ∈ Set.Icc 0 1`, first and second derivatives, convexity via
   `Finset.convexOn_univ_logSumExp`, strict convexity via positive second derivative, affine
   pullback convexity, and unique global minimization at `Real.log (y / (1 - y))` for
   `y ∈ Set.Ioo 0 1`.
3. **Ridge-penalized empirical Bernoulli risk
   (`PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL`)**: global `ρ`-strong convexity on any real
   inner product space, convexity for `0 ≤ ρ`, strict convexity for `0 < ρ`, explicit Fréchet
   gradient and global Lipschitz modulus, unique minimization over nonempty compact convex subsets
   (without completeness), unique minimization over nonempty complete convex subsets and
   unconstrained `Set.univ` in Hilbert spaces, and first-order stationarity characterization.
4. **Coordinate box constraints (`PaperLib.ProbabilityTheory.ridgeBoxSet`) and sharpness
   counterexamples**: nonemptiness, convexity, and compactness of coordinate boxes in
   `EuclideanSpace ℝ ι`, unique box-constrained ridge estimation, exact minimum `Real.log 2` of
   `bernoulliNLL (1 / 2)` at `0`, and a rank-deficient two-dimensional counterexample showing that
   strict convexity and minimizer uniqueness fail when `ρ = 0`.

## Main definitions

- `PaperLib.ProbabilityTheory.bernoulliNLL`: Bernoulli negative log-likelihood
  `-y * Real.log (Real.sigmoid η) - (1 - y) * Real.log (1 - Real.sigmoid η)`.
- `PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL`: ridge-penalized empirical Bernoulli risk
  `∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) θ) + (ρ / 2) * ‖θ‖ ^ 2`.
- `PaperLib.ProbabilityTheory.ridgeBoxSet`: coordinate box constraint set
  `{θ | ∀ i, l i ≤ θ i ∧ θ i ≤ u i}` in `EuclideanSpace ℝ ι`.

## Main results

- `PaperLib.ProbabilityTheory.log_sigmoid_sub_log_sigmoid_neg`,
  `PaperLib.ProbabilityTheory.log_sigmoid_order_reversal`,
  `PaperLib.ProbabilityTheory.sigmoid_order_reversal_eq_iff`,
  `PaperLib.ProbabilityTheory.sigmoid_order_reversal_lt_iff`,
  `PaperLib.ProbabilityTheory.scalarization_weight_mem_Icc`,
  `PaperLib.ProbabilityTheory.scalarization_param_eq`,
  `PaperLib.ProbabilityTheory.linear_predictor_scalarization`: binary logit log-odds shifts,
  order-reversal symmetry, and two-attribute scalarization identities.
- `PaperLib.ProbabilityTheory.bernoulliNLL_def`,
  `PaperLib.ProbabilityTheory.bernoulliNLL_zero_right`,
  `PaperLib.ProbabilityTheory.bernoulliNLL_neg`,
  `PaperLib.ProbabilityTheory.bernoulliNLL_eq_neg_mul_add_log_one_add_exp`,
  `PaperLib.ProbabilityTheory.log_one_add_exp_eq_logSumExp`,
  `PaperLib.ProbabilityTheory.bernoulliNLL_eq_neg_mul_add_logSumExp`,
  `PaperLib.ProbabilityTheory.bernoulliNLL_pos`, `PaperLib.ProbabilityTheory.bernoulliNLL_nonneg`,
  `PaperLib.ProbabilityTheory.continuous_bernoulliNLL`,
  `PaperLib.ProbabilityTheory.hasDerivAt_bernoulliNLL`,
  `PaperLib.ProbabilityTheory.deriv_bernoulliNLL`,
  `PaperLib.ProbabilityTheory.hasDerivAt_deriv_bernoulliNLL`,
  `PaperLib.ProbabilityTheory.convexOn_univ_bernoulliNLL`,
  `PaperLib.ProbabilityTheory.strictConvexOn_univ_bernoulliNLL`,
  `PaperLib.ProbabilityTheory.convexOn_univ_bernoulliNLL_comp_affine`,
  `PaperLib.ProbabilityTheory.convexOn_univ_bernoulliNLL_inner`,
  `PaperLib.ProbabilityTheory.isMinOn_bernoulliNLL_iff`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_bernoulliNLL`: Bernoulli negative
  log-likelihood, log-sum-exp identity, derivatives, strict convexity, and unique minimization.
- `PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL_def`,
  `PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL_empty`,
  `PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL_zero`,
  `PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL_nonneg`,
  `PaperLib.ProbabilityTheory.continuous_ridgeSumBernoulliNLL`,
  `PaperLib.ProbabilityTheory.convexOn_univ_sum_bernoulliNLL`,
  `PaperLib.ProbabilityTheory.strongConvexOn_univ_ridgeSumBernoulliNLL`,
  `PaperLib.ProbabilityTheory.convexOn_univ_ridgeSumBernoulliNLL`,
  `PaperLib.ProbabilityTheory.strictConvexOn_univ_ridgeSumBernoulliNLL`,
  `PaperLib.ProbabilityTheory.abs_sigmoid_sub_sigmoid_le`,
  `PaperLib.ProbabilityTheory.hasGradientAt_ridgeSumBernoulliNLL`,
  `PaperLib.ProbabilityTheory.norm_grad_ridgeSumBernoulliNLL_sub_le`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_ridgeSumBernoulliNLL`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_ridgeSumBernoulliNLL_of_isComplete`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_univ_ridgeSumBernoulliNLL`,
  `PaperLib.ProbabilityTheory.isMinOn_univ_ridgeSumBernoulliNLL_iff`: ridge-penalized empirical
  Bernoulli risk, strong convexity, Lipschitz gradient, and constrained/unconstrained unique
  minimizers.
- `PaperLib.ProbabilityTheory.ridgeBoxSet_def`, `PaperLib.ProbabilityTheory.mem_ridgeBoxSet_iff`,
  `PaperLib.ProbabilityTheory.ridgeBoxSet_nonempty_iff`,
  `PaperLib.ProbabilityTheory.convex_ridgeBoxSet`,
  `PaperLib.ProbabilityTheory.isCompact_ridgeBoxSet`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_ridgeSumBernoulliNLL_ridgeBoxSet`: coordinate
  box constraints in `EuclideanSpace ℝ ι` and unique box-constrained ridge logistic estimation.
- `PaperLib.ProbabilityTheory.bernoulliNLL_half_zero`,
  `PaperLib.ProbabilityTheory.zero_lt_bernoulliNLL_half_zero`,
  `PaperLib.ProbabilityTheory.isMinOn_bernoulliNLL_half_zero`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_bernoulliNLL_half`,
  `PaperLib.ProbabilityTheory.zero_mem_ridgeBoxSet_neg_one_one`,
  `PaperLib.ProbabilityTheory.not_mem_ridgeBoxSet_neg_one_one`,
  `PaperLib.ProbabilityTheory.not_strictConvexOn_ridgeSumBernoulliNLL_zero`,
  `PaperLib.ProbabilityTheory.not_existsUnique_isMinOn_ridgeSumBernoulliNLL_zero`: evaluation
  examples and sharpness counterexamples at `ρ = 0`.

## References

- P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Chapman & Hall, 1989,
  `ISBN 978-0-412-31760-6`.
- T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, New York, 2009, `doi:10.1007/978-0-387-84858-7`, `ISBN 978-0-387-84857-0`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, `ISBN 978-0-521-83378-3`.
- L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, New York,
  2004, `doi:10.1007/978-0-387-21736-9`, `ISBN 0-387-40272-1`.
* Andrew David Pearce, Armin Hatefi, *Multiple Observers Ranked Set Samples for Shrinkage
  Estimators*, arXiv:2110.07851 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

/-! ### Binary logit log-odds and scalarization parameterization -/

section LogitAndScalarization

/-- Reversing the sign of `c` in a binary logit predictor `a + b * c` shifts the log-odds by
`2 * b * c`. -/
theorem log_sigmoid_sub_log_sigmoid_neg (a b c : ℝ) :
    Real.log (Real.sigmoid (a + b * c) / (1 - Real.sigmoid (a + b * c))) -
        Real.log (Real.sigmoid (a + b * (-c)) / (1 - Real.sigmoid (a + b * (-c)))) =
      2 * b * c := by
  rw [Real.log_sigmoid_div_one_sub, Real.log_sigmoid_div_one_sub]
  ring

/-- Shifting a logit linear predictor from `η - γ` to `η + γ` changes the log-odds of
`Real.sigmoid` by `2 * γ`. -/
theorem log_sigmoid_order_reversal (η γ : ℝ) :
    Real.log (Real.sigmoid (η + γ) / (1 - Real.sigmoid (η + γ))) -
        Real.log (Real.sigmoid (η - γ) / (1 - Real.sigmoid (η - γ))) =
      2 * γ := by
  rw [Real.log_sigmoid_div_one_sub, Real.log_sigmoid_div_one_sub]
  ring

/-- The logistic values `Real.sigmoid (η + γ)` and `Real.sigmoid (η - γ)` coincide if and only if
`γ = 0`. -/
theorem sigmoid_order_reversal_eq_iff (η γ : ℝ) :
    Real.sigmoid (η + γ) = Real.sigmoid (η - γ) ↔ γ = 0 := by
  rw [Real.sigmoid_inj]
  constructor <;> intro h <;> linarith

/-- The logistic value strictly increases from `Real.sigmoid (η - γ)` to `Real.sigmoid (η + γ)`
if and only if `0 < γ`. -/
theorem sigmoid_order_reversal_lt_iff (η γ : ℝ) :
    Real.sigmoid (η - γ) < Real.sigmoid (η + γ) ↔ 0 < γ := by
  rw [Real.sigmoid_lt_iff]
  constructor <;> intro h <;> linarith

/-- When `0 ≤ θw`, `0 ≤ θc`, and `0 < θw + θc`, the normalized weight `θw / (θw + θc)` lies in
the closed unit interval `Set.Icc 0 1`. -/
theorem scalarization_weight_mem_Icc {θw θc : ℝ} (hw : 0 ≤ θw) (hc : 0 ≤ θc)
    (hκ : 0 < θw + θc) :
    θw / (θw + θc) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hw hκ.le, (div_le_one hκ).mpr (by linarith)⟩

/-- Whenever `θw + θc ≠ 0`, the pair `(θw, θc)` is recovered from total scale `κ = θw + θc` and
relative weight `λ = θw / (θw + θc)` via `θw = κ * λ` and `θc = κ * (1 - λ)`. -/
theorem scalarization_param_eq {θw θc : ℝ} (hκ : θw + θc ≠ 0) :
    (θw + θc) * (θw / (θw + θc)) = θw ∧ (θw + θc) * (1 - θw / (θw + θc)) = θc := by
  constructor
  · exact mul_div_cancel₀ θw hκ
  · rw [mul_sub, mul_one, mul_div_cancel₀ θw hκ]
    ring

/-- Whenever `θw + θc ≠ 0`, the weighted difference `θw * (w₂ - w₁) - θc * (c₁ - c₂)` factors as
the total scale `θw + θc` times the difference of convex combinations `λ * w + (1 - λ) * c`
with `λ = θw / (θw + θc)`. -/
theorem linear_predictor_scalarization {θw θc : ℝ} (hκ : θw + θc ≠ 0) (w₁ w₂ c₁ c₂ : ℝ) :
    θw * (w₂ - w₁) - θc * (c₁ - c₂) =
      (θw + θc) *
        ((θw / (θw + θc) * w₂ + (1 - θw / (θw + θc)) * c₂) -
          (θw / (θw + θc) * w₁ + (1 - θw / (θw + θc)) * c₁)) := by
  obtain ⟨hw, hc⟩ := scalarization_param_eq hκ
  calc
    θw * (w₂ - w₁) - θc * (c₁ - c₂)
      = ((θw + θc) * (θw / (θw + θc))) * (w₂ - w₁) -
          ((θw + θc) * (1 - θw / (θw + θc))) * (c₁ - c₂) := by rw [hw, hc]
    _ = (θw + θc) *
          ((θw / (θw + θc) * w₂ + (1 - θw / (θw + θc)) * c₂) -
            (θw / (θw + θc) * w₁ + (1 - θw / (θw + θc)) * c₁)) := by ring

end LogitAndScalarization

/-! ### Bernoulli negative log-likelihood and log-sum-exp convexity -/

section BernoulliNLL

/-- The Bernoulli negative log-likelihood `-y * log (σ η) - (1 - y) * log (1 - σ η)` at response
`y : ℝ` and linear predictor (log-odds) `η : ℝ`, where `σ = Real.sigmoid`. -/
noncomputable def bernoulliNLL (y η : ℝ) : ℝ :=
  -y * Real.log (Real.sigmoid η) - (1 - y) * Real.log (1 - Real.sigmoid η)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.bernoulliNLL`. -/
theorem bernoulliNLL_def (y η : ℝ) :
    bernoulliNLL y η = -y * Real.log (Real.sigmoid η) - (1 - y) * Real.log (1 - Real.sigmoid η) :=
  by rfl

/-- At log-odds `η = 0`, `bernoulliNLL y 0 = Real.log 2` for every real `y`. -/
@[simp, grind =]
theorem bernoulliNLL_zero_right (y : ℝ) : bernoulliNLL y 0 = Real.log 2 := by
  rw [bernoulliNLL_def, Real.sigmoid_zero]
  have h12 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [h12, Real.log_inv]
  ring

/-- Label-reversal symmetry: swapping `y ↦ 1 - y` and `η ↦ -η` preserves `bernoulliNLL`. -/
theorem bernoulliNLL_neg (y η : ℝ) : bernoulliNLL (1 - y) (-η) = bernoulliNLL y η := by
  rw [bernoulliNLL_def, bernoulliNLL_def, Real.sigmoid_neg]
  have h1 : 1 - (1 - Real.sigmoid η) = Real.sigmoid η := by ring
  have h2 : 1 - (1 - y) = y := by ring
  rw [h1, h2]
  ring

/-- Exact log-partition representation of the Bernoulli negative log-likelihood:
`bernoulliNLL y η = -y * η + Real.log (1 + Real.exp η)` for all real `y` and `η`. -/
theorem bernoulliNLL_eq_neg_mul_add_log_one_add_exp (y η : ℝ) :
    bernoulliNLL y η = -y * η + Real.log (1 + Real.exp η) := by
  have h1pe : 0 < 1 + Real.exp η := by positivity
  have h1 : 1 - Real.sigmoid η = (1 + Real.exp η)⁻¹ := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
  have h2 : Real.sigmoid η = Real.exp η / (1 + Real.exp η) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp
    ring
  rw [bernoulliNLL_def, h1, h2, Real.log_inv, Real.log_div (Real.exp_ne_zero η) h1pe.ne',
    Real.log_exp]
  ring

/-- Two-term log-sum-exp identity: `Real.log (1 + Real.exp η)` equals
`(Finset.univ : Finset (Fin 2)).logSumExp ![0, η]`. -/
theorem log_one_add_exp_eq_logSumExp (η : ℝ) :
    Real.log (1 + Real.exp η) = (Finset.univ : Finset (Fin 2)).logSumExp ![0, η] := by
  rw [Finset.logSumExp_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.exp_zero]

/-- Exact log-sum-exp representation of `bernoulliNLL`:
`bernoulliNLL y η = -y * η + (Finset.univ : Finset (Fin 2)).logSumExp ![0, η]`. -/
theorem bernoulliNLL_eq_neg_mul_add_logSumExp (y η : ℝ) :
    bernoulliNLL y η = -y * η + (Finset.univ : Finset (Fin 2)).logSumExp ![0, η] := by
  rw [bernoulliNLL_eq_neg_mul_add_log_one_add_exp, log_one_add_exp_eq_logSumExp]

/-- For every response `y ∈ Set.Icc 0 1` and every real log-odds `η`, `bernoulliNLL y η` is
strictly positive. -/
theorem bernoulliNLL_pos {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) :
    0 < bernoulliNLL y η := by
  have hs0 : 0 < Real.sigmoid η := Real.sigmoid_pos η
  have hs1 : Real.sigmoid η < 1 := Real.sigmoid_lt_one η
  have hlog1 : Real.log (Real.sigmoid η) < 0 := Real.log_neg hs0 hs1
  have hlog2 : Real.log (1 - Real.sigmoid η) < 0 := Real.log_neg (sub_pos.mpr hs1) (by linarith)
  rw [bernoulliNLL_def]
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp only [neg_zero, zero_mul, sub_zero, one_mul, zero_sub, neg_pos]
    exact hlog2
  · have hterm1 : 0 < -y * Real.log (Real.sigmoid η) := by nlinarith
    have hterm2 : 0 ≤ -(1 - y) * Real.log (1 - Real.sigmoid η) := by nlinarith [hy.2]
    linarith

/-- For every response `y ∈ Set.Icc 0 1` and every real log-odds `η`, `0 ≤ bernoulliNLL y η`. -/
theorem bernoulliNLL_nonneg {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) :
    0 ≤ bernoulliNLL y η :=
  (bernoulliNLL_pos hy η).le

/-- For every `y : ℝ`, `bernoulliNLL y` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_bernoulliNLL (y : ℝ) : Continuous (bernoulliNLL y) := by
  have heq : bernoulliNLL y = fun η ↦ -y * η + Real.log (1 + Real.exp η) :=
    funext (bernoulliNLL_eq_neg_mul_add_log_one_add_exp y)
  rw [heq]
  refine (continuous_const.mul continuous_id).add ?_
  exact (continuous_const.add Real.continuous_exp).log fun η ↦
    (by positivity : 0 < 1 + Real.exp η).ne'

/-- First derivative of `bernoulliNLL y`: `d/dη bernoulliNLL y η = Real.sigmoid η - y`. -/
theorem hasDerivAt_bernoulliNLL (y η : ℝ) :
    HasDerivAt (bernoulliNLL y) (Real.sigmoid η - y) η := by
  have heq : bernoulliNLL y = fun t ↦ -y * t + Real.log (1 + Real.exp t) :=
    funext (bernoulliNLL_eq_neg_mul_add_log_one_add_exp y)
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ -y * t) (-y) η := by
    simpa only [mul_one] using (hasDerivAt_id' η).const_mul (-y)
  have h := hlin.add (Real.hasDerivAt_log_one_add_exp η)
  rwa [neg_add_eq_sub] at h

/-- Closed-form derivative `deriv (bernoulliNLL y) = fun η ↦ Real.sigmoid η - y`. -/
theorem deriv_bernoulliNLL (y : ℝ) : deriv (bernoulliNLL y) = fun η ↦ Real.sigmoid η - y :=
  funext fun η ↦ (hasDerivAt_bernoulliNLL y η).deriv

/-- Second derivative of `bernoulliNLL y`:
`d/dη (deriv (bernoulliNLL y)) η = Real.sigmoid η * (1 - Real.sigmoid η)`. -/
theorem hasDerivAt_deriv_bernoulliNLL (y η : ℝ) :
    HasDerivAt (deriv (bernoulliNLL y)) (Real.sigmoid η * (1 - Real.sigmoid η)) η := by
  rw [deriv_bernoulliNLL]
  exact (Real.hasDerivAt_sigmoid η).sub_const y

/-- Global convexity of `bernoulliNLL y` on `ℝ`, obtained directly from
`Finset.convexOn_univ_logSumExp` along the linear embedding `η ↦ ![0, η]`. -/
theorem convexOn_univ_bernoulliNLL (y : ℝ) : ConvexOn ℝ Set.univ (bernoulliNLL y) := by
  let L : ℝ →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![0, LinearMap.id]
  have hL (η : ℝ) : L η = ![0, η] := by
    ext i
    fin_cases i <;> simp [L]
  have hlse :
      ConvexOn ℝ Set.univ (fun η : ℝ ↦ (Finset.univ : Finset (Fin 2)).logSumExp ![0, η]) := by
    have hcomp :=
      (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := Fin 2))).comp_linearMap L
    simpa only [Set.preimage_univ, Function.comp_def, hL] using hcomp
  have hlin : ConvexOn ℝ Set.univ (fun η : ℝ ↦ -y * η) :=
    (LinearMap.mul ℝ ℝ (-y)).convexOn convex_univ
  have heq :
      bernoulliNLL y =
        (fun η : ℝ ↦ -y * η) + (fun η : ℝ ↦ (Finset.univ : Finset (Fin 2)).logSumExp ![0, η]) :=
    funext (bernoulliNLL_eq_neg_mul_add_logSumExp y)
  rw [heq]
  exact hlin.add hlse

/-- Global strict convexity of `bernoulliNLL y` on `ℝ`, since its second derivative
`Real.sigmoid η * (1 - Real.sigmoid η)` is everywhere strictly positive. -/
theorem strictConvexOn_univ_bernoulliNLL (y : ℝ) : StrictConvexOn ℝ Set.univ (bernoulliNLL y) := by
  refine strictConvexOn_univ_of_deriv2_pos (continuous_bernoulliNLL y) fun η ↦ ?_
  change 0 < deriv (deriv (bernoulliNLL y)) η
  rw [(hasDerivAt_deriv_bernoulliNLL y η).deriv]
  exact mul_pos (Real.sigmoid_pos η) (sub_pos.mpr (Real.sigmoid_lt_one η))

/-- Composing `bernoulliNLL y` with any affine functional `θ ↦ f θ + c` on a real vector space
yields a globally convex function. -/
theorem convexOn_univ_bernoulliNLL_comp_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y : ℝ) (f : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ bernoulliNLL y (f θ + c)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have haff : f (a • u + b • v) + c = a • (f u + c) + b • (f v + c) := by
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      a * f u + b * f v + c = a * f u + b * f v + (a + b) * c := by rw [hab, one_mul]
      _ = a * (f u + c) + b * (f v + c) := by ring
  change bernoulliNLL y (f (a • u + b • v) + c) ≤
    a • bernoulliNLL y (f u + c) + b • bernoulliNLL y (f v + c)
  rw [haff]
  exact (convexOn_univ_bernoulliNLL y).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- For any covariate vector `a : E` in a real inner product space, `θ ↦ bernoulliNLL y ⟪a, θ⟫_ℝ`
is globally convex on `E`. -/
theorem convexOn_univ_bernoulliNLL_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : ℝ) (a : E) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ bernoulliNLL y (inner ℝ a θ)) := by
  simpa only [add_zero, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using
    convexOn_univ_bernoulliNLL_comp_affine y (innerSL ℝ a).toLinearMap 0

/-- For every interior target `y ∈ Set.Ioo 0 1`, `η` is a global minimizer of `bernoulliNLL y`
if and only if `η = Real.log (y / (1 - y))`. -/
theorem isMinOn_bernoulliNLL_iff {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ) :
    IsMinOn (bernoulliNLL y) Set.univ η ↔ η = Real.log (y / (1 - y)) := by
  have hsc : StrictConvexOn ℝ Set.univ (bernoulliNLL y) := strictConvexOn_univ_bernoulliNLL y
  have hmin0 : IsMinOn (bernoulliNLL y) Set.univ (Real.log (y / (1 - y))) := by
    intro t _
    have hderiv0 : HasDerivAt (bernoulliNLL y) 0 (Real.log (y / (1 - y))) := by
      simpa only [Real.sigmoid_log_div_one_sub hy.1 hy.2, sub_self] using
        hasDerivAt_bernoulliNLL y (Real.log (y / (1 - y)))
    have htan :=
      (strongConvexOn_zero.mpr hsc.convexOn).add_add_le_of_hasFDerivWithinAt (Set.mem_univ _)
        (Set.mem_univ t) hderiv0.hasFDerivAt.hasFDerivWithinAt
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero, zero_div, zero_mul,
      add_zero] at htan
    exact htan
  constructor
  · intro hmin
    by_contra hne
    have h12 : (0 : ℝ) < 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hstrict :=
      hsc.2 (Set.mem_univ η) (Set.mem_univ (Real.log (y / (1 - y)))) hne h12 h12 hsum
    have hle1 := isMinOn_iff.mp hmin
      ((1 / 2 : ℝ) • η + (1 / 2 : ℝ) • Real.log (y / (1 - y))) (Set.mem_univ _)
    have hle3 := isMinOn_iff.mp hmin0 η (Set.mem_univ η)
    simp only [smul_eq_mul] at hstrict hle1
    linarith
  · rintro rfl
    exact hmin0

/-- For every interior target `y ∈ Set.Ioo 0 1`, `bernoulliNLL y` admits a unique global minimizer
on `ℝ` (namely `Real.log (y / (1 - y))`). -/
theorem existsUnique_isMinOn_bernoulliNLL {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! η : ℝ, IsMinOn (bernoulliNLL y) Set.univ η :=
  ⟨Real.log (y / (1 - y)), (isMinOn_bernoulliNLL_iff hy _).mpr rfl,
    fun _ h ↦ (isMinOn_bernoulliNLL_iff hy _).mp h⟩

end BernoulliNLL

/-! ### Ridge-penalized empirical Bernoulli risk and unique minimizers -/

section RidgeBernoulliRisk

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ridge-penalized empirical Bernoulli negative log-likelihood
`∑ i ∈ s, bernoulliNLL (y i) ⟪a i, θ⟫_ℝ + (ρ / 2) * ‖θ‖ ^ 2` for observations `(y i, a i)` over
`i ∈ s` and regularization parameter `ρ : ℝ`. -/
noncomputable def ridgeSumBernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E) (ρ : ℝ)
    (θ : E) : ℝ :=
  (∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) θ)) + (ρ / 2) * ‖θ‖ ^ 2

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL`. -/
theorem ridgeSumBernoulliNLL_def (s : Finset ι) (y : ι → ℝ) (a : ι → E) (ρ : ℝ) (θ : E) :
    ridgeSumBernoulliNLL s y a ρ θ =
      (∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) θ)) + (ρ / 2) * ‖θ‖ ^ 2 :=
  by rfl

/-- On an empty sample `s = ∅`, `ridgeSumBernoulliNLL` reduces to the quadratic ridge penalty
`(ρ / 2) * ‖θ‖ ^ 2`. -/
@[simp, grind =]
theorem ridgeSumBernoulliNLL_empty (y : ι → ℝ) (a : ι → E) (ρ : ℝ) (θ : E) :
    ridgeSumBernoulliNLL (∅ : Finset ι) y a ρ θ = (ρ / 2) * ‖θ‖ ^ 2 := by
  simp [ridgeSumBernoulliNLL_def]

/-- At the zero parameter vector `θ = 0`, `ridgeSumBernoulliNLL` evaluates to
`s.card * Real.log 2`. -/
@[simp, grind =]
theorem ridgeSumBernoulliNLL_zero (s : Finset ι) (y : ι → ℝ) (a : ι → E) (ρ : ℝ) :
    ridgeSumBernoulliNLL s y a ρ 0 = s.card * Real.log 2 := by
  simp [ridgeSumBernoulliNLL_def]

/-- Whenever `0 ≤ ρ` and every response `y i` for `i ∈ s` lies in `Set.Icc 0 1`,
`ridgeSumBernoulliNLL s y a ρ θ` is nonnegative. -/
theorem ridgeSumBernoulliNLL_nonneg (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) (a : ι → E) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) :
    0 ≤ ridgeSumBernoulliNLL s y a ρ θ := by
  rw [ridgeSumBernoulliNLL_def]
  exact add_nonneg (Finset.sum_nonneg fun i hi ↦ bernoulliNLL_nonneg (hy i hi) _) (by positivity)

/-- `ridgeSumBernoulliNLL s y a ρ` is continuous on `E`. -/
@[fun_prop]
theorem continuous_ridgeSumBernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E) (ρ : ℝ) :
    Continuous (ridgeSumBernoulliNLL s y a ρ) := by
  have hsum : Continuous (fun θ : E ↦ ∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) θ)) := by
    classical
    induction s using Finset.induction with
    | empty =>
      simpa only [Finset.sum_empty] using continuous_const
    | insert i t hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((continuous_bernoulliNLL (y i)).comp (continuous_const.inner continuous_id)).add ih
  have heq :
      ridgeSumBernoulliNLL s y a ρ =
        fun θ ↦ (∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) θ)) + (ρ / 2) * ‖θ‖ ^ 2 :=
    funext (ridgeSumBernoulliNLL_def s y a ρ)
  rw [heq]
  exact hsum.add (continuous_const.mul (continuous_norm.pow 2))

/-- The unpenalized empirical Bernoulli negative log-likelihood
`θ ↦ ∑ i ∈ s, bernoulliNLL (y i) ⟪a i, θ⟫_ℝ` is globally convex on `E`. -/
theorem convexOn_univ_sum_bernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ ∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) θ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (E := E))
  | insert i t hi ih =>
    have heq :
        (fun θ : E ↦ ∑ j ∈ insert i t, bernoulliNLL (y j) (inner ℝ (a j) θ)) =
          (fun θ : E ↦ bernoulliNLL (y i) (inner ℝ (a i) θ)) +
            fun θ : E ↦ ∑ j ∈ t, bernoulliNLL (y j) (inner ℝ (a j) θ) := by
      ext θ
      simp [Finset.sum_insert hi]
    rw [heq]
    exact (convexOn_univ_bernoulliNLL_inner (y i) (a i)).add ih

/-- Global `ρ`-strong convexity of `ridgeSumBernoulliNLL s y a ρ` on any real inner product
space `E` and any real `ρ`. -/
theorem strongConvexOn_univ_ridgeSumBernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E)
    (ρ : ℝ) :
    StrongConvexOn Set.univ ρ (ridgeSumBernoulliNLL s y a ρ) := by
  rw [strongConvexOn_iff_convex]
  simpa only [ridgeSumBernoulliNLL_def, add_sub_cancel_right] using
    convexOn_univ_sum_bernoulliNLL s y a

/-- Global convexity of `ridgeSumBernoulliNLL s y a ρ` whenever `0 ≤ ρ`. -/
theorem convexOn_univ_ridgeSumBernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (ridgeSumBernoulliNLL s y a ρ) :=
  strongConvexOn_zero.mp ((strongConvexOn_univ_ridgeSumBernoulliNLL s y a ρ).mono hρ)

/-- Global strict convexity of `ridgeSumBernoulliNLL s y a ρ` whenever `0 < ρ`. -/
theorem strictConvexOn_univ_ridgeSumBernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    StrictConvexOn ℝ Set.univ (ridgeSumBernoulliNLL s y a ρ) :=
  (strongConvexOn_univ_ridgeSumBernoulliNLL s y a ρ).strictConvexOn hρ

/-- The logistic sigmoid is `(1 / 4)`-Lipschitz on `ℝ`:
`|Real.sigmoid u - Real.sigmoid v| ≤ (1 / 4) * |u - v|`. -/
theorem abs_sigmoid_sub_sigmoid_le (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ (1 / 4 : ℝ) * |u - v| := by
  have hbound : ∀ x : ℝ, ‖deriv Real.sigmoid x‖ ≤ (1 / 4 : ℝ) := fun x ↦ by
    rw [(Real.hasDerivAt_sigmoid x).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ differentiableAt_sigmoid)
      (fun x _ ↦ hbound x) convex_univ (Set.mem_univ v) (Set.mem_univ u)

/-- Global Lipschitz bound for the gradient map of `ridgeSumBernoulliNLL s y a ρ` with modulus
`(1 / 4) * ∑ i ∈ s, ‖a i‖ ^ 2 + |ρ|`. -/
theorem norm_grad_ridgeSumBernoulliNLL_sub_le (s : Finset ι) (y : ι → ℝ) (a : ι → E) (ρ : ℝ)
    (θ₁ θ₂ : E) :
    ‖((∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₁) - y i) • a i) + ρ • θ₁) -
        ((∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₂) - y i) • a i) + ρ • θ₂)‖ ≤
      ((1 / 4 : ℝ) * (∑ i ∈ s, ‖a i‖ ^ 2) + |ρ|) * ‖θ₁ - θ₂‖ := by
  have hsplit :
      ((∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₁) - y i) • a i) + ρ • θ₁) -
          ((∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₂) - y i) • a i) + ρ • θ₂) =
        (∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₁) - Real.sigmoid (inner ℝ (a i) θ₂)) • a i) +
          ρ • (θ₁ - θ₂) := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, smul_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]
    congr 1
    ring
  rw [hsplit]
  have hsum :
      ‖∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₁) - Real.sigmoid (inner ℝ (a i) θ₂)) • a i‖ ≤
        ((1 / 4 : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2) * ‖θ₁ - θ₂‖ := by
    calc
      ‖∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₁) - Real.sigmoid (inner ℝ (a i) θ₂)) • a i‖
        ≤ ∑ i ∈ s, ‖(Real.sigmoid (inner ℝ (a i) θ₁) - Real.sigmoid (inner ℝ (a i) θ₂)) • a i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ s, (1 / 4 : ℝ) * ‖a i‖ ^ 2 * ‖θ₁ - θ₂‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hlip := abs_sigmoid_sub_sigmoid_le (inner ℝ (a i) θ₁) (inner ℝ (a i) θ₂)
          have hcs : |inner ℝ (a i) θ₁ - inner ℝ (a i) θ₂| ≤ ‖a i‖ * ‖θ₁ - θ₂‖ := by
            rw [← inner_sub_right (𝕜 := ℝ)]
            simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (a i) (θ₁ - θ₂)
          calc
            |Real.sigmoid (inner ℝ (a i) θ₁) - Real.sigmoid (inner ℝ (a i) θ₂)| * ‖a i‖
              ≤ ((1 / 4 : ℝ) * |inner ℝ (a i) θ₁ - inner ℝ (a i) θ₂|) * ‖a i‖ :=
                mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
            _ ≤ ((1 / 4 : ℝ) * (‖a i‖ * ‖θ₁ - θ₂‖)) * ‖a i‖ := by
                gcongr
            _ = (1 / 4 : ℝ) * ‖a i‖ ^ 2 * ‖θ₁ - θ₂‖ := by ring
      _ = ((1 / 4 : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2) * ‖θ₁ - θ₂‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc
    ‖(∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₁) - Real.sigmoid (inner ℝ (a i) θ₂)) • a i) +
        ρ • (θ₁ - θ₂)‖
      ≤ ‖∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ₁) - Real.sigmoid (inner ℝ (a i) θ₂)) • a i‖ +
          ‖ρ • (θ₁ - θ₂)‖ := norm_add_le _ _
    _ ≤ ((1 / 4 : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2) * ‖θ₁ - θ₂‖ + |ρ| * ‖θ₁ - θ₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
    _ = ((1 / 4 : ℝ) * (∑ i ∈ s, ‖a i‖ ^ 2) + |ρ|) * ‖θ₁ - θ₂‖ := by ring

/-- Unique constrained minimizer of `ridgeSumBernoulliNLL s y a ρ` on any nonempty compact convex
subset `K` of a real inner product space when `0 < ρ`. -/
theorem existsUnique_isMinOn_ridgeSumBernoulliNLL {K : Set E} (hne : K.Nonempty)
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (s : Finset ι) (y : ι → ℝ) (a : ι → E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃! θStar, θStar ∈ K ∧ IsMinOn (ridgeSumBernoulliNLL s y a ρ) K θStar :=
  GameTheory.existsUnique_isMinOn_of_compact_strictConvexOn hne hcomp
    (continuous_ridgeSumBernoulliNLL s y a ρ).continuousOn
    ((strictConvexOn_univ_ridgeSumBernoulliNLL s y a hρ).subset (Set.subset_univ K) hconv)

section CompleteHilbert

variable [CompleteSpace E]

private lemma hasGradientAt_add_fun {f g : E → ℝ} {f' g' θ : E}
    (hf : HasGradientAt f f' θ) (hg : HasGradientAt g g' θ) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add]
  exact hf.add hg

private lemma hasGradientAt_const_mul_fun {f : E → ℝ} {f' θ : E} (c : ℝ)
    (hf : HasGradientAt f f' θ) :
    HasGradientAt (fun v ↦ c * f v) (c • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  rw [map_smul]
  exact hf.const_smul c

private lemma hasGradientAt_inner_right (a θ : E) :
    HasGradientAt (fun v : E ↦ inner ℝ a v) a θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (innerSL ℝ a) (innerSL ℝ a) θ := (innerSL ℝ a).hasFDerivAt
  refine hlin.congr_fderiv ?_
  ext v
  simp

private lemma hasGradientAt_sum_bernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E) (θ : E) :
    HasGradientAt (fun v : E ↦ ∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) v))
      (∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ) - y i) • a i) θ := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Finset.sum_empty, map_zero] using hasFDerivAt_const (0 : ℝ) θ
  | insert i t hi ih =>
    have hterm :
        HasGradientAt (fun v : E ↦ bernoulliNLL (y i) (inner ℝ (a i) v))
          ((Real.sigmoid (inner ℝ (a i) θ) - y i) • a i) θ :=
      (hasDerivAt_bernoulliNLL (y i) (inner ℝ (a i) θ)).comp_hasGradientAt
        (hasGradientAt_inner_right (a i) θ)
    simpa only [Finset.sum_insert hi] using hasGradientAt_add_fun hterm ih

/-- Exact Hilbert-space gradient of `ridgeSumBernoulliNLL s y a ρ` at `θ`:
`∇ (ridgeSumBernoulliNLL s y a ρ) θ = (∑ i ∈ s, (Real.sigmoid ⟪a i, θ⟫_ℝ - y i) • a i) + ρ • θ`.
-/
theorem hasGradientAt_ridgeSumBernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E) (ρ : ℝ)
    (θ : E) :
    HasGradientAt (ridgeSumBernoulliNLL s y a ρ)
      ((∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ) - y i) • a i) + ρ • θ) θ := by
  have hnorm : HasGradientAt (fun v : E ↦ (ρ / 2) * ‖v‖ ^ 2) (ρ • θ) θ := by
    have h0 := hasGradientAt_const_mul_fun (ρ / 2) (TauCeti.hasGradientAt_norm_sq_sub (0 : E) θ)
    have hfun : (fun v : E ↦ (ρ / 2) * ‖v - (0 : E)‖ ^ 2) = fun v : E ↦ (ρ / 2) * ‖v‖ ^ 2 := by
      ext v
      simp
    have hvec : (ρ / 2) • (2 : ℝ) • (θ - (0 : E)) = ρ • θ := by
      rw [sub_zero, smul_smul]
      congr 1
      ring
    rwa [hfun, hvec] at h0
  have heq :
      ridgeSumBernoulliNLL s y a ρ =
        fun v ↦ (∑ i ∈ s, bernoulliNLL (y i) (inner ℝ (a i) v)) + (ρ / 2) * ‖v‖ ^ 2 :=
    funext (ridgeSumBernoulliNLL_def s y a ρ)
  rw [heq]
  exact hasGradientAt_add_fun (hasGradientAt_sum_bernoulliNLL s y a θ) hnorm

/-- Unique constrained minimizer of `ridgeSumBernoulliNLL s y a ρ` on any nonempty complete convex
subset `K` of a real Hilbert space when `0 < ρ`. -/
theorem existsUnique_isMinOn_ridgeSumBernoulliNLL_of_isComplete {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (s : Finset ι) (y : ι → ℝ) (a : ι → E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃! θStar, θStar ∈ K ∧ IsMinOn (ridgeSumBernoulliNLL s y a ρ) K θStar := by
  have hstrong : StrongConvexOn K ρ (ridgeSumBernoulliNLL s y a ρ) := by
    refine ⟨hconv, fun u _ v _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
    exact (strongConvexOn_univ_ridgeSumBernoulliNLL s y a ρ).2
      (Set.mem_univ u) (Set.mem_univ v) ht₁ ht₂ hsum
  exact GameTheory.existsUnique_isMinOn_of_complete_strongConvexOn hne hcomp hρ hstrong
    (fun θ _ ↦ hasGradientAt_ridgeSumBernoulliNLL s y a ρ θ)
    (fun θ₁ _ θ₂ _ ↦ norm_grad_ridgeSumBernoulliNLL_sub_le s y a ρ θ₁ θ₂)

/-- Unique unconstrained global minimizer of `ridgeSumBernoulliNLL s y a ρ` on any real Hilbert
space `E` when `0 < ρ`. -/
theorem existsUnique_isMinOn_univ_ridgeSumBernoulliNLL (s : Finset ι) (y : ι → ℝ) (a : ι → E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! θStar : E, IsMinOn (ridgeSumBernoulliNLL s y a ρ) Set.univ θStar := by
  obtain ⟨θStar, ⟨_, hmin⟩, huniq⟩ :=
    existsUnique_isMinOn_ridgeSumBernoulliNLL_of_isComplete (K := Set.univ)
      Set.univ_nonempty isComplete_univ convex_univ s y a hρ
  exact ⟨θStar, hmin, fun θ hθ ↦ huniq θ ⟨Set.mem_univ θ, hθ⟩⟩

/-- First-order stationarity characterization: in a real Hilbert space with `0 ≤ ρ`, `θ` is a
global minimizer of `ridgeSumBernoulliNLL s y a ρ` if and only if its gradient vanishes at `θ`. -/
theorem isMinOn_univ_ridgeSumBernoulliNLL_iff (s : Finset ι) (y : ι → ℝ) (a : ι → E) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (θ : E) :
    IsMinOn (ridgeSumBernoulliNLL s y a ρ) Set.univ θ ↔
      (∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) θ) - y i) • a i) + ρ • θ = 0 := by
  let grad : E → E := fun v ↦ (∑ i ∈ s, (Real.sigmoid (inner ℝ (a i) v) - y i) • a i) + ρ • v
  rw [GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn (g := grad)
    (convexOn_univ_ridgeSumBernoulliNLL s y a hρ) (Set.mem_univ θ)
    (hasGradientAt_ridgeSumBernoulliNLL s y a ρ θ),
    GameTheory.isVariationalInequalitySol_iff]
  change (θ ∈ Set.univ ∧ ∀ z ∈ Set.univ, 0 ≤ inner ℝ (grad θ) (z - θ)) ↔ grad θ = 0
  constructor
  · rintro ⟨_, hvi⟩
    have hneg : 0 ≤ inner ℝ (grad θ) (-(grad θ)) := by
      simpa only [sub_sub_cancel_left] using hvi (θ - grad θ) (Set.mem_univ _)
    rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
    have hnorm0 : ‖grad θ‖ ^ 2 = 0 := le_antisymm hneg (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro hg
    refine ⟨Set.mem_univ θ, fun z _ ↦ ?_⟩
    rw [hg, inner_zero_left]

end CompleteHilbert

end RidgeBernoulliRisk

/-! ### Coordinate box constraints on `EuclideanSpace ℝ ι` -/

section BoxConstraints

variable {ι : Type*}

/-- Coordinate box constraint set `{θ | ∀ i, l i ≤ θ i ∧ θ i ≤ u i}` in `EuclideanSpace ℝ ι`. -/
def ridgeBoxSet (l u : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {θ | ∀ i, l i ≤ θ i ∧ θ i ≤ u i}

/-- Definitional equality for `PaperLib.ProbabilityTheory.ridgeBoxSet`. -/
theorem ridgeBoxSet_def (l u : ι → ℝ) :
    ridgeBoxSet l u = {θ | ∀ i, l i ≤ θ i ∧ θ i ≤ u i} :=
  by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.ridgeBoxSet`. -/
theorem mem_ridgeBoxSet_iff {l u : ι → ℝ} {θ : EuclideanSpace ℝ ι} :
    θ ∈ ridgeBoxSet l u ↔ ∀ i, l i ≤ θ i ∧ θ i ≤ u i :=
  Iff.rfl

/-- `ridgeBoxSet l u` is nonempty if and only if `l i ≤ u i` for every coordinate `i`. -/
theorem ridgeBoxSet_nonempty_iff (l u : ι → ℝ) :
    (ridgeBoxSet l u).Nonempty ↔ ∀ i, l i ≤ u i := by
  constructor
  · rintro ⟨θ, hθ⟩ i
    exact (hθ i).1.trans (hθ i).2
  · intro hlu
    exact ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, hlu i⟩⟩

/-- Every coordinate box `ridgeBoxSet l u` is convex over `ℝ`. -/
theorem convex_ridgeBoxSet (l u : ι → ℝ) : Convex ℝ (ridgeBoxSet l u) := by
  intro x hx y hy a b ha hb hab i
  have h1 : l i ≤ a * x i + b * y i := by
    calc
      l i = a * l i + b * l i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha)
          (mul_le_mul_of_nonneg_left (hy i).1 hb)
  have h2 : a * x i + b * y i ≤ u i := by
    calc
      a * x i + b * y i ≤ a * u i + b * u i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
          (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = u i := by rw [← add_mul, hab, one_mul]
  exact ⟨h1, h2⟩

/-- Every coordinate box `ridgeBoxSet l u` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_ridgeBoxSet (l u : ι → ℝ) : IsCompact (ridgeBoxSet l u) := by
  have himg :
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ''
          Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)) =
        ridgeBoxSet l u := by
    ext θ
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const,
      mem_ridgeBoxSet_iff]
    exact ⟨fun ⟨_, hf, hft⟩ i ↦ hft ▸ hf i, fun hθ ↦ ⟨WithLp.ofLp θ, hθ, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi fun i ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))

/-- Unique box-constrained ridge logistic estimator in `EuclideanSpace ℝ ι`: whenever `l ≤ u`
coordinatewise and `0 < ρ`, `ridgeSumBernoulliNLL` admits a unique minimizer on
`ridgeBoxSet l u`. -/
theorem existsUnique_isMinOn_ridgeSumBernoulliNLL_ridgeBoxSet {κ : Type*} [Fintype ι]
    {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (s : Finset κ) (y : κ → ℝ)
    (a : κ → EuclideanSpace ℝ ι) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! θStar, θStar ∈ ridgeBoxSet l u ∧
      IsMinOn (ridgeSumBernoulliNLL s y a ρ) (ridgeBoxSet l u) θStar :=
  existsUnique_isMinOn_ridgeSumBernoulliNLL ((ridgeBoxSet_nonempty_iff l u).mpr hlu)
    (isCompact_ridgeBoxSet l u) (convex_ridgeBoxSet l u) s y a hρ

end BoxConstraints

/-! ### Evaluation examples and sharpness counterexamples -/

section Witnesses

/-- Evaluation of `bernoulliNLL (1 / 2)` at `0`: `bernoulliNLL (1 / 2) 0 = Real.log 2`. -/
theorem bernoulliNLL_half_zero : bernoulliNLL (1 / 2) 0 = Real.log 2 :=
  bernoulliNLL_zero_right (1 / 2)

/-- Strict positivity of `bernoulliNLL (1 / 2)` at `0`. -/
theorem zero_lt_bernoulliNLL_half_zero : 0 < bernoulliNLL (1 / 2) 0 := by
  rw [bernoulliNLL_half_zero]
  exact Real.log_pos (by norm_num)

/-- `η = 0` is a global minimizer of `bernoulliNLL (1 / 2)` over `ℝ`. -/
theorem isMinOn_bernoulliNLL_half_zero : IsMinOn (bernoulliNLL (1 / 2)) Set.univ 0 :=
  (isMinOn_bernoulliNLL_iff (by norm_num) 0).mpr (by norm_num)

/-- `bernoulliNLL (1 / 2)` admits a unique global minimizer on `ℝ`. -/
theorem existsUnique_isMinOn_bernoulliNLL_half :
    ∃! η : ℝ, IsMinOn (bernoulliNLL (1 / 2)) Set.univ η :=
  existsUnique_isMinOn_bernoulliNLL (by norm_num)

/-- The origin belongs to the unit coordinate box `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem zero_mem_ridgeBoxSet_neg_one_one :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ ridgeBoxSet (fun _ : Fin 2 ↦ -1) (fun _ : Fin 2 ↦ 1) :=
  fun _ ↦ by norm_num

/-- `(2, 0)` does not belong to the unit coordinate box `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`.
-/
theorem not_mem_ridgeBoxSet_neg_one_one :
    (WithLp.toLp 2 ![2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∉
      ridgeBoxSet (fun _ : Fin 2 ↦ -1) (fun _ : Fin 2 ↦ 1) := fun h ↦ by
  have h0 := (h 0).2
  norm_num at h0

private lemma ridgeSumBernoulliNLL_rankDeficient_eval (θ : EuclideanSpace ℝ (Fin 2)) :
    ridgeSumBernoulliNLL (Finset.univ : Finset (Fin 1)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) 0 θ =
      bernoulliNLL (1 / 2) (θ 0) := by
  rw [ridgeSumBernoulliNLL_def, Fin.sum_univ_one, zero_div, zero_mul, add_zero, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp

private lemma e2_mem_ridgeBoxSet_neg_one_one :
    (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      ridgeBoxSet (fun _ : Fin 2 ↦ -1) (fun _ : Fin 2 ↦ 1) := fun i ↦ by
  fin_cases i <;> norm_num

/-- Sharpness of `0 < ρ` for strict convexity: at `ρ = 0`, even with a nonempty sample and a
nonzero covariate `(1, 0) ∈ EuclideanSpace ℝ (Fin 2)`, `ridgeSumBernoulliNLL` is not strictly
convex on the unit box `[-1, 1]^2`. -/
theorem not_strictConvexOn_ridgeSumBernoulliNLL_zero :
    ¬ StrictConvexOn ℝ (ridgeBoxSet (fun _ : Fin 2 ↦ -1) (fun _ : Fin 2 ↦ 1))
        (ridgeSumBernoulliNLL (Finset.univ : Finset (Fin 1)) (fun _ ↦ (1 / 2 : ℝ))
          (fun _ ↦ (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) 0) := by
  intro hsc
  let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hne : θ₀ ≠ θ₁ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [θ₀, θ₁] at h1
  have hstrict := hsc.2 zero_mem_ridgeBoxSet_neg_one_one e2_mem_ridgeBoxSet_neg_one_one hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [ridgeSumBernoulliNLL_rankDeficient_eval, ridgeSumBernoulliNLL_rankDeficient_eval,
    ridgeSumBernoulliNLL_rankDeficient_eval] at hstrict
  have hmid0 : ((1 / 2 : ℝ) • θ₀ + (1 / 2 : ℝ) • θ₁) 0 = 0 := by simp [θ₀, θ₁]
  rw [hmid0, show θ₀ 0 = 0 from rfl, show θ₁ 0 = 0 from rfl] at hstrict
  simp only [bernoulliNLL_zero_right, smul_eq_mul] at hstrict
  linarith

/-- Sharpness of `0 < ρ` for minimizer uniqueness: at `ρ = 0`, even with a nonempty sample and a
nonzero covariate `(1, 0) ∈ EuclideanSpace ℝ (Fin 2)`, `ridgeSumBernoulliNLL` admits distinct
minimizers `(0, 0)` and `(0, 1)` on the compact convex box `[-1, 1]^2`. -/
theorem not_existsUnique_isMinOn_ridgeSumBernoulliNLL_zero :
    ¬ ∃! θStar, θStar ∈ ridgeBoxSet (fun _ : Fin 2 ↦ -1) (fun _ : Fin 2 ↦ 1) ∧
        IsMinOn
          (ridgeSumBernoulliNLL (Finset.univ : Finset (Fin 1)) (fun _ ↦ (1 / 2 : ℝ))
            (fun _ ↦ (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) 0)
          (ridgeBoxSet (fun _ : Fin 2 ↦ -1) (fun _ : Fin 2 ↦ 1)) θStar := by
  rintro ⟨θStar, _, huniq⟩
  let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hmin_of (θ : EuclideanSpace ℝ (Fin 2)) (h0 : θ 0 = 0) :
      IsMinOn
        (ridgeSumBernoulliNLL (Finset.univ : Finset (Fin 1)) (fun _ ↦ (1 / 2 : ℝ))
          (fun _ ↦ (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) 0)
        (ridgeBoxSet (fun _ : Fin 2 ↦ -1) (fun _ : Fin 2 ↦ 1)) θ := fun v _ ↦ by
    simp only [Set.mem_ofPred_eq, ridgeSumBernoulliNLL_rankDeficient_eval, h0]
    exact isMinOn_bernoulliNLL_half_zero (Set.mem_univ _)
  have heq₀ : θ₀ = θStar := huniq θ₀ ⟨zero_mem_ridgeBoxSet_neg_one_one, hmin_of θ₀ rfl⟩
  have heq₁ : θ₁ = θStar := huniq θ₁ ⟨e2_mem_ridgeBoxSet_neg_one_one, hmin_of θ₁ rfl⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (heq₀.trans heq₁.symm)
  norm_num [θ₀, θ₁] at h1

end Witnesses

end PaperLib.ProbabilityTheory
