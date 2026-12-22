module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Multiple Ordinary Least Squares, Normal Equations, and Two-Predictor Cramer's Rule

Finite-dimensional multivariate ordinary least squares (OLS) for a real design matrix
`X : Matrix ι κ ℝ` and response vector `y : ι → ℝ` over arbitrary finite observation and predictor
index types `[Fintype ι]` and `[Fintype κ]`. Using Mathlib's nonsingular matrix inverse
(`(gramMatrix X)⁻¹`), the multivariate least-squares estimator remains totalized for every design
matrix, while positive definiteness and invertibility of `gramMatrix X = Xᵀ * X` correspond
exact-equivalence-wise to full column rank (`Function.Injective X.mulVec`).

## Main declarations

- `ProbabilityTheory.olsObjective`, `ProbabilityTheory.gramMatrix`,
  `ProbabilityTheory.multipleOlsEstimate`, `ProbabilityTheory.multipleOlsResidual`: multivariate
  sum-of-squared-errors objective, Gram matrix `Xᵀ * X`, closed-form OLS estimator
  `(gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)`, and residual vector, with `_def`, `_apply`,
  `olsObjective_nonneg`, and `gramMatrix_isSymm` APIs.
- `ProbabilityTheory.dotProduct_gramMatrix_mulVec`,
  `ProbabilityTheory.dotProduct_gramMatrix_mulVec_nonneg`,
  `ProbabilityTheory.gramMatrix_posSemidef`, `ProbabilityTheory.gramMatrix_mulVec_eq_zero_iff`,
  `ProbabilityTheory.isUnit_det_gramMatrix_iff_injective`,
  `ProbabilityTheory.posDef_gramMatrix_iff_injective`: Gram quadratic-form identity, positive
  semidefiniteness, kernel coincidence `ker(Xᵀ X) = ker X`, and equivalence between Gram
  determinant invertibility / positive definiteness and injectivity of `X.mulVec`.
- `ProbabilityTheory.olsObjective_eq_add_of_normalEq`,
  `ProbabilityTheory.isMinOn_olsObjective_iff_normalEq`,
  `ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate`,
  `ProbabilityTheory.transpose_mulVec_multipleOlsResidual`,
  `ProbabilityTheory.olsObjective_multipleOlsEstimate_le`,
  `ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate`,
  `ProbabilityTheory.sum_sq_eq_sum_sq_fitted_add_olsObjective`: quadratic excess decomposition,
  unconditional variational equivalence between global optimality (`IsMinOn ... Set.univ`) and the
  normal equations, full-rank residual orthogonality, strict minimizer uniqueness, and the
  Pythagorean norm decomposition.
- `ProbabilityTheory.multipleOlsEstimate_mulVec`, `ProbabilityTheory.multipleOlsEstimate_add`,
  `ProbabilityTheory.multipleOlsEstimate_smul`,
  `ProbabilityTheory.multipleOlsEstimate_mulVec_add`,
  `ProbabilityTheory.multipleOlsEstimate_mul_diagonal`: exact noiseless recovery, response
  linearity, linear-noise decomposition, and column-rescaling equivariance.
- `ProbabilityTheory.gramDetTwo`, `ProbabilityTheory.olsTwoEstimate₁`,
  `ProbabilityTheory.olsTwoEstimate₂`, `ProbabilityTheory.designMatrixTwo`,
  `ProbabilityTheory.det_gramMatrix_designMatrixTwo`, `ProbabilityTheory.gramDetTwo_nonneg`,
  `ProbabilityTheory.gramDetTwo_pos_iff`,
  `ProbabilityTheory.multipleOlsEstimate_designMatrixTwo_zero`,
  `ProbabilityTheory.multipleOlsEstimate_designMatrixTwo_one`: explicit two-predictor (`Fin 2`)
  Cramer's rule formulas, Cauchy--Schwarz determinant nonnegativity, linear-independence positivity
  criterion, and coordinatewise agreement with `multipleOlsEstimate`.
- `ProbabilityTheory.multipleOls_fin_three_two_full_rank_witness`,
  `ProbabilityTheory.multipleOls_fin_two_rank_deficient_nonunique`: concrete `[Nontrivial]`
  full-rank exact-recovery and rank-deficient non-uniqueness witnesses.

## References

* Leonardo Cella, Ryan Martin, *Validity, consonant plausibility measures, and conformal
  prediction*, arXiv:2001.09225 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace ProbabilityTheory

/-! ### Multivariate OLS Definitions and Basic API -/

section GramMatrixDefs

variable {ι κ : Type*} [Fintype ι]

/-- The Gram matrix $X^{\mathsf{T}} X \in \mathbb{R}^{\kappa \times \kappa}$ of a design matrix
`X : Matrix ι κ ℝ`. -/
def gramMatrix (X : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Xᵀ * X

lemma gramMatrix_def (X : Matrix ι κ ℝ) :
    gramMatrix X = Xᵀ * X := rfl

@[simp, grind =]
lemma gramMatrix_apply (X : Matrix ι κ ℝ) (j k : κ) :
    gramMatrix X j k = ∑ i : ι, X i j * X i k := by
  simp [gramMatrix_def, Matrix.mul_apply]

/-- The Gram matrix `gramMatrix X = Xᵀ * X` is symmetric. -/
lemma gramMatrix_isSymm (X : Matrix ι κ ℝ) :
    (gramMatrix X).IsSymm := by
  rw [Matrix.IsSymm, gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

@[simp, grind =]
lemma gramMatrix_transpose (X : Matrix ι κ ℝ) :
    (gramMatrix X)ᵀ = gramMatrix X :=
  gramMatrix_isSymm X

end GramMatrixDefs

section MultipleOLSDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multivariate ordinary least-squares sum-of-squared-errors objective
$\sum_{i \in \iota} (y_i - (X \beta)_i)^2$ for design matrix `X : Matrix ι κ ℝ`, response
`y : ι → ℝ`, and parameter vector `β : κ → ℝ`. -/
def olsObjective (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i : ι, (y i - (X *ᵥ β) i) ^ 2

lemma olsObjective_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    olsObjective X y β = ∑ i : ι, (y i - (X *ᵥ β) i) ^ 2 := rfl

@[simp, grind =]
lemma olsObjective_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    olsObjective X y β = ∑ i : ι, (y i - (X *ᵥ β) i) ^ 2 := rfl

/-- The OLS sum-of-squared-errors objective is unconditionally nonnegative. -/
lemma olsObjective_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    0 ≤ olsObjective X y β :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i - (X *ᵥ β) i)

section EstimatorDefs

variable [DecidableEq κ]

/-- Closed-form multivariate OLS parameter estimator
$\hat{\beta}(X, y) = (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} y$, totalized via Mathlib's
nonsingular matrix inverse on `Matrix κ κ ℝ`. -/
noncomputable def multipleOlsEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ :=
  (gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

lemma multipleOlsEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsEstimate X y = (gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y) := rfl

@[simp, grind =]
lemma multipleOlsEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    multipleOlsEstimate X y j = ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) j := rfl

/-- Multivariate OLS residual vector $\hat{e}(X, y)_i = y_i - (X \hat{\beta}(X, y))_i$. -/
noncomputable def multipleOlsResidual (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  y i - (X *ᵥ multipleOlsEstimate X y) i

lemma multipleOlsResidual_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsResidual X y = fun i ↦ y i - (X *ᵥ multipleOlsEstimate X y) i := rfl

@[simp, grind =]
lemma multipleOlsResidual_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) :
    multipleOlsResidual X y i = y i - (X *ᵥ multipleOlsEstimate X y) i := rfl

lemma olsObjective_multipleOlsEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsObjective X y (multipleOlsEstimate X y) = ∑ i : ι, multipleOlsResidual X y i ^ 2 :=
  rfl

end EstimatorDefs

end MultipleOLSDefs

/-! ### Gram Matrix Positive Semidefiniteness and Full-Column-Rank Equivalence -/

section GramMatrixPosSemidef

variable {ι κ : Type*} [Fintype ι]

/-- The Gram matrix `gramMatrix X` is positive semidefinite for every design matrix `X`. -/
theorem gramMatrix_posSemidef [Finite κ] (X : Matrix ι κ ℝ) :
    (gramMatrix X).PosSemidef := by
  simpa [gramMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self X

end GramMatrixPosSemidef

section GramMatrixProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The quadratic form of `gramMatrix X` equals the sum of squares of `X *ᵥ v`:
$v^{\mathsf{T}} (X^{\mathsf{T}} X v) = \sum_{i \in \iota} (X v)_i^2$. -/
theorem dotProduct_gramMatrix_mulVec (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (gramMatrix X *ᵥ v) = ∑ i : ι, (X *ᵥ v) i ^ 2 := by
  rw [gramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- Nonnegativity of the Gram quadratic form $0 \le v^{\mathsf{T}} (X^{\mathsf{T}} X v)$. -/
theorem dotProduct_gramMatrix_mulVec_nonneg (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    0 ≤ v ⬝ᵥ (gramMatrix X *ᵥ v) := by
  rw [dotProduct_gramMatrix_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private lemma sum_sq_eq_zero_iff_eq_zero (u : ι → ℝ) :
    (∑ i : ι, u i ^ 2) = 0 ↔ u = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (u i))]
  simp [funext_iff]

/-- Kernel coincidence: `gramMatrix X *ᵥ v = 0` holds if and only if `X *ᵥ v = 0`. -/
theorem gramMatrix_mulVec_eq_zero_iff (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    gramMatrix X *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [gramMatrix_def, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hdot : v ⬝ᵥ (gramMatrix X *ᵥ v) = 0 := by simp [h]
  rw [dotProduct_gramMatrix_mulVec, sum_sq_eq_zero_iff_eq_zero] at hdot
  exact hdot

/-- `gramMatrix X` has invertible determinant if and only if `X.mulVec` is injective (full column
rank). -/
theorem isUnit_det_gramMatrix_iff_injective [DecidableEq κ] (X : Matrix ι κ ℝ) :
    IsUnit (gramMatrix X).det ↔ Function.Injective X.mulVec := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun hinj u v huv ↦ hinj ?_, fun hinj u v huv ↦ hinj ?_⟩
  · rw [gramMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  · have hsub : gramMatrix X *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hx : X *ᵥ (u - v) = 0 := (gramMatrix_mulVec_eq_zero_iff X (u - v)).mp hsub
    rwa [Matrix.mulVec_sub, sub_eq_zero] at hx

/-- `gramMatrix X` is positive definite if and only if `X.mulVec` is injective. -/
theorem posDef_gramMatrix_iff_injective (X : Matrix ι κ ℝ) :
    (gramMatrix X).PosDef ↔ Function.Injective X.mulVec := by
  classical
  rw [(gramMatrix_posSemidef X).posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_det_gramMatrix_iff_injective]

end GramMatrixProperties

/-! ### Normal Equations, Pythagorean Decomposition, and Global Optimality -/

section NormalEquationsAndOptimality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma olsObjective_add_perturbation (X : Matrix ι κ ℝ) (y : ι → ℝ) (β₀ δ : κ → ℝ) :
    olsObjective X y (β₀ + δ) =
      olsObjective X y β₀ + (∑ i : ι, (X *ᵥ δ) i ^ 2) +
        2 * (δ ⬝ᵥ (gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y)) := by
  have hterm : ∀ i : ι,
      (y i - (X *ᵥ (β₀ + δ)) i) ^ 2 =
        (y i - (X *ᵥ β₀) i) ^ 2 + (X *ᵥ δ) i ^ 2 +
          2 * ((X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) := fun i ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply]
    ring
  simp_rw [olsObjective_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  have hcross : (∑ i : ι, (X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) =
      (X *ᵥ δ) ⬝ᵥ (X *ᵥ β₀ - y) := by
    simp [dotProduct, Pi.sub_apply]
  rw [hcross, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, ← gramMatrix_def]

/-- Exact quadratic excess identity around any solution `β₀` of the normal equations
`gramMatrix X *ᵥ β₀ = Xᵀ *ᵥ y`:
$\mathcal{L}(X, y; \beta) = \mathcal{L}(X, y; \beta_0) +
  \sum_{i \in \iota} (X(\beta - \beta_0))_i^2$. -/
theorem olsObjective_eq_add_of_normalEq {X : Matrix ι κ ℝ} {y : ι → ℝ} {β₀ : κ → ℝ}
    (hβ₀ : gramMatrix X *ᵥ β₀ = Xᵀ *ᵥ y) (β : κ → ℝ) :
    olsObjective X y β = olsObjective X y β₀ + ∑ i : ι, (X *ᵥ (β - β₀)) i ^ 2 := by
  have heq : β = β₀ + (β - β₀) := (add_sub_cancel β₀ β).symm
  conv_lhs => rw [heq]
  rw [olsObjective_add_perturbation, hβ₀, sub_self, dotProduct_zero, mul_zero, add_zero]

/-- Variational characterization of unconstrained OLS minimizers: `β₀` minimizes `olsObjective X y`
on `Set.univ` if and only if `β₀` satisfies the normal equations `gramMatrix X *ᵥ β₀ = Xᵀ *ᵥ y`. -/
theorem isMinOn_olsObjective_iff_normalEq (X : Matrix ι κ ℝ) (y : ι → ℝ) (β₀ : κ → ℝ) :
    IsMinOn (olsObjective X y) Set.univ β₀ ↔ gramMatrix X *ᵥ β₀ = Xᵀ *ᵥ y := by
  refine ⟨fun hmin ↦ ?_, fun hnorm β _ ↦ ?_⟩
  · set g : κ → ℝ := gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hgnorm : 0 < ∑ j : κ, g j ^ 2 := by
      by_contra hle
      exact hg_ne ((sum_sq_eq_zero_iff_eq_zero g).mp
        (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (g j))))
    set S : ℝ := ∑ i : ι, (X *ᵥ g) i ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hS1_pos : 0 < S + 1 := by linarith
    set t : ℝ := (∑ j : κ, g j ^ 2) / (S + 1)
    have hstep : olsObjective X y β₀ ≤ olsObjective X y (β₀ + (-t) • g) :=
      hmin (Set.mem_univ _)
    rw [olsObjective_add_perturbation] at hstep
    have hXg : (∑ i : ι, (X *ᵥ ((-t) • g)) i ^ 2) = t ^ 2 * S := by
      have hsq : ∀ i : ι, (X *ᵥ ((-t) • g)) i ^ 2 = t ^ 2 * (X *ᵥ g) i ^ 2 := fun i ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hsq, ← Finset.mul_sum]
      rfl
    have hdg : ((-t) • g) ⬝ᵥ g = -t * ∑ j : κ, g j ^ 2 := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hXg, hdg] at hstep
    have hdiff : 0 ≤ t ^ 2 * S + 2 * (-t * ∑ j : κ, g j ^ 2) := by linarith
    have hcalc : t ^ 2 * S + 2 * (-t * ∑ j : κ, g j ^ 2) =
        -((∑ j : κ, g j ^ 2) ^ 2 * (S + 2)) / (S + 1) ^ 2 := by
      dsimp [t]
      field_simp [hS1_pos.ne']
      ring
    rw [hcalc] at hdiff
    have hneg : -((∑ j : κ, g j ^ 2) ^ 2 * (S + 2)) / (S + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [sq_pos_of_pos hgnorm]
      · positivity
    linarith
  · change olsObjective X y β₀ ≤ olsObjective X y β
    rw [olsObjective_eq_add_of_normalEq hnorm β]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

section FullRankOptimality

variable [DecidableEq κ]

/-- Under invertible Gram determinant, `multipleOlsEstimate X y` satisfies the normal equations
`gramMatrix X *ᵥ multipleOlsEstimate X y = Xᵀ *ᵥ y`. -/
theorem gramMatrix_mulVec_multipleOlsEstimate {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    gramMatrix X *ᵥ multipleOlsEstimate X y = Xᵀ *ᵥ y := by
  rw [multipleOlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hX,
    Matrix.one_mulVec]

/-- Residual orthogonality: when `IsUnit (gramMatrix X).det`, the residual vector is orthogonal to
every column of `X` (`Xᵀ *ᵥ multipleOlsResidual X y = 0`). -/
theorem transpose_mulVec_multipleOlsResidual {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    Xᵀ *ᵥ multipleOlsResidual X y = 0 := by
  have hres : multipleOlsResidual X y = y - X *ᵥ multipleOlsEstimate X y := rfl
  rw [hres, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gramMatrix_def,
    gramMatrix_mulVec_multipleOlsEstimate hX y, sub_self]

/-- Global optimality of `multipleOlsEstimate X y` when `IsUnit (gramMatrix X).det`. -/
theorem olsObjective_multipleOlsEstimate_le {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (β : κ → ℝ) :
    olsObjective X y (multipleOlsEstimate X y) ≤ olsObjective X y β :=
  (isMinOn_olsObjective_iff_normalEq X y (multipleOlsEstimate X y)).mpr
    (gramMatrix_mulVec_multipleOlsEstimate hX y) (Set.mem_univ β)

/-- Strict uniqueness of the global OLS minimizer under full column rank: `β` minimizes
`olsObjective X y` on `Set.univ` if and only if `β = multipleOlsEstimate X y`. -/
theorem isMinOn_olsObjective_iff_eq_multipleOlsEstimate {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (β : κ → ℝ) :
    IsMinOn (olsObjective X y) Set.univ β ↔ β = multipleOlsEstimate X y := by
  rw [isMinOn_olsObjective_iff_normalEq]
  refine ⟨fun hnorm ↦ ?_, fun hβ ↦ hβ ▸ gramMatrix_mulVec_multipleOlsEstimate hX y⟩
  rw [multipleOlsEstimate_def, ← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX,
    Matrix.one_mulVec]

/-- Pythagorean decomposition of the squared Euclidean norm of `y` into fitted norm squared plus
minimum sum of squared residuals:
$\sum_{i \in \iota} y_i^2 =
  \sum_{i \in \iota} (X \hat{\beta})_i^2 + \mathcal{L}(X, y; \hat{\beta})$. -/
theorem sum_sq_eq_sum_sq_fitted_add_olsObjective {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    (∑ i : ι, y i ^ 2) =
      (∑ i : ι, (X *ᵥ multipleOlsEstimate X y) i ^ 2) +
        olsObjective X y (multipleOlsEstimate X y) := by
  set βhat := multipleOlsEstimate X y
  set r := multipleOlsResidual X y
  have hy : ∀ i : ι, y i ^ 2 = (X *ᵥ βhat) i ^ 2 + r i ^ 2 + 2 * ((X *ᵥ βhat) i * r i) :=
    fun i ↦ by
      have hi : y i = (X *ᵥ βhat) i + r i := by simp [r, βhat]
      rw [hi]
      ring
  simp_rw [hy, Finset.sum_add_distrib, ← Finset.mul_sum]
  have horth : (∑ i : ι, (X *ᵥ βhat) i * r i) = 0 := by
    change (X *ᵥ βhat) ⬝ᵥ r = 0
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      transpose_mulVec_multipleOlsResidual hX y, dotProduct_zero]
  rw [horth, mul_zero, add_zero, olsObjective_multipleOlsEstimate]

end FullRankOptimality

end NormalEquationsAndOptimality

/-! ### Exact Recovery, Linearity, and Column-Rescaling Equivariance -/

section RecoveryLinearityEquivariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Additivity of `multipleOlsEstimate X` in the response vector `y`. -/
theorem multipleOlsEstimate_add (X : Matrix ι κ ℝ) (y₁ y₂ : ι → ℝ) :
    multipleOlsEstimate X (y₁ + y₂) = multipleOlsEstimate X y₁ + multipleOlsEstimate X y₂ := by
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def, multipleOlsEstimate_def,
    Matrix.mulVec_add, Matrix.mulVec_add]

/-- Scalar homogeneity of `multipleOlsEstimate X` in the response vector `y`. -/
theorem multipleOlsEstimate_smul (X : Matrix ι κ ℝ) (a : ℝ) (y : ι → ℝ) :
    multipleOlsEstimate X (a • y) = a • multipleOlsEstimate X y := by
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Exact noiseless parameter recovery: when `IsUnit (gramMatrix X).det`,
`multipleOlsEstimate X (X *ᵥ β) = β`. -/
theorem multipleOlsEstimate_mulVec {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (β : κ → ℝ) :
    multipleOlsEstimate X (X *ᵥ β) = β := by
  rw [multipleOlsEstimate_def, Matrix.mulVec_mulVec β Xᵀ X, ← gramMatrix_def,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec]

/-- Linear-noise decomposition: when `IsUnit (gramMatrix X).det`,
`multipleOlsEstimate X (X *ᵥ β + ε) = β + multipleOlsEstimate X ε`. -/
theorem multipleOlsEstimate_mulVec_add {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (β : κ → ℝ) (ε : ι → ℝ) :
    multipleOlsEstimate X (X *ᵥ β + ε) = β + multipleOlsEstimate X ε := by
  rw [multipleOlsEstimate_add, multipleOlsEstimate_mulVec hX β]

private lemma gramMatrix_mul_diagonal (X : Matrix ι κ ℝ) (c : κ → ℝ) :
    gramMatrix (X * Matrix.diagonal c) =
      Matrix.diagonal c * gramMatrix X * Matrix.diagonal c := by
  rw [gramMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᵀ X (Matrix.diagonal c), ← gramMatrix_def, Matrix.mul_assoc]

/-- Rescaling columns of a full-rank design matrix by nonzero scalars `c` preserves invertibility
of the Gram determinant. -/
theorem isUnit_det_gramMatrix_mul_diagonal {X : Matrix ι κ ℝ} {c : κ → ℝ}
    (hc : ∀ j, c j ≠ 0) (hX : IsUnit (gramMatrix X).det) :
    IsUnit (gramMatrix (X * Matrix.diagonal c)).det := by
  have hc_unit : IsUnit (Matrix.diagonal c).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc j
  rw [gramMatrix_mul_diagonal, Matrix.det_mul, Matrix.det_mul]
  exact (hc_unit.mul hX).mul hc_unit

/-- Column-rescaling equivariance of multivariate OLS: rescaling column `j` by `c j ≠ 0` scales the
`j`-th estimated coefficient by `(c j)⁻¹`. -/
theorem multipleOlsEstimate_mul_diagonal {X : Matrix ι κ ℝ} {c : κ → ℝ}
    (hc : ∀ j, c j ≠ 0) (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (j : κ) :
    multipleOlsEstimate (X * Matrix.diagonal c) y j = (c j)⁻¹ * multipleOlsEstimate X y j := by
  have hXD : IsUnit (gramMatrix (X * Matrix.diagonal c)).det :=
    isUnit_det_gramMatrix_mul_diagonal hc hX
  let β_scaled : κ → ℝ := fun k ↦ (c k)⁻¹ * multipleOlsEstimate X y k
  have hfit : (X * Matrix.diagonal c) *ᵥ β_scaled = X *ᵥ multipleOlsEstimate X y := by
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext k
    rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hc k), one_mul]
  have hnorm : gramMatrix (X * Matrix.diagonal c) *ᵥ β_scaled =
      (X * Matrix.diagonal c)ᵀ *ᵥ y := by
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec, hfit, Matrix.transpose_mul,
      Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (multipleOlsEstimate X y) Xᵀ X, ← gramMatrix_def,
      gramMatrix_mulVec_multipleOlsEstimate hX y, Matrix.mulVec_mulVec]
  have heq : β_scaled = multipleOlsEstimate (X * Matrix.diagonal c) y := by
    rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hXD,
      isMinOn_olsObjective_iff_normalEq]
    exact hnorm
  exact (congrFun heq j).symm

/-- Invariance of fitted values `(X * Matrix.diagonal c) *ᵥ multipleOlsEstimate ...` under nonzero
column rescaling. -/
theorem mulVec_multipleOlsEstimate_mul_diagonal {X : Matrix ι κ ℝ} {c : κ → ℝ}
    (hc : ∀ j, c j ≠ 0) (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    (X * Matrix.diagonal c) *ᵥ multipleOlsEstimate (X * Matrix.diagonal c) y =
      X *ᵥ multipleOlsEstimate X y := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext j
  rw [Matrix.mulVec_diagonal, multipleOlsEstimate_mul_diagonal hc hX y j, ← mul_assoc,
    mul_inv_cancel₀ (hc j), one_mul]

/-- Invariance of the OLS residual vector under nonzero column rescaling. -/
theorem multipleOlsResidual_mul_diagonal {X : Matrix ι κ ℝ} {c : κ → ℝ}
    (hc : ∀ j, c j ≠ 0) (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    multipleOlsResidual (X * Matrix.diagonal c) y = multipleOlsResidual X y := by
  ext i
  rw [multipleOlsResidual_apply, multipleOlsResidual_apply,
    mulVec_multipleOlsEstimate_mul_diagonal hc hX y]

end RecoveryLinearityEquivariance

/-! ### Explicit Two-Predictor (`Fin 2`) Closed-Form Cramer's Rule API -/

section DesignMatrixTwoDefs

variable {ι : Type*}

/-- Two-column design matrix `[f₁  f₂] : Matrix ι (Fin 2) ℝ` assembled from predictors
`f₁ f₂ : ι → ℝ`. -/
def designMatrixTwo (f₁ f₂ : ι → ℝ) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (f₁ i) (fun _ ↦ f₂ i) j

lemma designMatrixTwo_def (f₁ f₂ : ι → ℝ) :
    designMatrixTwo f₁ f₂ = Matrix.of fun i j ↦ Fin.cases (f₁ i) (fun _ ↦ f₂ i) j := rfl

@[simp, grind =]
lemma designMatrixTwo_apply_zero (f₁ f₂ : ι → ℝ) (i : ι) :
    designMatrixTwo f₁ f₂ i 0 = f₁ i := rfl

@[simp, grind =]
lemma designMatrixTwo_apply_one (f₁ f₂ : ι → ℝ) (i : ι) :
    designMatrixTwo f₁ f₂ i 1 = f₂ i := rfl

@[simp, grind =]
lemma designMatrixTwo_mulVec (f₁ f₂ : ι → ℝ) (v : Fin 2 → ℝ) (i : ι) :
    (designMatrixTwo f₁ f₂ *ᵥ v) i = v 0 * f₁ i + v 1 * f₂ i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, designMatrixTwo_apply_zero,
    designMatrixTwo_apply_one]
  ring

end DesignMatrixTwoDefs

section TwoPredictorCramer

variable {ι : Type*} [Fintype ι]

/-- Two-predictor Gram determinant
$\Delta(f_1, f_2) = (\sum_i f_1(i)^2)(\sum_i f_2(i)^2) - (\sum_i f_1(i) f_2(i))^2$. -/
def gramDetTwo (f₁ f₂ : ι → ℝ) : ℝ :=
  (∑ i : ι, f₁ i ^ 2) * (∑ i : ι, f₂ i ^ 2) - (∑ i : ι, f₁ i * f₂ i) ^ 2

lemma gramDetTwo_def (f₁ f₂ : ι → ℝ) :
    gramDetTwo f₁ f₂ =
      (∑ i : ι, f₁ i ^ 2) * (∑ i : ι, f₂ i ^ 2) - (∑ i : ι, f₁ i * f₂ i) ^ 2 := rfl

@[simp, grind =]
lemma gramDetTwo_apply (f₁ f₂ : ι → ℝ) :
    gramDetTwo f₁ f₂ =
      (∑ i : ι, f₁ i ^ 2) * (∑ i : ι, f₂ i ^ 2) - (∑ i : ι, f₁ i * f₂ i) ^ 2 := rfl

/-- Closed-form Cramer's rule estimator for the first coordinate in a two-predictor regression. -/
noncomputable def olsTwoEstimate₁ (f₁ f₂ y : ι → ℝ) : ℝ :=
  ((∑ i : ι, f₂ i ^ 2) * (∑ i : ι, f₁ i * y i) -
    (∑ i : ι, f₁ i * f₂ i) * (∑ i : ι, f₂ i * y i)) / gramDetTwo f₁ f₂

lemma olsTwoEstimate₁_def (f₁ f₂ y : ι → ℝ) :
    olsTwoEstimate₁ f₁ f₂ y =
      ((∑ i : ι, f₂ i ^ 2) * (∑ i : ι, f₁ i * y i) -
        (∑ i : ι, f₁ i * f₂ i) * (∑ i : ι, f₂ i * y i)) / gramDetTwo f₁ f₂ := rfl

@[simp, grind =]
lemma olsTwoEstimate₁_apply (f₁ f₂ y : ι → ℝ) :
    olsTwoEstimate₁ f₁ f₂ y =
      ((∑ i : ι, f₂ i ^ 2) * (∑ i : ι, f₁ i * y i) -
        (∑ i : ι, f₁ i * f₂ i) * (∑ i : ι, f₂ i * y i)) / gramDetTwo f₁ f₂ := rfl

/-- Closed-form Cramer's rule estimator for the second coordinate in a two-predictor regression. -/
noncomputable def olsTwoEstimate₂ (f₁ f₂ y : ι → ℝ) : ℝ :=
  ((∑ i : ι, f₁ i ^ 2) * (∑ i : ι, f₂ i * y i) -
    (∑ i : ι, f₁ i * f₂ i) * (∑ i : ι, f₁ i * y i)) / gramDetTwo f₁ f₂

lemma olsTwoEstimate₂_def (f₁ f₂ y : ι → ℝ) :
    olsTwoEstimate₂ f₁ f₂ y =
      ((∑ i : ι, f₁ i ^ 2) * (∑ i : ι, f₂ i * y i) -
        (∑ i : ι, f₁ i * f₂ i) * (∑ i : ι, f₁ i * y i)) / gramDetTwo f₁ f₂ := rfl

@[simp, grind =]
lemma olsTwoEstimate₂_apply (f₁ f₂ y : ι → ℝ) :
    olsTwoEstimate₂ f₁ f₂ y =
      ((∑ i : ι, f₁ i ^ 2) * (∑ i : ι, f₂ i * y i) -
        (∑ i : ι, f₁ i * f₂ i) * (∑ i : ι, f₁ i * y i)) / gramDetTwo f₁ f₂ := rfl

/-- The determinant of `gramMatrix (designMatrixTwo f₁ f₂)` equals `gramDetTwo f₁ f₂`. -/
theorem det_gramMatrix_designMatrixTwo (f₁ f₂ : ι → ℝ) :
    (gramMatrix (designMatrixTwo f₁ f₂)).det = gramDetTwo f₁ f₂ := by
  rw [Matrix.det_fin_two, gramDetTwo_def]
  simp only [gramMatrix_apply, designMatrixTwo_apply_zero, designMatrixTwo_apply_one, sq]
  have hcomm : (∑ i : ι, f₂ i * f₁ i) = ∑ i : ι, f₁ i * f₂ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (f₂ i) (f₁ i)
  rw [hcomm]

/-- Cauchy--Schwarz nonnegativity of the two-predictor Gram determinant: `0 ≤ gramDetTwo f₁ f₂`. -/
theorem gramDetTwo_nonneg (f₁ f₂ : ι → ℝ) :
    0 ≤ gramDetTwo f₁ f₂ := by
  rw [gramDetTwo_def, sub_nonneg]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f₁ f₂

/-- Strict positivity of `gramDetTwo f₁ f₂` is equivalent to linear independence of `f₁` and
`f₂`. -/
theorem gramDetTwo_pos_iff (f₁ f₂ : ι → ℝ) :
    0 < gramDetTwo f₁ f₂ ↔
      ∀ c₁ c₂ : ℝ, (∀ i : ι, c₁ * f₁ i + c₂ * f₂ i = 0) → c₁ = 0 ∧ c₂ = 0 := by
  have hle : 0 ≤ gramDetTwo f₁ f₂ := gramDetTwo_nonneg f₁ f₂
  have hpos_iff_ne : 0 < gramDetTwo f₁ f₂ ↔ gramDetTwo f₁ f₂ ≠ 0 :=
    ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hle h.symm⟩
  rw [hpos_iff_ne, ← isUnit_iff_ne_zero, ← det_gramMatrix_designMatrixTwo,
    isUnit_det_gramMatrix_iff_injective]
  refine ⟨fun hinj c₁ c₂ hc ↦ ?_, fun hind u v huv ↦ ?_⟩
  · have hv : designMatrixTwo f₁ f₂ *ᵥ ![c₁, c₂] = designMatrixTwo f₁ f₂ *ᵥ 0 := by
      ext i
      simpa [designMatrixTwo_mulVec] using hc i
    have heq := hinj hv
    exact ⟨congrFun heq 0, congrFun heq 1⟩
  · have hc : ∀ i : ι, (u 0 - v 0) * f₁ i + (u 1 - v 1) * f₂ i = 0 := fun i ↦ by
      have hi := congrFun huv i
      simp only [designMatrixTwo_mulVec] at hi
      linarith
    obtain ⟨h0, h1⟩ := hind (u 0 - v 0) (u 1 - v 1) hc
    ext j
    fin_cases j
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1

private lemma gramMatrix_designMatrixTwo_mulVec_cramer {f₁ f₂ : ι → ℝ}
    (hdet : 0 < gramDetTwo f₁ f₂) (y : ι → ℝ) :
    gramMatrix (designMatrixTwo f₁ f₂) *ᵥ ![olsTwoEstimate₁ f₁ f₂ y, olsTwoEstimate₂ f₁ f₂ y] =
      (designMatrixTwo f₁ f₂)ᵀ *ᵥ y := by
  have hne : gramDetTwo f₁ f₂ ≠ 0 := hdet.ne'
  have hcomm : (∑ i : ι, f₂ i * f₁ i) = ∑ i : ι, f₁ i * f₂ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (f₂ i) (f₁ i)
  have hsq₁ : (∑ i : ι, f₁ i * f₁ i) = ∑ i : ι, f₁ i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (f₁ i)).symm
  have hsq₂ : (∑ i : ι, f₂ i * f₂ i) = ∑ i : ι, f₂ i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (f₂ i)).symm
  ext j
  fin_cases j
  · change (gramMatrix (designMatrixTwo f₁ f₂) *ᵥ
        ![olsTwoEstimate₁ f₁ f₂ y, olsTwoEstimate₂ f₁ f₂ y]) 0 =
      ((designMatrixTwo f₁ f₂)ᵀ *ᵥ y) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.transpose_apply, gramMatrix_apply, designMatrixTwo_apply_zero,
      designMatrixTwo_apply_one, olsTwoEstimate₁_def, olsTwoEstimate₂_def, hsq₁]
    field_simp [hne]
    rw [gramDetTwo_def]
    ring
  · change (gramMatrix (designMatrixTwo f₁ f₂) *ᵥ
        ![olsTwoEstimate₁ f₁ f₂ y, olsTwoEstimate₂ f₁ f₂ y]) 1 =
      ((designMatrixTwo f₁ f₂)ᵀ *ᵥ y) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.transpose_apply, gramMatrix_apply, designMatrixTwo_apply_zero,
      designMatrixTwo_apply_one, olsTwoEstimate₁_def, olsTwoEstimate₂_def, hcomm, hsq₂]
    field_simp [hne]
    rw [gramDetTwo_def]
    ring

/-- First coordinate of `multipleOlsEstimate (designMatrixTwo f₁ f₂) y` equals `olsTwoEstimate₁`
whenever `0 < gramDetTwo f₁ f₂`. -/
theorem multipleOlsEstimate_designMatrixTwo_zero {f₁ f₂ : ι → ℝ} (hdet : 0 < gramDetTwo f₁ f₂)
    (y : ι → ℝ) :
    multipleOlsEstimate (designMatrixTwo f₁ f₂) y 0 = olsTwoEstimate₁ f₁ f₂ y := by
  have hunit : IsUnit (gramMatrix (designMatrixTwo f₁ f₂)).det := by
    rw [det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
    exact hdet.ne'
  have heq : ![olsTwoEstimate₁ f₁ f₂ y, olsTwoEstimate₂ f₁ f₂ y] =
      multipleOlsEstimate (designMatrixTwo f₁ f₂) y := by
    rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit,
      isMinOn_olsObjective_iff_normalEq]
    exact gramMatrix_designMatrixTwo_mulVec_cramer hdet y
  exact (congrFun heq 0).symm

/-- Second coordinate of `multipleOlsEstimate (designMatrixTwo f₁ f₂) y` equals `olsTwoEstimate₂`
whenever `0 < gramDetTwo f₁ f₂`. -/
theorem multipleOlsEstimate_designMatrixTwo_one {f₁ f₂ : ι → ℝ} (hdet : 0 < gramDetTwo f₁ f₂)
    (y : ι → ℝ) :
    multipleOlsEstimate (designMatrixTwo f₁ f₂) y 1 = olsTwoEstimate₂ f₁ f₂ y := by
  have hunit : IsUnit (gramMatrix (designMatrixTwo f₁ f₂)).det := by
    rw [det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
    exact hdet.ne'
  have heq : ![olsTwoEstimate₁ f₁ f₂ y, olsTwoEstimate₂ f₁ f₂ y] =
      multipleOlsEstimate (designMatrixTwo f₁ f₂) y := by
    rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit,
      isMinOn_olsObjective_iff_normalEq]
    exact gramMatrix_designMatrixTwo_mulVec_cramer hdet y
  exact (congrFun heq 1).symm

end TwoPredictorCramer

/-! ### Concrete `[Nontrivial]` Full-Rank and Rank-Deficient Witnesses -/

section MultipleOLSWitnesses

/-- Concrete full-rank `Fin 3 × Fin 2` witness: for `f₁ = ![1, 1, 1]`, `f₂ = ![0, 1, 2]`, and
noiseless response `y = ![2, -1, -4] = X *ᵥ ![2, -3]`, the Gram determinant is `gramDetTwo = 6 > 0`
and `multipleOlsEstimate X y = ![2, -3]` is the unique global minimizer of `olsObjective X y`. -/
theorem multipleOls_fin_three_two_full_rank_witness :
    let f₁ : Fin 3 → ℝ := ![1, 1, 1]
    let f₂ : Fin 3 → ℝ := ![0, 1, 2]
    let X : Matrix (Fin 3) (Fin 2) ℝ := designMatrixTwo f₁ f₂
    let β₀ : Fin 2 → ℝ := ![2, -3]
    let y : Fin 3 → ℝ := ![2, -1, -4]
    0 < gramDetTwo f₁ f₂ ∧
      multipleOlsEstimate X y = β₀ ∧
      olsObjective X y β₀ = 0 ∧
      (∀ β : Fin 2 → ℝ, IsMinOn (olsObjective X y) Set.univ β ↔ β = β₀) := by
  intro f₁ f₂ X β₀ y
  have hdet_eq : gramDetTwo f₁ f₂ = 6 := by
    rw [gramDetTwo_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [f₁, f₂]
  have hdet_pos : 0 < gramDetTwo f₁ f₂ := by linarith
  have hunit : IsUnit (gramMatrix X).det := by
    rw [det_gramMatrix_designMatrixTwo, hdet_eq, isUnit_iff_ne_zero]
    norm_num
  have hy_eq : y = X *ᵥ β₀ := by
    ext i
    fin_cases i <;> simp [X, y, β₀, f₁, f₂, designMatrixTwo_mulVec] <;> norm_num
  have hest : multipleOlsEstimate X y = β₀ := by
    rw [hy_eq, multipleOlsEstimate_mulVec hunit β₀]
  have hobj : olsObjective X y β₀ = 0 := by
    rw [olsObjective_def, hy_eq]
    simp
  refine ⟨hdet_pos, hest, hobj, fun β ↦ ?_⟩
  rw [isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y β, hest]

/-- Concrete rank-deficient `Fin 2 × Fin 2` witness: for collinear columns `f₁ = f₂ = ![1, 1]` and
response `y = ![2, 2]`, `gramDetTwo f₁ f₂ = 0` and `IsMinOn (olsObjective X y) Set.univ` has
distinct global minimizers `![2, 0] ≠ ![0, 2]`. -/
theorem multipleOls_fin_two_rank_deficient_nonunique :
    let f₁ : Fin 2 → ℝ := ![1, 1]
    let f₂ : Fin 2 → ℝ := ![1, 1]
    let X : Matrix (Fin 2) (Fin 2) ℝ := designMatrixTwo f₁ f₂
    let y : Fin 2 → ℝ := ![2, 2]
    let β₁ : Fin 2 → ℝ := ![2, 0]
    let β₂ : Fin 2 → ℝ := ![0, 2]
    gramDetTwo f₁ f₂ = 0 ∧
      ¬ IsUnit (gramMatrix X).det ∧
      β₁ ≠ β₂ ∧
      IsMinOn (olsObjective X y) Set.univ β₁ ∧
      IsMinOn (olsObjective X y) Set.univ β₂ := by
  intro f₁ f₂ X y β₁ β₂
  have hdet : gramDetTwo f₁ f₂ = 0 := by
    rw [gramDetTwo_def]
    simp only [Fin.sum_univ_two]
    norm_num [f₁, f₂]
  have hnot_unit : ¬ IsUnit (gramMatrix X).det := by
    rw [det_gramMatrix_designMatrixTwo, hdet, isUnit_iff_ne_zero]
    exact not_not.mpr rfl
  have hne : β₁ ≠ β₂ := by
    intro h
    have h0 := congrFun h 0
    norm_num [β₁, β₂] at h0
  have hobj₁ : olsObjective X y β₁ = 0 := by
    rw [olsObjective_def, Fin.sum_univ_two]
    simp [X, y, β₁, f₁, f₂, designMatrixTwo_mulVec]
  have hobj₂ : olsObjective X y β₂ = 0 := by
    rw [olsObjective_def, Fin.sum_univ_two]
    simp [X, y, β₂, f₁, f₂, designMatrixTwo_mulVec]
  refine ⟨hdet, hnot_unit, hne, ?_, ?_⟩
  · intro β _
    change olsObjective X y β₁ ≤ olsObjective X y β
    rw [hobj₁]
    exact olsObjective_nonneg X y β
  · intro β _
    change olsObjective X y β₂ ≤ olsObjective X y β
    rw [hobj₂]
    exact olsObjective_nonneg X y β

end MultipleOLSWitnesses

end ProbabilityTheory
