module

public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Bayesian Ridge Precision Matrices, Loewner Bounds, and Rank-One Coordinate Updates

This module develops ridge regression precision matrices
$A(X, \psi) = X^\top X + \mathrm{diag}(\psi)$, completion of the square for the ridge penalized
quadratic objective, two-sided residual sum-of-squares and scale bounds, unconditional
Frobenius-trace Loewner precision and inverse-diagonal lower bounds valid for arbitrary design
matrices $X \in \mathbb{R}^{m \times k}$ (including $k > m$ and rank-deficient $X$),
full-column-rank ($X^\top X \succ 0$) Loewner and determinant domination inequalities together with
$\psi$-uniform posterior mean coordinate bounds, and rank-one coordinate precision updates
$P + u E_{j, j}$ via the matrix determinant identity, Sherman--Morrison inversion, and quadratic
completion of the square.

## Main declarations

- `ProbabilityTheory.ridgePrecision`, `ProbabilityTheory.ridgeMean`, `ProbabilityTheory.ridgeRss`,
  `ProbabilityTheory.ridgeScale`, `ProbabilityTheory.gramFrobBound`: ridge precision matrix,
  posterior mean, residual sum of squares, posterior inverse-Gamma scale, and strictly positive
  Frobenius Gram bound $M_1(X) = 1 + \sum_{i, j} X_{i, j}^2$.
- `ProbabilityTheory.posDef_ridgePrecision`, `ProbabilityTheory.ridge_completion_of_square`,
  `ProbabilityTheory.ridgeRss_nonneg`, `ProbabilityTheory.ridgeRss_le_dotProduct_self`:
  unconditional positive definiteness, ridge completion of the square, and two-sided residual
  sum-of-squares bounds.
- `ProbabilityTheory.gram_le_gramFrobBound_smul_one`,
  `ProbabilityTheory.div_le_inv_ridgePrecision_diag`,
  `ProbabilityTheory.sq_ridgeMean_le_inv_gram_diag_mul_ols_quad`: unconditional and
  full-column-rank Loewner precision, inverse-diagonal, and posterior mean coordinate bounds.
- `ProbabilityTheory.det_add_single_eq`, `ProbabilityTheory.inv_add_single_eq`,
  `ProbabilityTheory.rank_one_precision_completion_of_square`: rank-one coordinate determinant,
  Sherman--Morrison inverse, and quadratic completion-of-the-square identities.

## References

* Pongpisit Thanasutives, Takashi Morita, Masayuki Numao, Ken-ichi Fukui, *Noise-aware
  Physics-informed Machine Learning for Robust PDE Discovery*, arXiv:2206.12901 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section RidgePrecisionCompletion

open Matrix

namespace ProbabilityTheory

/-- Given a finite row index type $m$, a column index type $k$ with decidable equality,
a design matrix $X : \mathrm{Matrix}\ m\ k\ \mathbb{R}$, and diagonal ridge weights
$\psi : k \to \mathbb{R}$, the ridge precision matrix is
$A(X, \psi) := X^\top X + \mathrm{diag}(\psi) : \mathrm{Matrix}\ k\ k\ \mathbb{R}$. -/
def ridgePrecision {m k : Type*} [Fintype m] [DecidableEq k] (X : Matrix m k ℝ) (ψ : k → ℝ) :
    Matrix k k ℝ :=
  Xᵀ * X + diagonal ψ

/-- Entrywise evaluation of `ProbabilityTheory.ridgePrecision`. -/
@[simp, grind =]
lemma ridgePrecision_apply {m k : Type*} [Fintype m] [DecidableEq k] (X : Matrix m k ℝ)
    (ψ : k → ℝ) (i j : k) : ridgePrecision X ψ i j = (Xᵀ * X) i j + diagonal ψ i j := rfl

/-- Unfolding equation for `ProbabilityTheory.ridgePrecision`. -/
lemma ridgePrecision_def {m k : Type*} [Fintype m] [DecidableEq k] (X : Matrix m k ℝ)
    (ψ : k → ℝ) : ridgePrecision X ψ = Xᵀ * X + diagonal ψ := rfl

/-- At zero ridge weights, `ProbabilityTheory.ridgePrecision` reduces to the Gram matrix
$X^\top X$. -/
@[simp, grind =]
lemma ridgePrecision_zero {m k : Type*} [Fintype m] [DecidableEq k] (X : Matrix m k ℝ) :
    ridgePrecision X 0 = Xᵀ * X := by
  simp [ridgePrecision_def]

/-- Given finite index types $m$ and $k$ (with decidable equality on $k$), design matrix
$X : \mathrm{Matrix}\ m\ k\ \mathbb{R}$, ridge weights $\psi : k \to \mathbb{R}$, and response
vector $y : m \to \mathbb{R}$, the ridge posterior mean vector is
$\mu_{\mathrm{post}}(X, \psi, y) := (X^\top X + \mathrm{diag}(\psi))^{-1} X^\top y :
k \to \mathbb{R}$. -/
noncomputable def ridgeMean {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) : k → ℝ :=
  (ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Coordinatewise evaluation of `ProbabilityTheory.ridgeMean`. -/
@[simp, grind =]
lemma ridgeMean_apply {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) (j : k) :
    ridgeMean X ψ y j = ((ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y)) j := rfl

/-- Unfolding equation for `ProbabilityTheory.ridgeMean`. -/
lemma ridgeMean_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) :
    ridgeMean X ψ y = (ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y) := rfl

/-- The ridge posterior mean vanishes at the zero response vector. -/
@[simp, grind =]
lemma ridgeMean_zero_right {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) :
    ridgeMean X ψ 0 = 0 := by
  rw [ridgeMean_def, mulVec_zero, mulVec_zero]

/-- Additivity of `ProbabilityTheory.ridgeMean` in the response vector. -/
lemma ridgeMean_add {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y₁ y₂ : m → ℝ) :
    ridgeMean X ψ (y₁ + y₂) = ridgeMean X ψ y₁ + ridgeMean X ψ y₂ := by
  rw [ridgeMean_def, ridgeMean_def, ridgeMean_def, mulVec_add, mulVec_add]

/-- Scalar homogeneity of `ProbabilityTheory.ridgeMean` in the response vector. -/
lemma ridgeMean_smul {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (c : ℝ) (y : m → ℝ) :
    ridgeMean X ψ (c • y) = c • ridgeMean X ψ y := by
  rw [ridgeMean_def, ridgeMean_def, mulVec_smul, mulVec_smul]

/-- Given finite index types $m$ and $k$ (with decidable equality on $k$), design matrix
$X : \mathrm{Matrix}\ m\ k\ \mathbb{R}$, ridge weights $\psi : k \to \mathbb{R}$, and response
vector $y : m \to \mathbb{R}$, the ridge posterior residual sum of squares is
$\mathrm{rss}_{\mathrm{post}}(X, \psi, y) := y^\top y - y^\top X \mu_{\mathrm{post}}(X, \psi, y)$.
-/
noncomputable def ridgeRss {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) : ℝ :=
  y ⬝ᵥ y - y ⬝ᵥ (X *ᵥ ridgeMean X ψ y)

/-- Unfolding equation for `ProbabilityTheory.ridgeRss`. -/
lemma ridgeRss_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) :
    ridgeRss X ψ y = y ⬝ᵥ y - y ⬝ᵥ (X *ᵥ ridgeMean X ψ y) := rfl

/-- The ridge posterior residual sum of squares vanishes at the zero response vector. -/
lemma ridgeRss_zero_right {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) :
    ridgeRss X ψ 0 = 0 := by
  simp [ridgeRss_def]

/-- Given finite index types $m$ and $k$ (with decidable equality on $k$), design matrix
$X : \mathrm{Matrix}\ m\ k\ \mathbb{R}$, ridge weights $\psi : k \to \mathbb{R}$, response vector
$y : m \to \mathbb{R}$, and prior scale $b' \in \mathbb{R}$, the ridge posterior inverse-Gamma
scale is $b_{\mathrm{post}}(X, \psi, y, b') := \mathrm{rss}_{\mathrm{post}}(X, \psi, y) / 2 + b'$.
-/
noncomputable def ridgeScale {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) (b' : ℝ) : ℝ :=
  ridgeRss X ψ y / 2 + b'

/-- Unfolding equation for `ProbabilityTheory.ridgeScale`. -/
lemma ridgeScale_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) (b' : ℝ) :
    ridgeScale X ψ y b' = ridgeRss X ψ y / 2 + b' := rfl

/-- At the zero response vector, `ProbabilityTheory.ridgeScale` equals the prior scale $b'$. -/
lemma ridgeScale_zero_right {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (b' : ℝ) :
    ridgeScale X ψ 0 b' = b' := by
  simp [ridgeScale_def, ridgeRss_zero_right]

/-- Strictly positive Frobenius-norm Gram upper bound
$M_1(X) := 1 + \sum_{i \in m} \sum_{j \in k} X_{i, j}^2$ for a matrix
$X : \mathrm{Matrix}\ m\ k\ \mathbb{R}$ over finite index types $m$ and $k$. -/
def gramFrobBound {m k : Type*} [Fintype m] [Fintype k] (X : Matrix m k ℝ) : ℝ :=
  1 + ∑ i : m, ∑ j : k, (X i j) ^ 2

/-- Unfolding equation for `ProbabilityTheory.gramFrobBound`. -/
lemma gramFrobBound_def {m k : Type*} [Fintype m] [Fintype k] (X : Matrix m k ℝ) :
    gramFrobBound X = 1 + ∑ i : m, ∑ j : k, (X i j) ^ 2 := rfl

/-- The Frobenius-norm Gram upper bound of the zero matrix equals $1$. -/
lemma gramFrobBound_zero {m k : Type*} [Fintype m] [Fintype k] :
    gramFrobBound (0 : Matrix m k ℝ) = 1 := by
  simp [gramFrobBound_def]

/-- For any design matrix $X \in \mathbb{R}^{m \times k}$ and strictly positive ridge weights
$\psi_j > 0$, the ridge precision matrix $X^\top X + \mathrm{diag}(\psi)$ is positive definite. -/
theorem posDef_ridgePrecision {m k : Type*} [Fintype m] [Finite k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) :
    (ridgePrecision X ψ).PosDef := by
  rw [ridgePrecision_def]
  have hgram : (Xᵀ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact (PosDef.diagonal hψ).posSemidef_add hgram

/-- The ridge precision matrix $X^\top X + \mathrm{diag}(\psi)$ is symmetric for every design
matrix $X$ and weight vector $\psi$. -/
theorem isSymm_ridgePrecision {m k : Type*} [Fintype m] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) :
    (ridgePrecision X ψ).IsSymm := by
  rw [ridgePrecision_def]
  have hgram : (Xᵀ * X).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  exact hgram.add (isSymm_diagonal ψ)

/-- For strictly positive ridge weights $\psi_j > 0$, the determinant of the ridge precision matrix
is strictly positive. -/
theorem det_ridgePrecision_pos {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) :
    0 < (ridgePrecision X ψ).det :=
  (posDef_ridgePrecision X hψ).det_pos

/-- For strictly positive ridge weights $\psi_j > 0$, the inverse ridge precision matrix
$(X^\top X + \mathrm{diag}(\psi))^{-1}$ is positive definite. -/
theorem posDef_inv_ridgePrecision {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) :
    (ridgePrecision X ψ)⁻¹.PosDef :=
  (posDef_ridgePrecision X hψ).inv

/-- For strictly positive ridge weights $\psi_j > 0$, every diagonal entry of the inverse ridge
precision matrix $(X^\top X + \mathrm{diag}(\psi))^{-1}$ is strictly positive. -/
theorem inv_ridgePrecision_diag_pos {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) (j : k) :
    0 < (ridgePrecision X ψ)⁻¹ j j :=
  (posDef_inv_ridgePrecision X hψ).diag_pos

/-- Quadratic-form representation of the ridge residual sum of squares:
$\mathrm{rss}_{\mathrm{post}}(X, \psi, y) = y^\top y - (X^\top y)^\top A^{-1} (X^\top y)$. -/
theorem ridgeRss_eq_sub_quad {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (ψ : k → ℝ) (y : m → ℝ) :
    ridgeRss X ψ y = y ⬝ᵥ y - (Xᵀ *ᵥ y) ⬝ᵥ ((ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
  rw [ridgeRss_def, ridgeMean_def, dotProduct_mulVec, ← mulVec_transpose]

/-- **Ridge completion of the square**: for any design matrix $X \in \mathbb{R}^{m \times k}$,
strictly positive ridge weights $\psi_j > 0$, response $y \in \mathbb{R}^m$, and coefficient vector
$\beta \in \mathbb{R}^k$, writing $A = X^\top X + \mathrm{diag}(\psi)$ and
$\mu_{\mathrm{post}} = A^{-1} X^\top y$, one has
$(y - X\beta)^\top (y - X\beta) + \beta^\top \mathrm{diag}(\psi)\beta =
(\beta - \mu_{\mathrm{post}})^\top A (\beta - \mu_{\mathrm{post}}) +
\mathrm{rss}_{\mathrm{post}}(X, \psi, y)$. -/
theorem ridge_completion_of_square {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) (y : m → ℝ) (β : k → ℝ) :
    (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) + β ⬝ᵥ (diagonal ψ *ᵥ β) =
      (β - ridgeMean X ψ y) ⬝ᵥ (ridgePrecision X ψ *ᵥ (β - ridgeMean X ψ y)) +
        ridgeRss X ψ y := by
  have hA : (ridgePrecision X ψ).PosDef := posDef_ridgePrecision X hψ
  have hAsymm : (ridgePrecision X ψ).IsSymm := isSymm_ridgePrecision X ψ
  have hAAinv : ridgePrecision X ψ * (ridgePrecision X ψ)⁻¹ = 1 :=
    (ridgePrecision X ψ).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  set μ := ridgeMean X ψ y
  have hAμ : ridgePrecision X ψ *ᵥ μ = Xᵀ *ᵥ y := by
    dsimp [μ]; rw [ridgeMean_def, mulVec_mulVec, hAAinv, one_mulVec]
  have hμAβ : μ ⬝ᵥ (ridgePrecision X ψ *ᵥ β) = β ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAsymm.eq, hAμ, dotProduct_comm]
  have hβAμ : β ⬝ᵥ (ridgePrecision X ψ *ᵥ μ) = β ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [hAμ]
  have hμAμ : μ ⬝ᵥ (ridgePrecision X ψ *ᵥ μ) = y ⬝ᵥ (X *ᵥ μ) := by
    rw [hAμ, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  have hxt : (X *ᵥ β) ⬝ᵥ (X *ᵥ β) = β ⬝ᵥ ((Xᵀ * X) *ᵥ β) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hxy : y ⬝ᵥ (X *ᵥ β) = β ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hxy' : (X *ᵥ β) ⬝ᵥ y = β ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_comm, hxy]
  have hL : (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) + β ⬝ᵥ (diagonal ψ *ᵥ β) =
      y ⬝ᵥ y + β ⬝ᵥ (ridgePrecision X ψ *ᵥ β) - 2 * (β ⬝ᵥ (Xᵀ *ᵥ y)) := by
    simp only [sub_dotProduct, dotProduct_sub, hxt, hxy, hxy', ridgePrecision_def, add_mulVec,
      dotProduct_add]
    ring
  have hR : (β - μ) ⬝ᵥ (ridgePrecision X ψ *ᵥ (β - μ)) + ridgeRss X ψ y =
      y ⬝ᵥ y + β ⬝ᵥ (ridgePrecision X ψ *ᵥ β) - 2 * (β ⬝ᵥ (Xᵀ *ᵥ y)) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hβAμ, hμAβ, hμAμ,
      ridgeRss_def]
    ring
  rw [hL, hR]

/-- Unconditional nonnegativity of the ridge residual sum of squares:
$0 \le \mathrm{rss}_{\mathrm{post}}(X, \psi, y)$ for any $X \in \mathbb{R}^{m \times k}$ and
$\psi_j > 0$. -/
theorem ridgeRss_nonneg {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) (y : m → ℝ) :
    0 ≤ ridgeRss X ψ y := by
  have hcomp := ridge_completion_of_square X hψ y (ridgeMean X ψ y)
  simp only [sub_self, mulVec_zero, zero_dotProduct, zero_add] at hcomp
  rw [← hcomp]
  have h1 : 0 ≤ (y - X *ᵥ ridgeMean X ψ y) ⬝ᵥ (y - X *ᵥ ridgeMean X ψ y) :=
    dotProduct_self_star_nonneg _
  have h2 : 0 ≤ ridgeMean X ψ y ⬝ᵥ (diagonal ψ *ᵥ ridgeMean X ψ y) :=
    (PosDef.diagonal hψ).posSemidef.dotProduct_mulVec_nonneg (ridgeMean X ψ y)
  linarith

/-- Unconditional upper bound on the ridge residual sum of squares:
$\mathrm{rss}_{\mathrm{post}}(X, \psi, y) \le y^\top y$ for any $X \in \mathbb{R}^{m \times k}$ and
$\psi_j > 0$. -/
theorem ridgeRss_le_dotProduct_self {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) (y : m → ℝ) :
    ridgeRss X ψ y ≤ y ⬝ᵥ y := by
  rw [ridgeRss_eq_sub_quad]
  have hnn : 0 ≤ (Xᵀ *ᵥ y) ⬝ᵥ ((ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y)) :=
    (posDef_inv_ridgePrecision X hψ).posSemidef.dotProduct_mulVec_nonneg (Xᵀ *ᵥ y)
  linarith

/-- Unconditional lower bound $b' \le b_{\mathrm{post}}(X, \psi, y, b')$ on the posterior
inverse-Gamma scale when $\psi_j > 0$. -/
theorem le_ridgeScale {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) (y : m → ℝ) (b' : ℝ) :
    b' ≤ ridgeScale X ψ y b' := by
  rw [ridgeScale_def]
  linarith [ridgeRss_nonneg X hψ y]

/-- Unconditional upper bound $b_{\mathrm{post}}(X, \psi, y, b') \le (y^\top y) / 2 + b'$ on the
posterior inverse-Gamma scale when $\psi_j > 0$. -/
theorem ridgeScale_le_half_dotProduct_add {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) (y : m → ℝ) (b' : ℝ) :
    ridgeScale X ψ y b' ≤ (y ⬝ᵥ y) / 2 + b' := by
  rw [ridgeScale_def]
  linarith [ridgeRss_le_dotProduct_self X hψ y]

end ProbabilityTheory

end RidgePrecisionCompletion

section LoewnerPrecisionBounds

open Matrix
open scoped MatrixOrder

namespace ProbabilityTheory

private lemma inv_le_inv_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hAAinv : A * A⁻¹ = 1 := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAinvA : A⁻¹ * A = 1 := A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have h1 : (fromBlocks A 1 1 A⁻¹).PosSemidef := by
    have hfac : fromBlocks A 1 1 A⁻¹ =
        fromRows A 1 * A⁻¹ * (fromRows A 1)ᴴ := by
      rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
        fromRows_mul_fromCols]
      simp [(isHermitian_iff_isSymm.mp hA.isHermitian).eq, hAAinv, hAinvA]
    rw [hfac]
    exact hA.inv.posSemidef.mul_mul_conjTranspose_same _
  have h2 : (fromBlocks (B - A) 0 0 (0 : Matrix k k ℝ)).PosSemidef := by
    have hfac : fromBlocks (B - A) 0 0 (0 : Matrix k k ℝ) =
        fromRows 1 0 * (B - A) * (fromRows 1 (0 : Matrix k k ℝ))ᴴ := by
      rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
        fromRows_mul_fromCols]
      simp
    rw [hfac]
    exact (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same _
  have hM : (fromBlocks B 1 (1 : Matrix k k ℝ)ᴴ A⁻¹).PosSemidef := by
    have hsum : fromBlocks B 1 (1 : Matrix k k ℝ)ᴴ A⁻¹ =
        fromBlocks A 1 1 A⁻¹ + fromBlocks (B - A) 0 0 0 := by
      ext (i | i) (j | j) <;> simp
    rw [hsum]
    exact h1.add h2
  have hB_inv_mul : B⁻¹ * B * B⁻¹ = B⁻¹ := by
    rw [B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.one_mul]
  have hS := hM.schur_complement₁₁ hB.inv.isHermitian hB_inv_mul
  simpa [Matrix.le_iff] using hS

/-- The Frobenius Gram bound $M_1(X) = 1 + \sum_{i, j} X_{i, j}^2$ is strictly positive. -/
theorem gramFrobBound_pos {m k : Type*} [Fintype m] [Fintype k] (X : Matrix m k ℝ) :
    0 < gramFrobBound X := by
  rw [gramFrobBound_def]
  have hnn : 0 ≤ ∑ i : m, ∑ j : k, (X i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Cauchy--Schwarz quadratic upper bound $v^\top X^\top X v \le M_1(X) \, v^\top v$. -/
theorem dotProduct_transpose_mul_self_le {m k : Type*} [Fintype m] [Fintype k]
    (X : Matrix m k ℝ) (v : k → ℝ) :
    v ⬝ᵥ ((Xᵀ * X) *ᵥ v) ≤ gramFrobBound X * (v ⬝ᵥ v) := by
  have hxt : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : m, (∑ a : k, X i a * v a) ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm]
    simp only [dotProduct, mulVec, sq]
  rw [hxt, gramFrobBound_def]
  have hcs : ∀ i : m, (∑ a : k, X i a * v a) ^ 2 ≤ (∑ a : k, (X i a) ^ 2) * (v ⬝ᵥ v) :=
    fun i ↦ by simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X i) v
  have hsum : ∑ i : m, (∑ a : k, X i a * v a) ^ 2 ≤
      (∑ i : m, ∑ a : k, (X i a) ^ 2) * (v ⬝ᵥ v) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hcs i
  have hv : 0 ≤ v ⬝ᵥ v := dotProduct_self_star_nonneg v
  nlinarith

/-- Unconditional Loewner upper bound $X^\top X \le M_1(X) I_k$ for any design matrix
$X \in \mathbb{R}^{m \times k}$. -/
theorem gram_le_gramFrobBound_smul_one {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) :
    Xᵀ * X ≤ gramFrobBound X • (1 : Matrix k k ℝ) := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [isHermitian_iff_isSymm]
    have hgram : (Xᵀ * X).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_transpose]
    exact (isSymm_one.smul (gramFrobBound X)).sub hgram
  · simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    linarith [dotProduct_transpose_mul_self_le X v]

/-- Positive semidefiniteness of $M_1(X) I_k - X^\top X$ for any design matrix
$X \in \mathbb{R}^{m \times k}$. -/
theorem posSemidef_gramFrobBound_smul_one_sub_gram {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (X : Matrix m k ℝ) :
    (gramFrobBound X • (1 : Matrix k k ℝ) - Xᵀ * X).PosSemidef :=
  Matrix.le_iff.mp (gram_le_gramFrobBound_smul_one X)

/-- Unconditional Loewner upper bound
$X^\top X + \mathrm{diag}(\psi) \le \mathrm{diag}(M_1(X) + \psi)$ for any design matrix $X$ and
weight vector $\psi$. -/
theorem ridgePrecision_le_diagonal_gramFrobBound_add {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (X : Matrix m k ℝ) (ψ : k → ℝ) :
    ridgePrecision X ψ ≤ diagonal (fun j ↦ gramFrobBound X + ψ j) := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [isHermitian_iff_isSymm]
    exact (isSymm_diagonal _).sub (isSymm_ridgePrecision X ψ)
  · simp only [star_trivial, sub_mulVec, dotProduct_sub, ridgePrecision_def, add_mulVec,
      dotProduct_add]
    have hdiag : v ⬝ᵥ (diagonal (fun a ↦ gramFrobBound X + ψ a) *ᵥ v) =
        gramFrobBound X * (v ⬝ᵥ v) + v ⬝ᵥ (diagonal ψ *ᵥ v) := by
      simp only [mulVec_diagonal, dotProduct]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith [dotProduct_transpose_mul_self_le X v]

/-- Unconditional Loewner lower bound on the inverse ridge precision matrix:
$\mathrm{diag}((M_1(X) + \psi)^{-1}) \le (X^\top X + \mathrm{diag}(\psi))^{-1}$ for $\psi_j > 0$. -/
theorem diagonal_inv_gramFrobBound_add_le_inv_ridgePrecision {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) :
    diagonal (fun j ↦ (gramFrobBound X + ψ j)⁻¹) ≤ (ridgePrecision X ψ)⁻¹ := by
  have hM : 0 < gramFrobBound X := gramFrobBound_pos X
  have hB : (diagonal (fun j ↦ gramFrobBound X + ψ j)).PosDef :=
    PosDef.diagonal fun j ↦ add_pos hM (hψ j)
  have hinv := inv_le_inv_of_posDef (posDef_ridgePrecision X hψ) hB
    (ridgePrecision_le_diagonal_gramFrobBound_add X ψ)
  have hd : (diagonal fun j ↦ gramFrobBound X + ψ j)⁻¹ =
      diagonal fun j ↦ (gramFrobBound X + ψ j)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    exact mul_inv_cancel₀ (add_pos hM (hψ j)).ne'
  rwa [hd] at hinv

/-- **Unconditional inverse-diagonal lower bound**: for any design matrix
$X \in \mathbb{R}^{m \times k}$ (even when $k > m$ or $X$ is rank-deficient) and strictly positive
ridge weights $\psi_j > 0$,
$(M_1(X) + \psi_j)^{-1} \le (X^\top X + \mathrm{diag}(\psi))^{-1}_{j, j}$. -/
theorem div_le_inv_ridgePrecision_diag {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 < ψ j) (j : k) :
    (gramFrobBound X + ψ j)⁻¹ ≤ (ridgePrecision X ψ)⁻¹ j j := by
  have hle := diagonal_inv_gramFrobBound_add_le_inv_ridgePrecision X hψ
  have hdiag : 0 ≤ ((ridgePrecision X ψ)⁻¹ - diagonal (fun a ↦ (gramFrobBound X + ψ a)⁻¹)) j j :=
    (Matrix.le_iff.mp hle).diag_nonneg
  rw [Matrix.sub_apply, diagonal_apply_eq] at hdiag
  exact sub_nonneg.mp hdiag

/-- Existential formulation of the unconditional Gram upper bound and inverse-diagonal lower bound:
for every design matrix $X \in \mathbb{R}^{m \times k}$, there exists a constant $M_1 > 0$
depending only on $X$ such that $X^\top X \le M_1 I_k$ and
$(M_1 + \psi_j)^{-1} \le (X^\top X + \mathrm{diag}(\psi))^{-1}_{j, j}$ for all $\psi > 0$ and
$j$. -/
theorem exists_pos_gram_le_and_div_le_inv_ridgePrecision_diag {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] (X : Matrix m k ℝ) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ Xᵀ * X ≤ M₁ • (1 : Matrix k k ℝ) ∧
      ∀ (ψ : k → ℝ), (∀ j, 0 < ψ j) → ∀ j : k,
        (M₁ + ψ j)⁻¹ ≤ (ridgePrecision X ψ)⁻¹ j j :=
  ⟨gramFrobBound X, gramFrobBound_pos X, gram_le_gramFrobBound_smul_one X,
    fun _ hψ j ↦ div_le_inv_ridgePrecision_diag X hψ j⟩

/-- **Full-column-rank determinant monotonicity**: when $X^\top X \succ 0$ and $\psi_j \ge 0$,
$\det(X^\top X) \le \det(X^\top X + \mathrm{diag}(\psi))$. -/
theorem det_transpose_mul_self_le_det_ridgePrecision {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {X : Matrix m k ℝ} (hG : (Xᵀ * X).PosDef) {ψ : k → ℝ}
    (hψ : ∀ j, 0 ≤ ψ j) :
    (Xᵀ * X).det ≤ (ridgePrecision X ψ).det := by
  rw [ridgePrecision_def]
  exact hG.posSemidef.det_le_det_add (PosSemidef.diagonal hψ)

/-- Loewner monotonicity $X^\top X \le X^\top X + \mathrm{diag}(\psi)$ for nonnegative ridge
weights $\psi_j \ge 0$. -/
theorem gram_le_ridgePrecision {m k : Type*} [Fintype m] [DecidableEq k]
    (X : Matrix m k ℝ) {ψ : k → ℝ} (hψ : ∀ j, 0 ≤ ψ j) :
    Xᵀ * X ≤ ridgePrecision X ψ := by
  rw [Matrix.le_iff, ridgePrecision_def, add_sub_cancel_left]
  exact PosSemidef.diagonal hψ

/-- **Full-column-rank Loewner inverse upper bound**: when $X^\top X \succ 0$ and $\psi_j \ge 0$,
$(X^\top X + \mathrm{diag}(\psi))^{-1} \le (Xᵀ * X)^{-1}$. -/
theorem inv_ridgePrecision_le_inv_gram {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {X : Matrix m k ℝ} (hG : (Xᵀ * X).PosDef) {ψ : k → ℝ} (hψ : ∀ j, 0 ≤ ψ j) :
    (ridgePrecision X ψ)⁻¹ ≤ (Xᵀ * X)⁻¹ := by
  have hA : (ridgePrecision X ψ).PosDef := by
    rw [ridgePrecision_def]
    exact hG.add_posSemidef (PosSemidef.diagonal hψ)
  exact inv_le_inv_of_posDef hG hA (gram_le_ridgePrecision X hψ)

/-- **Full-column-rank inverse-diagonal upper bound**: when $X^\top X \succ 0$ and $\psi_j \ge 0$,
$(X^\top X + \mathrm{diag}(\psi))^{-1}_{j, j} \le (X^\top X)^{-1}_{j, j}$. -/
theorem inv_ridgePrecision_diag_le {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {X : Matrix m k ℝ} (hG : (Xᵀ * X).PosDef) {ψ : k → ℝ} (hψ : ∀ j, 0 ≤ ψ j) (j : k) :
    (ridgePrecision X ψ)⁻¹ j j ≤ (Xᵀ * X)⁻¹ j j := by
  have hle := inv_ridgePrecision_le_inv_gram hG hψ
  have hdiag : 0 ≤ ((Xᵀ * X)⁻¹ - (ridgePrecision X ψ)⁻¹) j j :=
    (Matrix.le_iff.mp hle).diag_nonneg
  rw [Matrix.sub_apply] at hdiag
  exact sub_nonneg.mp hdiag

/-- **Full-column-rank explained sum-of-squares domination**: when $X^\top X \succ 0$ and
$\psi_j \ge 0$,
$(X^\top y)^\top (X^\top X + \mathrm{diag}(\psi))^{-1} (X^\top y) \le
(X^\top y)^\top (X^\top X)^{-1} (X^\top y)$. -/
theorem ridge_explained_quad_le_ols_quad {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {X : Matrix m k ℝ} (hG : (Xᵀ * X).PosDef) {ψ : k → ℝ} (hψ : ∀ j, 0 ≤ ψ j) (y : m → ℝ) :
    (Xᵀ *ᵥ y) ⬝ᵥ ((ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y)) ≤
      (Xᵀ *ᵥ y) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
  have hpsd := Matrix.le_iff.mp (inv_ridgePrecision_le_inv_gram hG hψ)
  have hnn := hpsd.dotProduct_mulVec_nonneg (Xᵀ *ᵥ y)
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at hnn
  linarith

/-- **Coordinate Cauchy--Schwarz inequality for positive definite quadratic forms**: for any
positive definite matrix $G \in M_k(\mathbb{R})$, vector $w \in \mathbb{R}^k$, and index $j \in k$,
$w_j^2 \le (G^{-1})_{j, j} \, (w^\top G w)$. -/
theorem sq_coord_le_inv_diag_mul_dotProduct_mulVec {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.PosDef) (w : k → ℝ) (j : k) :
    (w j) ^ 2 ≤ G⁻¹ j j * (w ⬝ᵥ (G *ᵥ w)) := by
  have hGG : G * G⁻¹ = 1 := G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hcs := hG.star_dotProduct_mulVec_mul_le (G⁻¹ *ᵥ Pi.single j (1 : ℝ)) w
  have h1 : (G⁻¹ *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (G *ᵥ w) = w j := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hG.1).eq,
      mulVec_mulVec, hGG, one_mulVec, single_dotProduct, one_mul]
  have h2 : (G⁻¹ *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ Pi.single j (1 : ℝ))) = G⁻¹ j j := by
    rw [mulVec_mulVec, hGG, one_mulVec, dotProduct_single, mul_one]
    simp [mulVec, dotProduct, Pi.single_apply]
  simpa only [star_trivial, h1, h2, sq] using hcs

/-- **Coordinate bound on the ridge posterior mean via explained sum of squares**: when
$X^\top X \succ 0$ and $\psi_j \ge 0$, for every $j \in k$,
$(\mu_{\mathrm{post}}(X, \psi, y)_j)^2 \le
(X^\top X)^{-1}_{j, j} \, (X^\top y)^\top A^{-1} (X^\top y)$. -/
theorem sq_ridgeMean_le_inv_gram_diag_mul_explained_quad {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {X : Matrix m k ℝ} (hG : (Xᵀ * X).PosDef) {ψ : k → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
    (y : m → ℝ) (j : k) :
    (ridgeMean X ψ y j) ^ 2 ≤
      (Xᵀ * X)⁻¹ j j * ((Xᵀ *ᵥ y) ⬝ᵥ ((ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y))) := by
  have hA : (ridgePrecision X ψ).PosDef := by
    rw [ridgePrecision_def]
    exact hG.add_posSemidef (PosSemidef.diagonal hψ)
  have hAA : ridgePrecision X ψ * (ridgePrecision X ψ)⁻¹ = 1 :=
    (ridgePrecision X ψ).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have h1 := sq_coord_le_inv_diag_mul_dotProduct_mulVec hG (ridgeMean X ψ y) j
  have h2 : ridgeMean X ψ y ⬝ᵥ ((Xᵀ * X) *ᵥ ridgeMean X ψ y) ≤
      ridgeMean X ψ y ⬝ᵥ (ridgePrecision X ψ *ᵥ ridgeMean X ψ y) := by
    have hnn := (PosSemidef.diagonal hψ).dotProduct_mulVec_nonneg (ridgeMean X ψ y)
    simp only [star_trivial, ridgePrecision_def, add_mulVec, dotProduct_add] at hnn ⊢
    linarith
  have h3 : ridgeMean X ψ y ⬝ᵥ (ridgePrecision X ψ *ᵥ ridgeMean X ψ y) =
      (Xᵀ *ᵥ y) ⬝ᵥ ((ridgePrecision X ψ)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
    have hAp : ridgePrecision X ψ *ᵥ ridgeMean X ψ y = Xᵀ *ᵥ y := by
      rw [ridgeMean_def, mulVec_mulVec, hAA, one_mulVec]
    rw [hAp, ridgeMean_def, dotProduct_comm]
  have hd : 0 ≤ (Xᵀ * X)⁻¹ j j := hG.inv.posSemidef.diag_nonneg
  nlinarith

/-- **Uniform $\psi$-independent coordinate bound on the ridge posterior mean**: when
$X^\top X \succ 0$ and $\psi_j \ge 0$, for every $j \in k$,
$(\mu_{\mathrm{post}}(X, \psi, y)_j)^2 \le
(X^\top X)^{-1}_{j, j} \, (X^\top y)^\top (X^\top X)^{-1} (X^\top y)$. -/
theorem sq_ridgeMean_le_inv_gram_diag_mul_ols_quad {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {X : Matrix m k ℝ} (hG : (Xᵀ * X).PosDef) {ψ : k → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
    (y : m → ℝ) (j : k) :
    (ridgeMean X ψ y j) ^ 2 ≤
      (Xᵀ * X)⁻¹ j j * ((Xᵀ *ᵥ y) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) := by
  have h1 := sq_ridgeMean_le_inv_gram_diag_mul_explained_quad hG hψ y j
  have h2 := ridge_explained_quad_le_ols_quad hG hψ y
  have hd : 0 ≤ (Xᵀ * X)⁻¹ j j := hG.inv.posSemidef.diag_nonneg
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hd)

/-- Existential constant formulation of the uniform ridge posterior mean bound: when
$X^\top X \succ 0$, there exists $C > 0$ depending only on $X$ such that for all $\psi \ge 0$,
$y \in \mathbb{R}^m$, and $j \in k$,
$(\mu_{\mathrm{post}}(X, \psi, y)_j)^2 \le C \, (X^\top y)^\top (X^\top X)^{-1} (X^\top y)$. -/
theorem exists_pos_forall_sq_ridgeMean_le_mul_ols_quad {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {X : Matrix m k ℝ} (hG : (Xᵀ * X).PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : k → ℝ), (∀ j, 0 ≤ ψ j) → ∀ (y : m → ℝ) (j : k),
      (ridgeMean X ψ y j) ^ 2 ≤ C * ((Xᵀ *ᵥ y) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) := by
  refine ⟨1 + ∑ j : k, (Xᵀ * X)⁻¹ j j, ?_, fun ψ hψ y j ↦ ?_⟩
  · have hnn : 0 ≤ ∑ j : k, (Xᵀ * X)⁻¹ j j :=
      Finset.sum_nonneg fun a _ ↦ hG.inv.posSemidef.diag_nonneg
    linarith
  · have h1 := sq_ridgeMean_le_inv_gram_diag_mul_ols_quad hG hψ y j
    have hj : (Xᵀ * X)⁻¹ j j ≤ 1 + ∑ a : k, (Xᵀ * X)⁻¹ a a := by
      have hs : (Xᵀ * X)⁻¹ j j ≤ ∑ a : k, (Xᵀ * X)⁻¹ a a :=
        Finset.single_le_sum (f := fun a : k ↦ (Xᵀ * X)⁻¹ a a)
          (fun a _ ↦ hG.inv.posSemidef.diag_nonneg) (Finset.mem_univ j)
      linarith
    have hq : 0 ≤ (Xᵀ *ᵥ y) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) :=
      hG.inv.posSemidef.dotProduct_mulVec_nonneg (Xᵀ *ᵥ y)
    exact h1.trans (mul_le_mul_of_nonneg_right hj hq)

end ProbabilityTheory

end LoewnerPrecisionBounds

section RankOnePrecisionUpdates

open Matrix

namespace ProbabilityTheory

/-- Positive definiteness of a positive definite matrix $P$ perturbed by a nonnegative rank-one
coordinate spike $u E_{j, j}$ ($u \ge 0$). -/
theorem posDef_add_single {k : Type*} [DecidableEq k] {P : Matrix k k ℝ}
    (hP : P.PosDef) (j : k) {u : ℝ} (hu : 0 ≤ u) :
    (P + single j j u).PosDef := by
  have hsingle : single j j u = diagonal (Pi.single j u) := by
    ext a b; simp [single_apply, diagonal_apply, Pi.single_apply]; aesop
  rw [hsingle]
  refine hP.add_posSemidef (PosSemidef.diagonal fun a ↦ ?_)
  by_cases ha : a = j
  · subst ha; simpa using hu
  · simp [ha]

/-- **Rank-one coordinate matrix determinant identity**: for an invertible matrix
$P \in M_k(\mathbb{R})$, coordinate $j \in k$, and scalar $u \in \mathbb{R}$,
$\det(P + u E_{j, j}) = \det(P) \, (1 + u (P^{-1})_{j, j})$. -/
theorem det_add_single_eq {k : Type*} [Fintype k] [DecidableEq k] {P : Matrix k k ℝ}
    (hP : IsUnit P.det) (j : k) (u : ℝ) :
    (P + single j j u).det = P.det * (1 + u * P⁻¹ j j) := by
  have hsingle : single j j u =
      replicateCol Unit (Pi.single j u) * replicateRow Unit (Pi.single j (1 : ℝ)) := by
    rw [← vecMulVec_eq Unit]; ext a b; simp [single_apply, vecMulVec_apply, Pi.single_apply]; aesop
  rw [hsingle, det_add_replicateCol_mul_replicateRow hP,
    Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol,
    det_unique (1 + of fun _ _ : Unit ↦ Pi.single j (1 : ℝ) ⬝ᵥ (P⁻¹ *ᵥ Pi.single j u))]
  simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

/-- **Sherman--Morrison rank-one coordinate inverse identity**: for an invertible matrix
$P \in M_k(\mathbb{R})$, coordinate $j \in k$, and scalar $u \in \mathbb{R}$ with
$1 + u (P^{-1})_{j, j} \ne 0$,
$(P + u E_{j, j})^{-1} = P^{-1} -
\frac{u}{1 + u (P^{-1})_{j, j}} (P^{-1}_{\cdot, j}) (P^{-1}_{j, \cdot})^\top$. -/
theorem inv_add_single_eq {k : Type*} [Fintype k] [DecidableEq k] {P : Matrix k k ℝ}
    (hP : IsUnit P.det) (j : k) {u : ℝ} (hden : 1 + u * P⁻¹ j j ≠ 0) :
    (P + single j j u)⁻¹ =
      P⁻¹ - (u / (1 + u * P⁻¹ j j)) • vecMulVec (P⁻¹.col j) (P⁻¹.row j) := by
  have hsingle : single j j u = vecMulVec (Pi.single j u) (Pi.single j (1 : ℝ)) := by
    ext a b; simp [single_apply, vecMulVec_apply, Pi.single_apply]; aesop
  have hdot : Pi.single j (1 : ℝ) ⬝ᵥ (P⁻¹ *ᵥ Pi.single j u) = u * P⁻¹ j j := by
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hd : IsUnit (1 + Pi.single j (1 : ℝ) ⬝ᵥ (P⁻¹ *ᵥ Pi.single j u)) := by
    rw [hdot]; exact isUnit_iff_ne_zero.mpr hden
  have hcol : P⁻¹ *ᵥ Pi.single j u = u • P⁻¹.col j := by
    ext a; simp [mulVec, dotProduct, Pi.single_apply, col_apply, mul_comm]
  have hrow : Pi.single j (1 : ℝ) ᵥ* P⁻¹ = P⁻¹.row j := by
    ext a; simp [vecMul, dotProduct, Pi.single_apply, row_apply]
  rw [hsingle, inv_add_vecMulVec P ((isUnit_iff_isUnit_det P).mpr hP) _ _ hd, hdot, hcol, hrow,
    Ring.inverse_eq_inv']
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Rank-one precision quadratic completion of the square**: for any symmetric invertible matrix
$P \in M_k(\mathbb{R})$, mean $\mu \in \mathbb{R}^k$, index $j \in k$, scalar $u \in \mathbb{R}$
with $1 + u (P^{-1})_{j, j} \ne 0$, and vector $x \in \mathbb{R}^k$, setting
$\tilde{\mu} := (P + u E_{j, j})^{-1} (P \mu)$ gives
$(x - \mu)^\top P (x - \mu) + u x_j^2 =
(x - \tilde{\mu})^\top (P + u E_{j, j}) (x - \tilde{\mu}) +
\frac{u \mu_j^2}{1 + u (P^{-1})_{j, j}}$. -/
theorem rank_one_precision_completion_of_square {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix k k ℝ} (hPsymm : P.IsSymm) (hP : IsUnit P.det) (μ : k → ℝ) (j : k) {u : ℝ}
    (hden : 1 + u * P⁻¹ j j ≠ 0) (x : k → ℝ) :
    (x - μ) ⬝ᵥ (P *ᵥ (x - μ)) + u * (x j) ^ 2 =
      (x - (P + single j j u)⁻¹ *ᵥ (P *ᵥ μ)) ⬝ᵥ
        ((P + single j j u) *ᵥ (x - (P + single j j u)⁻¹ *ᵥ (P *ᵥ μ))) +
        u * (μ j) ^ 2 / (1 + u * P⁻¹ j j) := by
  have hQdet : IsUnit (P + single j j u).det := by
    rw [det_add_single_eq hP j u]; exact hP.mul (isUnit_iff_ne_zero.mpr hden)
  have hQinv : (P + single j j u) * (P + single j j u)⁻¹ = 1 :=
    (P + single j j u).mul_nonsing_inv hQdet
  have hQsymm : (P + single j j u).IsSymm :=
    hPsymm.add (IsSymm.ext_iff.mpr fun a b ↦ by simp [single_apply, and_comm])
  set μ' : k → ℝ := (P + single j j u)⁻¹ *ᵥ (P *ᵥ μ)
  have hQμ' : (P + single j j u) *ᵥ μ' = P *ᵥ μ := by
    dsimp [μ']; rw [mulVec_mulVec, hQinv, one_mulVec]
  have hμ'Q : ∀ v : k → ℝ, μ' ⬝ᵥ ((P + single j j u) *ᵥ v) = v ⬝ᵥ (P *ᵥ μ) := fun v ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQsymm.eq, hQμ', dotProduct_comm]
  have hsingle_quad : ∀ v : k → ℝ, v ⬝ᵥ (single j j u *ᵥ v) = u * (v j) ^ 2 := fun v ↦ by
    have hsingle : single j j u = diagonal (Pi.single j u) := by
      ext a b; simp [single_apply, diagonal_apply, Pi.single_apply]; aesop
    rw [hsingle, dotProduct, Finset.sum_eq_single j]
    · simp [mulVec_diagonal, sq, mul_left_comm]
    · intro a _ haj; simp [mulVec_diagonal, Pi.single_eq_of_ne haj]
    · simp
  have hPinv : P⁻¹ * P = 1 := P.nonsing_inv_mul hP
  have hμ'_dot : (P *ᵥ μ) ⬝ᵥ μ' =
      μ ⬝ᵥ (P *ᵥ μ) - u * (μ j) ^ 2 / (1 + u * P⁻¹ j j) := by
    dsimp [μ']
    rw [inv_add_single_eq hP j hden, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have h1 : (P *ᵥ μ) ⬝ᵥ (P⁻¹ *ᵥ (P *ᵥ μ)) = μ ⬝ᵥ (P *ᵥ μ) := by
      rw [mulVec_mulVec, hPinv, one_mulVec, dotProduct_comm]
    have hrow : P⁻¹.row j ⬝ᵥ (P *ᵥ μ) = μ j := by
      have hr : P⁻¹.row j ⬝ᵥ (P *ᵥ μ) = (P⁻¹ *ᵥ (P *ᵥ μ)) j := rfl
      rw [hr, mulVec_mulVec, hPinv, one_mulVec]
    have hcol : (P *ᵥ μ) ⬝ᵥ P⁻¹.col j = μ j := by
      have hc : (P *ᵥ μ) ⬝ᵥ P⁻¹.col j = (P⁻¹ᵀ *ᵥ (P *ᵥ μ)) j := by
        simp [mulVec, dotProduct, col_apply, mul_comm]
      have hPinvsymm : P⁻¹.IsSymm := hPsymm.inv
      rw [hc, hPinvsymm.eq, mulVec_mulVec, hPinv, one_mulVec]
    have hvmv : vecMulVec (P⁻¹.col j) (P⁻¹.row j) *ᵥ (P *ᵥ μ) =
        (P⁻¹.row j ⬝ᵥ (P *ᵥ μ)) • P⁻¹.col j := by
      ext a
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1, hvmv, hrow, dotProduct_smul, hcol, smul_eq_mul]; ring
  have hexpL : (x - μ) ⬝ᵥ (P *ᵥ (x - μ)) + u * (x j) ^ 2 =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ (P *ᵥ μ)) + μ ⬝ᵥ (P *ᵥ μ) + u * (x j) ^ 2 := by
    have hxm : μ ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ μ) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPsymm.eq, dotProduct_comm]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxm]; ring
  have hexpR : (x - μ') ⬝ᵥ ((P + single j j u) *ᵥ (x - μ')) =
      x ⬝ᵥ (P *ᵥ x) + u * (x j) ^ 2 - 2 * (x ⬝ᵥ (P *ᵥ μ)) + (P *ᵥ μ) ⬝ᵥ μ' := by
    have hxQ : x ⬝ᵥ ((P + single j j u) *ᵥ x) = x ⬝ᵥ (P *ᵥ x) + u * (x j) ^ 2 := by
      rw [add_mulVec, dotProduct_add, hsingle_quad]
    have hxμ' : x ⬝ᵥ ((P + single j j u) *ᵥ μ') = x ⬝ᵥ (P *ᵥ μ) := by rw [hQμ']
    have hμ'x : μ' ⬝ᵥ ((P + single j j u) *ᵥ x) = x ⬝ᵥ (P *ᵥ μ) := hμ'Q x
    have hμ'μ' : μ' ⬝ᵥ ((P + single j j u) *ᵥ μ') = (P *ᵥ μ) ⬝ᵥ μ' := by
      rw [hQμ', dotProduct_comm]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxQ, hxμ', hμ'x, hμ'μ']; ring
  rw [hexpL, hexpR, hμ'_dot]; ring

end ProbabilityTheory

end RankOnePrecisionUpdates
