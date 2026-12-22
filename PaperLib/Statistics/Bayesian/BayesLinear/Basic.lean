module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import TauCeti.Analysis.Matrix.SchurComplement

/-!
# Bayes Linear Previsions, Covariance Matrices, and L2 Bridge

Hilbert-space foundations for Bayes linear statistics over real inner product spaces $H$,
representing random quantities as elements of $H$ and the unit constant $1$ as a distinguished
unit vector $u \in H$ with $\|u\| = 1$:

1. **Prevision and centering (`ProbabilityTheory.prevision`, `ProbabilityTheory.center`)**:
   linear prevision $E(x) = \langle x, u \rangle$ and orthogonal centering
   $\tilde{x} = x - E(x) u$, with linearity, idempotence, orthogonality to $u$, and the
   Pythagorean variance identity $\|x\|^2 = E(x)^2 + \|\tilde{x}\|^2$.
2. **Vector collections and matrix actions (`ProbabilityTheory.vecPrevision`,
   `ProbabilityTheory.vecCenter`, `ProbabilityTheory.matAction`)**: coordinatewise previsions,
   centered vectors, and left matrix multiplication $M Y$ on $H$-valued indexed families.
3. **Covariance and variance matrices (`ProbabilityTheory.covMatrix`,
   `ProbabilityTheory.varMatrix`)**: Gram-type cross-covariance matrices
   $\mathrm{Cov}(X, Y)_{ij} = \langle \tilde{X}_i, \tilde{Y}_j \rangle$ and variance matrices
   $\mathrm{Var}(X) = \mathrm{Cov}(X, X)$, with symmetry, positive semidefiniteness, bilinearity,
   linear transformation laws, Moore–Penrose block-cancellation identities via
   `Matrix.covariancePseudoInverse`, and exact range-projection reproduction on centered vectors.
4. **Vector inner products, squared norms, and $L^2(\Omega, \mathcal{F}, \mu)$ bridge**:
   coordinatewise Hilbert inner products (`ProbabilityTheory.vecInner`) and squared norms
   (`ProbabilityTheory.vecNormSq`), trace and Frobenius bounds, and the canonical $L^2(\mu)$
   realization via `ProbabilityTheory.lpUnit`.

## Main declarations

* `ProbabilityTheory.prevision`, `ProbabilityTheory.center`: scalar prevision and centering in $H$.
* `ProbabilityTheory.vecPrevision`, `ProbabilityTheory.vecCenter`, `ProbabilityTheory.matAction`:
  vector prevision, vector centering, and matrix action on $H$-valued families.
* `ProbabilityTheory.covMatrix`, `ProbabilityTheory.varMatrix`: cross-covariance and variance
  matrices, positive semidefiniteness, bilinear transformation calculus, and pseudoinverse
  identities.
* `ProbabilityTheory.vecInner`, `ProbabilityTheory.vecNormSq`: indexed inner product and squared
  norm on $H$-valued families.
* `ProbabilityTheory.lpUnit`, `ProbabilityTheory.norm_lpUnit_eq_one`,
  `ProbabilityTheory.prevision_lpUnit_eq_integral`,
  `ProbabilityTheory.covMatrix_lpUnit_eq_integral`:
  canonical $L^2(\Omega, \mathcal{F}, \mu)$ unit constant and integral identifications.

## References

* Cassandra Bird, Daniel Williamson, Sabina Leonelli, *On the meaning of uncertainty for ethical
  AI: philosophy and practice*, arXiv:2309.05529 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped InnerProductSpace MatrixOrder

namespace ProbabilityTheory

section PrevisionAndCenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bayes linear prevision $E(x) = \langle x, u \rangle$ of `x : H` relative to a reference
element `u : H`. -/
def prevision (u x : H) : ℝ := ⟪x, u⟫_ℝ

/-- Unfolding equation for `ProbabilityTheory.prevision`. -/
theorem prevision_def (u x : H) : prevision u x = ⟪x, u⟫_ℝ := rfl

/-- Additivity of `ProbabilityTheory.prevision` in its second argument. -/
@[simp]
theorem prevision_add (u x y : H) : prevision u (x + y) = prevision u x + prevision u y :=
  inner_add_left x y u

/-- Subtraction compatibility of `ProbabilityTheory.prevision` in its second argument. -/
@[simp]
theorem prevision_sub (u x y : H) : prevision u (x - y) = prevision u x - prevision u y :=
  inner_sub_left x y u

/-- Negation compatibility of `ProbabilityTheory.prevision` in its second argument. -/
@[simp]
theorem prevision_neg (u x : H) : prevision u (-x) = -prevision u x :=
  inner_neg_left x u

/-- Scalar homogeneity of `ProbabilityTheory.prevision` in its second argument. -/
@[simp]
theorem prevision_smul (u : H) (c : ℝ) (x : H) : prevision u (c • x) = c * prevision u x := by
  rw [prevision_def, real_inner_smul_left, prevision_def]

/-- Prevision of the zero element vanishes. -/
@[simp]
theorem prevision_zero (u : H) : prevision u 0 = 0 :=
  inner_zero_left u

/-- Prevision commutes with finite sums. -/
theorem prevision_sum {α : Type*} (u : H) (s : Finset α) (f : α → H) :
    prevision u (∑ i ∈ s, f i) = ∑ i ∈ s, prevision u (f i) :=
  sum_inner s f u

/-- Prevision of a unit reference vector with respect to itself equals `1`. -/
theorem prevision_unit {u : H} (hu : ‖u‖ = 1) : prevision u u = 1 := by
  simp [prevision, hu]

/-- An element of norm zero has zero prevision. -/
theorem prevision_eq_zero_of_norm_eq_zero (u : H) {x : H} (hx : ‖x‖ = 0) :
    prevision u x = 0 := by
  rw [norm_eq_zero.mp hx, prevision_zero]

/-- Bayes linear centering $\tilde{x} = x - E(x) u$ relative to `u : H`. -/
def center (u x : H) : H := x - prevision u x • u

/-- Unfolding equation for `ProbabilityTheory.center`. -/
theorem center_def (u x : H) : center u x = x - prevision u x • u := rfl

/-- Centering removes the prevision along any unit reference vector `u`. -/
@[simp]
theorem prevision_center {u : H} (hu : ‖u‖ = 1) (x : H) : prevision u (center u x) = 0 := by
  simp [center, prevision_unit hu]

/-- Centered elements are orthogonal to the unit reference vector `u`. -/
@[simp]
theorem inner_center_unit {u : H} (hu : ‖u‖ = 1) (x : H) : ⟪center u x, u⟫_ℝ = 0 := by
  simpa [prevision_def] using prevision_center hu x

/-- In an inner product of two centered elements, the left centering is redundant. -/
theorem inner_center_left {u : H} (hu : ‖u‖ = 1) (x y : H) :
    ⟪center u x, center u y⟫_ℝ = ⟪x, center u y⟫_ℝ := by
  rw [center_def u x, inner_sub_left, real_inner_smul_left, real_inner_comm (center u y) u,
    inner_center_unit hu y, mul_zero, sub_zero]

/-- In an inner product of two centered elements, the right centering is redundant. -/
theorem inner_center_right {u : H} (hu : ‖u‖ = 1) (x y : H) :
    ⟪center u x, center u y⟫_ℝ = ⟪center u x, y⟫_ℝ := by
  rw [center_def u y, inner_sub_right, real_inner_smul_right, inner_center_unit hu x, mul_zero,
    sub_zero]

/-- Additivity of `ProbabilityTheory.center`. -/
@[simp]
theorem center_add (u x y : H) : center u (x + y) = center u x + center u y := by
  simp [center, add_smul]
  abel

/-- Subtraction compatibility of `ProbabilityTheory.center`. -/
@[simp]
theorem center_sub (u x y : H) : center u (x - y) = center u x - center u y := by
  simp [center, sub_smul]
  abel

/-- Negation compatibility of `ProbabilityTheory.center`. -/
@[simp]
theorem center_neg (u x : H) : center u (-x) = -center u x := by
  simp [center]
  abel

/-- Scalar homogeneity of `ProbabilityTheory.center`. -/
@[simp]
theorem center_smul (u : H) (c : ℝ) (x : H) : center u (c • x) = c • center u x := by
  simp [center, smul_sub, smul_smul]

/-- Centering the zero element gives zero. -/
@[simp]
theorem center_zero (u : H) : center u 0 = 0 := by
  simp [center]

/-- Centering any scalar multiple of a unit reference vector yields zero. -/
theorem center_smul_unit {u : H} (hu : ‖u‖ = 1) (c : ℝ) : center u (c • u) = 0 := by
  simp [center, prevision_unit hu]

/-- Idempotence of `ProbabilityTheory.center` for a unit reference vector. -/
@[simp]
theorem center_center {u : H} (hu : ‖u‖ = 1) (x : H) : center u (center u x) = center u x := by
  rw [center_def, prevision_center hu, zero_smul, sub_zero]

/-- Pythagorean decomposition of squared norm into squared prevision and squared centered norm. -/
theorem norm_sq_eq_sq_prevision_add_norm_sq_center {u : H} (hu : ‖u‖ = 1) (x : H) :
    ‖x‖ ^ 2 = prevision u x ^ 2 + ‖center u x‖ ^ 2 := by
  have hx : x = center u x + prevision u x • u := by
    simp [center]
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, real_inner_smul_right, inner_center_unit hu, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one, add_comm]

/-- An element whose prevision and centered part both vanish is zero. -/
theorem eq_zero_of_prevision_eq_zero_of_center_eq_zero {u x : H}
    (hprev : prevision u x = 0) (hcent : center u x = 0) : x = 0 := by
  simpa [center_def, hprev] using hcent

end PrevisionAndCenter

section VectorAndMatrix

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinatewise Bayes linear prevision of an indexed family `X : ι → H`. -/
def vecPrevision (u : H) (X : ι → H) : ι → ℝ := fun i ↦ prevision u (X i)

/-- Unfolding equation for `ProbabilityTheory.vecPrevision`. -/
theorem vecPrevision_def (u : H) (X : ι → H) :
    vecPrevision u X = fun i ↦ prevision u (X i) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.vecPrevision`. -/
@[simp]
theorem vecPrevision_apply (u : H) (X : ι → H) (i : ι) :
    vecPrevision u X i = prevision u (X i) := rfl

/-- Additivity of `ProbabilityTheory.vecPrevision`. -/
@[simp]
theorem vecPrevision_add (u : H) (X Y : ι → H) :
    vecPrevision u (X + Y) = vecPrevision u X + vecPrevision u Y := by
  ext i
  simp

/-- Subtraction compatibility of `ProbabilityTheory.vecPrevision`. -/
@[simp]
theorem vecPrevision_sub (u : H) (X Y : ι → H) :
    vecPrevision u (X - Y) = vecPrevision u X - vecPrevision u Y := by
  ext i
  simp

/-- Scalar homogeneity of `ProbabilityTheory.vecPrevision`. -/
@[simp]
theorem vecPrevision_smul (u : H) (c : ℝ) (X : ι → H) :
    vecPrevision u (c • X) = c • vecPrevision u X := by
  ext i
  simp

/-- Vector prevision of the zero family vanishes. -/
@[simp]
theorem vecPrevision_zero (u : H) : vecPrevision u (0 : ι → H) = 0 := by
  ext i
  simp

/-- Vector prevision of a constant multiple of a unit vector `u` recovers the constant scalar. -/
theorem vecPrevision_const {ι : Type*} {u : H} (hu : ‖u‖ = 1) (c : ℝ) :
    vecPrevision u (fun _ : ι ↦ c • u) = fun _ ↦ c := by
  ext i
  simp [prevision_unit hu]

/-- Coordinatewise Bayes linear centering of an indexed family `X : ι → H`. -/
def vecCenter (u : H) (X : ι → H) : ι → H := fun i ↦ center u (X i)

/-- Unfolding equation for `ProbabilityTheory.vecCenter`. -/
theorem vecCenter_def (u : H) (X : ι → H) : vecCenter u X = fun i ↦ center u (X i) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.vecCenter`. -/
@[simp]
theorem vecCenter_apply (u : H) (X : ι → H) (i : ι) : vecCenter u X i = center u (X i) := rfl

/-- Additivity of `ProbabilityTheory.vecCenter`. -/
@[simp]
theorem vecCenter_add (u : H) (X Y : ι → H) :
    vecCenter u (X + Y) = vecCenter u X + vecCenter u Y := by
  ext i
  simp

/-- Subtraction compatibility of `ProbabilityTheory.vecCenter`. -/
@[simp]
theorem vecCenter_sub (u : H) (X Y : ι → H) :
    vecCenter u (X - Y) = vecCenter u X - vecCenter u Y := by
  ext i
  simp

/-- Scalar homogeneity of `ProbabilityTheory.vecCenter`. -/
@[simp]
theorem vecCenter_smul (u : H) (c : ℝ) (X : ι → H) :
    vecCenter u (c • X) = c • vecCenter u X := by
  ext i
  simp

/-- Vector centering of the zero family vanishes. -/
@[simp]
theorem vecCenter_zero (u : H) : vecCenter u (0 : ι → H) = 0 := by
  ext i
  simp

/-- Vector prevision of a centered family vanishes identically. -/
@[simp]
theorem vecPrevision_vecCenter {u : H} (hu : ‖u‖ = 1) (X : ι → H) :
    vecPrevision u (vecCenter u X) = 0 := by
  ext i
  simp [hu]

/-- Idempotence of `ProbabilityTheory.vecCenter` for a unit reference vector. -/
@[simp]
theorem vecCenter_vecCenter {u : H} (hu : ‖u‖ = 1) (X : ι → H) :
    vecCenter u (vecCenter u X) = vecCenter u X := by
  ext i
  simp [hu]

/-- Vector centering of a constant multiple of a unit vector `u` vanishes identically. -/
theorem vecCenter_const {ι : Type*} {u : H} (hu : ‖u‖ = 1) (c : ℝ) :
    vecCenter u (fun _ : ι ↦ c • u) = 0 := by
  ext i
  simp [center_smul_unit hu c]

/-- Left action of a real matrix `M : Matrix ι κ ℝ` on an indexed family `Y : κ → H`. -/
def matAction [Fintype κ] (M : Matrix ι κ ℝ) (Y : κ → H) : ι → H :=
  fun i ↦ ∑ j, M i j • Y j

/-- Unfolding equation for `ProbabilityTheory.matAction`. -/
theorem matAction_def [Fintype κ] (M : Matrix ι κ ℝ) (Y : κ → H) :
    matAction M Y = fun i ↦ ∑ j, M i j • Y j := rfl

/-- Coordinate evaluation of `ProbabilityTheory.matAction`. -/
@[simp]
theorem matAction_apply [Fintype κ] (M : Matrix ι κ ℝ) (Y : κ → H) (i : ι) :
    matAction M Y i = ∑ j, M i j • Y j := rfl

/-- Action of the identity matrix fixes every indexed family. -/
@[simp]
theorem matAction_one [Fintype ι] [DecidableEq ι] (Y : ι → H) :
    matAction (1 : Matrix ι ι ℝ) Y = Y := by
  ext i
  simp [Matrix.one_apply]

/-- Action of the zero matrix produces the zero family. -/
@[simp]
theorem matAction_zero [Fintype κ] (Y : κ → H) :
    matAction (0 : Matrix ι κ ℝ) Y = 0 := by
  ext i
  simp

/-- Matrix action on the zero family produces the zero family. -/
@[simp]
theorem matAction_zero_right [Fintype κ] (M : Matrix ι κ ℝ) :
    matAction M (0 : κ → H) = 0 := by
  ext i
  simp

/-- Left additivity of `ProbabilityTheory.matAction` in the matrix argument. -/
@[simp]
theorem matAction_add [Fintype κ] (M N : Matrix ι κ ℝ) (Y : κ → H) :
    matAction (M + N) Y = matAction M Y + matAction N Y := by
  ext i
  simp [add_smul, Finset.sum_add_distrib]

/-- Right additivity of `ProbabilityTheory.matAction` in the vector family argument. -/
@[simp]
theorem matAction_add_right [Fintype κ] (M : Matrix ι κ ℝ) (Y Z : κ → H) :
    matAction M (Y + Z) = matAction M Y + matAction M Z := by
  ext i
  simp [smul_add, Finset.sum_add_distrib]

/-- Left subtraction compatibility of `ProbabilityTheory.matAction`. -/
@[simp]
theorem matAction_sub [Fintype κ] (M N : Matrix ι κ ℝ) (Y : κ → H) :
    matAction (M - N) Y = matAction M Y - matAction N Y := by
  ext i
  simp [sub_smul, Finset.sum_sub_distrib]

/-- Right subtraction compatibility of `ProbabilityTheory.matAction`. -/
@[simp]
theorem matAction_sub_right [Fintype κ] (M : Matrix ι κ ℝ) (Y Z : κ → H) :
    matAction M (Y - Z) = matAction M Y - matAction M Z := by
  ext i
  simp [smul_sub, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of `ProbabilityTheory.matAction`. -/
@[simp]
theorem matAction_smul [Fintype κ] (c : ℝ) (M : Matrix ι κ ℝ) (Y : κ → H) :
    matAction (c • M) Y = c • matAction M Y := by
  ext i
  simp [smul_smul, Finset.smul_sum]

/-- Right scalar homogeneity of `ProbabilityTheory.matAction`. -/
@[simp]
theorem matAction_smul_right [Fintype κ] (M : Matrix ι κ ℝ) (c : ℝ) (Y : κ → H) :
    matAction M (c • Y) = c • matAction M Y := by
  ext i
  simp [smul_smul, mul_comm, Finset.smul_sum]

/-- Associativity of matrix multiplication with `ProbabilityTheory.matAction`. -/
theorem matAction_mul {ν : Type*} [Fintype κ] [Fintype ν]
    (M : Matrix ι κ ℝ) (N : Matrix κ ν ℝ) (Y : ν → H) :
    matAction (M * N) Y = matAction M (matAction N Y) := by
  ext i
  simp only [matAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- Vector prevision intertwines `ProbabilityTheory.matAction` with matrix-vector
multiplication. -/
theorem vecPrevision_matAction [Fintype κ] (u : H) (M : Matrix ι κ ℝ) (Y : κ → H) :
    vecPrevision u (matAction M Y) = M *ᵥ vecPrevision u Y := by
  ext i
  simp [prevision_sum, Matrix.mulVec, dotProduct]

/-- Vector centering commutes with `ProbabilityTheory.matAction`. -/
theorem vecCenter_matAction [Fintype κ] (u : H) (M : Matrix ι κ ℝ) (Y : κ → H) :
    vecCenter u (matAction M Y) = matAction M (vecCenter u Y) := by
  ext i
  simp only [vecCenter_apply, matAction_apply, center_def, prevision_sum, prevision_smul,
    Finset.sum_smul, smul_smul, ← Finset.sum_sub_distrib, smul_sub]

end VectorAndMatrix

section CovarianceAndVariance

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bayes linear cross-covariance matrix $\mathrm{Cov}(X, Y)_{ij} = \langle \tilde{X}_i,
\tilde{Y}_j \rangle$ of indexed families `X : ι → H` and `Y : κ → H` relative to `u : H`. -/
def covMatrix (u : H) (X : ι → H) (Y : κ → H) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ⟪center u (X i), center u (Y j)⟫_ℝ

/-- Bayes linear variance matrix $\mathrm{Var}(X) = \mathrm{Cov}(X, X)$ of `X : ι → H` relative
to `u : H`. -/
def varMatrix (u : H) (X : ι → H) : Matrix ι ι ℝ := covMatrix u X X

/-- Unfolding equation for `ProbabilityTheory.covMatrix`. -/
theorem covMatrix_def (u : H) (X : ι → H) (Y : κ → H) :
    covMatrix u X Y = Matrix.of fun i j ↦ ⟪center u (X i), center u (Y j)⟫_ℝ := rfl

/-- Entrywise evaluation of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_apply (u : H) (X : ι → H) (Y : κ → H) (i : ι) (j : κ) :
    covMatrix u X Y i j = ⟪center u (X i), center u (Y j)⟫_ℝ := rfl

/-- Unfolding equation for `ProbabilityTheory.varMatrix`. -/
theorem varMatrix_def (u : H) (X : ι → H) : varMatrix u X = covMatrix u X X := rfl

/-- Entrywise evaluation of `ProbabilityTheory.varMatrix`. -/
@[simp]
theorem varMatrix_apply (u : H) (X : ι → H) (i j : ι) :
    varMatrix u X i j = ⟪center u (X i), center u (X j)⟫_ℝ := rfl

/-- Transposing a cross-covariance matrix swaps its two arguments. -/
theorem covMatrix_transpose (u : H) (X : ι → H) (Y : κ → H) :
    (covMatrix u X Y)ᵀ = covMatrix u Y X := by
  ext i j
  simp [real_inner_comm]

/-- Every Bayes linear variance matrix is Hermitian (symmetric). -/
theorem varMatrix_isHermitian (u : H) (X : ι → H) : (varMatrix u X).IsHermitian := by
  ext i j
  simp [real_inner_comm]

/-- Every Bayes linear variance matrix is positive semidefinite. -/
theorem varMatrix_posSemidef (u : H) (X : ι → H) : (varMatrix u X).PosSemidef := by
  refine ⟨varMatrix_isHermitian u X, fun x ↦ ?_⟩
  have h : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * varMatrix u X i j * xj) =
      ‖x.sum fun i xi ↦ xi • center u (X i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      varMatrix_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (center u (X j)) (center u (X i))]
    ring
  rw [h]
  exact sq_nonneg _

/-- Left additivity of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_add_left (u : H) (X₁ X₂ : ι → H) (Y : κ → H) :
    covMatrix u (X₁ + X₂) Y = covMatrix u X₁ Y + covMatrix u X₂ Y := by
  ext i j
  simp [inner_add_left]

/-- Right additivity of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_add_right (u : H) (X : ι → H) (Y₁ Y₂ : κ → H) :
    covMatrix u X (Y₁ + Y₂) = covMatrix u X Y₁ + covMatrix u X Y₂ := by
  ext i j
  simp [inner_add_right]

/-- Left subtraction compatibility of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_sub_left (u : H) (X₁ X₂ : ι → H) (Y : κ → H) :
    covMatrix u (X₁ - X₂) Y = covMatrix u X₁ Y - covMatrix u X₂ Y := by
  ext i j
  simp [inner_sub_left]

/-- Right subtraction compatibility of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_sub_right (u : H) (X : ι → H) (Y₁ Y₂ : κ → H) :
    covMatrix u X (Y₁ - Y₂) = covMatrix u X Y₁ - covMatrix u X Y₂ := by
  ext i j
  simp [inner_sub_right]

/-- Left negation compatibility of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_neg_left (u : H) (X : ι → H) (Y : κ → H) :
    covMatrix u (-X) Y = -covMatrix u X Y := by
  ext i j
  simp [inner_neg_left]

/-- Right negation compatibility of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_neg_right (u : H) (X : ι → H) (Y : κ → H) :
    covMatrix u X (-Y) = -covMatrix u X Y := by
  ext i j
  simp [inner_neg_right]

/-- Left scalar homogeneity of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_smul_left (u : H) (c : ℝ) (X : ι → H) (Y : κ → H) :
    covMatrix u (c • X) Y = c • covMatrix u X Y := by
  ext i j
  simp [real_inner_smul_left]

/-- Right scalar homogeneity of `ProbabilityTheory.covMatrix`. -/
@[simp]
theorem covMatrix_smul_right (u : H) (X : ι → H) (c : ℝ) (Y : κ → H) :
    covMatrix u X (c • Y) = c • covMatrix u X Y := by
  ext i j
  simp [real_inner_smul_right]

/-- Cross-covariance with the zero family on the left vanishes. -/
@[simp]
theorem covMatrix_zero_left (u : H) (Y : κ → H) : covMatrix u (0 : ι → H) Y = 0 := by
  ext i j
  simp

/-- Cross-covariance with the zero family on the right vanishes. -/
@[simp]
theorem covMatrix_zero_right (u : H) (X : ι → H) : covMatrix u X (0 : κ → H) = 0 := by
  ext i j
  simp

/-- Cross-covariance with a constant multiple of a unit vector `u` on the left vanishes. -/
theorem covMatrix_const_left {ι : Type*} {u : H} (hu : ‖u‖ = 1) (c : ℝ) (Y : κ → H) :
    covMatrix u (fun _ : ι ↦ c • u) Y = 0 := by
  ext i j
  simp [center_smul_unit hu c]

/-- Cross-covariance with a constant multiple of a unit vector `u` on the right vanishes. -/
theorem covMatrix_const_right {κ : Type*} {u : H} (hu : ‖u‖ = 1) (X : ι → H) (c : ℝ) :
    covMatrix u X (fun _ : κ ↦ c • u) = 0 := by
  ext i j
  simp [center_smul_unit hu c]

/-- Centering the left argument leaves `ProbabilityTheory.covMatrix` unchanged. -/
@[simp]
theorem covMatrix_vecCenter_left {u : H} (hu : ‖u‖ = 1) (X : ι → H) (Y : κ → H) :
    covMatrix u (vecCenter u X) Y = covMatrix u X Y := by
  ext i j
  simp [hu]

/-- Centering the right argument leaves `ProbabilityTheory.covMatrix` unchanged. -/
@[simp]
theorem covMatrix_vecCenter_right {u : H} (hu : ‖u‖ = 1) (X : ι → H) (Y : κ → H) :
    covMatrix u X (vecCenter u Y) = covMatrix u X Y := by
  ext i j
  simp [hu]

/-- Left linear transformation rule $\mathrm{Cov}(M X, Y) = M \, \mathrm{Cov}(X, Y)$. -/
theorem covMatrix_matAction_left {ν : Type*} [Fintype κ]
    (u : H) (M : Matrix ι κ ℝ) (X : κ → H) (Y : ν → H) :
    covMatrix u (matAction M X) Y = M * covMatrix u X Y := by
  ext i k
  rw [covMatrix_apply, ← vecCenter_apply, vecCenter_matAction, matAction_apply, sum_inner,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, vecCenter_apply, covMatrix_apply]

/-- Right linear transformation rule $\mathrm{Cov}(X, N Y) = \mathrm{Cov}(X, Y) N^\top$. -/
theorem covMatrix_matAction_right {ν : Type*} [Fintype κ]
    (u : H) (X : ι → H) (N : Matrix ν κ ℝ) (Y : κ → H) :
    covMatrix u X (matAction N Y) = covMatrix u X Y * Nᵀ := by
  rw [← covMatrix_transpose, covMatrix_matAction_left, Matrix.transpose_mul, covMatrix_transpose]

/-- Congruence transformation rule $\mathrm{Var}(M X) = M \, \mathrm{Var}(X) M^\top$. -/
theorem varMatrix_matAction [Fintype κ] (u : H) (M : Matrix ι κ ℝ) (X : κ → H) :
    varMatrix u (matAction M X) = M * varMatrix u X * Mᵀ := by
  rw [varMatrix_def, covMatrix_matAction_left, covMatrix_matAction_right, varMatrix_def,
    Matrix.mul_assoc]

/-- Variance of a sum of uncorrelated families splits additively. -/
theorem varMatrix_add_of_covMatrix_eq_zero (u : H) {X Y : ι → H}
    (h : covMatrix u X Y = 0) :
    varMatrix u (X + Y) = varMatrix u X + varMatrix u Y := by
  have hyx : covMatrix u Y X = 0 := by
    rw [← covMatrix_transpose, h, Matrix.transpose_zero]
  simp [varMatrix_def, h, hyx]

/-- Generalized Schur block cancellation
$\mathrm{Cov}(X, Z) \mathrm{Var}(Z)^+ \mathrm{Var}(Z) = \mathrm{Cov}(X, Z)$. -/
theorem covMatrix_mul_covariancePseudoInverse_mul_varMatrix [Fintype κ] [DecidableEq κ]
    (u : H) (X : ι → H) (Z : κ → H) :
    covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * varMatrix u Z =
      covMatrix u X Z := by
  have hS : (varMatrix u (Sum.elim X Z)).PosSemidef := varMatrix_posSemidef u (Sum.elim X Z)
  have h12 : (varMatrix u (Sum.elim X Z)).toBlocks₁₂ = covMatrix u X Z := by
    ext i j
    rfl
  have h22 : (varMatrix u (Sum.elim X Z)).toBlocks₂₂ = varMatrix u Z := by
    ext i j
    rfl
  simpa only [h12, h22] using hS.toBlocks₁₂_mul_covariancePseudoInverse_mul

/-- Left-transposed generalized Schur block cancellation
$\mathrm{Var}(Z) \mathrm{Var}(Z)^+ \mathrm{Cov}(Z, X) = \mathrm{Cov}(Z, X)$. -/
theorem varMatrix_mul_covariancePseudoInverse_mul_covMatrix [Fintype κ] [DecidableEq κ]
    (u : H) (Z : κ → H) (X : ι → H) :
    varMatrix u Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X =
      covMatrix u Z X := by
  have h := congrArg Matrix.transpose
    (covMatrix_mul_covariancePseudoInverse_mul_varMatrix u X Z)
  have hV : (varMatrix u Z)ᵀ = varMatrix u Z := (varMatrix_isHermitian u Z).eq
  have hP : ((varMatrix u Z).covariancePseudoInverse)ᵀ =
      (varMatrix u Z).covariancePseudoInverse :=
    (Matrix.posSemidef_covariancePseudoInverse (varMatrix u Z)).isHermitian.eq
  simpa only [Matrix.transpose_mul, Matrix.mul_assoc, hV, hP, covMatrix_transpose] using h

/-- Range-projection reproduction on centered families:
$\mathrm{Var}(Z) \mathrm{Var}(Z)^+$ acts as the identity on $\mathrm{vecCenter}\; u\; Z$. -/
theorem matAction_varMatrix_mul_covariancePseudoInverse_vecCenter [Fintype κ] [DecidableEq κ]
    {u : H} (hu : ‖u‖ = 1) (Z : κ → H) :
    matAction (varMatrix u Z * (varMatrix u Z).covariancePseudoInverse) (vecCenter u Z) =
      vecCenter u Z := by
  let P : Matrix κ κ ℝ := varMatrix u Z * (varMatrix u Z).covariancePseudoInverse
  let D : κ → H := matAction P (vecCenter u Z) - vecCenter u Z
  have hPV : P * varMatrix u Z = varMatrix u Z := by
    simpa [P, varMatrix_def, Matrix.mul_assoc] using
      varMatrix_mul_covariancePseudoInverse_mul_covMatrix u Z Z
  have hvar : varMatrix u D = 0 := by
    simp only [D, varMatrix_def, covMatrix_sub_left, covMatrix_sub_right,
      covMatrix_matAction_left, covMatrix_matAction_right,
      covMatrix_vecCenter_left hu, covMatrix_vecCenter_right hu]
    rw [← varMatrix_def, hPV, sub_self, zero_mul, sub_self]
  ext i
  rw [← sub_eq_zero]
  change D i = 0
  apply eq_zero_of_prevision_eq_zero_of_center_eq_zero (u := u)
  · simp [D, prevision_sum, hu]
  · have hnorm : ‖center u (D i)‖ ^ 2 = 0 := by
      have hii := congrFun (congrFun hvar i) i
      simpa [varMatrix_apply, real_inner_self_eq_norm_sq] using hii
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end CovarianceAndVariance

section VectorInnerAndNormSq

section NarrowNormSq

variable {H ι : Type*} [NormedAddCommGroup H] [Fintype ι]

/-- Sum of coordinatewise squared norms $\sum_i \|X_i\|^2$ of an indexed family `X : ι → H`. -/
def vecNormSq (X : ι → H) : ℝ := ∑ i, ‖X i‖ ^ 2

/-- Unfolding equation for `ProbabilityTheory.vecNormSq`. -/
theorem vecNormSq_def (X : ι → H) : vecNormSq X = ∑ i, ‖X i‖ ^ 2 := rfl

/-- Nonnegativity of `ProbabilityTheory.vecNormSq`. -/
theorem vecNormSq_nonneg (X : ι → H) : 0 ≤ vecNormSq X :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖X i‖

end NarrowNormSq

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Coordinatewise Hilbert inner product $\sum_i \langle X_i, Y_i \rangle$ of two indexed
families `X Y : ι → H`. -/
def vecInner (X Y : ι → H) : ℝ := ∑ i, ⟪X i, Y i⟫_ℝ

/-- Unfolding equation for `ProbabilityTheory.vecInner`. -/
theorem vecInner_def (X Y : ι → H) : vecInner X Y = ∑ i, ⟪X i, Y i⟫_ℝ := rfl

/-- Symmetry of `ProbabilityTheory.vecInner`. -/
theorem vecInner_symm (X Y : ι → H) : vecInner X Y = vecInner Y X :=
  Finset.sum_congr rfl fun i _ ↦ real_inner_comm (Y i) (X i)

/-- Expression of `ProbabilityTheory.vecNormSq` as self-inner product `vecInner X X`. -/
theorem vecNormSq_eq_vecInner (X : ι → H) : vecNormSq X = vecInner X X := by
  simp [vecNormSq_def, vecInner_def]

/-- Expansion of `vecNormSq (X + Y)`. -/
theorem vecNormSq_add (X Y : ι → H) :
    vecNormSq (X + Y) = vecNormSq X + 2 * vecInner X Y + vecNormSq Y := by
  simp only [vecNormSq_def, vecInner_def, Pi.add_apply, norm_add_sq_real,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Expansion of `vecNormSq (X - Y)`. -/
theorem vecNormSq_sub (X Y : ι → H) :
    vecNormSq (X - Y) = vecNormSq X - 2 * vecInner X Y + vecNormSq Y := by
  simp only [vecNormSq_def, vecInner_def, Pi.sub_apply, norm_sub_sq_real,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Pythagorean identity for orthogonal indexed families `X, Y : ι → H`. -/
theorem vecNormSq_sub_eq_add_of_vecInner_eq_zero {X Y : ι → H} (h : vecInner X Y = 0) :
    vecNormSq (X - Y) = vecNormSq X + vecNormSq Y := by
  rw [vecNormSq_sub, h, mul_zero, sub_zero]

/-- For a centered family (`vecPrevision u X = 0`), `vecNormSq X` equals the trace of
`varMatrix u X`. -/
theorem vecNormSq_eq_trace_varMatrix_of_vecPrevision_eq_zero (u : H) {X : ι → H}
    (h : vecPrevision u X = 0) : vecNormSq X = (varMatrix u X).trace := by
  have hcoord : ∀ i, center u (X i) = X i := fun i ↦ by
    have hi : prevision u (X i) = 0 := congrFun h i
    rw [center_def, hi, zero_smul, sub_zero]
  simp [vecNormSq_def, Matrix.trace, Matrix.diag, hcoord]

/-- Frobenius Cauchy–Schwarz bound for `ProbabilityTheory.vecNormSq` under
`ProbabilityTheory.matAction`. -/
theorem vecNormSq_matAction_le [Fintype κ] (M : Matrix ι κ ℝ) (Y : κ → H) :
    vecNormSq (matAction M Y) ≤ (∑ i, ∑ j, M i j ^ 2) * vecNormSq Y := by
  rw [vecNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ‖matAction M Y i‖ ^ 2
      = ‖∑ j, M i j • Y j‖ ^ 2 := rfl
    _ ≤ (∑ j, ‖M i j • Y j‖) ^ 2 := by
        gcongr
        exact norm_sum_le Finset.univ fun j ↦ M i j • Y j
    _ = (∑ j, |M i j| * ‖Y j‖) ^ 2 := by
        simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (∑ j, |M i j| ^ 2) * (∑ j, ‖Y j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |M i j|) (fun j ↦ ‖Y j‖)
    _ = (∑ j, M i j ^ 2) * vecNormSq Y := by
        simp_rw [sq_abs, vecNormSq_def]

end VectorInnerAndNormSq

section LpBridge

variable {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Canonical $L^2(\Omega, \mathcal{F}, \mu)$ unit constant function
$\mu(\Omega)^{-1/2} \mathbf{1}_{\Omega}$ for a finite measure $\mu$. -/
noncomputable def lpUnit [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  Lp.const 2 μ (Real.sqrt (μ.real Set.univ))⁻¹

/-- Unfolding equation for `ProbabilityTheory.lpUnit`. -/
theorem lpUnit_def [IsFiniteMeasure μ] :
    lpUnit μ = Lp.const 2 μ (Real.sqrt (μ.real Set.univ))⁻¹ := rfl

/-- On any nonzero finite measure space, `ProbabilityTheory.lpUnit` has $L^2(\mu)$ norm `1`. -/
theorem norm_lpUnit_eq_one [IsFiniteMeasure μ] [NeZero μ] : ‖lpUnit μ‖ = 1 := by
  rw [lpUnit_def, Lp.norm_const 2 μ (Real.sqrt (μ.real Set.univ))⁻¹ two_ne_zero]
  have hpos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (measure_ne_top μ Set.univ)
  have hsqrt : 0 < Real.sqrt (μ.real Set.univ) := Real.sqrt_pos.mpr hpos
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le)]
  have hpow : μ.real Set.univ ^ (1 / (2 : ENNReal).toReal) = Real.sqrt (μ.real Set.univ) := by
    rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  rw [hpow, inv_mul_cancel₀ hsqrt.ne']

private lemma coeFn_lpUnit_of_isProbabilityMeasure [IsProbabilityMeasure μ] :
    ⇑(lpUnit μ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have h : (Real.sqrt (μ.real Set.univ))⁻¹ = 1 := by simp [probReal_univ]
  rw [lpUnit_def, h]
  exact Lp.coeFn_const 2 μ 1

/-- On a probability space, Bayes linear prevision with respect to `ProbabilityTheory.lpUnit`
equals the expectation integral $\int f\,\mathrm{d}\mu$. -/
theorem prevision_lpUnit_eq_integral [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) :
    prevision (lpUnit μ) f = ∫ ω, f ω ∂μ := by
  rw [prevision_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpUnit_of_isProbabilityMeasure μ] with ω hω
  simp [hω]

private lemma coeFn_center_lpUnit [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) :
    ⇑(center (lpUnit μ) f) =ᵐ[μ] fun ω ↦ f ω - ∫ ω', f ω' ∂μ := by
  filter_upwards [Lp.coeFn_sub f (prevision (lpUnit μ) f • lpUnit μ),
    Lp.coeFn_smul (prevision (lpUnit μ) f) (lpUnit μ),
    coeFn_lpUnit_of_isProbabilityMeasure μ] with ω hsub hsmul h1
  rw [center_def, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, mul_one,
    prevision_lpUnit_eq_integral]

/-- On a probability space, `ProbabilityTheory.covMatrix` with respect to
`ProbabilityTheory.lpUnit` equals the $L^2(\mu)$ covariance integral
$\int (X_i - \int X_i\,\mathrm{d}\mu)(Y_j - \int Y_j\,\mathrm{d}\mu)\,\mathrm{d}\mu$. -/
theorem covMatrix_lpUnit_eq_integral [IsProbabilityMeasure μ]
    (X : ι → Lp ℝ 2 μ) (Y : κ → Lp ℝ 2 μ) (i : ι) (j : κ) :
    covMatrix (lpUnit μ) X Y i j =
      ∫ ω, (X i ω - ∫ ω', X i ω' ∂μ) * (Y j ω - ∫ ω', Y j ω' ∂μ) ∂μ := by
  rw [covMatrix_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_center_lpUnit μ (X i), coeFn_center_lpUnit μ (Y j)] with ω hX hY
  simp [hX, hY, mul_comm]

end LpBridge

end ProbabilityTheory
