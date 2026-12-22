module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Iwasawa Decomposition of Invertible Real Matrices

This module formalizes unipotent upper-triangular matrices and the Iwasawa (`KAN`) decomposition
`Q = R * diagonal d * Z` of invertible real matrices `Q ∈ GL_n(ℝ)`, where `R ∈ O(n)`,
`d : Fin n → ℝ` has strictly positive entries, and `Z` is unipotent upper-triangular. It builds
explicit Gram–Schmidt factors `(iwasawaOrthogonal Q, iwasawaDiag Q, iwasawaUnipotent Q)`,
proves existence for every matrix with unit determinant and uniqueness of the triple `(R, d, Z)`,
derives determinant and `SO(n)` corollaries, computes leading principal Gram determinants in terms
of `d`, and establishes the diagonal logarithmic derivative identity `d'_i = (Rᵀ A R)_{i,i} d_i`
along smooth flows `Q'(t) = A(t) Q(t)`.

## Main declarations

* `Matrix.IsUnipotentUpperTriangular`, `Matrix.isUnipotentUpperTriangular_def`,
  `Matrix.isUnipotentUpperTriangular_one`, `Matrix.isUnipotentUpperTriangular_diag_apply`,
  `Matrix.IsUnipotentUpperTriangular.det_eq_one`, `Matrix.IsUnipotentUpperTriangular.mul`,
  `Matrix.IsUnipotentUpperTriangular.inv`: unipotent upper-triangular matrices (`Z_{i,j} = 0` for
  `j < i` and `Z_{i,i} = 1`), determinant `1`, and group closure under multiplication and
  inversion.
* `Matrix.IsIwasawaDecomposition`, `Matrix.isIwasawaDecomposition_def`,
  `Matrix.IsIwasawaDecomposition.one`: the Iwasawa decomposition predicate `Q = R * diagonal d * Z`
  with `R ∈ orthogonalGroup (Fin n) ℝ`, `∀ i, 0 < d i`, and `Z.IsUnipotentUpperTriangular`.
* `Matrix.iwasawaOrthogonal`, `Matrix.iwasawaDiag`, `Matrix.iwasawaUnipotent`,
  `Matrix.isIwasawaDecomposition_of_isUnit_det`: constructive Gram–Schmidt Iwasawa factors and
  existence whenever `IsUnit Q.det`.
* `Matrix.IsIwasawaDecomposition.eq_of_isIwasawaDecomposition`, `Matrix.iwasawaOrthogonal_one`,
  `Matrix.iwasawaDiag_one`, `Matrix.iwasawaUnipotent_one`: uniqueness of `(R, d, Z)` and
  evaluation on the identity matrix.
* `Matrix.IsIwasawaDecomposition.det_eq_mul_prod`,
  `Matrix.IsIwasawaDecomposition.mem_specialOrthogonalGroup_of_det_pos`,
  `Matrix.IsIwasawaDecomposition.prod_diag_eq_one_of_det_eq_one`: determinant factorization,
  `SO(n)` membership when `0 < Q.det`, and unit-product condition when `Q.det = 1`.
* `Matrix.IsIwasawaDecomposition.gram_leading_det`: leading `k × k` Gram determinant formula
  `∏ i : Fin k, (d (Fin.castLE hk i)) ^ 2`.
* `Matrix.IsIwasawaDecomposition.hasDerivAt_diag`: variational formula
  `d' i = ((R t)ᵀ * A t * R t) i i * d t i` when `HasDerivAt Q (A t * Q t) t` and `Z'` is strictly
  upper-triangular.

## References

* A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K. P. Zybin, *Material surfaces in stochastic flows:
  integrals of motion and intermittency*, arXiv:2212.10253 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Unipotent upper-triangular matrices -/

section UnipotentUpperTriangular

/-- A square matrix `Z` indexed by a linearly ordered type `n` over a semiring `R` is
**unipotent upper-triangular** if it is upper-triangular (`Z i j = 0` whenever `j < i`) and every
diagonal entry equals `1`. -/
def IsUnipotentUpperTriangular {n : Type*} [LinearOrder n] {R : Type*} [Semiring R]
    (Z : Matrix n n R) : Prop :=
  Z.IsUpperTriangular ∧ ∀ i, Z i i = 1

/-- Definitional expansion of `Matrix.IsUnipotentUpperTriangular`. -/
theorem isUnipotentUpperTriangular_def {n : Type*} [LinearOrder n] {R : Type*} [Semiring R]
    (Z : Matrix n n R) :
    Z.IsUnipotentUpperTriangular ↔ Z.IsUpperTriangular ∧ ∀ i, Z i i = 1 :=
  Iff.rfl

/-- The identity matrix is unipotent upper-triangular. -/
@[simp]
theorem isUnipotentUpperTriangular_one {n : Type*} [LinearOrder n] {R : Type*} [Semiring R] :
    IsUnipotentUpperTriangular (1 : Matrix n n R) :=
  ⟨blockTriangular_one, fun i ↦ one_apply_eq i⟩

/-- Every diagonal entry of a unipotent upper-triangular matrix equals `1`. -/
theorem isUnipotentUpperTriangular_diag_apply {n : Type*} [LinearOrder n] {R : Type*} [Semiring R]
    {Z : Matrix n n R} (hZ : Z.IsUnipotentUpperTriangular) (i : n) :
    Z i i = 1 :=
  hZ.2 i

/-- Every `(i, i)` entry of a unipotent upper-triangular matrix equals `1`. -/
theorem IsUnipotentUpperTriangular.apply_diag {n : Type*} [LinearOrder n] {R : Type*} [Semiring R]
    {Z : Matrix n n R} (hZ : Z.IsUnipotentUpperTriangular) (i : n) :
    Z i i = 1 :=
  hZ.2 i

/-- A unipotent upper-triangular matrix is upper-triangular. -/
theorem IsUnipotentUpperTriangular.isUpperTriangular {n : Type*} [LinearOrder n] {R : Type*}
    [Semiring R] {Z : Matrix n n R} (hZ : Z.IsUnipotentUpperTriangular) :
    Z.IsUpperTriangular :=
  hZ.1

/-- Strictly subdiagonal entries of a unipotent upper-triangular matrix vanish. -/
theorem IsUnipotentUpperTriangular.apply_of_lt {n : Type*} [LinearOrder n] {R : Type*} [Semiring R]
    {Z : Matrix n n R} (hZ : Z.IsUnipotentUpperTriangular) {i j : n} (hij : j < i) :
    Z i j = 0 :=
  hZ.1 hij

/-- Two unipotent upper-triangular matrices that agree strictly above the diagonal are equal. -/
theorem IsUnipotentUpperTriangular.ext {n : Type*} [LinearOrder n] {R : Type*} [Semiring R]
    {Z₁ Z₂ : Matrix n n R} (h₁ : Z₁.IsUnipotentUpperTriangular)
    (h₂ : Z₂.IsUnipotentUpperTriangular) (h : ∀ i j, i < j → Z₁ i j = Z₂ i j) :
    Z₁ = Z₂ := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · rw [h₁.2 i, h₂.2 i]
  · rw [h₁.1 hij, h₂.1 hij]

/-- Principal submatrices along a strictly monotone index map preserve unipotent
upper-triangularity. -/
theorem IsUnipotentUpperTriangular.submatrix {m n : Type*} [LinearOrder m] [LinearOrder n]
    {R : Type*} [Semiring R] {Z : Matrix n n R} (hZ : Z.IsUnipotentUpperTriangular)
    {f : m → n} (hf : StrictMono f) :
    (Z.submatrix f f).IsUnipotentUpperTriangular :=
  ⟨fun _ _ hij ↦ hZ.1 (hf hij), fun i ↦ hZ.2 (f i)⟩

/-- A finite unipotent upper-triangular matrix over a commutative ring has determinant `1`. -/
theorem IsUnipotentUpperTriangular.det_eq_one {n : Type*} [LinearOrder n] [Fintype n]
    [DecidableEq n] {R : Type*} [CommRing R] {Z : Matrix n n R}
    (hZ : Z.IsUnipotentUpperTriangular) :
    Z.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hZ.1]
  exact Finset.prod_eq_one fun i _ ↦ hZ.2 i

/-- A finite unipotent upper-triangular matrix over a commutative ring has unit determinant. -/
theorem IsUnipotentUpperTriangular.isUnit_det {n : Type*} [LinearOrder n] [Fintype n]
    [DecidableEq n] {R : Type*} [CommRing R] {Z : Matrix n n R}
    (hZ : Z.IsUnipotentUpperTriangular) :
    IsUnit Z.det := by
  rw [hZ.det_eq_one]
  exact isUnit_one

/-- Unipotent upper-triangular matrices are closed under matrix multiplication. -/
theorem IsUnipotentUpperTriangular.mul {n : Type*} [LinearOrder n] [Fintype n] {R : Type*}
    [Semiring R] {Z₁ Z₂ : Matrix n n R} (h₁ : Z₁.IsUnipotentUpperTriangular)
    (h₂ : Z₂.IsUnipotentUpperTriangular) :
    (Z₁ * Z₂).IsUnipotentUpperTriangular := by
  refine ⟨h₁.1.mul h₂.1, fun i ↦ ?_⟩
  rw [mul_apply_diag_of_isUpperTriangular h₁.1 h₂.1 i, h₁.2 i, h₂.2 i, mul_one]

/-- Unipotent upper-triangular matrices over a field are closed under matrix inversion. -/
theorem IsUnipotentUpperTriangular.inv {n : Type*} [LinearOrder n] [Fintype n] [DecidableEq n]
    {R : Type*} [Field R] {Z : Matrix n n R} (hZ : Z.IsUnipotentUpperTriangular) :
    Z⁻¹.IsUnipotentUpperTriangular := by
  have hdet : IsUnit (@Matrix.det n (LinearOrder.toDecidableEq) _ R _ Z) := by
    convert hZ.isUnit_det
  refine ⟨?_, fun i ↦ ?_⟩
  · convert hZ.1.inv hdet
  · have hdiag := hZ.1.inv_apply_diag hdet i
    rw [hZ.2 i, Ring.inverse_one] at hdiag
    convert hdiag

end UnipotentUpperTriangular

/-! ### 2. Iwasawa decomposition predicate and Gram–Schmidt construction -/

section IwasawaDefinition

/-- A factorization `Q = R * Matrix.diagonal d * Z` of a real `n × n` matrix `Q` is an
**Iwasawa decomposition** if `R` is orthogonal, every diagonal entry `d i` is strictly positive,
and `Z` is unipotent upper-triangular. -/
def IsIwasawaDecomposition {n : ℕ} (Q R : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i, 0 < d i) ∧
    Z.IsUnipotentUpperTriangular ∧ Q = R * Matrix.diagonal d * Z

/-- Definitional expansion of `Matrix.IsIwasawaDecomposition`. -/
theorem isIwasawaDecomposition_def {n : ℕ} (Q R : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    IsIwasawaDecomposition Q R d Z ↔
      R ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i, 0 < d i) ∧
        Z.IsUnipotentUpperTriangular ∧ Q = R * Matrix.diagonal d * Z :=
  Iff.rfl

/-- The orthogonal factor of an Iwasawa decomposition belongs to `O(n)`. -/
theorem IsIwasawaDecomposition.orthogonal_mem {n : ℕ} {Q R : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ} (h : IsIwasawaDecomposition Q R d Z) :
    R ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  h.1

/-- The diagonal entries of an Iwasawa decomposition are strictly positive. -/
theorem IsIwasawaDecomposition.diag_pos {n : ℕ} {Q R : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ} (h : IsIwasawaDecomposition Q R d Z)
    (i : Fin n) :
    0 < d i :=
  h.2.1 i

/-- The unipotent factor of an Iwasawa decomposition is unipotent upper-triangular. -/
theorem IsIwasawaDecomposition.unipotent {n : ℕ} {Q R : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ} (h : IsIwasawaDecomposition Q R d Z) :
    Z.IsUnipotentUpperTriangular :=
  h.2.2.1

/-- The matrix factorization identity `Q = R * Matrix.diagonal d * Z`. -/
theorem IsIwasawaDecomposition.eq_mul {n : ℕ} {Q R : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ} (h : IsIwasawaDecomposition Q R d Z) :
    Q = R * Matrix.diagonal d * Z :=
  h.2.2.2

/-- The identity matrix has the trivial Iwasawa decomposition `(1, fun _ ↦ 1, 1)`. -/
theorem IsIwasawaDecomposition.one (n : ℕ) :
    IsIwasawaDecomposition (1 : Matrix (Fin n) (Fin n) ℝ) 1 (fun _ ↦ 1) 1 :=
  ⟨one_mem _, fun _ ↦ zero_lt_one, isUnipotentUpperTriangular_one, by simp⟩

private noncomputable def iwasawaColVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Q i j)

private lemma iwasawaFinrank (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
  simp

private noncomputable def iwasawaGSBasis {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  InnerProductSpace.gramSchmidtOrthonormalBasis (iwasawaFinrank n) (iwasawaColVec Q)

/-- The orthogonal factor `R ∈ O(n)` produced by columnwise Gram–Schmidt orthonormalization of
`Q` when `IsUnit Q.det`, and `1` otherwise. -/
noncomputable def iwasawaOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if IsUnit Q.det then Matrix.of fun i j ↦ (iwasawaGSBasis Q j).ofLp i else 1

/-- The strictly positive diagonal vector `d : Fin n → ℝ` produced by columnwise Gram–Schmidt
orthonormalization of `Q` when `IsUnit Q.det`, and `fun _ ↦ 1` otherwise. -/
noncomputable def iwasawaDiag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ := by
  classical
  exact if IsUnit Q.det then fun i ↦ ⟪iwasawaGSBasis Q i, iwasawaColVec Q i⟫_ℝ else fun _ ↦ 1

/-- The unipotent upper-triangular factor `Z` produced by columnwise Gram–Schmidt
orthonormalization of `Q` when `IsUnit Q.det`, and `1` otherwise. -/
noncomputable def iwasawaUnipotent {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if IsUnit Q.det then
    Matrix.of fun i j ↦ (iwasawaDiag Q i)⁻¹ * ⟪iwasawaGSBasis Q i, iwasawaColVec Q j⟫_ℝ
  else 1

/-- When `Q` does not have unit determinant, `iwasawaOrthogonal Q = 1`. -/
theorem iwasawaOrthogonal_of_not_isUnit_det {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ¬ IsUnit Q.det) :
    iwasawaOrthogonal Q = 1 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hQ

/-- When `Q` does not have unit determinant, `iwasawaDiag Q = fun _ ↦ 1`. -/
theorem iwasawaDiag_of_not_isUnit_det {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ¬ IsUnit Q.det) :
    iwasawaDiag Q = fun _ ↦ 1 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hQ

/-- When `Q` does not have unit determinant, `iwasawaUnipotent Q = 1`. -/
theorem iwasawaUnipotent_of_not_isUnit_det {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ¬ IsUnit Q.det) :
    iwasawaUnipotent Q = 1 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hQ

private lemma iwasawaColVec_linearIndependent {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q.det) :
    LinearIndependent ℝ (iwasawaColVec Q) := by
  have hcols : LinearIndependent ℝ Q.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hQ.ne_zero
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  exact hcols.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

private lemma iwasawaDiag_eq_norm_gramSchmidt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q.det) (i : Fin n) :
    iwasawaDiag Q i = ‖InnerProductSpace.gramSchmidt ℝ (iwasawaColVec Q) i‖ := by
  classical
  have hli : LinearIndependent ℝ (iwasawaColVec Q) := iwasawaColVec_linearIndependent hQ
  have hunit : ‖InnerProductSpace.gramSchmidtNormed ℝ (iwasawaColVec Q) i‖ = 1 :=
    InnerProductSpace.gramSchmidtNormed_unit_length i hli
  have hne : InnerProductSpace.gramSchmidtNormed ℝ (iwasawaColVec Q) i ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hunit
    exact zero_ne_one hunit
  have hgs : iwasawaGSBasis Q i =
      (‖InnerProductSpace.gramSchmidt ℝ (iwasawaColVec Q) i‖⁻¹) •
        InnerProductSpace.gramSchmidt ℝ (iwasawaColVec Q) i := by
    simpa [iwasawaGSBasis, InnerProductSpace.gramSchmidtNormed] using
      InnerProductSpace.gramSchmidtOrthonormalBasis_apply (iwasawaFinrank n) hne
  have hinner : ⟪InnerProductSpace.gramSchmidt ℝ (iwasawaColVec Q) i, iwasawaColVec Q i⟫_ℝ =
      ‖InnerProductSpace.gramSchmidt ℝ (iwasawaColVec Q) i‖ ^ 2 := by
    conv_rhs => rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [InnerProductSpace.gramSchmidt_def' ℝ (iwasawaColVec Q) i]
    rw [inner_add_right, inner_sum]
    have hsum0 : ∑ k ∈ Finset.Iio i,
        ⟪InnerProductSpace.gramSchmidt ℝ (iwasawaColVec Q) i,
          (ℝ ∙ InnerProductSpace.gramSchmidt ℝ (iwasawaColVec Q) k).starProjection
            (iwasawaColVec Q i)⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Submodule.starProjection_singleton, inner_smul_right,
        InnerProductSpace.gramSchmidt_orthogonal ℝ (iwasawaColVec Q) (Finset.mem_Iio.mp hk).ne',
        mul_zero]
    rw [hsum0, add_zero]
  simp only [iwasawaDiag, hQ, ↓reduceIte]
  rw [hgs, real_inner_smul_left, hinner, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hli)), one_mul]

/-- Every real `n × n` matrix with unit determinant admits an Iwasawa decomposition given by its
Gram–Schmidt factors `(iwasawaOrthogonal Q, iwasawaDiag Q, iwasawaUnipotent Q)`. -/
theorem isIwasawaDecomposition_of_isUnit_det {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q.det) :
    IsIwasawaDecomposition Q (iwasawaOrthogonal Q) (iwasawaDiag Q) (iwasawaUnipotent Q) := by
  classical
  have hli : LinearIndependent ℝ (iwasawaColVec Q) := iwasawaColVec_linearIndependent hQ
  have hR_orth : iwasawaOrthogonal Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    simp only [iwasawaOrthogonal, hQ, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    have hinner : ⟪iwasawaGSBasis Q i, iwasawaGSBasis Q j⟫_ℝ =
        ∑ k : Fin n, (iwasawaGSBasis Q i).ofLp k * (iwasawaGSBasis Q j).ofLp k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm]
    rw [← hinner, orthonormal_iff_ite.mp (iwasawaGSBasis Q).orthonormal i j, Matrix.one_apply]
  have hd_pos : ∀ i, 0 < iwasawaDiag Q i := by
    intro i
    rw [iwasawaDiag_eq_norm_gramSchmidt hQ i]
    exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hli)
  have hZ_uni : (iwasawaUnipotent Q).IsUnipotentUpperTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [iwasawaUnipotent, hQ, ↓reduceIte, Matrix.of_apply]
      have htri : ⟪iwasawaGSBasis Q i, iwasawaColVec Q j⟫_ℝ = 0 :=
        InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular (iwasawaFinrank n)
          (iwasawaColVec Q) hij
      rw [htri, mul_zero]
    · simp only [iwasawaUnipotent, hQ, ↓reduceIte, Matrix.of_apply]
      have hd_eq : ⟪iwasawaGSBasis Q i, iwasawaColVec Q i⟫_ℝ = iwasawaDiag Q i := by
        simp only [iwasawaDiag, hQ, ↓reduceIte]
      rw [hd_eq, inv_mul_cancel₀ (hd_pos i).ne']
  have hQ_eq : Q = iwasawaOrthogonal Q * Matrix.diagonal (iwasawaDiag Q) * iwasawaUnipotent Q := by
    ext r c
    have hrepr := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp r)
      ((iwasawaGSBasis Q).sum_repr (iwasawaColVec Q c))
    simp only [iwasawaColVec, WithLp.ofLp_sum, WithLp.ofLp_smul,
      OrthonormalBasis.repr_apply_apply] at hrepr
    rw [Finset.sum_apply] at hrepr
    rw [← hrepr, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · change ⟪iwasawaGSBasis Q k, iwasawaColVec Q c⟫_ℝ * (iwasawaGSBasis Q k).ofLp r =
        iwasawaOrthogonal Q r k * Matrix.diagonal (iwasawaDiag Q) k k * iwasawaUnipotent Q k c
      simp only [iwasawaOrthogonal, iwasawaUnipotent, hQ, ↓reduceIte, Matrix.of_apply,
        Matrix.diagonal_apply_eq]
      calc
        ⟪iwasawaGSBasis Q k, iwasawaColVec Q c⟫_ℝ * (iwasawaGSBasis Q k).ofLp r =
            (iwasawaGSBasis Q k).ofLp r * (iwasawaDiag Q k * (iwasawaDiag Q k)⁻¹) *
              ⟪iwasawaGSBasis Q k, iwasawaColVec Q c⟫_ℝ := by
          rw [mul_inv_cancel₀ (hd_pos k).ne', mul_one, mul_comm]
        _ = (iwasawaGSBasis Q k).ofLp r * iwasawaDiag Q k *
              ((iwasawaDiag Q k)⁻¹ * ⟪iwasawaGSBasis Q k, iwasawaColVec Q c⟫_ℝ) := by
          simp only [mul_assoc]
    · intro l _ hlk
      simp [hlk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  exact ⟨hR_orth, hd_pos, hZ_uni, hQ_eq⟩

end IwasawaDefinition

/-! ### 3. Uniqueness, determinant corollaries, and leading Gram minors -/

section UniquenessAndDeterminants

private lemma diagonal_mul_diagonal_inv_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [(hd i).ne']
  · simp [hij]

private lemma diagonal_inv_mul_diagonal_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [(hd i).ne']
  · simp [hij]

private lemma eq_one_of_isUpperTriangular_of_diag_pos_of_transpose_mul_self_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hUtri : U.IsUpperTriangular) (hUdiag : ∀ i, 0 < U i i)
    (hUorth : Uᵀ * U = 1) :
    U = 1 := by
  have hcol : ∀ k : ℕ, (hk : k < n) → ∀ r : Fin n,
      U r ⟨k, hk⟩ = (1 : Matrix (Fin n) (Fin n) ℝ) r ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk r
      let j : Fin n := ⟨k, hk⟩
      have habove : ∀ i : Fin n, i < j → U i j = 0 := by
        intro i hij
        have horth_ij : (Uᵀ * U) i j = 0 := by
          rw [hUorth, Matrix.one_apply_ne hij.ne]
        rw [Matrix.mul_apply, Finset.sum_eq_single i] at horth_ij
        · have hii : U i i = 1 := by
            have := ih i.val hij i.isLt i
            simpa using this
          simpa [hii] using horth_ij
        · intro s _ hsi
          have hsi_eq : U s i = 0 := by
            have := ih i.val hij i.isLt s
            simpa [Matrix.one_apply_ne hsi] using this
          simp [hsi_eq]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hoff : ∀ s : Fin n, s ≠ j → U s j = 0 := by
        intro s hsj
        rcases lt_trichotomy s j with hs | rfl | hs
        · exact habove s hs
        · exact absurd rfl hsj
        · exact hUtri hs
      have hdiag_sq : U j j * U j j = 1 := by
        have horth_jj : (Uᵀ * U) j j = 1 := by
          rw [hUorth, Matrix.one_apply_eq]
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at horth_jj
        · simpa using horth_jj
        · intro s _ hsj
          simp [hoff s hsj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hjj : U j j = 1 := by
        have hpos : 0 < U j j := hUdiag j
        nlinarith
      by_cases hrj : r = j
      · subst hrj
        simpa [j] using hjj
      · simpa [j, Matrix.one_apply_ne hrj] using hoff r hrj
  ext r j
  exact hcol j.val j.isLt r

/-- **Uniqueness of the Iwasawa decomposition**: if `Q = R₁ * diagonal d₁ * Z₁` and
`Q = R₂ * diagonal d₂ * Z₂` are two Iwasawa decompositions of the same real matrix `Q`, then
`R₁ = R₂`, `d₁ = d₂`, and `Z₁ = Z₂`. -/
theorem IsIwasawaDecomposition.eq_of_isIwasawaDecomposition {n : ℕ}
    {Q R₁ R₂ : Matrix (Fin n) (Fin n) ℝ} {d₁ d₂ : Fin n → ℝ} {Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsIwasawaDecomposition Q R₁ d₁ Z₁) (h₂ : IsIwasawaDecomposition Q R₂ d₂ Z₂) :
    R₁ = R₂ ∧ d₁ = d₂ ∧ Z₁ = Z₂ := by
  obtain ⟨hR₁, hd₁, hZ₁, hQ₁⟩ := h₁
  obtain ⟨hR₂, hd₂, hZ₂, hQ₂⟩ := h₂
  have hR₁_orth : R₁ᵀ * R₁ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR₁
  have hR₂_orth : R₂ᵀ * R₂ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR₂
  have hR₂_orth' : R₂ * R₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hR₂
  have hZ₁_inv : Z₁ * Z₁⁻¹ = 1 := Matrix.mul_nonsing_inv Z₁ hZ₁.isUnit_det
  have hZ₁_inv' : Z₁⁻¹ * Z₁ = 1 := Matrix.nonsing_inv_mul Z₁ hZ₁.isUnit_det
  have hD₁_inv : Matrix.diagonal d₁ * Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) = 1 :=
    diagonal_mul_diagonal_inv_of_pos hd₁
  have hD₁_inv' : Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Matrix.diagonal d₁ = 1 :=
    diagonal_inv_mul_diagonal_of_pos hd₁
  let U : Matrix (Fin n) (Fin n) ℝ := R₂ᵀ * R₁
  let D₁inv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (d₁ i)⁻¹)
  have hU_eq : U = Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) * D₁inv := by
    have h12 : R₁ * Matrix.diagonal d₁ * Z₁ = R₂ * Matrix.diagonal d₂ * Z₂ := hQ₁.symm.trans hQ₂
    calc
      U = R₂ᵀ * (R₁ * (Matrix.diagonal d₁ * D₁inv)) := by
        change R₂ᵀ * R₁ = R₂ᵀ * (R₁ * (Matrix.diagonal d₁ * Matrix.diagonal (fun i ↦ (d₁ i)⁻¹)))
        rw [hD₁_inv, Matrix.mul_one]
      _ = R₂ᵀ * (R₁ * (Matrix.diagonal d₁ * (Z₁ * Z₁⁻¹) * D₁inv)) := by
        rw [hZ₁_inv, Matrix.mul_one]
      _ = R₂ᵀ * (R₁ * Matrix.diagonal d₁ * Z₁) * Z₁⁻¹ * D₁inv := by
        simp only [Matrix.mul_assoc]
      _ = R₂ᵀ * (R₂ * Matrix.diagonal d₂ * Z₂) * Z₁⁻¹ * D₁inv := by rw [h12]
      _ = (R₂ᵀ * R₂) * Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) * D₁inv := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) * D₁inv := by
        rw [hR₂_orth, Matrix.one_mul]
  have hZ₂Z₁inv : (Z₂ * Z₁⁻¹).IsUnipotentUpperTriangular := hZ₂.mul hZ₁.inv
  have hUtri : U.IsUpperTriangular := by
    rw [hU_eq]
    exact ((blockTriangular_diagonal d₂).mul hZ₂Z₁inv.1).mul (blockTriangular_diagonal _)
  have hUdiag : ∀ i, 0 < U i i := by
    intro i
    rw [hU_eq, mul_apply_diag_of_isUpperTriangular
      ((blockTriangular_diagonal d₂).mul hZ₂Z₁inv.1) (blockTriangular_diagonal _) i,
      mul_apply_diag_of_isUpperTriangular (blockTriangular_diagonal d₂) hZ₂Z₁inv.1 i]
    simp only [Matrix.diagonal_apply_eq, hZ₂Z₁inv.2 i, mul_one]
    exact mul_pos (hd₂ i) (inv_pos.mpr (hd₁ i))
  have hUorth : Uᵀ * U = 1 := by
    calc
      Uᵀ * U = R₁ᵀ * (R₂ * R₂ᵀ) * R₁ := by simp [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R₁ᵀ * R₁ := by rw [hR₂_orth', Matrix.mul_one]
      _ = 1 := hR₁_orth
  have hU_one : U = 1 :=
    eq_one_of_isUpperTriangular_of_diag_pos_of_transpose_mul_self_eq_one hUtri hUdiag hUorth
  have hR_eq : R₁ = R₂ := by
    calc
      R₁ = R₂ * (R₂ᵀ * R₁) := by rw [← Matrix.mul_assoc, hR₂_orth', Matrix.one_mul]
      _ = R₂ * U := rfl
      _ = R₂ := by rw [hU_one, Matrix.mul_one]
  have hDZ : Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) = Matrix.diagonal d₁ := by
    calc
      Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) =
          Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) * (D₁inv * Matrix.diagonal d₁) := by
        change Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) =
          Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) *
            (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Matrix.diagonal d₁)
        rw [hD₁_inv', Matrix.mul_one]
      _ = (Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹) * D₁inv) * Matrix.diagonal d₁ := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d₁ := by rw [← hU_eq]
      _ = Matrix.diagonal d₁ := by rw [hU_one, Matrix.one_mul]
  have hd_eq : d₁ = d₂ := by
    ext i
    have hdiag_i := congrFun (congrFun hDZ i) i
    rw [mul_apply_diag_of_isUpperTriangular (blockTriangular_diagonal d₂) hZ₂Z₁inv.1 i] at hdiag_i
    simpa [hZ₂Z₁inv.2 i] using hdiag_i.symm
  have hZ_eq : Z₁ = Z₂ := by
    have hZ₂Z₁inv_one : Z₂ * Z₁⁻¹ = 1 := by
      calc
        Z₂ * Z₁⁻¹ = D₁inv * (Matrix.diagonal d₁ * (Z₂ * Z₁⁻¹)) := by
          change Z₂ * Z₁⁻¹ =
            Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * (Matrix.diagonal d₁ * (Z₂ * Z₁⁻¹))
          rw [← Matrix.mul_assoc, hD₁_inv', Matrix.one_mul]
        _ = D₁inv * (Matrix.diagonal d₂ * (Z₂ * Z₁⁻¹)) := by rw [hd_eq]
        _ = D₁inv * Matrix.diagonal d₁ := by rw [hDZ]
        _ = 1 := hD₁_inv'
    calc
      Z₁ = (Z₂ * Z₁⁻¹) * Z₁ := by rw [hZ₂Z₁inv_one, Matrix.one_mul]
      _ = Z₂ := by rw [Matrix.mul_assoc, hZ₁_inv', Matrix.mul_one]
  exact ⟨hR_eq, hd_eq, hZ_eq⟩

/-- The Gram–Schmidt orthogonal factor of the identity matrix is `1`. -/
@[simp]
theorem iwasawaOrthogonal_one (n : ℕ) :
    iwasawaOrthogonal (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  ((isIwasawaDecomposition_of_isUnit_det
    (by rw [Matrix.det_one]; exact isUnit_one)).eq_of_isIwasawaDecomposition
    (IsIwasawaDecomposition.one n)).1

/-- The Gram–Schmidt diagonal vector of the identity matrix is `fun _ ↦ 1`. -/
@[simp]
theorem iwasawaDiag_one (n : ℕ) :
    iwasawaDiag (1 : Matrix (Fin n) (Fin n) ℝ) = fun _ ↦ 1 :=
  ((isIwasawaDecomposition_of_isUnit_det
    (by rw [Matrix.det_one]; exact isUnit_one)).eq_of_isIwasawaDecomposition
    (IsIwasawaDecomposition.one n)).2.1

/-- The Gram–Schmidt unipotent factor of the identity matrix is `1`. -/
@[simp]
theorem iwasawaUnipotent_one (n : ℕ) :
    iwasawaUnipotent (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  ((isIwasawaDecomposition_of_isUnit_det
    (by rw [Matrix.det_one]; exact isUnit_one)).eq_of_isIwasawaDecomposition
    (IsIwasawaDecomposition.one n)).2.2

/-- The determinant of `Q` in an Iwasawa decomposition equals `R.det * ∏ i, d i`. -/
theorem IsIwasawaDecomposition.det_eq_mul_prod {n : ℕ}
    {Q R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsIwasawaDecomposition Q R d Z) :
    Q.det = R.det * ∏ i, d i := by
  rw [h.2.2.2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, h.2.2.1.det_eq_one, mul_one]

/-- Any matrix admitting an Iwasawa decomposition has unit determinant. -/
theorem IsIwasawaDecomposition.isUnit_det {n : ℕ}
    {Q R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsIwasawaDecomposition Q R d Z) :
    IsUnit Q.det := by
  have hR_orth : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h.1
  have hR_det_sq : R.det * R.det = 1 := by
    calc
      R.det * R.det = (R * Rᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
      _ = 1 := by rw [hR_orth, Matrix.det_one]
  have hR_unit : IsUnit R.det := ⟨⟨R.det, R.det, hR_det_sq, hR_det_sq⟩, rfl⟩
  have hd_unit : IsUnit (∏ i, d i) :=
    Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (h.2.1 i).ne')
  rw [h.det_eq_mul_prod]
  exact hR_unit.mul hd_unit

/-- Any matrix admitting an Iwasawa decomposition has nonzero determinant. -/
theorem IsIwasawaDecomposition.det_ne_zero {n : ℕ}
    {Q R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsIwasawaDecomposition Q R d Z) :
    Q.det ≠ 0 :=
  h.isUnit_det.ne_zero

/-- If `0 < Q.det`, then the orthogonal factor `R` of any Iwasawa decomposition of `Q` belongs to
the special orthogonal group `SO(n)`. -/
theorem IsIwasawaDecomposition.mem_specialOrthogonalGroup_of_det_pos {n : ℕ}
    {Q R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsIwasawaDecomposition Q R d Z) (hQ : 0 < Q.det) :
    R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  refine ⟨h.1, ?_⟩
  have hR_orth : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h.1
  have hR_det_sq : R.det * R.det = 1 := by
    calc
      R.det * R.det = (R * Rᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
      _ = 1 := by rw [hR_orth, Matrix.det_one]
  have hd_pos : 0 < ∏ i, d i := Finset.prod_pos fun i _ ↦ h.2.1 i
  rw [h.det_eq_mul_prod] at hQ
  rcases mul_self_eq_one_iff.mp hR_det_sq with h1 | hm1
  · exact h1
  · rw [hm1, neg_one_mul] at hQ
    linarith

/-- If `Q.det = 1`, then the diagonal entries of any Iwasawa decomposition of `Q` have product
equal to `1`. -/
theorem IsIwasawaDecomposition.prod_diag_eq_one_of_det_eq_one {n : ℕ}
    {Q R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsIwasawaDecomposition Q R d Z) (hQ : Q.det = 1) :
    ∏ i, d i = 1 := by
  have hSO : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    h.mem_specialOrthogonalGroup_of_det_pos (by linarith)
  have hRdet : R.det = 1 := hSO.2
  have hdet := h.det_eq_mul_prod
  rw [hQ, hRdet, one_mul] at hdet
  exact hdet.symm

/-- For any `k ≤ n`, the determinant of the `k × k` Gram matrix of the first `k` columns of `Q`
equals `∏ i : Fin k, (d (Fin.castLE hk i)) ^ 2`. -/
theorem IsIwasawaDecomposition.gram_leading_det {n k : ℕ}
    {Q R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsIwasawaDecomposition Q R d Z) (hk : k ≤ n) :
    (Matrix.gram ℝ
      (fun j : Fin k ↦ WithLp.toLp 2 (fun i : Fin n ↦ Q i (Fin.castLE hk j)))).det =
      ∏ i : Fin k, (d (Fin.castLE hk i)) ^ 2 := by
  let f : Fin k → Fin n := Fin.castLE hk
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * Z
  let Bk : Matrix (Fin k) (Fin k) ℝ := B.submatrix f f
  have hBtri : B.IsUpperTriangular := (blockTriangular_diagonal d).mul h.2.2.1.1
  have hBdiag : ∀ i : Fin n, B i i = d i := fun i ↦ by
    change (Matrix.diagonal d * Z) i i = d i
    rw [mul_apply_diag_of_isUpperTriangular (blockTriangular_diagonal d) h.2.2.1.1 i,
      Matrix.diagonal_apply_eq, h.2.2.1.2 i, mul_one]
  have hR_orth : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.1
  have hQtQ : Qᵀ * Q = Bᵀ * B := by
    calc
      Qᵀ * Q = (R * B)ᵀ * (R * B) := by simp [B, h.2.2.2, Matrix.mul_assoc]
      _ = Bᵀ * (Rᵀ * R) * B := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * B := by rw [hR_orth, Matrix.mul_one]
  have hgram_eq : Matrix.gram ℝ
      (fun j : Fin k ↦ WithLp.toLp 2 (fun i : Fin n ↦ Q i (f j))) = Bkᵀ * Bk := by
    ext a b
    simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
    have hQtQ_ab : ∑ i : Fin n, Q i (f a) * Q i (f b) = (Qᵀ * Q) (f a) (f b) := by
      simp [Matrix.mul_apply]
    rw [hQtQ_ab, hQtQ]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hfilter : ∑ r : Fin n, B r (f a) * B r (f b) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < k), B r (f a) * B r (f b) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_).symm
      have hr_ge : k ≤ r.val := by
        by_contra hlt
        exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.lt_of_not_le hlt⟩)
      have hfa_lt : f a < r := by
        change a.val < r.val
        omega
      have hB_zero : B r (Fin.castLE hk a) = 0 := hBtri hfa_lt
      rw [hB_zero, zero_mul]
    rw [hfilter]
    refine (Finset.sum_bij (fun (c : Fin k) _ ↦ f c)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (f c), c.isLt⟩)
      (fun c₁ _ c₂ _ hcc ↦ Fin.castLE_injective hk hcc)
      (fun r hr ↦ ?_)
      (fun c _ ↦ by simp [Bk])).symm
    obtain ⟨_, hr_lt⟩ := Finset.mem_filter.mp hr
    exact ⟨⟨r.val, hr_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hBktri : Bk.IsUpperTriangular := fun a b hab ↦ hBtri (show f b < f a from hab)
  have hBkdet : Bk.det = ∏ i : Fin k, d (f i) := by
    rw [Matrix.det_of_isUpperTriangular hBktri]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Bk, hBdiag (f i)]
  rw [hgram_eq, Matrix.det_mul, Matrix.det_transpose, hBkdet, ← sq, Finset.prod_pow]

end UniquenessAndDeterminants

/-! ### 4. Logarithmic derivative of the diagonal factor along matrix flows -/

section Derivative

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_matrix_apply {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (i j : Fin n) :
    HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  let ev : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hM

/-- Along a differentiable family of Iwasawa decompositions `Q(t) = R(t) D(t) Z(t)` satisfying
`Q'(t) = A(t) Q(t)` with `Z'(t)` strictly upper-triangular, the derivative of each diagonal entry
`d_i(t)` equals `(R(t)ᵀ A(t) R(t))_{i,i} d_i(t)`. -/
theorem IsIwasawaDecomposition.hasDerivAt_diag {n : ℕ}
    {Q R : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ → Fin n → ℝ}
    {Z : ℝ → Matrix (Fin n) (Fin n) ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R' Z' : Matrix (Fin n) (Fin n) ℝ} {d' : Fin n → ℝ} {t : ℝ}
    (hIwa : ∀ s, IsIwasawaDecomposition (Q s) (R s) (d s) (Z s))
    (hQ : HasDerivAt Q (A t * Q t) t) (hR : HasDerivAt R R' t)
    (hd : ∀ i, HasDerivAt (fun s ↦ d s i) (d' i) t) (hZ : HasDerivAt Z Z' t)
    (hZ'tri : Z'.IsUpperTriangular) (hZ'diag : ∀ i, Z' i i = 0) (i : Fin n) :
    d' i = ((R t)ᵀ * A t * R t) i i * d t i := by
  have hR_entry : ∀ r c : Fin n, HasDerivAt (fun s ↦ R s r c) (R' r c) t :=
    hasDerivAt_matrix_apply hR
  have hZ_entry : ∀ r c : Fin n, HasDerivAt (fun s ↦ Z s r c) (Z' r c) t :=
    hasDerivAt_matrix_apply hZ
  have hQ_entry : ∀ r c : Fin n, HasDerivAt (fun s ↦ Q s r c) ((A t * Q t) r c) t :=
    hasDerivAt_matrix_apply hQ
  have hR_skew : ((R t)ᵀ * R') i i = 0 := by
    have horth_fun : (fun s ↦ ∑ r : Fin n, R s r i * R s r i) = fun _ ↦ (1 : ℝ) := by
      ext s
      have hs : ((R s)ᵀ * R s) i i = 1 := by
        rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (hIwa s).1, Matrix.one_apply_eq]
      simpa [Matrix.mul_apply] using hs
    have hsum_deriv : HasDerivAt (fun s ↦ ∑ r : Fin n, R s r i * R s r i)
        (∑ r : Fin n, (R' r i * R t r i + R t r i * R' r i)) t := by
      convert HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦
        (hR_entry r i).mul (hR_entry r i) using 1
      ext s
      exact (Finset.sum_apply s Finset.univ (fun r t ↦ R t r i * R t r i)).symm
    rw [horth_fun] at hsum_deriv
    have hzero := hsum_deriv.unique (hasDerivAt_const t (1 : ℝ))
    have htwice : 2 * ((R t)ᵀ * R') i i = 0 := by
      have hsum_eq : ∑ r : Fin n, (R' r i * R t r i + R t r i * R' r i) =
          2 * ∑ r : Fin n, R t r i * R' r i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      simpa [Matrix.mul_apply, hsum_eq] using hzero
    linarith
  have hQ_expand : ∀ s r c, Q s r c = ∑ j : Fin n, R s r j * (d s j * Z s j c) := by
    intro s r c
    rw [(hIwa s).2.2.2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [mul_assoc]
    · intro k _ hkj
      rw [Matrix.diagonal_apply_ne (d s) hkj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hAQ_eq : A t * Q t =
      R' * Matrix.diagonal (d t) * Z t + R t * Matrix.diagonal d' * Z t +
        R t * Matrix.diagonal (d t) * Z' := by
    ext r c
    have hsum_deriv : HasDerivAt (fun s ↦ ∑ j : Fin n, R s r j * (d s j * Z s j c))
        (∑ j : Fin n,
          (R' r j * (d t j * Z t j c) + R t r j * (d' j * Z t j c + d t j * Z' j c))) t := by
      convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (hR_entry r j).mul ((hd j).mul (hZ_entry j c)) using 1
      ext s
      exact (Finset.sum_apply s Finset.univ (fun j t ↦ R t r j * (d t j * Z t j c))).symm
    have hfun : (fun s ↦ ∑ j : Fin n, R s r j * (d s j * Z s j c)) = fun s ↦ Q s r c := by
      ext s
      exact (hQ_expand s r c).symm
    rw [hfun] at hsum_deriv
    have hder := (hQ_entry r c).unique hsum_deriv
    have hterm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ),
        (M * Matrix.diagonal v * N) r c = ∑ j : Fin n, M r j * (v j * N j c) := by
      intro M v N
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [mul_assoc]
      · intro k _ hkj
        rw [Matrix.diagonal_apply_ne v hkj, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hder]
    simp only [Matrix.add_apply, hterm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let R₀ : Matrix (Fin n) (Fin n) ℝ := R t
  let D₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (d t)
  let Z₀ : Matrix (Fin n) (Fin n) ℝ := Z t
  let D' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d'
  have hR₀_orth : R₀ᵀ * R₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (hIwa t).1
  have hZ₀_inv : Z₀ * Z₀⁻¹ = 1 := Matrix.mul_nonsing_inv Z₀ (hIwa t).2.2.1.isUnit_det
  have hconj : (R₀ᵀ * A t * R₀) * D₀ = (R₀ᵀ * R') * D₀ + D' + D₀ * (Z' * Z₀⁻¹) := by
    calc
      (R₀ᵀ * A t * R₀) * D₀ = R₀ᵀ * (A t * (R₀ * D₀ * Z₀)) * Z₀⁻¹ := by
        simp [Matrix.mul_assoc, hZ₀_inv]
      _ = R₀ᵀ * (A t * Q t) * Z₀⁻¹ := by simp [R₀, D₀, Z₀, (hIwa t).2.2.2]
      _ = R₀ᵀ * (R' * D₀ * Z₀ + R₀ * D' * Z₀ + R₀ * D₀ * Z') * Z₀⁻¹ := by rw [hAQ_eq]
      _ = (R₀ᵀ * R' * D₀) * (Z₀ * Z₀⁻¹) + ((R₀ᵀ * R₀) * D') * (Z₀ * Z₀⁻¹) +
            ((R₀ᵀ * R₀) * D₀) * (Z' * Z₀⁻¹) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (R₀ᵀ * R') * D₀ + D' + D₀ * (Z' * Z₀⁻¹) := by
        rw [hR₀_orth, hZ₀_inv]
        simp [Matrix.mul_assoc]
  have hdiag_eq := congrFun (congrFun hconj i) i
  have hZ'Z₀inv_diag : (Z' * Z₀⁻¹) i i = 0 := by
    rw [mul_apply_diag_of_isUpperTriangular hZ'tri (hIwa t).2.2.1.inv.1 i, hZ'diag i, zero_mul]
  have h_lhs : ((R₀ᵀ * A t * R₀) * D₀) i i = ((R t)ᵀ * A t * R t) i i * d t i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [R₀, D₀]
    · intro k _ hki
      change (R₀ᵀ * A t * R₀) i k * Matrix.diagonal (d t) k i = 0
      rw [Matrix.diagonal_apply_ne (d t) hki, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h_r1 : ((R₀ᵀ * R') * D₀) i i = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [R₀, D₀, hR_skew]
    · intro k _ hki
      change (R₀ᵀ * R') i k * Matrix.diagonal (d t) k i = 0
      rw [Matrix.diagonal_apply_ne (d t) hki, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h_r3 : (D₀ * (Z' * Z₀⁻¹)) i i = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [D₀, hZ'Z₀inv_diag]
    · intro k _ hki
      change Matrix.diagonal (d t) i k * (Z' * Z₀⁻¹) k i = 0
      rw [Matrix.diagonal_apply_ne (d t) hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [Matrix.add_apply, h_lhs, h_r1, h_r3, D', Matrix.diagonal_apply_eq, zero_add,
    add_zero] at hdiag_eq
  exact hdiag_eq.symm

end Derivative

end Matrix
