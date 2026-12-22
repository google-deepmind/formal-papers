module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Topology.Algebra.OrthogonalGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# The Special Euclidean Group `SE(n)` as Homogeneous Affine Matrices

This module defines homogeneous affine block matrices $\begin{bmatrix} Q & v \\ 0 & 1 \end{bmatrix}$
and the real special Euclidean group $\mathrm{SE}(n) \le \mathrm{GL}_{n+1}(\mathbb{R})$, together
with its block projections, semidirect product decomposition
$\mathrm{SE}(n) \simeq \mathbb{R}^n \rtimes \mathrm{SO}(n)$, product homeomorphism
$\mathrm{SE}(n) \simeq_t \mathrm{SO}(n) \times \mathbb{R}^n$, and closedness in
$\mathrm{GL}_{n+1}(\mathbb{R})$.

## Main declarations

* `Matrix.affineHomogeneousMatrix`, `Matrix.seRotBlock`, `Matrix.seTransVec`,
  `Matrix.affineHomogeneousMatrix_mul`, `Matrix.det_affineHomogeneousMatrix`,
  `Matrix.affineHomogeneousMatrix_mul_orthogonal_inv`.
* `Matrix.specialEuclideanSubgroup`, `Matrix.mem_specialEuclideanSubgroup_iff`,
  `Matrix.mem_specialEuclideanSubgroup_iff_exists`.
* `Matrix.seMk`, `Matrix.seRot`, `Matrix.seTrans`, `Matrix.seRotHom`, `Matrix.seTransSubgroup`,
  `Matrix.seSemidirectAction`, `Matrix.specialEuclideanMulEquivSemidirect`.
* `Matrix.specialEuclideanHomeomorph`, `Matrix.isClosed_specialEuclideanSubgroup`,
  `Matrix.continuous_iff_specialEuclideanSubgroup`,
  `Matrix.continuous_iff_val_specialEuclideanSubgroup`.

## References

* A. Sanand Amita Dilip, Chirayu D. Athalye, *Structural Controllability of Bilinear Systems on
  $\mathbb{SE(n)}$*, arXiv:2310.00589 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section HomogeneousMatrices

variable {n : ℕ}

/-- The `(n + 1) × (n + 1)` homogeneous affine block matrix
$\begin{bmatrix} Q & v \\ 0 & 1 \end{bmatrix}$ associated to a linear part `Q` and a translation
vector `v`. -/
def affineHomogeneousMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (Q i) (v i)) (Fin.snoc 0 1))

/-- Definitional unfolding of `Matrix.affineHomogeneousMatrix`. -/
theorem affineHomogeneousMatrix_def (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    affineHomogeneousMatrix Q v =
      Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (Q i) (v i)) (Fin.snoc 0 1)) :=
  rfl

/-- Top-left `n × n` linear block of an `(n + 1) × (n + 1)` matrix. -/
def seRotBlock (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix Fin.castSucc Fin.castSucc

/-- Definitional unfolding of `Matrix.seRotBlock`. -/
theorem seRotBlock_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seRotBlock M = M.submatrix Fin.castSucc Fin.castSucc :=
  rfl

/-- Entry formula for `Matrix.seRotBlock`. -/
@[simp, grind =]
theorem seRotBlock_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    seRotBlock M i j = M i.castSucc j.castSucc :=
  rfl

/-- Top-right `n`-dimensional translation column of an `(n + 1) × (n + 1)` matrix. -/
def seTransVec (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun i ↦ M i.castSucc (Fin.last n)

/-- Definitional unfolding of `Matrix.seTransVec`. -/
theorem seTransVec_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seTransVec M = fun i ↦ M i.castSucc (Fin.last n) :=
  rfl

/-- Entry formula for `Matrix.seTransVec`. -/
@[simp, grind =]
theorem seTransVec_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin n) :
    seTransVec M i = M i.castSucc (Fin.last n) :=
  rfl

@[simp, grind =]
theorem affineHomogeneousMatrix_castSucc_castSucc (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (i j : Fin n) :
    affineHomogeneousMatrix Q v i.castSucc j.castSucc = Q i j := by
  simp [affineHomogeneousMatrix]

@[simp, grind =]
theorem affineHomogeneousMatrix_castSucc_last (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin n) :
    affineHomogeneousMatrix Q v i.castSucc (Fin.last n) = v i := by
  simp [affineHomogeneousMatrix]

@[simp, grind =]
theorem affineHomogeneousMatrix_last_castSucc (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (j : Fin n) :
    affineHomogeneousMatrix Q v (Fin.last n) j.castSucc = 0 := by
  simp [affineHomogeneousMatrix]

@[simp, grind =]
theorem affineHomogeneousMatrix_last_last (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    affineHomogeneousMatrix Q v (Fin.last n) (Fin.last n) = 1 := by
  simp [affineHomogeneousMatrix]

@[simp, grind =]
theorem seRotBlock_affineHomogeneousMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    seRotBlock (affineHomogeneousMatrix Q v) = Q := by
  ext i j
  simp

@[simp, grind =]
theorem seTransVec_affineHomogeneousMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    seTransVec (affineHomogeneousMatrix Q v) = v := by
  ext i
  simp

@[simp, grind =]
theorem seRotBlock_one : seRotBlock (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.castSucc_inj]

@[simp, grind =]
theorem seRotBlock_zero : seRotBlock (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 0 :=
  rfl

@[simp, grind =]
theorem seRotBlock_add (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seRotBlock (M + N) = seRotBlock M + seRotBlock N :=
  rfl

@[simp, grind =]
theorem seRotBlock_sub (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seRotBlock (M - N) = seRotBlock M - seRotBlock N :=
  rfl

@[simp, grind =]
theorem seRotBlock_neg (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seRotBlock (-M) = -seRotBlock M :=
  rfl

@[simp, grind =]
theorem seRotBlock_smul (c : ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seRotBlock (c • M) = c • seRotBlock M :=
  rfl

@[simp, grind =]
theorem seTransVec_one : seTransVec (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 0 := by
  ext i
  simp [Fin.castSucc_ne_last]

@[simp, grind =]
theorem seTransVec_zero : seTransVec (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 0 :=
  rfl

@[simp, grind =]
theorem seTransVec_add (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seTransVec (M + N) = seTransVec M + seTransVec N :=
  rfl

@[simp, grind =]
theorem seTransVec_sub (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seTransVec (M - N) = seTransVec M - seTransVec N :=
  rfl

@[simp, grind =]
theorem seTransVec_neg (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seTransVec (-M) = -seTransVec M :=
  rfl

@[simp, grind =]
theorem seTransVec_smul (c : ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seTransVec (c • M) = c • seTransVec M :=
  rfl

/-- Characterization of matrices in homogeneous affine block form. -/
theorem eq_affineHomogeneousMatrix_iff (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    M = affineHomogeneousMatrix (seRotBlock M) (seTransVec M) ↔
      (∀ j : Fin n, M (Fin.last n) j.castSucc = 0) ∧ M (Fin.last n) (Fin.last n) = 1 := by
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [h, affineHomogeneousMatrix_last_castSucc]
    · rw [h, affineHomogeneousMatrix_last_last]
  · rintro ⟨h0, h1⟩
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [h0, h1]

@[simp, grind =]
theorem affineHomogeneousMatrix_one_zero :
    affineHomogeneousMatrix (1 : Matrix (Fin n) (Fin n) ℝ) 0 = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- Block multiplication law for homogeneous affine matrices. -/
@[simp, grind =]
theorem affineHomogeneousMatrix_mul (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : Fin n → ℝ) :
    affineHomogeneousMatrix Q₁ v₁ * affineHomogeneousMatrix Q₂ v₂ =
      affineHomogeneousMatrix (Q₁ * Q₂) (Q₁ *ᵥ v₂ + v₁) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct]

/-- Injectivity of `Matrix.affineHomogeneousMatrix`. -/
@[simp, grind =]
theorem affineHomogeneousMatrix_inj {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} {v₁ v₂ : Fin n → ℝ} :
    affineHomogeneousMatrix Q₁ v₁ = affineHomogeneousMatrix Q₂ v₂ ↔ Q₁ = Q₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hQ, hv⟩ ↦ by rw [hQ, hv]⟩
  · simpa using congrArg seRotBlock h
  · simpa using congrArg seTransVec h

/-- Determinant of a homogeneous affine matrix equals the determinant of its linear block. -/
@[simp, grind =]
theorem det_affineHomogeneousMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (affineHomogeneousMatrix Q v).det = Q.det := by
  rw [Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin n, (-1 : ℝ) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
      affineHomogeneousMatrix Q v (Fin.last n) j.castSucc *
      ((affineHomogeneousMatrix Q v).submatrix (Fin.last n).succAbove
        j.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  rw [hsum, zero_add, affineHomogeneousMatrix_last_last, mul_one]
  have hpow : (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hpow, one_mul]
  congr 1
  ext i j
  simp [Fin.succAbove_last]

/-- Right inverse formula for a homogeneous affine matrix with an invertible linear block. -/
theorem affineHomogeneousMatrix_mul_inv_of_isUnit {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q)
    (v : Fin n → ℝ) :
    affineHomogeneousMatrix Q v * affineHomogeneousMatrix Q⁻¹ (-(Q⁻¹ *ᵥ v)) = 1 := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [affineHomogeneousMatrix_mul, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet,
    one_mulVec, neg_add_cancel, affineHomogeneousMatrix_one_zero]

/-- Left inverse formula for a homogeneous affine matrix with an invertible linear block. -/
theorem affineHomogeneousMatrix_inv_mul_of_isUnit {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q)
    (v : Fin n → ℝ) :
    affineHomogeneousMatrix Q⁻¹ (-(Q⁻¹ *ᵥ v)) * affineHomogeneousMatrix Q v = 1 := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [affineHomogeneousMatrix_mul, Matrix.nonsing_inv_mul Q hdet, add_neg_cancel,
    affineHomogeneousMatrix_one_zero]

private theorem orthogonal_mul_transpose {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 := by
  have h := Unitary.coe_mul_star_self (⟨Q, hQ⟩ : unitaryGroup (Fin n) ℝ)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem transpose_mul_orthogonal {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  have h := Unitary.coe_star_mul_self (⟨Q, hQ⟩ : unitaryGroup (Fin n) ℝ)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Right inverse formula for a homogeneous affine matrix whose linear block is orthogonal. -/
theorem affineHomogeneousMatrix_mul_orthogonal_inv {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    affineHomogeneousMatrix Q v * affineHomogeneousMatrix Qᵀ (-(Qᵀ *ᵥ v)) = 1 := by
  rw [affineHomogeneousMatrix_mul, mulVec_neg, mulVec_mulVec, orthogonal_mul_transpose hQ,
    one_mulVec, neg_add_cancel, affineHomogeneousMatrix_one_zero]

/-- Left inverse formula for a homogeneous affine matrix whose linear block is orthogonal. -/
theorem affineHomogeneousMatrix_orthogonal_inv_mul {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    affineHomogeneousMatrix Qᵀ (-(Qᵀ *ᵥ v)) * affineHomogeneousMatrix Q v = 1 := by
  rw [affineHomogeneousMatrix_mul, transpose_mul_orthogonal hQ, add_neg_cancel,
    affineHomogeneousMatrix_one_zero]

/-- A homogeneous affine matrix with orthogonal linear part is invertible, with matrix inverse
`affineHomogeneousMatrix Qᵀ (-(Qᵀ *ᵥ v))`. -/
theorem inv_affineHomogeneousMatrix_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    (affineHomogeneousMatrix Q v)⁻¹ = affineHomogeneousMatrix Qᵀ (-(Qᵀ *ᵥ v)) :=
  Matrix.inv_eq_right_inv (affineHomogeneousMatrix_mul_orthogonal_inv hQ v)

/-- Construct an invertible matrix in `GL (Fin (n + 1)) ℝ` from a special orthogonal matrix
`Q ∈ SO(n)` and a translation vector `v : Fin n → ℝ`. -/
def affineHomogeneousGL (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    GL (Fin (n + 1)) ℝ where
  val := affineHomogeneousMatrix Q.val v
  inv := affineHomogeneousMatrix Q.valᵀ (-(Q.valᵀ *ᵥ v))
  val_inv := affineHomogeneousMatrix_mul_orthogonal_inv Q.property.1 v
  inv_val := affineHomogeneousMatrix_orthogonal_inv_mul Q.property.1 v

@[simp, grind =]
theorem coe_affineHomogeneousGL (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    ((affineHomogeneousGL Q v : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineHomogeneousMatrix Q.val v :=
  rfl

@[simp, grind =]
theorem coe_affineHomogeneousGL_inv (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (((affineHomogeneousGL Q v)⁻¹ : GL (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineHomogeneousMatrix Q.valᵀ (-(Q.valᵀ *ᵥ v)) :=
  rfl

end HomogeneousMatrices

section SpecialEuclideanSubgroup

/-- The real special Euclidean group $\mathrm{SE}(n) \le \mathrm{GL}_{n+1}(\mathbb{R})$, consisting
of homogeneous affine matrices $\begin{bmatrix} Q & v \\ 0 & 1 \end{bmatrix}$ with
$Q \in \mathrm{SO}(n)$ and $v \in \mathbb{R}^n$. -/
def specialEuclideanSubgroup (n : ℕ) : Subgroup (GL (Fin (n + 1)) ℝ) where
  carrier := {g |
    seRotBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    (∀ j : Fin n, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j.castSucc = 0) ∧
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) (Fin.last n) = 1}
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · simp [one_mem]
    · intro j
      simp [(Fin.castSucc_ne_last j).symm]
    · simp
  mul_mem' {g h} hg hh := by
    obtain ⟨hg_so, hg_row, hg_last⟩ := hg
    obtain ⟨hh_so, hh_row, hh_last⟩ := hh
    have hg_eq : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        affineHomogeneousMatrix (seRotBlock g.val) (seTransVec g.val) :=
      (eq_affineHomogeneousMatrix_iff g.val).mpr ⟨hg_row, hg_last⟩
    have hh_eq : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        affineHomogeneousMatrix (seRotBlock h.val) (seTransVec h.val) :=
      (eq_affineHomogeneousMatrix_iff h.val).mpr ⟨hh_row, hh_last⟩
    have hmul : ((g * h : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        affineHomogeneousMatrix (seRotBlock g.val * seRotBlock h.val)
          (seRotBlock g.val *ᵥ seTransVec h.val + seTransVec g.val) := by
      rw [Units.val_mul]
      conv_lhs => rw [hg_eq, hh_eq, affineHomogeneousMatrix_mul]
    refine ⟨?_, fun j ↦ ?_, ?_⟩
    · change seRotBlock ((g * h : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ _
      rw [hmul, seRotBlock_affineHomogeneousMatrix]
      exact mul_mem hg_so hh_so
    · change ((g * h : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j.castSucc = 0
      rw [hmul, affineHomogeneousMatrix_last_castSucc]
    · change ((g * h : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) (Fin.last n) = 1
      rw [hmul, affineHomogeneousMatrix_last_last]
  inv_mem' {g} hg := by
    obtain ⟨hg_so, hg_row, hg_last⟩ := hg
    have hg_eq : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        affineHomogeneousMatrix (seRotBlock g.val) (seTransVec g.val) :=
      (eq_affineHomogeneousMatrix_iff g.val).mpr ⟨hg_row, hg_last⟩
    let Q : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨seRotBlock g.val, hg_so⟩
    have hg_gl : g = affineHomogeneousGL Q (seTransVec g.val) := by
      ext i j
      exact congrFun (congrFun hg_eq i) j
    have hinv_gl : g⁻¹ = (affineHomogeneousGL Q (seTransVec g.val))⁻¹ :=
      congrArg Inv.inv hg_gl
    have hinv_eq : ((g⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        affineHomogeneousMatrix Q.valᵀ (-(Q.valᵀ *ᵥ seTransVec g.val)) := by
      rw [hinv_gl, coe_affineHomogeneousGL_inv]
    have hQt : Q.valᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := (Q⁻¹).property
    refine ⟨?_, fun j ↦ ?_, ?_⟩
    · change seRotBlock ((g⁻¹ : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ _
      rw [hinv_eq, seRotBlock_affineHomogeneousMatrix]
      exact hQt
    · change ((g⁻¹ : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j.castSucc = 0
      rw [hinv_eq, affineHomogeneousMatrix_last_castSucc]
    · change ((g⁻¹ : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) (Fin.last n) = 1
      rw [hinv_eq, affineHomogeneousMatrix_last_last]

variable {n : ℕ}

/-- Membership characterization in `Matrix.specialEuclideanSubgroup n` in terms of blocks. -/
theorem mem_specialEuclideanSubgroup_iff (g : GL (Fin (n + 1)) ℝ) :
    g ∈ specialEuclideanSubgroup n ↔
      seRotBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈
        Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      (∀ j : Fin n, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j.castSucc = 0) ∧
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) (Fin.last n) = 1 :=
  Iff.rfl

/-- Membership characterization in `Matrix.specialEuclideanSubgroup n` via
`Matrix.affineHomogeneousMatrix`. -/
theorem mem_specialEuclideanSubgroup_iff_exists (g : GL (Fin (n + 1)) ℝ) :
    g ∈ specialEuclideanSubgroup n ↔
      ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ v : Fin n → ℝ,
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = affineHomogeneousMatrix Q v := by
  constructor
  · intro hg
    obtain ⟨hg_so, hg_row, hg_last⟩ := (mem_specialEuclideanSubgroup_iff g).mp hg
    exact ⟨seRotBlock g.val, hg_so, seTransVec g.val,
      (eq_affineHomogeneousMatrix_iff g.val).mpr ⟨hg_row, hg_last⟩⟩
  · rintro ⟨Q, hQ, v, hv⟩
    rw [mem_specialEuclideanSubgroup_iff, hv]
    exact ⟨by simpa using hQ, fun j ↦ by simp, by simp⟩

/-- Construct an element of `Matrix.specialEuclideanSubgroup n` from a rotation `Q ∈ SO(n)` and a
translation vector `v : Fin n → ℝ`. -/
def seMk (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    specialEuclideanSubgroup n :=
  ⟨affineHomogeneousGL Q v,
    (mem_specialEuclideanSubgroup_iff_exists _).mpr ⟨Q.val, Q.property, v, rfl⟩⟩

/-- Definitional unfolding of `Matrix.seMk`. -/
theorem seMk_def (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    (seMk Q v : GL (Fin (n + 1)) ℝ) = affineHomogeneousGL Q v :=
  rfl

/-- The special orthogonal rotation component of an element of `SE(n)`. -/
def seRot (g : specialEuclideanSubgroup n) : Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  ⟨seRotBlock ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    ((mem_specialEuclideanSubgroup_iff g.val).mp g.property).1⟩

/-- Definitional unfolding of `Matrix.seRot`. -/
theorem seRot_def (g : specialEuclideanSubgroup n) :
    (seRot g : Matrix (Fin n) (Fin n) ℝ) =
      seRotBlock ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  rfl

/-- The translation vector component of an element of `SE(n)`. -/
def seTrans (g : specialEuclideanSubgroup n) : Fin n → ℝ :=
  seTransVec ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- Definitional unfolding of `Matrix.seTrans`. -/
theorem seTrans_def (g : specialEuclideanSubgroup n) :
    seTrans g = seTransVec ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  rfl

@[simp, grind =]
theorem coe_seMk (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    (((seMk Q v : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineHomogeneousMatrix Q.val v :=
  rfl

/-- Underlying matrix decomposition of an element of `Matrix.specialEuclideanSubgroup n`. -/
theorem coe_specialEuclideanSubgroup_eq (g : specialEuclideanSubgroup n) :
    ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineHomogeneousMatrix (seRot g : Matrix (Fin n) (Fin n) ℝ) (seTrans g) := by
  have h := (mem_specialEuclideanSubgroup_iff g.val).mp g.property
  exact (eq_affineHomogeneousMatrix_iff g.val.val).mpr h.2

@[simp, grind =]
theorem seRot_seMk (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    seRot (seMk Q v) = Q := by
  ext i j
  simp [seRot_def]

@[simp, grind =]
theorem seTrans_seMk (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    seTrans (seMk Q v) = v := by
  ext i
  simp [seTrans_def]

@[simp, grind =]
theorem seMk_seRot_seTrans (g : specialEuclideanSubgroup n) :
    seMk (seRot g) (seTrans g) = g := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_seMk, ← coe_specialEuclideanSubgroup_eq]

/-- Extensionality for `Matrix.specialEuclideanSubgroup n` in terms of rotation and translation. -/
@[ext]
theorem specialEuclideanSubgroup_ext {g h : specialEuclideanSubgroup n}
    (hR : seRot g = seRot h) (ht : seTrans g = seTrans h) : g = h := by
  rw [← seMk_seRot_seTrans g, ← seMk_seRot_seTrans h, hR, ht]

@[simp, grind =]
theorem seMk_inj {Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ} {v₁ v₂ : Fin n → ℝ} :
    seMk Q₁ v₁ = seMk Q₂ v₂ ↔ Q₁ = Q₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hQ, hv⟩ ↦ by rw [hQ, hv]⟩
  · simpa using congrArg seRot h
  · simpa using congrArg seTrans h

@[simp, grind =]
theorem seMk_one_zero : seMk (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ) 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp

@[simp, grind =]
theorem seRot_one : seRot (1 : specialEuclideanSubgroup n) = 1 := by
  rw [← seMk_one_zero, seRot_seMk]

@[simp, grind =]
theorem seTrans_one : seTrans (1 : specialEuclideanSubgroup n) = 0 := by
  rw [← seMk_one_zero, seTrans_seMk]

@[simp, grind =]
theorem seMk_mul (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v₁ v₂ : Fin n → ℝ) :
    seMk Q₁ v₁ * seMk Q₂ v₂ = seMk (Q₁ * Q₂) (Q₁.val *ᵥ v₂ + v₁) := by
  apply Subtype.ext
  apply Units.ext
  simp

@[simp, grind =]
theorem seRot_mul (g h : specialEuclideanSubgroup n) :
    seRot (g * h) = seRot g * seRot h := by
  conv_lhs => rw [← seMk_seRot_seTrans g, ← seMk_seRot_seTrans h, seMk_mul, seRot_seMk]

@[simp, grind =]
theorem seTrans_mul (g h : specialEuclideanSubgroup n) :
    seTrans (g * h) = (seRot g : Matrix (Fin n) (Fin n) ℝ) *ᵥ seTrans h + seTrans g := by
  conv_lhs => rw [← seMk_seRot_seTrans g, ← seMk_seRot_seTrans h, seMk_mul, seTrans_seMk]

@[simp, grind =]
theorem seMk_inv (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    (seMk Q v)⁻¹ = seMk Q⁻¹ (-(Q⁻¹.val *ᵥ v)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [seMk_mul, mul_inv_cancel, mulVec_neg, mulVec_mulVec,
    show Q.val * Q⁻¹.val = 1 from congrArg Subtype.val (mul_inv_cancel Q),
    one_mulVec, neg_add_cancel, seMk_one_zero]

@[simp, grind =]
theorem seRot_inv (g : specialEuclideanSubgroup n) : seRot g⁻¹ = (seRot g)⁻¹ := by
  conv_lhs => rw [← seMk_seRot_seTrans g, seMk_inv, seRot_seMk]

@[simp, grind =]
theorem seTrans_inv (g : specialEuclideanSubgroup n) :
    seTrans g⁻¹ = -((((seRot g)⁻¹ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ seTrans g) := by
  conv_lhs => rw [← seMk_seRot_seTrans g, seMk_inv, seTrans_seMk]

/-- Underlying matrix of the inverse of an element of `Matrix.specialEuclideanSubgroup n`. -/
theorem coe_specialEuclideanSubgroup_inv (g : specialEuclideanSubgroup n) :
    (((g⁻¹ : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineHomogeneousMatrix (seRot g : Matrix (Fin n) (Fin n) ℝ)ᵀ
        (-((seRot g : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ seTrans g)) := by
  rw [coe_specialEuclideanSubgroup_eq, seRot_inv, seTrans_inv]
  rfl

/-- The group homomorphism projecting an element of `SE(n)` onto its rotation part in `SO(n)`. -/
def seRotHom (n : ℕ) : specialEuclideanSubgroup n →* Matrix.specialOrthogonalGroup (Fin n) ℝ where
  toFun := seRot
  map_one' := seRot_one
  map_mul' := seRot_mul

/-- Evaluation of `Matrix.seRotHom`. -/
@[simp]
theorem seRotHom_apply (g : specialEuclideanSubgroup n) : seRotHom n g = seRot g :=
  rfl

/-- Surjectivity of the rotation projection `SE(n) →* SO(n)`. -/
theorem seRotHom_surjective (n : ℕ) : Function.Surjective (seRotHom n) :=
  fun Q ↦ ⟨seMk Q 0, seRot_seMk Q 0⟩

/-- The normal subgroup of pure translations in `SE(n)`, defined as `ker (seRotHom n)`. -/
def seTransSubgroup (n : ℕ) : Subgroup (specialEuclideanSubgroup n) :=
  (seRotHom n).ker

/-- Membership characterization for the translation subgroup `Matrix.seTransSubgroup n`. -/
@[simp, grind =]
theorem mem_seTransSubgroup_iff (g : specialEuclideanSubgroup n) :
    g ∈ seTransSubgroup n ↔ seRot g = 1 :=
  Iff.rfl

/-- The translation subgroup `Matrix.seTransSubgroup n` is normal in `SE(n)`. -/
instance instNormalSeTransSubgroup (n : ℕ) : (seTransSubgroup n).Normal :=
  (seRotHom n).normal_ker

/-- Group isomorphism identifying `Matrix.seTransSubgroup n` with `Multiplicative (Fin n → ℝ)`. -/
def seTransSubgroupMulEquiv (n : ℕ) :
    seTransSubgroup n ≃* Multiplicative (Fin n → ℝ) where
  toFun g := Multiplicative.ofAdd (seTrans g.val)
  invFun v := ⟨seMk 1 (Multiplicative.toAdd v), by simp⟩
  left_inv g := by
    apply Subtype.ext
    apply specialEuclideanSubgroup_ext
    · simpa using ((mem_seTransSubgroup_iff g.val).mp g.property).symm
    · simp
  right_inv v := by simp
  map_mul' g h := by
    have hg : (seRot g.val : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [(mem_seTransSubgroup_iff g.val).mp g.property]
      rfl
    simp [seTrans_mul, hg, add_comm]

@[simp]
theorem seTransSubgroupMulEquiv_apply (g : seTransSubgroup n) :
    seTransSubgroupMulEquiv n g = Multiplicative.ofAdd (seTrans g.val) :=
  rfl

@[simp]
theorem seTransSubgroupMulEquiv_symm_apply (v : Multiplicative (Fin n → ℝ)) :
    ((seTransSubgroupMulEquiv n).symm v : specialEuclideanSubgroup n) =
      seMk 1 (Multiplicative.toAdd v) :=
  rfl

/-- The canonical left action of `SO(n)` on `Multiplicative (Fin n → ℝ)` by matrix-vector
multiplication, defining the semidirect product `ℝⁿ ⋊ SO(n)`. -/
def seSemidirectAction (n : ℕ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →* MulAut (Multiplicative (Fin n → ℝ)) where
  toFun Q :=
    { toFun := fun v ↦ Multiplicative.ofAdd (Q.val *ᵥ Multiplicative.toAdd v)
      invFun := fun v ↦ Multiplicative.ofAdd (Q.valᵀ *ᵥ Multiplicative.toAdd v)
      left_inv := fun v ↦ by
        simp [mulVec_mulVec, transpose_mul_orthogonal Q.property.1]
      right_inv := fun v ↦ by
        simp [mulVec_mulVec, orthogonal_mul_transpose Q.property.1]
      map_mul' := fun u v ↦ by
        simp [mulVec_add] }
  map_one' := by
    ext v i
    simp
  map_mul' Q₁ Q₂ := by
    ext v i
    simp [mulVec_mulVec]

@[simp]
theorem seSemidirectAction_apply (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (v : Multiplicative (Fin n → ℝ)) :
    seSemidirectAction n Q v = Multiplicative.ofAdd (Q.val *ᵥ Multiplicative.toAdd v) :=
  rfl

/-- Bundled group isomorphism $\mathrm{SE}(n) \simeq^* \mathbb{R}^n \rtimes \mathrm{SO}(n)$. -/
def specialEuclideanMulEquivSemidirect (n : ℕ) :
    specialEuclideanSubgroup n ≃*
      Multiplicative (Fin n → ℝ) ⋊[seSemidirectAction n]
        Matrix.specialOrthogonalGroup (Fin n) ℝ where
  toFun g := ⟨Multiplicative.ofAdd (seTrans g), seRot g⟩
  invFun p := seMk p.right (Multiplicative.toAdd p.left)
  left_inv g := by simp
  right_inv p := by ext <;> simp
  map_mul' g h := by
    ext
    · simp [add_comm]
    · simp

@[simp]
theorem specialEuclideanMulEquivSemidirect_apply (g : specialEuclideanSubgroup n) :
    specialEuclideanMulEquivSemidirect n g = ⟨Multiplicative.ofAdd (seTrans g), seRot g⟩ :=
  rfl

@[simp]
theorem specialEuclideanMulEquivSemidirect_symm_apply
    (p : Multiplicative (Fin n → ℝ) ⋊[seSemidirectAction n]
      Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (specialEuclideanMulEquivSemidirect n).symm p =
      seMk p.right (Multiplicative.toAdd p.left) :=
  rfl

end SpecialEuclideanSubgroup

section Topology

variable {n : ℕ}

private theorem continuous_affineHomogeneousMatrix {X : Type*} [TopologicalSpace X]
    {Q : X → Matrix (Fin n) (Fin n) ℝ} {v : X → Fin n → ℝ}
    (hQ : Continuous Q) (hv : Continuous v) :
    Continuous (fun x ↦ affineHomogeneousMatrix (Q x) (v x)) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [continuous_const]
  · simp [continuous_const]
  · simp only [affineHomogeneousMatrix_castSucc_last]
    exact (continuous_apply _).comp hv
  · simp only [affineHomogeneousMatrix_castSucc_castSucc]
    exact (continuous_apply _).comp ((continuous_apply _).comp hQ)

/-- A map into `Matrix.specialEuclideanSubgroup n` (with the standard subspace topology) is
continuous if and only if its rotation and translation components are continuous. -/
theorem continuous_iff_specialEuclideanSubgroup {X : Type*} [TopologicalSpace X]
    {f : X → specialEuclideanSubgroup n} :
    Continuous f ↔ Continuous (fun x ↦ seRot (f x)) ∧ Continuous (fun x ↦ seTrans (f x)) := by
  constructor
  · intro hf
    have hmat : Continuous (fun x ↦
        ((f x : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
      Units.continuous_val.comp (continuous_subtypeVal.comp hf)
    refine ⟨?_, ?_⟩
    · refine Continuous.subtype_mk ?_ _
      apply continuous_matrix
      intro i j
      exact (continuous_apply j.castSucc).comp ((continuous_apply i.castSucc).comp hmat)
    · refine continuous_pi fun i ↦ ?_
      exact (continuous_apply (Fin.last n)).comp ((continuous_apply i.castSucc).comp hmat)
  · rintro ⟨hR, hv⟩
    refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have hfun : (fun x ↦ (((f x : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
          fun x ↦ affineHomogeneousMatrix (seRot (f x) : Matrix (Fin n) (Fin n) ℝ)
            (seTrans (f x)) :=
        funext fun x ↦ coe_specialEuclideanSubgroup_eq (f x)
      change Continuous (fun x ↦ (((f x : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      rw [hfun]
      exact continuous_affineHomogeneousMatrix (continuous_subtypeVal.comp hR) hv
    · have hfunInv : (fun x ↦ (((((f x : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ)⁻¹ :
          GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))) =
          fun x ↦ affineHomogeneousMatrix
            (seRot (f x) : Matrix (Fin n) (Fin n) ℝ)ᵀ
            (-((seRot (f x) : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ seTrans (f x))) :=
        funext fun x ↦ coe_specialEuclideanSubgroup_inv (f x)
      change Continuous (fun x ↦ (((((f x : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ)⁻¹ :
          GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)))
      rw [hfunInv]
      have hRt : Continuous (fun x ↦ (seRot (f x) : Matrix (Fin n) (Fin n) ℝ)ᵀ) :=
        (continuous_subtypeVal.comp hR).matrix_transpose
      have hvt : Continuous (fun x ↦
          -((seRot (f x) : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ seTrans (f x))) := by
        refine Continuous.neg ?_
        rw [continuous_pi_iff]
        intro i
        simp only [mulVec, dotProduct]
        have hRt' : ∀ i j, Continuous (fun x ↦ (seRot (f x) : Matrix (Fin n) (Fin n) ℝ)ᵀ i j) :=
          fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp hRt)
        have hv' : ∀ j, Continuous (fun x ↦ seTrans (f x) j) :=
          fun j ↦ (continuous_apply j).comp hv
        fun_prop
      exact continuous_affineHomogeneousMatrix hRt hvt

/-- A map into `Matrix.specialEuclideanSubgroup n` is continuous if and only if its coercion into
`Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` is continuous. -/
theorem continuous_iff_val_specialEuclideanSubgroup {X : Type*} [TopologicalSpace X]
    {f : X → specialEuclideanSubgroup n} :
    Continuous f ↔
      Continuous (fun x ↦ ((f x : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
  refine ⟨fun hf ↦ Units.continuous_val.comp (continuous_subtypeVal.comp hf), fun hf ↦ ?_⟩
  rw [continuous_iff_specialEuclideanSubgroup]
  refine ⟨Continuous.subtype_mk ?_ _, continuous_pi fun i ↦ ?_⟩
  · apply continuous_matrix
    intro i j
    exact (continuous_apply j.castSucc).comp ((continuous_apply i.castSucc).comp hf)
  · exact (continuous_apply (Fin.last n)).comp ((continuous_apply i.castSucc).comp hf)

/-- Canonical homeomorphism $\mathrm{SE}(n) \simeq_t \mathrm{SO}(n) \times \mathbb{R}^n$ for the
standard subspace topology. -/
def specialEuclideanHomeomorph (n : ℕ) :
    specialEuclideanSubgroup n ≃ₜ Matrix.specialOrthogonalGroup (Fin n) ℝ × (Fin n → ℝ) where
  toFun g := (seRot g, seTrans g)
  invFun p := seMk p.1 p.2
  left_inv g := by simp
  right_inv p := by ext <;> simp
  continuous_toFun := by
    have h := (continuous_iff_specialEuclideanSubgroup (n := n) (f := id)).mp continuous_id
    exact h.1.prodMk h.2
  continuous_invFun := by
    rw [continuous_iff_specialEuclideanSubgroup]
    exact ⟨continuous_fst.congr fun p ↦ (seRot_seMk p.1 p.2).symm,
      continuous_snd.congr fun p ↦ (seTrans_seMk p.1 p.2).symm⟩

@[simp]
theorem specialEuclideanHomeomorph_apply (g : specialEuclideanSubgroup n) :
    specialEuclideanHomeomorph n g = (seRot g, seTrans g) :=
  rfl

@[simp]
theorem specialEuclideanHomeomorph_symm_apply
    (p : Matrix.specialOrthogonalGroup (Fin n) ℝ × (Fin n → ℝ)) :
    (specialEuclideanHomeomorph n).symm p = seMk p.1 p.2 :=
  rfl

/-- `Matrix.specialEuclideanSubgroup n` is a closed subgroup of `GL (Fin (n + 1)) ℝ` in the standard
subspace topology. -/
theorem isClosed_specialEuclideanSubgroup (n : ℕ) :
    IsClosed (specialEuclideanSubgroup n : Set (GL (Fin (n + 1)) ℝ)) := by
  let S : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    {M | seRotBlock M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ} ∩
      (⋂ j : Fin n, {M | M (Fin.last n) j.castSucc = 0}) ∩
      {M | M (Fin.last n) (Fin.last n) = 1}
  have hS : IsClosed S := by
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · have hcont : Continuous (seRotBlock (n := n)) := by
        apply continuous_matrix
        intro i j
        exact (continuous_apply j.castSucc).comp ((continuous_apply i.castSucc).comp continuous_id)
      exact (TauCeti.Matrix.isClosed_specialOrthogonalGroup (n := Fin n) (R := ℝ)).preimage hcont
    · refine isClosed_iInter fun j ↦ ?_
      exact isClosed_singleton.preimage
        ((continuous_apply j.castSucc).comp ((continuous_apply (Fin.last n)).comp continuous_id))
    · exact isClosed_singleton.preimage
        ((continuous_apply (Fin.last n)).comp
          ((continuous_apply (Fin.last n)).comp continuous_id))
  have hpre : (specialEuclideanSubgroup n : Set (GL (Fin (n + 1)) ℝ)) = Units.val ⁻¹' S := by
    ext g
    simp only [SetLike.mem_coe, mem_specialEuclideanSubgroup_iff, Set.mem_preimage, S,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [hpre]
  exact hS.preimage Units.continuous_val

end Topology

end Matrix
