module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.Topology.Instances.Matrix

/-!
# Inverse Z-Matrices, Inverse M-Matrices, and Friedland's Perron-Root Convexity

This module develops the theory of inverse Z-matrices (`Matrix.IsInverseZMatrix`), inverse
M-matrices (`Matrix.IsInverseMMatrix`), and Friedland's convexity theorem for the Perron root under
positive diagonal scaling:

1. **Definitions and basic closure**: `Matrix.IsInverseZMatrix` (unit matrices whose inverse is a
   Z-matrix over a commutative ring with `≤`), `Matrix.IsInverseMMatrix` (unit real matrices whose
   inverse is a nonsingular M-matrix), definitional characterizations, determinant positivity,
   entrywise nonnegativity of inverse M-matrices, transposition, and reindexing invariance.
2. **Positivity of principal minors**: every inverse of a nonsingular M-matrix is a P-matrix
   (`Matrix.IsNonsingularMMatrix.inv_isPMatrix`) via Jacobi's complementary minor theorem; in
   particular, every inverse M-matrix (and every entrywise nonnegative inverse Z-matrix) is a
   P-matrix with strictly positive principal minors, diagonal entries, and determinant.
3. **Nonnegative inverse Z-matrices and `2 × 2` criterion**: an entrywise nonnegative real matrix is
   an inverse Z-matrix if and only if it is an inverse M-matrix
   (`Matrix.isInverseZMatrix_iff_isInverseMMatrix_of_nonneg`), and a `2 × 2` entrywise nonnegative
   real matrix is an inverse Z-matrix if and only if its determinant is strictly positive
   (`Matrix.isInverseZMatrix_finTwo_iff_det_pos`).
4. **Diagonal shift realization and nonnegative diagonal perturbation**: adding a sufficiently large
   positive scalar multiple of the identity to any strictly entrywise positive matrix produces an
   inverse Z-matrix and inverse M-matrix (`Matrix.exists_pos_smul_add_isInverseZMatrix`,
   `Matrix.exists_pos_smul_add_isInverseMMatrix`), and adding any nonnegative diagonal matrix to an
   inverse M-matrix yields an inverse M-matrix (`Matrix.IsInverseMMatrix.add_diagonal`).
5. **Friedland's convexity theorem**: for any entrywise nonnegative inverse Z-matrix `M`, the map
   `d ↦ Matrix.perronRoot (Matrix.diagonal d * M)` is convex on the nonnegative orthant
   `{d : ι → ℝ | ∀ i, 0 ≤ d i}` (`Matrix.perronRoot_diagonal_mul_convexOn`).
6. **Non-vacuity and separation witnesses**: explicit `2 × 2` and `3 × 3` real witnesses for
   inverse M-matrices, diagonal perturbation preservation, Friedland convexity, and a nonnegative
   P-matrix whose inverse is not a Z-matrix.

## Main declarations

* `Matrix.IsInverseZMatrix`, `Matrix.isInverseZMatrix_def`, `Matrix.isInverseZMatrix_iff`,
  `Matrix.IsInverseZMatrix.isUnit`, `Matrix.IsInverseZMatrix.inv_isZMatrix`,
  `Matrix.IsInverseZMatrix.transpose`, `Matrix.isInverseZMatrix_transpose_iff`,
  `Matrix.IsInverseZMatrix.det_ne_zero`.
* `Matrix.IsInverseMMatrix`, `Matrix.isInverseMMatrix_def`, `Matrix.isInverseMMatrix_iff`,
  `Matrix.IsInverseMMatrix.isUnit`, `Matrix.IsInverseMMatrix.inv_isNonsingularMMatrix`,
  `Matrix.IsInverseMMatrix.isInverseZMatrix`, `Matrix.IsInverseMMatrix.det_pos`,
  `Matrix.IsInverseMMatrix.transpose`, `Matrix.isInverseMMatrix_transpose_iff`,
  `Matrix.IsInverseMMatrix.isEntrywiseNonneg`.
* `Matrix.IsNonsingularMMatrix.inv_isPMatrix`, `Matrix.IsInverseMMatrix.isPMatrix`,
  `Matrix.IsInverseMMatrix.principalMinor_pos`, `Matrix.IsInverseMMatrix.diag_pos`,
  `Matrix.IsInverseZMatrix.isPMatrix`, `Matrix.IsInverseZMatrix.principalMinor_pos`,
  `Matrix.IsInverseZMatrix.diag_pos`, `Matrix.IsInverseZMatrix.det_pos`,
  `Matrix.IsInverseZMatrix.det_submatrix_two_pos`.
* `Matrix.inv_isNonsingularMMatrix_of_isEntrywiseNonneg_of_isZMatrix_inv`,
  `Matrix.isInverseZMatrix_iff_isInverseMMatrix_of_nonneg`.
* `Matrix.isInverseZMatrix_finTwo_iff_det_pos`,
  `Matrix.isInverseMMatrix_finTwo_iff_nonneg_and_det_pos`.
* `Matrix.exists_pos_smul_add_isInverseZMatrix`, `Matrix.exists_pos_smul_add_isInverseMMatrix`.
* `Matrix.IsInverseMMatrix.add_diagonal`, `Matrix.IsInverseZMatrix.add_diagonal_of_nonneg`.
* `Matrix.perronRoot_diagonal_mul_convexOn`,
  `Matrix.IsInverseMMatrix.perronRoot_diagonal_mul_convexOn`.

## References

* Renato Luis Garrido Cavalcante, Tomasz Piotrowski, Slawomir Stanczak, *Cellular, Cell-less,
  and Everything in Between: A Unified Framework for Utility Region Analysis in Wireless
  Networks*, arXiv:2507.23707 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix Topology

namespace Matrix

private lemma principalMinor_pair_eq_det_submatrix {ι R : Type*} [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    M.principalMinor {i, j} = (M.submatrix ![i, j] ![i, j]).det := by
  let s : Finset ι := {i, j}
  let f : Fin 2 → s := fun k ↦
    if k = 0 then ⟨i, Finset.mem_insert_self i {j}⟩
    else ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  let g : s → Fin 2 := fun x ↦ if x.val = i then 0 else 1
  have hf_left : Function.LeftInverse g f := by
    intro k
    fin_cases k
    · simp [f, g]
    · simp [f, g, hij.symm]
  have hf_right : Function.RightInverse g f := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp [f, g]
    · obtain rfl := Finset.mem_singleton.mp hx'
      simp [f, g, hij.symm]
  let e : Fin 2 ≃ s := ⟨f, g, hf_left, hf_right⟩
  have hsub : M.submatrix ![i, j] ![i, j] =
      (M.submatrix (Subtype.val : s → ι) Subtype.val).submatrix e e := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [e, f]
  rw [hsub, det_submatrix_equiv_self, ← principalMinor_def]

/-! ### 1. Definitions and basic API for inverse Z-matrices and inverse M-matrices -/

section Definitions

section InvZ

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [LE R]

/-- A finite square matrix `M : Matrix ι ι R` is an **inverse Z-matrix** if it is a matrix unit
and its inverse `M⁻¹` is a Z-matrix. -/
def IsInverseZMatrix (M : Matrix ι ι R) : Prop :=
  IsUnit M ∧ M⁻¹.IsZMatrix

/-- Definitional expansion of `Matrix.IsInverseZMatrix`. -/
theorem isInverseZMatrix_def (M : Matrix ι ι R) :
    M.IsInverseZMatrix ↔ IsUnit M ∧ M⁻¹.IsZMatrix := Iff.rfl

/-- `M.IsInverseZMatrix` holds iff `M` is a unit and `M⁻¹` is a Z-matrix. -/
@[simp, grind =]
theorem isInverseZMatrix_iff {M : Matrix ι ι R} :
    M.IsInverseZMatrix ↔ IsUnit M ∧ M⁻¹.IsZMatrix := Iff.rfl

/-- Every inverse Z-matrix is a matrix unit. -/
theorem IsInverseZMatrix.isUnit {M : Matrix ι ι R} (hM : M.IsInverseZMatrix) : IsUnit M :=
  hM.1

/-- The inverse of an inverse Z-matrix is a Z-matrix. -/
theorem IsInverseZMatrix.inv_isZMatrix {M : Matrix ι ι R} (hM : M.IsInverseZMatrix) :
    M⁻¹.IsZMatrix :=
  hM.2

/-- Every inverse Z-matrix has a unit determinant. -/
theorem IsInverseZMatrix.isUnit_det {M : Matrix ι ι R} (hM : M.IsInverseZMatrix) :
    IsUnit M.det :=
  (isUnit_iff_isUnit_det M).mp hM.1

/-- Over a nontrivial commutative ring, every inverse Z-matrix has nonzero determinant. -/
theorem IsInverseZMatrix.det_ne_zero [Nontrivial R] {M : Matrix ι ι R}
    (hM : M.IsInverseZMatrix) : M.det ≠ 0 :=
  hM.isUnit_det.ne_zero

/-- Transposing an inverse Z-matrix preserves the inverse Z-matrix property. -/
theorem IsInverseZMatrix.transpose {M : Matrix ι ι R} (hM : M.IsInverseZMatrix) :
    Mᵀ.IsInverseZMatrix := by
  refine ⟨?_, ?_⟩
  · exact (isUnit_iff_isUnit_det Mᵀ).mpr (by simpa [det_transpose] using hM.isUnit_det)
  · rw [← transpose_nonsing_inv]
    exact hM.inv_isZMatrix.transpose

/-- A matrix transpose is an inverse Z-matrix iff the original matrix is an inverse Z-matrix. -/
theorem isInverseZMatrix_transpose_iff {M : Matrix ι ι R} :
    Mᵀ.IsInverseZMatrix ↔ M.IsInverseZMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Simultaneous reindexing along an equivalence preserves `Matrix.IsInverseZMatrix`. -/
theorem isInverseZMatrix_submatrix_equiv_iff [Fintype κ] [DecidableEq κ] {M : Matrix ι ι R}
    (e : κ ≃ ι) : (M.submatrix e e).IsInverseZMatrix ↔ M.IsInverseZMatrix := by
  have hsub_eq : M.submatrix e e = reindex e.symm e.symm M := rfl
  have hinv : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
    rw [hsub_eq, inv_reindex]; rfl
  have hunit : IsUnit (M.submatrix e e) ↔ IsUnit M := by
    rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self, ← isUnit_iff_isUnit_det]
  rw [isInverseZMatrix_iff, isInverseZMatrix_iff, hunit, hinv, isZMatrix_submatrix_equiv]

end InvZ

section InvM

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite real square matrix `M : Matrix ι ι ℝ` is an **inverse M-matrix** if it is a matrix
unit and its inverse `M⁻¹` is a nonsingular M-matrix. -/
def IsInverseMMatrix (M : Matrix ι ι ℝ) : Prop :=
  IsUnit M ∧ M⁻¹.IsNonsingularMMatrix

/-- Definitional expansion of `Matrix.IsInverseMMatrix`. -/
theorem isInverseMMatrix_def (M : Matrix ι ι ℝ) :
    M.IsInverseMMatrix ↔ IsUnit M ∧ M⁻¹.IsNonsingularMMatrix := Iff.rfl

/-- `M.IsInverseMMatrix` holds iff `M` is a unit and `M⁻¹` is a nonsingular M-matrix. -/
@[simp, grind =]
theorem isInverseMMatrix_iff {M : Matrix ι ι ℝ} :
    M.IsInverseMMatrix ↔ IsUnit M ∧ M⁻¹.IsNonsingularMMatrix := Iff.rfl

/-- Every inverse M-matrix is a matrix unit. -/
theorem IsInverseMMatrix.isUnit {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) : IsUnit M :=
  hM.1

/-- The inverse of an inverse M-matrix is a nonsingular M-matrix. -/
theorem IsInverseMMatrix.inv_isNonsingularMMatrix {M : Matrix ι ι ℝ}
    (hM : M.IsInverseMMatrix) : M⁻¹.IsNonsingularMMatrix :=
  hM.2

/-- Every inverse M-matrix is an inverse Z-matrix. -/
theorem IsInverseMMatrix.isInverseZMatrix {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) :
    M.IsInverseZMatrix :=
  ⟨hM.1, hM.2.isZMatrix⟩

/-- Every inverse M-matrix has strictly positive determinant. -/
theorem IsInverseMMatrix.det_pos {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) : 0 < M.det := by
  have hmul : M.det * (M⁻¹).det = 1 := by
    rw [← det_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).mp hM.1), det_one]
  have hinv_pos : 0 < (M⁻¹).det := hM.inv_isNonsingularMMatrix.det_pos
  exact pos_of_mul_pos_left (by linarith : 0 < M.det * (M⁻¹).det) hinv_pos.le

/-- Every inverse M-matrix has nonzero determinant. -/
theorem IsInverseMMatrix.det_ne_zero {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) :
    M.det ≠ 0 :=
  hM.det_pos.ne'

private lemma isNonsingularMMatrix_transpose {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    Aᵀ.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.transpose, hA.isPMatrix.transpose⟩

/-- Transposing an inverse M-matrix preserves the inverse M-matrix property. -/
theorem IsInverseMMatrix.transpose {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) :
    Mᵀ.IsInverseMMatrix := by
  refine ⟨?_, ?_⟩
  · exact (isUnit_iff_isUnit_det Mᵀ).mpr (by simpa [det_transpose] using hM.det_ne_zero.isUnit)
  · rw [← transpose_nonsing_inv]
    exact isNonsingularMMatrix_transpose hM.inv_isNonsingularMMatrix

/-- A matrix transpose is an inverse M-matrix iff the original matrix is an inverse M-matrix. -/
theorem isInverseMMatrix_transpose_iff {M : Matrix ι ι ℝ} :
    Mᵀ.IsInverseMMatrix ↔ M.IsInverseMMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Every inverse M-matrix is entrywise nonnegative. -/
theorem IsInverseMMatrix.isEntrywiseNonneg {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) :
    M.IsEntrywiseNonneg := by
  obtain ⟨α, N, _, hN, hρ, hEq⟩ := hM.inv_isNonsingularMMatrix
  have hM_eq : M = (α • (1 : Matrix ι ι ℝ) - N)⁻¹ := by
    rw [← hEq, nonsing_inv_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.1)]
  rw [hM_eq]
  exact inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hN hρ

/-- The inverse of a nonsingular M-matrix is an inverse M-matrix. -/
theorem IsNonsingularMMatrix.inv_isInverseMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : A⁻¹.IsInverseMMatrix := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  refine ⟨isUnit_nonsing_inv_iff.mpr hA.isUnit, ?_⟩
  rwa [nonsing_inv_nonsing_inv A hdet]

/-- `A⁻¹` is an inverse M-matrix iff `A` is a nonsingular M-matrix. -/
theorem isInverseMMatrix_inv_iff_isNonsingularMMatrix {A : Matrix ι ι ℝ} :
    A⁻¹.IsInverseMMatrix ↔ A.IsNonsingularMMatrix := by
  constructor
  · rintro ⟨hu, hinv⟩
    have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (isUnit_nonsing_inv_iff.mp hu)
    rwa [nonsing_inv_nonsing_inv A hdetA] at hinv
  · exact IsNonsingularMMatrix.inv_isInverseMMatrix

/-- Simultaneous reindexing along an equivalence preserves `Matrix.IsInverseMMatrix`. -/
theorem isInverseMMatrix_submatrix_equiv_iff [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℝ}
    (e : κ ≃ ι) : (M.submatrix e e).IsInverseMMatrix ↔ M.IsInverseMMatrix := by
  have hsub_eq : M.submatrix e e = reindex e.symm e.symm M := rfl
  have hinv : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
    rw [hsub_eq, inv_reindex]; rfl
  have hunit : IsUnit (M.submatrix e e) ↔ IsUnit M := by
    rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self, ← isUnit_iff_isUnit_det]
  have hns : (M⁻¹.submatrix e e).IsNonsingularMMatrix ↔ M⁻¹.IsNonsingularMMatrix := by
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
      isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isZMatrix_submatrix_equiv,
      isPMatrix_submatrix_equiv_iff]
  rw [isInverseMMatrix_iff, isInverseMMatrix_iff, hunit, hinv, hns]

end InvM

end Definitions

/-! ### 2. Principal minor positivity of inverses of nonsingular M-matrices -/

section InvPMatrix

private lemma inv_isPMatrix_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsNonsingularMMatrix) : A⁻¹.IsPMatrix := by
  rw [isPMatrix_iff]
  intro s hs
  let k : ℕ := sᶜ.card
  have hk : n - k = s.card := by
    have hsum : sᶜ.card + s.card = n := by
      simp
    omega
  have hJ := det_mul_det_submatrix_adjugate A (I := sᶜ) (J := sᶜ) rfl rfl
  have hsign : ((-1 : ℝ) ^ (∑ i ∈ sᶜ, (i : ℕ) + ∑ j ∈ sᶜ, (j : ℕ))) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have hord_eq : ∀ {t₁ t₂ : Finset (Fin n)} (_ : t₁ = t₂) {m : ℕ}
      (h₁ : t₁.card = m) (h₂ : t₂.card = m),
      t₁.orderEmbOfFin h₁ = t₂.orderEmbOfFin h₂ := by
    rintro t₁ t₂ rfl m h₁ h₂
    rfl
  have hemb :
      (sᶜ)ᶜ.orderEmbOfFin (k := n - k) (by rw [Finset.card_compl, Fintype.card_fin]) =
        s.orderEmbOfFin hk.symm :=
    hord_eq (compl_compl s) _ hk.symm
  have hlhs_emb :
      (adjugate A).submatrix
          ((sᶜ)ᶜ.orderEmbOfFin (k := n - k) (by rw [Finset.card_compl, Fintype.card_fin]))
          ((sᶜ)ᶜ.orderEmbOfFin (k := n - k) (by rw [Finset.card_compl, Fintype.card_fin])) =
        (adjugate A).submatrix (s.orderEmbOfFin hk.symm) (s.orderEmbOfFin hk.symm) := by
    rw [hemb]
  have hlhs_det :
      ((adjugate A).submatrix (s.orderEmbOfFin hk.symm) (s.orderEmbOfFin hk.symm)).det =
        (adjugate A).principalMinor s := by
    rw [← principalMinor_univ]
    change ((adjugate A).submatrix (s.orderEmbOfFin hk.symm).toEmbedding
      (s.orderEmbOfFin hk.symm).toEmbedding).principalMinor Finset.univ = _
    rw [principalMinor_submatrix, Finset.map_orderEmbOfFin_univ]
  have hrhs_det :
      (A.submatrix (sᶜ.orderEmbOfFin (rfl : sᶜ.card = k))
        (sᶜ.orderEmbOfFin (rfl : sᶜ.card = k))).det = A.principalMinor sᶜ := by
    rw [← principalMinor_univ]
    change (A.submatrix (sᶜ.orderEmbOfFin (rfl : sᶜ.card = k)).toEmbedding
      (sᶜ.orderEmbOfFin (rfl : sᶜ.card = k)).toEmbedding).principalMinor Finset.univ = _
    rw [principalMinor_submatrix, Finset.map_orderEmbOfFin_univ]
  rw [hlhs_emb, hlhs_det, hrhs_det, hsign, one_mul, hk] at hJ
  have hadj : adjugate A = A.det • A⁻¹ := by
    rw [inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hA.det_ne_zero, one_smul]
  rw [hadj, principalMinor_smul] at hJ
  have hdet_pos : 0 < A.det := hA.det_pos
  have hpow_pos : 0 < A.det ^ s.card := pow_pos hdet_pos _
  have hcompl_pos : 0 < A.principalMinor sᶜ := by
    rcases sᶜ.eq_empty_or_nonempty with hc | hc
    · rw [hc, principalMinor_empty]; exact zero_lt_one
    · exact hA.isPMatrix.principalMinor_pos hc
  have hmul_eq : A.det ^ s.card * (A.det * A⁻¹.principalMinor s) =
      A.det ^ s.card * A.principalMinor sᶜ := by
    linarith
  have hdet_inv_eq : A.det * A⁻¹.principalMinor s = A.principalMinor sᶜ :=
    mul_left_cancel₀ hpow_pos.ne' hmul_eq
  exact pos_of_mul_pos_right (hdet_inv_eq.symm ▸ hcompl_pos) hdet_pos.le

/-- **Principal-minor positivity of inverse M-matrices**: the inverse of every nonsingular
M-matrix is a P-matrix. -/
theorem IsNonsingularMMatrix.inv_isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) : A⁻¹.IsPMatrix := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hAe : (A.submatrix e e).IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨(isZMatrix_submatrix_equiv e).mpr hA.isZMatrix,
        (isPMatrix_submatrix_equiv_iff e).mpr hA.isPMatrix⟩
  have hinv_eq : (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
    have hsub_eq : A.submatrix e e = reindex e.symm e.symm A := rfl
    rw [hsub_eq, inv_reindex]; rfl
  have hPe : (A⁻¹.submatrix e e).IsPMatrix := hinv_eq ▸ inv_isPMatrix_fin hAe
  exact (isPMatrix_submatrix_equiv_iff e).mp hPe

/-- Every inverse M-matrix is a P-matrix. -/
theorem IsInverseMMatrix.isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) : M.IsPMatrix := by
  have hM_eq : M = (M⁻¹)⁻¹ :=
    (nonsing_inv_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.1)).symm
  rw [hM_eq]
  exact hM.inv_isNonsingularMMatrix.inv_isPMatrix

/-- Every nonempty principal minor of an inverse M-matrix is strictly positive. -/
theorem IsInverseMMatrix.principalMinor_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) {s : Finset ι} (hs : s.Nonempty) :
    0 < M.principalMinor s :=
  hM.isPMatrix.principalMinor_pos hs

/-- Every diagonal entry of an inverse M-matrix is strictly positive. -/
theorem IsInverseMMatrix.diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix) (i : ι) : 0 < M i i :=
  hM.isPMatrix.diag_pos i

end InvPMatrix

/-! ### 3. Equivalence of entrywise nonnegative inverse Z-matrices and inverse M-matrices -/

section NonnegEquiv

private lemma exists_shift_nonneg_of_isZMatrix_aux {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix ι ι ℝ) - A).IsEntrywiseNonneg := by
  classical
  let _ := Fintype.ofFinite ι
  let α : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : ι, A i i < α := fun i ↦ by
    have hle : A i i ≤ ∑ j : ι, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, hα_gt, ?_⟩
  rw [isEntrywiseNonneg_iff]
  intro i j
  change 0 ≤ α * (1 : Matrix ι ι ℝ) i j - A i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
  · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `M` is entrywise nonnegative and invertible with Z-matrix inverse `M⁻¹`, then `M⁻¹` is a
nonsingular M-matrix. -/
theorem inv_isNonsingularMMatrix_of_isEntrywiseNonneg_of_isZMatrix_inv
    {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) (hu : IsUnit M) (hZ : M⁻¹.IsZMatrix) :
    M⁻¹.IsNonsingularMMatrix := by
  let A : Matrix ι ι ℝ := M⁻¹
  obtain ⟨α, hα_pos, _, hN⟩ := exists_shift_nonneg_of_isZMatrix_aux hZ
  let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
  let w : ι → ℝ := M *ᵥ (fun _ ↦ 1)
  have hdet_ne : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hu).ne_zero
  have hw_pos : ∀ i : ι, 0 < w i := fun i ↦ by
    have hrow : ∃ j : ι, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdet_ne (det_eq_zero_of_row_eq_zero i hall)
    obtain ⟨j, hj⟩ := hrow
    have hsum : 0 < ∑ k : ι, M i k :=
      Finset.sum_pos' (fun k _ ↦ hM.apply i k)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hM.apply i j) hj.symm⟩
    simpa [w, mulVec, dotProduct] using hsum
  have hAw : A *ᵥ w = fun _ ↦ 1 := by
    have hmul : A * M = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp hu)
    rw [show w = M *ᵥ (fun _ ↦ 1) from rfl, mulVec_mulVec, hmul, one_mulVec]
  have hNw_lt : ∀ i : ι, (N *ᵥ w) i < α * w i := fun i ↦ by
    have h1 : (N *ᵥ w) i = α * w i - 1 := by
      have hAi := congrFun hAw i
      simp only [N, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hAi ⊢
      linarith
    linarith
  have hρ : perronRoot N < α := perronRoot_lt_of_exists_pos_mulVec_lt hN hα_pos hw_pos hNw_lt
  exact ⟨α, N, hα_pos.le, hN, hρ, by simp [N, A]⟩

/-- **Johnson–Smith equivalence**: an entrywise nonnegative real matrix is an inverse Z-matrix if
and only if it is an inverse M-matrix. -/
theorem isInverseZMatrix_iff_isInverseMMatrix_of_nonneg {M : Matrix ι ι ℝ}
    (hM : M.IsEntrywiseNonneg) : M.IsInverseZMatrix ↔ M.IsInverseMMatrix :=
  ⟨fun hZ ↦ ⟨hZ.isUnit, inv_isNonsingularMMatrix_of_isEntrywiseNonneg_of_isZMatrix_inv
      hM hZ.isUnit hZ.inv_isZMatrix⟩,
    IsInverseMMatrix.isInverseZMatrix⟩

/-- Every entrywise nonnegative inverse Z-matrix is a P-matrix. -/
theorem IsInverseZMatrix.isPMatrix {M : Matrix ι ι ℝ} (hZ : M.IsInverseZMatrix)
    (hM : M.IsEntrywiseNonneg) : M.IsPMatrix :=
  ((isInverseZMatrix_iff_isInverseMMatrix_of_nonneg hM).mp hZ).isPMatrix

/-- Every nonempty principal minor of an entrywise nonnegative inverse Z-matrix is positive. -/
theorem IsInverseZMatrix.principalMinor_pos {M : Matrix ι ι ℝ} (hZ : M.IsInverseZMatrix)
    (hM : M.IsEntrywiseNonneg) {s : Finset ι} (hs : s.Nonempty) : 0 < M.principalMinor s :=
  (hZ.isPMatrix hM).principalMinor_pos hs

/-- Every diagonal entry of an entrywise nonnegative inverse Z-matrix is positive. -/
theorem IsInverseZMatrix.diag_pos {M : Matrix ι ι ℝ} (hZ : M.IsInverseZMatrix)
    (hM : M.IsEntrywiseNonneg) (i : ι) : 0 < M i i :=
  (hZ.isPMatrix hM).diag_pos i

/-- Every entrywise nonnegative inverse Z-matrix has strictly positive determinant. -/
theorem IsInverseZMatrix.det_pos {M : Matrix ι ι ℝ} (hZ : M.IsInverseZMatrix)
    (hM : M.IsEntrywiseNonneg) : 0 < M.det :=
  ((isInverseZMatrix_iff_isInverseMMatrix_of_nonneg hM).mp hZ).det_pos

/-- Every `2 × 2` principal submatrix determinant `M i i * M j j - M i j * M j i` (`i ≠ j`) of an
entrywise nonnegative inverse Z-matrix is strictly positive. -/
theorem IsInverseZMatrix.det_submatrix_two_pos {M : Matrix ι ι ℝ} (hZ : M.IsInverseZMatrix)
    (hM : M.IsEntrywiseNonneg) {i j : ι} (hij : i ≠ j) :
    0 < (M.submatrix ![i, j] ![i, j]).det := by
  rw [← principalMinor_pair_eq_det_submatrix M hij]
  exact hZ.principalMinor_pos hM (Finset.insert_nonempty i {j})

end NonnegEquiv

/-! ### 4. The `2 × 2` determinant characterization -/

section FinTwo

/-- A `2 × 2` entrywise nonnegative real matrix is an inverse Z-matrix if and only if its
determinant is strictly positive. -/
theorem isInverseZMatrix_finTwo_iff_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsEntrywiseNonneg) : M.IsInverseZMatrix ↔ 0 < M.det := by
  constructor
  · intro hZ; exact hZ.det_pos hM
  · intro hdet
    have hunit : IsUnit M := (isUnit_iff_isUnit_det M).mpr hdet.ne'.isUnit
    refine ⟨hunit, ?_⟩
    rw [isZMatrix_iff]
    intro i j hij
    rw [inv_def, Matrix.smul_apply, adjugate_fin_two, Ring.inverse_eq_inv', smul_eq_mul]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h01 : 0 ≤ M 0 1 := hM.apply 0 1
      simpa using mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hdet).le (neg_nonpos.mpr h01)
    · have h10 : 0 ≤ M 1 0 := hM.apply 1 0
      simpa using mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hdet).le (neg_nonpos.mpr h10)
    · exact absurd rfl hij

/-- A `2 × 2` real matrix is an inverse M-matrix if and only if it is entrywise nonnegative and has
strictly positive determinant. -/
theorem isInverseMMatrix_finTwo_iff_nonneg_and_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M.IsInverseMMatrix ↔ M.IsEntrywiseNonneg ∧ 0 < M.det := by
  refine ⟨fun hM ↦ ⟨hM.isEntrywiseNonneg, hM.det_pos⟩, fun ⟨hM, hdet⟩ ↦ ?_⟩
  exact (isInverseZMatrix_iff_isInverseMMatrix_of_nonneg hM).mp
    ((isInverseZMatrix_finTwo_iff_det_pos hM).mpr hdet)

end FinTwo

/-! ### 5. Positive diagonal-shift realization of inverse Z-matrices -/

section PositiveShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma linfty_opNorm_one_le :
    (open scoped Matrix.Norms.Operator in ‖(1 : Matrix ι ι ℝ)‖) ≤ 1 := by
  open scoped Matrix.Norms.Operator in
  rw [show (1 : Matrix ι ι ℝ) = diagonal (fun _ ↦ (1 : ℝ)) from rfl,
    linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

/-- Adding a sufficiently large positive scalar multiple of the identity matrix to any strictly
entrywise positive real matrix produces an inverse Z-matrix. -/
theorem exists_pos_smul_add_isInverseZMatrix {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) :
    ∃ α : ℝ, 0 < α ∧ (α • (1 : Matrix ι ι ℝ) + M).IsInverseZMatrix := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [isInverseZMatrix_iff]
    refine ⟨?_, ?_⟩
    · rw [show (1 : ℝ) • (1 : Matrix ι ι ℝ) + M = 1 from Subsingleton.elim _ _]
      exact isUnit_one
    · rw [isZMatrix_iff]
      intro i
      exact isEmptyElim i
  · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι ↦ M p.1 p.2)
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hM p.1 p.2
    have hm_le : ∀ i j : ι, m ≤ M i j := fun i j ↦
      Finset.inf'_le (f := fun p : ι × ι ↦ M p.1 p.2) (Finset.mem_univ (i, j))
    let K : ℝ := open scoped Matrix.Norms.Operator in ‖M‖
    have hK_nonneg : 0 ≤ K := open scoped Matrix.Norms.Operator in norm_nonneg M
    let α : ℝ := max (2 * K + 1) (2 * K ^ 2 / m + 1)
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hα_gt_K : 2 * K < α := by
      have h1 : 2 * K < 2 * K + 1 := by linarith
      exact lt_of_lt_of_le h1 (le_max_left _ _)
    have hα_gt_m : 2 * K ^ 2 / m < α := by
      have h1 : 2 * K ^ 2 / m < 2 * K ^ 2 / m + 1 := by linarith
      exact lt_of_lt_of_le h1 (le_max_right _ _)
    let B : Matrix ι ι ℝ := α⁻¹ • M
    have hB_norm : (open scoped Matrix.Norms.Operator in ‖B‖) < 1 / 2 := by
      open scoped Matrix.Norms.Operator in
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), ← div_eq_inv_mul]
      exact (div_lt_iff₀ hα_pos).mpr (by linarith)
    have hnegB_norm : (open scoped Matrix.Norms.Operator in ‖-B‖) < 1 := by
      open scoped Matrix.Norms.Operator in
      rw [norm_neg]
      exact hB_norm.trans (by norm_num)
    have huB : IsUnit (1 + B) := by
      have hu := isUnit_one_sub_of_norm_lt_one hnegB_norm
      simpa [sub_neg_eq_add] using hu
    let S : Matrix ι ι ℝ := (1 + B)⁻¹
    have hBS : (1 + B) * S = 1 :=
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp huB)
    have hSB : S * (1 + B) = 1 :=
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp huB)
    have hS_eq₁ : S = 1 - B * S := by
      calc S = (1 + B) * S - B * S := by rw [add_mul, one_mul, add_sub_cancel_right]
        _ = 1 - B * S := by rw [hBS]
    have hS_eq₂ : S = 1 - B + B ^ 2 * S := by
      calc S = 1 - B * S := hS_eq₁
        _ = 1 - B * (1 - B * S) := by conv_lhs => rw [hS_eq₁]
        _ = 1 - B + B ^ 2 * S := by rw [mul_sub, mul_one, ← sub_add, pow_two, mul_assoc]
    have hS_norm : (open scoped Matrix.Norms.Operator in ‖S‖) ≤ 2 := by
      open scoped Matrix.Norms.Operator in
      have h1 : ‖S‖ ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖B * S‖ := by
        conv_lhs => rw [hS_eq₁]
        exact norm_sub_le _ _
      have h2 : ‖B * S‖ ≤ ‖B‖ * ‖S‖ := linfty_opNorm_mul B S
      have h3 : ‖B‖ * ‖S‖ ≤ (1 / 2) * ‖S‖ :=
        mul_le_mul_of_nonneg_right hB_norm.le (norm_nonneg S)
      have h4 : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := linfty_opNorm_one_le
      linarith
    have hB2S_bound : ∀ i j : ι, |(B ^ 2 * S) i j| < α⁻¹ * m := fun i j ↦ by
      open scoped Matrix.Norms.Operator in
      have hB2S_apply : |(B ^ 2 * S) i j| ≤ ‖B‖ ^ 2 * ‖S‖ := by
        calc |(B ^ 2 * S) i j| = ‖(B ^ 2 * S) i j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖B ^ 2 * S‖ := norm_apply_le_linfty_opNorm (B ^ 2 * S) i j
          _ ≤ ‖B ^ 2‖ * ‖S‖ := linfty_opNorm_mul _ _
          _ ≤ (‖B‖ * ‖B‖) * ‖S‖ := by
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right (linfty_opNorm_mul B B) (norm_nonneg S)
          _ = ‖B‖ ^ 2 * ‖S‖ := by rw [sq]
      have hB_norm_eq : ‖B‖ = K / α := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), ← div_eq_inv_mul]
      have hK_ineq : 2 * K ^ 2 < α * m := (div_lt_iff₀ hm_pos).mp hα_gt_m
      have hle2 : (K / α) ^ 2 * ‖S‖ ≤ (K / α) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hS_norm (sq_nonneg _)
      have hlt : (K / α) ^ 2 * 2 < α⁻¹ * m := by
        rw [div_pow, div_mul_eq_mul_div, mul_comm (K ^ 2) 2, ← div_eq_inv_mul,
          div_lt_div_iff₀ (sq_pos_of_pos hα_pos) hα_pos]
        nlinarith
      rw [hB_norm_eq] at hB2S_apply
      linarith
    have hSZ : S.IsZMatrix := by
      rw [isZMatrix_iff]
      intro i j hij
      have hS_apply : S i j = -B i j + (B ^ 2 * S) i j := by
        conv_lhs => rw [hS_eq₂]
        simp [Matrix.one_apply_ne hij]
      have hBij : α⁻¹ * m ≤ B i j := by
        simp only [B, Matrix.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hm_le i j) (inv_nonneg.mpr hα_pos.le)
      have hle_abs : (B ^ 2 * S) i j ≤ |(B ^ 2 * S) i j| := le_abs_self _
      have hB2S_lt := hB2S_bound i j
      linarith
    have hEq : α • (1 : Matrix ι ι ℝ) + M = α • (1 + B) := by
      simp [B, smul_add, smul_smul, mul_inv_cancel₀ hα_pos.ne']
    have hu_mat : IsUnit (α • (1 : Matrix ι ι ℝ) + M) := by
      rw [hEq, isUnit_iff_isUnit_det, det_smul]
      exact (pow_ne_zero _ hα_pos.ne').isUnit.mul ((isUnit_iff_isUnit_det _).mp huB)
    have hinv_mat : (α • (1 : Matrix ι ι ℝ) + M)⁻¹ = α⁻¹ • S := by
      apply inv_eq_left_inv
      rw [hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα_pos.ne',
        one_smul, hSB]
    refine ⟨α, hα_pos, hu_mat, ?_⟩
    rw [hinv_mat]
    exact hSZ.smul_of_nonneg (inv_nonneg.mpr hα_pos.le)

/-- Adding a sufficiently large positive scalar multiple of the identity matrix to any strictly
entrywise positive real matrix produces an inverse M-matrix. -/
theorem exists_pos_smul_add_isInverseMMatrix {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) :
    ∃ α : ℝ, 0 < α ∧ (α • (1 : Matrix ι ι ℝ) + M).IsInverseMMatrix := by
  obtain ⟨α, hα, hZ⟩ := exists_pos_smul_add_isInverseZMatrix hM
  refine ⟨α, hα, (isInverseZMatrix_iff_isInverseMMatrix_of_nonneg ?_).mp hZ⟩
  rw [isEntrywiseNonneg_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.one_apply_eq] using (add_pos hα (hM i i)).le
  · simpa [Matrix.one_apply_ne hij] using (hM i j).le

end PositiveShift

/-! ### 6. Additive closure of inverse M-matrices under nonnegative diagonal shifts -/

section AddDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isInverseMMatrix_add_diagonal_piSingle {M : Matrix ι ι ℝ}
    (hM : M.IsInverseMMatrix) (k : ι) {c : ℝ} (hc : 0 ≤ c) :
    (M + diagonal (Pi.single k c)).IsInverseMMatrix := by
  let A : Matrix ι ι ℝ := M⁻¹
  have hA : A.IsNonsingularMMatrix := hM.inv_isNonsingularMMatrix
  have hAM : A * M = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp hM.1)
  have hAkk : 0 < A k k := hA.isPMatrix.diag_pos k
  have hdenom : 0 < 1 + c * A k k := by nlinarith
  let t : ℝ := c / (1 + c * A k k)
  have ht_nonneg : 0 ≤ t := div_nonneg hc hdenom.le
  let d_single : ι → ℝ := Pi.single k c
  let B : Matrix ι ι ℝ := A - t • vecMulVec (fun i ↦ A i k) (fun j ↦ A k j)
  have hBM : B * (M + diagonal d_single) = 1 := by
    ext i j
    have hAM_ij : (A * M) i j = (1 : Matrix ι ι ℝ) i j := congrFun (congrFun hAM i) j
    have hAM_kj : (A * M) k j = (1 : Matrix ι ι ℝ) k j := congrFun (congrFun hAM k) j
    have hmul_uv : (vecMulVec (fun r ↦ A r k) (fun s ↦ A k s) * M) i j =
        A i k * (1 : Matrix ι ι ℝ) k j := by
      simp only [Matrix.mul_apply, vecMulVec_apply]
      calc ∑ l : ι, A i k * A k l * M l j
          = A i k * ∑ l : ι, A k l * M l j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = A i k * (A * M) k j := by rw [← Matrix.mul_apply]
        _ = A i k * (1 : Matrix ι ι ℝ) k j := by rw [hAM_kj]
    have hAd : (A * diagonal d_single) i j = A i j * d_single j := by
      simp [Matrix.mul_apply, diagonal_apply]
    have huv_d : (vecMulVec (fun r ↦ A r k) (fun s ↦ A k s) * diagonal d_single) i j =
        A i k * A k j * d_single j := by
      simp [Matrix.mul_apply, vecMulVec_apply, diagonal_apply]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_assoc,
      smul_mul_assoc, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hAM_ij, hmul_uv, hAd, huv_d]
    by_cases hjk : j = k
    · subst hjk
      have ht_eq : t * (1 + c * A j j) = c := div_mul_cancel₀ c hdenom.ne'
      simp only [d_single, Matrix.one_apply_eq, Pi.single_eq_same]
      linear_combination -(A i j * ht_eq)
    · simp [d_single, Matrix.one_apply_ne (Ne.symm hjk), Pi.single_eq_of_ne hjk]
  have hMB : (M + diagonal d_single) * B = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).mp hBM
  have hu : IsUnit (M + diagonal d_single) := by
    rw [isUnit_iff_isUnit_det]
    have hdet_mul : (M + diagonal d_single).det * B.det = 1 := by
      rw [← det_mul, hMB, det_one]
    exact (left_ne_zero_of_mul_eq_one hdet_mul).isUnit
  have hinv : (M + diagonal d_single)⁻¹ = B := inv_eq_left_inv hBM
  have hBZ : B.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have hsub1 : 1 - t * A k k = (1 + c * A k k)⁻¹ := by
      have h : (1 - t * A k k) * (1 + c * A k k) = 1 := by
        have ht_eq : t * (1 + c * A k k) = c := div_mul_cancel₀ c hdenom.ne'
        linear_combination -(A k k * ht_eq)
      exact eq_inv_of_mul_eq_one_left h
    by_cases hik : i = k
    · subst hik
      have hAkj : A i j ≤ 0 := hA.isZMatrix.offDiag_nonpos hij
      have hfac : A i j - t * (A i i * A i j) = A i j * (1 - t * A i i) := by ring
      rw [hfac, hsub1]
      exact mul_nonpos_of_nonpos_of_nonneg hAkj (inv_nonneg.mpr hdenom.le)
    · by_cases hjk : j = k
      · subst hjk
        have hAik : A i j ≤ 0 := hA.isZMatrix.offDiag_nonpos hij
        have hfac : A i j - t * (A i j * A j j) = A i j * (1 - t * A j j) := by ring
        rw [hfac, hsub1]
        exact mul_nonpos_of_nonpos_of_nonneg hAik (inv_nonneg.mpr hdenom.le)
      · have hAij : A i j ≤ 0 := hA.isZMatrix.offDiag_nonpos hij
        have hAik : A i k ≤ 0 := hA.isZMatrix.offDiag_nonpos hik
        have hAkj : A k j ≤ 0 := hA.isZMatrix.offDiag_nonpos (Ne.symm hjk)
        have hprod : 0 ≤ t * (A i k * A k j) :=
          mul_nonneg ht_nonneg (mul_nonneg_of_nonpos_of_nonpos hAik hAkj)
        linarith
  have hnonneg : (M + diagonal d_single).IsEntrywiseNonneg := by
    refine hM.isEntrywiseNonneg.add ?_
    rw [isEntrywiseNonneg_diagonal_iff]
    intro i
    by_cases hik : i = k
    · subst hik; simp [d_single, hc]
    · simp [d_single, hik]
  refine (isInverseZMatrix_iff_isInverseMMatrix_of_nonneg hnonneg).mp ⟨hu, ?_⟩
  rwa [hinv]

/-- Adding any nonnegative diagonal matrix to an inverse M-matrix yields an inverse M-matrix. -/
theorem IsInverseMMatrix.add_diagonal {M : Matrix ι ι ℝ} (hM : M.IsInverseMMatrix)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : (M + diagonal d).IsInverseMMatrix := by
  let f : ι → ι → ℝ := fun k ↦ Pi.single k (d k)
  have hsum : ∀ s : Finset ι, (M + diagonal (∑ k ∈ s, f k)).IsInverseMMatrix := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hM
    | @insert a s ha ih =>
      have hdiag :
          diagonal (∑ k ∈ insert a s, f k) = diagonal (∑ k ∈ s, f k) + diagonal (f a) := by
        rw [Finset.sum_insert ha, add_comm (f a)]
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hdiag, ← add_assoc]
      exact isInverseMMatrix_add_diagonal_piSingle ih a (hd a)
  have hd_eq : ∑ k : ι, f k = d := by
    ext i
    simp [f]
  simpa [hd_eq] using hsum Finset.univ

/-- Adding any nonnegative diagonal matrix to an entrywise nonnegative inverse Z-matrix yields an
entrywise nonnegative inverse Z-matrix. -/
theorem IsInverseZMatrix.add_diagonal_of_nonneg {M : Matrix ι ι ℝ} (hZ : M.IsInverseZMatrix)
    (hM : M.IsEntrywiseNonneg) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (M + diagonal d).IsInverseZMatrix :=
  (((isInverseZMatrix_iff_isInverseMMatrix_of_nonneg hM).mp hZ).add_diagonal hd).isInverseZMatrix

end AddDiagonal

/-! ### 7. Friedland's convexity theorem for the Perron root of `diagonal d * M` -/

section FriedlandConvexity

private lemma convex_nonneg_orthant {ι : Type*} : Convex ℝ {d : ι → ℝ | ∀ i, 0 ≤ d i} := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hd₁ i)) (mul_nonneg hb (hd₂ i))

private lemma perronRoot_lt_eventually_of_tendsto {ι : Type*} [Fintype ι] {l : Filter ℝ}
    {F : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} (hF_tend : Tendsto F l (𝓝 B))
    (hF_nonneg : ∀ᶠ t in l, (F t).IsEntrywiseNonneg)
    (hB_nonneg : B.IsEntrywiseNonneg) {γ : ℝ} (hγ : perronRoot B < γ) :
    ∀ᶠ t in l, perronRoot (F t) < γ := by
  classical
  have hγ_pos : 0 < γ := lt_of_le_of_lt (perronRoot_nonneg B) hγ
  obtain ⟨w, hw_pos, hBw⟩ := ((tfae_perronRoot_lt hB_nonneg hγ_pos).out 1 4).mp hγ
  have hlt_all : ∀ᶠ t in l, ∀ i : ι, ((F t) *ᵥ w) i < γ * w i := by
    rw [eventually_all]
    intro i
    have hcont : Continuous fun A : Matrix ι ι ℝ ↦ (A *ᵥ w) i :=
      (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
    have htend_i : Tendsto (fun t ↦ ((F t) *ᵥ w) i) l (𝓝 ((B *ᵥ w) i)) :=
      (hcont.tendsto B).comp hF_tend
    exact htend_i.eventually (eventually_lt_nhds (hBw i))
  filter_upwards [hF_nonneg, hlt_all] with t ht_nonneg ht_lt
  exact perronRoot_lt_of_exists_pos_mulVec_lt ht_nonneg hγ_pos hw_pos ht_lt

private lemma sum_zMatrix_ratio_le_sum {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ_off : ∀ i j : ι, i ≠ j → Q i j ≤ 0) {r : ι → ℝ}
    (hQ_row : ∀ i : ι, ∑ j : ι, Q i j = r i) (hQ_col : ∀ j : ι, ∑ i : ι, Q i j = r j)
    {p : ι → ℝ} (hp_pos : ∀ i : ι, 0 < p i) :
    ∑ i : ι, ∑ j : ι, Q i j * (p j / p i) ≤ ∑ i : ι, r i := by
  have hQ_sum : ∑ i : ι, ∑ j : ι, Q i j = ∑ i : ι, r i :=
    Finset.sum_congr rfl fun i _ ↦ hQ_row i
  have hQ_log_sum : ∑ i : ι, ∑ j : ι, Q i j * (Real.log (p j) - Real.log (p i)) = 0 := by
    have hsplit : ∀ i j : ι,
        Q i j * (Real.log (p j) - Real.log (p i)) =
          Q i j * Real.log (p j) - Q i j * Real.log (p i) := fun i j ↦ mul_sub _ _ _
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have h1 : (∑ j : ι, ∑ i : ι, Q i j * Real.log (p j)) =
        ∑ j : ι, r j * Real.log (p j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hQ_col j]
    have h2 : (∑ i : ι, ∑ j : ι, Q i j * Real.log (p i)) =
        ∑ i : ι, r i * Real.log (p i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hQ_row i]
    rw [h1, h2, sub_self]
  have hterm : ∀ i j : ι,
      Q i j * (p j / p i - 1) ≤ Q i j * (Real.log (p j) - Real.log (p i)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [(hp_pos i).ne']
    · have hexp : Real.log (p j) - Real.log (p i) + 1 ≤ p j / p i := by
        have h := Real.add_one_le_exp (Real.log (p j) - Real.log (p i))
        rwa [Real.exp_sub, Real.exp_log (hp_pos j), Real.exp_log (hp_pos i)] at h
      exact mul_le_mul_of_nonpos_left (by linarith) (hQ_off i j hij)
  have hsum_le :
      ∑ i : ι, ∑ j : ι, Q i j * (p j / p i - 1) ≤
        ∑ i : ι, ∑ j : ι, Q i j * (Real.log (p j) - Real.log (p i)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hsplit :
      ∑ i : ι, ∑ j : ι, Q i j * (p j / p i - 1) =
        (∑ i : ι, ∑ j : ι, Q i j * (p j / p i)) - ∑ i : ι, ∑ j : ι, Q i j := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith [hsum_le, hsplit, hQ_log_sum, hQ_sum]

private lemma exists_pos_shift_of_offDiag_neg {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hoff : ∀ i j : ι, i ≠ j → B i j < 0) :
    ∃ (α : ℝ) (N : Matrix ι ι ℝ), 0 < α ∧ (∀ i j, 0 < N i j) ∧ B = α • 1 - N := by
  let _ := Fintype.ofFinite ι
  let α : ℝ := 1 + ∑ i : ι, max (B i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : ι, max (B i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : ι, B i i < α := fun i ↦ by
    have hle : B i i ≤ ∑ j : ι, max (B j j) 0 :=
      (le_max_left (B i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (B j j) 0) (Finset.mem_univ i)
    linarith
  let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - B
  refine ⟨α, N, hα_pos, fun i j ↦ ?_, by simp [N]⟩
  by_cases hij : i = j
  · subst hij
    simpa [N, Matrix.one_apply_eq] using sub_pos.mpr (hα_gt i)
  · simpa [N, Matrix.one_apply_ne hij] using neg_pos.mpr (hoff i j hij)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma friedland_linear_lower_bound_of_pos [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hM_inv : M.IsInverseZMatrix)
    {d₀ : ι → ℝ} (hd₀ : ∀ i, 0 < d₀ i) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∑ i, c i * d₀ i = perronRoot (diagonal d₀ * M) ∧
      ∀ d : ι → ℝ, (∀ i, 0 < d i) → ∑ i, c i * d i ≤ perronRoot (diagonal d * M) := by
  let A : Matrix ι ι ℝ := M⁻¹
  have hAM : A * M = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp hM_inv.isUnit)
  have hMA : M * A = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).mp hM_inv.isUnit)
  have hAZ : A.IsZMatrix := hM_inv.inv_isZMatrix
  let B₀ : Matrix ι ι ℝ := diagonal d₀ * M
  have hB₀_pos : ∀ i j : ι, 0 < B₀ i j := fun i j ↦ by
    simpa [B₀, diagonal_mul] using mul_pos (hd₀ i) (hM_pos i j)
  obtain ⟨r₀, hr₀_pos, x, hx_pos, hB₀x⟩ := exists_mulVec_eq_smul_of_pos hB₀_pos
  have hρ₀ : perronRoot B₀ = r₀ := by
    rw [perronRoot_def, spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ (hB₀_pos i j).le)
      hx_pos hB₀x, ENNReal.toReal_ofReal hr₀_pos.le]
  have hB₀T_pos : ∀ i j : ι, 0 < B₀ᵀ i j := fun i j ↦ hB₀_pos j i
  obtain ⟨r₀', hr₀'_pos, y', hy'_pos, hB₀Ty'⟩ := exists_mulVec_eq_smul_of_pos hB₀T_pos
  have hr₀'_eq : r₀' = r₀ := by
    have hρ₀T : perronRoot B₀ᵀ = r₀' := by
      rw [perronRoot_def, spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ (hB₀T_pos i j).le)
        hy'_pos hB₀Ty', ENNReal.toReal_ofReal hr₀'_pos.le]
    rw [← hρ₀T, perronRoot_transpose, hρ₀]
  have hy'x_pos : 0 < y' ⬝ᵥ x := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy'_pos i).le (hx_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hy'_pos i₀) (hx_pos i₀)⟩
  let y : ι → ℝ := (y' ⬝ᵥ x)⁻¹ • y'
  have hy_pos : ∀ i : ι, 0 < y i := fun i ↦ mul_pos (inv_pos.mpr hy'x_pos) (hy'_pos i)
  have hyx : y ⬝ᵥ x = 1 := by
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hy'x_pos.ne']
  have hB₀Ty : B₀ᵀ *ᵥ y = r₀ • y := by
    rw [mulVec_smul, hB₀Ty', hr₀'_eq, smul_comm]
  let w : ι → ℝ := M *ᵥ x
  have hw_pos : ∀ i : ι, 0 < w i := fun i ↦ by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hM_pos i j).le (hx_pos j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hM_pos i j₀) (hx_pos j₀)⟩
  have hdw : ∀ i : ι, d₀ i * w i = r₀ * x i := fun i ↦ by
    calc d₀ i * w i = (diagonal d₀ *ᵥ w) i := by rw [mulVec_diagonal]
      _ = (B₀ *ᵥ x) i := by rw [show w = M *ᵥ x from rfl, mulVec_mulVec]
      _ = r₀ * x i := by simpa using congrFun hB₀x i
  have hAw : A *ᵥ w = x := by
    rw [show w = M *ᵥ x from rfl, mulVec_mulVec, hAM, one_mulVec]
  have hATy : ∀ j : ι, (Aᵀ *ᵥ y) j = r₀⁻¹ * d₀ j * y j := fun j ↦ by
    have hATMT : Aᵀ * Mᵀ = 1 := by rw [← transpose_mul, hMA, transpose_one]
    have hB₀T_eq : B₀ᵀ = Mᵀ * diagonal d₀ := by
      simp [B₀, transpose_mul, diagonal_transpose]
    have h1 : diagonal d₀ *ᵥ y = r₀ • (Aᵀ *ᵥ y) := by
      calc diagonal d₀ *ᵥ y = (Aᵀ * Mᵀ) *ᵥ (diagonal d₀ *ᵥ y) := by rw [hATMT, one_mulVec]
        _ = ((Aᵀ * Mᵀ) * diagonal d₀) *ᵥ y := by rw [mulVec_mulVec]
        _ = (Aᵀ * (Mᵀ * diagonal d₀)) *ᵥ y := by rw [Matrix.mul_assoc]
        _ = Aᵀ *ᵥ (B₀ᵀ *ᵥ y) := by rw [← hB₀T_eq, ← mulVec_mulVec]
        _ = r₀ • (Aᵀ *ᵥ y) := by rw [hB₀Ty, mulVec_smul]
    have hj := congrFun h1 j
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
    calc (Aᵀ *ᵥ y) j = r₀⁻¹ * (r₀ * (Aᵀ *ᵥ y) j) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr₀_pos.ne', one_mul]
      _ = r₀⁻¹ * (d₀ j * y j) := by rw [← hj]
      _ = r₀⁻¹ * d₀ j * y j := by ring
  refine ⟨fun i ↦ y i * w i, fun i ↦ mul_pos (hy_pos i) (hw_pos i), ?_, ?_⟩
  · calc ∑ i : ι, (y i * w i) * d₀ i
        = ∑ i : ι, y i * (d₀ i * w i) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : ι, y i * (r₀ * x i) := Finset.sum_congr rfl fun i _ ↦ by rw [hdw i]
      _ = r₀ * ∑ i : ι, y i * x i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = perronRoot B₀ := by change r₀ * (y ⬝ᵥ x) = perronRoot B₀; rw [hyx, mul_one, hρ₀]
  · intro d hd
    by_contra hlt_bad
    push Not at hlt_bad
    let t : ℝ := (perronRoot (diagonal d * M) + ∑ i, (y i * w i) * d i) / 2
    have hρ_lt_t : perronRoot (diagonal d * M) < t := by dsimp [t]; linarith
    have ht_lt_sum : t < ∑ i, (y i * w i) * d i := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_of_le_of_lt (perronRoot_nonneg _) hρ_lt_t
    have hdM_nonneg : (diagonal d * M).IsEntrywiseNonneg := fun i j ↦ by
      simpa [diagonal_mul] using mul_nonneg (hd i).le (hM_pos i j).le
    obtain ⟨z, hz_pos, hdz_lt⟩ := ((tfae_perronRoot_lt hdM_nonneg ht_pos).out 1 4).mp hρ_lt_t
    let u : ι → ℝ := M *ᵥ z
    have hu_pos : ∀ i : ι, 0 < u i := fun i ↦ by
      obtain ⟨j₀⟩ := ‹Nonempty ι›
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hM_pos i j).le (hz_pos j).le)
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hM_pos i j₀) (hz_pos j₀)⟩
    have hAu : A *ᵥ u = z := by
      rw [show u = M *ᵥ z from rfl, mulVec_mulVec, hAM, one_mulVec]
    have hdu_lt : ∀ i : ι, d i * u i < t * (A *ᵥ u) i := fun i ↦ by
      calc d i * u i = (diagonal d *ᵥ u) i := by rw [mulVec_diagonal]
        _ = ((diagonal d * M) *ᵥ z) i := by rw [show u = M *ᵥ z from rfl, mulVec_mulVec]
        _ < t * z i := hdz_lt i
        _ = t * (A *ᵥ u) i := by rw [hAu]
    let Q : Matrix ι ι ℝ := Matrix.of fun i j ↦ y i * A i j * w j
    let p : ι → ℝ := fun i ↦ u i / w i
    have hp_pos : ∀ i : ι, 0 < p i := fun i ↦ div_pos (hu_pos i) (hw_pos i)
    have hQ_row : ∀ i : ι, ∑ j : ι, Q i j = y i * x i := fun i ↦ by
      have hAwi := congrFun hAw i
      calc ∑ j : ι, Q i j
          = y i * ∑ j : ι, A i j * w j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Q]; ring
        _ = y i * x i := by simpa [mulVec, dotProduct] using congrArg (y i * ·) hAwi
    have hQ_col : ∀ j : ι, ∑ i : ι, Q i j = y j * x j := fun j ↦ by
      have hATyj := hATy j
      calc ∑ i : ι, Q i j
          = (∑ i : ι, Aᵀ j i * y i) * w j := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by
                simp only [Q, Matrix.of_apply, Matrix.transpose_apply]; ring
        _ = (Aᵀ *ᵥ y) j * w j := by simp [mulVec, dotProduct]
        _ = r₀⁻¹ * y j * (d₀ j * w j) := by rw [hATyj]; ring
        _ = r₀⁻¹ * y j * (r₀ * x j) := by rw [hdw j]
        _ = (r₀⁻¹ * r₀) * (y j * x j) := by ring
        _ = y j * x j := by rw [inv_mul_cancel₀ hr₀_pos.ne', one_mul]
    have hQ_off : ∀ i j : ι, i ≠ j → Q i j ≤ 0 := fun i j hij ↦ by
      simp only [Q, Matrix.of_apply]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hy_pos i).le (hAZ.offDiag_nonpos hij)) (hw_pos j).le
    have hQ_ratio_le : ∑ i : ι, ∑ j : ι, Q i j * (p j / p i) ≤ 1 := by
      have h := sum_zMatrix_ratio_le_sum hQ_off hQ_row hQ_col hp_pos
      simpa [show ∑ i : ι, y i * x i = 1 from hyx] using h
    have hrow_eq : ∀ i : ι,
        ∑ j : ι, Q i j * (p j / p i) = y i * w i * (A *ᵥ u) i / u i := fun i ↦ by
      have hwi : w i ≠ 0 := (hw_pos i).ne'
      have hui : u i ≠ 0 := (hu_pos i).ne'
      calc ∑ j : ι, Q i j * (p j / p i)
          = ∑ j : ι, (y i * w i / u i) * (A i j * u j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hwj : w j ≠ 0 := (hw_pos j).ne'
              simp only [Q, p, Matrix.of_apply]
              field_simp [hwi, hwj, hui]
        _ = (y i * w i / u i) * ∑ j : ι, A i j * u j := by rw [← Finset.mul_sum]
        _ = y i * w i * (A *ᵥ u) i / u i := by simp [mulVec, dotProduct]; ring
    have hterm_lt : ∀ i : ι, (y i * w i) * d i < t * (y i * w i * (A *ᵥ u) i / u i) := by
      intro i
      have hfac : 0 < y i * w i / u i := div_pos (mul_pos (hy_pos i) (hw_pos i)) (hu_pos i)
      have h1 := mul_lt_mul_of_pos_left (hdu_lt i) hfac
      have hL : (y i * w i / u i) * (d i * u i) = (y i * w i) * d i := by
        field_simp [(hu_pos i).ne']
      have hR : (y i * w i / u i) * (t * (A *ᵥ u) i) = t * (y i * w i * (A *ᵥ u) i / u i) := by
        ring
      linarith
    have hsum_lt :
        ∑ i : ι, (y i * w i) * d i < t * ∑ i : ι, (y i * w i * (A *ᵥ u) i / u i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm_lt i
    have hsum_eq :
        ∑ i : ι, (y i * w i * (A *ᵥ u) i / u i) = ∑ i : ι, ∑ j : ι, Q i j * (p j / p i) :=
      Finset.sum_congr rfl fun i _ ↦ (hrow_eq i).symm
    have hfinal : ∑ i : ι, (y i * w i) * d i < t := by
      calc ∑ i : ι, (y i * w i) * d i
          < t * ∑ i : ι, ∑ j : ι, Q i j * (p j / p i) := hsum_eq ▸ hsum_lt
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hQ_ratio_le ht_pos.le
        _ = t := mul_one t
    linarith

private lemma perronRoot_diagonal_mul_convex_pos_of_pos [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hM_inv : M.IsInverseZMatrix)
    {d₁ d₂ : ι → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    perronRoot (diagonal (a • d₁ + b • d₂) * M) ≤
      a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) := by
  let d₀ : ι → ℝ := a • d₁ + b • d₂
  have hd₀ : ∀ i : ι, 0 < d₀ i := fun i ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa [d₀] using hd₂ i
    · have h1 : 0 < a * d₁ i := mul_pos ha_pos (hd₁ i)
      have h2 : 0 ≤ b * d₂ i := mul_nonneg hb (hd₂ i).le
      simpa [d₀] using add_pos_of_pos_of_nonneg h1 h2
  obtain ⟨c, _, hc₀, hcle⟩ := friedland_linear_lower_bound_of_pos hM_pos hM_inv hd₀
  calc perronRoot (diagonal d₀ * M)
      = ∑ i : ι, c i * d₀ i := hc₀.symm
    _ = a * (∑ i : ι, c i * d₁ i) + b * (∑ i : ι, c i * d₂ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [d₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    _ ≤ a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) :=
        add_le_add (mul_le_mul_of_nonneg_left (hcle d₁ hd₁) ha)
          (mul_le_mul_of_nonneg_left (hcle d₂ hd₂) hb)

private lemma inv_pos_of_isNonsingularMMatrix_of_offDiag_neg {B : Matrix ι ι ℝ}
    (hB : B.IsNonsingularMMatrix) (hoff : ∀ i j : ι, i ≠ j → B i j < 0) :
    ∀ i j : ι, 0 < B⁻¹ i j := by
  intro i j
  obtain ⟨α, N, hα_pos, hN_pos, hEq⟩ := exists_pos_shift_of_offDiag_neg hoff
  have hBinv_mm : B⁻¹.IsInverseMMatrix := hB.inv_isInverseMMatrix
  have hBinv_nonneg : B⁻¹.IsEntrywiseNonneg := hBinv_mm.isEntrywiseNonneg
  have hBinv_eq : B * B⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit)
  have hαB_eq : α • B⁻¹ = 1 + N * B⁻¹ := by
    have hsub : α • B⁻¹ - N * B⁻¹ = 1 := by
      calc α • B⁻¹ - N * B⁻¹ = (α • (1 : Matrix ι ι ℝ) - N) * B⁻¹ := by
            rw [sub_mul, smul_mul_assoc, one_mul]
        _ = B * B⁻¹ := by rw [← hEq]
        _ = 1 := hBinv_eq
    exact eq_add_of_sub_eq hsub
  have hNM_pos : 0 < (N * B⁻¹) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hN_pos i k).le (hBinv_nonneg.apply k j))
      ⟨j, Finset.mem_univ j, mul_pos (hN_pos i j) (hBinv_mm.diag_pos j)⟩
  have h1_nonneg : 0 ≤ (1 : Matrix ι ι ℝ) i j := isEntrywiseNonneg_one.apply i j
  have hαB_ij : α * B⁻¹ i j = (1 : Matrix ι ι ℝ) i j + (N * B⁻¹) i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hαB_eq i) j
  exact pos_of_mul_pos_right (by linarith : 0 < α * B⁻¹ i j) hα_pos.le

private lemma perronRoot_diagonal_mul_convex_pos_of_nonneg [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM_nonneg : M.IsEntrywiseNonneg) (hM_inv : M.IsInverseZMatrix)
    {d₁ d₂ : ι → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    perronRoot (diagonal (a • d₁ + b • d₂) * M) ≤
      a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) := by
  let A : Matrix ι ι ℝ := M⁻¹
  have hM_mm : M.IsInverseMMatrix :=
    (isInverseZMatrix_iff_isInverseMMatrix_of_nonneg hM_nonneg).mp hM_inv
  have hA : A.IsNonsingularMMatrix := hM_mm.inv_isNonsingularMMatrix
  have hAM : A * M = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp hM_inv.isUnit)
  have hMA : M * A = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).mp hM_inv.isUnit)
  let w : ι → ℝ := M *ᵥ (fun _ ↦ 1)
  have hdet_ne : M.det ≠ 0 := hM_mm.det_ne_zero
  have hw_pos : ∀ i : ι, 0 < w i := fun i ↦ by
    have hrow : ∃ j : ι, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdet_ne (det_eq_zero_of_row_eq_zero i hall)
    obtain ⟨j, hj⟩ := hrow
    have hsum : 0 < ∑ k : ι, M i k :=
      Finset.sum_pos' (fun k _ ↦ hM_nonneg.apply i k)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hM_nonneg.apply i j) hj.symm⟩
    simpa [w, mulVec, dotProduct] using hsum
  have hAw : A *ᵥ w = fun _ ↦ 1 := by
    rw [show w = M *ᵥ (fun _ ↦ 1) from rfl, mulVec_mulVec, hAM, one_mulVec]
  let S : ℝ := ∑ j : ι, w j
  have hS_pos : 0 < S := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun j _ ↦ (hw_pos j).le) ⟨i₀, Finset.mem_univ i₀, hw_pos i₀⟩
  let δ₀ : ℝ := (2 * S)⁻¹
  have hδ₀_pos : 0 < δ₀ := inv_pos.mpr (by positivity)
  let J : Matrix ι ι ℝ := Matrix.of (fun _ _ ↦ 1) - 1
  have hJ_nonneg : J.IsEntrywiseNonneg := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [J]
    · simp [J, hij]
  let A_pert : ℝ → Matrix ι ι ℝ := fun δ ↦ A - δ • J
  let M_pert : ℝ → Matrix ι ι ℝ := fun δ ↦ (A_pert δ)⁻¹
  have hA_pert_off : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ i j : ι, i ≠ j → A_pert δ i j < 0 := fun δ hδ i j hij ↦ by
    have hAij : A i j ≤ 0 := hA.isZMatrix.offDiag_nonpos hij
    simp only [A_pert, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply_ne hij, sub_zero, smul_eq_mul, mul_one]
    linarith [hδ.1]
  have hA_pert_ns : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, (A_pert δ).IsNonsingularMMatrix := by
    intro δ hδ
    obtain ⟨α, N, hα_pos, hN_pos, hEq⟩ :=
      exists_pos_shift_of_offDiag_neg (hA_pert_off δ hδ)
    have hN_nonneg : N.IsEntrywiseNonneg := fun i j ↦ (hN_pos i j).le
    have hJw : ∀ i : ι, (J *ᵥ w) i ≤ S := fun i ↦ by
      simp only [J, mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [(hw_pos i).le]
      · simp [Matrix.one_apply_ne hij]
    have hδS : δ * S < 1 / 2 := by
      have h1 : δ * S < δ₀ * S := mul_lt_mul_of_pos_right hδ.2 hS_pos
      have h2 : δ₀ * S = 1 / 2 := by dsimp [δ₀]; field_simp [hS_pos.ne']
      linarith
    have hAw_pos : ∀ i : ι, 0 < ((A_pert δ) *ᵥ w) i := fun i ↦ by
      have hsub : ((A_pert δ) *ᵥ w) i = 1 - δ * (J *ᵥ w) i := by
        have hAi := congrFun hAw i
        simp only [A_pert, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hδJw : δ * (J *ᵥ w) i ≤ δ * S := mul_le_mul_of_nonneg_left (hJw i) hδ.1.le
      linarith
    have hNw_lt : ∀ i : ι, (N *ᵥ w) i < α * w i := fun i ↦ by
      have h1 : (A_pert δ *ᵥ w) i = α * w i - (N *ᵥ w) i := by
        rw [hEq, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hAw_pos i]
    exact ⟨α, N, hα_pos.le, hN_nonneg,
      perronRoot_lt_of_exists_pos_mulVec_lt hN_nonneg hα_pos hw_pos hNw_lt, hEq⟩
  have hM_pert_pos : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, ∀ i j : ι, 0 < M_pert δ i j := fun δ hδ ↦
    inv_pos_of_isNonsingularMMatrix_of_offDiag_neg (hA_pert_ns δ hδ) (hA_pert_off δ hδ)
  have hM_pert_invZ : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, (M_pert δ).IsInverseZMatrix := fun δ hδ ↦
    (hA_pert_ns δ hδ).inv_isInverseMMatrix.isInverseZMatrix
  have hM_le_pert : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, ∀ i j : ι, M i j ≤ M_pert δ i j := by
    intro δ hδ i j
    have hns := hA_pert_ns δ hδ
    have hM_nonneg_δ : (M_pert δ).IsEntrywiseNonneg := hns.inv_isInverseMMatrix.isEntrywiseNonneg
    have hAM_δ : (A_pert δ) * M_pert δ = 1 :=
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hns.isUnit)
    have hdiff : M_pert δ - M = δ • (M * J * M_pert δ) := by
      have h1 : M * (A - A_pert δ) * M_pert δ = M_pert δ - M := by
        calc M * (A - A_pert δ) * M_pert δ
            = (M * A) * M_pert δ - M * (A_pert δ * M_pert δ) := by
                rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
          _ = M_pert δ - M := by rw [hMA, one_mul, hAM_δ, mul_one]
      have h2 : A - A_pert δ = δ • J := by simp [A_pert]
      rw [h2, mul_smul_comm, smul_mul_assoc] at h1
      exact h1.symm
    have hdiff_ij := (((hM_nonneg.mul hJ_nonneg).mul hM_nonneg_δ).smul hδ.1.le).apply i j
    rw [← hdiff, Matrix.sub_apply] at hdiff_ij
    linarith
  have hM_tend : Tendsto M_pert (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    have hA_cont : ContinuousAt A_pert 0 :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    have hAtend : Tendsto M_pert (𝓝 (0 : ℝ)) (𝓝 M) := by
      have h0 : A_pert 0 = A := by simp [A_pert]
      have hdet0 : (A_pert 0).det ≠ 0 := by rw [h0]; exact hA.det_ne_zero
      have hinv0 : (A_pert 0)⁻¹ = M := by
        rw [h0]; exact nonsing_inv_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM_inv.isUnit)
      simpa [M_pert, hinv0] using (hA_cont.matrix_inv hdet0).tendsto
    exact hAtend.mono_left nhdsWithin_le_nhds
  have hdiag_tend : ∀ d : ι → ℝ,
      Tendsto (fun δ ↦ diagonal d * M_pert δ) (𝓝[>] (0 : ℝ)) (𝓝 (diagonal d * M)) := fun d ↦
    ((continuous_const.mul continuous_id).tendsto M).comp hM_tend
  have hIoo_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) δ₀ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos)] with δ h1 h2
    exact ⟨h1, h2⟩
  have hd_nonneg_mat : ∀ d : ι → ℝ, (∀ i, 0 < d i) →
      (diagonal d * M).IsEntrywiseNonneg := fun d hd i j ↦ by
    simpa [diagonal_mul] using mul_nonneg (hd i).le (hM_nonneg.apply i j)
  have hd_pert_nonneg : ∀ d : ι → ℝ, (∀ i, 0 < d i) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), (diagonal d * M_pert δ).IsEntrywiseNonneg := fun d hd ↦ by
    filter_upwards [hIoo_ev] with δ hδ i j
    simpa [diagonal_mul] using mul_nonneg (hd i).le (hM_pert_pos δ hδ i j).le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      perronRoot (diagonal d₁ * M_pert δ) < perronRoot (diagonal d₁ * M) + ε :=
    perronRoot_lt_eventually_of_tendsto (hdiag_tend d₁) (hd_pert_nonneg d₁ hd₁)
      (hd_nonneg_mat d₁ hd₁) (by linarith)
  have hev₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      perronRoot (diagonal d₂ * M_pert δ) < perronRoot (diagonal d₂ * M) + ε :=
    perronRoot_lt_eventually_of_tendsto (hdiag_tend d₂) (hd_pert_nonneg d₂ hd₂)
      (hd_nonneg_mat d₂ hd₂) (by linarith)
  obtain ⟨δ, hδ, hlt₁, hlt₂⟩ := (hIoo_ev.and (hev₁.and hev₂)).exists
  let d₀ : ι → ℝ := a • d₁ + b • d₂
  have hd₀_nonneg : ∀ i : ι, 0 ≤ d₀ i := fun i ↦
    add_nonneg (mul_nonneg ha (hd₁ i).le) (mul_nonneg hb (hd₂ i).le)
  have hle_pert : perronRoot (diagonal d₀ * M) ≤ perronRoot (diagonal d₀ * M_pert δ) := by
    refine perronRoot_le_of_entrywise_le
      (fun i j ↦ by simpa [diagonal_mul] using mul_nonneg (hd₀_nonneg i) (hM_nonneg.apply i j))
      fun i j ↦ ?_
    simpa [diagonal_mul] using mul_le_mul_of_nonneg_left (hM_le_pert δ hδ i j) (hd₀_nonneg i)
  have hconv_δ : perronRoot (diagonal d₀ * M_pert δ) ≤
      a * perronRoot (diagonal d₁ * M_pert δ) + b * perronRoot (diagonal d₂ * M_pert δ) :=
    perronRoot_diagonal_mul_convex_pos_of_pos (hM_pert_pos δ hδ) (hM_pert_invZ δ hδ)
      hd₁ hd₂ ha hb hab
  have hsum_δ :
      a * perronRoot (diagonal d₁ * M_pert δ) + b * perronRoot (diagonal d₂ * M_pert δ) ≤
        a * (perronRoot (diagonal d₁ * M) + ε) + b * (perronRoot (diagonal d₂ * M) + ε) :=
    add_le_add (mul_le_mul_of_nonneg_left hlt₁.le ha) (mul_le_mul_of_nonneg_left hlt₂.le hb)
  have hrhs_eq :
      a * (perronRoot (diagonal d₁ * M) + ε) + b * (perronRoot (diagonal d₂ * M) + ε) =
        a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) + ε := by
    calc a * (perronRoot (diagonal d₁ * M) + ε) + b * (perronRoot (diagonal d₂ * M) + ε)
        = a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) + (a + b) * ε := by
            ring
      _ = a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) + ε := by
            rw [hab, one_mul]
  linarith

/-- **Friedland's Perron-root convexity theorem**: for any entrywise nonnegative inverse Z-matrix
`M : Matrix ι ι ℝ`, the map `d ↦ perronRoot (diagonal d * M)` is convex on the nonnegative orthant
`{d : ι → ℝ | ∀ i, 0 ≤ d i}`. -/
theorem perronRoot_diagonal_mul_convexOn {M : Matrix ι ι ℝ} (hM_nonneg : M.IsEntrywiseNonneg)
    (hM_inv : M.IsInverseZMatrix) :
    ConvexOn ℝ {d : ι → ℝ | ∀ i, 0 ≤ d i} (fun d ↦ perronRoot (diagonal d * M)) := by
  refine ⟨convex_nonneg_orthant, ?_⟩
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [perronRoot_eq_zero_of_isEmpty]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let shift : ℝ → (ι → ℝ) → (ι → ℝ) := fun η d i ↦ d i + η
    have htend_shift : ∀ d : ι → ℝ,
        Tendsto (fun η : ℝ ↦ diagonal (shift η d) * M) (𝓝[>] (0 : ℝ)) (𝓝 (diagonal d * M)) := by
      intro d
      have hcont : Continuous (fun η : ℝ ↦ diagonal (shift η d) * M) := by
        refine Continuous.mul ?_ continuous_const
        refine continuous_matrix fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp only [shift, Matrix.diagonal_apply_eq]
          fun_prop
        · simp only [Matrix.diagonal_apply_ne _ hij]
          exact continuous_const
      simpa [shift] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hshift_nonneg : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) →
        ∀ᶠ η in 𝓝[>] (0 : ℝ), (diagonal (shift η d) * M).IsEntrywiseNonneg := by
      intro d hd
      filter_upwards [self_mem_nhdsWithin] with η hη i j
      have hη_pos : 0 < η := hη
      simpa [diagonal_mul, shift] using mul_nonneg (by linarith [hd i]) (hM_nonneg.apply i j)
    have hd_nonneg_mat : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) →
        (diagonal d * M).IsEntrywiseNonneg := fun d hd i j ↦ by
      simpa [diagonal_mul] using mul_nonneg (hd i) (hM_nonneg.apply i j)
    have hev₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        perronRoot (diagonal (shift η d₁) * M) < perronRoot (diagonal d₁ * M) + ε :=
      perronRoot_lt_eventually_of_tendsto (htend_shift d₁) (hshift_nonneg d₁ hd₁)
        (hd_nonneg_mat d₁ hd₁) (by linarith)
    have hev₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        perronRoot (diagonal (shift η d₂) * M) < perronRoot (diagonal d₂ * M) + ε :=
      perronRoot_lt_eventually_of_tendsto (htend_shift d₂) (hshift_nonneg d₂ hd₂)
        (hd_nonneg_mat d₂ hd₂) (by linarith)
    have hIoi : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
    obtain ⟨η, hη, hlt₁, hlt₂⟩ := (hIoi.and (hev₁.and hev₂)).exists
    have hcomb_eq : a • shift η d₁ + b • shift η d₂ = shift η (a • d₁ + b • d₂) := by
      ext i
      simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * (d₁ i + η) + b * (d₂ i + η)
          = a * d₁ i + b * d₂ i + (a + b) * η := by ring
        _ = a * d₁ i + b * d₂ i + η := by rw [hab, one_mul]
    have hle_shift :
        perronRoot (diagonal (a • d₁ + b • d₂) * M) ≤
          perronRoot (diagonal (shift η (a • d₁ + b • d₂)) * M) := by
      refine perronRoot_le_of_entrywise_le
        (hd_nonneg_mat _ fun i ↦ add_nonneg (mul_nonneg ha (hd₁ i)) (mul_nonneg hb (hd₂ i)))
        fun i j ↦ ?_
      simpa [diagonal_mul, shift] using
        mul_le_mul_of_nonneg_right (by linarith : (a • d₁ + b • d₂) i ≤ (a • d₁ + b • d₂) i + η)
          (hM_nonneg.apply i j)
    have hconv_η :
        perronRoot (diagonal (a • shift η d₁ + b • shift η d₂) * M) ≤
          a * perronRoot (diagonal (shift η d₁) * M) +
            b * perronRoot (diagonal (shift η d₂) * M) :=
      perronRoot_diagonal_mul_convex_pos_of_nonneg hM_nonneg hM_inv
        (fun i ↦ by dsimp [shift]; linarith [hd₁ i])
        (fun i ↦ by dsimp [shift]; linarith [hd₂ i])
        ha hb hab
    rw [hcomb_eq] at hconv_η
    have hsum_η :
        a * perronRoot (diagonal (shift η d₁) * M) +
            b * perronRoot (diagonal (shift η d₂) * M) ≤
          a * (perronRoot (diagonal d₁ * M) + ε) + b * (perronRoot (diagonal d₂ * M) + ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hlt₁.le ha) (mul_le_mul_of_nonneg_left hlt₂.le hb)
    have hrhs_eq :
        a * (perronRoot (diagonal d₁ * M) + ε) + b * (perronRoot (diagonal d₂ * M) + ε) =
          a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) + ε := by
      calc a * (perronRoot (diagonal d₁ * M) + ε) + b * (perronRoot (diagonal d₂ * M) + ε)
          = a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) + (a + b) * ε := by
              ring
        _ = a * perronRoot (diagonal d₁ * M) + b * perronRoot (diagonal d₂ * M) + ε := by
              rw [hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- Friedland's Perron-root convexity theorem for an inverse M-matrix. -/
theorem IsInverseMMatrix.perronRoot_diagonal_mul_convexOn {M : Matrix ι ι ℝ}
    (hM : M.IsInverseMMatrix) :
    ConvexOn ℝ {d : ι → ℝ | ∀ i, 0 ≤ d i} (fun d ↦ perronRoot (diagonal d * M)) :=
  Matrix.perronRoot_diagonal_mul_convexOn hM.isEntrywiseNonneg hM.isInverseZMatrix

end FriedlandConvexity

/-! ### 8. Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete `2 × 2` inverse M-matrix witness: `M = ![![2, 1], ![1, 2]]` is entrywise nonnegative
with determinant `3 > 0`, hence an inverse M-matrix, remains an inverse M-matrix under any
nonnegative diagonal shift, and exhibits Friedland convexity. -/
theorem exists_isInverseMMatrix_twoByTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsEntrywiseNonneg ∧ M.IsInverseZMatrix ∧ M.IsInverseMMatrix ∧
        (∀ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) → (M + diagonal d).IsInverseMMatrix) ∧
        ConvexOn ℝ {d : Fin 2 → ℝ | ∀ i, 0 ≤ d i} (fun d ↦ perronRoot (diagonal d * M)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  have hM_nonneg : M.IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hdet : M.det = 3 := by
    rw [det_fin_two]
    norm_num [M]
  have hM_invZ : M.IsInverseZMatrix :=
    (isInverseZMatrix_finTwo_iff_det_pos hM_nonneg).mpr (by linarith)
  have hM_invM : M.IsInverseMMatrix :=
    (isInverseZMatrix_iff_isInverseMMatrix_of_nonneg hM_nonneg).mp hM_invZ
  exact ⟨M, hM_nonneg, hM_invZ, hM_invM, fun d hd ↦ hM_invM.add_diagonal hd,
    hM_invM.perronRoot_diagonal_mul_convexOn⟩

/-- Concrete `3 × 3` separation witness: `M = ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]` is an
entrywise nonnegative P-matrix with `M.det = 2 > 0`, yet fails to be an inverse Z-matrix (and
hence fails to be an inverse M-matrix) because `(M⁻¹) 0 2 = 1 / 2 > 0`. -/
theorem exists_isEntrywiseNonneg_isPMatrix_not_isInverseZMatrix_finThree :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M.IsEntrywiseNonneg ∧ M.IsPMatrix ∧ ¬ M.IsInverseZMatrix ∧ ¬ M.IsInverseMMatrix := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), 1, 0], ![0, 1, 1], ![1, 0, 1]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 / 2 : ℝ), -(1 / 2), 1 / 2], ![1 / 2, 1 / 2, -(1 / 2)],
      ![-(1 / 2), 1 / 2, 1 / 2]]
  have hBM : B * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hinv : M⁻¹ = B := inv_eq_left_inv hBM
  have hM_nonneg : M.IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_P : M.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s hs
    by_cases h0s : (0 : Fin 3) ∈ s <;> by_cases h1s : (1 : Fin 3) ∈ s <;>
      by_cases h2s : (2 : Fin 3) ∈ s
    · have huniv : s = Finset.univ := by ext i; fin_cases i <;> simp [h0s, h1s, h2s]
      rw [huniv, principalMinor_univ, det_fin_three]
      norm_num [M]
    · have hs_eq : s = {0, 1} := by ext i; fin_cases i <;> simp [h0s, h1s, h2s]
      rw [hs_eq, principalMinor_pair_eq_det_submatrix M (by decide), det_fin_two]
      norm_num [M]
    · have hs_eq : s = {0, 2} := by ext i; fin_cases i <;> simp [h0s, h1s, h2s]
      rw [hs_eq, principalMinor_pair_eq_det_submatrix M (by decide), det_fin_two]
      norm_num [M]
    · have hs_eq : s = {0} := by ext i; fin_cases i <;> simp [h0s, h1s, h2s]
      rw [hs_eq, principalMinor_singleton]
      norm_num [M]
    · have hs_eq : s = {1, 2} := by ext i; fin_cases i <;> simp [h0s, h1s, h2s]
      rw [hs_eq, principalMinor_pair_eq_det_submatrix M (by decide), det_fin_two]
      norm_num [M]
    · have hs_eq : s = {1} := by ext i; fin_cases i <;> simp [h0s, h1s, h2s]
      rw [hs_eq, principalMinor_singleton]
      norm_num [M]
    · have hs_eq : s = {2} := by ext i; fin_cases i <;> simp [h0s, h1s, h2s]
      rw [hs_eq, principalMinor_singleton]
      norm_num [M]
    · obtain ⟨i, hi⟩ := hs
      fin_cases i <;> simp_all
  have hnotZ : ¬ M.IsInverseZMatrix := fun hZ ↦ by
    have h02 : M⁻¹ 0 2 ≤ 0 := hZ.inv_isZMatrix.offDiag_nonpos (by decide)
    rw [hinv] at h02
    norm_num [B] at h02
  exact ⟨M, hM_nonneg, hM_P, hnotZ, fun hM ↦ hnotZ hM.isInverseZMatrix⟩

end Witnesses

end Matrix
