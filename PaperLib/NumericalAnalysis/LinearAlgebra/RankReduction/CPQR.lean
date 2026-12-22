module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Column-Pivoted QR Factorization and Unitary Rank-Revealing Bases

This module develops column-pivoted QR (CPQR) factorizations and unitary rank-revealing column
and row bases for arbitrary rectangular matrices `A : Matrix (Fin m) (Fin n) 𝕜` over `ℝ` or `ℂ`
(`[RCLike 𝕜]`) inside `namespace Matrix`.

## Main declarations

* `Matrix.mul_permMatrix`,
  `Matrix.mul_conjTranspose_permMatrix`, `Matrix.permMatrix_mul_eq_submatrix`,
  `Matrix.conjTranspose_permMatrix_mul_eq_submatrix`, `Matrix.permMatrix_mul_conjTranspose`,
  `Matrix.conjTranspose_permMatrix_mul`, `Matrix.conjTranspose_permMatrix_eq_inv`,
  `Matrix.isUnit_permMatrix`:
  permutation-matrix unitary identities (complementing `TauCeti`'s
  `Matrix.permMatrix_mem_unitaryGroup`), inverse-conjugate identity, and row/column reindexing.
* `Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup`,
  `Matrix.isUnitaryCols_submatrix_tail_of_mem_unitaryGroup`,
  `Matrix.conjTranspose_submatrix_tail_mul_castLE_of_mem_unitaryGroup`,
  `Matrix.submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup`,
  `Matrix.IsUpperTrapezoidal.submatrix_castLE_isUpperTriangular`,
  `Matrix.IsUpperTrapezoidal.submatrix_castLE_rows`:
  orthogonal complementary column-block splitting of matrices in `unitaryGroup (Fin m) R` and
  leading-row/leading-block restrictions of upper-trapezoidal matrices.
* `Matrix.exists_cpqr_factorization`, `Matrix.exists_thin_cpqr_factorization`:
  full and thin rank-revealing column-pivoted QR factorizations `A = Q * R * (π.permMatrix 𝕜)ᴴ`
  with invertible leading `A.rank × A.rank` upper-triangular block of strictly positive real
  diagonal and vanishing trailing rows.
* `Matrix.exists_unitary_colBasis`, `Matrix.exists_unitary_rowBasis`:
  unitary bases for the column space and orthogonal complement of `Aᴴ` (resp. row space and
  kernel of `A`).
* `Matrix.exists_cpqr_fin_two_three`, `Matrix.not_isUnit_unpivoted_qr_fin_two`:
  concrete `2 × 3` rank-1 CPQR witness requiring pivoting and unpivoted `2 × 2` sharpness witness.

## References

* Michał P. Karpowicz, *A theory of meta-factorization*, arXiv:2111.14385 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Permutation matrices, unitary column-block splitting, and upper-trapezoidal helpers -/

section PermMatrix

variable {l m n R : Type*}

/-- Right-multiplying a matrix by `π.permMatrix R` reindexes its columns by `⇑π⁻¹`. -/
theorem mul_permMatrix [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (A : Matrix l m R) (π : Equiv.Perm m) :
    A * π.permMatrix R = A.submatrix id ⇑π⁻¹ :=
  PEquiv.mul_toMatrix_toPEquiv A π

/-- Right-multiplying a matrix by `(π.permMatrix R)ᴴ` reindexes its columns by `π`. -/
theorem mul_conjTranspose_permMatrix [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] [StarRing R] (A : Matrix l m R) (π : Equiv.Perm m) :
    A * (π.permMatrix R)ᴴ = A.submatrix id π := by
  rw [conjTranspose_permMatrix, mul_permMatrix, inv_inv]

/-- Left-multiplying a matrix by `π.permMatrix R` reindexes its rows by `π`. -/
theorem permMatrix_mul_eq_submatrix [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (π : Equiv.Perm m) (B : Matrix m n R) :
    π.permMatrix R * B = B.submatrix π id :=
  PEquiv.toMatrix_toPEquiv_mul π B

/-- Left-multiplying a matrix by `(π.permMatrix R)ᴴ` reindexes its rows by `⇑π⁻¹`. -/
theorem conjTranspose_permMatrix_mul_eq_submatrix [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] [StarRing R] (π : Equiv.Perm m) (B : Matrix m n R) :
    (π.permMatrix R)ᴴ * B = B.submatrix ⇑π⁻¹ id := by
  rw [conjTranspose_permMatrix, permMatrix_mul_eq_submatrix]

/-- A permutation matrix is unitary on the right: `π.permMatrix R * (π.permMatrix R)ᴴ = 1`. -/
theorem permMatrix_mul_conjTranspose [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] [StarRing R] (π : Equiv.Perm n) :
    π.permMatrix R * (π.permMatrix R)ᴴ = 1 := by
  rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- A permutation matrix is unitary on the left: `(π.permMatrix R)ᴴ * π.permMatrix R = 1`. -/
theorem conjTranspose_permMatrix_mul [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] [StarRing R] (π : Equiv.Perm n) :
    (π.permMatrix R)ᴴ * π.permMatrix R = 1 := by
  rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- The conjugate transpose of a permutation matrix equals its matrix inverse. -/
theorem conjTranspose_permMatrix_eq_inv [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
    (π : Equiv.Perm n) : (π.permMatrix R)ᴴ = (π.permMatrix R)⁻¹ :=
  (inv_eq_right_inv (permMatrix_mul_conjTranspose π)).symm

/-- Every permutation matrix is invertible as a matrix. -/
theorem isUnit_permMatrix [Fintype n] [DecidableEq n] [Semiring R] (π : Equiv.Perm n) :
    IsUnit (π.permMatrix R) :=
  ⟨⟨π.permMatrix R, π⁻¹.permMatrix R,
    by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one],
    by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]⟩, rfl⟩

end PermMatrix

section UnitarySplitting

variable {m k : ℕ} {R : Type*} [CommRing R] [StarRing R]

/-- The leading `k` columns of a unitary matrix `Q ∈ unitaryGroup (Fin m) R` have unitary
columns. -/
theorem isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup {Q : Matrix (Fin m) (Fin m) R}
    (hQ : Q ∈ unitaryGroup (Fin m) R) (hk : k ≤ m) :
    (Q.submatrix id (Fin.castLE hk)).IsUnitaryCols := by
  rw [isUnitaryCols_iff]
  ext i j
  have hQQ : (Qᴴ * Q) (Fin.castLE hk i) (Fin.castLE hk j) =
      (1 : Matrix (Fin m) (Fin m) R) (Fin.castLE hk i) (Fin.castLE hk j) := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ]
  simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
    Matrix.one_apply, Fin.castLE_inj] using hQQ

/-- The trailing `m - k` columns of a unitary matrix `Q ∈ unitaryGroup (Fin m) R` have unitary
columns. -/
theorem isUnitaryCols_submatrix_tail_of_mem_unitaryGroup {Q : Matrix (Fin m) (Fin m) R}
    (hQ : Q ∈ unitaryGroup (Fin m) R) (hk : k ≤ m) :
    (Q.submatrix id (fun t : Fin (m - k) ↦ (⟨k + t.val, by omega⟩ : Fin m))).IsUnitaryCols := by
  rw [isUnitaryCols_iff]
  ext i j
  have hQQ : (Qᴴ * Q) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ =
      (1 : Matrix (Fin m) (Fin m) R) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ]
  have hidx : ((⟨k + i.val, by omega⟩ : Fin m) = ⟨k + j.val, by omega⟩) ↔ i = j := by
    simp [Fin.ext_iff]
  simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
    Matrix.one_apply, hidx] using hQQ

/-- The trailing `m - k` columns of `Q ∈ unitaryGroup (Fin m) R` are orthogonal to its leading
`k` columns: `Q₂ᴴ * Q₁ = 0`. -/
theorem conjTranspose_submatrix_tail_mul_castLE_of_mem_unitaryGroup
    {Q : Matrix (Fin m) (Fin m) R} (hQ : Q ∈ unitaryGroup (Fin m) R) (hk : k ≤ m) :
    (Q.submatrix id (fun t : Fin (m - k) ↦ (⟨k + t.val, by omega⟩ : Fin m)))ᴴ *
      (Q.submatrix id (Fin.castLE hk)) = 0 := by
  ext i j
  have hQQ : (Qᴴ * Q) ⟨k + i.val, by omega⟩ (Fin.castLE hk j) =
      (1 : Matrix (Fin m) (Fin m) R) ⟨k + i.val, by omega⟩ (Fin.castLE hk j) := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ]
  have hne : (⟨k + i.val, by omega⟩ : Fin m) ≠ Fin.castLE hk j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castLE] at hv
    omega
  rw [Matrix.one_apply_ne hne] at hQQ
  simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
    Matrix.zero_apply] using hQQ

/-- The leading `k` columns and trailing `m - k` columns of `Q ∈ unitaryGroup (Fin m) R` form
complementary orthogonal projectors summing to the identity: `Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ = 1`. -/
theorem submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup
    {Q : Matrix (Fin m) (Fin m) R} (hQ : Q ∈ unitaryGroup (Fin m) R) (hk : k ≤ m) :
    (Q.submatrix id (Fin.castLE hk)) * (Q.submatrix id (Fin.castLE hk))ᴴ +
      (Q.submatrix id (fun t : Fin (m - k) ↦ (⟨k + t.val, by omega⟩ : Fin m))) *
        (Q.submatrix id (fun t : Fin (m - k) ↦ (⟨k + t.val, by omega⟩ : Fin m)))ᴴ = 1 := by
  let Q₁ := Q.submatrix id (Fin.castLE hk)
  let Q₂ := Q.submatrix id (fun t : Fin (m - k) ↦ (⟨k + t.val, by omega⟩ : Fin m))
  ext i j
  have hsum : (∑ t : Fin k, Q₁ i t * star (Q₁ j t)) + (∑ t : Fin (m - k), Q₂ i t * star (Q₂ j t)) =
      ∑ l : Fin m, Q i l * star (Q j l) := by
    let e : Fin (k + (m - k)) ≃ Fin m := finCongr (Nat.add_sub_of_le hk)
    rw [← Equiv.sum_comp e (fun l ↦ Q i l * star (Q j l)), Fin.sum_univ_add]
    rfl
  have hQQ : (Q * Qᴴ) i j = (1 : Matrix (Fin m) (Fin m) R) i j := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hQ]
  simpa only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, ← hQQ] using hsum

end UnitarySplitting

section TrapezoidalSubmatrix

/-- Restricting an upper-trapezoidal matrix to its leading `k × k` block yields an upper-triangular
matrix. -/
theorem IsUpperTrapezoidal.submatrix_castLE_isUpperTriangular {m n k : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m) (Fin n) R} (hA : A.IsUpperTrapezoidal) (hkm : k ≤ m) (hkn : k ≤ n) :
    (A.submatrix (Fin.castLE hkm) (Fin.castLE hkn)).IsUpperTriangular := by
  intro i j hij
  exact (isUpperTrapezoidal_iff.mp hA) (Fin.castLE hkm i) (Fin.castLE hkn j) hij

/-- Restricting an upper-trapezoidal matrix to its leading `k` rows preserves upper
trapezoidality. -/
theorem IsUpperTrapezoidal.submatrix_castLE_rows {m n k : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m) (Fin n) R} (hA : A.IsUpperTrapezoidal) (hkm : k ≤ m) :
    (A.submatrix (Fin.castLE hkm) id).IsUpperTrapezoidal := by
  rw [isUpperTrapezoidal_iff]
  intro i j hji
  exact (isUpperTrapezoidal_iff.mp hA) (Fin.castLE hkm i) j hji

end TrapezoidalSubmatrix

/-! ### 2. Column-pivoted QR factorizations (`exists_cpqr_factorization`,
`exists_thin_cpqr_factorization`) -/

section CPQR

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma mul_eq_submatrix_castLE_of_rows_zero {m n k : ℕ}
    {Q : Matrix (Fin m) (Fin m) 𝕜} {R : Matrix (Fin m) (Fin n) 𝕜} (hkm : k ≤ m)
    (hR_zero : ∀ i : Fin m, k ≤ (i : ℕ) → ∀ j : Fin n, R i j = 0) :
    Q * R = Q.submatrix id (Fin.castLE hkm) * R.submatrix (Fin.castLE hkm) id := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsub : Finset.univ.image (Fin.castLE hkm) ⊆ (Finset.univ : Finset (Fin m)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hkm hab]
    rfl
  · intro l _ hl
    have hkl : k ≤ (l : ℕ) := by
      by_contra hlt
      exact hl (Finset.mem_image.mpr ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hR_zero l hkl j, mul_zero]

private lemma mul_submatrix_castLE_cols_eq {m n k : ℕ}
    {Q : Matrix (Fin m) (Fin m) 𝕜} {R : Matrix (Fin m) (Fin n) 𝕜}
    (hR_trap : R.IsUpperTrapezoidal) (hkm : k ≤ m) (hkn : k ≤ n) :
    (Q * R).submatrix id (Fin.castLE hkn) =
      Q.submatrix id (Fin.castLE hkm) * R.submatrix (Fin.castLE hkm) (Fin.castLE hkn) := by
  ext i j
  rw [submatrix_apply, id_eq, Matrix.mul_apply, Matrix.mul_apply]
  have hsub : Finset.univ.image (Fin.castLE hkm) ⊆ (Finset.univ : Finset (Fin m)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hkm hab]
    rfl
  · intro l _ hl
    have hkl : k ≤ (l : ℕ) := by
      by_contra hlt
      exact hl (Finset.mem_image.mpr ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hlt : ((Fin.castLE hkn j : Fin n) : ℕ) < (l : ℕ) := by
      simp only [Fin.val_castLE]
      omega
    rw [isUpperTrapezoidal_iff.mp hR_trap l (Fin.castLE hkn j) hlt, mul_zero]

/-- **Rank-revealing column-pivoted QR factorization (full form)**: every matrix
`A : Matrix (Fin m) (Fin n) 𝕜` of rank `k := A.rank` over `ℝ` or `ℂ` admits a unitary matrix
`Q ∈ unitaryGroup (Fin m) 𝕜`, an upper-trapezoidal matrix `R : Matrix (Fin m) (Fin n) 𝕜`, and a
column permutation `π : Equiv.Perm (Fin n)` such that `A = Q * R * (π.permMatrix 𝕜)ᴴ`, the
trailing rows `i ≥ k` of `R` vanish identically, the leading `k × k` upper-triangular block
`R.submatrix (Fin.castLE _) (Fin.castLE _)` is invertible, and its diagonal entries are strictly
positive real numbers. -/
theorem exists_cpqr_factorization {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin m) 𝕜, ∃ R : Matrix (Fin m) (Fin n) 𝕜, ∃ π : Equiv.Perm (Fin n),
      R.IsUpperTrapezoidal ∧
      (∀ i : Fin m, A.rank ≤ (i : ℕ) → ∀ j : Fin n, R i j = 0) ∧
      (∀ i : Fin A.rank,
        0 < R (Fin.castLE A.rank_le_height i) (Fin.castLE A.rank_le_width i)) ∧
      IsUnit (R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width)) ∧
      A = (Q : Matrix (Fin m) (Fin m) 𝕜) * R * (π.permMatrix 𝕜)ᴴ := by
  let k := A.rank
  have hk_m : k ≤ m := A.rank_le_height
  have hk_n : k ≤ n := A.rank_le_width
  obtain ⟨T, hT_rank⟩ := exists_col_basis_submatrix A
  obtain ⟨π₀, hπ₀⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hk_n) T (Fin.castLE_injective hk_n) T.injective
  let π : Equiv.Perm (Fin n) := π₀⁻¹
  have hAP_cols : (A * π.permMatrix 𝕜).submatrix id (Fin.castLE hk_n) = A.submatrix id T := by
    ext r i
    simp [mul_permMatrix, π, hπ₀ i]
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hAP_eq⟩ := exists_qr_factorization (A * π.permMatrix 𝕜)
  have hQ_det : IsUnit Q.det := UnitaryGroup.det_isUnit ⟨Q, hQ⟩
  have hP_det : IsUnit (π.permMatrix 𝕜).det :=
    UnitaryGroup.det_isUnit ⟨π.permMatrix 𝕜, permMatrix_mem_unitary π⟩
  have hR_rank : R.rank = k := by
    calc R.rank = (Q * R).rank := (rank_mul_eq_right_of_isUnit_det Q R hQ_det).symm
      _ = (A * π.permMatrix 𝕜).rank := by rw [← hAP_eq]
      _ = A.rank := rank_mul_eq_left_of_isUnit_det (π.permMatrix 𝕜) A hP_det
  let R₁₁ : Matrix (Fin k) (Fin k) 𝕜 := R.submatrix (Fin.castLE hk_m) (Fin.castLE hk_n)
  have hQR_cols : A.submatrix id T = Q.submatrix id (Fin.castLE hk_m) * R₁₁ := by
    rw [← hAP_cols, hAP_eq, mul_submatrix_castLE_cols_eq hR_trap hk_m hk_n]
  have hR₁₁_rank : R₁₁.rank = k := by
    refine le_antisymm R₁₁.rank_le_width ?_
    calc k = (A.submatrix id T).rank := hT_rank.symm
      _ = (Q.submatrix id (Fin.castLE hk_m) * R₁₁).rank := by rw [hQR_cols]
      _ ≤ R₁₁.rank := rank_mul_le_right _ _
  have hR₁₁_unit : IsUnit R₁₁ :=
    mulVec_injective_iff_isUnit.mp
      ((rank_eq_card_iff_mulVec_injective R₁₁).mp (hR₁₁_rank.trans (Fintype.card_fin k).symm))
  have hR₁₁_det : IsUnit R₁₁.det := (isUnit_iff_isUnit_det R₁₁).mp hR₁₁_unit
  have hR₁₁_tri : R₁₁.IsUpperTriangular :=
    hR_trap.submatrix_castLE_isUpperTriangular hk_m hk_n
  have hR₁₁_pos : ∀ i : Fin k, 0 < R (Fin.castLE hk_m i) (Fin.castLE hk_n i) := by
    have hdet_ne : R₁₁.det ≠ 0 := hR₁₁_det.ne_zero
    rw [det_of_isUpperTriangular hR₁₁_tri] at hdet_ne
    intro i
    have hne : R₁₁ i i ≠ 0 := Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
    exact lt_of_le_of_ne (hR_diag (Fin.castLE hk_m i) (Fin.castLE hk_n i) rfl) hne.symm
  have hR_zero : ∀ i : Fin m, k ≤ (i : ℕ) → ∀ j : Fin n, R i j = 0 := by
    intro i hik j
    let rowIdx : Fin (k + 1) → Fin m := Fin.snoc (Fin.castLE hk_m) i
    let colIdx : Fin (k + 1) → Fin n := Fin.snoc (Fin.castLE hk_n) j
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 := R.submatrix rowIdx colIdx
    have hB_tri : B.IsUpperTriangular := by
      intro a b hba
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => exact absurd hba (lt_irrefl _)
        | cast b' =>
          have hlt : ((colIdx b'.castSucc : Fin n) : ℕ) < (rowIdx (Fin.last k) : ℕ) := by
            simp only [rowIdx, colIdx, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castLE]
            omega
          exact isUpperTrapezoidal_iff.mp hR_trap _ _ hlt
      | cast a' =>
        cases b using Fin.lastCases with
        | last =>
          exfalso
          have : (Fin.last k : Fin (k + 1)).val < a'.castSucc.val := hba
          simp only [Fin.val_last, Fin.val_castSucc] at this
          omega
        | cast b' =>
          have hlt : ((colIdx b'.castSucc : Fin n) : ℕ) < (rowIdx a'.castSucc : ℕ) := by
            have hba' : b'.val < a'.val := hba
            simp only [rowIdx, colIdx, Fin.snoc_castSucc, Fin.val_castLE]
            exact hba'
          exact isUpperTrapezoidal_iff.mp hR_trap _ _ hlt
    have hB_det : B.det = R₁₁.det * R i j := by
      rw [det_of_isUpperTriangular hB_tri, Fin.prod_univ_castSucc,
        det_of_isUpperTriangular hR₁₁_tri]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp [B, rowIdx, colIdx, R₁₁]
      · simp [B, rowIdx, colIdx]
    have hB_det_zero : B.det = 0 := by
      by_contra hne
      have hB_rank : B.rank = k + 1 := by
        simpa [Fintype.card_fin] using rank_of_det_ne_zero hne
      have hB_le : B.rank ≤ R.rank := rank_submatrix_le R rowIdx colIdx
      omega
    rw [hB_det] at hB_det_zero
    exact (mul_eq_zero.mp hB_det_zero).resolve_left hR₁₁_det.ne_zero
  have hA_eq : A = Q * R * (π.permMatrix 𝕜)ᴴ := by
    calc A = A * (π.permMatrix 𝕜 * (π.permMatrix 𝕜)ᴴ) := by
          rw [permMatrix_mul_conjTranspose, Matrix.mul_one]
      _ = (A * π.permMatrix 𝕜) * (π.permMatrix 𝕜)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Q * R * (π.permMatrix 𝕜)ᴴ := by rw [hAP_eq]
  exact ⟨Q, hQ, R, π, hR_trap, hR_zero, hR₁₁_pos, hR₁₁_unit, hA_eq⟩

/-- **Rank-revealing thin column-pivoted QR factorization**: every matrix
`A : Matrix (Fin m) (Fin n) 𝕜` of rank `k := A.rank` factors as `A = Q₁ * R₁ * (π.permMatrix 𝕜)ᴴ`
with `Q₁ : Matrix (Fin m) (Fin k) 𝕜` having unitary columns, `R₁ : Matrix (Fin k) (Fin n) 𝕜`
upper trapezoidal of full row rank `k` with invertible leading `k × k` block and strictly
positive diagonal, `Q₁ᴴ * A = R₁ * (π.permMatrix 𝕜)ᴴ`, `Q₁` spanning the column space of `A`,
and `(R₁ * (π.permMatrix 𝕜)ᴴ)ᴴ` spanning the column space of `Aᴴ`. -/
theorem exists_thin_cpqr_factorization {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (Q₁ : Matrix (Fin m) (Fin A.rank) 𝕜) (R₁ : Matrix (Fin A.rank) (Fin n) 𝕜)
      (π : Equiv.Perm (Fin n)),
      Q₁.IsUnitaryCols ∧
      R₁.IsUpperTrapezoidal ∧
      (∀ i : Fin A.rank, 0 < R₁ i (Fin.castLE A.rank_le_width i)) ∧
      R₁.rank = A.rank ∧
      IsUnit (R₁.submatrix id (Fin.castLE A.rank_le_width)) ∧
      A = Q₁ * R₁ * (π.permMatrix 𝕜)ᴴ ∧
      Q₁ᴴ * A = R₁ * (π.permMatrix 𝕜)ᴴ ∧
      LinearMap.range Q₁.mulVecLin = LinearMap.range A.mulVecLin ∧
      LinearMap.range (R₁ * (π.permMatrix 𝕜)ᴴ)ᴴ.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  obtain ⟨Q, hQ, R, π, hR_trap, hR_zero, hR_pos, hR_unit, hA⟩ := exists_cpqr_factorization A
  let Q₁ : Matrix (Fin m) (Fin A.rank) 𝕜 := Q.submatrix id (Fin.castLE A.rank_le_height)
  let R₁ : Matrix (Fin A.rank) (Fin n) 𝕜 := R.submatrix (Fin.castLE A.rank_le_height) id
  have hQ₁ : Q₁.IsUnitaryCols :=
    isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hQ A.rank_le_height
  have hR₁_trap : R₁.IsUpperTrapezoidal :=
    hR_trap.submatrix_castLE_rows A.rank_le_height
  have hR₁_pos : ∀ i : Fin A.rank, 0 < R₁ i (Fin.castLE A.rank_le_width i) := hR_pos
  have hR₁_unit : IsUnit (R₁.submatrix id (Fin.castLE A.rank_le_width)) := hR_unit
  have hR₁_rank : R₁.rank = A.rank := by
    refine le_antisymm R₁.rank_le_height ?_
    calc A.rank = Fintype.card (Fin A.rank) := (Fintype.card_fin A.rank).symm
      _ = (R₁.submatrix id (Fin.castLE A.rank_le_width)).rank := (rank_of_isUnit _ hR₁_unit).symm
      _ ≤ R₁.rank := rank_submatrix_le R₁ id (Fin.castLE A.rank_le_width)
  have hA_eq : A = Q₁ * R₁ * (π.permMatrix 𝕜)ᴴ := by
    calc A = Q * R * (π.permMatrix 𝕜)ᴴ := hA
      _ = Q₁ * R₁ * (π.permMatrix 𝕜)ᴴ := by
          rw [mul_eq_submatrix_castLE_of_rows_zero A.rank_le_height hR_zero]
  have hQ₁A : Q₁ᴴ * A = R₁ * (π.permMatrix 𝕜)ᴴ :=
    hQ₁.conjTranspose_mul_of_eq_mul (hA_eq.trans (Matrix.mul_assoc _ _ _))
  have hrange_Q₁ : LinearMap.range Q₁.mulVecLin = LinearMap.range A.mulVecLin :=
    range_left_factor_eq (Fintype.card_fin A.rank).symm (hA_eq.trans (Matrix.mul_assoc _ _ _))
  have hA_adj : Aᴴ = (R₁ * (π.permMatrix 𝕜)ᴴ)ᴴ * Q₁ᴴ := by
    calc Aᴴ = (Q₁ * (R₁ * (π.permMatrix 𝕜)ᴴ))ᴴ :=
          congrArg Matrix.conjTranspose (hA_eq.trans (Matrix.mul_assoc _ _ _))
      _ = (R₁ * (π.permMatrix 𝕜)ᴴ)ᴴ * Q₁ᴴ := conjTranspose_mul _ _
  have hrange_R₁ :
      LinearMap.range (R₁ * (π.permMatrix 𝕜)ᴴ)ᴴ.mulVecLin = LinearMap.range Aᴴ.mulVecLin :=
    range_left_factor_eq ((rank_conjTranspose_of_field A).trans (Fintype.card_fin A.rank).symm)
      hA_adj
  exact ⟨Q₁, R₁, π, hQ₁, hR₁_trap, hR₁_pos, hR₁_rank, hR₁_unit, hA_eq, hQ₁A, hrange_Q₁, hrange_R₁⟩

/-! ### 3. Unitary column-basis and row-basis decompositions -/

/-- **Unitary column-space and left-nullspace basis**: for any matrix
`A : Matrix (Fin m) (Fin n) 𝕜`, there exists `Q ∈ unitaryGroup (Fin m) 𝕜` whose leading
`k := A.rank` columns `Q₁` span the column space of `A` and form an orthogonal projector
`Q₁ * Q₁ᴴ * A = A`, while the remaining `m - k` columns `Q₂` annihilate `A` on the left
(`Q₂ᴴ * A = 0`). -/
theorem exists_unitary_colBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin m) 𝕜,
      let Q₁ : Matrix (Fin m) (Fin A.rank) 𝕜 :=
        (Q : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE A.rank_le_height)
      let Q₂ : Matrix (Fin m) (Fin (m - A.rank)) 𝕜 :=
        (Q : Matrix (Fin m) (Fin m) 𝕜).submatrix id
          (fun t : Fin (m - A.rank) ↦ ⟨A.rank + t.val, by omega⟩)
      LinearMap.range Q₁.mulVecLin = LinearMap.range A.mulVecLin ∧
      Q₁ * Q₁ᴴ * A = A ∧ Q₂ᴴ * A = 0 := by
  obtain ⟨Q, hQ, R, π, -, hR_zero, -, -, hA⟩ := exists_cpqr_factorization A
  let Q₁ : Matrix (Fin m) (Fin A.rank) 𝕜 := Q.submatrix id (Fin.castLE A.rank_le_height)
  let Q₂ : Matrix (Fin m) (Fin (m - A.rank)) 𝕜 :=
    Q.submatrix id (fun t : Fin (m - A.rank) ↦ ⟨A.rank + t.val, by omega⟩)
  let R₁ : Matrix (Fin A.rank) (Fin n) 𝕜 := R.submatrix (Fin.castLE A.rank_le_height) id
  have hQ₁ : Q₁.IsUnitaryCols :=
    isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hQ A.rank_le_height
  have hQ₂Q₁ : Q₂ᴴ * Q₁ = 0 :=
    conjTranspose_submatrix_tail_mul_castLE_of_mem_unitaryGroup hQ A.rank_le_height
  have hA_fac : A = Q₁ * (R₁ * (π.permMatrix 𝕜)ᴴ) := by
    calc A = Q * R * (π.permMatrix 𝕜)ᴴ := hA
      _ = Q₁ * R₁ * (π.permMatrix 𝕜)ᴴ := by
          rw [mul_eq_submatrix_castLE_of_rows_zero A.rank_le_height hR_zero]
      _ = Q₁ * (R₁ * (π.permMatrix 𝕜)ᴴ) := Matrix.mul_assoc _ _ _
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · exact range_left_factor_eq (Fintype.card_fin A.rank).symm hA_fac
  · calc Q₁ * Q₁ᴴ * A = Q₁ * Q₁ᴴ * (Q₁ * (R₁ * (π.permMatrix 𝕜)ᴴ)) :=
          congrArg (fun M ↦ Q₁ * Q₁ᴴ * M) hA_fac
      _ = Q₁ * ((Q₁ᴴ * Q₁) * (R₁ * (π.permMatrix 𝕜)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = Q₁ * (R₁ * (π.permMatrix 𝕜)ᴴ) := by
          rw [isUnitaryCols_iff.mp hQ₁, Matrix.one_mul]
      _ = A := hA_fac.symm
  · calc Q₂ᴴ * A = Q₂ᴴ * (Q₁ * (R₁ * (π.permMatrix 𝕜)ᴴ)) := congrArg (Q₂ᴴ * ·) hA_fac
      _ = (Q₂ᴴ * Q₁) * (R₁ * (π.permMatrix 𝕜)ᴴ) := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hQ₂Q₁, Matrix.zero_mul]

/-- **Unitary row-space and right-nullspace basis**: for any matrix
`A : Matrix (Fin m) (Fin n) 𝕜`, there exists `Q_r ∈ unitaryGroup (Fin n) 𝕜` whose leading
`k := A.rank` columns `Q_r1` span the column space of `Aᴴ` and form a right orthogonal projector
`A * Q_r1 * Q_r1ᴴ = A`, while the remaining `n - k` columns `Q_r2` lie in `ker A` (`A * Q_r2 = 0`).
-/
theorem exists_unitary_rowBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ Q_r ∈ unitaryGroup (Fin n) 𝕜,
      let Q_r1 : Matrix (Fin n) (Fin A.rank) 𝕜 :=
        (Q_r : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE A.rank_le_width)
      let Q_r2 : Matrix (Fin n) (Fin (n - A.rank)) 𝕜 :=
        (Q_r : Matrix (Fin n) (Fin n) 𝕜).submatrix id
          (fun t : Fin (n - A.rank) ↦ ⟨A.rank + t.val, by omega⟩)
      LinearMap.range Q_r1.mulVecLin = LinearMap.range Aᴴ.mulVecLin ∧
      A * Q_r1 * Q_r1ᴴ = A ∧ A * Q_r2 = 0 := by
  obtain ⟨Q_r, hQ_r, hrange, hproj, horth⟩ := exists_unitary_colBasis Aᴴ
  have hrk : Aᴴ.rank = A.rank := rank_conjTranspose_of_field A
  let Q₁H : Matrix (Fin n) (Fin Aᴴ.rank) 𝕜 := Q_r.submatrix id (Fin.castLE Aᴴ.rank_le_height)
  let Q₂H : Matrix (Fin n) (Fin (n - Aᴴ.rank)) 𝕜 :=
    Q_r.submatrix id (fun t : Fin (n - Aᴴ.rank) ↦ ⟨Aᴴ.rank + t.val, by omega⟩)
  let Q_r1 : Matrix (Fin n) (Fin A.rank) 𝕜 := Q_r.submatrix id (Fin.castLE A.rank_le_width)
  let Q_r2 : Matrix (Fin n) (Fin (n - A.rank)) 𝕜 :=
    Q_r.submatrix id (fun t : Fin (n - A.rank) ↦ ⟨A.rank + t.val, by omega⟩)
  have hrange' : LinearMap.range Q_r1.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
    rw [← hrange]
    ext v
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ (finCongr hrk.symm).symm, ?_⟩
      ext i
      rw [mulVec, mulVec, dotProduct, dotProduct]
      refine (Fintype.sum_equiv (finCongr hrk.symm) _ _ fun t ↦ ?_).symm
      have hcol : (Fin.castLE A.rank_le_width t : Fin n) =
          Fin.castLE Aᴴ.rank_le_height (finCongr hrk.symm t) := rfl
      simp [Q_r1, hcol]
    · rintro ⟨y, rfl⟩
      refine ⟨y ∘ finCongr hrk.symm, ?_⟩
      ext i
      rw [mulVec, mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv (finCongr hrk.symm) _ _ fun t ↦ ?_
      have hcol : (Fin.castLE A.rank_le_width t : Fin n) =
          Fin.castLE Aᴴ.rank_le_height (finCongr hrk.symm t) := rfl
      simp [Q_r1, hcol]
  have hproj_mat : Q_r1 * Q_r1ᴴ = Q₁H * Q₁Hᴴ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (finCongr hrk.symm) _ _ fun t ↦ ?_
    have hcol : (Fin.castLE A.rank_le_width t : Fin n) =
        Fin.castLE Aᴴ.rank_le_height (finCongr hrk.symm t) := rfl
    simp [Q_r1, Q₁H, hcol]
  have hproj' : A * Q_r1 * Q_r1ᴴ = A := by
    change Q₁H * Q₁Hᴴ * Aᴴ = Aᴴ at hproj
    have h1 := congrArg Matrix.conjTranspose hproj
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h1
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h1
    calc A * Q_r1 * Q_r1ᴴ = A * (Q_r1 * Q_r1ᴴ) := Matrix.mul_assoc _ _ _
      _ = A * (Q₁H * Q₁Hᴴ) := by rw [hproj_mat]
      _ = A := h1
  have horth' : A * Q_r2 = 0 := by
    change Q₂Hᴴ * Aᴴ = 0 at horth
    have h1 := congrArg Matrix.conjTranspose horth
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      conjTranspose_zero] at h1
    ext i j
    have h2 : (A * Q₂H) i (finCongr (by rw [hrk]) j) = 0 := by rw [h1]; rfl
    simpa [Q_r2, Q₂H, Matrix.mul_apply, hrk] using h2
  exact ⟨Q_r, hQ_r, hrange', hproj', horth'⟩

end CPQR

/-! ### 4. Concrete witnesses and unpivoted sharpness counterexample -/

section Witnesses

/-- Positive witness: the non-diagonal rank-1 matrix `A = [[0, 3, 6], [0, 4, 8]]` over `ℝ` has
zero first column (so pivoting `π ≠ 1` is required) and admits an explicit CPQR factorization with
`Q ∈ unitaryGroup (Fin 2) ℝ`, `π = Equiv.swap 0 1`, `R = [[5, 0, 10], [0, 0, 0]]`, vanishing row 1,
strictly positive `R 0 0 = 5`, and invertible leading `1 × 1` block. -/
theorem exists_cpqr_fin_two_three :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 3, 6], ![0, 4, 8]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let R : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![5, 0, 10], ![0, 0, 0]]
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    A.rank = 1 ∧
      Q ∈ unitaryGroup (Fin 2) ℝ ∧
      π ≠ 1 ∧
      R.IsUpperTrapezoidal ∧
      (∀ i : Fin 2, A.rank ≤ (i : ℕ) → ∀ j : Fin 3, R i j = 0) ∧
      (∀ i : Fin A.rank,
        0 < R (Fin.castLE A.rank_le_height i) (Fin.castLE A.rank_le_width i)) ∧
      IsUnit (R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width)) ∧
      A = Q * R * (π.permMatrix ℝ)ᴴ := by
  intro A Q R π
  have hrank : A.rank = 1 := by
    have hvec : A = vecMulVec ![3, 4] ![0, 1, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, vecMulVec_apply] <;> norm_num
    have hle : A.rank ≤ 1 := hvec ▸ rank_vecMulVec_le _ _
    have hpos : 0 < A.rank := by
      by_contra h0
      have hrank0 : A.rank = 0 := by omega
      have hrange : LinearMap.range A.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (A.finrank_range_mulVecLin.trans hrank0)
      have hmem : A *ᵥ Pi.single 1 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single 1 1, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have h01 := congrFun hmem 0
      simp [A, mulVec, dotProduct, Fin.sum_univ_three] at h01
    omega
  have hQ : Q ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply] <;> norm_num
  have hπ : π ≠ 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp [π] at h0
  have hR_trap : R.IsUpperTrapezoidal := by
    rw [isUpperTrapezoidal_iff]
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR_zero : ∀ i : Fin 2, A.rank ≤ (i : ℕ) → ∀ j : Fin 3, R i j = 0 := by
    intro i hi j
    rw [hrank] at hi
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR_pos : ∀ i : Fin A.rank,
      0 < R (Fin.castLE A.rank_le_height i) (Fin.castLE A.rank_le_width i) := by
    intro i
    have hi_val : i.val = 0 := by have := i.isLt; omega
    have hi0 : (Fin.castLE A.rank_le_height i : Fin 2) = 0 := Fin.ext (by simp [hi_val])
    have hj0 : (Fin.castLE A.rank_le_width i : Fin 3) = 0 := Fin.ext (by simp [hi_val])
    rw [hi0, hj0]
    norm_num [R]
  have hR_unit :
      IsUnit (R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width)) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    let R₁₁ := R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width)
    have htri : R₁₁.IsUpperTriangular :=
      hR_trap.submatrix_castLE_isUpperTriangular A.rank_le_height A.rank_le_width
    rw [det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR_pos i).ne'
  have hA_eq : A = Q * R * (π.permMatrix ℝ)ᴴ := by
    rw [Matrix.mul_assoc, mul_conjTranspose_permMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Q, R, π, Matrix.mul_apply, Equiv.swap_apply_def] <;> norm_num
  exact ⟨hrank, hQ, hπ, hR_trap, hR_zero, hR_pos, hR_unit, hA_eq⟩

/-- Sharpness witness: on `A = [[0, 1], [0, 0]]` of rank 1 over `ℝ`, any unpivoted QR
factorization (`π = 1`) with `Q ∈ unitaryGroup (Fin 2) ℝ` forces `R 0 0 = 0`, so both positivity
`0 < R 0 0` and invertibility of the leading `1 × 1` block `R₁₁` fail. -/
theorem not_isUnit_unpivoted_qr_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    A.rank = 1 ∧
      ∀ Q ∈ unitaryGroup (Fin 2) ℝ, ∀ R : Matrix (Fin 2) (Fin 2) ℝ,
        A = (Q : Matrix (Fin 2) (Fin 2) ℝ) * R * ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)ᴴ →
        R 0 0 = 0 ∧ ¬ 0 < R 0 0 ∧
          ¬ IsUnit (R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width)) := by
  intro A
  have hrank : A.rank = 1 := by
    have hvec : A = vecMulVec ![1, 0] ![0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, vecMulVec_apply]
    have hle : A.rank ≤ 1 := hvec ▸ rank_vecMulVec_le _ _
    have hpos : 0 < A.rank := by
      by_contra h0
      have hrank0 : A.rank = 0 := by omega
      have hrange : LinearMap.range A.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (A.finrank_range_mulVecLin.trans hrank0)
      have hmem : A *ᵥ Pi.single 1 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single 1 1, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have h01 := congrFun hmem 0
      simp [A, mulVec, dotProduct] at h01
    omega
  refine ⟨hrank, fun Q hQ R hA ↦ ?_⟩
  have hR_eq : R = Qᴴ * A := by
    have hA' : A = Q * R := by simpa using hA
    calc R = 1 * R := (Matrix.one_mul R).symm
      _ = (Qᴴ * Q) * R := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ]
      _ = Qᴴ * (Q * R) := Matrix.mul_assoc _ _ _
      _ = Qᴴ * A := by rw [← hA']
  have hR00 : R 0 0 = 0 := by
    rw [hR_eq, Matrix.mul_apply, Fin.sum_univ_two]
    simp [A]
  refine ⟨hR00, by rw [hR00]; exact lt_irrefl 0, fun hunit ↦ ?_⟩
  have hdet : IsUnit (R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width)).det :=
    (isUnit_iff_isUnit_det _).mp hunit
  have hzero : R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width) = 0 := by
    ext i j
    have hi_val : i.val = 0 := by have := i.isLt; omega
    have hj_val : j.val = 0 := by have := j.isLt; omega
    have hi : (Fin.castLE A.rank_le_height i : Fin 2) = 0 := Fin.ext (by simp [hi_val])
    have hj : (Fin.castLE A.rank_le_width j : Fin 2) = 0 := Fin.ext (by simp [hj_val])
    rw [submatrix_apply, hi, hj, hR00]
    rfl
  have : Nonempty (Fin A.rank) := ⟨⟨0, by omega⟩⟩
  rw [hzero, det_zero] at hdet
  exact not_isUnit_zero hdet

end Witnesses

end Matrix
