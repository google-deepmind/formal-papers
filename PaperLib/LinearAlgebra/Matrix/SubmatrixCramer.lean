module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import PaperLib.LinearAlgebra.Matrix.CrossApproximation
import Mathlib.Algebra.Order.Field.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Basis Submatrices, Cramer Column-Swap Identities, and Row-Basis Invariance

This module develops rank-preserving basis submatrix extraction, Cramer's column-swap
determinant-ratio identity for `(A.submatrix S T)⁻¹ * A.submatrix S id`, exact factorization of
a matrix through a full-rank column basis submatrix, row-basis invariance, and equivalence with
the Moore–Penrose pseudoinverse formula `(A.submatrix id T).pinv * A` over star-ordered fields.

## Main declarations

- `Matrix.exists_row_col_basis_submatrix`, `Matrix.exists_row_basis_submatrix`,
  `Matrix.exists_col_basis_submatrix`: extraction of row, column, and nonsingular square basis
  submatrices of size `A.rank` over any field.
- `Matrix.isUnit_det_submatrix_iff_rank_eq`, `Matrix.rank_submatrix_col_eq_of_isUnit_det`,
  `Matrix.rank_submatrix_row_eq_of_isUnit_det`,
  `Matrix.exists_col_submatrix_isUnit_det_of_row_rank_eq`,
  `Matrix.exists_row_submatrix_isUnit_det_of_col_rank_eq`: characterizations of full-rank minors
  and completion of row or column bases to nonsingular square submatrices.
- `Matrix.det_mul_inv_mul_submatrix_apply`, `Matrix.inv_mul_submatrix_apply`,
  `Matrix.submatrix_mul_inv_apply`, `Matrix.abs_inv_mul_submatrix_le_iff`,
  `Matrix.abs_inv_mul_submatrix_le_one_iff`: Cramer's column-swap and row-swap identities and
  their ordered-field magnitude criteria (`≤ c` and maximum-volume `≤ 1`).
- `Matrix.submatrix_col_mul_inv_mul_submatrix_eq`,
  `Matrix.eq_inv_mul_submatrix_of_submatrix_col_mul_eq`,
  `Matrix.isUnit_det_submatrix_of_rank_eq`,
  `Matrix.isUnit_det_submatrix_iff_row_col_rank_eq`,
  `Matrix.inv_mul_submatrix_eq_of_isUnit_det`,
  `Matrix.inv_mul_submatrix_eq_of_rank_eq`,
  `Matrix.det_submatrix_update_div_eq_of_isUnit_det`,
  `Matrix.inv_mul_submatrix_eq_pinv_mul`: exact factorization
  `A[:, T] * (A[S, T]⁻¹ * A[S, :]) = A`, row-basis invariance of nonsingularity, coefficient
  matrix, and Cramer determinant ratios, and identification with `(A.submatrix id T).pinv * A`
  over star-ordered fields.
- `Matrix.inv_mul_submatrix_fin_two_three_maxvol`,
  `Matrix.not_abs_inv_mul_submatrix_le_one_fin_two_three`: concrete `2 × 3` rank-2 witnesses
  over any strictly linearly ordered field (such as `ℚ` or `ℝ`).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Basis submatrix extraction and nonsingular minor characterizations -/

section BasisSubmatrix

private lemma isUnit_det_iff_rank_eq_card {K r : Type*} [Field K] [Fintype r] [DecidableEq r]
    (M : Matrix r r K) : IsUnit M.det ↔ M.rank = Fintype.card r := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
    ← rank_eq_card_iff_mulVec_injective]

/-- **Nonsingular minor criterion.** Over any field `K`, for an index type `r` of cardinality
`A.rank`, a square submatrix `A.submatrix S T` has unit determinant if and only if its rank equals
`A.rank`. -/
theorem isUnit_det_submatrix_iff_rank_eq {K m n r : Type*} [Field K]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) :
    IsUnit (A.submatrix S T).det ↔ (A.submatrix S T).rank = A.rank := by
  rw [isUnit_det_iff_rank_eq_card, hr]

/-- If `Fintype.card r = A.rank` and `A.submatrix S T` has unit determinant, then the column
submatrix `A.submatrix id T` preserves the rank of `A`. -/
theorem rank_submatrix_col_eq_of_isUnit_det {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    (A.submatrix id T).rank = A.rank := by
  refine le_antisymm (rank_submatrix_le A id T) ?_
  calc A.rank = (A.submatrix S T).rank := ((isUnit_det_submatrix_iff_rank_eq hr).mp hdet).symm
    _ = ((A.submatrix id T).submatrix S id).rank := by
        simp only [submatrix_submatrix, Function.id_comp, Function.comp_id]
    _ ≤ (A.submatrix id T).rank := rank_submatrix_le (A.submatrix id T) S id

/-- If `Fintype.card r = A.rank` and `A.submatrix S T` has unit determinant, then the row
submatrix `A.submatrix S id` preserves the rank of `A`. -/
theorem rank_submatrix_row_eq_of_isUnit_det {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    (A.submatrix S id).rank = A.rank := by
  refine le_antisymm (rank_submatrix_le A S id) ?_
  calc A.rank = (A.submatrix S T).rank := ((isUnit_det_submatrix_iff_rank_eq hr).mp hdet).symm
    _ = ((A.submatrix S id).submatrix id T).rank := by
        simp only [submatrix_submatrix, Function.id_comp, Function.comp_id]
    _ ≤ (A.submatrix S id).rank := rank_submatrix_le (A.submatrix S id) id T

/-- **Existence of a nonsingular basis minor.** Over any field `K`, every matrix `A` with finitely
many rows and columns admits embeddings `S : Fin A.rank ↪ m` and `T : Fin A.rank ↪ n` such that
`A.submatrix S T` has unit determinant. -/
theorem exists_row_col_basis_submatrix {K m n : Type*} [Field K] [Finite m] [Finite n]
    (A : Matrix m n K) :
    ∃ (S : Fin A.rank ↪ m) (T : Fin A.rank ↪ n), IsUnit (A.submatrix S T).det := by
  obtain ⟨S, T, hdet⟩ := (le_rank_iff_exists_det_submatrix_ne_zero (A := A)).mp le_rfl
  exact ⟨S, T, isUnit_iff_ne_zero.mpr hdet⟩

/-- **Existence of a row basis submatrix.** Over any field `K`, every matrix `A` with finitely many
rows and columns admits an embedding `S : Fin A.rank ↪ m` such that
`(A.submatrix S id).rank = A.rank`. -/
theorem exists_row_basis_submatrix {K m n : Type*} [Field K] [Finite m] [Finite n]
    (A : Matrix m n K) :
    ∃ S : Fin A.rank ↪ m, (A.submatrix S id).rank = A.rank := by
  obtain ⟨S, T, hdet⟩ := exists_row_col_basis_submatrix A
  exact ⟨S, rank_submatrix_row_eq_of_isUnit_det (Fintype.card_fin A.rank) hdet⟩

/-- **Existence of a column basis submatrix.** Over any field `K`, every matrix `A` with finitely
many rows and columns admits an embedding `T : Fin A.rank ↪ n` such that
`(A.submatrix id T).rank = A.rank`. -/
theorem exists_col_basis_submatrix {K m n : Type*} [Field K] [Finite m] [Finite n]
    (A : Matrix m n K) :
    ∃ T : Fin A.rank ↪ n, (A.submatrix id T).rank = A.rank := by
  obtain ⟨S, T, hdet⟩ := exists_row_col_basis_submatrix A
  exact ⟨T, rank_submatrix_col_eq_of_isUnit_det (Fintype.card_fin A.rank) hdet⟩

/-- **Completing a row basis to a nonsingular minor.** Over any field `K`, if a row submatrix
`A.submatrix S id` has full row rank `Fintype.card r`, then there exists a column embedding
`T : r ↪ n` such that `A.submatrix S T` has unit determinant. -/
theorem exists_col_submatrix_isUnit_det_of_row_rank_eq {K m n r : Type*} [Field K]
    [Finite n] [Fintype r] [DecidableEq r] {A : Matrix m n K} {S : r → m}
    (hS : (A.submatrix S id).rank = Fintype.card r) :
    ∃ T : r ↪ n, IsUnit (A.submatrix S T).det := by
  have hli : LinearIndependent K (A.submatrix S id).row :=
    vecMul_injective_iff.mp ((rank_eq_card_iff_vecMul_injective (A.submatrix S id)).mp hS)
  obtain ⟨T, hT⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli
  refine ⟨T, isUnit_iff_ne_zero.mpr ?_⟩
  simpa only [submatrix_submatrix, Function.id_comp, Function.comp_id] using hT

/-- **Completing a column basis to a nonsingular minor.** Over any field `K`, if a column submatrix
`A.submatrix id T` has full column rank `Fintype.card r`, then there exists a row embedding
`S : r ↪ m` such that `A.submatrix S T` has unit determinant. -/
theorem exists_row_submatrix_isUnit_det_of_col_rank_eq {K m n r : Type*} [Field K]
    [Finite m] [Fintype r] [DecidableEq r] {A : Matrix m n K} {T : r → n}
    (hT : (A.submatrix id T).rank = Fintype.card r) :
    ∃ S : r ↪ m, IsUnit (A.submatrix S T).det := by
  have hT' : (Aᵀ.submatrix T id).rank = Fintype.card r := by
    simpa only [← transpose_submatrix, rank_transpose] using hT
  obtain ⟨S, hS⟩ := exists_col_submatrix_isUnit_det_of_row_rank_eq hT'
  refine ⟨S, ?_⟩
  simpa only [← transpose_submatrix, det_transpose] using hS

end BasisSubmatrix

/-! ### 2. Cramer column-swap and row-swap identities -/

section CramerSwap

/-- **Integral Cramer column-swap identity.** Over any commutative ring `R`, if
`A.submatrix S T` has unit determinant, then multiplying the `(k, j)` entry of
`(A.submatrix S T)⁻¹ * A.submatrix S id` by `(A.submatrix S T).det` yields the determinant of the
column-swapped submatrix `A.submatrix S (Function.update T k j)`. -/
theorem det_mul_inv_mul_submatrix_apply {R m n r : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] {A : Matrix m n R} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (k : r) (j : n) :
    (A.submatrix S T).det * ((A.submatrix S T)⁻¹ * A.submatrix S id) k j =
      (A.submatrix S (Function.update T k j)).det := by
  let M : Matrix r r R := A.submatrix S T
  let b : r → R := fun i ↦ A (S i) j
  have hmul : ((M⁻¹ * A.submatrix S id) k j) = (M⁻¹ *ᵥ b) k := by
    simp [Matrix.mul_apply, mulVec, dotProduct, b]
  have hupd : M.updateCol k b = A.submatrix S (Function.update T k j) := by
    ext i l
    by_cases hlk : l = k
    · subst hlk
      simp [M, b]
    · simp [M, hlk]
  have hcramer := congr_fun (M.det_smul_inv_mulVec_eq_cramer b hdet) k
  simpa only [Pi.smul_apply, smul_eq_mul, ← hmul, cramer_apply, hupd] using hcramer

/-- **Cramer column-swap identity.** Over any field `K`, if `A.submatrix S T` has unit determinant,
then every entry of `(A.submatrix S T)⁻¹ * A.submatrix S id` is the ratio of the column-swapped
minor determinant `(A.submatrix S (Function.update T k j)).det` to `(A.submatrix S T).det`. -/
theorem inv_mul_submatrix_apply {K m n r : Type*} [Field K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (k : r) (j : n) :
    ((A.submatrix S T)⁻¹ * A.submatrix S id) k j =
      (A.submatrix S (Function.update T k j)).det / (A.submatrix S T).det := by
  rw [eq_div_iff hdet.ne_zero, mul_comm]
  exact det_mul_inv_mul_submatrix_apply hdet k j

/-- **Cramer row-swap identity.** Over any field `K`, if `A.submatrix S T` has unit determinant,
then every entry of `A.submatrix id T * (A.submatrix S T)⁻¹` is the ratio of the row-swapped
minor determinant `(A.submatrix (Function.update S k i) T).det` to `(A.submatrix S T).det`. -/
theorem submatrix_mul_inv_apply {K m n r : Type*} [Field K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (i : m) (k : r) :
    (A.submatrix id T * (A.submatrix S T)⁻¹) i k =
      (A.submatrix (Function.update S k i) T).det / (A.submatrix S T).det := by
  have hdet' : IsUnit (Aᵀ.submatrix T S).det := by
    simpa only [← transpose_submatrix, det_transpose] using hdet
  have h := inv_mul_submatrix_apply (A := Aᵀ) (S := T) (T := S) hdet' k i
  have hlhs : ((Aᵀ.submatrix T S)⁻¹ * Aᵀ.submatrix T id) k i =
      (A.submatrix id T * (A.submatrix S T)⁻¹) i k := by
    calc ((Aᵀ.submatrix T S)⁻¹ * Aᵀ.submatrix T id) k i
        = (((A.submatrix S T)ᵀ)⁻¹ * (A.submatrix id T)ᵀ) k i := rfl
      _ = (((A.submatrix S T)⁻¹)ᵀ * (A.submatrix id T)ᵀ) k i := by rw [transpose_nonsing_inv]
      _ = ((A.submatrix id T * (A.submatrix S T)⁻¹)ᵀ) k i := by rw [transpose_mul]
      _ = (A.submatrix id T * (A.submatrix S T)⁻¹) i k := rfl
  rw [hlhs] at h
  simpa only [← transpose_submatrix, det_transpose] using h

/-- **Ordered-field magnitude criterion for Cramer column swaps.** Over a strictly linearly ordered
field `K`, if `A.submatrix S T` has unit determinant, then
`|((A.submatrix S T)⁻¹ * A.submatrix S id) k j| ≤ c` holds if and only if
`|(A.submatrix S (Function.update T k j)).det| ≤ c * |(A.submatrix S T).det|`. -/
theorem abs_inv_mul_submatrix_le_iff {K m n r : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (k : r) (j : n) (c : K) :
    |((A.submatrix S T)⁻¹ * A.submatrix S id) k j| ≤ c ↔
      |(A.submatrix S (Function.update T k j)).det| ≤ c * |(A.submatrix S T).det| := by
  rw [inv_mul_submatrix_apply hdet k j, abs_div, div_le_iff₀ (abs_pos.mpr hdet.ne_zero)]

/-- **Maximum-volume (`c = 1`) magnitude criterion for Cramer column swaps.** Over a strictly
linearly ordered field `K`, if `A.submatrix S T` has unit determinant, then
`|((A.submatrix S T)⁻¹ * A.submatrix S id) k j| ≤ 1` holds if and only if replacing column `k`
by column `j` does not increase `|(A.submatrix S T).det|`. -/
theorem abs_inv_mul_submatrix_le_one_iff {K m n r : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (k : r) (j : n) :
    |((A.submatrix S T)⁻¹ * A.submatrix S id) k j| ≤ 1 ↔
      |(A.submatrix S (Function.update T k j)).det| ≤ |(A.submatrix S T).det| := by
  simpa only [one_mul] using abs_inv_mul_submatrix_le_iff hdet k j 1

end CramerSwap

/-! ### 3. Exact factorization through `A[:, T]`, row-basis invariance, and pseudoinverse formula -/

section FactorizationInvariance

/-- **Exact column-basis factorization of `A`.** Over any field `K`, if `Fintype.card r = A.rank`
and `A.submatrix S T` has unit determinant, then
`A.submatrix id T * ((A.submatrix S T)⁻¹ * A.submatrix S id) = A`. -/
theorem submatrix_col_mul_inv_mul_submatrix_eq {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    A.submatrix id T * ((A.submatrix S T)⁻¹ * A.submatrix S id) = A := by
  have hG : IsInnerInverse (A.submatrix S T) (A.submatrix S T)⁻¹ :=
    (isInnerInverse_iff_eq_inv ((isUnit_iff_isUnit_det _).mpr hdet)).mpr rfl
  have hrank : (A.submatrix S T).rank = A.rank := (isUnit_det_submatrix_iff_rank_eq hr).mp hdet
  simpa only [Matrix.mul_assoc] using
    pinvCurApprox_eq_self_of_isInnerInverse A S T (A.submatrix S T)⁻¹ hG hrank

/-- **Uniqueness of the coefficient matrix in a column-basis factorization.** Over any commutative
ring `R`, if `A.submatrix S T` has unit determinant and `A.submatrix id T * X = A`, then
`X = (A.submatrix S T)⁻¹ * A.submatrix S id`. -/
theorem eq_inv_mul_submatrix_of_submatrix_col_mul_eq {R m n r : Type*} [CommRing R]
    [Fintype r] [DecidableEq r] {A : Matrix m n R} {S : r → m} {T : r → n}
    {X : Matrix r n R} (hdet : IsUnit (A.submatrix S T).det)
    (hX : A.submatrix id T * X = A) :
    X = (A.submatrix S T)⁻¹ * A.submatrix S id := by
  have hSX : A.submatrix S T * X = A.submatrix S id := by
    calc A.submatrix S T * X
        = (A.submatrix id T * X).submatrix S id := by
            ext i j
            simp [Matrix.mul_apply]
      _ = A.submatrix S id := by rw [hX]
  calc X = 1 * X := (Matrix.one_mul X).symm
    _ = ((A.submatrix S T)⁻¹ * A.submatrix S T) * X := by
        rw [(A.submatrix S T).nonsing_inv_mul hdet]
    _ = (A.submatrix S T)⁻¹ * (A.submatrix S T * X) := Matrix.mul_assoc _ _ _
    _ = (A.submatrix S T)⁻¹ * A.submatrix S id := by rw [hSX]

/-- **Nonsingularity of any row-basis × column-basis intersection.** Over any field `K`, if
`Fintype.card r = A.rank` and both `A.submatrix S id` and `A.submatrix id T` have rank `A.rank`,
then `A.submatrix S T` has unit determinant. -/
theorem isUnit_det_submatrix_of_rank_eq {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank)
    (hS : (A.submatrix S id).rank = A.rank) (hT : (A.submatrix id T).rank = A.rank) :
    IsUnit (A.submatrix S T).det := by
  obtain ⟨L, R₀, hA⟩ := A.exists_eq_mul_fin_rank
  let e : r ≃ Fin A.rank := Fintype.equivFinOfCardEq hr
  let L' : Matrix r r K := L.submatrix S e
  let R' : Matrix r r K := R₀.submatrix e T
  have hL'_mul : A.submatrix S id = L' * R₀.submatrix e id := by
    ext i j
    simp only [submatrix_apply, id_eq, hA, Matrix.mul_apply, L']
    exact (Equiv.sum_comp e fun l ↦ L (S i) l * R₀ l j).symm
  have hR'_mul : A.submatrix id T = L.submatrix id e * R' := by
    ext i j
    simp only [submatrix_apply, id_eq, hA, Matrix.mul_apply, R']
    exact (Equiv.sum_comp e fun l ↦ L i l * R₀ l (T j)).symm
  have hST : A.submatrix S T = L' * R' := by
    ext i j
    simp only [submatrix_apply, hA, Matrix.mul_apply, L', R']
    exact (Equiv.sum_comp e fun l ↦ L (S i) l * R₀ l (T j)).symm
  have hL'_rank : L'.rank = Fintype.card r :=
    rank_left_factor_eq (hS.trans hr.symm) hL'_mul
  have hR'_rank : R'.rank = Fintype.card r := by
    refine le_antisymm R'.rank_le_card_width ?_
    calc Fintype.card r = A.rank := hr
      _ = (A.submatrix id T).rank := hT.symm
      _ = (L.submatrix id e * R').rank := congrArg Matrix.rank hR'_mul
      _ ≤ R'.rank := rank_mul_le_right _ _
  have hL'_det : IsUnit L'.det := (isUnit_det_iff_rank_eq_card L').mpr hL'_rank
  have hR'_det : IsUnit R'.det := (isUnit_det_iff_rank_eq_card R').mpr hR'_rank
  rw [hST, det_mul]
  exact hL'_det.mul hR'_det

/-- **Row-and-column basis characterization of nonsingular rank-sized minors.** Over any field `K`,
if `Fintype.card r = A.rank`, then `A.submatrix S T` has unit determinant if and only if both
`A.submatrix S id` and `A.submatrix id T` have rank `A.rank`. -/
theorem isUnit_det_submatrix_iff_row_col_rank_eq {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) :
    IsUnit (A.submatrix S T).det ↔
      (A.submatrix S id).rank = A.rank ∧ (A.submatrix id T).rank = A.rank :=
  ⟨fun h ↦
      ⟨rank_submatrix_row_eq_of_isUnit_det hr h, rank_submatrix_col_eq_of_isUnit_det hr h⟩,
    fun ⟨hS, hT⟩ ↦ isUnit_det_submatrix_of_rank_eq hr hS hT⟩

/-- **Row-basis invariance of `(A.submatrix S T)⁻¹ * A.submatrix S id` (unit determinants).**
Over any field `K`, if `Fintype.card r = A.rank` and both `A.submatrix S₁ T` and
`A.submatrix S₂ T` have unit determinant, then `(A.submatrix S₁ T)⁻¹ * A.submatrix S₁ id`
coincides with `(A.submatrix S₂ T)⁻¹ * A.submatrix S₂ id`. -/
theorem inv_mul_submatrix_eq_of_isUnit_det {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S₁ S₂ : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank)
    (h₁ : IsUnit (A.submatrix S₁ T).det) (h₂ : IsUnit (A.submatrix S₂ T).det) :
    (A.submatrix S₁ T)⁻¹ * A.submatrix S₁ id =
      (A.submatrix S₂ T)⁻¹ * A.submatrix S₂ id :=
  eq_inv_mul_submatrix_of_submatrix_col_mul_eq h₂
    (submatrix_col_mul_inv_mul_submatrix_eq hr h₁)

/-- **Row-basis invariance of `(A.submatrix S T)⁻¹ * A.submatrix S id` (rank equalities).**
Over any field `K`, if `Fintype.card r = A.rank` and `A.submatrix S₁ id`,
`A.submatrix S₂ id`, and `A.submatrix id T` all have rank `A.rank`, then
`(A.submatrix S₁ T)⁻¹ * A.submatrix S₁ id` coincides with
`(A.submatrix S₂ T)⁻¹ * A.submatrix S₂ id`. -/
theorem inv_mul_submatrix_eq_of_rank_eq {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S₁ S₂ : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank)
    (hS₁ : (A.submatrix S₁ id).rank = A.rank) (hS₂ : (A.submatrix S₂ id).rank = A.rank)
    (hT : (A.submatrix id T).rank = A.rank) :
    (A.submatrix S₁ T)⁻¹ * A.submatrix S₁ id =
      (A.submatrix S₂ T)⁻¹ * A.submatrix S₂ id :=
  inv_mul_submatrix_eq_of_isUnit_det hr
    (isUnit_det_submatrix_of_rank_eq hr hS₁ hT)
    (isUnit_det_submatrix_of_rank_eq hr hS₂ hT)

/-- **Row-basis invariance of Cramer column-swap determinant ratios.** Over any field `K`, if
`Fintype.card r = A.rank` and both `A.submatrix S₁ T` and `A.submatrix S₂ T` have unit
determinant, then the Cramer ratio `(A.submatrix S (Function.update T k j)).det /
(A.submatrix S T).det` takes the same value for `S₁` and `S₂`. -/
theorem det_submatrix_update_div_eq_of_isUnit_det {K m n r : Type*} [Field K] [Finite n]
    [Fintype r] [DecidableEq r] {A : Matrix m n K} {S₁ S₂ : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank)
    (h₁ : IsUnit (A.submatrix S₁ T).det) (h₂ : IsUnit (A.submatrix S₂ T).det)
    (k : r) (j : n) :
    (A.submatrix S₁ (Function.update T k j)).det / (A.submatrix S₁ T).det =
      (A.submatrix S₂ (Function.update T k j)).det / (A.submatrix S₂ T).det := by
  rw [← inv_mul_submatrix_apply h₁ k j, ← inv_mul_submatrix_apply h₂ k j,
    inv_mul_submatrix_eq_of_isUnit_det hr h₁ h₂]

/-- **Pseudoinverse representation of `(A.submatrix S T)⁻¹ * A.submatrix S id`.** Over any
star-ordered field `R` (such as `ℚ`, `ℝ`, or `ℂ`), if `Fintype.card r = A.rank` and
`A.submatrix S T` has unit determinant, then
`(A.submatrix S T)⁻¹ * A.submatrix S id = (A.submatrix id T).pinv * A`. -/
theorem inv_mul_submatrix_eq_pinv_mul {R m n r : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Finite n] [Fintype r] [DecidableEq r]
    {A : Matrix m n R} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    (A.submatrix S T)⁻¹ * A.submatrix S id = (A.submatrix id T).pinv * A := by
  let C : Matrix m r R := A.submatrix id T
  have hC_rank : C.rank = Fintype.card r :=
    (rank_submatrix_col_eq_of_isUnit_det hr hdet).trans hr.symm
  have hC_inj : Function.Injective C.mulVec :=
    (rank_eq_card_iff_mulVec_injective C).mp hC_rank
  have hgram : IsUnit (Cᴴ * C).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective C).mpr hC_inj)
  have hpinv_mul : C.pinv * C = 1 := by
    rw [pinv_eq_of_mulVec_injective hC_inj, Matrix.mul_assoc, (Cᴴ * C).nonsing_inv_mul hgram]
  have hfac : C * ((A.submatrix S T)⁻¹ * A.submatrix S id) = A :=
    submatrix_col_mul_inv_mul_submatrix_eq hr hdet
  calc (A.submatrix S T)⁻¹ * A.submatrix S id
      = 1 * ((A.submatrix S T)⁻¹ * A.submatrix S id) := (Matrix.one_mul _).symm
    _ = (C.pinv * C) * ((A.submatrix S T)⁻¹ * A.submatrix S id) := by rw [hpinv_mul]
    _ = C.pinv * (C * ((A.submatrix S T)⁻¹ * A.submatrix S id)) := Matrix.mul_assoc _ _ _
    _ = C.pinv * A := by rw [hfac]

end FactorizationInvariance

/-! ### 4. Concrete `2 × 3` rank-2 witnesses and sharpness counterexamples -/

section Witnesses

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive witness: over any strictly linearly ordered field `K` (such as `ℚ` or `ℝ`), the
rank-2 matrix `A = [[1, 0, 2], [0, 1, 1]] : Matrix (Fin 2) (Fin 3) K` with maximum-volume column
selection `T = ![2, 1]` satisfies `IsUnit (A.submatrix id T).det`, has Cramer entry
`((A.submatrix id T)⁻¹ * A.submatrix id id) 0 0 = 1 / 2`, satisfies the uniform `≤ 1` magnitude
bound for every `(k, j)`, and factors `A` exactly through `A.submatrix id T`. -/
theorem inv_mul_submatrix_fin_two_three_maxvol :
    let A : Matrix (Fin 2) (Fin 3) K := Matrix.of ![![1, 0, 2], ![0, 1, 1]]
    let T : Fin 2 → Fin 3 := ![2, 1]
    A.rank = 2 ∧
      IsUnit (A.submatrix id T).det ∧
      ((A.submatrix id T)⁻¹ * A.submatrix id id) 0 0 = 1 / 2 ∧
      (∀ k j, |((A.submatrix id T)⁻¹ * A.submatrix id id) k j| ≤ 1) ∧
      A.submatrix id T * ((A.submatrix id T)⁻¹ * A.submatrix id id) = A := by
  intro A T
  have hdet_val : (A.submatrix id T).det = 2 := by
    rw [det_fin_two]
    simp [A, T]
  have hdet : IsUnit (A.submatrix id T).det := by
    rw [hdet_val]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hrank : A.rank = 2 := by
    refine le_antisymm A.rank_le_height ?_
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (A.submatrix id T).rank := (isUnit_det_iff_rank_eq_card _).mp hdet |>.symm
      _ ≤ A.rank := rank_submatrix_le A id T
  have h00 : ((A.submatrix id T)⁻¹ * A.submatrix id id) 0 0 = 1 / 2 := by
    rw [inv_mul_submatrix_apply hdet 0 0, hdet_val, det_fin_two]
    simp [A, T]
  have hle : ∀ k j, |((A.submatrix id T)⁻¹ * A.submatrix id id) k j| ≤ 1 := by
    intro k j
    rw [abs_inv_mul_submatrix_le_one_iff hdet k j, hdet_val, abs_of_pos (zero_lt_two (α := K))]
    fin_cases k <;> fin_cases j <;>
      simp [A, T, det_fin_two, abs_of_nonneg, abs_of_neg]
  have hfac : A.submatrix id T * ((A.submatrix id T)⁻¹ * A.submatrix id id) = A :=
    submatrix_col_mul_inv_mul_submatrix_eq (by rw [Fintype.card_fin, hrank]) hdet
  exact ⟨hrank, hdet, h00, hle, hfac⟩

/-- Sharpness witness: on the same rank-2 matrix `A = [[1, 0, 2], [0, 1, 1]]` over any strictly
linearly ordered field `K`, the non-maximum-volume column basis `T₀ = ![0, 1]` satisfies
`IsUnit (A.submatrix id T₀).det`, yet has Cramer entry `2` at `(0, 2)`, so the `≤ 1` magnitude
bound of `Matrix.abs_inv_mul_submatrix_le_one_iff` fails. -/
theorem not_abs_inv_mul_submatrix_le_one_fin_two_three :
    let A : Matrix (Fin 2) (Fin 3) K := Matrix.of ![![1, 0, 2], ![0, 1, 1]]
    let T₀ : Fin 2 → Fin 3 := ![0, 1]
    IsUnit (A.submatrix id T₀).det ∧
      ((A.submatrix id T₀)⁻¹ * A.submatrix id id) 0 2 = 2 ∧
      ¬ |((A.submatrix id T₀)⁻¹ * A.submatrix id id) 0 2| ≤ 1 := by
  intro A T₀
  have hdet_val : (A.submatrix id T₀).det = 1 := by
    rw [det_fin_two]
    simp [A, T₀]
  have hdet : IsUnit (A.submatrix id T₀).det := by
    rw [hdet_val]
    exact isUnit_one
  have h02 : ((A.submatrix id T₀)⁻¹ * A.submatrix id id) 0 2 = 2 := by
    rw [inv_mul_submatrix_apply hdet 0 2, hdet_val, div_one, det_fin_two]
    simp [A, T₀]
  have hnot : ¬ |((A.submatrix id T₀)⁻¹ * A.submatrix id id) 0 2| ≤ 1 := by
    rw [abs_inv_mul_submatrix_le_one_iff hdet 0 2, hdet_val, det_fin_two]
    simp only [submatrix_apply, id_eq, Function.update_self, ne_eq, not_false_eq_true,
      Function.update_of_ne, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.of_apply, T₀, A]
    norm_num
  exact ⟨hdet, h02, hnot⟩

end Witnesses

end Matrix
