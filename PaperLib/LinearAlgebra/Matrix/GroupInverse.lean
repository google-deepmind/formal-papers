module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix Group Inverses, the Rank Criterion, and Hermitian Specialization

This module specializes the algebraic theory of Drazin and group inverses
(`PaperLib.RingTheory.GeneralizedInverse.Drazin`) and Penrose generalized inverses
(`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`) to square matrices `Matrix n n R`:

1. **Matrix group inverse characterization and symmetries**: equivalence of
   `IsDrazinInverseOf M X 1` with Ben-Israel and Greville's three equations
   `M * X * M = M`, `X * M * X = X`, and `M * X = X * M`, uniqueness identification with
   `drazinInverse M`, reflexive `{1,2}`-inverse properties, range-projector characterization on
   `Set.range M.mulVec`, invariance under transposition, conjugate transposition, and
   `Matrix.reindex`, and explicit group inverses of diagonal matrices over division rings.
2. **Ben-Israel–Greville rank criterion over fields**: characterization
   `IsGroupInvertible M ↔ M.rank = (M * M).rank` (and `(M ^ 2).rank`) via linear-map range
   stabilization on columns and rows combined with the Hartwig–Jiang monoid criterion.
3. **Hermitian and positive-semidefinite specialization**: universal group invertibility and
   coincidence `drazinInverse M = M.pinv` for Hermitian matrices over `RCLike 𝕜` via unitary
   diagonalization, preservation of `IsHermitian` and `PosSemidef` under `drazinInverse`, and the
   real positive-semidefinite range-absorption, positivity, rank-one PSD dominance, and rescaled
   all-ones PSD dominance inequalities.
4. **Concrete `Fin 2` witnesses**: the singular symmetric projection `diag(1, 0)` is group
   invertible with `rank = 1 = rank (P * P)` and `drazinInverse P = P`, whereas the nilpotent
   Jordan block `!![0, 1; 0, 0]` is not group invertible with `rank = 1 ≠ 0 = rank (N * N)`.

## Main declarations

* `Matrix.isDrazinInverseOf_one_iff_mul_and_comm`,
  `Matrix.isGroupInvertible_iff_exists_mul_and_comm`, `Matrix.eq_drazinInverse_of_group_inverse`,
  `Matrix.IsGroupInvertible.isReflexiveInverse_drazinInverse`,
  `Matrix.IsGroupInvertible.mul_drazinInverse_mulVec_eq_self_iff`: matrix group-inverse
  characterizations and range projection.
* `Matrix.isGroupInvertible_transpose_iff`, `Matrix.drazinInverse_transpose`,
  `Matrix.isGroupInvertible_conjTranspose_iff`, `Matrix.drazinInverse_conjTranspose`,
  `Matrix.isGroupInvertible_reindex_iff`, `Matrix.drazinInverse_reindex`,
  `Matrix.isGroupInvertible_diagonal`, `Matrix.drazinInverse_diagonal`: symmetries and diagonal
  formulas.
* `Matrix.isGroupInvertible_iff_rank_eq_rank_sq`,
  `Matrix.isGroupInvertible_iff_rank_eq_rank_pow_two`: the Ben-Israel–Greville rank criterion over
  arbitrary fields.
* `Matrix.IsHermitian.isGroupInvertible`, `Matrix.IsHermitian.drazinInverse_eq_pinv`,
  `Matrix.IsHermitian.isHermitian_drazinInverse`, `Matrix.PosSemidef.posSemidef_drazinInverse`:
  Hermitian and positive-semidefinite specialization.
* `Matrix.PosSemidef.dotProduct_drazinInverse_mulVec_of_mulVec_eq`,
  `Matrix.PosSemidef.dotProduct_drazinInverse_mulVec_pos_of_mem_range`,
  `Matrix.PosSemidef.smul_sub_vecMulVec_of_mem_range`,
  `Matrix.PosSemidef.smul_diagonal_inv_mul_sub_ones_of_mem_range`: real PSD quadratic-form
  identities and rank-one / all-ones dominance inequalities.
* `Matrix.isGroupInvertible_fin_two_proj`, `Matrix.not_isGroupInvertible_fin_two_nilpotent`:
  concrete `Fin 2` positive and negative witnesses.

## References

* Huanyin Chen, Dayong Liu, Marjan Sheibani, *Group invertibility of the sum in rings and its
  applications*, arXiv:2203.07582 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Matrix group inverse characterization and symmetries -/

section SemiringGroupInverse

variable {n R : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- **Ben-Israel–Greville three-equation characterization**: over any semiring `R`, a square matrix
`X` is a group inverse (`IsDrazinInverseOf M X 1`) of `M` if and only if `M * X * M = M`,
`X * M * X = X`, and `M * X = X * M`. -/
theorem isDrazinInverseOf_one_iff_mul_and_comm {M X : Matrix n n R} :
    IsDrazinInverseOf M X 1 ↔ M * X * M = M ∧ X * M * X = X ∧ M * X = X * M := by
  rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  exact ⟨fun ⟨hc, hXMX, hMXM⟩ ↦ ⟨hMXM, hXMX, hc⟩,
    fun ⟨hMXM, hXMX, hc⟩ ↦ ⟨hc, hXMX, hMXM⟩⟩

/-- Over any semiring `R`, a square matrix `M` is group invertible if and only if there exists `X`
satisfying `M * X * M = M`, `X * M * X = X`, and `M * X = X * M`. -/
theorem isGroupInvertible_iff_exists_mul_and_comm {M : Matrix n n R} :
    IsGroupInvertible M ↔
      ∃ X : Matrix n n R, M * X * M = M ∧ X * M * X = X ∧ M * X = X * M := by
  simp only [isGroupInvertible_iff, isDrazinInverseOf_one_iff_mul_and_comm]

/-- Any matrix `X` satisfying `M * X * M = M`, `X * M * X = X`, and `M * X = X * M` equals the
canonical Drazin inverse `drazinInverse M`. -/
theorem eq_drazinInverse_of_group_inverse {M X : Matrix n n R} (hMXM : M * X * M = M)
    (hXMX : X * M * X = X) (hcomm : M * X = X * M) :
    X = drazinInverse M :=
  (isDrazinInverseOf_one_iff_mul_and_comm.mpr ⟨hMXM, hXMX, hcomm⟩).eq_drazinInverse

/-- If `M` is group invertible, then `drazinInverse M` is an index-`1` Drazin inverse of `M`. -/
theorem IsGroupInvertible.isDrazinInverseOf_drazinInverse {M : Matrix n n R}
    (hM : IsGroupInvertible M) :
    IsDrazinInverseOf M (drazinInverse M) 1 := by
  rcases hM with ⟨X, hX⟩
  rwa [← hX.eq_drazinInverse]

/-- If `M` is group invertible, then `drazinInverse M` is a reflexive `{1,2}`-inverse of `M`. -/
theorem IsGroupInvertible.isReflexiveInverse_drazinInverse {M : Matrix n n R}
    (hM : IsGroupInvertible M) :
    IsReflexiveInverse M (drazinInverse M) := by
  have h := isDrazinInverseOf_one_iff_mul_and_comm.mp
    (IsGroupInvertible.isDrazinInverseOf_drazinInverse hM)
  exact isReflexiveInverse_iff.mpr ⟨h.1, h.2.1⟩

/-- If `M` is group invertible, then `M * drazinInverse M * M = M`. -/
theorem IsGroupInvertible.mul_drazinInverse_mul {M : Matrix n n R} (hM : IsGroupInvertible M) :
    M * drazinInverse M * M = M :=
  (IsGroupInvertible.isReflexiveInverse_drazinInverse hM).1

/-- For a group-invertible matrix `M`, the projector `M * drazinInverse M` fixes a vector `x` if
and only if `x` lies in the column space `Set.range M.mulVec`. -/
theorem IsGroupInvertible.mul_drazinInverse_mulVec_eq_self_iff {M : Matrix n n R}
    (hM : IsGroupInvertible M) {x : n → R} :
    (M * drazinInverse M) *ᵥ x = x ↔ x ∈ Set.range M.mulVec := by
  rw [← mulVec_mulVec]
  exact (IsGroupInvertible.isReflexiveInverse_drazinInverse
    hM).isInnerInverse.exists_mulVec_eq_iff.symm

/-- For a group-invertible matrix `M` and `x ∈ Set.range M.mulVec`,
`M *ᵥ (drazinInverse M *ᵥ x) = x`. -/
theorem IsGroupInvertible.mulVec_drazinInverse_mulVec_of_mem_range {M : Matrix n n R}
    (hM : IsGroupInvertible M) {x : n → R} (hx : x ∈ Set.range M.mulVec) :
    M *ᵥ (drazinInverse M *ᵥ x) = x := by
  rw [mulVec_mulVec]
  exact (IsGroupInvertible.mul_drazinInverse_mulVec_eq_self_iff hM).mpr hx

end SemiringGroupInverse

section TransposeSymmetry

variable {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- Over a commutative semiring `R`, `Xᵀ` is an index-`k` Drazin inverse of `Mᵀ` if and only if
`X` is an index-`k` Drazin inverse of `M`. -/
theorem isDrazinInverseOf_transpose_iff {M X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf Mᵀ Xᵀ k ↔ IsDrazinInverseOf M X k := by
  rw [isDrazinInverseOf_iff_pow_succ_mul, isDrazinInverseOf_iff_pow_succ_mul]
  constructor
  · rintro ⟨hc, hXMX, hpow⟩
    have hcomm : Commute M X := by
      rw [Commute, SemiconjBy]
      simpa only [transpose_mul, transpose_transpose] using (congrArg Matrix.transpose hc.eq).symm
    refine ⟨hcomm, ?_, ?_⟩
    · have h := congrArg Matrix.transpose hXMX
      simpa only [transpose_mul, Matrix.mul_assoc, transpose_transpose] using h
    · have h := congrArg Matrix.transpose hpow
      rw [← transpose_pow, transpose_mul, ← transpose_pow, transpose_transpose,
        transpose_transpose] at h
      rwa [(hcomm.pow_left (k + 1)).eq]
  · rintro ⟨hc, hXMX, hpow⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, hc.eq]
    · rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hXMX]
    · rw [← transpose_pow, ← transpose_mul, (hc.pow_left (k + 1)).symm.eq, hpow, transpose_pow]

/-- Over a commutative semiring `R`, `Mᵀ` is Drazin invertible if and only if `M` is Drazin
invertible. -/
theorem isDrazinInvertible_transpose_iff {M : Matrix n n R} :
    IsDrazinInvertible Mᵀ ↔ IsDrazinInvertible M := by
  refine ⟨fun ⟨X, k, hX⟩ ↦ ⟨Xᵀ, k, isDrazinInverseOf_transpose_iff.mp ?_⟩,
    fun ⟨X, k, hX⟩ ↦ ⟨Xᵀ, k, isDrazinInverseOf_transpose_iff.mpr hX⟩⟩
  simpa only [transpose_transpose] using hX

/-- Over a commutative semiring `R`, `Mᵀ` is group invertible if and only if `M` is group
invertible. -/
theorem isGroupInvertible_transpose_iff {M : Matrix n n R} :
    IsGroupInvertible Mᵀ ↔ IsGroupInvertible M := by
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨Xᵀ, isDrazinInverseOf_transpose_iff.mp ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨Xᵀ, isDrazinInverseOf_transpose_iff.mpr hX⟩⟩
  simpa only [transpose_transpose] using hX

/-- Over a commutative semiring `R`, transposition preserves `drazinIndex`. -/
@[simp, grind =] theorem drazinIndex_transpose (M : Matrix n n R) :
    drazinIndex Mᵀ = drazinIndex M := by
  by_cases hM : IsDrazinInvertible M
  · rcases hM.exists_isDrazinInverseOf_drazinIndex with ⟨X, hX⟩
    rcases (isDrazinInvertible_transpose_iff.mpr hM).exists_isDrazinInverseOf_drazinIndex with
      ⟨Y, hY⟩
    refine le_antisymm (isDrazinInverseOf_transpose_iff.mpr hX).drazinIndex_le ?_
    have hY' : IsDrazinInverseOf M Yᵀ (drazinIndex Mᵀ) :=
      isDrazinInverseOf_transpose_iff.mp (by simpa only [transpose_transpose] using hY)
    exact hY'.drazinIndex_le
  · rw [drazinIndex_eq_zero_of_not_isDrazinInvertible
      (mt isDrazinInvertible_transpose_iff.mp hM), drazinIndex_eq_zero_of_not_isDrazinInvertible hM]

/-- Over a commutative semiring `R`, `drazinInverse Mᵀ = (drazinInverse M)ᵀ`. -/
@[simp, grind =] theorem drazinInverse_transpose (M : Matrix n n R) :
    drazinInverse Mᵀ = (drazinInverse M)ᵀ := by
  by_cases hM : IsDrazinInvertible M
  · exact (isDrazinInverseOf_transpose_iff.mpr
      hM.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible
      (mt isDrazinInvertible_transpose_iff.mp hM),
      drazinInverse_eq_zero_of_not_isDrazinInvertible hM, transpose_zero]

end TransposeSymmetry

section ConjTransposeSymmetry

variable {n R : Type*} [Semiring R] [StarRing R] [Fintype n] [DecidableEq n]

/-- Over any star-semiring `R`, `Xᴴ` is an index-`k` Drazin inverse of `Mᴴ` if and only if `X`
is an index-`k` Drazin inverse of `M`. -/
theorem isDrazinInverseOf_conjTranspose_iff {M X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf Mᴴ Xᴴ k ↔ IsDrazinInverseOf M X k := by
  rw [isDrazinInverseOf_iff_pow_succ_mul, isDrazinInverseOf_iff_pow_succ_mul]
  constructor
  · rintro ⟨hc, hXMX, hpow⟩
    have hcomm : Commute M X := by
      rw [Commute, SemiconjBy]
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
        (congrArg Matrix.conjTranspose hc.eq).symm
    refine ⟨hcomm, ?_, ?_⟩
    · have h := congrArg Matrix.conjTranspose hXMX
      simpa only [conjTranspose_mul, Matrix.mul_assoc, conjTranspose_conjTranspose] using h
    · have h := congrArg Matrix.conjTranspose hpow
      rw [← conjTranspose_pow, conjTranspose_mul, ← conjTranspose_pow, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose] at h
      simpa only [conjTranspose_conjTranspose, (hcomm.pow_left (k + 1)).eq] using h
  · rintro ⟨hc, hXMX, hpow⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy, ← conjTranspose_mul, ← conjTranspose_mul, hc.eq]
    · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, hXMX]
    · rw [← conjTranspose_pow, ← conjTranspose_mul, (hc.pow_left (k + 1)).symm.eq, hpow,
        conjTranspose_pow]

/-- Over any star-semiring `R`, `Mᴴ` is Drazin invertible if and only if `M` is Drazin
invertible. -/
theorem isDrazinInvertible_conjTranspose_iff {M : Matrix n n R} :
    IsDrazinInvertible Mᴴ ↔ IsDrazinInvertible M := by
  refine ⟨fun ⟨X, k, hX⟩ ↦ ⟨Xᴴ, k, isDrazinInverseOf_conjTranspose_iff.mp ?_⟩,
    fun ⟨X, k, hX⟩ ↦ ⟨Xᴴ, k, isDrazinInverseOf_conjTranspose_iff.mpr hX⟩⟩
  simpa only [conjTranspose_conjTranspose] using hX

/-- Over any star-semiring `R`, `Mᴴ` is group invertible if and only if `M` is group
invertible. -/
theorem isGroupInvertible_conjTranspose_iff {M : Matrix n n R} :
    IsGroupInvertible Mᴴ ↔ IsGroupInvertible M := by
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨Xᴴ, isDrazinInverseOf_conjTranspose_iff.mp ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨Xᴴ, isDrazinInverseOf_conjTranspose_iff.mpr hX⟩⟩
  simpa only [conjTranspose_conjTranspose] using hX

/-- Over any star-semiring `R`, conjugate transposition preserves `drazinIndex`. -/
@[simp, grind =] theorem drazinIndex_conjTranspose (M : Matrix n n R) :
    drazinIndex Mᴴ = drazinIndex M := by
  by_cases hM : IsDrazinInvertible M
  · rcases hM.exists_isDrazinInverseOf_drazinIndex with ⟨X, hX⟩
    rcases (isDrazinInvertible_conjTranspose_iff.mpr hM).exists_isDrazinInverseOf_drazinIndex with
      ⟨Y, hY⟩
    refine le_antisymm (isDrazinInverseOf_conjTranspose_iff.mpr hX).drazinIndex_le ?_
    have hY' : IsDrazinInverseOf M Yᴴ (drazinIndex Mᴴ) :=
      isDrazinInverseOf_conjTranspose_iff.mp (by simpa only [conjTranspose_conjTranspose] using hY)
    exact hY'.drazinIndex_le
  · rw [drazinIndex_eq_zero_of_not_isDrazinInvertible
      (mt isDrazinInvertible_conjTranspose_iff.mp hM),
      drazinIndex_eq_zero_of_not_isDrazinInvertible hM]

/-- Over any star-semiring `R`, `drazinInverse Mᴴ = (drazinInverse M)ᴴ`. -/
@[simp, grind =] theorem drazinInverse_conjTranspose (M : Matrix n n R) :
    drazinInverse Mᴴ = (drazinInverse M)ᴴ := by
  by_cases hM : IsDrazinInvertible M
  · exact (isDrazinInverseOf_conjTranspose_iff.mpr
      hM.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible
      (mt isDrazinInvertible_conjTranspose_iff.mp hM),
      drazinInverse_eq_zero_of_not_isDrazinInvertible hM, conjTranspose_zero]

end ConjTransposeSymmetry

section ReindexSymmetry

variable {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Simultaneous row-column reindexing preserves and reflects `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_reindex_iff (e : m ≃ n) {M X : Matrix m m R} {k : ℕ} :
    IsDrazinInverseOf (M.reindex e e) (X.reindex e e) k ↔ IsDrazinInverseOf M X k :=
  isDrazinInverseOf_map_iff_of_injective (f := reindexRingEquiv R e)
    (reindexRingEquiv R e).injective

/-- Simultaneous row-column reindexing preserves and reflects `IsDrazinInvertible`. -/
theorem isDrazinInvertible_reindex_iff (e : m ≃ n) {M : Matrix m m R} :
    IsDrazinInvertible (M.reindex e e) ↔ IsDrazinInvertible M :=
  (reindexRingEquiv R e).isDrazinInvertible_iff

/-- Simultaneous row-column reindexing preserves and reflects `IsGroupInvertible`. -/
theorem isGroupInvertible_reindex_iff (e : m ≃ n) {M : Matrix m m R} :
    IsGroupInvertible (M.reindex e e) ↔ IsGroupInvertible M := by
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨X.reindex e.symm e.symm, ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨X.reindex e e, (isDrazinInverseOf_reindex_iff e).mpr hX⟩⟩
  refine (isDrazinInverseOf_reindex_iff e).mp ?_
  simpa only [reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using hX

/-- Simultaneous row-column equivalence preserves `drazinIndex`. -/
@[simp, grind =] theorem drazinIndex_submatrix (e : m ≃ n) (M : Matrix m m R) :
    drazinIndex (M.submatrix e.symm e.symm) = drazinIndex M :=
  (reindexRingEquiv R e).drazinIndex_apply M

/-- Simultaneous row-column reindexing preserves `drazinIndex`. -/
theorem drazinIndex_reindex (e : m ≃ n) (M : Matrix m m R) :
    drazinIndex (M.reindex e e) = drazinIndex M :=
  drazinIndex_submatrix e M

/-- Simultaneous row-column equivalence commutes with `drazinInverse`. -/
@[simp, grind =] theorem drazinInverse_submatrix (e : m ≃ n) (M : Matrix m m R) :
    drazinInverse (M.submatrix e.symm e.symm) = (drazinInverse M).submatrix e.symm e.symm :=
  ((reindexRingEquiv R e).map_drazinInverse M).symm

/-- Simultaneous row-column reindexing commutes with `drazinInverse`. -/
theorem drazinInverse_reindex (e : m ≃ n) (M : Matrix m m R) :
    drazinInverse (M.reindex e e) = (drazinInverse M).reindex e e :=
  drazinInverse_submatrix e M

end ReindexSymmetry

section DiagonalGroupInverse

variable {n K : Type*} [DivisionRing K] [Fintype n] [DecidableEq n]

/-- Over any division ring `K`, `diagonal (fun i ↦ (d i)⁻¹)` is a group inverse of
`diagonal d`. -/
theorem isDrazinInverseOf_one_diagonal (d : n → K) :
    IsDrazinInverseOf (diagonal d) (diagonal (fun i ↦ (d i)⁻¹)) 1 := by
  rw [isDrazinInverseOf_one_iff_mul_and_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hi : d i = 0
    · simp [hi]
    · simp [mul_inv_cancel₀ hi]
  · simp only [diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hi : d i = 0
    · simp [hi]
    · simp [inv_mul_cancel₀ hi]
  · simp only [diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hi : d i = 0
    · simp [hi]
    · rw [mul_inv_cancel₀ hi, inv_mul_cancel₀ hi]

/-- Over any division ring `K`, every diagonal matrix is group invertible. -/
theorem isGroupInvertible_diagonal (d : n → K) : IsGroupInvertible (diagonal d) :=
  ⟨diagonal (fun i ↦ (d i)⁻¹), isDrazinInverseOf_one_diagonal d⟩

/-- Over any division ring `K`, the Drazin inverse of `diagonal d` is
`diagonal (fun i ↦ (d i)⁻¹)`. -/
@[simp, grind =] theorem drazinInverse_diagonal (d : n → K) :
    drazinInverse (diagonal d) = diagonal (fun i ↦ (d i)⁻¹) :=
  (isDrazinInverseOf_one_diagonal d).eq_drazinInverse.symm

end DiagonalGroupInverse

/-! ### 2. Ben-Israel–Greville rank criterion over fields -/

section RankCriterion

variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma exists_sq_mul_eq_of_rank_eq_rank_sq {M : Matrix n n K}
    (hrank : M.rank = (M * M).rank) : ∃ Y : Matrix n n K, M = M ^ 2 * Y := by
  have hle : LinearMap.range (M * M).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range M.mulVecLin M.mulVecLin
  have hfin : Module.finrank K (LinearMap.range (M * M).mulVecLin) =
      Module.finrank K (LinearMap.range M.mulVecLin) := by
    rw [finrank_range_mulVecLin, finrank_range_mulVecLin, hrank]
  have hrange : LinearMap.range (M * M).mulVecLin = LinearMap.range M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  have hcol : ∀ j : n, ∃ u : n → K, (M * M) *ᵥ u = M *ᵥ Pi.single j 1 := by
    intro j
    have hj : M *ᵥ Pi.single j 1 ∈ LinearMap.range (M * M).mulVecLin := by
      rw [hrange]
      exact ⟨Pi.single j 1, rfl⟩
    exact hj
  choose u hu using hcol
  refine ⟨Matrix.of (fun i j ↦ u j i), ?_⟩
  ext i j
  have hcolj := congrFun (hu j) i
  rw [mulVec_single_one] at hcolj
  rw [sq]
  simpa [Matrix.mul_apply, mulVec, dotProduct] using hcolj.symm

/-- **Ben-Israel–Greville rank criterion**: over any field `K`, a square matrix `M` is group
invertible if and only if `M.rank = (M * M).rank`. -/
theorem isGroupInvertible_iff_rank_eq_rank_sq {M : Matrix n n K} :
    IsGroupInvertible M ↔ M.rank = (M * M).rank := by
  refine ⟨fun h ↦ ?_, fun hrank ↦ ?_⟩
  · rcases isGroupInvertible_iff_exists_mul_and_comm.mp h with ⟨X, hMXM, _, hcomm⟩
    have hM : M = (M * M) * X := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hMXM]
    refine le_antisymm ?_ (rank_mul_le_left M M)
    conv_lhs => rw [hM]
    exact rank_mul_le_left (M * M) X
  · obtain ⟨Y, hY⟩ := exists_sq_mul_eq_of_rank_eq_rank_sq hrank
    have hrankT : Mᵀ.rank = (Mᵀ * Mᵀ).rank := by
      rw [rank_transpose, ← transpose_mul, rank_transpose, hrank]
    obtain ⟨Z, hZ⟩ := exists_sq_mul_eq_of_rank_eq_rank_sq hrankT
    have hZ' : M = Zᵀ * M ^ 2 := by
      have ht := congrArg Matrix.transpose hZ
      simpa only [transpose_transpose, transpose_mul, transpose_pow] using ht
    exact isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mpr ⟨⟨Y, hY⟩, ⟨Zᵀ, hZ'⟩⟩

/-- Power-of-two variant of the Ben-Israel–Greville rank criterion:
`IsGroupInvertible M ↔ M.rank = (M ^ 2).rank`. -/
theorem isGroupInvertible_iff_rank_eq_rank_pow_two {M : Matrix n n K} :
    IsGroupInvertible M ↔ M.rank = (M ^ 2).rank := by
  rw [sq, isGroupInvertible_iff_rank_eq_rank_sq]

/-- For a group-invertible matrix `M` over a field `K`, `(M * M).rank = M.rank`. -/
theorem IsGroupInvertible.rank_mul_self {M : Matrix n n K} (hM : IsGroupInvertible M) :
    (M * M).rank = M.rank :=
  (isGroupInvertible_iff_rank_eq_rank_sq.mp hM).symm

/-- For a group-invertible matrix `M` over a field `K`, `(drazinInverse M).rank = M.rank`. -/
theorem IsGroupInvertible.rank_drazinInverse {M : Matrix n n K} (hM : IsGroupInvertible M) :
    (drazinInverse M).rank = M.rank :=
  (IsGroupInvertible.isReflexiveInverse_drazinInverse hM).rank_eq

end RankCriterion

/-! ### 3. Hermitian and positive-semidefinite specialization -/

section HermitianSemiring

variable {n R : Type*} [Semiring R] [StarRing R] [Fintype n] [DecidableEq n]

/-- Over any star-semiring `R`, the Drazin inverse of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.isHermitian_drazinInverse {M : Matrix n n R} (hM : M.IsHermitian) :
    (drazinInverse M).IsHermitian := by
  rw [IsHermitian, ← drazinInverse_conjTranspose, hM.eq]

end HermitianSemiring

section PosSemidefRing

variable {n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [Fintype n] [DecidableEq n]

/-- Over any star-ordered-compatible star-ring `R`, the Drazin inverse of a positive-semidefinite
matrix is positive semidefinite. -/
theorem PosSemidef.posSemidef_drazinInverse {M : Matrix n n R} (hM : M.PosSemidef) :
    (drazinInverse M).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same (drazinInverse M)
  rwa [hM.isHermitian.isHermitian_drazinInverse.eq, drazinInverse_mul_self] at h

end PosSemidefRing

section HermitianRCLike

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every Hermitian matrix `M` over an `RCLike` scalar field `𝕜` is group invertible. -/
theorem IsHermitian.isGroupInvertible {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    IsGroupInvertible M := by
  let e := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hM.eigenvectorUnitary
  let d : n → 𝕜 := RCLike.ofReal ∘ hM.eigenvalues
  have hD : IsGroupInvertible (diagonal d) := isGroupInvertible_diagonal d
  have hM' : M = e.toRingEquiv (diagonal d) := hM.spectral_theorem
  rw [hM']
  exact hD.map e.toRingEquiv

open scoped ComplexOrder in
/-- For every Hermitian matrix `M` over an `RCLike` scalar field `𝕜`, the group/Drazin inverse
coincides with the Moore–Penrose pseudoinverse `M.pinv`. -/
theorem IsHermitian.drazinInverse_eq_pinv {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    drazinInverse M = M.pinv := by
  let e := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hM.eigenvectorUnitary
  let d : n → 𝕜 := RCLike.ofReal ∘ hM.eigenvalues
  let D : Matrix n n 𝕜 := diagonal d
  let D' : Matrix n n 𝕜 := diagonal (fun i ↦ (d i)⁻¹)
  have hDD' : IsDrazinInverseOf D D' 1 := isDrazinInverseOf_one_diagonal d
  have hd_star : ∀ i, star (d i) = d i := fun i ↦ by
    simp [d, RCLike.star_def]
  have hMP_D : IsMoorePenroseInverse D D' := by
    obtain ⟨h1, h2, hcomm⟩ := isDrazinInverseOf_one_iff_mul_and_comm.mp hDD'
    have hHerm1 : (D * D').IsHermitian := by
      dsimp only [D, D']
      rw [diagonal_mul_diagonal]
      exact isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by
        simp [hd_star i])
    have hHerm2 : (D' * D).IsHermitian := by rwa [← hcomm]
    exact isMoorePenroseInverse_iff.mpr ⟨h1, h2, hHerm1, hHerm2⟩
  have hspec : M = e.toRingEquiv D := hM.spectral_theorem
  have hDraz : drazinInverse M = e D' := by
    calc drazinInverse M = drazinInverse (e.toRingEquiv D) := by rw [← hspec]
      _ = e.toRingEquiv (drazinInverse D) := (e.toRingEquiv.map_drazinInverse D).symm
      _ = e D' := by rw [drazinInverse_diagonal]; rfl
  have hMP_M : IsMoorePenroseInverse M (e D') := by
    rw [hM.spectral_theorem, isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change e D * e D' * e D = e D
      rw [← map_mul, ← map_mul, hMP_D.1]
    · change e D' * e D * e D' = e D'
      rw [← map_mul, ← map_mul, hMP_D.2.1]
    · change (e D * e D')ᴴ = e D * e D'
      rw [← map_mul, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hMP_D.2.2.1.eq]
    · change (e D' * e D)ᴴ = e D' * e D
      rw [← map_mul, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hMP_D.2.2.2.eq]
  exact hDraz.trans hMP_M.eq_pinv

/-- For a Hermitian matrix `M` over `RCLike 𝕜` and `x ∈ Set.range M.mulVec`,
`M *ᵥ (drazinInverse M *ᵥ x) = x`. -/
theorem IsHermitian.mulVec_drazinInverse_mulVec_of_mem_range {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) {x : n → 𝕜} (hx : x ∈ Set.range M.mulVec) :
    M *ᵥ (drazinInverse M *ᵥ x) = x :=
  IsGroupInvertible.mulVec_drazinInverse_mulVec_of_mem_range hM.isGroupInvertible hx

/-- For a Hermitian matrix `M` over `RCLike 𝕜`, `M *ᵥ (drazinInverse M *ᵥ x) = x` holds if and
only if `x ∈ Set.range M.mulVec`. -/
theorem IsHermitian.mulVec_drazinInverse_mulVec_eq_self_iff {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) {x : n → 𝕜} :
    M *ᵥ (drazinInverse M *ᵥ x) = x ↔ x ∈ Set.range M.mulVec := by
  rw [mulVec_mulVec]
  exact IsGroupInvertible.mul_drazinInverse_mulVec_eq_self_iff hM.isGroupInvertible

end HermitianRCLike

section PosSemidefReal

variable {n : Type*} [Fintype n]

/-- **Cauchy–Schwarz inequality for positive-semidefinite real matrices**:
`(y ⬝ᵥ (M *ᵥ z)) ^ 2 ≤ (y ⬝ᵥ (M *ᵥ y)) * (z ⬝ᵥ (M *ᵥ z))`. -/
theorem PosSemidef.cauchySchwarz_dotProduct_mulVec {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (y z : n → ℝ) :
    (y ⬝ᵥ (M *ᵥ z)) ^ 2 ≤ (y ⬝ᵥ (M *ᵥ y)) * (z ⬝ᵥ (M *ᵥ z)) := by
  set a := y ⬝ᵥ (M *ᵥ y)
  set b := z ⬝ᵥ (M *ᵥ z)
  set d := y ⬝ᵥ (M *ᵥ z)
  have hsym : z ⬝ᵥ (M *ᵥ y) = d := by
    simpa [star_trivial] using hM.isHermitian.star_dotProduct_mulVec_comm z y
  have hnonneg : 0 ≤ (b • y - d • z) ⬝ᵥ (M *ᵥ (b • y - d • z)) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (b • y - d • z)
  have hid : (b • y - d • z) ⬝ᵥ (M *ᵥ (b • y - d • z)) = b * (a * b - d ^ 2) := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, a, b, d, hsym]
    ring
  rw [hid] at hnonneg
  by_cases hb : b = 0
  · have hMz : M *ᵥ z = 0 := by
      rw [← hM.dotProduct_mulVec_zero_iff]
      simpa [star_trivial] using hb
    have hd0 : d = 0 := by simp [d, hMz]
    simp [hb, hd0]
  · have hbpos : 0 < b := lt_of_le_of_ne
      (by simpa [star_trivial] using hM.dotProduct_mulVec_nonneg z) (Ne.symm hb)
    have hsub : 0 ≤ a * b - d ^ 2 := nonneg_of_mul_nonneg_right hnonneg hbpos
    linarith

variable [DecidableEq n]

/-- Range absorption for a real positive-semidefinite matrix: if `x = M *ᵥ y`, then
`M *ᵥ (drazinInverse M *ᵥ x) = x`. -/
theorem PosSemidef.mulVec_drazinInverse_mulVec_of_mulVec_eq {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x y : n → ℝ} (hx : x = M *ᵥ y) :
    M *ᵥ (drazinInverse M *ᵥ x) = x :=
  hM.isHermitian.mulVec_drazinInverse_mulVec_of_mem_range ⟨y, hx.symm⟩

/-- For a real positive-semidefinite matrix `M` and `x = M *ᵥ y`,
`x ⬝ᵥ (drazinInverse M *ᵥ x) = y ⬝ᵥ (M *ᵥ y)`. -/
theorem PosSemidef.dotProduct_drazinInverse_mulVec_of_mulVec_eq {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x y : n → ℝ} (hx : x = M *ᵥ y) :
    x ⬝ᵥ (drazinInverse M *ᵥ x) = y ⬝ᵥ (M *ᵥ y) := by
  subst hx
  have hsym : Mᵀ = M := hM.isHermitian.isSymm
  have hmul : M * drazinInverse M * M = M :=
    IsGroupInvertible.mul_drazinInverse_mul hM.isHermitian.isGroupInvertible
  calc (M *ᵥ y) ⬝ᵥ (drazinInverse M *ᵥ (M *ᵥ y))
      = (y ᵥ* Mᵀ) ⬝ᵥ (drazinInverse M *ᵥ (M *ᵥ y)) := by rw [vecMul_transpose]
    _ = y ⬝ᵥ (Mᵀ *ᵥ (drazinInverse M *ᵥ (M *ᵥ y))) := (dotProduct_mulVec y Mᵀ _).symm
    _ = y ⬝ᵥ ((M * drazinInverse M * M) *ᵥ y) := by
        rw [hsym, mulVec_mulVec, mulVec_mulVec, hmul]
    _ = y ⬝ᵥ (M *ᵥ y) := by rw [hmul]

/-- For every real positive-semidefinite matrix `M` and vector `x`,
`0 ≤ x ⬝ᵥ (drazinInverse M *ᵥ x)`. -/
theorem PosSemidef.dotProduct_drazinInverse_mulVec_nonneg {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (drazinInverse M *ᵥ x) := by
  simpa [star_trivial] using hM.posSemidef_drazinInverse.dotProduct_mulVec_nonneg x

/-- For a real positive-semidefinite matrix `M`, if `x ∈ Set.range M.mulVec` and `x ≠ 0`, then
`0 < x ⬝ᵥ (drazinInverse M *ᵥ x)`. -/
theorem PosSemidef.dotProduct_drazinInverse_mulVec_pos_of_mem_range {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x : n → ℝ} (hx : x ∈ Set.range M.mulVec) (hx0 : x ≠ 0) :
    0 < x ⬝ᵥ (drazinInverse M *ᵥ x) := by
  refine lt_of_le_of_ne (hM.dotProduct_drazinInverse_mulVec_nonneg x) ?_
  intro hzero
  have hdx : drazinInverse M *ᵥ x = 0 := by
    rw [← hM.posSemidef_drazinInverse.dotProduct_mulVec_zero_iff]
    simpa [star_trivial] using hzero.symm
  have hx' := hM.isHermitian.mulVec_drazinInverse_mulVec_of_mem_range hx
  rw [hdx, mulVec_zero] at hx'
  exact hx0 hx'.symm

/-- **Rank-one PSD dominance**: for a real positive-semidefinite matrix `M` and
`x ∈ Set.range M.mulVec`, the matrix `(x ⬝ᵥ (drazinInverse M *ᵥ x)) • M - vecMulVec x x` is
positive semidefinite. -/
theorem PosSemidef.smul_sub_vecMulVec_of_mem_range {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {x : n → ℝ} (hx : x ∈ Set.range M.mulVec) :
    ((x ⬝ᵥ (drazinInverse M *ᵥ x)) • M - Matrix.vecMulVec x x).PosSemidef := by
  rcases hx with ⟨y, rfl⟩
  set c := (M *ᵥ y) ⬝ᵥ (drazinInverse M *ᵥ (M *ᵥ y))
  have hc : c = y ⬝ᵥ (M *ᵥ y) := hM.dotProduct_drazinInverse_mulVec_of_mulVec_eq rfl
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · have h1 : (c • M).IsHermitian :=
      (hM.smul (hM.dotProduct_drazinInverse_mulVec_nonneg (M *ᵥ y))).isHermitian
    have h2 : (Matrix.vecMulVec (M *ᵥ y) (M *ᵥ y)).IsHermitian := by
      simpa only [Pi.star_def, star_trivial] using
        (posSemidef_vecMulVec_self_star (M *ᵥ y)).isHermitian
    exact h1.sub h2
  · have hsym : (M *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (M *ᵥ z) := by
      rw [← star_trivial z, dotProduct_comm (M *ᵥ y)]
      have h := hM.isHermitian.star_dotProduct_mulVec_comm z y
      simpa [star_trivial, dotProduct_comm] using h
    have hcs := hM.cauchySchwarz_dotProduct_mulVec y z
    simp only [star_trivial, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, op_smul_eq_smul, hc]
    rw [hsym, dotProduct_comm z (M *ᵥ y), hsym, ← sq]
    exact sub_nonneg.mpr hcs

/-- **Rescaled all-ones PSD dominance**: for a real positive-semidefinite matrix `M` and a
nowhere-vanishing vector `x ∈ Set.range M.mulVec`, setting `D = diagonal (fun u ↦ (x u)⁻¹)`, the
matrix `(x ⬝ᵥ (drazinInverse M *ᵥ x)) • (D * M * D) - Matrix.of (fun _ _ ↦ (1 : ℝ))` is positive
semidefinite. -/
theorem PosSemidef.smul_diagonal_inv_mul_sub_ones_of_mem_range {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x : n → ℝ} (hx : x ∈ Set.range M.mulVec) (hx0 : ∀ u, x u ≠ 0) :
    let D : Matrix n n ℝ := Matrix.diagonal (fun u ↦ (x u)⁻¹)
    ((x ⬝ᵥ (drazinInverse M *ᵥ x)) • (D * M * D) - Matrix.of (fun _ _ ↦ (1 : ℝ))).PosSemidef := by
  intro D
  have hdom := (hM.smul_sub_vecMulVec_of_mem_range hx).mul_mul_conjTranspose_same D
  have hD : Dᴴ = D :=
    (isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)).eq
  have hones : D * Matrix.vecMulVec x x * D = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v
    simp only [D, Matrix.mul_apply, diagonal_apply, vecMulVec_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq',
      of_apply]
    rw [mul_comm (x u) (x v), ← mul_assoc, mul_assoc ((x u)⁻¹) (x v) (x u), mul_comm (x v) (x u),
      ← mul_assoc, inv_mul_cancel₀ (hx0 u), one_mul, mul_inv_cancel₀ (hx0 v)]
  simpa only [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, hones] using hdom

end PosSemidefReal

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

private lemma finTwoProj_mul_self {R : Type*} [Semiring R] :
    Matrix.of ![![(1 : R), 0], ![0, 0]] * Matrix.of ![![(1 : R), 0], ![0, 0]] =
      Matrix.of ![![(1 : R), 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoNilpotent_mul_self {R : Type*} [Semiring R] :
    Matrix.of ![![(0 : R), 1], ![0, 0]] * Matrix.of ![![(0 : R), 1], ![0, 0]] = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoProj_rank {K : Type*} [Field K] :
    (Matrix.of ![![(1 : K), 0], ![0, 0]]).rank = 1 := by
  let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 0], ![0, 0]]
  have hrange : LinearMap.range P.mulVecLin =
      Submodule.span K ({Pi.single 0 (1 : K)} : Set (Fin 2 → K)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hv : P *ᵥ v = v 0 • Pi.single 0 (1 : K) := by
        ext i
        fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
      rw [mulVecLin_apply, hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single 0 1, ?_⟩
      ext i
      fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  rw [← finrank_range_mulVecLin, hrange, finrank_span_singleton]
  intro h
  exact one_ne_zero (α := K) (by simpa using congrFun h 0)

private lemma finTwoNilpotent_rank {K : Type*} [Field K] :
    (Matrix.of ![![(0 : K), 1], ![0, 0]]).rank = 1 := by
  let N : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1], ![0, 0]]
  have hrange : LinearMap.range N.mulVecLin =
      Submodule.span K ({Pi.single 0 (1 : K)} : Set (Fin 2 → K)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hv : N *ᵥ v = v 1 • Pi.single 0 (1 : K) := by
        ext i
        fin_cases i <;> simp [N, mulVec, dotProduct, Fin.sum_univ_two]
      rw [mulVecLin_apply, hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single 1 1, ?_⟩
      ext i
      fin_cases i <;> simp [N, mulVec, dotProduct, Fin.sum_univ_two]
  rw [← finrank_range_mulVecLin, hrange, finrank_span_singleton]
  intro h
  exact one_ne_zero (α := K) (by simpa using congrFun h 0)

/-- Over any field `K`, the singular `2 × 2` symmetric projection `P = diag(1, 0)` is group
invertible, satisfies `P.rank = 1` and `(P * P).rank = 1`, and equals its own Drazin inverse
`drazinInverse P = P`. -/
theorem isGroupInvertible_fin_two_proj {K : Type*} [Field K] :
    let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 0], ![0, 0]]
    IsGroupInvertible P ∧ P.rank = 1 ∧ (P * P).rank = 1 ∧ drazinInverse P = P := by
  intro P
  have hidem : IsIdempotentElem P := finTwoProj_mul_self
  have hr : P.rank = 1 := finTwoProj_rank
  refine ⟨hidem.isGroupInvertible, hr, ?_, hidem.drazinInverse_eq_self⟩
  rw [hidem.eq, hr]

/-- Over any field `K`, the `2 × 2` nilpotent Jordan block `N = Matrix.of ![![0, 1], ![0, 0]]`
is not group invertible, satisfies `N.rank = 1 ≠ 0 = (N * N).rank`, and has `drazinInverse N = 0`.
-/
theorem not_isGroupInvertible_fin_two_nilpotent {K : Type*} [Field K] :
    let N : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1], ![0, 0]]
    ¬ IsGroupInvertible N ∧ N.rank = 1 ∧ (N * N).rank = 0 ∧ drazinInverse N = 0 := by
  intro N
  have hsq : N * N = 0 := finTwoNilpotent_mul_self
  have hr : N.rank = 1 := finTwoNilpotent_rank
  have hsq_rank : (N * N).rank = 0 := by simp [hsq]
  have hnot : ¬ IsGroupInvertible N := by
    rw [isGroupInvertible_iff_rank_eq_rank_sq, hr, hsq_rank]
    omega
  have hnil : IsNilpotent N := ⟨2, by rw [sq, hsq]⟩
  exact ⟨hnot, hr, hsq_rank, drazinInverse_of_isNilpotent hnil⟩

/-- Over any field `K`, there exist `2 × 2` matrices exhibiting both a singular group-invertible
matrix and a non-group-invertible matrix. -/
theorem exists_isGroupInvertible_and_not_isGroupInvertible_fin_two {K : Type*} [Field K] :
    (∃ P : Matrix (Fin 2) (Fin 2) K, IsGroupInvertible P ∧ ¬ IsUnit P) ∧
      (∃ N : Matrix (Fin 2) (Fin 2) K, ¬ IsGroupInvertible N) := by
  refine ⟨⟨Matrix.of ![![1, 0], ![0, 0]], isGroupInvertible_fin_two_proj.1, fun hu ↦ ?_⟩,
    ⟨Matrix.of ![![0, 1], ![0, 0]], not_isGroupInvertible_fin_two_nilpotent.1⟩⟩
  have hdet : (Matrix.of ![![(1 : K), 0], ![0, 0]]).det = 0 := by
    simp [Matrix.det_fin_two]
  exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero hdet

end Witnesses

end Matrix
