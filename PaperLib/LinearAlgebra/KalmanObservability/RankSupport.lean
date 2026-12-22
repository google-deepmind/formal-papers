module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Nonzero-Column Support, Full-Rank Factorizations, and Covector Rank Separators

This module develops column-support rank bounds, full-rank factorization complements, and
left-nullspace covector rank separators for finite-column matrices. It builds directly on the rank
and exact-factorization theory in `Mathlib.LinearAlgebra.Matrix.Rank` and
`TauCeti.LinearAlgebra.Matrix.Rank` without duplicating their declarations.

## Main declarations

- `Matrix.nonzeroColFinset`: the finset of column indices of a matrix having at least one nonzero
  entry, together with its membership, cardinality, block-concatenation, reindexing, and
  multiplication API.
- `Matrix.rank_le_card_of_support_col_subset` and `Matrix.rank_le_card_nonzeroColFinset`: over a
  commutative semiring with the strong rank condition, the rank of a matrix is bounded above by
  the number of its nonzero columns.
- `Matrix.nonzeroColFinset_eq_univ_of_rank_eq_card`,
  `Matrix.card_nonzeroColFinset_eq_of_rank_eq_card`, and `Matrix.exists_ne_zero_of_rank_eq_card`:
  a full-column-rank matrix has no zero columns.
- `Matrix.rank_fromCols_zero_left` and `Matrix.card_nonzeroColFinset_fromCols_zero_left`:
  prepending a zero column block preserves both rank and nonzero-column count.
- `Matrix.rank_right_factor_eq`, `Matrix.surjective_mulVec_right_factor_eq`,
  `Matrix.ker_mulVecLin_right_factor_eq`, and `Matrix.exists_full_rank_factorization`: full-rank
  factorization properties complementing `Matrix.exists_eq_mul_fin_rank` and
  `Matrix.rank_left_factor_eq` over a field.
- `Matrix.exists_vecMul_eq_zero_and_vecMul_ne_zero_of_rank_lt` and
  `Matrix.exists_mulVec_eq_zero_and_mulVec_ne_zero_of_rank_lt`: strict rank inequality between
  matrices with a shared row (resp. column) index type yields a nonzero separating covector
  (resp. vector) annihilated by the lower-rank matrix but not by the higher-rank matrix.
- `Matrix.exists_rank_lt_card_nonzeroColFinset_rat`,
  `Matrix.exists_rank_eq_card_nonzeroColFinset_rat`,
  `Matrix.exists_partial_nonzeroColFinset_rat`, and
  `Matrix.exists_covector_rank_separator_witness_rat`: concrete `2 × 2` witnesses over `ℚ`.
-/

@[expose] public section

namespace Matrix

/-! ### Nonzero-column support -/

section NonzeroColSupport

variable {m n R : Type*} [Fintype n] [Zero R]

/-- The finset of column indices of a matrix `A` that have at least one nonzero entry. -/
noncomputable def nonzeroColFinset (A : Matrix m n R) : Finset n :=
  (Set.toFinite {j : n | ∃ i, A i j ≠ 0}).toFinset

/-- Definitional characterization of `Matrix.nonzeroColFinset`. -/
theorem nonzeroColFinset_def (A : Matrix m n R) :
    A.nonzeroColFinset = (Set.toFinite {j : n | ∃ i, A i j ≠ 0}).toFinset :=
  rfl

/-- A column index belongs to `A.nonzeroColFinset` if and only if some entry in that column is
nonzero. -/
@[simp]
theorem mem_nonzeroColFinset_iff (A : Matrix m n R) (j : n) :
    j ∈ A.nonzeroColFinset ↔ ∃ i, A i j ≠ 0 := by
  simp [nonzeroColFinset_def]

/-- A column index belongs to `A.nonzeroColFinset` if and only if the corresponding column vector
is nonzero. -/
theorem mem_nonzeroColFinset_iff_col_ne_zero (A : Matrix m n R) (j : n) :
    j ∈ A.nonzeroColFinset ↔ A.col j ≠ 0 := by
  rw [mem_nonzeroColFinset_iff, ne_eq, funext_iff]
  push Not
  rfl

/-- As a set, `A.nonzeroColFinset` is the function support of the column family `A.col`. -/
@[simp, norm_cast]
theorem coe_nonzeroColFinset (A : Matrix m n R) :
    (A.nonzeroColFinset : Set n) = Function.support A.col := by
  ext j
  simp only [Finset.mem_coe, mem_nonzeroColFinset_iff_col_ne_zero, Function.mem_support]

/-- When column nonvanishing is decidable, `A.nonzeroColFinset` equals the filtered universe. -/
theorem nonzeroColFinset_eq_filter (A : Matrix m n R)
    [DecidablePred fun j : n ↦ ∃ i : m, A i j ≠ 0] :
    A.nonzeroColFinset = Finset.univ.filter fun j ↦ ∃ i, A i j ≠ 0 := by
  ext j
  simp

/-- The zero matrix has empty nonzero-column support. -/
@[simp]
theorem nonzeroColFinset_zero : (0 : Matrix m n R).nonzeroColFinset = ∅ := by
  ext j
  simp

/-- A matrix has empty nonzero-column support if and only if it is the zero matrix. -/
theorem nonzeroColFinset_eq_empty_iff (A : Matrix m n R) :
    A.nonzeroColFinset = ∅ ↔ A = 0 := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_nonzeroColFinset_iff, not_exists, not_not,
    ← Matrix.ext_iff, Matrix.zero_apply]
  exact forall_comm

/-- Every column index belongs to `A.nonzeroColFinset` if and only if every column has a nonzero
entry. -/
theorem nonzeroColFinset_eq_univ_iff (A : Matrix m n R) :
    A.nonzeroColFinset = Finset.univ ↔ ∀ j, ∃ i, A i j ≠ 0 := by
  simp [Finset.eq_univ_iff_forall]

/-- The number of nonzero columns of `A` is at most the total number of columns. -/
theorem card_nonzeroColFinset_le (A : Matrix m n R) :
    A.nonzeroColFinset.card ≤ Fintype.card n :=
  Finset.card_le_univ _

/-- Over a type with `1 ≠ 0`, every column of the identity matrix is nonzero. -/
@[simp]
theorem nonzeroColFinset_one [DecidableEq n] [One R] [NeZero (1 : R)] :
    (1 : Matrix n n R).nonzeroColFinset = Finset.univ := by
  ext j
  simp only [mem_nonzeroColFinset_iff, Finset.mem_univ, iff_true]
  exact ⟨j, by simp [NeZero.ne (1 : R)]⟩

/-- Horizontal block concatenation has nonzero-column support equal to the disjoint sum of the
nonzero-column supports of its blocks. -/
theorem nonzeroColFinset_fromCols {p : Type*} [Fintype p] (A : Matrix m p R) (B : Matrix m n R) :
    (Matrix.fromCols A B).nonzeroColFinset = A.nonzeroColFinset.disjSum B.nonzeroColFinset := by
  ext (j | j) <;> simp

/-- The number of nonzero columns of a horizontal block concatenation is the sum of the nonzero
column counts of its blocks. -/
theorem card_nonzeroColFinset_fromCols {p : Type*} [Fintype p] (A : Matrix m p R)
    (B : Matrix m n R) :
    (Matrix.fromCols A B).nonzeroColFinset.card =
      A.nonzeroColFinset.card + B.nonzeroColFinset.card := by
  rw [nonzeroColFinset_fromCols, Finset.card_disjSum]

/-- Prepending a zero column block does not change the number of nonzero columns. -/
theorem card_nonzeroColFinset_fromCols_zero_left {p : Type*} [Fintype p] (V : Matrix m n R) :
    (Matrix.fromCols (0 : Matrix m p R) V).nonzeroColFinset.card = V.nonzeroColFinset.card := by
  rw [card_nonzeroColFinset_fromCols, nonzeroColFinset_zero, Finset.card_empty, zero_add]

/-- Appending a zero column block does not change the number of nonzero columns. -/
theorem card_nonzeroColFinset_fromCols_zero_right {p : Type*} [Fintype p] (V : Matrix m n R) :
    (Matrix.fromCols V (0 : Matrix m p R)).nonzeroColFinset.card = V.nonzeroColFinset.card := by
  rw [card_nonzeroColFinset_fromCols, nonzeroColFinset_zero, Finset.card_empty, add_zero]

/-- Reindexing rows and columns by equivalences maps the nonzero-column support accordingly. -/
theorem nonzeroColFinset_submatrix_equiv {m₀ n₀ : Type*} [Fintype n₀] (A : Matrix m n R)
    (em : m₀ ≃ m) (en : n₀ ≃ n) :
    (A.submatrix em en).nonzeroColFinset = A.nonzeroColFinset.map en.symm.toEmbedding := by
  ext j
  simp only [mem_nonzeroColFinset_iff, submatrix_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨en j, ⟨em i, hi⟩, en.symm_apply_apply j⟩
  · rintro ⟨j', ⟨i', hi'⟩, rfl⟩
    exact ⟨em.symm i', by simpa using hi'⟩

/-- Reindexing rows and columns by equivalences preserves the number of nonzero columns. -/
theorem card_nonzeroColFinset_submatrix_equiv {m₀ n₀ : Type*} [Fintype n₀] (A : Matrix m n R)
    (em : m₀ ≃ m) (en : n₀ ≃ n) :
    (A.submatrix em en).nonzeroColFinset.card = A.nonzeroColFinset.card := by
  rw [nonzeroColFinset_submatrix_equiv, Finset.card_map]

end NonzeroColSupport

section NonzeroColSupportAlgebra

/-- Negating a matrix over an additive group preserves its nonzero-column support. -/
@[simp]
theorem nonzeroColFinset_neg {m n R : Type*} [Fintype n] [AddGroup R] (A : Matrix m n R) :
    (-A).nonzeroColFinset = A.nonzeroColFinset := by
  ext j
  simp

/-- Left multiplication cannot create nonzero columns outside the nonzero-column support of the
right factor. -/
theorem nonzeroColFinset_mul_subset {m k n R : Type*} [Fintype k] [Fintype n]
    [NonUnitalNonAssocSemiring R] (A : Matrix m k R) (B : Matrix k n R) :
    (A * B).nonzeroColFinset ⊆ B.nonzeroColFinset := by
  intro j hj
  rw [mem_nonzeroColFinset_iff] at hj ⊢
  obtain ⟨i, hi⟩ := hj
  rw [Matrix.mul_apply] at hi
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨l, right_ne_zero_of_mul hl⟩

end NonzeroColSupportAlgebra

/-! ### Nonzero-column rank bounds -/

section RankFromCols

variable {m p n R : Type*} [CommSemiring R] [Fintype p] [Fintype n]

/-- Prepending a zero column block does not change the column space of a matrix. -/
theorem range_mulVecLin_fromCols_zero_left (V : Matrix m n R) :
    LinearMap.range (Matrix.fromCols (0 : Matrix m p R) V).mulVecLin =
      LinearMap.range V.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ Sum.inr, ?_⟩
    simp
  · rintro ⟨v, rfl⟩
    refine ⟨Sum.elim 0 v, ?_⟩
    simp

/-- Appending a zero column block does not change the column space of a matrix. -/
theorem range_mulVecLin_fromCols_zero_right (V : Matrix m n R) :
    LinearMap.range (Matrix.fromCols V (0 : Matrix m p R)).mulVecLin =
      LinearMap.range V.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ Sum.inl, ?_⟩
    simp
  · rintro ⟨v, rfl⟩
    refine ⟨Sum.elim v 0, ?_⟩
    simp

end RankFromCols

/-- Prepending a zero column block does not change the rank of a matrix. -/
theorem rank_fromCols_zero_left {m p n R : Type*} [Semiring R] (V : Matrix m n R) :
    (Matrix.fromCols (0 : Matrix m p R) V).rank = V.rank := by
  rw [← finrank_span_range_col, ← finrank_span_range_col]
  refine congrArg (fun S : Submodule R (m → R) ↦ Module.finrank R S) ?_
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨j | j, rfl⟩
    · have h0 : (Matrix.fromCols (0 : Matrix m p R) V).col (Sum.inl j) = 0 := by ext i; simp
      rw [h0]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨j, by ext i; simp⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨Sum.inr j, by ext i; simp⟩

/-- Appending a zero column block does not change the rank of a matrix. -/
theorem rank_fromCols_zero_right {m p n R : Type*} [Semiring R] (V : Matrix m n R) :
    (Matrix.fromCols V (0 : Matrix m p R)).rank = V.rank := by
  rw [← finrank_span_range_col, ← finrank_span_range_col]
  refine congrArg (fun S : Submodule R (m → R) ↦ Module.finrank R S) ?_
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨j | j, rfl⟩
    · exact Submodule.subset_span ⟨j, by ext i; simp⟩
    · have h0 : (Matrix.fromCols V (0 : Matrix m p R)).col (Sum.inr j) = 0 := by ext i; simp
      rw [h0]
      exact Submodule.zero_mem _
  · rintro _ ⟨j, rfl⟩
    exact ⟨Sum.inl j, by ext i; simp⟩

/-- The rank of a matrix is at most the cardinality of any finset containing all its nonzero
column indices. -/
theorem rank_le_card_of_support_col_subset {m n R : Type*} [CommSemiring R] [StrongRankCondition R]
    [Finite n] (A : Matrix m n R) (s : Finset n)
    (hs : ∀ j, (∃ i, A i j ≠ 0) → j ∈ s) : A.rank ≤ s.card := by
  classical
  let C : Matrix {j // j ∈ s} n R := Matrix.of fun a j ↦ if (a : n) = j then 1 else 0
  have hC : A.submatrix id Subtype.val * C = A := by
    ext i j
    simp only [C, Matrix.mul_apply, submatrix_apply, id_eq, of_apply]
    by_cases hj : j ∈ s
    · rw [Fintype.sum_eq_single (⟨j, hj⟩ : {x // x ∈ s})
        (fun a ha ↦ by
          rw [ite_eq_right fun he ↦ ha (Subtype.ext he), mul_zero]),
        ite_eq_left rfl, mul_one]
    · have hzero : A i j = 0 := by
        by_contra hne
        exact hj (hs j ⟨i, hne⟩)
      rw [hzero, Finset.sum_eq_zero]
      intro a _
      rw [ite_eq_right fun he : (a : n) = j ↦ hj (he ▸ a.property), mul_zero]
  calc A.rank = (A.submatrix id Subtype.val * C).rank := by rw [hC]
    _ ≤ (A.submatrix id Subtype.val).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card {j // j ∈ s} := rank_le_card_width _
    _ = s.card := Fintype.card_coe s

section RankSupportBounds

variable {m n R : Type*} [CommSemiring R] [StrongRankCondition R] [Fintype n]

/-- The rank of a matrix is at most the number of its nonzero columns. -/
theorem rank_le_card_nonzeroColFinset (A : Matrix m n R) :
    A.rank ≤ A.nonzeroColFinset.card :=
  A.rank_le_card_of_support_col_subset A.nonzeroColFinset fun j hj ↦
    (mem_nonzeroColFinset_iff A j).2 hj

/-- A matrix with full column rank has as many nonzero columns as total columns. -/
theorem card_nonzeroColFinset_eq_of_rank_eq_card (A : Matrix m n R)
    (h : A.rank = Fintype.card n) : A.nonzeroColFinset.card = Fintype.card n :=
  le_antisymm A.card_nonzeroColFinset_le (h ▸ A.rank_le_card_nonzeroColFinset)

/-- Every column of a full-column-rank matrix belongs to its nonzero-column support. -/
theorem nonzeroColFinset_eq_univ_of_rank_eq_card (A : Matrix m n R)
    (h : A.rank = Fintype.card n) : A.nonzeroColFinset = Finset.univ :=
  Finset.eq_univ_of_card _ (A.card_nonzeroColFinset_eq_of_rank_eq_card h)

/-- Every column of a full-column-rank matrix has at least one nonzero entry. -/
theorem exists_ne_zero_of_rank_eq_card (A : Matrix m n R) (h : A.rank = Fintype.card n) (j : n) :
    ∃ i, A i j ≠ 0 :=
  (mem_nonzeroColFinset_iff A j).1 <| by
    rw [A.nonzeroColFinset_eq_univ_of_rank_eq_card h]
    exact Finset.mem_univ j

end RankSupportBounds

/-- A matrix whose matrix-vector multiplication is injective has every column nonzero. -/
theorem card_nonzeroColFinset_eq_of_mulVec_injective {m n R : Type*} [CommSemiring R]
    [OrzechProperty R] [Nontrivial R] [Fintype n] (A : Matrix m n R)
    (h : Function.Injective A.mulVec) : A.nonzeroColFinset.card = Fintype.card n :=
  A.card_nonzeroColFinset_eq_of_rank_eq_card ((rank_eq_card_iff_mulVec_injective A).2 h)

/-! ### Full-rank factorization complements -/

section FullRankFactorization

/-- If `M = L * C` has rank equal to the inner dimension `|ι|`, then the right factor `C` has full
row rank `|ι|`. This complements `Matrix.rank_left_factor_eq` in the same generality. -/
theorem rank_right_factor_eq {R m n ι : Type*} [CommSemiring R] [StrongRankCondition R]
    [Finite n] [Fintype ι] {M : Matrix m n R} {L : Matrix m ι R} {C : Matrix ι n R}
    (hM : M.rank = Fintype.card ι) (h : M = L * C) : C.rank = Fintype.card ι := by
  refine le_antisymm C.rank_le_card_height ?_
  calc Fintype.card ι = M.rank := hM.symm
    _ = (L * C).rank := by rw [h]
    _ ≤ C.rank := rank_mul_le_right L C

/-- In an exact-rank factorization `M = L * C` over a field, matrix-vector multiplication by the
left factor `L` is injective. -/
theorem injective_mulVec_left_factor_eq {K m n ι : Type*} [Field K] [Finite n] [Fintype ι]
    {M : Matrix m n K} {L : Matrix m ι K} {C : Matrix ι n K}
    (hM : M.rank = Fintype.card ι) (h : M = L * C) : Function.Injective L.mulVec :=
  (rank_eq_card_iff_mulVec_injective L).1 (rank_left_factor_eq hM h)

/-- In an exact-rank factorization `M = L * C` over a field, matrix-vector multiplication by the
right factor `C` is surjective. -/
theorem surjective_mulVec_right_factor_eq {K m n ι : Type*} [Field K] [Fintype n] [Fintype ι]
    {M : Matrix m n K} {L : Matrix m ι K} {C : Matrix ι n K}
    (hM : M.rank = Fintype.card ι) (h : M = L * C) : Function.Surjective C.mulVec :=
  mulVec_surjective_iff_rank_eq_card.2 (rank_right_factor_eq hM h)

/-- In an exact-rank factorization `M = L * C` over a field, the right factor `C` has the same
right nullspace as `M`. -/
theorem ker_mulVecLin_right_factor_eq {K m n ι : Type*} [Field K] [Fintype n] [Fintype ι]
    {M : Matrix m n K} {L : Matrix m ι K} {C : Matrix ι n K}
    (hM : M.rank = Fintype.card ι) (h : M = L * C) :
    LinearMap.ker C.mulVecLin = LinearMap.ker M.mulVecLin := by
  have hL : Function.Injective L.mulVec := injective_mulVec_left_factor_eq hM h
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, h, ← mulVec_mulVec]
  constructor
  · intro hv
    rw [hv, mulVec_zero]
  · intro hv
    exact hL (by simpa using hv)

/-- Every finite-column matrix `A` over a field admits a full-rank factorization `A = V * W`
through `Fin A.rank` such that `V` has full column rank `A.rank` (hence injective `mulVec` and
`A.rank` nonzero columns) and `W` has full row rank `A.rank` (hence surjective `mulVec`). -/
theorem exists_full_rank_factorization {K m n : Type*} [Field K] [Fintype n] (A : Matrix m n K) :
    ∃ (V : Matrix m (Fin A.rank) K) (W : Matrix (Fin A.rank) n K),
      A = V * W ∧ V.rank = A.rank ∧ W.rank = A.rank ∧
      Function.Injective V.mulVec ∧ Function.Surjective W.mulVec ∧
      V.nonzeroColFinset.card = A.rank := by
  obtain ⟨V, W, hVW⟩ := A.exists_eq_mul_fin_rank
  have hcard : A.rank = Fintype.card (Fin A.rank) := (Fintype.card_fin A.rank).symm
  have hV : V.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq hcard hVW
  have hW : W.rank = Fintype.card (Fin A.rank) := rank_right_factor_eq hcard hVW
  have hVinj : Function.Injective V.mulVec := injective_mulVec_left_factor_eq hcard hVW
  have hWsurj : Function.Surjective W.mulVec := surjective_mulVec_right_factor_eq hcard hVW
  have hVsupp : V.nonzeroColFinset.card = Fintype.card (Fin A.rank) :=
    V.card_nonzeroColFinset_eq_of_rank_eq_card hV
  rw [Fintype.card_fin] at hV hW hVsupp
  exact ⟨V, W, hVW, hV, hW, hVinj, hWsurj, hVsupp⟩

end FullRankFactorization

/-! ### Left-nullspace covector rank separator -/

section CovectorRankSeparator

variable {K : Type*} [Field K]

/-- Rank-nullity identity for the left nullspace (`ker vecMulLinear`) of a matrix over a field. -/
theorem rank_add_finrank_ker_vecMulLinear {m n : Type*} [Fintype m] [Finite n]
    (G : Matrix m n K) :
    G.rank + Module.finrank K (LinearMap.ker G.vecMulLinear) = Fintype.card m := by
  have h := LinearMap.finrank_range_add_finrank_ker Gᵀ.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, rank_transpose, Module.finrank_fintype_fun_eq_card,
    mulVecLin_transpose] at h
  exact h

/-- The dimension of the left nullspace of a matrix over a field equals the number of rows minus
its rank. -/
theorem finrank_ker_vecMulLinear_eq {m n : Type*} [Fintype m] [Finite n] (G : Matrix m n K) :
    Module.finrank K (LinearMap.ker G.vecMulLinear) = Fintype.card m - G.rank := by
  have h := rank_add_finrank_ker_vecMulLinear G
  omega

/-- If the left nullspace of `G₂` is contained in the left nullspace of `G₁`, then
`G₁.rank ≤ G₂.rank`. -/
theorem rank_le_of_ker_vecMulLinear_le {m n p : Type*} [Fintype m] [Finite n] [Finite p]
    {G₁ : Matrix m n K} {G₂ : Matrix m p K}
    (h : LinearMap.ker G₂.vecMulLinear ≤ LinearMap.ker G₁.vecMulLinear) :
    G₁.rank ≤ G₂.rank := by
  have h1 := rank_add_finrank_ker_vecMulLinear G₁
  have h2 := rank_add_finrank_ker_vecMulLinear G₂
  have hle := Submodule.finrank_mono h
  omega

/-- **Left-nullspace covector rank separator.** If two matrices `G₁` and `G₂` over a field share
the same finite row index type and satisfy `G₁.rank < G₂.rank`, then there exists a nonzero row
vector `w` annihilated by `G₁` (`w ᵥ* G₁ = 0`) such that `w ᵥ* G₂ ≠ 0`. -/
theorem exists_vecMul_eq_zero_and_vecMul_ne_zero_of_rank_lt {m n p : Type*}
    [Fintype m] [Finite n] [Finite p] {G₁ : Matrix m n K} {G₂ : Matrix m p K}
    (hrank : G₁.rank < G₂.rank) :
    ∃ w : m → K, w ≠ 0 ∧ w ᵥ* G₁ = 0 ∧ w ᵥ* G₂ ≠ 0 := by
  have hnotle : ¬ LinearMap.ker G₁.vecMulLinear ≤ LinearMap.ker G₂.vecMulLinear := by
    intro hle
    exact hrank.not_ge (rank_le_of_ker_vecMulLinear_le hle)
  obtain ⟨w, hw₁, hw₂⟩ := not_le_iff_exists_mem_notMem.1 hnotle
  rw [LinearMap.mem_ker, vecMulLinear_apply] at hw₁ hw₂
  refine ⟨w, ?_, hw₁, hw₂⟩
  intro hw0
  exact hw₂ (by rw [hw0, zero_vecMul])

/-- **Right-nullspace vector rank separator.** If two matrices `G₁` and `G₂` over a field share
the same finite column index type and satisfy `G₁.rank < G₂.rank`, then there exists a nonzero
column vector `v` annihilated by `G₁` (`G₁ *ᵥ v = 0`) such that `G₂ *ᵥ v ≠ 0`. -/
theorem exists_mulVec_eq_zero_and_mulVec_ne_zero_of_rank_lt {m n p : Type*} [Fintype p]
    {G₁ : Matrix m p K} {G₂ : Matrix n p K} (hrank : G₁.rank < G₂.rank) :
    ∃ v : p → K, v ≠ 0 ∧ G₁ *ᵥ v = 0 ∧ G₂ *ᵥ v ≠ 0 := by
  have hnotle : ¬ LinearMap.ker G₁.mulVecLin ≤ LinearMap.ker G₂.mulVecLin := by
    intro hle
    have h1 := LinearMap.finrank_range_add_finrank_ker G₁.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker G₂.mulVecLin
    have hmono := Submodule.finrank_mono hle
    rw [Matrix.finrank_range_mulVecLin] at h1 h2
    omega
  obtain ⟨v, hv₁, hv₂⟩ := not_le_iff_exists_mem_notMem.1 hnotle
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv₁ hv₂
  refine ⟨v, ?_, hv₁, hv₂⟩
  intro hv0
  exact hv₂ (by rw [hv0, mulVec_zero])

end CovectorRankSeparator

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem rank_pos_of_mulVec_ne_zero {K m n : Type*} [Field K] [Fintype n]
    {A : Matrix m n K} {v : n → K} (hv : A *ᵥ v ≠ 0) : 0 < A.rank := by
  rw [← Matrix.finrank_range_mulVecLin]
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨A *ᵥ v, ⟨v, rfl⟩⟩, ?_⟩
  intro hzero
  exact hv (congr_arg Subtype.val hzero)

private theorem rank_allOnes_fin2_rat :
    (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℚ)).rank = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
  have hA : A = Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℚ)) (fun _ : Fin 2 ↦ (1 : ℚ)) := by
    ext i j
    simp [A, Matrix.vecMulVec_apply]
  have hle : A.rank ≤ 1 := by
    rw [hA]
    exact rank_vecMulVec_le _ _
  have hpos : 0 < A.rank := by
    refine rank_pos_of_mulVec_ne_zero (v := fun _ ↦ (1 : ℚ)) fun hzero ↦ ?_
    have h0 := congr_fun hzero 0
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  exact le_antisymm hle hpos

/-- Strict inequality witness for `Matrix.rank_le_card_nonzeroColFinset`: the `2 × 2` all-ones
matrix over `ℚ` has rank `1` and `2` nonzero columns. -/
theorem exists_rank_lt_card_nonzeroColFinset_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      A.rank = 1 ∧ A.nonzeroColFinset.card = 2 ∧ A.rank < A.nonzeroColFinset.card := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
  have hsupp : A.nonzeroColFinset = Finset.univ := by
    ext j
    simp only [mem_nonzeroColFinset_iff, Finset.mem_univ, iff_true]
    exact ⟨0, by simp [A]⟩
  have hcard : A.nonzeroColFinset.card = 2 := by
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
  have hrank : A.rank = 1 := rank_allOnes_fin2_rat
  exact ⟨A, hrank, hcard, by omega⟩

/-- Sharpness witness for `Matrix.rank_le_card_nonzeroColFinset`: the `2 × 2` identity matrix over
`ℚ` attains equality `rank = nonzeroColFinset.card = 2`. -/
theorem exists_rank_eq_card_nonzeroColFinset_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A.rank = 2 ∧ A.nonzeroColFinset.card = 2 := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ), ?_, ?_⟩
  · simp
  · rw [nonzeroColFinset_one, Finset.card_univ, Fintype.card_fin]

/-- Partial-support witness on `Fin 2` over `ℚ`: a nonzero `2 × 2` matrix with exactly one nonzero
column and rank `1`. -/
theorem exists_partial_nonzeroColFinset_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ A.nonzeroColFinset ≠ Finset.univ ∧ A.rank = 1 ∧ A.nonzeroColFinset.card = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hsupp : A.nonzeroColFinset = {0} := by
    ext j
    fin_cases j <;> simp [A]
  have hcard : A.nonzeroColFinset.card = 1 := by
    rw [hsupp, Finset.card_singleton]
  have hne : A ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [A] at h00
  have hnotuniv : A.nonzeroColFinset ≠ Finset.univ := by
    rw [hsupp]
    intro h
    have hmem : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by
      rw [h]
      exact Finset.mem_univ 1
    simp at hmem
  have hle : A.rank ≤ 1 := by
    simpa [hcard] using A.rank_le_card_nonzeroColFinset
  have hpos : 0 < A.rank := by
    refine rank_pos_of_mulVec_ne_zero (v := fun _ ↦ (1 : ℚ)) fun hzero ↦ ?_
    have h0 := congr_fun hzero 0
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  exact ⟨A, hne, hnotuniv, by omega, hcard⟩

/-- Concrete `2 × 2` witness over `ℚ` for
`Matrix.exists_vecMul_eq_zero_and_vecMul_ne_zero_of_rank_lt`: the all-ones matrix has rank `1`,
the identity matrix has rank `2`, and the covector `(1, -1)` lies in the left nullspace of the
first matrix but not the second. -/
theorem exists_covector_rank_separator_witness_rat :
    ∃ (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → ℚ),
      G₁.rank < G₂.rank ∧ w ≠ 0 ∧ w ᵥ* G₁ = 0 ∧ w ᵥ* G₂ ≠ 0 := by
  let G₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
  let G₂ : Matrix (Fin 2) (Fin 2) ℚ := 1
  let w : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else -1
  have hrank : G₁.rank < G₂.rank := by
    have h1 : G₁.rank = 1 := rank_allOnes_fin2_rat
    have h2 : G₂.rank = 2 := by simp [G₂]
    omega
  have hw0 : w ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [w] at h0
  have hw1 : w ᵥ* G₁ = 0 := by
    ext j
    simp [w, G₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hw2 : w ᵥ* G₂ ≠ 0 := by
    simpa [G₂] using hw0
  exact ⟨G₁, G₂, w, hrank, hw0, hw1, hw2⟩

end Witnesses

end Matrix
