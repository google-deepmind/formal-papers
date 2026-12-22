module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Linear Programming Normal Equations and Dense-Column Fill-In

This module develops row/column support counts and interior-point normal-equations fill-in
infrastructure (`namespace Matrix`), built on `Matrix.sparsityPattern`, `Matrix.nnz`, and
`Matrix.colSparsity` from `PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces`:

1. **Row/column supports and double counting (`namespace Matrix`)**: row/column supports and
   nonzero counts (`Matrix.colSupport`, `Matrix.rowSupport`, `Matrix.colNnz`, `Matrix.rowNnz`),
   double-counting identities, and heavy-tail density bounds.
2. **Interior-point normal-equations matrix and dense-column fill-in (`namespace Matrix`)**: the
   normal-equations matrix `Matrix.normalMatrix A d = A * Matrix.diagonal d * Aᵀ`, algebraic and
   symmetry properties, and the dense-column clique fill-in theorem
   `(A.colNnz j₀) ^ 2 ≤ (A.normalMatrix d).nnz` when `d > 0` and `A ≥ 0`.

## Main definitions

- `Matrix.colSupport`, `Matrix.rowSupport`, `Matrix.colNnz`, `Matrix.rowNnz`, `Matrix.normalMatrix`.

## Main results

- `Matrix.sum_rowNnz_eq_nnz`, `Matrix.sum_colNnz_eq_nnz`, `Matrix.sum_rowNnz_eq_sum_colNnz`,
  `Matrix.card_mul_le_nnz_of_rowNnz`, `Matrix.card_mul_le_nnz_of_colNnz`.
- `Matrix.isSymm_normalMatrix`, `Matrix.normalMatrix_pos_of_mem_colSupport`,
  `Matrix.colSupport_prod_subset_sparsityPattern_normalMatrix`,
  `Matrix.sparsityPattern_normalMatrix_eq_iUnion`, `Matrix.colNnz_sq_le_nnz_normalMatrix`,
  `Matrix.nnz_normalMatrix_eq_card_sq_of_forall_ne_zero`,
  `Matrix.exists_normalMatrix_full_clique_fill_in_fin_two`,
  `Matrix.exists_normalMatrix_cancellation_lt_colNnz_sq_fin_two`.

## References

- Stephen J. Wright, *Primal-Dual Interior-Point Methods*, Society for Industrial and Applied
  Mathematics, 1997, DOI `10.1137/1.9781611971453`.
- Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*, 2nd edition, Springer, 2006,
  DOI `10.1007/978-0-387-40065-5`.
-/

public section

namespace Matrix

/-! ### 1. Row and column supports, nonzero counts, and double counting -/

section RowColSupport
variable {m n R : Type*}

section Zero
variable [Zero R]

/-- The `j`-th column support `{i | A i j ≠ 0}` of `A : Matrix m n R`, defined via
`Matrix.colSparsity` applied to `A.sparsityPattern`. -/
@[expose] def colSupport (A : Matrix m n R) (j : n) : Set m :=
  Matrix.colSparsity A.sparsityPattern j

theorem colSupport_def (A : Matrix m n R) (j : n) :
    A.colSupport j = Matrix.colSparsity A.sparsityPattern j := rfl

@[simp, grind =] theorem mem_colSupport_iff {A : Matrix m n R} {j : n} {i : m} :
    i ∈ A.colSupport j ↔ A i j ≠ 0 := Iff.rfl

@[simp, grind =] theorem colSupport_zero (j : n) :
    (0 : Matrix m n R).colSupport j = ∅ := by ext i; simp

/-- The `i`-th row support `{j | A i j ≠ 0}` of a matrix `A : Matrix m n R`. -/
@[expose] def rowSupport (A : Matrix m n R) (i : m) : Set n :=
  {j | A i j ≠ 0}

theorem rowSupport_def (A : Matrix m n R) (i : m) :
    A.rowSupport i = {j : n | A i j ≠ 0} := rfl

@[simp, grind =] theorem mem_rowSupport_iff {A : Matrix m n R} {i : m} {j : n} :
    j ∈ A.rowSupport i ↔ A i j ≠ 0 := Iff.rfl

@[simp, grind =] theorem rowSupport_zero (i : m) :
    (0 : Matrix m n R).rowSupport i = ∅ := by ext j; simp

@[simp, grind =] theorem colSupport_transpose (A : Matrix m n R) (i : m) :
    Aᵀ.colSupport i = A.rowSupport i := rfl

@[simp, grind =] theorem rowSupport_transpose (A : Matrix m n R) (j : n) :
    Aᵀ.rowSupport j = A.colSupport j := rfl

/-- The number of nonzero entries in column `j` of `A` (equal to `0` if infinite). -/
@[expose] noncomputable def colNnz (A : Matrix m n R) (j : n) : ℕ :=
  (A.colSupport j).ncard

theorem colNnz_def (A : Matrix m n R) (j : n) :
    A.colNnz j = (A.colSupport j).ncard := rfl

@[simp, grind =] theorem colNnz_zero (j : n) :
    (0 : Matrix m n R).colNnz j = 0 := by simp [colNnz_def]

/-- The number of nonzero entries in column `j` of `A` is at most `Fintype.card m`. -/
theorem colNnz_le_card [Fintype m] (A : Matrix m n R) (j : n) :
    A.colNnz j ≤ Fintype.card m := by
  rw [colNnz_def, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card (A.colSupport j)

@[simp, grind =] theorem colNnz_eq_zero_iff [Finite m] {A : Matrix m n R} {j : n} :
    A.colNnz j = 0 ↔ ∀ i, A i j = 0 := by
  rw [colNnz_def, Set.ncard_eq_zero (Set.toFinite _)]
  exact ⟨fun h i ↦ by_contra fun hij ↦ (h ▸ hij : i ∈ (∅ : Set m)),
    fun h ↦ by ext i; simp [h i]⟩

/-- If every entry in column `j` of `A` is nonzero, then `A.colNnz j = Fintype.card m`. -/
theorem colNnz_eq_card_of_forall_ne_zero [Fintype m] {A : Matrix m n R} {j : n}
    (hcol : ∀ i, A i j ≠ 0) : A.colNnz j = Fintype.card m := by
  have hEq : A.colSupport j = Set.univ := by ext i; simp [hcol i]
  rw [colNnz_def, hEq, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- The number of nonzero entries in row `i` of `A` (equal to `0` if infinite). -/
@[expose] noncomputable def rowNnz (A : Matrix m n R) (i : m) : ℕ :=
  (A.rowSupport i).ncard

theorem rowNnz_def (A : Matrix m n R) (i : m) :
    A.rowNnz i = (A.rowSupport i).ncard := rfl

@[simp, grind =] theorem rowNnz_zero (i : m) :
    (0 : Matrix m n R).rowNnz i = 0 := by simp [rowNnz_def]

/-- The number of nonzero entries in row `i` of `A` is at most `Fintype.card n`. -/
theorem rowNnz_le_card [Fintype n] (A : Matrix m n R) (i : m) :
    A.rowNnz i ≤ Fintype.card n := by
  rw [rowNnz_def, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card (A.rowSupport i)

@[simp, grind =] theorem rowNnz_eq_zero_iff [Finite n] {A : Matrix m n R} {i : m} :
    A.rowNnz i = 0 ↔ ∀ j, A i j = 0 := by
  rw [rowNnz_def, Set.ncard_eq_zero (Set.toFinite _)]
  exact ⟨fun h j ↦ by_contra fun hij ↦ (h ▸ hij : j ∈ (∅ : Set n)),
    fun h ↦ by ext j; simp [h j]⟩

@[simp, grind =] theorem colNnz_transpose (A : Matrix m n R) (i : m) :
    Aᵀ.colNnz i = A.rowNnz i := rfl

@[simp, grind =] theorem rowNnz_transpose (A : Matrix m n R) (j : n) :
    Aᵀ.rowNnz j = A.colNnz j := rfl

private theorem ncard_eq_sum_ite {α : Type*} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
    s.ncard = ∑ x : α, if x ∈ s then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card' s, Finset.sum_boole, Nat.cast_id]
  congr 1; ext x; simp

/-- Double counting by rows: the sum of all row nonzero counts equals `A.nnz`. -/
theorem sum_rowNnz_eq_nnz [Fintype m] [Finite n] (A : Matrix m n R) :
    ∑ i, A.rowNnz i = A.nnz := by
  classical
  let _ := Fintype.ofFinite n
  simp_rw [rowNnz_def, nnz_def, ncard_eq_sum_ite, mem_rowSupport_iff, mem_sparsityPattern_iff]
  rw [Fintype.sum_prod_type]

/-- Double counting by columns: the sum of all column nonzero counts equals `A.nnz`. -/
theorem sum_colNnz_eq_nnz [Finite m] [Fintype n] (A : Matrix m n R) :
    ∑ j, A.colNnz j = A.nnz := by
  simpa only [rowNnz_transpose, nnz_transpose] using sum_rowNnz_eq_nnz Aᵀ

/-- Row-column double counting identity: `∑ i, A.rowNnz i = ∑ j, A.colNnz j`. -/
theorem sum_rowNnz_eq_sum_colNnz [Fintype m] [Fintype n] (A : Matrix m n R) :
    ∑ i, A.rowNnz i = ∑ j, A.colNnz j :=
  (sum_rowNnz_eq_nnz A).trans (sum_colNnz_eq_nnz A).symm

/-- Heavy-tail row density bound: if every row in `S` has at least `d` nonzero entries, then
`S.card * d ≤ A.nnz`. -/
theorem card_mul_le_nnz_of_rowNnz [Finite m] [Finite n] (A : Matrix m n R)
    {S : Finset m} {d : ℕ} (hS : ∀ i ∈ S, d ≤ A.rowNnz i) :
    S.card * d ≤ A.nnz := by
  let _ := Fintype.ofFinite m
  calc
    S.card * d = ∑ _i ∈ S, d := by simp
    _ ≤ ∑ i ∈ S, A.rowNnz i := Finset.sum_le_sum hS
    _ ≤ ∑ i, A.rowNnz i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = A.nnz := sum_rowNnz_eq_nnz A

/-- Heavy-tail column density bound: if every column in `T` has at least `d` nonzero entries,
then `T.card * d ≤ A.nnz`. -/
theorem card_mul_le_nnz_of_colNnz [Finite m] [Finite n] (A : Matrix m n R)
    {T : Finset n} {d : ℕ} (hT : ∀ j ∈ T, d ≤ A.colNnz j) :
    T.card * d ≤ A.nnz := by
  simpa only [rowNnz_transpose, nnz_transpose] using
    card_mul_le_nnz_of_rowNnz Aᵀ (S := T) (d := d) (by simpa only [rowNnz_transpose] using hT)

end Zero

section AddGroup
variable [AddGroup R]

@[simp, grind =] theorem colSupport_neg (A : Matrix m n R) (j : n) :
    (-A).colSupport j = A.colSupport j := by ext i; simp

@[simp, grind =] theorem rowSupport_neg (A : Matrix m n R) (i : m) :
    (-A).rowSupport i = A.rowSupport i := by ext j; simp

@[simp, grind =] theorem colNnz_neg (A : Matrix m n R) (j : n) :
    (-A).colNnz j = A.colNnz j := by simp [colNnz_def]

@[simp, grind =] theorem rowNnz_neg (A : Matrix m n R) (i : m) :
    (-A).rowNnz i = A.rowNnz i := by simp [rowNnz_def]

end AddGroup

end RowColSupport

/-! ### 2. Interior-point normal-equations matrix and dense-column clique fill-in -/

section NormalMatrix
variable {m n R : Type*}

section CommSemiring
variable [Fintype n] [DecidableEq n] [CommSemiring R]

/-- The interior-point normal-equations matrix `A * diagonal d * Aᵀ` associated to a constraint
matrix `A : Matrix m n R` and diagonal scaling weights `d : n → R`. -/
@[expose] def normalMatrix (A : Matrix m n R) (d : n → R) : Matrix m m R :=
  A * Matrix.diagonal d * Aᵀ

theorem normalMatrix_def (A : Matrix m n R) (d : n → R) :
    A.normalMatrix d = A * Matrix.diagonal d * Aᵀ := rfl

@[simp, grind =] theorem normalMatrix_apply (A : Matrix m n R) (d : n → R) (i i' : m) :
    A.normalMatrix d i i' = ∑ j, A i j * d j * A i' j := by
  rw [normalMatrix_def, Matrix.mul_apply]; simp [Matrix.mul_diagonal]

@[simp, grind =] theorem normalMatrix_zero_left (d : n → R) :
    (0 : Matrix m n R).normalMatrix d = 0 := by simp [normalMatrix_def]

@[simp, grind =] theorem normalMatrix_zero_right (A : Matrix m n R) :
    A.normalMatrix 0 = 0 := by ext i i'; simp

/-- The normal-equations matrix `A.normalMatrix d` is symmetric. -/
theorem isSymm_normalMatrix (A : Matrix m n R) (d : n → R) : (A.normalMatrix d).IsSymm := by
  ext i i'
  simp only [transpose_apply, normalMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Additivity of `normalMatrix` in the diagonal weight vector `d`. -/
theorem normalMatrix_add_right (A : Matrix m n R) (d₁ d₂ : n → R) :
    A.normalMatrix (d₁ + d₂) = A.normalMatrix d₁ + A.normalMatrix d₂ := by
  ext i i'
  simp only [normalMatrix_apply, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Homogeneity of `normalMatrix` in the diagonal weight vector `d`. -/
theorem normalMatrix_smul_right (A : Matrix m n R) (c : R) (d : n → R) :
    A.normalMatrix (c • d) = c • A.normalMatrix d := by
  ext i i'
  simp only [normalMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end CommSemiring

section StrictOrderedRing
variable [Fintype n] [DecidableEq n] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over a strictly ordered commutative ring, every diagonal entry of `A.normalMatrix d` is
nonnegative whenever `d ≥ 0`. -/
theorem normalMatrix_diag_nonneg {A : Matrix m n R} {d : n → R} (hd : ∀ j, 0 ≤ d j) (i : m) :
    0 ≤ A.normalMatrix d i i := by
  rw [normalMatrix_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  calc
    0 ≤ d j * (A i j * A i j) := mul_nonneg (hd j) (mul_self_nonneg (A i j))
    _ = A i j * d j * A i j := by ring

/-- Dense-column entry positivity: if `d > 0`, `A ≥ 0`, and both rows `i, i'` lie in the support
of column `j₀`, then `(A.normalMatrix d) i i' > 0`. -/
theorem normalMatrix_pos_of_mem_colSupport {A : Matrix m n R} {d : n → R} {j₀ : n} {i i' : m}
    (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c)
    (hi : i ∈ A.colSupport j₀) (hi' : i' ∈ A.colSupport j₀) :
    0 < A.normalMatrix d i i' := by
  rw [normalMatrix_apply]
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg (hA i j) (hd j).le) (hA i' j))
    ⟨j₀, Finset.mem_univ j₀, ?_⟩
  exact mul_pos (mul_pos (lt_of_le_of_ne (hA i j₀) (Ne.symm hi)) (hd j₀))
    (lt_of_le_of_ne (hA i' j₀) (Ne.symm hi'))

/-- Dense-column clique inclusion: under `d > 0` and `A ≥ 0`, column `j₀` generates a complete
clique `A.colSupport j₀ ×ˢ A.colSupport j₀` inside `(A.normalMatrix d).sparsityPattern`. -/
theorem colSupport_prod_subset_sparsityPattern_normalMatrix {A : Matrix m n R} {d : n → R}
    {j₀ : n} (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) :
    A.colSupport j₀ ×ˢ A.colSupport j₀ ⊆ (A.normalMatrix d).sparsityPattern :=
  fun _ ⟨hi, hi'⟩ ↦ ne_of_gt (normalMatrix_pos_of_mem_colSupport hd hA hi hi')

/-- Exact support characterization of `A.normalMatrix d` under `d > 0` and `A ≥ 0`: the support
of `A * diagonal d * Aᵀ` is the union of column cliques `A.colSupport j ×ˢ A.colSupport j`. -/
theorem sparsityPattern_normalMatrix_eq_iUnion {A : Matrix m n R} {d : n → R}
    (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) :
    (A.normalMatrix d).sparsityPattern = ⋃ j, A.colSupport j ×ˢ A.colSupport j := by
  refine Set.Subset.antisymm ?_
    (Set.iUnion_subset fun j ↦ colSupport_prod_subset_sparsityPattern_normalMatrix hd hA)
  rintro ⟨i, i'⟩ hne
  rw [mem_sparsityPattern_iff, normalMatrix_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact Set.mem_iUnion.mpr ⟨j, fun h0 ↦ hj (by simp [h0]), fun h0 ↦ hj (by simp [h0])⟩

/-- Dense-column quadratic fill-in lower bound: under `d > 0` and `A ≥ 0`, any column `j₀`
contributes at least `(A.colNnz j₀) ^ 2` nonzero entries to `A.normalMatrix d`. -/
theorem colNnz_sq_le_nnz_normalMatrix [Finite m] {A : Matrix m n R} {d : n → R} {j₀ : n}
    (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) :
    (A.colNnz j₀) ^ 2 ≤ (A.normalMatrix d).nnz := by
  rw [sq, colNnz_def, ← Set.ncard_prod, nnz_def]
  exact Set.ncard_le_ncard
    (colSupport_prod_subset_sparsityPattern_normalMatrix hd hA) (Set.toFinite _)

/-- Full fill-in corollary: under `d > 0` and `A ≥ 0`, a single completely dense column `j₀`
forces `A.normalMatrix d` to have all `Fintype.card m ^ 2` entries nonzero. -/
theorem nnz_normalMatrix_eq_card_sq_of_forall_ne_zero [Fintype m] {A : Matrix m n R} {d : n → R}
    {j₀ : n} (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) (hcol : ∀ i, A i j₀ ≠ 0) :
    (A.normalMatrix d).nnz = Fintype.card m ^ 2 := by
  refine le_antisymm (by rw [sq]; exact (A.normalMatrix d).nnz_le_card_mul) ?_
  rw [← colNnz_eq_card_of_forall_ne_zero hcol]
  exact colNnz_sq_le_nnz_normalMatrix hd hA

end StrictOrderedRing

/-- Non-vacuity witness on `Fin 2`: a single dense column in a `2 × 2` nonnegative matrix has
`colNnz 0 = 2` while its normal-equations matrix is completely dense with `nnz = 4`. -/
theorem exists_normalMatrix_full_clique_fill_in_fin_two (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (d : Fin 2 → R),
      (∀ j, 0 < d j) ∧ (∀ i j, 0 ≤ A i j) ∧
      A.colNnz 0 = 2 ∧ (A.normalMatrix d).nnz = 4 := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun _ j ↦ if j = 0 then (1 : R) else 0
  let d : Fin 2 → R := fun _ ↦ (1 : R)
  have hA : ∀ i j, 0 ≤ A i j := fun _ j ↦ by by_cases hj : j = 0 <;> simp [A, hj]
  have hcol : ∀ i, A i 0 ≠ 0 := fun _ ↦ by simp [A]
  refine ⟨A, d, fun _ ↦ zero_lt_one, hA, ?_, ?_⟩
  · simpa using colNnz_eq_card_of_forall_ne_zero hcol
  · simpa using nnz_normalMatrix_eq_card_sq_of_forall_ne_zero (d := d)
      (fun _ ↦ zero_lt_one) hA hcol

/-- Sharpness witness on `Fin 2`: dropping `∀ i j, 0 ≤ A i j` allows exact off-diagonal
cancellation in `A.normalMatrix d`, yielding `(A.normalMatrix d).nnz < (A.colNnz 0) ^ 2` even
when `d > 0` and column `0` is completely nonzero. -/
theorem exists_normalMatrix_cancellation_lt_colNnz_sq_fin_two (R : Type*) [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (d : Fin 2 → R),
      (∀ j, 0 < d j) ∧ A.colNnz 0 = 2 ∧ (A.normalMatrix d).nnz < (A.colNnz 0) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : R) else 1
  let d : Fin 2 → R := fun _ ↦ 1
  have hcol : A.colNnz 0 = 2 := by
    simpa using colNnz_eq_card_of_forall_ne_zero (A := A) (j := 0) (fun _ ↦ by simp [A])
  have h01 : A.normalMatrix d 0 1 = 0 := by simp [A, d, normalMatrix_apply, Fin.sum_univ_two]
  have h10 : A.normalMatrix d 1 0 = 0 := by simp [A, d, normalMatrix_apply, Fin.sum_univ_two]
  have hsub : (A.normalMatrix d).sparsityPattern ⊆ {(0, 0), (1, 1)} := by
    rintro ⟨i, i'⟩ hne
    fin_cases i <;> fin_cases i' <;> simp_all
  have hnnz : (A.normalMatrix d).nnz ≤ 2 := by
    rw [nnz_def]
    calc
      (A.normalMatrix d).sparsityPattern.ncard
          ≤ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({(1, 1)} : Set (Fin 2 × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by simp
  refine ⟨A, d, fun _ ↦ zero_lt_one, hcol, ?_⟩
  rw [hcol]; omega

end NormalMatrix

end Matrix
