module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.HardThreshold
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Matrix Sparsity Patterns, Standard Matrix Subspaces, and Coordinate Projections

This module develops coordinate sparsity patterns on `m × n`, matrix sparsity patterns
(`Matrix.sparsityPattern`, distinct from TauCeti's real `0–1` indicator matrix
`Matrix.supportPattern`) and nonzero counts (`nnz`), columnwise and global standard matrix
subspaces (`sparsitySubmodule`), coordinatewise sparsity projections and block-triangular
splittings (using `Set.diagonal` from Mathlib and `Matrix.blockDiagonalPart` from
`TauCeti.LinearAlgebra.Matrix.Triangular`), linear equivalences and dimensions (`Module.finrank`),
and nonsingular standard subspaces inside `namespace Matrix`.

## Main declarations

- **Sparsity patterns & support**: `Matrix.upperTriangularSparsity`,
  `Matrix.lowerTriangularSparsity`, `Matrix.strictUpperTriangularSparsity`,
  `Matrix.strictLowerTriangularSparsity`, `Matrix.blockDiagSparsity`,
  `Matrix.blockUpperTriangularSparsity`, `Matrix.blockLowerTriangularSparsity`,
  `Matrix.strictBlockUpperTriangularSparsity`, `Matrix.strictBlockLowerTriangularSparsity`,
  `Matrix.sparsityPattern`, `Matrix.mem_sparsityPattern_iff_supportPattern_apply_eq_one`,
  `Matrix.nnz`.
- **Column sparsity & standard matrix subspaces**: `Matrix.colSparsity`,
  `Matrix.colSparsitySubmodule`, `Matrix.sparsitySubmodule`, `Matrix.sparsitySubmodule_mono`,
  `Matrix.mem_sparsitySubmodule_iff_sparsityPattern_subset`,
  `Matrix.mem_sparsitySubmodule_iff_forall_col`, `Matrix.single_mem_sparsitySubmodule_of_mem`,
  `Matrix.sparsitySubmodule_eq_span_single`,
  `Matrix.one_mem_sparsitySubmodule_of_diagonal_subset`,
  `Matrix.mul_diagonal_mem_sparsitySubmodule`, `Matrix.diagonal_mul_mem_sparsitySubmodule`,
  `Matrix.transpose_mem_sparsitySubmodule_lowerTriangular_of_upper`,
  `Matrix.conjTranspose_mem_sparsitySubmodule_lowerTriangular_of_upper`,
  `Matrix.mem_sparsitySubmodule_upperTriangular_iff`,
  `Matrix.mem_sparsitySubmodule_lowerTriangular_iff`,
  `Matrix.mem_sparsitySubmodule_blockUpperTriangular_iff`,
  `Matrix.mem_sparsitySubmodule_diagonal_iff_isDiag`.
- **Coordinate projections & block splittings**: `Matrix.sparsityProj`,
  `Matrix.sparsityComplProj`, `Matrix.sparsityProj_mem_sparsitySubmodule`,
  `Matrix.sparsityProj_eq_self_iff`, `Matrix.sparsityProj_idem`,
  `Matrix.sparsityComplProj_idem`, `Matrix.sparsityProj_add_sparsityComplProj`,
  `Matrix.sub_sparsityProj_eq_sparsityComplProj`, `Matrix.sparsityProj_mul_diagonal`,
  `Matrix.sparsityComplProj_mul_diagonal`, `Matrix.sparsityProj_diagonal_eq_diagonal`,
  `Matrix.sparsityProjLinearMap`, `Matrix.sparsityComplProjLinearMap`, `Matrix.blockLowerPart`,
  `Matrix.blockUpperPart`, `Matrix.blockLowerPart_add_blockDiagonalPart_add_blockUpperPart`.
- **Linear equivalence, dimension, and nonsingular standard subspaces**:
  `Matrix.sparsitySubmoduleEquivPi`, `Matrix.finrank_sparsitySubmodule`,
  `Matrix.finrank_sparsitySubmodule_diagonal`, `Matrix.IsNonsingularStandardSubspace`,
  `Matrix.isNonsingularStandardSubspace_of_diagonal_subset`,
  `Matrix.isNonsingularStandardSubspace_mono`,
  `Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_upperTriangular`,
  `Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_lowerTriangular`,
  `Matrix.isUnit_sparsityProj_diagonal_iff`,
  `Matrix.exists_isNonsingularStandardSubspace_fin_two`,
  `Matrix.exists_not_isNonsingularStandardSubspace_fin_two`,
  `Matrix.mul_diagonal_mul_mul_diagonal_inv`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Canonical sparsity patterns, coordinate support patterns, and nonzero counts -/

section SparsityPatterns
variable {n β : Type*}

/-- The upper-triangular sparsity pattern `{(i, j) | i ≤ j}` on a preordered index type `n`. -/
def upperTriangularSparsity (n : Type*) [Preorder n] : Set (n × n) := {p | p.1 ≤ p.2}

theorem upperTriangularSparsity_def (n : Type*) [Preorder n] :
    upperTriangularSparsity n = {p : n × n | p.1 ≤ p.2} := rfl

@[simp, grind =] theorem mem_upperTriangularSparsity_iff [Preorder n] {p : n × n} :
    p ∈ upperTriangularSparsity n ↔ p.1 ≤ p.2 := Iff.rfl

/-- The lower-triangular sparsity pattern `{(i, j) | j ≤ i}` on a preordered index type `n`. -/
def lowerTriangularSparsity (n : Type*) [Preorder n] : Set (n × n) := {p | p.2 ≤ p.1}

theorem lowerTriangularSparsity_def (n : Type*) [Preorder n] :
    lowerTriangularSparsity n = {p : n × n | p.2 ≤ p.1} := rfl

@[simp, grind =] theorem mem_lowerTriangularSparsity_iff [Preorder n] {p : n × n} :
    p ∈ lowerTriangularSparsity n ↔ p.2 ≤ p.1 := Iff.rfl

/-- The strictly upper-triangular sparsity pattern `{(i, j) | i < j}` on `n × n`. -/
def strictUpperTriangularSparsity (n : Type*) [Preorder n] : Set (n × n) := {p | p.1 < p.2}

theorem strictUpperTriangularSparsity_def (n : Type*) [Preorder n] :
    strictUpperTriangularSparsity n = {p : n × n | p.1 < p.2} := rfl

@[simp, grind =] theorem mem_strictUpperTriangularSparsity_iff [Preorder n] {p : n × n} :
    p ∈ strictUpperTriangularSparsity n ↔ p.1 < p.2 := Iff.rfl

/-- The strictly lower-triangular sparsity pattern `{(i, j) | j < i}` on `n × n`. -/
def strictLowerTriangularSparsity (n : Type*) [Preorder n] : Set (n × n) := {p | p.2 < p.1}

theorem strictLowerTriangularSparsity_def (n : Type*) [Preorder n] :
    strictLowerTriangularSparsity n = {p : n × n | p.2 < p.1} := rfl

@[simp, grind =] theorem mem_strictLowerTriangularSparsity_iff [Preorder n] {p : n × n} :
    p ∈ strictLowerTriangularSparsity n ↔ p.2 < p.1 := Iff.rfl

/-- The block-diagonal sparsity pattern `{(i, j) | b i = b j}` induced by `b : n → β`. -/
def blockDiagSparsity (b : n → β) : Set (n × n) := {p | b p.1 = b p.2}

theorem blockDiagSparsity_def (b : n → β) :
    blockDiagSparsity b = {p : n × n | b p.1 = b p.2} := rfl

@[simp, grind =] theorem mem_blockDiagSparsity_iff {b : n → β} {p : n × n} :
    p ∈ blockDiagSparsity b ↔ b p.1 = b p.2 := Iff.rfl

section BlockPreorder
variable [Preorder β]

/-- The block-upper-triangular sparsity pattern `{(i, j) | b i ≤ b j}` induced by `b : n → β`. -/
def blockUpperTriangularSparsity (b : n → β) : Set (n × n) := {p | b p.1 ≤ b p.2}

theorem blockUpperTriangularSparsity_def (b : n → β) :
    blockUpperTriangularSparsity b = {p : n × n | b p.1 ≤ b p.2} := rfl

@[simp, grind =] theorem mem_blockUpperTriangularSparsity_iff {b : n → β} {p : n × n} :
    p ∈ blockUpperTriangularSparsity b ↔ b p.1 ≤ b p.2 := Iff.rfl

/-- The block-lower-triangular sparsity pattern `{(i, j) | b j ≤ b i}` induced by `b : n → β`. -/
def blockLowerTriangularSparsity (b : n → β) : Set (n × n) := {p | b p.2 ≤ b p.1}

theorem blockLowerTriangularSparsity_def (b : n → β) :
    blockLowerTriangularSparsity b = {p : n × n | b p.2 ≤ b p.1} := rfl

@[simp, grind =] theorem mem_blockLowerTriangularSparsity_iff {b : n → β} {p : n × n} :
    p ∈ blockLowerTriangularSparsity b ↔ b p.2 ≤ b p.1 := Iff.rfl

/-- The strictly block-upper-triangular sparsity pattern `{(i, j) | b i < b j}`. -/
def strictBlockUpperTriangularSparsity (b : n → β) : Set (n × n) := {p | b p.1 < b p.2}

theorem strictBlockUpperTriangularSparsity_def (b : n → β) :
    strictBlockUpperTriangularSparsity b = {p : n × n | b p.1 < b p.2} := rfl

@[simp, grind =] theorem mem_strictBlockUpperTriangularSparsity_iff {b : n → β} {p : n × n} :
    p ∈ strictBlockUpperTriangularSparsity b ↔ b p.1 < b p.2 := Iff.rfl

/-- The strictly block-lower-triangular sparsity pattern `{(i, j) | b j < b i}`. -/
def strictBlockLowerTriangularSparsity (b : n → β) : Set (n × n) := {p | b p.2 < b p.1}

theorem strictBlockLowerTriangularSparsity_def (b : n → β) :
    strictBlockLowerTriangularSparsity b = {p : n × n | b p.2 < b p.1} := rfl

@[simp, grind =] theorem mem_strictBlockLowerTriangularSparsity_iff {b : n → β} {p : n × n} :
    p ∈ strictBlockLowerTriangularSparsity b ↔ b p.2 < b p.1 := Iff.rfl

end BlockPreorder
end SparsityPatterns

section SparsityPatternAndNnz
variable {m n R : Type*}

/-- The coordinate sparsity pattern `{(i, j) | A i j ≠ 0}` of a matrix `A : Matrix m n R`,
as a subset of `m × n` (distinct from TauCeti's noncomputable real `0–1` indicator matrix
`Matrix.supportPattern A : Matrix m n ℝ`). -/
def sparsityPattern [Zero R] (A : Matrix m n R) : Set (m × n) := {p | A p.1 p.2 ≠ 0}

theorem sparsityPattern_def [Zero R] (A : Matrix m n R) :
    A.sparsityPattern = {p : m × n | A p.1 p.2 ≠ 0} := rfl

@[simp, grind =] theorem mem_sparsityPattern_iff [Zero R] {A : Matrix m n R} {p : m × n} :
    p ∈ A.sparsityPattern ↔ A p.1 p.2 ≠ 0 := Iff.rfl

/-- Coordinate `(i, j)` lies in `A.sparsityPattern` if and only if TauCeti's real `0–1` support
indicator matrix `A.supportPattern` takes value `1` at `(i, j)`. -/
theorem mem_sparsityPattern_iff_supportPattern_apply_eq_one [Zero R] {A : Matrix m n R}
    {p : m × n} : p ∈ A.sparsityPattern ↔ A.supportPattern p.1 p.2 = 1 := by
  by_cases h : A p.1 p.2 = 0 <;> simp [h]

@[simp, grind =] theorem sparsityPattern_zero [Zero R] :
    (0 : Matrix m n R).sparsityPattern = ∅ := by ext ⟨i, j⟩; simp

@[simp, grind =] theorem sparsityPattern_one [DecidableEq n] [Zero R] [One R] [NeZero (1 : R)] :
    (1 : Matrix n n R).sparsityPattern = Set.diagonal n := by
  ext ⟨i, j⟩; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp, grind =] theorem sparsityPattern_neg [AddGroup R] (A : Matrix m n R) :
    (-A).sparsityPattern = A.sparsityPattern := by ext ⟨i, j⟩; simp

@[simp, grind =] theorem sparsityPattern_transpose [Zero R] (A : Matrix m n R) :
    Aᵀ.sparsityPattern = Prod.swap '' A.sparsityPattern := by
  ext ⟨i, j⟩
  exact ⟨fun h ↦ ⟨(j, i), h, rfl⟩, fun ⟨⟨a, b⟩, hab, h⟩ ↦ by cases h; exact hab⟩

@[simp, grind =] theorem sparsityPattern_conjTranspose [AddMonoid R] [StarAddMonoid R]
    (A : Matrix m n R) : Aᴴ.sparsityPattern = Prod.swap '' A.sparsityPattern := by
  ext ⟨i, j⟩
  refine ⟨fun h ↦ ⟨(j, i), ?_, rfl⟩, fun ⟨⟨a, b⟩, hab, h⟩ ↦ by cases h; simpa using hab⟩
  simpa [conjTranspose_apply] using h

/-- The number of nonzero entries `nnz(A) = |(sparsityPattern A)|` of a matrix `A`
(equal to `0` if `sparsityPattern A` is infinite). -/
noncomputable def nnz [Zero R] (A : Matrix m n R) : ℕ :=
  A.sparsityPattern.ncard

theorem nnz_def [Zero R] (A : Matrix m n R) :
    A.nnz = A.sparsityPattern.ncard := rfl

@[simp, grind =] theorem nnz_zero [Zero R] :
    (0 : Matrix m n R).nnz = 0 := by simp [nnz_def]

@[simp, grind =] theorem nnz_eq_zero_iff [Zero R] [Finite m] [Finite n] {A : Matrix m n R} :
    A.nnz = 0 ↔ A = 0 := by
  rw [nnz_def, Set.ncard_eq_zero (Set.toFinite _)]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  by_contra hij
  exact (h ▸ hij : (i, j) ∈ (∅ : Set (m × n)))

/-- The number of nonzero entries of `A : Matrix m n R` is at most
`Fintype.card m * Fintype.card n`. -/
theorem nnz_le_card_mul [Zero R] [Fintype m] [Fintype n] (A : Matrix m n R) :
    A.nnz ≤ Fintype.card m * Fintype.card n := by
  rw [nnz_def, ← Fintype.card_prod, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card A.sparsityPattern

/-- Subadditivity of `nnz` under matrix addition. -/
theorem nnz_add_le [AddZeroClass R] [Finite m] [Finite n] (A B : Matrix m n R) :
    (A + B).nnz ≤ A.nnz + B.nnz := by
  have hsub : (A + B).sparsityPattern ⊆ A.sparsityPattern ∪ B.sparsityPattern := by
    rintro ⟨i, j⟩ hij
    by_contra h
    simp only [Set.mem_union, mem_sparsityPattern_iff, not_or, not_not] at h
    exact hij (by simp [h.1, h.2])
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- Scalar multiplication does not increase `nnz`. -/
theorem nnz_smul_le {M : Type*} [Zero M] [SMulZeroClass R M] [Finite m] [Finite n]
    (c : R) (A : Matrix m n M) : (c • A).nnz ≤ A.nnz := by
  have hsub : (c • A).sparsityPattern ⊆ A.sparsityPattern :=
    fun ⟨_, _⟩ hij h0 ↦ hij (by simp [h0])
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

@[simp, grind =] theorem nnz_neg [AddGroup R] (A : Matrix m n R) :
    (-A).nnz = A.nnz := by simp [nnz_def]

@[simp, grind =] theorem nnz_transpose [Zero R] (A : Matrix m n R) :
    Aᵀ.nnz = A.nnz := by
  rw [nnz_def, nnz_def, sparsityPattern_transpose,
    Set.ncard_image_of_injective _ Prod.swap_injective]

@[simp, grind =] theorem nnz_conjTranspose [AddMonoid R] [StarAddMonoid R]
    (A : Matrix m n R) : Aᴴ.nnz = A.nnz := by
  rw [nnz_def, nnz_def, sparsityPattern_conjTranspose,
    Set.ncard_image_of_injective _ Prod.swap_injective]

end SparsityPatternAndNnz

/-! ### 2. Column sparsity patterns and standard matrix subspaces -/

section StandardSubspaces
variable {m n β : Type*}

/-- The `j`-th column sparsity set `{i | (i, j) ∈ S}` of a sparsity pattern `S ⊆ m × n`. -/
def colSparsity (S : Set (m × n)) (j : n) : Set m := {i | (i, j) ∈ S}

theorem colSparsity_def (S : Set (m × n)) (j : n) :
    colSparsity S j = {i : m | (i, j) ∈ S} := rfl

@[simp, grind =] theorem mem_colSparsity_iff {S : Set (m × n)} {j : n} {i : m} :
    i ∈ colSparsity S j ↔ (i, j) ∈ S := Iff.rfl

/-- The columnwise coordinate submodule `{v : m → R | ∀ i, i ∉ colSparsity S j → v i = 0}`. -/
def colSparsitySubmodule (R : Type*) [Semiring R] (S : Set (m × n)) (j : n) :
    Submodule R (m → R) where
  carrier := {v | ∀ i, i ∉ colSparsity S j → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  smul_mem' c {v} hv i hi := by simp [hv i hi]

theorem colSparsitySubmodule_def (R : Type*) [Semiring R] (S : Set (m × n)) (j : n) :
    (colSparsitySubmodule R S j : Set (m → R)) = {v | ∀ i, i ∉ colSparsity S j → v i = 0} := rfl

@[simp, grind =] theorem mem_colSparsitySubmodule_iff {R : Type*} [Semiring R]
    {S : Set (m × n)} {j : n} {v : m → R} :
    v ∈ colSparsitySubmodule R S j ↔ ∀ i, (i, j) ∉ S → v i = 0 := Iff.rfl

/-- The standard matrix submodule of `Matrix m n R` supported on a sparsity pattern `S ⊆ m × n`:
`{A : Matrix m n R | ∀ i j, (i, j) ∉ S → A i j = 0}`. -/
def sparsitySubmodule (R : Type*) [Semiring R] (S : Set (m × n)) :
    Submodule R (Matrix m n R) where
  carrier := {A | ∀ i j, (i, j) ∉ S → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' c {A} hA i j hij := by simp [hA i j hij]

theorem sparsitySubmodule_def (R : Type*) [Semiring R] (S : Set (m × n)) :
    (sparsitySubmodule R S : Set (Matrix m n R)) = {A | ∀ i j, (i, j) ∉ S → A i j = 0} := rfl

@[simp, grind =] theorem mem_sparsitySubmodule_iff {R : Type*} [Semiring R] {S : Set (m × n)}
    {A : Matrix m n R} : A ∈ sparsitySubmodule R S ↔ ∀ i j, (i, j) ∉ S → A i j = 0 := Iff.rfl

/-- Monotonicity of `sparsitySubmodule` in the sparsity pattern `S`. -/
theorem sparsitySubmodule_mono (R : Type*) [Semiring R] {S T : Set (m × n)}
    (hST : S ⊆ T) : sparsitySubmodule R S ≤ sparsitySubmodule R T :=
  fun _ hA i j hij ↦ hA i j fun hS ↦ hij (hST hS)

/-- A matrix lies in `sparsitySubmodule R S` iff its sparsity pattern is a subset of `S`. -/
theorem mem_sparsitySubmodule_iff_sparsityPattern_subset {R : Type*} [Semiring R]
    {S : Set (m × n)} {A : Matrix m n R} :
    A ∈ sparsitySubmodule R S ↔ A.sparsityPattern ⊆ S :=
  ⟨fun hA ⟨_, _⟩ hij ↦ by_contra fun hnot ↦ hij (hA _ _ hnot),
   fun hsub _ _ hij ↦ by_contra fun hne ↦ hij (hsub hne)⟩

/-- Membership in `sparsitySubmodule R S` decouples columnwise via `colSparsitySubmodule`. -/
theorem mem_sparsitySubmodule_iff_forall_col {R : Type*} [Semiring R] {S : Set (m × n)}
    {A : Matrix m n R} :
    A ∈ sparsitySubmodule R S ↔ ∀ j : n, A.col j ∈ colSparsitySubmodule R S j := by
  simp only [mem_sparsitySubmodule_iff, mem_colSparsitySubmodule_iff, col_apply]
  exact ⟨fun h j i hij ↦ h i j hij, fun h i j hij ↦ h j i hij⟩

/-- Any standard basis matrix `single i j c` with `(i, j) ∈ S` lies in `sparsitySubmodule R S`. -/
theorem single_mem_sparsitySubmodule_of_mem {R : Type*} [Semiring R] [DecidableEq m]
    [DecidableEq n] {S : Set (m × n)} {i : m} {j : n} (hij : (i, j) ∈ S) (c : R) :
    single i j c ∈ sparsitySubmodule R S := by
  intro a b hab
  apply single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact hab hij

/-- Every finite standard matrix subspace is spanned by the standard basis matrices indexed by
`S`. -/
theorem sparsitySubmodule_eq_span_single (R : Type*) [Semiring R] [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] (S : Set (m × n)) :
    sparsitySubmodule R S =
      Submodule.span R ((fun p : m × n ↦ single p.1 p.2 (1 : R)) '' S) := by
  have _ : Fintype m := Fintype.ofFinite m
  have _ : Fintype n := Fintype.ofFinite n
  refine le_antisymm ?_ ?_
  · intro A hA
    rw [matrix_eq_sum_single A]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hij : (i, j) ∈ S
    · have hsmul : single i j (A i j) = A i j • single i j (1 : R) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), hij, rfl⟩)
    · rw [hA i j hij, single_zero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    exact single_mem_sparsitySubmodule_of_mem hij 1

/-- If `S` contains the diagonal pattern `Set.diagonal n`, then `1` belongs to
`sparsitySubmodule R S`. -/
theorem one_mem_sparsitySubmodule_of_diagonal_subset {R : Type*} [Semiring R]
    [DecidableEq n] {S : Set (n × n)} (hdiag : Set.diagonal n ⊆ S) :
    (1 : Matrix n n R) ∈ sparsitySubmodule R S :=
  fun _ _ hij ↦ one_apply_ne fun h ↦ hij (hdiag h)

/-- Right multiplication by a diagonal matrix preserves every standard matrix subspace. -/
theorem mul_diagonal_mem_sparsitySubmodule {R : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    {S : Set (m × n)} {A : Matrix m n R} (hA : A ∈ sparsitySubmodule R S) (d : n → R) :
    A * diagonal d ∈ sparsitySubmodule R S :=
  fun i j hij ↦ by rw [mul_diagonal, hA i j hij, zero_mul]

/-- Left multiplication by a diagonal matrix preserves every standard matrix subspace. -/
theorem diagonal_mul_mem_sparsitySubmodule {R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    {S : Set (m × n)} {A : Matrix m n R} (hA : A ∈ sparsitySubmodule R S) (d : m → R) :
    diagonal d * A ∈ sparsitySubmodule R S :=
  fun i j hij ↦ by rw [diagonal_mul, hA i j hij, mul_zero]

/-- Transposition sends the upper-triangular sparsity subspace into the lower-triangular one. -/
theorem transpose_mem_sparsitySubmodule_lowerTriangular_of_upper {R : Type*} [Semiring R]
    [Preorder n] {A : Matrix n n R} (hA : A ∈ sparsitySubmodule R (upperTriangularSparsity n)) :
    Aᵀ ∈ sparsitySubmodule R (lowerTriangularSparsity n) :=
  fun i j hij ↦ hA j i hij

/-- Conjugate transposition sends the upper-triangular sparsity subspace into the lower-triangular
one. -/
theorem conjTranspose_mem_sparsitySubmodule_lowerTriangular_of_upper {R : Type*} [Semiring R]
    [StarAddMonoid R] [Preorder n] {A : Matrix n n R}
    (hA : A ∈ sparsitySubmodule R (upperTriangularSparsity n)) :
    Aᴴ ∈ sparsitySubmodule R (lowerTriangularSparsity n) :=
  fun i j hij ↦ by rw [conjTranspose_apply, hA j i hij, star_zero]

/-- On a linear order, `sparsitySubmodule R (upperTriangularSparsity n)` matches
`Matrix.IsUpperTriangular`. -/
theorem mem_sparsitySubmodule_upperTriangular_iff {R : Type*} [Semiring R] [LinearOrder n]
    {A : Matrix n n R} :
    A ∈ sparsitySubmodule R (upperTriangularSparsity n) ↔ A.IsUpperTriangular :=
  ⟨fun hA i j hji ↦ hA i j (not_le_of_gt hji), fun hA _ _ hij ↦ hA (lt_of_not_ge hij)⟩

/-- On a linear order, `sparsitySubmodule R (lowerTriangularSparsity n)` matches
`Matrix.IsLowerTriangular`. -/
theorem mem_sparsitySubmodule_lowerTriangular_iff {R : Type*} [Semiring R] [LinearOrder n]
    {A : Matrix n n R} :
    A ∈ sparsitySubmodule R (lowerTriangularSparsity n) ↔ A.IsLowerTriangular :=
  ⟨fun hA i j hij ↦ hA i j (not_le_of_gt (OrderDual.toDual_lt_toDual.mp hij)),
   fun hA _ _ hij ↦ hA (OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge hij))⟩

/-- For a linearly ordered block index `β`, `sparsitySubmodule R (blockUpperTriangularSparsity b)`
matches `Matrix.BlockTriangular A b`. -/
theorem mem_sparsitySubmodule_blockUpperTriangular_iff {R : Type*} [Semiring R] [LinearOrder β]
    {b : n → β} {A : Matrix n n R} :
    A ∈ sparsitySubmodule R (blockUpperTriangularSparsity b) ↔ A.BlockTriangular b :=
  ⟨fun hA i j hji ↦ hA i j (not_le_of_gt hji), fun hA _ _ hij ↦ hA (lt_of_not_ge hij)⟩

/-- `sparsitySubmodule R (Set.diagonal n)` matches `Matrix.IsDiag`. -/
theorem mem_sparsitySubmodule_diagonal_iff_isDiag {R : Type*} [Semiring R] {A : Matrix n n R} :
    A ∈ sparsitySubmodule R (Set.diagonal n) ↔ A.IsDiag := Iff.rfl

end StandardSubspaces

/-! ### 3. Coordinate projections onto sparsity patterns and block splittings -/

section SparsityProjections
variable {m n β : Type*}

/-- Coordinatewise projection of a matrix `A` onto a sparsity pattern `S ⊆ m × n`, keeping entries
in `S` and zeroing entries outside `S`. -/
def sparsityProj {R : Type*} [Zero R] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then A i j else 0

theorem sparsityProj_def {R : Type*} [Zero R] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n R) :
    sparsityProj S A = Matrix.of fun i j ↦ if (i, j) ∈ S then A i j else 0 := rfl

@[simp, grind =] theorem sparsityProj_apply {R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) (i : m) (j : n) :
    sparsityProj S A i j = if (i, j) ∈ S then A i j else 0 := rfl

/-- Complementary coordinatewise projection of `A` onto `Sᶜ`, zeroing entries in `S` and keeping
entries outside `S`. -/
def sparsityComplProj {R : Type*} [Zero R] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then 0 else A i j

theorem sparsityComplProj_def {R : Type*} [Zero R] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n R) :
    sparsityComplProj S A = Matrix.of fun i j ↦ if (i, j) ∈ S then 0 else A i j := rfl

@[simp, grind =] theorem sparsityComplProj_apply {R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) (i : m) (j : n) :
    sparsityComplProj S A i j = if (i, j) ∈ S then 0 else A i j := rfl

@[simp, grind =] theorem sparsityProj_zero {R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] : sparsityProj S (0 : Matrix m n R) = 0 := by ext i j; simp

@[simp, grind =] theorem sparsityComplProj_zero {R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] : sparsityComplProj S (0 : Matrix m n R) = 0 := by ext i j; simp

/-- The coordinate projection `sparsityProj S A` always belongs to `sparsitySubmodule R S`. -/
theorem sparsityProj_mem_sparsitySubmodule {R : Type*} [Semiring R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityProj S A ∈ sparsitySubmodule R S :=
  fun _ _ hij ↦ by simp [hij]

/-- A matrix is fixed by `sparsityProj S` if and only if it belongs to `sparsitySubmodule R S`. -/
theorem sparsityProj_eq_self_iff {R : Type*} [Semiring R] {S : Set (m × n)}
    [DecidablePred (· ∈ S)] {A : Matrix m n R} :
    sparsityProj S A = A ↔ A ∈ sparsitySubmodule R S := by
  constructor
  · intro h i j hij
    simpa [hij] using (congrFun (congrFun h i) j).symm
  · intro hA
    ext i j
    by_cases hij : (i, j) ∈ S
    · simp [hij]
    · simp [hij, hA i j hij]

/-- Idempotence of `sparsityProj S`. -/
@[simp, grind =] theorem sparsityProj_idem {R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityProj S (sparsityProj S A) = sparsityProj S A := by
  ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- Idempotence of `sparsityComplProj S`. -/
@[simp, grind =] theorem sparsityComplProj_idem {R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityComplProj S (sparsityComplProj S A) = sparsityComplProj S A := by
  ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- Every matrix splits as the sum of its `S`-projection and complementary `Sᶜ`-projection. -/
theorem sparsityProj_add_sparsityComplProj {R : Type*} [AddZeroClass R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityProj S A + sparsityComplProj S A = A := by
  ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- Over an additive group, `A - sparsityProj S A = sparsityComplProj S A`. -/
theorem sub_sparsityProj_eq_sparsityComplProj {R : Type*} [AddGroup R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    A - sparsityProj S A = sparsityComplProj S A := by
  ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- `sparsityProj S` commutes with right multiplication by diagonal matrices. -/
theorem sparsityProj_mul_diagonal {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [DecidableEq n] (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n R) (d : n → R) :
    sparsityProj S (A * diagonal d) = sparsityProj S A * diagonal d := by
  ext i j; by_cases hij : (i, j) ∈ S <;> simp [mul_diagonal, hij]

/-- `sparsityComplProj S` commutes with right multiplication by diagonal matrices. -/
theorem sparsityComplProj_mul_diagonal {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [DecidableEq n] (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n R) (d : n → R) :
    sparsityComplProj S (A * diagonal d) = sparsityComplProj S A * diagonal d := by
  ext i j; by_cases hij : (i, j) ∈ S <;> simp [mul_diagonal, hij]

/-- Projecting a square matrix onto `Set.diagonal n` produces `diagonal (diag A)`. -/
theorem sparsityProj_diagonal_eq_diagonal {R : Type*} [Zero R] [DecidableEq n]
    [DecidablePred (· ∈ Set.diagonal n)] (A : Matrix n n R) :
    sparsityProj (Set.diagonal n) A = diagonal (diag A) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diag_apply]
  · simp [hij]

/-- `sparsityProj S` bundled as an `R`-linear endomorphism of `Matrix m n R`. -/
def sparsityProjLinearMap (R : Type*) [Semiring R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] : Matrix m n R →ₗ[R] Matrix m n R where
  toFun := sparsityProj S
  map_add' A B := by ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]
  map_smul' c A := by ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]

theorem sparsityProjLinearMap_def (R : Type*) [Semiring R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityProjLinearMap R S A = sparsityProj S A := rfl

@[simp, grind =] theorem sparsityProjLinearMap_apply (R : Type*) [Semiring R]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityProjLinearMap R S A = sparsityProj S A := rfl

/-- `sparsityComplProj S` bundled as an `R`-linear endomorphism of `Matrix m n R`. -/
def sparsityComplProjLinearMap (R : Type*) [Semiring R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] : Matrix m n R →ₗ[R] Matrix m n R where
  toFun := sparsityComplProj S
  map_add' A B := by ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]
  map_smul' c A := by ext i j; by_cases hij : (i, j) ∈ S <;> simp [hij]

theorem sparsityComplProjLinearMap_def (R : Type*) [Semiring R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityComplProjLinearMap R S A = sparsityComplProj S A := rfl

@[simp, grind =] theorem sparsityComplProjLinearMap_apply (R : Type*) [Semiring R]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    sparsityComplProjLinearMap R S A = sparsityComplProj S A := rfl

/-- The strictly block-lower part of `A` relative to `b : n → β`, keeping entries with
`b j < b i`. -/
def blockLowerPart {R : Type*} [Zero R] [Preorder β] [DecidableLT β] (b : n → β)
    (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if b j < b i then A i j else 0

theorem blockLowerPart_def {R : Type*} [Zero R] [Preorder β] [DecidableLT β] (b : n → β)
    (A : Matrix n n R) :
    blockLowerPart b A = Matrix.of fun i j ↦ if b j < b i then A i j else 0 := rfl

@[simp, grind =] theorem blockLowerPart_apply {R : Type*} [Zero R] [Preorder β]
    [DecidableLT β] (b : n → β) (A : Matrix n n R) (i j : n) :
    blockLowerPart b A i j = if b j < b i then A i j else 0 := rfl

/-- The strictly block-upper part of `A` relative to `b : n → β`, keeping entries with
`b i < b j`. -/
def blockUpperPart {R : Type*} [Zero R] [Preorder β] [DecidableLT β] (b : n → β)
    (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if b i < b j then A i j else 0

theorem blockUpperPart_def {R : Type*} [Zero R] [Preorder β] [DecidableLT β] (b : n → β)
    (A : Matrix n n R) :
    blockUpperPart b A = Matrix.of fun i j ↦ if b i < b j then A i j else 0 := rfl

@[simp, grind =] theorem blockUpperPart_apply {R : Type*} [Zero R] [Preorder β]
    [DecidableLT β] (b : n → β) (A : Matrix n n R) (i j : n) :
    blockUpperPart b A i j = if b i < b j then A i j else 0 := rfl

/-- Trichotomy block splitting
`blockLowerPart b A + A.blockDiagonalPart b + blockUpperPart b A = A` for any linearly ordered
block index type `β`. -/
theorem blockLowerPart_add_blockDiagonalPart_add_blockUpperPart {R : Type*} [AddCommMonoid R]
    [LinearOrder β] (b : n → β) (A : Matrix n n R) :
    blockLowerPart b A + A.blockDiagonalPart b + blockUpperPart b A = A := by
  ext i j
  rcases lt_trichotomy (b i) (b j) with hlt | heq | hgt
  · simp [hlt, hlt.ne, not_lt_of_gt hlt]
  · simp [heq]
  · simp [hgt, hgt.ne', not_lt_of_gt hgt]

end SparsityProjections

/-! ### 4. Linear equivalence, dimension, and nonsingular standard subspaces -/

section DimensionAndNonsingular
variable {m n : Type*}

/-- Explicit `R`-linear equivalence between `sparsitySubmodule R S` and coordinate functions
`S → R`, restricting a matrix to its entries on `S` and extending by zero outside `S`. -/
noncomputable def sparsitySubmoduleEquivPi (R : Type*) [Semiring R] (S : Set (m × n)) :
    sparsitySubmodule R S ≃ₗ[R] (S → R) where
  toFun A p := A.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j ↦ by classical exact if h : (i, j) ∈ S then f ⟨(i, j), h⟩ else 0,
      fun i j hij ↦ by classical simp [hij]⟩
  left_inv A := by
    classical
    apply Subtype.ext; ext i j
    by_cases hij : (i, j) ∈ S
    · simp [hij]
    · simp [hij, A.property i j hij]
  right_inv f := by
    classical
    ext ⟨⟨i, j⟩, hij⟩; simp [hij]

theorem sparsitySubmoduleEquivPi_def (R : Type*) [Semiring R] (S : Set (m × n))
    (A : sparsitySubmodule R S) (p : S) :
    sparsitySubmoduleEquivPi R S A p = A.val p.val.1 p.val.2 := rfl

@[simp, grind =] theorem sparsitySubmoduleEquivPi_apply (R : Type*) [Semiring R]
    (S : Set (m × n)) (A : sparsitySubmodule R S) (p : S) :
    sparsitySubmoduleEquivPi R S A p = A.val p.val.1 p.val.2 := rfl

@[simp, grind =] theorem sparsitySubmoduleEquivPi_symm_apply (R : Type*) [Semiring R]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (f : S → R) (i : m) (j : n) :
    ((sparsitySubmoduleEquivPi R S).symm f).val i j =
      if h : (i, j) ∈ S then f ⟨(i, j), h⟩ else 0 := by
  by_cases hij : (i, j) ∈ S
  · have hval :
        ((sparsitySubmoduleEquivPi R S).symm f).val i j =
          sparsitySubmoduleEquivPi R S ((sparsitySubmoduleEquivPi R S).symm f) ⟨(i, j), hij⟩ :=
      rfl
    rw [hval, LinearEquiv.apply_symm_apply, dite_eq_left hij]
  · rw [((sparsitySubmoduleEquivPi R S).symm f).property i j hij, dite_eq_right hij]

/-- On `(i, j) ∈ S`, `(sparsitySubmoduleEquivPi R S).symm f` evaluates to `f ⟨(i, j), hij⟩`. -/
theorem sparsitySubmoduleEquivPi_symm_apply_of_mem (R : Type*) [Semiring R]
    (S : Set (m × n)) (f : S → R) {i : m} {j : n} (hij : (i, j) ∈ S) :
    ((sparsitySubmoduleEquivPi R S).symm f).val i j = f ⟨(i, j), hij⟩ := by
  classical
  rw [sparsitySubmoduleEquivPi_symm_apply, dite_eq_left hij]

/-- Outside `S`, `(sparsitySubmoduleEquivPi R S).symm f` vanishes. -/
theorem sparsitySubmoduleEquivPi_symm_apply_of_notMem (R : Type*) [Semiring R]
    (S : Set (m × n)) (f : S → R) {i : m} {j : n} (hij : (i, j) ∉ S) :
    ((sparsitySubmoduleEquivPi R S).symm f).val i j = 0 :=
  ((sparsitySubmoduleEquivPi R S).symm f).property i j hij

/-- Over any division ring `K`, the dimension of `sparsitySubmodule K S` equals `S.ncard`. -/
theorem finrank_sparsitySubmodule (K : Type*) [DivisionRing K] [Finite m] [Finite n]
    (S : Set (m × n)) : Module.finrank K (sparsitySubmodule K S) = S.ncard := by
  have _ : Fintype m := Fintype.ofFinite m
  have _ : Fintype n := Fintype.ofFinite n
  classical
  rw [(sparsitySubmoduleEquivPi K S).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Set.fintypeCard_eq_ncard]

/-- The diagonal sparsity subspace on `n × n` has dimension `Fintype.card n`. -/
theorem finrank_sparsitySubmodule_diagonal (K : Type*) [DivisionRing K] (n : Type*)
    [Fintype n] :
    Module.finrank K (sparsitySubmodule K (Set.diagonal n)) = Fintype.card n := by
  rw [finrank_sparsitySubmodule, ← Set.range_diag,
    Set.ncard_range_of_injective (f := Function.diag) (fun _ _ h ↦ (Prod.mk.inj h).1),
    Nat.card_eq_fintype_card]

/-- A sparsity pattern `S ⊆ n × n` defines a *nonsingular standard subspace* over `R` if
`sparsitySubmodule R S` contains at least one invertible matrix (`IsUnit V`). -/
def IsNonsingularStandardSubspace (R : Type*) [CommRing R] [Fintype n] [DecidableEq n]
    (S : Set (n × n)) : Prop :=
  ∃ V ∈ sparsitySubmodule R S, IsUnit V

theorem isNonsingularStandardSubspace_def (R : Type*) [CommRing R] [Fintype n] [DecidableEq n]
    (S : Set (n × n)) :
    IsNonsingularStandardSubspace R S ↔ ∃ V ∈ sparsitySubmodule R S, IsUnit V := Iff.rfl

@[simp, grind =] theorem isNonsingularStandardSubspace_iff (R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] {S : Set (n × n)} :
    IsNonsingularStandardSubspace R S ↔ ∃ V ∈ sparsitySubmodule R S, IsUnit V := Iff.rfl

/-- Every sparsity pattern containing `Set.diagonal n` defines a nonsingular standard subspace. -/
theorem isNonsingularStandardSubspace_of_diagonal_subset (R : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] {S : Set (n × n)} (hdiag : Set.diagonal n ⊆ S) :
    IsNonsingularStandardSubspace R S :=
  ⟨1, one_mem_sparsitySubmodule_of_diagonal_subset hdiag, isUnit_one⟩

/-- Enlarging a sparsity pattern preserves `IsNonsingularStandardSubspace`. -/
theorem isNonsingularStandardSubspace_mono (R : Type*) [CommRing R] [Fintype n] [DecidableEq n]
    {S T : Set (n × n)} (hST : S ⊆ T) (hS : IsNonsingularStandardSubspace R S) :
    IsNonsingularStandardSubspace R T := by
  obtain ⟨V, hVS, hV⟩ := hS
  exact ⟨V, sparsitySubmodule_mono R hST hVS, hV⟩

/-- Over a field, an upper-triangular matrix in `sparsitySubmodule K (upperTriangularSparsity n)`
is invertible if and only if all of its diagonal entries are nonzero. -/
theorem isUnit_iff_forall_diag_ne_zero_of_mem_upperTriangular {K : Type*} [Field K] [Fintype n]
    [LinearOrder n] {A : Matrix n n K}
    (hA : A ∈ sparsitySubmodule K (upperTriangularSparsity n)) :
    IsUnit A ↔ ∀ i : n, A i i ≠ 0 := by
  rw [A.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_of_isUpperTriangular (mem_sparsitySubmodule_upperTriangular_iff.mp hA),
    Finset.prod_ne_zero_iff]
  simp

/-- Over a field, a lower-triangular matrix in `sparsitySubmodule K (lowerTriangularSparsity n)`
is invertible if and only if all of its diagonal entries are nonzero. -/
theorem isUnit_iff_forall_diag_ne_zero_of_mem_lowerTriangular {K : Type*} [Field K] [Fintype n]
    [LinearOrder n] {A : Matrix n n K}
    (hA : A ∈ sparsitySubmodule K (lowerTriangularSparsity n)) :
    IsUnit A ↔ ∀ i : n, A i i ≠ 0 := by
  rw [A.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_of_isLowerTriangular A (mem_sparsitySubmodule_lowerTriangular_iff.mp hA),
    Finset.prod_ne_zero_iff]
  simp

/-- Over a field, the diagonal projection `sparsityProj (Set.diagonal n) A` is invertible if and
only if every diagonal entry of `A` is nonzero. -/
theorem isUnit_sparsityProj_diagonal_iff {K : Type*} [Field K] [Fintype n] [DecidableEq n]
    [DecidablePred (· ∈ Set.diagonal n)] {A : Matrix n n K} :
    IsUnit (sparsityProj (Set.diagonal n) A) ↔ ∀ i : n, A i i ≠ 0 := by
  rw [sparsityProj_diagonal_eq_diagonal, Matrix.isUnit_iff_isUnit_det, det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- Non-vacuity witness on `Fin 2`: `Set.diagonal (Fin 2)` defines a nonsingular standard subspace
over every commutative ring `R`. -/
theorem exists_isNonsingularStandardSubspace_fin_two (R : Type*) [CommRing R] :
    ∃ S : Set (Fin 2 × Fin 2), IsNonsingularStandardSubspace R S :=
  ⟨Set.diagonal (Fin 2), isNonsingularStandardSubspace_of_diagonal_subset R Set.Subset.rfl⟩

/-- Non-tautology witness on `Fin 2`: over any nontrivial commutative ring `R`, the empty sparsity
pattern `∅` fails `IsNonsingularStandardSubspace R`. -/
theorem exists_not_isNonsingularStandardSubspace_fin_two (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ S : Set (Fin 2 × Fin 2), ¬ IsNonsingularStandardSubspace R S := by
  refine ⟨∅, fun ⟨V, hV, hunit⟩ ↦ ?_⟩
  have hV0 : V = 0 := by ext i j; exact hV i j (Set.notMem_empty _)
  exact not_isUnit_zero (hV0 ▸ hunit)

/-- Right-scaling invariance of matrix ratios: for any invertible diagonal matrix `diagonal d`,
`(W * diagonal d) * (V * diagonal d)⁻¹ = W * V⁻¹`. -/
theorem mul_diagonal_mul_mul_diagonal_inv {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (W : Matrix m n R) (V : Matrix n n R) {d : n → R} (hd : IsUnit (diagonal d)) :
    (W * diagonal d) * (V * diagonal d)⁻¹ = W * V⁻¹ := by
  have hdet_d : IsUnit (diagonal d).det := (diagonal d).isUnit_iff_isUnit_det.mp hd
  by_cases hV : IsUnit V
  · have hdet_V : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
    have hinv : (V * diagonal d)⁻¹ = (diagonal d)⁻¹ * V⁻¹ :=
      Matrix.inv_eq_right_inv <| by
        calc
          (V * diagonal d) * ((diagonal d)⁻¹ * V⁻¹)
              = V * (diagonal d * (diagonal d)⁻¹) * V⁻¹ := by simp only [Matrix.mul_assoc]
          _ = V * V⁻¹ := by rw [mul_nonsing_inv (diagonal d) hdet_d, Matrix.mul_one]
          _ = 1 := mul_nonsing_inv V hdet_V
    rw [hinv]
    calc
      (W * diagonal d) * ((diagonal d)⁻¹ * V⁻¹)
          = W * (diagonal d * (diagonal d)⁻¹) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = W * V⁻¹ := by rw [mul_nonsing_inv (diagonal d) hdet_d, Matrix.mul_one]
  · have hnotV : ¬ IsUnit V.det := mt V.isUnit_iff_isUnit_det.mpr hV
    have hnotVd : ¬ IsUnit (V * diagonal d).det := by
      rw [det_mul]
      exact fun hmul ↦ hnotV (isUnit_of_mul_isUnit_left hmul)
    rw [nonsing_inv_apply_not_isUnit (V * diagonal d) hnotVd,
      nonsing_inv_apply_not_isUnit V hnotV, Matrix.mul_zero, Matrix.mul_zero]

end DimensionAndNonsingular

end Matrix
