module

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray
public import PaperLib.LinearAlgebra.Matrix.Permutative.Basic

/-!
# Zero-Nonzero Patterns, Strong Quadrangularity, and Necessary Conditions for Unitary Support

Combinatorial theory of `(0,1)`-patterns, nonzero patterns of matrices, row and column weights and
pattern inner products, quadrangularity, row/column strong quadrangularity, invariance under
transposition, reindexing, permutation equivalence (`Matrix.PermEquiv`), and block direct sums,
together with the necessary combinatorial conditions for unitary, real orthogonal, and rational
orthogonal support, proved under standard Lean axioms.

## Main declarations

- Zero-one and nonzero patterns: `Matrix.IsZeroOnePattern`, `Matrix.isZeroOnePattern_def`,
  `Matrix.isZeroOnePattern_iff`, `Matrix.IsZeroOnePattern.eq_zero_or_eq_one`,
  `Matrix.IsZeroOnePattern.le_one`, `Matrix.IsZeroOnePattern.eq_one_iff_ne_zero`,
  `Matrix.isZeroOnePattern_zero`, `Matrix.IsZeroOnePattern.submatrix`,
  `Matrix.isZeroOnePattern_transpose_iff`, `Matrix.IsZeroOnePattern.transpose`,
  `Matrix.isZeroOnePattern_reindex_iff`, `Matrix.nonzeroPattern`, `Matrix.nonzeroPattern_def`,
  `Matrix.nonzeroPattern_apply`, `Matrix.nonzeroPattern_apply_ite`,
  `Matrix.nonzeroPattern_apply_eq_zero_iff`, `Matrix.nonzeroPattern_apply_eq_one_iff`,
  `Matrix.nonzeroPattern_apply_ne_zero_iff`, `Matrix.isZeroOnePattern_nonzeroPattern`,
  `Matrix.nonzeroPattern_zero`, `Matrix.nonzeroPattern_transpose`,
  `Matrix.nonzeroPattern_submatrix`, `Matrix.nonzeroPattern_reindex`,
  `Matrix.nonzeroPattern_permMatrix_mul`, `Matrix.nonzeroPattern_mul_permMatrix`,
  `Matrix.nonzeroPattern_fromBlocks_zero`, `Matrix.nonzeroPattern_map_of_map_eq_zero_iff`.
- Weights, inner products, and strong quadrangularity: `Matrix.patternRowWeight`,
  `Matrix.patternRowWeight_def`, `Matrix.patternRowWeight_apply`, `Matrix.patternColWeight`,
  `Matrix.patternColWeight_def`, `Matrix.patternColWeight_apply`, `Matrix.HasNoZeroRowOrCol`,
  `Matrix.hasNoZeroRowOrCol_def`, `Matrix.hasNoZeroRowOrCol_iff`, `Matrix.patternRowInner`,
  `Matrix.patternRowInner_def`, `Matrix.patternRowInner_apply`, `Matrix.patternColInner`,
  `Matrix.patternColInner_def`, `Matrix.patternColInner_apply`, `Matrix.IsQuadrangular`,
  `Matrix.isQuadrangular_def`, `Matrix.isQuadrangular_iff`, `Matrix.heavyCols`,
  `Matrix.heavyCols_def`, `Matrix.mem_heavyCols_iff`, `Matrix.IsRowStronglyQuadrangular`,
  `Matrix.IsColStronglyQuadrangular`, `Matrix.IsStronglyQuadrangular`,
  `Matrix.IsRowStronglyQuadrangular.patternRowInner_ne_one`,
  `Matrix.IsStronglyQuadrangular.isQuadrangular`.
- Orthogonal/unitary support, `Matrix.PermEquiv`, invariances, and necessary conditions:
  `Matrix.SupportsUnitary`, `Matrix.SupportsRealOrthogonal`, `Matrix.SupportsRatOrthogonal`,
  `Matrix.permEquiv_iff_exists_permMatrix_mul`, `Matrix.conjTranspose_mul_self_eq_one_iff`,
  `Matrix.PermEquiv.isZeroOnePattern_iff`, `Matrix.PermEquiv.hasNoZeroRowOrCol_iff`,
  `Matrix.PermEquiv.isQuadrangular_iff`, `Matrix.PermEquiv.isStronglyQuadrangular_iff`,
  `Matrix.PermEquiv.supportsUnitary_iff`, `Matrix.PermEquiv.supportsRealOrthogonal_iff`,
  `Matrix.PermEquiv.supportsRatOrthogonal_iff`, `Matrix.SupportsUnitary.fromBlocks_zero`,
  `Matrix.SupportsRealOrthogonal.fromBlocks_zero`, `Matrix.SupportsRatOrthogonal.fromBlocks_zero`,
  `Matrix.SupportsRatOrthogonal.supportsRealOrthogonal`,
  `Matrix.SupportsRealOrthogonal.supportsUnitary`, `Matrix.SupportsUnitary.isZeroOnePattern`,
  `Matrix.SupportsUnitary.hasNoZeroRowOrCol`, `Matrix.SupportsUnitary.isRowStronglyQuadrangular`,
  `Matrix.SupportsUnitary.isStronglyQuadrangular`, `Matrix.SupportsUnitary.isQuadrangular`.

## References

* Amrita Mandal, Bibhas Adhikari, *A characterization of orthogonal permutative matrices of
  order 4*, arXiv:2303.06467 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Zero-one patterns and nonzero patterns -/

section ZeroOnePattern
variable {m n m' n' : Type*}

/-- A natural-number matrix `M : Matrix m n ℕ` is a `(0,1)`-pattern if every entry is `0` or `1`. -/
def IsZeroOnePattern (M : Matrix m n ℕ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

/-- Definitional characterization of `Matrix.IsZeroOnePattern`. -/
theorem isZeroOnePattern_def (M : Matrix m n ℕ) :
    M.IsZeroOnePattern ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := by rfl

/-- Entrywise characterization of `Matrix.IsZeroOnePattern`. -/
@[simp, grind =] theorem isZeroOnePattern_iff (M : Matrix m n ℕ) :
    M.IsZeroOnePattern ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := by rfl

/-- Every entry of a `(0,1)`-pattern equals `0` or `1`. -/
theorem IsZeroOnePattern.eq_zero_or_eq_one {M : Matrix m n ℕ} (hM : M.IsZeroOnePattern)
    (i : m) (j : n) : M i j = 0 ∨ M i j = 1 := hM i j

/-- Every entry of a `(0,1)`-pattern is at most `1`. -/
theorem IsZeroOnePattern.le_one {M : Matrix m n ℕ} (hM : M.IsZeroOnePattern) (i : m) (j : n) :
    M i j ≤ 1 := by rcases hM i j with h | h <;> omega

/-- An entry of a `(0,1)`-pattern equals `1` if and only if it is nonzero. -/
theorem IsZeroOnePattern.eq_one_iff_ne_zero {M : Matrix m n ℕ} (hM : M.IsZeroOnePattern)
    {i : m} {j : n} : M i j = 1 ↔ M i j ≠ 0 := by rcases hM i j with h | h <;> simp [h]

/-- The zero matrix is a `(0,1)`-pattern. -/
theorem isZeroOnePattern_zero : (0 : Matrix m n ℕ).IsZeroOnePattern := fun _ _ ↦ Or.inl rfl

/-- Any submatrix of a `(0,1)`-pattern is a `(0,1)`-pattern. -/
theorem IsZeroOnePattern.submatrix {M : Matrix m n ℕ} (hM : M.IsZeroOnePattern)
    (f : m' → m) (g : n' → n) : (M.submatrix f g).IsZeroOnePattern := fun i j ↦ hM (f i) (g j)

/-- A matrix transpose is a `(0,1)`-pattern if and only if the original matrix is. -/
theorem isZeroOnePattern_transpose_iff (M : Matrix m n ℕ) :
    Mᵀ.IsZeroOnePattern ↔ M.IsZeroOnePattern := ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Transpose preservation of `Matrix.IsZeroOnePattern`. -/
theorem IsZeroOnePattern.transpose {M : Matrix m n ℕ} (hM : M.IsZeroOnePattern) :
    Mᵀ.IsZeroOnePattern := (isZeroOnePattern_transpose_iff M).mpr hM

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsZeroOnePattern`. -/
theorem isZeroOnePattern_reindex_iff (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℕ) :
    (reindex e₁ e₂ M).IsZeroOnePattern ↔ M.IsZeroOnePattern :=
  ⟨fun h i j ↦ by simpa using h (e₁ i) (e₂ j), fun h ↦ h.submatrix e₁.symm e₂.symm⟩

end ZeroOnePattern

section NonzeroPattern
variable {m n m' n' α β : Type*}

/-- The `(0,1)` nonzero pattern `M_A : Matrix m n ℕ` of a matrix `A : Matrix m n α`, equal to `0`
where `A i j = 0` and `1` where `A i j ≠ 0`, defined without `[DecidableEq α]`. -/
noncomputable def nonzeroPattern [Zero α] (A : Matrix m n α) : Matrix m n ℕ :=
  Matrix.of fun i j ↦ @ite ℕ (A i j = 0) (Classical.propDecidable _) 0 1

/-- Definitional characterization of `Matrix.nonzeroPattern`. -/
theorem nonzeroPattern_def [Zero α] (A : Matrix m n α) :
    A.nonzeroPattern = Matrix.of fun i j ↦ @ite ℕ (A i j = 0) (Classical.propDecidable _) 0 1 := by
  rfl

/-- Entrywise evaluation of `Matrix.nonzeroPattern`. -/
theorem nonzeroPattern_apply [Zero α] (A : Matrix m n α) (i : m) (j : n) :
    A.nonzeroPattern i j = @ite ℕ (A i j = 0) (Classical.propDecidable _) 0 1 := by rfl

/-- Entrywise `if`-`then`-`else` formula for `Matrix.nonzeroPattern` given decidability. -/
theorem nonzeroPattern_apply_ite [Zero α] (A : Matrix m n α) (i : m) (j : n)
    [Decidable (A i j = 0)] : A.nonzeroPattern i j = if A i j = 0 then 0 else 1 := by
  rw [nonzeroPattern_apply]; congr

/-- An entry of `A.nonzeroPattern` vanishes if and only if the entry of `A` vanishes. -/
@[simp, grind =] theorem nonzeroPattern_apply_eq_zero_iff [Zero α] (A : Matrix m n α) (i : m)
    (j : n) : A.nonzeroPattern i j = 0 ↔ A i j = 0 := by
  classical rw [nonzeroPattern_apply_ite]; split_ifs with h <;> simp [h]

/-- An entry of `A.nonzeroPattern` equals `1` if and only if the entry of `A` is nonzero. -/
@[simp, grind =] theorem nonzeroPattern_apply_eq_one_iff [Zero α] (A : Matrix m n α) (i : m)
    (j : n) : A.nonzeroPattern i j = 1 ↔ A i j ≠ 0 := by
  classical rw [nonzeroPattern_apply_ite]; split_ifs with h <;> simp [h]

/-- An entry of `A.nonzeroPattern` is nonzero if and only if the entry of `A` is nonzero. -/
theorem nonzeroPattern_apply_ne_zero_iff [Zero α] (A : Matrix m n α) (i : m) (j : n) :
    A.nonzeroPattern i j ≠ 0 ↔ A i j ≠ 0 := not_congr (nonzeroPattern_apply_eq_zero_iff A i j)

/-- The nonzero pattern of any matrix is a `(0,1)`-pattern. -/
theorem isZeroOnePattern_nonzeroPattern [Zero α] (A : Matrix m n α) :
    A.nonzeroPattern.IsZeroOnePattern := by
  intro i j; classical rw [nonzeroPattern_apply_ite]; split_ifs <;> simp

/-- The nonzero pattern of the zero matrix is the zero matrix. -/
@[simp] theorem nonzeroPattern_zero [Zero α] : (0 : Matrix m n α).nonzeroPattern = 0 := by
  ext i j; simp [nonzeroPattern_apply]

/-- Taking the nonzero pattern commutes with transposition. -/
@[simp] theorem nonzeroPattern_transpose [Zero α] (A : Matrix m n α) :
    Aᵀ.nonzeroPattern = A.nonzeroPatternᵀ := by rfl

/-- Taking the nonzero pattern commutes with `Matrix.submatrix`. -/
theorem nonzeroPattern_submatrix [Zero α] (A : Matrix m n α) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).nonzeroPattern = A.nonzeroPattern.submatrix f g := by rfl

/-- Taking the nonzero pattern commutes with `Matrix.reindex`. -/
theorem nonzeroPattern_reindex [Zero α] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n α) :
    (reindex e₁ e₂ A).nonzeroPattern = reindex e₁ e₂ A.nonzeroPattern := by rfl

/-- Left multiplication by a permutation matrix commutes with `Matrix.nonzeroPattern`. -/
theorem nonzeroPattern_permMatrix_mul {R : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] (σ : Equiv.Perm m) (A : Matrix m n R) :
    (σ.permMatrix R * A).nonzeroPattern = σ.permMatrix ℕ * A.nonzeroPattern := by
  ext i j
  rw [permMatrix_mul_apply, nonzeroPattern_apply, permMatrix_mul_apply, nonzeroPattern_apply]

/-- Right multiplication by a permutation matrix commutes with `Matrix.nonzeroPattern`. -/
theorem nonzeroPattern_mul_permMatrix {R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (A : Matrix m n R) (σ : Equiv.Perm n) :
    (A * σ.permMatrix R).nonzeroPattern = A.nonzeroPattern * σ.permMatrix ℕ := by
  ext i j
  rw [mul_permMatrix_apply, nonzeroPattern_apply, mul_permMatrix_apply, nonzeroPattern_apply]

/-- Taking the nonzero pattern commutes with block direct sums `Matrix.fromBlocks A₁ 0 0 A₂`. -/
theorem nonzeroPattern_fromBlocks_zero {m₁ m₂ n₁ n₂ : Type*} [Zero α]
    (A₁ : Matrix m₁ n₁ α) (A₂ : Matrix m₂ n₂ α) :
    (fromBlocks A₁ 0 0 A₂).nonzeroPattern =
      fromBlocks A₁.nonzeroPattern 0 0 A₂.nonzeroPattern := by
  ext (i | i) (j | j)
  · rfl
  · simp [nonzeroPattern_apply]
  · simp [nonzeroPattern_apply]
  · rfl

/-- Any map satisfying `f x = 0 ↔ x = 0` preserves `Matrix.nonzeroPattern`. -/
theorem nonzeroPattern_map_of_map_eq_zero_iff [Zero α] [Zero β] (A : Matrix m n α)
    {f : α → β} (hf : ∀ x, f x = 0 ↔ x = 0) :
    (A.map f).nonzeroPattern = A.nonzeroPattern := by
  ext i j; classical simp [nonzeroPattern_apply_ite, hf]

end NonzeroPattern

/-! ### 2. Weights, support, inner products, and strong quadrangularity -/

section WeightsAndInner
variable {m n m' n' : Type*}

/-- The weight `∑ j, M i j` of row `i` in `M : Matrix m n ℕ`. -/
def patternRowWeight [Fintype n] (M : Matrix m n ℕ) (i : m) : ℕ := ∑ j, M i j

/-- Definitional characterization of `Matrix.patternRowWeight`. -/
theorem patternRowWeight_def [Fintype n] (M : Matrix m n ℕ) :
    M.patternRowWeight = fun i ↦ ∑ j, M i j := by rfl

/-- Evaluation of `Matrix.patternRowWeight` at row `i`. -/
@[grind =] theorem patternRowWeight_apply [Fintype n] (M : Matrix m n ℕ) (i : m) :
    M.patternRowWeight i = ∑ j, M i j := by rfl

/-- The weight `∑ i, M i j` of column `j` in `M : Matrix m n ℕ`. -/
def patternColWeight [Fintype m] (M : Matrix m n ℕ) (j : n) : ℕ := ∑ i, M i j

/-- Definitional characterization of `Matrix.patternColWeight`. -/
theorem patternColWeight_def [Fintype m] (M : Matrix m n ℕ) :
    M.patternColWeight = fun j ↦ ∑ i, M i j := by rfl

/-- Evaluation of `Matrix.patternColWeight` at column `j`. -/
@[grind =] theorem patternColWeight_apply [Fintype m] (M : Matrix m n ℕ) (j : n) :
    M.patternColWeight j = ∑ i, M i j := by rfl

/-- Every row of the zero matrix has pattern row weight `0`. -/
@[simp] theorem patternRowWeight_zero [Fintype n] (i : m) :
    (0 : Matrix m n ℕ).patternRowWeight i = 0 := by simp [patternRowWeight_apply]

/-- Every column of the zero matrix has pattern column weight `0`. -/
@[simp] theorem patternColWeight_zero [Fintype m] (j : n) :
    (0 : Matrix m n ℕ).patternColWeight j = 0 := by simp [patternColWeight_apply]

/-- Row weights of `Mᵀ` coincide with column weights of `M`. -/
@[simp] theorem patternRowWeight_transpose [Fintype m] (M : Matrix m n ℕ) (j : n) :
    Mᵀ.patternRowWeight j = M.patternColWeight j := by rfl

/-- Column weights of `Mᵀ` coincide with row weights of `M`. -/
@[simp] theorem patternColWeight_transpose [Fintype n] (M : Matrix m n ℕ) (i : m) :
    Mᵀ.patternColWeight i = M.patternRowWeight i := by rfl

/-- Permuting columns by an equivalence preserves pattern row weights. -/
theorem patternRowWeight_submatrix_equiv [Fintype n] [Fintype n']
    (M : Matrix m n ℕ) (f : m' → m) (e : n' ≃ n) (i : m') :
    (M.submatrix f e).patternRowWeight i = M.patternRowWeight (f i) :=
  Equiv.sum_comp e fun j ↦ M (f i) j

/-- Permuting rows by an equivalence preserves pattern column weights. -/
theorem patternColWeight_submatrix_equiv [Fintype m] [Fintype m']
    (M : Matrix m n ℕ) (e : m' ≃ m) (g : n' → n) (j : n') :
    (M.submatrix e g).patternColWeight j = M.patternColWeight (g j) :=
  Equiv.sum_comp e fun i ↦ M i (g j)

/-- A pattern `M : Matrix m n ℕ` has *no zero row or column* if all row and column weights `≥ 1`. -/
def HasNoZeroRowOrCol [Fintype m] [Fintype n] (M : Matrix m n ℕ) : Prop :=
  (∀ i, 1 ≤ M.patternRowWeight i) ∧ (∀ j, 1 ≤ M.patternColWeight j)

/-- Definitional characterization of `Matrix.HasNoZeroRowOrCol`. -/
theorem hasNoZeroRowOrCol_def [Fintype m] [Fintype n] (M : Matrix m n ℕ) :
    M.HasNoZeroRowOrCol ↔ (∀ i, 1 ≤ M.patternRowWeight i) ∧ (∀ j, 1 ≤ M.patternColWeight j) := by
  rfl

/-- Characterization of `Matrix.HasNoZeroRowOrCol` in terms of row and column weights. -/
@[simp, grind =] theorem hasNoZeroRowOrCol_iff [Fintype m] [Fintype n] (M : Matrix m n ℕ) :
    M.HasNoZeroRowOrCol ↔ (∀ i, 1 ≤ M.patternRowWeight i) ∧ (∀ j, 1 ≤ M.patternColWeight j) := by
  rfl

/-- Every row of a pattern without zero rows or columns has weight at least `1`. -/
theorem HasNoZeroRowOrCol.one_le_patternRowWeight [Fintype m] [Fintype n] {M : Matrix m n ℕ}
    (h : M.HasNoZeroRowOrCol) (i : m) : 1 ≤ M.patternRowWeight i := h.1 i

/-- Every column of a pattern without zero rows or columns has weight at least `1`. -/
theorem HasNoZeroRowOrCol.one_le_patternColWeight [Fintype m] [Fintype n] {M : Matrix m n ℕ}
    (h : M.HasNoZeroRowOrCol) (j : n) : 1 ≤ M.patternColWeight j := h.2 j

/-- The pattern inner product `⟨R_i, R_k⟩ = ∑ j, M i j * M k j` of rows `i` and `k`. -/
def patternRowInner [Fintype n] (M : Matrix m n ℕ) (i k : m) : ℕ := ∑ j, M i j * M k j

/-- Definitional characterization of `Matrix.patternRowInner`. -/
theorem patternRowInner_def [Fintype n] (M : Matrix m n ℕ) :
    M.patternRowInner = fun i k ↦ ∑ j, M i j * M k j := by rfl

/-- Evaluation of `Matrix.patternRowInner` at rows `i` and `k`. -/
@[grind =] theorem patternRowInner_apply [Fintype n] (M : Matrix m n ℕ) (i k : m) :
    M.patternRowInner i k = ∑ j, M i j * M k j := by rfl

/-- The pattern inner product `⟨C_j, C_l⟩ = ∑ i, M i j * M i l` of columns `j` and `l`. -/
def patternColInner [Fintype m] (M : Matrix m n ℕ) (j l : n) : ℕ := ∑ i, M i j * M i l

/-- Definitional characterization of `Matrix.patternColInner`. -/
theorem patternColInner_def [Fintype m] (M : Matrix m n ℕ) :
    M.patternColInner = fun j l ↦ ∑ i, M i j * M i l := by rfl

/-- Evaluation of `Matrix.patternColInner` at columns `j` and `l`. -/
@[grind =] theorem patternColInner_apply [Fintype m] (M : Matrix m n ℕ) (j l : n) :
    M.patternColInner j l = ∑ i, M i j * M i l := by rfl

/-- Symmetry of `Matrix.patternRowInner`. -/
theorem patternRowInner_comm [Fintype n] (M : Matrix m n ℕ) (i k : m) :
    M.patternRowInner i k = M.patternRowInner k i := by simp only [patternRowInner_apply, mul_comm]

/-- Symmetry of `Matrix.patternColInner`. -/
theorem patternColInner_comm [Fintype m] (M : Matrix m n ℕ) (j l : n) :
    M.patternColInner j l = M.patternColInner l j := by simp only [patternColInner_apply, mul_comm]

/-- Row inner products of the zero matrix vanish. -/
@[simp] theorem patternRowInner_zero [Fintype n] (i k : m) :
    (0 : Matrix m n ℕ).patternRowInner i k = 0 := by simp [patternRowInner_apply]

/-- Column inner products of the zero matrix vanish. -/
@[simp] theorem patternColInner_zero [Fintype m] (j l : n) :
    (0 : Matrix m n ℕ).patternColInner j l = 0 := by simp [patternColInner_apply]

/-- Row inner products of `Mᵀ` coincide with column inner products of `M`. -/
@[simp] theorem patternRowInner_transpose [Fintype m] (M : Matrix m n ℕ) (j l : n) :
    Mᵀ.patternRowInner j l = M.patternColInner j l := by rfl

/-- Column inner products of `Mᵀ` coincide with row inner products of `M`. -/
@[simp] theorem patternColInner_transpose [Fintype n] (M : Matrix m n ℕ) (i k : m) :
    Mᵀ.patternColInner i k = M.patternRowInner i k := by rfl

/-- Permuting columns by an equivalence preserves pattern row inner products. -/
theorem patternRowInner_submatrix_equiv [Fintype n] [Fintype n']
    (M : Matrix m n ℕ) (f : m' → m) (e : n' ≃ n) (i k : m') :
    (M.submatrix f e).patternRowInner i k = M.patternRowInner (f i) (f k) :=
  Equiv.sum_comp e fun j ↦ M (f i) j * M (f k) j

/-- Permuting rows by an equivalence preserves pattern column inner products. -/
theorem patternColInner_submatrix_equiv [Fintype m] [Fintype m']
    (M : Matrix m n ℕ) (e : m' ≃ m) (g : n' → n) (j l : n') :
    (M.submatrix e g).patternColInner j l = M.patternColInner (g j) (g l) :=
  Equiv.sum_comp e fun i ↦ M i (g j) * M i (g l)

/-- A square pattern `M : Matrix n n ℕ` is *quadrangular* if distinct rows and distinct columns
have pattern inner product `≠ 1`. -/
def IsQuadrangular [Fintype n] (M : Matrix n n ℕ) : Prop :=
  (∀ i k, i ≠ k → M.patternRowInner i k ≠ 1) ∧ (∀ j l, j ≠ l → M.patternColInner j l ≠ 1)

/-- Definitional characterization of `Matrix.IsQuadrangular`. -/
theorem isQuadrangular_def [Fintype n] (M : Matrix n n ℕ) : M.IsQuadrangular ↔
    (∀ i k, i ≠ k → M.patternRowInner i k ≠ 1) ∧ (∀ j l, j ≠ l → M.patternColInner j l ≠ 1) := by
  rfl

/-- Characterization of `Matrix.IsQuadrangular` via row and column inner products. -/
@[simp, grind =] theorem isQuadrangular_iff [Fintype n] (M : Matrix n n ℕ) : M.IsQuadrangular ↔
    (∀ i k, i ≠ k → M.patternRowInner i k ≠ 1) ∧ (∀ j l, j ≠ l → M.patternColInner j l ≠ 1) := by
  rfl

/-- Distinct rows of a quadrangular pattern have inner product `≠ 1`. -/
theorem IsQuadrangular.patternRowInner_ne_one [Fintype n] {M : Matrix n n ℕ}
    (h : M.IsQuadrangular) {i k : n} (hik : i ≠ k) : M.patternRowInner i k ≠ 1 := h.1 i k hik

/-- Distinct columns of a quadrangular pattern have inner product `≠ 1`. -/
theorem IsQuadrangular.patternColInner_ne_one [Fintype n] {M : Matrix n n ℕ}
    (h : M.IsQuadrangular) {j l : n} (hjl : j ≠ l) : M.patternColInner j l ≠ 1 := h.2 j l hjl

/-- The set `T_{≥ 2}(S)` of columns whose sum over the row subset `S` is at least `2`. -/
def heavyCols [Fintype n] (M : Matrix m n ℕ) (S : Finset m) : Finset n :=
  Finset.univ.filter fun j ↦ 2 ≤ ∑ i ∈ S, M i j

/-- Definitional characterization of `Matrix.heavyCols`. -/
theorem heavyCols_def [Fintype n] (M : Matrix m n ℕ) (S : Finset m) :
    M.heavyCols S = Finset.univ.filter fun j ↦ 2 ≤ ∑ i ∈ S, M i j := by rfl

/-- Membership in `Matrix.heavyCols`. -/
@[simp, grind =] theorem mem_heavyCols_iff [Fintype n] (M : Matrix m n ℕ) (S : Finset m) (j : n) :
    j ∈ M.heavyCols S ↔ 2 ≤ ∑ i ∈ S, M i j := by simp [heavyCols_def]

/-- The heavy-column set of the empty row set is empty. -/
@[simp] theorem heavyCols_empty [Fintype n] (M : Matrix m n ℕ) : M.heavyCols ∅ = ∅ := by ext j; simp

/-- A pattern `M : Matrix m n ℕ` is *row strongly quadrangular* if every row subset `S` without
isolated rows satisfies `S.card ≤ (M.heavyCols S).card`. -/
def IsRowStronglyQuadrangular [Fintype n] (M : Matrix m n ℕ) : Prop :=
  ∀ S : Finset m, (∀ i ∈ S, ∃ i' ∈ S, i' ≠ i ∧ M.patternRowInner i i' ≠ 0) →
    S.card ≤ (M.heavyCols S).card

/-- Definitional characterization of `Matrix.IsRowStronglyQuadrangular`. -/
theorem isRowStronglyQuadrangular_def [Fintype n] (M : Matrix m n ℕ) :
    M.IsRowStronglyQuadrangular ↔ ∀ S : Finset m,
      (∀ i ∈ S, ∃ i' ∈ S, i' ≠ i ∧ M.patternRowInner i i' ≠ 0) →
        S.card ≤ (M.heavyCols S).card := by rfl

/-- Characterization of `Matrix.IsRowStronglyQuadrangular`. -/
@[simp, grind =] theorem isRowStronglyQuadrangular_iff [Fintype n] (M : Matrix m n ℕ) :
    M.IsRowStronglyQuadrangular ↔ ∀ S : Finset m,
      (∀ i ∈ S, ∃ i' ∈ S, i' ≠ i ∧ M.patternRowInner i i' ≠ 0) →
        S.card ≤ (M.heavyCols S).card := by rfl

/-- A pattern `M : Matrix m n ℕ` is *column strongly quadrangular* if `Mᵀ` is row strongly
quadrangular. -/
def IsColStronglyQuadrangular [Fintype m] (M : Matrix m n ℕ) : Prop :=
  Mᵀ.IsRowStronglyQuadrangular

/-- Definitional characterization of `Matrix.IsColStronglyQuadrangular`. -/
theorem isColStronglyQuadrangular_def [Fintype m] (M : Matrix m n ℕ) :
    M.IsColStronglyQuadrangular ↔ Mᵀ.IsRowStronglyQuadrangular := by rfl

/-- Characterization of `Matrix.IsColStronglyQuadrangular`. -/
@[simp, grind =] theorem isColStronglyQuadrangular_iff [Fintype m] (M : Matrix m n ℕ) :
    M.IsColStronglyQuadrangular ↔ Mᵀ.IsRowStronglyQuadrangular := by rfl

/-- A square pattern `M : Matrix n n ℕ` is *strongly quadrangular* if it is both row and column
strongly quadrangular. -/
def IsStronglyQuadrangular [Fintype n] (M : Matrix n n ℕ) : Prop :=
  M.IsRowStronglyQuadrangular ∧ M.IsColStronglyQuadrangular

/-- Definitional characterization of `Matrix.IsStronglyQuadrangular`. -/
theorem isStronglyQuadrangular_def [Fintype n] (M : Matrix n n ℕ) :
    M.IsStronglyQuadrangular ↔ M.IsRowStronglyQuadrangular ∧ M.IsColStronglyQuadrangular := by rfl

/-- Characterization of `Matrix.IsStronglyQuadrangular`. -/
@[simp, grind =] theorem isStronglyQuadrangular_iff [Fintype n] (M : Matrix n n ℕ) :
    M.IsStronglyQuadrangular ↔ M.IsRowStronglyQuadrangular ∧ M.IsColStronglyQuadrangular := by rfl

/-- Every strongly quadrangular pattern is row strongly quadrangular. -/
theorem IsStronglyQuadrangular.row [Fintype n] {M : Matrix n n ℕ}
    (h : M.IsStronglyQuadrangular) : M.IsRowStronglyQuadrangular := h.1

/-- Every strongly quadrangular pattern is column strongly quadrangular. -/
theorem IsStronglyQuadrangular.col [Fintype n] {M : Matrix n n ℕ}
    (h : M.IsStronglyQuadrangular) : M.IsColStronglyQuadrangular := h.2

/-- For a `(0,1)`-pattern, row strong quadrangularity forces distinct-row inner products `≠ 1`. -/
theorem IsRowStronglyQuadrangular.patternRowInner_ne_one [Fintype n]
    {M : Matrix m n ℕ} (hSQ : M.IsRowStronglyQuadrangular) (h01 : M.IsZeroOnePattern)
    {i k : m} (hik : i ≠ k) : M.patternRowInner i k ≠ 1 := by
  classical
  intro h1; let S : Finset m := {i, k}
  have hS_card : S.card = 2 := Finset.card_pair hik
  have hno_iso : ∀ x ∈ S, ∃ x' ∈ S, x' ≠ x ∧ M.patternRowInner x x' ≠ 0 := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨k, by simp [S], hik.symm, by omega⟩
    · exact ⟨i, by simp [S], hik, by rw [patternRowInner_comm]; omega⟩
  have hle := hSQ S hno_iso
  have hheavy : (M.heavyCols S).card = M.patternRowInner i k := by
    rw [patternRowInner_apply]
    have hmul : ∀ j : n, M i j * M k j = if j ∈ M.heavyCols S then 1 else 0 := by
      intro j
      have hmem : j ∈ M.heavyCols S ↔ 2 ≤ M i j + M k j := by
        rw [mem_heavyCols_iff, Finset.sum_pair hik]
      by_cases hj : j ∈ M.heavyCols S <;> simp only [hj, ↓reduceIte] <;> rw [hmem] at hj <;>
        rcases h01 i j with hi | hi <;> rcases h01 k j with hk | hk <;> simp [hi, hk] at hj ⊢
    simp_rw [hmul, Finset.sum_boole, Nat.cast_id]; congr 1; ext j; simp
  omega

/-- Every strongly quadrangular `(0,1)`-pattern is quadrangular. -/
theorem IsStronglyQuadrangular.isQuadrangular [Fintype n] {M : Matrix n n ℕ}
    (hSQ : M.IsStronglyQuadrangular) (h01 : M.IsZeroOnePattern) : M.IsQuadrangular :=
  ⟨fun _ _ hik ↦ hSQ.1.patternRowInner_ne_one h01 hik,
    fun _ _ hjl ↦ hSQ.2.patternRowInner_ne_one h01.transpose hjl⟩

end WeightsAndInner

section SupportAndPermEquiv
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A pattern `M : Matrix n n ℕ` *supports a unitary matrix* if `M = U.nonzeroPattern` for some
`U ∈ Matrix.unitaryGroup n ℂ`. -/
def SupportsUnitary (M : Matrix n n ℕ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup n ℂ, U.nonzeroPattern = M

/-- Definitional characterization of `Matrix.SupportsUnitary`. -/
theorem supportsUnitary_def (M : Matrix n n ℕ) :
    M.SupportsUnitary ↔ ∃ U ∈ Matrix.unitaryGroup n ℂ, U.nonzeroPattern = M := by rfl

/-- Characterization of `Matrix.SupportsUnitary`. -/
@[simp, grind =] theorem supportsUnitary_iff (M : Matrix n n ℕ) :
    M.SupportsUnitary ↔ ∃ U ∈ Matrix.unitaryGroup n ℂ, U.nonzeroPattern = M := by rfl

/-- A pattern `M : Matrix n n ℕ` *supports a real orthogonal matrix* if `M = A.nonzeroPattern` for
some `A ∈ Matrix.orthogonalGroup n ℝ`. -/
def SupportsRealOrthogonal (M : Matrix n n ℕ) : Prop :=
  ∃ A ∈ Matrix.orthogonalGroup n ℝ, A.nonzeroPattern = M

/-- Definitional characterization of `Matrix.SupportsRealOrthogonal`. -/
theorem supportsRealOrthogonal_def (M : Matrix n n ℕ) :
    M.SupportsRealOrthogonal ↔ ∃ A ∈ Matrix.orthogonalGroup n ℝ, A.nonzeroPattern = M := by rfl

/-- Characterization of `Matrix.SupportsRealOrthogonal`. -/
@[simp, grind =] theorem supportsRealOrthogonal_iff (M : Matrix n n ℕ) :
    M.SupportsRealOrthogonal ↔ ∃ A ∈ Matrix.orthogonalGroup n ℝ, A.nonzeroPattern = M := by rfl

/-- A pattern `M : Matrix n n ℕ` *supports a rational orthogonal matrix* if `M = A.nonzeroPattern`
for some `A ∈ Matrix.orthogonalGroup n ℚ`. -/
def SupportsRatOrthogonal (M : Matrix n n ℕ) : Prop :=
  ∃ A ∈ Matrix.orthogonalGroup n ℚ, A.nonzeroPattern = M

/-- Definitional characterization of `Matrix.SupportsRatOrthogonal`. -/
theorem supportsRatOrthogonal_def (M : Matrix n n ℕ) :
    M.SupportsRatOrthogonal ↔ ∃ A ∈ Matrix.orthogonalGroup n ℚ, A.nonzeroPattern = M := by rfl

/-- Characterization of `Matrix.SupportsRatOrthogonal`. -/
@[simp, grind =] theorem supportsRatOrthogonal_iff (M : Matrix n n ℕ) :
    M.SupportsRatOrthogonal ↔ ∃ A ∈ Matrix.orthogonalGroup n ℚ, A.nonzeroPattern = M := by rfl

end SupportAndPermEquiv

private lemma permMatrix_mul_mul_eq_submatrix {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (τ : Equiv.Perm n) (A : Matrix m n R) :
    σ.permMatrix R * A * τ.permMatrix R = A.submatrix σ τ.symm := by
  ext i j; rw [mul_permMatrix_apply, permMatrix_mul_apply, submatrix_apply]

/-- Over any nonassociative semiring, `Matrix.PermEquiv` holds if and only if `M'` is obtained from
`M` by left and right multiplication by permutation matrices. -/
theorem permEquiv_iff_exists_permMatrix_mul {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (M M' : Matrix m n R) :
    M.PermEquiv M' ↔ ∃ (σ : Equiv.Perm m) (τ : Equiv.Perm n),
      M' = σ.permMatrix R * M * τ.permMatrix R := by
  rw [permEquiv_iff]
  refine ⟨fun ⟨σ, τ, h⟩ ↦ ⟨σ, τ.symm, ?_⟩,
    fun ⟨σ, τ, h⟩ ↦ ⟨σ, τ.symm, h.trans (permMatrix_mul_mul_eq_submatrix σ τ M)⟩⟩
  rw [permMatrix_mul_mul_eq_submatrix, Equiv.symm_symm, h]

/-! ### 3. Basic invariances of support and strong quadrangularity -/

section Invariances

/-- Over any commutative star ring, `Uᴴ * U = 1` if and only if `U * Uᴴ = 1`. -/
theorem conjTranspose_mul_self_eq_one_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] (U : Matrix n n R) : Uᴴ * U = 1 ↔ U * Uᴴ = 1 := mul_eq_one_comm

private lemma card_heavyCols_reindex {m n m' n' : Type*} [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℕ) (S : Finset m') :
    ((reindex e₁ e₂ M).heavyCols S).card =
      (M.heavyCols (S.map e₁.symm.toEmbedding)).card := by
  have heq : (reindex e₁ e₂ M).heavyCols S =
      (M.heavyCols (S.map e₁.symm.toEmbedding)).map e₂.toEmbedding := by
    ext j; simp only [mem_heavyCols_iff, Finset.mem_map_equiv, reindex_apply, submatrix_apply,
      Finset.sum_map, Equiv.coe_toEmbedding]
  rw [heq, Finset.card_map]

private lemma IsRowStronglyQuadrangular.reindex {m n m' n' : Type*} [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') {M : Matrix m n ℕ} (hM : M.IsRowStronglyQuadrangular) :
    (Matrix.reindex e₁ e₂ M).IsRowStronglyQuadrangular := by
  intro S hS; rw [card_heavyCols_reindex, ← Finset.card_map e₁.symm.toEmbedding]
  refine hM _ fun i hi ↦ ?_
  rw [Finset.mem_map_equiv, Equiv.symm_symm] at hi
  obtain ⟨x', hx'S, hx'ne, hx'inn⟩ := hS (e₁ i) hi
  refine ⟨e₁.symm x', by simpa using hx'S, fun h ↦ hx'ne (by simpa using congrArg e₁ h), ?_⟩
  simpa [reindex_apply, patternRowInner_submatrix_equiv] using hx'inn

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsRowStronglyQuadrangular`. -/
theorem isRowStronglyQuadrangular_reindex_iff {m n m' n' : Type*} [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℕ) :
    (reindex e₁ e₂ M).IsRowStronglyQuadrangular ↔ M.IsRowStronglyQuadrangular :=
  ⟨fun h ↦ by simpa using h.reindex e₁.symm e₂.symm, fun h ↦ h.reindex e₁ e₂⟩

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsColStronglyQuadrangular`. -/
theorem isColStronglyQuadrangular_reindex_iff {m n m' n' : Type*} [Fintype m] [Fintype m']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℕ) :
    (reindex e₁ e₂ M).IsColStronglyQuadrangular ↔ M.IsColStronglyQuadrangular :=
  isRowStronglyQuadrangular_reindex_iff e₂ e₁ Mᵀ

section CombinatorialInvariance
variable {m n m' n' n₁ n₂ : Type*}
  [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Fintype n₁] [Fintype n₂]

/-- Transposition preserves `Matrix.HasNoZeroRowOrCol`. -/
theorem hasNoZeroRowOrCol_transpose_iff (M : Matrix m n ℕ) :
    Mᵀ.HasNoZeroRowOrCol ↔ M.HasNoZeroRowOrCol := and_comm

/-- Reindexing rows and columns by equivalences preserves `Matrix.HasNoZeroRowOrCol`. -/
theorem hasNoZeroRowOrCol_reindex_iff (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℕ) :
    (reindex e₁ e₂ M).HasNoZeroRowOrCol ↔ M.HasNoZeroRowOrCol := by
  simp only [hasNoZeroRowOrCol_iff, reindex_apply, patternRowWeight_submatrix_equiv,
    patternColWeight_submatrix_equiv, e₁.symm.forall_congr_left, e₂.symm.forall_congr_left,
    Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Transposition preserves `Matrix.IsQuadrangular`. -/
theorem isQuadrangular_transpose_iff (M : Matrix n₁ n₁ ℕ) :
    Mᵀ.IsQuadrangular ↔ M.IsQuadrangular := and_comm

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsQuadrangular`. -/
theorem isQuadrangular_reindex_iff (e₁ e₂ : n₁ ≃ n₂) (M : Matrix n₁ n₁ ℕ) :
    (reindex e₁ e₂ M).IsQuadrangular ↔ M.IsQuadrangular := by
  refine ⟨fun h ↦ ⟨fun i k hik ↦ ?_, fun j l hjl ↦ ?_⟩,
    fun h ↦ ⟨fun i k hik ↦ ?_, fun j l hjl ↦ ?_⟩⟩
  · simpa [reindex_apply, patternRowInner_submatrix_equiv] using
      h.1 (e₁ i) (e₁ k) (e₁.injective.ne hik)
  · simpa [reindex_apply, patternColInner_submatrix_equiv] using
      h.2 (e₂ j) (e₂ l) (e₂.injective.ne hjl)
  · simpa [reindex_apply, patternRowInner_submatrix_equiv] using
      h.1 (e₁.symm i) (e₁.symm k) (e₁.symm.injective.ne hik)
  · simpa [reindex_apply, patternColInner_submatrix_equiv] using
      h.2 (e₂.symm j) (e₂.symm l) (e₂.symm.injective.ne hjl)

/-- Transposition preserves `Matrix.IsStronglyQuadrangular`. -/
theorem isStronglyQuadrangular_transpose_iff (M : Matrix n₁ n₁ ℕ) :
    Mᵀ.IsStronglyQuadrangular ↔ M.IsStronglyQuadrangular := and_comm

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsStronglyQuadrangular`. -/
theorem isStronglyQuadrangular_reindex_iff (e₁ e₂ : n₁ ≃ n₂) (M : Matrix n₁ n₁ ℕ) :
    (reindex e₁ e₂ M).IsStronglyQuadrangular ↔ M.IsStronglyQuadrangular :=
  and_congr (isRowStronglyQuadrangular_reindex_iff e₁ e₂ M)
    (isColStronglyQuadrangular_reindex_iff e₁ e₂ M)

end CombinatorialInvariance

section SupportInvariance
variable {n n₁ n₂ : Type*}
  [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

private lemma exists_mem_unitaryGroup_transpose_iff {R : Type*} [CommRing R] [StarRing R]
    (M : Matrix n n ℕ) :
    (∃ U ∈ unitaryGroup n R, U.nonzeroPattern = Mᵀ) ↔
      ∃ U ∈ unitaryGroup n R, U.nonzeroPattern = M := by
  refine ⟨fun ⟨U, hU, hpat⟩ ↦ ⟨Uᵀ, transpose_mem_unitaryGroup_iff.mpr hU, ?_⟩,
    fun ⟨U, hU, hpat⟩ ↦ ⟨Uᵀ, transpose_mem_unitaryGroup_iff.mpr hU, ?_⟩⟩
  · rw [nonzeroPattern_transpose, hpat, transpose_transpose]
  · rw [nonzeroPattern_transpose, hpat]

private lemma exists_mem_unitaryGroup_reindex_iff {R : Type*} [CommRing R] [StarRing R]
    (e₁ e₂ : n₁ ≃ n₂) (M : Matrix n₁ n₁ ℕ) :
    (∃ U ∈ unitaryGroup n₂ R, U.nonzeroPattern = reindex e₁ e₂ M) ↔
      ∃ U ∈ unitaryGroup n₁ R, U.nonzeroPattern = M := by
  refine ⟨fun ⟨U, hU, hpat⟩ ↦ ⟨reindex e₁.symm e₂.symm U, submatrix_equiv_mem_unitary.mpr hU, ?_⟩,
    fun ⟨U, hU, hpat⟩ ↦ ⟨reindex e₁ e₂ U, submatrix_equiv_mem_unitary.mpr hU, ?_⟩⟩
  · rw [nonzeroPattern_reindex, hpat, reindex_apply, reindex_apply, submatrix_submatrix,
      Equiv.symm_symm, Equiv.symm_symm, Equiv.symm_comp_self, Equiv.symm_comp_self,
      submatrix_id_id]
  · rw [nonzeroPattern_reindex, hpat]

/-- Transposition preserves `Matrix.SupportsUnitary`. -/
theorem supportsUnitary_transpose_iff (M : Matrix n n ℕ) :
    Mᵀ.SupportsUnitary ↔ M.SupportsUnitary := exists_mem_unitaryGroup_transpose_iff M

/-- Transposition preserves `Matrix.SupportsRealOrthogonal`. -/
theorem supportsRealOrthogonal_transpose_iff (M : Matrix n n ℕ) :
    Mᵀ.SupportsRealOrthogonal ↔ M.SupportsRealOrthogonal := by
  let _ := starRingOfComm (R := ℝ); exact exists_mem_unitaryGroup_transpose_iff M

/-- Transposition preserves `Matrix.SupportsRatOrthogonal`. -/
theorem supportsRatOrthogonal_transpose_iff (M : Matrix n n ℕ) :
    Mᵀ.SupportsRatOrthogonal ↔ M.SupportsRatOrthogonal := by
  let _ := starRingOfComm (R := ℚ); exact exists_mem_unitaryGroup_transpose_iff M

/-- Reindexing rows and columns by equivalences preserves `Matrix.SupportsUnitary`. -/
theorem supportsUnitary_reindex_iff (e₁ e₂ : n₁ ≃ n₂) (M : Matrix n₁ n₁ ℕ) :
    (reindex e₁ e₂ M).SupportsUnitary ↔ M.SupportsUnitary :=
  exists_mem_unitaryGroup_reindex_iff e₁ e₂ M

/-- Reindexing rows and columns by equivalences preserves `Matrix.SupportsRealOrthogonal`. -/
theorem supportsRealOrthogonal_reindex_iff (e₁ e₂ : n₁ ≃ n₂) (M : Matrix n₁ n₁ ℕ) :
    (reindex e₁ e₂ M).SupportsRealOrthogonal ↔ M.SupportsRealOrthogonal := by
  let _ := starRingOfComm (R := ℝ); exact exists_mem_unitaryGroup_reindex_iff e₁ e₂ M

/-- Reindexing rows and columns by equivalences preserves `Matrix.SupportsRatOrthogonal`. -/
theorem supportsRatOrthogonal_reindex_iff (e₁ e₂ : n₁ ≃ n₂) (M : Matrix n₁ n₁ ℕ) :
    (reindex e₁ e₂ M).SupportsRatOrthogonal ↔ M.SupportsRatOrthogonal := by
  let _ := starRingOfComm (R := ℚ); exact exists_mem_unitaryGroup_reindex_iff e₁ e₂ M

end SupportInvariance

section PermEquivTransfer

private lemma PermEquiv.prop_iff {m n α : Type*} {P : Matrix m n α → Prop}
    (hre : ∀ (e₁ : Equiv.Perm m) (e₂ : Equiv.Perm n) (A : Matrix m n α),
      P (reindex e₁ e₂ A) ↔ P A)
    {M M' : Matrix m n α} (h : M.PermEquiv M') : P M ↔ P M' := by
  obtain ⟨σ, τ, rfl⟩ := (permEquiv_iff M M').mp h
  exact (hre σ.symm τ.symm M).symm

/-- Permutation equivalence preserves `Matrix.IsZeroOnePattern`. -/
theorem PermEquiv.isZeroOnePattern_iff {m n : Type*} {M M' : Matrix m n ℕ}
    (h : M.PermEquiv M') : M.IsZeroOnePattern ↔ M'.IsZeroOnePattern :=
  h.prop_iff isZeroOnePattern_reindex_iff

/-- Permutation equivalence preserves `Matrix.HasNoZeroRowOrCol`. -/
theorem PermEquiv.hasNoZeroRowOrCol_iff {m n : Type*} [Fintype m] [Fintype n]
    {M M' : Matrix m n ℕ} (h : M.PermEquiv M') :
    M.HasNoZeroRowOrCol ↔ M'.HasNoZeroRowOrCol :=
  h.prop_iff hasNoZeroRowOrCol_reindex_iff

/-- Permutation equivalence preserves `Matrix.IsQuadrangular`. -/
theorem PermEquiv.isQuadrangular_iff {n : Type*} [Fintype n] {M M' : Matrix n n ℕ}
    (h : M.PermEquiv M') : M.IsQuadrangular ↔ M'.IsQuadrangular :=
  h.prop_iff isQuadrangular_reindex_iff

/-- Permutation equivalence preserves `Matrix.IsRowStronglyQuadrangular`. -/
theorem PermEquiv.isRowStronglyQuadrangular_iff {m n : Type*} [Fintype n]
    {M M' : Matrix m n ℕ} (h : M.PermEquiv M') :
    M.IsRowStronglyQuadrangular ↔ M'.IsRowStronglyQuadrangular :=
  h.prop_iff isRowStronglyQuadrangular_reindex_iff

/-- Permutation equivalence preserves `Matrix.IsColStronglyQuadrangular`. -/
theorem PermEquiv.isColStronglyQuadrangular_iff {m n : Type*} [Fintype m]
    {M M' : Matrix m n ℕ} (h : M.PermEquiv M') :
    M.IsColStronglyQuadrangular ↔ M'.IsColStronglyQuadrangular :=
  h.prop_iff isColStronglyQuadrangular_reindex_iff

/-- Permutation equivalence preserves `Matrix.IsStronglyQuadrangular`. -/
theorem PermEquiv.isStronglyQuadrangular_iff {n : Type*} [Fintype n] {M M' : Matrix n n ℕ}
    (h : M.PermEquiv M') : M.IsStronglyQuadrangular ↔ M'.IsStronglyQuadrangular :=
  h.prop_iff isStronglyQuadrangular_reindex_iff

/-- Permutation equivalence preserves `Matrix.SupportsUnitary`. -/
theorem PermEquiv.supportsUnitary_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M M' : Matrix n n ℕ} (h : M.PermEquiv M') : M.SupportsUnitary ↔ M'.SupportsUnitary :=
  h.prop_iff supportsUnitary_reindex_iff

/-- Permutation equivalence preserves `Matrix.SupportsRealOrthogonal`. -/
theorem PermEquiv.supportsRealOrthogonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M M' : Matrix n n ℕ} (h : M.PermEquiv M') :
    M.SupportsRealOrthogonal ↔ M'.SupportsRealOrthogonal :=
  h.prop_iff supportsRealOrthogonal_reindex_iff

/-- Permutation equivalence preserves `Matrix.SupportsRatOrthogonal`. -/
theorem PermEquiv.supportsRatOrthogonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M M' : Matrix n n ℕ} (h : M.PermEquiv M') :
    M.SupportsRatOrthogonal ↔ M'.SupportsRatOrthogonal :=
  h.prop_iff supportsRatOrthogonal_reindex_iff

end PermEquivTransfer

section DirectSum
variable {m₁ m₂ n₁ n₂ : Type*}

/-- A block direct sum is a `(0,1)`-pattern if and only if both diagonal blocks are. -/
theorem isZeroOnePattern_fromBlocks_zero_iff (M₁ : Matrix m₁ n₁ ℕ) (M₂ : Matrix m₂ n₂ ℕ) :
    (fromBlocks M₁ 0 0 M₂).IsZeroOnePattern ↔ M₁.IsZeroOnePattern ∧ M₂.IsZeroOnePattern :=
  ⟨fun h ↦ ⟨fun i j ↦ h (.inl i) (.inl j), fun i j ↦ h (.inr i) (.inr j)⟩,
    fun ⟨h₁, h₂⟩ i j ↦ by cases i <;> cases j; exacts [h₁ _ _, Or.inl rfl, Or.inl rfl, h₂ _ _]⟩

/-- A block direct sum has no zero row or column if and only if both diagonal blocks do. -/
theorem hasNoZeroRowOrCol_fromBlocks_zero_iff [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix m₁ n₁ ℕ) (M₂ : Matrix m₂ n₂ ℕ) :
    (fromBlocks M₁ 0 0 M₂).HasNoZeroRowOrCol ↔
      M₁.HasNoZeroRowOrCol ∧ M₂.HasNoZeroRowOrCol := by
  refine ⟨fun ⟨hr, hc⟩ ↦ ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩,
    fun ⟨⟨hr₁, hc₁⟩, ⟨hr₂, hc₂⟩⟩ ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · simpa [patternRowWeight_apply, Fintype.sum_sum_type] using hr (.inl i)
  · simpa [patternColWeight_apply, Fintype.sum_sum_type] using hc (.inl j)
  · simpa [patternRowWeight_apply, Fintype.sum_sum_type] using hr (.inr i)
  · simpa [patternColWeight_apply, Fintype.sum_sum_type] using hc (.inr j)
  · rcases x with i | i
    · simpa [patternRowWeight_apply, Fintype.sum_sum_type] using hr₁ i
    · simpa [patternRowWeight_apply, Fintype.sum_sum_type] using hr₂ i
  · rcases y with j | j
    · simpa [patternColWeight_apply, Fintype.sum_sum_type] using hc₁ j
    · simpa [patternColWeight_apply, Fintype.sum_sum_type] using hc₂ j

private lemma patternRowInner_fromBlocks_zero [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix m₁ n₁ ℕ) (M₂ : Matrix m₂ n₂ ℕ) :
    (∀ i₁ k₁, (fromBlocks M₁ 0 0 M₂).patternRowInner (.inl i₁) (.inl k₁) =
        M₁.patternRowInner i₁ k₁) ∧
      (∀ i₂ k₂, (fromBlocks M₁ 0 0 M₂).patternRowInner (.inr i₂) (.inr k₂) =
        M₂.patternRowInner i₂ k₂) ∧
      (∀ i₁ k₂, (fromBlocks M₁ 0 0 M₂).patternRowInner (.inl i₁) (.inr k₂) = 0) ∧
      (∀ i₂ k₁, (fromBlocks M₁ 0 0 M₂).patternRowInner (.inr i₂) (.inl k₁) = 0) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
    simp [patternRowInner_apply, Fintype.sum_sum_type]

private lemma isQuadrangular_row_fromBlocks_zero_iff [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix m₁ n₁ ℕ) (M₂ : Matrix m₂ n₂ ℕ) :
    (∀ i k : m₁ ⊕ m₂, i ≠ k → (fromBlocks M₁ 0 0 M₂).patternRowInner i k ≠ 1) ↔
      (∀ i k : m₁, i ≠ k → M₁.patternRowInner i k ≠ 1) ∧
        (∀ i k : m₂, i ≠ k → M₂.patternRowInner i k ≠ 1) := by
  have hrow := patternRowInner_fromBlocks_zero M₁ M₂
  refine ⟨fun h ↦ ⟨fun i k hik ↦ by simpa [hrow.1] using h (.inl i) (.inl k) (by simp [hik]),
      fun i k hik ↦ by simpa [hrow.2.1] using h (.inr i) (.inr k) (by simp [hik])⟩,
    fun ⟨h₁, h₂⟩ i k hik ↦ ?_⟩
  rcases i with i | i <;> rcases k with k | k
  · simpa [hrow.1] using h₁ i k (by simpa using hik)
  · simp [hrow.2.2.1]
  · simp [hrow.2.2.2]
  · simpa [hrow.2.1] using h₂ i k (by simpa using hik)

/-- A block direct sum is quadrangular if and only if both diagonal blocks are quadrangular. -/
theorem isQuadrangular_fromBlocks_zero_iff [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix n₁ n₁ ℕ) (M₂ : Matrix n₂ n₂ ℕ) :
    (fromBlocks M₁ 0 0 M₂).IsQuadrangular ↔ M₁.IsQuadrangular ∧ M₂.IsQuadrangular := by
  have hr := isQuadrangular_row_fromBlocks_zero_iff M₁ M₂
  have hc : (∀ j l : n₁ ⊕ n₂, j ≠ l → (fromBlocks M₁ 0 0 M₂).patternColInner j l ≠ 1) ↔
      (∀ j l : n₁, j ≠ l → M₁.patternColInner j l ≠ 1) ∧
        (∀ j l : n₂, j ≠ l → M₂.patternColInner j l ≠ 1) := by
    simpa only [← patternRowInner_transpose, fromBlocks_transpose, transpose_zero] using
      isQuadrangular_row_fromBlocks_zero_iff M₁ᵀ M₂ᵀ
  rw [isQuadrangular_iff, isQuadrangular_iff, isQuadrangular_iff, hr, hc]; tauto

private lemma heavyCols_fromBlocks_zero [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix m₁ n₁ ℕ) (M₂ : Matrix m₂ n₂ ℕ) (S : Finset (m₁ ⊕ m₂)) :
    (fromBlocks M₁ 0 0 M₂).heavyCols S =
      (M₁.heavyCols S.toLeft).disjSum (M₂.heavyCols S.toRight) := by
  have hsumL : ∀ j : n₁, ∑ x ∈ S, fromBlocks M₁ 0 0 M₂ x (.inl j) = ∑ i ∈ S.toLeft, M₁ i j := by
    intro j
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S), ← Finset.map_inl_disjUnion_map_inr]
    rw [Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]; simp
  have hsumR : ∀ j : n₂, ∑ x ∈ S, fromBlocks M₁ 0 0 M₂ x (.inr j) = ∑ i ∈ S.toRight, M₂ i j := by
    intro j
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S), ← Finset.map_inl_disjUnion_map_inr]
    rw [Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]; simp
  ext (j | j) <;> simp [hsumL, hsumR]

/-- A block direct sum is row strongly quadrangular if and only if both diagonal blocks are. -/
theorem isRowStronglyQuadrangular_fromBlocks_zero_iff [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix m₁ n₁ ℕ) (M₂ : Matrix m₂ n₂ ℕ) :
    (fromBlocks M₁ 0 0 M₂).IsRowStronglyQuadrangular ↔
      M₁.IsRowStronglyQuadrangular ∧ M₂.IsRowStronglyQuadrangular := by
  have hrow := patternRowInner_fromBlocks_zero M₁ M₂
  refine ⟨fun h ↦ ⟨fun S₁ hS₁ ↦ ?_, fun S₂ hS₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ S hS ↦ ?_⟩
  · have hle := h (S₁.disjSum ∅) fun x hx ↦ by
      rcases x with i | i
      · obtain ⟨i', hi'S, hi'ne, hi'inn⟩ := hS₁ i (Finset.inl_mem_disjSum.mp hx)
        exact ⟨.inl i', by simpa using hi'S, by simp [hi'ne], by simpa [hrow.1] using hi'inn⟩
      · simp at hx
    rw [heavyCols_fromBlocks_zero, Finset.toLeft_disjSum, Finset.toRight_disjSum,
      heavyCols_empty, Finset.card_disjSum, Finset.card_disjSum, Finset.card_empty,
      Finset.card_empty, add_zero, add_zero] at hle; exact hle
  · have hle := h ((∅ : Finset m₁).disjSum S₂) fun x hx ↦ by
      rcases x with i | i
      · simp at hx
      · obtain ⟨i', hi'S, hi'ne, hi'inn⟩ := hS₂ i (Finset.inr_mem_disjSum.mp hx)
        exact ⟨.inr i', by simpa using hi'S, by simp [hi'ne], by simpa [hrow.2.1] using hi'inn⟩
    rw [heavyCols_fromBlocks_zero, Finset.toLeft_disjSum, Finset.toRight_disjSum,
      heavyCols_empty, Finset.card_disjSum, Finset.card_disjSum, Finset.card_empty,
      Finset.card_empty, zero_add, zero_add] at hle; exact hle
  · rw [← Finset.card_toLeft_add_card_toRight (u := S), heavyCols_fromBlocks_zero,
      Finset.card_disjSum]
    refine Nat.add_le_add (h₁ S.toLeft fun i hi ↦ ?_) (h₂ S.toRight fun i hi ↦ ?_)
    · obtain ⟨x', hx'S, hx'ne, hx'inn⟩ := hS (.inl i) (Finset.mem_toLeft.mp hi)
      rcases x' with i' | i'
      · exact ⟨i', Finset.mem_toLeft.mpr hx'S, fun heq ↦ hx'ne (congrArg Sum.inl heq),
          by simpa [hrow.1] using hx'inn⟩
      · simp [hrow.2.2.1] at hx'inn
    · obtain ⟨x', hx'S, hx'ne, hx'inn⟩ := hS (.inr i) (Finset.mem_toRight.mp hi)
      rcases x' with i' | i'
      · simp [hrow.2.2.2] at hx'inn
      · exact ⟨i', Finset.mem_toRight.mpr hx'S, fun heq ↦ hx'ne (congrArg Sum.inr heq),
          by simpa [hrow.2.1] using hx'inn⟩

/-- A block direct sum is column strongly quadrangular if and only if both diagonal blocks are. -/
theorem isColStronglyQuadrangular_fromBlocks_zero_iff [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix m₁ n₁ ℕ) (M₂ : Matrix m₂ n₂ ℕ) :
    (fromBlocks M₁ 0 0 M₂).IsColStronglyQuadrangular ↔
      M₁.IsColStronglyQuadrangular ∧ M₂.IsColStronglyQuadrangular := by
  rw [isColStronglyQuadrangular_iff, isColStronglyQuadrangular_iff, isColStronglyQuadrangular_iff,
    fromBlocks_transpose, transpose_zero, transpose_zero,
    isRowStronglyQuadrangular_fromBlocks_zero_iff]

/-- A block direct sum is strongly quadrangular if and only if both diagonal blocks are. -/
theorem isStronglyQuadrangular_fromBlocks_zero_iff [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix n₁ n₁ ℕ) (M₂ : Matrix n₂ n₂ ℕ) :
    (fromBlocks M₁ 0 0 M₂).IsStronglyQuadrangular ↔
      M₁.IsStronglyQuadrangular ∧ M₂.IsStronglyQuadrangular := by
  rw [isStronglyQuadrangular_iff, isStronglyQuadrangular_iff, isStronglyQuadrangular_iff,
    isRowStronglyQuadrangular_fromBlocks_zero_iff, isColStronglyQuadrangular_fromBlocks_zero_iff]
  tauto

section SupportFromBlocks
variable [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {M₁ : Matrix n₁ n₁ ℕ} {M₂ : Matrix n₂ n₂ ℕ}

private lemma exists_mem_unitaryGroup_fromBlocks_zero {R : Type*} [CommRing R] [StarRing R]
    (h₁ : ∃ U ∈ unitaryGroup n₁ R, U.nonzeroPattern = M₁)
    (h₂ : ∃ U ∈ unitaryGroup n₂ R, U.nonzeroPattern = M₂) :
    ∃ U ∈ unitaryGroup (n₁ ⊕ n₂) R, U.nonzeroPattern = fromBlocks M₁ 0 0 M₂ := by
  obtain ⟨U₁, hU₁, rfl⟩ := h₁; obtain ⟨U₂, hU₂, rfl⟩ := h₂
  refine ⟨fromBlocks U₁ 0 0 U₂, ?_, nonzeroPattern_fromBlocks_zero U₁ U₂⟩
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU₁ hU₂ ⊢
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hU₁, hU₂]

/-- Block direct sums preserve `Matrix.SupportsUnitary`. -/
theorem SupportsUnitary.fromBlocks_zero (h₁ : M₁.SupportsUnitary) (h₂ : M₂.SupportsUnitary) :
    (fromBlocks M₁ 0 0 M₂).SupportsUnitary := exists_mem_unitaryGroup_fromBlocks_zero h₁ h₂

/-- Block direct sums preserve `Matrix.SupportsRealOrthogonal`. -/
theorem SupportsRealOrthogonal.fromBlocks_zero
    (h₁ : M₁.SupportsRealOrthogonal) (h₂ : M₂.SupportsRealOrthogonal) :
    (fromBlocks M₁ 0 0 M₂).SupportsRealOrthogonal := by
  let _ := starRingOfComm (R := ℝ); exact exists_mem_unitaryGroup_fromBlocks_zero h₁ h₂

/-- Block direct sums preserve `Matrix.SupportsRatOrthogonal`. -/
theorem SupportsRatOrthogonal.fromBlocks_zero
    (h₁ : M₁.SupportsRatOrthogonal) (h₂ : M₂.SupportsRatOrthogonal) :
    (fromBlocks M₁ 0 0 M₂).SupportsRatOrthogonal := by
  let _ := starRingOfComm (R := ℚ); exact exists_mem_unitaryGroup_fromBlocks_zero h₁ h₂

end SupportFromBlocks
end DirectSum
end Invariances

/-! ### 4. Necessary combinatorial conditions for unitary support -/

section NecessaryConditions
variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℕ}

/-- Every pattern supporting a rational orthogonal matrix also supports a real orthogonal matrix. -/
theorem SupportsRatOrthogonal.supportsRealOrthogonal (h : M.SupportsRatOrthogonal) :
    M.SupportsRealOrthogonal := by
  obtain ⟨A, hA, rfl⟩ := h; refine ⟨(Rat.castHom ℝ).mapMatrix A, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff] at hA ⊢
    have htr : ((Rat.castHom ℝ).mapMatrix A)ᵀ = (Rat.castHom ℝ).mapMatrix Aᵀ := by ext i j; rfl
    rw [htr, ← map_mul, hA, map_one]
  · exact nonzeroPattern_map_of_map_eq_zero_iff A fun _ ↦ Rat.cast_eq_zero

/-- Every pattern supporting a real orthogonal matrix also supports a unitary matrix over `ℂ`. -/
theorem SupportsRealOrthogonal.supportsUnitary (h : M.SupportsRealOrthogonal) :
    M.SupportsUnitary := by
  obtain ⟨A, hA, rfl⟩ := h; refine ⟨Complex.ofRealHom.mapMatrix A, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff] at hA; rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hconj : (Complex.ofRealHom.mapMatrix A)ᴴ = Complex.ofRealHom.mapMatrix Aᵀ := by
      ext i j; simp [conjTranspose_apply, transpose_apply, RingHom.mapMatrix_apply, map_apply]
    rw [hconj, ← map_mul, hA, map_one]
  · exact nonzeroPattern_map_of_map_eq_zero_iff A fun _ ↦ Complex.ofReal_eq_zero

/-- Any pattern supporting a unitary matrix is a `(0,1)`-pattern. -/
theorem SupportsUnitary.isZeroOnePattern (h : M.SupportsUnitary) : M.IsZeroOnePattern := by
  obtain ⟨U, _, rfl⟩ := h; exact isZeroOnePattern_nonzeroPattern U

/-- Any pattern supporting a unitary matrix has no zero row or column. -/
theorem SupportsUnitary.hasNoZeroRowOrCol (h : M.SupportsUnitary) : M.HasNoZeroRowOrCol := by
  obtain ⟨U, hU, rfl⟩ := h
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hU'U : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hii : ∑ j, U i j * star (U i j) = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hUU i) i
    have hex : ∃ j, U i j ≠ 0 := by by_contra! hall; simp [hall] at hii
    obtain ⟨j, hj⟩ := hex
    rw [patternRowWeight_apply, ← (nonzeroPattern_apply_eq_one_iff U i j).mpr hj]
    exact Finset.single_le_sum (f := fun y ↦ U.nonzeroPattern i y)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  · have hjj : ∑ i, star (U i j) * U i j = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hU'U j) j
    have hex : ∃ i, U i j ≠ 0 := by by_contra! hall; simp [hall] at hjj
    obtain ⟨i, hi⟩ := hex
    rw [patternColWeight_apply, ← (nonzeroPattern_apply_eq_one_iff U i j).mpr hi]
    exact Finset.single_le_sum (f := fun x ↦ U.nonzeroPattern x j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Any pattern supporting a unitary matrix is row strongly quadrangular: for a subset `S` of rows
with no isolated row in `S`, the restrictions of the rows in `S` to `M.heavyCols S` are nonzero and
pairwise orthogonal in `ℂ^(M.heavyCols S)`, hence `ℂ`-linearly independent. -/
theorem SupportsUnitary.isRowStronglyQuadrangular (h : M.SupportsUnitary) :
    M.IsRowStronglyQuadrangular := by
  obtain ⟨U, hU, rfl⟩ := h
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  intro S hS; let T : Finset n := U.nonzeroPattern.heavyCols S
  let v : S → (T → ℂ) := fun i j ↦ U i.val j.val
  have hv_norm_ne_zero : ∀ i : S, ∑ j : T, v i j * star (v i j) ≠ 0 := fun i ↦ by
    obtain ⟨i', hi'S, hi'ne, hinn⟩ := hS i.val i.property
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinn
    have hij₀ : U.nonzeroPattern i.val j₀ = 1 :=
      (isZeroOnePattern_nonzeroPattern U i.val j₀).resolve_left fun h0 ↦ by simp [h0] at hj₀
    have hi'j₀ : U.nonzeroPattern i' j₀ = 1 :=
      (isZeroOnePattern_nonzeroPattern U i' j₀).resolve_left fun h0 ↦ by simp [h0] at hj₀
    have hj₀T : j₀ ∈ T := by
      rw [mem_heavyCols_iff]
      have hsub : ({i.val, i'} : Finset n) ⊆ S := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'; · exact i.property
        rwa [Finset.mem_singleton.mp hx']
      have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ U.nonzeroPattern x j₀) hsub
      rw [Finset.sum_pair hi'ne.symm] at hle; omega
    have hUij₀ : U i.val j₀ ≠ 0 := (nonzeroPattern_apply_eq_one_iff U i.val j₀).mp hij₀
    have hreal : ∑ j : T, v i j * star (v i j) =
        ((∑ j : T, Complex.normSq (v i j) : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.star_def, Complex.mul_conj]
    rw [hreal, Complex.ofReal_ne_zero]
    exact ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.mpr hUij₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (v i j))
        (Finset.mem_univ ⟨j₀, hj₀T⟩)))
  have hv_orth : ∀ i k : S, i ≠ k → ∑ j : T, v i j * star (v k j) = 0 := fun i k hik ↦ by
    have hik_val : i.val ≠ k.val := fun hval ↦ hik (Subtype.ext hval)
    have hsum_eq : ∑ j : T, v i j * star (v k j) = ∑ j : n, U i.val j * star (U k.val j) := by
      rw [(Finset.sum_subtype T (fun _ ↦ Iff.rfl) fun j ↦ U i.val j * star (U k.val j)).symm]
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_
      rw [mem_heavyCols_iff, not_le] at hjT
      have hpair : U.nonzeroPattern i.val j + U.nonzeroPattern k.val j ≤ 1 := by
        have hsub : ({i.val, k.val} : Finset n) ⊆ S := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'; · exact i.property
          rw [Finset.mem_singleton.mp hx']; exact k.property
        have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ U.nonzeroPattern x j) hsub
        rw [Finset.sum_pair hik_val] at hle; omega
      by_cases hUij : U i.val j = 0; · simp [hUij]
      have h1 : U.nonzeroPattern i.val j = 1 := (nonzeroPattern_apply_eq_one_iff U i.val j).mpr hUij
      simp [(nonzeroPattern_apply_eq_zero_iff U k.val j).mp (by omega)]
    rw [hsum_eq]; simpa [Matrix.mul_apply, hik_val] using congrFun (congrFun hUU i.val) k.val
  have hli : LinearIndependent ℂ v := linearIndependent_iff'.mpr fun s g hg k hk ↦ by
    have h0 : ∑ j : T, (∑ i ∈ s, g i • v i) j * star (v k j) = 0 := by rw [hg]; simp
    have hexpand : ∑ j : T, (∑ i ∈ s, g i • v i) j * star (v k j) =
        ∑ i ∈ s, g i * ∑ j : T, v i j * star (v k j) := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    rw [hexpand, Finset.sum_eq_single k] at h0
    · exact (mul_eq_zero.mp h0).resolve_right (hv_norm_ne_zero k)
    · exact fun i _ hik ↦ by rw [hv_orth i k hik, mul_zero]
    · exact fun hks ↦ (hks hk).elim
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hcard; exact hcard

/-- Any pattern supporting a unitary matrix is strongly quadrangular. -/
theorem SupportsUnitary.isStronglyQuadrangular (h : M.SupportsUnitary) :
    M.IsStronglyQuadrangular :=
  ⟨h.isRowStronglyQuadrangular,
    ((supportsUnitary_transpose_iff M).mpr h).isRowStronglyQuadrangular⟩

/-- Any pattern supporting a unitary matrix is quadrangular. -/
theorem SupportsUnitary.isQuadrangular (h : M.SupportsUnitary) : M.IsQuadrangular :=
  h.isStronglyQuadrangular.isQuadrangular h.isZeroOnePattern

end NecessaryConditions

end Matrix
