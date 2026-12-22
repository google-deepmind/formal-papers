module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Block-Sparse Spectral Operator Norm Bounds

For matrices partitioned along dependent (`Σ k : α, ι k`) or uniform (`α × m`) index families, this
module develops block submatrix extraction (`Matrix.sigmaBlock` and `Matrix.prodBlock`), active row
and column block-support finsets and maximum block-nonzeros counts (`Matrix.nonzeroBlockColFinset`,
`Matrix.nonzeroBlockRowFinset`, `Matrix.maxBlockRowNNZ`, `Matrix.maxBlockColNNZ`), and the
Cauchy–Schwarz / Schur spectral operator norm bounds (`Matrix.Norms.L2Operator`) over `[RCLike 𝕜]`
controlling `‖A‖` by `√γR * √γC * M`, where `γR` and `γC` bound the active block counts per block
row and block column and `M` bounds the individual block spectral norms `‖sigmaBlock A k l‖`.
Explicit `2 × 2` block matrices over `Fin 2 × Fin 2` witness both exact equality
(`‖A‖ = 2 = √2 * √2 * 1`) and strict separation (`0 < ‖A‖ < √γR * √γC * M`).

## Main declarations

- **Dependent and uniform block extraction**: `Matrix.sigmaBlock`, `Matrix.sigmaBlock_def`,
  `Matrix.sigmaBlock_apply`, `Matrix.sigmaBlock_zero`, `Matrix.sigmaBlock_add`,
  `Matrix.sigmaBlock_neg`, `Matrix.sigmaBlock_sub`, `Matrix.sigmaBlock_smul`,
  `Matrix.sigmaBlock_transpose`, `Matrix.sigmaBlock_conjTranspose`, `Matrix.sigmaBlock_eq_zero_iff`,
  `Matrix.sigmaBlock_injective`, `Matrix.prodBlock`, `Matrix.prodBlock_def`,
  `Matrix.prodBlock_apply`, `Matrix.prodBlock_injective`.
- **Active block support finsets and maximum nonzeros counts**: `Matrix.nonzeroBlockColFinset`,
  `Matrix.nonzeroBlockRowFinset`, `Matrix.maxBlockRowNNZ`, `Matrix.maxBlockColNNZ`,
  `Matrix.mem_nonzeroBlockColFinset_iff`, `Matrix.mem_nonzeroBlockRowFinset_iff`,
  `Matrix.card_nonzeroBlockColFinset_le_maxBlockRowNNZ`,
  `Matrix.card_nonzeroBlockRowFinset_le_maxBlockColNNZ`, `Matrix.maxBlockRowNNZ_le_iff`,
  `Matrix.maxBlockColNNZ_le_iff`.
- **Block-sparse Schur / Cauchy–Schwarz spectral norm bounds**:
  `Matrix.l2_opNorm_sigmaBlock_le`, `Matrix.l2_opNorm_prodBlock_le`,
  `Matrix.norm_toEuclideanLin_le_sqrt_mul_of_sigmaBlock_support`,
  `Matrix.l2_opNorm_le_sqrt_mul_of_sigmaBlock_support`,
  `Matrix.l2_opNorm_le_sqrt_mul_of_sigmaBlock`, `Matrix.l2_opNorm_le_of_sigmaBlock_nnz`,
  `Matrix.l2_opNorm_le_mul_of_sigmaBlock_symm`,
  `Matrix.l2_opNorm_le_sqrt_mul_of_prodBlock_support`,
  `Matrix.l2_opNorm_le_sqrt_mul_of_prodBlock`, `Matrix.l2_opNorm_le_mul_of_prodBlock_symm`.
- **Concrete sharpness and strict-gap witnesses**: `Matrix.blockSparseSharpWitness`,
  `Matrix.blockSparseSharpWitness_spec`, `Matrix.blockSparseGapWitness`,
  `Matrix.blockSparseGapWitness_spec`.

## References

* Nithin Govindarajan, Shivkumar Chandrasekaran, Patrick Dewilde, *Tree quasi-separable
  matrices: a simultaneous generalization of sequentially and hierarchically semi-separable
  representations*, arXiv:2402.13381 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### Dependent (`Σ`) block extraction -/

section SigmaBlock

variable {α β 𝕜 : Type*} {ι : α → Type*} {κ : β → Type*}

/-- Extract the `(k, l)` block of a dependent block-partitioned matrix
`A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜` as a `Matrix (ι k) (κ l) 𝕜`. -/
def sigmaBlock (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) (l : β) :
    Matrix (ι k) (κ l) 𝕜 := Matrix.of fun i j ↦ A ⟨k, i⟩ ⟨l, j⟩

/-- Definitional expansion of `Matrix.sigmaBlock`. -/
theorem sigmaBlock_def (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) (l : β) :
    sigmaBlock A k l = Matrix.of fun i j ↦ A ⟨k, i⟩ ⟨l, j⟩ := rfl

@[simp, grind =] theorem sigmaBlock_apply (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (k : α) (l : β) (i : ι k) (j : κ l) : sigmaBlock A k l i j = A ⟨k, i⟩ ⟨l, j⟩ := rfl

@[simp, grind =] theorem sigmaBlock_zero [Zero 𝕜] (k : α) (l : β) :
    sigmaBlock (0 : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) k l = 0 := rfl

@[simp, grind =] theorem sigmaBlock_add [Add 𝕜] (A B : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (k : α) (l : β) : sigmaBlock (A + B) k l = sigmaBlock A k l + sigmaBlock B k l := rfl

@[simp, grind =] theorem sigmaBlock_neg [Neg 𝕜] (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (k : α) (l : β) : sigmaBlock (-A) k l = -sigmaBlock A k l := rfl

@[simp, grind =] theorem sigmaBlock_sub [Sub 𝕜] (A B : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (k : α) (l : β) : sigmaBlock (A - B) k l = sigmaBlock A k l - sigmaBlock B k l := rfl

@[simp, grind =] theorem sigmaBlock_smul {R : Type*} [SMul R 𝕜] (c : R)
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) (l : β) :
    sigmaBlock (c • A) k l = c • sigmaBlock A k l := rfl

@[simp, grind =] theorem sigmaBlock_transpose (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (l : β) (k : α) : sigmaBlock Aᵀ l k = (sigmaBlock A k l)ᵀ := rfl

@[simp, grind =] theorem sigmaBlock_conjTranspose [Star 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) (k : α) :
    sigmaBlock Aᴴ l k = (sigmaBlock A k l)ᴴ := rfl

/-- A dependent block `sigmaBlock A k l` vanishes if and only if every entry `A ⟨k, i⟩ ⟨l, j⟩`
in that block vanishes. -/
theorem sigmaBlock_eq_zero_iff [Zero 𝕜] (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (k : α) (l : β) : sigmaBlock A k l = 0 ↔ ∀ (i : ι k) (j : κ l), A ⟨k, i⟩ ⟨l, j⟩ = 0 := by
  simp [← Matrix.ext_iff]

/-- Two dependent block-partitioned matrices are equal if and only if all of their `(k, l)` blocks
coincide. -/
theorem sigmaBlock_ext_iff {A B : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜} :
    A = B ↔ ∀ k l, sigmaBlock A k l = sigmaBlock B k l :=
  ⟨fun h ↦ h ▸ fun _ _ ↦ rfl,
    fun h ↦ Matrix.ext fun ⟨k, i⟩ ⟨l, j⟩ ↦ congrFun (congrFun (h k l) i) j⟩

/-- Block extraction `A ↦ sigmaBlock A` is injective on `Matrix (Σ k, ι k) (Σ l, κ l) 𝕜`. -/
theorem sigmaBlock_injective :
    Function.Injective
      (sigmaBlock : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜 → ∀ k l, Matrix (ι k) (κ l) 𝕜) :=
  fun _ _ h ↦ sigmaBlock_ext_iff.mpr fun k l ↦ congrFun (congrFun h k) l

end SigmaBlock

/-! ### Uniform (`×`) block extraction -/

section ProdBlock

variable {α β m n 𝕜 : Type*}

/-- Extract the `(k, l)` block of a uniform block-partitioned matrix `A : Matrix (α × m) (β × n) 𝕜`
as a `Matrix m n 𝕜`. -/
def prodBlock (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ A (k, i) (l, j)

/-- Definitional expansion of `Matrix.prodBlock`. -/
theorem prodBlock_def (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    prodBlock A k l = Matrix.of fun i j ↦ A (k, i) (l, j) := rfl

@[simp, grind =] theorem prodBlock_apply (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β)
    (i : m) (j : n) : prodBlock A k l i j = A (k, i) (l, j) := rfl

@[simp, grind =] theorem prodBlock_zero [Zero 𝕜] (k : α) (l : β) :
    prodBlock (0 : Matrix (α × m) (β × n) 𝕜) k l = 0 := rfl

@[simp, grind =] theorem prodBlock_add [Add 𝕜] (A B : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    prodBlock (A + B) k l = prodBlock A k l + prodBlock B k l := rfl

@[simp, grind =] theorem prodBlock_neg [Neg 𝕜] (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    prodBlock (-A) k l = -prodBlock A k l := rfl

@[simp, grind =] theorem prodBlock_sub [Sub 𝕜] (A B : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    prodBlock (A - B) k l = prodBlock A k l - prodBlock B k l := rfl

@[simp, grind =] theorem prodBlock_smul {R : Type*} [SMul R 𝕜] (c : R)
    (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    prodBlock (c • A) k l = c • prodBlock A k l := rfl

@[simp, grind =] theorem prodBlock_transpose (A : Matrix (α × m) (β × n) 𝕜) (l : β) (k : α) :
    prodBlock Aᵀ l k = (prodBlock A k l)ᵀ := rfl

@[simp, grind =] theorem prodBlock_conjTranspose [Star 𝕜] (A : Matrix (α × m) (β × n) 𝕜)
    (l : β) (k : α) : prodBlock Aᴴ l k = (prodBlock A k l)ᴴ := rfl

/-- A uniform block `prodBlock A k l` vanishes if and only if every entry `A (k, i) (l, j)`
in that block vanishes. -/
theorem prodBlock_eq_zero_iff [Zero 𝕜] (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    prodBlock A k l = 0 ↔ ∀ (i : m) (j : n), A (k, i) (l, j) = 0 := by simp [← Matrix.ext_iff]

/-- Two uniform block-partitioned matrices are equal if and only if all of their `(k, l)` blocks
coincide. -/
theorem prodBlock_ext_iff {A B : Matrix (α × m) (β × n) 𝕜} :
    A = B ↔ ∀ k l, prodBlock A k l = prodBlock B k l :=
  ⟨fun h ↦ h ▸ fun _ _ ↦ rfl,
    fun h ↦ Matrix.ext fun ⟨k, i⟩ ⟨l, j⟩ ↦ congrFun (congrFun (h k l) i) j⟩

/-- Uniform block extraction `A ↦ prodBlock A` is injective on `Matrix (α × m) (β × n) 𝕜`. -/
theorem prodBlock_injective :
    Function.Injective (prodBlock : Matrix (α × m) (β × n) 𝕜 → α → β → Matrix m n 𝕜) :=
  fun _ _ h ↦ prodBlock_ext_iff.mpr fun k l ↦ congrFun (congrFun h k) l

/-- Uniform blocks coincide with dependent blocks after reindexing along `Equiv.sigmaEquivProd`. -/
theorem prodBlock_eq_sigmaBlock_submatrix (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    prodBlock A k l =
      sigmaBlock (A.submatrix (Equiv.sigmaEquivProd α m) (Equiv.sigmaEquivProd β n)) k l := rfl

end ProdBlock

/-! ### Active block support finsets and maximum block-nonzeros counts -/

section BlockSupport

variable {α β 𝕜 : Type*} {ι : α → Type*} {κ : β → Type*}

/-- Active column-block indices `l : β` in block row `k : α` where `sigmaBlock A k l ≠ 0`. -/
noncomputable def nonzeroBlockColFinset [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) : Finset β :=
  (Set.toFinite {l : β | sigmaBlock A k l ≠ 0}).toFinset

/-- Definitional expansion of `Matrix.nonzeroBlockColFinset`. -/
theorem nonzeroBlockColFinset_def [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) :
    nonzeroBlockColFinset A k = (Set.toFinite {l : β | sigmaBlock A k l ≠ 0}).toFinset := rfl

/-- Active row-block indices `k : α` in block column `l : β` where `sigmaBlock A k l ≠ 0`. -/
noncomputable def nonzeroBlockRowFinset [Fintype α] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) : Finset α :=
  (Set.toFinite {k : α | sigmaBlock A k l ≠ 0}).toFinset

/-- Definitional expansion of `Matrix.nonzeroBlockRowFinset`. -/
theorem nonzeroBlockRowFinset_def [Fintype α] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) :
    nonzeroBlockRowFinset A l = (Set.toFinite {k : α | sigmaBlock A k l ≠ 0}).toFinset := rfl

@[simp, grind =] theorem mem_nonzeroBlockColFinset_iff [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) (l : β) :
    l ∈ nonzeroBlockColFinset A k ↔ sigmaBlock A k l ≠ 0 := by simp [nonzeroBlockColFinset_def]

@[simp, grind =] theorem mem_nonzeroBlockRowFinset_iff [Fintype α] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) (k : α) :
    k ∈ nonzeroBlockRowFinset A l ↔ sigmaBlock A k l ≠ 0 := by simp [nonzeroBlockRowFinset_def]

@[simp, grind =] theorem nonzeroBlockColFinset_zero [Fintype β] [Zero 𝕜] (k : α) :
    nonzeroBlockColFinset (0 : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) k = ∅ := by ext l; simp

@[simp, grind =] theorem nonzeroBlockRowFinset_zero [Fintype α] [Zero 𝕜] (l : β) :
    nonzeroBlockRowFinset (0 : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) l = ∅ := by ext k; simp

@[simp, grind =] theorem nonzeroBlockColFinset_transpose [Fintype α] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) :
    nonzeroBlockColFinset Aᵀ l = nonzeroBlockRowFinset A l := by ext k; simp [transpose_eq_zero]

@[simp, grind =] theorem nonzeroBlockRowFinset_transpose [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) :
    nonzeroBlockRowFinset Aᵀ k = nonzeroBlockColFinset A k := by ext l; simp [transpose_eq_zero]

@[simp, grind =] theorem nonzeroBlockColFinset_conjTranspose [Fintype α] [AddMonoid 𝕜]
    [StarAddMonoid 𝕜] (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) :
    nonzeroBlockColFinset Aᴴ l = nonzeroBlockRowFinset A l := by ext k; simp

@[simp, grind =] theorem nonzeroBlockRowFinset_conjTranspose [Fintype β] [AddMonoid 𝕜]
    [StarAddMonoid 𝕜] (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) :
    nonzeroBlockRowFinset Aᴴ k = nonzeroBlockColFinset A k := by ext l; simp

/-- In each block row `k`, at most `Fintype.card β` blocks are nonzero. -/
theorem card_nonzeroBlockColFinset_le [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) :
    (nonzeroBlockColFinset A k).card ≤ Fintype.card β := Finset.card_le_univ _

/-- In each block column `l`, at most `Fintype.card α` blocks are nonzero. -/
theorem card_nonzeroBlockRowFinset_le [Fintype α] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) :
    (nonzeroBlockRowFinset A l).card ≤ Fintype.card α := Finset.card_le_univ _

/-- Maximum number of nonzero blocks in any block row of `A`, equal to `0` when `α` is empty. -/
noncomputable def maxBlockRowNNZ [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) : ℕ :=
  Finset.univ.sup fun k : α ↦ (nonzeroBlockColFinset A k).card

/-- Definitional expansion of `Matrix.maxBlockRowNNZ`. -/
theorem maxBlockRowNNZ_def [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) :
    maxBlockRowNNZ A = Finset.univ.sup fun k : α ↦ (nonzeroBlockColFinset A k).card := rfl

/-- Maximum number of nonzero blocks in any block column of `A`, equal to `0` when `β` is empty. -/
noncomputable def maxBlockColNNZ [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) : ℕ :=
  Finset.univ.sup fun l : β ↦ (nonzeroBlockRowFinset A l).card

/-- Definitional expansion of `Matrix.maxBlockColNNZ`. -/
theorem maxBlockColNNZ_def [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) :
    maxBlockColNNZ A = Finset.univ.sup fun l : β ↦ (nonzeroBlockRowFinset A l).card := rfl

@[simp, grind =] theorem maxBlockRowNNZ_zero [Fintype α] [Fintype β] [Zero 𝕜] :
    maxBlockRowNNZ (0 : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) = 0 := by simp [maxBlockRowNNZ_def]

@[simp, grind =] theorem maxBlockColNNZ_zero [Fintype α] [Fintype β] [Zero 𝕜] :
    maxBlockColNNZ (0 : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) = 0 := by simp [maxBlockColNNZ_def]

/-- Every block row has at most `maxBlockRowNNZ A` nonzero blocks. -/
theorem card_nonzeroBlockColFinset_le_maxBlockRowNNZ [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) :
    (nonzeroBlockColFinset A k).card ≤ maxBlockRowNNZ A :=
  Finset.le_sup (f := fun r : α ↦ (nonzeroBlockColFinset A r).card) (Finset.mem_univ k)

/-- Every block column has at most `maxBlockColNNZ A` nonzero blocks. -/
theorem card_nonzeroBlockRowFinset_le_maxBlockColNNZ [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (l : β) :
    (nonzeroBlockRowFinset A l).card ≤ maxBlockColNNZ A :=
  Finset.le_sup (f := fun c : β ↦ (nonzeroBlockRowFinset A c).card) (Finset.mem_univ l)

/-- Universal upper-bound characterization of `Matrix.maxBlockRowNNZ`. -/
theorem maxBlockRowNNZ_le_iff [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) {n : ℕ} :
    maxBlockRowNNZ A ≤ n ↔ ∀ k : α, (nonzeroBlockColFinset A k).card ≤ n := by
  simp [maxBlockRowNNZ_def]

/-- Universal upper-bound characterization of `Matrix.maxBlockColNNZ`. -/
theorem maxBlockColNNZ_le_iff [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) {n : ℕ} :
    maxBlockColNNZ A ≤ n ↔ ∀ l : β, (nonzeroBlockRowFinset A l).card ≤ n := by
  simp [maxBlockColNNZ_def]

/-- `maxBlockRowNNZ A` never exceeds the total number of block columns `Fintype.card β`. -/
theorem maxBlockRowNNZ_le_card [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) : maxBlockRowNNZ A ≤ Fintype.card β :=
  (maxBlockRowNNZ_le_iff A).mpr (card_nonzeroBlockColFinset_le A)

/-- `maxBlockColNNZ A` never exceeds the total number of block rows `Fintype.card α`. -/
theorem maxBlockColNNZ_le_card [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) : maxBlockColNNZ A ≤ Fintype.card α :=
  (maxBlockColNNZ_le_iff A).mpr (card_nonzeroBlockRowFinset_le A)

@[simp, grind =] theorem maxBlockRowNNZ_transpose [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) : maxBlockRowNNZ Aᵀ = maxBlockColNNZ A := by
  simp [maxBlockRowNNZ_def, maxBlockColNNZ_def]

@[simp, grind =] theorem maxBlockColNNZ_transpose [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) : maxBlockColNNZ Aᵀ = maxBlockRowNNZ A := by
  simp [maxBlockRowNNZ_def, maxBlockColNNZ_def]

@[simp, grind =] theorem maxBlockRowNNZ_conjTranspose [Fintype α] [Fintype β] [AddMonoid 𝕜]
    [StarAddMonoid 𝕜] (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) :
    maxBlockRowNNZ Aᴴ = maxBlockColNNZ A := by simp [maxBlockRowNNZ_def, maxBlockColNNZ_def]

@[simp, grind =] theorem maxBlockColNNZ_conjTranspose [Fintype α] [Fintype β] [AddMonoid 𝕜]
    [StarAddMonoid 𝕜] (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) :
    maxBlockColNNZ Aᴴ = maxBlockRowNNZ A := by simp [maxBlockRowNNZ_def, maxBlockColNNZ_def]

end BlockSupport

/-! ### Block-sparse Schur / Cauchy–Schwarz spectral operator norm bounds -/

section BlockSparseNorm

private lemma sigmaSlice_norm_sq {α 𝕜 : Type*} [RCLike 𝕜] {ι : α → Type*} [Fintype α]
    [∀ k, Fintype (ι k)] (x : EuclideanSpace 𝕜 (Σ k : α, ι k)) :
    ‖x‖ ^ 2 =
      ∑ k : α, ‖(WithLp.toLp 2 fun i : ι k ↦ x.ofLp ⟨k, i⟩ : EuclideanSpace 𝕜 (ι k))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

private lemma l2_opNorm_submatrix_equiv {m₁ m₂ n₁ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₂ n₂ 𝕜) (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) :
    ‖A.submatrix e₁ e₂‖ ≤ ‖A‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let y : EuclideanSpace 𝕜 n₂ := WithLp.toLp 2 fun p ↦ x.ofLp (e₂.symm p)
  have hy : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact e₂.symm.sum_comp fun p ↦ ‖x.ofLp p‖ ^ 2
  have hAx : ‖(A.submatrix e₁ e₂).toEuclideanLin x‖ = ‖A.toEuclideanLin y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e₁.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ congrArg (fun z ↦ ‖z‖ ^ 2) ?_
      simp only [y, toLpLin_apply, mulVec, dotProduct, submatrix_apply, WithLp.ofLp_toLp]
      rw [← e₂.sum_comp]
      exact Finset.sum_congr rfl fun q _ ↦ by simp
  exact hAx.trans_le ((A.l2_opNorm_mulVec y).trans_eq (by rw [hy]))

private lemma l2_opNorm_submatrix_sigmaEquivProd {α β m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix (α × m) (β × n) 𝕜) :
    ‖A.submatrix (Equiv.sigmaEquivProd α m) (Equiv.sigmaEquivProd β n)‖ = ‖A‖ := by
  refine le_antisymm
    (l2_opNorm_submatrix_equiv A (Equiv.sigmaEquivProd α m) (Equiv.sigmaEquivProd β n)) ?_
  simpa using l2_opNorm_submatrix_equiv
    (A.submatrix (Equiv.sigmaEquivProd α m) (Equiv.sigmaEquivProd β n))
    (Equiv.sigmaEquivProd α m).symm (Equiv.sigmaEquivProd β n).symm

/-- Every dependent block `sigmaBlock A k l` has Euclidean spectral operator norm at most `‖A‖`. -/
theorem l2_opNorm_sigmaBlock_le {α β 𝕜 : Type*} [RCLike 𝕜] {ι : α → Type*} {κ : β → Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [∀ k, Fintype (ι k)] [∀ l, Fintype (κ l)]
    [∀ l, DecidableEq (κ l)] (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) (k : α) (l : β) :
    ‖sigmaBlock A k l‖ ≤ ‖A‖ := by
  classical
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u ↦ ?_
  let x : EuclideanSpace 𝕜 (Σ l' : β, κ l') :=
    WithLp.toLp 2 fun p ↦ if h : p.1 = l then u.ofLp (h ▸ p.2) else 0
  have hx_norm : ‖x‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [sigmaSlice_norm_sq, Finset.sum_eq_single l]
    · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [x]
    · intro l' _ hl'
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [x, hl']
    · exact fun h ↦ absurd (Finset.mem_univ l) h
  have hact_coord (i : ι k) :
      ((sigmaBlock A k l).toEuclideanLin u).ofLp i = (A.toEuclideanLin x).ofLp ⟨k, i⟩ := by
    simp only [toLpLin_apply, mulVec, dotProduct, sigmaBlock_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single l]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [x]
    · intro l' _ hl'
      exact Finset.sum_eq_zero fun j _ ↦ by simp [x, hl']
    · exact fun h ↦ absurd (Finset.mem_univ l) h
  have hle : ‖(sigmaBlock A k l).toEuclideanLin u‖ ≤ ‖A.toEuclideanLin x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [sigmaSlice_norm_sq]
    let f : α → ℝ := fun k' ↦
      ‖(WithLp.toLp 2 fun i : ι k' ↦ (A.toEuclideanLin x).ofLp ⟨k', i⟩ :
          EuclideanSpace 𝕜 (ι k'))‖ ^ 2
    have hslice_k : ‖(sigmaBlock A k l).toEuclideanLin u‖ ^ 2 = f k := by
      dsimp only [f]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hact_coord i]
    rw [hslice_k]
    exact Finset.single_le_sum (f := f) (fun k' _ ↦ sq_nonneg _) (Finset.mem_univ k)
  exact hle.trans ((A.l2_opNorm_mulVec x).trans_eq (by rw [hx_norm]))

/-- Every uniform block `prodBlock A k l` has Euclidean spectral operator norm at most `‖A‖`. -/
theorem l2_opNorm_prodBlock_le {α β m n 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix (α × m) (β × n) 𝕜) (k : α) (l : β) :
    ‖prodBlock A k l‖ ≤ ‖A‖ := by
  rw [prodBlock_eq_sigmaBlock_submatrix, ← l2_opNorm_submatrix_sigmaEquivProd A]
  exact l2_opNorm_sigmaBlock_le _ k l

/-- **Block-sparse Schur / Cauchy–Schwarz test (vector form)** over `[RCLike 𝕜]`: if all nonzero
blocks `sigmaBlock A k l` satisfy `l ∈ Srow k ∧ k ∈ Scol l` with `((Srow k).card : ℝ) ≤ γR`,
`((Scol l).card : ℝ) ≤ γC`, and `‖sigmaBlock A k l‖ ≤ M` (`0 ≤ γR, γC, M`), then
`‖A.toEuclideanLin x‖ ≤ Real.sqrt γR * Real.sqrt γC * M * ‖x‖` for every `x`. -/
theorem norm_toEuclideanLin_le_sqrt_mul_of_sigmaBlock_support
    {α β 𝕜 : Type*} [RCLike 𝕜] {ι : α → Type*} {κ : β → Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [∀ k, Fintype (ι k)] [∀ l, Fintype (κ l)]
    [∀ l, DecidableEq (κ l)]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (Srow : α → Finset β) (Scol : β → Finset α) {γR γC M : ℝ}
    (hsupp : ∀ k l, sigmaBlock A k l ≠ 0 → l ∈ Srow k ∧ k ∈ Scol l)
    (hγR_card : ∀ k, ((Srow k).card : ℝ) ≤ γR) (hγC_card : ∀ l, ((Scol l).card : ℝ) ≤ γC)
    (hγR : 0 ≤ γR) (hγC : 0 ≤ γC) (hM : 0 ≤ M) (hblk : ∀ k l, ‖sigmaBlock A k l‖ ≤ M)
    (x : EuclideanSpace 𝕜 (Σ l : β, κ l)) :
    ‖A.toEuclideanLin x‖ ≤ Real.sqrt γR * Real.sqrt γC * M * ‖x‖ := by
  let xSlice : ∀ l : β, EuclideanSpace 𝕜 (κ l) :=
    fun l ↦ WithLp.toLp 2 fun j : κ l ↦ x.ofLp ⟨l, j⟩
  let ySlice : ∀ k : α, EuclideanSpace 𝕜 (ι k) :=
    fun k ↦ WithLp.toLp 2 fun i : ι k ↦ (A.toEuclideanLin x).ofLp ⟨k, i⟩
  have hrow_card (k : α) : ((nonzeroBlockColFinset A k).card : ℝ) ≤ γR :=
    (Nat.cast_le.mpr (Finset.card_le_card fun l hl ↦
      (hsupp k l ((mem_nonzeroBlockColFinset_iff A k l).mp hl)).1)).trans (hγR_card k)
  have hcol_card (l : β) : ((nonzeroBlockRowFinset A l).card : ℝ) ≤ γC :=
    (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦
      (hsupp k l ((mem_nonzeroBlockRowFinset_iff A l k).mp hk)).2)).trans (hγC_card l)
  have hy_eq (k : α) :
      ySlice k =
        ∑ l ∈ nonzeroBlockColFinset A k, (sigmaBlock A k l).toEuclideanLin (xSlice l) := by
    ext i
    have hlhs : (ySlice k).ofLp i = ∑ l : β, ∑ j : κ l, A ⟨k, i⟩ ⟨l, j⟩ * x.ofLp ⟨l, j⟩ := by
      simp [ySlice, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sigma]
    have hrhs :
        (∑ l ∈ nonzeroBlockColFinset A k, (sigmaBlock A k l).toEuclideanLin (xSlice l)).ofLp i =
          ∑ l ∈ nonzeroBlockColFinset A k, ∑ j : κ l, A ⟨k, i⟩ ⟨l, j⟩ * x.ofLp ⟨l, j⟩ := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [xSlice, toLpLin_apply, mulVec, dotProduct]
    rw [hlhs, hrhs]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero : sigmaBlock A k l = 0 := by
      simpa only [mem_nonzeroBlockColFinset_iff, not_not] using hl
    rw [(sigmaBlock_eq_zero_iff A k l).mp hzero i j, zero_mul]
  have hy_sq (k : α) :
      ‖ySlice k‖ ^ 2 ≤ γR * M ^ 2 * ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2 := by
    have hnorm_le : ‖ySlice k‖ ≤ ∑ l ∈ nonzeroBlockColFinset A k, (1 : ℝ) * (M * ‖xSlice l‖) := by
      rw [hy_eq k]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [one_mul]
      exact ((sigmaBlock A k l).l2_opNorm_mulVec (xSlice l)).trans
        (mul_le_mul_of_nonneg_right (hblk k l) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (nonzeroBlockColFinset A k)
      (fun _ : β ↦ (1 : ℝ)) (fun l : β ↦ M * ‖xSlice l‖)
    have h1 : (∑ l ∈ nonzeroBlockColFinset A k, (1 : ℝ) ^ 2) =
        ((nonzeroBlockColFinset A k).card : ℝ) := by simp
    have h2 : (∑ l ∈ nonzeroBlockColFinset A k, (M * ‖xSlice l‖) ^ 2) =
        M ^ 2 * ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [h1, h2] at hcs
    calc
      ‖ySlice k‖ ^ 2
        ≤ (∑ l ∈ nonzeroBlockColFinset A k, (1 : ℝ) * (M * ‖xSlice l‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ ((nonzeroBlockColFinset A k).card : ℝ) *
            (M ^ 2 * ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2) := hcs
      _ ≤ γR * (M ^ 2 * ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hrow_card k)
            (mul_nonneg (sq_nonneg M) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = γR * M ^ 2 * ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2 := by ring
  have hsum_swap :
      (∑ k : α, ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2) ≤ γC * ‖x‖ ^ 2 := by
    have hcomm :
        (∑ k ∈ Finset.univ, ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2) =
          ∑ l ∈ Finset.univ, ∑ k ∈ nonzeroBlockRowFinset A l, ‖xSlice l‖ ^ 2 :=
      Finset.sum_comm' fun k l ↦ by simp
    calc
      (∑ k : α, ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2)
        = ∑ l : β, ((nonzeroBlockRowFinset A l).card : ℝ) * ‖xSlice l‖ ^ 2 := by
          rw [hcomm]; exact Finset.sum_congr rfl fun l _ ↦ by simp
      _ ≤ ∑ l : β, γC * ‖xSlice l‖ ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hcol_card l) (sq_nonneg _)
      _ = γC * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, sigmaSlice_norm_sq x]
  have htotal_sq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt γR * Real.sqrt γC * M * ‖x‖) ^ 2 := by
    calc
      ‖A.toEuclideanLin x‖ ^ 2 = ∑ k : α, ‖ySlice k‖ ^ 2 := sigmaSlice_norm_sq (A.toEuclideanLin x)
      _ ≤ ∑ k : α, γR * M ^ 2 * ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hy_sq k
      _ = γR * M ^ 2 * ∑ k : α, ∑ l ∈ nonzeroBlockColFinset A k, ‖xSlice l‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ γR * M ^ 2 * (γC * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_swap (mul_nonneg hγR (sq_nonneg M))
      _ = (Real.sqrt γR * Real.sqrt γC * M * ‖x‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγR, Real.sq_sqrt hγC]; ring
  exact le_of_sq_le_sq htotal_sq (by positivity)

/-- **Block-sparse Schur / Cauchy–Schwarz spectral norm bound (general support form)** over
`[RCLike 𝕜]`: if all nonzero blocks `sigmaBlock A k l` satisfy `l ∈ Srow k ∧ k ∈ Scol l` with
`((Srow k).card : ℝ) ≤ γR`, `((Scol l).card : ℝ) ≤ γC`, and `‖sigmaBlock A k l‖ ≤ M`
(`0 ≤ γR, γC, M`), then `‖A‖ ≤ Real.sqrt γR * Real.sqrt γC * M`. -/
theorem l2_opNorm_le_sqrt_mul_of_sigmaBlock_support
    {α β 𝕜 : Type*} [RCLike 𝕜] {ι : α → Type*} {κ : β → Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [∀ k, Fintype (ι k)] [∀ l, Fintype (κ l)]
    [∀ l, DecidableEq (κ l)]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜)
    (Srow : α → Finset β) (Scol : β → Finset α) {γR γC M : ℝ}
    (hsupp : ∀ k l, sigmaBlock A k l ≠ 0 → l ∈ Srow k ∧ k ∈ Scol l)
    (hγR_card : ∀ k, ((Srow k).card : ℝ) ≤ γR) (hγC_card : ∀ l, ((Scol l).card : ℝ) ≤ γC)
    (hγR : 0 ≤ γR) (hγC : 0 ≤ γC) (hM : 0 ≤ M) (hblk : ∀ k l, ‖sigmaBlock A k l‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt γR * Real.sqrt γC * M := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_toEuclideanLin_le_sqrt_mul_of_sigmaBlock_support A Srow Scol hsupp hγR_card hγC_card
      hγR hγC hM hblk)

/-- **Block-sparse spectral norm bound** specialized to `nonzeroBlockColFinset` and
`nonzeroBlockRowFinset` with real upper bounds `γR`, `γC`, and `M`. -/
theorem l2_opNorm_le_sqrt_mul_of_sigmaBlock
    {α β 𝕜 : Type*} [RCLike 𝕜] {ι : α → Type*} {κ : β → Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [∀ k, Fintype (ι k)] [∀ l, Fintype (κ l)]
    [∀ l, DecidableEq (κ l)]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) {γR γC M : ℝ}
    (hγR_card : ∀ k, ((nonzeroBlockColFinset A k).card : ℝ) ≤ γR)
    (hγC_card : ∀ l, ((nonzeroBlockRowFinset A l).card : ℝ) ≤ γC)
    (hγR : 0 ≤ γR) (hγC : 0 ≤ γC) (hM : 0 ≤ M) (hblk : ∀ k l, ‖sigmaBlock A k l‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt γR * Real.sqrt γC * M :=
  l2_opNorm_le_sqrt_mul_of_sigmaBlock_support A (nonzeroBlockColFinset A) (nonzeroBlockRowFinset A)
    (fun k l hne ↦ ⟨(mem_nonzeroBlockColFinset_iff A k l).mpr hne,
      (mem_nonzeroBlockRowFinset_iff A l k).mpr hne⟩)
    hγR_card hγC_card hγR hγC hM hblk

/-- **Block-sparse spectral norm bound** in terms of `maxBlockRowNNZ A` and `maxBlockColNNZ A`: if
`0 ≤ M` and `‖sigmaBlock A k l‖ ≤ M` for all `(k, l)`, then
`‖A‖ ≤ Real.sqrt (maxBlockRowNNZ A) * Real.sqrt (maxBlockColNNZ A) * M`. -/
theorem l2_opNorm_le_of_sigmaBlock_nnz
    {α β 𝕜 : Type*} [RCLike 𝕜] {ι : α → Type*} {κ : β → Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [∀ k, Fintype (ι k)] [∀ l, Fintype (κ l)]
    [∀ l, DecidableEq (κ l)]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) {M : ℝ}
    (hM : 0 ≤ M) (hblk : ∀ k l, ‖sigmaBlock A k l‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt (maxBlockRowNNZ A) * Real.sqrt (maxBlockColNNZ A) * M :=
  l2_opNorm_le_sqrt_mul_of_sigmaBlock A
    (fun k ↦ Nat.cast_le.mpr (card_nonzeroBlockColFinset_le_maxBlockRowNNZ A k))
    (fun l ↦ Nat.cast_le.mpr (card_nonzeroBlockRowFinset_le_maxBlockColNNZ A l))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hM hblk

/-- **Equal-sparsity block spectral norm bound**: if every block row and block column of `A` has at
most `γ ≥ 0` nonzero blocks and every block satisfies `‖sigmaBlock A k l‖ ≤ M` (`0 ≤ M`), then
`‖A‖ ≤ γ * M`. -/
theorem l2_opNorm_le_mul_of_sigmaBlock_symm
    {α β 𝕜 : Type*} [RCLike 𝕜] {ι : α → Type*} {κ : β → Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [∀ k, Fintype (ι k)] [∀ l, Fintype (κ l)]
    [∀ l, DecidableEq (κ l)]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) {γ M : ℝ}
    (hγR_card : ∀ k, ((nonzeroBlockColFinset A k).card : ℝ) ≤ γ)
    (hγC_card : ∀ l, ((nonzeroBlockRowFinset A l).card : ℝ) ≤ γ)
    (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hblk : ∀ k l, ‖sigmaBlock A k l‖ ≤ M) :
    ‖A‖ ≤ γ * M :=
  (l2_opNorm_le_sqrt_mul_of_sigmaBlock A hγR_card hγC_card hγ hγ hM hblk).trans_eq <| by
    rw [Real.mul_self_sqrt hγ]

/-- **Uniform-block spectral norm bound (general support form)** for `A : Matrix (α × m) (β × n) 𝕜`:
if all nonzero blocks `prodBlock A k l` satisfy `l ∈ Srow k ∧ k ∈ Scol l` with
`((Srow k).card : ℝ) ≤ γR`, `((Scol l).card : ℝ) ≤ γC`, and `‖prodBlock A k l‖ ≤ M`
(`0 ≤ γR, γC, M`), then `‖A‖ ≤ Real.sqrt γR * Real.sqrt γC * M`. -/
theorem l2_opNorm_le_sqrt_mul_of_prodBlock_support
    {α β m n 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix (α × m) (β × n) 𝕜) (Srow : α → Finset β) (Scol : β → Finset α) {γR γC M : ℝ}
    (hsupp : ∀ k l, prodBlock A k l ≠ 0 → l ∈ Srow k ∧ k ∈ Scol l)
    (hγR_card : ∀ k, ((Srow k).card : ℝ) ≤ γR) (hγC_card : ∀ l, ((Scol l).card : ℝ) ≤ γC)
    (hγR : 0 ≤ γR) (hγC : 0 ≤ γC) (hM : 0 ≤ M) (hblk : ∀ k l, ‖prodBlock A k l‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt γR * Real.sqrt γC * M := by
  rw [← l2_opNorm_submatrix_sigmaEquivProd A]
  exact l2_opNorm_le_sqrt_mul_of_sigmaBlock_support
    (A.submatrix (Equiv.sigmaEquivProd α m) (Equiv.sigmaEquivProd β n)) Srow Scol
    (fun k l hne ↦ hsupp k l (by rwa [prodBlock_eq_sigmaBlock_submatrix]))
    hγR_card hγC_card hγR hγC hM
    (fun k l ↦ by rw [← prodBlock_eq_sigmaBlock_submatrix]; exact hblk k l)

/-- **Uniform-block spectral norm bound** for `A : Matrix (α × m) (β × n) 𝕜` in terms of active
uniform-block row and column counts. -/
theorem l2_opNorm_le_sqrt_mul_of_prodBlock
    {α β m n 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix (α × m) (β × n) 𝕜) {γR γC M : ℝ}
    (hγR_card : ∀ k : α, ((Set.toFinite {l : β | prodBlock A k l ≠ 0}).toFinset.card : ℝ) ≤ γR)
    (hγC_card : ∀ l : β, ((Set.toFinite {k : α | prodBlock A k l ≠ 0}).toFinset.card : ℝ) ≤ γC)
    (hγR : 0 ≤ γR) (hγC : 0 ≤ γC) (hM : 0 ≤ M) (hblk : ∀ k l, ‖prodBlock A k l‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt γR * Real.sqrt γC * M :=
  l2_opNorm_le_sqrt_mul_of_prodBlock_support A
    (fun k ↦ (Set.toFinite {l : β | prodBlock A k l ≠ 0}).toFinset)
    (fun l ↦ (Set.toFinite {k : α | prodBlock A k l ≠ 0}).toFinset)
    (fun k l hne ↦ by simp [hne]) hγR_card hγC_card hγR hγC hM hblk

/-- **Uniform-block equal-sparsity spectral norm bound**: if every block row and block column of
`A : Matrix (α × m) (β × n) 𝕜` has at most `γ ≥ 0` nonzero uniform blocks and every block satisfies
`‖prodBlock A k l‖ ≤ M` (`0 ≤ M`), then `‖A‖ ≤ γ * M`. -/
theorem l2_opNorm_le_mul_of_prodBlock_symm
    {α β m n 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix (α × m) (β × n) 𝕜) {γ M : ℝ}
    (hγR_card : ∀ k : α, ((Set.toFinite {l : β | prodBlock A k l ≠ 0}).toFinset.card : ℝ) ≤ γ)
    (hγC_card : ∀ l : β, ((Set.toFinite {k : α | prodBlock A k l ≠ 0}).toFinset.card : ℝ) ≤ γ)
    (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hblk : ∀ k l, ‖prodBlock A k l‖ ≤ M) :
    ‖A‖ ≤ γ * M :=
  (l2_opNorm_le_sqrt_mul_of_prodBlock A hγR_card hγC_card hγ hγ hM hblk).trans_eq <| by
    rw [Real.mul_self_sqrt hγ]

end BlockSparseNorm

/-! ### Concrete sharpness and strict-gap witnesses on `(Fin 2 × Fin 2)` -/

section Witnesses

private lemma card_prodBlock_ne_zero_fin_two
    {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (h : ∀ k l : Fin 2, prodBlock A k l ≠ 0) :
    (∀ k : Fin 2, ((Set.toFinite {l : Fin 2 | prodBlock A k l ≠ 0}).toFinset.card : ℝ) = 2) ∧
      (∀ l : Fin 2, ((Set.toFinite {k : Fin 2 | prodBlock A k l ≠ 0}).toFinset.card : ℝ) = 2) := by
  refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
  · have hs : (Set.toFinite {l : Fin 2 | prodBlock A k l ≠ 0}).toFinset = Finset.univ := by
      ext l; simp [h k l]
    rw [hs]; norm_num
  · have hs : (Set.toFinite {k : Fin 2 | prodBlock A k l ≠ 0}).toFinset = Finset.univ := by
      ext k; simp [h k l]
    rw [hs]; norm_num

/-- Concrete `2 × 2` block matrix over `Fin 2 × Fin 2` whose four `2 × 2` uniform blocks are all
equal to the `2 × 2` identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
def blockSparseSharpWitness : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then 1 else 0

/-- Definitional expansion of `Matrix.blockSparseSharpWitness`. -/
theorem blockSparseSharpWitness_def :
    blockSparseSharpWitness =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦ if p.2 = q.2 then (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem blockSparseSharpWitness_apply (p q : Fin 2 × Fin 2) :
    blockSparseSharpWitness p q = if p.2 = q.2 then 1 else 0 := rfl

@[simp, grind =] theorem prodBlock_blockSparseSharpWitness (k l : Fin 2) :
    prodBlock blockSparseSharpWitness k l = 1 := by ext i j; simp [Matrix.one_apply]

/-- Sharp equality witness on `Fin 2 × Fin 2` (`[Nontrivial (Fin 2)]`): every uniform block of
`blockSparseSharpWitness` has norm `1`, every block row and block column has `2` nonzero blocks
(`γR = 2`, `γC = 2`, `M = 1`), and
`‖blockSparseSharpWitness‖ = 2 = Real.sqrt 2 * Real.sqrt 2 * 1`. -/
theorem blockSparseSharpWitness_spec :
    (∀ k : Fin 2,
      ((Set.toFinite {l : Fin 2 | prodBlock blockSparseSharpWitness k l ≠ 0}).toFinset.card : ℝ) =
        2) ∧
    (∀ l : Fin 2,
      ((Set.toFinite {k : Fin 2 | prodBlock blockSparseSharpWitness k l ≠ 0}).toFinset.card : ℝ) =
        2) ∧
    (∀ k l : Fin 2, ‖prodBlock blockSparseSharpWitness k l‖ = 1) ∧
    ‖blockSparseSharpWitness‖ = 2 ∧
    ‖blockSparseSharpWitness‖ = Real.sqrt 2 * Real.sqrt 2 * 1 := by
  have hone_ne : ∀ k l : Fin 2, prodBlock blockSparseSharpWitness k l ≠ 0 := fun k l h ↦ by
    simpa using congrFun (congrFun h 0) 0
  obtain ⟨hrow, hcol⟩ := card_prodBlock_ne_zero_fin_two hone_ne
  have hone_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
    le_antisymm l2_opNorm_one_le
      (by simpa only [Matrix.one_apply_eq, norm_one] using
        norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
  have hblk : ∀ k l : Fin 2, ‖prodBlock blockSparseSharpWitness k l‖ = 1 := fun k l ↦ by
    rw [prodBlock_blockSparseSharpWitness, hone_norm]
  have hub : ‖blockSparseSharpWitness‖ ≤ 2 :=
    (l2_opNorm_le_mul_of_prodBlock_symm blockSparseSharpWitness
      (fun k ↦ (hrow k).le) (fun l ↦ (hcol l).le) (by norm_num) (by norm_num)
      (fun k l ↦ (hblk k l).le)).trans_eq (mul_one 2)
  have hlb : 2 ≤ ‖blockSparseSharpWitness‖ := by
    let v : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun p ↦ if p.2 = 0 then 1 else 0
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]; simp [v]
    have hAv_sq : ‖blockSparseSharpWitness.toEuclideanLin v‖ ^ 2 = 8 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
      simp only [v, toLpLin_apply, mulVec, dotProduct, blockSparseSharpWitness_apply,
        WithLp.ofLp_toLp, ← Finset.univ_product_univ, Finset.sum_product, Fin.sum_univ_two]
      norm_num
    have hmul_sq : 8 ≤ ‖blockSparseSharpWitness‖ ^ 2 * 2 := by
      calc (8 : ℝ) = ‖blockSparseSharpWitness.toEuclideanLin v‖ ^ 2 := hAv_sq.symm
        _ ≤ (‖blockSparseSharpWitness‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (blockSparseSharpWitness.l2_opNorm_mulVec v) 2
        _ = ‖blockSparseSharpWitness‖ ^ 2 * 2 := by rw [mul_pow, hv_sq]
    exact le_of_sq_le_sq (by linarith : (2 : ℝ) ^ 2 ≤ ‖blockSparseSharpWitness‖ ^ 2)
      (norm_nonneg _)
  have hnorm : ‖blockSparseSharpWitness‖ = 2 := le_antisymm hub hlb
  exact ⟨hrow, hcol, hblk, hnorm, by rw [hnorm, Real.mul_self_sqrt (by norm_num), mul_one]⟩

/-- Concrete `2 × 2` block matrix over `Fin 2 × Fin 2` whose four `2 × 2` uniform blocks have
disjoint row/column supports: `B_{k,l}` has a single `1` at `(l - k, l - k)`, making the matrix a
`4 × 4` permutation matrix (`‖A‖ = 1`) while all four blocks are nonzero (`γR = γC = 2, M = 1`). -/
def blockSparseGapWitness : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if q = (p.1 + p.2, p.2) then 1 else 0

/-- Definitional expansion of `Matrix.blockSparseGapWitness`. -/
theorem blockSparseGapWitness_def :
    blockSparseGapWitness =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦ if q = (p.1 + p.2, p.2) then (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem blockSparseGapWitness_apply (p q : Fin 2 × Fin 2) :
    blockSparseGapWitness p q = if q = (p.1 + p.2, p.2) then 1 else 0 := rfl

/-- Strict-gap witness on `Fin 2 × Fin 2` (`[Nontrivial (Fin 2)]`): every uniform block of
`blockSparseGapWitness` is nonzero with spectral norm `1` (`γR = 2`, `γC = 2`, `M = 1`), yet
`0 < ‖blockSparseGapWitness‖ = 1 < 2 = Real.sqrt 2 * Real.sqrt 2 * 1`. -/
theorem blockSparseGapWitness_spec :
    (∀ k : Fin 2,
      ((Set.toFinite {l : Fin 2 | prodBlock blockSparseGapWitness k l ≠ 0}).toFinset.card : ℝ) =
        2) ∧
    (∀ l : Fin 2,
      ((Set.toFinite {k : Fin 2 | prodBlock blockSparseGapWitness k l ≠ 0}).toFinset.card : ℝ) =
        2) ∧
    (∀ k l : Fin 2, ‖prodBlock blockSparseGapWitness k l‖ = 1) ∧
    ‖blockSparseGapWitness‖ = 1 ∧
    0 < ‖blockSparseGapWitness‖ ∧
    ‖blockSparseGapWitness‖ < Real.sqrt 2 * Real.sqrt 2 * 1 := by
  have hblk_ne : ∀ k l : Fin 2, prodBlock blockSparseGapWitness k l ≠ 0 := fun k l h0 ↦ by
    simpa using congrFun (congrFun h0 (l - k)) (l - k)
  obtain ⟨hrow, hcol⟩ := card_prodBlock_ne_zero_fin_two hblk_ne
  have hnorm_le : ‖blockSparseGapWitness‖ ≤ 1 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    change ‖blockSparseGapWitness.toEuclideanLin x‖ ≤ ‖x‖
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let σ : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 :=
      { toFun := fun p ↦ (p.1 + p.2, p.2)
        invFun := fun q ↦ (q.1 - q.2, q.2)
        left_inv := fun ⟨k, i⟩ ↦ by ext <;> simp
        right_inv := fun ⟨l, j⟩ ↦ by ext <;> simp }
    have hcoord (p : Fin 2 × Fin 2) :
        (blockSparseGapWitness.toEuclideanLin x).ofLp p = x.ofLp (σ p) := by
      simp only [toLpLin_apply, mulVec, dotProduct, blockSparseGapWitness_apply]
      rw [Finset.sum_eq_single (σ p)]
      · simp [σ]
      · intro q _ hq
        have hne : q ≠ (p.1 + p.2, p.2) := hq
        simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    exact le_of_eq <|
      (Finset.sum_congr rfl fun p _ ↦ by rw [hcoord p]).trans (σ.sum_comp fun p ↦ ‖x.ofLp p‖ ^ 2)
  have hblk_norm : ∀ k l : Fin 2, ‖prodBlock blockSparseGapWitness k l‖ = 1 := fun k l ↦ by
    refine le_antisymm ((l2_opNorm_prodBlock_le blockSparseGapWitness k l).trans hnorm_le) ?_
    simpa using norm_apply_le_l2_opNorm (prodBlock blockSparseGapWitness k l) (l - k) (l - k)
  have hnorm : ‖blockSparseGapWitness‖ = 1 :=
    le_antisymm hnorm_le
      (by simpa only [hblk_norm 0 0] using l2_opNorm_prodBlock_le blockSparseGapWitness 0 0)
  refine ⟨hrow, hcol, hblk_norm, hnorm, by linarith, ?_⟩
  rw [hnorm, Real.mul_self_sqrt (by norm_num), mul_one]
  norm_num

end Witnesses

end Matrix
