module

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

import Mathlib.Data.Fintype.Perm

/-!
# S-Permutation Matrices, Dahl Factorization, and Sudoku Decompositions

Reusable combinatorial matrix infrastructure for `{0, 1}`-valued matrices, entrywise disjointness,
permutation matrices and their diagonal fixed points, $n^2 \times n^2$ S-permutation matrices
(Dahl, 2009), their unique block-diagonal factorization $B = C A D$, and Dahl's bijection between
$n^2 \times n^2$ Sudoku matrices and pairwise disjoint families of $n^2$ S-permutation matrices.

## Main declarations

* Zero-one & disjointness: `Matrix.IsZeroOneValued`, `Matrix.AreDisjointBinary`,
  `Matrix.areDisjointBinary_comm`, `Matrix.areDisjointBinary_iff_imp_eq_zero`.
* Permutation matrices & fixed points: `Matrix.permMatrix_apply`, `Matrix.permMatrix_injective`,
  `Matrix.isPermutationMatrix_iff_isZeroOneValued_and_existsUnique`, `Matrix.permMatrixTheta`,
  `Matrix.permMatrixSubmonoid`, `Matrix.permMatrixMulOpEquiv`, `Matrix.permMatrixInvMulEquiv`,
  `Matrix.permMatrixFinset`, `Matrix.card_permMatrixFinset`,
  `Matrix.fixedPointCount_permMatrixTheta`,
  `Matrix.permMatrixTheta_mem_derangements_iff_areDisjointBinary_one`.
* S-permutation matrices & Dahl factorization: `Matrix.subblockFinSq`, `Matrix.IsSPermMatrix`,
  `Matrix.IsSPermMatrixFinSq`, `Matrix.sPermFinSqEquiv`, `Matrix.sPermOfTuple`,
  `Matrix.sPermParamEquiv`, `Matrix.sPermMatrixFinset`, `Matrix.sPermMatrixFinSqFinset`,
  `Matrix.card_sPermMatrixFinset`, `Matrix.card_sPermMatrixFinSqFinset`, `Matrix.blockDiagProd`,
  `Matrix.blockDiagFinSq`, `Matrix.sPermMulEquiv`,
  `Matrix.existsUnique_isPermutationMatrix_eq_blockDiagProd_mul_mul`,
  `Matrix.existsUnique_isPermutationMatrix_eq_blockDiagFinSq_mul_mul`,
  `Matrix.areDisjointBinary_sPermMulEquiv_iff`.
* Sudoku decomposition: `Matrix.sudokuIndicator`, `Matrix.sudokuIndicatorFinSq`,
  `Matrix.sudokuDecompEquiv`, `Matrix.sudokuFinSqDecompEquiv`, `Matrix.sudokuFinSq_weightedSum_eq`,
  `Matrix.exists_isSudokuMatrixFinSq_map_succ_iff_existsUnique_sPerm_sum`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Zero-one matrices and entrywise disjointness -/

section ZeroOneAndDisjoint
variable {m n m' n' R : Type*}
section ZeroOne
variable [Zero R] [One R]
/-- A matrix `A : Matrix m n R` is `{0, 1}`-valued if every entry equals `0` or `1`. -/
def IsZeroOneValued (A : Matrix m n R) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

lemma isZeroOneValued_def (A : Matrix m n R) :
    A.IsZeroOneValued ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := Iff.rfl

@[simp, grind =] lemma isZeroOneValued_iff {A : Matrix m n R} :
    A.IsZeroOneValued ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := Iff.rfl

/-- `Matrix.IsZeroOneValued` is decidable on finite index types with decidable equality. -/
instance decidableIsZeroOneValued [Fintype m] [Fintype n] [DecidableEq R] (A : Matrix m n R) :
    Decidable A.IsZeroOneValued :=
  @decidable_of_iff (∀ i j, A i j = 0 ∨ A i j = 1) _ isZeroOneValued_iff.symm
    (@Fintype.decidableForallFintype m _
      (fun _ ↦ @Fintype.decidableForallFintype n _ (fun _ ↦ inferInstance) _) _)

lemma IsZeroOneValued.submatrix {A : Matrix m n R} (hA : A.IsZeroOneValued)
    (f : m' → m) (g : n' → n) : (A.submatrix f g).IsZeroOneValued := fun i j ↦ hA (f i) (g j)

lemma isZeroOneValued_submatrix_equiv_iff {A : Matrix m n R} (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).IsZeroOneValued ↔ A.IsZeroOneValued :=
  ⟨fun h i j ↦ by simpa using h (e₁.symm i) (e₂.symm j), fun h ↦ h.submatrix e₁ e₂⟩

lemma isZeroOneValued_reindex_iff {A : Matrix m n R} (e₁ : m ≃ m') (e₂ : n ≃ n') :
    (reindex e₁ e₂ A).IsZeroOneValued ↔ A.IsZeroOneValued :=
  isZeroOneValued_submatrix_equiv_iff e₁.symm e₂.symm
end ZeroOne

section Disjoint
variable [One R]
/-- Two matrices are entrywise disjoint binary matrices if no `(i, j)` has both entries `1`. -/
def AreDisjointBinary (A B : Matrix m n R) : Prop := ∀ i j, ¬ (A i j = 1 ∧ B i j = 1)

lemma areDisjointBinary_def (A B : Matrix m n R) :
    AreDisjointBinary A B ↔ ∀ i j, ¬ (A i j = 1 ∧ B i j = 1) := Iff.rfl

@[simp, grind =] lemma areDisjointBinary_iff {A B : Matrix m n R} :
    AreDisjointBinary A B ↔ ∀ i j, ¬ (A i j = 1 ∧ B i j = 1) := Iff.rfl

/-- `Matrix.AreDisjointBinary` is decidable on finite index types with decidable equality. -/
instance decidableAreDisjointBinary [Fintype m] [Fintype n] [DecidableEq R] (A B : Matrix m n R) :
    Decidable (AreDisjointBinary A B) :=
  @decidable_of_iff (∀ i j, ¬ (A i j = 1 ∧ B i j = 1)) _ areDisjointBinary_iff.symm
    (@Fintype.decidableForallFintype m _
      (fun _ ↦ @Fintype.decidableForallFintype n _ (fun _ ↦ inferInstance) _) _)

lemma AreDisjointBinary.symm {A B : Matrix m n R} (h : AreDisjointBinary A B) :
    AreDisjointBinary B A := fun i j ⟨hB, hA⟩ ↦ h i j ⟨hA, hB⟩

/-- Entrywise binary disjointness is symmetric in its matrix arguments. -/
theorem areDisjointBinary_comm {A B : Matrix m n R} :
    AreDisjointBinary A B ↔ AreDisjointBinary B A := ⟨.symm, .symm⟩

/-- For `{0, 1}`-valued `B` over `1 ≠ 0`, `AreDisjointBinary A B` iff `A i j = 1 → B i j = 0`. -/
theorem areDisjointBinary_iff_imp_eq_zero [Zero R] [NeZero (1 : R)]
    {A B : Matrix m n R} (hB : B.IsZeroOneValued) :
    AreDisjointBinary A B ↔ ∀ i j, A i j = 1 → B i j = 0 :=
  ⟨fun h i j hA ↦ (hB i j).resolve_right fun hB1 ↦ h i j ⟨hA, hB1⟩,
    fun h i j ⟨hA, hB1⟩ ↦ one_ne_zero (hB1.symm.trans (h i j hA))⟩

/-- A matrix with at least one `1`-entry is never entrywise disjoint from itself. -/
theorem not_areDisjointBinary_self_of_exists_eq_one {A : Matrix m n R}
    (h : ∃ i j, A i j = 1) : ¬ AreDisjointBinary A A :=
  let ⟨i, j, hij⟩ := h; fun hdisj ↦ hdisj i j ⟨hij, hij⟩

lemma AreDisjointBinary.submatrix {A B : Matrix m n R} (h : AreDisjointBinary A B)
    (f : m' → m) (g : n' → n) : AreDisjointBinary (A.submatrix f g) (B.submatrix f g) :=
  fun i j ↦ h (f i) (g j)

lemma areDisjointBinary_submatrix_equiv_iff {A B : Matrix m n R} (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    AreDisjointBinary (A.submatrix e₁ e₂) (B.submatrix e₁ e₂) ↔ AreDisjointBinary A B :=
  ⟨fun h i j ↦ by simpa using h (e₁.symm i) (e₂.symm j), fun h ↦ h.submatrix e₁ e₂⟩

lemma areDisjointBinary_reindex_iff {A B : Matrix m n R}
    (e₁ : m ≃ m') (e₂ : n ≃ n') :
    AreDisjointBinary (reindex e₁ e₂ A) (reindex e₁ e₂ B) ↔ AreDisjointBinary A B :=
  areDisjointBinary_submatrix_equiv_iff e₁.symm e₂.symm
end Disjoint
end ZeroOneAndDisjoint

/-! ### 2. Permutation matrices, $\theta$-correspondence, and diagonal fixed points -/

section PermutationMatrixAPI
variable {ι ι' R : Type*}

section BasicPerm
variable [DecidableEq ι] [Zero R] [One R]
/-- Entrywise evaluation of `Equiv.Perm.permMatrix R σ`. -/
theorem permMatrix_apply (σ : Equiv.Perm ι) (i j : ι) :
    (σ.permMatrix R) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Over a type with `1 ≠ 0`, `σ ↦ σ.permMatrix R` is injective on `Equiv.Perm ι`. -/
theorem permMatrix_injective [NeZero (1 : R)] :
    Function.Injective (fun σ : Equiv.Perm ι ↦ σ.permMatrix R) := by
  intro σ τ h; ext i; have hi := congrFun (congrFun h i) (σ i)
  dsimp only at hi; rw [permMatrix_apply, permMatrix_apply, ite_eq_left rfl] at hi
  by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hi; exact one_ne_zero hi

/-- Every permutation matrix `σ.permMatrix R` is `{0, 1}`-valued. -/
theorem isZeroOneValued_permMatrix (σ : Equiv.Perm ι) : (σ.permMatrix R).IsZeroOneValued :=
  fun i j ↦ by rw [permMatrix_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Over `1 ≠ 0`, a square matrix is a permutation matrix iff it is `{0, 1}`-valued and has a
unique `1` in every row and every column. -/
theorem isPermutationMatrix_iff_isZeroOneValued_and_existsUnique [NeZero (1 : R)]
    (A : Matrix ι ι R) :
    A.IsPermutationMatrix ↔
      A.IsZeroOneValued ∧ (∀ i, ∃! j, A i j = 1) ∧ (∀ j, ∃! i, A i j = 1) := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨h01, hrow, hcol⟩ ↦ ?_⟩
  · subst hσ
    have h1 : ∀ i j, (σ.permMatrix R) i j = 1 ↔ σ i = j := fun i j ↦ by
      rw [permMatrix_apply]; split_ifs with h <;> simp [h, zero_ne_one]
    exact ⟨isZeroOneValued_permMatrix σ,
      fun i ↦ ⟨σ i, (h1 i (σ i)).mpr rfl, fun k hk ↦ ((h1 i k).mp hk).symm⟩,
      fun j ↦ ⟨σ.symm j, (h1 _ j).mpr (σ.apply_symm_apply j),
        fun k hk ↦ (σ.symm_apply_eq.mpr ((h1 k j).mp hk).symm).symm⟩⟩
  · rw [isPermutationMatrix_iff_unique_one]
    exact ⟨fun i ↦ let ⟨j, hj1, hju⟩ := hrow i
        ⟨j, hj1, fun k hk ↦ (h01 i k).resolve_right fun h1 ↦ hk (hju k h1)⟩,
      fun j ↦ let ⟨i, hi1, hiu⟩ := hcol j
        ⟨i, hi1, fun k hk ↦ (h01 k j).resolve_right fun h1 ↦ hk (hiu k h1)⟩⟩

private lemma reindex_permMatrix [DecidableEq ι'] (e : ι ≃ ι') (σ : Equiv.Perm ι) :
    reindex e e (σ.permMatrix R) = Equiv.Perm.permMatrix R (e.symm.trans (σ.trans e)) := by
  ext i j; simp only [reindex_apply, submatrix_apply, permMatrix_apply, Equiv.trans_apply]
  have hiff : σ (e.symm i) = e.symm j ↔ e (σ (e.symm i)) = j :=
    ⟨fun h ↦ by simp [h], fun h ↦ e.injective (by simp [h])⟩
  simp only [hiff]; by_cases h : e (σ (e.symm i)) = j <;> simp [h]

/-- Symmetrically reindexing a square matrix by a bijection preserves permutation matrices. -/
theorem isPermutationMatrix_reindex_iff [DecidableEq ι'] (e : ι ≃ ι')
    {A : Matrix ι ι R} : (reindex e e A).IsPermutationMatrix ↔ A.IsPermutationMatrix := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨e.trans (τ.trans e.symm), ?_⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨e.symm.trans (σ.trans e), hσ ▸ reindex_permMatrix e σ⟩⟩
  have hinv := congrArg (reindex e.symm e.symm) hτ; rw [reindex_permMatrix e.symm τ] at hinv
  exact (show reindex e.symm e.symm (reindex e e A) = A by ext i j; simp).symm.trans hinv

/-- The identity matrix is a permutation matrix. -/
theorem isPermutationMatrix_one : (1 : Matrix ι ι R).IsPermutationMatrix := ⟨1, permMatrix_one.symm⟩

section Theta
variable [NeZero (1 : R)]
/-- Canonical bijection between permutation matrices over `R` (`1 ≠ 0`) and `Equiv.Perm ι`. -/
noncomputable def permMatrixTheta : {A : Matrix ι ι R // A.IsPermutationMatrix} ≃ Equiv.Perm ι where
  toFun A := Classical.choose A.property
  invFun σ := ⟨σ.permMatrix R, ⟨σ, rfl⟩⟩
  left_inv A := Subtype.ext (Classical.choose_spec A.property).symm
  right_inv σ := permMatrix_injective
    (Classical.choose_spec (⟨σ, rfl⟩ : (σ.permMatrix R).IsPermutationMatrix)).symm

@[simp, grind =] lemma permMatrix_permMatrixTheta
    (A : {A : Matrix ι ι R // A.IsPermutationMatrix}) :
    (permMatrixTheta A).permMatrix R = A.val := (Classical.choose_spec A.property).symm

@[simp, grind =] lemma permMatrixTheta_permMatrix (σ : Equiv.Perm ι) :
    permMatrixTheta ⟨σ.permMatrix R, ⟨σ, rfl⟩⟩ = σ :=
  (permMatrixTheta (ι := ι) (R := R)).right_inv σ

@[simp, grind =] lemma permMatrixTheta_symm_apply_coe (σ : Equiv.Perm ι) :
    ((permMatrixTheta (ι := ι) (R := R)).symm σ).val = σ.permMatrix R := rfl

/-- An entry `A.1 i j` of a permutation matrix equals `1` iff `permMatrixTheta A i = j`. -/
theorem apply_eq_one_iff_permMatrixTheta (A : {A : Matrix ι ι R // A.IsPermutationMatrix})
    (i j : ι) : A.val i j = 1 ↔ permMatrixTheta A i = j := by
  rw [← permMatrix_permMatrixTheta A, permMatrix_apply]; split_ifs with h <;> simp [h, zero_ne_one]

/-- `Matrix.permMatrixTheta` sends the identity matrix to the identity permutation. -/
@[simp, grind =] theorem permMatrixTheta_one :
    permMatrixTheta ⟨(1 : Matrix ι ι R), isPermutationMatrix_one⟩ = 1 :=
  permMatrix_injective (R := R) (by dsimp only; rw [permMatrix_permMatrixTheta, permMatrix_one])

/-- The fixed-point finset of `permMatrixTheta A` consists of diagonal positions `A.1 i i = 1`. -/
theorem fixedPointFinset_permMatrixTheta [Fintype ι] [DecidableEq R]
    (A : {A : Matrix ι ι R // A.IsPermutationMatrix}) :
    (permMatrixTheta A).fixedPointFinset = Finset.univ.filter fun i ↦ A.val i i = 1 := by
  ext i; simp [Equiv.Perm.mem_fixedPointFinset_iff, apply_eq_one_iff_permMatrixTheta]

/-- The fixed-point count of `permMatrixTheta A` equals the count of diagonal `1`-entries. -/
theorem fixedPointCount_permMatrixTheta [Fintype ι] [DecidableEq R]
    (A : {A : Matrix ι ι R // A.IsPermutationMatrix}) :
    (permMatrixTheta A).fixedPointCount = (Finset.univ.filter fun i ↦ A.val i i = 1).card := by
  rw [Equiv.Perm.fixedPointCount_def, fixedPointFinset_permMatrixTheta]

/-- `permMatrixTheta A` is a derangement iff `A` is entrywise disjoint from the identity `1`. -/
theorem permMatrixTheta_mem_derangements_iff_areDisjointBinary_one
    (A : {A : Matrix ι ι R // A.IsPermutationMatrix}) :
    permMatrixTheta A ∈ derangements ι ↔ AreDisjointBinary A.val 1 := by
  rw [Equiv.Perm.mem_derangements, areDisjointBinary_iff]
  refine ⟨fun h i j ⟨hA, h1⟩ ↦ ?_, fun h i hi ↦
    h i i ⟨(apply_eq_one_iff_permMatrixTheta A i i).mpr hi, Matrix.one_apply_eq i⟩⟩
  by_cases hij : i = j
  · subst hij; exact h i ((apply_eq_one_iff_permMatrixTheta A i i).mp hA)
  · rw [Matrix.one_apply_ne hij] at h1; exact one_ne_zero h1.symm
end Theta
end BasicPerm

/-- The product of two permutation matrices over a non-associative semiring is a permutation
matrix. -/
theorem isPermutationMatrix_mul [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]
    {A B : Matrix ι ι R} (hA : A.IsPermutationMatrix) (hB : B.IsPermutationMatrix) :
    (A * B).IsPermutationMatrix :=
  let ⟨σ, hσ⟩ := hA; let ⟨τ, hτ⟩ := hB; ⟨τ * σ, hσ ▸ hτ ▸ (permMatrix_mul τ σ).symm⟩

/-- `Matrix.permMatrixTheta` is anti-multiplicative on permutation matrices. -/
theorem permMatrixTheta_mul [Fintype ι] [DecidableEq ι] [NonAssocSemiring R] [NeZero (1 : R)]
    {A B : Matrix ι ι R} (hA : A.IsPermutationMatrix) (hB : B.IsPermutationMatrix) :
    permMatrixTheta ⟨A * B, isPermutationMatrix_mul hA hB⟩ =
      permMatrixTheta ⟨B, hB⟩ * permMatrixTheta ⟨A, hA⟩ :=
  permMatrix_injective (R := R) (by
    dsimp only; rw [permMatrix_permMatrixTheta, permMatrix_mul,
      permMatrix_permMatrixTheta, permMatrix_permMatrixTheta])
section PermSubmonoid
variable (ι R : Type*) [Fintype ι] [DecidableEq ι] [Semiring R]
/-- The multiplicative submonoid of all permutation matrices in `Matrix ι ι R`. -/
def permMatrixSubmonoid : Submonoid (Matrix ι ι R) where
  carrier := {A | A.IsPermutationMatrix}
  one_mem' := isPermutationMatrix_one
  mul_mem' := isPermutationMatrix_mul

@[simp, grind =] lemma mem_permMatrixSubmonoid_iff {A : Matrix ι ι R} :
    A ∈ permMatrixSubmonoid ι R ↔ A.IsPermutationMatrix := Iff.rfl

/-- Multiplicative isomorphism `permMatrixSubmonoid ι R ≃* (Equiv.Perm ι)ᵐᵒᵖ`. -/
noncomputable def permMatrixMulOpEquiv [NeZero (1 : R)] :
    permMatrixSubmonoid ι R ≃* (Equiv.Perm ι)ᵐᵒᵖ where
  toFun A := MulOpposite.op (permMatrixTheta ⟨A.val, A.property⟩)
  invFun σ := ⟨(MulOpposite.unop σ).permMatrix R, ⟨MulOpposite.unop σ, rfl⟩⟩
  left_inv A := Subtype.ext (permMatrix_permMatrixTheta ⟨A.val, A.property⟩)
  right_inv σ := by simp [permMatrixTheta_permMatrix]
  map_mul' A B := by
    change MulOpposite.op
        (permMatrixTheta ⟨A.val * B.val, isPermutationMatrix_mul A.property B.property⟩) = _
    rw [permMatrixTheta_mul A.property B.property, MulOpposite.op_mul]

@[simp, grind =] lemma permMatrixMulOpEquiv_apply [NeZero (1 : R)] (A : permMatrixSubmonoid ι R) :
    permMatrixMulOpEquiv (ι := ι) (R :=
        R) A = MulOpposite.op (permMatrixTheta ⟨A.val, A.property⟩) := rfl

@[simp, grind =] lemma permMatrixMulOpEquiv_symm_apply_coe [NeZero (1 : R)]
    (σ : (Equiv.Perm ι)ᵐᵒᵖ) :
    ((permMatrixMulOpEquiv (ι := ι) (R := R)).symm σ).val = (MulOpposite.unop σ).permMatrix R := rfl

/-- Multiplicative isomorphism `permMatrixSubmonoid ι R ≃* Equiv.Perm ι` via inverse `θ`. -/
noncomputable def permMatrixInvMulEquiv [NeZero (1 : R)] :
    permMatrixSubmonoid ι R ≃* Equiv.Perm ι where
  toFun A := (permMatrixTheta ⟨A.val, A.property⟩)⁻¹
  invFun σ := ⟨σ⁻¹.permMatrix R, ⟨σ⁻¹, rfl⟩⟩
  left_inv A := Subtype.ext (by simp)
  right_inv σ := by simp [permMatrixTheta_permMatrix]
  map_mul' A B := by
    change (permMatrixTheta ⟨A.val * B.val, isPermutationMatrix_mul A.property B.property⟩)⁻¹ = _
    rw [permMatrixTheta_mul A.property B.property, _root_.mul_inv_rev]

@[simp, grind =] lemma permMatrixInvMulEquiv_apply [NeZero (1 : R)] (A : permMatrixSubmonoid ι R) :
    permMatrixInvMulEquiv (ι := ι) (R := R) A = (permMatrixTheta ⟨A.val, A.property⟩)⁻¹ := rfl

@[simp, grind =] lemma permMatrixInvMulEquiv_symm_apply_coe [NeZero (1 : R)] (σ : Equiv.Perm ι) :
    ((permMatrixInvMulEquiv (ι := ι) (R := R)).symm σ).val = σ⁻¹.permMatrix R := rfl
end PermSubmonoid
/-- The finite set of all $n \times n$ permutation matrices over `R`. -/
def permMatrixFinset (n : ℕ) (R : Type*) [Zero R] [One R] [DecidableEq R] :
    Finset (Matrix (Fin n) (Fin n) R) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix R

@[simp, grind =] lemma mem_permMatrixFinset_iff {n : ℕ} {R : Type*} [Zero R] [One R] [DecidableEq R]
    {A : Matrix (Fin n) (Fin n) R} : A ∈ permMatrixFinset n R ↔ A.IsPermutationMatrix := by
  simp [permMatrixFinset, isPermutationMatrix_def, eq_comm]

/-- Over a type with `1 ≠ 0`, there are `n!` permutation matrices of size $n \times n$. -/
theorem card_permMatrixFinset (n : ℕ) (R : Type*) [Zero R] [One R] [DecidableEq R]
    [NeZero (1 : R)] : (permMatrixFinset n R).card = n.factorial := by
  rw [permMatrixFinset, Finset.card_image_of_injective _ permMatrix_injective,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
end PermutationMatrixAPI

/-! ### 3. Contiguous subblocks, S-permutation matrices, and Dahl's factorization -/

section SPermutationMatrices

/-- The `(k, l)`-th contiguous $n \times n$ subblock of a flat $n^2 \times n^2$ matrix `A`. -/
def subblockFinSq {n : ℕ} {R : Type*} (A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R) (k l : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ A (sudokuBlockEquiv n (k, i)) (sudokuBlockEquiv n (l, j))

@[simp, grind =] lemma subblockFinSq_apply {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R) (k l i j : Fin n) :
    A.subblockFinSq k l i j = A (sudokuBlockEquiv n (k, i)) (sudokuBlockEquiv n (l, j)) := rfl

/-- Two flat $n^2 \times n^2$ matrices agree if all of their contiguous subblocks agree. -/
theorem ext_subblockFinSq {n : ℕ} {R : Type*} {A B : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R}
    (h : ∀ k l : Fin n, A.subblockFinSq k l = B.subblockFinSq k l) : A = B := by
  ext r c; obtain ⟨⟨k, i⟩, rfl⟩ := (sudokuBlockEquiv n).surjective r
  obtain ⟨⟨l, j⟩, rfl⟩ := (sudokuBlockEquiv n).surjective c
  exact congrFun (congrFun (h k l) i) j

section SPermPreds
variable {n : ℕ} {R : Type*} [Zero R] [One R]
/-- A product-indexed $n^2 \times n^2$ matrix is an S-permutation matrix if it is `{0, 1}`-valued
and has a unique `1` in every row, every column, and every $n \times n$ subblock `(k, l)`. -/
def IsSPermMatrix (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) : Prop :=
  A.IsZeroOneValued ∧ (∀ r, ∃! c, A r c = 1) ∧ (∀ c, ∃! r, A r c = 1) ∧
    (∀ k l : Fin n, ∃! p : Fin n × Fin n, A (k, p.1) (l, p.2) = 1)

lemma isSPermMatrix_def (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    A.IsSPermMatrix ↔ A.IsZeroOneValued ∧ (∀ r, ∃! c, A r c = 1) ∧ (∀ c, ∃! r, A r c = 1) ∧
      (∀ k l : Fin n, ∃! p : Fin n × Fin n, A (k, p.1) (l, p.2) = 1) := Iff.rfl

lemma isSPermMatrix_iff {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R} :
    A.IsSPermMatrix ↔ A.IsZeroOneValued ∧ (∀ r, ∃! c, A r c = 1) ∧ (∀ c, ∃! r, A r c = 1) ∧
      (∀ k l : Fin n, ∃! p : Fin n × Fin n, A (k, p.1) (l, p.2) = 1) := Iff.rfl

lemma IsSPermMatrix.isZeroOneValued {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) : A.IsZeroOneValued := hA.1

lemma IsSPermMatrix.existsUnique_col {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (r : Fin n × Fin n) : ∃! c, A r c = 1 := hA.2.1 r

lemma IsSPermMatrix.existsUnique_row {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (c : Fin n × Fin n) : ∃! r, A r c = 1 := hA.2.2.1 c

lemma IsSPermMatrix.existsUnique_subblock {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (k l : Fin n) :
    ∃! p : Fin n × Fin n, A (k, p.1) (l, p.2) = 1 := hA.2.2.2 k l

/-- Over `1 ≠ 0`, every product-indexed S-permutation matrix is a permutation matrix. -/
theorem IsSPermMatrix.isPermutationMatrix [NeZero (1 : R)]
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R} (hA : A.IsSPermMatrix) :
    A.IsPermutationMatrix :=
  (isPermutationMatrix_iff_isZeroOneValued_and_existsUnique A).mpr ⟨hA.1, hA.2.1, hA.2.2.1⟩

/-- `Matrix.IsSPermMatrix` is decidable when scalar equality is decidable. -/
instance decidableIsSPermMatrix [DecidableEq R]
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) : Decidable A.IsSPermMatrix := by
  have dEx {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
      Decidable (∃ x : α, p x ∧ ∀ y : α, p y → y = x) :=
    @Fintype.decidableExistsFintype α _ (fun _ ↦ @instDecidableAnd _ _ _
      (@Fintype.decidableForallFintype α _ (fun _ ↦ inferInstance) _)) _
  exact @decidable_of_iff (A.IsZeroOneValued ∧ (∀ r, ∃ c, A r c = 1 ∧ ∀ c', A r c' = 1 → c' = c) ∧
      (∀ c, ∃ r, A r c = 1 ∧ ∀ r', A r' c = 1 → r' = r) ∧ (∀ k l : Fin n, ∃ p : Fin n × Fin n,
        A (k, p.1) (l, p.2) = 1 ∧ ∀ q : Fin n × Fin n, A (k, q.1) (l, q.2) = 1 → q = p))
    _ isSPermMatrix_iff.symm (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _
      (@Fintype.decidableForallFintype _ _ (fun _ ↦ dEx _) _) (@instDecidableAnd _ _
      (@Fintype.decidableForallFintype _ _ (fun _ ↦ dEx _) _) (@Fintype.decidableForallFintype _ _
        (fun _ ↦ @Fintype.decidableForallFintype _ _ (fun _ ↦ dEx _) _) _))))

/-- A flat $n^2 \times n^2$ matrix is an S-permutation matrix if its pullback along
`Matrix.sudokuBlockEquiv` satisfies `Matrix.IsSPermMatrix`. -/
def IsSPermMatrixFinSq (A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R) : Prop :=
  (A.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n)).IsSPermMatrix

lemma isSPermMatrixFinSq_def (A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R) :
    A.IsSPermMatrixFinSq ↔ (A.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n)).IsSPermMatrix :=
  Iff.rfl

@[simp, grind =] lemma isSPermMatrix_submatrix_sudokuBlockEquiv_iff
    {A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R} :
    (A.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n)).IsSPermMatrix ↔ A.IsSPermMatrixFinSq :=
  Iff.rfl

/-- Reindexing along `Matrix.sudokuBlockEquiv` preserves the S-permutation property. -/
theorem isSPermMatrixFinSq_reindex_sudokuBlockEquiv_iff
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R} :
    (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) A).IsSPermMatrixFinSq ↔ A.IsSPermMatrix := by
  rw [isSPermMatrixFinSq_def, show (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) A).submatrix
    (sudokuBlockEquiv n) (sudokuBlockEquiv n) = A by ext r c; simp]

/-- Direct characterization of `Matrix.IsSPermMatrixFinSq` via `Matrix.subblockFinSq`. -/
theorem isSPermMatrixFinSq_iff_subblockFinSq {A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R} :
    A.IsSPermMatrixFinSq ↔
      A.IsZeroOneValued ∧ (∀ r, ∃! c, A r c = 1) ∧ (∀ c, ∃! r, A r c = 1) ∧
        (∀ k l : Fin n, ∃! p : Fin n × Fin n, A.subblockFinSq k l p.1 p.2 = 1) := by
  have htr : ∀ (P : Fin (n ^ 2) → Fin (n ^ 2) → Prop),
      (∀ p, ∃! q, P (sudokuBlockEquiv n p) (sudokuBlockEquiv n q)) ↔ (∀ r, ∃! c, P r c) := fun P ↦
    ⟨fun h r ↦ by
        obtain ⟨p, rfl⟩ := (sudokuBlockEquiv n).surjective r; obtain ⟨q, hq, hu⟩ := h p
        exact ⟨sudokuBlockEquiv n q, hq, fun c hc ↦ by
          obtain ⟨q', rfl⟩ := (sudokuBlockEquiv n).surjective c
          exact congrArg (sudokuBlockEquiv n) (hu q' hc)⟩,
      fun h p ↦ let ⟨c, hc, hu⟩ := h (sudokuBlockEquiv n p)
        ⟨(sudokuBlockEquiv n).symm c, by simpa using hc, fun q hq ↦
          (sudokuBlockEquiv n).injective (by simpa using hu (sudokuBlockEquiv n q) hq)⟩⟩
  rw [isSPermMatrixFinSq_def, isSPermMatrix_iff, isZeroOneValued_submatrix_equiv_iff]
  exact and_congr_right fun _ ↦
    and_congr (htr fun r c ↦ A r c = 1) (and_congr (htr fun c r ↦ A r c = 1) Iff.rfl)

/-- `Matrix.IsSPermMatrixFinSq` is decidable when scalar equality is decidable. -/
instance decidableIsSPermMatrixFinSq [DecidableEq R] (A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R) :
    Decidable A.IsSPermMatrixFinSq := decidable_of_iff _ (isSPermMatrixFinSq_def A).symm
end SPermPreds

/-- Canonical equivalence reindexing flat and product-indexed S-permutation matrices. -/
def sPermFinSqEquiv (n : ℕ) (R : Type*) [Zero R] [One R] :
    {A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R // A.IsSPermMatrixFinSq} ≃
      {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R // A.IsSPermMatrix} where
  toFun A := ⟨A.val.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n), A.property⟩
  invFun A := ⟨reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) A.val,
    isSPermMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr A.property⟩
  left_inv _ := Subtype.ext (by ext r c; simp)
  right_inv _ := Subtype.ext (by ext r c; simp)

@[simp, grind =] lemma sPermFinSqEquiv_apply_coe {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : {A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R // A.IsSPermMatrixFinSq}) :
    (sPermFinSqEquiv n R A).val = A.val.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n) := rfl

@[simp, grind =] lemma sPermFinSqEquiv_symm_apply_coe {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R // A.IsSPermMatrix}) :
    ((sPermFinSqEquiv n R).symm A).val =
        reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) A.val := rfl

section SPermParam
variable {n : ℕ} (R : Type*) [Zero R] [One R]
/-- Product-indexed S-permutation matrix for `(α, β)`: unique `1` in block `(k, l)` is at
`(α k l, β l k)`. -/
def sPermOfTuple (α β : Fin n → Equiv.Perm (Fin n)) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun r c ↦ if r.2 = α r.1 c.1 ∧ c.2 = β c.1 r.1 then 1 else 0

@[simp, grind =] lemma sPermOfTuple_apply (α β : Fin n → Equiv.Perm (Fin n))
    (r c : Fin n × Fin n) :
    sPermOfTuple R α β r c = if r.2 = α r.1 c.1 ∧ c.2 = β c.1 r.1 then 1 else 0 := rfl

private lemma sPermOfTuple_eq_one_iff [NeZero (1 : R)] (α β : Fin n → Equiv.Perm (Fin n))
    (r c : Fin n × Fin n) : sPermOfTuple R α β r c = 1 ↔ r.2 = α r.1 c.1 ∧ c.2 = β c.1 r.1 := by
  rw [sPermOfTuple_apply]; split_ifs with h <;> simp [h, zero_ne_one]

/-- Over a type with `1 ≠ 0`, `Matrix.sPermOfTuple R α β` is an S-permutation matrix. -/
theorem isSPermMatrix_sPermOfTuple [NeZero (1 : R)] (α β : Fin n → Equiv.Perm (Fin n)) :
    (sPermOfTuple R α β).IsSPermMatrix := by
  rw [isSPermMatrix_iff]
  refine ⟨fun r c ↦ ?_, fun ⟨k, r⟩ ↦ ?_, fun ⟨l, c⟩ ↦ ?_, fun k l ↦ ?_⟩
  · rw [sPermOfTuple_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · refine ⟨((α k)⁻¹ r, β ((α k)⁻¹ r) k), ?_, fun ⟨l, c⟩ h ↦ ?_⟩
    · dsimp only; rw [sPermOfTuple_eq_one_iff]; exact ⟨by simp, rfl⟩
    · dsimp only at h; rw [sPermOfTuple_eq_one_iff] at h
      have hl : l = (α k)⁻¹ r := (α k).eq_symm_apply.mpr h.1.symm; subst hl; exact Prod.ext rfl h.2
  · refine ⟨((β l)⁻¹ c, α ((β l)⁻¹ c) l), ?_, fun ⟨k, r⟩ h ↦ ?_⟩
    · dsimp only; rw [sPermOfTuple_eq_one_iff]; exact ⟨rfl, by simp⟩
    · dsimp only at h; rw [sPermOfTuple_eq_one_iff] at h
      have hk : k = (β l)⁻¹ c := (β l).eq_symm_apply.mpr h.2.symm; subst hk; exact Prod.ext rfl h.1
  · refine ⟨(α k l, β l k), ?_, fun ⟨r, c⟩ h ↦ ?_⟩
    · dsimp only; rw [sPermOfTuple_eq_one_iff]; exact ⟨rfl, rfl⟩
    · dsimp only at h; rw [sPermOfTuple_eq_one_iff] at h; exact Prod.ext h.1 h.2
end SPermParam
section SPermTuples
variable {n : ℕ} {R : Type*} [Zero R] [One R]
/-- Row-band permutation tuple `α`: `α k l` is the local row of the unique `1` in block `(k, l)`. -/
noncomputable def IsSPermMatrix.rowPermTuple {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun l ↦ (Classical.choose (hA.existsUnique_subblock k l)).1)
    (Finite.injective_iff_bijective.mp fun l₁ l₂ heq ↦ by
      have hp₁ := (Classical.choose_spec (hA.existsUnique_subblock k l₁)).1
      have hp₂ := (Classical.choose_spec (hA.existsUnique_subblock k l₂)).1
      dsimp only at hp₁ hp₂; rw [← heq] at hp₂
      exact congrArg Prod.fst ((hA.existsUnique_col (k, _)).unique hp₁ hp₂))

/-- Column-stack permutation tuple `β`: `β l k` is the local column of the `1` in `(k, l)`. -/
noncomputable def IsSPermMatrix.colPermTuple {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (l : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun k ↦ (Classical.choose (hA.existsUnique_subblock k l)).2)
    (Finite.injective_iff_bijective.mp fun k₁ k₂ heq ↦ by
      have hp₁ := (Classical.choose_spec (hA.existsUnique_subblock k₁ l)).1
      have hp₂ := (Classical.choose_spec (hA.existsUnique_subblock k₂ l)).1
      dsimp only at hp₁ hp₂; rw [← heq] at hp₂
      exact congrArg Prod.fst ((hA.existsUnique_row (l, _)).unique hp₁ hp₂))

lemma IsSPermMatrix.apply_rowPermTuple_colPermTuple {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (k l : Fin n) :
    A (k, hA.rowPermTuple k l) (l, hA.colPermTuple l k) = 1 :=
  (Classical.choose_spec (hA.existsUnique_subblock k l)).1

/-- `A (k, r) (l, c) = 1` iff `r = hA.rowPermTuple k l` and `c = hA.colPermTuple l k`. -/
theorem IsSPermMatrix.apply_eq_one_iff {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (k r l c : Fin n) :
    A (k, r) (l, c) = 1 ↔ r = hA.rowPermTuple k l ∧ c = hA.colPermTuple l k := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hr, hc⟩ ↦ hr ▸ hc ▸ hA.apply_rowPermTuple_colPermTuple k l⟩
  have huniq := (hA.existsUnique_subblock k l).unique (y₁ := (r, c))
    (y₂ := (hA.rowPermTuple k l, hA.colPermTuple l k)) h1 (hA.apply_rowPermTuple_colPermTuple k l)
  exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩

/-- Every product-indexed S-permutation matrix is reconstructed via `Matrix.sPermOfTuple`. -/
theorem IsSPermMatrix.eq_sPermOfTuple {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) : A = sPermOfTuple R hA.rowPermTuple hA.colPermTuple := by
  ext ⟨k, r⟩ ⟨l, c⟩; rw [sPermOfTuple_apply]; split_ifs with h
  · exact (hA.apply_eq_one_iff k r l c).mpr h
  · exact (hA.isZeroOneValued (k, r) (l, c)).resolve_right fun h1 ↦
      h ((hA.apply_eq_one_iff k r l c).mp h1)

@[simp, grind =] lemma rowPermTuple_sPermOfTuple [NeZero (1 : R)]
    (α β : Fin n → Equiv.Perm (Fin n)) : (isSPermMatrix_sPermOfTuple R α β).rowPermTuple = α :=
  funext fun k ↦ Equiv.ext fun l ↦ ((sPermOfTuple_eq_one_iff R α β _ _).mp
    ((isSPermMatrix_sPermOfTuple R α β).apply_rowPermTuple_colPermTuple k l)).1

@[simp, grind =] lemma colPermTuple_sPermOfTuple [NeZero (1 : R)]
    (α β : Fin n → Equiv.Perm (Fin n)) : (isSPermMatrix_sPermOfTuple R α β).colPermTuple = β :=
  funext fun l ↦ Equiv.ext fun k ↦ ((sPermOfTuple_eq_one_iff R α β _ _).mp
    ((isSPermMatrix_sPermOfTuple R α β).apply_rowPermTuple_colPermTuple k l)).2
end SPermTuples
section SPermEnum
variable (n : ℕ) (R : Type*) [Zero R] [One R]
/-- Dahl's canonical bijection parameterizing product-indexed $n^2 \times n^2$ S-permutation
matrices by pairs of $n$-tuples of permutations of `Fin n`. -/
noncomputable def sPermParamEquiv [NeZero (1 : R)] :
    ((Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))) ≃
      {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R // A.IsSPermMatrix} where
  toFun p := ⟨sPermOfTuple R p.1 p.2, isSPermMatrix_sPermOfTuple R p.1 p.2⟩
  invFun A := (A.property.rowPermTuple, A.property.colPermTuple)
  left_inv p := Prod.ext (rowPermTuple_sPermOfTuple p.1 p.2) (colPermTuple_sPermOfTuple p.1 p.2)
  right_inv A := Subtype.ext A.property.eq_sPermOfTuple.symm

@[simp, grind =] lemma sPermParamEquiv_apply_coe [NeZero (1 : R)]
    (p : (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))) :
    (sPermParamEquiv n R p).val = sPermOfTuple R p.1 p.2 := rfl

@[simp, grind =] lemma sPermParamEquiv_symm_apply [NeZero (1 : R)]
    (A : {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R // A.IsSPermMatrix}) :
    (sPermParamEquiv n R).symm A = (A.property.rowPermTuple, A.property.colPermTuple) := rfl

/-- Finite set of all product-indexed $n^2 \times n^2$ S-permutation matrices over `R`. -/
def sPermMatrixFinset [DecidableEq R] : Finset (Matrix (Fin n × Fin n) (Fin n × Fin n) R) :=
  Finset.univ.image fun p : (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n)) ↦
    sPermOfTuple R p.1 p.2

/-- Dahl's enumeration theorem: there are $(n!)^{2n}$ product-indexed S-permutation matrices. -/
theorem card_sPermMatrixFinset [DecidableEq R] [NeZero (1 : R)] :
    (sPermMatrixFinset n R).card = (n.factorial) ^ (2 * n) := by
  have hinj : Function.Injective
      (fun p : (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n)) ↦
        sPermOfTuple R p.1 p.2) := fun _ _ h ↦ (sPermParamEquiv n R).injective (Subtype.ext h)
  rw [sPermMatrixFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, ← pow_add, two_mul]

/-- Finite set of all flat $n^2 \times n^2$ S-permutation matrices over `R`. -/
def sPermMatrixFinSqFinset [DecidableEq R] : Finset (Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R) :=
  (sPermMatrixFinset n R).image (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n))

/-- Dahl's enumeration theorem: there are $(n!)^{2n}$ flat S-permutation matrices. -/
theorem card_sPermMatrixFinSqFinset [DecidableEq R] [NeZero (1 : R)] :
    (sPermMatrixFinSqFinset n R).card = (n.factorial) ^ (2 * n) := by
  rw [sPermMatrixFinSqFinset,
    Finset.card_image_of_injective _ (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n)).injective,
    card_sPermMatrixFinset]
end SPermEnum
@[simp, grind =] lemma mem_sPermMatrixFinset_iff {n : ℕ} {R : Type*} [Zero R] [One R]
    [DecidableEq R] [NeZero (1 : R)] {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R} :
    A ∈ sPermMatrixFinset n R ↔ A.IsSPermMatrix := by
  rw [sPermMatrixFinset, Finset.mem_image]
  exact ⟨fun ⟨p, _, hp⟩ ↦ hp ▸ isSPermMatrix_sPermOfTuple R p.1 p.2,
    fun hA ↦ ⟨(hA.rowPermTuple, hA.colPermTuple), Finset.mem_univ _, hA.eq_sPermOfTuple.symm⟩⟩

@[simp, grind =] lemma mem_sPermMatrixFinSqFinset_iff {n : ℕ} {R : Type*} [Zero R] [One R]
    [DecidableEq R] [NeZero (1 : R)] {A : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R} :
    A ∈ sPermMatrixFinSqFinset n R ↔ A.IsSPermMatrixFinSq := by
  rw [sPermMatrixFinSqFinset, Finset.mem_image]
  exact ⟨fun ⟨B, hB, hEq⟩ ↦ hEq ▸
      isSPermMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr (mem_sPermMatrixFinset_iff.mp hB),
    fun hA ↦ ⟨A.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n),
      mem_sPermMatrixFinset_iff.mpr hA, by ext r c; simp⟩⟩
section BlockDiag
variable {n : ℕ} {R : Type*}
/-- Block-diagonal product-indexed $n^2 \times n^2$ matrix with diagonal blocks `C k`. -/
def blockDiagProd [Zero R] (C : Fin n → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun r c ↦ if r.1 = c.1 then C r.1 r.2 c.2 else 0

@[simp, grind =] lemma blockDiagProd_apply [Zero R] (C : Fin n → Matrix (Fin n) (Fin n) R)
    (r c : Fin n × Fin n) : blockDiagProd C r c = if r.1 = c.1 then C r.1 r.2 c.2 else 0 := rfl

/-- Block-diagonal flat $n^2 \times n^2$ matrix with contiguous diagonal blocks `C k`. -/
def blockDiagFinSq [Zero R] (C : Fin n → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R :=
  reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) (blockDiagProd C)

lemma blockDiagFinSq_def [Zero R] (C : Fin n → Matrix (Fin n) (Fin n) R) :
    blockDiagFinSq C = reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) (blockDiagProd C) := rfl

@[simp, grind =] lemma subblockFinSq_blockDiagFinSq [Zero R]
    (C : Fin n → Matrix (Fin n) (Fin n) R) (k l : Fin n) :
    (blockDiagFinSq C).subblockFinSq k l = if k = l then C k else 0 := by
  ext i j; simp [blockDiagFinSq, subblockFinSq_apply]; split_ifs <;> rfl

/-- Over `1 ≠ 0`, `blockDiagProd C` is a permutation matrix iff each block `C k` is. -/
theorem isPermutationMatrix_blockDiagProd_iff [Zero R] [One R] [NeZero (1 : R)]
    {C : Fin n → Matrix (Fin n) (Fin n) R} :
    (blockDiagProd C).IsPermutationMatrix ↔ ∀ k, (C k).IsPermutationMatrix := by
  refine ⟨fun ⟨σ, hσ⟩ k ↦ ?_, fun hC ↦ ?_⟩
  · have hfst : ∀ p : Fin n × Fin n, (σ p).1 = p.1 := fun p ↦ by
      have hp := congrFun (congrFun hσ p) (σ p)
      rw [blockDiagProd_apply, permMatrix_apply, ite_eq_left rfl] at hp
      by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hp; exact one_ne_zero hp.symm
    have hfst' : ∀ p, (σ.symm p).1 = p.1 := fun p ↦ by simpa using (hfst (σ.symm p)).symm
    refine ⟨⟨fun r ↦ (σ (k, r)).2, fun r ↦ (σ.symm (k, r)).2,
      fun r ↦ by
        dsimp only; rw [show (k, (σ (k, r)).2) = σ (k, r) from Prod.ext (hfst (k, r)).symm rfl]
        simp,
      fun r ↦ by
        dsimp only
        rw [show (k, (σ.symm (k, r)).2) = σ.symm (k, r) from Prod.ext (hfst' (k, r)).symm rfl]
        simp⟩, ?_⟩
    ext r c; have hrc := congrFun (congrFun hσ (k, r)) (k, c)
    rw [blockDiagProd_apply, ite_eq_left rfl, permMatrix_apply] at hrc; rw [hrc, permMatrix_apply]
    simp [show σ (k, r) = (k, c) ↔ (σ (k, r)).2 = c from
      ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext (hfst (k, r)) h⟩]
  · choose γ hγ using hC
    refine ⟨⟨fun p ↦ (p.1, γ p.1 p.2), fun p ↦ (p.1, (γ p.1)⁻¹ p.2),
      fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_⟩
    ext ⟨k, r⟩ ⟨l, c⟩; rw [blockDiagProd_apply, permMatrix_apply]; by_cases hkl : k = l
    · subst hkl; rw [ite_eq_left rfl, hγ k, permMatrix_apply]; simp
    · rw [ite_eq_right hkl, ite_eq_right fun h ↦ hkl (congrArg Prod.fst h)]

/-- Over `1 ≠ 0`, `blockDiagFinSq C` is a permutation matrix iff each block `C k` is. -/
theorem isPermutationMatrix_blockDiagFinSq_iff [Zero R] [One R] [NeZero (1 : R)]
    {C : Fin n → Matrix (Fin n) (Fin n) R} :
    (blockDiagFinSq C).IsPermutationMatrix ↔ ∀ k, (C k).IsPermutationMatrix := by
  rw [blockDiagFinSq, isPermutationMatrix_reindex_iff, isPermutationMatrix_blockDiagProd_iff]

section Factorization
variable [Semiring R]
private lemma blockDiagProd_permMatrix_mul_apply (γ : Fin n → Equiv.Perm (Fin n))
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (k r l c : Fin n) :
    (blockDiagProd (fun i ↦ (γ i).permMatrix R) * A) (k, r) (l, c) = A (k, γ k r) (l, c) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ k', (∑ r', blockDiagProd (fun i ↦ (γ i).permMatrix R) (k, r) (k', r') *
      A (k', r') (l, c)) = if k = k' then A (k, γ k r) (l, c) else 0 from fun k' ↦ by
    by_cases h : k = k' <;> simp [blockDiagProd_apply, h]]
  simp

private lemma mul_blockDiagProd_permMatrix_apply (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (δ : Fin n → Equiv.Perm (Fin n)) (k r l c : Fin n) :
    (A * blockDiagProd (fun j ↦ (δ j).permMatrix R)) (k, r) (l, c) = A (k, r) (l, (δ l)⁻¹ c) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hcol : ∀ l', (∑ c', A (k, r) (l', c') *
      blockDiagProd (fun j ↦ (δ j).permMatrix R) (l', c') (l, c)) =
      if l' = l then A (k, r) (l, (δ l)⁻¹ c) else 0 := fun l' ↦ by
    by_cases h : l' = l
    · subst l'; rw [ite_eq_left rfl, Finset.sum_eq_single ((δ l)⁻¹ c)]
      · simp [blockDiagProd_apply]
      · intro c' _ hne; have hne' : δ l c' ≠ c := fun h ↦ hne ((δ l).eq_symm_apply.mpr h)
        simp [blockDiagProd_apply, hne']
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp [blockDiagProd_apply, h]
  simp_rw [hcol]; simp

/-- Action of left and right block-diagonal permutation matrices on `Matrix.sPermOfTuple`. -/
theorem blockDiagProd_permMatrix_mul_sPermOfTuple_mul (γ δ α β : Fin n → Equiv.Perm (Fin n)) :
    blockDiagProd (fun k ↦ (γ k).permMatrix R) * sPermOfTuple R α β *
        blockDiagProd (fun l ↦ (δ l).permMatrix R) =
      sPermOfTuple R (fun k ↦ (γ k)⁻¹ * α k) (fun l ↦ δ l * β l) := by
  ext ⟨k, r⟩ ⟨l, c⟩
  rw [mul_blockDiagProd_permMatrix_apply, blockDiagProd_permMatrix_mul_apply,
    sPermOfTuple_apply, sPermOfTuple_apply]
  have hr : γ k r = α k l ↔ r = ((γ k)⁻¹ * α k) l :=
    ⟨fun h ↦ (γ k).eq_symm_apply.mpr h, fun h ↦ (γ k).eq_symm_apply.mp h⟩
  have hc : (δ l)⁻¹ c = β l k ↔ c = (δ l * β l) k :=
    ⟨fun h ↦ (Equiv.symm_apply_eq (δ l)).mp h, fun h ↦ (Equiv.symm_apply_eq (δ l)).mpr h⟩
  simp only [hr, hc]

private lemma blockDiagProd_mul_eq_sPermOfTuple {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (γ δ : Fin n → Equiv.Perm (Fin n)) :
    blockDiagProd (fun k ↦ (γ k).permMatrix R) * A *
        blockDiagProd (fun l ↦ (δ l).permMatrix R) =
      sPermOfTuple R (fun k ↦ (γ k)⁻¹ * hA.rowPermTuple k) (fun l ↦ δ l * hA.colPermTuple l) := by
  simpa only [← hA.eq_sPermOfTuple] using blockDiagProd_permMatrix_mul_sPermOfTuple_mul (R := R)
    γ δ hA.rowPermTuple hA.colPermTuple

private lemma reindex_mul_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (M N : Matrix ι ι R) : reindex e e M * reindex e e N = reindex e e (M * N) := by
  ext i j; simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

variable [NeZero (1 : R)]
/-- Left and right multiplication by block-diagonal permutation matrices preserves
`Matrix.IsSPermMatrix`. -/
theorem isSPermMatrix_blockDiagProd_mul_mul {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (γ δ : Fin n → Equiv.Perm (Fin n)) :
    (blockDiagProd (fun k ↦ (γ k).permMatrix R) * A *
      blockDiagProd (fun l ↦ (δ l).permMatrix R)).IsSPermMatrix := by
  rw [blockDiagProd_mul_eq_sPermOfTuple hA]; exact isSPermMatrix_sPermOfTuple R _ _

/-- Given a reference S-permutation matrix `A`, left and right multiplication by block-diagonal
permutation matrices defines a bijection from `(γ, δ)` to all product-indexed S-permutation
matrices. -/
noncomputable def sPermMulEquiv {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) :
    ((Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))) ≃
      {B : Matrix (Fin n × Fin n) (Fin n × Fin n) R // B.IsSPermMatrix} where
  toFun p := ⟨blockDiagProd (fun k ↦ (p.1 k).permMatrix R) * A *
      blockDiagProd (fun l ↦ (p.2 l).permMatrix R), isSPermMatrix_blockDiagProd_mul_mul hA p.1 p.2⟩
  invFun B := (fun k ↦ hA.rowPermTuple k * (B.property.rowPermTuple k)⁻¹,
    fun l ↦ B.property.colPermTuple l * (hA.colPermTuple l)⁻¹)
  left_inv := fun ⟨γ, δ⟩ ↦ by
    have hEq := blockDiagProd_mul_eq_sPermOfTuple (R := R) hA γ δ
    have hSP := isSPermMatrix_blockDiagProd_mul_mul (R := R) hA γ δ
    have h1 : ∀ k l, hSP.rowPermTuple k l = ((γ k)⁻¹ * hA.rowPermTuple k) l ∧
        hSP.colPermTuple l k = (δ l * hA.colPermTuple l) k := fun k l ↦
      (sPermOfTuple_eq_one_iff R _ _ _ _).mp
        ((congrFun (congrFun hEq _) _).symm.trans (hSP.apply_rowPermTuple_colPermTuple k l))
    refine Prod.ext (funext fun k ↦ ?_) (funext fun l ↦ ?_)
    · change hA.rowPermTuple k * (hSP.rowPermTuple k)⁻¹ = γ k
      rw [show hSP.rowPermTuple k = (γ k)⁻¹ * hA.rowPermTuple k from Equiv.ext fun l ↦ (h1 k l).1,
        _root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    · change hSP.colPermTuple l * (hA.colPermTuple l)⁻¹ = δ l
      rw [show hSP.colPermTuple l = δ l * hA.colPermTuple l from Equiv.ext fun k ↦ (h1 k l).2,
        mul_assoc, mul_inv_cancel, mul_one]
  right_inv B := Subtype.ext (by
    dsimp only; rw [blockDiagProd_mul_eq_sPermOfTuple (R := R) hA]
    rw [show (fun k ↦ (hA.rowPermTuple k * (B.property.rowPermTuple k)⁻¹)⁻¹ * hA.rowPermTuple k) =
        B.property.rowPermTuple from funext fun k ↦ by
          rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one],
      show (fun l ↦ B.property.colPermTuple l * (hA.colPermTuple l)⁻¹ * hA.colPermTuple l) =
        B.property.colPermTuple from funext fun l ↦ by rw [mul_assoc, inv_mul_cancel, mul_one],
      ← B.property.eq_sPermOfTuple])

@[simp, grind =] lemma sPermMulEquiv_apply_coe {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (p : (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))) :
    (sPermMulEquiv hA p).val = blockDiagProd (fun k ↦ (p.1 k).permMatrix R) * A *
      blockDiagProd (fun l ↦ (p.2 l).permMatrix R) := rfl

@[simp, grind =] lemma sPermMulEquiv_symm_apply {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (B : {B : Matrix (Fin n × Fin n) (Fin n × Fin n) R // B.IsSPermMatrix}) :
    (sPermMulEquiv hA).symm B = (fun k ↦ hA.rowPermTuple k * (B.property.rowPermTuple k)⁻¹,
      fun l ↦ B.property.colPermTuple l * (hA.colPermTuple l)⁻¹) := rfl

/-- Dahl's unique block-diagonal factorization (product-indexed form). -/
theorem existsUnique_isPermutationMatrix_eq_blockDiagProd_mul_mul
    {A B : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (hB : B.IsSPermMatrix) :
    ∃! p : (Fin n → Matrix (Fin n) (Fin n) R) × (Fin n → Matrix (Fin n) (Fin n) R),
      (∀ k, (p.1 k).IsPermutationMatrix) ∧ (∀ l, (p.2 l).IsPermutationMatrix) ∧
        B = blockDiagProd p.1 * A * blockDiagProd p.2 := by
  let q := (sPermMulEquiv hA).symm ⟨B, hB⟩
  refine ⟨(fun k ↦ (q.1 k).permMatrix R, fun l ↦ (q.2 l).permMatrix R),
    ⟨fun k ↦ ⟨q.1 k, rfl⟩, fun l ↦ ⟨q.2 l, rfl⟩, (sPermMulEquiv_apply_coe hA q ▸
      congrArg Subtype.val ((sPermMulEquiv hA).apply_symm_apply ⟨B, hB⟩)).symm⟩,
    fun ⟨C, D⟩ ⟨hC, hD, hEq⟩ ↦ ?_⟩
  choose γ hγ using hC; choose δ hδ using hD
  have hCeq : C = fun k ↦ (γ k).permMatrix R := funext hγ
  have hDeq : D = fun l ↦ (δ l).permMatrix R := funext hδ
  have hpair : (γ, δ) = q := (sPermMulEquiv hA).injective (Subtype.ext (by
    rw [sPermMulEquiv_apply_coe, ← hCeq, ← hDeq, ← hEq]
    exact (congrArg Subtype.val ((sPermMulEquiv hA).apply_symm_apply ⟨B, hB⟩)).symm))
  have hγq : γ = q.1 := congrArg Prod.fst hpair; have hδq : δ = q.2 := congrArg Prod.snd hpair
  exact Prod.ext (hCeq.trans (by rw [hγq])) (hDeq.trans (by rw [hδq]))

/-- Dahl's unique block-diagonal factorization (flat $n^2 \times n^2$ form). -/
theorem existsUnique_isPermutationMatrix_eq_blockDiagFinSq_mul_mul
    {A B : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R}
    (hA : A.IsSPermMatrixFinSq) (hB : B.IsSPermMatrixFinSq) :
    ∃! p : (Fin n → Matrix (Fin n) (Fin n) R) × (Fin n → Matrix (Fin n) (Fin n) R),
      (∀ k, (p.1 k).IsPermutationMatrix) ∧ (∀ l, (p.2 l).IsPermutationMatrix) ∧
        B = blockDiagFinSq p.1 * A * blockDiagFinSq p.2 := by
  have hre : ∀ M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R,
      reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n)
        (M.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n)) = M := fun M ↦ by ext r c; simp
  have hiff : ∀ p : (Fin n → Matrix (Fin n) (Fin n) R) × (Fin n → Matrix (Fin n) (Fin n) R),
      B = blockDiagFinSq p.1 * A * blockDiagFinSq p.2 ↔
        B.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n) =
          blockDiagProd p.1 * A.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n) *
            blockDiagProd p.2 := fun p ↦ by
    rw [blockDiagFinSq, blockDiagFinSq]; conv_lhs => rw [← hre A, ← hre B]
    rw [reindex_mul_reindex, reindex_mul_reindex]
    exact (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n)).injective.eq_iff
  obtain ⟨p, ⟨h1, h2, h3⟩, huniq⟩ := existsUnique_isPermutationMatrix_eq_blockDiagProd_mul_mul hA hB
  exact ⟨p, ⟨h1, h2, (hiff p).mpr h3⟩, fun q ⟨hq1, hq2, hq3⟩ ↦ huniq q ⟨hq1, hq2, (hiff q).mp hq3⟩⟩

/-- Disjointness criterion under block-diagonal factorization: `A` and `sPermMulEquiv hA (γ, δ)`
are entrywise disjoint iff for every `(k, l)`, either `γ k` moves `hA.rowPermTuple k l` or `δ l`
moves `hA.colPermTuple l k`. -/
theorem areDisjointBinary_sPermMulEquiv_iff {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (γ δ : Fin n → Equiv.Perm (Fin n)) :
    AreDisjointBinary A (sPermMulEquiv hA (γ, δ)).val ↔
      ∀ k l : Fin n, γ k (hA.rowPermTuple k l) ≠ hA.rowPermTuple k l ∨
        δ l (hA.colPermTuple l k) ≠ hA.colPermTuple l k := by
  rw [areDisjointBinary_iff, sPermMulEquiv_apply_coe, blockDiagProd_mul_eq_sPermOfTuple hA]
  refine ⟨fun hdisj k l ↦ ?_, fun h ⟨k, r⟩ ⟨l, c⟩ ⟨hA1, hB1⟩ ↦ ?_⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨hγ, hδ⟩
    exact hdisj (k, hA.rowPermTuple k l) (l, hA.colPermTuple l k)
      ⟨hA.apply_rowPermTuple_colPermTuple k l, (sPermOfTuple_eq_one_iff R _ _ _ _).mpr
        ⟨(γ k).eq_symm_apply.mpr hγ, by simp [Equiv.Perm.mul_apply, hδ]⟩⟩
  · rw [hA.apply_eq_one_iff] at hA1; rw [sPermOfTuple_eq_one_iff] at hB1
    rcases hA1 with ⟨rfl, rfl⟩; rcases hB1 with ⟨hγ, hδ⟩
    exact (h k l).elim (fun hne ↦ hne ((γ k).eq_symm_apply.mp hγ))
      (fun hne ↦ hne (by simpa [Equiv.Perm.mul_apply] using hδ.symm))
end Factorization
end BlockDiag
end SPermutationMatrices

/-! ### 4. Dahl's Sudoku decomposition into pairwise disjoint S-permutation matrices -/

section SudokuDecomposition
section IndicatorAPI
variable {n : ℕ} {R : Type*} [Zero R] [One R]
/-- The `{0, 1}`-indicator matrix of symbol `s` in a product-indexed $n^2 \times n^2$ matrix `M`. -/
def sudokuIndicator (M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2)))
    (s : Fin (n ^ 2)) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun r c ↦ if M r c = s then 1 else 0

@[simp, grind =] lemma sudokuIndicator_apply
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))) (s : Fin (n ^ 2))
    (r c : Fin n × Fin n) : M.sudokuIndicator (R := R) s r c = if M r c = s then 1 else 0 := rfl

/-- The `{0, 1}`-indicator matrix of symbol `s` in a flat $n^2 \times n^2$ matrix `M`. -/
def sudokuIndicatorFinSq (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2)))
    (s : Fin (n ^ 2)) : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R :=
  Matrix.of fun r c ↦ if M r c = s then 1 else 0

@[simp, grind =] lemma sudokuIndicatorFinSq_apply
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) (s : Fin (n ^ 2)) (r c : Fin (n ^ 2)) :
    M.sudokuIndicatorFinSq (R := R) s r c = if M r c = s then 1 else 0 := rfl

/-- Indicator matrices of distinct symbols are entrywise disjoint binary matrices. -/
theorem areDisjointBinary_sudokuIndicator [NeZero (1 : R)]
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))) {s t : Fin (n ^ 2)} (hst : s ≠ t) :
    AreDisjointBinary (M.sudokuIndicator (R := R) s) (M.sudokuIndicator (R := R) t) := by
  intro r c ⟨hs, ht⟩; rw [sudokuIndicator_apply] at hs ht
  by_cases hMs : M r c = s
  · rw [hMs, ite_eq_right hst] at ht; exact one_ne_zero ht.symm
  · rw [ite_eq_right hMs] at hs; exact one_ne_zero hs.symm

/-- Each symbol indicator matrix of a product-indexed Sudoku matrix is an S-permutation matrix. -/
theorem isSPermMatrix_sudokuIndicator [NeZero (1 : R)]
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))} (hM : M.IsSudokuMatrix)
    (s : Fin (n ^ 2)) : (M.sudokuIndicator (R := R) s).IsSPermMatrix := by
  have h1 : ∀ r c, M.sudokuIndicator (R := R) s r c = 1 ↔ M r c = s := fun r c ↦ by
    rw [sudokuIndicator_apply]; split_ifs with h <;> simp [h, zero_ne_one]
  have huniq : ∀ (f : Fin n × Fin n → Fin (n ^ 2)), Function.Injective f → ∃! x, f x = s := by
    intro f hf
    obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [sq]⟩).2 s
    exact ⟨x, hx, fun y hy ↦ hf (hy.trans hx.symm)⟩
  rw [isSPermMatrix_iff]
  refine ⟨fun r c ↦ by
      rw [sudokuIndicator_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl],
    fun r ↦ by simpa only [h1] using huniq (M r) (hM.row_injective r),
    fun c ↦ by simpa only [h1] using huniq (fun r ↦ M r c) (hM.col_injective c),
    fun k l ↦ by
      simpa only [h1] using huniq (fun p ↦ M (k, p.1) (l, p.2)) (hM.subblock_injective k l)⟩

/-- In a family of `n ^ 2` pairwise disjoint S-permutation matrices, every cell `(r, c)` has a `1`
in a unique member of the family. -/
theorem existsUnique_sPerm_family_apply_eq_one
    {A : Fin (n ^ 2) → Matrix (Fin n × Fin n) (Fin n × Fin n) R} (hSP : ∀ s, (A s).IsSPermMatrix)
    (hDisj : Pairwise fun s t ↦ AreDisjointBinary (A s) (A t)) (r c : Fin n × Fin n) :
    ∃! s : Fin (n ^ 2), A s r c = 1 := by
  let colOf : Fin (n ^ 2) → Fin n × Fin n := fun s ↦ Classical.choose ((hSP s).existsUnique_col r)
  have hcolOf : ∀ s, A s r (colOf s) = 1 := fun s ↦
    (Classical.choose_spec ((hSP s).existsUnique_col r)).1
  have hinj : Function.Injective colOf := fun s t hst ↦ by
    by_contra hne; exact hDisj hne r (colOf s) ⟨hcolOf s, hst ▸ hcolOf t⟩
  obtain ⟨s, hs⟩ := ((Fintype.bijective_iff_injective_and_card colOf).mpr ⟨hinj, by simp [sq]⟩).2 c
  exact ⟨s, hs ▸ hcolOf s, fun t ht ↦ by by_contra hne; exact hDisj hne r c ⟨ht, hs ▸ hcolOf s⟩⟩
end IndicatorAPI
section DecompEquivs
variable (n : ℕ) (R : Type*) [Zero R] [One R] [NeZero (1 : R)]
/-- Dahl's bijection (product-indexed form): $n^2 \times n^2$ Sudoku matrices correspond
bijectively to families of $n^2$ pairwise disjoint S-permutation matrices over `R` (`1 ≠ 0`). -/
noncomputable def sudokuDecompEquiv :
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2)) // M.IsSudokuMatrix} ≃
      {A : Fin (n ^ 2) → Matrix (Fin n × Fin n) (Fin n × Fin n) R //
        (∀ s, (A s).IsSPermMatrix) ∧ Pairwise fun s t ↦ AreDisjointBinary (A s) (A t)} where
  toFun M := ⟨fun s ↦ M.val.sudokuIndicator (R :=
      R) s, fun s ↦ isSPermMatrix_sudokuIndicator M.property s,
    fun _ _ hst ↦ areDisjointBinary_sudokuIndicator M.val hst⟩
  invFun A :=
    ⟨Matrix.of fun r c ↦ Classical.choose
        (existsUnique_sPerm_family_apply_eq_one A.property.1 A.property.2 r c),
      by
        have hsp : ∀ r c, A.val (Classical.choose
            (existsUnique_sPerm_family_apply_eq_one A.property.1 A.property.2 r c)) r c = 1 :=
                fun r c ↦
          (Classical.choose_spec
              (existsUnique_sPerm_family_apply_eq_one A.property.1 A.property.2 r c)).1
        rw [isSudokuMatrix_iff]
        refine ⟨fun r c₁ c₂ h ↦ ((A.property.1 _).existsUnique_col r).unique
            (by dsimp only [Matrix.of_apply] at h; rw [← h]; exact hsp r c₁) (hsp r c₂),
          fun c r₁ r₂ h ↦ ((A.property.1 _).existsUnique_row c).unique
            (by dsimp only [Matrix.of_apply] at h; rw [← h]; exact hsp r₁ c) (hsp r₂ c),
          fun k l ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ ((A.property.1 _).existsUnique_subblock k l).unique
            (by dsimp only [Matrix.of_apply] at h; rw [← h]; exact hsp (k, i₁) (l, j₁))
            (hsp (k, i₂) (l, j₂))⟩⟩
  left_inv M := Subtype.ext (by
    ext r c; dsimp only [Matrix.of_apply]
    have h1 := (Classical.choose_spec (existsUnique_sPerm_family_apply_eq_one
      (fun s ↦ isSPermMatrix_sudokuIndicator (R := R) M.property s)
      (fun _ _ hst ↦ areDisjointBinary_sudokuIndicator (R := R) M.val hst) r c)).1
    dsimp only at h1; rw [sudokuIndicator_apply] at h1; by_contra hne
    rw [ite_eq_right (fun h ↦ hne (congrArg Fin.val h).symm)] at h1; exact one_ne_zero h1.symm)
  right_inv A := Subtype.ext (funext fun s ↦ by
    ext r c; dsimp only; rw [sudokuIndicator_apply, Matrix.of_apply]
    have huniq := existsUnique_sPerm_family_apply_eq_one A.property.1 A.property.2 r c
    split_ifs with h
    · rw [← h]; exact (Classical.choose_spec huniq).1.symm
    · exact ((A.property.1 s).isZeroOneValued r c).resolve_right (fun hs1 ↦
        h (huniq.unique (Classical.choose_spec huniq).1 hs1)) |>.symm)

@[simp, grind =] lemma sudokuDecompEquiv_apply_coe
    (M : {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2)) // M.IsSudokuMatrix})
    (s : Fin (n ^ 2)) : (sudokuDecompEquiv n R M).val s = M.val.sudokuIndicator (R := R) s := rfl

/-- Dahl's bijection (flat $n^2 \times n^2$ form): flat Sudoku matrices correspond bijectively to
families of $n^2$ pairwise disjoint flat S-permutation matrices over `R` (`1 ≠ 0`). -/
noncomputable def sudokuFinSqDecompEquiv :
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2)) // M.IsSudokuMatrixFinSq} ≃
      {A : Fin (n ^ 2) → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) R //
        (∀ s, (A s).IsSPermMatrixFinSq) ∧ Pairwise fun s t ↦ AreDisjointBinary (A s) (A t)} :=
  Equiv.trans (Equiv.trans
    ⟨fun M ↦ ⟨M.val.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n), M.property⟩,
      fun M ↦ ⟨reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) M.val,
        isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr M.property⟩,
      fun _ ↦ Subtype.ext (by ext r c; simp), fun _ ↦ Subtype.ext (by ext r c; simp)⟩
    (sudokuDecompEquiv n R))
    ⟨fun A ↦ ⟨fun s ↦ reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) (A.val s),
        fun s ↦ isSPermMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr (A.property.1 s),
        fun _ _ hst ↦ (areDisjointBinary_reindex_iff _ _).mpr (A.property.2 hst)⟩,
      fun A ↦ ⟨fun s ↦ (A.val s).submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n),
        fun s ↦ A.property.1 s, fun _ _ hst ↦ (areDisjointBinary_submatrix_equiv_iff _ _).mpr
            (A.property.2 hst)⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ by ext r c; simp),
      fun _ ↦ Subtype.ext (funext fun _ ↦ by ext r c; simp)⟩

@[simp, grind =] lemma sudokuFinSqDecompEquiv_apply_coe
    (M : {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2)) // M.IsSudokuMatrixFinSq})
    (s : Fin (n ^ 2)) :
    (sudokuFinSqDecompEquiv n R M).val s = M.val.sudokuIndicatorFinSq (R := R) s := by
  ext r c; simp [sudokuFinSqDecompEquiv, sudokuIndicator_apply, sudokuIndicatorFinSq_apply]
end DecompEquivs
/-- Weighted-sum reconstruction of a flat $n^2 \times n^2$ matrix from its symbol indicators. -/
theorem sudokuFinSq_weightedSum_eq {n : ℕ} (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    ∑ s : Fin (n ^ 2), (s.val + 1) • M.sudokuIndicatorFinSq (R := ℕ) s =
      M.map (fun x ↦ x.val + 1) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sudokuIndicatorFinSq_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left trivial,
    Matrix.map_apply]

/-- Dahl's weighted-sum characterization of `1`-based $n^2 \times n^2$ Sudoku matrices. -/
theorem exists_isSudokuMatrixFinSq_map_succ_iff_existsUnique_sPerm_sum {n : ℕ}
    (N : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℕ) :
    (∃ M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2)),
        M.IsSudokuMatrixFinSq ∧ N = M.map (fun x ↦ x.val + 1)) ↔
      ∃! A : Fin (n ^ 2) → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℕ,
        (∀ s, (A s).IsSPermMatrixFinSq) ∧ (Pairwise fun s t ↦ AreDisjointBinary (A s) (A t)) ∧
          N = ∑ s : Fin (n ^ 2), (s.val + 1) • A s := by
  let e := sudokuFinSqDecompEquiv n ℕ
  refine ⟨fun ⟨M, hM, hN⟩ ↦ ?_, fun ⟨A, ⟨hSP, hDisj, hSum⟩, _⟩ ↦ ?_⟩
  · subst hN
    refine ⟨(e ⟨M, hM⟩).val, ⟨(e ⟨M, hM⟩).property.1, (e ⟨M, hM⟩).property.2, by
      simp only [e, sudokuFinSqDecompEquiv_apply_coe]; exact (sudokuFinSq_weightedSum_eq M).symm⟩,
      fun A ⟨hSP, hDisj, hSum⟩ ↦ ?_⟩
    let M' := e.symm ⟨A, hSP, hDisj⟩
    have hAeq : A = (e M').val := (congrArg Subtype.val (e.apply_symm_apply ⟨A, hSP, hDisj⟩)).symm
    have hM'eq : M'.val = M := by
      ext r c; have hrc := congrFun (congrFun hSum r) c; rw [hAeq] at hrc
      simp only [e, sudokuFinSqDecompEquiv_apply_coe, sudokuFinSq_weightedSum_eq,
        Matrix.map_apply] at hrc
      exact Nat.succ.inj hrc.symm
    rw [hAeq, show M' = ⟨M, hM⟩ from Subtype.ext hM'eq]
  · let M := e.symm ⟨A, hSP, hDisj⟩
    have hAeq : (e M).val = A := congrArg Subtype.val (e.apply_symm_apply ⟨A, hSP, hDisj⟩)
    refine ⟨M.val, M.property, by
      rw [hSum, ← hAeq]; simp only [e, sudokuFinSqDecompEquiv_apply_coe]
      exact sudokuFinSq_weightedSum_eq M.val⟩
end SudokuDecomposition

/-! ### 5. Non-vacuity and non-tautology witnesses on `[Nontrivial]` `Fin 2` and `Fin 4` -/

section Witnesses
/-- Positive witness for `Matrix.IsZeroOneValued` on `Fin 2`. -/
theorem exists_isZeroOneValued_fin_two : ∃ A : Matrix (Fin 2) (Fin 2) ℕ, A.IsZeroOneValued :=
  ⟨1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- Negative witness for `Matrix.IsZeroOneValued` on `Fin 2`. -/
theorem exists_not_isZeroOneValued_fin_two : ∃ A : Matrix (Fin 2) (Fin 2) ℕ, ¬ A.IsZeroOneValued :=
  ⟨Matrix.of fun _ _ ↦ 2, fun h ↦ by rcases h 0 0 with h0 | h0 <;> simp at h0⟩

/-- Positive witness for `Matrix.AreDisjointBinary` on `Fin 2`. -/
theorem exists_areDisjointBinary_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℕ,
      A.IsPermutationMatrix ∧ B.IsPermutationMatrix ∧ AreDisjointBinary A B :=
  ⟨1, (Equiv.swap (0 : Fin 2) 1).permMatrix ℕ, isPermutationMatrix_one, ⟨Equiv.swap 0 1, rfl⟩,
    fun i j ⟨h1, h2⟩ ↦ by
      rw [permMatrix_apply] at h2; fin_cases i <;> fin_cases j <;> simp at h1 h2⟩

/-- Negative witness for `Matrix.AreDisjointBinary` on `Fin 2`. -/
theorem exists_not_areDisjointBinary_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℕ, A.IsPermutationMatrix ∧ ¬ AreDisjointBinary A A :=
  ⟨1, isPermutationMatrix_one, not_areDisjointBinary_self_of_exists_eq_one ⟨0, 0, by simp⟩⟩

/-- Positive witness for `Matrix.IsSPermMatrix` at block order $n = 2$. -/
theorem exists_isSPermMatrix_two :
    ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℕ, A.IsSPermMatrix :=
  ⟨sPermOfTuple ℕ (fun _ ↦ 1) (fun _ ↦ 1), isSPermMatrix_sPermOfTuple ℕ _ _⟩

/-- Negative witness showing `IsSPermMatrix` is strictly stronger than `IsPermutationMatrix`. -/
theorem exists_isPermutationMatrix_not_isSPermMatrix_two :
    ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℕ, A.IsPermutationMatrix ∧ ¬ A.IsSPermMatrix :=
  ⟨1, isPermutationMatrix_one, fun h ↦ absurd (congrArg Prod.fst
    ((h.existsUnique_subblock 0 0).unique (y₁ := (0, 0)) (y₂ := (1, 1))
      (by simp) (by simp))) (by decide)⟩

/-- Positive witness for `Matrix.IsSPermMatrixFinSq` at block order $n = 2$. -/
theorem exists_isSPermMatrixFinSq_two :
    ∃ A : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℕ, A.IsSPermMatrixFinSq :=
  ⟨reindex (sudokuBlockEquiv 2) (sudokuBlockEquiv 2) (sPermOfTuple ℕ (fun _ ↦ 1) (fun _ ↦ 1)),
    isSPermMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr (isSPermMatrix_sPermOfTuple ℕ _ _)⟩

/-- Negative witness for `Matrix.IsSPermMatrixFinSq` at block order $n = 2$. -/
theorem exists_not_isSPermMatrixFinSq_two :
    ∃ A : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℕ, A.IsPermutationMatrix ∧ ¬ A.IsSPermMatrixFinSq :=
  ⟨1, isPermutationMatrix_one, fun h ↦ absurd (congrArg Prod.fst
    (((isSPermMatrixFinSq_iff_subblockFinSq.mp h).2.2.2 0 0).unique (y₁ := (0, 0)) (y₂ := (1, 1))
      (by simp [subblockFinSq_apply]) (by simp [subblockFinSq_apply]))) (by decide)⟩
end Witnesses

end Matrix
