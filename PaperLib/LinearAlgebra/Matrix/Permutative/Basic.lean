module

public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Permutative Matrices, Hadamard-Orthogonality, and Permutation Spans

Reusable linear-algebraic infrastructure for *permutative matrices* (matrices whose rows are
all column-permutations of one another), *orthogonal permutative matrices* (OPMs),
*Hadamard-orthogonal* families of matrices, and the `R`-linear span `Matrix.permSpan` of
permutation matrices, all proved under standard Lean axioms.

## Main declarations

- Permutative and orthogonal permutative matrices: `Matrix.IsPermutative`,
  `Matrix.isPermutative_def`, `Matrix.isPermutative_iff`, `Matrix.isPermutative_iff_row_eq`,
  `Matrix.isPermutative_iff_row_zero`, `Matrix.IsPermutative.submatrix`,
  `Matrix.isPermutative_submatrix_equiv_iff`, `Matrix.isPermutative_reindex_iff`,
  `Matrix.IsOrthogonalPermutative`, `Matrix.isOrthogonalPermutative_def`,
  `Matrix.isOrthogonalPermutative_iff`, `Matrix.IsOrthogonalPermutative.mem_orthogonalGroup`,
  `Matrix.IsOrthogonalPermutative.isPermutative`.
- Closure and permutation-matrix action: `Matrix.IsPermutative.zero`, `Matrix.IsPermutative.const`,
  `Matrix.IsPermutative.map`, `Matrix.IsPermutative.smul`, `Matrix.IsPermutative.neg`,
  `Matrix.mul_permMatrix_apply`, `Matrix.permMatrix_mul_apply`,
  `Matrix.IsPermutative.permMatrix_mul`, `Matrix.IsPermutative.mul_permMatrix`,
  `Matrix.isPermutative_permMatrix`, `Matrix.isPermutative_one`,
  `Matrix.isOrthogonalPermutative_permMatrix`, `Matrix.isOrthogonalPermutative_one`,
  `Matrix.IsOrthogonalPermutative.neg`, `Matrix.IsOrthogonalPermutative.permMatrix_mul`,
  `Matrix.IsOrthogonalPermutative.mul_permMatrix`.
- Hadamard-orthogonality and permutation spans: `Matrix.IsHadamardOrthogonal`,
  `Matrix.isHadamardOrthogonal_def`, `Matrix.isHadamardOrthogonal_iff`,
  `Matrix.IsHadamardOrthogonal.symm`, `Matrix.isHadamardOrthogonal_comm`,
  `Matrix.IsHadamardOrthogonal.symm_of_noZeroDivisors`,
  `Matrix.isHadamardOrthogonal_permMatrix_iff`, `Matrix.IsPairwiseHadamardOrthogonal`,
  `Matrix.isPairwiseHadamardOrthogonal_def`, `Matrix.isPairwiseHadamardOrthogonal_iff`,
  `Matrix.isPairwiseHadamardOrthogonal_image_permMatrix_iff`, `Matrix.permSpan`,
  `Matrix.permSpan_def`, `Matrix.permMatrix_mem_permSpan`, `Matrix.one_mem_permSpan`,
  `Matrix.transpose_mem_permSpan`, `Matrix.mul_mem_permSpan`, `Matrix.allOnes_mem_permSpan`.

## References

* Amrita Mandal, Bibhas Adhikari, *A characterization of orthogonal permutative matrices of
  order 4*, arXiv:2303.06467 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Permutative and orthogonal permutative matrices -/

section PermutativeDefs

variable {m n m' n' α : Type*}

/-- A matrix `A : Matrix m n α` is *permutative* if every row is a column-permutation of every
other row: for all `i₁, i₂ : m`, there exists `σ : Equiv.Perm n` with `A i₂ j = A i₁ (σ j)` for
all `j : n`. -/
def IsPermutative (A : Matrix m n α) : Prop :=
  ∀ i₁ i₂ : m, ∃ σ : Equiv.Perm n, ∀ j : n, A i₂ j = A i₁ (σ j)

/-- Definitional characterization of `Matrix.IsPermutative`. -/
theorem isPermutative_def (A : Matrix m n α) :
    A.IsPermutative ↔ ∀ i₁ i₂ : m, ∃ σ : Equiv.Perm n, ∀ j : n, A i₂ j = A i₁ (σ j) :=
  Iff.rfl

/-- Characterization of `Matrix.IsPermutative`. -/
@[simp, grind =]
theorem isPermutative_iff (A : Matrix m n α) :
    A.IsPermutative ↔ ∀ i₁ i₂ : m, ∃ σ : Equiv.Perm n, ∀ j : n, A i₂ j = A i₁ (σ j) :=
  Iff.rfl

/-- A matrix is permutative if and only if every row is a column-permutation of a fixed reference
row `i₀`. -/
theorem isPermutative_iff_row_eq (A : Matrix m n α) (i₀ : m) :
    A.IsPermutative ↔ ∀ i : m, ∃ σ : Equiv.Perm n, ∀ j : n, A i j = A i₀ (σ j) := by
  refine ⟨fun h i ↦ h i₀ i, fun h i₁ i₂ ↦ ?_⟩
  obtain ⟨σ₁, h₁⟩ := h i₁
  obtain ⟨σ₂, h₂⟩ := h i₂
  exact ⟨σ₂.trans σ₁.symm, fun j ↦ by rw [h₂, Equiv.trans_apply, h₁, σ₁.apply_symm_apply]⟩

/-- A matrix with `k + 1` rows is permutative if and only if every row is a column-permutation of
row `0`. -/
theorem isPermutative_iff_row_zero {k : ℕ} (A : Matrix (Fin (k + 1)) n α) :
    A.IsPermutative ↔ ∀ i : Fin (k + 1), ∃ σ : Equiv.Perm n, ∀ j : n, A i j = A 0 (σ j) :=
  isPermutative_iff_row_eq A 0

/-- Restricting rows and permuting columns preserves `Matrix.IsPermutative`. -/
theorem IsPermutative.submatrix {A : Matrix m n α} (hA : A.IsPermutative)
    (f : m' → m) (e : n' ≃ n) : (A.submatrix f e).IsPermutative := by
  intro i₁ i₂
  obtain ⟨σ, hσ⟩ := hA (f i₁) (f i₂)
  refine ⟨e.trans (σ.trans e.symm), fun j ↦ ?_⟩
  simp only [submatrix_apply, Equiv.trans_apply, e.apply_symm_apply, hσ]

/-- Permuting rows and columns preserves `Matrix.IsPermutative`. -/
theorem isPermutative_submatrix_equiv_iff (A : Matrix m n α) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).IsPermutative ↔ A.IsPermutative := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e₁ e₂⟩
  have hsub := h.submatrix e₁.symm e₂.symm
  simpa [submatrix_submatrix] using hsub

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsPermutative`. -/
theorem isPermutative_reindex_iff (A : Matrix m n α) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    (reindex e₁ e₂ A).IsPermutative ↔ A.IsPermutative :=
  isPermutative_submatrix_equiv_iff A e₁.symm e₂.symm

end PermutativeDefs

section OrthogonalPermutativeDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A square matrix `A : Matrix n n R` over a commutative ring is an *orthogonal permutative matrix*
(OPM) if it belongs to `Matrix.orthogonalGroup n R` and is permutative. -/
def IsOrthogonalPermutative (A : Matrix n n R) : Prop :=
  A ∈ Matrix.orthogonalGroup n R ∧ A.IsPermutative

/-- Definitional characterization of `Matrix.IsOrthogonalPermutative`. -/
theorem isOrthogonalPermutative_def (A : Matrix n n R) :
    A.IsOrthogonalPermutative ↔ A ∈ Matrix.orthogonalGroup n R ∧ A.IsPermutative :=
  Iff.rfl

/-- Characterization of `Matrix.IsOrthogonalPermutative`. -/
@[simp, grind =]
theorem isOrthogonalPermutative_iff (A : Matrix n n R) :
    A.IsOrthogonalPermutative ↔ A ∈ Matrix.orthogonalGroup n R ∧ A.IsPermutative :=
  Iff.rfl

/-- Every orthogonal permutative matrix belongs to `Matrix.orthogonalGroup`. -/
theorem IsOrthogonalPermutative.mem_orthogonalGroup {A : Matrix n n R}
    (hA : A.IsOrthogonalPermutative) : A ∈ Matrix.orthogonalGroup n R :=
  hA.1

/-- Every orthogonal permutative matrix is permutative. -/
theorem IsOrthogonalPermutative.isPermutative {A : Matrix n n R}
    (hA : A.IsOrthogonalPermutative) : A.IsPermutative :=
  hA.2

end OrthogonalPermutativeDefs

/-! ### 2. Closure and permutation-matrix action -/

section PermutativeClosure

variable {m n α β R : Type*}

/-- The zero matrix is permutative. -/
theorem IsPermutative.zero [Zero α] : (0 : Matrix m n α).IsPermutative :=
  fun _ _ ↦ ⟨1, fun _ ↦ rfl⟩

/-- Any constant matrix is permutative. -/
theorem IsPermutative.const (c : α) : (Matrix.of fun (_ : m) (_ : n) ↦ c).IsPermutative :=
  fun _ _ ↦ ⟨1, fun _ ↦ rfl⟩

/-- Entrywise maps preserve `Matrix.IsPermutative`. -/
theorem IsPermutative.map {A : Matrix m n α} (hA : A.IsPermutative) (f : α → β) :
    (A.map f).IsPermutative := by
  intro i₁ i₂
  obtain ⟨σ, hσ⟩ := hA i₁ i₂
  exact ⟨σ, fun j ↦ congrArg f (hσ j)⟩

/-- Scalar multiplication preserves `Matrix.IsPermutative`. -/
theorem IsPermutative.smul [SMul R α] {A : Matrix m n α} (hA : A.IsPermutative) (c : R) :
    (c • A).IsPermutative :=
  hA.map (c • ·)

/-- Entrywise negation preserves `Matrix.IsPermutative`. -/
theorem IsPermutative.neg [Neg α] {A : Matrix m n α} (hA : A.IsPermutative) :
    (-A).IsPermutative :=
  hA.map (- ·)

private lemma permMatrix_apply_ite [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Right multiplication by the permutation matrix `σ.permMatrix R` permutes columns by
`σ.symm`. -/
theorem mul_permMatrix_apply [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (A : Matrix m n R) (σ : Equiv.Perm n) (i : m) (j : n) :
    (A * σ.permMatrix R) i j = A i (σ.symm j) := by
  rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq]

/-- Left multiplication by the permutation matrix `σ.permMatrix R` permutes rows by `σ`. -/
theorem permMatrix_mul_apply [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (A : Matrix m n R) (i : m) (j : n) :
    (σ.permMatrix R * A) i j = A (σ i) j := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]

/-- Left multiplication by a permutation matrix preserves `Matrix.IsPermutative`. -/
theorem IsPermutative.permMatrix_mul [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    {A : Matrix m n R} (hA : A.IsPermutative) (σ : Equiv.Perm m) :
    (σ.permMatrix R * A).IsPermutative := by
  intro i₁ i₂
  obtain ⟨τ, hτ⟩ := hA (σ i₁) (σ i₂)
  exact ⟨τ, fun j ↦ by simp only [permMatrix_mul_apply, hτ]⟩

/-- Right multiplication by a permutation matrix preserves `Matrix.IsPermutative`. -/
theorem IsPermutative.mul_permMatrix [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    {A : Matrix m n R} (hA : A.IsPermutative) (σ : Equiv.Perm n) :
    (A * σ.permMatrix R).IsPermutative := by
  rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  exact hA.submatrix id σ.symm

/-- Every permutation matrix is permutative. -/
theorem isPermutative_permMatrix [DecidableEq n] [Zero R] [One R] (σ : Equiv.Perm n) :
    (σ.permMatrix R).IsPermutative := by
  intro i₁ i₂
  refine ⟨Equiv.swap (σ i₂) (σ i₁), fun j ↦ ?_⟩
  rw [permMatrix_apply_ite, permMatrix_apply_ite]
  by_cases hj : σ i₂ = j
  · subst hj
    simp
  · have hne : σ i₁ ≠ Equiv.swap (σ i₂) (σ i₁) j := by
      intro h
      have h' := congrArg (Equiv.swap (σ i₂) (σ i₁)) h
      rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h'
      exact hj h'
    simp [hj, hne]

/-- The identity matrix is permutative. -/
theorem isPermutative_one [DecidableEq n] [Zero R] [One R] :
    (1 : Matrix n n R).IsPermutative :=
  (permMatrix_one (n := n) (R := R)) ▸ isPermutative_permMatrix (1 : Equiv.Perm n)

end PermutativeClosure

section OrthogonalPermutativeClosure

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Every permutation matrix is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_permMatrix (σ : Equiv.Perm n) :
    (σ.permMatrix R).IsOrthogonalPermutative :=
  ⟨permMatrix_mem_orthogonalGroup R σ, isPermutative_permMatrix σ⟩

/-- The identity matrix is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_one : (1 : Matrix n n R).IsOrthogonalPermutative :=
  ⟨Submonoid.one_mem _, isPermutative_one⟩

/-- Negation preserves `Matrix.IsOrthogonalPermutative`. -/
theorem IsOrthogonalPermutative.neg {A : Matrix n n R} (hA : A.IsOrthogonalPermutative) :
    (-A).IsOrthogonalPermutative := by
  refine ⟨?_, hA.2.neg⟩
  rw [mem_orthogonalGroup_iff, transpose_neg, neg_mul_neg]
  exact (mem_orthogonalGroup_iff n R).mp hA.1

/-- Left multiplication by a permutation matrix preserves `Matrix.IsOrthogonalPermutative`. -/
theorem IsOrthogonalPermutative.permMatrix_mul {A : Matrix n n R}
    (hA : A.IsOrthogonalPermutative) (σ : Equiv.Perm n) :
    (σ.permMatrix R * A).IsOrthogonalPermutative :=
  ⟨Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup R σ) hA.1, hA.2.permMatrix_mul σ⟩

/-- Right multiplication by a permutation matrix preserves `Matrix.IsOrthogonalPermutative`. -/
theorem IsOrthogonalPermutative.mul_permMatrix {A : Matrix n n R}
    (hA : A.IsOrthogonalPermutative) (σ : Equiv.Perm n) :
    (A * σ.permMatrix R).IsOrthogonalPermutative :=
  ⟨Submonoid.mul_mem _ hA.1 (permMatrix_mem_orthogonalGroup R σ), hA.2.mul_permMatrix σ⟩

end OrthogonalPermutativeClosure

/-! ### 3. Hadamard-orthogonality and permutation spans -/

section HadamardOrthogonal

variable {m n α R : Type*}

/-- Two matrices `A, B : Matrix m n α` are *Hadamard-orthogonal* if their entrywise (Hadamard)
product `Matrix.hadamard A B` vanishes. -/
def IsHadamardOrthogonal [Mul α] [Zero α] (A B : Matrix m n α) : Prop :=
  hadamard A B = 0

/-- Definitional characterization of `Matrix.IsHadamardOrthogonal`. -/
theorem isHadamardOrthogonal_def [Mul α] [Zero α] (A B : Matrix m n α) :
    IsHadamardOrthogonal A B ↔ hadamard A B = 0 :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsHadamardOrthogonal`. -/
@[simp, grind =]
theorem isHadamardOrthogonal_iff [Mul α] [Zero α] (A B : Matrix m n α) :
    IsHadamardOrthogonal A B ↔ ∀ i j, A i j * B i j = 0 := by
  rw [isHadamardOrthogonal_def]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · exact (hadamard_apply A B i j).symm.trans (congrFun (congrFun h i) j)
  · ext i j
    exact (hadamard_apply A B i j).trans (h i j)

/-- Symmetry of Hadamard-orthogonality over a commutative magma with zero. -/
theorem IsHadamardOrthogonal.symm [CommMagma α] [Zero α] {A B : Matrix m n α}
    (h : IsHadamardOrthogonal A B) : IsHadamardOrthogonal B A := by
  rwa [isHadamardOrthogonal_def, hadamard_comm]

/-- Hadamard-orthogonality is symmetric in its arguments over a commutative magma with zero. -/
theorem isHadamardOrthogonal_comm [CommMagma α] [Zero α] (A B : Matrix m n α) :
    IsHadamardOrthogonal A B ↔ IsHadamardOrthogonal B A :=
  ⟨IsHadamardOrthogonal.symm, IsHadamardOrthogonal.symm⟩

/-- Symmetry of Hadamard-orthogonality when `α` has no zero divisors. -/
theorem IsHadamardOrthogonal.symm_of_noZeroDivisors [MulZeroClass α] [NoZeroDivisors α]
    {A B : Matrix m n α} (h : IsHadamardOrthogonal A B) : IsHadamardOrthogonal B A := by
  rw [isHadamardOrthogonal_iff] at h ⊢
  intro i j
  rcases mul_eq_zero.mp (h i j) with hA | hB
  · simp [hA]
  · simp [hB]

/-- Two permutation matrices over a ring with `1 ≠ 0` are Hadamard-orthogonal if and only if
their underlying permutations have disjoint graphs (`∀ i, σ i ≠ τ i`). -/
theorem isHadamardOrthogonal_permMatrix_iff [DecidableEq n] [MulZeroOneClass R] [NeZero (1 : R)]
    (σ τ : Equiv.Perm n) :
    IsHadamardOrthogonal (σ.permMatrix R) (τ.permMatrix R) ↔ ∀ i : n, σ i ≠ τ i := by
  rw [isHadamardOrthogonal_iff]
  constructor
  · intro h i heq
    have h0 := h i (σ i)
    simp [heq] at h0
  · intro h i j
    rw [permMatrix_apply_ite, permMatrix_apply_ite]
    by_cases hσ : σ i = j
    · have hτ : τ i ≠ j := fun h' ↦ h i (hσ.trans h'.symm)
      simp [hσ, hτ]
    · simp [hσ]

/-- A set `S` of matrices of the same shape is *pairwise Hadamard-orthogonal* if any two distinct
members of `S` are Hadamard-orthogonal. -/
def IsPairwiseHadamardOrthogonal [Mul α] [Zero α] (S : Set (Matrix m n α)) : Prop :=
  S.Pairwise IsHadamardOrthogonal

/-- Definitional characterization of `Matrix.IsPairwiseHadamardOrthogonal`. -/
theorem isPairwiseHadamardOrthogonal_def [Mul α] [Zero α] (S : Set (Matrix m n α)) :
    IsPairwiseHadamardOrthogonal S ↔ S.Pairwise IsHadamardOrthogonal :=
  Iff.rfl

/-- Characterization of `Matrix.IsPairwiseHadamardOrthogonal`. -/
@[simp, grind =]
theorem isPairwiseHadamardOrthogonal_iff [Mul α] [Zero α] (S : Set (Matrix m n α)) :
    IsPairwiseHadamardOrthogonal S ↔ S.Pairwise IsHadamardOrthogonal :=
  Iff.rfl

/-- An image of a set of permutations under `Equiv.Perm.permMatrix R` (`1 ≠ 0`) is pairwise
Hadamard-orthogonal if and only if distinct permutations in `S` have disjoint graphs. -/
theorem isPairwiseHadamardOrthogonal_image_permMatrix_iff [DecidableEq n] [MulZeroOneClass R]
    [NeZero (1 : R)] (S : Set (Equiv.Perm n)) :
    IsPairwiseHadamardOrthogonal ((fun σ : Equiv.Perm n ↦ σ.permMatrix R) '' S) ↔
      S.Pairwise fun σ τ ↦ ∀ i : n, σ i ≠ τ i := by
  constructor
  · intro h σ hσ τ hτ hne
    have hneM : σ.permMatrix R ≠ τ.permMatrix R := fun heq ↦ hne (by
      ext i
      have h0 := congrFun (congrFun heq i) (σ i)
      simp only [permMatrix_apply_ite] at h0
      by_contra hneq
      simp [Ne.symm hneq] at h0)
    exact (isHadamardOrthogonal_permMatrix_iff (R := R) σ τ).mp
      (h ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩ hneM)
  · rintro h _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ hneM
    have hne : σ ≠ τ := fun heq ↦ hneM (heq ▸ rfl)
    exact (isHadamardOrthogonal_permMatrix_iff (R := R) σ τ).mpr (h hσ hτ hne)

end HadamardOrthogonal

section PermSpan

variable (n R : Type*) [DecidableEq n] [Semiring R]

/-- The `R`-linear span of all permutation matrices of order `n`. -/
def permSpan : Submodule R (Matrix n n R) :=
  Submodule.span R (Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R)

/-- Definitional characterization of `Matrix.permSpan`. -/
theorem permSpan_def :
    permSpan n R = Submodule.span R (Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R) := by
  rfl

variable {n R}

/-- Every permutation matrix belongs to `Matrix.permSpan`. -/
theorem permMatrix_mem_permSpan (σ : Equiv.Perm n) : σ.permMatrix R ∈ permSpan n R :=
  Submodule.subset_span ⟨σ, rfl⟩

/-- The identity matrix belongs to `Matrix.permSpan`. -/
theorem one_mem_permSpan : (1 : Matrix n n R) ∈ permSpan n R :=
  (permMatrix_one (n := n) (R := R)) ▸ permMatrix_mem_permSpan (1 : Equiv.Perm n)

/-- `Matrix.permSpan` is closed under transpose. -/
theorem transpose_mem_permSpan {A : Matrix n n R} (hA : A ∈ permSpan n R) :
    Aᵀ ∈ permSpan n R := by
  rw [permSpan_def] at hA ⊢
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    rw [transpose_permMatrix]
    exact Submodule.subset_span ⟨σ⁻¹, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [transpose_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [transpose_smul]
    exact Submodule.smul_mem _ c hx

/-- `Matrix.permSpan` is closed under matrix multiplication. -/
theorem mul_mem_permSpan [Fintype n] {A B : Matrix n n R}
    (hA : A ∈ permSpan n R) (hB : B ∈ permSpan n R) :
    A * B ∈ permSpan n R := by
  have hperm_mul (σ : Equiv.Perm n) {X : Matrix n n R} (hX : X ∈ permSpan n R) :
      σ.permMatrix R * X ∈ permSpan n R := by
    rw [permSpan_def] at hX ⊢
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨τ, rfl⟩ := hx
      rw [← permMatrix_mul]
      exact Submodule.subset_span ⟨τ * σ, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      have hcomm : σ.permMatrix R * (c • x) = c • (σ.permMatrix R * x) := by
        ext i j
        simp [permMatrix_mul_apply]
      rw [hcomm]
      exact Submodule.smul_mem _ c hx
  rw [permSpan_def] at hA
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    exact hperm_mul σ hB
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

/-- The all-ones square matrix over a finite index type belongs to `Matrix.permSpan`. -/
theorem allOnes_mem_permSpan [Finite n] :
    (Matrix.of fun (_ _ : n) ↦ (1 : R)) ∈ permSpan n R := by
  have : Fintype n := Fintype.ofFinite n
  by_cases hne : Nonempty n
  · classical
    have : Nonempty n := hne
    let m := Fintype.card n
    have hm : NeZero m := ⟨Fintype.card_ne_zero⟩
    let e : n ≃ Fin m := Fintype.equivFin n
    let p : Fin m → Equiv.Perm n := fun k ↦ e.trans ((Equiv.addRight k).trans e.symm)
    have hsum : (∑ k : Fin m, (p k).permMatrix R) = Matrix.of fun _ _ ↦ (1 : R) := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single (e j - e i)]
      · rw [permMatrix_apply_ite]
        have hpij : (p (e j - e i)) i = j := by simp [p]
        simp [hpij]
      · intro k _ hk
        rw [permMatrix_apply_ite]
        split_ifs with heq
        · exfalso
          apply hk
          have heq' : e i + k = e j := by
            have := congrArg e heq
            simpa [p] using this
          exact eq_sub_of_add_eq' heq'
        · rfl
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [← hsum]
    exact Submodule.sum_mem _ fun k _ ↦ permMatrix_mem_permSpan (p k)
  · rw [not_nonempty_iff] at hne
    have hzero : (Matrix.of fun (_ _ : n) ↦ (1 : R)) = 0 := by
      ext i
      exact hne.elim i
    rw [hzero]
    exact zero_mem _

end PermSpan

end Matrix
