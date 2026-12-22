module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Monomial Hadamard Equivalence

This module formalizes unitary monomial equivalence (Hadamard equivalence) between matrices over a
`*`-semiring and proves that it forms an equivalence relation preserving `Matrix.IsHadamard` on
square matrices.

Two matrices `A : Matrix m₁ n₁ R` and `B : Matrix m₂ n₂ R` over a `*`-semiring `R` satisfy
`Matrix.IsHadamardEquiv A B` when there exist row and column bijections `e₁ : m₁ ≃ m₂`,
`e₂ : n₁ ≃ n₂` and unitary scaling vectors `u : m₁ → R`, `w : n₁ → R` (`u i ∈ unitary R`,
`w j ∈ unitary R`) such that `A i j = u i * B (e₁ i) (e₂ j) * star (w j)` for all `i : m₁` and
`j : n₁`. Over `ℤ` (or any domain with trivial involution), unitary scalars reduce to `{1, -1}`,
recovering classical signed permutation equivalence of matrices.

## Main declarations

- `Matrix.IsHadamardEquiv`: unitary monomial equivalence between `A : Matrix m₁ n₁ R` and
  `B : Matrix m₂ n₂ R`, with definitional boundary lemmas `Matrix.isHadamardEquiv_def`,
  `Matrix.isHadamardEquiv_iff`, `Matrix.isHadamardEquiv_trivialStar_iff`, and
  `Matrix.isHadamardEquiv_int_iff`.
- `Matrix.IsHadamardEquiv.refl`, `Matrix.IsHadamardEquiv.symm`, `Matrix.IsHadamardEquiv.trans`,
  `Matrix.equivalence_isHadamardEquiv`: reflexivity, symmetry, and transitivity over arbitrary
  `*`-semirings.
- `Matrix.IsHadamardEquiv.of_reindex`, `Matrix.IsHadamardEquiv.of_submatrix_equiv`,
  `Matrix.IsHadamardEquiv.submatrix_equiv_left_iff`,
  `Matrix.IsHadamardEquiv.submatrix_equiv_right_iff`,
  `Matrix.IsHadamardEquiv.of_mul_mul_star`, `Matrix.IsHadamardEquiv.of_mul_mul`,
  `Matrix.IsHadamardEquiv.of_mul_left`, `Matrix.IsHadamardEquiv.of_mul_right`,
  `Matrix.IsHadamardEquiv.diagonal_mul_diagonal_conjTranspose`,
  `Matrix.IsHadamardEquiv.diagonal_mul_diagonal`, `Matrix.IsHadamardEquiv.diagonal_mul`,
  `Matrix.IsHadamardEquiv.mul_diagonal`, `Matrix.IsHadamardEquiv.neg`,
  `Matrix.IsHadamardEquiv.conjTranspose`, `Matrix.IsHadamardEquiv.transpose`,
  `Matrix.IsHadamardEquiv.map`, `Matrix.IsHadamardEquiv.kronecker`,
  `Matrix.IsHadamardEquiv.nonempty_equiv`, `Matrix.IsHadamardEquiv.card_eq_and_card_eq`,
  `Matrix.IsHadamardEquiv.card_eq`: structural closure under reindexing, entrywise and diagonal
  unitary scaling, negation, conjugate transpose, transpose, `*`-ring homomorphisms, Kronecker
  products, and index-type bijections/cardinalities.
- `Matrix.IsHadamardEquiv.isHadamard`, `Matrix.IsHadamardEquiv.isHadamard_iff`: invariance of
  `Matrix.IsHadamard` under Hadamard equivalence over arbitrary `*`-semirings.
- `Matrix.sylvesterTwoInt`, `Matrix.isHadamard_sylvesterTwoInt`,
  `Matrix.isHadamardEquiv_ite_zero_sylvesterTwoInt`, `Matrix.isHadamard_ite_zero_fin_two`,
  `Matrix.isHadamardEquiv_ite_one_zero_sylvesterTwoInt`, `Matrix.not_isHadamard_ones_fin_two`,
  `Matrix.not_isHadamardEquiv_ones_sylvesterTwoInt`: order-`2` integer Sylvester Hadamard matrix
  and positive and negative Hadamard/equivalence witnesses.

## References

* Vedran Krčadinac, Mario Osvin Pavčević, Kristijan Tabak, *Three-dimensional Hadamard matrices
  of Paley type*, arXiv:2305.12415 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

variable {m₁ n₁ m₂ n₂ m₃ n₃ m₁' n₁' m₂' n₂' m n R S : Type*}

section Semiring

variable [Semiring R] [StarRing R]

/-- Two matrices `A : Matrix m₁ n₁ R` and `B : Matrix m₂ n₂ R` over a `*`-semiring `R` are Hadamard
equivalent (or unitarily monomially equivalent) if `A` is obtained from `B` by row and column
bijections `e₁ : m₁ ≃ m₂` and `e₂ : n₁ ≃ n₂` together with left multiplication of rows by unitary
scalars `u : m₁ → R` and right multiplication of columns by conjugates of unitary scalars
`w : n₁ → R`, so that `A i j = u i * B (e₁ i) (e₂ j) * star (w j)` for all `i : m₁` and `j : n₁`. -/
def IsHadamardEquiv (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) : Prop :=
  ∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
    (∀ i, u i ∈ unitary R) ∧ (∀ j, w j ∈ unitary R) ∧
    ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * star (w j)

/-- Propositional equality unfolding `Matrix.IsHadamardEquiv`. -/
theorem isHadamardEquiv_def (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    A.IsHadamardEquiv B =
      (∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
        (∀ i, u i ∈ unitary R) ∧ (∀ j, w j ∈ unitary R) ∧
        ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * star (w j)) :=
  rfl

/-- Characterization of `Matrix.IsHadamardEquiv` by row/column bijections and unitary row/column
scalars. -/
@[grind =]
theorem isHadamardEquiv_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    A.IsHadamardEquiv B ↔
      ∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
        (∀ i, u i ∈ unitary R) ∧ (∀ j, w j ∈ unitary R) ∧
        ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * star (w j) :=
  Iff.rfl

/-- Over a `*`-semiring with trivial involution, `Matrix.IsHadamardEquiv` omits `star` on the
column scalars. -/
theorem isHadamardEquiv_trivialStar_iff [TrivialStar R] {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    A.IsHadamardEquiv B ↔
      ∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
        (∀ i, u i ∈ unitary R) ∧ (∀ j, w j ∈ unitary R) ∧
        ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * w j := by
  simp [isHadamardEquiv_iff]

/-- Hadamard equivalence is reflexive. -/
@[refl]
theorem IsHadamardEquiv.refl (A : Matrix m n R) : A.IsHadamardEquiv A :=
  ⟨Equiv.refl m, Equiv.refl n, 1, 1, fun _ ↦ one_mem (unitary R), fun _ ↦ one_mem (unitary R),
    fun i j ↦ by simp⟩

/-- Hadamard equivalence is symmetric over any `*`-semiring. -/
@[symm]
theorem IsHadamardEquiv.symm {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : A.IsHadamardEquiv B) : B.IsHadamardEquiv A := by
  rcases h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine ⟨e₁.symm, e₂.symm, fun i ↦ star (u (e₁.symm i)), fun j ↦ star (w (e₂.symm j)),
    fun i ↦ Unitary.star_mem (hu _), fun j ↦ Unitary.star_mem (hw _), fun i j ↦ ?_⟩
  rw [hA, star_star]
  calc
    B i j = 1 * (B (e₁ (e₁.symm i)) (e₂ (e₂.symm j)) * 1) := by simp
    _ = (star (u (e₁.symm i)) * u (e₁.symm i)) *
          (B (e₁ (e₁.symm i)) (e₂ (e₂.symm j)) * (star (w (e₂.symm j)) * w (e₂.symm j))) := by
        rw [Unitary.star_mul_self_of_mem (hu _), Unitary.star_mul_self_of_mem (hw _)]
    _ = star (u (e₁.symm i)) *
          (u (e₁.symm i) * B (e₁ (e₁.symm i)) (e₂ (e₂.symm j)) * star (w (e₂.symm j))) *
          w (e₂.symm j) := by
        simp only [mul_assoc]

/-- Hadamard equivalence is transitive over any `*`-semiring. -/
@[trans]
theorem IsHadamardEquiv.trans {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} {C : Matrix m₃ n₃ R}
    (hAB : A.IsHadamardEquiv B) (hBC : B.IsHadamardEquiv C) : A.IsHadamardEquiv C := by
  rcases hAB with ⟨e₁, e₂, u₁, w₁, hu₁, hw₁, hA⟩
  rcases hBC with ⟨f₁, f₂, u₂, w₂, hu₂, hw₂, hB⟩
  refine ⟨e₁.trans f₁, e₂.trans f₂, fun i ↦ u₁ i * u₂ (e₁ i), fun j ↦ w₁ j * w₂ (e₂ j),
    fun i ↦ mul_mem (hu₁ i) (hu₂ _), fun j ↦ mul_mem (hw₁ j) (hw₂ _), fun i j ↦ ?_⟩
  rw [hA, hB, star_mul]
  simp only [Equiv.trans_apply, mul_assoc]

/-- Heterogeneous `Trans` instance enabling `calc` chains across matrices of equivalent row and
column index types. -/
instance instTransIsHadamardEquiv :
    Trans (IsHadamardEquiv (m₁ := m₁) (n₁ := n₁) (m₂ := m₂) (n₂ := n₂) (R := R))
      (IsHadamardEquiv (m₁ := m₂) (n₁ := n₂) (m₂ := m₃) (n₂ := n₃) (R := R))
      (IsHadamardEquiv (m₁ := m₁) (n₁ := n₁) (m₂ := m₃) (n₂ := n₃) (R := R)) :=
  ⟨IsHadamardEquiv.trans⟩

variable (m n R) in
/-- Hadamard equivalence on `Matrix m n R` is an equivalence relation. -/
theorem equivalence_isHadamardEquiv :
    Equivalence (IsHadamardEquiv (m₁ := m) (n₁ := n) (m₂ := m) (n₂ := n) (R := R)) :=
  ⟨IsHadamardEquiv.refl, IsHadamardEquiv.symm, IsHadamardEquiv.trans⟩

/-- Reindexing rows and columns by equivalences yields a Hadamard-equivalent matrix. -/
theorem IsHadamardEquiv.of_reindex (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (A : Matrix m₁ n₁ R) :
    (A.reindex e₁ e₂).IsHadamardEquiv A :=
  ⟨e₁.symm, e₂.symm, 1, 1, fun _ ↦ one_mem (unitary R), fun _ ↦ one_mem (unitary R),
    fun i j ↦ by simp⟩

/-- Taking a submatrix along row and column equivalences yields a Hadamard-equivalent matrix. -/
theorem IsHadamardEquiv.of_submatrix_equiv (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (A : Matrix m₂ n₂ R) :
    (A.submatrix e₁ e₂).IsHadamardEquiv A :=
  ⟨e₁, e₂, 1, 1, fun _ ↦ one_mem (unitary R), fun _ ↦ one_mem (unitary R), fun i j ↦ by simp⟩

/-- Submatrix reindexing on the left preserves Hadamard equivalence. -/
@[simp, grind =]
theorem IsHadamardEquiv.submatrix_equiv_left_iff (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂)
    {A : Matrix m₂ n₂ R} {B : Matrix m₃ n₃ R} :
    (A.submatrix e₁ e₂).IsHadamardEquiv B ↔ A.IsHadamardEquiv B :=
  ⟨(of_submatrix_equiv e₁ e₂ A).symm.trans, (of_submatrix_equiv e₁ e₂ A).trans⟩

/-- Submatrix reindexing on the right preserves Hadamard equivalence. -/
@[simp, grind =]
theorem IsHadamardEquiv.submatrix_equiv_right_iff (e₁ : m₂ ≃ m₃) (e₂ : n₂ ≃ n₃)
    {A : Matrix m₁ n₁ R} {B : Matrix m₃ n₃ R} :
    A.IsHadamardEquiv (B.submatrix e₁ e₂) ↔ A.IsHadamardEquiv B :=
  ⟨fun h ↦ h.trans (of_submatrix_equiv e₁ e₂ B),
    fun h ↦ h.trans (of_submatrix_equiv e₁ e₂ B).symm⟩

/-- `Matrix.reindex` on the left preserves Hadamard equivalence. -/
theorem IsHadamardEquiv.reindex_left_iff (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂)
    {A : Matrix m₁ n₁ R} {B : Matrix m₃ n₃ R} :
    (A.reindex e₁ e₂).IsHadamardEquiv B ↔ A.IsHadamardEquiv B := by
  simp

/-- `Matrix.reindex` on the right preserves Hadamard equivalence. -/
theorem IsHadamardEquiv.reindex_right_iff (e₁ : m₂ ≃ m₃) (e₂ : n₂ ≃ n₃)
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    A.IsHadamardEquiv (B.reindex e₁ e₂) ↔ A.IsHadamardEquiv B := by
  simp

/-- Scaling rows on the left by unitary scalars `u : m → R` and columns on the right by conjugates
`star (w j)` of unitary scalars `w : n → R` yields a Hadamard-equivalent matrix over arbitrary
index types. -/
theorem IsHadamardEquiv.of_mul_mul_star (A : Matrix m n R) {u : m → R} {w : n → R}
    (hu : ∀ i, u i ∈ unitary R) (hw : ∀ j, w j ∈ unitary R) :
    (Matrix.of fun i j ↦ u i * A i j * star (w j)).IsHadamardEquiv A :=
  ⟨Equiv.refl m, Equiv.refl n, u, w, hu, hw, fun i j ↦ by simp⟩

/-- Scaling rows on the left by unitary scalars `u : m → R` and columns on the right by unitary
scalars `w : n → R` (without conjugation) yields a Hadamard-equivalent matrix over any
`*`-semiring. -/
theorem IsHadamardEquiv.of_mul_mul (A : Matrix m n R) {u : m → R} {w : n → R}
    (hu : ∀ i, u i ∈ unitary R) (hw : ∀ j, w j ∈ unitary R) :
    (Matrix.of fun i j ↦ u i * A i j * w j).IsHadamardEquiv A :=
  ⟨Equiv.refl m, Equiv.refl n, u, fun j ↦ star (w j), hu,
    fun j ↦ Unitary.star_mem (hw j), fun i j ↦ by simp⟩

/-- Scaling rows on the left by unitary scalars `u : m → R` yields a Hadamard-equivalent matrix. -/
theorem IsHadamardEquiv.of_mul_left (A : Matrix m n R) {u : m → R}
    (hu : ∀ i, u i ∈ unitary R) :
    (Matrix.of fun i j ↦ u i * A i j).IsHadamardEquiv A := by
  simpa using IsHadamardEquiv.of_mul_mul A hu (w := 1) (fun _ ↦ one_mem (unitary R))

/-- Scaling columns on the right by unitary scalars `w : n → R` yields a Hadamard-equivalent
matrix. -/
theorem IsHadamardEquiv.of_mul_right (A : Matrix m n R) {w : n → R}
    (hw : ∀ j, w j ∈ unitary R) :
    (Matrix.of fun i j ↦ A i j * w j).IsHadamardEquiv A := by
  simpa using IsHadamardEquiv.of_mul_mul A (u := 1) (fun _ ↦ one_mem (unitary R)) hw

/-- Multiplying on the left and right by unitary diagonal matrices (with conjugate transpose on the
right) yields a Hadamard-equivalent matrix over any `*`-semiring. -/
theorem IsHadamardEquiv.diagonal_mul_diagonal_conjTranspose [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n R) {u : m → R} {w : n → R}
    (hu : ∀ i, u i ∈ unitary R) (hw : ∀ j, w j ∈ unitary R) :
    (diagonal u * A * (diagonal w)ᴴ).IsHadamardEquiv A := by
  have heq : diagonal u * A * (diagonal w)ᴴ = Matrix.of fun i j ↦ u i * A i j * star (w j) := by
    ext i j
    simp [diagonal_conjTranspose]
  rw [heq]
  exact IsHadamardEquiv.of_mul_mul_star A hu hw

/-- Multiplying on both sides by unitary diagonal matrices yields a Hadamard-equivalent matrix over
any `*`-semiring. -/
theorem IsHadamardEquiv.diagonal_mul_diagonal [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n R) {u : m → R} {w : n → R}
    (hu : ∀ i, u i ∈ unitary R) (hw : ∀ j, w j ∈ unitary R) :
    (diagonal u * A * diagonal w).IsHadamardEquiv A := by
  have heq : diagonal u * A * diagonal w = Matrix.of fun i j ↦ u i * A i j * w j := by
    ext i j
    simp
  rw [heq]
  exact IsHadamardEquiv.of_mul_mul A hu hw

/-- Multiplying on the left by a unitary diagonal matrix yields a Hadamard-equivalent matrix. -/
theorem IsHadamardEquiv.diagonal_mul [Fintype m] [DecidableEq m]
    (A : Matrix m n R) {u : m → R} (hu : ∀ i, u i ∈ unitary R) :
    (diagonal u * A).IsHadamardEquiv A := by
  have heq : diagonal u * A = Matrix.of fun i j ↦ u i * A i j := by
    ext i j
    simp
  rw [heq]
  exact IsHadamardEquiv.of_mul_left A hu

/-- Multiplying on the right by a unitary diagonal matrix yields a Hadamard-equivalent matrix. -/
theorem IsHadamardEquiv.mul_diagonal [Fintype n] [DecidableEq n]
    (A : Matrix m n R) {w : n → R} (hw : ∀ j, w j ∈ unitary R) :
    (A * diagonal w).IsHadamardEquiv A := by
  have heq : A * diagonal w = Matrix.of fun i j ↦ A i j * w j := by
    ext i j
    simp
  rw [heq]
  exact IsHadamardEquiv.of_mul_right A hw

/-- Matrix-product characterization of Hadamard equivalence: `A` and `B` are Hadamard equivalent if
and only if `A = diagonal u * B.submatrix e₁ e₂ * (diagonal w)ᴴ` for equivalences `e₁ : m₁ ≃ m₂`,
`e₂ : n₁ ≃ n₂` and unitary vectors `u : m₁ → R`, `w : n₁ → R`. -/
theorem isHadamardEquiv_iff_exists_diagonal_mul_submatrix [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    A.IsHadamardEquiv B ↔
      ∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
        (∀ i, u i ∈ unitary R) ∧ (∀ j, w j ∈ unitary R) ∧
        A = diagonal u * B.submatrix e₁ e₂ * (diagonal w)ᴴ := by
  rw [isHadamardEquiv_def]
  refine exists_congr fun e₁ ↦ exists_congr fun e₂ ↦ exists_congr fun u ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [diagonal_conjTranspose, mul_diagonal, diagonal_mul, submatrix_apply, Pi.star_apply]

/-- Hadamard equivalence is preserved under conjugate transpose. -/
theorem IsHadamardEquiv.conjTranspose {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : A.IsHadamardEquiv B) : Aᴴ.IsHadamardEquiv Bᴴ := by
  rcases h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine ⟨e₂, e₁, w, u, hw, hu, fun i j ↦ ?_⟩
  simp only [conjTranspose_apply, hA j i, star_mul, star_star, mul_assoc]

/-- Two matrices are Hadamard equivalent if and only if their conjugate transposes are Hadamard
equivalent. -/
@[simp]
theorem isHadamardEquiv_conjTranspose_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    Aᴴ.IsHadamardEquiv Bᴴ ↔ A.IsHadamardEquiv B :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsHadamardEquiv.conjTranspose⟩

/-- Hadamard equivalence is preserved under any `*`-semiring homomorphism. -/
theorem IsHadamardEquiv.map [Semiring S] [StarRing S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S] (f : F)
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : A.IsHadamardEquiv B) :
    (A.map f).IsHadamardEquiv (B.map f) := by
  rcases h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine ⟨e₁, e₂, fun i ↦ f (u i), fun j ↦ f (w j),
    fun i ↦ Unitary.map_mem f (hu i), fun j ↦ Unitary.map_mem f (hw j), fun i j ↦ ?_⟩
  simp only [map_apply, hA i j, map_mul, map_star]

/-- Hadamard-equivalent matrices have equivalent row index types and equivalent column index
types. -/
theorem IsHadamardEquiv.nonempty_equiv {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : A.IsHadamardEquiv B) : Nonempty (m₁ ≃ m₂) ∧ Nonempty (n₁ ≃ n₂) := by
  rcases h with ⟨e₁, e₂, _, _, _, _, _⟩
  exact ⟨⟨e₁⟩, ⟨e₂⟩⟩

/-- Hadamard-equivalent matrices over finite index types have equal row cardinalities and equal
column cardinalities. -/
theorem IsHadamardEquiv.card_eq_and_card_eq [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : A.IsHadamardEquiv B) :
    Fintype.card m₁ = Fintype.card m₂ ∧ Fintype.card n₁ = Fintype.card n₂ := by
  rcases h.nonempty_equiv with ⟨⟨e₁⟩, ⟨e₂⟩⟩
  exact ⟨Fintype.card_congr e₁, Fintype.card_congr e₂⟩

/-- Hadamard-equivalent finite square matrices have equal order. -/
theorem IsHadamardEquiv.card_eq [Fintype m] [Fintype n]
    {A : Matrix m m R} {B : Matrix n n R} (h : A.IsHadamardEquiv B) :
    Fintype.card m = Fintype.card n :=
  h.card_eq_and_card_eq.1

/-- Hadamard equivalence preserves whether every matrix entry belongs to `unitary R`. -/
theorem IsHadamardEquiv.apply_mem_unitary_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : A.IsHadamardEquiv B) :
    (∀ i j, A i j ∈ unitary R) ↔ ∀ i j, B i j ∈ unitary R := by
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · rcases h.symm with ⟨e₁, e₂, u, w, hu, hw, hB⟩
    intro i j
    rw [hB]
    exact mul_mem (mul_mem (hu i) (hA _ _)) (Unitary.star_mem (hw j))
  · rcases h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
    intro i j
    rw [hA]
    exact mul_mem (mul_mem (hu i) (hB _ _)) (Unitary.star_mem (hw j))

private lemma mul_conjTranspose_of_isHadamard [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix m m R} {B : Matrix n n R}
    (h : A.IsHadamardEquiv B) (hB : B.IsHadamard) :
    A * Aᴴ = (Fintype.card m : R) • (1 : Matrix m m R) := by
  rcases isHadamardEquiv_iff_exists_diagonal_mul_submatrix.mp h with ⟨e₁, e₂, u, w, hu, hw, rfl⟩
  have hM : (B.submatrix e₁ e₂).IsHadamard := (isHadamard_submatrix_equiv_iff e₁ e₂).mpr hB
  have hdw : (diagonal w)ᴴ * diagonal w = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Unitary.star_mul_self_of_mem (hw i)]
    · simp [hij]
  have hdu : diagonal u * (diagonal u)ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Unitary.mul_star_self_of_mem (hu i)]
    · simp [hij]
  calc
    diagonal u * B.submatrix e₁ e₂ * (diagonal w)ᴴ *
        (diagonal u * B.submatrix e₁ e₂ * (diagonal w)ᴴ)ᴴ
      = diagonal u * (B.submatrix e₁ e₂ * ((diagonal w)ᴴ * diagonal w) * (B.submatrix e₁ e₂)ᴴ) *
          (diagonal u)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    _ = diagonal u * ((Fintype.card m : R) • (1 : Matrix m m R)) * (diagonal u)ᴴ := by
        rw [hdw, mul_one, hM.mul_conjTranspose]
    _ = (Fintype.card m : R) • (1 : Matrix m m R) := by
        rw [Nat.cast_smul_eq_nsmul R, mul_smul_comm, mul_one, smul_mul_assoc, hdu,
          ← Nat.cast_smul_eq_nsmul R]

/-- Hadamard equivalence preserves `Matrix.IsHadamard` over any `*`-semiring: if `A` is Hadamard
equivalent to `B` and `B` is Hadamard, then `A` is Hadamard. -/
theorem IsHadamardEquiv.isHadamard [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} (h : A.IsHadamardEquiv B) (hB : B.IsHadamard) :
    A.IsHadamard where
  apply_mem := h.apply_mem_unitary_iff.mpr hB.apply_mem
  mul_conjTranspose := mul_conjTranspose_of_isHadamard h hB
  conjTranspose_mul := by
    simpa using mul_conjTranspose_of_isHadamard h.conjTranspose hB.conjTranspose

/-- Hadamard-equivalent square matrices satisfy `Matrix.IsHadamard` simultaneously. -/
theorem IsHadamardEquiv.isHadamard_iff [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} (h : A.IsHadamardEquiv B) :
    A.IsHadamard ↔ B.IsHadamard :=
  ⟨h.symm.isHadamard, h.isHadamard⟩

end Semiring

section CommSemiring

variable [CommSemiring R] [StarRing R]

/-- Over a commutative `*`-semiring, Hadamard equivalence is preserved under matrix transpose. -/
theorem IsHadamardEquiv.transpose {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : A.IsHadamardEquiv B) : Aᵀ.IsHadamardEquiv Bᵀ := by
  rcases h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine ⟨e₂, e₁, fun i ↦ star (w i), fun j ↦ star (u j),
    fun i ↦ Unitary.star_mem (hw i), fun j ↦ Unitary.star_mem (hu j), fun i j ↦ ?_⟩
  simp only [transpose_apply, hA j i, star_star]
  ac_rfl

/-- Over a commutative `*`-semiring, two matrices are Hadamard equivalent if and only if their
transposes are Hadamard equivalent. -/
@[simp]
theorem isHadamardEquiv_transpose_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    Aᵀ.IsHadamardEquiv Bᵀ ↔ A.IsHadamardEquiv B :=
  ⟨fun h ↦ by simpa using h.transpose, IsHadamardEquiv.transpose⟩

/-- Over a commutative `*`-semiring, Hadamard equivalence is preserved under the Kronecker
product. -/
theorem IsHadamardEquiv.kronecker {A₁ : Matrix m₁ n₁ R} {B₁ : Matrix m₂ n₂ R}
    {A₂ : Matrix m₁' n₁' R} {B₂ : Matrix m₂' n₂' R}
    (h₁ : A₁.IsHadamardEquiv B₁) (h₂ : A₂.IsHadamardEquiv B₂) :
    (A₁ ⊗ₖ A₂).IsHadamardEquiv (B₁ ⊗ₖ B₂) := by
  rcases h₁ with ⟨e₁, f₁, u₁, w₁, hu₁, hw₁, hA₁⟩
  rcases h₂ with ⟨e₂, f₂, u₂, w₂, hu₂, hw₂, hA₂⟩
  refine ⟨Equiv.prodCongr e₁ e₂, Equiv.prodCongr f₁ f₂,
    fun p ↦ u₁ p.1 * u₂ p.2, fun q ↦ w₁ q.1 * w₂ q.2,
    fun p ↦ mul_mem (hu₁ p.1) (hu₂ p.2), fun q ↦ mul_mem (hw₁ q.1) (hw₂ q.2),
    fun p q ↦ ?_⟩
  simp only [kroneckerMap_apply, Equiv.prodCongr_apply, hA₁ p.1 q.1, hA₂ p.2 q.2, star_mul]
  ac_rfl

end CommSemiring

section Ring

variable [Ring R] [StarRing R]

/-- Negating a matrix yields a Hadamard-equivalent matrix. -/
theorem IsHadamardEquiv.neg (A : Matrix m n R) : (-A).IsHadamardEquiv A :=
  ⟨Equiv.refl m, Equiv.refl n, fun _ ↦ -1, 1,
    fun _ ↦ by simp [Unitary.mem_iff], fun _ ↦ one_mem (unitary R), fun i j ↦ by simp⟩

/-- Negating the left matrix preserves Hadamard equivalence. -/
@[simp]
theorem isHadamardEquiv_neg_left_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    (-A).IsHadamardEquiv B ↔ A.IsHadamardEquiv B :=
  ⟨(IsHadamardEquiv.neg A).symm.trans, (IsHadamardEquiv.neg A).trans⟩

/-- Negating the right matrix preserves Hadamard equivalence. -/
@[simp]
theorem isHadamardEquiv_neg_right_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    A.IsHadamardEquiv (-B) ↔ A.IsHadamardEquiv B :=
  ⟨fun h ↦ h.trans (IsHadamardEquiv.neg B), fun h ↦ h.trans (IsHadamardEquiv.neg B).symm⟩

end Ring

section Int

/-- Over `ℤ`, Hadamard equivalence reduces to row and column bijections together with `{1, -1}`
row and column sign scalings. -/
theorem isHadamardEquiv_int_iff {A : Matrix m₁ n₁ ℤ} {B : Matrix m₂ n₂ ℤ} :
    A.IsHadamardEquiv B ↔
      ∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → ℤ) (w : n₁ → ℤ),
        (∀ i, u i = 1 ∨ u i = -1) ∧ (∀ j, w j = 1 ∨ w j = -1) ∧
        ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * w j := by
  simp [isHadamardEquiv_trivialStar_iff, Unitary.mem_iff_eq_one_or_eq_neg_one]

/-- The classical `2 × 2` integer Sylvester Hadamard matrix `[[1, 1], [1, -1]]`. -/
def sylvesterTwoInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Definitional unfolding of `Matrix.sylvesterTwoInt`. -/
theorem sylvesterTwoInt_def :
    sylvesterTwoInt = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -1 else 1 :=
  rfl

/-- Entry formula for `Matrix.sylvesterTwoInt`. -/
@[simp, grind =]
theorem sylvesterTwoInt_apply (i j : Fin 2) :
    sylvesterTwoInt i j = if i = 1 ∧ j = 1 then -1 else 1 :=
  rfl

/-- The `2 × 2` integer Sylvester matrix `Matrix.sylvesterTwoInt` is a Hadamard matrix. -/
theorem isHadamard_sylvesterTwoInt : sylvesterTwoInt.IsHadamard where
  apply_mem i j := by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one, sylvesterTwoInt_apply]
    split_ifs <;> simp
  mul_conjTranspose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  conjTranspose_mul := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Positive equivalence witness: placing `-1` in position `(0, 0)` instead of `(1, 1)` yields a
matrix Hadamard equivalent to `Matrix.sylvesterTwoInt` via row and column transposition. -/
theorem isHadamardEquiv_ite_zero_sylvesterTwoInt :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then -1 else 1).IsHadamardEquiv
      sylvesterTwoInt := by
  have hsub :
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then -1 else 1) =
        sylvesterTwoInt.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hsub]
  exact IsHadamardEquiv.of_submatrix_equiv _ _ _

/-- Placing `-1` in position `(0, 0)` and `1` elsewhere on `Fin 2` yields a Hadamard matrix over
`ℤ`. -/
theorem isHadamard_ite_zero_fin_two :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (-1 : ℤ) else 1).IsHadamard :=
  isHadamardEquiv_ite_zero_sylvesterTwoInt.isHadamard isHadamard_sylvesterTwoInt

/-- Positive sign-scaling witness: negating row `1` moves `-1` to `(1, 0)` without permuting rows or
columns and preserves Hadamard equivalence with `Matrix.sylvesterTwoInt`. -/
theorem isHadamardEquiv_ite_one_zero_sylvesterTwoInt :
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -1 else 1).IsHadamardEquiv
      sylvesterTwoInt := by
  rw [isHadamardEquiv_int_iff]
  refine ⟨Equiv.refl (Fin 2), Equiv.refl (Fin 2), ![1, -1], ![1, 1], ?_, ?_, fun i j ↦ ?_⟩
  · intro i; fin_cases i <;> simp
  · intro j; fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> decide

/-- The `2 × 2` all-ones integer matrix is not a Hadamard matrix. -/
theorem not_isHadamard_ones_fin_two :
    ¬ (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℤ)).IsHadamard := by
  intro hHad
  have h01 := congr_fun (congr_fun hHad.mul_conjTranspose 0) 1
  simp [Matrix.mul_apply] at h01

/-- Negative equivalence witness: the `2 × 2` all-ones integer matrix is not Hadamard equivalent to
`Matrix.sylvesterTwoInt`. -/
theorem not_isHadamardEquiv_ones_sylvesterTwoInt :
    ¬ (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℤ)).IsHadamardEquiv sylvesterTwoInt :=
  fun h ↦ not_isHadamard_ones_fin_two (h.isHadamard isHadamard_sylvesterTwoInt)

end Int

end Matrix
