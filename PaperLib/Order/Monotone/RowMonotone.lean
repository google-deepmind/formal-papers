module

public import PaperLib.Order.Monotone.ErdosSzekeres
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.PiLex
import Mathlib.Algebra.Ring.GeomSum

/-!
# Row-Monotone Matrices and the Burkill–Mirsky Theorem

This module develops the order-theoretic structure of row-increasing, row-decreasing, and
row-monotone matrices over preordered types together with the quantitative Burkill–Mirsky–Kalmanson
row-monotone submatrix theorem and its lexicographic hypercube sharpness construction:
1. **Row-monotone matrix predicates and selective row negation**: `Matrix.IsRowIncreasing`,
   `Matrix.IsRowDecreasing`, `Matrix.IsRowMonotone`, their weak counterparts
   `Matrix.IsWeaklyRowIncreasing`, `Matrix.IsWeaklyRowDecreasing`, `Matrix.IsWeaklyRowMonotone`,
   and the selective row-negation operator `Matrix.negRows`.
2. **Closure, submatrix, and row-flipping properties**: pullback under column order embeddings and
   monotone/strictly increasing column maps (`M.submatrix id ι`), row reindexing
   (`M.submatrix σ id`), injectivity of rows of row-monotone matrices over linear orders, triviality
   when `[Subsingleton J]`, and normalization of any row-monotone matrix over an ordered additive
   group to a row-increasing matrix via `Matrix.negRows`.
3. **Burkill–Mirsky–Kalmanson row-monotone submatrix theorem**: for any linear order `α` and any
   `q × N` matrix `M : Matrix (Fin q) (Fin N) α` with `(k - 1) ^ (2 ^ q) + 1 ≤ N`, there exists an
   order embedding `ι : Fin k ↪o Fin N` making `M.submatrix id ι` weakly row-monotone, and strictly
   row-monotone whenever all rows of `M` are injective; plus subtraction-free `k ^ (2 ^ q) ≤ N` and
   real-exponent `⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊` corollaries.
4. **Lexicographic hypercube sharpness and separation witnesses**: for every `q : ℕ` and `1 ≤ n`,
   the explicit `q × n ^ (2 ^ q)` real matrix `Matrix.burkillMirskyExtremalMatrix q n` has strictly
   injective rows yet contains no `q × (n + 1)` row-monotone (or weakly row-monotone) submatrix,
   complemented by concrete nontrivial `2 × 4` separation witnesses over `ℤ`.

## Main declarations

- `Matrix.IsRowIncreasing`, `Matrix.IsRowDecreasing`, `Matrix.IsRowMonotone`,
  `Matrix.IsWeaklyRowIncreasing`, `Matrix.IsWeaklyRowDecreasing`, `Matrix.IsWeaklyRowMonotone`,
  `Matrix.negRows`: strict and weak row-monotonicity predicates and selective row negation.
- `Matrix.IsRowMonotone.submatrix_id_strictMono`,
  `Matrix.IsRowMonotone.submatrix_id_orderEmbedding`, `Matrix.IsRowMonotone.submatrix_id_right`,
  `Matrix.IsRowMonotone.injective_row`,
  `Matrix.IsWeaklyRowMonotone.isRowMonotone_of_injective`, `Matrix.isRowMonotone_of_subsingleton`,
  `Matrix.negRows_negRows`, `Matrix.isRowMonotone_negRows_iff`,
  `Matrix.isRowMonotone_iff_exists_isRowIncreasing_negRows`,
  `Matrix.IsRowMonotone.isRowIncreasing_negRows`: closure, submatrix, injectivity, and row-negation
  normalization API.
- `Matrix.exists_isWeaklyRowMonotone_submatrix_of_le`,
  `Matrix.exists_isRowMonotone_submatrix_of_injective_of_le`,
  `Matrix.exists_isWeaklyRowMonotone_submatrix_of_pow_le`,
  `Matrix.exists_isRowMonotone_submatrix_of_injective_of_pow_le`,
  `Matrix.exists_isWeaklyRowMonotone_submatrix_rpow`,
  `Matrix.exists_isRowMonotone_submatrix_of_injective_rpow`: Burkill–Mirsky–Kalmanson row-monotone
  submatrix theorems and power/real-exponent corollaries.
- `Matrix.finSignVecEquiv`, `Matrix.burkillMirskyLexOrderIso`,
  `Matrix.burkillMirskyExtremalMatrix`, `Matrix.lt_burkillMirskyExtremalMatrix_of_sign_eq_true`,
  `Matrix.burkillMirskyExtremalMatrix_lt_of_sign_eq_false`,
  `Matrix.injective_burkillMirskyExtremalMatrix`,
  `Matrix.not_exists_isWeaklyRowMonotone_burkillMirskyExtremalMatrix`,
  `Matrix.not_exists_isRowMonotone_burkillMirskyExtremalMatrix`,
  `Matrix.exists_injective_not_isRowMonotone_submatrix_pow`: lexicographic hypercube extremal
  matrix and sharpness of `N ^ (1 / 2 ^ q)`.
- `Matrix.rowMonotoneWitnessPos`, `Matrix.rowMonotoneWitnessNeg`,
  `Matrix.exists_nontrivial_isRowMonotone`, `Matrix.exists_nontrivial_not_isRowMonotone`: concrete
  `2 × 4` separation witnesses.

## References

* Zhihan Jin, István Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*,
  arXiv:2208.01010 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section Definitions

variable {I J α : Type*}

/-- A matrix `M : Matrix I J α` over preorders `J` and `α` is **row-increasing** if every row
`M i : J → α` is strictly monotone increasing. -/
def IsRowIncreasing [Preorder J] [Preorder α] (M : Matrix I J α) : Prop :=
  ∀ i : I, StrictMono (M i)

lemma isRowIncreasing_def [Preorder J] [Preorder α] (M : Matrix I J α) :
    M.IsRowIncreasing = ∀ i : I, StrictMono (M i) := rfl

@[simp, grind =]
lemma isRowIncreasing_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    M.IsRowIncreasing ↔ ∀ i : I, StrictMono (M i) := Iff.rfl

/-- A matrix `M : Matrix I J α` over preorders `J` and `α` is **row-decreasing** if every row
`M i : J → α` is strictly antitone decreasing. -/
def IsRowDecreasing [Preorder J] [Preorder α] (M : Matrix I J α) : Prop :=
  ∀ i : I, StrictAnti (M i)

lemma isRowDecreasing_def [Preorder J] [Preorder α] (M : Matrix I J α) :
    M.IsRowDecreasing = ∀ i : I, StrictAnti (M i) := rfl

@[simp, grind =]
lemma isRowDecreasing_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    M.IsRowDecreasing ↔ ∀ i : I, StrictAnti (M i) := Iff.rfl

/-- A matrix `M : Matrix I J α` over preorders `J` and `α` is **row-monotone** if each row
`M i : J → α` is either strictly monotone increasing or strictly antitone decreasing. -/
def IsRowMonotone [Preorder J] [Preorder α] (M : Matrix I J α) : Prop :=
  ∀ i : I, StrictMono (M i) ∨ StrictAnti (M i)

lemma isRowMonotone_def [Preorder J] [Preorder α] (M : Matrix I J α) :
    M.IsRowMonotone = ∀ i : I, StrictMono (M i) ∨ StrictAnti (M i) := rfl

@[simp, grind =]
lemma isRowMonotone_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    M.IsRowMonotone ↔ ∀ i : I, StrictMono (M i) ∨ StrictAnti (M i) := Iff.rfl

/-- A matrix `M : Matrix I J α` over preorders `J` and `α` is **weakly row-increasing** if every
row `M i : J → α` is monotone non-decreasing. -/
def IsWeaklyRowIncreasing [Preorder J] [Preorder α] (M : Matrix I J α) : Prop :=
  ∀ i : I, Monotone (M i)

lemma isWeaklyRowIncreasing_def [Preorder J] [Preorder α] (M : Matrix I J α) :
    M.IsWeaklyRowIncreasing = ∀ i : I, Monotone (M i) := rfl

@[simp, grind =]
lemma isWeaklyRowIncreasing_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    M.IsWeaklyRowIncreasing ↔ ∀ i : I, Monotone (M i) := Iff.rfl

/-- A matrix `M : Matrix I J α` over preorders `J` and `α` is **weakly row-decreasing** if every
row `M i : J → α` is antitone non-increasing. -/
def IsWeaklyRowDecreasing [Preorder J] [Preorder α] (M : Matrix I J α) : Prop :=
  ∀ i : I, Antitone (M i)

lemma isWeaklyRowDecreasing_def [Preorder J] [Preorder α] (M : Matrix I J α) :
    M.IsWeaklyRowDecreasing = ∀ i : I, Antitone (M i) := rfl

@[simp, grind =]
lemma isWeaklyRowDecreasing_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    M.IsWeaklyRowDecreasing ↔ ∀ i : I, Antitone (M i) := Iff.rfl

/-- A matrix `M : Matrix I J α` over preorders `J` and `α` is **weakly row-monotone** if each row
`M i : J → α` is either monotone non-decreasing or antitone non-increasing. -/
def IsWeaklyRowMonotone [Preorder J] [Preorder α] (M : Matrix I J α) : Prop :=
  ∀ i : I, Monotone (M i) ∨ Antitone (M i)

lemma isWeaklyRowMonotone_def [Preorder J] [Preorder α] (M : Matrix I J α) :
    M.IsWeaklyRowMonotone = ∀ i : I, Monotone (M i) ∨ Antitone (M i) := rfl

@[simp, grind =]
lemma isWeaklyRowMonotone_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    M.IsWeaklyRowMonotone ↔ ∀ i : I, Monotone (M i) ∨ Antitone (M i) := Iff.rfl

/-- Selective row negation of `M : Matrix I J α` along a row predicate `p : I → Prop` (with
decidable membership `[DecidablePred p]`): negates row `i` when `p i` holds and leaves row `i`
unchanged otherwise. -/
def negRows [Neg α] (p : I → Prop) [DecidablePred p] (M : Matrix I J α) : Matrix I J α :=
  Matrix.of fun i j ↦ if p i then -M i j else M i j

lemma negRows_def [Neg α] (p : I → Prop) [DecidablePred p] (M : Matrix I J α) :
    M.negRows p = Matrix.of fun i j ↦ if p i then -M i j else M i j := rfl

@[simp, grind =]
lemma negRows_apply [Neg α] (p : I → Prop) [DecidablePred p] (M : Matrix I J α) (i : I) (j : J) :
    M.negRows p i j = if p i then -M i j else M i j := rfl

lemma negRows_row_of_pos [Neg α] {p : I → Prop} [DecidablePred p] (M : Matrix I J α) {i : I}
    (hi : p i) : M.negRows p i = fun j ↦ -M i j := by
  ext j
  simp only [negRows_apply, hi, ↓reduceIte]

lemma negRows_row_of_neg [Neg α] {p : I → Prop} [DecidablePred p] (M : Matrix I J α) {i : I}
    (hi : ¬ p i) : M.negRows p i = M i := by
  ext j
  simp only [negRows_apply, hi, ↓reduceIte]

end Definitions

section ClosurePreorder

variable {I I' J J' α : Type*}

/-- Every row-increasing matrix is row-monotone. -/
lemma IsRowIncreasing.isRowMonotone [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowIncreasing) : M.IsRowMonotone :=
  fun i ↦ Or.inl (hM i)

/-- Every row-decreasing matrix is row-monotone. -/
lemma IsRowDecreasing.isRowMonotone [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowDecreasing) : M.IsRowMonotone :=
  fun i ↦ Or.inr (hM i)

/-- Every weakly row-increasing matrix is weakly row-monotone. -/
lemma IsWeaklyRowIncreasing.isWeaklyRowMonotone [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsWeaklyRowIncreasing) : M.IsWeaklyRowMonotone :=
  fun i ↦ Or.inl (hM i)

/-- Every weakly row-decreasing matrix is weakly row-monotone. -/
lemma IsWeaklyRowDecreasing.isWeaklyRowMonotone [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsWeaklyRowDecreasing) : M.IsWeaklyRowMonotone :=
  fun i ↦ Or.inr (hM i)

/-- Over a linearly ordered column index type `J`, every row-increasing matrix is weakly
row-increasing. -/
lemma IsRowIncreasing.isWeaklyRowIncreasing [LinearOrder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowIncreasing) : M.IsWeaklyRowIncreasing :=
  fun i ↦ (hM i).monotone

/-- Over a linearly ordered column index type `J`, every row-decreasing matrix is weakly
row-decreasing. -/
lemma IsRowDecreasing.isWeaklyRowDecreasing [LinearOrder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowDecreasing) : M.IsWeaklyRowDecreasing :=
  fun i ↦ (hM i).antitone

/-- Over a linearly ordered column index type `J`, every row-monotone matrix is weakly
row-monotone. -/
lemma IsRowMonotone.isWeaklyRowMonotone [LinearOrder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowMonotone) : M.IsWeaklyRowMonotone :=
  fun i ↦ (hM i).imp StrictMono.monotone StrictAnti.antitone

lemma isRowIncreasing_toDual_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    (M.map OrderDual.toDual).IsRowIncreasing ↔ M.IsRowDecreasing :=
  Iff.rfl

lemma isRowDecreasing_toDual_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    (M.map OrderDual.toDual).IsRowDecreasing ↔ M.IsRowIncreasing :=
  Iff.rfl

lemma isRowMonotone_toDual_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    (M.map OrderDual.toDual).IsRowMonotone ↔ M.IsRowMonotone :=
  forall_congr' fun _ ↦ or_comm

lemma isWeaklyRowIncreasing_toDual_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    (M.map OrderDual.toDual).IsWeaklyRowIncreasing ↔ M.IsWeaklyRowDecreasing :=
  Iff.rfl

lemma isWeaklyRowDecreasing_toDual_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    (M.map OrderDual.toDual).IsWeaklyRowDecreasing ↔ M.IsWeaklyRowIncreasing :=
  Iff.rfl

lemma isWeaklyRowMonotone_toDual_iff [Preorder J] [Preorder α] {M : Matrix I J α} :
    (M.map OrderDual.toDual).IsWeaklyRowMonotone ↔ M.IsWeaklyRowMonotone :=
  forall_congr' fun _ ↦ or_comm

/-- Column pullback of `Matrix.IsRowIncreasing` along any strictly monotone map `ι : J' → J`. -/
lemma IsRowIncreasing.submatrix_id_strictMono [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsRowIncreasing) {ι : J' → J} (hι : StrictMono ι) :
    (M.submatrix id ι).IsRowIncreasing :=
  fun i ↦ (hM i).comp hι

/-- Column pullback of `Matrix.IsRowDecreasing` along any strictly monotone map `ι : J' → J`. -/
lemma IsRowDecreasing.submatrix_id_strictMono [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsRowDecreasing) {ι : J' → J} (hι : StrictMono ι) :
    (M.submatrix id ι).IsRowDecreasing :=
  fun i ↦ (hM i).comp_strictMono hι

/-- Column pullback of `Matrix.IsRowMonotone` along any strictly monotone map `ι : J' → J`. -/
lemma IsRowMonotone.submatrix_id_strictMono [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsRowMonotone) {ι : J' → J} (hι : StrictMono ι) :
    (M.submatrix id ι).IsRowMonotone :=
  fun i ↦ (hM i).imp (fun h ↦ h.comp hι) (fun h ↦ h.comp_strictMono hι)

/-- Column pullback of `Matrix.IsRowIncreasing` along an order embedding `ι : J' ↪o J`. -/
lemma IsRowIncreasing.submatrix_id_orderEmbedding [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsRowIncreasing) (ι : J' ↪o J) :
    (M.submatrix id ι).IsRowIncreasing :=
  hM.submatrix_id_strictMono ι.strictMono

/-- Column pullback of `Matrix.IsRowDecreasing` along an order embedding `ι : J' ↪o J`. -/
lemma IsRowDecreasing.submatrix_id_orderEmbedding [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsRowDecreasing) (ι : J' ↪o J) :
    (M.submatrix id ι).IsRowDecreasing :=
  hM.submatrix_id_strictMono ι.strictMono

/-- Column pullback of `Matrix.IsRowMonotone` along an order embedding `ι : J' ↪o J`. -/
lemma IsRowMonotone.submatrix_id_orderEmbedding [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsRowMonotone) (ι : J' ↪o J) :
    (M.submatrix id ι).IsRowMonotone :=
  hM.submatrix_id_strictMono ι.strictMono

/-- Column pullback of `Matrix.IsWeaklyRowIncreasing` along any monotone map `ι : J' → J`. -/
lemma IsWeaklyRowIncreasing.submatrix_id_monotone [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsWeaklyRowIncreasing) {ι : J' → J} (hι : Monotone ι) :
    (M.submatrix id ι).IsWeaklyRowIncreasing :=
  fun i ↦ (hM i).comp hι

/-- Column pullback of `Matrix.IsWeaklyRowDecreasing` along any monotone map `ι : J' → J`. -/
lemma IsWeaklyRowDecreasing.submatrix_id_monotone [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsWeaklyRowDecreasing) {ι : J' → J} (hι : Monotone ι) :
    (M.submatrix id ι).IsWeaklyRowDecreasing :=
  fun i ↦ (hM i).comp_monotone hι

/-- Column pullback of `Matrix.IsWeaklyRowMonotone` along any monotone map `ι : J' → J`. -/
lemma IsWeaklyRowMonotone.submatrix_id_monotone [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsWeaklyRowMonotone) {ι : J' → J} (hι : Monotone ι) :
    (M.submatrix id ι).IsWeaklyRowMonotone :=
  fun i ↦ (hM i).imp (fun h ↦ h.comp hι) (fun h ↦ h.comp_monotone hι)

/-- Column pullback of `Matrix.IsWeaklyRowIncreasing` along an order embedding `ι : J' ↪o J`. -/
lemma IsWeaklyRowIncreasing.submatrix_id_orderEmbedding [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsWeaklyRowIncreasing) (ι : J' ↪o J) :
    (M.submatrix id ι).IsWeaklyRowIncreasing :=
  hM.submatrix_id_monotone ι.monotone

/-- Column pullback of `Matrix.IsWeaklyRowDecreasing` along an order embedding `ι : J' ↪o J`. -/
lemma IsWeaklyRowDecreasing.submatrix_id_orderEmbedding [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsWeaklyRowDecreasing) (ι : J' ↪o J) :
    (M.submatrix id ι).IsWeaklyRowDecreasing :=
  hM.submatrix_id_monotone ι.monotone

/-- Column pullback of `Matrix.IsWeaklyRowMonotone` along an order embedding `ι : J' ↪o J`. -/
lemma IsWeaklyRowMonotone.submatrix_id_orderEmbedding [Preorder J] [Preorder J'] [Preorder α]
    {M : Matrix I J α} (hM : M.IsWeaklyRowMonotone) (ι : J' ↪o J) :
    (M.submatrix id ι).IsWeaklyRowMonotone :=
  hM.submatrix_id_monotone ι.monotone

/-- Row reindexing of `Matrix.IsRowIncreasing` along any map `σ : I' → I`. -/
lemma IsRowIncreasing.submatrix_id_right [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowIncreasing) (σ : I' → I) : (M.submatrix σ id).IsRowIncreasing :=
  fun i' ↦ hM (σ i')

/-- Row reindexing of `Matrix.IsRowDecreasing` along any map `σ : I' → I`. -/
lemma IsRowDecreasing.submatrix_id_right [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowDecreasing) (σ : I' → I) : (M.submatrix σ id).IsRowDecreasing :=
  fun i' ↦ hM (σ i')

/-- Row reindexing of `Matrix.IsRowMonotone` along any map `σ : I' → I`. -/
lemma IsRowMonotone.submatrix_id_right [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowMonotone) (σ : I' → I) : (M.submatrix σ id).IsRowMonotone :=
  fun i' ↦ hM (σ i')

/-- Row reindexing of `Matrix.IsWeaklyRowIncreasing` along any map `σ : I' → I`. -/
lemma IsWeaklyRowIncreasing.submatrix_id_right [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsWeaklyRowIncreasing) (σ : I' → I) : (M.submatrix σ id).IsWeaklyRowIncreasing :=
  fun i' ↦ hM (σ i')

/-- Row reindexing of `Matrix.IsWeaklyRowDecreasing` along any map `σ : I' → I`. -/
lemma IsWeaklyRowDecreasing.submatrix_id_right [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsWeaklyRowDecreasing) (σ : I' → I) : (M.submatrix σ id).IsWeaklyRowDecreasing :=
  fun i' ↦ hM (σ i')

/-- Row reindexing of `Matrix.IsWeaklyRowMonotone` along any map `σ : I' → I`. -/
lemma IsWeaklyRowMonotone.submatrix_id_right [Preorder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsWeaklyRowMonotone) (σ : I' → I) : (M.submatrix σ id).IsWeaklyRowMonotone :=
  fun i' ↦ hM (σ i')

lemma isRowIncreasing_submatrix_equiv_id [Preorder J] [Preorder α] (σ : I' ≃ I)
    {M : Matrix I J α} : (M.submatrix σ id).IsRowIncreasing ↔ M.IsRowIncreasing := by
  refine ⟨fun h i j₁ j₂ hj ↦ ?_, fun h ↦ h.submatrix_id_right σ⟩
  simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using h (σ.symm i) hj

lemma isRowDecreasing_submatrix_equiv_id [Preorder J] [Preorder α] (σ : I' ≃ I)
    {M : Matrix I J α} : (M.submatrix σ id).IsRowDecreasing ↔ M.IsRowDecreasing := by
  refine ⟨fun h i j₁ j₂ hj ↦ ?_, fun h ↦ h.submatrix_id_right σ⟩
  simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using h (σ.symm i) hj

lemma isRowMonotone_submatrix_equiv_id [Preorder J] [Preorder α] (σ : I' ≃ I)
    {M : Matrix I J α} : (M.submatrix σ id).IsRowMonotone ↔ M.IsRowMonotone := by
  refine ⟨fun h i ↦ ?_, fun h ↦ h.submatrix_id_right σ⟩
  rcases h (σ.symm i) with hinc | hdec
  · exact Or.inl fun j₁ j₂ hj ↦ by
      simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using hinc hj
  · exact Or.inr fun j₁ j₂ hj ↦ by
      simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using hdec hj

lemma isWeaklyRowIncreasing_submatrix_equiv_id [Preorder J] [Preorder α] (σ : I' ≃ I)
    {M : Matrix I J α} : (M.submatrix σ id).IsWeaklyRowIncreasing ↔ M.IsWeaklyRowIncreasing := by
  refine ⟨fun h i j₁ j₂ hj ↦ ?_, fun h ↦ h.submatrix_id_right σ⟩
  simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using h (σ.symm i) hj

lemma isWeaklyRowDecreasing_submatrix_equiv_id [Preorder J] [Preorder α] (σ : I' ≃ I)
    {M : Matrix I J α} : (M.submatrix σ id).IsWeaklyRowDecreasing ↔ M.IsWeaklyRowDecreasing := by
  refine ⟨fun h i j₁ j₂ hj ↦ ?_, fun h ↦ h.submatrix_id_right σ⟩
  simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using h (σ.symm i) hj

lemma isWeaklyRowMonotone_submatrix_equiv_id [Preorder J] [Preorder α] (σ : I' ≃ I)
    {M : Matrix I J α} : (M.submatrix σ id).IsWeaklyRowMonotone ↔ M.IsWeaklyRowMonotone := by
  refine ⟨fun h i ↦ ?_, fun h ↦ h.submatrix_id_right σ⟩
  rcases h (σ.symm i) with hmono | hanti
  · exact Or.inl fun j₁ j₂ hj ↦ by
      simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using hmono hj
  · exact Or.inr fun j₁ j₂ hj ↦ by
      simpa only [submatrix_apply, Equiv.apply_symm_apply, id_eq] using hanti hj

/-- Over a linearly ordered column index set `J`, every row of a row-monotone matrix is
injective. -/
lemma IsRowMonotone.injective_row [LinearOrder J] [Preorder α] {M : Matrix I J α}
    (hM : M.IsRowMonotone) (i : I) : Function.Injective (M i) :=
  (hM i).elim StrictMono.injective StrictAnti.injective

/-- Over a linearly ordered column index set `J`, any weakly row-monotone matrix whose rows are
all injective is strictly row-monotone. -/
lemma IsWeaklyRowMonotone.isRowMonotone_of_injective [LinearOrder J] [PartialOrder α]
    {M : Matrix I J α} (hM : M.IsWeaklyRowMonotone) (hinj : ∀ i : I, Function.Injective (M i)) :
    M.IsRowMonotone :=
  fun i ↦ (hM i).imp (fun h ↦ h.strictMono_of_injective (hinj i))
    (fun h ↦ h.strictAnti_of_injective (hinj i))

/-- Every matrix on a subsingleton column index set is row-increasing. -/
lemma isRowIncreasing_of_subsingleton [Preorder J] [Subsingleton J] [Preorder α]
    (M : Matrix I J α) : M.IsRowIncreasing :=
  fun _ j₁ j₂ h ↦ (ne_of_lt h (Subsingleton.elim j₁ j₂)).elim

/-- Every matrix on a subsingleton column index set is row-decreasing. -/
lemma isRowDecreasing_of_subsingleton [Preorder J] [Subsingleton J] [Preorder α]
    (M : Matrix I J α) : M.IsRowDecreasing :=
  fun _ j₁ j₂ h ↦ (ne_of_lt h (Subsingleton.elim j₁ j₂)).elim

/-- Every matrix on a subsingleton column index set is row-monotone. -/
lemma isRowMonotone_of_subsingleton [Preorder J] [Subsingleton J] [Preorder α]
    (M : Matrix I J α) : M.IsRowMonotone :=
  (isRowIncreasing_of_subsingleton M).isRowMonotone

/-- Every matrix on a subsingleton column index set is weakly row-increasing. -/
lemma isWeaklyRowIncreasing_of_subsingleton [Preorder J] [Subsingleton J] [Preorder α]
    (M : Matrix I J α) : M.IsWeaklyRowIncreasing :=
  fun _ j₁ j₂ _ ↦ Subsingleton.elim j₁ j₂ ▸ le_rfl

/-- Every matrix on a subsingleton column index set is weakly row-decreasing. -/
lemma isWeaklyRowDecreasing_of_subsingleton [Preorder J] [Subsingleton J] [Preorder α]
    (M : Matrix I J α) : M.IsWeaklyRowDecreasing :=
  fun _ j₁ j₂ _ ↦ Subsingleton.elim j₁ j₂ ▸ le_rfl

/-- Every matrix on a subsingleton column index set is weakly row-monotone. -/
lemma isWeaklyRowMonotone_of_subsingleton [Preorder J] [Subsingleton J] [Preorder α]
    (M : Matrix I J α) : M.IsWeaklyRowMonotone :=
  (isWeaklyRowIncreasing_of_subsingleton M).isWeaklyRowMonotone

end ClosurePreorder

section NegRowsOrderedAddGroup

variable {I J α : Type*}

/-- Selective row negation along the same predicate `p` is an involution over any `InvolutiveNeg`
carrier. -/
@[simp, grind =]
lemma negRows_negRows [InvolutiveNeg α] (p : I → Prop) [DecidablePred p] (M : Matrix I J α) :
    (M.negRows p).negRows p = M := by
  ext i j
  by_cases hi : p i <;> simp only [negRows_apply, hi, ↓reduceIte, neg_neg]

/-- Row-wise injectivity is preserved under selective row negation over any `InvolutiveNeg`
carrier. -/
@[simp, grind =]
lemma injective_negRows_row_iff [InvolutiveNeg α] (p : I → Prop) [DecidablePred p]
    (M : Matrix I J α) (i : I) :
    Function.Injective (M.negRows p i) ↔ Function.Injective (M i) := by
  by_cases hi : p i
  · rw [negRows_row_of_pos M hi]
    exact Function.Injective.of_comp_iff neg_injective (M i)
  · rw [negRows_row_of_neg M hi]

/-- Over a preordered additive group with strictly monotone left and right addition, selective row
negation preserves `Matrix.IsRowMonotone`. -/
lemma isRowMonotone_negRows_iff [Preorder J] [AddGroup α] [Preorder α] [AddLeftStrictMono α]
    [AddRightStrictMono α] (p : I → Prop) [DecidablePred p] {M : Matrix I J α} :
    (M.negRows p).IsRowMonotone ↔ M.IsRowMonotone := by
  refine forall_congr' fun i ↦ ?_
  by_cases hi : p i
  · rw [negRows_row_of_pos M hi]
    refine ⟨?_, fun h ↦ h.symm.imp StrictAnti.neg StrictMono.neg⟩
    rintro (h | h)
    · exact Or.inr (by simpa only [neg_neg] using h.neg)
    · exact Or.inl (by simpa only [neg_neg] using h.neg)
  · rw [negRows_row_of_neg M hi]

/-- Over a preordered additive group with monotone left and right addition, selective row negation
preserves `Matrix.IsWeaklyRowMonotone`. -/
lemma isWeaklyRowMonotone_negRows_iff [Preorder J] [AddGroup α] [Preorder α] [AddLeftMono α]
    [AddRightMono α] (p : I → Prop) [DecidablePred p] {M : Matrix I J α} :
    (M.negRows p).IsWeaklyRowMonotone ↔ M.IsWeaklyRowMonotone := by
  refine forall_congr' fun i ↦ ?_
  by_cases hi : p i
  · rw [negRows_row_of_pos M hi]
    refine ⟨?_, fun h ↦ h.symm.imp Antitone.neg Monotone.neg⟩
    rintro (h | h)
    · exact Or.inr (by simpa only [neg_neg] using h.neg)
    · exact Or.inl (by simpa only [neg_neg] using h.neg)
  · rw [negRows_row_of_neg M hi]

/-- If `M` is row-monotone over a preordered additive group with strictly monotone addition, then
negating every row that is not strictly increasing converts `M` into a row-increasing matrix. -/
theorem IsRowMonotone.isRowIncreasing_negRows [Preorder J] [AddGroup α] [Preorder α]
    [AddLeftStrictMono α] [AddRightStrictMono α] {M : Matrix I J α} (hM : M.IsRowMonotone)
    {p : I → Prop} [DecidablePred p]
    (hp : ∀ i : I, (p i → ¬ StrictMono (M i)) ∧ (¬ p i → StrictMono (M i))) :
    (M.negRows p).IsRowIncreasing := by
  intro i
  by_cases hi : p i
  · rw [negRows_row_of_pos M hi]
    exact ((hM i).resolve_left ((hp i).1 hi)).neg
  · rw [negRows_row_of_neg M hi]
    exact (hp i).2 hi

/-- Over a preordered additive group with strictly monotone addition, `M` is row-monotone if and
only if there exists a row predicate `p : I → Prop` (with classical decidability) whose selective
row negation `M.negRows p` is row-increasing. -/
theorem isRowMonotone_iff_exists_isRowIncreasing_negRows [Preorder J] [AddGroup α] [Preorder α]
    [AddLeftStrictMono α] [AddRightStrictMono α] {M : Matrix I J α} :
    M.IsRowMonotone ↔
      ∃ (p : I → Prop) (_ : DecidablePred p), (M.negRows p).IsRowIncreasing := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · classical
    exact ⟨fun i ↦ ¬ StrictMono (M i), inferInstance,
      hM.isRowIncreasing_negRows fun _ ↦ ⟨id, not_not.mp⟩⟩
  · rintro ⟨p, _, hp⟩
    exact (isRowMonotone_negRows_iff p).mp hp.isRowMonotone

/-- If `M` is weakly row-monotone over a preordered additive group with monotone addition, then
negating every row that is not monotone converts `M` into a weakly row-increasing matrix. -/
theorem IsWeaklyRowMonotone.isWeaklyRowIncreasing_negRows [Preorder J] [AddGroup α] [Preorder α]
    [AddLeftMono α] [AddRightMono α] {M : Matrix I J α} (hM : M.IsWeaklyRowMonotone)
    {p : I → Prop} [DecidablePred p]
    (hp : ∀ i : I, (p i → ¬ Monotone (M i)) ∧ (¬ p i → Monotone (M i))) :
    (M.negRows p).IsWeaklyRowIncreasing := by
  intro i
  by_cases hi : p i
  · rw [negRows_row_of_pos M hi]
    exact ((hM i).resolve_left ((hp i).1 hi)).neg
  · rw [negRows_row_of_neg M hi]
    exact (hp i).2 hi

/-- Over a preordered additive group with monotone addition, `M` is weakly row-monotone if and only
if there exists a row predicate `p : I → Prop` whose selective row negation `M.negRows p` is weakly
row-increasing. -/
theorem isWeaklyRowMonotone_iff_exists_isWeaklyRowIncreasing_negRows [Preorder J] [AddGroup α]
    [Preorder α] [AddLeftMono α] [AddRightMono α] {M : Matrix I J α} :
    M.IsWeaklyRowMonotone ↔
      ∃ (p : I → Prop) (_ : DecidablePred p), (M.negRows p).IsWeaklyRowIncreasing := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · classical
    exact ⟨fun i ↦ ¬ Monotone (M i), inferInstance,
      hM.isWeaklyRowIncreasing_negRows fun _ ↦ ⟨id, not_not.mp⟩⟩
  · rintro ⟨p, _, hp⟩
    exact (isWeaklyRowMonotone_negRows_iff p).mp hp.isWeaklyRowMonotone

end NegRowsOrderedAddGroup

section BurkillMirsky

variable {α : Type*} [LinearOrder α]

/-- Elementary binomial-free inequality `(k - 1) ^ m + 1 ≤ k ^ m` for all `1 ≤ k` and `1 ≤ m`. -/
lemma sub_one_pow_add_one_le_pow {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (k - 1) ^ m + 1 ≤ k ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : 1 ≤ (r + 1) ^ s := Nat.one_le_pow s (r + 1) (Nat.succ_pos r)
  have h2 : r ^ s ≤ (r + 1) ^ s := Nat.pow_le_pow_left (Nat.le_succ r) s
  calc
    (r + 1 - 1) ^ (s + 1) + 1 = r ^ s * r + 1 := by simp only [Nat.add_sub_cancel, pow_succ]
    _ ≤ (r + 1) ^ s * r + (r + 1) ^ s := Nat.add_le_add (Nat.mul_le_mul_right r h2) h1
    _ = (r + 1) ^ (s + 1) := by rw [pow_succ, Nat.mul_add, Nat.mul_one]

/-- **Burkill–Mirsky–Kalmanson theorem (weak / arbitrary-rows form)**: for any linear order `α`,
any `q, N, k : ℕ` with `(k - 1) ^ (2 ^ q) + 1 ≤ N` (using saturating subtraction on `ℕ`), and any
matrix `M : Matrix (Fin q) (Fin N) α`, there exists an order embedding `ι : Fin k ↪o Fin N` such
that `M.submatrix id ι` is weakly row-monotone (`∀ i, Monotone (M i ∘ ι) ∨ Antitone (M i ∘ ι)`). -/
theorem exists_isWeaklyRowMonotone_submatrix_of_le {q N k : ℕ}
    (hN : (k - 1) ^ (2 ^ q) + 1 ≤ N) (M : Matrix (Fin q) (Fin N) α) :
    ∃ ι : Fin k ↪o Fin N, (M.submatrix id ι).IsWeaklyRowMonotone := by
  induction q generalizing N k with
  | zero =>
    have hkN : k ≤ N := by
      simp only [pow_zero, pow_one] at hN
      omega
    exact ⟨Fin.castLEOrderEmb hkN, fun i ↦ Fin.elim0 i⟩
  | succ q ih =>
    let N₀ : ℕ := (k - 1) ^ 2 + 1
    have hN₀ : (N₀ - 1) ^ (2 ^ q) + 1 ≤ N := by
      dsimp only [N₀]
      rw [Nat.add_sub_cancel, ← pow_mul, ← pow_succ']
      exact hN
    obtain ⟨ι₁, hι₁⟩ := ih hN₀ (M.submatrix Fin.castSucc id)
    obtain ⟨ι₂, hι₂⟩ | ⟨ι₂, hι₂⟩ :=
      exists_monotone_or_antitone_sq k (M (Fin.last q) ∘ ι₁)
    · refine ⟨ι₂.trans ι₁, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact Or.inl hι₂
      · exact (hι₁ j).imp (fun h ↦ h.comp ι₂.monotone) (fun h ↦ h.comp_monotone ι₂.monotone)
    · refine ⟨ι₂.trans ι₁, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact Or.inr hι₂
      · exact (hι₁ j).imp (fun h ↦ h.comp ι₂.monotone) (fun h ↦ h.comp_monotone ι₂.monotone)

/-- **Burkill–Mirsky–Kalmanson theorem (strict / injective-rows form)**: for any linear order `α`,
any `q, N, k : ℕ` with `(k - 1) ^ (2 ^ q) + 1 ≤ N` (using saturating subtraction on `ℕ`), and any
matrix `M : Matrix (Fin q) (Fin N) α` whose rows are all injective, there exists an order embedding
`ι : Fin k ↪o Fin N` such that `M.submatrix id ι` is strictly row-monotone. -/
theorem exists_isRowMonotone_submatrix_of_injective_of_le {q N k : ℕ}
    (hN : (k - 1) ^ (2 ^ q) + 1 ≤ N) {M : Matrix (Fin q) (Fin N) α}
    (hinj : ∀ i : Fin q, Function.Injective (M i)) :
    ∃ ι : Fin k ↪o Fin N, (M.submatrix id ι).IsRowMonotone := by
  obtain ⟨ι, hι⟩ := exists_isWeaklyRowMonotone_submatrix_of_le hN M
  exact ⟨ι, hι.isRowMonotone_of_injective fun i ↦ (hinj i).comp ι.injective⟩

/-- Subtraction-free **Burkill–Mirsky–Kalmanson theorem (weak form)**: if `1 ≤ k` and
`k ^ (2 ^ q) ≤ N`, then any `M : Matrix (Fin q) (Fin N) α` admits a `q × k` weakly row-monotone
column submatrix. -/
theorem exists_isWeaklyRowMonotone_submatrix_of_pow_le {q N k : ℕ} (hk : 1 ≤ k)
    (hN : k ^ (2 ^ q) ≤ N) (M : Matrix (Fin q) (Fin N) α) :
    ∃ ι : Fin k ↪o Fin N, (M.submatrix id ι).IsWeaklyRowMonotone :=
  exists_isWeaklyRowMonotone_submatrix_of_le
    ((sub_one_pow_add_one_le_pow hk (Nat.one_le_two_pow)).trans hN) M

/-- Subtraction-free **Burkill–Mirsky–Kalmanson theorem (strict / injective-rows form)**: if
`1 ≤ k`, `k ^ (2 ^ q) ≤ N`, and every row of `M : Matrix (Fin q) (Fin N) α` is injective, then `M`
admits a `q × k` strictly row-monotone column submatrix. -/
theorem exists_isRowMonotone_submatrix_of_injective_of_pow_le {q N k : ℕ} (hk : 1 ≤ k)
    (hN : k ^ (2 ^ q) ≤ N) {M : Matrix (Fin q) (Fin N) α}
    (hinj : ∀ i : Fin q, Function.Injective (M i)) :
    ∃ ι : Fin k ↪o Fin N, (M.submatrix id ι).IsRowMonotone :=
  exists_isRowMonotone_submatrix_of_injective_of_le
    ((sub_one_pow_add_one_le_pow hk (Nat.one_le_two_pow)).trans hN) hinj

/-- When `1 ≤ N`, the natural floor `⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊` is at least `1`. -/
lemma one_le_floor_rpow_two_pow (q : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ := by
  rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (by exact_mod_cast hN) (by positivity)

/-- For any `q, N : ℕ`, `⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊ ^ (2 ^ q) ≤ N`. -/
lemma floor_rpow_two_pow_pow_le (q N : ℕ) :
    ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ ^ (2 ^ q) ≤ N := by
  have hQ_ne : (2 ^ q : ℕ) ≠ 0 := pow_ne_zero q two_ne_zero
  have hfloor : (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) :=
    Nat.floor_le (by positivity)
  have hpow : ((⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ)) ^ (2 ^ q) ≤ (N : ℝ) := by
    calc
      ((⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ)) ^ (2 ^ q)
          ≤ ((N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor (2 ^ q)
      _ = ((N : ℝ) ^ (((2 ^ q : ℕ) : ℝ)⁻¹)) ^ (2 ^ q) := by
        rw [one_div, Nat.cast_pow, Nat.cast_ofNat]
      _ = (N : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hQ_ne
  exact_mod_cast hpow

/-- For any `q, N : ℕ`, `N < (⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊ + 1) ^ (2 ^ q)`. -/
lemma lt_succ_floor_rpow_two_pow_pow (q N : ℕ) :
    N < (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ + 1) ^ (2 ^ q) := by
  have hQ_pos : 0 < 2 ^ q := pow_pos zero_lt_two q
  have hQ_ne : (2 ^ q : ℕ) ≠ 0 := hQ_pos.ne'
  have hlt : (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) <
      (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : (N : ℝ) < ((⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ (2 ^ q) := by
    calc
      (N : ℝ) = ((N : ℝ) ^ (((2 ^ q : ℕ) : ℝ)⁻¹)) ^ (2 ^ q) :=
        (Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hQ_ne).symm
      _ = ((N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q) := by
        rw [one_div, Nat.cast_pow, Nat.cast_ofNat]
      _ < ((⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) + 1) ^ (2 ^ q) :=
        pow_lt_pow_left₀ hlt (by positivity) hQ_ne
      _ = ((⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ (2 ^ q) := by
        rw [Nat.cast_add, Nat.cast_one]
  exact_mod_cast hpow

/-- For any `q, N : ℕ`, `(N : ℝ) ^ (1 / (2 ^ q : ℝ)) - 1 < ⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊`. -/
lemma rpow_two_pow_sub_one_lt_floor (q N : ℕ) :
    (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) - 1 < (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) :=
  sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)

/-- For any `q, N : ℕ`, `(⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / (2 ^ q : ℝ))`. -/
lemma floor_rpow_two_pow_le (q N : ℕ) :
    (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) :=
  Nat.floor_le (by positivity)

/-- Real-exponent **Burkill–Mirsky–Kalmanson corollary (weak form)**: when `1 ≤ N`, setting
`k := ⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊` yields `1 ≤ k`, `(N : ℝ) ^ (1 / (2 ^ q : ℝ)) - 1 < k`, and
an order embedding `ι : Fin k ↪o Fin N` such that `M.submatrix id ι` is weakly row-monotone. -/
theorem exists_isWeaklyRowMonotone_submatrix_rpow {q N : ℕ} (hN : 1 ≤ N)
    (M : Matrix (Fin q) (Fin N) α) :
    1 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ ∧
      (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) - 1 <
        (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) ∧
      ∃ ι : Fin ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ ↪o Fin N,
        (M.submatrix id ι).IsWeaklyRowMonotone :=
  ⟨one_le_floor_rpow_two_pow q hN, rpow_two_pow_sub_one_lt_floor q N,
    exists_isWeaklyRowMonotone_submatrix_of_pow_le (one_le_floor_rpow_two_pow q hN)
      (floor_rpow_two_pow_pow_le q N) M⟩

/-- Real-exponent **Burkill–Mirsky–Kalmanson corollary (strict / injective-rows form)**: when
`1 ≤ N` and every row of `M : Matrix (Fin q) (Fin N) α` is injective, setting
`k := ⌊(N : ℝ) ^ (1 / (2 ^ q : ℝ))⌋₊` yields `1 ≤ k`, `(N : ℝ) ^ (1 / (2 ^ q : ℝ)) - 1 < k`, and
an order embedding `ι : Fin k ↪o Fin N` such that `M.submatrix id ι` is strictly row-monotone. -/
theorem exists_isRowMonotone_submatrix_of_injective_rpow {q N : ℕ} (hN : 1 ≤ N)
    {M : Matrix (Fin q) (Fin N) α} (hinj : ∀ i : Fin q, Function.Injective (M i)) :
    1 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ ∧
      (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) - 1 <
        (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) ∧
      ∃ ι : Fin ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ ↪o Fin N,
        (M.submatrix id ι).IsRowMonotone :=
  ⟨one_le_floor_rpow_two_pow q hN, rpow_two_pow_sub_one_lt_floor q N,
    exists_isRowMonotone_submatrix_of_injective_of_pow_le (one_le_floor_rpow_two_pow q hN)
      (floor_rpow_two_pow_pow_le q N) hinj⟩

end BurkillMirsky

section ExtremalSharpness

/-- Explicit computable bijection between `Fin (2 ^ q)` and Boolean sign patterns `Fin q → Bool`,
enumerating all `2 ^ q` sign vectors across `q` rows. -/
def finSignVecEquiv : (q : ℕ) → Fin (2 ^ q) ≃ (Fin q → Bool)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      left_inv := fun ⟨k, hk⟩ ↦ by
        ext
        simp only [pow_zero] at hk
        omega
      right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | q + 1 =>
    (Equiv.cast (congrArg Fin (by rw [pow_succ']))).trans <|
      finProdFinEquiv.symm.trans <|
        (Equiv.prodCongr finTwoEquiv (finSignVecEquiv q)).trans
          (Fin.consEquiv fun _ ↦ Bool)

lemma card_lex_fin_pi (q n : ℕ) :
    Fintype.card (Lex (Fin (2 ^ q) → Fin n)) = n ^ (2 ^ q) := by
  change Fintype.card (Fin (2 ^ q) → Fin n) = n ^ (2 ^ q)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Canonical order isomorphism from `Fin (n ^ (2 ^ q))` onto the lexicographically ordered
hypercube `Lex (Fin (2 ^ q) → Fin n)`. -/
noncomputable def burkillMirskyLexOrderIso (q n : ℕ) :
    Fin (n ^ (2 ^ q)) ≃o Lex (Fin (2 ^ q) → Fin n) :=
  Fintype.orderIsoFinOfCardEq (Lex (Fin (2 ^ q) → Fin n)) (card_lex_fin_pi q n)

lemma burkillMirskyLexOrderIso_def (q n : ℕ) :
    burkillMirskyLexOrderIso q n =
      Fintype.orderIsoFinOfCardEq (Lex (Fin (2 ^ q) → Fin n)) (card_lex_fin_pi q n) := rfl

/-- The `q × n ^ (2 ^ q)` real **Burkill–Mirsky extremal matrix**: column `j` corresponds via
`Matrix.burkillMirskyLexOrderIso` to a hypercube point `a : Fin (2 ^ q) → Fin n`, and entry `(i, j)`
superposes the coordinates `(a ℓ + 1)` weighted by geometric powers `(2 * n) ^ (2 ^ q - 1 - ℓ)` and
the `ℓ`-th Boolean sign pattern `Matrix.finSignVecEquiv q ℓ i`. -/
noncomputable def burkillMirskyExtremalMatrix (q n : ℕ) :
    Matrix (Fin q) (Fin (n ^ (2 ^ q))) ℝ :=
  Matrix.of fun i j ↦
    ∑ ℓ : Fin (2 ^ q),
      ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
        ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) + 1 : ℝ) *
        (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ))

lemma burkillMirskyExtremalMatrix_def (q n : ℕ) :
    burkillMirskyExtremalMatrix q n =
      Matrix.of fun i j ↦
        ∑ ℓ : Fin (2 ^ q),
          ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) + 1 : ℝ) *
            (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) := rfl

@[simp, grind =]
lemma burkillMirskyExtremalMatrix_apply (q n : ℕ) (i : Fin q) (j : Fin (n ^ (2 ^ q))) :
    burkillMirskyExtremalMatrix q n i j =
      ∑ ℓ : Fin (2 ^ q),
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) + 1 : ℝ) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) := rfl

private lemma abs_sub_fin_cast_le {n : ℕ} (x y : Fin n) :
    |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| ≤ (n : ℝ) - 1 := by
  have hx : ((x : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have : (x : ℕ) + 1 ≤ n := x.isLt
    exact le_sub_iff_add_le.mpr (by exact_mod_cast this)
  have hy : ((y : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have : (y : ℕ) + 1 ≤ n := y.isLt
    exact le_sub_iff_add_le.mpr (by exact_mod_cast this)
  have hx0 : (0 : ℝ) ≤ ((x : ℕ) : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ ((y : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

private lemma sum_tail_geom_lt_pow {Q n : ℕ} (hn : 1 ≤ n) (ℓ₀ : Fin Q) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin Q ↦ ℓ₀ < ℓ),
        ((2 * n : ℝ) ^ (Q - 1 - (ℓ : ℕ))) * ((n : ℝ) - 1) <
      (2 * n : ℝ) ^ (Q - 1 - (ℓ₀ : ℕ)) := by
  set m : ℕ := Q - 1 - (ℓ₀ : ℕ)
  have hbij :
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin Q ↦ ℓ₀ < ℓ),
          ((2 * n : ℝ) ^ (Q - 1 - (ℓ : ℕ))) * ((n : ℝ) - 1) =
        ∑ t ∈ Finset.range m, ((2 * n : ℝ) ^ t) * ((n : ℝ) - 1) := by
    refine Finset.sum_bij (fun ℓ _ ↦ Q - 1 - (ℓ : ℕ)) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hℓ
      rw [Finset.mem_range]
      have hℓQ : (ℓ : ℕ) < Q := ℓ.isLt
      omega
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      have h1 : (ℓ₁ : ℕ) < Q := ℓ₁.isLt
      have h2 : (ℓ₂ : ℕ) < Q := ℓ₂.isLt
      ext
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      have hℓ₀Q : (ℓ₀ : ℕ) < Q := ℓ₀.isLt
      refine ⟨⟨Q - 1 - t, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · dsimp only
        omega
    · intro _ _
      rfl
  rw [hbij, ← Finset.sum_mul]
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_nonneg : (0 : ℝ) ≤ ∑ t ∈ Finset.range m, (2 * n : ℝ) ^ t :=
    Finset.sum_nonneg fun t _ ↦ by positivity
  have hgeom : (∑ t ∈ Finset.range m, (2 * n : ℝ) ^ t) * ((2 * n : ℝ) - 1) =
      (2 * n : ℝ) ^ m - 1 :=
    geom_sum_mul (2 * n : ℝ) m
  calc
    (∑ t ∈ Finset.range m, (2 * n : ℝ) ^ t) * ((n : ℝ) - 1)
        ≤ (∑ t ∈ Finset.range m, (2 * n : ℝ) ^ t) * ((2 * n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hsum_nonneg
    _ = (2 * n : ℝ) ^ m - 1 := hgeom
    _ < (2 * n : ℝ) ^ m := sub_one_lt _

private lemma burkillMirskyExtremalMatrix_sub_decomp (q n : ℕ) (i : Fin q)
    {j j' : Fin (n ^ (2 ^ q))} {ℓ₀ : Fin (2 ^ q)}
    (hpre : ∀ ℓ : Fin (2 ^ q), ℓ < ℓ₀ →
      ofLex (burkillMirskyLexOrderIso q n j) ℓ =
        ofLex (burkillMirskyLexOrderIso q n j') ℓ) :
    burkillMirskyExtremalMatrix q n i j' - burkillMirskyExtremalMatrix q n i j =
      ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ))) *
          (((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) -
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ)) *
          (if finSignVecEquiv q ℓ₀ i then (1 : ℝ) else (-1 : ℝ)) +
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 ^ q) ↦ ℓ₀ < ℓ),
          ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
            (((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) : ℝ) -
              ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) : ℝ)) *
            (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) := by
  rw [burkillMirskyExtremalMatrix_apply, burkillMirskyExtremalMatrix_apply,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ ℓ : Fin (2 ^ q),
      ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          ((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) + 1 : ℝ) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) -
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) + 1 : ℝ) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) =
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          (((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) : ℝ) -
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) : ℝ)) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) := fun _ ↦ by ring
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
  congr 1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    exact Finset.mem_erase.mpr ⟨hℓ.ne', Finset.mem_univ ℓ⟩
  · intro ℓ hℓ hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hlt : ℓ < ℓ₀ := lt_of_le_of_ne hnot hℓ
    rw [hpre ℓ hlt, sub_self, mul_zero, zero_mul]

private lemma abs_tail_sum_lt_pow {q n : ℕ} (hn : 1 ≤ n) (i : Fin q)
    (j j' : Fin (n ^ (2 ^ q))) (ℓ₀ : Fin (2 ^ q)) :
    |∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 ^ q) ↦ ℓ₀ < ℓ),
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          (((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) : ℝ) -
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) : ℝ)) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ))| <
      (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) := by
  calc
    |∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 ^ q) ↦ ℓ₀ < ℓ),
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          (((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) : ℝ) -
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) : ℝ)) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ))|
        ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 ^ q) ↦ ℓ₀ < ℓ),
            |((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
              (((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) : ℝ) -
                ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) : ℝ)) *
              (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 ^ q) ↦ ℓ₀ < ℓ),
          ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) * ((n : ℝ) - 1) := by
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      rw [abs_mul, abs_mul]
      have hpow_pos : (0 : ℝ) ≤ (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ)) := by positivity
      have hsign_abs : |(if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ))| = 1 := by
        cases finSignVecEquiv q ℓ i <;> simp
      rw [abs_of_nonneg hpow_pos, hsign_abs, mul_one]
      exact mul_le_mul_of_nonneg_left (abs_sub_fin_cast_le _ _) hpow_pos
    _ < (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) := sum_tail_geom_lt_pow hn ℓ₀

/-- **Sign-locking lemma (positive sign)**: if `1 ≤ n` and `ℓ₀` is the first differing coordinate
between `Matrix.burkillMirskyLexOrderIso q n j` and `Matrix.burkillMirskyLexOrderIso q n j'` with
strict increase at `ℓ₀`, then `finSignVecEquiv q ℓ₀ i = true` forces
`burkillMirskyExtremalMatrix q n i j < burkillMirskyExtremalMatrix q n i j'`. -/
theorem lt_burkillMirskyExtremalMatrix_of_sign_eq_true {q n : ℕ} (hn : 1 ≤ n) {i : Fin q}
    {j j' : Fin (n ^ (2 ^ q))} {ℓ₀ : Fin (2 ^ q)}
    (hpre : ∀ ℓ : Fin (2 ^ q), ℓ < ℓ₀ →
      ofLex (burkillMirskyLexOrderIso q n j) ℓ = ofLex (burkillMirskyLexOrderIso q n j') ℓ)
    (hℓ₀ : ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ <
      ofLex (burkillMirskyLexOrderIso q n j') ℓ₀)
    (hsign : finSignVecEquiv q ℓ₀ i = true) :
    burkillMirskyExtremalMatrix q n i j < burkillMirskyExtremalMatrix q n i j' := by
  have hdecomp := burkillMirskyExtremalMatrix_sub_decomp q n i hpre
  have htail := abs_tail_sum_lt_pow hn i j j' ℓ₀
  have hgap : (1 : ℝ) ≤
      ((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) -
        ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ) := by
    have : (ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) + 1 ≤
        (ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) := hℓ₀
    linarith [show ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ) + 1 ≤
      ((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) by exact_mod_cast this]
  have hpow_nonneg : (0 : ℝ) ≤ (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) := by positivity
  have hlead : (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) ≤
      ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ))) *
        (((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) -
          ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ)) *
        (if finSignVecEquiv q ℓ₀ i then (1 : ℝ) else (-1 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hgap hpow_nonneg
    simpa only [hsign, ↓reduceIte, mul_one] using hmul
  have hneg_tail : -(2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) <
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 ^ q) ↦ ℓ₀ < ℓ),
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          (((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) : ℝ) -
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) : ℝ)) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) :=
    (abs_lt.mp htail).1
  linarith

/-- **Sign-locking lemma (negative sign)**: if `1 ≤ n` and `ℓ₀` is the first differing coordinate
between `Matrix.burkillMirskyLexOrderIso q n j` and `Matrix.burkillMirskyLexOrderIso q n j'` with
strict increase at `ℓ₀`, then `finSignVecEquiv q ℓ₀ i = false` forces
`burkillMirskyExtremalMatrix q n i j' < burkillMirskyExtremalMatrix q n i j`. -/
theorem burkillMirskyExtremalMatrix_lt_of_sign_eq_false {q n : ℕ} (hn : 1 ≤ n) {i : Fin q}
    {j j' : Fin (n ^ (2 ^ q))} {ℓ₀ : Fin (2 ^ q)}
    (hpre : ∀ ℓ : Fin (2 ^ q), ℓ < ℓ₀ →
      ofLex (burkillMirskyLexOrderIso q n j) ℓ = ofLex (burkillMirskyLexOrderIso q n j') ℓ)
    (hℓ₀ : ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ <
      ofLex (burkillMirskyLexOrderIso q n j') ℓ₀)
    (hsign : finSignVecEquiv q ℓ₀ i = false) :
    burkillMirskyExtremalMatrix q n i j' < burkillMirskyExtremalMatrix q n i j := by
  have hdecomp := burkillMirskyExtremalMatrix_sub_decomp q n i hpre
  have htail := abs_tail_sum_lt_pow hn i j j' ℓ₀
  have hgap : (1 : ℝ) ≤
      ((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) -
        ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ) := by
    have : (ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) + 1 ≤
        (ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) := hℓ₀
    linarith [show ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ) + 1 ≤
      ((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) by exact_mod_cast this]
  have hpow_nonneg : (0 : ℝ) ≤ (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) := by positivity
  have hlead :
      ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ))) *
        (((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) -
          ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ)) *
        (if finSignVecEquiv q ℓ₀ i then (1 : ℝ) else (-1 : ℝ)) ≤
      -(2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) := by
    have hmul : (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) ≤
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ))) *
          (((ofLex (burkillMirskyLexOrderIso q n j') ℓ₀ : ℕ) : ℝ) -
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ₀ : ℕ) : ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap hpow_nonneg
    simp only [hsign, Bool.false_eq_true, ↓reduceIte]
    linarith
  have hpos_tail :
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 ^ q) ↦ ℓ₀ < ℓ),
        ((2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ : ℕ))) *
          (((ofLex (burkillMirskyLexOrderIso q n j') ℓ : ℕ) : ℝ) -
            ((ofLex (burkillMirskyLexOrderIso q n j) ℓ : ℕ) : ℝ)) *
          (if finSignVecEquiv q ℓ i then (1 : ℝ) else (-1 : ℝ)) <
      (2 * n : ℝ) ^ (2 ^ q - 1 - (ℓ₀ : ℕ)) :=
    (abs_lt.mp htail).2
  linarith

/-- Every row of `Matrix.burkillMirskyExtremalMatrix q n` is strictly injective whenever `1 ≤ n`. -/
theorem injective_burkillMirskyExtremalMatrix {q n : ℕ} (hn : 1 ≤ n) (i : Fin q) :
    Function.Injective (burkillMirskyExtremalMatrix q n i) := by
  intro j j' heq
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · obtain ⟨ℓ₀, hpre, hℓ₀⟩ :
        Pi.Lex (· < ·) (· < ·)
          (ofLex (burkillMirskyLexOrderIso q n j))
          (ofLex (burkillMirskyLexOrderIso q n j')) :=
      (burkillMirskyLexOrderIso q n).strictMono hlt
    cases hsign : finSignVecEquiv q ℓ₀ i
    · exact absurd heq.symm
        (burkillMirskyExtremalMatrix_lt_of_sign_eq_false hn hpre hℓ₀ hsign).ne
    · exact absurd heq
        (lt_burkillMirskyExtremalMatrix_of_sign_eq_true hn hpre hℓ₀ hsign).ne
  · rfl
  · obtain ⟨ℓ₀, hpre, hℓ₀⟩ :
        Pi.Lex (· < ·) (· < ·)
          (ofLex (burkillMirskyLexOrderIso q n j'))
          (ofLex (burkillMirskyLexOrderIso q n j)) :=
      (burkillMirskyLexOrderIso q n).strictMono hgt
    cases hsign : finSignVecEquiv q ℓ₀ i
    · exact absurd heq
        (burkillMirskyExtremalMatrix_lt_of_sign_eq_false hn hpre hℓ₀ hsign).ne
    · exact absurd heq.symm
        (lt_burkillMirskyExtremalMatrix_of_sign_eq_true hn hpre hℓ₀ hsign).ne

/-- **Sharpness of Burkill–Mirsky (weak form)**: for every `q : ℕ` and `1 ≤ n`, the
`q × n ^ (2 ^ q)` extremal matrix `Matrix.burkillMirskyExtremalMatrix q n` admits no order embedding
`ι : Fin (n + 1) ↪o Fin (n ^ (2 ^ q))` making `(burkillMirskyExtremalMatrix q n).submatrix id ι`
weakly row-monotone. -/
theorem not_exists_isWeaklyRowMonotone_burkillMirskyExtremalMatrix {q n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ ι : Fin (n + 1) ↪o Fin (n ^ (2 ^ q)),
      ((burkillMirskyExtremalMatrix q n).submatrix id ι).IsWeaklyRowMonotone := by
  rintro ⟨ι, hι⟩
  classical
  let σ : Fin q → Bool := fun i ↦ decide (Monotone (burkillMirskyExtremalMatrix q n i ∘ ι))
  let ℓStar : Fin (2 ^ q) := (finSignVecEquiv q).symm σ
  have hℓStar : finSignVecEquiv q ℓStar = σ := (finSignVecEquiv q).apply_symm_apply σ
  let φ : Fin (n + 1) → Fin n := fun u ↦ ofLex (burkillMirskyLexOrderIso q n (ι u)) ℓStar
  have hφ_strict : StrictMono φ := by
    intro u w huw
    obtain ⟨ℓ₀, hpre, hℓ₀⟩ :
        Pi.Lex (· < ·) (· < ·)
          (ofLex (burkillMirskyLexOrderIso q n (ι u)))
          (ofLex (burkillMirskyLexOrderIso q n (ι w))) :=
      (burkillMirskyLexOrderIso q n).strictMono (ι.strictMono huw)
    have hsign_eq : finSignVecEquiv q ℓ₀ = σ := by
      ext i
      by_cases hmono : Monotone (burkillMirskyExtremalMatrix q n i ∘ ι)
      · have hσi : σ i = true := decide_eq_true hmono
        rw [hσi]
        cases hs : finSignVecEquiv q ℓ₀ i
        · exfalso
          exact not_lt_of_ge (hmono huw.le)
            (burkillMirskyExtremalMatrix_lt_of_sign_eq_false hn hpre hℓ₀ hs)
        · rfl
      · have hσi : σ i = false := decide_eq_false hmono
        have hanti : Antitone (burkillMirskyExtremalMatrix q n i ∘ ι) :=
          (hι i).resolve_left hmono
        rw [hσi]
        cases hs : finSignVecEquiv q ℓ₀ i
        · rfl
        · exfalso
          exact not_lt_of_ge (hanti huw.le)
            (lt_burkillMirskyExtremalMatrix_of_sign_eq_true hn hpre hℓ₀ hs)
    have hℓ_eq : ℓ₀ = ℓStar := (finSignVecEquiv q).injective (hsign_eq.trans hℓStar.symm)
    subst hℓ_eq
    exact hℓ₀
  have hcard := Fintype.card_le_of_injective φ hφ_strict.injective
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Sharpness of Burkill–Mirsky (strict form)**: for every `q : ℕ` and `1 ≤ n`, the
`q × n ^ (2 ^ q)` extremal matrix `Matrix.burkillMirskyExtremalMatrix q n` admits no order embedding
`ι : Fin (n + 1) ↪o Fin (n ^ (2 ^ q))` making `(burkillMirskyExtremalMatrix q n).submatrix id ι`
row-monotone. -/
theorem not_exists_isRowMonotone_burkillMirskyExtremalMatrix {q n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ ι : Fin (n + 1) ↪o Fin (n ^ (2 ^ q)),
      ((burkillMirskyExtremalMatrix q n).submatrix id ι).IsRowMonotone := by
  rintro ⟨ι, hι⟩
  exact not_exists_isWeaklyRowMonotone_burkillMirskyExtremalMatrix hn
    ⟨ι, hι.isWeaklyRowMonotone⟩

/-- Existential summary of **Burkill–Mirsky sharpness**: for every `q : ℕ` and every `k ≥ 2`, there
exists a `q × (k - 1) ^ (2 ^ q)` real matrix with strictly injective rows admitting no `q × k`
row-monotone (or weakly row-monotone) submatrix, showing that `(k - 1) ^ (2 ^ q) + 1 ≤ N` in
`Matrix.exists_isRowMonotone_submatrix_of_injective_of_le` is exact. -/
theorem exists_injective_not_isRowMonotone_submatrix_pow (q : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ M : Matrix (Fin q) (Fin ((k - 1) ^ (2 ^ q))) ℝ,
      (∀ i : Fin q, Function.Injective (M i)) ∧
        (¬ ∃ ι : Fin k ↪o Fin ((k - 1) ^ (2 ^ q)), (M.submatrix id ι).IsWeaklyRowMonotone) ∧
        (¬ ∃ ι : Fin k ↪o Fin ((k - 1) ^ (2 ^ q)), (M.submatrix id ι).IsRowMonotone) := by
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, k = n + 1 ∧ 1 ≤ n := ⟨k - 1, by omega, by omega⟩
  rcases hn_eq with ⟨rfl, hn⟩
  simpa only [Nat.add_sub_cancel] using
    ⟨burkillMirskyExtremalMatrix q n, injective_burkillMirskyExtremalMatrix hn,
      not_exists_isWeaklyRowMonotone_burkillMirskyExtremalMatrix (q := q) hn,
      not_exists_isRowMonotone_burkillMirskyExtremalMatrix (q := q) hn⟩

end ExtremalSharpness

section SeparationWitnesses

/-- Concrete `2 × 4` integer matrix with rows `(0, 1, 2, 3)` and `(3, 2, 1, 0)`: strictly
row-monotone (first row increasing, second row decreasing), yet neither row-increasing nor
row-decreasing. -/
def rowMonotoneWitnessPos : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of ![![(0 : ℤ), 1, 2, 3], ![3, 2, 1, 0]]

lemma rowMonotoneWitnessPos_def :
    rowMonotoneWitnessPos = Matrix.of ![![(0 : ℤ), 1, 2, 3], ![3, 2, 1, 0]] := rfl

@[simp, grind =]
lemma rowMonotoneWitnessPos_apply (i : Fin 2) (j : Fin 4) :
    rowMonotoneWitnessPos i j = (![![(0 : ℤ), 1, 2, 3], ![3, 2, 1, 0]] : Fin 2 → Fin 4 → ℤ) i j :=
  rfl

theorem isRowMonotone_rowMonotoneWitnessPos : rowMonotoneWitnessPos.IsRowMonotone := by
  intro i
  fin_cases i
  · left
    intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [rowMonotoneWitnessPos]
  · right
    intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [rowMonotoneWitnessPos]

theorem not_isRowIncreasing_rowMonotoneWitnessPos : ¬ rowMonotoneWitnessPos.IsRowIncreasing := by
  intro h
  have hlt := h 1 (show (0 : Fin 4) < 1 by decide)
  simp [rowMonotoneWitnessPos] at hlt

theorem not_isRowDecreasing_rowMonotoneWitnessPos : ¬ rowMonotoneWitnessPos.IsRowDecreasing := by
  intro h
  have hlt := h 0 (show (0 : Fin 4) < 1 by decide)
  simp [rowMonotoneWitnessPos] at hlt

theorem isRowIncreasing_negRows_rowMonotoneWitnessPos :
    (rowMonotoneWitnessPos.negRows (fun i : Fin 2 ↦ i = 1)).IsRowIncreasing := by
  intro i
  fin_cases i <;> intro j₁ j₂ hj <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp_all [rowMonotoneWitnessPos]

/-- Concrete `2 × 4` integer matrix with strictly injective rows `(1, 0, 3, 2)` and `(2, 0, 3, 1)`:
neither row-monotone nor weakly row-monotone, admitting a `2 × 2` row-monotone submatrix on columns
`{0, 2}` while admitting no `2 × 3` row-monotone submatrix. -/
def rowMonotoneWitnessNeg : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of ![![(1 : ℤ), 0, 3, 2], ![2, 0, 3, 1]]

lemma rowMonotoneWitnessNeg_def :
    rowMonotoneWitnessNeg = Matrix.of ![![(1 : ℤ), 0, 3, 2], ![2, 0, 3, 1]] := rfl

@[simp, grind =]
lemma rowMonotoneWitnessNeg_apply (i : Fin 2) (j : Fin 4) :
    rowMonotoneWitnessNeg i j = (![![(1 : ℤ), 0, 3, 2], ![2, 0, 3, 1]] : Fin 2 → Fin 4 → ℤ) i j :=
  rfl

theorem injective_rowMonotoneWitnessNeg (i : Fin 2) :
    Function.Injective (rowMonotoneWitnessNeg i) := by
  fin_cases i <;> intro j₁ j₂ heq <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp_all [rowMonotoneWitnessNeg]

theorem not_isWeaklyRowMonotone_rowMonotoneWitnessNeg :
    ¬ rowMonotoneWitnessNeg.IsWeaklyRowMonotone := by
  intro h
  rcases h 0 with hmono | hanti
  · have h01 := hmono (show (0 : Fin 4) ≤ 1 by decide)
    simp [rowMonotoneWitnessNeg] at h01
  · have h12 := hanti (show (1 : Fin 4) ≤ 2 by decide)
    simp [rowMonotoneWitnessNeg] at h12

theorem not_isRowMonotone_rowMonotoneWitnessNeg : ¬ rowMonotoneWitnessNeg.IsRowMonotone :=
  fun h ↦ not_isWeaklyRowMonotone_rowMonotoneWitnessNeg h.isWeaklyRowMonotone

theorem exists_isRowMonotone_two_submatrix_rowMonotoneWitnessNeg :
    ∃ ι : Fin 2 ↪o Fin 4, (rowMonotoneWitnessNeg.submatrix id ι).IsRowMonotone := by
  refine ⟨OrderEmbedding.ofStrictMono ![(0 : Fin 4), 2] ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i
    left
    fin_cases i <;> intro a b hab <;> fin_cases a <;> fin_cases b <;> revert hab <;> decide

theorem not_exists_isRowMonotone_three_submatrix_rowMonotoneWitnessNeg :
    ¬ ∃ ι : Fin 3 ↪o Fin 4, (rowMonotoneWitnessNeg.submatrix id ι).IsRowMonotone := by
  rintro ⟨ι, hι⟩
  have h01 : ι 0 < ι 1 := ι.strictMono (by decide)
  have h12 : ι 1 < ι 2 := ι.strictMono (by decide)
  rcases hι 0 with hmono | hanti
  · have ha := hmono (show (0 : Fin 3) < 1 by decide)
    have hb := hmono (show (1 : Fin 3) < 2 by decide)
    simp only [submatrix_apply, id_eq] at ha hb
    generalize ι 0 = u at h01 ha
    generalize ι 1 = v at h01 h12 ha hb
    generalize ι 2 = w at h12 hb
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      revert h01 h12 ha hb <;> decide
  · have ha := hanti (show (0 : Fin 3) < 1 by decide)
    have hb := hanti (show (1 : Fin 3) < 2 by decide)
    simp only [submatrix_apply, id_eq] at ha hb
    generalize ι 0 = u at h01 ha
    generalize ι 1 = v at h01 h12 ha hb
    generalize ι 2 = w at h12 hb
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      revert h01 h12 ha hb <;> decide

/-- Positive nontrivial witness for `Matrix.IsRowMonotone` on `[Nontrivial (Fin 2)]` and
`[Nontrivial (Fin 4)]`. -/
theorem exists_nontrivial_isRowMonotone :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ,
      M.IsRowMonotone ∧ ¬ M.IsRowIncreasing ∧ ¬ M.IsRowDecreasing :=
  ⟨rowMonotoneWitnessPos, isRowMonotone_rowMonotoneWitnessPos,
    not_isRowIncreasing_rowMonotoneWitnessPos, not_isRowDecreasing_rowMonotoneWitnessPos⟩

/-- Negative nontrivial witness for `Matrix.IsRowMonotone` with strictly injective rows. -/
theorem exists_nontrivial_not_isRowMonotone :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ,
      (∀ i : Fin 2, Function.Injective (M i)) ∧ ¬ M.IsRowMonotone :=
  ⟨rowMonotoneWitnessNeg, injective_rowMonotoneWitnessNeg,
    not_isRowMonotone_rowMonotoneWitnessNeg⟩

/-- Positive nontrivial witness for `Matrix.IsWeaklyRowMonotone`. -/
theorem exists_nontrivial_isWeaklyRowMonotone :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ, M.IsWeaklyRowMonotone :=
  ⟨rowMonotoneWitnessPos, isRowMonotone_rowMonotoneWitnessPos.isWeaklyRowMonotone⟩

/-- Negative nontrivial witness for `Matrix.IsWeaklyRowMonotone` with strictly injective rows. -/
theorem exists_nontrivial_not_isWeaklyRowMonotone :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ,
      (∀ i : Fin 2, Function.Injective (M i)) ∧ ¬ M.IsWeaklyRowMonotone :=
  ⟨rowMonotoneWitnessNeg, injective_rowMonotoneWitnessNeg,
    not_isWeaklyRowMonotone_rowMonotoneWitnessNeg⟩

/-- Positive nontrivial witness for `Matrix.IsRowIncreasing` (and `Matrix.IsWeaklyRowIncreasing`).
-/
theorem exists_nontrivial_isRowIncreasing :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ, M.IsRowIncreasing ∧ M.IsWeaklyRowIncreasing :=
  ⟨rowMonotoneWitnessPos.negRows (fun i : Fin 2 ↦ i = 1),
    isRowIncreasing_negRows_rowMonotoneWitnessPos,
    isRowIncreasing_negRows_rowMonotoneWitnessPos.isWeaklyRowIncreasing⟩

/-- Negative nontrivial witness for `Matrix.IsRowIncreasing` (and `Matrix.IsWeaklyRowIncreasing`).
-/
theorem exists_nontrivial_not_isRowIncreasing :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ, ¬ M.IsRowIncreasing ∧ ¬ M.IsWeaklyRowIncreasing :=
  ⟨rowMonotoneWitnessPos, not_isRowIncreasing_rowMonotoneWitnessPos, fun hw ↦
    not_isRowIncreasing_rowMonotoneWitnessPos fun i ↦
      (hw i).strictMono_of_injective (isRowMonotone_rowMonotoneWitnessPos.injective_row i)⟩

/-- Positive nontrivial witness for `Matrix.IsRowDecreasing` (and `Matrix.IsWeaklyRowDecreasing`).
-/
theorem exists_nontrivial_isRowDecreasing :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ, M.IsRowDecreasing ∧ M.IsWeaklyRowDecreasing := by
  have hdec : (rowMonotoneWitnessPos.negRows (fun i : Fin 2 ↦ i = 0)).IsRowDecreasing := by
    intro i
    fin_cases i <;> intro j₁ j₂ hj <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp_all [rowMonotoneWitnessPos]
  exact ⟨rowMonotoneWitnessPos.negRows (fun i : Fin 2 ↦ i = 0), hdec,
    hdec.isWeaklyRowDecreasing⟩

/-- Negative nontrivial witness for `Matrix.IsRowDecreasing` (and `Matrix.IsWeaklyRowDecreasing`).
-/
theorem exists_nontrivial_not_isRowDecreasing :
    ∃ M : Matrix (Fin 2) (Fin 4) ℤ, ¬ M.IsRowDecreasing ∧ ¬ M.IsWeaklyRowDecreasing :=
  ⟨rowMonotoneWitnessPos, not_isRowDecreasing_rowMonotoneWitnessPos, fun hw ↦
    not_isRowDecreasing_rowMonotoneWitnessPos fun i ↦
      (hw i).strictAnti_of_injective (isRowMonotone_rowMonotoneWitnessPos.injective_row i)⟩

end SeparationWitnesses

end Matrix
