module

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.Algebra.Field.ZMod

/-!
# Row Composition, Mann's Orthogonality Criterion, Clause Equivalences, and Subsquare Uniqueness

This module develops the row-by-row composition calculus for Latin squares on arbitrary (finite or
infinite) carriers, Henry B. Mann's composition characterization of orthogonality, functional
clause equivalences for row composition, and single-border / upper-left subsquare uniqueness:

1. **Row composition and row inversion (`LatinSquare.rowComp`, `LatinSquare.rowInv`)**:
   right-to-left row-by-row composition `(i, j) ↦ L₁ i (L₂ i j)` of two Latin squares, automatic
   bijectivity of every row (`rowComp_row_bijective`), column criteria for `IsLatinSquare`, and the
   `(1 2)`-parastrophe `L.rowInv = parastrophy (Equiv.swap 1 2) L` evaluating pointwise to left
   quasigroup division `L.ldiv` (`rowInv_apply`, `rowInv_rowInv`, `rowComp_rowInv_apply`).
2. **Mann's theorem and bundled inverse composition (`orthogonal_iff_isLatinSquare_rowComp_rowInv`,
   `orthogonal_iff_isLatinSquare_rowComp_ldiv`, `LatinSquare.composeInv`)**: two Latin squares
   `L₁, L₂` on an arbitrary carrier `α` are orthogonal if and only if `rowComp L₁ L₂.rowInv`
   (equivalently `(i, j) ↦ L₁ i (L₂.ldiv i j)`) is a Latin square on `α`, yielding the bundled
   composition square `composeInv h : LatinSquare α` satisfying `composeInv h i (L₂ i j) = L₁ i j`,
   `(composeInv h).ldiv i (L₁ i j) = L₂ i j`, and `(composeInv h).rowInv = composeInv h.symm`.
3. **Functional and implication clause equivalences (`forall_rowComp_eq_iff_imp`,
   `imp_of_forall_rowComp_eq_left`, `imp_of_forall_rowComp_eq_right`,
   `forall_rowComp_eq_iff_imp_left`, `forall_rowComp_eq_iff_imp_right`)**: equivalence between the
   row-composition identity `∀ i j, Z i (L₂ i j) = L₁ i j` for three Latin squares `L₁, L₂, Z` and
   each of the three 3-literal implication families over `(i, j, k, l)`.
4. **Deleted-border and upper-left `(n - 1) × (n - 1)` uniqueness (`isLatinSquare_eq_of_eqOn_ne`,
   `eq_of_eqOn_ne`, `isLatinSquare_eq_of_eqOn_upperLeft`, `eq_of_eqOn_upperLeft`)**: two Latin
   squares agreeing outside a single row `r₀` and a single column `c₀` are identical; in
   particular, any Latin square on `Fin (n + 1)` is uniquely determined by its upper-left `n × n`
   subarray (`i.val < n`, `j.val < n`).
5. **Non-vacuity and sharpness witnesses (`isLatinSquare_rowComp_rowInv_linearField_zmodThree`,
   `not_isLatinSquare_rowComp_rowInv_add_zmodThree`,
   `exists_isLatinSquare_rowComp_rowInv_and_not_zmodThree`,
   `exists_ne_eqOn_upperLeft_erase_corner_finFour`)**: explicit positive and negative composition
   witnesses on `ZMod 3` and sharpness of the full `n × n` upper-left region on `Fin 4` when a
   single corner cell is omitted.

## Main declarations

- `LatinSquare.rowComp`, `LatinSquare.rowComp_def`, `LatinSquare.rowComp_apply`,
  `LatinSquare.rowComp_row_bijective`, `LatinSquare.isLatinSquare_rowComp_iff_col_bijective`:
  right-to-left row composition of Latin squares and row/column criteria.
- `LatinSquare.rowInv`, `LatinSquare.rowInv_def`, `LatinSquare.rowInv_apply`,
  `LatinSquare.ldiv_rowInv`, `LatinSquare.rowInv_rowInv`, `LatinSquare.rowComp_rowInv_apply`,
  `LatinSquare.rowComp_rowInv_self`, `LatinSquare.rowInv_rowComp_self`: row-inverse `(1 2)`
  parastrophe, involution laws, and cancellation with `rowComp`.
- `LatinSquare.orthogonal_iff_isLatinSquare_rowComp_ldiv`,
  `LatinSquare.orthogonal_iff_isLatinSquare_rowComp_rowInv`,
  `LatinSquare.isLatinSquare_rowComp_iff_orthogonal_rowInv`, `LatinSquare.composeInv`,
  `LatinSquare.composeInv_apply`, `LatinSquare.composeInv_apply_right`,
  `LatinSquare.ldiv_composeInv_apply_left`, `LatinSquare.rowInv_composeInv`,
  `LatinSquare.orthogonal_iff_exists_latinSquare_rowComp_eq`: Mann's theorem on arbitrary carriers
  and the bundled composition square `composeInv`.
- `LatinSquare.forall_rowComp_eq_iff_imp`, `LatinSquare.imp_of_forall_rowComp_eq_left`,
  `LatinSquare.imp_of_forall_rowComp_eq_right`, `LatinSquare.forall_rowComp_eq_iff_imp_left`,
  `LatinSquare.forall_rowComp_eq_iff_imp_right`: implication-clause equivalences for row
  composition of Latin squares.
- `LatinSquare.isLatinSquare_eq_of_eqOn_ne`, `LatinSquare.eq_of_eqOn_ne`,
  `LatinSquare.isLatinSquare_eq_of_eqOn_upperLeft`, `LatinSquare.eq_of_eqOn_upperLeft`: uniqueness
  from complement of one row and one column and from the upper-left subsquare on `Fin (n + 1)`.
- `LatinSquare.not_isLatinSquare_rowComp_rowInv_self`,
  `LatinSquare.isLatinSquare_rowComp_rowInv_linearField_zmodThree`,
  `LatinSquare.not_isLatinSquare_rowComp_rowInv_add_zmodThree`,
  `LatinSquare.exists_isLatinSquare_rowComp_rowInv_and_not_zmodThree`,
  `LatinSquare.exists_ne_eqOn_upperLeft_erase_corner_finFour`: positive, negative, and sharpness
  witnesses.

## References

* Curtis Bright, Amadou Keita, Brett Stevens, *Orthogonal Latin Squares of Order Ten with Two
  Relations: A SAT Investigation*, arXiv:2509.09633 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LatinSquare

/-! ### Row-by-row composition and `(1 2)`-parastrophe row inversion -/

section RowCompAndInv

variable {α : Type*}

/-- Right-to-left row-by-row composition `(i, j) ↦ L₁ i (L₂ i j)` of two Latin squares `L₁, L₂`
on `α`, applying the `i`-th row permutation of `L₁` after the `i`-th row permutation of `L₂`. -/
def rowComp (L₁ L₂ : LatinSquare α) : α → α → α :=
  fun i j ↦ L₁ i (L₂ i j)

/-- Definitional unfolding of `LatinSquare.rowComp`. -/
lemma rowComp_def (L₁ L₂ : LatinSquare α) :
    rowComp L₁ L₂ = fun i j ↦ L₁ i (L₂ i j) := rfl

/-- Evaluating `rowComp L₁ L₂` at `(i, j)` returns `L₁ i (L₂ i j)`. -/
@[simp, grind =]
lemma rowComp_apply (L₁ L₂ : LatinSquare α) (i j : α) :
    rowComp L₁ L₂ i j = L₁ i (L₂ i j) := rfl

/-- Every row `j ↦ rowComp L₁ L₂ i j` of the row composition of two Latin squares is bijective. -/
theorem rowComp_row_bijective (L₁ L₂ : LatinSquare α) (i : α) :
    Function.Bijective (rowComp L₁ L₂ i) :=
  (L₁.row_bijective i).comp (L₂.row_bijective i)

/-- Every row of `rowComp L₁ L₂` is injective. -/
theorem rowComp_row_injective (L₁ L₂ : LatinSquare α) (i : α) :
    Function.Injective (rowComp L₁ L₂ i) :=
  (rowComp_row_bijective L₁ L₂ i).injective

/-- Every row of `rowComp L₁ L₂` is surjective. -/
theorem rowComp_row_surjective (L₁ L₂ : LatinSquare α) (i : α) :
    Function.Surjective (rowComp L₁ L₂ i) :=
  (rowComp_row_bijective L₁ L₂ i).surjective

/-- Because every row of `rowComp L₁ L₂` is automatically bijective, `rowComp L₁ L₂` is a Latin
square if and only if every column `i ↦ rowComp L₁ L₂ i j` is bijective. -/
theorem isLatinSquare_rowComp_iff_col_bijective {L₁ L₂ : LatinSquare α} :
    IsLatinSquare (rowComp L₁ L₂) ↔ ∀ j, Function.Bijective (fun i ↦ rowComp L₁ L₂ i j) :=
  ⟨fun h ↦ h.2, fun hcol ↦ ⟨rowComp_row_bijective L₁ L₂, hcol⟩⟩

/-- On a finite carrier `α`, `rowComp L₁ L₂` is a Latin square if and only if every column is
injective. -/
theorem isLatinSquare_rowComp_iff_col_injective [Finite α] {L₁ L₂ : LatinSquare α} :
    IsLatinSquare (rowComp L₁ L₂) ↔ ∀ j, Function.Injective (fun i ↦ rowComp L₁ L₂ i j) := by
  rw [isLatinSquare_rowComp_iff_col_bijective]
  simp_rw [Finite.injective_iff_bijective]

/-- On a finite carrier `α`, `rowComp L₁ L₂` is a Latin square if and only if every column is
surjective. -/
theorem isLatinSquare_rowComp_iff_col_surjective [Finite α] {L₁ L₂ : LatinSquare α} :
    IsLatinSquare (rowComp L₁ L₂) ↔ ∀ j, Function.Surjective (fun i ↦ rowComp L₁ L₂ i j) := by
  rw [isLatinSquare_rowComp_iff_col_bijective]
  simp_rw [Finite.surjective_iff_bijective]

/-- Row-inverse (or `(1 2)`-parastrophe) of a Latin square `L`, obtained via the coordinate
transposition `Equiv.swap 1 2 : Equiv.Perm (Fin 3)` exchanging column and symbol coordinates. -/
noncomputable def rowInv (L : LatinSquare α) : LatinSquare α :=
  parastrophy (Equiv.swap 1 2) L

/-- Definitional unfolding of `LatinSquare.rowInv`. -/
lemma rowInv_def (L : LatinSquare α) :
    L.rowInv = parastrophy (Equiv.swap 1 2) L := rfl

/-- Evaluating `L.rowInv` at `(i, j)` returns the left quasigroup division `L.ldiv i j`. -/
@[simp, grind =]
theorem rowInv_apply (L : LatinSquare α) (i j : α) :
    L.rowInv i j = L.ldiv i j :=
  parastrophy_swap_one_two_apply L i j

/-- Entry characterization of `L.rowInv`: `L.rowInv i j = k` holds if and only if `L i k = j`. -/
theorem rowInv_eq_iff {L : LatinSquare α} {i j k : α} :
    L.rowInv i j = k ↔ L i k = j := by
  rw [rowInv_apply, ldiv_eq_iff]

/-- Left quasigroup division in `L.rowInv` recovers the original table `L`. -/
@[simp, grind =]
theorem ldiv_rowInv (L : LatinSquare α) (i j : α) :
    L.rowInv.ldiv i j = L i j := by
  rw [ldiv_eq_iff, rowInv_apply, ldiv_apply]

/-- The `i`-th row permutation of `L.rowInv` is the inverse `(L.rowEquiv i).symm` of the `i`-th
row permutation of `L`. -/
@[simp]
theorem rowEquiv_rowInv (L : LatinSquare α) (i : α) :
    L.rowInv.rowEquiv i = (L.rowEquiv i).symm := by
  ext j
  exact rowInv_apply L i j

/-- Applying `rowInv` twice recovers the original Latin square `L`. -/
@[simp]
theorem rowInv_rowInv (L : LatinSquare α) :
    L.rowInv.rowInv = L := by
  ext i j
  rw [rowInv_apply, ldiv_rowInv]

/-- Row inversion `LatinSquare.rowInv` is an involution on `LatinSquare α`. -/
theorem rowInv_involutive : Function.Involutive (rowInv (α := α)) :=
  rowInv_rowInv

/-- Row inversion `LatinSquare.rowInv` is a bijection on `LatinSquare α`. -/
theorem rowInv_bijective : Function.Bijective (rowInv (α := α)) :=
  rowInv_involutive.bijective

/-- Row inversion `LatinSquare.rowInv` is injective on `LatinSquare α`. -/
theorem rowInv_injective : Function.Injective (rowInv (α := α)) :=
  rowInv_involutive.injective

/-- Two Latin squares have equal row inverses if and only if they are equal. -/
@[simp]
theorem rowInv_inj {L₁ L₂ : LatinSquare α} :
    L₁.rowInv = L₂.rowInv ↔ L₁ = L₂ :=
  rowInv_injective.eq_iff

/-- Evaluating `rowComp L₁ L₂.rowInv` at `(i, j)` returns `L₁ i (L₂.ldiv i j)`. -/
theorem rowComp_rowInv_apply (L₁ L₂ : LatinSquare α) (i j : α) :
    rowComp L₁ L₂.rowInv i j = L₁ i (L₂.ldiv i j) := by
  rw [rowComp_apply, rowInv_apply]

/-- Right-inverse cancellation: composing any Latin square `L` on the right with `L.rowInv` yields
the column projection `(i, j) ↦ j`. -/
theorem rowComp_rowInv_self (L : LatinSquare α) (i j : α) :
    rowComp L L.rowInv i j = j := by
  rw [rowComp_rowInv_apply, apply_ldiv]

/-- Left-inverse cancellation: composing `L.rowInv` on the right with `L` yields `(i, j) ↦ j`. -/
theorem rowInv_rowComp_self (L : LatinSquare α) (i j : α) :
    rowComp L.rowInv L i j = j := by
  rw [rowComp_apply, rowInv_apply, ldiv_apply]

/-- Evaluating `rowComp L₁ L₂.rowInv` at `(i, L₂ i j)` recovers `L₁ i j`. -/
theorem rowComp_rowInv_apply_right (L₁ L₂ : LatinSquare α) (i j : α) :
    rowComp L₁ L₂.rowInv i (L₂ i j) = L₁ i j := by
  rw [rowComp_rowInv_apply, ldiv_apply]

/-- Relational characterization of `rowComp L₁ L₂.rowInv`: entry `(i, l)` equals `k` if and only if
some column `j` has `L₁ i j = k` and `L₂ i j = l`. -/
theorem rowComp_rowInv_eq_iff_exists {L₁ L₂ : LatinSquare α} {i l k : α} :
    rowComp L₁ L₂.rowInv i l = k ↔ ∃ j, L₁ i j = k ∧ L₂ i j = l := by
  rw [rowComp_rowInv_apply]
  refine ⟨fun hk ↦ ⟨L₂.ldiv i l, hk, L₂.apply_ldiv i l⟩, ?_⟩
  rintro ⟨j, rfl, rfl⟩
  rw [L₂.ldiv_apply]

end RowCompAndInv

/-! ### Mann's theorem and bundled inverse composition `composeInv` -/

section MannAndComposeInv

variable {α : Type*}

/-- Mann's composition criterion (left-division form): two Latin squares `L₁, L₂` on an arbitrary
carrier `α` are orthogonal if and only if `(i, j) ↦ L₁ i (L₂.ldiv i j)` is a Latin square on `α`.
-/
theorem orthogonal_iff_isLatinSquare_rowComp_ldiv {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ IsLatinSquare (fun i j ↦ L₁ i (L₂.ldiv i j)) := by
  refine ⟨fun h ↦ ⟨fun i ↦ (L₁.row_bijective i).comp (L₂.ldiv_bijective i),
    fun b ↦ (h.isTransversal_ldiv b).2⟩, fun hM ↦ ?_⟩
  rw [orthogonal_iff, Function.bijective_iff_existsUnique]
  rintro ⟨a, b⟩
  obtain ⟨i, hi, huniq⟩ := (hM.2 b).existsUnique a
  refine ⟨(i, L₂.ldiv i b), Prod.ext hi (L₂.apply_ldiv i b), ?_⟩
  rintro ⟨i', j'⟩ hpair
  obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
  have hj' : L₂.ldiv i' b = j' := L₂.ldiv_eq_iff.mpr h2
  have hi' : i' = i := huniq i' (by dsimp only; rwa [hj'])
  exact Prod.ext hi' (hi' ▸ hj'.symm)

/-- Mann's theorem: two Latin squares `L₁, L₂` on an arbitrary carrier `α` are orthogonal if and
only if the row composition `rowComp L₁ L₂.rowInv` with the row inverse of `L₂` is a Latin square
on `α`. -/
theorem orthogonal_iff_isLatinSquare_rowComp_rowInv {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ IsLatinSquare (rowComp L₁ L₂.rowInv) := by
  have heq : rowComp L₁ L₂.rowInv = fun i j ↦ L₁ i (L₂.ldiv i j) := by
    ext i j
    exact rowComp_rowInv_apply L₁ L₂ i j
  rw [heq]
  exact orthogonal_iff_isLatinSquare_rowComp_ldiv

/-- Dual form of Mann's theorem: `rowComp L₁ L₂` is a Latin square on `α` if and only if `L₁` is
orthogonal to `L₂.rowInv`. -/
theorem isLatinSquare_rowComp_iff_orthogonal_rowInv {L₁ L₂ : LatinSquare α} :
    IsLatinSquare (rowComp L₁ L₂) ↔ L₁.Orthogonal L₂.rowInv := by
  rw [orthogonal_iff_isLatinSquare_rowComp_rowInv, rowInv_rowInv]

/-- Column-bijectivity form of Mann's theorem: `L₁` and `L₂` are orthogonal if and only if every
column `i ↦ rowComp L₁ L₂.rowInv i j` is bijective on `α`. -/
theorem orthogonal_iff_col_bijective_rowComp_rowInv {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ ∀ j, Function.Bijective (fun i ↦ rowComp L₁ L₂.rowInv i j) :=
  orthogonal_iff_isLatinSquare_rowComp_rowInv.trans isLatinSquare_rowComp_iff_col_bijective

/-- Bundled Latin square `L₁ ∘_row L₂⁻¹` constructed from an orthogonal pair `(L₁, L₂)` via
Mann's theorem, sending `(i, j)` to `L₁ i (L₂.ldiv i j)`. -/
noncomputable def composeInv {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) : LatinSquare α where
  toFun i j := L₁ i (L₂.ldiv i j)
  row_bijective := by exact (orthogonal_iff_isLatinSquare_rowComp_ldiv.mp h).1
  col_bijective := by exact (orthogonal_iff_isLatinSquare_rowComp_ldiv.mp h).2

/-- Definitional unfolding of `LatinSquare.composeInv`. -/
lemma composeInv_def {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) :
    composeInv h =
      ⟨fun i j ↦ L₁ i (L₂.ldiv i j),
        (orthogonal_iff_isLatinSquare_rowComp_ldiv.mp h).1,
        (orthogonal_iff_isLatinSquare_rowComp_ldiv.mp h).2⟩ := rfl

/-- Evaluating `composeInv h` at `(i, j)` returns `L₁ i (L₂.ldiv i j)`. -/
@[simp, grind =]
lemma composeInv_apply {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) (i j : α) :
    composeInv h i j = L₁ i (L₂.ldiv i j) := rfl

/-- The underlying binary table of `composeInv h` agrees with `rowComp L₁ L₂.rowInv`. -/
theorem coe_composeInv {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) :
    (composeInv h : α → α → α) = rowComp L₁ L₂.rowInv := by
  ext i j
  exact (rowComp_rowInv_apply L₁ L₂ i j).symm

/-- Composing `composeInv h` on the right with `L₂` recovers `L₁` row by row:
`composeInv h i (L₂ i j) = L₁ i j`. -/
theorem composeInv_apply_right {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) (i j : α) :
    composeInv h i (L₂ i j) = L₁ i j := by
  rw [composeInv_apply, L₂.ldiv_apply]

/-- Left quasigroup division in `composeInv h` evaluated at `(i, L₁ i j)` recovers `L₂ i j`. -/
@[simp, grind =]
theorem ldiv_composeInv_apply_left {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) (i j : α) :
    (composeInv h).ldiv i (L₁ i j) = L₂ i j :=
  (composeInv h).ldiv_eq_iff.mpr (composeInv_apply_right h i j)

/-- Taking the row inverse of `composeInv h` swaps the orthogonal pair `(L₁, L₂)` to
`composeInv h.symm`. -/
@[simp]
theorem rowInv_composeInv {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) :
    (composeInv h).rowInv = composeInv h.symm := by
  ext i k
  simpa using ldiv_composeInv_apply_left h i (L₁.ldiv i k)

/-- A Latin square `Z` satisfies `∀ i j, Z i (L₂ i j) = L₁ i j` if and only if `Z = composeInv h`.
-/
theorem eq_composeInv_iff_forall_rowComp_eq {L₁ L₂ Z : LatinSquare α} (h : L₁.Orthogonal L₂) :
    Z = composeInv h ↔ ∀ i j, Z i (L₂ i j) = L₁ i j := by
  refine ⟨fun hZ i j ↦ hZ ▸ composeInv_apply_right h i j, fun hZ ↦ ?_⟩
  ext i l
  rw [composeInv_apply, ← hZ i (L₂.ldiv i l), L₂.apply_ldiv]

/-- Existential row-factorization form of Mann's theorem: `L₁` and `L₂` are orthogonal if and only
if there exists a Latin square `Z` satisfying `∀ i j, Z i (L₂ i j) = L₁ i j`. -/
theorem orthogonal_iff_exists_latinSquare_rowComp_eq {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ ∃ Z : LatinSquare α, ∀ i j, Z i (L₂ i j) = L₁ i j := by
  refine ⟨fun h ↦ ⟨composeInv h, composeInv_apply_right h⟩, ?_⟩
  rintro ⟨Z, hZ⟩
  rw [orthogonal_iff_isLatinSquare_rowComp_ldiv]
  have heq : (fun i l ↦ L₁ i (L₂.ldiv i l)) = Z := by
    ext i l
    rw [← hZ i (L₂.ldiv i l), L₂.apply_ldiv]
  exact heq ▸ Z.isLatinSquare

end MannAndComposeInv

/-! ### Implication-clause equivalences for row composition -/

section ClauseEquivalences

variable {α : Type*}

/-- Equivalence between the functional row-composition identity `∀ i j, Z i (L₂ i j) = L₁ i j` and
the forward 3-literal implication clauses `L₁ i j = k → L₂ i j = l → Z i l = k`. -/
theorem forall_rowComp_eq_iff_imp {L₁ L₂ Z : LatinSquare α} :
    (∀ i j, Z i (L₂ i j) = L₁ i j) ↔
      ∀ i j k l, L₁ i j = k → L₂ i j = l → Z i l = k := by
  refine ⟨?_, fun h i j ↦ h i j (L₁ i j) (L₂ i j) rfl rfl⟩
  rintro h i j _ _ rfl rfl
  exact h i j

/-- From the forward row-composition clauses `L₁ i j = k → L₂ i j = l → Z i l = k`, deduce the
left-factor propagation clauses `Z i l = k → L₂ i j = l → L₁ i j = k`. -/
theorem imp_of_forall_rowComp_eq_left {L₁ L₂ Z : LatinSquare α}
    (h : ∀ i j k l, L₁ i j = k → L₂ i j = l → Z i l = k) :
    ∀ i j k l, Z i l = k → L₂ i j = l → L₁ i j = k := by
  rintro i j _ _ rfl rfl
  exact (h i j (L₁ i j) (L₂ i j) rfl rfl).symm

/-- From the forward row-composition clauses `L₁ i j = k → L₂ i j = l → Z i l = k`, deduce the
right-factor propagation clauses `Z i l = k → L₁ i j = k → L₂ i j = l` via row injectivity of `Z`.
-/
theorem imp_of_forall_rowComp_eq_right {L₁ L₂ Z : LatinSquare α}
    (h : ∀ i j k l, L₁ i j = k → L₂ i j = l → Z i l = k) :
    ∀ i j k l, Z i l = k → L₁ i j = k → L₂ i j = l := by
  rintro i j _ l rfl h₁
  exact Z.row_injective i (h i j (Z i l) (L₂ i j) h₁ rfl)

/-- Full equivalence between `∀ i j, Z i (L₂ i j) = L₁ i j` and the left-factor propagation
clauses `Z i l = k → L₂ i j = l → L₁ i j = k`. -/
theorem forall_rowComp_eq_iff_imp_left {L₁ L₂ Z : LatinSquare α} :
    (∀ i j, Z i (L₂ i j) = L₁ i j) ↔
      ∀ i j k l, Z i l = k → L₂ i j = l → L₁ i j = k :=
  ⟨fun h ↦ imp_of_forall_rowComp_eq_left (forall_rowComp_eq_iff_imp.mp h),
    fun h i j ↦ (h i j (Z i (L₂ i j)) (L₂ i j) rfl rfl).symm⟩

/-- Full equivalence between `∀ i j, Z i (L₂ i j) = L₁ i j` and the right-factor propagation
clauses `Z i l = k → L₁ i j = k → L₂ i j = l` (using both row injectivity and row surjectivity of
`Z`). -/
theorem forall_rowComp_eq_iff_imp_right {L₁ L₂ Z : LatinSquare α} :
    (∀ i j, Z i (L₂ i j) = L₁ i j) ↔
      ∀ i j k l, Z i l = k → L₁ i j = k → L₂ i j = l := by
  refine ⟨fun h ↦ imp_of_forall_rowComp_eq_right (forall_rowComp_eq_iff_imp.mp h), fun h i j ↦ ?_⟩
  obtain ⟨l, hl⟩ := Z.row_surjective i (L₁ i j)
  rw [h i j (L₁ i j) l hl rfl, hl]

end ClauseEquivalences

/-! ### Deleted-border and upper-left `(n - 1) × (n - 1)` subsquare uniqueness -/

section UpperLeftUniqueness

private theorem eq_of_injective_of_surjective_of_eqOn_ne {α β : Type*} {f g : α → β}
    (hf : Function.Injective f) (hg : Function.Surjective g) (a₀ : α)
    (h : ∀ x, x ≠ a₀ → f x = g x) : f = g := by
  ext x
  by_cases hx : x = a₀
  · subst hx
    obtain ⟨y, hy⟩ := hg (f x)
    by_cases hyx : y = x
    · exact (hyx ▸ hy).symm
    · exact (hyx (hf ((h y hyx).trans hy))).elim
  · exact h x hx

/-- Unbundled deleted-border uniqueness: on an arbitrary carrier `α`, if two Latin squares
`L₁, L₂ : α → α → α` agree at every cell `(i, j)` with `i ≠ r₀` and `j ≠ c₀`, then `L₁ = L₂`. -/
theorem isLatinSquare_eq_of_eqOn_ne {α : Type*} {L₁ L₂ : α → α → α}
    (hL₁ : IsLatinSquare L₁) (hL₂ : IsLatinSquare L₂) {r₀ c₀ : α}
    (h : ∀ i j, i ≠ r₀ → j ≠ c₀ → L₁ i j = L₂ i j) : L₁ = L₂ := by
  have hrow_ne : ∀ i, i ≠ r₀ → ∀ j, L₁ i j = L₂ i j := fun i hi ↦
    congrFun (eq_of_injective_of_surjective_of_eqOn_ne (hL₁.1 i).injective (hL₂.1 i).surjective
      c₀ (fun j hj ↦ h i j hi hj))
  ext i j
  exact congrFun (eq_of_injective_of_surjective_of_eqOn_ne (hL₁.2 j).injective
    (hL₂.2 j).surjective r₀ (fun i' hi' ↦ hrow_ne i' hi' j)) i

/-- Bundled deleted-border uniqueness: on an arbitrary carrier `α`, if two bundled Latin squares
`L₁, L₂ : LatinSquare α` agree at every cell `(i, j)` with `i ≠ r₀` and `j ≠ c₀`, then `L₁ = L₂`.
-/
theorem eq_of_eqOn_ne {α : Type*} {L₁ L₂ : LatinSquare α} {r₀ c₀ : α}
    (h : ∀ i j, i ≠ r₀ → j ≠ c₀ → L₁ i j = L₂ i j) : L₁ = L₂ := by
  ext i j
  exact congrFun (congrFun (isLatinSquare_eq_of_eqOn_ne L₁.isLatinSquare L₂.isLatinSquare h) i) j

/-- Unbundled upper-left `n × n` uniqueness on `Fin (n + 1)`: if two Latin squares `L₁, L₂` on
`Fin (n + 1)` agree on every cell `(i, j)` with `i.val < n` and `j.val < n`, then `L₁ = L₂`. -/
theorem isLatinSquare_eq_of_eqOn_upperLeft {n : ℕ}
    {L₁ L₂ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)}
    (hL₁ : IsLatinSquare L₁) (hL₂ : IsLatinSquare L₂)
    (h : ∀ i j : Fin (n + 1), i.val < n → j.val < n → L₁ i j = L₂ i j) : L₁ = L₂ := by
  refine isLatinSquare_eq_of_eqOn_ne hL₁ hL₂ (r₀ := Fin.last n) (c₀ := Fin.last n)
    fun i j hi hj ↦ h i j ?_ ?_
  · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (Fin.val_ne_of_ne hi)
  · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hj)

/-- Bundled upper-left `n × n` uniqueness on `Fin (n + 1)`: if two Latin squares `L₁, L₂` on
`Fin (n + 1)` agree on every cell `(i, j)` with `i.val < n` and `j.val < n`, then `L₁ = L₂`. -/
theorem eq_of_eqOn_upperLeft {n : ℕ} {L₁ L₂ : LatinSquare (Fin (n + 1))}
    (h : ∀ i j : Fin (n + 1), i.val < n → j.val < n → L₁ i j = L₂ i j) : L₁ = L₂ :=
  LatinSquare.ext fun i j ↦
    congrFun (congrFun (isLatinSquare_eq_of_eqOn_upperLeft L₁.isLatinSquare L₂.isLatinSquare h) i) j

end UpperLeftUniqueness

/-! ### Non-vacuity and sharpness witnesses on `ZMod 3` and `Fin 4` -/

section Witnesses

/-- On any nontrivial carrier `α`, composing a Latin square `L` with its own row inverse
`L.rowInv` never produces a Latin square, because every column `(i ↦ j)` is constant. -/
theorem not_isLatinSquare_rowComp_rowInv_self {α : Type*} [Nontrivial α] (L : LatinSquare α) :
    ¬ IsLatinSquare (rowComp L L.rowInv) := by
  intro h
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne α
  have hcol : rowComp L L.rowInv i₁ i₁ = rowComp L L.rowInv i₂ i₁ := by
    rw [rowComp_rowInv_self, rowComp_rowInv_self]
  exact hi ((h.2 i₁).injective hcol)

/-- Concrete positive witness on `ZMod 3`: for the distinct nonzero slopes `1` and `2` in
`(ZMod 3)ˣ`, `rowComp (linearField 1) (linearField 2).rowInv` is a Latin square on `ZMod 3`. -/
theorem isLatinSquare_rowComp_rowInv_linearField_zmodThree :
    IsLatinSquare (rowComp (linearField (Units.mk0 (1 : ZMod 3) (by decide)))
      (linearField (Units.mk0 (2 : ZMod 3) (by decide))).rowInv) := by
  have h12 : Units.mk0 (1 : ZMod 3) (by decide) ≠ Units.mk0 (2 : ZMod 3) (by decide) := by
    intro h
    have hv : (1 : ZMod 3) = 2 := congrArg Units.val h
    revert hv
    decide
  exact orthogonal_iff_isLatinSquare_rowComp_rowInv.mp (orthogonal_linearField h12)

/-- Concrete negative witness on `ZMod 3`: composing `LatinSquare.add (ZMod 3)` with its own row
inverse does not yield a Latin square (every entry in column `0` equals `0`). -/
theorem not_isLatinSquare_rowComp_rowInv_add_zmodThree :
    ¬ IsLatinSquare (rowComp (LatinSquare.add (ZMod 3)) (LatinSquare.add (ZMod 3)).rowInv) :=
  not_isLatinSquare_rowComp_rowInv_self (LatinSquare.add (ZMod 3))

/-- Positive and negative witnesses on `ZMod 3` for `IsLatinSquare (rowComp L₁ L₂.rowInv)`. -/
theorem exists_isLatinSquare_rowComp_rowInv_and_not_zmodThree :
    (∃ L₁ L₂ : LatinSquare (ZMod 3), IsLatinSquare (rowComp L₁ L₂.rowInv)) ∧
      ∃ L₁ L₂ : LatinSquare (ZMod 3), ¬ IsLatinSquare (rowComp L₁ L₂.rowInv) :=
  ⟨⟨linearField (Units.mk0 (1 : ZMod 3) (by decide)),
      linearField (Units.mk0 (2 : ZMod 3) (by decide)),
      isLatinSquare_rowComp_rowInv_linearField_zmodThree⟩,
    ⟨LatinSquare.add (ZMod 3), LatinSquare.add (ZMod 3),
      not_isLatinSquare_rowComp_rowInv_add_zmodThree⟩⟩

/-- Sharpness of upper-left `n × n` uniqueness (`eq_of_eqOn_upperLeft`) at `n = 3` (`Fin 4`):
omitting the single corner cell `(2, 2)` from the `3 × 3` upper-left subsquare allows two distinct
Latin squares on `Fin 4` (differing by switching the bottom-right `2 × 2` intercalate) to agree on
all `8` remaining upper-left cells. -/
theorem exists_ne_eqOn_upperLeft_erase_corner_finFour :
    ∃ L₁ L₂ : LatinSquare (Fin 4),
      L₁ ≠ L₂ ∧ ∀ i j : Fin 4, i.val < 3 → j.val < 3 → (i, j) ≠ (2, 2) → L₁ i j = L₂ i j := by
  let f₁ : Fin 4 → Fin 4 → Fin 4 :=
    ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
  let f₂ : Fin 4 → Fin 4 → Fin 4 :=
    ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]]
  have hf₁ : IsLatinRectangle f₁ := by
    change (∀ i j₁ j₂ : Fin 4, f₁ i j₁ = f₁ i j₂ → j₁ = j₂) ∧
      ∀ a i₁ i₂ : Fin 4, f₁ i₁ a = f₁ i₂ a → i₁ = i₂
    dsimp only [f₁]
    decide
  have hf₂ : IsLatinRectangle f₂ := by
    change (∀ i j₁ j₂ : Fin 4, f₂ i j₁ = f₂ i j₂ → j₁ = j₂) ∧
      ∀ a i₁ i₂ : Fin 4, f₂ i₁ a = f₂ i₂ a → i₁ = i₂
    dsimp only [f₂]
    decide
  refine ⟨ofIsLatinRectangle hf₁, ofIsLatinRectangle hf₂, fun h ↦ ?_, ?_⟩
  · have h22 : f₁ 2 2 = f₂ 2 2 := congrFun (congrFun (congrArg LatinSquare.toFun h) 2) 2
    dsimp only [f₁, f₂] at h22
    revert h22
    decide
  · change ∀ i j : Fin 4, i.val < 3 → j.val < 3 → (i, j) ≠ (2, 2) → f₁ i j = f₂ i j
    dsimp only [f₁, f₂]
    decide

end Witnesses

end LatinSquare
