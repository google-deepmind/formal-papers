module

public import PaperLib.Combinatorics.Plactic.ColumnInsertion
public import PaperLib.Combinatorics.Young.KnuthEquivalence

/-!
# Tableau Readings and Knuth's Equivalence Theorem

This module defines the French row reading (`List.rowReading`) and column reading
(`List.colReading`) of a tableau represented as a list of rows (`List.IsTableauRows`) directly in
terms of the canonical `Plactic.rowReadingWord`, `Plactic.colReadingWord`, and
`Plactic.transposeTableau`, and delegates tableau recovery and **Knuth's theorem**
(`FreeMonoid.knuthCon α u v ↔ (robinsonSchensted u.toList).1 = (robinsonSchensted v.toList).1`) to
`PaperLib.Combinatorics.Plactic.Knuth` and `PaperLib.Combinatorics.Plactic.ColumnInsertion`.

## Main declarations

* `List.rowReading`, `List.rowReading_def`, `List.colAt`, `List.colAt_def`, `List.colReading`,
  `List.colReading_def`: French row reading (rows read top-to-bottom, left-to-right) and column
  reading (columns read left-to-right, top-to-bottom).
* `List.IsTableauRows.rowInsertWord_rowReading`, `List.IsTableauRows.robinsonSchensted_rowReading`,
  `List.IsTableauRows.rowInsertWord_colReading`, `List.IsTableauRows.robinsonSchensted_colReading`:
  Schensted insertion recovers any valid tableau from its row reading and from its column reading.
* `FreeMonoid.KnuthRel.knuthCon_rowReading_append_singleton`,
  `FreeMonoid.KnuthRel.knuthCon_rowReading_robinsonSchensted`,
  `FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq`,
  `FreeMonoid.KnuthRel.knuthCon_rowReading_colReading`: **Knuth's theorem** characterizing Knuth
  equivalence by equality of Schensted insertion tableaux, and Knuth equivalence of row and column
  readings.
* `List.IsTableauRows.rowReading_perm_flatten`, `List.IsTableauRows.colReading_perm_flatten`,
  `List.IsTableauRows.rowReading_eq_iff`, `List.IsTableauRows.colReading_eq_iff`,
  `List.IsTableauRows.knuthCon_rowReading_iff`, `List.IsTableauRows.knuthCon_colReading_iff`:
  permutation conservation and normal-form uniqueness of row and column readings.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its
  Applications 90, Cambridge University Press (2002), Chapter 5.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Chapters 1--2.
* Daniel Turaev, *Principal ideals in a plactic monoid always intersect*, arXiv:2410.11047
  (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open List TauCeti FreeMonoid
open KnuthRel

/-! ### 1. Row and Column Readings of Tableaux -/

namespace List

section Readings

variable {α : Type u}

/-- The French **row reading** of a tableau `T : List (List α)` (whose rows are ordered bottom-to-
top): concatenating rows from top to bottom (`Plactic.rowReadingWord T`). -/
@[expose] def rowReading (T : List (List α)) : List α :=
  Plactic.rowReadingWord T

/-- Definitional unfolding of `List.rowReading`. -/
theorem rowReading_def (T : List (List α)) : T.rowReading = T.reverse.flatten := rfl

/-- The row reading of the empty tableau is the empty word. -/
@[simp]
theorem rowReading_nil : ([] : List (List α)).rowReading = [] := rfl

/-- The row reading of `r :: T` appends `r` to the row reading of `T`. -/
@[simp]
theorem rowReading_cons (r : List α) (T : List (List α)) :
    (r :: T).rowReading = T.rowReading ++ r :=
  Plactic.rowReadingWord_cons r T

/-- The row reading of `T` is a permutation of `T.flatten`. -/
theorem rowReading_perm_flatten (T : List (List α)) : T.rowReading.Perm T.flatten :=
  Plactic.rowReadingWord_perm_flatten T

/-- The `j`-th column of a tableau `T : List (List α)`, read from top to bottom. -/
@[expose] def colAt (T : List (List α)) (j : ℕ) : List α :=
  T.reverse.filterMap (·[j]?)

/-- Definitional unfolding of `List.colAt`. -/
theorem colAt_def (T : List (List α)) (j : ℕ) : T.colAt j = T.reverse.filterMap (·[j]?) := rfl

/-- Any column of the empty tableau is empty. -/
@[simp]
theorem colAt_nil (j : ℕ) : ([] : List (List α)).colAt j = [] := rfl

/-- The French **column reading** of a tableau `T : List (List α)`: reading columns from left to
right, each column top-to-bottom (`Plactic.colReadingWord (Plactic.transposeTableau T)`). -/
@[expose] def colReading (T : List (List α)) : List α :=
  Plactic.colReadingWord (Plactic.transposeTableau T)

/-- Definitional unfolding of `List.colReading`. -/
theorem colReading_def (T : List (List α)) :
    T.colReading = (List.range (T.headD []).length).flatMap (colAt T) := by
  rw [List.flatMap_def]
  simp only [colReading, Plactic.colReadingWord_def, Plactic.transposeTableau_def,
    List.map_map, Function.comp_def]
  exact congrArg List.flatten (List.map_congr_left fun j _ => by simp [colAt])

/-- The column reading of the empty tableau is the empty word. -/
@[simp]
theorem colReading_nil : ([] : List (List α)).colReading = [] := rfl

end Readings

/-! ### 2. Recovering a Tableau from Its Row Reading -/

section RowReadingRecovery

variable {α : Type u} [LinearOrder α]

/-- Applying `TauCeti.robinsonSchensted` to `T.rowReading` yields insertion tableau `T`. -/
theorem IsTableauRows.robinsonSchensted_rowReading {T : List (List α)} (hT : T.IsTableauRows) :
    (robinsonSchensted T.rowReading).1 = T :=
  Plactic.insertionTableau_rowReadingWord hT

/-- Iterated row insertion starting from the empty tableau recovers `T` from `T.rowReading`. -/
theorem IsTableauRows.rowInsertWord_rowReading {T : List (List α)} (hT : T.IsTableauRows) :
    rowInsertWord [] T.rowReading = T := by
  rw [rowInsertWord_nil_eq_robinsonSchensted, hT.robinsonSchensted_rowReading]

end RowReadingRecovery

end List

/-! ### 3. Knuth's Equivalence Theorem -/

namespace FreeMonoid.KnuthRel

section KnuthTheorem

variable {α : Type u} [LinearOrder α]

/-- Appending a letter `x` to the row reading of a tableau `T` is Knuth-equivalent to the row
reading of `rowInsert x T`. -/
theorem knuthCon_rowReading_append_singleton {T : List (List α)} (hT : T.IsTableauRows)
    (x : α) :
    knuthCon α (FreeMonoid.ofList (T.rowReading ++ [x]))
      (FreeMonoid.ofList (rowInsert x T).rowReading) :=
  knuthCon_iff_knuthEquiv.mpr <| by
    simpa [List.rowReading] using Plactic.knuthEquiv_rowReadingWord_rowInsert hT x

/-- Every word `u : FreeMonoid α` is Knuth-equivalent to the row reading of its Schensted
insertion tableau. -/
theorem knuthCon_rowReading_robinsonSchensted (u : FreeMonoid α) :
    knuthCon α u (FreeMonoid.ofList (robinsonSchensted u.toList).1.rowReading) :=
  knuthCon_iff_knuthEquiv.mpr <| by
    simpa [List.rowReading, Plactic.insertionTableau] using
      Plactic.knuthEquiv_rowReadingWord_insertionTableau u.toList

/-- **Knuth's theorem**: two words over a linearly ordered alphabet are Knuth-equivalent if and
only if they have the same Schensted insertion tableau. -/
theorem knuthCon_iff_robinsonSchensted_fst_eq {u v : FreeMonoid α} :
    knuthCon α u v ↔ (robinsonSchensted u.toList).1 = (robinsonSchensted v.toList).1 :=
  knuthCon_iff_knuthEquiv.trans Plactic.knuthEquiv_iff_insertionTableau_eq

end KnuthTheorem

end FreeMonoid.KnuthRel

namespace List

section RowReadingNormalForm

variable {α : Type u} [LinearOrder α]

/-- Two valid tableaux have equal row readings if and only if they are equal. -/
theorem IsTableauRows.rowReading_eq_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) : T₁.rowReading = T₂.rowReading ↔ T₁ = T₂ :=
  ⟨fun h => by rw [← hT₁.robinsonSchensted_rowReading, h, hT₂.robinsonSchensted_rowReading],
    fun h => h ▸ rfl⟩

/-- Two valid tableaux have Knuth-equivalent row readings if and only if they are equal. -/
theorem IsTableauRows.knuthCon_rowReading_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) :
    knuthCon α (FreeMonoid.ofList T₁.rowReading) (FreeMonoid.ofList T₂.rowReading) ↔ T₁ = T₂ := by
  rw [knuthCon_iff_robinsonSchensted_fst_eq, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
    hT₁.robinsonSchensted_rowReading, hT₂.robinsonSchensted_rowReading]

end RowReadingNormalForm

/-! ### 4. Column Reading Recovery and Equivalence with Row Reading -/

section ColumnReadingRecovery

variable {α : Type u} [LinearOrder α]

/-- Applying `TauCeti.robinsonSchensted` to `T.colReading` yields insertion tableau `T`. -/
theorem IsTableauRows.robinsonSchensted_colReading {T : List (List α)} (hT : T.IsTableauRows) :
    (robinsonSchensted T.colReading).1 = T := by
  rw [colReading,
    Plactic.robinsonSchensted_fst_colReadingWord (Plactic.isTableauCols_transposeTableau hT),
    Plactic.transposeTableau_transposeTableau_of_rows hT]

/-- Iterated row insertion starting from the empty tableau recovers `T` from `T.colReading`. -/
theorem IsTableauRows.rowInsertWord_colReading {T : List (List α)} (hT : T.IsTableauRows) :
    rowInsertWord [] T.colReading = T := by
  rw [rowInsertWord_nil_eq_robinsonSchensted, hT.robinsonSchensted_colReading]

/-- The column reading of a valid tableau is a permutation of its flattening `T.flatten`. -/
theorem IsTableauRows.colReading_perm_flatten {T : List (List α)} (hT : T.IsTableauRows) :
    T.colReading.Perm T.flatten := by
  have h := flatten_robinsonSchensted_fst_perm T.colReading
  rw [hT.robinsonSchensted_colReading] at h
  exact h.symm

/-- Two valid tableaux have equal column readings if and only if they are equal. -/
theorem IsTableauRows.colReading_eq_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) : T₁.colReading = T₂.colReading ↔ T₁ = T₂ :=
  ⟨fun h => by rw [← hT₁.robinsonSchensted_colReading, h, hT₂.robinsonSchensted_colReading],
    fun h => h ▸ rfl⟩

/-- Two valid tableaux have Knuth-equivalent column readings if and only if they are equal. -/
theorem IsTableauRows.knuthCon_colReading_iff {T₁ T₂ : List (List α)} (hT₁ : T₁.IsTableauRows)
    (hT₂ : T₂.IsTableauRows) :
    knuthCon α (FreeMonoid.ofList T₁.colReading) (FreeMonoid.ofList T₂.colReading) ↔ T₁ = T₂ := by
  rw [knuthCon_iff_robinsonSchensted_fst_eq, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
    hT₁.robinsonSchensted_colReading, hT₂.robinsonSchensted_colReading]

end ColumnReadingRecovery

end List

namespace FreeMonoid.KnuthRel

/-- For any valid tableau `T`, its French row reading and column reading are Knuth-equivalent. -/
theorem knuthCon_rowReading_colReading {α : Type u} [LinearOrder α] {T : List (List α)}
    (hT : T.IsTableauRows) :
    knuthCon α (FreeMonoid.ofList T.rowReading) (FreeMonoid.ofList T.colReading) := by
  rw [knuthCon_iff_robinsonSchensted_fst_eq, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
    hT.robinsonSchensted_rowReading, hT.robinsonSchensted_colReading]

end FreeMonoid.KnuthRel
