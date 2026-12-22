/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Young.BenderKnuth
public import TauCeti.Combinatorics.Young.Schensted.Shape
public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord

/-!
# Row-List Equivalences for Semistandard Tableaux and the Word RSK Correspondence

This module establishes the canonical equivalence between Mathlib's cell-function representation
`SemistandardYoungTableau μ` and `TauCeti`'s row-list representation
`{rows : List (List ℕ) // rows.IsTableauRows}`, combining it with `Plactic.robinsonSchenstedEquiv`
and `Plactic.StandardYoungTableau.latticeWordEquiv` to package the Robinson--Schensted--Knuth
correspondence on words `List ℕ` as a bijection onto pairs of a semistandard insertion tableau and a
standard recording tableau of common shape.

## Main declarations

- `SemistandardYoungTableau.toRows`: enumerates the entries of a semistandard Young tableau row by
  row from top to bottom and left to right, together with length, cell-lookup, row-count, content,
  and flattening-membership lemmas (`length_toRows`, `map_length_toRows`, `getElem_toRows`,
  `length_getD_toRows`, `getElem?_getD_toRows`, `isTableauRows_toRows`, `toRows_injective`,
  `countP_lt_getD_toRows`, `count_getD_toRows`, `count_flatten_toRows`, `mem_flatten_toRows_iff`,
  `forall_mem_flatten_toRows_iff`).
- `SemistandardYoungTableau.ofRowsOfShape`, `SemistandardYoungTableau.ofRows`: decode a valid row
  list into a `SemistandardYoungTableau` of prescribed or inferred Young diagram shape.
- `SemistandardYoungTableau.rowsEquiv`, `SemistandardYoungTableau.sigmaRowsEquiv`: fixed-shape and
  shape-summed equivalences between `SemistandardYoungTableau` and `List.IsTableauRows` row lists.
- `SemistandardYoungTableau.finite_of_bounded`, `SemistandardYoungTableau.finite_cells_forall`:
  finiteness of semistandard tableaux whose cell entries satisfy a bounded or finite predicate on
  `ℕ`, deduced from `Plactic.finite_boundedSSYT`.
- `Plactic.wordRSKEquiv`, `Plactic.wordRSKLengthEquiv`: canonical bijections from words `List ℕ`
  (respectively words of fixed length `n`) to
  `(μ, SemistandardYoungTableau μ, StandardYoungTableau μ)` (respectively indexed by
  `μ : n.Partition`), preserving insertion rows, recording row words, content, and entry predicates.
- `Plactic.wordRSKPredEquiv`, `Plactic.card_words_of_tableau_pred`,
  `Plactic.card_words_Icc_of_tableau_pred`, `Plactic.card_words_lt_of_tableau_pred`,
  `Plactic.card_words_mem_finset_of_tableau_pred`: RSK enumeration identities decomposing the count
  of length-`n` words over a bounded alphabet whose insertion tableau satisfies a predicate `Φ` as
  `∑ μ : n.Partition, Nat.card {P // ... ∧ Φ μ P} * standardCount (YoungDiagram.ofPartition μ)`.
- `Plactic.robinsonSchensted_two_one_two`, `Plactic.wordRSKEquiv_two_one_two`: concrete RSK
  evaluation and non-vacuity witnesses on `w = [2, 1, 2]`.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.1 and 4.1.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Sections 3.1--3.3.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.11.
* Bruce E. Sagan, Alexander N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SemistandardYoungTableau

section ToRows

variable {μ : YoungDiagram}

/-- The rows of a semistandard Young tableau, listed from top to bottom and left to right. -/
def toRows (T : SemistandardYoungTableau μ) : List (List ℕ) :=
  List.ofFn fun i : Fin (μ.colLen 0) ↦ List.ofFn fun j : Fin (μ.rowLen i) ↦ T i j

/-- Unfolds `SemistandardYoungTableau.toRows`. -/
theorem toRows_def (T : SemistandardYoungTableau μ) :
    T.toRows = List.ofFn fun i : Fin (μ.colLen 0) ↦ List.ofFn fun j : Fin (μ.rowLen i) ↦ T i j :=
  (rfl)

@[simp, grind =]
theorem length_toRows (T : SemistandardYoungTableau μ) : T.toRows.length = μ.colLen 0 := by
  simp [toRows]

@[simp, grind =]
theorem map_length_toRows (T : SemistandardYoungTableau μ) :
    T.toRows.map List.length = μ.rowLens := by
  simp [toRows, YoungDiagram.rowLens, ← List.ofFn_getElem_eq_map]

@[simp]
theorem getElem_toRows (T : SemistandardYoungTableau μ) (i : ℕ) (hi : i < T.toRows.length) :
    T.toRows[i] = List.ofFn fun j : Fin (μ.rowLen i) ↦ T i j := by
  simp [toRows]

@[simp]
theorem toRows_bot (T : SemistandardYoungTableau (⊥ : YoungDiagram)) : T.toRows = [] := by
  simp [toRows]

/-- Reading row `i` of `T.toRows` with default `[]` produces `List.ofFn (T i ·)` for all `i : ℕ`,
since `μ.rowLen i = 0` for `μ.colLen 0 ≤ i`. -/
theorem getD_toRows (T : SemistandardYoungTableau μ) (i : ℕ) :
    T.toRows.getD i [] = List.ofFn fun j : Fin (μ.rowLen i) ↦ T i j := by
  rcases lt_or_ge i (μ.colLen 0) with hi | hi
  · have hi' : i < T.toRows.length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hi', getElem_toRows]
  · have hi' : T.toRows.length ≤ i := by simpa using hi
    rw [List.getD_eq_default _ _ hi']
    have hzero : μ.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr hi
    simp [hzero]

@[simp]
theorem length_getD_getElem?_toRows (T : SemistandardYoungTableau μ) (i : ℕ) :
    (T.toRows[i]?.getD []).length = μ.rowLen i := by
  rw [← List.getD_eq_getElem?_getD, getD_toRows, List.length_ofFn]

/-- Row `i` of `T.toRows` (defaulting to `[]` past the shape) has length `μ.rowLen i`. -/
theorem length_getD_toRows (T : SemistandardYoungTableau μ) (i : ℕ) :
    (T.toRows.getD i []).length = μ.rowLen i := by
  simp

@[simp]
theorem getElem?_getD_getElem?_toRows (T : SemistandardYoungTableau μ) (i j : ℕ) :
    (T.toRows[i]?.getD [])[j]? = if (i, j) ∈ μ then some (T i j) else none := by
  rw [← List.getD_eq_getElem?_getD, getD_toRows]
  by_cases hmem : (i, j) ∈ μ
  · have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    simp [hmem, hj]
  · have hj : μ.rowLen i ≤ j :=
      Nat.le_of_not_lt (fun hlt ↦ hmem (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
    rw [ite_eq_right hmem, List.getElem?_eq_none]
    simpa using hj

/-- Looking up column `j` in row `i` of `T.toRows` returns `some (T i j)` when `(i, j) ∈ μ` and
`none` when `(i, j) ∉ μ`. -/
theorem getElem?_getD_toRows (T : SemistandardYoungTableau μ) (i j : ℕ) :
    (T.toRows.getD i [])[j]? = if (i, j) ∈ μ then some (T i j) else none := by
  simp

/-- At a cell `(i, j) ∈ μ`, looking up `(i, j)` in `T.toRows` returns `some (T i j)`. -/
theorem getElem?_getD_toRows_of_mem (T : SemistandardYoungTableau μ) {i j : ℕ}
    (h : (i, j) ∈ μ) : (T.toRows.getD i [])[j]? = some (T i j) := by
  simp [h]

/-- Outside `μ`, looking up `(i, j)` in `T.toRows` returns `none`. -/
theorem getElem?_getD_toRows_of_notMem (T : SemistandardYoungTableau μ) {i j : ℕ}
    (h : (i, j) ∉ μ) : (T.toRows.getD i [])[j]? = none := by
  simp [h]

/-- The row list of any semistandard Young tableau satisfies `List.IsTableauRows`. -/
theorem isTableauRows_toRows (T : SemistandardYoungTableau μ) : T.toRows.IsTableauRows := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [toRows, List.mem_ofFn]
    rintro ⟨i, hi⟩
    have hpos : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    have hlen := congrArg List.length hi
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  · simp only [toRows, List.forall_mem_ofFn_iff]
    intro i
    exact List.sortedLE_iff_pairwise.mpr <| List.pairwise_ofFn.mpr fun j k hjk ↦
      T.row_weak (Fin.lt_def.mp hjk) (YoungDiagram.mem_iff_lt_rowLen.mpr k.isLt)
  · refine List.Pairwise.isChain ?_
    simp only [toRows, List.pairwise_ofFn]
    intro i k hik
    refine ⟨by simpa using μ.rowLen_anti i k (Fin.le_def.mp hik.le), fun j hu hl ↦ ?_⟩
    simp only [List.length_ofFn] at hu hl
    simpa using T.col_strict (Fin.lt_def.mp hik) (YoungDiagram.mem_iff_lt_rowLen.mpr hl)

/-- Two semistandard Young tableaux with equal row lists have the same underlying Young diagram. -/
theorem eq_of_toRows_eq {ν : YoungDiagram} {T : SemistandardYoungTableau μ}
    {U : SemistandardYoungTableau ν} (h : T.toRows = U.toRows) : μ = ν := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [← T.length_getD_toRows, ← U.length_getD_toRows, h]

/-- A semistandard Young tableau of fixed shape is uniquely determined by its row list. -/
theorem toRows_injective : Function.Injective (toRows (μ := μ)) := by
  intro T U h
  ext i j
  by_cases hij : (i, j) ∈ μ
  · have heq := congrArg (fun rows ↦ (rows.getD i [])[j]?) h
    simpa [getElem?_getD_toRows, hij] using heq
  · rw [T.zeros hij, U.zeros hij]

/-! ### Row counts, content, and flattening membership -/

private theorem countP_ofFn_eq_card_filter {n : ℕ} (f : ℕ → ℕ) (p : ℕ → Bool) :
    (List.ofFn fun j : Fin n ↦ f j).countP p =
      ((Finset.range n).filter fun j ↦ p (f j) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.countP_append, List.countP_singleton,
      Finset.range_add_one, Finset.filter_insert]
    have hnot : n ∉ (Finset.range n).filter fun j ↦ p (f j) = true := by simp
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    split_ifs
    · rw [Finset.card_insert_of_notMem hnot]
    · omega

/-- The number of entries strictly smaller than `x` in row `i` of `T.toRows` equals
`T.rowCountLt i x`. -/
theorem countP_lt_getD_toRows (T : SemistandardYoungTableau μ) (i x : ℕ) :
    (T.toRows.getD i []).countP (· < x) = T.rowCountLt i x := by
  rw [getD_toRows, countP_ofFn_eq_card_filter]
  have hcard := congrArg Finset.card (T.filter_lt_eq_range i x)
  rw [Finset.card_range] at hcard
  exact (congrArg Finset.card (Finset.filter_congr fun j _ ↦ decide_eq_true_iff)).trans hcard

/-- The multiplicity of `a` in row `i` of `T.toRows` counts the columns of row `i` holding `a`. -/
theorem count_getD_toRows_eq_card_filter (T : SemistandardYoungTableau μ) (i a : ℕ) :
    (T.toRows.getD i []).count a = ((Finset.range (μ.rowLen i)).filter fun j ↦ T i j = a).card := by
  rw [List.count_eq_countP, getD_toRows, countP_ofFn_eq_card_filter]
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ beq_iff_eq)

/-- The multiplicity of `a` in row `i` of `T.toRows` is the difference
`T.rowCountLt i (a + 1) - T.rowCountLt i a`. -/
theorem count_getD_toRows (T : SemistandardYoungTableau μ) (i a : ℕ) :
    (T.toRows.getD i []).count a = T.rowCountLt i (a + 1) - T.rowCountLt i a := by
  rw [count_getD_toRows_eq_card_filter]
  have hrec := T.filter_recut_eq (T.isCut_rowCountLt a) i
  rw [T.recut_rowCountLt a] at hrec
  rw [hrec, Nat.card_Ico]

@[grind =]
theorem length_flatten_toRows (T : SemistandardYoungTableau μ) :
    T.toRows.flatten.length = μ.card := by
  rw [List.length_flatten, map_length_toRows, YoungDiagram.sum_rowLens_eq_card]

/-- The multiplicity of `a` in the flattened row list `T.toRows.flatten` equals `T.content a`. -/
@[simp, grind =]
theorem count_flatten_toRows (T : SemistandardYoungTableau μ) (a : ℕ) :
    T.toRows.flatten.count a = T.content a := by
  rw [List.count_flatten, T.content_eq_sum a, ← Fin.sum_univ_eq_sum_range]
  have hmap : T.toRows.map (List.count a) =
      List.ofFn fun i : Fin (μ.colLen 0) ↦ T.rowCountLt i (a + 1) - T.rowCountLt i a := by
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    rw [List.getElem_map, List.getElem_ofFn, ← count_getD_toRows]
    have hi : i < T.toRows.length := by simpa using hi₁
    rw [List.getD_eq_getElem _ _ hi]
  rw [hmap, List.sum_ofFn]

/-- An entry `a` appears in `T.toRows.flatten` if and only if some cell of `μ` carries `a`. -/
theorem mem_flatten_toRows_iff (T : SemistandardYoungTableau μ) {a : ℕ} :
    a ∈ T.toRows.flatten ↔ ∃ c ∈ μ.cells, T c.1 c.2 = a := by
  rw [← List.count_pos_iff, count_flatten_toRows, Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff,
    support_content, Finset.mem_image]

/-- A predicate holds for all entries of `T.toRows.flatten` if and only if it holds at every cell
of `μ`. -/
theorem forall_mem_flatten_toRows_iff (T : SemistandardYoungTableau μ) {P : ℕ → Prop} :
    (∀ a ∈ T.toRows.flatten, P a) ↔ ∀ c ∈ μ.cells, P (T c.1 c.2) := by
  simp only [mem_flatten_toRows_iff]
  exact ⟨fun h c hc ↦ h (T c.1 c.2) ⟨c, hc, rfl⟩, fun h a ⟨c, hc, ha⟩ ↦ ha ▸ h c hc⟩

@[simp]
theorem tableauShape_toRows (T : SemistandardYoungTableau μ) :
    T.toRows.tableauShape T.isTableauRows_toRows = μ := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, List.rowLens_tableauShape,
    T.map_length_toRows]

end ToRows

/-! ### Decoding row lists into semistandard Young tableaux -/

section OfRows

private theorem lt_length_of_mem_of_map_length {μ : YoungDiagram} {rows : List (List ℕ)}
    (hshape : rows.map List.length = μ.rowLens) {i j : ℕ} (h : (i, j) ∈ μ) : i < rows.length := by
  simpa [← List.length_map (f := List.length), hshape] using μ.lt_colLen_zero_of_mem h

private theorem length_getElem_of_map_length {μ : YoungDiagram} {rows : List (List ℕ)}
    (hshape : rows.map List.length = μ.rowLens) {i : ℕ} (hi : i < rows.length) :
    rows[i].length = μ.rowLen i := by
  rw [← YoungDiagram.getD_rowLens, ← hshape, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map]

/-- Build a `SemistandardYoungTableau μ` from a valid list of tableau rows whose row lengths match
`μ.rowLens`. -/
def ofRowsOfShape (μ : YoungDiagram) (rows : List (List ℕ)) (hrows : rows.IsTableauRows)
    (hshape : rows.map List.length = μ.rowLens) : SemistandardYoungTableau μ where
  entry i j := (rows.getD i []).getD j 0
  row_weak' {i j₁ j₂} hj hcell := by
    have hi : i < rows.length := lt_length_of_mem_of_map_length hshape hcell
    have hj₂ : j₂ < rows[i].length := by
      rw [length_getElem_of_map_length hshape hi]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
    have hj₁ : j₁ < rows[i].length := hj.trans hj₂
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂]
    have hpair := List.sortedLE_iff_pairwise.mp (hrows.sortedLE _ (List.getElem_mem hi))
    exact (List.pairwise_iff_getElem.mp hpair) j₁ j₂ hj₁ hj₂ hj
  col_strict' {i₁ i₂ j} hi hcell := by
    have hi₂ : i₂ < rows.length := lt_length_of_mem_of_map_length hshape hcell
    have hi₁ : i₁ < rows.length := hi.trans hi₂
    have hj₂ : j < rows[i₂].length := by
      rw [length_getElem_of_map_length hshape hi₂]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
    have habove := (List.pairwise_iff_getElem.mp hrows.isChain.pairwise) i₁ i₂ hi₁ hi₂ hi
    have hj₁ : j < rows[i₁].length := hj₂.trans_le habove.length_le
    rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂, List.getD_eq_getElem _ _ hj₁,
      List.getD_eq_getElem _ _ hj₂]
    exact habove.getElem_lt j hj₁ hj₂
  zeros' {i j} hnot := by
    have hlen : (rows.getD i []).length = μ.rowLen i := by
      rw [← List.getD_map rows [] List.length, hshape]
      simpa using YoungDiagram.getD_rowLens μ i
    have hj : (rows.getD i []).length ≤ j := by
      rw [hlen]
      exact Nat.le_of_not_lt fun hlt ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    exact List.getD_eq_default _ _ hj

@[simp, grind =]
theorem ofRowsOfShape_apply (μ : YoungDiagram) (rows : List (List ℕ)) (hrows : rows.IsTableauRows)
    (hshape : rows.map List.length = μ.rowLens) (i j : ℕ) :
    ofRowsOfShape μ rows hrows hshape i j = (rows.getD i []).getD j 0 :=
  (rfl)

@[simp, grind =]
theorem toRows_ofRowsOfShape (μ : YoungDiagram) (rows : List (List ℕ)) (hrows : rows.IsTableauRows)
    (hshape : rows.map List.length = μ.rowLens) :
    (ofRowsOfShape μ rows hrows hshape).toRows = rows := by
  have hlen : rows.length = μ.colLen 0 := by
    simpa using congrArg List.length hshape
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_toRows]
  refine List.ext_getElem (by simp [length_getElem_of_map_length hshape hi₂]) fun j hj₁ hj₂ ↦ ?_
  rw [List.getElem_ofFn, ofRowsOfShape_apply, List.getD_eq_getElem _ _ hi₂,
    List.getD_eq_getElem _ _ hj₂]

@[simp]
theorem ofRowsOfShape_toRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    ofRowsOfShape μ T.toRows T.isTableauRows_toRows T.map_length_toRows = T :=
  toRows_injective (toRows_ofRowsOfShape μ T.toRows T.isTableauRows_toRows T.map_length_toRows)

/-- Build a `SemistandardYoungTableau` of shape `rows.tableauShape hrows` from a valid list of
tableau rows. -/
def ofRows (rows : List (List ℕ)) (hrows : rows.IsTableauRows) :
    SemistandardYoungTableau (rows.tableauShape hrows) :=
  ofRowsOfShape (rows.tableauShape hrows) rows hrows (rows.rowLens_tableauShape hrows).symm

@[simp, grind =]
theorem ofRows_apply (rows : List (List ℕ)) (hrows : rows.IsTableauRows) (i j : ℕ) :
    ofRows rows hrows i j = (rows.getD i []).getD j 0 :=
  (rfl)

@[simp, grind =]
theorem toRows_ofRows (rows : List (List ℕ)) (hrows : rows.IsTableauRows) :
    (ofRows rows hrows).toRows = rows :=
  toRows_ofRowsOfShape (rows.tableauShape hrows) rows hrows (rows.rowLens_tableauShape hrows).symm

/-- Semistandard Young tableaux of fixed shape `μ` correspond bijectively to valid row lists of row
lengths `μ.rowLens`. -/
def rowsEquiv (μ : YoungDiagram) :
    SemistandardYoungTableau μ ≃
      {rows : List (List ℕ) // rows.IsTableauRows ∧ rows.map List.length = μ.rowLens} where
  toFun T := ⟨T.toRows, T.isTableauRows_toRows, T.map_length_toRows⟩
  invFun r := ofRowsOfShape μ r.val r.property.1 r.property.2
  left_inv := ofRowsOfShape_toRows
  right_inv r := Subtype.ext (toRows_ofRowsOfShape μ r.val r.property.1 r.property.2)

@[simp]
theorem rowsEquiv_apply_coe {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (rowsEquiv μ T : List (List ℕ)) = T.toRows :=
  (rfl)

@[simp]
theorem rowsEquiv_symm_apply {μ : YoungDiagram}
    (r : {rows : List (List ℕ) // rows.IsTableauRows ∧ rows.map List.length = μ.rowLens}) :
    (rowsEquiv μ).symm r = ofRowsOfShape μ r.val r.property.1 r.property.2 :=
  (rfl)

/-- Decoding a valid row list of shape `μ` via `(rowsEquiv μ).symm` and reading back its rows
recovers the original list. -/
theorem toRows_rowsEquiv_symm {μ : YoungDiagram}
    (r : {rows : List (List ℕ) // rows.IsTableauRows ∧ rows.map List.length = μ.rowLens}) :
    ((rowsEquiv μ).symm r).toRows = r.val :=
  toRows_ofRowsOfShape μ r.val r.property.1 r.property.2

private theorem sigma_mk_eq_of_toRows_eq {μ ν : YoungDiagram}
    {T : SemistandardYoungTableau μ} {U : SemistandardYoungTableau ν}
    (hrows : T.toRows = U.toRows) :
    (⟨μ, T⟩ : Σ shape : YoungDiagram, SemistandardYoungTableau shape) = ⟨ν, U⟩ := by
  have hμ : μ = ν := eq_of_toRows_eq hrows
  subst hμ
  exact congrArg (Sigma.mk μ) (toRows_injective hrows)

/-- Pairs `(μ, T)` of a Young diagram and a semistandard Young tableau of shape `μ` correspond
bijectively to valid tableau row lists `{rows : List (List ℕ) // rows.IsTableauRows}`. -/
def sigmaRowsEquiv :
    (Σ μ : YoungDiagram, SemistandardYoungTableau μ) ≃
      {rows : List (List ℕ) // rows.IsTableauRows} where
  toFun x := ⟨x.2.toRows, x.2.isTableauRows_toRows⟩
  invFun r := ⟨r.val.tableauShape r.property, ofRows r.val r.property⟩
  left_inv x := sigma_mk_eq_of_toRows_eq (toRows_ofRows x.2.toRows x.2.isTableauRows_toRows)
  right_inv r := Subtype.ext (toRows_ofRows r.val r.property)

@[simp]
theorem sigmaRowsEquiv_apply_coe (x : Σ μ : YoungDiagram, SemistandardYoungTableau μ) :
    (sigmaRowsEquiv x : List (List ℕ)) = x.2.toRows :=
  (rfl)

@[simp]
theorem sigmaRowsEquiv_symm_apply (r : {rows : List (List ℕ) // rows.IsTableauRows}) :
    sigmaRowsEquiv.symm r = ⟨r.val.tableauShape r.property, ofRows r.val r.property⟩ :=
  (rfl)

end OfRows

/-! ### Finiteness under bounded entry predicates -/

section Finiteness

/-- Semistandard Young tableaux of shape `μ` whose cell entries satisfy a bounded predicate `p` form
a finite type, by injection into `Plactic.BoundedSSYT`. -/
theorem finite_of_bounded {μ : YoungDiagram} {p : ℕ → Prop} (hp : ∃ B, ∀ x, p x → x < B) :
    Finite {P : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, p (P c.1 c.2)} := by
  obtain ⟨B, hB⟩ := hp
  refine Finite.of_injective (β := TauCeti.BoundedSSYT B μ)
    (fun P ↦ ⟨P.val, fun i j hij ↦ hB _ (P.property (i,
      j) ((YoungDiagram.mem_cells _).mpr hij))⟩) ?_
  intro P Q h
  exact Subtype.ext (Subtype.mk.inj h)

/-- Conjoining any additional tableau predicate preserves finiteness under a bounded entry
predicate. -/
theorem finite_cells_forall_and {μ : YoungDiagram} {p : ℕ → Prop} (hp : ∃ B, ∀ x, p x → x < B)
    (q : SemistandardYoungTableau μ → Prop) :
    Finite {P : SemistandardYoungTableau μ // (∀ c ∈ μ.cells, p (P c.1 c.2)) ∧ q P} := by
  have : Finite {P : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, p (P c.1 c.2)} :=
    finite_of_bounded hp
  refine Finite.of_injective
    (fun P ↦ (⟨P.val, P.property.1⟩ : {P : SemistandardYoungTableau μ // ∀ c ∈ μ.cells,
      p (P c.1 c.2)})) ?_
  intro P Q h
  exact Subtype.ext (Subtype.mk.inj h)

private theorem exists_lt_of_finite_subtype {p : ℕ → Prop} [Finite {x : ℕ // p x}] :
    ∃ B, ∀ x, p x → x < B := by
  let ft : Fintype {x : ℕ // p x} := Fintype.ofFinite _
  refine ⟨ft.elems.sup Subtype.val + 1, fun x hx ↦ ?_⟩
  have hle : Subtype.val (⟨x, hx⟩ : {x : ℕ // p x}) ≤ ft.elems.sup Subtype.val :=
    Finset.le_sup (f := Subtype.val) (ft.complete ⟨x, hx⟩)
  exact Nat.lt_succ_of_le hle

/-- Semistandard Young tableaux of shape `μ` with entries in a finite subset of `ℕ` form a finite
type. -/
theorem finite_cells_forall (μ : YoungDiagram) (p : ℕ → Prop) [Finite {x : ℕ // p x}] :
    Finite {P : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, p (P c.1 c.2)} :=
  finite_of_bounded exists_lt_of_finite_subtype

end Finiteness

end SemistandardYoungTableau

namespace Plactic

open TauCeti

/-! ### The word-level RSK equivalence onto `(μ, SSYT μ, SYT μ)` -/

section WordRSK

private theorem sigma_tableauProd_eq_of_eq {μ ν : YoungDiagram}
    {P : SemistandardYoungTableau μ} {Q : StandardYoungTableau μ}
    {R : SemistandardYoungTableau ν} {S : StandardYoungTableau ν}
    (hP : P.toRows = R.toRows) (hQ : Q.rowWord = S.rowWord) :
    (⟨μ, P, Q⟩ : Σ shape : YoungDiagram, SemistandardYoungTableau shape ×
      StandardYoungTableau shape) = ⟨ν, R, S⟩ := by
  have hμ : μ = ν := SemistandardYoungTableau.eq_of_toRows_eq hP
  subst hμ
  exact congrArg (Sigma.mk μ)
    (Prod.ext (SemistandardYoungTableau.toRows_injective hP)
      (StandardYoungTableau.rowWord_injective hQ))

private noncomputable def rsPairEquivSigmaTableau :
    {p : List (List ℕ) × List ℕ //
      p.1.IsTableauRows ∧ p.2.IsLatticeWord ∧ ∀ i, (p.1.getD i []).length = p.2.count i} ≃
      Σ μ : YoungDiagram, SemistandardYoungTableau μ × StandardYoungTableau μ where
  toFun p :=
    let μ := p.val.1.tableauShape p.property.1
    ⟨μ,
      (SemistandardYoungTableau.rowsEquiv μ).symm
        ⟨p.val.1, p.property.1, (List.rowLens_tableauShape p.val.1 p.property.1).symm⟩,
      (StandardYoungTableau.latticeWordEquiv μ).symm
        ⟨p.val.2, p.property.2.1, fun i ↦ by
          rw [← p.property.2.2 i, ← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
          simpa using (List.getD_map p.val.1 [] List.length (n := i)).symm⟩⟩
  invFun x :=
    ⟨((SemistandardYoungTableau.rowsEquiv x.1 x.2.1).val,
        (StandardYoungTableau.latticeWordEquiv x.1 x.2.2).val),
      (SemistandardYoungTableau.rowsEquiv x.1 x.2.1).property.1,
      (StandardYoungTableau.latticeWordEquiv x.1 x.2.2).property.1,
      fun i ↦ by
        rw [SemistandardYoungTableau.rowsEquiv_apply_coe,
          StandardYoungTableau.latticeWordEquiv_apply_val,
          x.2.1.length_getD_toRows, x.2.2.count_rowWord]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact SemistandardYoungTableau.toRows_rowsEquiv_symm _
    · dsimp only
      rw [StandardYoungTableau.latticeWordEquiv_apply_val,
        StandardYoungTableau.rowWord_latticeWordEquiv_symm]
  right_inv x := by
    refine sigma_tableauProd_eq_of_eq (SemistandardYoungTableau.toRows_rowsEquiv_symm _) ?_
    dsimp only
    rw [StandardYoungTableau.rowWord_latticeWordEquiv_symm,
      StandardYoungTableau.latticeWordEquiv_apply_val]

/-- **The Robinson--Schensted--Knuth correspondence for words**: words in `ℕ` correspond bijectively
to triples `(μ, P, Q)` of a Young diagram `μ`, a semistandard insertion tableau `P` of shape `μ`,
and a standard recording tableau `Q` of shape `μ`. -/
noncomputable def wordRSKEquiv :
    List ℕ ≃ Σ μ : YoungDiagram, SemistandardYoungTableau μ × StandardYoungTableau μ :=
  robinsonSchenstedEquiv.trans rsPairEquivSigmaTableau

@[simp]
theorem toRows_wordRSKEquiv_snd_fst (w : List ℕ) :
    (wordRSKEquiv w).2.1.toRows = (robinsonSchensted w).1 := by
  simp [wordRSKEquiv, rsPairEquivSigmaTableau]

@[simp]
theorem rowWord_wordRSKEquiv_snd_snd (w : List ℕ) :
    (wordRSKEquiv w).2.2.rowWord = (robinsonSchensted w).2 := by
  simp [wordRSKEquiv, rsPairEquivSigmaTableau]

@[simp]
theorem wordRSKEquiv_fst (w : List ℕ) :
    (wordRSKEquiv w).1 =
      List.tableauShape (robinsonSchensted w).1 (isTableauRows_robinsonSchensted_fst w) := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [← (wordRSKEquiv w).2.1.length_getD_toRows, toRows_wordRSKEquiv_snd_fst,
    ← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
  simpa using (List.getD_map (robinsonSchensted w).1 [] List.length (n := i)).symm

@[simp]
theorem robinsonSchensted_wordRSKEquiv_symm
    (x : Σ μ : YoungDiagram, SemistandardYoungTableau μ × StandardYoungTableau μ) :
    robinsonSchensted (wordRSKEquiv.symm x) = (x.2.1.toRows, x.2.2.rowWord) := by
  have h := congrArg Subtype.val (robinsonSchenstedEquiv.apply_symm_apply
    (rsPairEquivSigmaTableau.symm x))
  rw [robinsonSchenstedEquiv_apply_coe] at h
  simpa [wordRSKEquiv, rsPairEquivSigmaTableau] using h

theorem card_wordRSKEquiv_fst (w : List ℕ) : (wordRSKEquiv w).1.card = w.length := by
  rw [wordRSKEquiv_fst, List.card_tableauShape, (flatten_robinsonSchensted_fst_perm w).length_eq]

@[simp]
theorem content_wordRSKEquiv_snd_fst (w : List ℕ) (a : ℕ) :
    (wordRSKEquiv w).2.1.content a = w.count a := by
  rw [← SemistandardYoungTableau.count_flatten_toRows, toRows_wordRSKEquiv_snd_fst,
    (flatten_robinsonSchensted_fst_perm w).count_eq]

/-- A predicate holds on every letter of a word `w` if and only if it holds on every cell entry of
its RSK insertion tableau `(wordRSKEquiv w).2.1`. -/
theorem forall_mem_word_iff_wordRSKEquiv {w : List ℕ} {P : ℕ → Prop} :
    (∀ x ∈ w, P x) ↔ ∀ c ∈ (wordRSKEquiv w).1.cells, P ((wordRSKEquiv w).2.1 c.1 c.2) := by
  rw [← (wordRSKEquiv w).2.1.forall_mem_flatten_toRows_iff, toRows_wordRSKEquiv_snd_fst]
  exact ⟨fun h x hx ↦ h x ((flatten_robinsonSchensted_fst_perm w).mem_iff.mp hx),
    fun h x hx ↦ h x ((flatten_robinsonSchensted_fst_perm w).mem_iff.mpr hx)⟩

end WordRSK

/-! ### Fixed-length word RSK equivalence indexed by partitions -/

section FixedLength

private def castTableauPair {μ ν : YoungDiagram} (h : μ = ν)
    (p : SemistandardYoungTableau μ × StandardYoungTableau μ) :
    SemistandardYoungTableau ν × StandardYoungTableau ν :=
  h ▸ p

private theorem toRows_castTableauPair_fst {μ ν : YoungDiagram} (h : μ = ν)
    (p : SemistandardYoungTableau μ × StandardYoungTableau μ) :
    (castTableauPair h p).1.toRows = p.1.toRows := by subst h; rfl

private theorem rowWord_castTableauPair_snd {μ ν : YoungDiagram} (h : μ = ν)
    (p : SemistandardYoungTableau μ × StandardYoungTableau μ) :
    (castTableauPair h p).2.rowWord = p.2.rowWord := by subst h; rfl

private theorem content_castTableauPair_fst {μ ν : YoungDiagram} (h : μ = ν)
    (p : SemistandardYoungTableau μ × StandardYoungTableau μ) :
    (castTableauPair h p).1.content = p.1.content := by subst h; rfl

private theorem forall_cells_castTableauPair_fst {μ ν : YoungDiagram} (h : μ = ν)
    (p : SemistandardYoungTableau μ × StandardYoungTableau μ) (P : ℕ → Prop) :
    (∀ c ∈ ν.cells, P ((castTableauPair h p).1 c.1 c.2)) ↔ ∀ c ∈ μ.cells, P (p.1 c.1 c.2) := by
  subst h; rfl

private theorem sigma_partitionTableau_eq_of_eq {n : ℕ} {μ ν : n.Partition}
    {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ)}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {R : SemistandardYoungTableau (YoungDiagram.ofPartition ν)}
    {S : StandardYoungTableau (YoungDiagram.ofPartition ν)}
    (hP : P.toRows = R.toRows) (hQ : Q.rowWord = S.rowWord) :
    (⟨μ, P, Q⟩ : Σ lam : n.Partition,
      SemistandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam)) = ⟨ν, R, S⟩ := by
  have hμ : μ = ν :=
    YoungDiagram.ofPartition_injective (SemistandardYoungTableau.eq_of_toRows_eq hP)
  subst hμ
  exact congrArg (Sigma.mk μ)
    (Prod.ext (SemistandardYoungTableau.toRows_injective hP)
      (StandardYoungTableau.rowWord_injective hQ))

/-- **The Robinson--Schensted--Knuth correspondence for words of length `n`**: words in `ℕ` of
length `n` correspond bijectively to triples `(μ, P, Q)` where `μ : n.Partition`, `P` is a
semistandard Young tableau of shape `YoungDiagram.ofPartition μ`, and `Q` is a standard Young
tableau of shape `YoungDiagram.ofPartition μ`. -/
noncomputable def wordRSKLengthEquiv (n : ℕ) :
    {w : List ℕ // w.length = n} ≃
      Σ μ : n.Partition,
        SemistandardYoungTableau (YoungDiagram.ofPartition μ) ×
          StandardYoungTableau (YoungDiagram.ofPartition μ) where
  toFun w :=
    let hcard : (wordRSKEquiv w.val).1.card = n := (card_wordRSKEquiv_fst w.val).trans w.property
    let μ : n.Partition := (wordRSKEquiv w.val).1.toPartition hcard
    ⟨μ, castTableauPair (YoungDiagram.ofPartition_toPartition hcard).symm (wordRSKEquiv w.val).2⟩
  invFun x :=
    ⟨wordRSKEquiv.symm ⟨YoungDiagram.ofPartition x.1, x.2⟩, by
      rw [← card_wordRSKEquiv_fst, wordRSKEquiv.apply_symm_apply, YoungDiagram.card_ofPartition]⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    rw [wordRSKEquiv.symm_apply_eq]
    exact sigma_tableauProd_eq_of_eq (toRows_castTableauPair_fst _ _)
      (rowWord_castTableauPair_snd _ _)
  right_inv x := by
    refine sigma_partitionTableau_eq_of_eq ?_ ?_
    · exact (toRows_castTableauPair_fst _ _).trans
        ((toRows_wordRSKEquiv_snd_fst _).trans
          (congrArg Prod.fst (robinsonSchensted_wordRSKEquiv_symm _)))
    · exact (rowWord_castTableauPair_snd _ _).trans
        ((rowWord_wordRSKEquiv_snd_snd _).trans
          (congrArg Prod.snd (robinsonSchensted_wordRSKEquiv_symm _)))

@[simp]
theorem wordRSKLengthEquiv_fst {n : ℕ} (w : {w : List ℕ // w.length = n}) :
    (wordRSKLengthEquiv n w).1 =
      (wordRSKEquiv w.val).1.toPartition ((card_wordRSKEquiv_fst w.val).trans w.property) :=
  (rfl)

theorem ofPartition_wordRSKLengthEquiv_fst {n : ℕ} (w : {w : List ℕ // w.length = n}) :
    YoungDiagram.ofPartition (wordRSKLengthEquiv n w).1 = (wordRSKEquiv w.val).1 :=
  YoungDiagram.ofPartition_toPartition ((card_wordRSKEquiv_fst w.val).trans w.property)

@[simp]
theorem toRows_wordRSKLengthEquiv_snd_fst {n : ℕ} (w : {w : List ℕ // w.length = n}) :
    (wordRSKLengthEquiv n w).2.1.toRows = (robinsonSchensted w.val).1 :=
  (toRows_castTableauPair_fst
    (YoungDiagram.ofPartition_toPartition ((card_wordRSKEquiv_fst w.val).trans w.property)).symm
    (wordRSKEquiv w.val).2).trans (toRows_wordRSKEquiv_snd_fst w.val)

@[simp]
theorem rowWord_wordRSKLengthEquiv_snd_snd {n : ℕ} (w : {w : List ℕ // w.length = n}) :
    (wordRSKLengthEquiv n w).2.2.rowWord = (robinsonSchensted w.val).2 :=
  (rowWord_castTableauPair_snd
    (YoungDiagram.ofPartition_toPartition ((card_wordRSKEquiv_fst w.val).trans w.property)).symm
    (wordRSKEquiv w.val).2).trans (rowWord_wordRSKEquiv_snd_snd w.val)

@[simp]
theorem content_wordRSKLengthEquiv_snd_fst {n : ℕ} (w : {w : List ℕ // w.length = n}) (a : ℕ) :
    (wordRSKLengthEquiv n w).2.1.content a = w.val.count a := by
  rw [show (wordRSKLengthEquiv n w).2.1.content = (wordRSKEquiv w.val).2.1.content from
    content_castTableauPair_fst
      (YoungDiagram.ofPartition_toPartition ((card_wordRSKEquiv_fst w.val).trans w.property)).symm
      (wordRSKEquiv w.val).2, content_wordRSKEquiv_snd_fst]

@[simp]
theorem wordRSKLengthEquiv_symm_apply_coe {n : ℕ}
    (x : Σ μ : n.Partition,
      SemistandardYoungTableau (YoungDiagram.ofPartition μ) ×
        StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ((wordRSKLengthEquiv n).symm x : List ℕ) =
      wordRSKEquiv.symm ⟨YoungDiagram.ofPartition x.1, x.2⟩ :=
  (rfl)

/-- A predicate holds on every letter of a length-`n` word `w` if and only if it holds on every cell
entry of its insertion tableau `(wordRSKLengthEquiv n w).2.1`. -/
theorem forall_mem_iff_wordRSKLengthEquiv {n : ℕ} {w : {w : List ℕ // w.length = n}}
    {P : ℕ → Prop} :
    (∀ x ∈ w.val, P x) ↔
      ∀ c ∈ (YoungDiagram.ofPartition (wordRSKLengthEquiv n w).1).cells,
        P ((wordRSKLengthEquiv n w).2.1 c.1 c.2) := by
  rw [forall_mem_word_iff_wordRSKEquiv]
  dsimp only [wordRSKLengthEquiv]
  exact (forall_cells_castTableauPair_fst _ _ P).symm

end FixedLength

/-! ### RSK counting lemmas for alphabet-bounded words with insertion-tableau predicates -/

section Counting

private theorem sigma_predTableau_eq_of_sigma_eq {n : ℕ} {p : ℕ → Prop}
    {Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop}
    {x y : Σ μ : n.Partition,
      {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
        (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} ×
        StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (h : (⟨x.1, x.2.1.val, x.2.2⟩ : Σ μ : n.Partition,
      SemistandardYoungTableau (YoungDiagram.ofPartition μ) ×
        StandardYoungTableau (YoungDiagram.ofPartition μ)) = ⟨y.1, y.2.1.val, y.2.2⟩) :
    x = y := by
  rcases x with ⟨μ, ⟨P, hP⟩, Q⟩
  rcases y with ⟨ν, ⟨R, hR⟩, S⟩
  dsimp only at h
  injection h with hμ hpair
  subst hμ
  have hPR : P = R := congrArg Prod.fst (eq_of_heq hpair)
  have hQS : Q = S := congrArg Prod.snd (eq_of_heq hpair)
  subst hPR
  subst hQS
  rfl

/-- Restriction of `wordRSKLengthEquiv n` to words whose letters satisfy `p` and whose RSK insertion
tableau satisfies `Φ`. -/
noncomputable def wordRSKPredEquiv (n : ℕ) (p : ℕ → Prop)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop) :
    {w : {w : List ℕ // w.length = n} //
      (∀ x ∈ w.val, p x) ∧ Φ (wordRSKLengthEquiv n w).1 (wordRSKLengthEquiv n w).2.1} ≃
      Σ μ : n.Partition,
        {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} ×
          StandardYoungTableau (YoungDiagram.ofPartition μ) where
  toFun w :=
    let y := wordRSKLengthEquiv n w.val
    ⟨y.1, ⟨y.2.1, forall_mem_iff_wordRSKLengthEquiv.mp w.property.1, w.property.2⟩, y.2.2⟩
  invFun z :=
    let w := (wordRSKLengthEquiv n).symm ⟨z.1, z.2.1.val, z.2.2⟩
    have hy : wordRSKLengthEquiv n w = ⟨z.1, z.2.1.val, z.2.2⟩ :=
      (wordRSKLengthEquiv n).apply_symm_apply ⟨z.1, z.2.1.val, z.2.2⟩
    ⟨w, by
      rw [forall_mem_iff_wordRSKLengthEquiv, hy]
      exact z.2.1.property.1, by
      rw [hy]
      exact z.2.1.property.2⟩
  left_inv w := Subtype.ext ((wordRSKLengthEquiv n).symm_apply_apply w.val)
  right_inv z := sigma_predTableau_eq_of_sigma_eq
    ((wordRSKLengthEquiv n).apply_symm_apply ⟨z.1, z.2.1.val, z.2.2⟩)

@[simp]
theorem wordRSKPredEquiv_apply_fst {n : ℕ} {p : ℕ → Prop}
    {Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop}
    (w : {w : {w : List ℕ // w.length = n} //
      (∀ x ∈ w.val, p x) ∧ Φ (wordRSKLengthEquiv n w).1 (wordRSKLengthEquiv n w).2.1}) :
    (wordRSKPredEquiv n p Φ w).1 = (wordRSKLengthEquiv n w.val).1 :=
  (rfl)

@[simp]
theorem wordRSKPredEquiv_symm_apply_coe {n : ℕ} {p : ℕ → Prop}
    {Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop}
    (z : Σ μ : n.Partition,
      {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
        (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} ×
        StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ((wordRSKPredEquiv n p Φ).symm z).val = (wordRSKLengthEquiv n).symm ⟨z.1, z.2.1.val, z.2.2⟩ :=
  (rfl)

/-- **RSK counting lemma on `{w : List ℕ // w.length = n}`**: for any bounded letter predicate `p`
and any predicate `Φ` on insertion tableaux of size `n`, the number of length-`n` words in the
alphabet `{x // p x}` whose insertion tableau satisfies `Φ` decomposes over `μ : n.Partition` as the
number of `Φ`-satisfying semistandard tableaux of shape `μ` in `{x // p x}` times
`standardCount (YoungDiagram.ofPartition μ)`. -/
theorem card_lengthWords_of_tableau_pred (n : ℕ) {p : ℕ → Prop} (hp : ∃ B, ∀ x, p x → x < B)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop) :
    Nat.card {w : {w : List ℕ // w.length = n} //
      (∀ x ∈ w.val, p x) ∧ Φ (wordRSKLengthEquiv n w).1 (wordRSKLengthEquiv n w).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} *
          standardCount (YoungDiagram.ofPartition μ) := by
  have hfin (μ : n.Partition) :
      Finite ({P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
        (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} ×
        StandardYoungTableau (YoungDiagram.ofPartition μ)) := by
    have : Finite {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
        (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} :=
      SemistandardYoungTableau.finite_cells_forall_and hp (Φ μ)
    infer_instance
  rw [Nat.card_congr (wordRSKPredEquiv n p Φ), @Nat.card_sigma _ _ _ hfin]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Nat.card_prod,
    Nat.card_eq_fintype_card (α := StandardYoungTableau (YoungDiagram.ofPartition μ)),
    standardCount_def]

/-- **RSK counting lemma (`Plactic.card_words_of_tableau_pred`)**: for any `n : ℕ`, any bounded
letter predicate `p : ℕ → Prop`, and any insertion-tableau predicate
`Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop`, the number of
words `w : List ℕ` of length `n` with letters in `{x // p x}` whose RSK insertion tableau satisfies
`Φ` equals
`∑ μ : n.Partition, Nat.card {P // (∀ c ∈ cells, p (P c.1 c.2)) ∧ Φ μ P} * standardCount`. -/
theorem card_words_of_tableau_pred (n : ℕ) {p : ℕ → Prop} (hp : ∃ B, ∀ x, p x → x < B)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop) :
    Nat.card {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, p x) ∧
      Φ (wordRSKLengthEquiv n ⟨w, hw⟩).1 (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} *
          standardCount (YoungDiagram.ofPartition μ) := by
  have hequiv :
      {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, p x) ∧
        Φ (wordRSKLengthEquiv n ⟨w, hw⟩).1 (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} ≃
      {w : {w : List ℕ // w.length = n} //
        (∀ x ∈ w.val, p x) ∧ Φ (wordRSKLengthEquiv n w).1 (wordRSKLengthEquiv n w).2.1} :=
    (Equiv.subtypeSubtypeEquivSubtypeExists (fun w : List ℕ ↦ w.length = n)
      (fun w : {w : List ℕ // w.length = n} ↦ (∀ x ∈ w.val, p x) ∧
        Φ (wordRSKLengthEquiv n w).1 (wordRSKLengthEquiv n w).2.1)).symm
  rw [Nat.card_congr hequiv, card_lengthWords_of_tableau_pred n hp Φ]

/-- Variant of `Plactic.card_words_of_tableau_pred` parameterized by `[Finite {x : ℕ // p x}]`. -/
theorem card_words_of_tableau_pred_of_finite (n : ℕ) (p : ℕ → Prop) [Finite {x : ℕ // p x}]
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop) :
    Nat.card {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, p x) ∧
      Φ (wordRSKLengthEquiv n ⟨w, hw⟩).1 (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧ Φ μ P} *
          standardCount (YoungDiagram.ofPartition μ) := by
  let ft : Fintype {x : ℕ // p x} := Fintype.ofFinite _
  refine card_words_of_tableau_pred n ⟨ft.elems.sup Subtype.val + 1, fun x hx ↦ ?_⟩ Φ
  exact Nat.lt_succ_of_le (Finset.le_sup (f := Subtype.val) (ft.complete ⟨x, hx⟩))

private theorem diagram_pred_castTableauPair_iff {μ ν : YoungDiagram} (h : μ = ν)
    (pair : SemistandardYoungTableau μ × StandardYoungTableau μ)
    (Ψ : ∀ lam : YoungDiagram, SemistandardYoungTableau lam → Prop) :
    Ψ ν (castTableauPair h pair).1 ↔ Ψ μ pair.1 := by
  subst h
  rfl

/-- Diagram-indexed version of `Plactic.card_words_of_tableau_pred` for predicates
`Ψ : ∀ μ : YoungDiagram, SemistandardYoungTableau μ → Prop`, avoiding any dependent length witness
inside the word subtype. -/
theorem card_words_of_diagram_tableau_pred (n : ℕ) {p : ℕ → Prop} (hp : ∃ B, ∀ x, p x → x < B)
    (Ψ : ∀ μ : YoungDiagram, SemistandardYoungTableau μ → Prop) :
    Nat.card {w : List ℕ // w.length = n ∧ (∀ x ∈ w, p x) ∧
      Ψ (wordRSKEquiv w).1 (wordRSKEquiv w).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, p (P c.1 c.2)) ∧
            Ψ (YoungDiagram.ofPartition μ) P} *
          standardCount (YoungDiagram.ofPartition μ) := by
  have hiff (w : List ℕ) (hw : w.length = n) :
      Ψ (wordRSKEquiv w).1 (wordRSKEquiv w).2.1 ↔
        Ψ (YoungDiagram.ofPartition (wordRSKLengthEquiv n ⟨w, hw⟩).1)
          (wordRSKLengthEquiv n ⟨w, hw⟩).2.1 :=
    (diagram_pred_castTableauPair_iff
      (YoungDiagram.ofPartition_toPartition ((card_wordRSKEquiv_fst w).trans hw)).symm
      (wordRSKEquiv w).2 Ψ).symm
  have hequiv :
      {w : List ℕ // w.length = n ∧ (∀ x ∈ w, p x) ∧
        Ψ (wordRSKEquiv w).1 (wordRSKEquiv w).2.1} ≃
      {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, p x) ∧
        Ψ (YoungDiagram.ofPartition (wordRSKLengthEquiv n ⟨w, hw⟩).1)
          (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} :=
    Equiv.subtypeEquivRight fun w ↦
      ⟨fun ⟨hw, hp', hΨ⟩ ↦ ⟨hw, hp', (hiff w hw).mp hΨ⟩,
        fun ⟨hw, hp', hΨ⟩ ↦ ⟨hw, hp', (hiff w hw).mpr hΨ⟩⟩
  rw [Nat.card_congr hequiv]
  exact card_words_of_tableau_pred n hp (fun μ P ↦ Ψ (YoungDiagram.ofPartition μ) P)

/-- **1-indexed RSK counting lemma (`{1, …, m}` alphabet)**: counts length-`n` words over
`{1, …, m}` whose RSK insertion tableau satisfies `Φ`. -/
theorem card_words_Icc_of_tableau_pred (n m : ℕ)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop) :
    Nat.card {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, 1 ≤ x ∧ x ≤ m) ∧
      Φ (wordRSKLengthEquiv n ⟨w, hw⟩).1 (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧ Φ μ P} *
          standardCount (YoungDiagram.ofPartition μ) :=
  card_words_of_tableau_pred n ⟨m + 1, fun _ hx ↦ Nat.lt_succ_of_le hx.2⟩ Φ

/-- Diagram-predicate form of `Plactic.card_words_Icc_of_tableau_pred` on `{1, …, m}`. -/
theorem card_words_Icc_of_diagram_tableau_pred (n m : ℕ)
    (Ψ : ∀ μ : YoungDiagram, SemistandardYoungTableau μ → Prop) :
    Nat.card {w : List ℕ // w.length = n ∧ (∀ x ∈ w, 1 ≤ x ∧ x ≤ m) ∧
      Ψ (wordRSKEquiv w).1 (wordRSKEquiv w).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧
            Ψ (YoungDiagram.ofPartition μ) P} *
          standardCount (YoungDiagram.ofPartition μ) :=
  card_words_of_diagram_tableau_pred n ⟨m + 1, fun _ hx ↦ Nat.lt_succ_of_le hx.2⟩ Ψ

/-- **0-indexed RSK counting lemma (`{0, …, m - 1}` alphabet)** expressed via `BoundedSSYT m`. -/
theorem card_words_lt_of_tableau_pred (n m : ℕ)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop) :
    Nat.card {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, x < m) ∧
      Φ (wordRSKLengthEquiv n ⟨w, hw⟩).1 (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : BoundedSSYT m (YoungDiagram.ofPartition μ) // Φ μ P.val} *
          standardCount (YoungDiagram.ofPartition μ) := by
  rw [card_words_of_tableau_pred n ⟨m, fun _ hx ↦ hx⟩ Φ]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg (· * _) (Nat.card_congr ?_)
  exact
    { toFun := fun P ↦
        ⟨⟨P.val, fun i j hij ↦ P.property.1 (i, j) ((YoungDiagram.mem_cells _).mpr hij)⟩,
          P.property.2⟩
      invFun := fun P ↦
        ⟨P.val.val, ⟨fun c hc ↦ P.val.property c.1 c.2 ((YoungDiagram.mem_cells _).mp hc),
          P.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Finite-alphabet RSK counting lemma** for words with letters in `S : Finset ℕ`. -/
theorem card_words_mem_finset_of_tableau_pred (n : ℕ) (S : Finset ℕ)
    (Φ : ∀ μ : n.Partition, SemistandardYoungTableau (YoungDiagram.ofPartition μ) → Prop) :
    Nat.card {w : List ℕ // ∃ hw : w.length = n, (∀ x ∈ w, x ∈ S) ∧
      Φ (wordRSKLengthEquiv n ⟨w, hw⟩).1 (wordRSKLengthEquiv n ⟨w, hw⟩).2.1} =
      ∑ μ : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
          (∀ c ∈ (YoungDiagram.ofPartition μ).cells, P c.1 c.2 ∈ S) ∧ Φ μ P} *
          standardCount (YoungDiagram.ofPartition μ) :=
  card_words_of_tableau_pred n
    ⟨S.sup id + 1, fun _ hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩ Φ

end Counting

/-! ### Concrete non-vacuity witnesses on `w = [2, 1, 2]` -/

section Witnesses

/-- Explicit Robinson--Schensted evaluation on `w = [2, 1, 2]`: insertion rows `[[1, 2], [2]]` and
recording lattice word `[0, 1, 0]`. -/
theorem robinsonSchensted_two_one_two :
    robinsonSchensted [2, 1, 2] = ([[1, 2], [2]], [0, 1, 0]) := by
  have h1 : robinsonSchensted [2] = ([[2]], [0]) := by
    simpa using robinsonSchensted_append_singleton ([] : List ℕ) 2
  have hb1 : (rowBump 1 [2]).2 = some 2 := by simp
  have h2 : robinsonSchensted [2, 1] = ([[1], [2]], [0, 1]) := by
    have h := robinsonSchensted_append_singleton [2] 1
    rw [h1] at h
    simpa [rowInsert_cons_of_eq_some [] hb1, rowInsertIndex_cons_of_eq_some [] hb1] using h
  have hb2 : (rowBump 2 [1]).2 = none := by simp
  have h3 := robinsonSchensted_append_singleton [2, 1] 2
  rw [h2] at h3
  simpa [rowInsert_cons_of_eq_none [[2]] hb2, rowInsertIndex_cons_of_eq_none [[2]] hb2] using h3

private theorem robinsonSchensted_two_two_one :
    robinsonSchensted [2, 2, 1] = ([[1, 2], [2]], [0, 0, 1]) := by
  have h1 : robinsonSchensted [2] = ([[2]], [0]) := by
    simpa using robinsonSchensted_append_singleton ([] : List ℕ) 2
  have hb1 : (rowBump 2 [2]).2 = none := by simp
  have h2 : robinsonSchensted [2, 2] = ([[2, 2]], [0, 0]) := by
    have h := robinsonSchensted_append_singleton [2] 2
    rw [h1] at h
    simpa [rowInsert_cons_of_eq_none [] hb1, rowInsertIndex_cons_of_eq_none [] hb1] using h
  have hb2 : (rowBump 1 [2, 2]).2 = some 2 := by simp
  have h3 := robinsonSchensted_append_singleton [2, 2] 1
  rw [h2] at h3
  simpa [rowInsert_cons_of_eq_some [] hb2, rowInsertIndex_cons_of_eq_some [] hb2] using h3

/-- Non-vacuity witness for `wordRSKEquiv` on `w = [2, 1, 2]`: verifies its shape `[2, 1]` of size
`3`, insertion rows `[[1, 2], [2]]`, recording row word `[0, 1, 0]`, cell multiplicities, entry
bounds in `{1, 2}`, and distinctness from `[2, 2, 1]` despite sharing the same insertion tableau. -/
theorem wordRSKEquiv_two_one_two :
    (wordRSKEquiv [2, 1, 2]).1.rowLens = [2, 1] ∧
      (wordRSKEquiv [2, 1, 2]).1.card = 3 ∧
      (wordRSKEquiv [2, 1, 2]).2.1.toRows = [[1, 2], [2]] ∧
      (wordRSKEquiv [2, 1, 2]).2.2.rowWord = [0, 1, 0] ∧
      (wordRSKEquiv [2, 1, 2]).2.1.content 1 = 1 ∧
      (wordRSKEquiv [2, 1, 2]).2.1.content 2 = 2 ∧
      (∀ c ∈ (wordRSKEquiv [2, 1, 2]).1.cells,
        1 ≤ (wordRSKEquiv [2, 1, 2]).2.1 c.1 c.2 ∧ (wordRSKEquiv [2, 1, 2]).2.1 c.1 c.2 ≤ 2) ∧
      (wordRSKEquiv [2, 1, 2]).2.1.toRows = (wordRSKEquiv [2, 2, 1]).2.1.toRows ∧
      wordRSKEquiv [2, 1, 2] ≠ wordRSKEquiv [2, 2, 1] := by
  refine ⟨?_, by rw [card_wordRSKEquiv_fst]; rfl,
    by rw [toRows_wordRSKEquiv_snd_fst, robinsonSchensted_two_one_two],
    by rw [rowWord_wordRSKEquiv_snd_snd, robinsonSchensted_two_one_two],
    by simp, by simp, ?_, ?_, fun h ↦ absurd (wordRSKEquiv.injective h) (by decide)⟩
  · rw [wordRSKEquiv_fst, List.rowLens_tableauShape, robinsonSchensted_two_one_two]
    rfl
  · rw [← forall_mem_word_iff_wordRSKEquiv (P := fun x ↦ 1 ≤ x ∧ x ≤ 2)]
    decide
  · rw [toRows_wordRSKEquiv_snd_fst, toRows_wordRSKEquiv_snd_fst, robinsonSchensted_two_one_two,
      robinsonSchensted_two_two_one]

end Witnesses

end Plactic
