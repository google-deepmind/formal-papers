module

public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.Schensted.Shape

/-!
# Bridges Between Row-List Tableaux, `SemistandardYoungTableau`, and `TauCeti.BoundedSSYT`

This module connects `TauCeti`'s row-list representation of semistandard Young tableaux
(`List.IsTableauRows`) with Mathlib's diagram-indexed `SemistandardYoungTableau μ` and `TauCeti`'s
alphabet-bounded `TauCeti.BoundedSSYT n μ`.

## Main declarations

* `List.IsTableauRows.map_orderEmbedding`: mapping an order embedding across the entries of a
  row-list tableau preserves `List.IsTableauRows`.
* `List.tableauRowsEquivSSYT`, `List.tableauRowsEquivSSYT_fst`, `List.tableauRowsEquivSSYT_entry`,
  `List.count_flatten_tableauRowsEquivSSYT`: canonical equivalence
  `{T : List (List ℕ) // T.IsTableauRows} ≃ Σ μ : YoungDiagram, SemistandardYoungTableau μ`
  together with shape, entry, and content compatibility.
* `List.tableauRowsEquivBoundedSSYT`, `List.tableauRowsEquivBoundedSSYT_fst`,
  `List.tableauRowsEquivBoundedSSYT_entry`: canonical equivalence
  `{T : List (List (Fin n)) // T.IsTableauRows} ≃ Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ`
  together with shape and entry compatibility.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Chapters 1--2.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its
  Applications 90, Cambridge University Press (2002), Chapter 5.
* Daniel Turaev, *Principal ideals in a plactic monoid always intersect*, arXiv:2410.11047
  (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

open List TauCeti

namespace List

section OrderEmbeddingMap

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

/-- Mapping an order embedding `e : α ↪o β` across the entries of a valid row-list tableau
preserves `List.IsTableauRows`. -/
theorem IsTableauRows.map_orderEmbedding (e : α ↪o β) {T : List (List α)} (hT : T.IsTableauRows) :
    (T.map (List.map e)).IsTableauRows := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨r, hr, hnil⟩ := List.mem_map.mp h
    exact hT.nil_notMem ((List.map_eq_nil_iff.mp hnil) ▸ hr)
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact e.sortedLE_listMap.mpr (hT.sortedLE r' hr')
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hab := hT.isRowAbove_getD i
    rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi), List.getD_eq_getElem _ _ hi] at hab
    refine ⟨by simpa using hab.length_le, fun j hu hl => ?_⟩
    simp only [List.length_map] at hu hl
    simp only [List.getElem_map]
    exact e.ltEmbedding.map_rel_iff.mpr (hab.getElem_lt j hu hl)

end OrderEmbeddingMap

section SSYTBridge

private lemma rowLen_tableauShape {α : Type*} [Preorder α] {T : List (List α)}
    (hT : T.IsTableauRows) (i : ℕ) :
    (T.tableauShape hT).rowLen i = (T.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
  by_cases hi : i < T.length
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
  · have hle : T.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ (by simp [hle]), List.getD_eq_default _ _ hle, List.length_nil]

private lemma colLen_zero_tableauShape {α : Type*} [Preorder α] {T : List (List α)}
    (hT : T.IsTableauRows) :
    (T.tableauShape hT).colLen 0 = T.length := by
  rw [← YoungDiagram.length_rowLens, List.rowLens_tableauShape, List.length_map]

private lemma mem_tableauShape_iff_getElem {α : Type*} [Preorder α] {T : List (List α)}
    {hT : T.IsTableauRows} {i j : ℕ} :
    (i, j) ∈ T.tableauShape hT ↔ ∃ (hi : i < T.length), j < T[i].length := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_tableauShape]
  by_cases hi : i < T.length
  · simp [hi]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), List.length_nil]
    simp [hi]

private def toSSYT {μ : YoungDiagram} (T : {T : List (List ℕ) // T.IsTableauRows})
    (hμ : T.val.tableauShape T.property = μ) : SemistandardYoungTableau μ where
  entry i j := if (i, j) ∈ μ then (T.val.getD i []).getD j 0 else 0
  row_weak' {i j₁ j₂} hj hmem := by
    have hm1 : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hmem
    simp only [hm1, hmem, ite_true]
    subst hμ
    obtain ⟨hi, hj₂⟩ := mem_tableauShape_iff_getElem.mp hmem
    have hj₁ : j₁ < T.val[i].length := hj.trans hj₂
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj₁,
      List.getD_eq_getElem _ _ hj₂]
    exact (T.property.sortedLE T.val[i] (List.getElem_mem hi)).getElem_le_getElem_of_le hj.le
  col_strict' {i₁ i₂ j} hi hmem := by
    have hm1 : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hmem
    simp only [hm1, hmem, ite_true]
    subst hμ
    obtain ⟨hi₂, hj₂⟩ := mem_tableauShape_iff_getElem.mp hmem
    obtain ⟨hi₁, hj₁⟩ := mem_tableauShape_iff_getElem.mp hm1
    rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂,
      List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂]
    have hchain : ∀ (k a : ℕ) (hb : a + k + 1 < T.val.length),
        (T.val[a]'(by omega)).IsRowAbove T.val[a + k + 1] := by
      intro k
      induction k with
      | zero =>
        intro a hb
        have hstep := T.property.isRowAbove_getD a
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hb] at hstep
        exact hstep
      | succ k ih =>
        intro a hb
        have h1 := ih a (by omega)
        have h2 := T.property.isRowAbove_getD (a + k + 1)
        rw [List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by omega : a + k + 1 + 1 < T.val.length)] at h2
        simpa only [Nat.add_assoc] using h1.trans h2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
    have hik : i₂ = i₁ + k + 1 := by omega
    subst hik
    exact (hchain k i₁ hi₂).getElem_lt j hj₁ hj₂
  zeros' {_ _} hmem := by simp [hmem]

private lemma toSSYT_apply {μ : YoungDiagram} (T : {T : List (List ℕ) // T.IsTableauRows})
    (hμ : T.val.tableauShape T.property = μ) (i j : ℕ) :
    toSSYT T hμ i j = if (i, j) ∈ μ then (T.val.getD i []).getD j 0 else 0 := rfl

private def ofSSYT (μ : YoungDiagram) (S : SemistandardYoungTableau μ) :
    {T : List (List ℕ) // T.IsTableauRows} :=
  ⟨(List.range (μ.colLen 0)).map (fun i => (List.range (μ.rowLen i)).map (S i)), by
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
      rw [List.mem_range] at hi
      have hpos : 0 < μ.rowLen i :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
      have := congrArg List.length heq
      simp only [List.length_map, List.length_range, List.length_nil] at this
      omega
    · intro row hrow
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
      rw [List.sortedLE_iff_getElem_le_getElem_of_le]
      intro j₁ j₂ hj₁ hj₂ hle
      simp only [List.length_map, List.length_range] at hj₂
      simp only [List.getElem_map, List.getElem_range]
      exact S.row_weak_of_le hle (YoungDiagram.mem_iff_lt_rowLen.mpr hj₂)
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      refine ⟨by simpa using μ.rowLen_anti i (i + 1) (Nat.le_succ i), fun j hu hl => ?_⟩
      simp only [List.length_map, List.length_range] at hu hl
      simp only [List.getElem_map, List.getElem_range]
      exact S.col_strict (Nat.lt_succ_self i) (YoungDiagram.mem_iff_lt_rowLen.mpr hl)⟩

private lemma tableauShape_ofSSYT {μ : YoungDiagram} (S : SemistandardYoungTableau μ) :
    (ofSSYT μ S).val.tableauShape (ofSSYT μ S).property = μ := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [rowLen_tableauShape]
  by_cases hi : i < μ.colLen 0
  · rw [List.getD_eq_getElem _ _ (by simp [ofSSYT, hi])]
    simp [ofSSYT]
  · rw [List.getD_eq_default _ _ (by simp [ofSSYT, Nat.le_of_not_lt hi]), List.length_nil]
    exact (YoungDiagram.rowLen_eq_zero_iff.mpr (Nat.le_of_not_lt hi)).symm

private lemma ssyt_heq {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    {S₁ : SemistandardYoungTableau μ₁} {S₂ : SemistandardYoungTableau μ₂}
    (heq : ∀ i j, S₁ i j = S₂ i j) : S₁ ≍ S₂ := by
  subst h
  exact heq_of_eq (SemistandardYoungTableau.ext heq)

/-- Canonical equivalence between valid tableaux `List.IsTableauRows` over `ℕ` and pairs
`⟨μ, S⟩` of a Young diagram and a Mathlib `SemistandardYoungTableau μ`. -/
def tableauRowsEquivSSYT :
    {T : List (List ℕ) // T.IsTableauRows} ≃ Σ μ : YoungDiagram, SemistandardYoungTableau μ where
  toFun T := ⟨T.val.tableauShape T.property, toSSYT T rfl⟩
  invFun p := ofSSYT p.1 p.2
  left_inv T := by
    apply Subtype.ext
    have hlen : (T.val.tableauShape T.property).colLen 0 = T.val.length :=
      colLen_zero_tableauShape T.property
    refine List.ext_get (by simp [ofSSYT, hlen]) fun i hi₁ hi₂ => ?_
    have hrlen : (T.val.tableauShape T.property).rowLen i = T.val[i].length := by
      rw [rowLen_tableauShape, List.getD_eq_getElem _ _ hi₂]
    refine List.ext_get (by simp [ofSSYT, hrlen]) fun j hj₁ hj₂ => ?_
    have hjlt : j < (T.val.tableauShape T.property).rowLen i := by simpa [ofSSYT] using hj₁
    have hmem : (i, j) ∈ T.val.tableauShape T.property := YoungDiagram.mem_iff_lt_rowLen.mpr hjlt
    have hj₂' : j < T.val[i].length := by simpa [List.get_eq_getElem] using hj₂
    change (ofSSYT (T.val.tableauShape T.property) (toSSYT T rfl)).val[i][j] = T.val[i][j]
    simp only [ofSSYT, List.getElem_map, List.getElem_range]
    rw [toSSYT_apply, ite_eq_left hmem, List.getD_eq_getElem _ _ hi₂,
      List.getD_eq_getElem _ _ hj₂']
  right_inv := by
    rintro ⟨μ, S⟩
    have hsh := tableauShape_ofSSYT S
    refine Sigma.ext hsh (ssyt_heq hsh fun i j => ?_)
    rw [toSSYT_apply]
    by_cases hij : (i, j) ∈ μ
    · have hij' : (i, j) ∈ (ofSSYT μ S).val.tableauShape (ofSSYT μ S).property := by rwa [hsh]
      have hi : i < μ.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hij
      have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
      have hi' : i < (ofSSYT μ S).val.length := by simp [ofSSYT, hi]
      have hj' : j < ((ofSSYT μ S).val[i]).length := by simp [ofSSYT, hj]
      rw [ite_eq_left hij', List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
      simp [ofSSYT]
    · have hij' : (i, j) ∉ (ofSSYT μ S).val.tableauShape (ofSSYT μ S).property := by rwa [hsh]
      rw [ite_eq_right hij', S.zeros hij]

/-- The Young diagram component of `List.tableauRowsEquivSSYT T` equals `T.1.tableauShape T.2`. -/
@[simp]
theorem tableauRowsEquivSSYT_fst (T : {T : List (List ℕ) // T.IsTableauRows}) :
    (tableauRowsEquivSSYT T).1 = T.val.tableauShape T.property := by
  dsimp only [tableauRowsEquivSSYT]
  rfl

/-- Entry evaluation for `(List.tableauRowsEquivSSYT T).2`. -/
theorem tableauRowsEquivSSYT_entry (T : {T : List (List ℕ) // T.IsTableauRows}) (i j : ℕ) :
    (tableauRowsEquivSSYT T).2 i j =
      if (i, j) ∈ T.val.tableauShape T.property then (T.val.getD i []).getD j 0 else 0 := by
  dsimp only [tableauRowsEquivSSYT]
  rfl

private lemma card_filter_getD_eq_count (row : List ℕ) (x : ℕ) :
    ((Finset.range row.length).filter fun j => row.getD j 0 = x).card = row.count x := by
  rw [Finset.card_filter]
  induction row with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.count_cons]
    simp only [List.getD_cons_succ, ih, beq_iff_eq]

/-- The multiplicity of `x : ℕ` in `T.1.flatten` equals `SemistandardYoungTableau.content` of
`(List.tableauRowsEquivSSYT T).2` at `x`. -/
theorem count_flatten_tableauRowsEquivSSYT (T : {T : List (List ℕ) // T.IsTableauRows}) (x : ℕ) :
    (tableauRowsEquivSSYT T).2.content x = T.val.flatten.count x := by
  classical
  rw [SemistandardYoungTableau.content_apply]
  change ((T.val.tableauShape T.property).cells.filter fun c => toSSYT T rfl c.1 c.2 = x).card =
    T.val.flatten.count x
  have hflat : T.val.flatten.count x =
    ∑ i ∈ Finset.range T.val.length, (T.val.getD i []).count x := by
    have go : ∀ (rows : List (List ℕ)),
        rows.flatten.count x = ∑ i ∈ Finset.range rows.length, (rows.getD i []).count x := by
      intro rows
      induction rows with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatten_cons, List.count_append, List.length_cons,
          Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
        rw [ih, Nat.add_comm]
    exact go T.val
  rw [hflat]
  have hcells : ((T.val.tableauShape T.property).cells.filter fun c =>
      toSSYT T rfl c.1 c.2 = x).card =
      ∑ i ∈ Finset.range T.val.length,
        ((Finset.range (T.val.getD i []).length).filter fun j =>
          (T.val.getD i []).getD j 0 = x).card := by
    have hinj : (T.val.tableauShape T.property).cells.filter
        (fun c => toSSYT T rfl c.1 c.2 = x) =
        (Finset.range T.val.length).biUnion fun i =>
          ((Finset.range (T.val.getD i []).length).filter
            (fun j => (T.val.getD i []).getD j 0 = x)).map
            ⟨fun j => (i, j), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_map]
      constructor
      · rintro ⟨hm, heq⟩
        obtain ⟨hi, hj⟩ := mem_tableauShape_iff_getElem.mp hm
        have hj' : j < (T.val.getD i []).length := by
          rw [List.getD_eq_getElem _ _ hi]
          exact hj
        refine ⟨i, hi, j, ⟨hj', ?_⟩, rfl⟩
        rw [toSSYT_apply, ite_eq_left hm] at heq
        exact heq
      · rintro ⟨i', hi', j', ⟨hj', heq⟩, hpair⟩
        change (i', j') = (i, j) at hpair
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        have hj'' : j' < T.val[i'].length := by
          rw [List.getD_eq_getElem _ _ hi'] at hj'
          exact hj'
        have hm : (i', j') ∈ T.val.tableauShape T.property :=
          mem_tableauShape_iff_getElem.mpr ⟨hi', hj''⟩
        refine ⟨hm, ?_⟩
        rw [toSSYT_apply, ite_eq_left hm]
        exact heq
    rw [hinj, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => Finset.card_map _
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun ⟨a, b⟩ his hjs => ?_
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range] at his hjs
      rcases his with ⟨_, _, hpair1⟩
      rcases hjs with ⟨_, _, hpair2⟩
      exact hij ((Prod.ext_iff.mp hpair1).1.trans (Prod.ext_iff.mp hpair2).1.symm)
  rw [hcells]
  refine Finset.sum_congr rfl fun i _ => card_filter_getD_eq_count (T.val.getD i []) x

private def ofBoundedSSYT {n : ℕ} (μ : YoungDiagram) (S : TauCeti.BoundedSSYT n μ) :
    {T : List (List (Fin n)) // T.IsTableauRows} :=
  ⟨(List.range (μ.colLen 0)).map (fun i =>
    (List.finRange (μ.rowLen i)).map (fun j : Fin (μ.rowLen i) =>
      ⟨S.val i j, S.property i j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩)), by
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
      rw [List.mem_range] at hi
      have hpos : 0 < μ.rowLen i :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
      have := congrArg List.length heq
      simp only [List.length_map, List.length_finRange, List.length_nil] at this
      omega
    · intro row hrow
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
      rw [List.sortedLE_iff_getElem_le_getElem_of_le]
      intro j₁ j₂ hj₁ hj₂ hle
      simp only [List.length_map, List.length_finRange] at hj₂
      simp only [List.getElem_map, List.getElem_finRange]
      exact Fin.mk_le_mk.mpr (S.val.row_weak_of_le hle (YoungDiagram.mem_iff_lt_rowLen.mpr hj₂))
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      refine ⟨by simpa using μ.rowLen_anti i (i + 1) (Nat.le_succ i), fun j hu hl => ?_⟩
      simp only [List.length_map, List.length_finRange] at hu hl
      simp only [List.getElem_map, List.getElem_finRange]
      exact Fin.mk_lt_mk.mpr (S.val.col_strict (Nat.lt_succ_self i)
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa [List.getElem_range] using hl)))⟩

private lemma boundedSSYT_heq {n : ℕ} {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    {b₁ : TauCeti.BoundedSSYT n μ₁} {b₂ : TauCeti.BoundedSSYT n μ₂}
    (heq : ∀ i j, b₁.val i j = b₂.val i j) : b₁ ≍ b₂ := by
  subst h
  exact heq_of_eq (Subtype.ext (SemistandardYoungTableau.ext heq))

private lemma isTableauRows_map_finVal {n : ℕ} {T : List (List (Fin n))} (hT : T.IsTableauRows) :
    (T.map (List.map Fin.val)).IsTableauRows :=
  hT.map_orderEmbedding (OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono)

private lemma tableauShape_map_finVal {n : ℕ} {T : List (List (Fin n))} (hT : T.IsTableauRows) :
    (T.map (List.map Fin.val)).tableauShape (isTableauRows_map_finVal hT) =
      T.tableauShape hT := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [rowLen_tableauShape, rowLen_tableauShape]
  by_cases hi : i < T.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi,
      List.getElem_map, List.length_map]
  · have hle : T.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ (by simp [hle]), List.getD_eq_default _ _ hle]
    rfl

/-- Canonical equivalence between valid tableaux `List.IsTableauRows` over `Fin n` and pairs
`⟨μ, S⟩` of a Young diagram and a `TauCeti.BoundedSSYT n μ`. -/
def tableauRowsEquivBoundedSSYT (n : ℕ) :
    {T : List (List (Fin n)) // T.IsTableauRows} ≃
      Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ where
  toFun T :=
    let Tnat : {T : List (List ℕ) // T.IsTableauRows} :=
      ⟨T.val.map (List.map Fin.val), isTableauRows_map_finVal T.property⟩
    ⟨Tnat.val.tableauShape Tnat.property, ⟨toSSYT Tnat rfl, fun i j hij => by
      obtain ⟨hi, hj⟩ := mem_tableauShape_iff_getElem.mp hij
      rw [toSSYT_apply, ite_eq_left hij, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj]
      simp only [Tnat, List.getElem_map]
      exact Fin.isLt _⟩⟩
  invFun p := ofBoundedSSYT p.1 p.2
  left_inv T := by
    apply Subtype.ext
    have hlen : ((T.val.map (List.map Fin.val)).tableauShape
        (isTableauRows_map_finVal T.property)).colLen 0 = T.val.length := by
      rw [colLen_zero_tableauShape, List.length_map]
    refine List.ext_get (by simp [ofBoundedSSYT, hlen]) fun i hi₁ hi₂ => ?_
    have hrlen : ((T.val.map (List.map Fin.val)).tableauShape
        (isTableauRows_map_finVal T.property)).rowLen i = T.val[i].length := by
      rw [rowLen_tableauShape, List.getD_eq_getElem _ _ (by simp [hi₂]), List.getElem_map,
        List.length_map]
    refine List.ext_get (by simp [ofBoundedSSYT, hrlen]) fun j hj₁ hj₂ => ?_
    have hjlt : j < ((T.val.map (List.map Fin.val)).tableauShape
        (isTableauRows_map_finVal T.property)).rowLen i := by
      simpa [ofBoundedSSYT] using hj₁
    have hmem : (i, j) ∈ (T.val.map (List.map Fin.val)).tableauShape
        (isTableauRows_map_finVal T.property) :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hjlt
    have hi' : i < (T.val.map (List.map Fin.val)).length := by simp [hi₂]
    have hj' : j < ((T.val.map (List.map Fin.val))[i]).length := by
      simpa [List.get_eq_getElem] using hj₂
    apply Fin.ext
    change (ofBoundedSSYT _ _).val[i][j].val = T.val[i][j].val
    simp only [ofBoundedSSYT, List.getElem_map, List.getElem_range, List.getElem_finRange]
    change (toSSYT ⟨T.val.map (List.map Fin.val), isTableauRows_map_finVal T.property⟩ rfl) i j =
      (T.val[i][j]).val
    rw [toSSYT_apply, ite_eq_left hmem, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
    simp
  right_inv := by
    rintro ⟨μ, S⟩
    have hnat : ((ofBoundedSSYT μ S).val.map (List.map Fin.val)) = (ofSSYT μ S.val).val := by
      refine List.ext_get (by simp [ofBoundedSSYT, ofSSYT]) fun i hi₁ hi₂ => ?_
      refine List.ext_get (by simp [ofBoundedSSYT, ofSSYT]) fun j hj₁ hj₂ => ?_
      simp [ofBoundedSSYT, ofSSYT]
    have hsh : ((ofBoundedSSYT μ S).val.map (List.map Fin.val)).tableauShape
        (isTableauRows_map_finVal (ofBoundedSSYT μ S).property) = μ := by
      apply YoungDiagram.rowLen_injective
      funext i
      rw [rowLen_tableauShape]
      simp only [hnat]
      rw [← rowLen_tableauShape (ofSSYT μ S.val).property i, tableauShape_ofSSYT S.val]
    refine Sigma.ext hsh (boundedSSYT_heq hsh fun i j => ?_)
    change (toSSYT ⟨(ofBoundedSSYT μ S).val.map (List.map Fin.val),
      isTableauRows_map_finVal (ofBoundedSSYT μ S).property⟩ rfl) i j = S.val i j
    rw [toSSYT_apply]
    by_cases hij : (i, j) ∈ μ
    · have hij' : (i, j) ∈ ((ofBoundedSSYT μ S).val.map (List.map Fin.val)).tableauShape
          (isTableauRows_map_finVal (ofBoundedSSYT μ S).property) := by rwa [hsh]
      have hi : i < μ.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hij
      have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
      have hi' : i < ((ofBoundedSSYT μ S).val.map (List.map Fin.val)).length := by
        simp [ofBoundedSSYT, hi]
      have hj' : j < (((ofBoundedSSYT μ S).val.map (List.map Fin.val))[i]).length := by
        simp [ofBoundedSSYT, hj]
      rw [ite_eq_left hij', List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
      simp [ofBoundedSSYT]
    · have hij' : (i, j) ∉ ((ofBoundedSSYT μ S).val.map (List.map Fin.val)).tableauShape
          (isTableauRows_map_finVal (ofBoundedSSYT μ S).property) := by rwa [hsh]
      rw [ite_eq_right hij', S.val.zeros hij]

/-- The Young diagram component of `List.tableauRowsEquivBoundedSSYT n T` equals
`T.1.tableauShape T.2`. -/
@[simp]
theorem tableauRowsEquivBoundedSSYT_fst (n : ℕ)
    (T : {T : List (List (Fin n)) // T.IsTableauRows}) :
    (tableauRowsEquivBoundedSSYT n T).1 = T.val.tableauShape T.property := by
  dsimp only [tableauRowsEquivBoundedSSYT]
  exact tableauShape_map_finVal T.property

/-- Entry evaluation for `(List.tableauRowsEquivBoundedSSYT n T).2`. -/
theorem tableauRowsEquivBoundedSSYT_entry (n : ℕ)
    (T : {T : List (List (Fin n)) // T.IsTableauRows}) (i j : ℕ) :
    (tableauRowsEquivBoundedSSYT n T).2.val i j =
      if (i,
        j) ∈ T.val.tableauShape T.property then ((T.val.getD i []).map Fin.val).getD j 0 else 0 :=
        by
  change (toSSYT ⟨T.val.map (List.map Fin.val), isTableauRows_map_finVal T.property⟩ rfl) i j = _
  rw [toSSYT_apply, tableauShape_map_finVal T.property]
  by_cases hm : (i, j) ∈ T.val.tableauShape T.property
  · rw [ite_eq_left hm, ite_eq_left hm]
    obtain ⟨hi, _⟩ := mem_tableauShape_iff_getElem.mp hm
    have hrow : (T.val.map (List.map Fin.val)).getD i [] = (T.val.getD i []).map Fin.val := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi, List.getElem_map]
    rw [hrow]
  · rw [ite_eq_right hm, ite_eq_right hm]

end SSYTBridge

end List
