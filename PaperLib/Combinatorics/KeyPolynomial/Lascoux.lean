module

public import PaperLib.Combinatorics.KeyPolynomial.ReverseTableau

/-!
# Composition Key Tableaux, Lascoux Tableau Sets, and Lascoux Polynomials

This module builds on `PaperLib.Combinatorics.KeyPolynomial.ReverseTableau` to develop
sorted partition shapes `KeyPolynomial.compShape`, key tableaux `KeyPolynomial.keyTableau`,
computable finite sets of left-key-bounded tableaux `KeyPolynomial.rssytOfComp` and
`KeyPolynomial.rsvtOfComp`, the tableau generating-function formulas for key polynomials
(`KeyPolynomial.rssytKeyPolynomial`) and $\beta$-Grothendieck Lascoux polynomials
(`KeyPolynomial.lascouxPolynomial`), specialization at $\beta = 0$, antitone evaluation, and
concrete cardinality examples for $\alpha = (0, 2, 1)$.

## Main declarations

- `KeyPolynomial.sortDesc`, `KeyPolynomial.compShape`,
  `KeyPolynomial.colLen_compShape`, `KeyPolynomial.card_compShape`: decreasing rearrangement of a
  weak composition `α : Fin n → ℕ` and its sorted Young diagram shape $\alpha^+$.
- `KeyPolynomial.keyTableau`, `KeyPolynomial.compWeight_keyTableau`,
  `KeyPolynomial.keyTableau_injective`, `KeyPolynomial.leftKey_keyTableau`,
  `KeyPolynomial.rssyt_leftKey_eq_keyTableau`, `KeyPolynomial.leftKey_eq_keyTableau`: the key
  tableau $\mathrm{key}(\alpha)$ and characterization of left keys as key tableaux.
- `KeyPolynomial.rssytOfComp`, `KeyPolynomial.rsvtOfComp`, `KeyPolynomial.mem_rssytOfComp_iff`,
  `KeyPolynomial.mem_rsvtOfComp_iff`, `KeyPolynomial.rssytOfComp_of_antitone`,
  `KeyPolynomial.rsvtOfComp_of_antitone`: computable finite sets of reverse semistandard and
  reverse set-valued tableaux bounded by $\mathrm{key}(\alpha)$ under the left-key order.
- `KeyPolynomial.rssytKeyPolynomial`, `KeyPolynomial.lascouxPolynomial`,
  `KeyPolynomial.lascouxPolynomial_zero`, `KeyPolynomial.lascouxPolynomial_of_antitone`,
  `KeyPolynomial.card_rssytOfComp_zero_two_one`, `KeyPolynomial.card_rsvtOfComp_zero_two_one`:
  tableau formulas for key and Lascoux polynomials, specialization at $\beta = 0$, antitone
  evaluation, and concrete cardinality examples for `![0, 2, 1]`.

## References

* Jianping Pan, Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued
  tableaux*, arXiv:2206.08993 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KeyPolynomial

section KeyTableauxAndLascoux

variable {n : ℕ}

/-- Decreasing rearrangement of a weak composition `α : Fin n → ℕ`. -/
@[expose]
def sortDesc (α : Fin n → ℕ) : Fin n → ℕ := α ∘ Tuple.sortDesc α

theorem sortDesc_def (α : Fin n → ℕ) : sortDesc α = α ∘ Tuple.sortDesc α := rfl

theorem antitone_sortDesc (α : Fin n → ℕ) : Antitone (sortDesc α) := Tuple.antitone_sortDesc α

@[simp] theorem sum_sortDesc (α : Fin n → ℕ) : ∑ i, sortDesc α i = ∑ i, α i :=
  Equiv.sum_comp (Tuple.sortDesc α) α

/-- The partition Young diagram $\alpha^+$ associated to a weak composition `α : Fin n → ℕ`. -/
@[expose]
def compShape (α : Fin n → ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (sortDesc α) (antitone_sortDesc α)

theorem compShape_def (α : Fin n → ℕ) :
    compShape α = YoungDiagram.ofRowLensFin (sortDesc α) (antitone_sortDesc α) := rfl

@[simp] theorem rowLen_compShape (α : Fin n → ℕ) (i : Fin n) :
    (compShape α).rowLen i = sortDesc α i :=
  YoungDiagram.rowLen_ofRowLensFin (sortDesc α) (antitone_sortDesc α) i

@[simp] theorem rowLen_compShape_of_le (α : Fin n → ℕ) {i : ℕ} (hi : n ≤ i) :
    (compShape α).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (sortDesc α) (antitone_sortDesc α) hi

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDescList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDescList xs)

private lemma perm_insertDesc (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortedGE_insertDesc {x : ℕ} {l : List ℕ} (hl : l.SortedGE) :
    (insertDesc x l).SortedGE := by
  induction l with
  | nil => simp [insertDesc, List.sortedGE_cons, List.sortedGE_nil]
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs with hyx
    · rw [List.sortedGE_cons]
      refine ⟨fun z hz ↦ ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hyx
      · exact ((List.sortedGE_cons.mp hl).1 z hzys).trans hyx
    · rw [List.sortedGE_cons] at hl ⊢
      refine ⟨fun z hz ↦ ?_, ih hl.2⟩
      rw [(perm_insertDesc x ys).mem_iff, List.mem_cons] at hz
      rcases hz with rfl | hzys
      · exact Nat.le_of_not_ge hyx
      · exact hl.1 z hzys

private lemma perm_sortDescList (l : List ℕ) : (sortDescList l).Perm l := by
  induction l with
  | nil => simp [sortDescList]
  | cons x xs ih => exact (perm_insertDesc x _).trans (ih.cons x)

private lemma sortedGE_sortDescList (l : List ℕ) : (sortDescList l).SortedGE := by
  induction l with
  | nil => exact List.sortedGE_nil
  | cons x xs ih => exact sortedGE_insertDesc ih

private def compShapeRaw (α : Fin n → ℕ) : YoungDiagram :=
  let w := sortDescList (List.ofFn α)
  { cells := (Finset.range w.length).biUnion fun i ↦ ({i} : Finset ℕ) ×ˢ Finset.range (w.getD i 0)
    isLowerSet := by
      rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hcell
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
        Finset.mem_singleton] at hcell ⊢
      rcases hcell with ⟨_, hi₂, rfl, hj₂⟩
      have hi₁ : i₁ < (sortDescList (List.ofFn α)).length := lt_of_le_of_lt hi hi₂
      refine ⟨i₁, hi₁, rfl, lt_of_le_of_lt hj (hj₂.trans_le ?_)⟩
      rw [List.getD_eq_getElem _ _ hi₂, List.getD_eq_getElem _ _ hi₁]
      exact (sortedGE_sortDescList (List.ofFn α)).getElem_ge_getElem_of_le hi }

private lemma compShapeRaw_eq_compShape (α : Fin n → ℕ) : compShapeRaw α = compShape α := by
  have hm : sortDescList (List.ofFn α) = List.ofFn (sortDesc α) :=
    List.Perm.eq_of_sortedGE (sortedGE_sortDescList _) (antitone_sortDesc α).sortedGE_ofFn
      ((perm_sortDescList (List.ofFn α)).trans ((Tuple.sortDesc α).ofFn_comp_perm α).symm)
  ext ⟨i, j⟩
  simp only [compShapeRaw, hm, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
    Finset.mem_singleton, List.length_ofFn, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨_, hi, rfl, hj⟩
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn] at hj
    exact (rowLen_compShape α ⟨i, hi⟩).symm ▸ hj
  · intro hj
    by_cases hi : i < n
    · have hj' : j < sortDesc α ⟨i, hi⟩ := rowLen_compShape α ⟨i, hi⟩ ▸ hj
      refine ⟨i, hi, rfl, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
      exact hj'
    · rw [rowLen_compShape_of_le α (Nat.le_of_not_lt hi)] at hj
      exact absurd hj (Nat.not_lt_zero j)

/-- Length of column `j` in `compShape α`: the number of coordinates `r : Fin n` with `j < α r`. -/
theorem colLen_compShape (α : Fin n → ℕ) (j : ℕ) :
    (compShape α).colLen j = (Finset.univ.filter fun r : Fin n ↦ j < α r).card := by
  have hk_eq : (Finset.univ.filter fun i : Fin n ↦ j < sortDesc α i).card =
      (Finset.univ.filter fun r : Fin n ↦ j < α r).card :=
    Finset.card_equiv (Tuple.sortDesc α) fun i ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, sortDesc_def]
      simp only [Finset.mem_univ, true_and, Function.comp_apply]
  set k := (Finset.univ.filter fun i : Fin n ↦ j < sortDesc α i).card
  rw [← hk_eq]
  have hk_le : k ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  have hiff : ∀ i : ℕ, i < (compShape α).colLen j ↔ i < k := fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < n
    · have hrow := rowLen_compShape α ⟨i, hi⟩
      dsimp only at hrow
      rw [hrow, ← Tuple.lt_card_gt_iff_apply_gt_of_antitone (antitone_sortDesc α)]
    · rw [rowLen_compShape_of_le α (Nat.le_of_not_lt hi)]; omega
  have h₁ := hiff ((compShape α).colLen j); have h₂ := hiff k; omega

@[simp] theorem card_compShape (α : Fin n → ℕ) : (compShape α).card = ∑ i, α i := by
  rw [compShape_def, YoungDiagram.card_ofRowLensFin, sum_sortDesc]

/-- The key tableau $\mathrm{key}(\alpha)$ of shape `compShape α`, whose `j`-th column consists of
all row indices `r : Fin n` with `j < α r` arranged in strictly decreasing order. -/
def keyTableau (α : Fin n → ℕ) : ReverseSemistandardTableau :=
  ReverseSemistandardTableau.ofColSets (compShapeRaw α)
    (fun j ↦ (Finset.univ.filter fun r : Fin n ↦ j < α r).map Fin.valEmbedding)
    (fun j ↦ by rw [compShapeRaw_eq_compShape, Finset.card_map, colLen_compShape])
    (fun j ↦ Finset.map_subset_map.mpr fun _ hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_succ_lt (Finset.mem_filter.mp hr).2⟩)

@[simp] theorem keyTableau_shape (α : Fin n → ℕ) : (keyTableau α).shape = compShape α :=
  (ReverseSemistandardTableau.ofColSets_shape _ _ _ _).trans (compShapeRaw_eq_compShape α)

theorem colSet_keyTableau (α : Fin n → ℕ) (j : ℕ) :
    (keyTableau α).colSet j =
      (Finset.univ.filter fun r : Fin n ↦ j < α r).map Fin.valEmbedding :=
  ReverseSemistandardTableau.colSet_ofColSets _ _ _ _ j

private lemma colSet_keyTableau_subset_succ (α : Fin n → ℕ) (j : ℕ) :
    (keyTableau α).colSet (j + 1) ⊆ (keyTableau α).colSet j := by
  rw [colSet_keyTableau, colSet_keyTableau]
  exact Finset.map_subset_map.mpr fun _ hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_succ_lt (Finset.mem_filter.mp hr).2⟩

/-- The composition weight of `keyTableau α` recovers `α`. -/
@[simp] theorem compWeight_keyTableau (α : Fin n → ℕ) : (keyTableau α).compWeight n = α := by
  ext r; rw [ReverseSemistandardTableau.compWeight_apply]
  have hiff : ∀ j : ℕ, j < (keyTableau α).weight r.val ↔ j < α r := fun j ↦ by
    rw [← ReverseSemistandardTableau.mem_colSet_iff_lt_weight_of_nested
      (colSet_keyTableau_subset_succ α), colSet_keyTableau]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨r', hj, hrr'⟩ ↦ (Fin.ext hrr' : r' = r) ▸ hj, fun hj ↦ ⟨r, hj, rfl⟩⟩
  have h₁ := hiff ((keyTableau α).weight r.val); have h₂ := hiff (α r); omega

/-- `keyTableau` is injective on weak compositions `Fin n → ℕ`. -/
theorem keyTableau_injective : Function.Injective (keyTableau (n := n)) := fun α β h ↦ by
  rw [← compWeight_keyTableau α, h, compWeight_keyTableau]

/-- Every key tableau is fixed by Willis's left-key operator. -/
@[simp] theorem leftKey_keyTableau (α : Fin n → ℕ) : (keyTableau α).leftKey = keyTableau α :=
  ReverseSemistandardTableau.leftKey_eq_self_of_nested (colSet_keyTableau_subset_succ α)

@[simp] theorem shiftLeft_keyTableau (α : Fin n → ℕ) :
    (keyTableau α).shiftLeft = keyTableau (fun r ↦ α r - 1) := by
  have hcol : ∀ j, (keyTableau α).shiftLeft.colSet j =
      (keyTableau (fun r ↦ α r - 1)).colSet j := fun j ↦ by
    rw [ReverseSemistandardTableau.colSet_shiftLeft, colSet_keyTableau, colSet_keyTableau]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  refine ReverseSemistandardTableau.eq_of_shape_eq_of_colSet_eq
    (YoungDiagram.eq_of_colLen_eq fun j ↦ ?_) hcol
  rw [← ReverseSemistandardTableau.card_colSet ((keyTableau α).shiftLeft), hcol j,
    ReverseSemistandardTableau.card_colSet]

private lemma colSet_rssyt_leftKey_eq {T : ReverseSemistandardTableau}
    (h : ∀ i j, (i, j) ∈ T.shape → T.entry i j < n) (j : ℕ) :
    T.leftKey.colSet j = (keyTableau (T.leftKey.compWeight n)).colSet j := by
  rw [colSet_keyTableau]; ext x
  rw [ReverseSemistandardTableau.mem_colSet_iff_lt_weight_of_nested T.colSet_leftKey_subset_succ]
  refine ⟨fun hj ↦ ?_, fun hx ↦ ?_⟩
  · have hx0 : x ∈ T.colSet 0 := T.colSet_leftKey_subset_zero j
      ((ReverseSemistandardTableau.mem_colSet_iff_lt_weight_of_nested
        T.colSet_leftKey_subset_succ x j).mpr hj)
    rcases ReverseSemistandardTableau.mem_colSet_iff.mp hx0 with ⟨i, hi, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨T.entry i 0, h i 0 hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  · rcases Finset.mem_map.mp hx with ⟨_, hr, rfl⟩
    exact (Finset.mem_filter.mp hr).2

/-- If a reverse semistandard Young tableau `T` has all entries `< n`, then `compShape` of
`T.leftKey.compWeight n` equals `T.shape`. -/
theorem compShape_compWeight_rssyt_leftKey {T : ReverseSemistandardTableau}
    (h : ∀ i j, (i, j) ∈ T.shape → T.entry i j < n) :
    compShape (T.leftKey.compWeight n) = T.shape := by
  refine YoungDiagram.eq_of_colLen_eq fun j ↦ ?_
  rw [← keyTableau_shape, ← ReverseSemistandardTableau.card_colSet, ← colSet_rssyt_leftKey_eq h j,
    ReverseSemistandardTableau.card_colSet, T.leftKey_shape]

/-- If a reverse semistandard Young tableau `T` has all entries `< n`, then `T.leftKey` is the key
tableau of `T.leftKey.compWeight n`. -/
theorem rssyt_leftKey_eq_keyTableau {T : ReverseSemistandardTableau}
    (h : ∀ i j, (i, j) ∈ T.shape → T.entry i j < n) :
    T.leftKey = keyTableau (T.leftKey.compWeight n) :=
  ReverseSemistandardTableau.eq_of_shape_eq_of_colSet_eq
    (by rw [T.leftKey_shape, keyTableau_shape, compShape_compWeight_rssyt_leftKey h])
    (colSet_rssyt_leftKey_eq h)

/-- If a reverse set-valued tableau `T` has all entries `< n`, then `compShape` of
`T.leftKey.compWeight n` equals `T.shape`. -/
theorem compShape_compWeight_leftKey {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    compShape (T.leftKey.compWeight n) = T.shape :=
  compShape_compWeight_rssyt_leftKey fun i j hij ↦
    h i j (T.leadingTableau.entry i j) (T.leadingTableau_entry_mem hij)

/-- Every reverse set-valued tableau `T` with entries `< n` has a key tableau as its left key:
`T.leftKey = keyTableau (T.leftKey.compWeight n)`. -/
theorem leftKey_eq_keyTableau {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    T.leftKey = keyTableau (T.leftKey.compWeight n) :=
  rssyt_leftKey_eq_keyTableau fun i j hij ↦
    h i j (T.leadingTableau.entry i j) (T.leadingTableau_entry_mem hij)

theorem rssyt_shape_eq_compShape_of_leftKey_le {α : Fin n → ℕ} {T : ReverseSemistandardTableau}
    (h : T.leftKey ≤ keyTableau α) : T.shape = compShape α := by
  have hsh := (ReverseSemistandardTableau.le_def.mp h).1
  rwa [T.leftKey_shape, keyTableau_shape] at hsh

theorem rssyt_entry_lt_of_leftKey_le {α : Fin n → ℕ} {T : ReverseSemistandardTableau}
    (h : T.leftKey ≤ keyTableau α) {i j : ℕ} (hij : (i, j) ∈ T.shape) :
    T.entry i j < n := by
  have hle : T ≤ keyTableau α := T.le_leftKey.trans h
  have hij' : (i, j) ∈ (keyTableau α).shape := (ReverseSemistandardTableau.le_def.mp hle).1 ▸ hij
  have hmem : (keyTableau α).entry i j ∈ (keyTableau α).colSet j :=
    ReverseSemistandardTableau.mem_colSet_iff.mpr ⟨i, hij', rfl⟩
  rw [colSet_keyTableau] at hmem
  rcases Finset.mem_map.mp hmem with ⟨r, _, hval⟩
  exact ((ReverseSemistandardTableau.le_def.mp hle).2 i j).trans_lt (hval ▸ r.isLt)

theorem shape_eq_compShape_of_leftKey_le {α : Fin n → ℕ} {T : ReverseSetValuedTableau}
    (h : T.leftKey ≤ keyTableau α) : T.shape = compShape α :=
  rssyt_shape_eq_compShape_of_leftKey_le h

/-- Entry bound `< n` for `T : ReverseSetValuedTableau` satisfying `T.leftKey ≤ keyTableau α`. -/
theorem entry_lt_of_leftKey_le {α : Fin n → ℕ} {T : ReverseSetValuedTableau}
    (h : T.leftKey ≤ keyTableau α) {i j x : ℕ} (hx : x ∈ T.entry i j) : x < n :=
  (T.le_leadingTableau_entry hx).trans_lt
    (rssyt_entry_lt_of_leftKey_le h (T.mem_shape_of_mem_entry hx))

/-! #### Computable Enumeration of `rssytOfComp` and `rsvtOfComp` -/

private def piColEntry (μ : YoungDiagram) (f : ∀ j ∈ Finset.range (μ.row 0).card, Finset ℕ)
    (i j : ℕ) : ℕ :=
  if hj : j ∈ Finset.range (μ.row 0).card then
    ReverseSemistandardTableau.descGet (f j hj) i
  else 0

private def IsRowWeakPi (μ : YoungDiagram)
    (f : ∀ j ∈ Finset.range (μ.row 0).card, Finset ℕ) : Prop :=
  ∀ p ∈ μ.cells, ∀ q ∈ μ.cells, p.1 = q.1 → p.2 < q.2 →
    piColEntry μ f q.1 q.2 ≤ piColEntry μ f p.1 p.2

private instance instDecidableIsRowWeakPi (μ : YoungDiagram)
    (f : ∀ j ∈ Finset.range (μ.row 0).card, Finset ℕ) : Decidable (IsRowWeakPi μ f) := by
  unfold IsRowWeakPi; infer_instance

private lemma mem_range_row_zero_of_mem {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    j ∈ Finset.range (μ.row 0).card :=
  Finset.mem_range.mpr (μ.rowLen_eq_card ▸
    (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (μ.rowLen_anti 0 i i.zero_le))

private def mkRssytOfPi (μ : YoungDiagram) (m : ℕ)
    (f : ∀ j ∈ Finset.range (μ.row 0).card, Finset ℕ)
    (hf : f ∈ (Finset.range (μ.row 0).card).pi fun j ↦
      (Finset.range m).powersetCard (μ.col j).card)
    (hrw : IsRowWeakPi μ f) : ReverseSemistandardTableau where
  shape := μ
  entry := piColEntry μ f
  row_weak' {i j₁ j₂} hj hcell :=
    hrw (i, j₁) (YoungDiagram.mem_cells _ |>.mpr (μ.up_left_mem le_rfl hj.le hcell))
      (i, j₂) (YoungDiagram.mem_cells _ |>.mpr hcell) rfl hj
  col_strict' {_ _ j} hi hcell := by
    have hj := mem_range_row_zero_of_mem hcell
    have hcard : (f j hj).card = μ.colLen j :=
      (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j hj)).2.trans μ.colLen_eq_card.symm
    simp only [piColEntry, hj, dite_true]
    exact ReverseSemistandardTableau.descGet_strictAnti hi
      (hcard.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hcell)
  zeros' {_ j} hnot := by
    by_cases hj : j ∈ Finset.range (μ.row 0).card
    · have hcard : (f j hj).card = μ.colLen j :=
        (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j hj)).2.trans μ.colLen_eq_card.symm
      simp only [piColEntry, hj, dite_true]
      exact ReverseSemistandardTableau.descGet_of_not_lt
        (hcard.symm ▸ YoungDiagram.mem_iff_lt_colLen.not.mp hnot)
    · exact dite_eq_right hj

private def rssytCandidates (α : Fin n → ℕ) : Finset ReverseSemistandardTableau :=
  let μ := compShapeRaw α
  let raw := (Finset.range (μ.row 0).card).pi fun j ↦
    (Finset.range n).powersetCard (μ.col j).card
  (raw.attach.subtype fun x ↦ IsRowWeakPi μ x.val).image
    fun x ↦ mkRssytOfPi μ n x.val.val x.val.property x.property

private lemma shape_and_entry_lt_of_mem_rssytCandidates {α : Fin n → ℕ}
    {T : ReverseSemistandardTableau} (hT : T ∈ rssytCandidates α) :
    T.shape = compShape α ∧ ∀ i j, (i, j) ∈ T.shape → T.entry i j < n := by
  rcases Finset.mem_image.mp hT with ⟨⟨⟨f, hf⟩, hrw⟩, _, rfl⟩
  let μ := compShapeRaw α
  refine ⟨compShapeRaw_eq_compShape α, fun i j hij ↦ ?_⟩
  have hj := mem_range_row_zero_of_mem hij
  have hsub := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j hj)).1
  have hc : (f j hj).card = μ.colLen j :=
    (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j hj)).2.trans μ.colLen_eq_card.symm
  have hi_lt : i < (f j hj).card := hc ▸ YoungDiagram.mem_iff_lt_colLen.mp hij
  have hmem := ReverseSemistandardTableau.descGet_mem hi_lt
  have hent : (mkRssytOfPi μ n f hf hrw).entry i j =
      ReverseSemistandardTableau.descGet (f j hj) i := by
    dsimp only [mkRssytOfPi, piColEntry]; exact dite_eq_left hj
  exact Finset.mem_range.mp (hsub (hent ▸ hmem))

/-- Computable finite set of all reverse semistandard Young tableaux `T` satisfying
`T.leftKey ≤ keyTableau α`. -/
def rssytOfComp (α : Fin n → ℕ) : Finset ReverseSemistandardTableau :=
  (rssytCandidates α).filter fun T ↦ T.leftKey ≤ keyTableau α

/-- Membership in `rssytOfComp α` is equivalent to `T.leftKey ≤ keyTableau α`. -/
@[simp] theorem mem_rssytOfComp_iff {α : Fin n → ℕ} {T : ReverseSemistandardTableau} :
    T ∈ rssytOfComp α ↔ T.leftKey ≤ keyTableau α := by
  simp only [rssytOfComp, rssytCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_subtype,
    Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun h ↦ h.2, fun hle ↦ ⟨?_, hle⟩⟩
  have hsh : T.shape = compShapeRaw α :=
    (rssyt_shape_eq_compShape_of_leftKey_le hle).trans (compShapeRaw_eq_compShape α).symm
  set μ := compShapeRaw α
  let f : ∀ j ∈ Finset.range (μ.row 0).card, Finset ℕ := fun j _ ↦ T.colSet j
  have hf : f ∈ (Finset.range (μ.row 0).card).pi fun j ↦
      (Finset.range n).powersetCard (μ.col j).card := by
    refine Finset.mem_pi.mpr fun j _ ↦ Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases ReverseSemistandardTableau.mem_colSet_iff.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (rssyt_entry_lt_of_leftKey_le hle hi)
    · rw [T.card_colSet, hsh, μ.colLen_eq_card]
  have hent_eq : ∀ p ∈ μ.cells, piColEntry μ f p.1 p.2 = T.entry p.1 p.2 := fun p hp ↦ by
    have hj := mem_range_row_zero_of_mem (YoungDiagram.mem_cells _ |>.mp hp)
    simp only [piColEntry, hj, dite_true, f, ← T.entry_eq_descGet_colSet]
  have hrw : IsRowWeakPi μ f := fun p hp q hq hpq hj ↦ by
    rw [hent_eq p hp, hent_eq q hq, ← hpq]
    exact T.row_weak' hj (by rw [hpq, hsh]; exact YoungDiagram.mem_cells _ |>.mp hq)
  exact ⟨f, hf, hrw, ReverseSemistandardTableau.ext_cells hsh.symm fun p hp ↦ hent_eq p hp⟩

theorem keyTableau_mem_rssytOfComp (α : Fin n → ℕ) : keyTableau α ∈ rssytOfComp α := by
  rw [mem_rssytOfComp_iff, leftKey_keyTableau]

private def lowerBoundCell (L : ReverseSemistandardTableau) (i j : ℕ) : ℕ :=
  max (if (i, j + 1) ∈ L.shape then L.entry i (j + 1) else 0)
    (if (i + 1, j) ∈ L.shape then L.entry (i + 1) j + 1 else 0)

private def cellSetChoices (L : ReverseSemistandardTableau) (i j : ℕ) : Finset (Finset ℕ) :=
  (((Finset.range (L.entry i j)).filter (lowerBoundCell L i j ≤ ·)).powerset).image
    (insert (L.entry i j))

private lemma mem_cellSetChoices_iff {L : ReverseSemistandardTableau} {i j : ℕ} {S : Finset ℕ} :
    S ∈ cellSetChoices L i j ↔
      L.entry i j ∈ S ∧ ∀ x ∈ S, lowerBoundCell L i j ≤ x ∧ x ≤ L.entry i j := by
  have hlb_le : lowerBoundCell L i j ≤ L.entry i j := by
    simp only [lowerBoundCell, max_le_iff]
    refine ⟨?_, ?_⟩
    · split_ifs with h₁
      · exact L.row_weak' (Nat.lt_succ_self j) h₁
      · exact Nat.zero_le _
    · split_ifs with h₂
      · exact Nat.succ_le_of_lt (L.col_strict' (Nat.lt_succ_self i) h₂)
      · exact Nat.zero_le _
  simp only [cellSetChoices, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxE
    · exact ⟨hlb_le, le_rfl⟩
    · rcases Finset.mem_filter.mp (hE hxE) with ⟨hrange, hlo⟩
      exact ⟨hlo, (Finset.mem_range.mp hrange).le⟩
  · rintro ⟨hmem, hbounds⟩
    refine ⟨S.erase (L.entry i j), fun x hx ↦ ?_, Finset.insert_erase hmem⟩
    rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
    rcases hbounds x hxS with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hhi hne), hlo⟩

private def mkRsvtOfPi (L : ReverseSemistandardTableau)
    (g : ∀ p ∈ L.shape.cells, Finset ℕ)
    (hg : g ∈ L.shape.cells.pi fun p ↦ cellSetChoices L p.1 p.2) :
    ReverseSetValuedTableau where
  shape := L.shape
  entry i j := if h : (i, j) ∈ L.shape.cells then g (i, j) h else ∅
  nonempty' {i j} hij := by
    have hc : (i, j) ∈ L.shape.cells := YoungDiagram.mem_cells _ |>.mpr hij
    simp only [hc, dite_true]
    exact ⟨L.entry i j, (mem_cellSetChoices_iff.mp (Finset.mem_pi.mp hg (i, j) hc)).1⟩
  row_weak' {i j₁ j₂} hj hcell a ha b hb := by
    have hc₂ : (i, j₂) ∈ L.shape.cells := YoungDiagram.mem_cells _ |>.mpr hcell
    have hc₁ : (i, j₁) ∈ L.shape.cells :=
      YoungDiagram.mem_cells _ |>.mpr (L.shape.up_left_mem le_rfl hj.le hcell)
    have hcell_succ : (i, j₁ + 1) ∈ L.shape :=
      L.shape.up_left_mem le_rfl (Nat.succ_le_of_lt hj) hcell
    simp only [hc₁, dite_true] at ha; simp only [hc₂, dite_true] at hb
    have ha_bd := ((mem_cellSetChoices_iff.mp (Finset.mem_pi.mp hg (i, j₁) hc₁)).2 a ha).1
    have hb_bd := ((mem_cellSetChoices_iff.mp (Finset.mem_pi.mp hg (i, j₂) hc₂)).2 b hb).2
    dsimp only at ha_bd hb_bd
    have hlb : L.entry i (j₁ + 1) ≤ lowerBoundCell L i j₁ := by
      simp only [lowerBoundCell, hcell_succ, ite_true, le_max_iff, le_rfl, true_or]
    exact hb_bd.trans ((L.row_weak (Nat.succ_le_of_lt hj) hcell).trans (hlb.trans ha_bd))
  col_strict' {i₁ i₂ j} hi hcell a ha c hc := by
    have hc₂ : (i₂, j) ∈ L.shape.cells := YoungDiagram.mem_cells _ |>.mpr hcell
    have hc₁ : (i₁, j) ∈ L.shape.cells :=
      YoungDiagram.mem_cells _ |>.mpr (L.shape.up_left_mem hi.le le_rfl hcell)
    have hcell_succ : (i₁ + 1, j) ∈ L.shape :=
      L.shape.up_left_mem (Nat.succ_le_of_lt hi) le_rfl hcell
    simp only [hc₁, dite_true] at ha; simp only [hc₂, dite_true] at hc
    have ha_bd := ((mem_cellSetChoices_iff.mp (Finset.mem_pi.mp hg (i₁, j) hc₁)).2 a ha).1
    have hc_bd := ((mem_cellSetChoices_iff.mp (Finset.mem_pi.mp hg (i₂, j) hc₂)).2 c hc).2
    dsimp only at ha_bd hc_bd
    have hlb : L.entry (i₁ + 1) j + 1 ≤ lowerBoundCell L i₁ j := by
      simp only [lowerBoundCell, hcell_succ, ite_true, le_max_iff, le_rfl, or_true]
    have hcol : L.entry i₂ j ≤ L.entry (i₁ + 1) j := L.col_weak (Nat.succ_le_of_lt hi) hcell
    omega
  zeros' {_ _} hnot := dite_eq_right (YoungDiagram.mem_cells _ |>.not.mpr hnot)

private def rsvtWithLeading (L : ReverseSemistandardTableau) : Finset ReverseSetValuedTableau :=
  (L.shape.cells.pi fun p ↦ cellSetChoices L p.1 p.2).attach.image fun x ↦
    mkRsvtOfPi L x.val x.property

private lemma mem_rsvtWithLeading_iff {L : ReverseSemistandardTableau}
    {T : ReverseSetValuedTableau} :
    T ∈ rsvtWithLeading L ↔ T.leadingTableau = L := by
  simp only [rsvtWithLeading, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ReverseSemistandardTableau.ext_cells rfl fun p hp ↦ ?_
    have hij : (p.1, p.2) ∈ L.shape := YoungDiagram.mem_cells _ |>.mp hp
    rw [(mkRsvtOfPi L g hg).leadingTableau_entry_of_mem hij]
    have hgp : (mkRsvtOfPi L g hg).entry p.1 p.2 = g p hp := dite_eq_left hp
    simp only [hgp]
    rcases mem_cellSetChoices_iff.mp (Finset.mem_pi.mp hg p hp) with ⟨hmem, hbd⟩
    exact le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (hbd x hx).2) (Finset.le_max' _ _ hmem)
  · rintro rfl
    set L := T.leadingTableau
    let g : ∀ p ∈ L.shape.cells, Finset ℕ := fun p _ ↦ T.entry p.1 p.2
    have hg : g ∈ L.shape.cells.pi fun p ↦ cellSetChoices L p.1 p.2 := by
      refine Finset.mem_pi.mpr fun p hp ↦ mem_cellSetChoices_iff.mpr ?_
      have hij : (p.1, p.2) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp hp
      refine ⟨T.leadingTableau_entry_mem hij, fun x hx ↦ ⟨?_, T.le_leadingTableau_entry hx⟩⟩
      simp only [lowerBoundCell, max_le_iff]
      refine ⟨?_, ?_⟩
      · split_ifs with h₁
        · exact T.row_weak (Nat.lt_succ_self p.2) h₁ hx (T.leadingTableau_entry_mem h₁)
        · exact Nat.zero_le _
      · split_ifs with h₂
        · exact Nat.succ_le_of_lt
            (T.col_strict (Nat.lt_succ_self p.1) h₂ hx (T.leadingTableau_entry_mem h₂))
        · exact Nat.zero_le _
    exact ⟨g, hg, ReverseSetValuedTableau.ext_cells rfl fun p hp ↦ dite_eq_left hp⟩

/-- Computable finite set of all reverse set-valued tableaux `T` satisfying
`T.leftKey ≤ keyTableau α`. -/
def rsvtOfComp (α : Fin n → ℕ) : Finset ReverseSetValuedTableau :=
  (rssytOfComp α).biUnion rsvtWithLeading

/-- Membership in `rsvtOfComp α` is equivalent to `T.leftKey ≤ keyTableau α`. -/
@[simp] theorem mem_rsvtOfComp_iff {α : Fin n → ℕ} {T : ReverseSetValuedTableau} :
    T ∈ rsvtOfComp α ↔ T.leftKey ≤ keyTableau α := by
  simp only [rsvtOfComp, Finset.mem_biUnion, mem_rssytOfComp_iff, mem_rsvtWithLeading_iff,
    ReverseSetValuedTableau.leftKey_def]
  exact ⟨fun ⟨_, hL, heq⟩ ↦ heq.symm ▸ hL, fun h ↦ ⟨T.leadingTableau, h, rfl⟩⟩

theorem toSetValued_mem_rsvtOfComp_iff {α : Fin n → ℕ} {T : ReverseSemistandardTableau} :
    T.toSetValued ∈ rsvtOfComp α ↔ T ∈ rssytOfComp α := by
  rw [mem_rsvtOfComp_iff, ReverseSetValuedTableau.leftKey_toSetValued, mem_rssytOfComp_iff]

theorem leadingTableau_mem_rssytOfComp {α : Fin n → ℕ} {T : ReverseSetValuedTableau}
    (hT : T ∈ rsvtOfComp α) : T.leadingTableau ∈ rssytOfComp α :=
  mem_rssytOfComp_iff.mpr (mem_rsvtOfComp_iff.mp hT)

private lemma descGet_range (m i : ℕ) (hi : i < m) :
    ReverseSemistandardTableau.descGet (Finset.range m) i = m - 1 - i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    have hne : (Finset.range (m + 1)).Nonempty := ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m)⟩
    have hmax : (Finset.range (m + 1)).max' hne = m :=
      le_antisymm (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.max'_mem _ hne)))
        (Finset.le_max' _ m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    cases i with
    | zero =>
      rw [ReverseSemistandardTableau.descGet_zero, dite_eq_left hne, hmax]; omega
    | succ i =>
      have herase : (Finset.range (m + 1)).erase m = Finset.range m := by
        ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [ReverseSemistandardTableau.descGet_succ, dite_eq_left hne, hmax, herase, ih i (by omega)]
      omega

private lemma colLen_sub_one_sub_le_entry (T : ReverseSemistandardTableau) :
    ∀ (d i j : ℕ), i + d + 1 = T.shape.colLen j → d ≤ T.entry i j
  | 0, _, _, _ => Nat.zero_le _
  | d + 1, i, j, hd => by
    have hcell : (i + 1, j) ∈ T.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact Nat.succ_le_of_lt
      ((colLen_sub_one_sub_le_entry T d (i + 1) j (by omega)).trans_lt
        (T.col_strict (Nat.lt_succ_self i) hcell))

private lemma colSet_keyTableau_of_antitone {α : Fin n → ℕ} (hα : Antitone α) (j : ℕ) :
    (keyTableau α).colSet j = Finset.range ((compShape α).colLen j) := by
  rw [colSet_keyTableau, colLen_compShape]
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨r, hj, rfl⟩
    exact Tuple.lt_card_gt_iff_apply_gt_of_antitone hα |>.mpr hj
  · intro hx
    have hlt : x < n := hx.trans_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))
    exact ⟨⟨x, hlt⟩, Tuple.lt_card_gt_iff_apply_gt_of_antitone hα |>.mp hx, rfl⟩

private lemma entry_keyTableau_of_antitone {α : Fin n → ℕ} (hα : Antitone α) {i j : ℕ}
    (hij : (i, j) ∈ compShape α) :
    (keyTableau α).entry i j = (compShape α).colLen j - 1 - i := by
  rw [(keyTableau α).entry_eq_descGet_colSet, colSet_keyTableau_of_antitone hα j]
  exact descGet_range _ _ (YoungDiagram.mem_iff_lt_colLen.mp hij)

/-- When `α` is weakly decreasing (antitone), `keyTableau α` is the sole element of
`rssytOfComp α`. -/
theorem rssytOfComp_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    rssytOfComp α = {keyTableau α} := by
  ext T
  simp only [Finset.mem_singleton, mem_rssytOfComp_iff]
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ (leftKey_keyTableau α).le⟩
  have hsh : T.shape = compShape α := rssyt_shape_eq_compShape_of_leftKey_le hle
  have hle' : T ≤ keyTableau α := T.le_leftKey.trans hle
  refine ReverseSemistandardTableau.ext_cells (hsh.trans (keyTableau_shape α).symm) fun p hp ↦ ?_
  have hp_comp : (p.1, p.2) ∈ compShape α := hsh ▸ (YoungDiagram.mem_cells _ |>.mp hp)
  have hp_len : p.1 < T.shape.colLen p.2 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_cells _ |>.mp hp)
  have hlo : (compShape α).colLen p.2 - 1 - p.1 ≤ T.entry p.1 p.2 := by
    have hlen : T.shape.colLen p.2 = (compShape α).colLen p.2 := congrArg (·.colLen p.2) hsh
    exact (colLen_sub_one_sub_le_entry T
      (T.shape.colLen p.2 - 1 - p.1) p.1 p.2 (by omega)).trans_eq'
      (congrArg (· - 1 - p.1) hlen)
  have hhi : T.entry p.1 p.2 ≤ (compShape α).colLen p.2 - 1 - p.1 :=
    ((ReverseSemistandardTableau.le_def.mp hle').2 p.1 p.2).trans_eq
      (entry_keyTableau_of_antitone hα hp_comp)
  rw [entry_keyTableau_of_antitone hα hp_comp]
  exact le_antisymm hhi hlo

/-- When `α` is weakly decreasing (antitone), `(keyTableau α).toSetValued` is the sole element of
`rsvtOfComp α`. -/
theorem rsvtOfComp_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    rsvtOfComp α = {(keyTableau α).toSetValued} := by
  ext T
  simp only [Finset.mem_singleton, mem_rsvtOfComp_iff, ReverseSetValuedTableau.leftKey_def]
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ by
    rw [ReverseSetValuedTableau.leadingTableau_toSetValued, leftKey_keyTableau]⟩
  have hL : T.leadingTableau = keyTableau α := by
    have hmem : T.leadingTableau ∈ rssytOfComp α := mem_rssytOfComp_iff.mpr hle
    rwa [rssytOfComp_of_antitone hα, Finset.mem_singleton] at hmem
  have hsh : T.shape = compShape α := by
    rw [← T.leadingTableau_shape, hL, keyTableau_shape]
  refine ReverseSetValuedTableau.ext_cells (hsh.trans (keyTableau_shape α).symm) fun p hp ↦ ?_
  have hpT : (p.1, p.2) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp hp
  have hp_comp : (p.1, p.2) ∈ compShape α := hsh ▸ hpT
  have hkey_mem : (p.1, p.2) ∈ (keyTableau α).shape := (keyTableau_shape α).symm ▸ hp_comp
  rw [(keyTableau α).toSetValued_entry_of_mem hkey_mem]
  have hmem_lead : (keyTableau α).entry p.1 p.2 ∈ T.entry p.1 p.2 := by
    simpa [hL] using T.leadingTableau_entry_mem hpT
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem_lead, fun x hx ↦ ?_⟩
  have hx_le : x ≤ (compShape α).colLen p.2 - 1 - p.1 := by
    have hle_lead := T.le_leadingTableau_entry hx
    rwa [hL, entry_keyTableau_of_antitone hα hp_comp] at hle_lead
  have h_le_x : (compShape α).colLen p.2 - 1 - p.1 ≤ x := by
    by_cases hsucc : p.1 + 1 < (compShape α).colLen p.2
    · have hsucc_T : (p.1 + 1, p.2) ∈ T.shape :=
        hsh ▸ YoungDiagram.mem_iff_lt_colLen.mpr hsucc
      have hsucc_comp : (p.1 + 1, p.2) ∈ compShape α := YoungDiagram.mem_iff_lt_colLen.mpr hsucc
      have hlt := T.col_strict (Nat.lt_succ_self p.1) hsucc_T
        hx (T.leadingTableau_entry_mem hsucc_T)
      rw [hL, entry_keyTableau_of_antitone hα hsucc_comp] at hlt
      omega
    · have hp_lt : p.1 < (compShape α).colLen p.2 := YoungDiagram.mem_iff_lt_colLen.mp hp_comp
      have hzero : (compShape α).colLen p.2 - 1 - p.1 = 0 := by omega
      omega
  rw [entry_keyTableau_of_antitone hα hp_comp]
  exact le_antisymm hx_le h_le_x

/-! #### Tableau Formulas for Key Polynomials and Lascoux Polynomials -/

/-- The reverse semistandard tableau generating polynomial
$\kappa_\alpha = \sum_{T \in \mathrm{RSSYT}(\alpha)} x^{\mathrm{wt}(T)}$. -/
@[expose]
noncomputable def rssytKeyPolynomial (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ T ∈ rssytOfComp α, compMonomial R (T.compWeight n)

theorem rssytKeyPolynomial_def (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    rssytKeyPolynomial R α = ∑ T ∈ rssytOfComp α, compMonomial R (T.compWeight n) := rfl

/-- The $\beta$-Grothendieck Lascoux polynomial
$\mathfrak{L}_\alpha^{(\beta)} =
  \sum_{T \in \mathrm{RSVT}(\alpha)} \beta^{\mathrm{ex}(T)} x^{\mathrm{wt}(T)}$. -/
@[expose]
noncomputable def lascouxPolynomial (R : Type*) [CommSemiring R] (β : R) (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ T ∈ rsvtOfComp α, MvPolynomial.C (β ^ T.excess) * compMonomial R (T.compWeight n)

theorem lascouxPolynomial_def (R : Type*) [CommSemiring R] (β : R) (α : Fin n → ℕ) :
    lascouxPolynomial R β α =
      ∑ T ∈ rsvtOfComp α, MvPolynomial.C (β ^ T.excess) * compMonomial R (T.compWeight n) := rfl

/-- Specializing $\beta = 0$ in `lascouxPolynomial R β α` recovers `rssytKeyPolynomial R α`. -/
@[simp] theorem lascouxPolynomial_zero (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    lascouxPolynomial R 0 α = rssytKeyPolynomial R α := by
  have himg : (rssytOfComp α).image ReverseSemistandardTableau.toSetValued =
      (rsvtOfComp α).filter fun T ↦ T.excess = 0 := by
    ext T
    simp only [Finset.mem_image, Finset.mem_filter, ReverseSetValuedTableau.excess_eq_zero_iff]
    exact ⟨fun ⟨S, hS, hST⟩ ↦ hST ▸ ⟨toSetValued_mem_rsvtOfComp_iff.mpr hS,
        (congrArg ReverseSemistandardTableau.toSetValued
          (ReverseSetValuedTableau.leadingTableau_toSetValued S)).symm⟩,
      fun ⟨hT, hEq⟩ ↦ ⟨T.leadingTableau, leadingTableau_mem_rssytOfComp hT, hEq.symm⟩⟩
  rw [lascouxPolynomial_def, rssytKeyPolynomial_def,
    ← Finset.sum_subset (Finset.filter_subset (fun T ↦ T.excess = 0) (rsvtOfComp α))]
  · rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ ReverseSemistandardTableau.toSetValued_injective h]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [ReverseSetValuedTableau.excess_toSetValued, pow_zero, map_one, one_mul,
      ReverseSetValuedTableau.compWeight_toSetValued]
  · intro T hT hnot
    have hne : T.excess ≠ 0 := fun h0 ↦ hnot (Finset.mem_filter.mpr ⟨hT, h0⟩)
    rw [zero_pow hne, map_zero, zero_mul]

/-- When `α` is weakly decreasing (antitone), `lascouxPolynomial R β α` reduces to the single
monomial `compMonomial R α`. -/
theorem lascouxPolynomial_of_antitone (R : Type*) [CommSemiring R] (β : R) {α : Fin n → ℕ}
    (hα : Antitone α) : lascouxPolynomial R β α = compMonomial R α := by
  rw [lascouxPolynomial_def, rsvtOfComp_of_antitone hα, Finset.sum_singleton,
    ReverseSetValuedTableau.excess_toSetValued, pow_zero, map_one, one_mul,
    ReverseSetValuedTableau.compWeight_toSetValued, compWeight_keyTableau]

/-! #### Concrete Cardinality Examples -/

private lemma descGet_leftKeyStep_finThree :
    ∀ a b c : Fin 3, b.val < a.val → c.val ≤ a.val →
      (ReverseSemistandardTableau.descGet
        (if h : (({a.val, b.val} : Finset ℕ).filter (c.val ≤ ·)).Nonempty then
          {(({a.val, b.val} : Finset ℕ).filter (c.val ≤ ·)).min' h} else ∅) 0 ≤ 1 ↔
        c.val ≤ b.val ∨ a.val ≤ 1) := by decide

private lemma leftKey_le_keyTableau_zero_two_one_iff {T : ReverseSemistandardTableau}
    (hsh : T.shape = compShape (![0, 2, 1] : Fin 3 → ℕ))
    (hlt : ∀ i j, (i, j) ∈ T.shape → T.entry i j < 3) :
    T.leftKey ≤ keyTableau (![0, 2, 1] : Fin 3 → ℕ) ↔
      T.entry 0 1 ≤ T.entry 1 0 ∨ T.entry 0 0 ≤ 1 := by
  set α₀ : Fin 3 → ℕ := ![0, 2, 1]
  have hcells : (compShape α₀).cells = {(0, 0), (0, 1), (1, 0)} := by
    rw [← compShapeRaw_eq_compShape]; decide
  have hcol0 : (compShape α₀).colLen 0 = 2 := by rw [colLen_compShape]; decide
  have hcol1 : (compShape α₀).colLen 1 = 1 := by rw [colLen_compShape]; decide
  have hkey0 : (keyTableau α₀).colSet 0 = {1, 2} := by rw [colSet_keyTableau]; decide
  have hkey1 : (keyTableau α₀).colSet 1 = {1} := by rw [colSet_keyTableau]; decide
  have hk00 : (keyTableau α₀).entry 0 0 = 2 := by
    rw [(keyTableau α₀).entry_eq_descGet_colSet, hkey0]; decide
  have hk10 : (keyTableau α₀).entry 1 0 = 1 := by
    rw [(keyTableau α₀).entry_eq_descGet_colSet, hkey0]; decide
  have hk01 : (keyTableau α₀).entry 0 1 = 1 := by
    rw [(keyTableau α₀).entry_eq_descGet_colSet, hkey1]; decide
  have hmem00 : (0, 0) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp (by rw [hsh, hcells]; decide)
  have hmem10 : (1, 0) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp (by rw [hsh, hcells]; decide)
  have hmem01 : (0, 1) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp (by rw [hsh, hcells]; decide)
  have ha_lt : T.entry 0 0 < 3 := hlt 0 0 hmem00
  have hb_lt : T.entry 1 0 < 3 := hlt 1 0 hmem10
  have hc_lt : T.entry 0 1 < 3 := hlt 0 1 hmem01
  have hba : T.entry 1 0 < T.entry 0 0 := T.col_strict (by omega) hmem10
  have hca : T.entry 0 1 ≤ T.entry 0 0 := T.row_weak' (by omega) hmem01
  have hT_col0 : T.colSet 0 = {T.entry 0 0, T.entry 1 0} := by
    rw [ReverseSemistandardTableau.colSet_def, hsh, hcol0]
    ext x
    simp only [Finset.range_add_one, Finset.range_zero, Finset.image_insert, Finset.image_empty,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
    exact or_comm
  have hT_col1 : T.colSet 1 = {T.entry 0 1} := by
    rw [ReverseSemistandardTableau.colSet_def, hsh, hcol1]; simp
  have hlk00 : T.leftKey.entry 0 0 = T.entry 0 0 := by
    rw [T.leftKey.entry_eq_descGet_colSet, T.colSet_leftKey_zero, ← T.entry_eq_descGet_colSet]
  have hlk10 : T.leftKey.entry 1 0 = T.entry 1 0 := by
    rw [T.leftKey.entry_eq_descGet_colSet, T.colSet_leftKey_zero, ← T.entry_eq_descGet_colSet]
  have hlk_col1 : T.leftKey.colSet 1 = leftKeyStep {T.entry 0 0, T.entry 1 0} {T.entry 0 1} := by
    rw [T.colSet_leftKey_succ 0, T.shiftLeft.colSet_leftKey_zero, T.colSet_shiftLeft,
      hT_col0, hT_col1]
  rw [ReverseSemistandardTableau.le_iff_cells, T.leftKey_shape, hsh, keyTableau_shape,
    and_iff_right rfl, hcells]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    hlk00, hlk10, hk00, hk10, hk01]
  have hcol0_ok : T.entry 0 0 ≤ 2 ∧ T.entry 1 0 ≤ 1 := by omega
  rw [and_iff_right hcol0_ok.1, and_comm, and_iff_right hcol0_ok.2,
    T.leftKey.entry_eq_descGet_colSet 0 1, hlk_col1, leftKeyStep_singleton]
  exact descGet_leftKeyStep_finThree ⟨T.entry 0 0, ha_lt⟩ ⟨T.entry 1 0, hb_lt⟩
    ⟨T.entry 0 1, hc_lt⟩ hba hca

private lemma rssytOfComp_zero_two_one_eq_filter :
    rssytOfComp (![0, 2, 1] : Fin 3 → ℕ) =
      (rssytCandidates (![0, 2, 1] : Fin 3 → ℕ)).filter
        fun T ↦ T.entry 0 1 ≤ T.entry 1 0 ∨ T.entry 0 0 ≤ 1 :=
  Finset.filter_congr fun _ hT ↦
    let ⟨hsh, hlt⟩ := shape_and_entry_lt_of_mem_rssytCandidates hT
    leftKey_le_keyTableau_zero_two_one_iff hsh hlt

/-- The set `rssytOfComp ![0, 2, 1]` has cardinality `5`. -/
theorem card_rssytOfComp_zero_two_one :
    (rssytOfComp (![0, 2, 1] : Fin 3 → ℕ)).card = 5 := by
  rw [rssytOfComp_zero_two_one_eq_filter]; decide

/-- The set `rsvtOfComp ![0, 2, 1]` has cardinality `11`. -/
theorem card_rsvtOfComp_zero_two_one :
    (rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ)).card = 11 := by
  rw [rsvtOfComp, rssytOfComp_zero_two_one_eq_filter]; decide

end KeyTableauxAndLascoux

end KeyPolynomial
