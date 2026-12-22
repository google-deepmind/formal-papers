module

public import PaperLib.Probability.StochasticWishart.PlanarTree

/-!
# Planar Tree Excursions, Forest Edges, and Leading Cycle Walks

Tree-excursion parsing, forest-edge disjointness, list flattening, and leading-cycle walk
definitions bridging `PlanarTree` / `CycleTreeForest` with the cycle-forest bijection:

1. Row- and column-rooted tree excursions `IsRowExcursion` and `IsColExcursion`, bridge splitting,
   and soundness of `PlanarTree.parseRow` and `PlanarTree.parseCol`.
2. Concatenated forest edges `CycleTreeForest.forestEdges` with `Nodup` and cycle-disjointness
   under distinct vertex labels.
3. Flattening, zipping, and block-partition list lemmas (`zip_flatten_ofFn`, `cons_flatten_cycle`,
   `flatten_cons_perm`, `ofFn_eq_flatten_cut`).
4. Leading cycle walks `IsLeadingCycleWalk`, anchored leading cycle walks
   `IsAnchoredLeadingCycleWalk`, and cyclic-shift reduction `leadingCycleWalkEquivShiftAnchor`.

## Main declarations

* `ProbabilityTheory.excursionWalkRow`, `ProbabilityTheory.excursionWalkCol`,
  `ProbabilityTheory.IsRowExcursion`, `ProbabilityTheory.IsColExcursion`.
* `ProbabilityTheory.parseRow_isRowExcursion`, `ProbabilityTheory.parseCol_isColExcursion`.
* `ProbabilityTheory.CycleTreeForest.forestEdges`,
  `ProbabilityTheory.CycleTreeForest.mem_forestEdges_not_mem_cycle`,
  `ProbabilityTheory.CycleTreeForest.nodup_forestEdges`.
* `ProbabilityTheory.zip_flatten_ofFn`, `ProbabilityTheory.cons_flatten_cycle`,
  `ProbabilityTheory.flatten_cons_perm`, `ProbabilityTheory.ofFn_eq_flatten_cut`.
* `ProbabilityTheory.IsLeadingCycleWalk`, `ProbabilityTheory.IsAnchoredLeadingCycleWalk`,
  `ProbabilityTheory.leadingCycleWalkEquivShiftAnchor`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset SimpleGraph
open scoped BigOperators

section TreeExcursionParsing

variable {R C : Type*}

/-- Closed walk formed by a row excursion `(rows, cols)` of `k` edges. -/
def excursionWalkRow {k : ℕ} (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) : BipartiteClosedWalk R C k where
  row t := rows[t.val]'(hr ▸ t.isLt)
  col t := cols[t.val]'(hc ▸ t.isLt)

@[simp]
lemma excursionWalkRow_row {k : ℕ} (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) (t : Fin k) :
    (excursionWalkRow rows cols hr hc).row t = rows[t.val]'(hr ▸ t.isLt) := rfl

@[simp]
lemma excursionWalkRow_col {k : ℕ} (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) (t : Fin k) :
    (excursionWalkRow rows cols hr hc).col t = cols[t.val]'(hc ▸ t.isLt) := rfl

/-- Closed walk formed by a column excursion `(c₀, rows, cols)` of `k` edges. -/
def excursionWalkCol {k : ℕ} (c₀ : C) (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) : BipartiteClosedWalk R C k where
  row t := rows[t.val]'(hr ▸ t.isLt)
  col t := if t.val = 0 then c₀ else cols[t.val - 1]'(by omega)

@[simp]
lemma excursionWalkCol_row {k : ℕ} (c₀ : C) (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) (t : Fin k) :
    (excursionWalkCol c₀ rows cols hr hc).row t = rows[t.val]'(hr ▸ t.isLt) := rfl

@[simp]
lemma excursionWalkCol_col {k : ℕ} (c₀ : C) (rows : List R) (cols : List C)
    (hr : rows.length = k) (hc : cols.length = k) (t : Fin k) :
    (excursionWalkCol c₀ rows cols hr hc).col t =
      if t.val = 0 then c₀ else cols[t.val - 1]'(by omega) := rfl

/-- Predicate characterizing valid row-rooted tree excursions `(rows, cols)` of `k` edges rooted at
`r₀`. -/
def IsRowExcursion [DecidableEq R] [DecidableEq C] (k : ℕ) (r₀ : R) (rows : List R)
    (cols : List C) : Prop :=
  ∃ (hr : rows.length = k) (hc : cols.length = k),
    ∀ hk : 0 < k, rows[k - 1]'(by omega) = r₀ ∧
      let w := excursionWalkRow rows cols hr hc
      w.vertexFinset.card = k + 1 ∧ ∀ e ∈ w.edgeFinset, 2 ≤ w.edgeMult e

lemma isRowExcursion_def [DecidableEq R] [DecidableEq C] (k : ℕ) (r₀ : R) (rows : List R)
    (cols : List C) :
    IsRowExcursion k r₀ rows cols ↔
      ∃ (hr : rows.length = k) (hc : cols.length = k),
        ∀ hk : 0 < k, rows[k - 1]'(by omega) = r₀ ∧
          let w := excursionWalkRow rows cols hr hc
          w.vertexFinset.card = k + 1 ∧ ∀ e ∈ w.edgeFinset, 2 ≤ w.edgeMult e :=
  Iff.rfl

/-- Predicate characterizing valid column-rooted tree excursions `(rows, cols)` of `k` edges rooted
at `c₀`. -/
def IsColExcursion [DecidableEq R] [DecidableEq C] (k : ℕ) (c₀ : C) (rows : List R)
    (cols : List C) : Prop :=
  ∃ (hr : rows.length = k) (hc : cols.length = k),
    ∀ hk : 0 < k, cols[k - 1]'(by omega) = c₀ ∧
      let w := excursionWalkCol c₀ rows cols hr hc
      w.vertexFinset.card = k + 1 ∧ ∀ e ∈ w.edgeFinset, 2 ≤ w.edgeMult e

lemma isColExcursion_def [DecidableEq R] [DecidableEq C] (k : ℕ) (c₀ : C) (rows : List R)
    (cols : List C) :
    IsColExcursion k c₀ rows cols ↔
      ∃ (hr : rows.length = k) (hc : cols.length = k),
        ∀ hk : 0 < k, cols[k - 1]'(by omega) = c₀ ∧
          let w := excursionWalkCol c₀ rows cols hr hc
          w.vertexFinset.card = k + 1 ∧ ∀ e ∈ w.edgeFinset, 2 ≤ w.edgeMult e :=
  Iff.rfl

private def swapSidesWalk {k : ℕ} (w : BipartiteClosedWalk R C k) : BipartiteClosedWalk C R k where
  row t := w.col (nextIdx t)
  col t := w.row t

private lemma swapSidesWalk_evenEdge {k : ℕ} (w : BipartiteClosedWalk R C k) (t : Fin k) :
    (swapSidesWalk w).evenEdge t = Prod.swap (w.oddEdge t) := rfl

private lemma swapSidesWalk_oddEdge {k : ℕ} (w : BipartiteClosedWalk R C k) (t : Fin k) :
    (swapSidesWalk w).oddEdge t = Prod.swap (w.evenEdge (nextIdx t)) := rfl

private lemma nextIdx_sub_one {k : ℕ} (t : Fin k) :
    nextIdx (⟨(t.val + k - 1) % k, Nat.mod_lt _ t.pos⟩ : Fin k) = t := by
  ext; simp only [val_nextIdx]; have := t.isLt
  by_cases h0 : t.val = 0
  · simp [h0, Nat.sub_add_cancel t.pos]
  · have htk : (t.val + k - 1) % k = t.val - 1 := by
      rw [show t.val + k - 1 = (t.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [htk, Nat.mod_eq_of_lt (by omega)]; omega

private lemma vertexFinset_swapSidesWalk [DecidableEq R] [DecidableEq C] {k : ℕ}
    (w : BipartiteClosedWalk R C k) :
    (swapSidesWalk w).vertexFinset = w.vertexFinset.image Sum.swap := by
  refine Finset.ext fun v ↦ ?_
  simp only [BipartiteClosedWalk.mem_vertexFinset, Finset.mem_image, swapSidesWalk]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨Sum.inr (w.col (nextIdx t)), Or.inr ⟨_, rfl⟩, rfl⟩
    · exact ⟨Sum.inl (w.row t), Or.inl ⟨_, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨t, rfl⟩ | ⟨t, rfl⟩, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
    · exact Or.inl ⟨_, congrArg Sum.inl (congrArg w.col (nextIdx_sub_one t).symm)⟩

private lemma edgeFinset_swapSidesWalk [DecidableEq R] [DecidableEq C] {k : ℕ}
    (w : BipartiteClosedWalk R C k) :
    (swapSidesWalk w).edgeFinset = w.edgeFinset.image Prod.swap := by
  refine Finset.ext fun e ↦ ?_
  simp only [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨w.oddEdge t, Or.inr ⟨t, rfl⟩, rfl⟩
    · exact ⟨w.evenEdge (nextIdx t), Or.inl ⟨_, rfl⟩, rfl⟩
  · rintro ⟨e', ⟨t, rfl⟩ | ⟨t, rfl⟩, rfl⟩
    · refine Or.inr ⟨⟨(t.val + k - 1) % k, Nat.mod_lt _ t.pos⟩, ?_⟩
      rw [swapSidesWalk_oddEdge, nextIdx_sub_one]
    · exact Or.inl ⟨t, rfl⟩

private lemma edgeMult_swapSidesWalk [DecidableEq R] [DecidableEq C] {k : ℕ}
    (w : BipartiteClosedWalk R C k) (e : C × R) :
    (swapSidesWalk w).edgeMult e = w.edgeMult e.swap := by
  rw [BipartiteClosedWalk.edgeMult_def, BipartiteClosedWalk.edgeMult_def]
  conv_rhs => rw [add_comm]
  congr 1
  · refine Finset.card_bij (fun t _ ↦ t)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have ht' := (Finset.mem_filter.mp ht).2
        rw [swapSidesWalk_evenEdge] at ht'; exact congrArg Prod.swap ht'⟩)
      (fun _ _ _ _ h ↦ h) (fun t ht ↦ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [swapSidesWalk_evenEdge, (Finset.mem_filter.mp ht).2, Prod.swap_swap]⟩, rfl⟩)
  · refine Finset.card_bij (fun t _ ↦ nextIdx t)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have ht' := (Finset.mem_filter.mp ht).2
        rw [swapSidesWalk_oddEdge] at ht'; exact congrArg Prod.swap ht'⟩)
      (fun _ _ _ _ h ↦ nextIdx_injective k h) (fun t ht ↦ ?_)
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, nextIdx_sub_one t⟩
    rw [swapSidesWalk_oddEdge, nextIdx_sub_one, (Finset.mem_filter.mp ht).2, Prod.swap_swap]

private lemma isColExcursion_iff_isRowExcursion_swap [DecidableEq R] [DecidableEq C] {k : ℕ}
    (c₀ : C) (rows : List R) (cols : List C) :
    IsColExcursion k c₀ rows cols ↔ IsRowExcursion k c₀ cols rows := by
  have hsw_eq : ∀ (hr : rows.length = k) (hc : cols.length = k) (hk : 0 < k)
      (hlast : cols[k - 1]'(by omega) = c₀),
      swapSidesWalk (excursionWalkCol c₀ rows cols hr hc) =
        excursionWalkRow cols rows hc hr := by
    intro hr hc hk hlast; ext t
    · by_cases htm : t.val + 1 < k
      · dsimp only [swapSidesWalk, excursionWalkCol, excursionWalkRow]
        have hne : (nextIdx t).val ≠ 0 := by simp [val_nextIdx, Nat.mod_eq_of_lt htm]
        rw [ite_eq_right hne]
        exact getElem_congr_idx (by simp [val_nextIdx, Nat.mod_eq_of_lt htm])
      · have htop : t.val + 1 = k := by have := t.isLt; omega
        dsimp only [swapSidesWalk, excursionWalkCol, excursionWalkRow]
        have heq0 : (nextIdx t).val = 0 := by simp [val_nextIdx, htop]
        rw [ite_eq_left heq0]
        have hk1 : t.val = k - 1 := by omega
        exact ((getElem_congr_idx hk1).trans hlast).symm
    · rfl
  have hinj : Function.Injective (Sum.swap : R ⊕ C → C ⊕ R) :=
    fun a b h ↦ by cases a <;> cases b <;> simp_all
  constructor
  · rintro ⟨hr, hc, h⟩
    refine ⟨hc, hr, fun hk ↦ ?_⟩
    obtain ⟨hlast, hcard, hmult⟩ := h hk
    have hsw := hsw_eq hr hc hk hlast
    refine ⟨hlast, ?_, ?_⟩
    · rw [← hsw, vertexFinset_swapSidesWalk, Finset.card_image_of_injective _ hinj]; exact hcard
    · intro e he
      rw [← hsw, edgeFinset_swapSidesWalk, Finset.mem_image] at he
      rcases he with ⟨e', he', rfl⟩
      rw [← hsw, edgeMult_swapSidesWalk, Prod.swap_swap]; exact hmult e' he'
  · rintro ⟨hc, hr, h⟩
    refine ⟨hr, hc, fun hk ↦ ?_⟩
    obtain ⟨hlast, hcard, hmult⟩ := h hk
    have hsw := hsw_eq hr hc hk hlast
    refine ⟨hlast, ?_, ?_⟩
    · rw [← hsw, vertexFinset_swapSidesWalk, Finset.card_image_of_injective _ hinj] at hcard
      exact hcard
    · intro e he
      have he' : e.swap ∈ (excursionWalkRow cols rows hc hr).edgeFinset := by
        rw [← hsw, edgeFinset_swapSidesWalk]; exact Finset.mem_image_of_mem _ he
      have hm := hmult e.swap he'
      rwa [← hsw, edgeMult_swapSidesWalk, Prod.swap_swap] at hm

private lemma idxOf_lt_of_mem {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    l.idxOf x < l.length := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp
    · simp only [List.mem_cons] at hx
      rw [List.idxOf_cons_ne _ hax, List.length_cons]
      exact Nat.succ_lt_succ (ih (hx.resolve_left (Ne.symm hax)))

private lemma getElem_idxOf_of_mem {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    l[l.idxOf x]'(idxOf_lt_of_mem hx) = x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp
    · simp only [List.mem_cons] at hx
      simp [List.idxOf_cons_ne _ hax, ih (hx.resolve_left (Ne.symm hax))]

private lemma getElem_ne_of_lt_idxOf {α : Type*} [DecidableEq α] {x : α} {l : List α} {i : ℕ}
    (hi : i < l.idxOf x) (hl : i < l.length) : l[i]'hl ≠ x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp at hi
    · cases i with
      | zero => exact hax
      | succ j =>
        rw [List.idxOf_cons_ne _ hax] at hi
        exact ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl)

private lemma excursion_tree_props [DecidableEq R] [DecidableEq C] {m : ℕ} {r₀ : R}
    {rows : List R} {cols : List C} (hr : rows.length = m + 1) (hc : cols.length = m + 1)
    (hlast : rows[m]'(by omega) = r₀)
    (hcardV : (excursionWalkRow rows cols hr hc).vertexFinset.card = m + 2)
    (hmult : ∀ e ∈ (excursionWalkRow rows cols hr hc).edgeFinset,
      2 ≤ (excursionWalkRow rows cols hr hc).edgeMult e) :
    ∃ (j : ℕ) (hj : j ≤ m), j = rows.idxOf r₀ ∧
      rows[j]'(by omega) = r₀ ∧ cols[0]'(by omega) = cols[j]'(by omega) ∧
      ((bipartiteEdgeGraph (excursionWalkRow rows cols hr hc).edgeFinset).induce
        ((excursionWalkRow rows cols hr hc).vertexFinset : Set (R ⊕ C))).IsTree ∧
      ¬ (bipartiteEdgeGraph ((excursionWalkRow rows cols hr hc).edgeFinset.erase
          (r₀, cols[0]'(by omega)))).Reachable (Sum.inl r₀) (Sum.inr (cols[0]'(by omega))) ∧
      (∀ t : Fin (m + 1),
        (excursionWalkRow rows cols hr hc).evenEdge t = (r₀, cols[0]'(by omega)) → t.val = j) ∧
      (∀ t : Fin (m + 1),
        (excursionWalkRow rows cols hr hc).oddEdge t = (r₀, cols[0]'(by omega)) → t.val = m) := by
  set w := excursionWalkRow rows cols hr hc
  have hmemr₀ : r₀ ∈ rows := by rw [← hlast]; exact List.getElem_mem _
  set j := rows.idxOf r₀
  have hj_lt : j < m + 1 := hr ▸ idxOf_lt_of_mem hmemr₀
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj_lt
  have hrows_j : rows[j]'(by omega) = r₀ := getElem_idxOf_of_mem hmemr₀
  have hEV : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
  have hsum2 : 2 * w.edgeFinset.card ≤ 2 * (m + 1) := by
    rw [← w.sum_edgeMult_eq]
    calc 2 * w.edgeFinset.card = ∑ _e ∈ w.edgeFinset, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ w.edgeFinset, w.edgeMult e := Finset.sum_le_sum hmult
  have hconn := w.connected_induce_vertexFinset (Nat.succ_pos m)
  have hleV := card_le_card_edgeFinset_add_one_of_connected hEV hconn
  have hcardE : w.edgeFinset.card = m + 1 := by omega
  have htree := isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconn (by omega)
  have hmult2 : ∀ e ∈ w.edgeFinset, w.edgeMult e = 2 := by
    have hsum_eq : ∑ _e ∈ w.edgeFinset, 2 = ∑ e ∈ w.edgeFinset, w.edgeMult e := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, hcardE, w.sum_edgeMult_eq]
    exact fun e he ↦ ((Finset.sum_eq_sum_iff_of_le hmult).mp hsum_eq e he).symm
  set e₀ := w.evenEdge ⟨j, hj_lt⟩
  have hbridge := not_reachable_erase_of_isTree hEV htree (w.evenEdge_mem_edgeFinset ⟨j, hj_lt⟩)
  have hcols_j : cols[0]'(by omega) = cols[j]'(by omega) := by
    let wPref : BipartiteClosedWalk R C (j + 1) :=
      { row := fun t ↦ rows[t.val]'(by omega), col := fun t ↦ cols[t.val]'(by omega) }
    have hwPrefE : wPref.edgeFinset ⊆ w.edgeFinset := by
      intro e he
      rw [BipartiteClosedWalk.edgeFinset_def] at he
      rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨t, _, rfl⟩
      · exact w.evenEdge_mem_edgeFinset ⟨t.val, by omega⟩
      · by_cases htj : t.val < j
        · convert w.oddEdge_mem_edgeFinset ⟨t.val, by omega⟩ using 1
          have hnt : nextIdx t = ⟨t.val + 1, by omega⟩ := by
            ext; simp [val_nextIdx, Nat.mod_eq_of_lt (by omega : t.val + 1 < j + 1)]
          have hnw : nextIdx (⟨t.val, by omega⟩ : Fin (m + 1)) = ⟨t.val + 1, by omega⟩ := by
            ext; simp [val_nextIdx, Nat.mod_eq_of_lt (by omega : t.val + 1 < m + 1)]
          simp [BipartiteClosedWalk.oddEdge_apply, wPref, w, excursionWalkRow, hnt, hnw]
        · have htop : t.val = j := by omega
          convert w.oddEdge_mem_edgeFinset ⟨m, Nat.lt_succ_self m⟩ using 1
          have hnt : nextIdx t = ⟨0, Nat.succ_pos j⟩ := by ext; simp [val_nextIdx, htop]
          have hnw : nextIdx (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := by
            ext; simp [val_nextIdx]
          simp [BipartiteClosedWalk.oddEdge_apply, wPref, w, excursionWalkRow, hnt, hnw, htop,
            hrows_j, hlast]
    have hparP := wPref.card_filter_evenEdge_eq_oddEdge_of_bridge hwPrefE hbridge
    have hevenP : (Finset.univ.filter fun t : Fin (j + 1) ↦ wPref.evenEdge t = e₀).Nonempty :=
      ⟨⟨j, Nat.lt_succ_self j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [BipartiteClosedWalk.evenEdge_apply, wPref, e₀, w, excursionWalkRow, hrows_j]⟩⟩
    rcases Finset.card_pos.mp (hparP ▸ Finset.card_pos.mpr hevenP) with ⟨u, hu⟩
    have hu_eq := (Finset.mem_filter.mp hu).2
    by_cases huj : u.val < j
    · exact False.elim (getElem_ne_of_lt_idxOf huj (by omega)
        ((congrArg Prod.fst hu_eq).trans hrows_j))
    · have hutop : u.val = j := by omega
      have hnt : nextIdx u = ⟨0, Nat.succ_pos j⟩ := by ext; simp [val_nextIdx, hutop]
      simpa [BipartiteClosedWalk.oddEdge_apply, wPref, e₀, w, excursionWalkRow, hnt] using
        congrArg Prod.snd hu_eq
  have he₀_eq : e₀ = (r₀, cols[0]'(by omega)) := by
    simp [e₀, w, excursionWalkRow, hrows_j, hcols_j]
  have hparW := w.card_filter_evenEdge_eq_oddEdge_of_bridge Finset.Subset.rfl hbridge
  have hm_e₀ := hmult2 e₀ (w.evenEdge_mem_edgeFinset ⟨j, hj_lt⟩)
  rw [w.edgeMult_def] at hm_e₀
  dsimp only [e₀] at hparW hm_e₀
  have heven1 : (Finset.univ.filter fun t : Fin (m + 1) ↦
      w.evenEdge t = w.evenEdge ⟨j, hj_lt⟩).card = 1 := by omega
  have hodd1 : (Finset.univ.filter fun t : Fin (m + 1) ↦
      w.oddEdge t = w.evenEdge ⟨j, hj_lt⟩).card = 1 := by omega
  have heven_uniq : ∀ t : Fin (m + 1), w.evenEdge t = (r₀, cols[0]'(by omega)) → t.val = j := by
    intro t ht; rcases Finset.card_eq_one.mp heven1 with ⟨t₀, ht₀⟩
    have h1 : t ∈ ({t₀} : Finset (Fin (m + 1))) :=
      ht₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.trans he₀_eq.symm⟩
    have h2 : (⟨j, hj_lt⟩ : Fin (m + 1)) ∈ ({t₀} : Finset (Fin (m + 1))) :=
      ht₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact congrArg Fin.val ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
  have hodd_uniq : ∀ t : Fin (m + 1), w.oddEdge t = (r₀, cols[0]'(by omega)) → t.val = m := by
    intro t ht; rcases Finset.card_eq_one.mp hodd1 with ⟨t₀, ht₀⟩
    have h1 : t ∈ ({t₀} : Finset (Fin (m + 1))) :=
      ht₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.trans he₀_eq.symm⟩
    have h2 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ ({t₀} : Finset (Fin (m + 1))) := by
      have hnt : nextIdx (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := by
        ext; simp [val_nextIdx]
      exact ht₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [BipartiteClosedWalk.oddEdge_apply, w, excursionWalkRow, hnt, hlast, hrows_j,
          hcols_j]⟩
    exact congrArg Fin.val ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
  have hbridge' : ¬ (bipartiteEdgeGraph (w.edgeFinset.erase (r₀, cols[0]'(by omega)))).Reachable
      (Sum.inl r₀) (Sum.inr (cols[0]'(by omega))) := by
    have hbr := hbridge
    change ¬ (bipartiteEdgeGraph (w.edgeFinset.erase e₀)).Reachable
      (Sum.inl e₀.1) (Sum.inr e₀.2) at hbr
    rwa [he₀_eq] at hbr
  exact ⟨j, hj_le, rfl, hrows_j, hcols_j, htree, hbridge', heven_uniq, hodd_uniq⟩

private lemma excursion_subwalk_props [DecidableEq R] [DecidableEq C] {m k : ℕ}
    (w : BipartiteClosedWalk R C (m + 1))
    (htree : ((bipartiteEdgeGraph w.edgeFinset).induce (w.vertexFinset : Set (R ⊕ C))).IsTree)
    (ws : BipartiteClosedWalk R C k) (hk : 0 < k)
    (fe fo : Fin k → Fin (m + 1))
    (hfe : ∀ t, ws.evenEdge t = w.evenEdge (fe t))
    (hfo : ∀ t, ws.oddEdge t = w.oddEdge (fo t)) :
    ws.vertexFinset.card ≤ k + 1 ∧ ∀ e ∈ ws.edgeFinset, 2 ≤ ws.edgeMult e := by
  have hsubE : ws.edgeFinset ⊆ w.edgeFinset := by
    intro e he
    rw [BipartiteClosedWalk.edgeFinset_def] at he
    rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨t, _, rfl⟩
    · exact (hfe t).symm ▸ w.evenEdge_mem_edgeFinset (fe t)
    · exact (hfo t).symm ▸ w.oddEdge_mem_edgeFinset (fo t)
  have hEVw : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
  have hmult : ∀ e ∈ ws.edgeFinset, 2 ≤ ws.edgeMult e := fun e he ↦ by
    rcases ws.even_edgeMult_of_bridge hsubE
        (not_reachable_erase_of_isTree hEVw htree (hsubE he)) with ⟨q, hq⟩
    have hpos := (BipartiteClosedWalk.mem_edgeFinset ws e).mp he
    omega
  have hsum : 2 * ws.edgeFinset.card ≤ 2 * k := by
    rw [← ws.sum_edgeMult_eq]
    calc 2 * ws.edgeFinset.card = ∑ _e ∈ ws.edgeFinset, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ ws.edgeFinset, ws.edgeMult e := Finset.sum_le_sum hmult
  have hEVs : edgeEndpoints ws.edgeFinset ⊆ ws.vertexFinset := by rw [edgeEndpoints_edgeFinset]
  have hV := card_le_card_edgeFinset_add_one_of_connected hEVs (ws.connected_induce_vertexFinset hk)
  exact ⟨by omega, hmult⟩

private lemma getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by subst h; rfl

private lemma card_split_eq {a b c d : ℕ} (ha : a ≤ b + 1) (hc : c ≤ d - b + 1)
    (hsum : d + 2 ≤ a + c) (hbd : b ≤ d) : a = b + 1 ∧ c = d - b + 1 := by omega

private lemma split_isRowExcursion [DecidableEq R] [DecidableEq C] {m : ℕ} {r₀ : R}
    {rows : List R} {cols : List C} (hr : rows.length = m + 1) (hc : cols.length = m + 1)
    (h : IsRowExcursion (m + 1) r₀ rows cols) :
    ∃ (j : ℕ) (_ : j ≤ m), j = rows.idxOf r₀ ∧ cols[0]'(by omega) = cols[j]'(by omega) ∧
      IsColExcursion j (cols[0]'(by omega)) (rows.take j) (cols.tail.take j) ∧
      IsRowExcursion (m - j) r₀ (rows.drop (j + 1)) (cols.tail.drop j) ∧
      (∀ x ∈ rows.take j, x ≠ r₀) ∧
      (∀ y ∈ cols.tail.drop j, y ≠ cols[0]'(by omega)) ∧
      List.Disjoint (rows.take j) (rows.drop (j + 1)) ∧
      List.Disjoint (cols.tail.take j) (cols.tail.drop j) := by
  classical
  rcases h with ⟨hr', hc', hbody⟩
  obtain ⟨hlast', hcardV, hmult⟩ := hbody (Nat.succ_pos m)
  have hlast : rows[m]'(by omega) = r₀ := hlast'
  obtain ⟨j, hj_le, hj_idx, hrows_j, hcols_j, htree, hbridge, heven_uniq, hodd_uniq⟩ :=
    excursion_tree_props hr' hc' hlast hcardV hmult
  set w := excursionWalkRow rows cols hr' hc'
  have hj_lt : j < m + 1 := by omega
  set child := cols[0]'(by omega)
  set e₀ : R × C := (r₀, child)
  set subRows := rows.take j
  set subCols := cols.tail.take j
  set restRows := rows.drop (j + 1)
  set restCols := cols.tail.drop j
  have hsr : subRows.length = j := by simp [subRows, hr', hj_le.trans (Nat.le_succ m)]
  have hsc : subCols.length = j := by simp [subCols, hc', hj_le]
  have hrr : restRows.length = m - j := by simp [restRows, hr']
  have hrc : restCols.length = m - j := by simp [restCols, hc']
  let A : Finset (R ⊕ C) := w.vertexFinset.filter fun v ↦
    (bipartiteEdgeGraph (w.edgeFinset.erase e₀)).Reachable (Sum.inl r₀) v
  let V₁ : Finset (R ⊕ C) :=
    if hj0 : 0 < j then (excursionWalkCol child subRows subCols hsr hsc).vertexFinset
    else {Sum.inr child}
  let V₂ : Finset (R ⊕ C) :=
    if hm0 : 0 < m - j then (excursionWalkRow restRows restCols hrr hrc).vertexFinset
    else {Sum.inl r₀}
  have hws_even : ∀ (hj0 : 0 < j) (t : Fin j),
      (excursionWalkCol child subRows subCols hsr hsc).evenEdge t =
        w.evenEdge ⟨t.val, by omega⟩ := by
    intro hj0 t; simp only [BipartiteClosedWalk.evenEdge_apply, excursionWalkCol]; congr 1
    · simp [subRows, w, excursionWalkRow]
    · by_cases ht0 : t.val = 0
      · simp [ht0, child, w, excursionWalkRow]
      · simp [ht0, subCols, List.getElem_tail, show t.val - 1 + 1 = t.val by omega, w,
          excursionWalkRow]
  have hws_odd : ∀ (hj0 : 0 < j) (t : Fin j),
      (excursionWalkCol child subRows subCols hsr hsc).oddEdge t = w.oddEdge ⟨t.val, by omega⟩ := by
    intro hj0 t
    have hnw : nextIdx (⟨t.val, by omega⟩ : Fin (m + 1)) = ⟨t.val + 1, by omega⟩ := by
      ext; simp [val_nextIdx, Nat.mod_eq_of_lt (by omega : t.val + 1 < m + 1)]
    simp only [BipartiteClosedWalk.oddEdge_apply, excursionWalkCol]; congr 1
    · simp [subRows, w, excursionWalkRow]
    · simp only [w, excursionWalkRow, hnw]
      by_cases htop : t.val + 1 < j
      · have hnt : nextIdx t = ⟨t.val + 1, htop⟩ := by
          ext; simp [val_nextIdx, Nat.mod_eq_of_lt htop]
        simp [hnt, subCols, List.getElem_tail]
      · have htop' : t.val + 1 = j := by omega
        have hnt : nextIdx t = ⟨0, hj0⟩ := by ext; simp [val_nextIdx, htop']
        simp [hnt, child, htop', hcols_j]
  have hwr_even : ∀ (hm0 : 0 < m - j) (t : Fin (m - j)),
      (excursionWalkRow restRows restCols hrr hrc).evenEdge t =
        w.evenEdge ⟨j + 1 + t.val, by omega⟩ := fun hm0 t ↦ by
    simp [BipartiteClosedWalk.evenEdge_apply, excursionWalkRow, restRows, restCols, w]
  have hwr_odd : ∀ (hm0 : 0 < m - j) (t : Fin (m - j)),
      (excursionWalkRow restRows restCols hrr hrc).oddEdge t =
        w.oddEdge (if htop : t.val + 1 < m - j then ⟨j + 1 + t.val, by omega⟩ else ⟨j, hj_lt⟩) := by
    intro hm0 t; split_ifs with htop
    · have hnt : nextIdx t = ⟨t.val + 1, htop⟩ := by ext; simp [val_nextIdx, Nat.mod_eq_of_lt htop]
      have hnw : nextIdx (⟨j + 1 + t.val, by omega⟩ : Fin (m + 1)) =
          ⟨j + 1 + (t.val + 1), by omega⟩ := by
        ext; simp [val_nextIdx, Nat.mod_eq_of_lt (by omega : j + 1 + t.val + 1 < m + 1)]; omega
      simp only [BipartiteClosedWalk.oddEdge_apply, excursionWalkRow, hnt, hnw, restRows, restCols,
        w, List.getElem_drop, List.getElem_tail]
      exact Prod.ext (getElem_congr_idx (by omega) _ _) (getElem_congr_idx (by omega) _ _)
    · have ht_top : t.val + 1 = m - j := by omega
      have hnt : nextIdx t = ⟨0, hm0⟩ := by ext; simp [val_nextIdx, ht_top]
      have hnw : nextIdx (⟨j, hj_lt⟩ : Fin (m + 1)) = ⟨j + 1, by omega⟩ := by
        ext; simp [val_nextIdx, Nat.mod_eq_of_lt (by omega : j + 1 < m + 1)]
      simp [BipartiteClosedWalk.oddEdge_apply, excursionWalkRow, hnt, hnw, restRows, restCols,
        show j + 1 + t.val = m by omega, hlast, hrows_j, w]
  have hsub_edge : ∀ (hj0 : 0 < j),
      (excursionWalkCol child subRows subCols hsr hsc).edgeFinset ⊆ w.edgeFinset.erase e₀ := by
    intro hj0 e he
    let ws := excursionWalkCol child subRows subCols hsr hsc
    rw [BipartiteClosedWalk.edgeFinset_def] at he
    rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨t, _, rfl⟩
    · refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hws_even hj0 t ▸ w.evenEdge_mem_edgeFinset _⟩
      have ht := t.isLt; have h1 := heven_uniq ⟨t.val, by omega⟩ ((hws_even hj0 t).symm.trans heq)
      dsimp only at h1; omega
    · refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hws_odd hj0 t ▸ w.oddEdge_mem_edgeFinset _⟩
      have ht := t.isLt; have h1 := hodd_uniq ⟨t.val, by omega⟩ ((hws_odd hj0 t).symm.trans heq)
      dsimp only at h1; omega
  have hrest_edge : ∀ (hm0 : 0 < m - j),
      (excursionWalkRow restRows restCols hrr hrc).edgeFinset ⊆ w.edgeFinset.erase e₀ := by
    intro hm0 e he
    let wr := excursionWalkRow restRows restCols hrr hrc
    rw [BipartiteClosedWalk.edgeFinset_def] at he
    rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨t, _, rfl⟩
    · refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hwr_even hm0 t ▸ w.evenEdge_mem_edgeFinset _⟩
      have ht := t.isLt
      have h1 := heven_uniq ⟨j + 1 + t.val, by omega⟩ ((hwr_even hm0 t).symm.trans heq)
      dsimp only at h1; omega
    · refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hwr_odd hm0 t ▸ w.oddEdge_mem_edgeFinset _⟩
      have ht := t.isLt; rw [hwr_odd hm0 t] at heq
      split_ifs at heq with htop
      · have h1 := hodd_uniq ⟨j + 1 + t.val, by omega⟩ heq; dsimp only at h1; omega
      · have h1 := hodd_uniq ⟨j, hj_lt⟩ heq; dsimp only at h1; omega
  have hV₁_nA : ∀ v ∈ V₁, v ∈ w.vertexFinset ∧ v ∉ A := by
    intro v hv; dsimp only [V₁] at hv; split_ifs at hv with hj0
    · let ws := excursionWalkCol child subRows subCols hsr hsc
      have hreach : (bipartiteEdgeGraph (w.edgeFinset.erase e₀)).Reachable (Sum.inr child) v :=
        ws.reachable_of_mem_vertexFinset hj0 (hsub_edge hj0)
          (by simpa [ws, excursionWalkCol] using ws.inr_mem_vertexFinset ⟨0, hj0⟩) hv
      have hvw : v ∈ w.vertexFinset := by
        rcases (BipartiteClosedWalk.mem_vertexFinset ws v).mp hv with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact (BipartiteClosedWalk.mem_vertexFinset w _).mpr
            (Or.inl ⟨⟨t.val, by omega⟩, by
              simp [ws, excursionWalkCol, subRows, w, excursionWalkRow]⟩)
        · refine (BipartiteClosedWalk.mem_vertexFinset w _).mpr (Or.inr ?_)
          by_cases ht0 : t.val = 0
          · exact ⟨⟨0, Nat.succ_pos m⟩, by
              simp [ws, excursionWalkCol, ht0, child, w, excursionWalkRow]⟩
          · exact ⟨⟨t.val, by omega⟩, by
              simp [ws, excursionWalkCol, ht0, subCols, List.getElem_tail,
                show t.val - 1 + 1 = t.val by omega, w, excursionWalkRow]⟩
      exact ⟨hvw, fun hA ↦ hbridge ((Finset.mem_filter.mp hA).2.trans hreach.symm)⟩
    · rw [Finset.mem_singleton] at hv; subst hv
      exact ⟨(BipartiteClosedWalk.mem_vertexFinset w _).mpr
        (Or.inr ⟨⟨0, Nat.succ_pos m⟩, rfl⟩), fun hA ↦ hbridge (Finset.mem_filter.mp hA).2⟩
  have hV₂_A : ∀ v ∈ V₂, v ∈ A := by
    intro v hv; dsimp only [V₂] at hv; split_ifs at hv with hm0
    · let wr := excursionWalkRow restRows restCols hrr hrc
      have hroot : Sum.inl r₀ ∈ wr.vertexFinset :=
        (BipartiteClosedWalk.mem_vertexFinset wr _).mpr (Or.inl ⟨⟨m - j - 1, by omega⟩, by
          simp [wr, excursionWalkRow, restRows, show j + 1 + (m - j - 1) = m by omega, hlast]⟩)
      have hreach : (bipartiteEdgeGraph (w.edgeFinset.erase e₀)).Reachable (Sum.inl r₀) v :=
        wr.reachable_of_mem_vertexFinset hm0 (hrest_edge hm0) hroot hv
      have hvw : v ∈ w.vertexFinset := by
        rcases (BipartiteClosedWalk.mem_vertexFinset wr v).mp hv with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact (BipartiteClosedWalk.mem_vertexFinset w _).mpr
            (Or.inl ⟨⟨j + 1 + t.val, by omega⟩, by simp [wr, excursionWalkRow, restRows, w]⟩)
        · exact (BipartiteClosedWalk.mem_vertexFinset w _).mpr
            (Or.inr ⟨⟨j + 1 + t.val, by omega⟩, by simp [wr, excursionWalkRow, restCols, w]⟩)
      exact Finset.mem_filter.mpr ⟨hvw, hreach⟩
    · rw [Finset.mem_singleton] at hv; subst hv
      exact Finset.mem_filter.mpr ⟨(BipartiteClosedWalk.mem_vertexFinset w _).mpr
        (Or.inl ⟨⟨j, hj_lt⟩, by simp [w, excursionWalkRow, hrows_j]⟩), Reachable.rfl⟩
  have hcover : w.vertexFinset ⊆ V₁ ∪ V₂ := by
    intro v hv
    rcases (BipartiteClosedWalk.mem_vertexFinset w v).mp hv with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · by_cases htj : t.val < j
      · refine Finset.mem_union_left _ ?_; dsimp only [V₁]
        rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_of_lt htj))]
        exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
          (Or.inl ⟨⟨t.val, htj⟩, by simp [excursionWalkCol, subRows, w, excursionWalkRow]⟩)
      · refine Finset.mem_union_right _ ?_; dsimp only [V₂]
        by_cases hteq : t.val = j
        · by_cases hm0 : 0 < m - j
          · rw [dite_eq_left_of_eq_true (eq_true hm0)]
            have hm_eq : j + 1 + (m - j - 1) = m := by
              rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hm0, Nat.add_sub_cancel' hj_le]
            exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
              (Or.inl ⟨⟨m - j - 1, Nat.sub_lt hm0 Nat.one_pos⟩, by
                simp [excursionWalkRow, restRows, hm_eq, hlast, w, hteq, hrows_j]⟩)
          · rw [dite_eq_right_of_eq_false (eq_false hm0)]; simp [w, excursionWalkRow, hteq, hrows_j]
        · have hj1 : j + 1 ≤ t.val := lt_of_le_of_ne (Nat.le_of_not_lt htj) (Ne.symm hteq)
          have hm0 : 0 < m - j := by have := t.isLt; omega
          rw [dite_eq_left_of_eq_true (eq_true hm0)]
          have ht_lt : t.val - (j + 1) < m - j := by have := t.isLt; omega
          have ht_eq : j + 1 + (t.val - (j + 1)) = t.val := Nat.add_sub_cancel' hj1
          exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr (Or.inl ⟨⟨t.val - (j + 1), ht_lt⟩,
            by simp [excursionWalkRow, restRows, ht_eq, w]⟩)
    · by_cases ht0 : t.val = 0
      · refine Finset.mem_union_left _ ?_; dsimp only [V₁]
        by_cases hj0 : 0 < j
        · rw [dite_eq_left_of_eq_true (eq_true hj0)]
          exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
            (Or.inr ⟨⟨0, hj0⟩, by simp [excursionWalkCol, child, w, excursionWalkRow, ht0]⟩)
        · rw [dite_eq_right_of_eq_false (eq_false hj0)]; simp [child, w, excursionWalkRow, ht0]
      · by_cases htj : t.val ≤ j
        · refine Finset.mem_union_left _ ?_; dsimp only [V₁]
          have hj0 : 0 < j := lt_of_lt_of_le (Nat.pos_of_ne_zero ht0) htj
          rw [dite_eq_left_of_eq_true (eq_true hj0)]
          by_cases hteq : t.val = j
          · exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr (Or.inr ⟨⟨0, hj0⟩, by
              simp [excursionWalkCol, child, w, excursionWalkRow, hteq, hcols_j]⟩)
          · have ht_lt : t.val < j := lt_of_le_of_ne htj hteq
            have ht_sub : t.val - 1 + 1 = t.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)
            exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr (Or.inr ⟨⟨t.val, ht_lt⟩, by
              simp [excursionWalkCol, ht0, subCols, List.getElem_tail, ht_sub, w,
                excursionWalkRow]⟩)
        · refine Finset.mem_union_right _ ?_; dsimp only [V₂]
          have hj1 : j + 1 ≤ t.val := Nat.lt_of_not_ge htj
          have hm0 : 0 < m - j := by have := t.isLt; omega
          rw [dite_eq_left_of_eq_true (eq_true hm0)]
          have ht_lt : t.val - (j + 1) < m - j := by have := t.isLt; omega
          have ht_eq : j + 1 + (t.val - (j + 1)) = t.val := Nat.add_sub_cancel' hj1
          exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr (Or.inr ⟨⟨t.val - (j + 1), ht_lt⟩,
            by simp [excursionWalkRow, restCols, w, ht_eq]⟩)
  have hdisjV : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    (hV₁_nA v hv₁).2 (hV₂_A v hv₂)
  have hsub_p : ∀ hj0 : 0 < j,
      (excursionWalkCol child subRows subCols hsr hsc).vertexFinset.card ≤ j + 1 ∧
        ∀ e ∈ (excursionWalkCol child subRows subCols hsr hsc).edgeFinset,
          2 ≤ (excursionWalkCol child subRows subCols hsr hsc).edgeMult e := fun hj0 ↦
    excursion_subwalk_props w htree _ hj0 (fun t ↦ ⟨t.val, by omega⟩) (fun t ↦ ⟨t.val, by omega⟩)
      (hws_even hj0) (hws_odd hj0)
  have hrest_p : ∀ hm0 : 0 < m - j,
      (excursionWalkRow restRows restCols hrr hrc).vertexFinset.card ≤ m - j + 1 ∧
        ∀ e ∈ (excursionWalkRow restRows restCols hrr hrc).edgeFinset,
          2 ≤ (excursionWalkRow restRows restCols hrr hrc).edgeMult e := fun hm0 ↦
    excursion_subwalk_props w htree _ hm0 (fun t ↦ ⟨j + 1 + t.val, by omega⟩)
      (fun t ↦ if htop : t.val + 1 < m - j then ⟨j + 1 + t.val, by omega⟩ else ⟨j, hj_lt⟩)
      (hwr_even hm0) (hwr_odd hm0)
  have hV₁_le : V₁.card ≤ j + 1 := by
    dsimp only [V₁]; split_ifs with hj0
    · exact (hsub_p hj0).1
    · simp
  have hV₂_le : V₂.card ≤ m - j + 1 := by
    dsimp only [V₂]; split_ifs with hm0
    · exact (hrest_p hm0).1
    · simp
  have hcard_un : w.vertexFinset.card ≤ V₁.card + V₂.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_of_disjoint hdisjV).le
  have hV₁_eq : V₁.card = j + 1 :=
    (card_split_eq hV₁_le hV₂_le (by rw [← hcardV]; exact hcard_un) hj_le).1
  have hV₂_eq : V₂.card = m - j + 1 :=
    (card_split_eq hV₁_le hV₂_le (by rw [← hcardV]; exact hcard_un) hj_le).2
  have hsub_exc : IsColExcursion j child subRows subCols := by
    refine ⟨hsr, hsc, fun hj0 ↦ ?_⟩
    have hV1' : (excursionWalkCol child subRows subCols hsr hsc).vertexFinset.card = j + 1 := by
      simpa [V₁, hj0] using hV₁_eq
    have hlast1 : subCols[j - 1]'(by omega) = child := by
      simp [subCols, List.getElem_tail, Nat.sub_add_cancel hj0, child, hcols_j]
    exact ⟨hlast1, hV1', (hsub_p hj0).2⟩
  have hrest_exc : IsRowExcursion (m - j) r₀ restRows restCols := by
    refine ⟨hrr, hrc, fun hm0 ↦ ?_⟩
    have hV2' : (excursionWalkRow restRows restCols hrr hrc).vertexFinset.card = m - j + 1 := by
      simpa [V₂, hm0] using hV₂_eq
    have hm_eq : j + 1 + (m - j - 1) = m := by
      rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hm0, Nat.add_sub_cancel' hj_le]
    have hlast2 : restRows[m - j - 1]'(by omega) = r₀ := by
      simp [restRows, hm_eq, hlast]
    exact ⟨hlast2, hV2', (hrest_p hm0).2⟩
  have hmem_V₁_row : ∀ x ∈ subRows, Sum.inl x ∈ V₁ := fun x hx ↦ by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < j := hsr ▸ hi
    have hj0 : 0 < j := Nat.zero_lt_of_lt hi'
    dsimp only [V₁]; rw [dite_eq_left_of_eq_true (eq_true hj0)]
    exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
      (Or.inl ⟨⟨i, hi'⟩, by simp [excursionWalkCol]⟩)
  have hmem_V₁_col : ∀ y ∈ subCols, Sum.inr y ∈ V₁ := fun y hy ↦ by
    rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
    have hi' : i < j := hsc ▸ hi
    have hj0 : 0 < j := Nat.zero_lt_of_lt hi'
    dsimp only [V₁]; rw [dite_eq_left_of_eq_true (eq_true hj0)]
    by_cases htop : i + 1 < j
    · exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
        (Or.inr ⟨⟨i + 1, htop⟩, by simp [excursionWalkCol]⟩)
    · have hieq : i = j - 1 := by omega
      exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
        (Or.inr ⟨⟨0, hj0⟩, by
          simp [excursionWalkCol, hieq, subCols, List.getElem_tail,
            Nat.sub_add_cancel hj0, child, hcols_j]⟩)
  have hmem_V₂_row : ∀ x ∈ restRows, Sum.inl x ∈ V₂ := fun x hx ↦ by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < m - j := hrr ▸ hi
    have hm0 : 0 < m - j := Nat.zero_lt_of_lt hi'
    dsimp only [V₂]; rw [dite_eq_left_of_eq_true (eq_true hm0)]
    exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
      (Or.inl ⟨⟨i, hi'⟩, by simp [excursionWalkRow]⟩)
  have hmem_V₂_col : ∀ y ∈ restCols, Sum.inr y ∈ V₂ := fun y hy ↦ by
    rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
    have hi' : i < m - j := hrc ▸ hi
    have hm0 : 0 < m - j := Nat.zero_lt_of_lt hi'
    dsimp only [V₂]; rw [dite_eq_left_of_eq_true (eq_true hm0)]
    exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
      (Or.inr ⟨⟨i, hi'⟩, by simp [excursionWalkRow]⟩)
  have hr₀_V₂ : Sum.inl r₀ ∈ V₂ := by
    dsimp only [V₂]; split_ifs with hm0
    · refine (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
        (Or.inl ⟨⟨m - j - 1, Nat.sub_lt hm0 Nat.one_pos⟩, ?_⟩)
      dsimp only [excursionWalkRow, restRows]; rw [List.getElem_drop]
      have hm_eq : j + 1 + (m - j - 1) = m := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hm0, Nat.add_sub_cancel' hj_le]
      exact congrArg Sum.inl (((getElem_congr_idx hm_eq _ _).trans hlast).symm)
    · exact Finset.mem_singleton_self _
  have hchild_V₁ : Sum.inr child ∈ V₁ := by
    dsimp only [V₁]; split_ifs with hj0
    · exact (BipartiteClosedWalk.mem_vertexFinset _ _).mpr
        (Or.inr ⟨⟨0, hj0⟩, by simp [excursionWalkCol]⟩)
    · exact Finset.mem_singleton_self _
  refine ⟨j, hj_le, hj_idx, hcols_j, hsub_exc, hrest_exc, ?_, ?_, ?_, ?_⟩
  · intro x hx hrx
    exact Finset.disjoint_left.mp hdisjV (hmem_V₁_row x hx) (hrx ▸ hr₀_V₂)
  · intro y hy hyc
    exact Finset.disjoint_left.mp hdisjV (hyc ▸ hchild_V₁) (hmem_V₂_col y hy)
  · exact List.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Finset.disjoint_left.mp hdisjV (hmem_V₁_row x hx₁) (hmem_V₂_row x hx₂)
  · exact List.disjoint_left.mpr fun y hy₁ hy₂ ↦
      Finset.disjoint_left.mp hdisjV (hmem_V₁_col y hy₁) (hmem_V₂_col y hy₂)

private lemma split_isColExcursion [DecidableEq R] [DecidableEq C] {m : ℕ} {c₀ : C}
    {rows : List R} {cols : List C} (hr : rows.length = m + 1) (hc : cols.length = m + 1)
    (h : IsColExcursion (m + 1) c₀ rows cols) :
    ∃ (j : ℕ) (_ : j ≤ m), j = cols.idxOf c₀ ∧ rows[0]'(by omega) = rows[j]'(by omega) ∧
      IsRowExcursion j (rows[0]'(by omega)) (rows.tail.take j) (cols.take j) ∧
      IsColExcursion (m - j) c₀ (rows.tail.drop j) (cols.drop (j + 1)) ∧
      (∀ y ∈ cols.take j, y ≠ c₀) ∧
      (∀ x ∈ rows.tail.drop j, x ≠ rows[0]'(by omega)) ∧
      List.Disjoint (rows.tail.take j) (rows.tail.drop j) ∧
      List.Disjoint (cols.take j) (cols.drop (j + 1)) := by
  have hs := split_isRowExcursion hc hr ((isColExcursion_iff_isRowExcursion_swap c₀ rows cols).mp h)
  rcases hs with ⟨j, hj_le, hj_idx, hrowj, hsub, hrest, hnotc, hnotr, hdisjC, hdisjR⟩
  exact ⟨j, hj_le, hj_idx, hrowj, (isColExcursion_iff_isRowExcursion_swap _ _ _).mp hsub,
    (isColExcursion_iff_isRowExcursion_swap c₀ _ _).mpr hrest, hnotc, hnotr, hdisjR, hdisjC⟩

private lemma parse_excursion_aux [DecidableEq R] [DecidableEq C] :
    ∀ k : ℕ,
      (∀ (r₀ : R) (rows : List R) (cols : List C) (hr : rows.length = k) (hc : cols.length = k),
        IsRowExcursion k r₀ rows cols →
        let t := PlanarTree.parseRow k r₀ rows cols hr hc
        PlanarTree.rowsFromRow r₀ t = rows ∧
          PlanarTree.colsFromRow r₀ t = cols ∧
          t.newRows.Nodup ∧ t.newCols.Nodup ∧ r₀ ∉ t.newRows) ∧
      (∀ (c₀ : C) (rows : List R) (cols : List C) (hr : rows.length = k) (hc : cols.length = k),
        IsColExcursion k c₀ rows cols →
        let t := PlanarTree.parseCol k c₀ rows cols hr hc
        PlanarTree.rowsFromCol c₀ t = rows ∧
          PlanarTree.colsFromCol c₀ t = cols ∧
          t.newRows.Nodup ∧ t.newCols.Nodup ∧ c₀ ∉ t.newCols) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨fun r₀ rows cols hr hc _ ↦ ?_, fun c₀ rows cols hr hc _ ↦ ?_⟩
      · have hr0 : rows = [] := List.eq_nil_of_length_eq_zero hr
        have hc0 : cols = [] := List.eq_nil_of_length_eq_zero hc
        simp [PlanarTree.parseRow_zero, PlanarTree.rowsFromRow_nil, PlanarTree.colsFromRow_nil,
          hr0, hc0]
      · have hr0 : rows = [] := List.eq_nil_of_length_eq_zero hr
        have hc0 : cols = [] := List.eq_nil_of_length_eq_zero hc
        simp [PlanarTree.parseCol_zero, PlanarTree.rowsFromCol_nil, PlanarTree.colsFromCol_nil,
          hr0, hc0]
    | succ m =>
      refine ⟨fun r₀ rows cols hr hc hex ↦ ?_, fun c₀ rows cols hr hc hex ↦ ?_⟩
      · rcases split_isRowExcursion hr hc hex with
          ⟨j, hj_le, hj_idx, _, hsub, hrest, hnotr, hnotc, hdisjR, hdisjC⟩
        let jNat := min (rows.idxOf r₀) m
        have hj_eq : jNat = j := by rw [hj_idx]; exact Nat.min_eq_left (hj_idx ▸ hj_le)
        let child := cols[0]'(by omega)
        have hsub_ih := (ih jNat (by omega)).2 child (rows.take jNat) (cols.tail.take jNat)
          (by simp [hr, jNat]) (by simp [hc, jNat]) (hj_eq ▸ hsub)
        have hrest_ih := (ih (m - jNat) (by omega)).1 r₀ (rows.drop (jNat + 1))
          (cols.tail.drop jNat) (by simp [hr]) (by simp [hc]) (hj_eq ▸ hrest)
        rcases hsub_ih with ⟨hsr, hsc, hnodupRs, hnodupCs, hchild_nmem⟩
        rcases hrest_ih with ⟨hrr, hrc, hnodupRr, hnodupCr, hr₀_nmem⟩
        have hmem_r₀ : r₀ ∈ rows := by
          rcases hex with ⟨_, _, hb⟩; rw [← (hb (Nat.succ_pos m)).1]; exact List.getElem_mem _
        have hrows_j : rows[jNat]'(by omega) = r₀ :=
          (getElem_congr_idx (hj_eq.trans hj_idx) _ _).trans (getElem_idxOf_of_mem hmem_r₀)
        have hrows_eq : rows.take jNat ++ r₀ :: rows.drop (jNat + 1) = rows := by
          rw [← hrows_j, ← List.singleton_append, ← List.append_assoc,
            List.take_append_getElem (l := rows) (i := jNat) (by omega), List.take_append_drop]
        have hcols_eq : child :: (cols.tail.take jNat ++ cols.tail.drop jNat) = cols := by
          rw [List.take_append_drop]
          rcases cols with _ | ⟨c, cs⟩ <;> [simp at hc; rfl]
        have hmem_subR : ∀ x ∈ (PlanarTree.parseCol jNat child _ _ _ _).newRows,
            x ∈ rows.take jNat := fun x hx ↦ by
          rwa [← hsr, PlanarTree.mem_rowsFromCol_iff]
        have hmem_restR : ∀ x ∈ (PlanarTree.parseRow (m - jNat) r₀ _ _ _ _).newRows,
            x ∈ rows.drop (jNat + 1) := fun x hx ↦ by
          have := (PlanarTree.mem_rowsFromRow_iff r₀ _ x).mpr (Or.inl hx)
          rwa [hrr] at this
        have hmem_subC : ∀ y ∈ (PlanarTree.parseCol jNat child _ _ _ _).newCols,
            y ∈ cols.tail.take jNat := fun y hy ↦ by
          have := (PlanarTree.mem_colsFromCol_iff child _ y).mpr (Or.inl hy)
          rwa [hsc] at this
        have hmem_restC : ∀ y ∈ (PlanarTree.parseRow (m - jNat) r₀ _ _ _ _).newCols,
            y ∈ cols.tail.drop jNat := fun y hy ↦ by
          rwa [← hrc, PlanarTree.mem_colsFromRow_iff]
        rw [PlanarTree.parseRow_succ]
        dsimp only [jNat, child] at hsr hsc hrr hrc hrows_eq hcols_eq
        dsimp only [jNat, child] at hnodupRs hnodupCs hnodupRr hnodupCr hchild_nmem hr₀_nmem
        dsimp only [jNat, child] at hmem_subR hmem_restR hmem_subC hmem_restC
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [PlanarTree.rowsFromRow_consRow, hsr, hrr, hrows_eq]
        · rw [PlanarTree.colsFromRow_consRow, hsc, hrc, hcols_eq]
        · rw [PlanarTree.newRows_consRow, List.nodup_append]
          refine ⟨hnodupRs, hnodupRr, fun a ha b hb hab ↦ ?_⟩
          subst hab; exact (hj_eq ▸ hdisjR) (hmem_subR a ha) (hmem_restR a hb)
        · rw [PlanarTree.newCols_consRow, List.nodup_cons, List.nodup_append, List.mem_append,
            not_or]
          refine ⟨⟨hchild_nmem, fun h ↦ (hj_eq ▸ hnotc) _ (hmem_restC _ h) rfl⟩,
            hnodupCs, hnodupCr, fun a ha b hb hab ↦ ?_⟩
          subst hab; exact (hj_eq ▸ hdisjC) (hmem_subC a ha) (hmem_restC a hb)
        · rw [PlanarTree.newRows_consRow, List.mem_append, not_or]
          exact ⟨fun h ↦ (hj_eq ▸ hnotr) _ (hmem_subR _ h) rfl, hr₀_nmem⟩
      · rcases split_isColExcursion hr hc hex with
          ⟨j, hj_le, hj_idx, _, hsub, hrest, hnotc, hnotr, hdisjR, hdisjC⟩
        let jNat := min (cols.idxOf c₀) m
        have hj_eq : jNat = j := by rw [hj_idx]; exact Nat.min_eq_left (hj_idx ▸ hj_le)
        let child := rows[0]'(by omega)
        have hsub_ih := (ih jNat (by omega)).1 child (rows.tail.take jNat) (cols.take jNat)
          (by simp [hr, jNat]) (by simp [hc, jNat]) (hj_eq ▸ hsub)
        have hrest_ih := (ih (m - jNat) (by omega)).2 c₀ (rows.tail.drop jNat)
          (cols.drop (jNat + 1)) (by simp [hr]) (by simp [hc]) (hj_eq ▸ hrest)
        rcases hsub_ih with ⟨hsr, hsc, hnodupRs, hnodupCs, hchild_nmem⟩
        rcases hrest_ih with ⟨hrr, hrc, hnodupRr, hnodupCr, hc₀_nmem⟩
        have hmem_c₀ : c₀ ∈ cols := by
          rcases hex with ⟨_, _, hb⟩; rw [← (hb (Nat.succ_pos m)).1]; exact List.getElem_mem _
        have hcols_j : cols[jNat]'(by omega) = c₀ :=
          (getElem_congr_idx (hj_eq.trans hj_idx) _ _).trans (getElem_idxOf_of_mem hmem_c₀)
        have hcols_eq : cols.take jNat ++ c₀ :: cols.drop (jNat + 1) = cols := by
          rw [← hcols_j, ← List.singleton_append, ← List.append_assoc,
            List.take_append_getElem (l := cols) (i := jNat) (by omega), List.take_append_drop]
        have hrows_eq : child :: (rows.tail.take jNat ++ rows.tail.drop jNat) = rows := by
          rw [List.take_append_drop]
          rcases rows with _ | ⟨r, rs⟩ <;> [simp at hr; rfl]
        have hmem_subR : ∀ x ∈ (PlanarTree.parseRow jNat child _ _ _ _).newRows,
            x ∈ rows.tail.take jNat := fun x hx ↦ by
          have := (PlanarTree.mem_rowsFromRow_iff child _ x).mpr (Or.inl hx)
          rwa [hsr] at this
        have hmem_restR : ∀ x ∈ (PlanarTree.parseCol (m - jNat) c₀ _ _ _ _).newRows,
            x ∈ rows.tail.drop jNat := fun x hx ↦ by
          rwa [← hrr, PlanarTree.mem_rowsFromCol_iff]
        have hmem_subC : ∀ y ∈ (PlanarTree.parseRow jNat child _ _ _ _).newCols,
            y ∈ cols.take jNat := fun y hy ↦ by
          rwa [← hsc, PlanarTree.mem_colsFromRow_iff]
        have hmem_restC : ∀ y ∈ (PlanarTree.parseCol (m - jNat) c₀ _ _ _ _).newCols,
            y ∈ cols.drop (jNat + 1) := fun y hy ↦ by
          have := (PlanarTree.mem_colsFromCol_iff c₀ _ y).mpr (Or.inl hy)
          rwa [hrc] at this
        rw [PlanarTree.parseCol_succ]
        dsimp only [jNat, child] at hsr hsc hrr hrc hrows_eq hcols_eq
        dsimp only [jNat, child] at hnodupRs hnodupCs hnodupRr hnodupCr hchild_nmem hc₀_nmem
        dsimp only [jNat, child] at hmem_subR hmem_restR hmem_subC hmem_restC
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [PlanarTree.rowsFromCol_consCol, hsr, hrr, hrows_eq]
        · rw [PlanarTree.colsFromCol_consCol, hsc, hrc, hcols_eq]
        · rw [PlanarTree.newRows_consCol, List.nodup_cons, List.nodup_append, List.mem_append,
            not_or]
          refine ⟨⟨hchild_nmem, fun h ↦ (hj_eq ▸ hnotr) _ (hmem_restR _ h) rfl⟩,
            hnodupRs, hnodupRr, fun a ha b hb hab ↦ ?_⟩
          subst hab; exact (hj_eq ▸ hdisjR) (hmem_subR a ha) (hmem_restR a hb)
        · rw [PlanarTree.newCols_consCol, List.nodup_append]
          refine ⟨hnodupCs, hnodupCr, fun a ha b hb hab ↦ ?_⟩
          subst hab; exact (hj_eq ▸ hdisjC) (hmem_subC a ha) (hmem_restC a hb)
        · rw [PlanarTree.newCols_consCol, List.mem_append, not_or]
          exact ⟨fun h ↦ (hj_eq ▸ hnotc) _ (hmem_subC _ h) rfl, hc₀_nmem⟩

/-- Parsing a valid row excursion reproduces the row and column lists with distinct labels
disjoint from the root `r₀`. -/
lemma parseRow_isRowExcursion [DecidableEq R] [DecidableEq C] {k : ℕ} (r₀ : R) (rows : List R)
    (cols : List C) (hr : rows.length = k) (hc : cols.length = k)
    (h : IsRowExcursion k r₀ rows cols) :
    let t := PlanarTree.parseRow k r₀ rows cols hr hc
    PlanarTree.rowsFromRow r₀ t = rows ∧ PlanarTree.colsFromRow r₀ t = cols ∧
      t.newRows.Nodup ∧ t.newCols.Nodup ∧ r₀ ∉ t.newRows :=
  (parse_excursion_aux k).1 r₀ rows cols hr hc h

/-- Parsing a valid column excursion reproduces the row and column lists with distinct labels
disjoint from the root `c₀`. -/
lemma parseCol_isColExcursion [DecidableEq R] [DecidableEq C] {k : ℕ} (c₀ : C) (rows : List R)
    (cols : List C) (hr : rows.length = k) (hc : cols.length = k)
    (h : IsColExcursion k c₀ rows cols) :
    let t := PlanarTree.parseCol k c₀ rows cols hr hc
    PlanarTree.rowsFromCol c₀ t = rows ∧ PlanarTree.colsFromCol c₀ t = cols ∧
      t.newRows.Nodup ∧ t.newCols.Nodup ∧ c₀ ∉ t.newCols :=
  (parse_excursion_aux k).2 c₀ rows cols hr hc h

end TreeExcursionParsing

section ForestEdgesAndBlocks

variable {R C : Type*}

namespace CycleTreeForest

/-- Concatenated list of all tree edges `(r, c)` across a `CycleTreeForest` attached along cycle
`c`. -/
def forestEdges {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m) :
    List (R × C) :=
  (List.ofFn fun i : Fin r ↦
    PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
      PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).flatten

lemma forestEdges_def {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m) :
    forestEdges c f =
      (List.ofFn fun i : Fin r ↦
        PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
          PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).flatten := rfl

lemma mem_forestEdges_endpoints {r m : ℕ} {c : BipartiteClosedWalk R C r}
    {f : CycleTreeForest R C r m} {e : R × C} (he : e ∈ forestEdges c f) :
    e.1 ∈ f.newRows ∨ e.2 ∈ f.newCols := by
  rw [forestEdges, List.mem_flatten] at he
  rcases he with ⟨l, hl, hel⟩
  rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩
  rcases List.mem_append.mp hel with h | h
  · exact Or.inr (mem_newCols_of_rowTree (PlanarTree.mem_treeEdgesRow_endpoints _ _ h).2)
  · exact Or.inl (mem_newRows_of_colTree (PlanarTree.mem_treeEdgesCol_endpoints _ _ h).1)

lemma mem_forestEdges_not_mem_cycle [DecidableEq R] [DecidableEq C] {r m : ℕ}
    {c : BipartiteClosedWalk R C r} {f : CycleTreeForest R C r m}
    (hRc : ∀ x ∈ f.newRows, x ∉ c.rowFinset) (hCc : ∀ y ∈ f.newCols, y ∉ c.colFinset)
    {e : R × C} (he : e ∈ forestEdges c f) : e ∉ c.edgeFinset := by
  intro hec
  rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_image] at hec
  rcases hec with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;> rcases mem_forestEdges_endpoints he with h1 | h2
  · exact hRc _ h1 (by simp)
  · exact hCc _ h2 (by simp)
  · exact hRc _ h1 (by simp)
  · exact hCc _ h2 (by simp)

lemma nodup_forestEdges [DecidableEq R] [DecidableEq C] {r m : ℕ}
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m)
    (hR : f.newRows.Nodup) (hC : f.newCols.Nodup)
    (hRc : ∀ x ∈ f.newRows, x ∉ c.rowFinset) (hCc : ∀ y ∈ f.newCols, y ∉ c.colFinset) :
    (forestEdges c f).Nodup := by
  have hRf := hR; have hCf := hC
  rw [newRows_def, List.nodup_append] at hRf
  rw [newCols_def, List.nodup_append] at hCf
  have hRr := List.nodup_flatten.mp hRf.1
  have hRc' := List.nodup_flatten.mp hRf.2.1
  have hCr := List.nodup_flatten.mp hCf.1
  have hCc' := List.nodup_flatten.mp hCf.2.1
  have hnodup_each : ∀ i : Fin r,
      (PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
        PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).Nodup := by
    intro i; rw [List.nodup_append]
    refine ⟨PlanarTree.nodup_treeEdgesRow _ _ (hRr.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
        (hCr.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
        (fun h ↦ hRc _ (mem_newRows_of_rowTree h) (by simp)),
      PlanarTree.nodup_treeEdgesCol _ _ (hRc'.1 _ (List.mem_ofFn.mpr ⟨_, rfl⟩))
        (hCc'.1 _ (List.mem_ofFn.mpr ⟨_, rfl⟩))
        (fun h ↦ hCc _ (mem_newCols_of_colTree h) (by simp)),
      fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    subst heq
    have h1 := (PlanarTree.mem_treeEdgesRow_endpoints _ _ he₁).1
    have h2 := (PlanarTree.mem_treeEdgesCol_endpoints _ _ he₂).1
    rcases List.mem_cons.mp h1 with h10 | h1'
    · exact hRc _ (mem_newRows_of_colTree h2) (by rw [h10]; simp)
    · exact hRf.2.2 e₁.1 (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, h1'⟩)
        e₁.1 (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨nextIdx i, rfl⟩, h2⟩) rfl
  rw [forestEdges, List.nodup_flatten]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩; exact hnodup_each i
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab e hei hej
    rw [List.length_ofFn] at ha hb
    rw [List.getElem_ofFn] at hei hej
    let i : Fin r := ⟨a, ha⟩; let j : Fin r := ⟨b, hb⟩
    rcases List.mem_append.mp hei with hi₁ | hi₂ <;> rcases List.mem_append.mp hej with hj₁ | hj₂
    · have h2i := (PlanarTree.mem_treeEdgesRow_endpoints _ _ hi₁).2
      have h2j := (PlanarTree.mem_treeEdgesRow_endpoints _ _ hj₁).2
      exact (List.pairwise_iff_getElem.mp hCr.2 a b (by simp [ha]) (by simp [hb]) hab)
        (by simpa using h2i) (by simpa using h2j)
    · have h1i := (PlanarTree.mem_treeEdgesRow_endpoints _ _ hi₁).1
      have h1j := (PlanarTree.mem_treeEdgesCol_endpoints _ _ hj₂).1
      rcases List.mem_cons.mp h1i with h1i0 | h1i'
      · exact hRc _ (mem_newRows_of_colTree h1j) (by rw [h1i0]; simp)
      · exact hRf.2.2 e.1 (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, h1i'⟩)
          e.1 (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨nextIdx j, rfl⟩, h1j⟩) rfl
    · have h1i := (PlanarTree.mem_treeEdgesCol_endpoints _ _ hi₂).1
      have h1j := (PlanarTree.mem_treeEdgesRow_endpoints _ _ hj₁).1
      rcases List.mem_cons.mp h1j with h1j0 | h1j'
      · exact hRc _ (mem_newRows_of_colTree h1i) (by rw [h1j0]; simp)
      · exact hRf.2.2 e.1 (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, h1j'⟩)
          e.1 (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨nextIdx i, rfl⟩, h1i⟩) rfl
    · have h1i := (PlanarTree.mem_treeEdgesCol_endpoints _ _ hi₂).1
      have h1j := (PlanarTree.mem_treeEdgesCol_endpoints _ _ hj₂).1
      have hij : i ≠ j := fun h ↦ Nat.ne_of_lt hab (congrArg Fin.val h)
      have hne : nextIdx i ≠ nextIdx j := fun h ↦ hij (nextIdx_injective r h)
      have hne_v : (nextIdx i).val ≠ (nextIdx j).val := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · have hdisj := List.pairwise_iff_getElem.mp hRc'.2 (nextIdx i).val (nextIdx j).val
          (by rw [List.length_ofFn]; exact (nextIdx i).isLt)
          (by rw [List.length_ofFn]; exact (nextIdx j).isLt) hlt
        rw [List.getElem_ofFn, List.getElem_ofFn] at hdisj
        exact hdisj h1i h1j
      · have hdisj := List.pairwise_iff_getElem.mp hRc'.2 (nextIdx j).val (nextIdx i).val
          (by rw [List.length_ofFn]; exact (nextIdx j).isLt)
          (by rw [List.length_ofFn]; exact (nextIdx i).isLt) hgt
        rw [List.getElem_ofFn, List.getElem_ofFn] at hdisj
        exact hdisj h1j h1i

end CycleTreeForest

private lemma zip_flatten_of_lengths {α β : Type*} :
    ∀ (as : List (List α)) (bs : List (List β)),
      as.length = bs.length → (∀ i (ha : i < as.length) (hb : i < bs.length),
        as[i].length = bs[i].length) →
      as.flatten.zip bs.flatten = (List.zipWith List.zip as bs).flatten
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h0 : a.length = b.length := hmem 0 (by simp) (by simp)
    rw [List.flatten_cons, List.flatten_cons, List.zip_append h0, List.zipWith_cons_cons,
      List.flatten_cons, zip_flatten_of_lengths as bs hlen
        (fun i ha hb ↦ hmem (i + 1) (by simpa using ha) (by simpa using hb))]

/-- Distributing `List.zip` across flattened `List.ofFn` blocks of matching lengths. -/
lemma zip_flatten_ofFn {α β : Type*} {r : ℕ} (a : Fin r → List α) (b : Fin r → List β)
    (h : ∀ i : Fin r, (a i).length = (b i).length) :
    (List.ofFn a).flatten.zip (List.ofFn b).flatten =
      (List.ofFn fun i : Fin r ↦ (a i).zip (b i)).flatten := by
  rw [zip_flatten_of_lengths (List.ofFn a) (List.ofFn b) (by simp)]
  · congr 1; apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zipWith, List.length_ofFn, min_self] at hi
    rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]
  · intro i ha _
    rw [List.length_ofFn] at ha
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact h ⟨i, ha⟩

private lemma cons_flatten_open {α : Type*} :
    ∀ (n : ℕ) (u : ℕ → α) (mid : ℕ → List α),
      u 0 :: ((List.range n).map fun i ↦ mid i ++ [u (i + 1)]).flatten =
        ((List.range n).map fun i ↦ u i :: mid i).flatten ++ [u n]
  | 0, _, _ => by simp
  | n + 1, u, mid => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, ← List.append_assoc]
    have ih := cons_flatten_open n u mid
    simpa [List.cons_append, List.append_assoc] using
      congrArg (· ++ mid n ++ [u (n + 1)]) ih

lemma cons_flatten_cycle {α : Type*} {r : ℕ} (hr : 1 ≤ r) (u : Fin r → α)
    (mid : Fin r → List α) :
    u ⟨0, hr⟩ :: (List.ofFn fun i : Fin r ↦ mid i ++ [u (nextIdx i)]).flatten =
      (List.ofFn fun i : Fin r ↦ u i :: mid i).flatten ++ [u ⟨0, hr⟩] := by
  let uN : ℕ → α := fun i ↦ if hi : i < r then u ⟨i, hi⟩ else u ⟨0, hr⟩
  let midN : ℕ → List α := fun i ↦ if hi : i < r then mid ⟨i, hi⟩ else []
  have h1 : (List.ofFn fun i : Fin r ↦ mid i ++ [u (nextIdx i)]) =
      (List.range r).map fun i ↦ midN i ++ [uN (i + 1)] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    dsimp only [midN, uN]; rw [dite_eq_left_of_eq_true (eq_true hi)]
    by_cases h1' : i + 1 < r
    · have hn : nextIdx (⟨i, hi⟩ : Fin r) = ⟨i + 1, h1'⟩ := by
        ext; simp [val_nextIdx, Nat.mod_eq_of_lt h1']
      rw [dite_eq_left_of_eq_true (eq_true h1'), hn]
    · have htop : i + 1 = r := by omega
      have hn : nextIdx (⟨i, hi⟩ : Fin r) = ⟨0, hr⟩ := by ext; simp [val_nextIdx, htop]
      rw [dite_eq_right_of_eq_false (eq_false h1'), hn]
  have h2 : (List.ofFn fun i : Fin r ↦ u i :: mid i) =
      (List.range r).map fun i ↦ uN i :: midN i := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    dsimp only [midN, uN]
    rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
  have hu0 : uN 0 = u ⟨0, hr⟩ := by
    dsimp only [uN]; rw [dite_eq_left (by omega)]
  have hur : uN r = u ⟨0, hr⟩ := by simp [uN]
  rw [h1, h2]; nth_rw 1 [← hu0]; rw [← hur]; exact cons_flatten_open r uN midN

lemma flatten_cons_perm {α : Type*} :
    ∀ {r : ℕ} (g : Fin r → α) (h : Fin r → List α),
      (List.ofFn fun i ↦ g i :: h i).flatten.Perm (List.ofFn g ++ (List.ofFn h).flatten)
  | 0, _, _ => by simp
  | _ + 1, g, h => by
    rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ, List.ofFn_succ, List.flatten_cons,
      List.cons_append]
    refine List.Perm.cons _ (((flatten_cons_perm _ _).append_left (h 0)).trans ?_)
    change (h 0 ++ ((List.ofFn fun i ↦ g i.succ) ++ (List.ofFn fun i ↦ h i.succ).flatten)).Perm
      ((List.ofFn fun i ↦ g i.succ) ++ (h 0 ++ (List.ofFn fun i ↦ h i.succ).flatten))
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

lemma ofFn_eq_flatten_cut {α : Type*} {p : ℕ} (g : Fin p → α) :
    ∀ (r : ℕ) (cut : ℕ → ℕ), cut 0 = 0 → (hp : cut r = p) →
      (hmono : ∀ i < r, cut i ≤ cut (i + 1)) →
      List.ofFn g = (List.ofFn fun i : Fin r ↦
        List.ofFn fun j : Fin (cut (i.val + 1) - cut i.val) ↦
          g ⟨cut i.val + j.val, by
            have hi := i.isLt
            have hle : cut (i.val + 1) ≤ p := by
              have : ∀ k, i.val + 1 ≤ k → k ≤ r → cut (i.val + 1) ≤ cut k := fun k hik hkr ↦ by
                induction k with
                | zero => omega
                | succ k ih =>
                  by_cases heq : i.val + 1 = k + 1
                  · rw [heq]
                  · exact (ih (by omega) (by omega)).trans (hmono k (by omega))
              simpa [hp] using this r (by omega) le_rfl
            omega⟩).flatten
  | 0, cut, _, hp, _ => by
    have hp0 : p = 0 := by omega
    subst hp0; simp
  | r + 1, cut, h0, hp, hmono => by
    have hcr : cut r ≤ p := hp ▸ hmono r (Nat.lt_succ_self r)
    let gPref : Fin (cut r) → α := fun s ↦ g ⟨s.val, lt_of_lt_of_le s.isLt hcr⟩
    have ih := ofFn_eq_flatten_cut gPref r cut h0 rfl (fun i hi ↦ hmono i (by omega))
    have hsplit : List.ofFn g = List.ofFn gPref ++
        List.ofFn fun j : Fin (cut (r + 1) - cut r) ↦ g ⟨cut r + j.val, by omega⟩ := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      rw [List.length_ofFn] at hi
      by_cases hir : i < cut r
      · rw [List.getElem_append_left (by simp [hir]), List.getElem_ofFn, List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
        simp [Nat.add_sub_cancel' (le_of_not_gt hir)]
    rw [hsplit, ih, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
      List.flatten_singleton]; rfl

lemma getElem_flatten_take_drop {α : Type*} :
    ∀ (ls : List (List α)) (i s : ℕ) (hi : i < ls.length) (hs : s < ls[i].length)
      (hf : (ls.take i).flatten.length + s < ls.flatten.length),
      ls.flatten[(ls.take i).flatten.length + s]'hf = ls[i][s]'hs
  | [], _, _, hi, _, _ => by simp at hi
  | _ :: _, 0, _, _, hs, _ => by
      simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add,
        List.flatten_cons, List.getElem_cons_zero] at hs ⊢
      exact List.getElem_append_left hs
  | l :: ls, i + 1, s, hi, hs, hf => by
    have hi' : i < ls.length := by simpa using hi
    have hs' : s < ls[i].length := by simpa using hs
    have hf' : (ls.take i).flatten.length + s < ls.flatten.length := by
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append] at hf ⊢; omega
    have ih := getElem_flatten_take_drop ls i s hi' hs' hf'
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, add_assoc]
    rw [List.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left]
    exact ih

lemma length_flatten_take_ofFn_cum {α : Type*} {r : ℕ} (b : Fin r → List α)
    (cum : ℕ → ℕ) (h0 : cum 0 = 0)
    (hstep : ∀ k (hk : k < r), cum (k + 1) = cum k + (b ⟨k, hk⟩).length) :
    ∀ n ≤ r, ((List.ofFn b).take n).flatten.length = cum n
  | 0, _ => by simp [h0]
  | k + 1, hk => by
    have hk' : k < r := hk
    have htake : (List.ofFn b).take (k + 1) =
        (List.ofFn b).take k ++ [b ⟨k, hk'⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hk')]
      simp [List.getElem_ofFn]
    rw [htake, List.flatten_append, List.flatten_singleton, List.length_append,
      length_flatten_take_ofFn_cum b cum h0 hstep k (by omega), hstep k hk']

lemma getElem_flatten_ofFn_cum {α : Type*} {r : ℕ} (b : Fin r → List α)
    (cum : ℕ → ℕ) (h0 : cum 0 = 0)
    (hstep : ∀ k (hk : k < r), cum (k + 1) = cum k + (b ⟨k, hk⟩).length)
    (i : Fin r) (s : ℕ) (hs : s < (b i).length)
    (hflat : cum i.val + s < (List.ofFn b).flatten.length) :
    (List.ofFn b).flatten[cum i.val + s]'hflat = (b i)[s]'hs := by
  have hlen : ((List.ofFn b).take i.val).flatten.length = cum i.val :=
    length_flatten_take_ofFn_cum b cum h0 hstep i.val (Nat.le_of_lt i.isLt)
  have h1 := getElem_flatten_take_drop (List.ofFn b) i.val s (by simp)
    (by simpa [List.getElem_ofFn] using hs) (by rw [hlen]; exact hflat)
  simpa [hlen, List.getElem_ofFn] using h1

end ForestEdgesAndBlocks

section LeadingCycleWalks

variable {R C : Type*}

/-- Predicate characterizing a leading bipartite closed walk `w` of length `2 * p` whose simple
graph consists of a fixed oriented `2 * r`-cycle `c` (`1 ≤ r ≤ p`) together with `p - r` distinct
new tree vertices attached along `c`. At `r = 1`, `c` is a single edge traversed twice (`1` even
step and `1` odd step). -/
def IsLeadingCycleWalk [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (c : BipartiteClosedWalk R C r) (w : BipartiteClosedWalk R C p) : Prop :=
  1 ≤ r ∧ r ≤ p ∧ c.edgeFinset ⊆ w.edgeFinset ∧
    (∀ e ∈ c.edgeFinset, w.edgeMult e = if r = 1 then 2 else 1) ∧
    (∀ e ∈ w.edgeFinset, e ∉ c.edgeFinset → 2 ≤ w.edgeMult e) ∧
    w.vertexFinset.card = p + r ∧
    ∀ hr : 0 < r, ∃ t : Fin p, w.evenEdge t = c.evenEdge ⟨0, hr⟩

lemma isLeadingCycleWalk_def [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (c : BipartiteClosedWalk R C r) (w : BipartiteClosedWalk R C p) :
    IsLeadingCycleWalk c w ↔
      1 ≤ r ∧ r ≤ p ∧ c.edgeFinset ⊆ w.edgeFinset ∧
        (∀ e ∈ c.edgeFinset, w.edgeMult e = if r = 1 then 2 else 1) ∧
        (∀ e ∈ w.edgeFinset, e ∉ c.edgeFinset → 2 ≤ w.edgeMult e) ∧
        w.vertexFinset.card = p + r ∧
        ∀ hr : 0 < r, ∃ t : Fin p, w.evenEdge t = c.evenEdge ⟨0, hr⟩ :=
  Iff.rfl

@[simp]
lemma isLeadingCycleWalk_shift_iff [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (c : BipartiteClosedWalk R C r) (w : BipartiteClosedWalk R C p) (s : Fin p) :
    IsLeadingCycleWalk c (w.shift s) ↔ IsLeadingCycleWalk c w := by
  simp only [isLeadingCycleWalk_def, BipartiteClosedWalk.edgeFinset_shift,
    BipartiteClosedWalk.edgeMult_shift, BipartiteClosedWalk.vertexFinset_shift]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun hr ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    exact ⟨BipartiteClosedWalk.addIdx s t,
      by simpa [BipartiteClosedWalk.shift_evenEdge] using ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨BipartiteClosedWalk.addIdx (BipartiteClosedWalk.negIdx s) t, ?_⟩
    rw [BipartiteClosedWalk.shift_evenEdge, ← BipartiteClosedWalk.addIdx_assoc,
      BipartiteClosedWalk.addIdx_negIdx, BipartiteClosedWalk.zero_addIdx]
    exact ht

/-- For any leading cycle walk `w` on an injective cycle `c`, the anchor edge `c.evenEdge 0`
occurs at a unique even step `t : Fin p`. -/
lemma existsUnique_evenEdge_eq_of_isLeadingCycleWalk [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (c : BipartiteClosedWalk R C r) (_hrow : Function.Injective c.row)
    (_hcol : Function.Injective c.col) {w : BipartiteClosedWalk R C p}
    (hw : IsLeadingCycleWalk c w) :
    ∃! t : Fin p, w.evenEdge t = c.evenEdge ⟨0, (isLeadingCycleWalk_def c w).mp hw |>.1⟩ := by
  rcases (isLeadingCycleWalk_def c w).mp hw with
    ⟨hr, hrp, hcE, hmult_c, hmult_out, hcardV, hhit⟩
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  set e₀ := c.evenEdge ⟨0, hr⟩
  have he₀_c : e₀ ∈ c.edgeFinset := c.evenEdge_mem_edgeFinset ⟨0, hr⟩
  obtain ⟨t₀, ht₀⟩ := hhit hr
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  by_cases hr1 : r = 1
  · have hsum : 2 * w.edgeFinset.card ≤ 2 * p := by
      rw [← w.sum_edgeMult_eq]
      calc 2 * w.edgeFinset.card = ∑ _e ∈ w.edgeFinset, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ w.edgeFinset, w.edgeMult e := Finset.sum_le_sum fun e he ↦ by
            by_cases hec : e ∈ c.edgeFinset
            · rw [hmult_c e hec]; simp only [hr1, ↓reduceIte, le_rfl]
            · exact hmult_out e he hec
    have hEV : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
    have hconn := w.connected_induce_vertexFinset hp
    have hleV := card_le_card_edgeFinset_add_one_of_connected hEV hconn
    have hcardE : w.edgeFinset.card = p := by omega
    have htree := isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconn (by omega)
    have hbridge := not_reachable_erase_of_isTree hEV htree (hcE he₀_c)
    have hpar := w.card_filter_evenEdge_eq_oddEdge_of_bridge Finset.Subset.rfl hbridge
    have hm2 := hmult_c e₀ he₀_c
    simp only [hr1, ↓reduceIte, w.edgeMult_def] at hm2
    have heven1 : (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = e₀).card = 1 := by omega
    rcases Finset.card_eq_one.mp heven1 with ⟨u, hu⟩
    have htu : t ∈ ({u} : Finset (Fin p)) := hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have ht₀u : t₀ ∈ ({u} : Finset (Fin p)) :=
      hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩
    exact (Finset.mem_singleton.mp htu).trans (Finset.mem_singleton.mp ht₀u).symm
  · have hm1 := hmult_c e₀ he₀_c
    simp only [hr1, ↓reduceIte, w.edgeMult_def] at hm1
    have heven1 : (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = e₀).card = 1 := by
      have hpos : 0 < (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = e₀).card :=
        Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
      omega
    rcases Finset.card_eq_one.mp heven1 with ⟨u, hu⟩
    have htu : t ∈ ({u} : Finset (Fin p)) := hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have ht₀u : t₀ ∈ ({u} : Finset (Fin p)) :=
      hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩
    exact (Finset.mem_singleton.mp htu).trans (Finset.mem_singleton.mp ht₀u).symm

/-- Predicate characterizing an **anchored** leading cycle walk `w`, whose cyclic origin `s = 0`
starts on the anchor edge `c.evenEdge 0`. -/
def IsAnchoredLeadingCycleWalk [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (c : BipartiteClosedWalk R C r) (w : BipartiteClosedWalk R C p) : Prop :=
  IsLeadingCycleWalk c w ∧
    ∀ hp : 0 < p, ∀ hr : 0 < r, w.evenEdge ⟨0, hp⟩ = c.evenEdge ⟨0, hr⟩

lemma isAnchoredLeadingCycleWalk_def [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (c : BipartiteClosedWalk R C r) (w : BipartiteClosedWalk R C p) :
    IsAnchoredLeadingCycleWalk c w ↔
      IsLeadingCycleWalk c w ∧
        ∀ hp : 0 < p, ∀ hr : 0 < r, w.evenEdge ⟨0, hp⟩ = c.evenEdge ⟨0, hr⟩ :=
  Iff.rfl

@[simp]
lemma isLeadingCycleWalk_of_isAnchored [DecidableEq R] [DecidableEq C] {p r : ℕ}
    {c : BipartiteClosedWalk R C r} {w : BipartiteClosedWalk R C p}
    (h : IsAnchoredLeadingCycleWalk c w) : IsLeadingCycleWalk c w := h.1

/-- Canonical bijection identifying leading cycle walks `w` with pairs `(s, w₀)` of a cyclic
start index `s : Fin p` and an anchored leading cycle walk `w₀`. -/
noncomputable def leadingCycleWalkEquivShiftAnchor [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (c : BipartiteClosedWalk R C r) (hrow : Function.Injective c.row)
    (hcol : Function.Injective c.col) :
    { w : BipartiteClosedWalk R C p // IsLeadingCycleWalk c w } ≃
      Fin p × { w₀ : BipartiteClosedWalk R C p // IsAnchoredLeadingCycleWalk c w₀ } where
  toFun w :=
    let s := Classical.choose
      (existsUnique_evenEdge_eq_of_isLeadingCycleWalk c hrow hcol w.property)
    have hs : w.val.evenEdge s = c.evenEdge ⟨0, w.property.1⟩ :=
      (Classical.choose_spec
        (existsUnique_evenEdge_eq_of_isLeadingCycleWalk c hrow hcol w.property)).1
    (s, ⟨w.val.shift s, (isLeadingCycleWalk_shift_iff c w.val s).mpr w.property, fun _ _ ↦ by
      rw [BipartiteClosedWalk.shift_evenEdge, BipartiteClosedWalk.addIdx_zero]; exact hs⟩)
  invFun x :=
    ⟨x.2.val.shift (BipartiteClosedWalk.negIdx x.1),
      (isLeadingCycleWalk_shift_iff c x.2.val _).mpr x.2.property.1⟩
  left_inv w := by
    apply Subtype.ext; dsimp only; exact BipartiteClosedWalk.shift_negIdx_shift w.val _
  right_inv x := by
    rcases x with ⟨s, ⟨w₀, hw₀⟩⟩
    have hw' : IsLeadingCycleWalk c (w₀.shift (BipartiteClosedWalk.negIdx s)) :=
      (isLeadingCycleWalk_shift_iff c w₀ (BipartiteClosedWalk.negIdx s)).mpr hw₀.1
    have huniq := (Classical.choose_spec
      (existsUnique_evenEdge_eq_of_isLeadingCycleWalk c hrow hcol hw')).2
    have hs_eq : Classical.choose (existsUnique_evenEdge_eq_of_isLeadingCycleWalk c hrow hcol hw') =
        s := by
      refine (huniq s ?_).symm
      dsimp only
      rw [BipartiteClosedWalk.shift_evenEdge, BipartiteClosedWalk.negIdx_addIdx]
      exact hw₀.2 s.pos hw₀.1.1
    refine Prod.ext hs_eq (Subtype.ext ?_)
    dsimp only; rw [hs_eq]; exact BipartiteClosedWalk.shift_shift_negIdx w₀ s

lemma card_rowFinset_of_injective [DecidableEq R] {r : ℕ}
    (c : BipartiteClosedWalk R C r) (hrow : Function.Injective c.row) :
    c.rowFinset.card = r :=
  (Finset.card_bij (fun i _ ↦ c.row i)
    (fun i _ ↦ (BipartiteClosedWalk.mem_rowFinset c _).mpr ⟨i, rfl⟩)
    (fun _ _ _ _ h ↦ hrow h)
    (fun x hx ↦ by
      rcases (BipartiteClosedWalk.mem_rowFinset c x).mp hx with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ _, rfl⟩)).symm.trans (by simp)

lemma card_colFinset_of_injective [DecidableEq C] {r : ℕ}
    (c : BipartiteClosedWalk R C r) (hcol : Function.Injective c.col) :
    c.colFinset.card = r :=
  (Finset.card_bij (fun i _ ↦ c.col i)
    (fun i _ ↦ (BipartiteClosedWalk.mem_colFinset c _).mpr ⟨i, rfl⟩)
    (fun _ _ _ _ h ↦ hcol h)
    (fun y hy ↦ by
      rcases (BipartiteClosedWalk.mem_colFinset c y).mp hy with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ _, rfl⟩)).symm.trans (by simp)

end LeadingCycleWalks

end ProbabilityTheory
