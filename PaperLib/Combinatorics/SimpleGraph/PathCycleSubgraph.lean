module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Path and Cycle Subgraph Deletion Isomorphisms

Reusable structural graph-theory lemmas relating proper subgraphs, single-edge deletions, and
single-vertex deletions of `SimpleGraph.pathGraph` and `SimpleGraph.cycleGraph` to paths and
disjoint unions of paths.

## Main declarations

* `SimpleGraph.embeddingPathGraphOfLe`, `SimpleGraph.copyPathGraphOfLe`,
  `SimpleGraph.pathGraph_isContained_of_le`: monotone embedding of `pathGraph m` into
  `pathGraph n` for `m ≤ n`.
* `SimpleGraph.cycleGraph_deleteEdges_singleton_iso_pathGraph`,
  `SimpleGraph.cycleGraph_induce_compl_singleton_iso_pathGraph`,
  `SimpleGraph.subgraph_cycleGraph_isContained_pathGraph`: deleting an edge or vertex from
  `cycleGraph n` yields `pathGraph`, and every proper subgraph of `cycleGraph n` (`3 ≤ n`)
  embeds into `pathGraph n`.
* `SimpleGraph.pathGraph_induce_compl_zero_iso`, `SimpleGraph.pathGraph_induce_compl_last_iso`,
  `SimpleGraph.pathGraph_induce_compl_singleton_iso`, `SimpleGraph.pathGraph_deleteEdges_adj_iso`,
  `SimpleGraph.subgraph_pathGraph_isContained_sum`: vertex and edge deletions on `pathGraph n`,
  and containment of every proper subgraph of `pathGraph n` in a disjoint union of two smaller
  paths `pathGraph r ⊕g pathGraph q` with `r, q ≤ n - 1`.

## References

* Gülnaz Boruzanlı Ekinci, Csilla Bujtás, Didem Gözüpek, Aslıhan Gür, *S-packing chromatic
  critical paths and cycles*, arXiv:2604.02267 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Monotone Embeddings of Path Graphs -/

section PathMono

/-- Canonical induced graph embedding `pathGraph m ↪g pathGraph n` when `m ≤ n`. -/
@[expose]
def embeddingPathGraphOfLe {m n : ℕ} (hmn : m ≤ n) : pathGraph m ↪g pathGraph n where
  toFun := Fin.castLE hmn
  inj' := Fin.castLE_injective hmn
  map_rel_iff' := by
    intro a b
    simp only [Function.Embedding.coeFn_mk, pathGraph_adj, Fin.val_castLE]

/-- Forward evaluation of `SimpleGraph.embeddingPathGraphOfLe`. -/
@[simp, grind =]
theorem embeddingPathGraphOfLe_apply {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    embeddingPathGraphOfLe hmn i = Fin.castLE hmn i := rfl

/-- Canonical copy of `pathGraph m` inside `pathGraph n` when `m ≤ n`. -/
@[expose]
def copyPathGraphOfLe {m n : ℕ} (hmn : m ≤ n) : Copy (pathGraph m) (pathGraph n) :=
  (embeddingPathGraphOfLe hmn).toCopy

/-- Forward evaluation of `SimpleGraph.copyPathGraphOfLe`. -/
@[simp, grind =]
theorem copyPathGraphOfLe_apply {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    copyPathGraphOfLe hmn i = Fin.castLE hmn i := rfl

/-- When `m ≤ n`, `pathGraph m` is contained in `pathGraph n`. -/
theorem pathGraph_isContained_of_le {m n : ℕ} (hmn : m ≤ n) : pathGraph m ⊑ pathGraph n :=
  ⟨copyPathGraphOfLe hmn⟩

end PathMono

/-! ### 2. Deletions and Proper Subgraphs of Cycle Graphs -/

section CycleDeletions

private lemma cycleGraph_exists_edge_eq {m : ℕ} {e : Sym2 (Fin (m + 3))}
    (he : e ∈ (cycleGraph (m + 3)).edgeSet) : ∃ w : Fin (m + 3), e = s(w, w + 1) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (cycleGraph (m + 3)).Adj u v := (cycleGraph (m + 3)).mem_edgeSet.mp he
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩

private lemma cycleGraph_deleteEdges_last_zero_iso (m : ℕ) (w : Fin (m + 3)) :
    Nonempty ((cycleGraph (m + 3)).deleteEdges {s(w, w + 1)} ≃g pathGraph (m + 3)) := by
  let ψ : pathGraph (m + 3) ≃g (cycleGraph (m + 3)).deleteEdges {s(w, w + 1)} :=
    { toEquiv := Equiv.addRight (w + 1)
      map_rel_iff' := by
        intro i j
        rw [deleteEdges_adj, cycleGraph_adj, pathGraph_adj]
        simp only [Equiv.coe_addRight, Set.mem_singleton_iff]
        have h1 : i + (w + 1) - (j + (w + 1)) = i - j := by abel
        have h2 : j + (w + 1) - (i + (w + 1)) = j - i := by abel
        have hlast : (Fin.last (m + 2) : Fin (m + 3)) + 1 = 0 := by
          apply Fin.ext
          simp
        have hw0 : w = Fin.last (m + 2) + (w + 1) := by
          calc w = 0 + w := (zero_add w).symm
            _ = (Fin.last (m + 2) + 1) + w := by rw [hlast]
            _ = Fin.last (m + 2) + (w + 1) := by abel
        have hadd1 : ∀ p q : Fin (m + 3),
            p - q = 1 ↔ (q.val + 1 = p.val ∨ (q.val = m + 2 ∧ p.val = 0)) := by
          intro p q
          have hpq : p - q = 1 ↔ p = q + 1 := by
            constructor
            · intro h; calc p = (p - q) + q := by abel
                _ = 1 + q := by rw [h]
                _ = q + 1 := by abel
            · intro h; rw [h]; abel
          rw [hpq, Fin.ext_iff, Fin.val_add, Fin.val_one]
          have hp := p.isLt
          have hq := q.isLt
          by_cases hqm : q.val = m + 2
          · simp only [hqm, true_and]
            have hmod : (m + 2 + 1) % (m + 3) = 0 := by
              rw [show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
            rw [hmod]
            omega
          · have hlt : q.val + 1 < m + 3 := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
        have hpair : s(i + (w + 1), j + (w + 1)) = s(w, w + 1) ↔
            (i = Fin.last (m + 2) ∧ j = 0) ∨ (j = Fin.last (m + 2) ∧ i = 0) := by
          rw [Sym2.eq_iff]
          constructor
          · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
            · left
              refine ⟨add_right_cancel (b := w + 1) (hi.trans hw0), ?_⟩
              calc j = (j + (w + 1)) - (w + 1) := by abel
                _ = (w + 1) - (w + 1) := by rw [hj]
                _ = 0 := sub_self _
            · right
              refine ⟨add_right_cancel (b := w + 1) (hj.trans hw0), ?_⟩
              calc i = (i + (w + 1)) - (w + 1) := by abel
                _ = (w + 1) - (w + 1) := by rw [hi]
                _ = 0 := sub_self _
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · left; exact ⟨hw0.symm, zero_add _⟩
            · right; exact ⟨zero_add _, hw0.symm⟩
        rw [h1, h2, hadd1 i j, hadd1 j i, hpair]
        have hlast_iff : ∀ p : Fin (m + 3), p = Fin.last (m + 2) ↔ p.val = m + 2 :=
          fun p ↦ ⟨fun h ↦ by rw [h, Fin.val_last], fun h ↦ Fin.ext h⟩
        have hzero_iff : ∀ p : Fin (m + 3), p = 0 ↔ p.val = 0 :=
          fun p ↦ ⟨fun h ↦ by rw [h, Fin.val_zero], fun h ↦ Fin.ext h⟩
        rw [hlast_iff i, hlast_iff j, hzero_iff i, hzero_iff j]
        have hi := i.isLt
        have hj := j.isLt
        omega }
  exact ⟨ψ.symm⟩

/-- Deleting any single edge of `cycleGraph n` (`3 ≤ n`) yields a graph isomorphic to
`pathGraph n`. -/
theorem cycleGraph_deleteEdges_singleton_iso_pathGraph {n : ℕ} (hn : 3 ≤ n)
    {e : Sym2 (Fin n)} (he : e ∈ (cycleGraph n).edgeSet) :
    Nonempty ((cycleGraph n).deleteEdges {e} ≃g pathGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨w, rfl⟩ := cycleGraph_exists_edge_eq he
  exact cycleGraph_deleteEdges_last_zero_iso m w

/-- Deleting any single vertex `v` from `cycleGraph n` (`1 ≤ n`) yields an induced subgraph
isomorphic to `pathGraph (n - 1)`. -/
theorem cycleGraph_induce_compl_singleton_iso_pathGraph {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    Nonempty ((cycleGraph n).induce ({v}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  have hlast : (Fin.last m : Fin (m + 1)) + 1 = 0 := by
    apply Fin.ext
    simp
  have hw0 : v = Fin.last m + (v + 1) := by
    calc v = 0 + v := (zero_add v).symm
      _ = (Fin.last m + 1) + v := by rw [hlast]
      _ = Fin.last m + (v + 1) := by abel
  have hlt : ∀ x : ({v}ᶜ : Set (Fin (m + 1))), (x.val - (v + 1)).val < m := by
    intro ⟨x, hx⟩
    dsimp only
    have hxv : x ≠ v := Set.mem_compl_singleton_iff.mp hx
    have hne : x - (v + 1) ≠ Fin.last m := by
      intro hc
      apply hxv
      calc x = (x - (v + 1)) + (v + 1) := by abel
        _ = Fin.last m + (v + 1) := by rw [hc]
        _ = v := hw0.symm
    have hval_ne : (x - (v + 1)).val ≠ (Fin.last m).val := Fin.val_injective.ne hne
    rw [Fin.val_last] at hval_ne
    have hle := (x - (v + 1)).isLt
    omega
  let e : ({v}ᶜ : Set (Fin (m + 1))) ≃ Fin m :=
    { toFun := fun x ↦ ⟨(x.val - (v + 1)).val, hlt x⟩
      invFun := fun i ↦
        let y : Fin (m + 1) := Fin.castSucc i + (v + 1)
        have hy : y ∈ ({v}ᶜ : Set (Fin (m + 1))) := by
          intro hc
          rw [Set.mem_singleton_iff] at hc
          have hsub : Fin.castSucc i = Fin.last m :=
            add_right_cancel (b := v + 1) (hc.trans hw0)
          have hval := congrArg Fin.val hsub
          rw [Fin.val_castSucc, Fin.val_last] at hval
          omega
        ⟨y, hy⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext
        dsimp only
        have h1 : (⟨(x - (v + 1)).val, hlt ⟨x, hx⟩⟩ : Fin m).castSucc = x - (v + 1) :=
          Fin.ext rfl
        rw [h1]
        exact congrArg Fin.val (sub_add_cancel x (v + 1))
      right_inv := fun i ↦ by
        ext
        simp only [Fin.val_castSucc, add_sub_cancel_right] }
  refine ⟨⟨e, ?_⟩⟩
  change ∀ a b : ({v}ᶜ : Set (Fin (m + 1))),
    (pathGraph m).Adj (e a) (e b) ↔ ((cycleGraph (m + 1)).induce ({v}ᶜ : Set (Fin (m + 1)))).Adj a b
  intro a b
  dsimp only [e]
  simp only [Equiv.coe_fn_mk, pathGraph_adj, induce_adj]
  rcases m with _ | m'
  · exact (a.property (Fin.ext (by have ha := a.val.isLt; have hv := v.isLt; omega))).elim
  · rcases m' with _ | m''
    · have ha : a = b := by
        ext
        have h1 := a.val.isLt
        have h2 := b.val.isLt
        have hav : a.val ≠ v := a.property
        have hbv : b.val ≠ v := b.property
        omega
      subst ha
      simp
    · have ha_lt := hlt a
      have hb_lt := hlt b
      let x' := a.val - (v + 1)
      let y' := b.val - (v + 1)
      have hadj : (cycleGraph (m'' + 3)).Adj a.val b.val ↔
          x'.val + 1 = y'.val ∨ y'.val + 1 = x'.val := by
        rw [cycleGraph_adj]
        have h1 : a.val - b.val = x' - y' := by dsimp [x', y']; abel
        have h2 : b.val - a.val = y' - x' := by dsimp [x', y']; abel
        rw [h1, h2]
        have heq_sub : ∀ p q : Fin (m'' + 3), p.val < m'' + 2 → q.val < m'' + 2 →
            (p - q = 1 ↔ q.val + 1 = p.val) := by
          intro p q hp hq
          rw [Fin.ext_iff, Fin.val_one]
          by_cases hle : q ≤ p
          · rw [Fin.sub_val_of_le hle]
            have : q.val ≤ p.val := Fin.le_def.mp hle
            omega
          · have hlt_qp : p < q := lt_of_not_ge hle
            rw [Fin.coe_sub_iff_lt.mpr hlt_qp]
            have : p.val < q.val := Fin.lt_def.mp hlt_qp
            omega
        rw [heq_sub x' y' ha_lt hb_lt, heq_sub y' x' hb_lt ha_lt, or_comm]
      exact hadj.symm

/-- Every proper subgraph of `cycleGraph n` (`3 ≤ n`) is contained in `pathGraph n`. -/
theorem subgraph_cycleGraph_isContained_pathGraph {n : ℕ} (hn : 3 ≤ n)
    {H : (cycleGraph n).Subgraph} (hH : H < ⊤) : H.coe ⊑ pathGraph n := by
  have hnot : ∃ e ∈ (cycleGraph n).edgeSet, ∀ u v : Fin n, e = s(u, v) → ¬ H.Adj u v := by
    by_cases hv : H.verts = Set.univ
    · have hne : H ≠ ⊤ := hH.ne
      by_contra! hall
      apply hne
      ext a b
      · rw [hv]; simp
      · simp only [Subgraph.top_adj]
        refine ⟨fun h ↦ h.adj_sub, fun h ↦ ?_⟩
        rcases hall s(a, b) ((cycleGraph n).mem_edgeSet.mpr h) with ⟨u, v, huv, hadj⟩
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
    · have hex : ∃ w : Fin n, w ∉ H.verts := by
        by_contra! hmem
        exact hv (Set.eq_univ_of_forall hmem)
      obtain ⟨w, hw⟩ := hex
      have : NeZero n := ⟨by omega⟩
      have hadj : (cycleGraph n).Adj w (w + 1) := TauCeti.cycleGraph_adj_add_one hn w
      refine ⟨s(w, w + 1), (cycleGraph n).mem_edgeSet.mpr hadj, fun u v huv hHadj ↦ ?_⟩
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw (H.edge_vert hHadj)
      · exact hw (H.edge_vert hHadj.symm)
  obtain ⟨e, he, hnotH⟩ := hnot
  obtain ⟨φ⟩ := cycleGraph_deleteEdges_singleton_iso_pathGraph hn he
  refine ⟨⟨φ.toHom.comp ⟨Subtype.val, ?_⟩, φ.injective.comp Subtype.val_injective⟩⟩
  intro x y hxy
  rw [deleteEdges_adj]
  exact ⟨hxy.adj_sub, fun hs ↦ hnotH x.val y.val hs.symm hxy⟩

end CycleDeletions

/-! ### 3. Deletions and Proper Subgraphs of Path Graphs -/

section PathDeletions

/-- Deleting any vertex `v` from `pathGraph n` yields an induced subgraph isomorphic to
`pathGraph v.val ⊕g pathGraph (n - 1 - v.val)`. -/
theorem pathGraph_induce_compl_singleton_iso {n : ℕ} (v : Fin n) :
    Nonempty ((pathGraph n).induce ({v}ᶜ : Set (Fin n)) ≃g
      (pathGraph v.val ⊕g pathGraph (n - 1 - v.val))) := by
  refine ⟨⟨{
    toFun := fun ⟨x, hx⟩ ↦
      if hlt : x.val < v.val then Sum.inl ⟨x.val, hlt⟩
      else Sum.inr ⟨x.val - (v.val + 1), by
        have hxv : x ≠ v := Set.mem_compl_singleton_iff.mp hx
        have hne : x.val ≠ v.val := Fin.val_injective.ne hxv
        have hxlt := x.isLt
        omega⟩
    invFun := fun s ↦ match s with
      | Sum.inl i => ⟨⟨i.val, lt_trans i.isLt v.isLt⟩, by
          intro hc
          rw [Set.mem_singleton_iff] at hc
          have hv := congrArg Fin.val hc
          have hi := i.isLt
          dsimp at hv
          omega⟩
      | Sum.inr j => ⟨⟨v.val + 1 + j.val, by have hj := j.isLt; omega⟩, by
          intro hc
          rw [Set.mem_singleton_iff] at hc
          have hv := congrArg Fin.val hc
          dsimp at hv
          omega⟩
    left_inv := fun ⟨x, hx⟩ ↦ by
      have hxv : x ≠ v := Set.mem_compl_singleton_iff.mp hx
      have hne : x.val ≠ v.val := Fin.val_injective.ne hxv
      dsimp only
      split_ifs with hlt <;> ext <;> simp only []
      omega
    right_inv := fun s ↦ match s with
      | Sum.inl i => by
          have hi : i.val < v.val := i.isLt
          dsimp only
          simp [hi]
      | Sum.inr j => by
          have hnot : ¬ (v.val + 1 + j.val < v.val) := by omega
          dsimp only
          simp [hnot] }, ?_⟩⟩
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have hav : a.val ≠ v.val := Fin.val_injective.ne (Set.mem_compl_singleton_iff.mp ha)
  have hbv : b.val ≠ v.val := Fin.val_injective.ne (Set.mem_compl_singleton_iff.mp hb)
  simp only [Equiv.coe_fn_mk]
  split_ifs with ha_lt hb_lt hb_lt
  · simp [pathGraph_adj]
  · simp only [sum_adj, induce_adj, pathGraph_adj, false_iff, not_or]
    omega
  · simp only [sum_adj, induce_adj, pathGraph_adj, false_iff, not_or]
    omega
  · simp only [sum_adj_inr, induce_adj, pathGraph_adj]
    omega

/-- Deleting vertex `0` from `pathGraph n` (`1 ≤ n`) yields an induced subgraph isomorphic to
`pathGraph (n - 1)`. -/
theorem pathGraph_induce_compl_zero_iso {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ((pathGraph n).induce ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1)) := by
  let v0 : Fin n := ⟨0, hn⟩
  obtain ⟨φ⟩ := pathGraph_induce_compl_singleton_iso v0
  have h0 : v0.val = 0 := rfl
  let ψ : pathGraph v0.val ⊕g pathGraph (n - 1 - v0.val) ≃g pathGraph (n - 1) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => (by rw [h0] at i; exact i.elim0)
        | Sum.inr j => ⟨j.val, by omega⟩
      invFun := fun j ↦ Sum.inr ⟨j.val, by omega⟩
      left_inv := fun s ↦ match s with
        | Sum.inl i => (by rw [h0] at i; exact i.elim0)
        | Sum.inr _ => rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro s t
        rcases s with i | i
        · rw [h0] at i; exact i.elim0
        · rcases t with j | j
          · rw [h0] at j; exact j.elim0
          · simp [pathGraph_adj] }
  exact ⟨φ.trans ψ⟩

/-- Deleting the last vertex `n - 1` from `pathGraph n` (`1 ≤ n`) yields an induced subgraph
isomorphic to `pathGraph (n - 1)`. -/
theorem pathGraph_induce_compl_last_iso {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ((pathGraph n).induce ({(⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n)}ᶜ :
      Set (Fin n)) ≃g pathGraph (n - 1)) := by
  let vl : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  obtain ⟨φ⟩ := pathGraph_induce_compl_singleton_iso vl
  have he : n - 1 - vl.val = 0 := by simp [vl]
  let ψ : pathGraph vl.val ⊕g pathGraph (n - 1 - vl.val) ≃g pathGraph (n - 1) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr j => (by rw [he] at j; exact j.elim0)
      invFun := fun i ↦ Sum.inl ⟨i.val, by omega⟩
      left_inv := fun s ↦ match s with
        | Sum.inl _ => rfl
        | Sum.inr j => (by rw [he] at j; exact j.elim0)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro s t
        rcases s with i | i
        · rcases t with j | j
          · simp [pathGraph_adj]
          · rw [he] at j; exact j.elim0
        · rw [he] at i; exact i.elim0 }
  exact ⟨φ.trans ψ⟩

/-- Deleting the edge `{i, i + 1}` from `pathGraph n` yields a graph isomorphic to
`pathGraph (i + 1) ⊕g pathGraph (n - (i + 1))`. -/
theorem pathGraph_deleteEdges_adj_iso {n i : ℕ} (hi : i + 1 < n) :
    Nonempty ((pathGraph n).deleteEdges {s(⟨i, by omega⟩, ⟨i + 1, hi⟩)} ≃g
      (pathGraph (i + 1) ⊕g pathGraph (n - (i + 1)))) := by
  refine ⟨⟨{
    toFun := fun x ↦
      if hle : x.val ≤ i then Sum.inl ⟨x.val, by omega⟩
      else Sum.inr ⟨x.val - (i + 1), by have hx := x.isLt; omega⟩
    invFun := fun s ↦ match s with
      | Sum.inl a => ⟨a.val, by have ha := a.isLt; omega⟩
      | Sum.inr b => ⟨i + 1 + b.val, by have hb := b.isLt; omega⟩
    left_inv := fun x ↦ by
      dsimp only
      split_ifs with hle <;> ext <;> simp only []
      omega
    right_inv := fun s ↦ match s with
      | Sum.inl a => by
          have ha := a.isLt
          have h : a.val ≤ i := by omega
          dsimp only; simp [h]
      | Sum.inr b => by
          have h : ¬ (i + 1 + b.val ≤ i) := by omega
          dsimp only; simp [h] }, ?_⟩⟩
  intro a b
  rw [deleteEdges_adj]
  simp only [Equiv.coe_fn_mk, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
  split_ifs with ha hb hb
  · simp only [sum_adj_inl, pathGraph_adj]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> omega
  · simp only [sum_adj, pathGraph_adj, false_iff, not_and, not_not]
    rintro (h1 | h2)
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
  · simp only [sum_adj, pathGraph_adj, false_iff, not_and, not_not]
    rintro (h1 | h2)
    · omega
    · exact Or.inr ⟨by omega, by omega⟩
  · simp only [sum_adj_inr, pathGraph_adj]
    have hai : i + 1 ≤ a.val := by omega
    have hbi : i + 1 ≤ b.val := by omega
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
    · rcases h with h1 | h2
      · left; omega
      · right; omega
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> omega
    · rcases h.1 with h1 | h2
      · left; omega
      · right; omega

/-- Every proper subgraph of `pathGraph n` (`1 ≤ n`) is contained in a disjoint union
`pathGraph r ⊕g pathGraph q` with `r ≤ n - 1` and `q ≤ n - 1`. -/
theorem subgraph_pathGraph_isContained_sum {n : ℕ} (hn : 1 ≤ n)
    {H : (pathGraph n).Subgraph} (hH : H < ⊤) :
    ∃ r q, r ≤ n - 1 ∧ q ≤ n - 1 ∧ H.coe ⊑ (pathGraph r ⊕g pathGraph q) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hempty : H.verts = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
      apply hH.ne
      ext x y
      · simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
        rwa [Subsingleton.elim x v]
      · simp only [Subgraph.top_adj]
        refine ⟨fun h ↦ h.adj_sub, fun h ↦ absurd h ?_⟩
        rw [pathGraph_adj]
        have hx := x.isLt
        have hy := y.isLt
        omega
    have hbot : ∀ x : H.verts, False := fun x ↦
      Set.eq_empty_iff_forall_notMem.mp hempty x.val x.property
    refine ⟨0, 0, le_rfl, le_rfl, ⟨⟨⟨fun x ↦ (hbot x).elim,
      fun {x} ↦ (hbot x).elim⟩, fun x ↦ (hbot x).elim⟩⟩⟩
  · have hex_edge : ∃ i : ℕ, ∃ hi : i + 1 < n,
        ¬ H.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
      by_contra! hall
      apply hH.ne
      ext a b
      · simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
        by_cases ha : a.val + 1 < n
        · exact H.edge_vert (hall a.val ha)
        · have ha0 : 0 < a.val := by omega
          have hsub : a.val - 1 + 1 < n := by omega
          have hadj := H.edge_vert (hall (a.val - 1) hsub).symm
          have hfin : (⟨a.val - 1 + 1, hsub⟩ : Fin n) = a := Fin.ext (by dsimp; omega)
          rwa [hfin] at hadj
      · simp only [Subgraph.top_adj]
        refine ⟨fun h ↦ h.adj_sub, fun h ↦ ?_⟩
        rw [pathGraph_adj] at h
        rcases h with h | h
        · have hb : a.val + 1 < n := h ▸ b.isLt
          have heq : (⟨a.val + 1, hb⟩ : Fin n) = b := Fin.ext h
          simpa [heq] using hall a.val hb
        · have ha : b.val + 1 < n := h ▸ a.isLt
          have heq : (⟨b.val + 1, ha⟩ : Fin n) = a := Fin.ext h
          simpa [heq] using (hall b.val ha).symm
    obtain ⟨i, hi, hnot⟩ := hex_edge
    obtain ⟨φ⟩ := pathGraph_deleteEdges_adj_iso hi
    refine ⟨i + 1, n - (i + 1), by omega, by omega,
      ⟨⟨φ.toHom.comp ⟨Subtype.val, ?_⟩, φ.injective.comp Subtype.val_injective⟩⟩⟩
    intro x y hxy
    rw [deleteEdges_adj]
    refine ⟨hxy.adj_sub, fun hs ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hs
    rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have : H.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by rw [← hx, ← hy]; exact hxy
      exact hnot this
    · have : H.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by rw [← hx, ← hy]; exact hxy.symm
      exact hnot this

end PathDeletions

/-! ### 4. Concrete Path and Cycle Witnesses -/

section Witnesses

/-- Concrete witness on `cycleGraph 4`: deleting `{0, 1}` yields a graph isomorphic to
`pathGraph 4`. -/
theorem nonempty_iso_cycleGraph_four_deleteEdges_pathGraph :
    Nonempty ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)} ≃g pathGraph 4) :=
  cycleGraph_deleteEdges_singleton_iso_pathGraph (by decide) (by decide)

/-- Concrete witness on `pathGraph 4`: deleting vertex `0` yields a graph isomorphic to
`pathGraph 3`. -/
theorem nonempty_iso_pathGraph_four_induce_compl_zero :
    Nonempty ((pathGraph 4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4)) ≃g pathGraph 3) :=
  pathGraph_induce_compl_zero_iso (n := 4) (by decide)

end Witnesses

end SimpleGraph
