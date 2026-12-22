module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge-Chromatic-Critical Simple Graphs

Reusable Layer-3 simple-graph infrastructure for `k`-edge-chromatic-critical graphs: graphs whose
chromatic number equals `k` and drops strictly below `k` upon deleting any single edge.

## Main declarations

- `SimpleGraph.IsEdgeChromaticCritical`, `SimpleGraph.isEdgeChromaticCritical_def`,
  `SimpleGraph.isEdgeChromaticCritical_iff`,
  `SimpleGraph.IsEdgeChromaticCritical.chromaticNumber_eq`,
  `SimpleGraph.IsEdgeChromaticCritical.chromaticNumber_deleteEdges_lt`.
- `SimpleGraph.colorable_succ_of_colorable_deleteEdges`,
  `SimpleGraph.isEdgeChromaticCritical_succ_iff_colorable`,
  `SimpleGraph.isEdgeChromaticCritical_zero_iff`,
  `SimpleGraph.isEdgeChromaticCritical_one_iff`,
  `SimpleGraph.isEdgeChromaticCritical_two_iff`,
  `SimpleGraph.isEdgeChromaticCritical_two_iff_exists_ne`.
- `SimpleGraph.IsEdgeChromaticCritical.of_iso`, `SimpleGraph.Iso.isEdgeChromaticCritical_iff`,
  `SimpleGraph.IsEdgeChromaticCritical.isVertexCritical_of_forall_exists_adj`.
- `SimpleGraph.isEdgeChromaticCritical_top`,
  `SimpleGraph.isEdgeChromaticCritical_cycleGraph_odd`,
  `SimpleGraph.not_isEdgeChromaticCritical_pathGraph_three`,
  `SimpleGraph.exists_isEdgeChromaticCritical_not_isVertexCritical`.

## References

* Guofei Zhou, *Some New Methods for Constructing 4-critical Planar Graphs*, arXiv:1508.07526
  (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section EdgeCritical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **`k`-edge-chromatic-critical** (`k`-critical) if its chromatic number
equals `k` and deleting any single edge strictly lowers the chromatic number below `k`. -/
def IsEdgeChromaticCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber < k

/-- Definitional expansion of `SimpleGraph.IsEdgeChromaticCritical`. -/
lemma isEdgeChromaticCritical_def (G : SimpleGraph V) (k : ℕ) :
    G.IsEdgeChromaticCritical k =
      (G.chromaticNumber = k ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber < k) :=
  rfl

-- `@[simp]` omitted on `isEdgeChromaticCritical_iff` so `isEdgeChromaticCritical_zero_iff`,
-- `isEdgeChromaticCritical_one_iff`, `isEdgeChromaticCritical_two_iff`, and
-- `isEdgeChromaticCritical_top` remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsEdgeChromaticCritical`. -/
@[grind =]
theorem isEdgeChromaticCritical_iff {k : ℕ} :
    G.IsEdgeChromaticCritical k ↔
      G.chromaticNumber = k ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber < k :=
  Iff.rfl

/-- A `k`-edge-chromatic-critical graph has chromatic number equal to `k`. -/
theorem IsEdgeChromaticCritical.chromaticNumber_eq {k : ℕ} (h : G.IsEdgeChromaticCritical k) :
    G.chromaticNumber = k := h.1

/-- Deleting any edge from a `k`-edge-chromatic-critical graph yields a graph of chromatic number
strictly less than `k`. -/
theorem IsEdgeChromaticCritical.chromaticNumber_deleteEdges_lt {k : ℕ}
    (h : G.IsEdgeChromaticCritical k) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).chromaticNumber < k :=
  h.2 e he

/-- If deleting a single edge `e` leaves a `k`-colorable graph, then `G` is `(k + 1)`-colorable
(by assigning a fresh color to one endpoint of `e`). -/
theorem colorable_succ_of_colorable_deleteEdges {e : Sym2 V} {k : ℕ}
    (h : (G.deleteEdges {e}).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := h
  let v₀ : V := e.out.1
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x = v₀ then Fin.last k else (C x).castSucc) ?_⟩
  intro x y hxy
  split_ifs with hx hy hy
  · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · have hne : s(x, y) ≠ e := by
      intro heq
      have hmem : v₀ ∈ s(x, y) := heq ▸ Sym2.out_fst_mem e
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hx rfl
      · exact hy rfl
    have hdel : (G.deleteEdges {e}).Adj x y := deleteEdges_adj.mpr ⟨hxy, hne⟩
    exact Fin.castSucc_injective k |>.ne (C.valid hdel)

/-- For `k : ℕ`, a graph `G` is `(k + 1)`-edge-chromatic-critical if and only if `G` is not
`k`-colorable and every single-edge deletion `G - e` is `k`-colorable. -/
theorem isEdgeChromaticCritical_succ_iff_colorable {k : ℕ} :
    G.IsEdgeChromaticCritical (k + 1) ↔
      ¬ G.Colorable k ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable k := by
  have hlt_iff : ∀ e : Sym2 V,
      (G.deleteEdges {e}).chromaticNumber < (k + 1 : ℕ) ↔ (G.deleteEdges {e}).Colorable k :=
    fun e ↦ by
      rw [Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable]
  constructor
  · intro h
    refine ⟨?_, fun e he ↦ (hlt_iff e).mp (h.2 e he)⟩
    have hch : G.chromaticNumber = k + 1 := by simpa using h.1
    exact (chromaticNumber_eq_iff_colorable_not_colorable.mp hch).2
  · rintro ⟨hnc, hc⟩
    have hc_succ : G.Colorable (k + 1) := by
      by_cases hne : G.edgeSet.Nonempty
      · obtain ⟨e₀, he₀⟩ := hne
        exact colorable_succ_of_colorable_deleteEdges (hc e₀ he₀)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦ ?_⟩
        have hmem : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr huv
        rw [hne] at hmem
        exact False.elim hmem
    refine ⟨?_, fun e he ↦ (hlt_iff e).mpr (hc e he)⟩
    simpa using chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hc_succ, hnc⟩

/-- A graph is `0`-edge-chromatic-critical if and only if its vertex type is empty. -/
@[simp]
theorem isEdgeChromaticCritical_zero_iff : G.IsEdgeChromaticCritical 0 ↔ IsEmpty V := by
  rw [isEdgeChromaticCritical_iff, Nat.cast_zero, chromaticNumber_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun e _ ↦ isEmptyElim e.out.1⟩⟩

/-- A graph is `1`-edge-chromatic-critical if and only if its vertex type is nonempty and the graph
has no edges (`G = ⊥`). -/
@[simp]
theorem isEdgeChromaticCritical_one_iff : G.IsEdgeChromaticCritical 1 ↔ Nonempty V ∧ G = ⊥ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, isEdgeChromaticCritical_succ_iff_colorable,
    colorable_zero_iff, not_isEmpty_iff]
  refine and_congr_right fun hne ↦ ?_
  simp only [colorable_zero_iff, ← not_nonempty_iff]
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact h s(u, v) (G.mem_edgeSet.mpr huv) hne
  · rintro rfl e he
    rw [edgeSet_bot] at he
    exact False.elim he

/-- A graph is `2`-edge-chromatic-critical if and only if it has a unique edge. -/
@[simp]
theorem isEdgeChromaticCritical_two_iff :
    G.IsEdgeChromaticCritical 2 ↔ ∃ e ∈ G.edgeSet, G.edgeSet = {e} := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, isEdgeChromaticCritical_succ_iff_colorable,
    colorable_one_iff]
  simp only [colorable_one_iff, ← edgeSet_eq_empty, Set.ne_empty_iff_nonempty,
    edgeSet_deleteEdges]
  constructor
  · rintro ⟨⟨e, he⟩, hsub⟩
    refine ⟨e, he, ?_⟩
    have hdiff := hsub e he
    rw [Set.sdiff_eq_empty] at hdiff
    exact Set.Subset.antisymm hdiff (Set.singleton_subset_iff.mpr he)
  · rintro ⟨e, he, hset⟩
    refine ⟨⟨e, he⟩, fun e' he' ↦ ?_⟩
    rw [hset] at he' ⊢
    rw [Set.mem_singleton_iff.mp he', Set.sdiff_self]

/-- Endpoint characterization of `2`-edge-chromatic-criticality: `G` is `2`-edge-chromatic-critical
if and only if its edge set is a singleton `{s(u, v)}` for some `u ≠ v`. -/
theorem isEdgeChromaticCritical_two_iff_exists_ne :
    G.IsEdgeChromaticCritical 2 ↔ ∃ u v : V, u ≠ v ∧ G.edgeSet = {s(u, v)} := by
  rw [isEdgeChromaticCritical_two_iff]
  constructor
  · rintro ⟨e, he, hset⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, v, G.ne_of_adj (G.mem_edgeSet.mp he), hset⟩
  · rintro ⟨u, v, _, hset⟩
    refine ⟨s(u, v), ?_, hset⟩
    rw [hset]
    exact Set.mem_singleton _

private def isoDeleteEdgesSingleton (e : G ≃g H) (a : Sym2 V) :
    G.deleteEdges {a} ≃g H.deleteEdges {Sym2.map e a} where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    have hadj : H.Adj (e.toEquiv u) (e.toEquiv v) ↔ G.Adj u v := e.map_rel_iff
    have hmap : s(e.toEquiv u, e.toEquiv v) = Sym2.map e a ↔ s(u, v) = a := by
      change Sym2.map e s(u, v) = Sym2.map e a ↔ s(u, v) = a
      exact (Sym2.map.injective e.injective).eq_iff
    rw [hadj, hmap]

/-- Edge-chromatic-criticality transfers along a graph isomorphism. -/
theorem IsEdgeChromaticCritical.of_iso {k : ℕ} (h : G.IsEdgeChromaticCritical k) (e : G ≃g H) :
    H.IsEdgeChromaticCritical k := by
  refine ⟨(chromaticNumber_congr e.symm).trans h.1, fun a ha ↦ ?_⟩
  have ha' : Sym2.map e.symm a ∈ G.edgeSet := e.symm.map_mem_edgeSet_iff.mpr ha
  have hiso := isoDeleteEdgesSingleton e (Sym2.map e.symm a)
  have heq : Sym2.map e (Sym2.map e.symm a) = a := by
    induction a using Sym2.ind with
    | _ x y => simp
  rw [heq] at hiso
  rw [← chromaticNumber_congr hiso]
  exact h.2 (Sym2.map e.symm a) ha'

/-- Graph isomorphisms preserve `k`-edge-chromatic-criticality. -/
theorem Iso.isEdgeChromaticCritical_iff {k : ℕ} (e : G ≃g H) :
    G.IsEdgeChromaticCritical k ↔ H.IsEdgeChromaticCritical k :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A `k`-edge-chromatic-critical graph with no isolated vertices is `k`-vertex-critical. -/
theorem IsEdgeChromaticCritical.isVertexCritical_of_forall_exists_adj {k : ℕ}
    (h : G.IsEdgeChromaticCritical k) (hdeg : ∀ v : V, ∃ w : V, G.Adj v w) :
    G.IsVertexCritical k := by
  refine ⟨h.1, fun v ↦ ?_⟩
  obtain ⟨w, hvw⟩ := hdeg v
  let f : G.induce ({v}ᶜ : Set V) →g G.deleteEdges {s(v, w)} :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        refine deleteEdges_adj.mpr ⟨hxy, fun heq ↦ ?_⟩
        have hvmem : v ∈ s(x.val, y.val) := heq.symm ▸ Sym2.mem_mk_left v w
        rcases Sym2.mem_iff.mp hvmem with hvx | hvy
        · exact x.property hvx.symm
        · exact y.property hvy.symm }
  exact (chromaticNumber_mono_of_hom f).trans_lt (h.2 s(v, w) (G.mem_edgeSet.mpr hvw))

/-- Every finite complete graph `⊤` on `V` is `Fintype.card V`-edge-chromatic-critical. -/
@[simp]
theorem isEdgeChromaticCritical_top [Fintype V] :
    (⊤ : SimpleGraph V).IsEdgeChromaticCritical (Fintype.card V) := by
  classical
  refine ⟨chromaticNumber_top, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj ((⊤ : SimpleGraph V).mem_edgeSet.mp he)
    have hcard : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by simp
    let equivFin : {x : V // x ≠ v} ≃ Fin (Fintype.card V - 1) :=
      Fintype.equivFinOfCardEq hcard
    let C : ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Coloring (Fin (Fintype.card V - 1)) :=
      Coloring.mk
        (fun x ↦ if hx : x = v then equivFin ⟨u, huv⟩ else equivFin ⟨x, hx⟩) <| by
        intro x y hxy heq
        obtain ⟨hxy_top, hne_e⟩ := deleteEdges_adj.mp hxy
        have hxy_ne : x ≠ y := hxy_top
        split_ifs at heq with hx hy hy
        · exact hxy_ne (hx.trans hy.symm)
        · have huy : u = y := congrArg Subtype.val (equivFin.injective heq)
          exact hne_e (by simp [hx, ← huy, Sym2.eq_swap])
        · have hxu : x = u := (congrArg Subtype.val (equivFin.injective heq.symm)).symm
          exact hne_e (by simp [hy, hxu])
        · exact hxy_ne (congrArg Subtype.val (equivFin.injective heq))
    have hle : ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).chromaticNumber ≤
        (Fintype.card V - 1 : ℕ) := by
      simpa using C.colorable.chromaticNumber_le
    refine hle.trans_lt ?_
    rw [Nat.cast_lt]
    exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.zero_lt_one

/-- Every odd cycle graph `C_n` (`n ≥ 3`) is `3`-edge-chromatic-critical. -/
theorem isEdgeChromaticCritical_cycleGraph_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (cycleGraph n).IsEdgeChromaticCritical 3 := by
  refine isEdgeChromaticCritical_succ_iff_colorable.mpr ⟨?_, fun e he ↦ ?_⟩
  · intro hc
    have h3 : (cycleGraph n).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd n (by omega) hn
    exact absurd (h3 ▸ hc.chromaticNumber_le : (3 : ℕ∞) ≤ 2) (by decide)
  · have : NeZero n := ⟨by omega⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (cycleGraph n).Adj u v := (cycleGraph n).mem_edgeSet.mp he
      have hsucc : ∃ w : Fin n, s(u, v) = s(w, w + 1) := by
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
        · exact ⟨u, rfl⟩
        · exact ⟨v, Sym2.eq_swap⟩
      obtain ⟨w, hw⟩ := hsucc
      rw [hw]
      refine ⟨Coloring.mk
        (fun x ↦ ⟨(x - (w + 1)).val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) ?_⟩
      intro x y hxy hcol
      obtain ⟨hxy_cyc, hne_e⟩ := deleteEdges_adj.mp hxy
      have hval_eq : (x - (w + 1)).val % 2 = (y - (w + 1)).val % 2 := congrArg Fin.val hcol
      have step : ∀ a b : Fin n, b = a + 1 → s(a, b) ≠ s(w, w + 1) →
          (a - (w + 1)).val % 2 ≠ (b - (w + 1)).val % 2 := by
        intro a b rfl hne
        have hlt : (a - (w + 1)).val + 1 < n := by
          refine lt_of_le_of_ne (a - (w + 1)).isLt fun heq ↦ hne ?_
          have hzero : a - (w + 1) + 1 = 0 := by
            ext
            simp [Fin.val_add, heq]
          have haw : a = w := sub_eq_zero.mp (by rw [← hzero]; abel)
          rw [haw]
        have hsub : (a + 1 - (w + 1)).val = (a - (w + 1)).val + 1 := by
          rw [show a + 1 - (w + 1) = (a - (w + 1)) + 1 from by abel]
          exact Fin.val_add_one_of_lt' hlt
        rw [hsub]
        omega
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy_cyc with rfl | rfl
      · exact step x (x + 1) rfl hne_e hval_eq
      · exact step y (y + 1) rfl (fun h ↦ hne_e (Sym2.eq_swap.trans h)) hval_eq.symm

/-- Negative witness on `Fin 3`: the `3`-vertex path `P₃` is not `2`-edge-chromatic-critical,
because it has two distinct edges. -/
theorem not_isEdgeChromaticCritical_pathGraph_three :
    ¬ (pathGraph 3).IsEdgeChromaticCritical 2 := by
  intro h
  obtain ⟨e, _, heset⟩ := isEdgeChromaticCritical_two_iff.mp h
  have h01 : s((0 : Fin 3), 1) ∈ (pathGraph 3).edgeSet := by decide
  have h12 : s((1 : Fin 3), 2) ∈ (pathGraph 3).edgeSet := by decide
  rw [heset, Set.mem_singleton_iff] at h01 h12
  exact absurd (h01.trans h12.symm) (by decide)

/-- Separation witness on `Fin 3`: a `2`-edge-chromatic-critical graph on `Fin 3` with an isolated
vertex need not be `2`-vertex-critical. -/
theorem exists_isEdgeChromaticCritical_not_isVertexCritical :
    ∃ G : SimpleGraph (Fin 3), G.IsEdgeChromaticCritical 2 ∧ ¬ G.IsVertexCritical 2 := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
  refine ⟨G, ?_, ?_⟩
  · refine isEdgeChromaticCritical_two_iff.mpr ⟨s(0, 1), ?_, ?_⟩
    · rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨rfl, by decide⟩
    · rw [edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      decide
  · intro hvc
    have hadj : (G.induce ({(2 : Fin 3)}ᶜ : Set (Fin 3))).Adj
        ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      simp [G, fromEdgeSet_adj]
    exact (hvc.2 2).not_ge (two_le_chromaticNumber_of_adj hadj)

end EdgeCritical

end SimpleGraph
