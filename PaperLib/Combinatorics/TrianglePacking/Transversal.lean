module

public import PaperLib.Combinatorics.TrianglePacking.Basic

import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Triangle Transversals and Packing--Covering Duality

This module develops triangle transversals (edge sets meeting every `3`-clique), the finite
triangle transversal finset `SimpleGraph.triangleTransversals`, the minimum triangle transversal
number `SimpleGraph.minTriangleTransversal` (`τ_△(G)`), the fundamental packing--transversal
duality inequalities `t_e(G) ≤ τ_△(G) ≤ 3 * t_e(G)`, and sharp witnesses on `K₃` and `K₄`.

## Main declarations

* `SimpleGraph.IsTriangleTransversal`, `SimpleGraph.isTriangleTransversal_def`,
  `SimpleGraph.isTriangleTransversal_iff`, `SimpleGraph.isTriangleTransversal_iff_exists_sym2`,
  `SimpleGraph.isTriangleTransversal_iff_cliqueFinset`,
  `SimpleGraph.isTriangleTransversal_iff_cliqueFree_deleteEdges`,
  `SimpleGraph.instDecidableIsTriangleTransversal`, `SimpleGraph.isTriangleTransversal_edgeFinset`,
  `SimpleGraph.isTriangleTransversal_empty_iff_cliqueFree`,
  `SimpleGraph.IsTriangleTransversal.subset_right`,
  `SimpleGraph.IsTriangleTransversal.anti_graph`,
  `SimpleGraph.isTriangleTransversal_map_iff`, `SimpleGraph.isTriangleTransversal_congr`.
* `SimpleGraph.triangleTransversals`, `SimpleGraph.mem_triangleTransversals_iff`,
  `SimpleGraph.triangleTransversals_nonempty`.
* `SimpleGraph.minTriangleTransversal`, `SimpleGraph.minTriangleTransversal_def`,
  `SimpleGraph.IsTriangleTransversal.minTriangleTransversal_le`,
  `SimpleGraph.exists_isTriangleTransversal_card_eq_minTriangleTransversal`,
  `SimpleGraph.minTriangleTransversal_le_card_edgeFinset`, `SimpleGraph.minTriangleTransversal_bot`,
  `SimpleGraph.minTriangleTransversal_eq_zero_iff`, `SimpleGraph.minTriangleTransversal_mono`,
  `SimpleGraph.minTriangleTransversal_map`, `SimpleGraph.minTriangleTransversal_eq_of_iso`.
* `SimpleGraph.maxEdgeDisjointTriangles_le_minTriangleTransversal`,
  `SimpleGraph.minTriangleTransversal_le_three_mul_maxEdgeDisjointTriangles`.
* Concrete positive and negative witnesses on `Fin 3` (`K₃`) and `Fin 4` (`K₄`).

## References

* Naivedya Amarnani, Amaury De Burgos, Wayne Broughton, *Packing and Covering Triangles in
  Bilaterally-Complete Tripartite Graphs*, arXiv:2307.08824 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Triangle transversals -/

section TriangleTransversal

private lemma map_toEmbedding_eq_self {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.map e.toEquiv.toEmbedding = H := by
  ext a b
  simp only [map_adj, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ ha ▸ hb ▸ e.map_adj_iff.mpr hab,
    fun hab ↦ ⟨e.symm a, e.symm b, e.symm.map_adj_iff.mpr hab, e.apply_symm_apply a,
      e.apply_symm_apply b⟩⟩

/-- A finite set `E'` of unordered vertex pairs is a *triangle transversal* in `G` if every
member of `E'` is an edge of `G` and every triangle (`3`-clique) of `G` has an edge in `E'`. -/
def IsTriangleTransversal {V : Type*} (G : SimpleGraph V) (E' : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E', e ∈ G.edgeSet) ∧ ∀ s : Finset V, G.IsNClique 3 s → ∃ u ∈ s, ∃ v ∈ s, s(u, v) ∈ E'

/-- Unfolding lemma for `SimpleGraph.IsTriangleTransversal`. -/
theorem isTriangleTransversal_def {V : Type*} {G : SimpleGraph V} {E' : Finset (Sym2 V)} :
    G.IsTriangleTransversal E' ↔
      (∀ e ∈ E', e ∈ G.edgeSet) ∧
        ∀ s : Finset V, G.IsNClique 3 s → ∃ u ∈ s, ∃ v ∈ s, s(u, v) ∈ E' :=
  Iff.rfl

/-- Simp/grind characterization of `SimpleGraph.IsTriangleTransversal`. -/
@[simp, grind =]
theorem isTriangleTransversal_iff {V : Type*} {G : SimpleGraph V} {E' : Finset (Sym2 V)} :
    G.IsTriangleTransversal E' ↔
      (∀ e ∈ E', e ∈ G.edgeSet) ∧
        ∀ s : Finset V, G.IsNClique 3 s → ∃ u ∈ s, ∃ v ∈ s, s(u, v) ∈ E' :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsTriangleTransversal` quantifying directly over edges
`e ∈ E'` whose endpoints both belong to each triangle `s`. -/
theorem isTriangleTransversal_iff_exists_sym2 {V : Type*} {G : SimpleGraph V}
    {E' : Finset (Sym2 V)} :
    G.IsTriangleTransversal E' ↔
      (∀ e ∈ E', e ∈ G.edgeSet) ∧
        ∀ s : Finset V, G.IsNClique 3 s → ∃ e ∈ E', ∀ v ∈ e, v ∈ s := by
  rw [isTriangleTransversal_def]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨s(u, v), huv, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  · rintro ⟨e, he, hsub⟩
    induction e using Sym2.ind with | _ u v =>
    exact ⟨u, hsub u (Sym2.mem_mk_left u v), v, hsub v (Sym2.mem_mk_right u v), he⟩

/-- Characterization of `SimpleGraph.IsTriangleTransversal` for finite graphs in terms of
`G.edgeFinset` and `G.cliqueFinset 3`. -/
theorem isTriangleTransversal_iff_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E' : Finset (Sym2 V)} :
    G.IsTriangleTransversal E' ↔
      E' ⊆ G.edgeFinset ∧ ∀ s ∈ G.cliqueFinset 3, ∃ u ∈ s, ∃ v ∈ s, s(u, v) ∈ E' := by
  simp only [isTriangleTransversal_def, Finset.subset_iff, mem_edgeFinset, mem_cliqueFinset_iff]

/-- Characterization of `SimpleGraph.IsTriangleTransversal` via edge deletion: `E'` is a
triangle transversal of `G` iff `E' ⊆ G.edgeSet` and `G.deleteEdges E'` is triangle-free. -/
theorem isTriangleTransversal_iff_cliqueFree_deleteEdges {V : Type*} {G : SimpleGraph V}
    {E' : Finset (Sym2 V)} :
    G.IsTriangleTransversal E' ↔
      (∀ e ∈ E', e ∈ G.edgeSet) ∧ (G.deleteEdges (E' : Set (Sym2 V))).CliqueFree 3 := by
  rw [isTriangleTransversal_def]
  refine and_congr_right fun hsub ↦ ⟨fun hit s hs ↦ ?_, fun hfree s hs ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := hit s (hs.mono (G.deleteEdges_le _))
    have hne : u ≠ v := (G.mem_edgeSet.mp (hsub _ huv)).ne
    have hadj := (deleteEdges_adj.mp (hs.isClique hu hv hne)).2
    exact hadj huv
  · by_contra! hno
    refine hfree s ⟨fun u hu v hv hne ↦ deleteEdges_adj.mpr ⟨hs.isClique hu hv hne, ?_⟩,
      hs.card_eq⟩
    exact hno u hu v hv

/-- Decidability instance for `SimpleGraph.IsTriangleTransversal`. -/
instance instDecidableIsTriangleTransversal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E' : Finset (Sym2 V)) :
    Decidable (G.IsTriangleTransversal E') :=
  decidable_of_iff
    (E' ⊆ G.edgeFinset ∧ ∀ s ∈ G.cliqueFinset 3, ∃ u ∈ s, ∃ v ∈ s, s(u, v) ∈ E')
    isTriangleTransversal_iff_cliqueFinset.symm

/-- Every element of a triangle transversal of `G` lies in `G.edgeSet`. -/
theorem IsTriangleTransversal.mem_edgeSet {V : Type*} {G : SimpleGraph V} {E' : Finset (Sym2 V)}
    (hE' : G.IsTriangleTransversal E') {e : Sym2 V} (he : e ∈ E') : e ∈ G.edgeSet :=
  hE'.1 e he

/-- Any pair `s(u, v)` belonging to a triangle transversal of `G` is an edge `G.Adj u v`. -/
theorem IsTriangleTransversal.adj_of_mem {V : Type*} {G : SimpleGraph V} {E' : Finset (Sym2 V)}
    (hE' : G.IsTriangleTransversal E') {u v : V} (huv : s(u, v) ∈ E') : G.Adj u v :=
  G.mem_edgeSet.mp (hE'.mem_edgeSet huv)

/-- Any pair `s(u, v)` belonging to a triangle transversal has distinct endpoints `u ≠ v`. -/
theorem IsTriangleTransversal.ne_of_mem {V : Type*} {G : SimpleGraph V} {E' : Finset (Sym2 V)}
    (hE' : G.IsTriangleTransversal E') {u v : V} (huv : s(u, v) ∈ E') : u ≠ v :=
  (hE'.adj_of_mem huv).ne

/-- Every triangle (`3`-clique) of `G` contains an edge from any triangle transversal of `G`. -/
theorem IsTriangleTransversal.exists_mem_of_isNClique {V : Type*} {G : SimpleGraph V}
    {E' : Finset (Sym2 V)} (hE' : G.IsTriangleTransversal E') {s : Finset V}
    (hs : G.IsNClique 3 s) :
    ∃ u ∈ s, ∃ v ∈ s, s(u, v) ∈ E' :=
  hE'.2 s hs

/-- The full edge finset `G.edgeFinset` is a triangle transversal of `G`. -/
theorem isTriangleTransversal_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.IsTriangleTransversal G.edgeFinset := by
  classical
  refine ⟨fun _ he ↦ mem_edgeFinset.mp he, fun s hs ↦ ?_⟩
  have hs3 : #s = 3 := hs.card_eq
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #s)
  exact ⟨u, hu, v, hv, mem_edgeFinset.mpr (hs.isClique hu hv hne)⟩

/-- The empty edge set `∅` is a triangle transversal of `G` iff `G` is triangle-free. -/
theorem isTriangleTransversal_empty_iff_cliqueFree {V : Type*} (G : SimpleGraph V) :
    G.IsTriangleTransversal ∅ ↔ G.CliqueFree 3 := by
  simp [CliqueFree]

/-- Only the empty set `∅` is a triangle transversal of the edgeless graph `⊥`. -/
theorem isTriangleTransversal_bot_iff {V : Type*} {E' : Finset (Sym2 V)} :
    (⊥ : SimpleGraph V).IsTriangleTransversal E' ↔ E' = ∅ := by
  simp [Finset.eq_empty_iff_forall_notMem]

/-- Enlarging a triangle transversal `E'` by additional edges of `G` yields a triangle
transversal of `G`. -/
theorem IsTriangleTransversal.subset_right {V : Type*} {G : SimpleGraph V}
    {E' E'' : Finset (Sym2 V)} (hE' : G.IsTriangleTransversal E') (hsub : E' ⊆ E'')
    (hE'' : ∀ e ∈ E'', e ∈ G.edgeSet) :
    G.IsTriangleTransversal E'' :=
  ⟨hE'', fun s hs ↦
    let ⟨u, hu, v, hv, huv⟩ := hE'.2 s hs
    ⟨u, hu, v, hv, hsub huv⟩⟩

/-- Triangle transversals are preserved under passing to a subgraph `H ≤ G`, provided all edges
in `E'` remain edges of `H`. -/
theorem IsTriangleTransversal.anti_graph {V : Type*} {G H : SimpleGraph V} (hHG : H ≤ G)
    {E' : Finset (Sym2 V)} (hE' : G.IsTriangleTransversal E') (hsub : ∀ e ∈ E', e ∈ H.edgeSet) :
    H.IsTriangleTransversal E' :=
  ⟨hsub, fun s hs ↦ hE'.2 s (hs.mono hHG)⟩

/-- Restricting a triangle transversal of `G` to the edge set of a subgraph `H ≤ G` yields a
triangle transversal of `H`. -/
theorem IsTriangleTransversal.filter_edgeSet_of_le {V : Type*} {G H : SimpleGraph V}
    [DecidableRel H.Adj] (hHG : H ≤ G) {E' : Finset (Sym2 V)} (hE' : G.IsTriangleTransversal E') :
    H.IsTriangleTransversal (E'.filter (· ∈ H.edgeSet)) := by
  refine ⟨fun e he ↦ (Finset.mem_filter.mp he).2, fun s hs ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hE'.2 s (hs.mono hHG)
  have hne : u ≠ v := hE'.ne_of_mem huv
  exact ⟨u, hu, v, hv, Finset.mem_filter.mpr ⟨huv, hs.isClique hu hv hne⟩⟩

/-- Mapping a set of vertex pairs along an embedding `f : V ↪ W` preserves triangle
transversals. -/
theorem isTriangleTransversal_map_iff {V W : Type*} {G : SimpleGraph V} (f : V ↪ W)
    {E' : Finset (Sym2 V)} :
    (G.map f).IsTriangleTransversal (E'.map f.sym2Map) ↔ G.IsTriangleTransversal E' := by
  rw [isTriangleTransversal_def, isTriangleTransversal_def]
  refine ⟨fun ⟨hsub, hhit⟩ ↦ ⟨fun e he ↦ ?_, fun s hs ↦ ?_⟩,
    fun ⟨hsub, hhit⟩ ↦ ⟨fun e he ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have hmem : f.sym2Map e ∈ (G.map f).edgeSet := hsub _ (Finset.mem_map_of_mem _ he)
    rw [edgeSet_map] at hmem
    obtain ⟨e', he', heq⟩ := hmem
    exact f.sym2Map.injective heq ▸ he'
  · obtain ⟨x, hx, y, hy, hxy⟩ := hhit (s.map f) hs.map
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    change f.sym2Map s(u, v) ∈ E'.map f.sym2Map at hxy
    exact ⟨u, hu, v, hv, (Finset.mem_map' f.sym2Map).mp hxy⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    rw [edgeSet_map]
    exact ⟨e', hsub e' he', rfl⟩
  · obtain ⟨s, hs, rfl⟩ := (isNClique_map_iff (by decide : 1 < 3)).mp ht
    obtain ⟨u, hu, v, hv, huv⟩ := hhit s hs
    exact ⟨f u, Finset.mem_map_of_mem f hu, f v, Finset.mem_map_of_mem f hv,
      Finset.mem_map_of_mem f.sym2Map huv⟩

/-- Graph isomorphisms preserve triangle transversals. -/
theorem isTriangleTransversal_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {E' : Finset (Sym2 V)} :
    H.IsTriangleTransversal (E'.map e.toEquiv.toEmbedding.sym2Map) ↔
      G.IsTriangleTransversal E' := by
  rw [← isTriangleTransversal_map_iff e.toEquiv.toEmbedding, map_toEmbedding_eq_self e]

end TriangleTransversal

/-! ### Finite transversal family and transversal number `τ_△(G)` -/

section MinTriangleTransversal

/-- The finset of all triangle transversals of a finite simple graph `G`. -/
def triangleTransversals {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (G.IsTriangleTransversal ·)

/-- Membership in `G.triangleTransversals` characterizes triangle transversals of `G`. -/
@[simp, grind =]
theorem mem_triangleTransversals_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E' : Finset (Sym2 V)} :
    E' ∈ G.triangleTransversals ↔ G.IsTriangleTransversal E' := by
  simp only [triangleTransversals, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every finite simple graph has at least one triangle transversal (namely `G.edgeFinset`). -/
theorem triangleTransversals_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.triangleTransversals.Nonempty :=
  ⟨G.edgeFinset, G.mem_triangleTransversals_iff.mpr G.isTriangleTransversal_edgeFinset⟩

/-- The triangle transversal number `τ_△(G)`: the minimum cardinality of a triangle transversal in
a finite simple graph `G`. -/
def minTriangleTransversal {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  G.triangleTransversals.inf' G.triangleTransversals_nonempty Finset.card

/-- Unfolding lemma for `SimpleGraph.minTriangleTransversal`. -/
theorem minTriangleTransversal_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.minTriangleTransversal =
      G.triangleTransversals.inf' G.triangleTransversals_nonempty Finset.card :=
  rfl

/-- The triangle transversal number `G.minTriangleTransversal` is at most `#E'` for any triangle
transversal `E'` of `G`. -/
theorem IsTriangleTransversal.minTriangleTransversal_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E' : Finset (Sym2 V)}
    (hE' : G.IsTriangleTransversal E') :
    G.minTriangleTransversal ≤ #E' :=
  Finset.inf'_le Finset.card (G.mem_triangleTransversals_iff.mpr hE')

/-- There exists a triangle transversal of `G` whose cardinality equals
`G.minTriangleTransversal`. -/
theorem exists_isTriangleTransversal_card_eq_minTriangleTransversal {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ E' : Finset (Sym2 V), G.IsTriangleTransversal E' ∧ #E' = G.minTriangleTransversal := by
  obtain ⟨E', hmem, hinf⟩ := Finset.exists_mem_eq_inf' G.triangleTransversals_nonempty Finset.card
  exact ⟨E', G.mem_triangleTransversals_iff.mp hmem, hinf.symm⟩

/-- The triangle transversal number `τ_△(G)` is at most the number of edges of `G`. -/
theorem minTriangleTransversal_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleTransversal ≤ #G.edgeFinset :=
  G.isTriangleTransversal_edgeFinset.minTriangleTransversal_le

/-- The edgeless graph on a finite vertex type has triangle transversal number `0`. -/
@[simp, grind =]
theorem minTriangleTransversal_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).minTriangleTransversal = 0 :=
  Nat.le_zero.mp (((isTriangleTransversal_bot_iff.mpr rfl :
    (⊥ : SimpleGraph V).IsTriangleTransversal ∅)).minTriangleTransversal_le.trans_eq
    Finset.card_empty)

/-- The triangle transversal number is `0` iff the graph is triangle-free. -/
theorem minTriangleTransversal_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleTransversal = 0 ↔ G.CliqueFree 3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨E', hE', hcard⟩ := G.exists_isTriangleTransversal_card_eq_minTriangleTransversal
    have hE0 : E' = ∅ := Finset.card_eq_zero.mp (hcard.trans h)
    exact (G.isTriangleTransversal_empty_iff_cliqueFree).mp (hE0 ▸ hE')
  · have hE0 : G.IsTriangleTransversal ∅ := (G.isTriangleTransversal_empty_iff_cliqueFree).mpr h
    exact Nat.le_zero.mp (hE0.minTriangleTransversal_le.trans_eq Finset.card_empty)

/-- The triangle transversal number is positive iff the graph contains at least one triangle. -/
theorem minTriangleTransversal_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.minTriangleTransversal ↔ ¬ G.CliqueFree 3 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, G.minTriangleTransversal_eq_zero_iff]

/-- The triangle transversal number is monotone under the subgraph order on a fixed vertex type. -/
@[gcongr, mono]
theorem minTriangleTransversal_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) :
    G.minTriangleTransversal ≤ H.minTriangleTransversal := by
  obtain ⟨E', hE', hcard⟩ := H.exists_isTriangleTransversal_card_eq_minTriangleTransversal
  exact (hE'.filter_edgeSet_of_le h).minTriangleTransversal_le.trans
    ((Finset.card_filter_le _ _).trans_eq hcard)

/-- Mapping a finite graph along a vertex embedding preserves its triangle transversal number. -/
@[simp, grind =]
theorem minTriangleTransversal_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ↪ W)
    [DecidableRel (G.map f).Adj] :
    (G.map f).minTriangleTransversal = G.minTriangleTransversal := by
  refine le_antisymm ?_ ?_
  · obtain ⟨E', hE', hcard⟩ := G.exists_isTriangleTransversal_card_eq_minTriangleTransversal
    have hmap : (G.map f).IsTriangleTransversal (E'.map f.sym2Map) :=
      (isTriangleTransversal_map_iff f).mpr hE'
    exact hmap.minTriangleTransversal_le.trans_eq ((Finset.card_map _).trans hcard)
  · obtain ⟨F', hF', hcard⟩ := (G.map f).exists_isTriangleTransversal_card_eq_minTriangleTransversal
    let E' : Finset (Sym2 V) := F'.preimage f.sym2Map f.sym2Map.injective.injOn
    have hmap_eq : E'.map f.sym2Map = F' := by
      rw [Finset.map_eq_image, Finset.image_preimage, Finset.filter_true_of_mem]
      intro e he
      have hmem : e ∈ (G.map f).edgeSet := hF'.mem_edgeSet he
      rw [edgeSet_map] at hmem
      obtain ⟨e₀, _, heq⟩ := hmem
      exact ⟨e₀, heq⟩
    have hG : G.IsTriangleTransversal E' :=
      (isTriangleTransversal_map_iff f).mp (hmap_eq ▸ hF')
    exact hG.minTriangleTransversal_le.trans_eq
      ((Finset.card_map f.sym2Map).symm.trans (congrArg Finset.card hmap_eq |>.trans hcard))

/-- Graph isomorphisms preserve the triangle transversal number `τ_△(G)`. -/
theorem minTriangleTransversal_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.minTriangleTransversal = H.minTriangleTransversal := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F', hF', hcard⟩ := H.exists_isTriangleTransversal_card_eq_minTriangleTransversal
    have hG : G.IsTriangleTransversal (F'.map e.symm.toEquiv.toEmbedding.sym2Map) :=
      (isTriangleTransversal_congr e.symm).mpr hF'
    exact hG.minTriangleTransversal_le.trans_eq ((Finset.card_map _).trans hcard)
  · obtain ⟨E', hE', hcard⟩ := G.exists_isTriangleTransversal_card_eq_minTriangleTransversal
    have hH : H.IsTriangleTransversal (E'.map e.toEquiv.toEmbedding.sym2Map) :=
      (isTriangleTransversal_congr e).mpr hE'
    exact hH.minTriangleTransversal_le.trans_eq ((Finset.card_map _).trans hcard)

end MinTriangleTransversal

/-! ### Packing--transversal duality bounds -/

section PackingTransversalBounds

/-- Weak packing--transversal duality: the size of any edge-disjoint triangle family `𝒯` in `G`
is at most the cardinality of any triangle transversal `E'` of `G`. -/
theorem IsEdgeDisjointTriangleFamily.card_le_card_of_isTriangleTransversal {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {𝒯 : Finset (Finset V)} {E' : Finset (Sym2 V)}
    (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) (hE' : G.IsTriangleTransversal E') :
    #𝒯 ≤ #E' := by
  rw [← mul_one #𝒯, ← mul_one #E']
  refine Finset.card_mul_le_card_mul (fun s e ↦ e ∈ s.sym2) ?_ ?_
  · intro s hs
    obtain ⟨u, hu, v, hv, huv⟩ := hE'.exists_mem_of_isNClique (h𝒯.isNClique hs)
    exact Finset.card_pos.mpr ⟨s(u, v),
      Finset.mem_filter.mpr ⟨huv, Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩⟩⟩
  · intro e he
    refine Finset.card_le_one.mpr fun s hs t ht ↦ ?_
    rw [Finset.mem_bipartiteBelow] at hs ht
    by_contra hne
    have hdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hE'.mem_edgeSet he)
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hdiag
    have hsub : {a, b} ⊆ s ∩ t := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with hwa | hwb
      · rw [hwa]
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_sym2_iff.mp hs.2) _ (Sym2.mem_mk_left _ _),
           (Finset.mem_sym2_iff.mp ht.2) _ (Sym2.mem_mk_left _ _)⟩
      · rw [Finset.mem_singleton.mp hwb]
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_sym2_iff.mp hs.2) _ (Sym2.mem_mk_right _ _),
           (Finset.mem_sym2_iff.mp ht.2) _ (Sym2.mem_mk_right _ _)⟩
    have hle := h𝒯.card_inter_le_one hs.1 ht.1 hne
    have h2 : 2 ≤ #(s ∩ t) := (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
    omega

/-- The size of any edge-disjoint triangle family in `G` is at most
`G.minTriangleTransversal`. -/
theorem IsEdgeDisjointTriangleFamily.card_le_minTriangleTransversal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 : Finset (Finset V)}
    (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) :
    #𝒯 ≤ G.minTriangleTransversal := by
  obtain ⟨E', hE', hcard⟩ := G.exists_isTriangleTransversal_card_eq_minTriangleTransversal
  exact hcard ▸ h𝒯.card_le_card_of_isTriangleTransversal hE'

/-- The triangle packing number `G.maxEdgeDisjointTriangles` is at most the cardinality of any
triangle transversal `E'` of `G`. -/
theorem IsTriangleTransversal.maxEdgeDisjointTriangles_le_card {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {E' : Finset (Sym2 V)}
    (hE' : G.IsTriangleTransversal E') :
    G.maxEdgeDisjointTriangles ≤ #E' := by
  obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  exact hcard ▸ h𝒯.card_le_card_of_isTriangleTransversal hE'

/-- **Weak packing--transversal duality**: for every finite simple graph `G`,
`G.maxEdgeDisjointTriangles ≤ G.minTriangleTransversal`. -/
theorem maxEdgeDisjointTriangles_le_minTriangleTransversal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxEdgeDisjointTriangles ≤ G.minTriangleTransversal := by
  obtain ⟨E', hE', hcard⟩ := G.exists_isTriangleTransversal_card_eq_minTriangleTransversal
  exact hcard ▸ hE'.maxEdgeDisjointTriangles_le_card

private lemma card_filter_edgeFinset_sym2_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (hs : G.IsNClique 3 s) :
    #(G.edgeFinset.filter (· ∈ s.sym2)) ≤ 3 := by
  obtain ⟨a, b, c, _, _, _, rfl⟩ := is3Clique_iff.mp hs
  have hsub : G.edgeFinset.filter (· ∈ ({a, b, c} : Finset V).sym2) ⊆
      {s(a, b), s(a, c), s(b, c)} := by
    intro e he
    obtain ⟨heG, hes⟩ := Finset.mem_filter.mp he
    have hdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset heG
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hdiag
    have hx : x ∈ ({a, b, c} : Finset V) := (Finset.mem_sym2_iff.mp hes) x (Sym2.mem_mk_left x y)
    have hy : y ∈ ({a, b, c} : Finset V) := (Finset.mem_sym2_iff.mp hes) y (Sym2.mem_mk_right x y)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact absurd rfl hxy
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_singleton]))))

/-- **Greedy `3`-approximation upper bound**: for every finite simple graph `G`,
`G.minTriangleTransversal ≤ 3 * G.maxEdgeDisjointTriangles`. -/
theorem minTriangleTransversal_le_three_mul_maxEdgeDisjointTriangles {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleTransversal ≤ 3 * G.maxEdgeDisjointTriangles := by
  obtain ⟨𝒯, h𝒯, hcard𝒯⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  let E' : Finset (Sym2 V) := 𝒯.biUnion fun s ↦ G.edgeFinset.filter (· ∈ s.sym2)
  have hE'_edge : ∀ e ∈ E', e ∈ G.edgeSet := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨s, _, hs⟩
    exact mem_edgeFinset.mp (Finset.mem_filter.mp hs).1
  have hE'_trans : G.IsTriangleTransversal E' := by
    refine ⟨hE'_edge, fun t ht ↦ ?_⟩
    by_contra! hno
    have ht_notMem : t ∉ 𝒯 := fun ht𝒯 ↦ by
      obtain ⟨a, b, c, hab, _, _, ht_eq⟩ := is3Clique_iff.mp ht
      have ha : a ∈ t := ht_eq ▸ Finset.mem_insert_self a _
      have hb : b ∈ t := ht_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
      have hmem : s(a, b) ∈ E' := Finset.mem_biUnion.mpr ⟨t, ht𝒯, Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr hab, Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩⟩⟩
      exact hno a ha b hb hmem
    have hinter_le : ∀ s ∈ 𝒯, #(t ∩ s) ≤ 1 := fun s hs ↦ by
      by_contra! hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      rw [Finset.mem_inter] at hu hv
      have hadj : G.Adj u v := ht.isClique hu.1 hv.1 huv
      have hmem : s(u, v) ∈ E' := Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr hadj, Finset.mk_mem_sym2_iff.mpr ⟨hu.2, hv.2⟩⟩⟩
      exact hno u hu.1 v hv.1 hmem
    have h𝒯' : G.IsEdgeDisjointTriangleFamily (insert t 𝒯) := by
      rw [isEdgeDisjointTriangleFamily_def]
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs𝒯
        · exact ht
        · exact h𝒯.isNClique hs𝒯
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨h𝒯.2, fun s hs _ ↦
          ⟨hinter_le s hs, by simpa only [Finset.inter_comm] using hinter_le s hs⟩⟩
    have hle := h𝒯'.card_le_maxEdgeDisjointTriangles
    rw [Finset.card_insert_of_notMem ht_notMem, hcard𝒯] at hle
    omega
  have hcard_le : #E' ≤ 3 * #𝒯 := by
    calc #E' ≤ ∑ s ∈ 𝒯, #(G.edgeFinset.filter (· ∈ s.sym2)) := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ 𝒯, 3 := Finset.sum_le_sum fun s hs ↦
          card_filter_edgeFinset_sym2_le_three (h𝒯.isNClique hs)
      _ = 3 * #𝒯 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact hE'_trans.minTriangleTransversal_le.trans (hcard_le.trans_eq (by rw [hcard𝒯]))

end PackingTransversalBounds

/-! ### Nontrivial positive and negative witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Positive witness on `Fin 3`: in `K₃ = ⊤`, the single edge `{s(0, 1)}` is a triangle
transversal. -/
theorem isTriangleTransversal_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).IsTriangleTransversal {s(0, 1)} := by
  refine ⟨fun e he ↦ ?_, fun s hs ↦ ?_⟩
  · rw [Finset.mem_singleton.mp he, mem_edgeSet, top_adj]
    decide
  · have huniv : s = Finset.univ :=
      Finset.eq_univ_of_card s (by simpa [Fintype.card_fin] using hs.card_eq)
    refine ⟨0, huniv ▸ Finset.mem_univ _, 1, huniv ▸ Finset.mem_univ _, Finset.mem_singleton_self _⟩

/-- Negative witness on `Fin 3`: in `K₃ = ⊤`, the empty edge set `∅` is not a triangle
transversal. -/
theorem not_isTriangleTransversal_top_fin_three_empty :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTriangleTransversal ∅ := by
  rw [isTriangleTransversal_empty_iff_cliqueFree]
  intro hfree
  exact hfree Finset.univ ⟨IsClique.top _, Finset.card_fin 3⟩

/-- On `K₃ = ⊤` over `Fin 3`, the minimum triangle transversal number is `1` and equals
`maxEdgeDisjointTriangles`. -/
theorem minTriangleTransversal_top_fin_three_eq_one :
    (⊤ : SimpleGraph (Fin 3)).minTriangleTransversal = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).minTriangleTransversal =
        (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles := by
  have hle : (⊤ : SimpleGraph (Fin 3)).minTriangleTransversal ≤ 1 := by
    simpa using isTriangleTransversal_top_fin_three_witness.minTriangleTransversal_le
  have hne : (⊤ : SimpleGraph (Fin 3)).minTriangleTransversal ≠ 0 := by
    intro h0
    rw [minTriangleTransversal_eq_zero_iff] at h0
    exact not_isTriangleTransversal_top_fin_three_empty
      ((isTriangleTransversal_empty_iff_cliqueFree _).mpr h0)
  have hmin : (⊤ : SimpleGraph (Fin 3)).minTriangleTransversal = 1 := by omega
  have hpack_ge : 1 ≤ (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles := by
    simpa using
      (isEdgeDisjointTriangleFamily_top_fin_three_witness).card_le_maxEdgeDisjointTriangles
  have hpack_le : (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles ≤ 1 :=
    (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles_le_minTriangleTransversal.trans_eq hmin
  exact ⟨hmin, by omega⟩

/-- Positive witness on `Fin 4`: in `K₄ = ⊤`, the two disjoint edges `{s(0, 1), s(2, 3)}` form a
triangle transversal. -/
theorem isTriangleTransversal_top_fin_four_witness :
    (⊤ : SimpleGraph (Fin 4)).IsTriangleTransversal {s(0, 1), s(2, 3)} := by
  refine ⟨fun e he ↦ ?_, fun s hs ↦ ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · rw [mem_edgeSet, top_adj]; decide
    · rw [Finset.mem_singleton.mp he, mem_edgeSet, top_adj]; decide
  · by_cases h01 : (0 : Fin 4) ∈ s ∧ (1 : Fin 4) ∈ s
    · exact ⟨0, h01.1, 1, h01.2, Finset.mem_insert_self _ _⟩
    · by_cases h23 : (2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s
      · exact ⟨2, h23.1, 3, h23.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · exfalso
        have hnot2 : ∀ a b : Fin 4, a ≠ b → a ∉ s → b ∉ s → False := fun a b hab ha hb ↦ by
          have hsub : s ⊆ ({a, b}ᶜ : Finset (Fin 4)) := fun x hx ↦
            Finset.mem_compl.mpr fun hmem ↦ by
              rcases Finset.mem_insert.mp hmem with rfl | hmem
              · exact ha hx
              · exact hb (Finset.mem_singleton.mp hmem ▸ hx)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hab] at hle
          have hs3 : #s = 3 := hs.card_eq
          omega
        have hnot01 : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s := by tauto
        have hnot23 : (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by tauto
        rcases hnot01 with ha | ha <;> rcases hnot23 with hb | hb
        · exact hnot2 0 2 (by decide) ha hb
        · exact hnot2 0 3 (by decide) ha hb
        · exact hnot2 1 2 (by decide) ha hb
        · exact hnot2 1 3 (by decide) ha hb

/-- Negative witness on `Fin 4`: in `K₄ = ⊤`, the single edge `{s(0, 1)}` is not a triangle
transversal. -/
theorem not_isTriangleTransversal_top_fin_four_singleton :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsTriangleTransversal {s(0, 1)} := by
  intro h
  have hcl : (⊤ : SimpleGraph (Fin 4)).IsNClique 3 ({1, 2, 3} : Finset (Fin 4)) :=
    ⟨IsClique.top _, by decide⟩
  obtain ⟨u, hu, v, hv, huv⟩ := h.exists_mem_of_isNClique hcl
  rw [Finset.mem_singleton] at huv
  have h0mem : (0 : Fin 4) ∈ s(u, v) := huv ▸ Sym2.mem_mk_left 0 1
  rcases Sym2.mem_iff.mp h0mem with rfl | rfl
  · exact absurd hu (by decide)
  · exact absurd hv (by decide)

/-- On `K₄ = ⊤` over `Fin 4`, the triangle packing number `maxEdgeDisjointTriangles` is `1`. -/
theorem maxEdgeDisjointTriangles_top_fin_four_eq_one :
    (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒯, h𝒯, hcard⟩ :=
      (⊤ : SimpleGraph (Fin 4)).exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    rw [← hcard]
    by_contra! hgt
    obtain ⟨s, hs, t, ht, hne⟩ := Finset.one_lt_card.mp hgt
    have hs3 : #s = 3 := (h𝒯.isNClique hs).card_eq
    have ht3 : #t = 3 := (h𝒯.isNClique ht).card_eq
    have hunion : #(s ∪ t) ≤ 4 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hinc := Finset.card_union_add_card_inter s t
    have hinter := h𝒯.card_inter_le_one hs ht hne
    omega
  · have hfam : (⊤ : SimpleGraph (Fin 4)).IsEdgeDisjointTriangleFamily
        ({({0, 1, 2} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
      rw [isEdgeDisjointTriangleFamily_singleton_iff]
      exact ⟨IsClique.top _, by decide⟩
    simpa using hfam.card_le_maxEdgeDisjointTriangles

/-- On `K₄ = ⊤` over `Fin 4`, the triangle transversal number `minTriangleTransversal` is `2`,
strictly exceeding `maxEdgeDisjointTriangles = 1`. -/
theorem minTriangleTransversal_top_fin_four_eq_two :
    (⊤ : SimpleGraph (Fin 4)).minTriangleTransversal = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles <
        (⊤ : SimpleGraph (Fin 4)).minTriangleTransversal := by
  have hle : (⊤ : SimpleGraph (Fin 4)).minTriangleTransversal ≤ 2 := by
    have hcard : #({s((0 : Fin 4), 1), s(2, 3)} : Finset (Sym2 (Fin 4))) = 2 := by decide
    exact hcard ▸ isTriangleTransversal_top_fin_four_witness.minTriangleTransversal_le
  have hge : 2 ≤ (⊤ : SimpleGraph (Fin 4)).minTriangleTransversal := by
    obtain ⟨E', hE', hcard⟩ :=
      (⊤ : SimpleGraph (Fin 4)).exists_isTriangleTransversal_card_eq_minTriangleTransversal
    rw [← hcard]
    by_contra! hlt
    obtain h0 | h1 : #E' = 0 ∨ #E' = 1 := by omega
    · have hE0 : E' = ∅ := Finset.card_eq_zero.mp h0
      rw [hE0, isTriangleTransversal_empty_iff_cliqueFree] at hE'
      exact hE' {0, 1, 2} ⟨IsClique.top _, by decide⟩
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      refine Sym2.ind (fun a b (heab : E' = {s(a, b)}) ↦ ?_) e he
      have hcl : (⊤ : SimpleGraph (Fin 4)).IsNClique 3 ({a}ᶜ : Finset (Fin 4)) := by
        refine ⟨IsClique.top _, ?_⟩
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      obtain ⟨u, hu, v, hv, huv⟩ := hE'.exists_mem_of_isNClique hcl
      rw [heab, Finset.mem_singleton] at huv
      have hamem : a ∈ s(u, v) := huv ▸ Sym2.mem_mk_left a b
      rcases Sym2.mem_iff.mp hamem with rfl | rfl
      · exact (Finset.mem_compl.mp hu) (Finset.mem_singleton_self _)
      · exact (Finset.mem_compl.mp hv) (Finset.mem_singleton_self _)
  have hmin : (⊤ : SimpleGraph (Fin 4)).minTriangleTransversal = 2 := le_antisymm hle hge
  refine ⟨hmin, ?_⟩
  rw [maxEdgeDisjointTriangles_top_fin_four_eq_one, hmin]
  decide

end Witnesses

end SimpleGraph
