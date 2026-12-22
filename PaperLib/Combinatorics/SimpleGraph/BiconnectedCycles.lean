module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Edge Cycle Multiplicity and Open-Ear Edge Bounds in Biconnected Graphs

This module defines the edge cycle multiplicity `SimpleGraph.edgeCycleCount G e` counting the
unoriented simple cycles of a finite simple graph $G$ containing an edge $e$, establishes its
vanishing properties and invariance under graph isomorphisms, and proves the open-ear edge-cycle
lower bound for $2$-vertex-connected and biconnected finite graphs under standard Lean axioms.

Specifically, if $G = (V, E)$ is a biconnected finite simple graph and $e \in E$, then starting an
open ear decomposition from a simple cycle containing $e$ and routing each newly adjoined open ear
back through $e$ produces at least $|E| + 1 - |V|$ distinct unoriented simple cycles through $e$:
$$
  |E| + 1 \le |V| + c_G(e),
$$
where $c_G(e)$ denotes `G.edgeCycleCount e`. Consequently, if every edge of a biconnected graph
lies in at most $k$ simple cycles, then $|E| \le |V| + k - 1$ (and $|E| + 1 \le |V| + k$).

## Main declarations
- `SimpleGraph.edgeCycleCount`, `SimpleGraph.edgeCycleCount_def`,
  `SimpleGraph.edgeCycleCount_eq_zero_of_notMem_edgeSet`,
  `SimpleGraph.IsAcyclic.edgeCycleCount_eq_zero`: edge cycle multiplicity and basic vanishing API.
- `SimpleGraph.Iso.simpleCycleEquiv`, `SimpleGraph.Iso.card_allSimpleCycles`,
  `SimpleGraph.Iso.edgeCycleCount_map`: transport of unoriented simple cycles and edge cycle
  multiplicities along graph isomorphisms.
- `SimpleGraph.IsVertexConnected.exists_isPath_mem_edges`: in a finite $2$-vertex-connected graph,
  any prescribed edge lies on a simple path between any two distinct prescribed endpoints.
- `SimpleGraph.IsVertexConnected.ncard_edgeSet_le_add_edgeCycleCount`,
  `SimpleGraph.IsVertexConnected.card_edgeFinset_le_add_edgeCycleCount`: open-ear lower bound
  $|E| + 1 \le |V| + c_G(e)$ for $2$-vertex-connected finite graphs.
- `SimpleGraph.IsBiconnected.ncard_edgeSet_le_add_edgeCycleCount`,
  `SimpleGraph.IsBiconnected.card_edgeFinset_le_add_edgeCycleCount`,
  `SimpleGraph.IsBiconnected.card_edgeFinset_add_one_le_of_forall_edgeCycleCount_le`,
  `SimpleGraph.IsBiconnected.card_edgeFinset_le_of_forall_edgeCycleCount_le`: extension to all
  biconnected finite graphs and uniform edge-multiplicity corollaries.
- `SimpleGraph.isVertexConnected_two_cycleGraph_add_three`,
  `SimpleGraph.edgeCycleCount_cycleGraph_add_three`,
  `SimpleGraph.edgeCycleCount_cycleGraph_four`,
  `SimpleGraph.edgeCycleCount_completeGraph_fin_four`,
  `SimpleGraph.exists_bridgeless_not_card_edgeFinset_le_add_edgeCycleCount`: concrete witnesses on
  cycle graphs $C_{n+3}$ and $C_4$ (exact equality), $K_4$, and a connected bridgeless
  non-biconnected bowtie graph showing sharpness of the biconnectedness hypothesis.

## Source correspondence

- Classical open-ear background: H. Whitney, *Congruent graphs and the connectivity of graphs*,
  Amer. J. Math. 54 (1932), 150–168; R. Diestel, *Graph Theory*, 5th ed., Springer, 2017,
  Section 3.1.

## References

* Yuanqiu Huang, Licheng Zhang, *On the maximum number of edges of k-cacti*, arXiv:2606.06298
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Edge cycle multiplicity and isomorphism invariance -/

section EdgeCycleCount

/-- Number of unoriented simple cycles of a finite simple graph $G$ that contain the edge $e$. -/
noncomputable def edgeCycleCount {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : ℕ := by
  classical
  exact (G.allSimpleCycles.filter fun γ ↦ e ∈ γ.edges).card

/-- Definitional expansion of `SimpleGraph.edgeCycleCount` as the cardinality of the filtered
finite set of unoriented simple cycles containing `e`. -/
lemma edgeCycleCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    [DecidablePred fun γ : SimpleCycle G ↦ e ∈ γ.edges] :
    G.edgeCycleCount e = (G.allSimpleCycles.filter fun γ ↦ e ∈ γ.edges).card := by
  dsimp only [edgeCycleCount]
  congr 1
  exact Finset.filter_congr_decidable G.allSimpleCycles (fun γ ↦ e ∈ γ.edges) _

/-- Any pair in `Sym2 V` not belonging to `G.edgeSet` lies in zero simple cycles of `G`. -/
@[simp]
lemma edgeCycleCount_eq_zero_of_notMem_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∉ G.edgeSet) :
    G.edgeCycleCount e = 0 := by
  classical
  rw [edgeCycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro γ _ heγ
  exact he (γ.edges_subset_edgeSet heγ)

/-- In an acyclic finite simple graph, every pair in `Sym2 V` has edge cycle count `0`. -/
@[simp]
lemma IsAcyclic.edgeCycleCount_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (e : Sym2 V) :
    G.edgeCycleCount e = 0 := by
  classical
  rw [edgeCycleCount_def, hG.allSimpleCycles_eq_empty, Finset.filter_empty, Finset.card_empty]

private def mapSimpleCycle {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (γ : SimpleCycle G) : SimpleCycle H :=
  ⟨γ.edges.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩, by
    obtain ⟨u, c, hc, hm⟩ := γ.isSimpleCycleEdgeSet
    refine ⟨f u, c.map f.toHom, hc.map f.injective, fun e' ↦ ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ ⟨a, (hm a).mp ha, hfa⟩,
      fun ⟨a, ha, hfa⟩ ↦ ⟨a, (hm a).mpr ha, hfa⟩⟩⟩

/-- Equivalence between the unoriented simple cycles of isomorphic graphs `G` and `H`. -/
def Iso.simpleCycleEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : SimpleCycle G ≃ SimpleCycle H where
  toFun := mapSimpleCycle f
  invFun := mapSimpleCycle f.symm
  left_inv γ := by
    ext e
    simp only [mapSimpleCycle, SimpleCycle.edges_mk, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using ha
    · intro he
      exact ⟨e.map f, ⟨e, he, rfl⟩, by simp [Sym2.map_map]⟩
  right_inv γ := by
    ext e
    simp only [mapSimpleCycle, SimpleCycle.edges_mk, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using ha
    · intro he
      exact ⟨e.map f.symm, ⟨e, he, rfl⟩, by simp [Sym2.map_map]⟩

/-- The edge set of `f.simpleCycleEquiv γ` is the image of `γ.edges` under `Sym2.map f`. -/
@[simp]
lemma Iso.edges_simpleCycleEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (γ : SimpleCycle G) :
    (f.simpleCycleEquiv γ).edges =
      γ.edges.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩ := by
  rfl

/-- A mapped pair `e.map f` belongs to `(f.simpleCycleEquiv γ).edges` iff `e ∈ γ.edges`. -/
lemma Iso.mem_edges_simpleCycleEquiv_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (γ : SimpleCycle G) (e : Sym2 V) :
    e.map f ∈ (f.simpleCycleEquiv γ).edges ↔ e ∈ γ.edges := by
  rw [Iso.edges_simpleCycleEquiv, Finset.mem_map]
  refine ⟨?_, fun he ↦ ⟨e, he, rfl⟩⟩
  rintro ⟨a, ha, hfa⟩
  exact Sym2.map.injective f.injective hfa ▸ ha

/-- Graph isomorphisms preserve the length of every unoriented simple cycle. -/
@[simp]
lemma Iso.length_simpleCycleEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (γ : SimpleCycle G) :
    (f.simpleCycleEquiv γ).length = γ.length := by
  rw [SimpleCycle.length_def, SimpleCycle.length_def, Iso.edges_simpleCycleEquiv, Finset.card_map]

/-- Isomorphic finite simple graphs have the same total number of unoriented simple cycles. -/
theorem Iso.card_allSimpleCycles {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.allSimpleCycles.card = G.allSimpleCycles.card := by
  refine Finset.card_bij (fun γ _ ↦ f.symm.simpleCycleEquiv γ)
    (fun γ _ ↦ mem_allSimpleCycles G _)
    (fun γ₁ _ γ₂ _ h ↦ f.symm.simpleCycleEquiv.injective h) ?_
  intro γ _
  refine ⟨f.simpleCycleEquiv γ, mem_allSimpleCycles H _, ?_⟩
  ext x
  simp [Sym2.map_map]

/-- Graph isomorphisms preserve edge cycle multiplicities. -/
theorem Iso.edgeCycleCount_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (e : Sym2 V) :
    H.edgeCycleCount (e.map f) = G.edgeCycleCount e := by
  classical
  rw [edgeCycleCount_def, edgeCycleCount_def]
  refine Finset.card_bij (fun γ _ ↦ f.symm.simpleCycleEquiv γ) ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, mem_allSimpleCycles, true_and] at hγ ⊢
    have hmap : e = (e.map f).map f.symm := by simp [Sym2.map_map]
    rw [hmap, Iso.mem_edges_simpleCycleEquiv_iff]
    exact hγ
  · intro γ₁ _ γ₂ _ h
    exact f.symm.simpleCycleEquiv.injective h
  · intro γ hγ
    simp only [Finset.mem_filter, mem_allSimpleCycles, true_and] at hγ
    refine ⟨f.simpleCycleEquiv γ, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_allSimpleCycles, true_and,
        Iso.mem_edges_simpleCycleEquiv_iff]
      exact hγ
    · ext x
      simp [Sym2.map_map]

end EdgeCycleCount

/-! ### Routing paths through a prescribed edge in `2`-vertex-connected graphs -/

section RoutingThroughEdge

private lemma exists_cons_of_isCycle_mem_first_or_reverse {V : Type*} {K : SimpleGraph V}
    {u v : V} {c : K.Walk u u} (hc : c.IsCycle) (huv : u ≠ v) (hmem : s(u, v) ∈ c.edges) :
    ∃ (h : K.Adj u v) (q : K.Walk v u),
      (Walk.cons h q = c ∨ Walk.cons h q = c.reverse) ∧ q.IsPath ∧ s(u, v) ∉ q.edges := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w₁ _ h₁ r₁ =>
    rcases (Walk.cons_isCycle_iff r₁ h₁).mp hc with ⟨hr₁, hnot₁⟩
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem_r₁
    · have hvw : v = w₁ :=
        (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ (huv h.2.symm).elim)
      subst hvw
      exact ⟨h₁, r₁, Or.inl rfl, hr₁, hnot₁⟩
    · have hnn : ¬ r₁.Nil := Walk.not_nil_of_isCycle_cons hc
      have hmem_rev : s(u, v) ∈ r₁.reverse.edges := by
        rwa [Walk.edges_reverse, List.mem_reverse]
      have hsnd : v = r₁.reverse.snd := hr₁.reverse.eq_snd_of_mem_edges hmem_rev
      cases hrr : r₁.reverse with
      | nil =>
        exfalso
        apply hnn
        rw [← Walk.length_eq_zero_iff, ← Walk.length_reverse, hrr]
        rfl
      | @cons _ w₂ _ h₂ q₂ =>
        have hvw₂ : v = w₂ := by simpa [hrr] using hsnd
        subst hvw₂
        have hcrev : (Walk.cons h₁ r₁).reverse = Walk.cons h₂ (q₂.concat h₁.symm) := by
          rw [Walk.reverse_cons, hrr, Walk.cons_append, ← Walk.concat_eq_append]
        have hc' : (Walk.cons h₂ (q₂.concat h₁.symm)).IsCycle := hcrev ▸ hc.reverse
        rcases (Walk.cons_isCycle_iff (q₂.concat h₁.symm) h₂).mp hc' with ⟨hq', hnot'⟩
        exact ⟨h₂, q₂.concat h₁.symm, Or.inr hcrev.symm, hq', hnot'⟩

/-- In a finite `2`-vertex-connected simple graph, for any two distinct vertices `u ≠ v` and any
edge `e ∈ G.edgeSet`, there exists a simple path from `v` to `u` traversing `e`. -/
theorem IsVertexConnected.exists_isPath_mem_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {u v : V} (huv : u ≠ v) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ q : G.Walk v u, q.IsPath ∧ e ∈ q.edges := by
  classical
  by_cases he_uv : e = s(u, v)
  · subst he_uv
    have hadj : G.Adj v u := (G.mem_edgeSet.mp he).symm
    refine ⟨hadj.toWalk, Walk.IsPath.cons .nil (by simp [huv.symm]), ?_⟩
    simp [Sym2.eq_swap]
  · let K : SimpleGraph V := G ⊔ SimpleGraph.edge u v
    have hGK : G ≤ K := le_sup_left
    have hK : K.IsVertexConnected 2 := hG.mono hGK
    have hadjK : K.Adj u v :=
      Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    have hsuv_K : s(u, v) ∈ K.edgeSet := K.mem_edgeSet.mpr hadjK
    have he_K : e ∈ K.edgeSet := edgeSet_mono hGK he
    obtain ⟨c, hc, hsuv_c, he_c⟩ :=
      hK.exists_isCycle_mem_edges_mem_edges hsuv_K he_K (Sym2.mem_mk_left u v)
    obtain ⟨h_uv, qK, hcq, hqK, hnot_uv⟩ :=
      exists_cons_of_isCycle_mem_first_or_reverse hc huv hsuv_c
    have he_cons : e ∈ (Walk.cons h_uv qK).edges := by
      rcases hcq with hcq | hcq
      · rwa [hcq]
      · rw [hcq, Walk.edges_reverse, List.mem_reverse]
        exact he_c
    have he_qK : e ∈ qK.edges := by
      simp only [Walk.edges_cons, List.mem_cons] at he_cons
      exact he_cons.resolve_left he_uv
    have hqG_edges : ∀ x ∈ qK.edges, x ∈ G.edgeSet := by
      intro x hx
      have hxK : x ∈ K.edgeSet := qK.edges_subset_edgeSet hx
      have hx_ne : x ≠ s(u, v) := fun h ↦ hnot_uv (h ▸ hx)
      induction x using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at hxK ⊢
        rcases hxK with hG_ab | hedge_ab
        · exact hG_ab
        · exfalso
          rcases ((SimpleGraph.edge_adj u v a b).mp hedge_ab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx_ne rfl
          · exact hx_ne Sym2.eq_swap
    exact ⟨qK.transfer G hqG_edges, hqK.transfer hqG_edges, by simp [he_qK]⟩

end RoutingThroughEdge

/-! ### Open ear induction and edge-cycle lower bounds -/

section OpenEarBounds

private lemma ncard_verts_eq_ncard_edgeSet_of_isCycle {V : Type*}
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.toSubgraph.edgeSet.ncard = c.toSubgraph.verts.ncard := by
  classical
  have hnn : c ≠ Walk.nil := hc.ne_nil
  have hsupp_eq : {w : V | w ∈ c.support} = (c.support.tail.toFinset : Set V) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    cases c with
    | nil => exact (hnn rfl).elim
    | @cons _ z _ _ q =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun hw ↦ hw ▸ q.end_mem_support) id, Or.inr⟩
  have hverts : c.toSubgraph.verts.ncard = c.length := by
    rw [c.verts_toSubgraph, hsupp_eq, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support]
    omega
  have hedges_eq : c.toSubgraph.edgeSet = (c.edges.toFinset : Set (Sym2 V)) := by
    ext x
    simp
  have hedges : c.toSubgraph.edgeSet.ncard = c.length := by
    rw [hedges_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.isTrail.edges_nodup,
      c.length_edges]
  exact hedges.trans hverts.symm

private lemma ncard_verts_adjoin_open {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v)
    (hint : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ H.verts)
    (hedge : ∀ x ∈ p.edges, x ∉ H.edgeSet) :
    (Ear.«open» p hp hu hv huv hint hedge).adjoin.verts.ncard =
      H.verts.ncard + (p.length - 1) ∧ 1 ≤ p.length := by
  classical
  obtain ⟨I, hsupp, hInodup, hIne, -⟩ := hp.exists_support_eq_cons_append huv
  have hlen : I.length + 1 = p.length := by
    have h1 := congr_arg List.length hsupp
    rw [p.length_support, List.length_cons, List.length_append, List.length_singleton] at h1
    omega
  have hunion : (Ear.«open» p hp hu hv huv hint hedge).adjoin.verts =
      H.verts ∪ (I.toFinset : Set V) := by
    rw [Ear.verts_adjoin, Ear.toSubgraph_open, p.verts_toSubgraph]
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, hsupp, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro (hwH | rfl | hwI | rfl)
      · exact Or.inl hwH
      · exact Or.inl hu
      · exact Or.inr hwI
      · exact Or.inl hv
    · rintro (hwH | hwI)
      · exact Or.inl hwH
      · exact Or.inr (Or.inr (Or.inl hwI))
  have hdisj : Disjoint H.verts (I.toFinset : Set V) := by
    rw [Set.disjoint_left]
    intro w hwH hwI
    rw [Finset.mem_coe, List.mem_toFinset] at hwI
    have hw_supp : w ∈ p.support := by
      rw [hsupp]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hwI)
    exact hint w hw_supp (hIne w hwI).1 (hIne w hwI).2 hwH
  refine ⟨?_, by omega⟩
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hInodup]
  omega

private lemma ncard_edgeSet_adjoin_open {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v)
    (hint : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ H.verts)
    (hedge : ∀ x ∈ p.edges, x ∉ H.edgeSet) :
    (Ear.«open» p hp hu hv huv hint hedge).adjoin.edgeSet.ncard =
      H.edgeSet.ncard + p.length := by
  classical
  let ear : G.Ear H := Ear.«open» p hp hu hv huv hint hedge
  have hdisj : Disjoint H.edgeSet p.toSubgraph.edgeSet := by
    simpa [ear, Ear.toSubgraph_open] using ear.disjoint_edgeSet
  have hp_eq : p.toSubgraph.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
    ext x
    simp
  rw [ear.edgeSet_adjoin, Ear.toSubgraph_open,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hp_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    p.length_edges]

private lemma card_cycles_lt_adjoin_open {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} (hH : H.coe.IsVertexConnected 2) {e : Sym2 V} (he : e ∈ H.edgeSet)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v)
    (hint : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ H.verts)
    (hedge : ∀ x ∈ p.edges, x ∉ H.edgeSet)
    [DecidablePred fun γ : SimpleCycle G ↦ e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ H.edgeSet]
    [DecidablePred fun γ : SimpleCycle G ↦
      e ∈ γ.edges ∧
        (γ.edges : Set (Sym2 V)) ⊆ (Ear.«open» p hp hu hv huv hint hedge).adjoin.edgeSet] :
    (G.allSimpleCycles.filter fun γ ↦
        e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ H.edgeSet).card + 1 ≤
      (G.allSimpleCycles.filter fun γ ↦
        e ∈ γ.edges ∧
          (γ.edges : Set (Sym2 V)) ⊆
            (Ear.«open» p hp hu hv huv hint hedge).adjoin.edgeSet).card := by
  let ear : G.Ear H := Ear.«open» p hp hu hv huv hint hedge
  have huv' : (⟨u, hu⟩ : H.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
  have hex_e' : ∃ e' : Sym2 H.verts, e' ∈ H.coe.edgeSet ∧ e'.map Subtype.val = e := by
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : H.Adj a b := Subgraph.mem_edgeSet.mp he
      refine ⟨s(⟨a, H.edge_vert hadj⟩, ⟨b, H.edge_vert hadj.symm⟩), ?_, rfl⟩
      exact H.coe.mem_edgeSet.mpr ((H.coe_adj _ _).mpr hadj)
  obtain ⟨e', he', he'_map⟩ := hex_e'
  obtain ⟨q, hq, he'q⟩ := hH.exists_isPath_mem_edges huv' he'
  have hex_qG : ∃ qG : G.Walk v u, qG.IsPath ∧ e ∈ qG.edges ∧
      (∀ w ∈ qG.support, w ∈ H.verts) ∧ (∀ x ∈ qG.edges, x ∈ H.edgeSet) := by
    refine ⟨(q.map H.hom).copy (Subgraph.hom_apply H _) (Subgraph.hom_apply H _), ?_, ?_, ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact hq.map Subtype.val_injective
    · rw [Walk.edges_copy, ← he'_map, Walk.edges_map]
      exact List.mem_map_of_mem he'q
    · intro w hw
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
      obtain ⟨z, _, rfl⟩ := hw
      exact z.property
    · intro x hx
      rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy_edge : y ∈ H.coe.edgeSet := q.edges_subset_edgeSet hy
      induction y using Sym2.ind with
      | _ a b =>
        exact Subgraph.mem_edgeSet.mpr ((H.coe_adj a b).mp (H.coe.mem_edgeSet.mp hy_edge))
  obtain ⟨qG, hqG_path, he_qG, hqG_verts, hqG_edges⟩ := hex_qG
  have hpq : p.InternallyDisjoint qG.reverse := by
    rw [Walk.internallyDisjoint_def]
    intro w hwp hwq
    rw [Walk.support_reverse, List.mem_reverse] at hwq
    have hwH : w ∈ H.verts := hqG_verts w hwq
    by_contra! hne
    exact hint w hwp hne.1 hne.2 hwH
  have hp_ne_nil : ¬ p.Nil := Walk.not_nil_of_ne huv
  have hex_ep : ∃ ep, ep ∈ p.edges := by
    cases p with
    | nil => exact (hp_ne_nil Walk.Nil.nil).elim
    | cons h _ => exact ⟨_, List.Mem.head _⟩
  obtain ⟨ep, hep⟩ := hex_ep
  have hpq_ne : p ≠ qG.reverse := by
    intro heq
    have hep_q : ep ∈ qG.edges := by
      have : ep ∈ qG.reverse.edges := heq ▸ hep
      rwa [Walk.edges_reverse, List.mem_reverse] at this
    exact hedge ep hep (hqG_edges ep hep_q)
  have hc : (p.append qG).IsCycle := by
    have hcyc := hpq.isCycle_append_reverse hp hqG_path.reverse hpq_ne
    rwa [Walk.reverse_reverse] at hcyc
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
    ⟨SimpleCycle.ofWalk (p.append qG) hc, ?_, ?_⟩)
  · intro γ hγ
    simp only [Finset.mem_filter, mem_allSimpleCycles, true_and] at hγ ⊢
    exact ⟨hγ.1, hγ.2.trans (Subgraph.edgeSet_mono ear.le_adjoin)⟩
  · simp only [Finset.mem_filter, mem_allSimpleCycles, true_and]
    refine ⟨?_, ?_⟩
    · rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append]
      exact Or.inr he_qG
    · intro x hx
      rw [Finset.mem_coe, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append,
        List.mem_append] at hx
      rw [ear.edgeSet_adjoin, Ear.toSubgraph_open]
      rcases hx with hxp | hxq
      · exact Or.inr ((Walk.mem_edges_toSubgraph p).mpr hxp)
      · exact Or.inl (hqG_edges x hxq)
  · simp only [Finset.mem_filter, mem_allSimpleCycles, true_and, not_and]
    intro _ hsub
    have hep_mem : ep ∈ ((SimpleCycle.ofWalk (p.append qG) hc).edges : Set (Sym2 V)) := by
      rw [Finset.mem_coe, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append]
      exact Or.inl hep
    exact hedge ep hep (hsub hep_mem)

/-- **Open-ear edge-cycle lower bound (`Set.ncard` form)**: in a finite `2`-vertex-connected simple
graph `G`, every edge `e ∈ G.edgeSet` satisfies
`G.edgeSet.ncard + 1 ≤ Fintype.card V + G.edgeCycleCount e`. -/
theorem IsVertexConnected.ncard_edgeSet_le_add_edgeCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 2) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeSet.ncard + 1 ≤ Fintype.card V + G.edgeCycleCount e := by
  classical
  obtain ⟨d, hd, he₀⟩ := hG.exists_isOpen_earDecomposition_mem_edgeSet_initial he
  have htop : (⊤ : G.Subgraph).edgeSet.ncard + 1 ≤
      (⊤ : G.Subgraph).verts.ncard +
        (G.allSimpleCycles.filter fun γ ↦
          e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ (⊤ : G.Subgraph).edgeSet).card := by
    refine d.final_induction
      (P := fun K ↦ K.edgeSet.ncard + 1 ≤ K.verts.ncard +
        (G.allSimpleCycles.filter fun γ ↦
          e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ K.edgeSet).card) ?_ ?_
    · have hbase : ∀ {H₀ : G.Subgraph} (s : G.EarStart H₀), s.IsCycle → e ∈ H₀.edgeSet →
          H₀.edgeSet.ncard + 1 ≤ H₀.verts.ncard +
            (G.allSimpleCycles.filter fun γ ↦
              e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ H₀.edgeSet).card := by
        intro H₀ s hs heH₀
        cases s with
        | vertex v => exact ((EarStart.isCycle_vertex v).mp hs).elim
        | @cycle u c hc =>
          have hncard := ncard_verts_eq_ncard_edgeSet_of_isCycle hc
          have hmem : SimpleCycle.ofWalk c hc ∈ G.allSimpleCycles.filter fun γ ↦
              e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ c.toSubgraph.edgeSet := by
            simp only [Finset.mem_filter, mem_allSimpleCycles, true_and]
            refine ⟨(Walk.mem_edges_toSubgraph c).mp heH₀, fun x hx ↦ ?_⟩
            exact (Walk.mem_edges_toSubgraph c).mpr hx
          have hpos : 1 ≤ (G.allSimpleCycles.filter fun γ ↦
              e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ c.toSubgraph.edgeSet).card :=
            Finset.one_le_card.mpr ⟨SimpleCycle.ofWalk c hc, hmem⟩
          omega
      rw [← d.subgraphAfter_zero] at he₀ ⊢
      exact hbase d.start hd.start_isCycle he₀
    · intro i ih
      have hHi : (d.subgraphAfter i.castSucc).coe.IsVertexConnected 2 :=
        hd.isVertexConnected_two_subgraphAfter i.castSucc
      have he_i : e ∈ (d.subgraphAfter i.castSucc).edgeSet :=
        Subgraph.edgeSet_mono (d.initial_le_subgraphAfter i.castSucc) he₀
      have hkind : (d.earAt i).kind = .«open» := hd.earAt_kind_eq_open i
      rcases hear : d.earAt i with @⟨u, v, p, hp, hu, hv, huv, hint, hedge⟩ | _
      · obtain ⟨hverts, hplen⟩ := ncard_verts_adjoin_open p hp hu hv huv hint hedge
        have hedges := ncard_edgeSet_adjoin_open p hp hu hv huv hint hedge
        have hcyc := card_cycles_lt_adjoin_open hHi he_i p hp hu hv huv hint hedge
        omega
      · rw [hear, Ear.kind_closed] at hkind
        exact EarKind.noConfusion hkind
  rw [Subgraph.edgeSet_top, Subgraph.verts_top, Set.ncard_univ,
    Nat.card_eq_fintype_card] at htop
  have hfilter : (G.allSimpleCycles.filter fun γ ↦
        e ∈ γ.edges ∧ (γ.edges : Set (Sym2 V)) ⊆ G.edgeSet) =
      (G.allSimpleCycles.filter fun γ ↦ e ∈ γ.edges) :=
    Finset.filter_congr fun γ _ ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hx ↦ γ.edges_subset_edgeSet hx⟩⟩
  rw [hfilter, ← edgeCycleCount_def] at htop
  exact htop

/-- **Open-ear edge-cycle lower bound**: in a finite `2`-vertex-connected simple graph `G`, every
edge `e ∈ G.edgeSet` satisfies `G.edgeFinset.card + 1 ≤ Fintype.card V + G.edgeCycleCount e`. -/
theorem IsVertexConnected.card_edgeFinset_le_add_edgeCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsVertexConnected 2)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeFinset.card + 1 ≤ Fintype.card V + G.edgeCycleCount e := by
  have h := hG.ncard_edgeSet_le_add_edgeCycleCount he
  rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at h

/-- **Biconnected edge-cycle lower bound (`Set.ncard` form)**: in a finite biconnected simple
graph `G`, every edge `e ∈ G.edgeSet` satisfies
`G.edgeSet.ncard + 1 ≤ Fintype.card V + G.edgeCycleCount e`. -/
theorem IsBiconnected.ncard_edgeSet_le_add_edgeCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBiconnected) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeSet.ncard + 1 ≤ Fintype.card V + G.edgeCycleCount e := by
  classical
  by_cases h3 : 3 ≤ Fintype.card V
  · have h3E : (3 : ℕ∞) ≤ ENat.card V := by
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast h3
    have hG2 : G.IsVertexConnected 2 := isVertexConnected_two_iff_isBiconnected.mpr ⟨h3E, hG⟩
    exact hG2.ncard_edgeSet_le_add_edgeCycleCount he
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he)
      have h2 : 2 ≤ Fintype.card V :=
        Finset.one_lt_card.mpr ⟨a, Finset.mem_univ a, b, Finset.mem_univ b, hab⟩
      have hcardV : Fintype.card V = 2 := by omega
      have huniv : (Finset.univ : Finset V) = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, hcardV, Finset.card_pair hab]
      have hsub : G.edgeSet ⊆ ({s(a, b)} : Set (Sym2 V)) := by
        intro x hx
        induction x using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp hx)
          have hu : u = a ∨ u = b := by
            simpa [huniv] using (Finset.mem_univ u)
          have hv : v = a ∨ v = b := by
            simpa [huniv] using (Finset.mem_univ v)
          simp only [Set.mem_singleton_iff]
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv rfl).elim
      have hle1 : G.edgeSet.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
      omega

/-- **Biconnected edge-cycle lower bound**: in a finite biconnected simple graph `G`, every edge
`e ∈ G.edgeSet` satisfies `G.edgeFinset.card + 1 ≤ Fintype.card V + G.edgeCycleCount e`. -/
theorem IsBiconnected.card_edgeFinset_le_add_edgeCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsBiconnected)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeFinset.card + 1 ≤ Fintype.card V + G.edgeCycleCount e := by
  have h := hG.ncard_edgeSet_le_add_edgeCycleCount he
  rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at h

/-- Subtraction-free uniform edge-cycle multiplicity bound for biconnected finite simple graphs:
if every edge of `G` belongs to at most `k` simple cycles, then
`G.edgeFinset.card + 1 ≤ Fintype.card V + k`. -/
theorem IsBiconnected.card_edgeFinset_add_one_le_of_forall_edgeCycleCount_le {V : Type*}
    [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsBiconnected) {k : ℕ}
    (hk : ∀ e ∈ G.edgeSet, G.edgeCycleCount e ≤ k) :
    G.edgeFinset.card + 1 ≤ Fintype.card V + k := by
  by_cases hne : G.edgeFinset.Nonempty
  · obtain ⟨e, heF⟩ := hne
    have he : e ∈ G.edgeSet := G.mem_edgeFinset.mp heF
    have h1 := hG.card_edgeFinset_le_add_edgeCycleCount he
    have h2 := hk e he
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hpos : 0 < Fintype.card V := @Fintype.card_pos V _ hG.connected.nonempty
    rw [hne, Finset.card_empty]
    omega

/-- Uniform edge-cycle multiplicity bound for biconnected finite simple graphs: if every edge of
`G` belongs to at most `k` simple cycles, then `G.edgeFinset.card ≤ Fintype.card V + k - 1`. -/
theorem IsBiconnected.card_edgeFinset_le_of_forall_edgeCycleCount_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsBiconnected) {k : ℕ}
    (hk : ∀ e ∈ G.edgeSet, G.edgeCycleCount e ≤ k) :
    G.edgeFinset.card ≤ Fintype.card V + k - 1 := by
  have h := hG.card_edgeFinset_add_one_le_of_forall_edgeCycleCount_le hk
  omega

end OpenEarBounds

/-! ### Concrete witnesses and sharpness -/

section ConcreteWitnesses

/-- Every cycle graph `cycleGraph (n + 3)` on at least `3` vertices is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph_add_three (n : ℕ) :
    (cycleGraph (n + 3)).IsVertexConnected 2 := by
  have hcard : 3 ≤ Nat.card (Fin (n + 3)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  rw [isVertexConnected_two_iff_forall_exists_isCycle_mem_support hcard]
  intro u v _
  have hu := cycleGraph.mem_support_cycle (n := n) u
  have hv := cycleGraph.mem_support_cycle (n := n) v
  exact ⟨(cycleGraph.cycle n).rotate u hu, cycleGraph.isCycle_cycle.rotate hu,
    ((cycleGraph.cycle n).mem_support_rotate_iff u hu).mpr hv⟩

/-- Every cycle graph `cycleGraph (n + 3)` on at least `3` vertices is biconnected. -/
theorem isBiconnected_cycleGraph_add_three (n : ℕ) :
    (cycleGraph (n + 3)).IsBiconnected :=
  (isVertexConnected_two_cycleGraph_add_three n).isBiconnected

/-- The cycle graph `cycleGraph (n + 3)` has `n + 3` edges. -/
theorem card_edgeFinset_cycleGraph_add_three (n : ℕ) :
    (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  have hdeg := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  have hsum : (∑ v : Fin (n + 3), (cycleGraph (n + 3)).degree v) = 2 * (n + 3) := by
    simp [cycleGraph_degree_three_le]
    omega
  omega

/-- Every edge of `cycleGraph (n + 3)` belongs to a unique unoriented simple cycle, attaining
equality in `IsVertexConnected.card_edgeFinset_le_add_edgeCycleCount`. -/
theorem edgeCycleCount_cycleGraph_add_three (n : ℕ) {e : Sym2 (Fin (n + 3))}
    (he : e ∈ (cycleGraph (n + 3)).edgeSet) :
    (cycleGraph (n + 3)).edgeCycleCount e = 1 := by
  let γ₀ : SimpleCycle (cycleGraph (n + 3)) :=
    SimpleCycle.ofWalk (cycleGraph.cycle n) cycleGraph.isCycle_cycle
  have hγ₀_sub : γ₀.edges ⊆ (cycleGraph (n + 3)).edgeFinset := by
    intro x hx
    exact (cycleGraph (n + 3)).mem_edgeFinset.mpr (γ₀.edges_subset_edgeSet hx)
  have hγ₀_edges : γ₀.edges = (cycleGraph (n + 3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le hγ₀_sub
    rw [card_edgeFinset_cycleGraph_add_three, ← SimpleCycle.length_def]
    simp [γ₀]
  have hall : ∀ γ : SimpleCycle (cycleGraph (n + 3)), γ = γ₀ := by
    intro γ
    ext x
    rw [hγ₀_edges]
    refine ⟨fun hx ↦ (cycleGraph (n + 3)).mem_edgeFinset.mpr (γ.edges_subset_edgeSet hx), ?_⟩
    intro hxF
    have hne : γ.edges.Nonempty := Finset.card_pos.mp (by
      have h3 := γ.three_le_length
      rw [SimpleCycle.length_def] at h3
      omega)
    obtain ⟨e₁, he₁⟩ := hne
    have hex_v₀ : ∃ v₀ : Fin (n + 3), v₀ ∈ e₁ := by
      induction e₁ using Sym2.ind with
      | _ a _ => exact ⟨a, Sym2.mem_mk_left _ _⟩
    obtain ⟨v₀, hv₀⟩ := hex_v₀
    have hinc_full : ∀ v : Fin (n + 3), (∃ f ∈ γ.edges, v ∈ f) →
        ∀ w : Fin (n + 3), (cycleGraph (n + 3)).Adj v w → s(v, w) ∈ γ.edges := by
      intro v hv w hvw
      have hsub_v : (γ.edges.filter fun f ↦ v ∈ f) ⊆ {s(v, v - 1), s(v, v + 1)} := by
        intro f hf
        rw [Finset.mem_filter] at hf
        have hf_edge : f ∈ (cycleGraph (n + 3)).edgeSet := γ.edges_subset_edgeSet hf.1
        obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hf.2
        have hvz : z ∈ (cycleGraph (n + 3)).neighborSet v := by
          rwa [mem_neighborSet, ← mem_edgeSet]
        rw [cycleGraph_neighborSet] at hvz
        rcases hvz with rfl | rfl <;> simp
      have hcard2 : (γ.edges.filter fun f ↦ v ∈ f).card = 2 :=
        γ.card_edges_incident_of_mem hv
      have hpair_le : ({s(v, v - 1), s(v, v + 1)} : Finset (Sym2 (Fin (n + 3)))).card ≤ 2 :=
        Finset.card_insert_le _ _
      have heq_v : (γ.edges.filter fun f ↦ v ∈ f) = {s(v, v - 1), s(v, v + 1)} :=
        Finset.eq_of_subset_of_card_le hsub_v (by omega)
      have hw_nb : w ∈ (cycleGraph (n + 3)).neighborSet v := hvw
      rw [cycleGraph_neighborSet] at hw_nb
      have hmem_pair : s(v, w) ∈ ({s(v, v - 1), s(v, v + 1)} : Finset (Sym2 (Fin (n + 3)))) := by
        rcases hw_nb with rfl | rfl <;> simp
      rw [← heq_v, Finset.mem_filter] at hmem_pair
      exact hmem_pair.1
    have hreach_walk : ∀ {a b : Fin (n + 3)},
        (cycleGraph (n + 3)).Walk a b → (∃ f ∈ γ.edges, a ∈ f) → ∃ f ∈ γ.edges, b ∈ f := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a w _ haw _ ih =>
        intro ha
        exact ih ⟨s(a, w), hinc_full a ha w haw, Sym2.mem_mk_right a w⟩
    have hreach_all : ∀ u : Fin (n + 3), ∃ f ∈ γ.edges, u ∈ f := by
      intro u
      obtain ⟨p⟩ := preconnected_cycleGraph v₀ u
      exact hreach_walk p ⟨e₁, he₁, hv₀⟩
    induction x using Sym2.ind with
    | _ a b =>
      have hab : (cycleGraph (n + 3)).Adj a b :=
        (cycleGraph (n + 3)).mem_edgeSet.mp ((cycleGraph (n + 3)).mem_edgeFinset.mp hxF)
      exact hinc_full a (hreach_all a) b hab
  have hfilter : ((cycleGraph (n + 3)).allSimpleCycles.filter fun γ ↦ e ∈ γ.edges) = {γ₀} := by
    ext γ
    simp only [Finset.mem_filter, mem_allSimpleCycles, true_and, Finset.mem_singleton]
    refine ⟨fun _ ↦ hall γ, fun h ↦ ?_⟩
    rw [h, hγ₀_edges, mem_edgeFinset]
    exact he
  rw [edgeCycleCount_def, hfilter, Finset.card_singleton]

/-- `cycleGraph 4` is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph_four : (cycleGraph 4).IsVertexConnected 2 :=
  isVertexConnected_two_cycleGraph_add_three 1

/-- `cycleGraph 4` is biconnected. -/
theorem isBiconnected_cycleGraph_four : (cycleGraph 4).IsBiconnected :=
  isBiconnected_cycleGraph_add_three 1

/-- Every edge of `cycleGraph 4` lies in exactly `1` simple cycle. -/
theorem edgeCycleCount_cycleGraph_four {e : Sym2 (Fin 4)} (he : e ∈ (cycleGraph 4).edgeSet) :
    (cycleGraph 4).edgeCycleCount e = 1 :=
  edgeCycleCount_cycleGraph_add_three 1 he

/-- `completeGraph (Fin 4)` is `2`-vertex-connected. -/
theorem isVertexConnected_two_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsVertexConnected 2 := by
  change (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2
  rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  decide

/-- `completeGraph (Fin 4)` is biconnected. -/
theorem isBiconnected_completeGraph_fin_four : (completeGraph (Fin 4)).IsBiconnected :=
  isVertexConnected_two_completeGraph_fin_four.isBiconnected

private def k4Cycle012 : SimpleCycle (completeGraph (Fin 4)) :=
  SimpleCycle.ofWalk
    (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 0 1)
      (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 1 2)
        (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 2 0) Walk.nil)))
    ((Walk.cons_isCycle_iff _ _).mpr ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩)

private def k4Cycle013 : SimpleCycle (completeGraph (Fin 4)) :=
  SimpleCycle.ofWalk
    (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 0 1)
      (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 1 3)
        (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 3 0) Walk.nil)))
    ((Walk.cons_isCycle_iff _ _).mpr ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩)

private def k4Cycle0123 : SimpleCycle (completeGraph (Fin 4)) :=
  SimpleCycle.ofWalk
    (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 0 1)
      (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 1 2)
        (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 2 3)
          (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 3 0) Walk.nil))))
    ((Walk.cons_isCycle_iff _ _).mpr ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩)

private def k4Cycle0132 : SimpleCycle (completeGraph (Fin 4)) :=
  SimpleCycle.ofWalk
    (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 0 1)
      (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 1 3)
        (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 3 2)
          (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 2 0) Walk.nil))))
    ((Walk.cons_isCycle_iff _ _).mpr ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩)

private lemma k4_path_classification (q : (completeGraph (Fin 4)).Walk 1 0)
    (hq : q.IsPath) (hnot01 : s(0, 1) ∉ q.edges) :
    q.edges.toFinset = {s(1, 2), s(2, 0)} ∨
      q.edges.toFinset = {s(1, 3), s(3, 0)} ∨
      q.edges.toFinset = {s(1, 2), s(2, 3), s(3, 0)} ∨
      q.edges.toFinset = {s(1, 3), s(3, 2), s(2, 0)} := by
  have hnd : q.support.Nodup := hq.support_nodup
  cases q with
  | @cons _ x _ h1x r1 =>
    have hx1 : x ≠ 1 := h1x.ne.symm
    have hx0 : x ≠ 0 := fun h ↦ by
      subst h
      exact hnot01 (by simp [Sym2.eq_swap])
    cases r1 with
    | nil => exact (hx0 rfl).elim
    | @cons _ y _ hxy r2 =>
      have hyx : y ≠ x := hxy.ne.symm
      have hy1 : y ≠ 1 := by
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        exact fun h ↦ hnd.1.2 (h ▸ r2.start_mem_support)
      cases r2 with
      | nil =>
        simp only [Walk.edges_cons, Walk.edges_nil]
        fin_cases x
        · exact (hx0 rfl).elim
        · exact (hx1 rfl).elim
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inl (by decide))
      | @cons _ z _ hyz r3 =>
        have hyz_ne : z ≠ y := hyz.ne.symm
        cases r3 with
        | nil =>
          simp only [Walk.edges_cons, Walk.edges_nil]
          fin_cases x <;> fin_cases y
          all_goals
            try exact (hx0 rfl).elim
            try exact (hx1 rfl).elim
            try exact (hy1 rfl).elim
            try exact (hyx rfl).elim
            try exact (hyz_ne rfl).elim
          · exact Or.inr (Or.inr (Or.inl (by decide)))
          · exact Or.inr (Or.inr (Or.inr (by decide)))
        | @cons _ w _ _ r4 =>
          exfalso
          simp only [Walk.support_cons] at hnd
          have hle := hnd.length_le_card
          have hpos : 1 ≤ r4.support.length := List.length_pos_of_mem r4.end_mem_support
          simp only [List.length_cons, Fintype.card_fin] at hle
          omega

private lemma edgeCycleCount_completeGraph_fin_four_01 :
    (completeGraph (Fin 4)).edgeCycleCount s(0, 1) = 4 := by
  have hset : ((completeGraph (Fin 4)).allSimpleCycles.filter fun γ ↦ s(0, 1) ∈ γ.edges) =
      {k4Cycle012, k4Cycle013, k4Cycle0123, k4Cycle0132} := by
    ext γ
    simp only [Finset.mem_filter, mem_allSimpleCycles, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h01 ↦ ?_, ?_⟩
    · obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      rw [SimpleCycle.mem_edges_ofWalk_iff] at h01
      have h0_supp : (0 : Fin 4) ∈ c.support := c.fst_mem_support_of_mem_edges h01
      let c₀ := c.rotate 0 h0_supp
      have hc₀ : c₀.IsCycle := hc.rotate h0_supp
      have h01_c₀ : s(0, 1) ∈ c₀.edges := (c.rotate_edges 0 h0_supp).mem_iff.mpr h01
      obtain ⟨h_01, q, hcq, hq, hnot01⟩ :=
        exists_cons_of_isCycle_mem_first_or_reverse hc₀ (by decide : (0 : Fin 4) ≠ 1) h01_c₀
      have hc_cons : (Walk.cons h_01 q).IsCycle := by
        rcases hcq with hcq | hcq
        · exact hcq.symm ▸ hc₀
        · exact hcq.symm ▸ hc₀.reverse
      have hc_eq : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk (Walk.cons h_01 q) hc_cons := by
        rw [← SimpleCycle.ofWalk_rotate c hc h0_supp]
        ext x
        simp only [SimpleCycle.mem_edges_ofWalk_iff]
        rcases hcq with hcq | hcq
        · rw [hcq]
        · rw [hcq, Walk.edges_reverse, List.mem_reverse]
      rw [hc_eq]
      have hed : (SimpleCycle.ofWalk (Walk.cons h_01 q) hc_cons).edges =
          insert s(0, 1) q.edges.toFinset := by
        ext x
        simp [SimpleCycle.edges_ofWalk_eq_toFinset]
      rcases k4_path_classification q hq hnot01 with hq1 | hq2 | hq3 | hq4
      · refine Or.inl (SimpleCycle.ext ?_)
        rw [hed, hq1, k4Cycle012, SimpleCycle.edges_ofWalk_eq_toFinset]
        simp only [Walk.edges_cons, Walk.edges_nil]; decide
      · refine Or.inr (Or.inl (SimpleCycle.ext ?_))
        rw [hed, hq2, k4Cycle013, SimpleCycle.edges_ofWalk_eq_toFinset]
        simp only [Walk.edges_cons, Walk.edges_nil]; decide
      · refine Or.inr (Or.inr (Or.inl (SimpleCycle.ext ?_)))
        rw [hed, hq3, k4Cycle0123, SimpleCycle.edges_ofWalk_eq_toFinset]
        simp only [Walk.edges_cons, Walk.edges_nil]; decide
      · refine Or.inr (Or.inr (Or.inr (SimpleCycle.ext ?_)))
        rw [hed, hq4, k4Cycle0132, SimpleCycle.edges_ofWalk_eq_toFinset]
        simp only [Walk.edges_cons, Walk.edges_nil]; decide
    · rintro (rfl | rfl | rfl | rfl) <;>
      · simp only [k4Cycle012, k4Cycle013, k4Cycle0123, k4Cycle0132,
          SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, Walk.edges_nil]
        decide
  have hcard :
      ({k4Cycle012, k4Cycle013, k4Cycle0123, k4Cycle0132} :
        Finset (SimpleCycle (completeGraph (Fin 4)))).card = 4 := by
    have h12 : k4Cycle012 ≠ k4Cycle013 := fun h ↦ by
      have := congrArg SimpleCycle.edges h; revert this
      simp only [k4Cycle012, k4Cycle013, SimpleCycle.edges_ofWalk_eq_toFinset,
        Walk.edges_cons, Walk.edges_nil]; decide
    have h13 : k4Cycle012 ≠ k4Cycle0123 := fun h ↦ by
      have := congrArg SimpleCycle.edges h; revert this
      simp only [k4Cycle012, k4Cycle0123, SimpleCycle.edges_ofWalk_eq_toFinset,
        Walk.edges_cons, Walk.edges_nil]; decide
    have h14 : k4Cycle012 ≠ k4Cycle0132 := fun h ↦ by
      have := congrArg SimpleCycle.edges h; revert this
      simp only [k4Cycle012, k4Cycle0132, SimpleCycle.edges_ofWalk_eq_toFinset,
        Walk.edges_cons, Walk.edges_nil]; decide
    have h23 : k4Cycle013 ≠ k4Cycle0123 := fun h ↦ by
      have := congrArg SimpleCycle.edges h; revert this
      simp only [k4Cycle013, k4Cycle0123, SimpleCycle.edges_ofWalk_eq_toFinset,
        Walk.edges_cons, Walk.edges_nil]; decide
    have h24 : k4Cycle013 ≠ k4Cycle0132 := fun h ↦ by
      have := congrArg SimpleCycle.edges h; revert this
      simp only [k4Cycle013, k4Cycle0132, SimpleCycle.edges_ofWalk_eq_toFinset,
        Walk.edges_cons, Walk.edges_nil]; decide
    have h34 : k4Cycle0123 ≠ k4Cycle0132 := fun h ↦ by
      have := congrArg SimpleCycle.edges h; revert this
      simp only [k4Cycle0123, k4Cycle0132, SimpleCycle.edges_ofWalk_eq_toFinset,
        Walk.edges_cons, Walk.edges_nil]; decide
    simp [h12, h13, h14, h23, h24, h34]
  rw [edgeCycleCount_def, hset, hcard]

/-- Every edge of `completeGraph (Fin 4)` belongs to exactly `4` unoriented simple cycles
(`2` triangles and `2` Hamiltonian `4`-cycles). -/
theorem edgeCycleCount_completeGraph_fin_four {e : Sym2 (Fin 4)}
    (he : e ∈ (completeGraph (Fin 4)).edgeSet) :
    (completeGraph (Fin 4)).edgeCycleCount e = 4 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (completeGraph (Fin 4)).ne_of_adj
      ((completeGraph (Fin 4)).mem_edgeSet.mp he)
    let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
    let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap (τ₁ 1) b
    let σ : Equiv.Perm (Fin 4) := τ₁.trans τ₂
    have hσ0 : σ 0 = a := by
      have ha_ne : τ₁ 1 ≠ a := by
        intro h
        have h1 : τ₁ 1 = τ₁ 0 := by simpa [τ₁] using h
        exact absurd (τ₁.injective h1) (by decide)
      simp [σ, τ₂, Equiv.swap_apply_of_ne_of_ne ha_ne.symm hab, τ₁]
    have hσ1 : σ 1 = b := by simp [σ, τ₂]
    let f : completeGraph (Fin 4) ≃g completeGraph (Fin 4) :=
      { toEquiv := σ
        map_rel_iff' := by
          intro x y
          exact σ.injective.ne_iff }
    have hmap : s((0 : Fin 4), 1).map f = s(a, b) := by
      change s(σ 0, σ 1) = s(a, b)
      rw [hσ0, hσ1]
    rw [← hmap, Iso.edgeCycleCount_map, edgeCycleCount_completeGraph_fin_four_01]

private def bowtieGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (2 ≤ u.val ∧ 2 ≤ v.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun h1 ↦ ⟨h1.2, h1.1⟩) (fun h2 ↦ ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelBowtieAdj : DecidableRel bowtieGraph.Adj :=
  fun u v ↦ by
    dsimp only [bowtieGraph]
    infer_instance

private def bowtieTriLeft : SimpleCycle bowtieGraph :=
  SimpleCycle.ofWalk
    (Walk.cons (by decide : bowtieGraph.Adj 0 1)
      (Walk.cons (by decide : bowtieGraph.Adj 1 2)
        (Walk.cons (by decide : bowtieGraph.Adj 2 0) Walk.nil)))
    ((Walk.cons_isCycle_iff _ _).mpr ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩)

private def bowtieTriRight : SimpleCycle bowtieGraph :=
  SimpleCycle.ofWalk
    (Walk.cons (by decide : bowtieGraph.Adj 2 3)
      (Walk.cons (by decide : bowtieGraph.Adj 3 4)
        (Walk.cons (by decide : bowtieGraph.Adj 4 2) Walk.nil)))
    ((Walk.cons_isCycle_iff _ _).mpr ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩)

private lemma bowtie_adj_lt_two_iff :
    ∀ a b : Fin 5, a ≠ 2 → b ≠ 2 → bowtieGraph.Adj a b → (a.val < 2 ↔ b.val < 2) := by
  decide

private lemma bowtie_walk_lt_two_iff {x y : Fin 5} (p : bowtieGraph.Walk x y)
    (hp : ∀ w ∈ p.support, w ≠ 2) : x.val < 2 ↔ y.val < 2 := by
  induction p with
  | nil => rfl
  | @cons a b _ hab r ih =>
    have ha : a ≠ 2 := hp a (List.Mem.head _)
    have hb : b ≠ 2 := hp b (List.mem_cons_of_mem _ (r.start_mem_support))
    exact (bowtie_adj_lt_two_iff a b ha hb hab).trans
      (ih fun w hw ↦ hp w (List.mem_cons_of_mem _ hw))

private lemma bowtie_path_10_edges (q : bowtieGraph.Walk 1 0)
    (hq : q.IsPath) (hnot01 : s(0, 1) ∉ q.edges) :
    q.edges.toFinset = {s(1, 2), s(2, 0)} := by
  have hnd : q.support.Nodup := hq.support_nodup
  cases q with
  | @cons _ x _ h1x r1 =>
    have hx2 : x = 2 := by
      have hx0 : x ≠ 0 := fun h ↦ by
        subst h
        exact hnot01 (by simp [Sym2.eq_swap])
      have h1x_list : ∀ z : Fin 5, bowtieGraph.Adj 1 z → z = 0 ∨ z = 2 := by decide
      exact (h1x_list x h1x).resolve_left hx0
    subst hx2
    cases r1 with
    | @cons _ y _ h2y r2 =>
      have hy1 : y ≠ 1 := by
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        exact fun h ↦ hnd.1.2 (h ▸ r2.start_mem_support)
      have hy0 : y = 0 := by
        by_contra hy0
        have hy_gt : ¬ y.val < 2 := by
          have h2y_list : ∀ z : Fin 5, bowtieGraph.Adj 2 z → z ≠ 0 → z ≠ 1 → ¬ z.val < 2 := by
            decide
          exact h2y_list y h2y hy0 hy1
        have hr2_no2 : ∀ w ∈ r2.support, w ≠ 2 := by
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          intro w hw rfl
          exact hnd.2.1 hw
        have hlt := (bowtie_walk_lt_two_iff r2 hr2_no2).mpr (by decide : (0 : Fin 5).val < 2)
        exact hy_gt hlt
      subst hy0
      cases r2 with
      | nil =>
        simp only [Walk.edges_cons, Walk.edges_nil]
        decide
      | @cons _ z _ _ r3 =>
        exfalso
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.2.2.1 r3.end_mem_support

/-- **Sharpness of biconnectedness**: there exists a finite connected, bridgeless
(`2`-edge-connected) simple graph `G` on `Fin 5` (two triangles sharing a cut vertex) and an edge
`e ∈ G.edgeSet` for which `¬ G.IsBiconnected` and
`Fintype.card (Fin 5) + G.edgeCycleCount e < G.edgeFinset.card + 1`. -/
theorem exists_bridgeless_not_card_edgeFinset_le_add_edgeCycleCount :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (e : Sym2 (Fin 5)),
      G.Connected ∧ (∀ f ∈ G.edgeSet, ¬ G.IsBridge f) ∧ ¬ G.IsBiconnected ∧
      e ∈ G.edgeSet ∧ Fintype.card (Fin 5) + G.edgeCycleCount e < G.edgeFinset.card + 1 := by
  refine ⟨bowtieGraph, instDecidableRelBowtieAdj, s(0, 1), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have h2 : ∀ x : Fin 5, bowtieGraph.Reachable x 2 := by
      intro x
      by_cases hx : x = 2
      · subst hx; exact .rfl
      · exact Adj.reachable (by
          fin_cases x <;> first | exact absurd rfl hx | decide)
    exact (h2 u).trans (h2 v).symm
  · have htri : ∀ f ∈ bowtieGraph.edgeFinset,
        f ∈ bowtieTriLeft.edges ∨ f ∈ bowtieTriRight.edges := by
      simp only [bowtieTriLeft, bowtieTriRight, SimpleCycle.edges_ofWalk_eq_toFinset,
        Walk.edges_cons, Walk.edges_nil]
      decide
    intro f hf hbridge
    rcases htri f (bowtieGraph.mem_edgeFinset.mpr hf) with hL | hR
    · obtain ⟨_, c, hc, hm⟩ := bowtieTriLeft.isSimpleCycleEdgeSet
      exact (bowtieGraph.isBridge_iff_forall_cycle_notMem hf).mp hbridge c hc ((hm f).mp hL)
    · obtain ⟨_, c, hc, hm⟩ := bowtieTriRight.isSimpleCycleEdgeSet
      exact (bowtieGraph.isBridge_iff_forall_cycle_notMem hf).mp hbridge c hc ((hm f).mp hR)
  · intro hbiconn
    have hpre := hbiconn.preconnected_induce_compl_singleton (2 : Fin 5)
    obtain ⟨p⟩ := hpre ⟨0, by simp⟩ ⟨3, by simp⟩
    have hwalk_ind : ∀ {a b : ({(2 : Fin 5)}ᶜ : Set (Fin 5))},
        (bowtieGraph.induce {(2 : Fin 5)}ᶜ).Walk a b → (a.val.val < 2 ↔ b.val.val < 2) := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons x y _ hxy _ ih =>
        exact (bowtie_adj_lt_two_iff x.val y.val x.property y.property hxy).trans ih
    have h03 := (hwalk_ind p).mp (by decide : (0 : Fin 5).val < 2)
    exact absurd h03 (by decide)
  · rw [mem_edgeSet]; decide
  · have hset : (bowtieGraph.allSimpleCycles.filter fun γ ↦ s(0, 1) ∈ γ.edges) =
        {bowtieTriLeft} := by
      ext γ
      simp only [Finset.mem_filter, mem_allSimpleCycles, true_and, Finset.mem_singleton]
      refine ⟨fun h01 ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
        rw [SimpleCycle.mem_edges_ofWalk_iff] at h01
        have h0_supp : (0 : Fin 5) ∈ c.support := c.fst_mem_support_of_mem_edges h01
        let c₀ := c.rotate 0 h0_supp
        have hc₀ : c₀.IsCycle := hc.rotate h0_supp
        have h01_c₀ : s(0, 1) ∈ c₀.edges := (c.rotate_edges 0 h0_supp).mem_iff.mpr h01
        obtain ⟨h_01, q, hcq, hq, hnot01⟩ :=
          exists_cons_of_isCycle_mem_first_or_reverse hc₀ (by decide : (0 : Fin 5) ≠ 1) h01_c₀
        have hc_cons : (Walk.cons h_01 q).IsCycle := by
          rcases hcq with hcq | hcq
          · exact hcq.symm ▸ hc₀
          · exact hcq.symm ▸ hc₀.reverse
        have hc_eq : SimpleCycle.ofWalk c hc =
            SimpleCycle.ofWalk (Walk.cons h_01 q) hc_cons := by
          rw [← SimpleCycle.ofWalk_rotate c hc h0_supp]
          ext x
          simp only [SimpleCycle.mem_edges_ofWalk_iff]
          rcases hcq with hcq | hcq
          · rw [hcq]
          · rw [hcq, Walk.edges_reverse, List.mem_reverse]
        rw [hc_eq]
        apply SimpleCycle.ext
        have hed : (SimpleCycle.ofWalk (Walk.cons h_01 q) hc_cons).edges =
            insert s(0, 1) q.edges.toFinset := by
          ext x
          simp [SimpleCycle.edges_ofWalk_eq_toFinset]
        rw [hed, bowtie_path_10_edges q hq hnot01, bowtieTriLeft,
          SimpleCycle.edges_ofWalk_eq_toFinset]
        simp only [Walk.edges_cons, Walk.edges_nil]; decide
      · rw [h]
        simp only [bowtieTriLeft, SimpleCycle.mem_edges_ofWalk_iff,
          Walk.edges_cons, Walk.edges_nil]
        decide
    have hc1 : bowtieGraph.edgeCycleCount s(0, 1) = 1 := by
      rw [edgeCycleCount_def, hset, Finset.card_singleton]
    have hcardE : bowtieGraph.edgeFinset.card = 6 := by decide
    rw [Fintype.card_fin, hc1, hcardE]
    omega

end ConcreteWitnesses

end SimpleGraph
