module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Trails

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Active Connectivity, Cut Parity, Veblen's Cycle Decomposition, and Eulerian Trails

This module develops active connectivity, cut-degree parity duality, Veblen's cycle decomposition
theorem, and Euler's necessary and sufficient conditions for closed circuits and open Eulerian
trails on simple graphs (`SimpleGraph V`), together with concrete separation witnesses:

1. **Active connectivity and cycle decompositions**: `SimpleGraph.IsActiveConnected` and
   `SimpleGraph.HasCycleDecomposition`, with edgeless, preconnected/connected, isomorphism,
   edge-endpoint, Eulerian-trail, and bridgelessness properties.
2. **Cut-parity duality and Veblen's theorem**: the vertex-subset degree-sum identity
   `SimpleGraph.sum_degree_eq_two_mul_ncard_induce_add_ncard_between`, cut-parity equivalences
   `SimpleGraph.forall_even_degree_iff_forall_even_ncard_between_edgeSet` and
   `SimpleGraph.forall_even_degree_iff_forall_even_card_interedges`, Veblen's cycle decomposition
   equivalence `SimpleGraph.forall_even_degree_iff_hasCycleDecomposition`, `List.TFAE` bundle
   `SimpleGraph.tfae_forall_even_degree`, and `SimpleGraph.not_isBridge_of_forall_even_degree`.
3. **Euler's closed circuit and open trail characterizations**:
   `SimpleGraph.exists_closed_isEulerian_iff`,
   `SimpleGraph.exists_closed_isEulerian_iff_eq_bot_or_not_isIsolated`,
   `SimpleGraph.exists_vertex_closed_isEulerian_iff`, `SimpleGraph.exists_open_isEulerian_iff`, and
   `SimpleGraph.exists_isEulerian_iff`.
4. **Concrete separation witnesses**: `SimpleGraph.eulerian_witness_cycleGraph_four` ($C_4$),
   `SimpleGraph.eulerian_witness_top_fin_four` ($K_4$),
   `SimpleGraph.eulerian_witness_pathGraph_four` ($P_4$), and
   `SimpleGraph.eulerian_witness_sum_cycleGraph_three` ($C_3 \sqcup C_3$).

## Main declarations

- `SimpleGraph.IsActiveConnected`, `SimpleGraph.isActiveConnected_iff_forall_mem_edgeSet_reachable`,
  `SimpleGraph.isActiveConnected_iff_preconnected_of_forall_not_isIsolated`,
  `SimpleGraph.isActiveConnected_iff_connected_of_forall_not_isIsolated`,
  `SimpleGraph.Walk.IsEulerian.isActiveConnected`
- `SimpleGraph.HasCycleDecomposition`, `SimpleGraph.Iso.hasCycleDecomposition_iff`,
  `SimpleGraph.HasCycleDecomposition.not_isBridge`
- `SimpleGraph.ncard_between_compl_edgeSet_eq_card_interedges`,
  `SimpleGraph.sum_degree_eq_two_mul_ncard_induce_add_ncard_between`,
  `SimpleGraph.ncard_between_singleton_compl_edgeSet`,
  `SimpleGraph.even_sum_degree_iff_even_ncard_between_edgeSet`
- `SimpleGraph.forall_even_degree_iff_forall_even_ncard_between_edgeSet`,
  `SimpleGraph.forall_even_degree_iff_forall_even_card_interedges`,
  `SimpleGraph.HasCycleDecomposition.even_degree`,
  `SimpleGraph.forall_even_degree_iff_hasCycleDecomposition`,
  `SimpleGraph.tfae_forall_even_degree`, `SimpleGraph.not_isBridge_of_forall_even_degree`
- `SimpleGraph.exists_closed_isEulerian_iff`,
  `SimpleGraph.exists_closed_isEulerian_iff_eq_bot_or_not_isIsolated`,
  `SimpleGraph.exists_vertex_closed_isEulerian_iff`, `SimpleGraph.exists_open_isEulerian_iff`,
  `SimpleGraph.exists_isEulerian_iff`
- `SimpleGraph.eulerian_witness_cycleGraph_four`, `SimpleGraph.eulerian_witness_top_fin_four`,
  `SimpleGraph.eulerian_witness_pathGraph_four`,
  `SimpleGraph.eulerian_witness_sum_cycleGraph_three`

## Source correspondence

- `sec:sg_eulerian`: module scope and structural overview.
- `def:sg_active_and_eulerian`: Mathlib's `SimpleGraph.IsIsolated`, `SimpleGraph.Walk.IsTrail`, and
  `SimpleGraph.Walk.IsEulerian`, together with `SimpleGraph.IsActiveConnected`,
  `SimpleGraph.isActiveConnected_def`, `SimpleGraph.isActiveConnected_iff`,
  `SimpleGraph.HasCycleDecomposition`, `SimpleGraph.hasCycleDecomposition_def`,
  `SimpleGraph.hasCycleDecomposition_iff`, `SimpleGraph.hasCycleDecomposition_bot`,
  `SimpleGraph.HasCycleDecomposition.of_subsingleton`,
  `SimpleGraph.Iso.hasCycleDecomposition_iff`.
- `prop:sg_active_connected_basic`: `SimpleGraph.isActiveConnected_bot`,
  `SimpleGraph.isActiveConnected_top`, `SimpleGraph.Preconnected.isActiveConnected`,
  `SimpleGraph.Connected.isActiveConnected`, `SimpleGraph.IsActiveConnected.of_subsingleton`,
  `SimpleGraph.Iso.isActiveConnected_iff`,
  `SimpleGraph.isActiveConnected_iff_forall_mem_edgeSet_reachable`,
  `SimpleGraph.isActiveConnected_iff_preconnected_of_forall_not_isIsolated`,
  `SimpleGraph.isActiveConnected_iff_connected_of_forall_not_isIsolated`,
  `SimpleGraph.Walk.IsEulerian.isActiveConnected`.
- `thm:sg_even_degree_cut_and_veblen`: `SimpleGraph.ncard_between_compl_edgeSet_eq_card_interedges`,
  `SimpleGraph.sum_degree_eq_two_mul_ncard_induce_add_ncard_between`,
  `SimpleGraph.ncard_between_singleton_compl_edgeSet`,
  `SimpleGraph.even_sum_degree_iff_even_ncard_between_edgeSet`,
  `SimpleGraph.forall_even_degree_iff_forall_even_ncard_between_edgeSet`,
  `SimpleGraph.forall_even_degree_iff_forall_even_card_interedges`,
  `SimpleGraph.HasCycleDecomposition.even_degree`,
  `SimpleGraph.forall_even_degree_iff_hasCycleDecomposition`,
  `SimpleGraph.tfae_forall_even_degree`, `SimpleGraph.HasCycleDecomposition.not_isBridge`,
  `SimpleGraph.not_isBridge_of_forall_even_degree`.
- `thm:sg_euler_closed_and_open`: `SimpleGraph.exists_closed_isEulerian_iff`,
  `SimpleGraph.exists_closed_isEulerian_iff_eq_bot_or_not_isIsolated`,
  `SimpleGraph.exists_vertex_closed_isEulerian_iff`, `SimpleGraph.exists_open_isEulerian_iff`,
  `SimpleGraph.exists_isEulerian_iff`.
- `rem:sg_witnesses_and_sharpness`: `SimpleGraph.eulerian_witness_cycleGraph_four`,
  `SimpleGraph.eulerian_witness_top_fin_four`, `SimpleGraph.eulerian_witness_pathGraph_four`,
  `SimpleGraph.eulerian_witness_sum_cycleGraph_three`.

## References

* Mateja Šajna, Andrew Wagner, *Covering hypergraphs are eulerian*, arXiv:2101.04561 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section ActiveConnectivity

variable {V W : Type*}

/-- A simple graph `G` is *actively connected* if every pair of non-isolated (active) vertices in
`G` is connected by a walk in `G`. -/
def IsActiveConnected (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, ¬ G.IsIsolated u → ¬ G.IsIsolated v → G.Reachable u v

/-- Definitional expansion of `SimpleGraph.IsActiveConnected`. -/
theorem isActiveConnected_def (G : SimpleGraph V) :
    G.IsActiveConnected = ∀ ⦃u v : V⦄, ¬ G.IsIsolated u → ¬ G.IsIsolated v → G.Reachable u v := rfl

/-- Logical characterization of `SimpleGraph.IsActiveConnected`. -/
@[simp, grind =]
theorem isActiveConnected_iff {G : SimpleGraph V} :
    G.IsActiveConnected ↔ ∀ ⦃u v : V⦄, ¬ G.IsIsolated u → ¬ G.IsIsolated v → G.Reachable u v :=
  Iff.rfl

/-- The edgeless simple graph `⊥` on `V` is actively connected because it has no active vertices. -/
theorem isActiveConnected_bot : (⊥ : SimpleGraph V).IsActiveConnected :=
  fun _ _ hu _ ↦ (hu IsIsolated.bot).elim

/-- The complete simple graph `⊤` on `V` is actively connected. -/
theorem isActiveConnected_top : (⊤ : SimpleGraph V).IsActiveConnected :=
  fun _ _ _ _ ↦ preconnected_top _ _

/-- Every preconnected simple graph is actively connected. -/
theorem Preconnected.isActiveConnected {G : SimpleGraph V} (hG : G.Preconnected) :
    G.IsActiveConnected := fun u v _ _ ↦ hG u v

/-- Every connected simple graph is actively connected. -/
theorem Connected.isActiveConnected {G : SimpleGraph V} (hG : G.Connected) :
    G.IsActiveConnected := hG.preconnected.isActiveConnected

/-- Every simple graph on a subsingleton vertex type is actively connected. -/
@[nontriviality]
theorem IsActiveConnected.of_subsingleton [Subsingleton V] {G : SimpleGraph V} :
    G.IsActiveConnected := Preconnected.of_subsingleton.isActiveConnected

private lemma iso_isIsolated_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {v : V} :
    H.IsIsolated (φ v) ↔ G.IsIsolated v := by
  refine ⟨fun h w hadj ↦ h (φ w) (φ.map_adj_iff.mpr hadj), fun h y hadj ↦ ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective y; exact h w (φ.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve and reflect active connectivity. -/
theorem Iso.isActiveConnected_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.IsActiveConnected ↔ H.IsActiveConnected := by
  refine ⟨fun hG x y hx hy ↦ ?_, fun hH u v hu hv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    exact φ.reachable_iff.mpr (hG (mt (iso_isIsolated_iff φ).mpr hx)
      (mt (iso_isIsolated_iff φ).mpr hy))
  · exact φ.reachable_iff.mp (hH (mt (iso_isIsolated_iff φ).mp hu)
      (mt (iso_isIsolated_iff φ).mp hv))

/-- A simple graph `G` is actively connected if and only if for all edges `e₁, e₂ ∈ G.edgeSet` and
all endpoints `u ∈ e₁` and `v ∈ e₂`, `u` and `v` are reachable in `G`. -/
theorem isActiveConnected_iff_forall_mem_edgeSet_reachable {G : SimpleGraph V} :
    G.IsActiveConnected ↔
      ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet →
        ∀ ⦃u v : V⦄, u ∈ e₁ → v ∈ e₂ → G.Reachable u v := by
  refine ⟨fun hG e₁ e₂ he₁ he₂ u v hu hv ↦
    hG (not_isIsolated_iff_exists_edgeSet_mem.mpr ⟨e₁, he₁, hu⟩)
      (not_isIsolated_iff_exists_edgeSet_mem.mpr ⟨e₂, he₂, hv⟩), fun h u v hu hv ↦ ?_⟩
  obtain ⟨e₁, he₁, hu₁⟩ := not_isIsolated_iff_exists_edgeSet_mem.mp hu
  obtain ⟨e₂, he₂, hv₂⟩ := not_isIsolated_iff_exists_edgeSet_mem.mp hv
  exact h he₁ he₂ hu₁ hv₂

/-- If a simple graph `G` has no isolated vertices, then `G` is actively connected if and only if
`G` is preconnected. -/
theorem isActiveConnected_iff_preconnected_of_forall_not_isIsolated {G : SimpleGraph V}
    (hG : ∀ v : V, ¬ G.IsIsolated v) : G.IsActiveConnected ↔ G.Preconnected :=
  ⟨fun h u v ↦ h (hG u) (hG v), Preconnected.isActiveConnected⟩

/-- If a simple graph `G` on a nonempty vertex type `V` has no isolated vertices, then `G` is
actively connected if and only if `G` is connected. -/
theorem isActiveConnected_iff_connected_of_forall_not_isIsolated [Nonempty V] {G : SimpleGraph V}
    (hG : ∀ v : V, ¬ G.IsIsolated v) : G.IsActiveConnected ↔ G.Connected := by
  rw [isActiveConnected_iff_preconnected_of_forall_not_isIsolated hG, connected_iff,
    and_iff_left ‹Nonempty V›]

/-- Every Eulerian trail in `G` witnesses that `G` is actively connected. -/
theorem Walk.IsEulerian.isActiveConnected [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsEulerian) : G.IsActiveConnected :=
  fun _ _ hx hy ↦ Walk.reachable_of_mem_support
    (hp.mem_support_of_not_isIsolated hx) (hp.mem_support_of_not_isIsolated hy)

end ActiveConnectivity

section CycleDecomposition

variable {V W : Type*}

/-- A simple graph `G` admits a *finite cycle decomposition* if there exist `k : ℕ`, base vertices
`u : Fin k → V`, and simple cycles `c i : G.Walk (u i) (u i)` whose edge sets are pairwise disjoint
and have union `G.edgeSet`. -/
def HasCycleDecomposition (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsCycle) ∧
    Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
    (⋃ i, (c i).edgeSet) = G.edgeSet

/-- Definitional expansion of `SimpleGraph.HasCycleDecomposition`. -/
theorem hasCycleDecomposition_def (G : SimpleGraph V) :
    G.HasCycleDecomposition =
      ∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsCycle) ∧
        Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
        (⋃ i, (c i).edgeSet) = G.edgeSet := rfl

/-- Logical characterization of `SimpleGraph.HasCycleDecomposition`. -/
@[simp, grind =]
theorem hasCycleDecomposition_iff {G : SimpleGraph V} :
    G.HasCycleDecomposition ↔
      ∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsCycle) ∧
        Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
        (⋃ i, (c i).edgeSet) = G.edgeSet := Iff.rfl

/-- The edgeless simple graph `⊥` admits the empty (`0`-cycle) decomposition. -/
theorem hasCycleDecomposition_bot : (⊥ : SimpleGraph V).HasCycleDecomposition :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- Every simple graph on a subsingleton vertex type admits the empty cycle decomposition. -/
@[nontriviality]
theorem HasCycleDecomposition.of_subsingleton [Subsingleton V] {G : SimpleGraph V} :
    G.HasCycleDecomposition := by
  have hbot : G = ⊥ := by ext u v; cases Subsingleton.elim u v; simp
  exact hbot ▸ hasCycleDecomposition_bot

private lemma hasCycleDecomposition_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (hG : G.HasCycleDecomposition) : H.HasCycleDecomposition := by
  obtain ⟨k, u, c, hcyc, hdisj, hunion⟩ := hG
  refine ⟨k, fun i ↦ φ (u i), fun i ↦ (c i).map φ.toHom,
    fun i ↦ (hcyc i).map φ.injective, fun i j hij ↦ ?_, ?_⟩
  · simp only [Walk.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective φ.injective) (hdisj hij)
  · ext e
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨a₀, rfl⟩ := φ.surjective a; obtain ⟨b₀, rfl⟩ := φ.surjective b
      have hinj : Function.Injective φ.toHom := φ.injective
      have hmem : ∀ i,
          s(φ a₀, φ b₀) ∈ ((c i).map φ.toHom).edgeSet ↔ s(a₀, b₀) ∈ (c i).edgeSet := fun i ↦ by
        rw [Walk.edgeSet_map]
        exact (Sym2.map.injective hinj).mem_set_image (a := s(a₀, b₀))
      rw [Set.mem_iUnion, H.mem_edgeSet, φ.map_adj_iff, ← G.mem_edgeSet, ← hunion, Set.mem_iUnion]
      exact exists_congr hmem

/-- Graph isomorphisms preserve and reflect finite cycle decompositions. -/
theorem Iso.hasCycleDecomposition_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.HasCycleDecomposition ↔ H.HasCycleDecomposition :=
  ⟨hasCycleDecomposition_map_iso φ, hasCycleDecomposition_map_iso φ.symm⟩

/-- If `G` admits a finite cycle decomposition, then no edge of `G` is a bridge of `G`. -/
theorem HasCycleDecomposition.not_isBridge {G : SimpleGraph V} (hG : G.HasCycleDecomposition)
    ⦃e : Sym2 V⦄ (he : e ∈ G.edgeSet) : ¬ G.IsBridge e := by
  intro hb
  obtain ⟨k, u, c, hcyc, -, hunion⟩ := hG
  rw [← hunion, Set.mem_iUnion] at he
  obtain ⟨i, hei⟩ := he
  exact hb.notMem_edges_of_isCycle (hcyc i) (Walk.mem_edgeSet.mp hei)

end CycleDecomposition

section CutParityAndVeblen

variable {V : Type*}

/-- On a finite simple graph `G`, the number of unordered cut edges in `G.between S Sᶜ` equals the
number of ordered cross-edges in `G.interedges S Sᶜ`. -/
theorem ncard_between_compl_edgeSet_eq_card_interedges [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    (G.between (S : Set V) (S : Set V)ᶜ).edgeSet.ncard = (G.interedges S Sᶜ).card := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]; symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun a ha b hb h ↦ ?_)
    fun e he ↦ ?_
  · obtain ⟨h1, h2, hadj⟩ := G.mem_interedges_iff.mp hp
    exact mem_edgeFinset.mpr ((G.between (S : Set V) (S : Set V)ᶜ).mem_edgeSet.mpr
      ⟨hadj, .inl ⟨h1, by simpa using Finset.mem_compl.mp h2⟩⟩)
  · obtain ⟨ha1, _, _⟩ := G.mem_interedges_iff.mp ha
    obtain ⟨_, hb2, _⟩ := G.mem_interedges_iff.mp hb
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    exacts [Prod.ext h1 h2, (Finset.mem_compl.mp hb2 (h1 ▸ ha1)).elim]
  · induction e using Sym2.ind with | _ x y =>
      have hadj_b := (G.between (S : Set V) (S : Set V)ᶜ).mem_edgeSet.mp (mem_edgeFinset.mp he)
      obtain ⟨hadj, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := G.between_adj.mp hadj_b
      · exact ⟨(x, y), G.mk_mem_interedges_iff.mpr ⟨hx, Finset.mem_compl.mpr hy, hadj⟩, rfl⟩
      · exact ⟨(y, x), G.mk_mem_interedges_iff.mpr ⟨hy, Finset.mem_compl.mpr hx, hadj.symm⟩,
          Sym2.eq_swap⟩

/-- Cut-degree identity: for any subset `S : Finset V` of a finite simple graph `G`, the sum of
degrees in `G` over `S` equals twice the edge count of the induced subgraph `G.induce S` plus the
edge count of the cut `G.between S Sᶜ`. -/
theorem sum_degree_eq_two_mul_ncard_induce_add_ncard_between [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    ∑ u ∈ S, G.degree u =
      2 * (G.induce (S : Set V)).edgeSet.ncard +
        (G.between (S : Set V) (S : Set V)ᶜ).edgeSet.ncard := by
  classical
  rw [ncard_between_compl_edgeSet_eq_card_interedges, ← coe_edgeFinset, Set.ncard_coe_finset]
  have hind : 2 * (G.induce (S : Set V)).edgeFinset.card = (G.interedges S S).card := by
    rw [(G.induce (S : Set V)).two_mul_card_edgeFinset]
    refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val))
      (fun p hp ↦ G.mk_mem_interedges_iff.mpr ⟨p.1.property, p.2.property,
          (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
      fun p hp ↦ ?_
    obtain ⟨hp1, hp2, hadj⟩ := G.mem_interedges_iff.mp hp
    exact ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hunion : G.interedges S S ∪ G.interedges S Sᶜ = G.interedges S Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_interedges_iff, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  have hsum : (G.interedges S Finset.univ).card = ∑ u ∈ S, G.degree u := by
    rw [interedges_def, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [hind, ← Finset.card_union_of_disjoint (G.interedges_disjoint_right S disjoint_compl_right),
    hunion, hsum]

/-- The edge cut across a singleton `{v}` has cardinality `G.degree v`. -/
theorem ncard_between_singleton_compl_edgeSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) :
    (G.between ({v} : Set V) ({v} : Set V)ᶜ).edgeSet.ncard = G.degree v := by
  classical
  have h := sum_degree_eq_two_mul_ncard_induce_add_ncard_between (G := G) ({v} : Finset V)
  have hcoe : (({v} : Finset V) : Set V) = {v} := Finset.coe_singleton v
  have hempty : (G.induce ({v} : Set V)).edgeSet = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with | _ a b =>
      rw [Subsingleton.elim a b]
      exact fun hmem ↦ (G.induce ({v} : Set V)).not_isDiag_of_mem_edgeSet hmem rfl
  rw [Finset.sum_singleton, hcoe, hempty, Set.ncard_empty, mul_zero, zero_add] at h
  exact h.symm

/-- For any finite vertex subset `S : Finset V`, the degree sum over `S` is even if and only if
the cut `G.between S Sᶜ` has an even number of edges. -/
theorem even_sum_degree_iff_even_ncard_between_edgeSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    Even (∑ u ∈ S, G.degree u) ↔ Even (G.between (S : Set V) (S : Set V)ᶜ).edgeSet.ncard := by
  rw [sum_degree_eq_two_mul_ncard_induce_add_ncard_between, Nat.even_add]; simp

/-- Cut-parity duality (`Set` formulation): every vertex of a finite simple graph `G` has even
degree if and only if every cut `G.between S Sᶜ` has even edge cardinality. -/
theorem forall_even_degree_iff_forall_even_ncard_between_edgeSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    (∀ v : V, Even (G.degree v)) ↔ ∀ S : Set V, Even (G.between S Sᶜ).edgeSet.ncard := by
  refine ⟨fun h S ↦ ?_, fun h v ↦ ?_⟩
  · classical
    have hev : Even (∑ u ∈ S.toFinset, G.degree u) :=
      Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) .zero fun u _ ↦ h u
    simpa only [Set.coe_toFinset] using
      (even_sum_degree_iff_even_ncard_between_edgeSet (G := G) S.toFinset).mp hev
  · rw [← ncard_between_singleton_compl_edgeSet]; exact h {v}

/-- Cut-parity duality (`Finset` / `interedges` formulation): every vertex of a finite simple graph
`G` has even degree if and only if `(G.interedges S Sᶜ).card` is even for every `S : Finset V`. -/
theorem forall_even_degree_iff_forall_even_card_interedges [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (∀ v : V, Even (G.degree v)) ↔ ∀ S : Finset V, Even (G.interedges S Sᶜ).card := by
  rw [forall_even_degree_iff_forall_even_ncard_between_edgeSet]
  refine ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩
  · rw [← ncard_between_compl_edgeSet_eq_card_interedges]; exact h (S : Set V)
  · classical
    have hS := h S.toFinset
    rwa [← ncard_between_compl_edgeSet_eq_card_interedges, Set.coe_toFinset] at hS

private lemma coe_edgesFinset_eq_edgeSet {G : SimpleGraph V} {u v : V} {t : G.Walk u v}
    (ht : t.IsTrail) : (ht.edgesFinset : Set (Sym2 V)) = t.edgeSet := by
  ext e; simp [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet]

private lemma card_edgeFinset_deleteEdges_isTrail [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {t : G.Walk u v} (ht : t.IsTrail) :
    (G.deleteEdges ht.edgesFinset).edgeFinset.card + t.length = G.edgeFinset.card := by
  have hsub : ht.edgesFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (t.edges_subset_edgeSet (by simpa [Walk.IsTrail.edgesFinset] using he))
  have hlen : ht.edgesFinset.card = t.length := by
    change Multiset.card (Multiset.ofList t.edges) = t.length; simp
  rw [edgeFinset_deleteEdges, ← hlen, Finset.card_sdiff_add_card_eq_card hsub]

private lemma card_filter_edgesFinset_eq_countP [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {t : G.Walk u v} (ht : t.IsTrail) (w : V) :
    (ht.edgesFinset.filter (w ∈ ·)).card = t.edges.countP (fun e ↦ w ∈ e) := by
  rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
  exact Multiset.coe_countP _ _

private lemma even_degree_deleteEdges_of_closed_isTrail [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {t : G.Walk u u} (ht : t.IsTrail)
    (hG : ∀ w : V, Even (G.degree w)) (w : V) :
    Even ((G.deleteEdges ht.edgesFinset).degree w) := by
  have hinc : (G.deleteEdges ht.edgesFinset).incidenceFinset w =
      G.incidenceFinset w \ ht.edgesFinset.filter (w ∈ ·) := by
    ext e
    simp only [incidenceFinset_eq_filter, edgeFinset_deleteEdges, Finset.mem_filter,
      Finset.mem_sdiff]
    tauto
  have hsub : ht.edgesFinset.filter (w ∈ ·) ⊆ G.incidenceFinset w := fun e he ↦ by
    obtain ⟨het, hwe⟩ := Finset.mem_filter.mp he
    rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
    exact ⟨t.edges_subset_edgeSet het, hwe⟩
  have hdeg : (G.deleteEdges ht.edgesFinset).degree w + (ht.edgesFinset.filter (w ∈ ·)).card =
      G.degree w := by
    rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hinc,
      Finset.card_sdiff_add_card_eq_card hsub]
  have hev_t : Even (ht.edgesFinset.filter (w ∈ ·)).card := by
    rw [card_filter_edgesFinset_eq_countP]
    exact (ht.even_countP_edges_iff w).mpr fun hne ↦ (hne rfl).elim
  obtain ⟨m, hm⟩ := hG w; obtain ⟨k, hk⟩ := hev_t
  exact ⟨m - k, by omega⟩

private lemma exists_isCycle_of_ne_bot_of_forall_even_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G ≠ ⊥) (hG : ∀ v : V, Even (G.degree v)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  classical
  rw [← not_isAcyclic_iff_exists_isCycle]; intro hacyc
  obtain ⟨x, y, hadj⟩ : ∃ x y : V, G.Adj x y := by
    by_contra! hno
    exact hne (SimpleGraph.ext (funext₂ fun a b ↦ propext ⟨fun h ↦ (hno a b h).elim, False.elim⟩))
  have : Nonempty G.support := ⟨⟨x, y, hadj⟩⟩
  obtain ⟨⟨v, hv_supp⟩, hle⟩ := (hacyc.induce G.support).exists_degree_le_one
  have hdeg_eq : (G.induce G.support).degree ⟨v, hv_supp⟩ = G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ ↦ z.val) (fun z hz ↦ ?_) (fun _ _ _ _ ↦ Subtype.ext)
      fun w hw ↦ ?_
    · rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hz
    · rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨w, v, hw.symm⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩
  have hpos : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr hv_supp
  obtain ⟨k, hk⟩ := hG v; omega

/-- Every vertex of a finite simple graph admitting a cycle decomposition has even degree. -/
theorem HasCycleDecomposition.even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.HasCycleDecomposition) (v : V) : Even (G.degree v) := by
  classical
  obtain ⟨k, u, c, hcyc, hdisj, hunion⟩ := hG
  let E : Fin k → Finset (Sym2 V) := fun i ↦ ((hcyc i).isTrail.edgesFinset).filter (v ∈ ·)
  have hbi : Finset.univ.biUnion E = G.incidenceFinset v := by
    ext e
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Walk.IsTrail.edgesFinset, Finset.mem_mk, Multiset.mem_coe, ← Walk.mem_edgeSet,
      exists_and_right, ← Set.mem_iUnion, hunion, incidenceFinset_eq_filter, mem_edgeFinset]
  have hpair : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) E := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun e hei hej ↦ Set.disjoint_left.mp (hdisj hij)
      (Walk.mem_edgeSet.mpr (Finset.mem_filter.mp hei).1)
      (Walk.mem_edgeSet.mpr (Finset.mem_filter.mp hej).1)
  rw [← card_incidenceFinset_eq_degree, ← hbi, Finset.card_biUnion hpair]
  refine Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) .zero fun i _ ↦ ?_
  rw [card_filter_edgesFinset_eq_countP]
  exact ((hcyc i).isTrail.even_countP_edges_iff v).mpr fun hne ↦ (hne rfl).elim

/-- **Veblen's theorem**: a finite simple graph `G` has even degree at every vertex if and only if
`G` admits a finite decomposition into pairwise edge-disjoint simple cycles. -/
theorem forall_even_degree_iff_hasCycleDecomposition [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    (∀ v : V, Even (G.degree v)) ↔ G.HasCycleDecomposition := by
  refine ⟨fun hG ↦ ?_, fun hG v ↦ hG.even_degree v⟩
  classical
  have hmain : ∀ (n : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = n → (∀ v : V, Even (H.degree v)) → H.HasCycleDecomposition := by
    intro n
    induction n using Nat.strongRecOn with | ind n ih =>
      intro H _ hn hH
      by_cases hbot : H = ⊥
      · exact hbot ▸ hasCycleDecomposition_bot
      · obtain ⟨u₀, c₀, hc₀⟩ := exists_isCycle_of_ne_bot_of_forall_even_degree hbot hH
        let H' := H.deleteEdges hc₀.isTrail.edgesFinset
        have hcard : H'.edgeFinset.card + c₀.length = n :=
          hn ▸ card_edgeFinset_deleteEdges_isTrail hc₀.isTrail
        have hlen : 3 ≤ c₀.length := hc₀.three_le_length
        have hH'_even : ∀ v : V, Even (H'.degree v) :=
          even_degree_deleteEdges_of_closed_isTrail hc₀.isTrail hH
        obtain ⟨k, u, c, hcyc, hdisj, hunion⟩ := ih H'.edgeFinset.card (by omega) H' rfl hH'_even
        have hle : H' ≤ H := H.deleteEdges_le _
        let u' : Fin (k + 1) → V
          | ⟨0, _⟩ => u₀
          | ⟨i + 1, hi⟩ => u ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        let c' : ∀ j, H.Walk (u' j) (u' j)
          | ⟨0, _⟩ => c₀
          | ⟨i + 1, hi⟩ => (c ⟨i, Nat.lt_of_succ_lt_succ hi⟩).mapLe hle
        have hsymm_disj : ∀ i : Fin k, Disjoint c₀.edgeSet ((c i).mapLe hle).edgeSet := fun i ↦
          Set.disjoint_left.mpr fun e he₀ hei ↦ by
            have hei' : e ∈ H'.edgeSet := by
              rw [← hunion]; exact Set.mem_iUnion.mpr ⟨i, by simpa using hei⟩
            rw [edgeSet_deleteEdges, coe_edgesFinset_eq_edgeSet] at hei'
            exact hei'.2 he₀
        refine ⟨k + 1, u', c', ?_, ?_, ?_⟩
        · rintro ⟨_ | i, hi⟩
          exacts [hc₀, (hcyc ⟨i, Nat.lt_of_succ_lt_succ hi⟩).mapLe hle]
        · rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ hab
          · exact (hab rfl).elim
          · exact hsymm_disj ⟨j, Nat.lt_of_succ_lt_succ hj⟩
          · exact (hsymm_disj ⟨i, Nat.lt_of_succ_lt_succ hi⟩).symm
          · have hij : (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin k) ≠
                ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := fun h ↦
              hab (Fin.ext (by simpa using congrArg Fin.val h))
            simpa [c'] using hdisj hij
        · ext e; simp only [Set.mem_iUnion]
          refine ⟨?_, fun hH_e ↦ ?_⟩
          · rintro ⟨⟨_ | i, hi⟩, hei⟩
            · exact c₀.edgeSet_subset_edgeSet hei
            · have hei' : e ∈ H'.edgeSet := by
                rw [← hunion]
                exact Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, by simpa [c'] using hei⟩
              exact (H.edgeSet_deleteEdges _ ▸ hei').1
          · by_cases he₀ : e ∈ c₀.edgeSet
            · exact ⟨⟨0, Nat.zero_lt_succ k⟩, he₀⟩
            · have he' : e ∈ H'.edgeSet := by
                rw [edgeSet_deleteEdges, coe_edgesFinset_eq_edgeSet]; exact ⟨hH_e, he₀⟩
              rw [← hunion, Set.mem_iUnion] at he'
              obtain ⟨⟨i, hi⟩, hei⟩ := he'
              exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, by simpa [c'] using hei⟩
  exact hmain G.edgeFinset.card G rfl hG

/-- Three-way equivalence (`List.TFAE`) between evenness of all vertex degrees, evenness of all
edge cuts `G.between S Sᶜ`, and existence of a finite cycle decomposition. -/
theorem tfae_forall_even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    List.TFAE
      [∀ v : V, Even (G.degree v),
       ∀ S : Set V, Even (G.between S Sᶜ).edgeSet.ncard,
       G.HasCycleDecomposition] :=
  List.tfae_of_forall (b := ∀ v : V, Even (G.degree v)) fun P hP ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    exacts [Iff.rfl, forall_even_degree_iff_forall_even_ncard_between_edgeSet.symm,
      forall_even_degree_iff_hasCycleDecomposition.symm]

/-- In a finite simple graph in which every vertex has even degree, no edge of `G` is a bridge. -/
theorem not_isBridge_of_forall_even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ∀ v : V, Even (G.degree v)) ⦃e : Sym2 V⦄ (he : e ∈ G.edgeSet) : ¬ G.IsBridge e :=
  (forall_even_degree_iff_hasCycleDecomposition.mp hG).not_isBridge he

end CutParityAndVeblen

section EulerianCharacterization

variable {V : Type*}

private lemma isEulerian_rotate [DecidableEq V] {G : SimpleGraph V} {v u : V} {c : G.Walk v v}
    (hc : c.IsEulerian) (hu : u ∈ c.support) : (c.rotate u hu).IsEulerian := by
  refine (hc.isTrail.rotate hu).isEulerian_of_forall_mem fun e he ↦ ?_
  rw [(c.rotate_edges u hu).mem_iff]; exact hc.mem_edges_iff.mpr he

private lemma isEulerian_reverse [DecidableEq V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsEulerian) : p.reverse.IsEulerian := fun e he ↦ by
  rw [Walk.edges_reverse, List.count_reverse]; exact hp e he

private lemma exists_mem_support_not_isIsolated_deleteEdges {G : SimpleGraph V} {v₀ : V}
    {t : G.Walk v₀ v₀} {s : Set (Sym2 V)} (hs : s = t.edgeSet) {a x₁ : V} (q : G.Walk a x₁)
    {y₁ : V} (hadj₁ : (G.deleteEdges s).Adj x₁ y₁) (ha : a ∈ t.support) :
    ∃ z ∈ t.support, ¬ (G.deleteEdges s).IsIsolated z := by
  induction q with
  | nil => exact ⟨_, ha, fun h ↦ h y₁ hadj₁⟩
  | @cons a' b _ hab q' ih =>
    by_cases he : s(a', b) ∈ s
    · exact ih hadj₁ (t.snd_mem_support_of_mem_edges (Walk.mem_edgeSet.mp (hs ▸ he)))
    · exact ⟨a', ha, fun h ↦ h b (deleteEdges_adj.mpr ⟨hab, he⟩)⟩

/-- **Euler's closed circuit theorem at a prescribed base vertex**: `G` admits a closed Eulerian
trail based at `u` if and only if `G` is actively connected, every vertex has even degree, and
either `G.edgeSet = ∅` or `u` is active (`¬ G.IsIsolated u`). -/
theorem exists_closed_isEulerian_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} :
    (∃ p : G.Walk u u, p.IsEulerian) ↔
      G.IsActiveConnected ∧ (∀ w : V, Even (G.degree w)) ∧ (G.edgeSet = ∅ ∨ ¬ G.IsIsolated u) := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨hp.isActiveConnected, fun w ↦
    (hp.even_degree_iff (w := w)).mpr fun hne ↦ (hne rfl).elim, ?_⟩, fun ⟨hact, heven, hu⟩ ↦ ?_⟩
  · by_cases hnil : p.Nil
    exacts [.inl (edgeSet_eq_empty.mpr (hp.nil_iff.mp hnil)),
      .inr ((hp.mem_support_iff hnil).mp p.start_mem_support)]
  · classical
    by_cases hempty : G.edgeSet = ∅
    · obtain rfl : G = ⊥ := edgeSet_eq_empty.mp hempty
      exact ⟨Walk.nil, Walk.IsEulerian.of_bot Walk.nil⟩
    · have hu_act : ¬ G.IsIsolated u := hu.resolve_left hempty
      have hne_bot : G ≠ ⊥ := mt edgeSet_eq_empty.mpr hempty
      let P : ℕ → Prop := fun n ↦ ∃ (v : V) (t : G.Walk v v), t.IsTrail ∧ t.length = n
      have hP0 : P 0 := ⟨u, Walk.nil, Walk.IsTrail.nil, rfl⟩
      have hPbdd : ∀ n, P n → n ≤ G.edgeFinset.card := fun _ ⟨_, _, ht, hlen⟩ ↦
        hlen ▸ ht.length_le_card_edgeFinset
      obtain ⟨v₀, t, ht, ht_len⟩ : P (Nat.findGreatest P G.edgeFinset.card) :=
        Nat.findGreatest_spec (n := G.edgeFinset.card) (m := 0) (hPbdd 0 hP0) hP0
      have ht_max : ∀ (v : V) (t' : G.Walk v v), t'.IsTrail → t'.length ≤ t.length :=
        fun v t' ht' ↦ by
          have hPt' : P t'.length := ⟨v, t', ht', rfl⟩
          exact ht_len ▸ Nat.le_findGreatest (hPbdd _ hPt') hPt'
      obtain ⟨u_c, c_init, hc_init⟩ := exists_isCycle_of_ne_bot_of_forall_even_degree hne_bot heven
      have ht_pos : 0 < t.length :=
        lt_of_lt_of_le (by have := hc_init.three_le_length; omega)
          (ht_max u_c c_init hc_init.isTrail)
      have hv₀_act : ¬ G.IsIsolated v₀ := by
        cases t with
        | nil => simp at ht_pos
        | @cons _ w _ hadj _ => exact fun h ↦ h w hadj
      have ht_edge : t.edgeSet = G.edgeSet := by
        refine t.edgeSet_subset_edgeSet.antisymm fun e₁ he₁ ↦ ?_
        by_contra he₁_not
        let G' := G.deleteEdges ht.edgesFinset
        have hs_eq : (ht.edgesFinset : Set (Sym2 V)) = t.edgeSet := coe_edgesFinset_eq_edgeSet ht
        have he₁_G' : e₁ ∈ G'.edgeSet := by
          rw [edgeSet_deleteEdges, hs_eq]; exact ⟨he₁, he₁_not⟩
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
          have hadj₁ : G'.Adj x₁ y₁ := G'.mem_edgeSet.mp he₁_G'
          have hx₁_act : ¬ G.IsIsolated x₁ := fun h ↦ h y₁ (G.deleteEdges_le _ hadj₁)
          obtain ⟨q⟩ := hact hv₀_act hx₁_act
          obtain ⟨z, hzt, hz_act⟩ :=
            exists_mem_support_not_isIsolated_deleteEdges hs_eq q hadj₁ t.start_mem_support
          have hG'_even : ∀ w : V, Even (G'.degree w) :=
            even_degree_deleteEdges_of_closed_isTrail ht heven
          obtain ⟨k, u_d, c_d, hcyc_d, -, hunion_d⟩ :=
            forall_even_degree_iff_hasCycleDecomposition.mp hG'_even
          obtain ⟨e_z, he_z, hz_mem_e⟩ := not_isIsolated_iff_exists_edgeSet_mem.mp hz_act
          rw [← hunion_d, Set.mem_iUnion] at he_z
          obtain ⟨i, hei⟩ := he_z
          have hle : G' ≤ G := G.deleteEdges_le _
          let c₁ : G.Walk (u_d i) (u_d i) := (c_d i).mapLe hle
          have hc₁ : c₁.IsCycle := (hcyc_d i).mapLe hle
          have hzc₁ : z ∈ c₁.support :=
            Walk.mem_support_of_mem_edges (by simpa [c₁, Walk.mem_edgeSet] using hei) hz_mem_e
          let t_rot := t.rotate z hzt; let c_rot := c₁.rotate z hzc₁
          have hdisj_edges : t_rot.edges.Disjoint c_rot.edges := fun e het hec ↦ by
            rw [(t.rotate_edges z hzt).mem_iff, ← Walk.mem_edgeSet] at het
            rw [(c₁.rotate_edges z hzc₁).mem_iff] at hec
            have hec' : e ∈ G'.edgeSet := (c_d i).edges_subset_edgeSet (by simpa [c₁] using hec)
            rw [edgeSet_deleteEdges, hs_eq] at hec'; exact hec'.2 het
          have htrail_app : (t_rot.append c_rot).IsTrail := by
            rw [Walk.isTrail_append]
            exact ⟨ht.rotate hzt, hc₁.isTrail.rotate hzc₁, hdisj_edges⟩
          have hlen_app := ht_max z (t_rot.append c_rot) htrail_app
          have hc_len : 3 ≤ c₁.length := hc₁.three_le_length
          rw [Walk.length_append, Walk.length_rotate, Walk.length_rotate] at hlen_app; omega
      have ht_eul : t.IsEulerian := ht.isEulerian_iff.mpr ht_edge
      have hu_supp : u ∈ t.support := ht_eul.mem_support_of_not_isIsolated hu_act
      exact ⟨t.rotate u hu_supp, isEulerian_rotate ht_eul hu_supp⟩

/-- Companion to `SimpleGraph.exists_closed_isEulerian_iff` phrased with `G = ⊥` in place of
`G.edgeSet = ∅`. -/
theorem exists_closed_isEulerian_iff_eq_bot_or_not_isIsolated [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} :
    (∃ p : G.Walk u u, p.IsEulerian) ↔
      G.IsActiveConnected ∧ (∀ w : V, Even (G.degree w)) ∧ (G = ⊥ ∨ ¬ G.IsIsolated u) := by
  rw [← edgeSet_eq_empty, exists_closed_isEulerian_iff]

/-- **Euler's unbasepointed closed circuit theorem**: `G` admits a closed Eulerian trail based at
some vertex `u : V` if and only if `V` is nonempty, `G` is actively connected, and every vertex of
`G` has even degree. -/
theorem exists_vertex_closed_isEulerian_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    (∃ (u : V) (p : G.Walk u u), p.IsEulerian) ↔
      Nonempty V ∧ G.IsActiveConnected ∧ ∀ w : V, Even (G.degree w) := by
  refine ⟨fun ⟨u, p, hp⟩ ↦ ⟨⟨u⟩, (exists_closed_isEulerian_iff.mp ⟨p, hp⟩).1,
    (exists_closed_isEulerian_iff.mp ⟨p, hp⟩).2.1⟩, fun ⟨⟨v₀⟩, hact, heven⟩ ↦ ?_⟩
  by_cases hempty : G.edgeSet = ∅
  · obtain ⟨p, hp⟩ := exists_closed_isEulerian_iff.mpr ⟨hact, heven, .inl hempty⟩
    exact ⟨v₀, p, hp⟩
  · obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hempty
    induction e using Sym2.ind with | _ u v =>
      have hu : ¬ G.IsIsolated u := fun h ↦ h v (G.mem_edgeSet.mp he)
      obtain ⟨p, hp⟩ := exists_closed_isEulerian_iff.mpr ⟨hact, heven, .inr hu⟩
      exact ⟨u, p, hp⟩

private def eulerAugment (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some x => x = u ∨ x = v
    | some x, none => x = u ∨ x = v
    | some x, some y => G.Adj x y
  symm := ⟨by rintro (_ | x) (_ | y); exacts [id, id, id, G.adj_symm]⟩
  loopless := ⟨by rintro (_ | x); exacts [id, G.loopless.irrefl x]⟩

private lemma eulerAugment_adj_none_none {G : SimpleGraph V} {u v : V} :
    ¬ (eulerAugment G u v).Adj none none := id

@[simp] private lemma eulerAugment_adj_none_some {G : SimpleGraph V} {u v x : V} :
    (eulerAugment G u v).Adj none (some x) ↔ x = u ∨ x = v := Iff.rfl

@[simp] private lemma eulerAugment_adj_some_none {G : SimpleGraph V} {u v x : V} :
    (eulerAugment G u v).Adj (some x) none ↔ x = u ∨ x = v := Iff.rfl

@[simp] private lemma eulerAugment_adj_some_some {G : SimpleGraph V} {u v x y : V} :
    (eulerAugment G u v).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

private instance instDecidableRelEulerAugmentAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (eulerAugment G u v).Adj
  | none, none => isFalse id
  | none, some x => inferInstanceAs (Decidable (x = u ∨ x = v))
  | some x, none => inferInstanceAs (Decidable (x = u ∨ x = v))
  | some x, some y => ‹DecidableRel G.Adj› x y

private lemma degree_eulerAugment_none [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    (eulerAugment G u v).degree none = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (eulerAugment G u v).neighborFinset none = {some u, some v} := by
    ext (_ | x) <;> simp [SimpleGraph.mem_neighborFinset]
  rw [hset, Finset.card_pair ((Option.some_injective V).ne hne)]

private lemma degree_eulerAugment_some [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v w : V) :
    (eulerAugment G u v).degree (some w) =
      G.degree w + if w = u ∨ w = v then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let S : Finset (Option V) := (G.neighborFinset w).map ⟨some, Option.some_injective V⟩
  by_cases hw : w = u ∨ w = v
  · have hset : (eulerAugment G u v).neighborFinset (some w) = insert none S := by
      ext (_ | y) <;> simp [S, SimpleGraph.mem_neighborFinset, hw]
    have hnot : none ∉ S := by simp [S]
    simp [hset, Finset.card_insert_of_notMem hnot, S, hw]
  · have hset : (eulerAugment G u v).neighborFinset (some w) = S := by
      ext (_ | y) <;> simp [S, SimpleGraph.mem_neighborFinset, hw]
    simp [hset, S, hw]

private lemma lift_walk_eulerAugment {G : SimpleGraph V} {u v : V} {z₁ z₂ : Option V}
    (w : (eulerAugment G u v).Walk z₁ z₂) :
    ∀ {a b : V}, z₁ = some a → z₂ = some b → (∀ e ∈ w.edges, none ∉ e) →
      ∃ w₀ : G.Walk a b, w₀.edges.map (Sym2.map some) = w.edges := by
  induction w with
  | nil =>
    intro a b hz₁ hz₂ _
    cases Option.some.inj (hz₁.symm.trans hz₂); exact ⟨.nil, rfl⟩
  | @cons _ z' _ hadj w' ih =>
    intro a b hz₁ hz₂ hno; subst hz₁
    cases z' with
    | none =>
      exact (hno s(some a, none) (List.mem_cons_self ..) (Sym2.mem_mk_right _ _)).elim
    | some c =>
      have hadj_ac : G.Adj a c := eulerAugment_adj_some_some.mp hadj
      obtain ⟨w₀', hw₀'⟩ := ih rfl hz₂ fun e he ↦ hno e (List.mem_cons_of_mem _ he)
      refine ⟨.cons hadj_ac w₀', ?_⟩
      rw [Walk.edges_cons, List.map_cons, hw₀']; rfl

/-- **Euler's open trail theorem**: for distinct vertices `u ≠ v` in a finite simple graph `G`,
there exists an Eulerian trail from `u` to `v` if and only if `G` is actively connected and the
set of odd-degree vertices of `G` is `{u, v}`. -/
theorem exists_open_isEulerian_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    (∃ p : G.Walk u v, p.IsEulerian) ↔
      G.IsActiveConnected ∧ {w : V | Odd (G.degree w)} = {u, v} := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨hp.isActiveConnected, ?_⟩, fun ⟨hact, hodd⟩ ↦ ?_⟩
  · ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      ← Nat.not_even_iff_odd, hp.even_degree_iff]
    tauto
  · have hu_odd : Odd (G.degree u) := by
      have : u ∈ ({u, v} : Set V) := Set.mem_insert u {v}; rwa [← hodd] at this
    have hv_odd : Odd (G.degree v) := by
      have : v ∈ ({u, v} : Set V) := Set.mem_insert_of_mem u rfl; rwa [← hodd] at this
    have hu_act : ¬ G.IsIsolated u := fun hiso ↦ by
      have h0 : G.degree u = 0 := by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        exact fun w hw ↦ hiso w ((G.mem_neighborFinset u w).mp hw)
      obtain ⟨k, hk⟩ := hu_odd; omega
    let G' := eulerAugment G u v
    have hadj_nu : G'.Adj none (some u) := eulerAugment_adj_none_some.mpr (.inl rfl)
    have hnone_act : ¬ G'.IsIsolated none := fun h ↦ h (some u) hadj_nu
    have hG'_even : ∀ z : Option V, Even (G'.degree z) := by
      rintro (_ | w)
      · rw [degree_eulerAugment_none hne]; exact even_two
      · rw [degree_eulerAugment_some]
        by_cases hw : w = u ∨ w = v
        · rcases hw with rfl | rfl
          · obtain ⟨k, hk⟩ := hu_odd; exact ⟨k + 1, by simp [hk]; omega⟩
          · obtain ⟨k, hk⟩ := hv_odd; exact ⟨k + 1, by simp [hk]; omega⟩
        · have hnot_odd : w ∉ {x : V | Odd (G.degree x)} := by
            rw [hodd]; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hw
          simpa [hw] using Nat.not_odd_iff_even.mp hnot_odd
    have hG'_reach_none : ∀ z : Option V, ¬ G'.IsIsolated z → G'.Reachable none z := by
      rintro (_ | w) hz
      · exact .rfl
      · by_cases hw : w = u ∨ w = v
        · exact (eulerAugment_adj_none_some.mpr hw).reachable
        · have hw_act : ¬ G.IsIsolated w := fun hiso ↦ hz fun y hy ↦ by
            cases y with
            | none => exact hw (eulerAugment_adj_some_none.mp hy)
            | some y₀ => exact hiso y₀ (eulerAugment_adj_some_some.mp hy)
          exact hadj_nu.reachable.trans
            ((hact hu_act hw_act).map ⟨some, eulerAugment_adj_some_some.mpr⟩)
    have hG'_act : G'.IsActiveConnected := fun z₁ z₂ hz₁ hz₂ ↦
      (hG'_reach_none z₁ hz₁).symm.trans (hG'_reach_none z₂ hz₂)
    obtain ⟨P, hP⟩ :=
      (exists_closed_isEulerian_iff (G := G') (u := none)).mpr ⟨hG'_act, hG'_even, .inr hnone_act⟩
    cases P with
    | nil =>
      have hmem := hP.mem_edges_iff.mpr (G'.mem_edgeSet.mpr hadj_nu); simp at hmem
    | @cons _ a₁ _ hadj₁ Q =>
      cases a₁ with
      | none => exact (eulerAugment_adj_none_none hadj₁).elim
      | some x₁ =>
        have hx₁ : x₁ = u ∨ x₁ = v := eulerAugment_adj_none_some.mp hadj₁
        cases hQrev : Q.reverse with
        | @cons _ a₂ _ hadj₂ R_rev =>
          cases a₂ with
          | none => exact (eulerAugment_adj_none_none hadj₂).elim
          | some x₂ =>
            have hx₂ : x₂ = u ∨ x₂ = v := eulerAugment_adj_none_some.mp hadj₂
            let R : G'.Walk (some x₁) (some x₂) := R_rev.reverse
            have hQ_perm : Q.edges.Perm (s(none, some x₂) :: R.edges) := by
              have h1 : Q.reverse.edges = s(none, some x₂) :: R_rev.edges := by rw [hQrev]; rfl
              have h2 : Q.edges.Perm Q.reverse.edges := by
                rw [Walk.edges_reverse]; exact (List.reverse_perm _).symm
              have h3 : R_rev.edges.Perm R.edges := by
                change R_rev.edges.Perm R_rev.reverse.edges
                rw [Walk.edges_reverse]; exact (List.reverse_perm _).symm
              exact h2.trans (h1 ▸ h3.cons _)
            have hP_perm :
                (Walk.cons hadj₁ Q).edges.Perm (s(none, some x₁) :: s(none, some x₂) :: R.edges) :=
              hQ_perm.cons _
            obtain ⟨hne_12_and_not1, hnot2, hR_nd⟩ :
                (s(none, some x₁) ∉ s(none, some x₂) :: R.edges) ∧
                  s(none, some x₂) ∉ R.edges ∧ R.edges.Nodup := by
              simpa only [List.nodup_cons] using hP_perm.nodup_iff.mp hP.isTrail.edges_nodup
            have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h ↦ hne_12_and_not1 (by simp [h])
            have hnot1 : s(none, some x₁) ∉ R.edges := fun h ↦
              hne_12_and_not1 (List.mem_cons_of_mem _ h)
            have hpair_eq : ({x₁, x₂} : Set V) = {u, v} := by
              rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
              · exact (hx₁_ne_x₂ (h1.trans h2.symm)).elim
              · rw [h1, h2]
              · rw [h1, h2, Set.pair_comm]
              · exact (hx₁_ne_x₂ (h1.trans h2.symm)).elim
            have hno_none : ∀ e ∈ R.edges, none ∉ e := fun e he hmem_none ↦ by
              have heG' : e ∈ G'.edgeSet := R.edges_subset_edgeSet he
              obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hmem_none
              cases z with
              | none => exact G'.not_isDiag_of_mem_edgeSet heG' rfl
              | some y =>
                have hy_uv : y = u ∨ y = v := eulerAugment_adj_none_some.mp (G'.mem_edgeSet.mp heG')
                have hy_12 : y = x₁ ∨ y = x₂ := by
                  have : y ∈ ({u, v} : Set V) := by simpa using hy_uv
                  rwa [← hpair_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this
                rcases hy_12 with rfl | rfl
                exacts [hnot1 he, hnot2 he]
            obtain ⟨w₀, hw₀⟩ := lift_walk_eulerAugment R rfl rfl hno_none
            have hw₀_trail : w₀.IsTrail := ⟨(hw₀ ▸ hR_nd).of_map⟩
            have hw₀_eul : w₀.IsEulerian := by
              refine hw₀_trail.isEulerian_of_forall_mem fun e heG ↦ ?_
              induction e using Sym2.ind with | _ a b =>
                have heG' : s(some a, some b) ∈ G'.edgeSet :=
                  G'.mem_edgeSet.mpr (eulerAugment_adj_some_some.mpr (G.mem_edgeSet.mp heG))
                have hmemP := hP_perm.mem_iff.mp (hP.mem_edges_iff.mpr heG')
                simp only [List.mem_cons] at hmemP
                have hmemR : s(some a, some b) ∈ R.edges :=
                  (hmemP.resolve_left (by simp)).resolve_left (by simp)
                rw [← hw₀] at hmemR
                exact (List.mem_map_of_injective
                  (Sym2.map.injective (Option.some_injective V))).mp hmemR
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
            exacts [(hx₁_ne_x₂ rfl).elim, ⟨w₀, hw₀_eul⟩,
              ⟨w₀.reverse, isEulerian_reverse hw₀_eul⟩, (hx₁_ne_x₂ rfl).elim]

/-- **Euler's general trail existence theorem**: a finite simple graph `G` admits an Eulerian trail
between some pair of (not necessarily distinct) vertices if and only if `V` is nonempty, `G` is
actively connected, and `G` has either `0` or `2` vertices of odd degree. -/
theorem exists_isEulerian_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    (∃ (u v : V) (p : G.Walk u v), p.IsEulerian) ↔
      Nonempty V ∧ G.IsActiveConnected ∧
        (Fintype.card {w : V | Odd (G.degree w)} = 0 ∨
          Fintype.card {w : V | Odd (G.degree w)} = 2) := by
  refine ⟨fun ⟨u, v, p, hp⟩ ↦ ⟨⟨u⟩, hp.isActiveConnected, hp.card_odd_degree⟩,
    fun ⟨hV, hact, hcard⟩ ↦ ?_⟩
  rcases hcard with h0 | h2
  · have heven : ∀ w : V, Even (G.degree w) := by
      have : IsEmpty {w : V | Odd (G.degree w)} := Fintype.card_eq_zero_iff.mp h0
      exact fun w ↦ Nat.not_odd_iff_even.mp fun hodd ↦
        IsEmpty.false (⟨w, hodd⟩ : {w : V | Odd (G.degree w)})
    obtain ⟨u, p, hp⟩ := exists_vertex_closed_isEulerian_iff.mpr ⟨hV, hact, heven⟩
    exact ⟨u, u, p, hp⟩
  · rw [← Set.toFinset_card] at h2
    obtain ⟨u, v, hne, hfin⟩ := Finset.card_eq_two.mp h2
    have hset : {w : V | Odd (G.degree w)} = {u, v} := by
      simpa only [Set.coe_toFinset, Finset.coe_insert, Finset.coe_singleton] using
        congrArg (fun s : Finset V ↦ (s : Set V)) hfin
    obtain ⟨p, hp⟩ := (exists_open_isEulerian_iff hne).mpr ⟨hact, hset⟩
    exact ⟨u, v, p, hp⟩

end EulerianCharacterization

section SeparationWitnesses

/-- Separation witness `cycleGraph 4` ($C_4$): actively connected, even degree at every vertex,
admits a finite cycle decomposition, and admits a closed Eulerian circuit based at `0`. -/
theorem eulerian_witness_cycleGraph_four :
    (cycleGraph 4).IsActiveConnected ∧
    (∀ w : Fin 4, Even ((cycleGraph 4).degree w)) ∧
    (cycleGraph 4).HasCycleDecomposition ∧
    ∃ p : (cycleGraph 4).Walk 0 0, p.IsEulerian := by
  have hact : (cycleGraph 4).IsActiveConnected :=
    (connected_cycleGraph_add_one (n := 3)).isActiveConnected
  have heven : ∀ w : Fin 4, Even ((cycleGraph 4).degree w) := fun w ↦ by
    rw [cycleGraph_degree_three_le]; exact even_two
  have h0 : ¬ (cycleGraph 4).IsIsolated 0 := fun h ↦ h 1 (by decide)
  exact ⟨hact, heven, forall_even_degree_iff_hasCycleDecomposition.mp heven,
    exists_closed_isEulerian_iff.mpr ⟨hact, heven, .inr h0⟩⟩

/-- Separation witness `⊤ : SimpleGraph (Fin 4)` ($K_4$): connected with `4` odd-degree vertices,
hence admitting neither a cycle decomposition nor any Eulerian trail. -/
theorem eulerian_witness_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
    Fintype.card {w : Fin 4 | Odd ((⊤ : SimpleGraph (Fin 4)).degree w)} = 4 ∧
    ¬ (⊤ : SimpleGraph (Fin 4)).HasCycleDecomposition ∧
    ¬ ∃ (u v : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u v), p.IsEulerian := by
  have hcard : Fintype.card {w : Fin 4 | Odd ((⊤ : SimpleGraph (Fin 4)).degree w)} = 4 := by decide
  refine ⟨connected_top, hcard, ?_, ?_⟩
  · rw [← forall_even_degree_iff_hasCycleDecomposition]; intro hev
    have hdeg0 : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by decide
    have h0 := hev 0; rw [hdeg0] at h0
    exact Nat.not_even_iff_odd.mpr ⟨1, rfl⟩ h0
  · rw [exists_isEulerian_iff, hcard]; omega

/-- Separation witness `pathGraph 4` ($P_4$): actively connected with odd-degree vertex set
`{0, 3}`, admitting an open Eulerian trail from `0` to `3`, no closed Eulerian circuit, and no
cycle decomposition. -/
theorem eulerian_witness_pathGraph_four :
    (pathGraph 4).IsActiveConnected ∧
    {w : Fin 4 | Odd ((pathGraph 4).degree w)} = {0, 3} ∧
    (∃ p : (pathGraph 4).Walk 0 3, p.IsEulerian) ∧
    (¬ ∃ (u : Fin 4) (p : (pathGraph 4).Walk u u), p.IsEulerian) ∧
    ¬ (pathGraph 4).HasCycleDecomposition := by
  have hact : (pathGraph 4).IsActiveConnected := (connected_pathGraph_add_one 3).isActiveConnected
  have hodd : {w : Fin 4 | Odd ((pathGraph 4).degree w)} = {0, 3} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases w <;> decide
  have hnot_even : ¬ ∀ w : Fin 4, Even ((pathGraph 4).degree w) := fun hev ↦ by
    have h0 : (0 : Fin 4) ∈ {w : Fin 4 | Odd ((pathGraph 4).degree w)} := by
      rw [hodd]; exact Set.mem_insert 0 {3}
    exact Nat.not_even_iff_odd.mpr h0 (hev 0)
  refine ⟨hact, hodd, (exists_open_isEulerian_iff (by decide : (0 : Fin 4) ≠ 3)).mpr ⟨hact, hodd⟩,
    ?_, ?_⟩
  · rw [exists_vertex_closed_isEulerian_iff]; exact fun ⟨_, _, hev⟩ ↦ hnot_even hev
  · rw [← forall_even_degree_iff_hasCycleDecomposition]; exact hnot_even

/-- Separation witness `cycleGraph 3 ⊕g cycleGraph 3` ($C_3 \sqcup C_3$): every vertex has even
degree (`2`) and the graph admits a finite cycle decomposition, yet fails active connectivity and
admits no Eulerian trail. -/
theorem eulerian_witness_sum_cycleGraph_three :
    (∀ w : Fin 3 ⊕ Fin 3, Even ((cycleGraph 3 ⊕g cycleGraph 3).degree w)) ∧
    (cycleGraph 3 ⊕g cycleGraph 3).HasCycleDecomposition ∧
    ¬ (cycleGraph 3 ⊕g cycleGraph 3).IsActiveConnected ∧
    ¬ ∃ (u v : Fin 3 ⊕ Fin 3)
        (p : (cycleGraph 3 ⊕g cycleGraph 3).Walk u v), p.IsEulerian := by
  have heven : ∀ (w : Fin 3 ⊕ Fin 3)
      {inst : Fintype ((cycleGraph 3 ⊕g cycleGraph 3).neighborSet w)},
      Even (@degree _ (cycleGraph 3 ⊕g cycleGraph 3) w inst) := by
    rintro (i | i) inst <;> simp [degree_sum_inl, degree_sum_inr, cycleGraph_degree_three_le]
  have hnot_act : ¬ (cycleGraph 3 ⊕g cycleGraph 3).IsActiveConnected := fun hact ↦
    not_reachable_sum_inl_inr 0 0 (hact
      (fun h ↦ h (.inl 1) (sum_adj_inl.mpr (by decide)))
      (fun h ↦ h (.inr 1) (sum_adj_inr.mpr (by decide))))
  refine ⟨fun w ↦ heven w, forall_even_degree_iff_hasCycleDecomposition.mp fun w ↦ heven w,
    hnot_act, ?_⟩
  rw [exists_isEulerian_iff]; exact fun ⟨_, hact, _⟩ ↦ hnot_act hact

end SeparationWitnesses

end SimpleGraph
