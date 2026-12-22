/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.CactusGraph.Attach
public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Block Graphs, Geodesic Convexity, and Mutual-Visibility Bounds

Foundational theory of block graphs (clique trees), geodesic convexity of vertex subsets and
subgraphs, Cartesian-product layer convexity, the finite mutual-visibility number $\mu(G)$, leaf and
universal-vertex mutual visibility, and the non-cut-vertex upper bound and exact block-graph/tree
mutual-visibility formulas on `SimpleGraph V`, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Block graphs (`PaperLib.SimpleGraph.IsBlockGraph`)**: connected simple graphs every block of
   which is a clique, isomorphism invariance, trees and complete graphs as block graphs, chordality
   of block graphs, and shortest-path cut-vertex separation at distance at least `3`.
2. **Geodesic convexity of vertex subsets (`PaperLib.SimpleGraph.IsConvexSet`)**: closure under
   intersections, distance characterization, induced connectivity, metric preservation (`edist` and
   `dist`), mutual-visibility transfer
   `PaperLib.SimpleGraph.IsConvexSet.isMutualVisible_induce_iff`,
   and isomorphism invariance.
3. **Geodesic convexity of subgraphs (`PaperLib.SimpleGraph.Subgraph.IsConvex`)**: inducedness,
   equivalence with `H.IsInduced ∧ IsConvexSet G H.verts`, connectivity, metric preservation, and
   mutual-visibility transfer.
4. **Cartesian product convexity**: binary and finite-indexed Cartesian products of convex sets,
   `G`-layers, `H`-layers, coordinate fibers, and convex `4`-cycles in `G □ H`.
5. **Mutual-visibility number (`PaperLib.SimpleGraph.mutualVisibilityNumber`) & leaves**: maximum
   cardinality of a finite mutual-visibility set, finiteness bounds, isomorphism invariance, leaf
   characterizations (`SimpleGraph.leafSet`), and tree leaf mutual visibility.
6. **Non-cut upper bound, block-graph visibility, and universal vertices**:
   `PaperLib.SimpleGraph.Connected.mutualVisibilityNumber_le_ncard_nonCutVerts`, block-graph
   mutual visibility and exact formula `mu(G) = |N(G)|`, tree leaf formula `mu(T) = |L(T)|`, and
   universal-vertex complement mutual visibility.
7. **Concrete witnesses**: `pathGraph 3`, `completeGraph (Fin 3)`, `twoTriangleCactus`,
   `cycleGraph 4`, `cycleGraph 5`, `pathGraph 3 □ pathGraph 3`, and `pathGraph 4`.

## Main definitions

- `PaperLib.SimpleGraph.IsBlockGraph`: connected simple graphs whose blocks are cliques.
- `PaperLib.SimpleGraph.IsConvexSet`: geodesically convex vertex subsets.
- `PaperLib.SimpleGraph.Subgraph.IsConvex`: geodesically convex subgraphs.
- `PaperLib.SimpleGraph.mutualVisibilityNumber`: maximum cardinality of a finite
  mutual-visibility set (totalized to `0` if unbounded).

## Main results

- **Block graphs**: `PaperLib.SimpleGraph.isBlockGraph_def`,
  `PaperLib.SimpleGraph.isBlockGraph_iff`, `PaperLib.SimpleGraph.IsBlockGraph.connected`,
  `PaperLib.SimpleGraph.IsBlockGraph.isClique_of_isBlock`,
  `PaperLib.SimpleGraph.Iso.isBlockGraph_iff`, `PaperLib.SimpleGraph.IsTree.isBlockGraph`,
  `PaperLib.SimpleGraph.isBlockGraph_completeGraph`, `PaperLib.SimpleGraph.isBlockGraph_top`,
  `PaperLib.SimpleGraph.IsBlockGraph.isChordal`,
  `PaperLib.SimpleGraph.IsBlockGraph.exists_isBlock_adj_isCutVertex_of_two_lt_dist`.
- **Vertex-subset convexity**: `PaperLib.SimpleGraph.isConvexSet_def`,
  `PaperLib.SimpleGraph.isConvexSet_iff`, `PaperLib.SimpleGraph.isConvexSet_empty`,
  `PaperLib.SimpleGraph.isConvexSet_singleton`, `PaperLib.SimpleGraph.isConvexSet_univ`,
  `PaperLib.SimpleGraph.IsConvexSet.inter`, `PaperLib.SimpleGraph.IsConvexSet.iInter`,
  `PaperLib.SimpleGraph.isConvexSet_iff_edist_add_edist`,
  `PaperLib.SimpleGraph.isConvexSet_pair_of_adj`,
  `PaperLib.SimpleGraph.IsConvexSet.connected_induce`,
  `PaperLib.SimpleGraph.IsConvexSet.edist_induce`, `PaperLib.SimpleGraph.IsConvexSet.dist_induce`,
  `PaperLib.SimpleGraph.IsConvexSet.isMutualVisible_induce_iff`,
  `PaperLib.SimpleGraph.Iso.isConvexSet_image_iff`,
  `PaperLib.SimpleGraph.Iso.isConvexSet_preimage_iff`.
- **Subgraph convexity**: `PaperLib.SimpleGraph.Subgraph.isConvex_def`,
  `PaperLib.SimpleGraph.Subgraph.isConvex_iff`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.isInduced`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.isConvexSet_verts`,
  `PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.connected`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.edist_coe`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.dist_coe`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.isMutualVisible_coe_iff`.
- **Cartesian products & layers**: `PaperLib.SimpleGraph.IsConvexSet.boxProd`,
  `PaperLib.SimpleGraph.IsConvexSet.piBoxProd`,
  `PaperLib.SimpleGraph.isConvexSet_range_boxProdLeft`,
  `PaperLib.SimpleGraph.isConvexSet_range_boxProdRight`,
  `PaperLib.SimpleGraph.isConvexSet_piBoxProd_fiber`,
  `PaperLib.SimpleGraph.isConvexSet_boxProd_pair`.
- **Mutual-visibility number & bounds**: `PaperLib.SimpleGraph.mutualVisibilityNumber_def`,
  `PaperLib.SimpleGraph.IsMutualVisibilitySet.card_le_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_le_card`,
  `PaperLib.SimpleGraph.Iso.mutualVisibilityNumber_eq`,
  `PaperLib.SimpleGraph.mem_leafSet_iff_encard_eq_one`,
  `PaperLib.SimpleGraph.leafSet_eq_encard_eq_one`,
  `PaperLib.SimpleGraph.mem_leafSet_iff_degree_eq_one`,
  `PaperLib.SimpleGraph.Iso.leafSet_image`, `PaperLib.SimpleGraph.isMutualVisible_leafSet`,
  `PaperLib.SimpleGraph.IsTree.isMutualVisibilitySet_leafSet`,
  `PaperLib.SimpleGraph.Connected.mutualVisibilityNumber_le_ncard_nonCutVerts`,
  `PaperLib.SimpleGraph.IsBlockGraph.isMutualVisible_nonCutVerts`,
  `PaperLib.SimpleGraph.IsBlockGraph.isMutualVisibilitySet_nonCutVerts`,
  `PaperLib.SimpleGraph.IsBlockGraph.mutualVisibilityNumber_eq_ncard_nonCutVerts`,
  `PaperLib.SimpleGraph.IsTree.leafSet_eq_nonCutVerts_of_nontrivial`,
  `PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet`,
  `PaperLib.SimpleGraph.IsUniversal.isMutualVisible_sdiff_singleton`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.isBlockGraph_pathGraph_three`,
  `PaperLib.SimpleGraph.isBlockGraph_completeGraph_fin_three`,
  `PaperLib.SimpleGraph.isBlockGraph_twoTriangleCactus`,
  `PaperLib.SimpleGraph.not_isBlockGraph_cycleGraph_four`,
  `PaperLib.SimpleGraph.isConvexSet_cycleGraph_five_zero_one_two`,
  `PaperLib.SimpleGraph.not_isConvexSet_cycleGraph_five_zero_two`,
  `PaperLib.SimpleGraph.not_isConvexSet_cycleGraph_four_zero_one_two`,
  `PaperLib.SimpleGraph.isConvexSet_pathGraph_three_boxProd_layer`,
  `PaperLib.SimpleGraph.isConvexSet_pathGraph_three_boxProd_square`,
  `PaperLib.SimpleGraph.isBlockGraph_pathGraph_four`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_pathGraph_four`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_completeGraph_fin_three`.

## References

- H.-J. Bandelt and H. M. Mulder, "Distance-hereditary graphs," *J. Combin. Theory Ser. B* **41**
  (1986), no. 2, 182–208, `doi:10.1016/0095-8956(86)90043-2`.
- A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*, SIAM Monographs on
  Discrete Mathematics and Applications, SIAM, Philadelphia, PA, 1999,
  `doi:10.1137/1.9780898719796`.
- P. Buneman, "A characterisation of rigid circuit graphs," *Discrete Math.* **9** (1974), no. 3,
  205–212, `doi:10.1016/0012-365x(74)90002-8`.
- S. Cicerone, G. Di Stefano, and S. Klavžar, "On the mutual visibility in Cartesian products and
  triangle-free graphs," *Appl. Math. Comput.* **441** (2023), 127619,
  `doi:10.1016/j.amc.2022.127619`.
- G. Di Stefano, "Mutual visibility in graphs," *Appl. Math. Comput.* **419** (2022), 126850,
  `doi:10.1016/j.amc.2021.126850`.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, Berlin,
  2017, `doi:10.1007/978-3-662-53622-3`.
- M. Farber, "Bridged graphs and geodesic convexity," *Discrete Math.* **66** (1987), no. 3,
  249–257, `doi:10.1016/0012-365x(87)90100-2`.
- R. H. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., Discrete
  Mathematics and Its Applications, CRC Press, Boca Raton, FL, 2011, `doi:10.1201/b10959`.
- F. Harary, "A characterization of block-graphs," *Canad. Math. Bull.* **6** (1963), no. 1,
  1–6, `doi:10.4153/cmb-1963-001-x`.
* Aida Abiad, Carme Alvarez, Arnau Messegué, *The Diameter of Sum Basic Equilibria Games*,
  arXiv:2304.12795 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

/-! ### 1. Block Graphs -/

section BlockGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph is a **block graph** (or clique tree) if it is connected and every block
(`SimpleGraph.IsBlock`) is a clique. -/
@[expose]
def IsBlockGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBlockGraph`. -/
theorem isBlockGraph_def (G : SimpleGraph V) :
    IsBlockGraph G = (G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsBlockGraph`. -/
@[grind =]
theorem isBlockGraph_iff :
    IsBlockGraph G ↔ G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B :=
  Iff.rfl

/-- Every block graph is connected. -/
theorem IsBlockGraph.connected (hG : IsBlockGraph G) : G.Connected :=
  hG.1

/-- Every block of a block graph is a clique. -/
theorem IsBlockGraph.isClique_of_isBlock (hG : IsBlockGraph G) {B : Set V} (hB : G.IsBlock B) :
    G.IsClique B :=
  hG.2 B hB

private lemma isBlockGraph_of_iso (e : G ≃g H) (hG : IsBlockGraph G) : IsBlockGraph H := by
  refine ⟨e.connected_iff.mp hG.1, fun C hC ↦ ?_⟩
  have hB : G.IsBlock (e.symm '' C) := (e.symm.isBlock_image_iff (B := C)).mpr hC
  have hcl : G.IsClique (e.symm '' C) := hG.isClique_of_isBlock hB
  intro x hx y hy hxy
  exact e.symm.map_adj_iff.mp (hcl (Set.mem_image_of_mem e.symm hx)
    (Set.mem_image_of_mem e.symm hy) (e.symm.injective.ne hxy))

/-- Being a block graph is invariant under graph isomorphism. -/
theorem Iso.isBlockGraph_iff (e : G ≃g H) : IsBlockGraph H ↔ IsBlockGraph G :=
  ⟨isBlockGraph_of_iso e.symm, isBlockGraph_of_iso e⟩

/-- Every tree is a block graph. -/
theorem IsTree.isBlockGraph (hT : G.IsTree) : IsBlockGraph G := by
  refine ⟨hT.connected, fun B hB ↦ ?_⟩
  by_cases hsub : B.Subsingleton
  · exact hsub.pairwise _
  · obtain ⟨u, v, hadj, rfl⟩ :=
      hT.isAcyclic.exists_adj_pair_of_isBlock hB (Set.not_subsingleton_iff.mp hsub)
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact (Set.mem_singleton_iff.mp hy) ▸ hadj
    · exact (Set.mem_singleton_iff.mp hx) ▸ hadj.symm
    · exact (hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim

/-- Every complete graph on a nonempty vertex type is a block graph. -/
theorem isBlockGraph_completeGraph [Nonempty V] : IsBlockGraph (completeGraph V) :=
  ⟨connected_top, fun _ _ _ _ _ _ hxy ↦ hxy⟩

/-- Every complete graph `⊤` on a nonempty vertex type is a block graph. -/
theorem isBlockGraph_top [Nonempty V] : IsBlockGraph (⊤ : SimpleGraph V) :=
  isBlockGraph_completeGraph

private lemma connected_and_not_isCutVertex_of_isCycle {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    (G.induce {x | x ∈ c.support}).Connected ∧
      ∀ v : ↑({x | x ∈ c.support} : Set V), ¬(G.induce {x | x ∈ c.support}).IsCutVertex v := by
  have hv := hc.isVertexConnected_two_toSubgraph
  have hbi := isVertexConnected_two_iff.mp hv
  let S : Set V := {x | x ∈ c.support}
  let f : c.toSubgraph.coe →g G.induce S :=
    { toFun x := ⟨x.val, c.mem_verts_toSubgraph.mp x.property⟩
      map_rel' h := c.toSubgraph.adj_sub h }
  have hfsurj : Function.Surjective f :=
    fun ⟨y, hy⟩ ↦ ⟨⟨y, c.mem_verts_toSubgraph.mpr hy⟩, rfl⟩
  refine ⟨hbi.2.1.map f hfsurj, fun v hvcut ↦ ?_⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hvcut
  obtain ⟨a, b, hav, hbv, -, hall⟩ := hvcut
  let a' : c.toSubgraph.verts := ⟨a.val, c.mem_verts_toSubgraph.mpr a.property⟩
  let b' : c.toSubgraph.verts := ⟨b.val, c.mem_verts_toSubgraph.mpr b.property⟩
  let v' : c.toSubgraph.verts := ⟨v.val, c.mem_verts_toSubgraph.mpr v.property⟩
  have hav' : a' ≠ v' := fun h ↦
    hav (Subtype.ext (congrArg (Subtype.val : c.toSubgraph.verts → V) h))
  have hbv' : b' ≠ v' := fun h ↦
    hbv (Subtype.ext (congrArg (Subtype.val : c.toSubgraph.verts → V) h))
  obtain ⟨q, hq⟩ := (hbi.2.1 a' b').exists_walk_notMem_support_of_not_isCutVertex
    (hbi.2.2 v') hav' hbv'
  have hvmem := hall ((q.map f).copy rfl rfl)
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hvmem
  obtain ⟨y, hy, hy_eq⟩ := hvmem
  have hy_eq' : y = v' :=
    Subtype.ext (congrArg (Subtype.val : S → V) hy_eq)
  exact hq (hy_eq' ▸ hy)

/-- Every block graph is chordal. -/
theorem IsBlockGraph.isChordal (hG : IsBlockGraph G) : G.IsChordal := by
  intro u c hc hlen hcl
  obtain ⟨hconn, hcut⟩ := connected_and_not_isCutVertex_of_isCycle hc
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset hconn hcut
  have hclB : G.IsClique B := hG.isClique_of_isBlock hB
  obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  have huB : u ∈ B := hSB c.start_mem_support
  have h2B : c.getVert 2 ∈ B := hSB (c.getVert_mem_support 2)
  have hadj : G.Adj u (c.getVert 2) := hclB huB h2B hne
  exact hnotMem (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) hadj)

/-- In a block graph, if two vertices lie at distance at least `3`, then there exist a block `B`
and two adjacent cut vertices `u₁, u₂ ∈ B` of `G` (along any shortest path). -/
theorem IsBlockGraph.exists_isBlock_adj_isCutVertex_of_two_lt_dist (hG : IsBlockGraph G)
    {x y : V} (hxy : 2 < G.dist x y) :
    ∃ (B : Set V) (u₁ u₂ : V), G.IsBlock B ∧ u₁ ∈ B ∧ u₂ ∈ B ∧ G.Adj u₁ u₂ ∧
      G.IsCutVertex u₁ ∧ G.IsCutVertex u₂ := by
  obtain ⟨p, _, hlen⟩ := hG.connected.exists_path_of_dist x y
  cases p with
  | nil => simp only [Walk.length_nil] at hlen; rw [← hlen] at hxy; omega
  | @cons _ v₁ _ h₀₁ p₁ =>
    cases p₁ with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; rw [← hlen] at hxy; omega
    | @cons _ v₂ _ h₁₂ p₂ =>
      cases p₂ with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; rw [← hlen] at hxy; omega
      | @cons _ v₃ _ h₂₃ p₃ =>
        have hadj₀₁ : G.Adj x v₁ := h₀₁
        have hadj₁₂ : G.Adj v₁ v₂ := h₁₂
        have hadj₂₃ : G.Adj v₂ v₃ := h₂₃
        obtain ⟨B₁, hB₁, hv₀₁⟩ := hadj₀₁.exists_isBlock_superset_pair
        obtain ⟨B, hB, hv₁₂⟩ := hadj₁₂.exists_isBlock_superset_pair
        obtain ⟨B₂, hB₂, hv₂₃⟩ := hadj₂₃.exists_isBlock_superset_pair
        have hnadj₀₂ : ¬G.Adj x v₂ := fun hadj ↦ by
          have hle := dist_le (Walk.cons hadj (Walk.cons h₂₃ p₃))
          simp only [Walk.length_cons] at hle hlen
          omega
        have hnadj₁₃ : ¬G.Adj v₁ v₃ := fun hadj ↦ by
          have hle := dist_le (Walk.cons h₀₁ (Walk.cons hadj p₃))
          simp only [Walk.length_cons] at hle hlen
          omega
        have hne₀₂ : x ≠ v₂ := fun heq ↦ by
          have hle := dist_le ((Walk.cons h₂₃ p₃).copy heq.symm rfl)
          simp only [Walk.length_copy, Walk.length_cons] at hle hlen
          omega
        have hne₁₃ : v₁ ≠ v₃ := fun heq ↦ by
          have hle := dist_le (Walk.cons h₀₁ (p₃.copy heq.symm rfl))
          simp only [Walk.length_cons, Walk.length_copy] at hle hlen
          omega
        have hB₁B : B₁ ≠ B := fun heq ↦ hnadj₀₂ (hG.isClique_of_isBlock hB
          (heq ▸ hv₀₁ (Set.mem_insert _ _)) (hv₁₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          hne₀₂)
        have hBB₂ : B ≠ B₂ := fun heq ↦ hnadj₁₃ (hG.isClique_of_isBlock hB
          (hv₁₂ (Set.mem_insert _ _)) (heq ▸ hv₂₃ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          hne₁₃)
        refine ⟨B, v₁, v₂, hB, hv₁₂ (Set.mem_insert _ _),
          hv₁₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hadj₁₂, ?_, ?_⟩
        · exact hB₁.isCutVertex_of_ne hB hB₁B
            (hv₀₁ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (hv₁₂ (Set.mem_insert _ _))
        · exact hB.isCutVertex_of_ne hB₂ hBB₂
            (hv₁₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (hv₂₃ (Set.mem_insert _ _))

end BlockGraph

/-! ### 6. Geodesic Convexity of Vertex Subsets -/

section ConvexSet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex subset `S : Set V` is *geodesically convex* (convex) in `G` if every vertex on any
shortest walk between two vertices of `S` belongs to `S`. -/
@[expose]
def IsConvexSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
    ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → ∀ z ∈ p.support, z ∈ S

/-- Definitional expansion of `PaperLib.SimpleGraph.IsConvexSet`. -/
lemma isConvexSet_def (G : SimpleGraph V) (S : Set V) :
    IsConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
        ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → ∀ z ∈ p.support, z ∈ S :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsConvexSet`. -/
@[grind =]
theorem isConvexSet_iff {S : Set V} :
    IsConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
        ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → ∀ z ∈ p.support, z ∈ S :=
  Iff.rfl

/-- The empty vertex set is geodesically convex in every simple graph. -/
theorem isConvexSet_empty (G : SimpleGraph V) : IsConvexSet G ∅ :=
  fun _ _ hu ↦ hu.elim

/-- Every singleton vertex set is geodesically convex in every simple graph. -/
theorem isConvexSet_singleton (G : SimpleGraph V) (v : V) : IsConvexSet G {v} := by
  intro u w hu hw p hlen z hz
  rw [Set.mem_singleton_iff] at hu hw
  subst hu hw
  cases p with
  | nil => simpa using hz
  | cons _ _ => simp at hlen

/-- The full vertex set `Set.univ` is geodesically convex in every simple graph. -/
theorem isConvexSet_univ (G : SimpleGraph V) : IsConvexSet G Set.univ :=
  fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _

/-- The intersection of two geodesically convex sets is geodesically convex. -/
theorem IsConvexSet.inter {S T : Set V} (hS : IsConvexSet G S) (hT : IsConvexSet G T) :
    IsConvexSet G (S ∩ T) :=
  fun _ _ hu hv p hlen z hz ↦ ⟨hS hu.1 hv.1 p hlen z hz, hT hu.2 hv.2 p hlen z hz⟩

/-- Any indexed intersection of geodesically convex sets is geodesically convex. -/
theorem IsConvexSet.iInter {ι : Sort*} {S : ι → Set V} (hS : ∀ i, IsConvexSet G (S i)) :
    IsConvexSet G (⋂ i, S i) := fun _ _ hu hv p hlen z hz ↦ by
  rw [Set.mem_iInter] at hu hv ⊢
  exact fun i ↦ hS i (hu i) (hv i) p hlen z hz

/-- Metric characterization of geodesic convexity via `G.edist u z + G.edist z v = G.edist u v`. -/
theorem isConvexSet_iff_edist_add_edist {S : Set V} :
    IsConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.Reachable u v →
        ∀ z : V, G.edist u z + G.edist z v = G.edist u v → z ∈ S := by
  refine ⟨fun hS u v hu hv hr z hsum ↦ ?_, fun h u v hu hv p hlen z hz ↦ ?_⟩
  · have hne_uv : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr hr
    have hne_uz : G.edist u z ≠ ⊤ := fun htop ↦ hne_uv (by simp [← hsum, htop])
    have hne_zv : G.edist z v ≠ ⊤ := fun htop ↦ hne_uv (by simp [← hsum, htop])
    obtain ⟨p₁, hp₁⟩ := exists_walk_of_edist_ne_top hne_uz
    obtain ⟨p₂, hp₂⟩ := exists_walk_of_edist_ne_top hne_zv
    have hlen : ((p₁.append p₂).length : ℕ∞) = G.edist u v := by
      rw [Walk.length_append, Nat.cast_add, hp₁, hp₂, hsum]
    exact hS hu hv (p₁.append p₂) hlen z
      ((Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support))
  · obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
    have hsum : G.edist u z + G.edist z v = G.edist u v := by
      refine le_antisymm ?_ G.edist_triangle
      calc G.edist u z + G.edist z v
          ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) := add_le_add (edist_le p₁) (edist_le p₂)
        _ = ((p₁.append p₂).length : ℕ∞) := by rw [Walk.length_append, Nat.cast_add]
        _ = G.edist u v := hlen
    exact h hu hv ⟨p₁.append p₂⟩ z hsum

/-- Any pair of adjacent vertices `{u, v}` is geodesically convex. -/
theorem isConvexSet_pair_of_adj {u v : V} (hadj : G.Adj u v) : IsConvexSet G {u, v} := by
  intro a b ha hb p hlen z hz
  rcases eq_or_ne a b with rfl | hab
  · cases p with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    | cons _ _ => simp at hlen
  · have hadj_ab : G.Adj a b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab
    have hlen1 : p.length = 1 := by
      rw [edist_eq_one_iff_adj.mpr hadj_ab] at hlen
      exact Nat.cast_injective hlen
    cases p with
    | nil => simp at hlen1
    | @cons _ w _ h₁ q =>
      cases q with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl <;> assumption
      | cons _ _ => simp at hlen1

/-- A nonempty convex subset of a connected graph induces a connected graph. -/
theorem IsConvexSet.connected_induce {S : Set V} (hS : IsConvexSet G S) (hG : G.Connected)
    (hne : S.Nonempty) : (G.induce S).Connected := by
  refine (connected_iff (G.induce S)).mpr ⟨fun u v ↦ ?_, hne.coe_sort⟩
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_edist u.val v.val
  exact ⟨p.induce S (fun z hz ↦ hS u.property v.property p hp z hz)⟩

/-- Every convex subset is isometrically embedded for `SimpleGraph.edist`. -/
theorem IsConvexSet.edist_induce {S : Set V} (hS : IsConvexSet G S) (u v : S) :
    (G.induce S).edist u v = G.edist u.val v.val := by
  refine le_antisymm ?_ ((Embedding.induce S).toHom.edist_le u v)
  by_cases hr : G.Reachable u.val v.val
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    have hsupp : ∀ z ∈ p.support, z ∈ S := hS u.property v.property p hp
    have hle : (G.induce S).edist u v ≤ ((p.induce S hsupp).length : ℕ∞) :=
      edist_le (p.induce S hsupp)
    have hmap : ((p.induce S hsupp).map (Embedding.induce S).toHom).length = p.length :=
      congrArg Walk.length (Walk.map_induce p hsupp)
    rw [Walk.length_map] at hmap
    rwa [hmap, hp] at hle
  · rw [edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Every convex subset is isometrically embedded for `SimpleGraph.dist`. -/
theorem IsConvexSet.dist_induce {S : Set V} (hS : IsConvexSet G S) (u v : S) :
    (G.induce S).dist u v = G.dist u.val v.val := by
  rw [_root_.SimpleGraph.dist, _root_.SimpleGraph.dist, IsConvexSet.edist_induce hS]

private lemma Walk.map_induce_val {S : Set V} {u v : S} (q : (G.induce S).Walk u v) :
    ∃ p : G.Walk u.val v.val, p.length = q.length ∧
      p.internalVertices = q.internalVertices.map Subtype.val :=
  ⟨q.map (Embedding.induce S).toHom, Walk.length_map _ q, Walk.internalVertices_map _ q⟩

/-- Mutual visibility between two vertices of a convex subset `S` coincides in `G.induce S` and
in `G`. -/
theorem IsConvexSet.isMutualVisible_induce_iff {S X : Set V} (hS : IsConvexSet G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce S).IsMutualVisible (Subtype.val ⁻¹' X) ⟨u, hu⟩ ⟨v, hv⟩ ↔
      G.IsMutualVisible X u v := by
  refine ⟨fun ⟨q, hlen, hint⟩ ↦ ?_, fun ⟨p, hlen, hint⟩ ↦ ?_⟩
  · obtain ⟨p, hplen, hpint⟩ := Walk.map_induce_val q
    refine ⟨p, ?_, fun z hz hzX ↦ ?_⟩
    · rw [hplen, hlen, IsConvexSet.edist_induce hS ⟨u, hu⟩ ⟨v, hv⟩]
    · rw [hpint, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hint y hy hzX
  · have hsupp : ∀ z ∈ p.support, z ∈ S := hS hu hv p hlen
    let q : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩ := p.induce S hsupp
    have hmap : q.map (Embedding.induce S).toHom = p := Walk.map_induce p hsupp
    refine ⟨q, ?_, fun y hy hyX ↦ ?_⟩
    · have hlenq : q.length = p.length :=
        (Walk.length_map _ q).symm.trans (congrArg Walk.length hmap)
      rw [hlenq, hlen, IsConvexSet.edist_induce hS ⟨u, hu⟩ ⟨v, hv⟩]
    · have hy' : y.val ∈ (q.map (Embedding.induce S).toHom).internalVertices := by
        rw [Walk.internalVertices_map]
        exact List.mem_map_of_mem hy
      rw [hmap] at hy'
      exact hint y.val hy' hyX

/-- Graph isomorphisms preserve and reflect geodesic convexity under direct image. -/
theorem Iso.isConvexSet_image_iff (e : G ≃g H) {S : Set V} :
    IsConvexSet H (e '' S) ↔ IsConvexSet G S := by
  refine ⟨fun h u v hu hv p hlen z hz ↦ ?_, fun h u' v' hu' hv' q hlen z' hz' ↦ ?_⟩
  · have hz_img : e z ∈ (p.map e.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hz
    have hlen' : ((p.map e.toHom).length : ℕ∞) = H.edist (e u) (e v) := by
      rw [Walk.length_map, hlen, e.edist_eq]
    obtain ⟨w, hw, hwe⟩ := h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (p.map e.toHom) hlen' (e z) hz_img
    exact e.injective hwe ▸ hw
  · obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨v, hv, rfl⟩ := hv'
    let p : G.Walk u v := (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    have hlen' : (p.length : ℕ∞) = G.edist u v := by
      rw [Walk.length_copy, Walk.length_map, hlen, e.edist_eq]
    have hz_p : e.symm z' ∈ p.support := by
      rw [Walk.support_copy, Walk.support_map]
      exact List.mem_map_of_mem hz'
    exact ⟨e.symm z', h hu hv p hlen' (e.symm z') hz_p, e.apply_symm_apply z'⟩

/-- Graph isomorphisms preserve and reflect geodesic convexity under preimage. -/
theorem Iso.isConvexSet_preimage_iff (e : G ≃g H) {T : Set W} :
    IsConvexSet G (e ⁻¹' T) ↔ IsConvexSet H T := by
  simpa [Set.image_preimage_eq T e.surjective] using
    (Iso.isConvexSet_image_iff e (S := e ⁻¹' T)).symm

end ConvexSet

/-! ### 3. Geodesic Convexity of Subgraphs -/

section ConvexSubgraph

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `H : G.Subgraph` is *geodesically convex* (convex) in `G` if every shortest walk in
`G` between two vertices of `H` lies entirely inside `H`. -/
@[expose]
def Subgraph.IsConvex (H : G.Subgraph) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts →
    ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → p.toSubgraph ≤ H

/-- Definitional expansion of `PaperLib.SimpleGraph.Subgraph.IsConvex`. -/
lemma Subgraph.isConvex_def (H : G.Subgraph) :
    Subgraph.IsConvex H ↔
      ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts →
        ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → p.toSubgraph ≤ H :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.Subgraph.IsConvex`. -/
@[grind =]
theorem Subgraph.isConvex_iff {H : G.Subgraph} :
    Subgraph.IsConvex H ↔
      ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts →
        ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → p.toSubgraph ≤ H :=
  Iff.rfl

/-- Every geodesically convex subgraph is an induced subgraph. -/
theorem Subgraph.IsConvex.isInduced {H : G.Subgraph} (hH : Subgraph.IsConvex H) : H.IsInduced := by
  intro u hu v hv hadj
  have hle : hadj.toWalk.toSubgraph ≤ H :=
    hH hu hv hadj.toWalk (by simp [edist_eq_one_iff_adj.mpr hadj])
  exact hle.2 (by simp)

/-- The vertex set of a geodesically convex subgraph is a geodesically convex vertex set. -/
theorem Subgraph.IsConvex.isConvexSet_verts {H : G.Subgraph} (hH : Subgraph.IsConvex H) :
    IsConvexSet G H.verts := fun _ _ hu hv p hlen _ hz ↦
  (hH hu hv p hlen).1 (p.mem_verts_toSubgraph.mpr hz)

/-- A subgraph is geodesically convex if and only if it is induced and its vertex set is
geodesically convex. -/
theorem Subgraph.isConvex_iff_isInduced_and_isConvexSet {H : G.Subgraph} :
    Subgraph.IsConvex H ↔ H.IsInduced ∧ IsConvexSet G H.verts := by
  refine ⟨fun h ↦ ⟨h.isInduced, h.isConvexSet_verts⟩, fun ⟨hind, hconv⟩ u v hu hv p hlen ↦ ?_⟩
  refine ⟨fun z hz ↦ hconv hu hv p hlen z (p.mem_verts_toSubgraph.mp hz), fun a b hab ↦ ?_⟩
  have ha : a ∈ H.verts := hconv hu hv p hlen a (p.mem_support_of_adj_toSubgraph hab)
  have hb : b ∈ H.verts := hconv hu hv p hlen b (p.mem_support_of_adj_toSubgraph hab.symm)
  exact hind ha hb hab.adj_sub

private def coeIsoInduceOfIsInduced {H : G.Subgraph} (hH : H.IsInduced) :
    H.coe ≃g G.induce H.verts where
  toEquiv := Equiv.refl H.verts
  map_rel_iff' := @fun _ _ ↦ hH.adj.symm

/-- A nonempty geodesically convex subgraph of a connected graph is connected. -/
theorem Subgraph.IsConvex.connected {H : G.Subgraph} (hH : Subgraph.IsConvex H) (hG : G.Connected)
    (hne : H.verts.Nonempty) : H.Connected :=
  ⟨(coeIsoInduceOfIsInduced hH.isInduced).connected_iff.mpr
    (hH.isConvexSet_verts.connected_induce hG hne)⟩

/-- Every geodesically convex subgraph is isometrically embedded for `SimpleGraph.edist`. -/
theorem Subgraph.IsConvex.edist_coe {H : G.Subgraph} (hH : Subgraph.IsConvex H) (u v : H.verts) :
    H.coe.edist u v = G.edist u.val v.val :=
  ((coeIsoInduceOfIsInduced hH.isInduced).edist_eq u v).symm.trans
    (hH.isConvexSet_verts.edist_induce u v)

/-- Every geodesically convex subgraph is isometrically embedded for `SimpleGraph.dist`. -/
theorem Subgraph.IsConvex.dist_coe {H : G.Subgraph} (hH : Subgraph.IsConvex H) (u v : H.verts) :
    H.coe.dist u v = G.dist u.val v.val := by
  rw [_root_.SimpleGraph.dist, _root_.SimpleGraph.dist, hH.edist_coe]

/-- Mutual visibility between two vertices of a convex subgraph `H` coincides in `H.coe` and in
`G`. -/
theorem Subgraph.IsConvex.isMutualVisible_coe_iff {H : G.Subgraph}
    (hH : Subgraph.IsConvex H) {X : Set V}
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) :
    H.coe.IsMutualVisible (Subtype.val ⁻¹' X) ⟨u, hu⟩ ⟨v, hv⟩ ↔
      G.IsMutualVisible X u v := by
  have himg : (coeIsoInduceOfIsInduced hH.isInduced) '' (Subtype.val ⁻¹' X) =
      Subtype.val ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have h1 := (((coeIsoInduceOfIsInduced hH.isInduced)).isMutualVisible_image_iff
    (S := Subtype.val ⁻¹' X) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).symm
  have hu_eq : (coeIsoInduceOfIsInduced hH.isInduced) ⟨u, hu⟩ = ⟨u, hu⟩ := rfl
  have hv_eq : (coeIsoInduceOfIsInduced hH.isInduced) ⟨v, hv⟩ = ⟨v, hv⟩ := rfl
  rw [himg, hu_eq, hv_eq] at h1
  exact h1.trans (hH.isConvexSet_verts.isMutualVisible_induce_iff hu hv)

end ConvexSubgraph

/-! ### 4. Cartesian Product Convexity and Layer Convexity -/

section BoxProductConvexity

private lemma enat_sum_eq_of_le_of_sum_le {ι : Type*} [Fintype ι] {a b : ι → ℕ∞}
    (hab : ∀ i, a i ≤ b i) (hba : ∑ i, b i ≤ ∑ i, a i) (hfin : ∑ i, a i ≠ ⊤) (i : ι) :
    a i = b i := by
  classical
  have ha_ne : ∀ j, a j ≠ ⊤ := fun j hj ↦ hfin <| top_unique <|
    calc (⊤ : ℕ∞) = a j := hj.symm
      _ ≤ ∑ k, a k := Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ j)
  have hsum_eq : ∑ j, b j = ∑ j, a j := le_antisymm hba (Finset.sum_le_sum fun j _ ↦ hab j)
  have hb_ne : ∀ j, b j ≠ ⊤ := fun j hj ↦ hfin <| top_unique <|
    calc (⊤ : ℕ∞) = b j := hj.symm
      _ ≤ ∑ k, b k := Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      _ = ∑ k, a k := hsum_eq
  have ha_nat : ∀ j, ((a j).toNat : ℕ∞) = a j := fun j ↦ ENat.natCast_toNat (ha_ne j)
  have hb_nat : ∀ j, ((b j).toNat : ℕ∞) = b j := fun j ↦ ENat.natCast_toNat (hb_ne j)
  have hab_nat : ∀ j, (a j).toNat ≤ (b j).toNat := fun j ↦ by
    rw [← ENat.natCast_le_natCast, ha_nat j, hb_nat j]; exact hab j
  have hsum_nat : ∑ j, (b j).toNat ≤ ∑ j, (a j).toNat := by
    rw [← ENat.natCast_le_natCast, Nat.cast_sum, Nat.cast_sum]
    simpa only [ha_nat, hb_nat] using hba
  have hzero : ∑ j, ((b j).toNat - (a j).toNat) = 0 := by
    have hadd : ∑ j, ((b j).toNat - (a j).toNat) + ∑ j, (a j).toNat = ∑ j, (b j).toNat := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hab_nat j)
    omega
  rw [← ha_nat i, ← hb_nat i]
  exact congrArg Nat.cast (le_antisymm (hab_nat i) (Nat.sub_eq_zero_iff_le.mp
    (Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i))))

/-- The Cartesian product `S ×ˢ T` of convex sets in `G` and `H` is geodesically convex in
`G □ H`. -/
theorem IsConvexSet.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} {T : Set W} (hS : IsConvexSet G S) (hT : IsConvexSet H T) :
    IsConvexSet (G □ H) (S ×ˢ T) := by
  rw [isConvexSet_iff_edist_add_edist]
  intro u v hu hv hr z hsum
  obtain ⟨hreachG, hreachH⟩ := reachable_boxProd.mp hr
  have hfinG : G.edist u.1 v.1 ≠ ⊤ := edist_ne_top_iff_reachable.mpr hreachG
  have hfinH : H.edist u.2 v.2 ≠ ⊤ := edist_ne_top_iff_reachable.mpr hreachH
  rw [edist_boxProd, edist_boxProd, edist_boxProd] at hsum
  have heq := enat_sum_eq_of_le_of_sum_le
    (a := fun b : Bool ↦ if b then G.edist u.1 v.1 else H.edist u.2 v.2)
    (b := fun b : Bool ↦
      if b then G.edist u.1 z.1 + G.edist z.1 v.1 else H.edist u.2 z.2 + H.edist z.2 v.2)
    (fun b ↦ by cases b <;> first | exact G.edist_triangle | exact H.edist_triangle)
    (by simpa [add_comm, add_left_comm, add_assoc] using hsum.le)
    (by simp [hfinG, hfinH])
  exact ⟨(isConvexSet_iff_edist_add_edist.mp hS) hu.1 hv.1 hreachG z.1 (heq true).symm,
    (isConvexSet_iff_edist_add_edist.mp hT) hu.2 hv.2 hreachH z.2 (heq false).symm⟩

/-- A finite Cartesian product `Set.pi Set.univ S` of convex sets is geodesically convex in
`piBoxProd G`. -/
theorem IsConvexSet.piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {S : ∀ i, Set (V i)} (hS : ∀ i, IsConvexSet (G i) (S i)) :
    IsConvexSet (piBoxProd G) (Set.pi Set.univ S) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [isConvexSet_iff_edist_add_edist]
  intro u v hu hv hr z hsum
  have hreach : ∀ i, (G i).Reachable (u i) (v i) := reachable_piBoxProd_iff.mp hr
  have hfin : ∑ i, (G i).edist (u i) (v i) ≠ ⊤ := by
    rw [← edist_piBoxProd]; exact edist_ne_top_iff_reachable.mpr hr
  rw [edist_piBoxProd, edist_piBoxProd, edist_piBoxProd, ← Finset.sum_add_distrib] at hsum
  have hle : ∀ i, (G i).edist (u i) (v i) ≤ (G i).edist (u i) (z i) + (G i).edist (z i) (v i) :=
    fun i ↦ (G i).edist_triangle
  intro j _
  exact (isConvexSet_iff_edist_add_edist.mp (hS j))
    (hu j (Set.mem_univ j)) (hv j (Set.mem_univ j)) (hreach j) (z j)
    (enat_sum_eq_of_le_of_sum_le hle hsum.le hfin j).symm

/-- Every `G`-layer `Set.range (G.boxProdLeft H h)` is geodesically convex in `G □ H`. -/
theorem isConvexSet_range_boxProdLeft {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (h : W) : IsConvexSet (G □ H) (Set.range (G.boxProdLeft H h)) := by
  have hset : Set.range (G.boxProdLeft H h) = Set.univ ×ˢ ({h} : Set W) := by
    ext ⟨a, b⟩; simp [Set.mem_range, eq_comm]
  rw [hset]
  exact (isConvexSet_univ G).boxProd (isConvexSet_singleton H h)

/-- Every `H`-layer `Set.range (G.boxProdRight H g)` is geodesically convex in `G □ H`. -/
theorem isConvexSet_range_boxProdRight {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (g : V) : IsConvexSet (G □ H) (Set.range (G.boxProdRight H g)) := by
  have hset : Set.range (G.boxProdRight H g) = ({g} : Set V) ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp [Set.mem_range, eq_comm]
  rw [hset]
  exact (isConvexSet_singleton G g).boxProd (isConvexSet_univ H)

/-- Every coordinate fiber `{x | ∀ j, j ≠ i → x j = base j}` is geodesically convex in
`piBoxProd G`. -/
theorem isConvexSet_piBoxProd_fiber {ι : Type*} [Finite ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (i : ι) (base : ∀ j, V j) :
    IsConvexSet (piBoxProd G) {x | ∀ j, j ≠ i → x j = base j} := by
  classical
  let S : ∀ j, Set (V j) := fun j ↦ if j = i then Set.univ else {base j}
  have hset : {x : ∀ j, V j | ∀ j, j ≠ i → x j = base j} = Set.pi Set.univ S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, S]
    exact ⟨fun h j ↦ by split_ifs with hji; exacts [trivial, h j hji],
      fun h j hj ↦ by simpa [hj] using h j⟩
  rw [hset]
  refine IsConvexSet.piBoxProd fun j ↦ ?_
  dsimp only [S]
  split_ifs
  · exact isConvexSet_univ (G j)
  · exact isConvexSet_singleton (G j) (base j)

/-- The $C_4$ vertex set `{g₁, g₂} ×ˢ {h₁, h₂}` formed by two edges is geodesically convex in
`G □ H`. -/
theorem isConvexSet_boxProd_pair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {g₁ g₂ : V} {h₁ h₂ : W} (hg : G.Adj g₁ g₂) (hh : H.Adj h₁ h₂) :
    IsConvexSet (G □ H) ({g₁, g₂} ×ˢ {h₁, h₂}) :=
  (isConvexSet_pair_of_adj hg).boxProd (isConvexSet_pair_of_adj hh)

end BoxProductConvexity

/-! ### 5. Mutual-Visibility Number -/

section MutualVisibilityNumber

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *mutual-visibility number* `mutualVisibilityNumber G` ($\mu(G)$): the maximum cardinality of
a finite mutual-visibility set of `G` (totalized to `0` if unbounded). -/
@[expose]
noncomputable def mutualVisibilityNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsMutualVisibilitySet (S : Set V)}

/-- Definitional expansion of `PaperLib.SimpleGraph.mutualVisibilityNumber`. -/
lemma mutualVisibilityNumber_def (G : SimpleGraph V) :
    mutualVisibilityNumber G =
      sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsMutualVisibilitySet (S : Set V)} :=
  rfl

private lemma bddAbove_mvCardSet (G : SimpleGraph V) [Finite V] :
    BddAbove {n | ∃ S : Finset V, S.card = n ∧ G.IsMutualVisibilitySet (S : Set V)} := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, h, _⟩ ↦ h ▸ Finset.card_le_univ S⟩

private lemma nonempty_mvCardSet (G : SimpleGraph V) :
    {n | ∃ S : Finset V, S.card = n ∧ G.IsMutualVisibilitySet (S : Set V)}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simp⟩

/-- The cardinality of any finite mutual-visibility set is at most `mutualVisibilityNumber G`. -/
theorem IsMutualVisibilitySet.card_le_mutualVisibilityNumber [Finite V] {S : Finset V}
    (hS : G.IsMutualVisibilitySet (S : Set V)) : S.card ≤ mutualVisibilityNumber G :=
  le_csSup (bddAbove_mvCardSet G) ⟨S, rfl, hS⟩

/-- On a finite vertex type, the `ncard` of any mutual-visibility set is at most
`mutualVisibilityNumber G`. -/
theorem IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber [Finite V] {S : Set V}
    (hS : G.IsMutualVisibilitySet S) : S.ncard ≤ mutualVisibilityNumber G := by
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact IsMutualVisibilitySet.card_le_mutualVisibilityNumber (by simpa using hS)

/-- Every finite graph admits a mutual-visibility set attaining `mutualVisibilityNumber G`. -/
theorem exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber [Finite V]
    (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMutualVisibilitySet S ∧ S.ncard = mutualVisibilityNumber G := by
  obtain ⟨S, hcard, hS⟩ := Nat.sSup_mem (nonempty_mvCardSet G) (bddAbove_mvCardSet G)
  exact ⟨S, hS, by rw [Set.ncard_coe_finset, hcard, ← mutualVisibilityNumber_def]⟩

/-- On a finite vertex type, `mutualVisibilityNumber G ≤ Nat.card V`. -/
theorem mutualVisibilityNumber_le_card [Finite V] (G : SimpleGraph V) :
    mutualVisibilityNumber G ≤ Nat.card V := by
  obtain ⟨S, _, hcard⟩ := exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber G
  rw [← hcard, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ S)

/-- Graph isomorphisms preserve `mutualVisibilityNumber`. -/
theorem Iso.mutualVisibilityNumber_eq (e : G ≃g H) :
    mutualVisibilityNumber G = mutualVisibilityNumber H := by
  rw [mutualVisibilityNumber_def, mutualVisibilityNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.isMutualVisibilitySet_image_iff.mpr hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.symm.isMutualVisibilitySet_image_iff.mpr hT

end MutualVisibilityNumber

/-! ### 6. Leaf Visibility -/

section LeafVisibility

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Membership in `G.leafSet` is equivalent to having neighborhood `encard` equal to `1`. -/
theorem mem_leafSet_iff_encard_eq_one {v : V} :
    v ∈ G.leafSet ↔ (G.neighborSet v).encard = 1 := by
  rw [mem_leafSet_iff, isLeaf_iff_exists_neighborSet_eq_singleton, Set.encard_eq_one]

/-- `G.leafSet` equals the set of vertices whose neighborhood has `encard = 1`. -/
theorem leafSet_eq_encard_eq_one (G : SimpleGraph V) :
    G.leafSet = {v : V | (G.neighborSet v).encard = 1} :=
  Set.ext fun _ ↦ mem_leafSet_iff_encard_eq_one

/-- On a finite graph, membership in `G.leafSet` is equivalent to `G.degree v = 1`. -/
theorem mem_leafSet_iff_degree_eq_one [Fintype V] [DecidableRel G.Adj] {v : V} :
    v ∈ G.leafSet ↔ G.degree v = 1 :=
  mem_leafSet_iff.trans isLeaf_iff_degree_eq_one

/-- Graph isomorphisms map `G.leafSet` onto `H.leafSet`. -/
theorem Iso.leafSet_image (e : G ≃g H) : e '' G.leafSet = H.leafSet :=
  e.image_leafSet

private lemma isNonLeaf_of_mem_internalVertices_isPath :
    ∀ {u v x : V} {p : G.Walk u v}, p.IsPath → x ∈ p.internalVertices → G.IsNonLeaf x
  | _, _, _, .nil, _, hx => by simp at hx
  | _, _, _, .cons _ .nil, _, hx => by simp at hx
  | u, _, x, .cons (v := m) h₁ (.cons h₂ r), hp, hx => by
    have hnd : (u :: (Walk.cons h₂ r).support).Nodup := hp.support_nodup
    have hne : u ≠ (Walk.cons h₂ r).snd := fun heq ↦
      (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_of_mem_tail
        ((Walk.cons h₂ r).snd_mem_tail_support Walk.not_nil_cons))
    have hx_cons : x ∈ (Walk.cons h₂ r).support.dropLast := by
      simpa [Walk.internalVertices_def] using hx
    have htail_eq : (Walk.cons h₂ r).support.dropLast =
        m :: (Walk.cons h₂ r).internalVertices := by
      simp only [Walk.support_cons, Walk.internalVertices_def, List.tail_cons]
      exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)
    rw [htail_eq, List.mem_cons] at hx_cons
    rcases hx_cons with rfl | hx_rec
    · exact ⟨u, h₁.symm, _, h₂, by simpa using hne⟩
    · exact isNonLeaf_of_mem_internalVertices_isPath hp.of_cons hx_rec

/-- Any two reachable vertices in any simple graph are `G.leafSet`-mutually visible. -/
theorem isMutualVisible_leafSet :
    ∀ ⦃u v : V⦄, G.Reachable u v → G.IsMutualVisible G.leafSet u v := by
  intro u v hr
  obtain ⟨p, hlen⟩ := hr.exists_walk_length_eq_edist
  refine ⟨p, hlen, fun x hx hxleaf ↦ ?_⟩
  have hnl : G.IsNonLeaf x :=
    isNonLeaf_of_mem_internalVertices_isPath (p.isPath_of_length_eq_edist hlen) hx
  exact hnl.not_isLeaf (mem_leafSet_iff.mp hxleaf)

/-- In any tree, the set of leaves `G.leafSet` is a mutual-visibility set. -/
theorem IsTree.isMutualVisibilitySet_leafSet (hT : G.IsTree) :
    G.IsMutualVisibilitySet G.leafSet :=
  fun u v _ _ ↦ isMutualVisible_leafSet (hT.connected u v)

end LeafVisibility


/-! ### 7. Non-Cut Upper Bound, Block-Graph Visibility, and Universal Vertices -/

section VisibilityBounds

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma mem_support_of_mem_internalVertices :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.internalVertices → x ∈ p.support
  | _, _, _, .nil, hx => by simp at hx
  | _, _, _, .cons _ .nil, hx => by simp at hx
  | _, _, _, .cons _ (.cons _ _), hx => by
    rw [Walk.internalVertices_def] at hx
    exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

private lemma mem_internalVertices_of_mem_support_ne :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.support → x ≠ u → x ≠ v → x ∈ p.internalVertices
  | _, _, _, .nil, hx, hxu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | _, _, _, .cons _ .nil, hx, hxu, hxv => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact (hxu rfl).elim
    · exact (hxv rfl).elim
  | _, _, x, .cons (v := m) h₁ (.cons h₂ r), hx, hxu, hxv => by
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · exact (hxu rfl).elim
    · have htail_eq : (Walk.cons h₁ (Walk.cons h₂ r)).internalVertices =
          m :: (Walk.cons h₂ r).internalVertices := by
        simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
        exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)
      rw [htail_eq, List.mem_cons]
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr (mem_internalVertices_of_mem_support_ne hx_tail hxm hxv)

private lemma two_le_ncard_nonCutVerts [Finite V] [Nontrivial V] (hG : G.Connected) :
    2 ≤ {v : V | ¬ G.IsCutVertex v}.ncard := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have _ : Fintype V := Fintype.ofFinite V
  classical
  have _ : Finite T.edgeSet := Subtype.finite
  obtain ⟨u, v, huv, hdu, hdv⟩ := hT.exists_ne_and_degree_eq_one
  have hnot : ∀ w : V, T.degree w = 1 → ¬ G.IsCutVertex w := fun w hdw ↦ by
    apply not_isCutVertex_of_preconnected_induce_compl
    exact ((hT.connected.induce_compl_singleton_of_degree_eq_one hdw).mono
      (comap_monotone _ hTG)).preconnected
  have hsub : ({u, v} : Set V) ⊆ {w : V | ¬ G.IsCutVertex w} := by
    rintro w (rfl | rfl)
    · exact hnot w hdu
    · exact hnot w hdv
  rw [← Set.ncard_pair huv]
  exact Set.ncard_le_ncard hsub

private lemma not_isCutVertex_of_cutComponent_maxDist (hG : G.Connected)
    {c : V} {S : Set V} (hcS : c ∉ S)
    (hbd : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ insert c S)
    {w : V} (hwS : w ∈ S) (hwmax : ∀ y ∈ S, G.dist c y ≤ G.dist c w) :
    ¬ G.IsCutVertex w := by
  apply not_isCutVertex_of_preconnected_induce_compl
  have hwc : w ≠ c := fun h ↦ hcS (h ▸ hwS)
  have hreach_c : ∀ u : V, u ≠ w → ∃ q : G.Walk u c, w ∉ q.support := by
    intro u huw
    by_cases huS : u ∈ S
    · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c u
      refine ⟨p.reverse, fun hw_rev ↦ ?_⟩
      have hwp : w ∈ p.support := by simpa using hw_rev
      classical
      let q₁ := p.takeUntil w hwp
      let q₂ := p.dropUntil w hwp
      have hlen : q₁.length + q₂.length = G.dist c u := by
        rw [← Walk.length_append, Walk.take_spec, hp]
      have hpos : 1 ≤ q₂.length :=
        Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huw.symm)
      have hdw : G.dist c w ≤ q₁.length := dist_le q₁
      have hdu : G.dist c u ≤ G.dist c w := hwmax u huS
      omega
    · obtain ⟨p, hp, _⟩ := hG.exists_path_of_dist u c
      refine ⟨p, fun hwp ↦ ?_⟩
      classical
      let q₁ := p.takeUntil w hwp
      let q₂ := p.dropUntil w hwp
      obtain ⟨d, hd, hdn, hds⟩ := q₁.exists_boundary_dart Sᶜ huS (not_not.mpr hwS)
      have hfc : d.fst = c := (Set.mem_insert_iff.mp
        (hbd d.snd (not_not.mp hds) d.fst d.adj.symm)).resolve_right hdn
      have hc_q₁ : c ∈ q₁.support := hfc ▸ q₁.dart_fst_mem_support_of_mem_darts hd
      have hc_q₂ : c ∈ q₂.support.tail := Walk.end_mem_tail_support (Walk.not_nil_of_ne hwc)
      have hnd := hp.support_nodup
      rw [← Walk.take_spec p hwp, Walk.support_append] at hnd
      exact (List.disjoint_of_nodup_append hnd) hc_q₁ hc_q₂
  intro a b
  obtain ⟨q₁, hq₁⟩ := hreach_c a.val (Set.mem_compl_singleton_iff.mp a.property)
  obtain ⟨q₂, hq₂⟩ := hreach_c b.val (Set.mem_compl_singleton_iff.mp b.property)
  rw [reachable_induce_iff]
  refine ⟨q₁.append q₂.reverse, fun z hz hzw ↦ ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact hq₁ (hzw ▸ hz)
  · exact hq₂ (hzw ▸ hz)

private lemma exists_cut_component_disjoint (hG : G.Connected) {X : Set V}
    (hX : G.IsMutualVisibilitySet X) (hnt : X.Nontrivial) {c : V} (hcX : c ∈ X)
    (hcCut : G.IsCutVertex c) :
    ∃ S : Set V, S.Nonempty ∧ c ∉ S ∧ Disjoint S X ∧
      (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ insert c S) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∃ q : G.Walk a b, ∀ z ∈ q.support, z ∈ S) ∧
      ∃ a ∈ S, G.Adj a c := by
  let Gc := G.induce ({c}ᶜ : Set V)
  obtain ⟨x₀, hx₀X, hx₀c⟩ := hnt.exists_ne c
  let C₀ : Gc.ConnectedComponent := Gc.connectedComponentMk ⟨x₀, hx₀c⟩
  have hX_comp : ∀ ⦃y : V⦄, y ∈ X → ∀ (hyc : y ≠ c),
      Gc.connectedComponentMk ⟨y, hyc⟩ = C₀ := by
    intro y hyX hyc
    obtain ⟨p, _, hint⟩ := hX hyX hx₀X
    refine ConnectedComponent.sound (reachable_induce_iff.mpr ⟨p, fun z hz hzc ↦ ?_⟩)
    exact hint z (mem_internalVertices_of_mem_support_ne hz (hzc ▸ hyc.symm) (hzc ▸ hx₀c.symm))
      (hzc ▸ hcX)
  obtain ⟨u, w, huc, hwc, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hcCut
  have hne_uw : Gc.connectedComponentMk ⟨u, huc⟩ ≠ Gc.connectedComponentMk ⟨w, hwc⟩ := by
    intro heq
    obtain ⟨p⟩ := ConnectedComponent.exact heq
    have hcq : c ∈ (p.map (Embedding.induce ({c}ᶜ : Set V)).toHom).support := hall _
    rw [Walk.support_map, List.mem_map] at hcq
    obtain ⟨z, _, hzc⟩ := hcq
    exact z.property (by simpa using hzc)
  obtain ⟨K, hKC₀⟩ : ∃ K : Gc.ConnectedComponent, K ≠ C₀ := by
    by_cases h1 : Gc.connectedComponentMk ⟨u, huc⟩ = C₀
    · exact ⟨Gc.connectedComponentMk ⟨w, hwc⟩, fun h2 ↦ hne_uw (h1.trans h2.symm)⟩
    · exact ⟨Gc.connectedComponentMk ⟨u, huc⟩, h1⟩
  let S : Set V := Subtype.val '' K.supp
  have hSne : S.Nonempty := let ⟨z, hz⟩ := K.nonempty_supp; ⟨z.val, z, hz, rfl⟩
  have hcS : c ∉ S := fun ⟨z, _, hzc⟩ ↦ z.property (by simpa using hzc)
  have hdisj : Disjoint S X := Set.disjoint_left.mpr fun y ⟨z, hzK, hy⟩ hyX ↦ by
    subst hy
    exact hKC₀ (((ConnectedComponent.mem_supp_iff K z).mp hzK).symm.trans (hX_comp hyX z.property))
  have hbd : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ insert c S := by
    rintro a ⟨z, hzK, rfl⟩ b hab
    by_cases hbc : b = c
    · exact Or.inl hbc
    · refine Or.inr ⟨⟨b, hbc⟩, (ConnectedComponent.mem_supp_iff K ⟨b, hbc⟩).mpr ?_, rfl⟩
      exact (ConnectedComponent.sound (induce_adj.mpr hab).reachable).symm.trans
        ((ConnectedComponent.mem_supp_iff K z).mp hzK)
  have hconnS : ∀ a ∈ S, ∀ b ∈ S, ∃ q : G.Walk a b, ∀ z ∈ q.support, z ∈ S := by
    rintro a ⟨za, hzaK, rfl⟩ b ⟨zb, hzbK, rfl⟩
    obtain ⟨q⟩ := ConnectedComponent.exact
      (((ConnectedComponent.mem_supp_iff K za).mp hzaK).trans
        ((ConnectedComponent.mem_supp_iff K zb).mp hzbK).symm)
    refine ⟨q.map (Embedding.induce ({c}ᶜ : Set V)).toHom, fun z hz ↦ ?_⟩
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp
      ((Walk.support_map (Embedding.induce ({c}ᶜ : Set V)).toHom q) ▸ hz)
    classical
    have hw'_comp : Gc.connectedComponentMk w' = K :=
      (ConnectedComponent.sound (q.takeUntil w' hw').reachable).symm.trans
        ((ConnectedComponent.mem_supp_iff K za).mp hzaK)
    exact ⟨w', (ConnectedComponent.mem_supp_iff K w').mpr hw'_comp, rfl⟩
  have hadj_c : ∃ a ∈ S, G.Adj a c := by
    obtain ⟨a₀, ha₀⟩ := hSne
    obtain ⟨p⟩ := hG.preconnected a₀ c
    obtain ⟨d, -, hda, hdc⟩ := p.exists_boundary_dart S ha₀ hcS
    exact ⟨d.fst, hda, ((Set.mem_insert_iff.mp
      (hbd d.fst hda d.snd d.adj)).resolve_right hdc) ▸ d.adj⟩
  exact ⟨S, hSne, hcS, hdisj, hbd, hconnS, hadj_c⟩

/-- **Upper bound on the mutual-visibility number.** In any finite connected graph `G`,
`mutualVisibilityNumber G` is at most the number of non-cut vertices of `G`. -/
theorem Connected.mutualVisibilityNumber_le_ncard_nonCutVerts [Finite V] (hG : G.Connected) :
    mutualVisibilityNumber G ≤ {v : V | ¬ G.IsCutVertex v}.ncard := by
  classical
  obtain ⟨X, hX, hcard⟩ := exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber G
  rw [← hcard]
  rcases X.subsingleton_or_nontrivial with hsub | hnt
  · have hX_le : X.ncard ≤ 1 := (Set.ncard_le_one X.toFinite).mpr hsub
    rcases subsingleton_or_nontrivial V with _ | _
    · have hN_univ : {v : V | ¬ G.IsCutVertex v} = Set.univ :=
        Set.eq_univ_of_forall fun v hv ↦ by
          obtain ⟨u, w, huv, _, -, _⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
          exact huv (Subsingleton.elim u v)
      rw [hN_univ]
      exact Set.ncard_le_ncard (Set.subset_univ X)
    · exact hX_le.trans (le_trans (by decide : 1 ≤ 2) (two_le_ncard_nonCutVerts hG))
  · let N : Set V := {v : V | ¬ G.IsCutVertex v}
    let C : Set V := {c : V | c ∈ X ∧ G.IsCutVertex c}
    choose S hSne hcS hdisj hbd hconnS hadj_c using fun c : C ↦
      exists_cut_component_disjoint hG hX hnt c.property.1 c.property.2
    have hw_ex : ∀ c : C, ∃ w ∈ S c, ∀ y ∈ S c, G.dist c.val y ≤ G.dist c.val w := fun c ↦ by
      obtain ⟨y, hy⟩ := hSne c
      obtain ⟨w, hw, hmax⟩ := (S c).toFinite.toFinset.exists_max_image (G.dist c.val)
        ⟨y, (S c).toFinite.mem_toFinset.mpr hy⟩
      exact ⟨w, (S c).toFinite.mem_toFinset.mp hw,
        fun u hu ↦ hmax u ((S c).toFinite.mem_toFinset.mpr hu)⟩
    choose w hwS hwmax using hw_ex
    have hw_mem : ∀ c : C, w c ∈ N \ X := fun c ↦
      ⟨not_isCutVertex_of_cutComponent_maxDist hG (hcS c) (hbd c) (hwS c) (hwmax c),
        Set.disjoint_left.mp (hdisj c) (hwS c)⟩
    have hS_disj : ∀ c₁ c₂ : C, c₁ ≠ c₂ → Disjoint (S c₁) (S c₂) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨a, ha₁, hac₁⟩ := hadj_c c₁
      obtain ⟨q, hq⟩ := hconnS c₁ z hz₁ a ha₁
      have hc₂_q : c₂.val ∉ q.support := fun hmem ↦
        Set.disjoint_left.mp (hdisj c₁) (hq c₂.val hmem) c₂.property.1
      have hwalk : ∀ {x y : V} (r : G.Walk x y), x ∈ S c₂ → c₂.val ∉ r.support → y ∈ S c₂ := by
        intro x y r hx hr
        induction r with
        | nil => exact hx
        | @cons x' y' _ hxy' r' ih =>
          have hy'_ne : y' ≠ c₂.val := fun heq ↦
            hr (heq ▸ List.mem_cons_of_mem _ r'.start_mem_support)
          exact ih ((hbd c₂ x' hx y' hxy').resolve_left hy'_ne) fun hmem ↦
            hr (List.mem_cons_of_mem _ hmem)
      have hc₁_S₂ : c₁.val ∈ S c₂ := hwalk (q.concat hac₁) hz₂ (by
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hc₂_q h
        · exact hne (Subtype.ext h.symm))
      exact Set.disjoint_left.mp (hdisj c₂) hc₁_S₂ c₁.property.1
    have hw_inj : Set.InjOn w Set.univ := fun c₁ _ c₂ _ hweq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hS_disj c₁ c₂ hne) (hwS c₁) (hweq ▸ hwS c₂)
    have hC_le : C.ncard ≤ (N \ X).ncard := by
      have himg : w '' Set.univ ⊆ N \ X := by rintro _ ⟨c, _, rfl⟩; exact hw_mem c
      have h1 : C.ncard = (w '' Set.univ).ncard := by
        rw [hw_inj.ncard_image, Set.ncard_univ, Nat.card_coe_set_eq]
      rw [h1]
      exact Set.ncard_le_ncard himg (N \ X).toFinite
    have hX_split : X.ncard = (X ∩ N).ncard + C.ncard := by
      have hU : X ∩ N ∪ C = X := by
        ext v; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, N, C]; tauto
      have hD : Disjoint (X ∩ N) C := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
      conv_lhs => rw [← hU]
      exact Set.ncard_union_eq hD (X ∩ N).toFinite C.toFinite
    have hN_split : N.ncard = (X ∩ N).ncard + (N \ X).ncard := by
      have hU : X ∩ N ∪ (N \ X) = N := by
        ext v; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      have hD : Disjoint (X ∩ N) (N \ X) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1
      conv_lhs => rw [← hU]
      exact Set.ncard_union_eq hD (X ∩ N).toFinite (N \ X).toFinite
    change X.ncard ≤ N.ncard
    omega

private lemma dist_eq_two_and_adj_of_mem_internalVertices_shortest {u v x : V} {p : G.Walk u v}
    (hlen : (p.length : ℕ∞) = G.edist u v) (hx : x ∈ p.internalVertices) :
    ∃ a b : V, G.Adj x a ∧ G.Adj x b ∧ G.dist a b = 2 := by
  classical
  have hp : p.IsPath := p.isPath_of_length_eq_edist hlen
  have hxp : x ∈ p.support := mem_support_of_mem_internalVertices hx
  have hxu : x ≠ u := by
    intro h; subst h
    rw [Walk.internalVertices_def] at hx
    exact hp.start_notMem_tail_support (List.mem_of_mem_dropLast hx)
  have hxv : x ≠ v := by
    intro h; subst h
    have hxrev : x ∈ p.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse, List.mem_reverse]
      exact hx
    rw [Walk.internalVertices_def] at hxrev
    exact hp.reverse.start_notMem_tail_support (List.mem_of_mem_dropLast hxrev)
  let q := p.takeUntil x hxp
  let r := p.dropUntil x hxp
  have hqnil : ¬ q.Nil := (Walk.nil_takeUntil p hxp).not.mpr hxu.symm
  have hrnil : ¬ r.Nil := Walk.not_nil_of_ne hxv
  let a := q.penultimate
  let b := r.snd
  have hadj₁ : G.Adj a x := q.adj_penultimate hqnil
  have hadj₂ : G.Adj x b := r.adj_snd hrnil
  let s : G.Walk a b := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
  have hs_sub : s.IsSubwalk p := by
    refine ⟨q.dropLast, r.tail, ?_⟩
    rw [← Walk.append_assoc]
    have hcons : s.append r.tail = Walk.cons hadj₁ (Walk.cons hadj₂ r.tail) := rfl
    rw [hcons, r.cons_tail_eq hrnil, ← Walk.concat_append, q.concat_dropLast hadj₁]
    exact (Walk.take_spec p hxp).symm
  have hplen : p.length = G.dist u v := by rw [_root_.SimpleGraph.dist, ← hlen, ENat.toNat_natCast]
  exact ⟨a, b, hadj₁.symm, hadj₂, (length_eq_dist_of_subwalk hplen hs_sub).symm⟩

/-- **Block-graph visibility theorem.** In any connected block graph, the set of non-cut vertices
satisfies mutual visibility between every pair of vertices `u` and `v`. -/
theorem IsBlockGraph.isMutualVisible_nonCutVerts (hConn : G.Connected) (hBG : IsBlockGraph G)
    (u v : V) : G.IsMutualVisible {w : V | ¬ G.IsCutVertex w} u v := by
  obtain ⟨p, hlen⟩ := hConn.exists_walk_length_eq_edist u v
  refine ⟨p, hlen, fun w hw hnotcut ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hnotcut
  obtain ⟨a, b, hwa, hwb, hdist⟩ := dist_eq_two_and_adj_of_mem_internalVertices_shortest hlen hw
  have haw : a ≠ w := hwa.ne'
  have hbw : b ≠ w := hwb.ne'
  have hab : a ≠ b := fun h ↦ by simp [h] at hdist
  have hnadj : ¬ G.Adj a b := fun h ↦ by simp [dist_eq_one_iff_adj.mpr h] at hdist
  obtain ⟨q, hqpath, hwq⟩ := exists_isPath_notMem_support_iff.mpr
    ((hConn.preconnected a b).exists_walk_notMem_support_of_not_isCutVertex hnotcut haw hbw)
  let c : G.Walk w w := Walk.cons hwa (q.concat hwb.symm)
  have hc_cyc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath.concat hwq hwb.symm, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hwq (q.fst_mem_support_of_mem_edges h)
    · exact hab (by simpa [Sym2.eq_iff, haw, hbw.symm] using h)
  have hvc : (G.induce c.toSubgraph.verts).IsVertexConnected 2 :=
    hc_cyc.isVertexConnected_two_toSubgraph.mono fun _ _ hxy ↦
      induce_adj.mpr (c.toSubgraph.adj_sub hxy)
  obtain ⟨_, hconnC, hcutC⟩ := isVertexConnected_two_iff.mp hvc
  obtain ⟨B, hB, hcB⟩ := exists_isBlock_superset hconnC hcutC
  have haB : a ∈ B := hcB (c.mem_verts_toSubgraph.mpr (by
    simp [c, Walk.support_cons, Walk.support_concat]))
  have hbB : b ∈ B := hcB (c.mem_verts_toSubgraph.mpr (by
    simp [c, Walk.support_cons, Walk.support_concat]))
  exact hnadj (hBG.isClique_of_isBlock hB haB hbB hab)

/-- In any connected block graph, the set of non-cut vertices is a mutual-visibility set. -/
theorem IsBlockGraph.isMutualVisibilitySet_nonCutVerts (hConn : G.Connected)
    (hBG : IsBlockGraph G) : G.IsMutualVisibilitySet {w : V | ¬ G.IsCutVertex w} :=
  fun u v _ _ ↦ hBG.isMutualVisible_nonCutVerts hConn u v

/-- **Exact formula for block graphs.** For any finite connected block graph `G`,
`mutualVisibilityNumber G` equals the number of non-cut vertices of `G`. -/
theorem IsBlockGraph.mutualVisibilityNumber_eq_ncard_nonCutVerts [Finite V]
    (hConn : G.Connected) (hBG : IsBlockGraph G) :
    mutualVisibilityNumber G = {v : V | ¬ G.IsCutVertex v}.ncard :=
  le_antisymm (Connected.mutualVisibilityNumber_le_ncard_nonCutVerts hConn)
    (IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
      (hBG.isMutualVisibilitySet_nonCutVerts hConn))

/-- In any nontrivial tree, the leaf set coincides with the set of non-cut vertices. -/
theorem IsTree.leafSet_eq_nonCutVerts_of_nontrivial [Nontrivial V] (hT : G.IsTree) :
    G.leafSet = {v : V | ¬ G.IsCutVertex v} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hv hcut ↦ ?_, fun hnotcut ↦ ?_⟩
  · obtain ⟨a, b, hav, hbv, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a b
    have hnl : G.IsNonLeaf v := isNonLeaf_of_mem_internalVertices_isPath hp
      (mem_internalVertices_of_mem_support_ne (hall p) hav.symm hbv.symm)
    exact hnl.not_isLeaf (mem_leafSet_iff.mp hv)
  · by_contra hnotleaf
    obtain ⟨a, ha, b, hb, hab⟩ := (isNonLeaf_iff_not_isLeaf hT.connected).mpr
      fun hl ↦ hnotleaf (mem_leafSet_iff.mpr hl)
    rw [mem_neighborSet] at ha hb
    obtain ⟨p, hp, hvp⟩ := exists_isPath_notMem_support_iff.mpr
      ((hT.connected.preconnected a b).exists_walk_notMem_support_of_not_isCutVertex
        hnotcut ha.ne' hb.ne')
    let q : G.Walk a b := Walk.cons ha.symm (Walk.cons hb Walk.nil)
    have hq : q.IsPath := (Walk.cons_isPath_iff ha.symm _).mpr
      ⟨Walk.IsPath.of_adj hb, by simp [ha.ne', hab]⟩
    have hpq : p = q := Subtype.mk.inj ((hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩)
    exact hvp (hpq ▸ by simp [q])

/-- **Exact formula for trees.** For any finite nontrivial tree `T`,
`T.mutualVisibilityNumber = T.leafSet.ncard`. -/
theorem IsTree.mutualVisibilityNumber_eq_ncard_leafSet [Finite V] [Nontrivial V]
    (hT : G.IsTree) : mutualVisibilityNumber G = G.leafSet.ncard := by
  rw [IsTree.leafSet_eq_nonCutVerts_of_nontrivial hT]
  exact (IsTree.isBlockGraph hT).mutualVisibilityNumber_eq_ncard_nonCutVerts hT.connected

/-- If `u` is a universal vertex of `G`, then `{u}ᶜ` satisfies mutual visibility between every
pair of vertices `x` and `y` in `G`. -/
theorem IsUniversal.isMutualVisible_sdiff_singleton {u : V} (hu : G.IsUniversal u) (x y : V) :
    G.IsMutualVisible {u}ᶜ x y := by
  by_cases hxy : x = y
  · subst hxy; exact G.isMutualVisible_self {u}ᶜ x
  · by_cases hadj : G.Adj x y
    · exact hadj.isMutualVisible {u}ᶜ
    · have hxu : x ≠ u := fun h ↦ hadj (h ▸ hu (h ▸ hxy))
      have hyu : y ≠ u := fun h ↦ hadj (h ▸ (hu (h ▸ Ne.symm hxy)).symm)
      have hax : G.Adj x u := (hu hxu.symm).symm
      have hay : G.Adj u y := hu hyu.symm
      have hed : G.edist x y = 2 := edist_eq_two_iff.mpr ⟨hxy, hadj, ⟨u, hax, hay.symm⟩⟩
      exact ⟨Walk.cons hax (Walk.cons hay Walk.nil), by simp [hed], by simp⟩


end VisibilityBounds

/-! ### 8. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- `pathGraph 3` is a block graph. -/
theorem isBlockGraph_pathGraph_three : IsBlockGraph (pathGraph 3) :=
  IsTree.isBlockGraph (isTree_pathGraph_add_one 2)

/-- `completeGraph (Fin 3)` is a block graph. -/
theorem isBlockGraph_completeGraph_fin_three : IsBlockGraph (completeGraph (Fin 3)) :=
  isBlockGraph_completeGraph

/-- `twoTriangleCactus` (two triangles joined at one shared cut vertex on `5` vertices) is a
non-complete multi-block block graph. -/
theorem isBlockGraph_twoTriangleCactus : IsBlockGraph twoTriangleCactus := by
  have hconn : twoTriangleCactus.Connected :=
    isUniformCactus_twoTriangleCactus.isCactus.1
  refine ⟨hconn, fun B hB ↦ ?_⟩
  rw [twoTriangleCactus_def,
    isBlock_attachGraph_iff connected_cycleGraph_three
      (connected_induce_attachTriangle (cycleGraph 3) 0)
      (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)] at hB
  rcases hB with rfl | ⟨B', hB', rfl⟩
  · intro x hx y hy hxy
    rcases x with i | a <;> rcases y with j | b
    · obtain rfl := ((mem_attachRightSet_inl (0 : Fin 3) i).mp hx).symm
      obtain rfl := ((mem_attachRightSet_inl (0 : Fin 3) j).mp hy).symm
      exact (hxy rfl).elim
    · obtain rfl := ((mem_attachRightSet_inl (0 : Fin 3) i).mp hx).symm
      simp [twoTriangleCactus_def]
    · obtain rfl := ((mem_attachRightSet_inl (0 : Fin 3) j).mp hy).symm
      simp [twoTriangleCactus_def]
    · fin_cases a <;> fin_cases b
      · exact (hxy rfl).elim
      · simp [twoTriangleCactus_def, pathGraph_adj]
      · simp [twoTriangleCactus_def, pathGraph_adj]
      · exact (hxy rfl).elim
  · rw [isBlock_cycleGraph_three_iff.mp hB']
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hij
    have hij' : i ≠ j := fun h ↦ hij (congrArg Sum.inl h)
    rw [twoTriangleCactus_def, attachGraph_adj_inl_inl, cycleGraph_three_eq_top]
    exact hij'

/-- `cycleGraph 4` is not a block graph (its unique block is `Set.univ`, which is not a
clique). -/
theorem not_isBlockGraph_cycleGraph_four : ¬IsBlockGraph (cycleGraph 4) := by
  intro h
  have hB : (cycleGraph 4).IsBlock Set.univ := isBlock_cycleGraph_four_iff.mpr rfl
  have hadj : (cycleGraph 4).Adj 0 2 :=
    h.isClique_of_isBlock hB (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
  exact (by decide : ¬(cycleGraph 4).Adj 0 2) hadj


/-- Positive convexity witness: `{0, 1, 2}` is geodesically convex in `cycleGraph 5` (even though
it is not a mutual-visibility set). -/
theorem isConvexSet_cycleGraph_five_zero_one_two :
    IsConvexSet (cycleGraph 5) ({0, 1, 2} : Set (Fin 5)) := by
  rw [isConvexSet_iff_edist_add_edist]
  intro u v hu hv _ z hsum
  by_contra hz
  have hge2 : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b → 2 ≤ (cycleGraph 5).edist a b := by
    intro a b hne hnadj
    by_contra! hlt
    rcases ENat.lt_two_iff.mp hlt |> le_iff_lt_or_eq.mp with hlt1 | h1
    · exact hne (edist_eq_zero_iff.mp (Order.lt_one_iff.mp hlt1))
    · exact hnadj (edist_eq_one_iff_adj.mp h1)
  have huv_le : (cycleGraph 5).edist u v ≤ 2 := by
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · simp
    · rw [edist_eq_one_iff_adj.mpr (by decide)]; decide
    · exact (Walk.cons (by decide : (cycleGraph 5).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 5).Adj 1 2) Walk.nil)).edist_le
    · rw [edist_eq_one_iff_adj.mpr (by decide)]; decide
    · simp
    · rw [edist_eq_one_iff_adj.mpr (by decide)]; decide
    · exact (Walk.cons (by decide : (cycleGraph 5).Adj 2 1)
        (Walk.cons (by decide : (cycleGraph 5).Adj 1 0) Walk.nil)).edist_le
    · rw [edist_eq_one_iff_adj.mpr (by decide)]; decide
    · simp
  have hzu : 1 ≤ (cycleGraph 5).edist u z :=
    Order.one_le_iff_pos.mpr (edist_pos_of_ne (fun h ↦ hz (h ▸ hu)))
  have hzv : 1 ≤ (cycleGraph 5).edist z v :=
    Order.one_le_iff_pos.mpr (edist_pos_of_ne (fun h ↦ hz (h.symm ▸ hv)))
  have h3 : 3 ≤ (cycleGraph 5).edist u z + (cycleGraph 5).edist z v := by
    fin_cases z <;> simp at hz
    · rcases hu with rfl | rfl | rfl
      · exact add_le_add (hge2 0 3 (by decide) (by decide)) hzv
      · exact add_le_add (hge2 1 3 (by decide) (by decide)) hzv
      · rcases hv with rfl | rfl | rfl
        · exact add_le_add hzu (hge2 3 0 (by decide) (by decide))
        · exact add_le_add hzu (hge2 3 1 (by decide) (by decide))
        · exfalso; rw [edist_self] at hsum; exact absurd (hsum ▸ add_le_add hzu hzv) (by decide)
    · rcases hv with rfl | rfl | rfl
      · rcases hu with rfl | rfl | rfl
        · exfalso; rw [edist_self] at hsum; exact absurd (hsum ▸ add_le_add hzu hzv) (by decide)
        · exact add_le_add (hge2 1 4 (by decide) (by decide)) hzv
        · exact add_le_add (hge2 2 4 (by decide) (by decide)) hzv
      · exact add_le_add hzu (hge2 4 1 (by decide) (by decide))
      · exact add_le_add hzu (hge2 4 2 (by decide) (by decide))
  exact absurd (hsum ▸ huv_le) (not_le_of_gt (lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) h3))

/-- Negative convexity witness: `{0, 2}` is not geodesically convex in `cycleGraph 5`. -/
theorem not_isConvexSet_cycleGraph_five_zero_two :
    ¬ IsConvexSet (cycleGraph 5) ({0, 2} : Set (Fin 5)) := by
  intro hconv
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  let p : (cycleGraph 5).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hed : (cycleGraph 5).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, h01, h12.symm⟩⟩
  have h1 : (1 : Fin 5) ∈ ({0, 2} : Set (Fin 5)) :=
    hconv (by simp) (by simp) p (by simp [p, hed]) 1 (by simp [p])
  revert h1; decide

/-- Negative convexity witness: `{0, 1, 2}` is not geodesically convex in `cycleGraph 4`
(because `0 - 3 - 2` is a shortest `0, 2`-path leaving `{0, 1, 2}`). -/
theorem not_isConvexSet_cycleGraph_four_zero_one_two :
    ¬ IsConvexSet (cycleGraph 4) ({0, 1, 2} : Set (Fin 4)) := by
  intro hconv
  have h03 : (cycleGraph 4).Adj 0 3 := by decide
  have h32 : (cycleGraph 4).Adj 3 2 := by decide
  let p : (cycleGraph 4).Walk 0 2 := Walk.cons h03 (Walk.cons h32 Walk.nil)
  have hed : (cycleGraph 4).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨3, h03, h32.symm⟩⟩
  have h3 : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) :=
    hconv (by simp) (by simp) p (by simp [p, hed]) 3 (by simp [p])
  revert h3; decide

/-- Positive Cartesian layer witness: the horizontal layer at `1` in `pathGraph 3 □ pathGraph 3`
is geodesically convex. -/
theorem isConvexSet_pathGraph_three_boxProd_layer :
    IsConvexSet (pathGraph 3 □ pathGraph 3)
      (Set.range ((pathGraph 3).boxProdLeft (pathGraph 3) 1)) :=
  isConvexSet_range_boxProdLeft (pathGraph 3) (pathGraph 3) 1

/-- Positive $C_4$ witness: `{0, 1} ×ˢ {0, 1}` is geodesically convex in
`pathGraph 3 □ pathGraph 3`. -/
theorem isConvexSet_pathGraph_three_boxProd_square :
    IsConvexSet (pathGraph 3 □ pathGraph 3)
      (({0, 1} : Set (Fin 3)) ×ˢ ({0, 1} : Set (Fin 3))) :=
  isConvexSet_boxProd_pair (by decide : (pathGraph 3).Adj 0 1) (by decide : (pathGraph 3).Adj 0 1)

/-- `pathGraph 4` is a block graph. -/
theorem isBlockGraph_pathGraph_four : IsBlockGraph (pathGraph 4) :=
  IsTree.isBlockGraph (isTree_pathGraph_add_one 3)

/-- `pathGraph 4` has mutual-visibility number `2` (attained by its two leaves `{0, 3}`). -/
theorem mutualVisibilityNumber_pathGraph_four : mutualVisibilityNumber (pathGraph 4) = 2 := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  rw [IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT]
  have hset : (pathGraph 4).leafSet = ({0, 3} : Set (Fin 4)) := by
    ext v
    rw [mem_leafSet_iff_degree_eq_one]
    fin_cases v <;> decide
  rw [hset, Set.ncard_pair (by decide)]


/-- `completeGraph (Fin 3)` (`K_3`) has mutual-visibility number `3`. -/
theorem mutualVisibilityNumber_completeGraph_fin_three :
    mutualVisibilityNumber (completeGraph (Fin 3)) = 3 := by
  rw [isBlockGraph_completeGraph_fin_three.mutualVisibilityNumber_eq_ncard_nonCutVerts
    connected_top]
  have hset : {v : Fin 3 | ¬ (completeGraph (Fin 3)).IsCutVertex v} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact not_isCutVertex_completeGraph v
  rw [hset, Set.ncard_univ, Nat.card_fin]

end ConcreteWitnesses

end PaperLib.SimpleGraph
