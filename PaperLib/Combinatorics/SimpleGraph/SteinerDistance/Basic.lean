/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

/-!
# Steiner Distance in Simple Graphs

This module defines the *Steiner distance* `PaperLib.SimpleGraph.steinerDist G S` of a vertex
subset `S ⊆ V` in an arbitrary simple graph `G : SimpleGraph V` and establishes its foundational
structural, metric, tree-hull, and closed-form properties under standard Lean axioms:

1. **Definition and finite-graph specialization (`PaperLib.SimpleGraph.steinerDist`,
   `PaperLib.SimpleGraph.steinerDist_eq_sInf_of_finite`)**: `steinerDist G S` is the minimum number
   of edges `H.edgeSet.ncard` among all connected subgraphs `H : G.Subgraph` with finite vertex set
   `H.verts.Finite` containing `S` (defaulting to `0` when no such finite connected subgraph
   exists). The explicit `H.verts.Finite` guard prevents infinite subgraphs on infinite vertex
   types from collapsing `H.edgeSet.ncard` to `0` via `Set.Infinite.ncard`.
2. **Base values, attainment, monotonicity, isomorphism invariance, and metric laws**:
   vanishing on empty, singleton, subsingleton, and infinite vertex sets; upper bounds from
   witnessing connected subgraphs; attainment of the minimum on finite subsets of connected graphs
   (`PaperLib.SimpleGraph.Connected.exists_subgraph_steinerDist`); subset monotonicity
   (`PaperLib.SimpleGraph.Connected.steinerDist_mono`) and supergraph antitonicity
   (`PaperLib.SimpleGraph.Connected.steinerDist_anti`); invariance under graph isomorphisms
   (`PaperLib.SimpleGraph.Iso.steinerDist_image`,
   `PaperLib.SimpleGraph.Iso.steinerDist_coe_map`); agreement with ordinary graph distance on pairs
   (`PaperLib.SimpleGraph.Connected.steinerDist_pair_eq_dist`); the cardinality lower bound
   `S.ncard - 1 ≤ steinerDist G S` and positivity characterization
   `0 < steinerDist G S ↔ S.Nontrivial`; and subadditivity over unions with nonempty intersection
   (`PaperLib.SimpleGraph.Connected.steinerDist_union_le`).
3. **Exact subtree-hull formulas on trees
   (`PaperLib.SimpleGraph.IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull`,
   `PaperLib.SimpleGraph.IsTree.steinerDist_eq_ncard_verts_subtreeHull_sub_one`)**: in any tree
   `T`, the Steiner distance of a nonempty finite set `S` is realized uniquely by its subtree hull
   `T.subtreeHull S`, equaling `(T.subtreeHull S).edgeSet.ncard` and
   `(T.subtreeHull S).verts.ncard - 1`.
4. **Closed-form evaluations and concrete witnesses
   (`PaperLib.SimpleGraph.steinerDist_pathGraph_coe`, `PaperLib.SimpleGraph.steinerDist_top_coe`,
   `PaperLib.SimpleGraph.steinerDist_top`, `PaperLib.SimpleGraph.steinerDist_pathGraph_five_triple`,
   `PaperLib.SimpleGraph.steinerDist_hasse_int_pair`)**: exact span formula `max' S - min' S` on
   `pathGraph m`, exact value `S.card - 1` on complete graphs `⊤`, and concrete evaluations on
   finite and infinite graphs alongside sharpness witnesses for disconnected graphs and infinite
   subsets.

## Main definitions

- `PaperLib.SimpleGraph.steinerDist`: minimum number of edges of a finite-vertex connected
  subgraph containing `S`.

## Main results

- `PaperLib.SimpleGraph.steinerDist_def`, `PaperLib.SimpleGraph.steinerDist_eq_sInf_of_finite`
- `PaperLib.SimpleGraph.steinerDist_empty`, `PaperLib.SimpleGraph.steinerDist_singleton`,
  `PaperLib.SimpleGraph.steinerDist_eq_zero_of_subsingleton`,
  `PaperLib.SimpleGraph.steinerDist_eq_zero_of_infinite`,
  `PaperLib.SimpleGraph.steinerDist_le_ncard_edgeSet`
- `PaperLib.SimpleGraph.Connected.exists_subgraph_steinerDist`,
  `PaperLib.SimpleGraph.Connected.steinerDist_mono`,
  `PaperLib.SimpleGraph.Connected.steinerDist_anti`,
  `PaperLib.SimpleGraph.Iso.steinerDist_image`, `PaperLib.SimpleGraph.Iso.steinerDist_coe_map`
- `PaperLib.SimpleGraph.Connected.steinerDist_pair_eq_dist`,
  `PaperLib.SimpleGraph.Connected.dist_le_steinerDist`,
  `PaperLib.SimpleGraph.Connected.ncard_sub_one_le_steinerDist`,
  `PaperLib.SimpleGraph.Connected.steinerDist_pos_iff`,
  `PaperLib.SimpleGraph.Connected.steinerDist_eq_zero_iff`,
  `PaperLib.SimpleGraph.Connected.steinerDist_union_le`,
  `PaperLib.SimpleGraph.Connected.steinerDist_insert_le`
- `PaperLib.SimpleGraph.IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull`,
  `PaperLib.SimpleGraph.IsTree.steinerDist_eq_ncard_verts_subtreeHull_sub_one`
- `PaperLib.SimpleGraph.steinerDist_pathGraph_coe`, `PaperLib.SimpleGraph.steinerDist_top_coe`,
  `PaperLib.SimpleGraph.steinerDist_top`, `PaperLib.SimpleGraph.steinerDist_pathGraph_five_triple`,
  `PaperLib.SimpleGraph.steinerDist_hasse_int_pair`,
  `PaperLib.SimpleGraph.steinerDist_bot_fin_two_univ`,
  `PaperLib.SimpleGraph.steinerDist_hasse_int_univ`

## References

- G. Chartrand, O. R. Oellermann, S. Tian, and H. B. Zou, *Steiner distance in graphs*,
  Časopis pro pěstování matematiky 114 (1989), 399–410. DOI: `10.21136/cpm.1989.118395`.
- W. Goddard and O. R. Oellermann, *Distance in Graphs*, in *Structural Analysis of Complex
  Networks*, Birkhäuser, 2011, 49–72. DOI: `10.1007/978-0-8176-4789-6_3`.
- R. Diestel, *Graph Theory*, 5th ed., Springer, 2017. DOI: `10.1007/978-3-662-53622-3`.
* Ali Azimi, R. B. Bapat, Shivani Goel, *Steiner distance matrix of caterpillar graphs*,
  arXiv:2108.12798 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Definition and Finite Specialization -/

section Defs

variable {V : Type*}

/-- The *Steiner distance* `steinerDist G S` among a set of vertices `S ⊆ V` in a simple graph
`G` is the minimum number of edges (`H.edgeSet.ncard`) among all connected subgraphs `H` of `G`
with finite vertex set satisfying `S ⊆ H.verts` (defaulting to `0` if no such subgraph exists,
or when `S` has at most one vertex). -/
noncomputable def steinerDist (G : SimpleGraph V) (S : Set V) : ℕ :=
  sInf {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧ S ⊆ H.verts ∧ H.edgeSet.ncard = n}

/-- Definitional unfolding of `PaperLib.SimpleGraph.steinerDist`. -/
theorem steinerDist_def (G : SimpleGraph V) (S : Set V) :
    steinerDist G S =
      sInf {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧ S ⊆ H.verts ∧
        H.edgeSet.ncard = n} := by
  rfl

/-- On a finite vertex type, the vertex-finiteness condition in `PaperLib.SimpleGraph.steinerDist`
holds automatically, so `steinerDist G S` is the infimum of `H.edgeSet.ncard` over all connected
subgraphs `H` of `G` containing `S`. -/
theorem steinerDist_eq_sInf_of_finite [Finite V] (G : SimpleGraph V) (S : Set V) :
    steinerDist G S =
      sInf {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ S ⊆ H.verts ∧ H.edgeSet.ncard = n} := by
  rw [steinerDist_def]
  congr 1
  ext n
  simp [Set.toFinite]

end Defs

/-! ### Private Subgraph and Walk Cardinality Helpers -/

section Helpers

variable {V W : Type*}

private theorem edgeSet_ncard_coe {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private theorem finite_edgeSet_of_finite_verts {G : SimpleGraph V} {H : G.Subgraph}
    (hfin : H.verts.Finite) : H.edgeSet.Finite := by
  have : Finite H.verts := hfin.to_subtype
  rw [← H.image_coe_edgeSet_coe]
  exact (Set.toFinite H.coe.edgeSet).image _

private theorem ncard_verts_le_ncard_edgeSet_add_one {G : SimpleGraph V} {H : G.Subgraph}
    (hconn : H.Connected) : H.verts.ncard ≤ H.edgeSet.ncard + 1 := by
  have hle := hconn.coe.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq, edgeSet_ncard_coe] at hle

private theorem ncard_edgeSet_add_one_of_isSubtree {G : SimpleGraph V} {H : G.Subgraph}
    (hH : H.IsSubtree) (hfin : H.verts.Finite) : H.edgeSet.ncard + 1 = H.verts.ncard := by
  have : Finite H.verts := hfin.to_subtype
  have heq := hH.isTree.ncard_edgeSet_add_one
  rwa [Nat.card_coe_set_eq, edgeSet_ncard_coe] at heq

private theorem connected_map {G : SimpleGraph V} {G' : SimpleGraph W} (f : G →g G')
    {K : G.Subgraph} (hconn : K.Connected) : (K.map f).Connected := by
  let φ : K.coe →g (K.map f).coe :=
    { toFun := fun v ↦ ⟨f v.val, ⟨v.val, v.property, rfl⟩⟩
      map_rel' := fun hab ↦ ⟨_, _, hab, rfl, rfl⟩ }
  rw [Subgraph.connected_iff]
  refine ⟨⟨?_⟩, hconn.nonempty.image f⟩
  rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
  exact (hconn ⟨u, hu⟩ ⟨v, hv⟩).map φ

private theorem iso_exists_subgraph_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A : Set V) (n : ℕ) :
    (∃ K : G.Subgraph, K.Connected ∧ K.verts.Finite ∧ A ⊆ K.verts ∧ K.edgeSet.ncard = n) →
    (∃ K' : H.Subgraph, K'.Connected ∧ K'.verts.Finite ∧ e '' A ⊆ K'.verts ∧
      K'.edgeSet.ncard = n) := by
  rintro ⟨K, hconn, hfin, hAK, rfl⟩
  refine ⟨K.map e.toHom, connected_map e.toHom hconn, hfin.image e, Set.image_mono hAK, ?_⟩
  rw [Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)

private theorem ncard_edgeSet_walk_le {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.edgeSet.ncard ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    rw [Walk.edgeSet_cons, Walk.length_cons]
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_edgeSet_walk_le p) 1)

private theorem finite_verts_toSubgraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.toSubgraph.verts.Finite := by
  rw [Walk.verts_toSubgraph]
  exact List.finite_toSet p.support

private theorem exists_connected_finite_subgraph_of_finite {G : SimpleGraph V} (hG : G.Connected)
    {S : Set V} (hfin : S.Finite) :
    ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧ S ⊆ H.verts := by
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨G.singletonSubgraph v₀, Subgraph.singletonSubgraph_connected,
      by simp, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨H, hconn, hfinH, hsH⟩ := ih
    obtain ⟨u, hu⟩ := hconn.nonempty
    obtain ⟨p⟩ := hG u a
    refine ⟨H ⊔ p.toSubgraph, ?_, hfinH.union (finite_verts_toSubgraph p), ?_⟩
    · exact Subgraph.connected_sup hconn.preconnected p.toSubgraph_connected.preconnected
        ⟨u, hu, p.start_mem_verts_toSubgraph⟩
    · exact Set.insert_subset (Or.inr p.end_mem_verts_toSubgraph)
        (hsH.trans Set.subset_union_left)

end Helpers

/-! ### Base Values, Attainment, Monotonicity, Isomorphism Invariance, and Metric Laws -/

section Basic

variable {V : Type*}

/-- Every connected subgraph `H` with finite vertex set containing `S` upper-bounds the Steiner
distance `steinerDist G S` by `H.edgeSet.ncard`. -/
theorem steinerDist_le_ncard_edgeSet {G : SimpleGraph V} {S : Set V} {H : G.Subgraph}
    (hconn : H.Connected) (hfin : H.verts.Finite) (hsub : S ⊆ H.verts) :
    steinerDist G S ≤ H.edgeSet.ncard := by
  rw [steinerDist_def]
  exact Nat.sInf_le ⟨H, hconn, hfin, hsub, rfl⟩

/-- The Steiner distance of the empty vertex set is `0`. -/
@[simp, grind =]
theorem steinerDist_empty (G : SimpleGraph V) : steinerDist G ∅ = 0 := by
  rcases isEmpty_or_nonempty V with hV | hne
  · have hemp : {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧ ∅ ⊆ H.verts ∧
        H.edgeSet.ncard = n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hconn, _⟩ ↦
        let ⟨x, _⟩ := hconn.nonempty
        isEmptyElim x
    rw [steinerDist_def, hemp, Nat.sInf_empty]
  · obtain ⟨v⟩ := hne
    refine Nat.eq_zero_of_le_zero ?_
    simpa using steinerDist_le_ncard_edgeSet
      (H := G.singletonSubgraph v) Subgraph.singletonSubgraph_connected
      (by simp) (Set.empty_subset _)

/-- The Steiner distance of any singleton vertex set `{v}` is `0`. -/
@[simp, grind =]
theorem steinerDist_singleton (G : SimpleGraph V) (v : V) : steinerDist G {v} = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  simpa using steinerDist_le_ncard_edgeSet
    (H := G.singletonSubgraph v) Subgraph.singletonSubgraph_connected (by simp)
    (by simp)

/-- The Steiner distance of any subsingleton vertex set (empty or singleton) is `0`. -/
theorem steinerDist_eq_zero_of_subsingleton {G : SimpleGraph V} {S : Set V}
    (hS : S.Subsingleton) : steinerDist G S = 0 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨v, rfl⟩
  · exact steinerDist_empty G
  · exact steinerDist_singleton G v

/-- For an infinite subset `S`, no finite-vertex subgraph can contain `S`, so `steinerDist G S`
takes the `sInf ∅` default value `0`. -/
theorem steinerDist_eq_zero_of_infinite {G : SimpleGraph V} {S : Set V}
    (hS : S.Infinite) : steinerDist G S = 0 := by
  have hemp : {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧ S ⊆ H.verts ∧
      H.edgeSet.ncard = n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hfin, hsub, _⟩ ↦ hS (hfin.subset hsub)
  rw [steinerDist_def, hemp, Nat.sInf_empty]

/-- In a connected graph `G`, the Steiner distance of any finite vertex subset `S` is attained by a
connected subgraph `H` with finite vertex set containing `S`. -/
theorem Connected.exists_subgraph_steinerDist {G : SimpleGraph V} (hG : G.Connected) {S : Set V}
    (hfin : S.Finite) :
    ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧ S ⊆ H.verts ∧
      H.edgeSet.ncard = steinerDist G S := by
  obtain ⟨H₀, hconn₀, hfin₀, hsub₀⟩ := exists_connected_finite_subgraph_of_finite hG hfin
  exact Nat.sInf_mem (s := {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧
    S ⊆ H.verts ∧ H.edgeSet.ncard = n}) ⟨H₀.edgeSet.ncard, H₀, hconn₀, hfin₀, hsub₀, rfl⟩

/-- In a connected graph `G`, Steiner distance is monotone under inclusion among finite vertex
subsets. -/
theorem Connected.steinerDist_mono {G : SimpleGraph V} (hG : G.Connected) {S T : Set V}
    (hST : S ⊆ T) (hT : T.Finite) : steinerDist G S ≤ steinerDist G T := by
  obtain ⟨H, hconn, hfin, hTH, hcard⟩ := Connected.exists_subgraph_steinerDist hG hT
  rw [← hcard]
  exact steinerDist_le_ncard_edgeSet hconn hfin (hST.trans hTH)

/-- Adding edges to a connected graph `G` can only decrease or preserve the Steiner distance of any
finite vertex subset `S`. -/
theorem Connected.steinerDist_anti {G G' : SimpleGraph V} (hle : G ≤ G') (hG : G.Connected)
    {S : Set V} (hfin : S.Finite) : steinerDist G' S ≤ steinerDist G S := by
  obtain ⟨H, hconn, hfinH, hSH, hcard⟩ := Connected.exists_subgraph_steinerDist hG hfin
  rw [← hcard]
  have hsub : S ⊆ (H.map (Hom.ofLE hle)).verts := by simpa using hSH
  have hfin' : (H.map (Hom.ofLE hle)).verts.Finite := by simpa using hfinH
  refine (steinerDist_le_ncard_edgeSet (connected_map (Hom.ofLE hle) hconn) hfin' hsub).trans_eq ?_
  rw [Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective Function.injective_id)

/-- Graph isomorphisms preserve the Steiner distance of any vertex subset. -/
theorem Iso.steinerDist_image {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : steinerDist H (e '' S) = steinerDist G S := by
  rw [steinerDist_def, steinerDist_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hn ↦ ?_, iso_exists_subgraph_imp e S n⟩
  obtain ⟨K, hconn, hfin, hsub, hcard⟩ := iso_exists_subgraph_imp e.symm (e '' S) n hn
  refine ⟨K, hconn, hfin, ?_, hcard⟩
  simpa [Set.image_image, e.symm_apply_apply] using hsub

/-- Graph isomorphisms preserve the Steiner distance of any finite vertex set `S : Finset V` mapped
along `e.toEquiv.toEmbedding`. -/
theorem Iso.steinerDist_coe_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Finset V) :
    steinerDist H ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) =
      steinerDist G (S : Set V) := by
  rw [Finset.coe_map]
  exact Iso.steinerDist_image e (S : Set V)

/-- In a connected graph `G`, the Steiner distance of a two-element set `{u, v}` coincides with the
ordinary graph distance `G.dist u v`. -/
theorem Connected.steinerDist_pair_eq_dist {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    steinerDist G {u, v} = G.dist u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hlen⟩ := hG.exists_walk_length_eq_dist u v
    have hsub : ({u, v} : Set V) ⊆ p.toSubgraph.verts := by
      intro x hx
      rcases hx with rfl | rfl
      · exact p.start_mem_verts_toSubgraph
      · exact p.end_mem_verts_toSubgraph
    calc
      steinerDist G {u, v} ≤ p.toSubgraph.edgeSet.ncard :=
        steinerDist_le_ncard_edgeSet p.toSubgraph_connected (finite_verts_toSubgraph p) hsub
      _ = p.edgeSet.ncard := by rw [Walk.edgeSet_toSubgraph]
      _ ≤ p.length := ncard_edgeSet_walk_le p
      _ = G.dist u v := hlen
  · obtain ⟨H, hconn, hfinH, huvH, hcard⟩ :=
      Connected.exists_subgraph_steinerDist hG ((Set.finite_singleton v).insert u)
    have hu : u ∈ H.verts := huvH (Set.mem_insert u {v})
    have hv : v ∈ H.verts := huvH (Set.mem_insert_of_mem u (Set.mem_singleton v))
    obtain ⟨q, hq⟩ := (hconn ⟨u, hu⟩ ⟨v, hv⟩).exists_isPath
    have hft : Fintype H.verts := hfinH.fintype
    have hsup : q.length + 1 ≤ H.verts.ncard := by
      calc
        q.length + 1 = q.support.length := q.length_support.symm
        _ ≤ Fintype.card H.verts := hq.support_nodup.length_le_card
        _ = H.verts.ncard := Set.fintypeCard_eq_ncard H.verts
    have hedge : H.verts.ncard ≤ H.edgeSet.ncard + 1 := ncard_verts_le_ncard_edgeSet_add_one hconn
    have hdist : G.dist u v ≤ q.length := by
      rw [← Walk.length_map H.hom q]
      exact G.dist_le (q.map H.hom)
    omega

/-- In a connected graph `G`, the pairwise distance between any two vertices `u, v` of a finite
subset `S` is at most `steinerDist G S`. -/
theorem Connected.dist_le_steinerDist {G : SimpleGraph V} (hG : G.Connected) {S : Set V}
    (hfin : S.Finite) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    G.dist u v ≤ steinerDist G S := by
  rw [← Connected.steinerDist_pair_eq_dist hG u v]
  exact Connected.steinerDist_mono hG (Set.pair_subset hu hv) hfin

/-- In a connected graph `G`, any finite vertex subset `S` satisfies
`S.ncard - 1 ≤ steinerDist G S`. -/
theorem Connected.ncard_sub_one_le_steinerDist {G : SimpleGraph V} (hG : G.Connected) {S : Set V}
    (hfin : S.Finite) : S.ncard - 1 ≤ steinerDist G S := by
  obtain ⟨H, hconn, hfinH, hSH, hcard⟩ := Connected.exists_subgraph_steinerDist hG hfin
  have h1 : S.ncard ≤ H.verts.ncard := Set.ncard_le_ncard hSH hfinH
  have h2 : H.verts.ncard ≤ H.edgeSet.ncard + 1 := ncard_verts_le_ncard_edgeSet_add_one hconn
  omega

/-- In a connected graph `G`, a finite subset `S` has positive Steiner distance if and only if `S`
contains at least two distinct vertices. -/
theorem Connected.steinerDist_pos_iff {G : SimpleGraph V} (hG : G.Connected) {S : Set V}
    (hfin : S.Finite) : 0 < steinerDist G S ↔ S.Nontrivial := by
  refine ⟨fun hpos ↦ ?_, fun hnt ↦ ?_⟩
  · by_contra hnot
    rw [steinerDist_eq_zero_of_subsingleton (Set.not_nontrivial_iff.mp hnot)] at hpos
    exact lt_irrefl 0 hpos
  · have h1 : 1 < S.ncard := Set.one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨hnt, hfin⟩
    have h2 : S.ncard - 1 ≤ steinerDist G S := Connected.ncard_sub_one_le_steinerDist hG hfin
    omega

/-- In a connected graph `G`, a finite subset `S` has Steiner distance `0` if and only if `S` is a
subsingleton. -/
theorem Connected.steinerDist_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected) {S : Set V}
    (hfin : S.Finite) : steinerDist G S = 0 ↔ S.Subsingleton := by
  refine ⟨fun h0 ↦ ?_, steinerDist_eq_zero_of_subsingleton⟩
  rw [← Set.not_nontrivial_iff, ← Connected.steinerDist_pos_iff hG hfin, h0]
  exact Nat.not_lt_zero 0

/-- Generalized triangle inequality (union subadditivity) for Steiner distance: in a connected graph
`G`, if two finite subsets `S₁` and `S₂` share at least one vertex, then
`steinerDist G (S₁ ∪ S₂) ≤ steinerDist G S₁ + steinerDist G S₂`. -/
theorem Connected.steinerDist_union_le {G : SimpleGraph V} (hG : G.Connected) {S₁ S₂ : Set V}
    (h₁ : S₁.Finite) (h₂ : S₂.Finite) (hinter : (S₁ ∩ S₂).Nonempty) :
    steinerDist G (S₁ ∪ S₂) ≤ steinerDist G S₁ + steinerDist G S₂ := by
  obtain ⟨H₁, hconn₁, hfin₁, hsub₁, hcard₁⟩ := Connected.exists_subgraph_steinerDist hG h₁
  obtain ⟨H₂, hconn₂, hfin₂, hsub₂, hcard₂⟩ := Connected.exists_subgraph_steinerDist hG h₂
  obtain ⟨w, hw₁, hw₂⟩ := hinter
  have hconn : (H₁ ⊔ H₂).Connected :=
    Subgraph.connected_sup hconn₁.preconnected hconn₂.preconnected ⟨w, hsub₁ hw₁, hsub₂ hw₂⟩
  calc
    steinerDist G (S₁ ∪ S₂) ≤ (H₁ ⊔ H₂).edgeSet.ncard :=
      steinerDist_le_ncard_edgeSet hconn (hfin₁.union hfin₂) (Set.union_subset_union hsub₁ hsub₂)
    _ = (H₁.edgeSet ∪ H₂.edgeSet).ncard := by rw [Subgraph.edgeSet_sup]
    _ ≤ H₁.edgeSet.ncard + H₂.edgeSet.ncard := Set.ncard_union_le _ _
    _ = steinerDist G S₁ + steinerDist G S₂ := by rw [hcard₁, hcard₂]

/-- Adjoining a vertex `v` to a finite subset `S` containing `u` increases `steinerDist G` by at
most `G.dist u v`. -/
theorem Connected.steinerDist_insert_le {G : SimpleGraph V} (hG : G.Connected) {S : Set V}
    (hfin : S.Finite) {u : V} (hu : u ∈ S) (v : V) :
    steinerDist G (insert v S) ≤ steinerDist G S + G.dist u v := by
  have heq : insert v S = S ∪ {u, v} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hx
    · rintro (hx | rfl | rfl)
      · exact Or.inr hx
      · exact Or.inr hu
      · exact Or.inl rfl
  rw [heq, ← Connected.steinerDist_pair_eq_dist hG u v]
  exact Connected.steinerDist_union_le hG hfin ((Set.finite_singleton v).insert u)
    ⟨u, hu, Set.mem_insert u {v}⟩

end Basic

/-! ### Exact Subtree-Hull Formulas on Trees -/

section Trees

variable {V : Type*}

/-- In a tree `T`, the Steiner distance of any nonempty finite vertex subset `S` equals the number
of edges of its subtree hull `T.subtreeHull S`. -/
theorem IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hS : S.Nonempty) (hfin : S.Finite) :
    steinerDist T S = (T.subtreeHull S).edgeSet.ncard := by
  have hsub₀ : (T.subtreeHull S).IsSubtree := hT.isSubtree_subtreeHull hS
  have hfin₀ : (T.subtreeHull S).verts.Finite := (hT.finite_verts_subtreeHull_iff S).mpr hfin
  refine le_antisymm
    (steinerDist_le_ncard_edgeSet hsub₀.connected hfin₀ (T.subset_verts_subtreeHull S)) ?_
  obtain ⟨H, hconn, hfinH, hSH, hcard⟩ := Connected.exists_subgraph_steinerDist hT.connected hfin
  rw [← hcard]
  have hHsub : H.IsSubtree :=
    (Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic H).mpr hconn
  have hle : T.subtreeHull S ≤ H := subtreeHull_le_of_isSubtree hHsub hSH
  exact Set.ncard_le_ncard (Subgraph.edgeSet_mono hle) (finite_edgeSet_of_finite_verts hfinH)

/-- In a tree `T`, the Steiner distance of any nonempty finite vertex subset `S` equals
`(T.subtreeHull S).verts.ncard - 1`. -/
theorem IsTree.steinerDist_eq_ncard_verts_subtreeHull_sub_one {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hS : S.Nonempty) (hfin : S.Finite) :
    steinerDist T S = (T.subtreeHull S).verts.ncard - 1 := by
  rw [IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull hT hS hfin]
  have hsub : (T.subtreeHull S).IsSubtree := hT.isSubtree_subtreeHull hS
  have hfin₀ : (T.subtreeHull S).verts.Finite := (hT.finite_verts_subtreeHull_iff S).mpr hfin
  have heq := ncard_edgeSet_add_one_of_isSubtree hsub hfin₀
  omega

end Trees

/-! ### Closed-Form Evaluations and Concrete Witnesses -/

section Families

private theorem sub_le_walk_length_pathGraph {m : ℕ} :
    ∀ {u v : Fin m} (w : (pathGraph m).Walk u v), (v : ℕ) - (u : ℕ) ≤ w.length
  | _, _, .nil => by simp
  | u, v, .cons hadj w => by
    have hstep := pathGraph_adj.mp hadj
    have hih := sub_le_walk_length_pathGraph w
    rw [Walk.length_cons]
    omega

private theorem exists_walk_pathGraph_of_add_eq {m : ℕ} :
    ∀ (k : ℕ) {a b : Fin m}, (a : ℕ) + k = (b : ℕ) → ∃ w : (pathGraph m).Walk a b, w.length = k
  | 0, a, b, h => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact ⟨.nil, rfl⟩
  | k + 1, a, b, h => by
    let a' : Fin m := ⟨(a : ℕ) + 1, by omega⟩
    have hadj : (pathGraph m).Adj a a' := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_add_eq k (a := a') (b := b) (by dsimp [a']; omega)
    exact ⟨.cons hadj w, by simp [hw]⟩

private theorem dist_pathGraph_of_le {m : ℕ} {a b : Fin m} (hab : a ≤ b) :
    (pathGraph m).dist a b = (b : ℕ) - (a : ℕ) := by
  have hm : m ≠ 0 := a.pos.ne'
  have hconn : (pathGraph m).Connected := connected_pathGraph.mpr hm
  refine le_antisymm ?_ ?_
  · have _ : (a : ℕ) ≤ (b : ℕ) := hab
    obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_add_eq ((b : ℕ) - (a : ℕ))
      (a := a) (b := b) (by omega)
    exact (dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
    exact (sub_le_walk_length_pathGraph w).trans_eq hw

/-- On the finite path graph `pathGraph m`, the Steiner distance of any nonempty
`S : Finset (Fin m)` equals the span `(S.max' hS : ℕ) - (S.min' hS : ℕ)` between its extreme
vertices. -/
theorem steinerDist_pathGraph_coe {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty) :
    steinerDist (pathGraph m) (S : Set (Fin m)) = (S.max' hS : ℕ) - (S.min' hS : ℕ) := by
  have ⟨x₀, _⟩ := hS
  have hT : (pathGraph m).IsTree := isTree_pathGraph.mpr x₀.pos.ne'
  let a : Fin m := S.min' hS
  let b : Fin m := S.max' hS
  have ha : a ∈ (S : Set (Fin m)) := Finset.min'_mem S hS
  have hb : b ∈ (S : Set (Fin m)) := Finset.max'_mem S hS
  have hS_sub : (S : Set (Fin m)) ⊆ (hT.pathSubgraph a b).verts := by
    intro x hx
    rw [hT.mem_verts_pathSubgraph_iff]
    exact Walk.mem_support_hasse_of_ge_of_le (hT.uniquePath a b)
      (S.min'_le x hx) (S.le_max' x hx)
  have hhull_S : (pathGraph m).subtreeHull (S : Set (Fin m)) = hT.pathSubgraph a b := by
    refine le_antisymm (subtreeHull_le_of_isSubtree (hT.isSubtree_pathSubgraph a b) hS_sub) ?_
    exact hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_subtreeHull ⟨a, ha⟩)
      ((pathGraph m).subset_verts_subtreeHull _ ha)
      ((pathGraph m).subset_verts_subtreeHull _ hb)
  have hhull_pair : (pathGraph m).subtreeHull ({a, b} : Set (Fin m)) = hT.pathSubgraph a b := by
    refine le_antisymm ?_ ?_
    · refine subtreeHull_le_of_isSubtree (hT.isSubtree_pathSubgraph a b) ?_
      exact Set.pair_subset (hT.left_mem_verts_pathSubgraph a b)
        (hT.right_mem_verts_pathSubgraph a b)
    · exact hT.pathSubgraph_le_of_isSubtree
        (hT.isSubtree_subtreeHull ⟨a, Set.mem_insert a {b}⟩)
        ((pathGraph m).subset_verts_subtreeHull _ (Set.mem_insert a {b}))
        ((pathGraph m).subset_verts_subtreeHull _ (Set.mem_insert_of_mem a (Set.mem_singleton b)))
  rw [IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull hT ⟨a, ha⟩ S.finite_toSet, hhull_S,
    ← hhull_pair,
    ← IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull hT ⟨a, Set.mem_insert a {b}⟩
      ((Set.finite_singleton b).insert a),
    Connected.steinerDist_pair_eq_dist hT.connected a b]
  exact dist_pathGraph_of_le (S.min'_le b hb)

/-- On the complete graph `⊤ : SimpleGraph V`, the Steiner distance of any finite vertex set
`S : Finset V` is `S.card - 1`. -/
theorem steinerDist_top_coe {V : Type*} (S : Finset V) :
    steinerDist (⊤ : SimpleGraph V) (S : Set V) = S.card - 1 := by
  classical
  rcases (S : Set V).subsingleton_or_nontrivial with hsub | hnt
  · rw [steinerDist_eq_zero_of_subsingleton hsub]
    have hle : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ hsub ha hb
    omega
  · obtain ⟨u, hu⟩ := hnt.nonempty
    have : Nonempty V := ⟨u⟩
    refine le_antisymm ?_ ?_
    · let star : (⊤ : SimpleGraph V).Subgraph :=
        { verts := (S : Set V)
          Adj := fun x y ↦ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ (x = u ∨ y = u)
          adj_sub := fun h ↦ h.2.2.1
          edge_vert := fun h ↦ h.1
          symm := ⟨fun _ _ ⟨hx, hy, hne, hor⟩ ↦ ⟨hy, hx, hne.symm, hor.symm⟩⟩ }
      have hconn : star.Connected := by
        rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
        refine ⟨⟨u, hu⟩, ?_⟩
        rintro ⟨v, hv⟩
        by_cases hvu : v = u
        · subst hvu; exact Reachable.rfl
        · exact Adj.reachable ⟨hu, hv, Ne.symm hvu, Or.inl rfl⟩
      have hedge_sub : star.edgeSet ⊆ (fun v ↦ s(u, v)) '' ((S.erase u : Finset V) : Set V) := by
        intro e he
        induction e using Sym2.ind with | _ x y =>
        rcases he with ⟨hx, hy, hne, rfl | rfl⟩
        · exact ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne.symm, hy⟩), rfl⟩
        · exact ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hx⟩), Sym2.eq_swap⟩
      have hfin_img : ((fun v ↦ s(u, v)) '' ((S.erase u : Finset V) : Set V)).Finite :=
        (S.erase u).finite_toSet.image _
      calc
        steinerDist (⊤ : SimpleGraph V) (S : Set V) ≤ star.edgeSet.ncard :=
          steinerDist_le_ncard_edgeSet hconn S.finite_toSet Set.Subset.rfl
        _ ≤ ((fun v ↦ s(u, v)) '' ((S.erase u : Finset V) : Set V)).ncard :=
          Set.ncard_le_ncard hedge_sub hfin_img
        _ ≤ ((S.erase u : Finset V) : Set V).ncard := Set.ncard_image_le (S.erase u).finite_toSet
        _ = (S.erase u).card := Set.ncard_coe_finset _
        _ = S.card - 1 := Finset.card_erase_of_mem hu
    · simpa [Set.ncard_coe_finset] using
        Connected.ncard_sub_one_le_steinerDist (connected_top (V := V)) S.finite_toSet

/-- Set-level form of `PaperLib.SimpleGraph.steinerDist_top_coe`: on `⊤ : SimpleGraph V`, the
Steiner distance of any finite subset `S ⊆ V` equals `S.ncard - 1`. -/
theorem steinerDist_top {V : Type*} {S : Set V} (hfin : S.Finite) :
    steinerDist (⊤ : SimpleGraph V) S = S.ncard - 1 := by
  have heq : S = (hfin.toFinset : Set V) := (Set.Finite.coe_toFinset hfin).symm
  rw [heq, steinerDist_top_coe, Set.ncard_coe_finset]

/-- Concrete benchmark on `pathGraph 5`: the Steiner distance of `{0, 2, 4}` is `4`. -/
theorem steinerDist_pathGraph_five_triple :
    steinerDist (pathGraph 5) ({0, 2, 4} : Set (Fin 5)) = 4 := by
  let S : Finset (Fin 5) := {0, 2, 4}
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hcoe : ({0, 2, 4} : Set (Fin 5)) = (S : Set (Fin 5)) := by simp [S]
  have hmax : S.max' hS = 4 :=
    le_antisymm (Fin.le_last _) (S.le_max' 4 (by simp [S]))
  have hmin : S.min' hS = 0 :=
    le_antisymm (S.min'_le 0 (by simp [S])) (Fin.zero_le _)
  rw [hcoe, steinerDist_pathGraph_coe S hS, hmax, hmin]
  rfl

/-- Concrete benchmark on the infinite integer line `hasse ℤ`: the Steiner distance of `{0, 2}` is
`2` (demonstrating that the `H.verts.Finite` guard prevents infinite subgraphs from collapsing
`steinerDist` to `0`). -/
theorem steinerDist_hasse_int_pair :
    steinerDist (hasse ℤ) ({0, 2} : Set ℤ) = 2 := by
  rw [IsTree.steinerDist_eq_ncard_verts_subtreeHull_sub_one isTree_hasse_int ⟨0, by simp⟩ (by simp),
    verts_subtreeHull_hasse_int_pair]
  have h0 : (0 : ℤ) ∉ ({1, 2} : Set ℤ) := by simp
  have h1 : (1 : ℤ) ∉ ({2} : Set ℤ) := by simp
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1, Set.ncard_singleton]

/-- Sharpness witness for connectedness: on the disconnected edgeless graph
`⊥ : SimpleGraph (Fin 2)`, the nontrivial finite vertex set `Set.univ` has Steiner distance `0`. -/
theorem steinerDist_bot_fin_two_univ :
    steinerDist (⊥ : SimpleGraph (Fin 2)) Set.univ = 0 := by
  have hemp : {n : ℕ | ∃ H : (⊥ : SimpleGraph (Fin 2)).Subgraph,
      H.Connected ∧ H.verts.Finite ∧ Set.univ ⊆ H.verts ∧ H.edgeSet.ncard = n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨H, hconn, _, huniv, _⟩ ↦
      not_exists_isSubtree_univ_bot_fin_two
        ⟨H, (Subgraph.isSubtree_iff_connected_of_isAcyclic isAcyclic_bot H).mpr hconn, huniv⟩
  rw [steinerDist_def, hemp, Nat.sInf_empty]

/-- Sharpness witness for finiteness: on the connected infinite tree `hasse ℤ`, the infinite vertex
set `Set.univ` has Steiner distance `0`. -/
theorem steinerDist_hasse_int_univ :
    steinerDist (hasse ℤ) Set.univ = 0 :=
  steinerDist_eq_zero_of_infinite Set.infinite_univ

end Families

end PaperLib.SimpleGraph
