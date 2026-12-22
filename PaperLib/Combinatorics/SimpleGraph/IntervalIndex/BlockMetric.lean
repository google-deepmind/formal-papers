/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

import Mathlib.Basic.Finite.Sum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Distance levels, isometric blocks, and leaf blocks

This module develops metric and block-decomposition properties of simple graphs on top of
`Mathlib.Combinatorics.SimpleGraph.Diam` and `TauCeti.Combinatorics.SimpleGraph.Connectivity`:

1. **Distance levels**: the `i`-th distance level `PaperLib.SimpleGraph.distLevel G u i` of a
   vertex `u`, guarded by reachability so that level `0` is `{u}` even in disconnected graphs. We
   establish disjointness, adjacency transition bounds, predecessor existence, path-level
   intersection, the lower bound `2 ≤ (distLevel G u i).encard` (and `.ncard` on finite graphs)
   for internal levels in `2`-vertex-connected graphs, and the finite-graph bound
   `(G.eccent u).toNat ≤ G.diam`.
2. **Isometricity of blocks**: every path between two vertices of a block stays inside the block,
   so the induced subgraph on a block is isometric (`edist` and `dist` agree with the ambient
   graph) and its (extended) diameter is bounded by that of `G`.
3. **Leaf blocks and walk separation**: a leaf block `PaperLib.SimpleGraph.IsLeafBlock G B` is a
   block containing a unique cut vertex of `G`. Every walk from a leaf block to its complement
   passes through that cut vertex, yielding exact distance additivity across the cut vertex,
   disjointness of leaf-block interiors from other blocks, `2`-vertex-connectivity and order
   `≥ 3` of leaf blocks under minimum degree `≥ 2`, characterization as degree-`1` vertices of
   `G.blockCutGraph`, and existence of at least two distinct leaf blocks in any finite connected
   graph with a cut vertex.
4. **Nontrivial witnesses**: positive and negative `[Nontrivial]` witnesses on `pathGraph 3` and
   `completeGraph (Fin 3)`.

## Main declarations

* `PaperLib.SimpleGraph.distLevel`: the set of vertices reachable from `u` at distance `i`.
* `PaperLib.SimpleGraph.distLevel_zero_eq`, `PaperLib.SimpleGraph.distLevel_one_eq`,
  `PaperLib.SimpleGraph.pairwiseDisjoint_distLevel`,
  `PaperLib.SimpleGraph.mem_distLevel_of_adj`,
  `PaperLib.SimpleGraph.exists_adj_pred_of_mem_distLevel`,
  `PaperLib.SimpleGraph.exists_mem_support_distLevel`,
  `PaperLib.SimpleGraph.nonempty_distLevel_of_le_dist`.
* `PaperLib.SimpleGraph.two_le_encard_distLevel_of_isVertexConnected_two`,
  `PaperLib.SimpleGraph.ncard_distLevel_ge_two_of_isVertexConnected_two`: internal distance
  levels in a `2`-vertex-connected graph have cardinality at least `2`.
* `PaperLib.SimpleGraph.Connected.eccent_toNat_le_diam`: finite eccentricity bound by diameter.
* `PaperLib.SimpleGraph.Walk.IsPath.subset_of_isBlock`,
  `PaperLib.SimpleGraph.IsBlock.edist_induce`, `PaperLib.SimpleGraph.IsBlock.dist_induce`,
  `PaperLib.SimpleGraph.IsBlock.ediam_le`, `PaperLib.SimpleGraph.IsBlock.diam_le`:
  isometricity of blocks.
* `PaperLib.SimpleGraph.IsLeafBlock`,
  `PaperLib.SimpleGraph.IsLeafBlock.mem_support_of_mem_of_notMem`,
  `PaperLib.SimpleGraph.IsLeafBlock.edist_add`, `PaperLib.SimpleGraph.IsLeafBlock.dist_add`,
  `PaperLib.SimpleGraph.IsLeafBlock.disjoint_diff_of_isBlock`,
  `PaperLib.SimpleGraph.IsLeafBlock.disjoint_diff`,
  `PaperLib.SimpleGraph.IsLeafBlock.neighborSet_subset`,
  `PaperLib.SimpleGraph.IsLeafBlock.three_le_ncard_of_two_le_degree`,
  `PaperLib.SimpleGraph.IsLeafBlock.isVertexConnected_two_of_two_le_degree`,
  `PaperLib.SimpleGraph.isLeafBlock_iff_degree_blockCutGraph_eq_one`,
  `PaperLib.SimpleGraph.exists_two_isLeafBlock_of_isCutVertex`.
* `PaperLib.SimpleGraph.isCutVertex_pathGraph_three_one`,
  `PaperLib.SimpleGraph.isLeafBlock_pathGraph_three_left`,
  `PaperLib.SimpleGraph.isLeafBlock_pathGraph_three_right`,
  `PaperLib.SimpleGraph.isBlock_univ_completeGraph_fin3`,
  `PaperLib.SimpleGraph.not_isLeafBlock_univ_completeGraph_fin3`: nontrivial witnesses.

## References

* A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  `doi:10.1007/978-3-642-74341-2`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* M. Farber and R. E. Jamison, "Convexity in Graphs and Hypergraphs",
  *SIAM J. Algebraic Discrete Methods* (1986), `doi:10.1137/0607049`.
* M. Mulder, "The structure of median graphs", *Discrete Math.* (1978),
  `doi:10.1016/0012-365x(78)90199-1`.
* F. Harary and J. Nieminen, "Convexity in graphs", *J. Differential Geom.* (1981),
  `doi:10.4310/jdg/1214436096`.
* Fábio Protti, João V. C. Thompson, *All-path convexity: Combinatorial and complexity aspects*,
  arXiv:2303.18029 (2023) (source licensed under CC BY 4.0).

## Tags

simple graph, distance level, block, cut vertex, leaf block, block-cut tree, isometricity
-/

public section

universe u

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-! ### Distance levels -/

section DistLevel

/-- The `i`-th distance level from `u` in `G`: all vertices reachable from `u` at distance `i`.
Requiring `G.Reachable u x` ensures that level `0` contains only `u` and excludes unreachable
vertices whose totalized `SimpleGraph.dist` defaults to `0`. -/
@[expose] def distLevel (G : SimpleGraph V) (u : V) (i : ℕ) : Set V :=
  {x | G.Reachable u x ∧ G.dist u x = i}

theorem distLevel_def (G : SimpleGraph V) (u : V) (i : ℕ) :
    distLevel G u i = {x | G.Reachable u x ∧ G.dist u x = i} := by
  rfl

@[simp, grind =]
theorem mem_distLevel {u x : V} {i : ℕ} :
    x ∈ distLevel G u i ↔ G.Reachable u x ∧ G.dist u x = i := by
  rfl

/-- Membership in `distLevel G u i` is equivalent to extended distance equal to `(i : ℕ∞)`. -/
theorem mem_distLevel_iff_edist_eq {u x : V} {i : ℕ} :
    x ∈ distLevel G u i ↔ G.edist u x = (i : ℕ∞) := by
  constructor
  · rintro ⟨hr, hdist⟩
    rw [← hr.coe_dist_eq_edist, hdist]
  · intro h
    have hr : G.Reachable u x :=
      reachable_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top i)
    refine ⟨hr, ?_⟩
    rw [dist, h, ENat.toNat_natCast]

/-- The `0`-th distance level from `u` is `{u}`. -/
@[simp]
theorem distLevel_zero_eq (G : SimpleGraph V) (u : V) : distLevel G u 0 = {u} := by
  ext x
  simp only [mem_distLevel, Set.mem_singleton_iff]
  exact ⟨fun ⟨hr, h⟩ ↦ (hr.dist_eq_zero_iff.mp h).symm, fun hx ↦ hx ▸ ⟨.rfl, dist_self⟩⟩

/-- The `1`-st distance level from `u` is the neighbor set of `u`. -/
@[simp]
theorem distLevel_one_eq (G : SimpleGraph V) (u : V) : distLevel G u 1 = G.neighborSet u := by
  ext x
  simp only [mem_distLevel, dist_eq_one_iff_adj, mem_neighborSet]
  exact ⟨And.right, fun h ↦ ⟨h.reachable, h⟩⟩

/-- Distinct distance levels from the same base vertex are disjoint. -/
theorem distLevel_disjoint (G : SimpleGraph V) (u : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (distLevel G u i) (distLevel G u j) :=
  Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.symm.trans hj.2)

/-- The distance levels from `u` are pairwise disjoint. -/
theorem pairwiseDisjoint_distLevel (G : SimpleGraph V) (u : V) :
    Set.PairwiseDisjoint Set.univ (distLevel G u) :=
  fun _ _ _ _ hij ↦ distLevel_disjoint G u hij

/-- A neighbor of a vertex at distance `i` from `u` lies at distance `i`, `i + 1`, or `i - 1`. -/
theorem mem_distLevel_of_adj {u v w : V} {i : ℕ} (hv : v ∈ distLevel G u i) (hvw : G.Adj v w) :
    w ∈ distLevel G u i ∨ w ∈ distLevel G u (i + 1) ∨ w ∈ distLevel G u (i - 1) := by
  have hr : G.Reachable u w := hv.1.trans hvw.reachable
  rcases hvw.diff_dist_adj (u := u) with h | h | h <;> rw [hv.2] at h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr (Or.inl ⟨hr, h⟩)
  · exact Or.inr (Or.inr ⟨hr, h⟩)

/-- Every vertex at distance `i + 1` from `u` has a neighbor at distance `i` from `u`. -/
theorem exists_adj_pred_of_mem_distLevel {u w : V} {i : ℕ} (hw : w ∈ distLevel G u (i + 1)) :
    ∃ y ∈ distLevel G u i, G.Adj y w := by
  obtain ⟨p, hp⟩ := hw.1.exists_walk_length_eq_dist
  rw [hw.2] at hp
  cases hr : p.reverse with
  | nil =>
    have hlen : p.reverse.length = i + 1 := by rw [Walk.length_reverse, hp]
    rw [hr, Walk.length_nil] at hlen
    omega
  | @cons _ y _ hwy q =>
    have hqlen : q.length = i := by
      have hlen : (Walk.cons hwy q).length = i + 1 := by rw [← hr, Walk.length_reverse, hp]
      rw [Walk.length_cons] at hlen
      omega
    have hreach : G.Reachable u y := q.reverse.reachable
    have hle : G.dist u y ≤ i := by
      calc G.dist u y ≤ q.reverse.length := dist_le q.reverse
      _ = i := by rw [Walk.length_reverse, hqlen]
    have hge : i + 1 ≤ G.dist u y + 1 := by
      have htri := hwy.symm.reachable.dist_triangle_right u
      rw [hw.2, dist_eq_one_iff_adj.mpr hwy.symm] at htri
      exact htri
    exact ⟨y, ⟨hreach, by omega⟩, hwy.symm⟩

private theorem exists_mem_support_distLevel_reverse {u v : V} (q : G.Walk v u) {i : ℕ}
    (hi : i ≤ G.dist u v) : ∃ w ∈ q.support, w ∈ distLevel G u i := by
  induction q with
  | nil =>
    simp only [dist_self, Nat.le_zero] at hi
    subst hi
    exact ⟨_, Walk.start_mem_support _, by simp⟩
  | @cons x y u' hxy r ih =>
    by_cases hix : i = G.dist u' x
    · subst hix
      exact ⟨x, Walk.start_mem_support _, (Walk.cons hxy r).reverse.reachable, rfl⟩
    · have htri := hxy.symm.reachable.dist_triangle_right u'
      rw [dist_eq_one_iff_adj.mpr hxy.symm] at htri
      obtain ⟨w, hwr, hwl⟩ := ih (by omega)
      exact ⟨w, List.mem_cons_of_mem _ hwr, hwl⟩

/-- Every walk from `u` to `v` meets every distance level `i ≤ G.dist u v` from `u`. -/
theorem exists_mem_support_distLevel {u v : V} (p : G.Walk u v) {i : ℕ} (hi : i ≤ G.dist u v) :
    ∃ w ∈ p.support, w ∈ distLevel G u i := by
  obtain ⟨w, hw, hwl⟩ := exists_mem_support_distLevel_reverse p.reverse hi
  rw [Walk.support_reverse, List.mem_reverse] at hw
  exact ⟨w, hw, hwl⟩

/-- Every distance level `i ≤ G.dist u v` from `u` is nonempty. -/
theorem nonempty_distLevel_of_le_dist {u v : V} {i : ℕ} (hi : i ≤ G.dist u v) :
    (distLevel G u i).Nonempty := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p⟩ := hr
    obtain ⟨w, -, hw⟩ := exists_mem_support_distLevel p hi
    exact ⟨w, hw⟩
  · have hzero : i = 0 := by rw [dist_eq_zero_of_not_reachable hr] at hi; omega
    subst hzero
    exact ⟨u, by simp⟩

/-- In a `2`-vertex-connected graph, every distance level strictly between `0` and `G.edist u v`
has extended cardinality at least `2`. -/
theorem two_le_encard_distLevel_of_isVertexConnected_two (h2 : G.IsVertexConnected 2) {u v : V}
    {i : ℕ} (hi0 : i ≠ 0) (hiv : (i : ℕ∞) < G.edist u v) : 2 ≤ (distLevel G u i).encard := by
  have hreach : G.Reachable u v := h2.connected (by simp) u v
  have hilt : i < G.dist u v := by
    rw [← hreach.coe_dist_eq_edist, Nat.cast_lt] at hiv
    exact hiv
  obtain ⟨w₁, hw₁⟩ := nonempty_distLevel_of_le_dist (le_of_lt hilt)
  have huw₁ : u ≠ w₁ := fun h ↦ hi0 (by rw [← hw₁.2, ← h, dist_self])
  have hvw₁ : v ≠ w₁ := fun h ↦ hilt.ne (by rw [← hw₁.2, ← h])
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable u v)
    (s := {w₁}) (by simp) (by simpa using huw₁) (by simpa using hvw₁)
  obtain ⟨w₂, hw₂p, hw₂⟩ := exists_mem_support_distLevel p (le_of_lt hilt)
  have hne : w₁ ≠ w₂ := fun h ↦ hp w₂ hw₂p (by simp [h])
  have hsub : ({w₁, w₂} : Set V) ⊆ distLevel G u i := by
    rintro x (rfl | rfl)
    · exact hw₁
    · exact hw₂
  calc (2 : ℕ∞) = ({w₁, w₂} : Set V).encard := (Set.encard_pair hne).symm
    _ ≤ (distLevel G u i).encard := Set.encard_le_encard hsub

/-- In a finite `2`-vertex-connected graph, every distance level strictly between `0` and
`G.edist u v` contains at least two vertices. -/
theorem ncard_distLevel_ge_two_of_isVertexConnected_two [Finite V] (h2 : G.IsVertexConnected 2)
    {u v : V} {i : ℕ} (hi0 : i ≠ 0) (hiv : (i : ℕ∞) < G.edist u v) :
    2 ≤ (distLevel G u i).ncard := by
  have h := two_le_encard_distLevel_of_isVertexConnected_two h2 hi0 hiv
  rw [← (Set.toFinite (distLevel G u i)).cast_ncard_eq] at h
  exact_mod_cast h

/-- In a finite connected graph, the finite eccentricity of every vertex is at most the diameter. -/
theorem Connected.eccent_toNat_le_diam [Finite V] (hconn : G.Connected) (u : V) :
    (G.eccent u).toNat ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  exact ENat.toNat_le_toNat eccent_le_ediam (connected_iff_ediam_ne_top.mp hconn)

end DistLevel

/-! ### Isometricity of blocks -/

section BlockMetric

/-- Every path between two vertices of a block stays entirely inside the block. -/
theorem Walk.IsPath.subset_of_isBlock {B : Set V} (hB : G.IsBlock B) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hu : u ∈ B) (hv : v ∈ B) : ∀ z ∈ p.support, z ∈ B := by
  have hconn : (G.induce (B ∪ {z | z ∈ p.support})).Connected :=
    induce_union_connected hB.connected.preconnected p.connected_induce_support.preconnected
      ⟨u, hu, p.start_mem_support⟩
  have hcut : ∀ x, ¬(G.induce (B ∪ {z | z ∈ p.support})).IsCutVertex x :=
    hp.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hu hv
  have hEq : B = B ∪ {z | z ∈ p.support} :=
    hB.eq_of_subset hconn hcut Set.subset_union_left
  intro z hz
  rw [hEq]
  exact Or.inr hz

/-- A block is isometric in `G` with respect to extended distance `SimpleGraph.edist`. -/
theorem IsBlock.edist_induce {B : Set V} (hB : G.IsBlock B) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    (G.induce B).edist ⟨u, hu⟩ ⟨v, hv⟩ = G.edist u v := by
  refine le_antisymm ?_ ((Embedding.induce B).toHom.edist_le ⟨u, hu⟩ ⟨v, hv⟩)
  have hreach : G.Reachable u v :=
    (hB.connected.preconnected ⟨u, hu⟩ ⟨v, hv⟩).map (Embedding.induce B).toHom
  obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
  let pB : (G.induce B).Walk ⟨u, hu⟩ ⟨v, hv⟩ :=
    p.induce B (Walk.IsPath.subset_of_isBlock hB hp_path hu hv)
  have hpB_len : pB.length = p.length := by
    rw [← Walk.length_map (Embedding.induce B).toHom pB]
    exact congrArg Walk.length (p.map_induce (Walk.IsPath.subset_of_isBlock hB hp_path hu hv))
  calc (G.induce B).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ (pB.length : ℕ∞) := edist_le pB
    _ = (p.length : ℕ∞) := by rw [hpB_len]
    _ = (G.dist u v : ℕ∞) := by rw [hp_len]
    _ = G.edist u v := hreach.coe_dist_eq_edist

/-- A block is isometric in `G` with respect to distance `SimpleGraph.dist`. -/
theorem IsBlock.dist_induce {B : Set V} (hB : G.IsBlock B) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    (G.induce B).dist ⟨u, hu⟩ ⟨v, hv⟩ = G.dist u v := by
  simp only [dist, IsBlock.edist_induce hB hu hv]

/-- The extended diameter of a block is at most the extended diameter of `G`. -/
theorem IsBlock.ediam_le {B : Set V} (hB : G.IsBlock B) : (G.induce B).ediam ≤ G.ediam :=
  ediam_le_of_edist_le fun u v ↦ by
    rw [IsBlock.edist_induce hB u.property v.property]
    exact edist_le_ediam

/-- The diameter of a block is at most the diameter of `G` when `G` has finite extended
diameter. -/
theorem IsBlock.diam_le {B : Set V} (hB : G.IsBlock B) (h : G.ediam ≠ ⊤) :
    (G.induce B).diam ≤ G.diam :=
  ENat.toNat_le_toNat (IsBlock.ediam_le hB) h

end BlockMetric

/-! ### Leaf blocks and walk separation -/

section LeafBlock

/-- A leaf block (end block) of `G` is a block containing a unique cut vertex of `G`. -/
@[expose] def IsLeafBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ ∃! c : V, G.IsCutVertex c ∧ c ∈ B

theorem isLeafBlock_def (G : SimpleGraph V) (B : Set V) :
    IsLeafBlock G B ↔ G.IsBlock B ∧ ∃! c : V, G.IsCutVertex c ∧ c ∈ B :=
  Iff.rfl

/-- Every leaf block is a block. -/
theorem IsLeafBlock.isBlock {B : Set V} (hB : IsLeafBlock G B) : G.IsBlock B :=
  hB.1

/-- Every leaf block contains a unique cut vertex of `G`. -/
theorem IsLeafBlock.existsUnique_cutVertex {B : Set V} (hB : IsLeafBlock G B) :
    ∃! c : V, G.IsCutVertex c ∧ c ∈ B :=
  hB.2

/-- Any cut vertex of `G` lying in a leaf block equals its unique cut vertex. -/
theorem IsLeafBlock.eq_of_isCutVertex {B : Set V} (hB : IsLeafBlock G B) {a c : V}
    (ha : G.IsCutVertex a) (haB : a ∈ B) (hc : G.IsCutVertex c) (hcB : c ∈ B) : c = a :=
  hB.2.unique ⟨hc, hcB⟩ ⟨ha, haB⟩

/-- Every walk from a vertex of a leaf block `B` to a vertex outside `B` passes through the
unique cut vertex `a` of `B`. -/
theorem IsLeafBlock.mem_support_of_mem_of_notMem {B : Set V} (hB : IsLeafBlock G B)
    {a x z : V} (ha : G.IsCutVertex a) (haB : a ∈ B) (hxB : x ∈ B) (hzB : z ∉ B)
    (p : G.Walk x z) : a ∈ p.support := by
  obtain ⟨d, hd, hdfst, hdsnd⟩ := p.exists_boundary_dart B hxB hzB
  obtain ⟨C, ⟨hC, hdC⟩, -⟩ := d.adj.existsUnique_isBlock_superset_pair
  have hBC : B ≠ C := fun hEq ↦ hdsnd (hEq ▸ hdC (by simp))
  have hcut : G.IsCutVertex d.fst := hB.isBlock.isCutVertex_of_ne hC hBC hdfst (hdC (by simp))
  have hda : d.fst = a := hB.eq_of_isCutVertex ha haB hcut hdfst
  rw [← hda]
  exact p.dart_fst_mem_support_of_mem_darts hd

/-- Extended distance from a vertex of a leaf block to any vertex outside it is additive through
the unique cut vertex of the leaf block. -/
theorem IsLeafBlock.edist_add {B : Set V} (hB : IsLeafBlock G B) {a x z : V}
    (ha : G.IsCutVertex a) (haB : a ∈ B) (hxB : x ∈ B) (hzB : z ∉ B) :
    G.edist x z = G.edist x a + G.edist a z := by
  refine le_antisymm G.edist_triangle ?_
  by_cases hxz : G.Reachable x z
  · obtain ⟨p, hp⟩ := hxz.exists_walk_length_eq_edist
    have hap : a ∈ p.support := hB.mem_support_of_mem_of_notMem ha haB hxB hzB p
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hap
    calc G.edist x a + G.edist a z
        ≤ (q.length : ℕ∞) + (r.length : ℕ∞) := add_le_add (edist_le q) (edist_le r)
      _ = ((q.append r).length : ℕ∞) := by rw [Walk.length_append, Nat.cast_add]
      _ = (p.length : ℕ∞) := by rw [hqr]
      _ = G.edist x z := hp
  · have hxa : G.Reachable x a :=
      (hB.isBlock.connected.preconnected ⟨x, hxB⟩ ⟨a, haB⟩).map (Embedding.induce B).toHom
    have haz : ¬G.Reachable a z := fun h ↦ hxz (hxa.trans h)
    rw [edist_eq_top_of_not_reachable hxz, edist_eq_top_of_not_reachable haz, add_top]

/-- In a connected graph, distance from a vertex of a leaf block to any vertex outside it
is additive through the unique cut vertex of the leaf block. -/
theorem IsLeafBlock.dist_add (hconn : G.Connected) {B : Set V} (hB : IsLeafBlock G B)
    {a x z : V} (ha : G.IsCutVertex a) (haB : a ∈ B) (hxB : x ∈ B) (hzB : z ∉ B) :
    G.dist x z = G.dist x a + G.dist a z := by
  have he := hB.edist_add ha haB hxB hzB
  rw [← (hconn x z).coe_dist_eq_edist, ← (hconn x a).coe_dist_eq_edist,
    ← (hconn a z).coe_dist_eq_edist, ← Nat.cast_add] at he
  exact Nat.cast_injective he

/-- Removing the unique cut vertex of a leaf block leaves a set disjoint from every other block. -/
theorem IsLeafBlock.disjoint_diff_of_isBlock {B₁ B₂ : Set V} (hB₁ : IsLeafBlock G B₁)
    (hB₂ : G.IsBlock B₂) (hne : B₁ ≠ B₂) {a₁ : V} (ha₁ : G.IsCutVertex a₁) (ha₁B : a₁ ∈ B₁) :
    Disjoint (B₁ \ {a₁}) B₂ := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hcut : G.IsCutVertex x := hB₁.isBlock.isCutVertex_of_ne hB₂ hne hx₁.1 hx₂
  exact hx₁.2 (Set.mem_singleton_iff.mpr (hB₁.eq_of_isCutVertex ha₁ ha₁B hcut hx₁.1))

/-- The non-cut-vertex interior of a leaf block is disjoint from the complement of any vertex in
any other block. -/
theorem IsLeafBlock.disjoint_diff {B₁ B₂ : Set V} (hB₁ : IsLeafBlock G B₁) (hB₂ : G.IsBlock B₂)
    (hne : B₁ ≠ B₂) {a₁ : V} (ha₁ : G.IsCutVertex a₁) (ha₁B : a₁ ∈ B₁) (a₂ : V) :
    Disjoint (B₁ \ {a₁}) (B₂ \ {a₂}) :=
  (hB₁.disjoint_diff_of_isBlock hB₂ hne ha₁ ha₁B).mono_right Set.sdiff_subset

/-- Every neighbor of a non-cut vertex of a leaf block lies in that block. -/
theorem IsLeafBlock.neighborSet_subset {B : Set V} (hB : IsLeafBlock G B) {a x : V}
    (ha : G.IsCutVertex a) (haB : a ∈ B) (hxB : x ∈ B) (hxa : x ≠ a) : G.neighborSet x ⊆ B := by
  intro y hy
  obtain ⟨C, hC, hxyC⟩ := (mem_neighborSet G x y).mp hy |>.exists_isBlock_superset_pair
  have hCB : C = B := by
    by_contra hne
    have hcut : G.IsCutVertex x :=
      hB.isBlock.isCutVertex_of_ne hC (Ne.symm hne) hxB (hxyC (by simp))
    exact hxa (hB.eq_of_isCutVertex ha haB hcut hxB)
  exact hCB ▸ hxyC (by simp)

/-- In a finite graph, if every vertex of a leaf block `B` has degree at least `2` in `G`, then
`B` contains at least `3` vertices. -/
theorem IsLeafBlock.three_le_ncard_of_two_le_degree [Finite V] [G.LocallyFinite] {B : Set V}
    (hB : IsLeafBlock G B) (hdeg : ∀ v ∈ B, 2 ≤ G.degree v) : 3 ≤ B.ncard := by
  obtain ⟨a, ⟨ha, haB⟩, -⟩ := hB.existsUnique_cutVertex
  obtain ⟨x, hxB, hax⟩ := hB.isBlock.exists_adj_of_not_isIsolated_mem ha.not_isIsolated haB
  have hsub : insert x (G.neighborSet x) ⊆ B :=
    Set.insert_subset hxB (hB.neighborSet_subset ha haB hxB hax.ne')
  have hxnot : x ∉ G.neighborSet x := G.notMem_neighborSet_self
  have hcard : (insert x (G.neighborSet x)).ncard = G.degree x + 1 := by
    rw [Set.ncard_insert_of_notMem hxnot (Set.toFinite _), ncard_neighborSet]
  have hle : (insert x (G.neighborSet x)).ncard ≤ B.ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite B)
  have hxdeg : 2 ≤ G.degree x := hdeg x hxB
  omega

/-- In a finite graph, if every vertex of a leaf block `B` has degree at least `2` in `G`, then
`B` induces a `2`-vertex-connected graph. -/
theorem IsLeafBlock.isVertexConnected_two_of_two_le_degree [Finite V] [G.LocallyFinite] {B : Set V}
    (hB : IsLeafBlock G B) (hdeg : ∀ v ∈ B, 2 ≤ G.degree v) :
    (G.induce B).IsVertexConnected 2 := by
  apply hB.isBlock.isVertexConnected_two
  rw [← (Set.toFinite B).cast_ncard_eq]
  exact_mod_cast hB.three_le_ncard_of_two_le_degree hdeg

/-- A block is a leaf block if and only if it has degree `1` in the block--cut incidence graph. -/
theorem isLeafBlock_iff_degree_blockCutGraph_eq_one {B : G.BlockVertex}
    [Fintype ↑(G.blockCutGraph.neighborSet (.inl B))] :
    IsLeafBlock G B.val ↔ G.blockCutGraph.degree (.inl B) = 1 := by
  rw [isLeafBlock_def, and_iff_right B.property, degree_eq_one_iff_existsUnique_adj]
  constructor
  · rintro ⟨c, ⟨hc, hcB⟩, huniq⟩
    refine ⟨.inr ⟨c, hc⟩, (G.blockCutGraph_adj_block_cutVertex B ⟨c, hc⟩).mpr hcB, ?_⟩
    rintro (C | c') h
    · simp at h
    · exact congrArg Sum.inr
        (Subtype.ext (huniq c'.val ⟨c'.property, (G.blockCutGraph_adj_block_cutVertex B c').mp h⟩))
  · rintro ⟨y, hy, huniq⟩
    rcases y with C | c
    · simp at hy
    · refine ⟨c.val, ⟨c.property, (G.blockCutGraph_adj_block_cutVertex B c).mp hy⟩, fun c' ⟨hc',
      hc'B⟩ ↦ ?_⟩
      have hEq : (Sum.inr ⟨c', hc'⟩ : G.BlockCutVertex) = .inr c :=
        huniq _ ((G.blockCutGraph_adj_block_cutVertex B ⟨c', hc'⟩).mpr hc'B)
      exact congrArg Subtype.val (Sum.inr.inj hEq)

/-- Every cut vertex of a graph has degree at least `2` (in particular, not `1`) in the
block--cut incidence graph. -/
private theorem degree_blockCutGraph_cutVertex_ne_one (c : G.CutVertex)
    [Fintype ↑(G.blockCutGraph.neighborSet (.inr c))] :
    G.blockCutGraph.degree (.inr c) ≠ 1 := by
  intro hdeg
  rw [degree_eq_one_iff_existsUnique_adj] at hdeg
  obtain ⟨_, _, huniq⟩ := hdeg
  obtain ⟨B, C, hB, hC, hBC, hcB, hcC⟩ := c.property.exists_isBlock_ne
  have h1 : (Sum.inl ⟨B, hB⟩ : G.BlockCutVertex) = Sum.inl ⟨C, hC⟩ :=
    (huniq (.inl ⟨B, hB⟩) ((G.blockCutGraph_adj_cutVertex_block c ⟨B, hB⟩).mpr hcB)).trans
      (huniq (.inl ⟨C, hC⟩) ((G.blockCutGraph_adj_cutVertex_block c ⟨C, hC⟩).mpr hcC)).symm
  exact hBC (congrArg Subtype.val (Sum.inl.inj h1))

/-- Every finite connected graph with a cut vertex has at least two distinct leaf blocks. -/
theorem exists_two_isLeafBlock_of_isCutVertex [Finite V] (hconn : G.Connected) {v : V}
    (hv : G.IsCutVertex v) :
    ∃ B₁ B₂, B₁ ≠ B₂ ∧ IsLeafBlock G B₁ ∧ IsLeafBlock G B₂ := by
  classical
  have htree : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hconn
  obtain ⟨B₀, -, hB₀, -, -, -, -⟩ := hv.exists_isBlock_ne
  have : Nontrivial G.BlockCutVertex := ⟨⟨.inl ⟨B₀, hB₀⟩, .inr ⟨v, hv⟩, by simp⟩⟩
  have : Fintype G.BlockCutVertex := Fintype.ofFinite _
  obtain ⟨x₁, x₂, hne, hx₁, hx₂⟩ := htree.exists_ne_and_degree_eq_one
  rcases x₁ with B₁ | c₁
  · rcases x₂ with B₂ | c₂
    · refine ⟨B₁.val, B₂.val, fun hEq ↦ hne (congrArg Sum.inl (Subtype.ext hEq)),
        isLeafBlock_iff_degree_blockCutGraph_eq_one.mpr hx₁,
        isLeafBlock_iff_degree_blockCutGraph_eq_one.mpr hx₂⟩
    · exact (degree_blockCutGraph_cutVertex_ne_one c₂ hx₂).elim
  · exact (degree_blockCutGraph_cutVertex_ne_one c₁ hx₁).elim

end LeafBlock

/-! ### Nontrivial witnesses -/

section Witnesses

private theorem pathGraph_three_isBlock_left :
    (pathGraph 3).IsBlock ({0, 1} : Set (Fin 3)) :=
  (isAcyclic_pathGraph 3).isBlock_pair (by simp [pathGraph_adj])

private theorem pathGraph_three_isBlock_right :
    (pathGraph 3).IsBlock ({1, 2} : Set (Fin 3)) :=
  (isAcyclic_pathGraph 3).isBlock_pair (by simp [pathGraph_adj])

/-- Vertex `1` is a cut vertex of `pathGraph 3`. -/
theorem isCutVertex_pathGraph_three_one : (pathGraph 3).IsCutVertex (1 : Fin 3) := by
  refine pathGraph_three_isBlock_left.isCutVertex_of_ne pathGraph_three_isBlock_right ?_
    (by simp) (by simp)
  intro hEq
  have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hEq ▸ by simp
  simp at h0

private theorem not_isCutVertex_pathGraph_three_zero : ¬(pathGraph 3).IsCutVertex (0 : Fin 3) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, hu, hw, -, hall⟩
  have hadj : (pathGraph 3).Adj (1 : Fin 3) (2 : Fin 3) := by simp [pathGraph_adj]
  fin_cases u <;> fin_cases w
  · exact hu rfl
  · exact hu rfl
  · exact hu rfl
  · exact hw rfl
  · simpa using hall Walk.nil
  · simpa using hall hadj.toWalk
  · exact hw rfl
  · simpa using hall hadj.symm.toWalk
  · simpa using hall Walk.nil

private theorem not_isCutVertex_pathGraph_three_two : ¬(pathGraph 3).IsCutVertex (2 : Fin 3) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, hu, hw, -, hall⟩
  have hadj : (pathGraph 3).Adj (0 : Fin 3) (1 : Fin 3) := by simp [pathGraph_adj]
  fin_cases u <;> fin_cases w
  · simpa using hall Walk.nil
  · simpa using hall hadj.toWalk
  · exact hw rfl
  · simpa using hall hadj.symm.toWalk
  · simpa using hall Walk.nil
  · exact hw rfl
  · exact hu rfl
  · exact hu rfl
  · exact hu rfl

/-- The edge `{0, 1}` is a leaf block of `pathGraph 3`. -/
theorem isLeafBlock_pathGraph_three_left :
    IsLeafBlock (pathGraph 3) ({0, 1} : Set (Fin 3)) := by
  refine ⟨pathGraph_three_isBlock_left, 1, ⟨isCutVertex_pathGraph_three_one, by simp⟩, ?_⟩
  rintro c ⟨hc, hcB⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcB
  rcases hcB with rfl | rfl
  · exact (not_isCutVertex_pathGraph_three_zero hc).elim
  · rfl

/-- The edge `{1, 2}` is a leaf block of `pathGraph 3`. -/
theorem isLeafBlock_pathGraph_three_right :
    IsLeafBlock (pathGraph 3) ({1, 2} : Set (Fin 3)) := by
  refine ⟨pathGraph_three_isBlock_right, 1, ⟨isCutVertex_pathGraph_three_one, by simp⟩, ?_⟩
  rintro c ⟨hc, hcB⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcB
  rcases hcB with rfl | rfl
  · rfl
  · exact (not_isCutVertex_pathGraph_three_two hc).elim

/-- The full vertex set of `completeGraph (Fin 3)` is a block. -/
theorem isBlock_univ_completeGraph_fin3 : (completeGraph (Fin 3)).IsBlock Set.univ := by
  have h2 : ((completeGraph (Fin 3)).induce Set.univ).IsVertexConnected 2 := by
    have htop : (completeGraph (Fin 3)).induce Set.univ = ⊤ := by
      ext u v
      simp [Subtype.ext_iff]
    rw [htop, isVertexConnected_top_iff, ENat.card_coe_set_eq, Set.encard_univ]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have h2' := isVertexConnected_two_iff.mp h2
  exact isBlock_iff.mpr ⟨h2'.2.1, h2'.2.2, fun _ _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩

/-- The full vertex set of `completeGraph (Fin 3)` is a block that is not a leaf block, since
`completeGraph (Fin 3)` has no cut vertex. -/
theorem not_isLeafBlock_univ_completeGraph_fin3 :
    ¬IsLeafBlock (completeGraph (Fin 3)) Set.univ := by
  rintro ⟨-, c, ⟨hc, -⟩, -⟩
  have h2 : (completeGraph (Fin 3)).IsVertexConnected 2 := by
    rw [completeGraph, isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  exact (isVertexConnected_two_iff.mp h2).2.2 c hc

end Witnesses

end PaperLib.SimpleGraph
