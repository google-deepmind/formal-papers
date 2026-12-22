/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Shortest Path Union Covers and Maximal-Geodesic Endpoints

This module defines shortest path union covers (`PaperLib.SimpleGraph.IsShortestPathUnionCover`,
`PaperLib.SimpleGraph.shortestPathUnionCoverNum`) and maximal-geodesic endpoint sets
(`PaperLib.SimpleGraph.maxGeodesicEndpoints`, `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset`),
and evaluates maximal geodesics, endpoint sets, and geodesic transversal/packing numbers on
standard graph families (`pathGraph n`, `⊤`, `starGraph r`, and `⊥`). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Shortest path union covers**: vertex sets `S : Set V` such that every edge of `G` belongs to
   some geodesic walk starting at a vertex in `S`, superset monotonicity, empty-set and full-set
   characterizations, isomorphism invariance, and finite attainment of
   `shortestPathUnionCoverNum G`.
2. **End-vertices of maximal geodesics**: `maxGeodesicEndpoints G` and
   `maxGeodesicEndpointsFinset G`, membership APIs, finset coercion, and isomorphism image
   invariance.
3. **Standard graph evaluations**: maximal-geodesic characterizations and exact endpoint,
   transversal, and packing evaluations on `pathGraph n`, `⊤ : SimpleGraph V`,
   `starGraph (0 : Fin (n + 1))`, and `⊥ : SimpleGraph V`.

## Main definitions

* `PaperLib.SimpleGraph.IsShortestPathUnionCover`: predicate for a vertex set `S : Set V` whose
  starting geodesic walks cover every edge of `G`.
* `PaperLib.SimpleGraph.shortestPathUnionCoverNum`: minimum cardinality of a finite shortest path
  union cover of `G`.
* `PaperLib.SimpleGraph.maxGeodesicEndpoints`: set of vertices appearing as an endpoint of at least
  one maximal geodesic walk in `G`.
* `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset`: finite-set version of `maxGeodesicEndpoints G`
  for `[Finite V]`.

## Main results

* `PaperLib.SimpleGraph.isShortestPathUnionCover_iff`,
  `PaperLib.SimpleGraph.IsShortestPathUnionCover.mono`,
  `PaperLib.SimpleGraph.isShortestPathUnionCover_univ`,
  `PaperLib.SimpleGraph.isShortestPathUnionCover_empty_iff`,
  `PaperLib.SimpleGraph.Iso.isShortestPathUnionCover_iff`,
  `PaperLib.SimpleGraph.exists_finset_card_eq_shortestPathUnionCoverNum`,
  `PaperLib.SimpleGraph.shortestPathUnionCoverNum_le_of_isShortestPathUnionCover`,
  `PaperLib.SimpleGraph.one_le_shortestPathUnionCoverNum`,
  `PaperLib.SimpleGraph.shortestPathUnionCoverNum_bot`,
  `PaperLib.SimpleGraph.Iso.shortestPathUnionCoverNum_eq`.
* `PaperLib.SimpleGraph.mem_maxGeodesicEndpoints_iff`,
  `PaperLib.SimpleGraph.Walk.IsMaximalGeodesic.start_mem_maxGeodesicEndpoints`,
  `PaperLib.SimpleGraph.Walk.IsMaximalGeodesic.end_mem_maxGeodesicEndpoints`,
  `PaperLib.SimpleGraph.Iso.image_maxGeodesicEndpoints`,
  `PaperLib.SimpleGraph.mem_maxGeodesicEndpointsFinset`,
  `PaperLib.SimpleGraph.coe_maxGeodesicEndpointsFinset`.
* `PaperLib.SimpleGraph.isMaximalGeodesic_pathGraph_iff`,
  `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset_pathGraph`,
  `PaperLib.SimpleGraph.card_maxGeodesicEndpointsFinset_pathGraph`,
  `PaperLib.SimpleGraph.geodesicTransversalNum_pathGraph`,
  `PaperLib.SimpleGraph.geodesicPackingNum_pathGraph`.
* `PaperLib.SimpleGraph.isMaximalGeodesic_top_iff`,
  `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset_top`,
  `PaperLib.SimpleGraph.geodesicTransversalNum_top`,
  `PaperLib.SimpleGraph.geodesicTransversalNum_top_of_subsingleton`,
  `PaperLib.SimpleGraph.geodesicPackingNum_top`,
  `PaperLib.SimpleGraph.geodesicPackingNum_top_of_subsingleton`.
* `PaperLib.SimpleGraph.maxGeodesicEndpoints_starGraph`,
  `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset_starGraph_fin`,
  `PaperLib.SimpleGraph.card_maxGeodesicEndpointsFinset_starGraph_fin`.
* `PaperLib.SimpleGraph.isMaximalGeodesic_bot`,
  `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset_bot`,
  `PaperLib.SimpleGraph.geodesicTransversalNum_bot`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  doi:10.1007/978-1-84628-970-5.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, doi:10.1007/978-3-662-53622-3,
  ISBN 978-3-662-53621-6.
* A. Sebő and E. Tannier, *On Metric Generators of Graphs*, Mathematics of Operations Research
  **29** (2004), 383–393, doi:10.1287/moor.1030.0070.
* O. R. Oellermann and J. Peters-Fransen, *The strong metric dimension of graphs and digraphs*,
  Discrete Applied Mathematics **155** (2006), 356–364, doi:10.1016/j.dam.2006.06.009.
* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *The geodesic transversal problem on some
  networks*, arXiv:2109.09372 (2021) (source licensed under CC0 1.0).

## Tags

simple graph, shortest path union cover, maximal geodesic, geodesic transversal, geodesic packing
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Shortest Path Union Covers -/

section ShortestPathUnionCover
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex set `S : Set V` is a **shortest path union cover** of `G` if every edge of `G`
belongs to at least one geodesic walk starting at a vertex in `S`. -/
@[expose] def IsShortestPathUnionCover (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    ∃ s ∈ S, ∃ (x : V) (p : G.Walk s x), p.IsGeodesic ∧ s(u, v) ∈ p.edges

/-- Definitional expansion of `PaperLib.SimpleGraph.IsShortestPathUnionCover`. -/
theorem isShortestPathUnionCover_def (G : SimpleGraph V) (S : Set V) :
    IsShortestPathUnionCover G S =
      (∀ ⦃u v : V⦄, G.Adj u v →
        ∃ s ∈ S, ∃ (x : V) (p : G.Walk s x), p.IsGeodesic ∧ s(u, v) ∈ p.edges) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsShortestPathUnionCover`. -/
@[grind =]
theorem isShortestPathUnionCover_iff {S : Set V} :
    IsShortestPathUnionCover G S ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ∃ s ∈ S, ∃ (x : V) (p : G.Walk s x), p.IsGeodesic ∧ s(u, v) ∈ p.edges :=
  Iff.rfl

/-- Superset monotonicity for shortest path union covers. -/
theorem IsShortestPathUnionCover.mono {S T : Set V} (hS : IsShortestPathUnionCover G S)
    (hST : S ⊆ T) : IsShortestPathUnionCover G T :=
  fun _ _ huv ↦ let ⟨s, hs, x, p, hp, he⟩ := hS huv; ⟨s, hST hs, x, p, hp, he⟩

/-- The full vertex set `Set.univ` is always a shortest path union cover. -/
@[simp]
theorem isShortestPathUnionCover_univ (G : SimpleGraph V) :
    IsShortestPathUnionCover G Set.univ := fun u v huv ↦
  ⟨u, Set.mem_univ u, v, Walk.cons huv .nil, Walk.isGeodesic_cons_nil huv, by simp⟩

/-- The empty set is a shortest path union cover of `G` if and only if `G = ⊥`. -/
@[simp]
theorem isShortestPathUnionCover_empty_iff (G : SimpleGraph V) :
    IsShortestPathUnionCover G ∅ ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun hbot ↦ ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro huv
    obtain ⟨_, hs, -⟩ := h huv
    exact hs
  · subst hbot
    intro _ _ huv
    exact huv.elim

private lemma isShortestPathUnionCover_image_of_iso (e : G ≃g H) {S : Set V}
    (h : IsShortestPathUnionCover G S) :
    IsShortestPathUnionCover H (e '' S) := by
  intro u v huv
  obtain ⟨s, hs, x, p, hp, he⟩ := h (e.symm.map_rel_iff.mpr huv)
  refine ⟨e s, Set.mem_image_of_mem e hs, e x, p.map e.toHom, hp.map_iso e, ?_⟩
  rw [Walk.edges_map, List.mem_map]
  exact ⟨s(e.symm u, e.symm v), he, by simp [Sym2.map_mk]⟩

/-- Graph isomorphisms preserve and reflect shortest path union covers. -/
theorem Iso.isShortestPathUnionCover_iff (e : G ≃g H) {S : Set V} :
    IsShortestPathUnionCover H (e '' S) ↔ IsShortestPathUnionCover G S := by
  refine ⟨fun h ↦ ?_, isShortestPathUnionCover_image_of_iso e⟩
  have himg : e.symm '' (e '' S) = S := by ext x; simp
  exact himg ▸ isShortestPathUnionCover_image_of_iso e.symm h

/-- The **shortest path union cover number** of `G`, defined as the minimum cardinality of a
finite shortest path union cover of `G`. -/
noncomputable def shortestPathUnionCoverNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsShortestPathUnionCover G (S : Set V)}

/-- Definitional expansion of `PaperLib.SimpleGraph.shortestPathUnionCoverNum`. -/
theorem shortestPathUnionCoverNum_def (G : SimpleGraph V) :
    shortestPathUnionCoverNum G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsShortestPathUnionCover G (S : Set V)} := by
  rfl

/-- On a finite graph, there exists a finite shortest path union cover achieving cardinality
`shortestPathUnionCoverNum G`. -/
theorem exists_finset_card_eq_shortestPathUnionCoverNum [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V,
      S.card = shortestPathUnionCoverNum G ∧ IsShortestPathUnionCover G (S : Set V) := by
  classical
  let _ := Fintype.ofFinite V
  have hne :
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsShortestPathUnionCover G (S : Set V)}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simp⟩
  exact Nat.sInf_mem hne

/-- Any finite shortest path union cover of `G` has cardinality at least
`shortestPathUnionCoverNum G`. -/
theorem shortestPathUnionCoverNum_le_of_isShortestPathUnionCover {S : Finset V}
    (hS : IsShortestPathUnionCover G (S : Set V)) : shortestPathUnionCoverNum G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Every finite graph with at least one edge has shortest path union cover number at least `1`. -/
theorem one_le_shortestPathUnionCoverNum [Finite V] (hG : G ≠ ⊥) :
    1 ≤ shortestPathUnionCoverNum G := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_shortestPathUnionCoverNum G
  by_contra! hlt
  have hzero : S.card = 0 := by omega
  rw [Finset.card_eq_zero] at hzero
  subst hzero
  simp only [Finset.coe_empty, isShortestPathUnionCover_empty_iff] at hS
  exact hG hS

/-- The edgeless graph `⊥` has shortest path union cover number `0`. -/
@[simp]
theorem shortestPathUnionCoverNum_bot : shortestPathUnionCoverNum (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero <|
    shortestPathUnionCoverNum_le_of_isShortestPathUnionCover (S := ∅) (by simp)

private lemma finset_cover_card_set_subset_of_iso (e : G ≃g H) :
    {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsShortestPathUnionCover G (S : Set V)} ⊆
      {k : ℕ | ∃ T : Finset W, T.card = k ∧ IsShortestPathUnionCover H (T : Set W)} := by
  rintro k ⟨S, rfl, hS⟩
  refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
  have himg : (S.map e.toEquiv.toEmbedding : Set W) = e '' (S : Set V) := by ext w; simp
  rw [himg]
  exact (Iso.isShortestPathUnionCover_iff e).mpr hS

/-- Graph isomorphisms preserve the shortest path union cover number. -/
theorem Iso.shortestPathUnionCoverNum_eq (e : G ≃g H) :
    shortestPathUnionCoverNum G = shortestPathUnionCoverNum H := by
  have heq :
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsShortestPathUnionCover G (S : Set V)} =
        {k : ℕ | ∃ T : Finset W, T.card = k ∧ IsShortestPathUnionCover H (T : Set W)} :=
    Set.Subset.antisymm
      (finset_cover_card_set_subset_of_iso e)
      (finset_cover_card_set_subset_of_iso e.symm)
  simp only [shortestPathUnionCoverNum_def, heq]

end ShortestPathUnionCover

/-! ### 2. End-Vertices of Maximal Geodesics -/

section MaxGeodesicEndpoints
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The set of **end-vertices of maximal geodesics** of `G`: vertices appearing as the start (or
equivalently, end) of at least one maximal geodesic walk in `G`. -/
@[expose] def maxGeodesicEndpoints (G : SimpleGraph V) : Set V :=
  {x : V | ∃ y : V, ∃ p : G.Walk x y, p.IsMaximalGeodesic}

/-- Definitional expansion of `PaperLib.SimpleGraph.maxGeodesicEndpoints`. -/
theorem maxGeodesicEndpoints_def (G : SimpleGraph V) :
    maxGeodesicEndpoints G = {x : V | ∃ y : V, ∃ p : G.Walk x y, p.IsMaximalGeodesic} :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.maxGeodesicEndpoints`. -/
@[grind =]
theorem mem_maxGeodesicEndpoints_iff {x : V} :
    x ∈ maxGeodesicEndpoints G ↔ ∃ y : V, ∃ p : G.Walk x y, p.IsMaximalGeodesic :=
  Iff.rfl

/-- The start vertex of a maximal geodesic belongs to `maxGeodesicEndpoints G`. -/
theorem Walk.IsMaximalGeodesic.start_mem_maxGeodesicEndpoints {u v : V} {p : G.Walk u v}
    (hp : p.IsMaximalGeodesic) : u ∈ maxGeodesicEndpoints G :=
  ⟨v, p, hp⟩

/-- The end vertex of a maximal geodesic belongs to `maxGeodesicEndpoints G`. -/
theorem Walk.IsMaximalGeodesic.end_mem_maxGeodesicEndpoints {u v : V} {p : G.Walk u v}
    (hp : p.IsMaximalGeodesic) : v ∈ maxGeodesicEndpoints G :=
  ⟨u, p.reverse, hp.reverse⟩

/-- Graph isomorphisms map `maxGeodesicEndpoints G` onto `maxGeodesicEndpoints H`. -/
theorem Iso.image_maxGeodesicEndpoints (e : G ≃g H) :
    e '' maxGeodesicEndpoints G = maxGeodesicEndpoints H := by
  ext y
  simp only [Set.mem_image, mem_maxGeodesicEndpoints_iff]
  refine ⟨?_, fun ⟨z, q, hq⟩ ↦ ?_⟩
  · rintro ⟨x, ⟨z, p, hp⟩, rfl⟩
    exact ⟨e z, p.map e.toHom, hp.map_iso e⟩
  · exact ⟨e.symm y, ⟨e.symm z, q.map e.symm.toHom, hq.map_iso e.symm⟩, e.apply_symm_apply y⟩

/-- The `Finset` of end-vertices of maximal geodesics of a finite simple graph `G`. -/
noncomputable def maxGeodesicEndpointsFinset [Finite V] (G : SimpleGraph V) : Finset V :=
  (Set.toFinite (maxGeodesicEndpoints G)).toFinset

/-- Definitional expansion of `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset`. -/
theorem maxGeodesicEndpointsFinset_def [Finite V] (G : SimpleGraph V) :
    maxGeodesicEndpointsFinset G = (Set.toFinite (maxGeodesicEndpoints G)).toFinset := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset`. -/
@[simp, grind =]
theorem mem_maxGeodesicEndpointsFinset [Finite V] {x : V} :
    x ∈ maxGeodesicEndpointsFinset G ↔ x ∈ maxGeodesicEndpoints G :=
  Set.Finite.mem_toFinset _

/-- Coercing `maxGeodesicEndpointsFinset G` to `Set V` yields `maxGeodesicEndpoints G`. -/
@[simp]
theorem coe_maxGeodesicEndpointsFinset [Finite V] (G : SimpleGraph V) :
    (maxGeodesicEndpointsFinset G : Set V) = maxGeodesicEndpoints G :=
  Set.Finite.coe_toFinset _

end MaxGeodesicEndpoints

/-! ### 3. Standard Graph Evaluations (`pathGraph`, `⊤`, `starGraph`, `⊥`) -/

section StandardGraphs

private lemma isMaximalGeodesic_starGraph_two_step {V : Type*} {r x y : V}
    (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y) :
    (Walk.cons (starGraph_center_adj' hx.symm)
      (Walk.cons (starGraph_center_adj hy.symm) .nil) :
        (starGraph r).Walk x y).IsMaximalGeodesic := by
  let p : (starGraph r).Walk x y :=
    Walk.cons (starGraph_center_adj' hx.symm) (Walk.cons (starGraph_center_adj hy.symm) .nil)
  have hnadj : ¬ (starGraph r).Adj x y := by simp [starGraph_adj, hx, hy]
  have h1lt : 1 < (starGraph r).dist x y :=
    (connected_starGraph r).one_lt_dist_of_ne_of_not_adj hxy hnadj
  have hle2 : (starGraph r).dist x y ≤ 2 := by simpa [p] using dist_le p
  have hdist : (starGraph r).dist x y = 2 := by omega
  have hp_geo : p.IsGeodesic := by rw [Walk.isGeodesic_iff, hdist]; rfl
  refine (Walk.isMaximalGeodesic_iff_forall_adj p).mpr ⟨hp_geo, fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
  · have hxr : x' = r := ((starGraph_adj.mp hx').2).resolve_right hx
    rw [hxr, dist_eq_one_iff_adj.mpr (starGraph_center_adj hy.symm)]
    omega
  · have hyr : y' = r := ((starGraph_adj.mp hy').2).resolve_left hy
    rw [hyr, dist_eq_one_iff_adj.mpr (starGraph_center_adj' hx.symm)]
    omega

private lemma pathGraph_val_eq_zero_of_le {n : ℕ} {u v : Fin n} (huv : u.val ≤ v.val)
    (hleft : ∀ u', (pathGraph n).Adj u' u → (pathGraph n).dist u' v ≤ (pathGraph n).dist u v) :
    u.val = 0 := by
  by_contra hu0
  let u' : Fin n := ⟨u.val - 1, by omega⟩
  have hadj : (pathGraph n).Adj u' u := pathGraph_adj.mpr (.inl (by dsimp [u']; omega))
  have hle := hleft u' hadj
  simp only [dist_pathGraph] at hle
  dsimp [u'] at hle
  omega

private lemma pathGraph_val_eq_sub_one_of_le {n : ℕ} {u v : Fin n} (huv : u.val ≤ v.val)
    (hright : ∀ v', (pathGraph n).Adj v v' → (pathGraph n).dist u v' ≤ (pathGraph n).dist u v) :
    v.val = n - 1 := by
  by_contra hvn
  let v' : Fin n := ⟨v.val + 1, by omega⟩
  have hadj : (pathGraph n).Adj v v' := pathGraph_adj.mpr (.inl rfl)
  have hle := hright v' hadj
  simp only [dist_pathGraph] at hle
  dsimp [v'] at hle
  omega

/-- Characterization of maximal geodesics in `SimpleGraph.pathGraph n`: a walk is a maximal
geodesic iff it is a geodesic connecting the two endpoints `0` and `n - 1`. -/
theorem isMaximalGeodesic_pathGraph_iff {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    p.IsMaximalGeodesic ↔
      p.IsGeodesic ∧ ((u.val = 0 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = 0)) := by
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, hright⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hends⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · rcases le_total u.val v.val with huv | hvu
    · exact Or.inl
        ⟨pathGraph_val_eq_zero_of_le huv hleft, pathGraph_val_eq_sub_one_of_le huv hright⟩
    · refine Or.inr ⟨pathGraph_val_eq_sub_one_of_le hvu (fun u' hu' ↦ ?_),
        pathGraph_val_eq_zero_of_le hvu (fun v' hv' ↦ ?_)⟩
      · simpa only [dist_comm] using hleft u' hu'.symm
      · simpa only [dist_comm] using hright v' hv'.symm
  · intro u' _
    simp only [dist_pathGraph]
    rcases hends with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
  · intro v' _
    simp only [dist_pathGraph]
    rcases hends with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

/-- For `2 ≤ n`, the maximal-geodesic endpoints of `pathGraph n` are precisely `0` and `n - 1`. -/
theorem maxGeodesicEndpointsFinset_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    maxGeodesicEndpointsFinset (pathGraph n) = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
  ext x
  simp only [mem_maxGeodesicEndpointsFinset, mem_maxGeodesicEndpoints_iff,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, p, hp⟩
    obtain ⟨-, hends⟩ := (isMaximalGeodesic_pathGraph_iff p).mp hp
    rcases hends with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact Or.inl (Fin.ext hx)
    · exact Or.inr (Fin.ext hx)
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    rintro (rfl | rfl)
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      exact ⟨⟨n - 1, by omega⟩, p, (isMaximalGeodesic_pathGraph_iff p).mpr
        ⟨Walk.isGeodesic_iff.mpr hp, Or.inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨n - 1, by omega⟩ ⟨0, by omega⟩
      exact ⟨⟨0, by omega⟩, p, (isMaximalGeodesic_pathGraph_iff p).mpr
        ⟨Walk.isGeodesic_iff.mpr hp, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- For `2 ≤ n`, `pathGraph n` has exactly `2` maximal-geodesic endpoints. -/
theorem card_maxGeodesicEndpointsFinset_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (maxGeodesicEndpointsFinset (pathGraph n)).card = 2 := by
  rw [maxGeodesicEndpointsFinset_pathGraph hn, Finset.card_pair]
  intro h
  have hval := congrArg Fin.val h
  dsimp at hval
  omega

/-- Every nonempty path graph `pathGraph n` (`1 ≤ n`) has geodesic transversal number `1`. -/
theorem geodesicTransversalNum_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).geodesicTransversalNum = 1 := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hne : Nonempty (Fin n) := ⟨v₀⟩
  refine le_antisymm ?_ (one_le_geodesicTransversalNum (pathGraph n))
  have hS : (pathGraph n).IsGeodesicTransversal (({v₀} : Finset (Fin n)) : Set (Fin n)) := by
    rw [isGeodesicTransversal_def]
    intro u v p hp
    obtain ⟨-, hends⟩ := (isMaximalGeodesic_pathGraph_iff p).mp hp
    rcases hends with ⟨hu, -⟩ | ⟨-, hv⟩
    · exact ⟨u, p.start_mem_support, by simpa using Fin.ext hu⟩
    · exact ⟨v, p.end_mem_support, by simpa using Fin.ext hv⟩
  simpa using geodesicTransversalNum_le_of_isGeodesicTransversal hS

/-- Every nonempty path graph `pathGraph n` (`1 ≤ n`) has geodesic packing number `1`. -/
theorem geodesicPackingNum_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).geodesicPackingNum = 1 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (one_le_geodesicPackingNum (pathGraph n))
  exact (geodesicPackingNum_le_geodesicTransversalNum (pathGraph n)).trans_eq
    (geodesicTransversalNum_pathGraph hn)

/-- In a nontrivial complete graph `⊤ : SimpleGraph V`, a walk is a maximal geodesic iff its
length is `1`. -/
theorem isMaximalGeodesic_top_iff {V : Type*} [Nontrivial V] {u v : V}
    (p : (⊤ : SimpleGraph V).Walk u v) : p.IsMaximalGeodesic ↔ p.length = 1 := by
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, _, hright⟩ ↦ ?_, fun hlen ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv
      obtain ⟨w, hwu⟩ := exists_ne u
      have hadj : (⊤ : SimpleGraph V).Adj u w := (top_adj _ _).mpr hwu.symm
      have hle := hright w hadj
      rw [dist_top_of_ne hwu.symm, dist_self] at hle
      omega
    · rw [Walk.isGeodesic_iff] at hp
      rw [hp, dist_top_of_ne huv]
  · have hadj : (⊤ : SimpleGraph V).Adj u v := Walk.adj_of_length_eq_one hlen
    have hp : p.IsGeodesic := by
      rw [Walk.isGeodesic_iff, hlen, dist_top_of_ne hadj.ne]
    refine ⟨hp, fun u' _ ↦ ?_, fun v' _ ↦ ?_⟩
    · rw [dist_top_of_ne hadj.ne]
      by_cases hu' : u' = v
      · simp [hu']
      · simp [dist_top_of_ne hu']
    · rw [dist_top_of_ne hadj.ne]
      by_cases hv' : u = v'
      · simp [hv']
      · simp [dist_top_of_ne hv']

/-- Every vertex of a nontrivial finite complete graph `⊤` is an endpoint of a maximal
geodesic. -/
theorem maxGeodesicEndpointsFinset_top {V : Type*} [Fintype V] [Nontrivial V] :
    maxGeodesicEndpointsFinset (⊤ : SimpleGraph V) = Finset.univ := by
  ext x
  simp only [mem_maxGeodesicEndpointsFinset, mem_maxGeodesicEndpoints_iff, Finset.mem_univ,
    iff_true]
  obtain ⟨y, hyx⟩ := exists_ne x
  exact ⟨y, Walk.cons ((top_adj _ _).mpr hyx.symm) .nil,
    (isMaximalGeodesic_top_iff _).mpr rfl⟩

/-- A nontrivial finite complete graph `⊤ : SimpleGraph V` has geodesic transversal number
`Fintype.card V - 1`. -/
theorem geodesicTransversalNum_top {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).geodesicTransversalNum = Fintype.card V - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hS : (⊤ : SimpleGraph V).IsGeodesicTransversal
        ((Finset.univ.erase v₀ : Finset V) : Set V) := by
      rw [isGeodesicTransversal_def]
      intro u v p hp
      have hlen : p.length = 1 := (isMaximalGeodesic_top_iff p).mp hp
      have huv : u ≠ v := (Walk.adj_of_length_eq_one hlen).ne
      by_cases hu : u = v₀
      · have hv : v ≠ v₀ := hu ▸ huv.symm
        exact ⟨v, p.end_mem_support, by simp [hv]⟩
      · exact ⟨u, p.start_mem_support, by simp [hu]⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ v₀)] using
      geodesicTransversalNum_le_of_isGeodesicTransversal hS
  · obtain ⟨S, hScard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_geodesicTransversalNum
    rw [← hScard]
    have hcompl : Sᶜ.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hab
      let p : (⊤ : SimpleGraph V).Walk a b := Walk.cons ((top_adj _ _).mpr hab) .nil
      have hp : p.IsMaximalGeodesic := (isMaximalGeodesic_top_iff p).mpr rfl
      obtain ⟨w, hwp, hwS⟩ := hS p hp
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hwp
      rcases hwp with rfl | rfl
      · exact (Finset.mem_compl.mp ha) hwS
      · exact (Finset.mem_compl.mp hb) hwS
    have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    omega

/-- A singleton complete graph `⊤ : SimpleGraph V` has geodesic transversal number `1`. -/
theorem geodesicTransversalNum_top_of_subsingleton {V : Type*}
    [Nonempty V] [Subsingleton V] :
    (⊤ : SimpleGraph V).geodesicTransversalNum = 1 := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ (one_le_geodesicTransversalNum (⊤ : SimpleGraph V))
  exact (geodesicTransversalNum_le_card (⊤ : SimpleGraph V)).trans
    (Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton V›)

/-- A nontrivial finite complete graph `⊤ : SimpleGraph V` has geodesic packing number
`Fintype.card V / 2`. -/
theorem geodesicPackingNum_top {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).geodesicPackingNum = Fintype.card V / 2 := by
  refine le_antisymm ?_ ?_
  · have hmul := mul_geodesicPackingNum_le_card_of_forall_length_eq (G := (⊤ : SimpleGraph V))
      (k := 1) (fun _ _ p hp ↦ (isMaximalGeodesic_top_iff p).mp hp)
    exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by rw [mul_comm]; exact hmul)
  · let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let pkg (i : Fin (Fintype.card V / 2)) : Σ u v : V, (⊤ : SimpleGraph V).Walk u v :=
      let a := e ⟨2 * i.val, by omega⟩
      let b := e ⟨2 * i.val + 1, by omega⟩
      ⟨a, b, Walk.cons ((top_adj _ _).mpr (e.injective.ne (by simp [Fin.ext_iff]))) .nil⟩
    have hdisj : ∀ ⦃i j : Fin (Fintype.card V / 2)⦄ ⦃z : V⦄,
        z ∈ (pkg i).2.2.support → z ∈ (pkg j).2.2.support → i = j := by
      intro i j z hzi hzj
      simp only [pkg, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzi hzj
      have hi : (e.symm z).val / 2 = i.val := by
        rcases hzi with rfl | rfl
        · simp [e]
        · simp [e]; omega
      have hj : (e.symm z).val / 2 = j.val := by
        rcases hzj with rfl | rfl
        · simp [e]
        · simp [e]; omega
      exact Fin.ext (hi.symm.trans hj)
    have hinj : Function.Injective pkg := fun i j hij ↦ by
      have ha : e ⟨2 * i.val, by omega⟩ = e ⟨2 * j.val, by omega⟩ := congrArg Sigma.fst hij
      have hval := congrArg Fin.val (e.injective ha)
      dsimp at hval
      exact Fin.ext (by omega)
    let ℱ : Finset (Σ u v : V, (⊤ : SimpleGraph V).Walk u v) :=
      Finset.univ.map ⟨pkg, hinj⟩
    have hℱ : (⊤ : SimpleGraph V).IsGeodesicPacking (ℱ : Set _) := by
      rw [isGeodesicPacking_def]
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        exact (isMaximalGeodesic_top_iff _).mpr rfl
      · rw [Finset.mem_coe, Finset.mem_map] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, rfl⟩ := hq
        exact hpq (congrArg pkg (hdisj hzp hzq))
    simpa [ℱ] using card_le_geodesicPackingNum hℱ

/-- A singleton complete graph `⊤ : SimpleGraph V` has geodesic packing number `1`. -/
theorem geodesicPackingNum_top_of_subsingleton {V : Type*}
    [Nonempty V] [Subsingleton V] :
    (⊤ : SimpleGraph V).geodesicPackingNum = 1 := by
  refine le_antisymm ?_ (one_le_geodesicPackingNum (⊤ : SimpleGraph V))
  exact (geodesicPackingNum_le_geodesicTransversalNum (⊤ : SimpleGraph V)).trans_eq
    geodesicTransversalNum_top_of_subsingleton

/-- In a star graph `starGraph r` with at least two leaves, the maximal-geodesic endpoints are
precisely the non-center vertices `{r}ᶜ`. -/
theorem maxGeodesicEndpoints_starGraph {V : Type*} {r : V}
    (h : ∃ a b : V, a ≠ r ∧ b ≠ r ∧ a ≠ b) :
    maxGeodesicEndpoints (starGraph r) = {r}ᶜ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  ext x
  simp only [mem_maxGeodesicEndpoints_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, p, hp⟩ hxr ↦ ?_, fun hxr ↦ ?_⟩
  · subst x
    by_cases hyr : y = r
    · subst y
      have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.2 a
        (starGraph_center_adj ha.symm)
      rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj ha.symm), dist_self] at hle
      omega
    · have hex : ∃ z : V, z ≠ r ∧ z ≠ y := by
        by_cases hay : a = y
        · exact ⟨b, hb, hay ▸ hab.symm⟩
        · exact ⟨a, ha, hay⟩
      obtain ⟨z, hzr, hzy⟩ := hex
      have hadj : (starGraph r).Adj z r := starGraph_center_adj' hzr.symm
      have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.1 z hadj
      have hnadj : ¬ (starGraph r).Adj z y := by simp [starGraph_adj, hzr, hyr]
      have h1lt : 1 < (starGraph r).dist z y :=
        (connected_starGraph r).one_lt_dist_of_ne_of_not_adj hzy hnadj
      have hd : (starGraph r).dist r y = 1 :=
        dist_eq_one_iff_adj.mpr (starGraph_center_adj (Ne.symm hyr))
      omega
  · have hex : ∃ y : V, y ≠ r ∧ x ≠ y := by
      by_cases hxa : x = a
      · exact ⟨b, hb, hxa ▸ hab⟩
      · exact ⟨a, ha, hxa⟩
    obtain ⟨y, hyr, hxy⟩ := hex
    exact ⟨y, _, isMaximalGeodesic_starGraph_two_step hxr hyr hxy⟩

/-- For `2 ≤ n`, the maximal-geodesic endpoints of `starGraph (0 : Fin (n + 1))` are all
non-center vertices `Finset.univ.erase 0`. -/
theorem maxGeodesicEndpointsFinset_starGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    maxGeodesicEndpointsFinset (starGraph (0 : Fin (n + 1))) = Finset.univ.erase 0 := by
  have hex : ∃ a b : Fin (n + 1), a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b :=
    ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩
  rw [← Finset.coe_inj, coe_maxGeodesicEndpointsFinset, Finset.coe_erase, Finset.coe_univ,
    ← Set.compl_eq_univ_sdiff]
  exact maxGeodesicEndpoints_starGraph hex

/-- For `2 ≤ n`, `starGraph (0 : Fin (n + 1))` has `n` maximal-geodesic endpoints. -/
theorem card_maxGeodesicEndpointsFinset_starGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    (maxGeodesicEndpointsFinset (starGraph (0 : Fin (n + 1)))).card = n := by
  rw [maxGeodesicEndpointsFinset_starGraph_fin hn,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  omega

/-- Every walk in the edgeless graph `⊥` is a maximal geodesic. -/
theorem isMaximalGeodesic_bot {V : Type*} {u v : V} (p : (⊥ : SimpleGraph V).Walk u v) :
    p.IsMaximalGeodesic := by
  cases p with
  | nil =>
    exact (Walk.isMaximalGeodesic_iff_forall_adj _).mpr
      ⟨Walk.isGeodesic_nil, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  | cons hadj _ => exact hadj.elim

/-- Every vertex of a finite edgeless graph `⊥` is a maximal-geodesic endpoint. -/
theorem maxGeodesicEndpointsFinset_bot {V : Type*} [Fintype V] :
    maxGeodesicEndpointsFinset (⊥ : SimpleGraph V) = Finset.univ := by
  ext x
  simp only [mem_maxGeodesicEndpointsFinset, mem_maxGeodesicEndpoints_iff, Finset.mem_univ,
    iff_true]
  exact ⟨x, Walk.nil, isMaximalGeodesic_bot Walk.nil⟩

/-- A finite edgeless graph `⊥` has geodesic transversal number `Fintype.card V`. -/
theorem geodesicTransversalNum_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).geodesicTransversalNum = Fintype.card V := by
  refine le_antisymm (geodesicTransversalNum_le_card _) ?_
  obtain ⟨S, hScard, hS⟩ := (⊥ : SimpleGraph V).exists_finset_card_eq_geodesicTransversalNum
  have hall : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨w, hwx, hwS⟩ := hS (Walk.nil : (⊥ : SimpleGraph V).Walk x x)
      (isMaximalGeodesic_bot Walk.nil)
    simp only [Walk.support_nil, List.mem_singleton] at hwx
    exact hwx ▸ hwS
  rw [← hScard, hall, Finset.card_univ]

end StandardGraphs

end PaperLib.SimpleGraph
