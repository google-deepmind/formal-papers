/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.FromAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The branch of a rung

Let a choice of rungs `R` in a `J`-strip system form a line graph `L(H)` through an isomorphism `φ`,
where `J` is 3-connected. This file finds, for every edge `uv` of `J`, the branch of `H` whose edges
are sent onto the vertices of the rung `R u v`. Let `ι` be the map from the vertices of `J` onto the
branch-vertices of `H`. The first vertex of `R u v` comes from an edge at `ι u`, and we take the
branch through this edge. Follow the rung from its first vertex. Two adjacent vertices of the rung
do not both lie in the same set `N w`, so their edges share a vertex that is not a branch-vertex,
and the second edge stays on the branch. So the whole rung comes from edges of the branch. The last
vertex of the rung comes from an edge at `ι v`, so the branch ends there. The rung and the path of
all edges of the branch have the same ends, and one contains the other, so they are equal.

Every edge of `H` is sent into some rung. So every branch of `H` shares an edge with one of these
branches, and then it has the same edges.

## Main definitions

* `IsBranchDictionary`: the branches of the rungs

## Main results

* `IsPathFrom.eq_of_subset`: two paths with the same ends, one inside the other
* `exists_branch_dictionary`: rungs and branches

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {R : U → U → List V} {H : SimpleGraph W}

/-- If two paths have the same first vertex and the same last vertex, and every vertex of the first
path lies on the second, then the paths are equal. -/
theorem IsPathFrom.eq_of_subset {p q : List V} {a b : V} (hp : IsPathFrom G p a b)
    (hq : IsPathFrom G q a b) (hpq : ∀ x ∈ p, x ∈ q) : p = q := by
  refine hp.isTrackFrom.eq_of_trackEdges_subset hq.isTrackFrom ?_
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨j, hj, hij⟩ := List.getElem_of_mem
    (hpq _ (List.getElem_mem (show i < p.length by omega)))
  obtain ⟨k, hk, hik⟩ := List.getElem_of_mem (hpq _ (List.getElem_mem hi))
  have hadj := hp.isPathList.adj_succ hi
  rw [← hij, ← hik] at hadj ⊢
  rcases (hq.adj_iff hj hk).mp hadj with rfl | rfl
  · exact ⟨j, hk, rfl⟩
  · exact ⟨k, hj, Sym2.eq_swap⟩

/-- The map `ι` goes from the vertices of `J` one to one onto the branch-vertices of `H`, and the
edges of `H` at `ι u` are the edges that `φ` sends into `N u`. For every edge `uv` of `J`, the list
`B u v` is a branch of `H` from `ι u` to `ι v`, and `φ` sends its edges onto the vertices of the
rung `R u v`. Every branch of `H` is one of these up to its direction. -/
structure IsBranchDictionary {K : Set V} (J : SimpleGraph U) (φ : H.lineGraph ≃g G.induce K)
    (N : U → Set V) (R : U → U → List V) (ι : U → W) (B : U → U → List W) : Prop
    extends IsIncidenceDictionary φ N ι where
  /-- The list `B u v` is a branch. -/
  isBranch {u v : U} (huv : J.Adj u v) : IsBranch H (B u v)
  /-- This branch goes from `ι u` to `ι v`. -/
  isTrackFrom {u v : U} (huv : J.Adj u v) : IsTrackFrom H (B u v) (ι u) (ι v)
  /-- The edges of `B u v` are sent onto the vertices of `R u v`. -/
  edgeImage_eq {u v : U} (huv : J.Adj u v) :
    edgeImage φ (trackEdges (B u v)) = {x : V | x ∈ R u v}
  /-- The branch `B u v` is one longer than the rung `R u v`. -/
  pathLength_eq {u v : U} (huv : J.Adj u v) : pathLength (B u v) = pathLength (R u v) + 1
  /-- Every branch of `H` has the same edges as some `B u v`. -/
  exists_trackEdges_eq (q : List W) (hq : IsBranch H q) :
    ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (B u v)

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Let `ι` be a map from the vertices of `J` one to one onto the branch-vertices of
`H` such that `ι u` lies on an edge exactly when `φ` sends the edge into `N u`. Then for every edge
`uv` of `J` there is a branch of `H` from `ι u` to `ι v` whose edges are sent onto the vertices of
`R u v`. It is one longer than `R u v`. -/
private theorem exists_branch_of_rung [Finite U] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H)
    {φ : H.lineGraph ≃g G.induce (rungUnion J R)} {ι : U → W}
    (hι : IsIncidenceDictionary φ N ι) {u v : U} (huv : J.Adj u v) :
    ∃ B : List W, IsBranch H B ∧ IsTrackFrom H B (ι u) (ι v) ∧
      edgeImage φ (trackEdges B) = {x : V | x ∈ R u v} ∧
      pathLength B = pathLength (R u v) + 1 := by
  have hc3 := hForms.isAppearance.isBipartiteSubdivision.1.cyclicallyThreeConnected hJ
  obtain ⟨-, hstrip, s, t, hpath, hs, ht⟩ := hForms.isUVRung u v huv
  obtain ⟨hsR, htR⟩ := hpath.ends_mem
  have hRK : ∀ x ∈ R u v, x ∈ rungUnion J R := fun x hx => mem_rungUnion.mpr ⟨u, v, huv, hx⟩
  -- the branch through the edge of the first vertex of the rung
  obtain ⟨e, he, hse⟩ := exists_edge φ (hRK s hsR)
  have hue : e ∈ H.incidenceSet (ι u) := by
    refine ⟨he, (hι.mem_iff u ⟨e, he⟩).mpr ?_⟩
    rw [← hse]
    exact (hs s hsR).mpr rfl
  obtain ⟨B, b, hB, heB, hBfrom⟩ :=
    hc3.exists_branch_of_incident_edge (hι.mem_branchVertices u) hue
  have hB2 := hc3.two_le_length_of_isBranch hB
  obtain ⟨huB, hbB⟩ := hc3.branchEnds_mem_branchVertices hB hBfrom
  -- the vertices of the rung that come from edges of the branch are closed under adjacency
  have hclosed : ∀ x ∈ edgeImage φ (trackEdges B) ∩ {x : V | x ∈ R u v},
      ∀ y ∈ {x : V | x ∈ R u v}, G.Adj x y →
        y ∈ edgeImage φ (trackEdges B) ∩ {x : V | x ∈ R u v} := by
    rintro _ ⟨⟨f, hf, hfB, rfl⟩, hxR⟩ y hyR hadj
    obtain ⟨g, hg, rfl⟩ := exists_edge φ (hRK y hyR)
    refine ⟨?_, hyR⟩
    rw [apply_mem_edgeImage_iff]
    by_contra hgB
    obtain ⟨-, w, hwf, hwg⟩ := (adj_iff_edges_meet φ).mp hadj
    have hwH : w ∈ branchVertices H := by
      rcases hBfrom.eq_or_eq_or_mem_interior (ends_mem_of_mem_trackEdges hfB
        hwf) with rfl | rfl | hw
      · exact huB
      · exact hbB
      · exact absurd hw (hB.notMem_interior hg hgB hwg)
    obtain ⟨a, rfl⟩ := hι.range_eq.superset hwH
    have hxN := (hι.mem_iff a ⟨f, hf⟩).mp hwf
    have hyN := (hι.mem_iff a ⟨g, hg⟩).mp hwg
    rcases hSN.eq_or_eq_of_mem_strip_of_mem_N huv (hstrip _ hxR) hxN with rfl | rfl
    · exact hadj.ne (((hs _ hxR).mp hxN).trans ((hs _ hyR).mp hyN).symm)
    · exact hadj.ne (((ht _ hxR).mp hxN).trans ((ht _ hyR).mp hyN).symm)
  have hsB : s ∈ edgeImage φ (trackEdges B) := ⟨e, he, heB, hse⟩
  have hRB : ∀ x ∈ R u v, x ∈ edgeImage φ (trackEdges B) := fun x hx =>
    ((hpath.isPathList.connectedSet_setOf_mem.reachableIn subset_rfl hsR
      hx).mem_of_closed hclosed ⟨hsB, hsR⟩).1
  -- the last vertex of the rung comes from an edge at `ι v`, so the branch ends in `ι v`
  obtain ⟨f, hf, hfB, hft⟩ := hRB t htR
  have hvf : ι v ∈ f := by
    refine (hι.mem_iff v ⟨f, hf⟩).mpr ?_
    rw [← hft]
    exact (ht t htR).mpr rfl
  have hvb : ι v = b := by
    rcases hBfrom.eq_or_eq_or_mem_interior (ends_mem_of_mem_trackEdges hfB hvf) with h | h | h
    · exact absurd (hι.injective h) huv.ne'
    · exact h
    · exact absurd (hι.mem_branchVertices v) (hB.notMem_branchVertices _ h)
  subst hvb
  -- the rung and the path of the edges of the branch have the same ends
  have hfirst : s = firstRungVertex φ B hBfrom.isTrackList hB2 :=
    (mem_star_iff_eq_firstRungVertex hBfrom hB2 ((mem_trackRung_iff φ hB.isTrackList).mpr hsB)).mp
      ⟨e, he, hue, hse⟩
  have hlast : t = lastRungVertex φ B hBfrom.isTrackList hB2 :=
    (mem_star_iff_eq_lastRungVertex hBfrom hB2 ((mem_trackRung_iff φ hB.isTrackList).mpr
      (hRB t htR))).mp ⟨f, hf, ⟨hf, hvf⟩, hft⟩
  have hP := trackRung_isPathFrom_ends φ hBfrom hB2
  rw [← hfirst, ← hlast] at hP
  have hR : R u v = trackRung φ B hBfrom.isTrackList :=
    hpath.eq_of_subset hP fun x hx =>
      (mem_trackRung_iff φ hB.isTrackList).mpr (hRB x hx)
  refine ⟨B, hB, hBfrom, Set.ext fun x => ?_, ?_⟩
  · rw [hR]
    exact (mem_trackRung_iff φ hB.isTrackList).symm
  · rw [hR, trackRung_pathLength, pathLength]
    omega

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Then the vertices of `J` correspond to the branch-vertices of `H`, and the rungs
correspond to the branches of `H`, as described at `IsBranchDictionary`. -/
theorem exists_branch_dictionary [Finite U] [Finite W] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (rungUnion J R)) :
    ∃ (ι : U → W) (B : U → U → List W), IsBranchDictionary J φ N R ι B := by
  have hc3 := hForms.isAppearance.isBipartiteSubdivision.1.cyclicallyThreeConnected hJ
  obtain ⟨ι, hι⟩ := exists_incidence_dictionary hJ hSN hForms φ
  have hex := fun u v (huv : J.Adj u v) => exists_branch_of_rung hJ hSN hForms hι huv
  choose! B hB hBfrom hBR hlen using hex
  refine ⟨ι, B, hι, hB _ _, hBfrom _ _, hBR _ _, hlen _ _, fun q hq => ?_⟩
  -- the first edge of `q` is sent into some rung, so it lies on the branch of this rung
  have hq2 := hc3.two_le_length_of_isBranch hq
  have heq : s(q[0]'(by omega), q[1]'(by omega)) ∈ trackEdges q := ⟨0, by omega, rfl⟩
  have heH := hq.isTrackList.trackEdges_subset_edgeSet heq
  obtain ⟨u, v, huv, hR⟩ := mem_rungUnion.mp (φ ⟨_, heH⟩).property
  have heB := (apply_mem_edgeImage_iff heH).mp ((hBR u v huv).superset hR)
  refine ⟨u, v, huv, ?_⟩
  exact hc3.trackEdges_eq_of_common_edge hq (hB u v huv) heq heB

/-- The graph `K₃,₃` is bipartite, so it appears in its line graph, and the rungs of this appearance
correspond to its branches. -/
example : ∃ K φ N R ι B, IsBranchDictionary (K := K)
    (G := (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)
    (H := completeBipartiteGraph (Fin 3) (Fin 3)) (completeBipartiteGraph (Fin 3) (Fin 3))
    φ N R ι B := by
  obtain ⟨S, N, R, hSN, hForms, -, -⟩ := IsAppearance.exists_stripSystem (K := Set.univ)
    ⟨⟨isSubdivision_self _, SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3)⟩,
      ⟨(SimpleGraph.induceUnivIso _).symm⟩⟩
  obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
  exact ⟨_, φ, N, R, exists_branch_dictionary k33_three_connected hSN hForms φ⟩

end PaperLib.PerfectGraph
