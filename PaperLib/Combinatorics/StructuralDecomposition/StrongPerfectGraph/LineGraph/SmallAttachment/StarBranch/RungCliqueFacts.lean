/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranches.AdjacentNeighbourPairs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# Rungs and cliques in the branch-vertex and branch case

This file collects facts linking branches of `H` to rungs and cliques of `L(H)`. A branch through
`c` can be read from `c`. The rung of a branch meets each end clique in one vertex. Two adjacent
rung vertices form the clique at an internal vertex. A vertex off a rung cannot see both vertices of
an adjacent pair in the rung.

## Main results

* `adjacent_pair_star`: two adjacent rung vertices form the clique at an internal vertex
* `no_outside_triangle`: a vertex off a rung misses one vertex of each adjacent rung pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}
  (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)

include h

/-- A branch through the star can be oriented to start at the star vertex. -/
theorem orient_incident (hcq : c ∈ q) :
    ∃ b Q, IsBranch H Q ∧ IsTrackFrom H Q c b ∧
      trackEdges Q = trackEdges q ∧ b ∈ branchVertices H := by
  have h2 := branch_two_le_length h
  have hfrom := branch_from_ends h.branch h2
  have hcint : c ∉ interior q := fun hi => h.branch.2.1 c hi h.star
  rcases mem_ends_of_mem hfrom.2.1 hfrom.2.2 hcq hcint with hc | hc
  · have hfc : IsTrackFrom H q c q[q.length - 1] := by rw [hc]; exact hfrom
    have hb := branchEnds_mem_branchVertices J h.ready.isKConnected H
      h.ready.isSubdivision q c _ h.branch hfc (by simp only [pathLength]; omega)
    exact ⟨_, q, h.branch, hfc, rfl, hb.2⟩
  · have hfc : IsTrackFrom H q.reverse c q[0] := by
      refine ⟨IsBranch.reverse h.branch |>.1, ?_, ?_⟩
      · rw [List.head?_reverse, hc]; exact hfrom.2.2
      · rw [List.getLast?_reverse]; exact hfrom.2.1
    have hb := branchEnds_mem_branchVertices J h.ready.isKConnected H
      h.ready.isSubdivision q.reverse c _ (IsBranch.reverse h.branch)
      hfc (by simp only [pathLength, List.length_reverse]; omega)
    exact ⟨_, q.reverse, IsBranch.reverse h.branch, hfc,
      trackEdges_reverse q, hb.2⟩

/-- Two adjacent vertices of the rung of `q` form the whole clique at their common internal vertex
of `q`. -/
theorem adjacent_pair_star {a b : V}
    (ha : a ∈ edgeImage φ (trackEdges q)) (hb : b ∈ edgeImage φ (trackEdges q))
    (hab : G.Adj a b) : ∃ d ∈ interior q, N d = {a, b} := by
  obtain ⟨e, he, heq, rfl⟩ := ha
  obtain ⟨f, hf, hfq, rfl⟩ := hb
  have hL : H.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ := φ.map_rel_iff.mp hab
  obtain ⟨hne, d, hde, hdf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hL
  have hef : e ≠ f := fun hh => hne (Subtype.ext hh)
  have hdint := internal_of_two_edges h.branch.1.2.1 heq hfq hef hde hdf
  refine ⟨d, hdint, ?_⟩
  have hinc : H.incidenceSet d = {e, f} := by
    apply Set.Subset.antisymm
    · intro g hg
      by_contra hg'
      have hge : g ≠ e := fun hh => hg' (Or.inl hh)
      have hgf : g ≠ f := fun hh => hg' (Or.inr hh)
      apply h.branch.2.1 d hdint
      have hsub : ({e, f, g} : Set (Sym2 (Fin n))) ⊆ H.incidenceSet d := by
        rintro t (rfl | rfl | rfl)
        · exact ⟨he, hde⟩
        · exact ⟨hf, hdf⟩
        · exact hg
      have hcard : ({e, f, g} : Set (Sym2 (Fin n))).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨e, f, g, hef, hge.symm, hgf.symm, rfl⟩
      have hle := Set.ncard_le_ncard hsub
      rw [hcard, incidenceSet_ncard] at hle
      exact mem_branchVertices_iff.mpr hle
    · rintro g (rfl | rfl)
      · exact ⟨he, hde⟩
      · exact ⟨hf, hdf⟩
  rw [StarBranchContext.star_eq h d, hinc]
  ext x
  constructor
  · rintro ⟨g, hg, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨e, he, Or.inl rfl, rfl⟩
    · exact ⟨f, hf, Or.inr rfl, rfl⟩

/-- An internal vertex of this branch cannot share another branch with a vertex outside it. -/
theorem no_common_branch (hcq : c ∉ q) {d : Fin n} (hd : d ∈ interior q) :
    ¬ ∃ Q : List (Fin n), IsBranch H Q ∧ c ∈ Q ∧ d ∈ Q := by
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := h.ready.isSubdivision
  have hdeg := three_le_degree_of_three_connected J h.ready.isKConnected
  have hrange := range_subset_branchVertices hι htrack hlen hdisj hnew hdeg
  have hbv := branchVertices_subset_range htrack hrev hdisj hcover hedges
  have hdnot : d ∉ Set.range ι := fun hm => h.branch.2.1 d hd (hrange hm)
  have h2 := branch_two_le_length h
  obtain ⟨u, v, huv, hqT⟩ := exists_trackEdges_eq_of_isBranch
    hι htrack hlen hrev hdisj hnew hcover hedges hdeg h.branch h2
  have hvertices : ∀ (A B : List (Fin n)), 2 ≤ A.length →
      trackEdges A ⊆ trackEdges B → ∀ x ∈ A, x ∈ B := by
    intro A B hA hAB x hx
    obtain ⟨i, hi, hxi⟩ := exists_edge_of_mem hA hx
    have hmem := mem_of_mem_trackEdges
      (hAB (show s(A[i], A[i + 1]) ∈ trackEdges A from ⟨i, hi, rfl⟩))
    rcases hxi with hh | hh
    · exact hh ▸ hmem.1
    · exact hh ▸ hmem.2
  have hdT : d ∈ T u v := hvertices q (T u v) h2 hqT.subset d
    (by exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hd))
  have hdTint : d ∈ interior (T u v) := by
    by_contra hni
    rcases mem_ends_of_mem (htrack u v huv).2.1
      (htrack u v huv).2.2 hdT hni with hh | hh
    · exact hdnot ⟨u, hh.symm⟩
    · exact hdnot ⟨v, hh.symm⟩
  rintro ⟨Q, hQ, hcQ, hdQ⟩
  have hQ2 : 2 ≤ Q.length := by
    have hpos := List.length_pos_of_ne_nil hQ.1.1
    by_contra hn
    have hQ1 : Q.length = 1 := by omega
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hQ1
    have hcz : c = z := by simpa using hcQ
    have hdz : d = z := by simpa using hdQ
    exact h.branch.2.1 d hd (hdz.symm ▸ hcz ▸ h.star)
  obtain ⟨u', v', huv', hQT⟩ := exists_trackEdges_eq_of_isBranch
    hι htrack hlen hrev hdisj hnew hcover hedges hdeg hQ hQ2
  have hdT' := hvertices Q (T u' v') hQ2 hQT.subset d hdQ
  have heq : s(u, v) = s(u', v') := by
    by_contra hn
    exact hdisj u v u' v' huv huv' hn d hdTint hdT'
  have hT : trackEdges (T u v) = trackEdges (T u' v') := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [hrev _ _ huv, trackEdges_reverse]
  have hQq : trackEdges Q ⊆ trackEdges q := by rw [hQT, hqT, hT]
  exact hcq (hvertices Q q hQ2 hQq c hcQ)

/-- A vertex outside a rung cannot see both vertices of an adjacent pair in that rung.
Three such edges would meet at an internal branch vertex, which has degree at most two. -/
theorem no_outside_triangle {a r s : V} (haK : a ∈ K)
    (hr : r ∈ edgeImage φ (trackEdges q)) (hs : s ∈ edgeImage φ (trackEdges q))
    (hrs : G.Adj r s) : ¬ G.Adj a r ∨ ¬ G.Adj a s := by
  classical
  by_contra hn
  have har : G.Adj a r := by tauto
  have has : G.Adj a s := by tauto
  obtain ⟨e, he, rfl⟩ := exists_edge φ haK
  obtain ⟨f, hf, hfq, rfl⟩ := hr
  obtain ⟨g, hg, hgq, rfl⟩ := hs
  have hefL : H.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ := φ.map_rel_iff.mp har
  have hegL : H.lineGraph.Adj ⟨e, he⟩ ⟨g, hg⟩ := φ.map_rel_iff.mp has
  have hfgL : H.lineGraph.Adj ⟨f, hf⟩ ⟨g, hg⟩ := φ.map_rel_iff.mp hrs
  obtain ⟨hef', hefm⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hefL
  obtain ⟨heg', hegm⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hegL
  obtain ⟨hfg', hfgm⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hfgL
  have hef : e ≠ f := fun hh => hef' (Subtype.ext hh)
  have heg : e ≠ g := fun hh => heg' (Subtype.ext hh)
  have hfg : f ≠ g := fun hh => hfg' (Subtype.ext hh)
  obtain ⟨d, hde, hdf, hdg⟩ := exists_common_of_three
    h.ready.isBipartite he hf hg hef heg hefm hegm hfgm
  have hdint := internal_of_two_edges h.branch.1.2.1 hfq hgq hfg hdf hdg
  apply h.branch.2.1 d hdint
  have hsub : ({e, f, g} : Set (Sym2 (Fin n))) ⊆ H.incidenceSet d := by
    rintro t (rfl | rfl | rfl)
    · exact ⟨he, hde⟩
    · exact ⟨hf, hdf⟩
    · exact ⟨hg, hdg⟩
  have hcard : ({e, f, g} : Set (Sym2 (Fin n))).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨e, f, g, hef, heg, hfg, rfl⟩
  have hle := Set.ncard_le_ncard hsub
  rw [hcard, incidenceSet_ncard] at hle
  exact mem_branchVertices_iff.mpr hle

end PaperLib.PerfectGraph
