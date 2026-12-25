/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.TrackPieces
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.BranchBetweenStars
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TracksBesideBranch
import Mathlib.Tactic.TypeStar

/-!
# A branch-vertex on the branch

This file treats the case where the attachments of `P` without `p₂` lie at a branch-vertex `c`,
those of `P` without `p₁` lie in a branch `q`, and `c` is an end of `q`. The claim is that `p₁` sees
the whole clique at `c` outside the rung of `q`.

Otherwise `p₁` sees one edge `e` at `c` and misses another edge `f` at `c`, both off `q`. There are
tracks from `c` to the other end of `q` that start with `e` and with `f`. Each continues along `q`
to the first edge that `p₂` sees, which gives two tracks with the same ends. The rung of the first
track, and `e` followed by the rung of the second track, both close into holes through `P`. The two
holes have different parity, but `G` is Berge.

## Main results

* `StarBranchContext.pathAttachmentOutcome_of_mem`: the outcome when `c` lies on `q`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}

namespace StarBranchContext

variable {c v : W} {q : List W}
  (h : StarBranchContext J φ P p₁ p₂ c q) (hfrom : IsTrackFrom H q c v)
include h hfrom

/-- An edge at `c` that is not on `q` misses the other end `v` of `q`. -/
private theorem last_notMem [Finite U] {e : Sym2 W} (he : e ∈ H.incidenceSet c)
    (heq : e ∉ trackEdges q) : v ∉ e := fun hve =>
  heq (h.branch.mem_trackEdges_of_ends_mem h.cyclicallyThreeConnected hfrom he.1 he.2 hve)

/-- There is a piece of `q` from `v` that misses `c` and whose only edge seen by `p₂` is its last
edge. -/
private theorem exists_last_piece :
    ∃ (c' : W) (Z : List W), IsTrackFrom H Z v c' ∧ v ≠ c' ∧ (∀ z ∈ Z, z ∈ q ∧ z ≠ c) ∧
      trackEdges Z ⊆ trackEdges q ∧ ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges Z →
        (G.Adj p₂ (φ ⟨e, he⟩) ↔ c' ∈ e) := by
  obtain ⟨x, Q, hQ, -, hQq, hqE⟩ := hfrom.reverse.exists_without_last
    (by rw [List.length_reverse]; exact h.branch_two_le_length)
  rw [trackEdges_reverse] at hqE
  simp only [List.mem_reverse] at hQq
  obtain ⟨_, ⟨⟨g, hg, hgq, rfl⟩, hgc⟩, hpg⟩ := h.last_outside_star
  have hgQ : g ∈ trackEdges Q := (hqE.subset hgq).resolve_left fun hc =>
    hgc ((apply_mem_vertexStar_iff hg).mpr (hc ▸ Sym2.mem_mk_left _ _))
  obtain ⟨c', Z, hZ, hvc', hZQ, hZE, hZp⟩ :=
    hQ.exists_prefix_to_edge_set (E := edgePreimage φ (G.neighborSet p₂)) ⟨g, hgQ, hg, hpg⟩
  exact ⟨c', Z, hZ, hvc', fun z hz => hQq z (hZQ z hz),
    hZE.trans ((Set.subset_insert _ _).trans hqE.superset),
    fun e he heZ => ⟨fun hp => (hZp e heZ).mp ⟨he, hp⟩, fun hc => ((hZp e heZ).mpr hc).2⟩⟩

/-- Let `t` be a track from `c` to `v` that meets `q` only in its ends, and let `Z` be a piece of
`q` as in `exists_last_piece`. Then `t` followed by `Z` is a track. Its rung `R` starts with the
vertex `s` of the clique at `c` given to an edge of `t` off `q`, and meets this clique only in `s`.
Only the last vertex of `R` is seen by `p₂`. The parity of `R` is given by the colours of the ends
of the track. -/
private theorem exists_completion_path [Finite U] {t Z : List W} {c' : W}
    (ht : IsTrackFrom H t c v) (htq : ∀ z ∈ t, z ∈ q → z = c ∨ z = v)
    (hZ : IsTrackFrom H Z v c') (hvc' : v ≠ c') (hZq : ∀ z ∈ Z, z ∈ q ∧ z ≠ c)
    (hZE : trackEdges Z ⊆ trackEdges q)
    (hZp : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges Z →
      (G.Adj p₂ (φ ⟨e, he⟩) ↔ c' ∈ e))
    {s : V} (hs : s ∈ vertexStar φ c \ edgeImage φ (trackEdges q))
    (hst : s ∈ edgeImage φ (trackEdges t)) (col : H.Coloring Bool) :
    ∃ (R : List V) (a : V), IsPathFrom G R s a ∧
      (∀ x ∈ R, x ∈ edgeImage φ (trackEdges t ∪ trackEdges Z)) ∧ G.Adj p₂ a ∧
      a ∈ edgeImage φ (trackEdges q) ∧ (∀ x ∈ R, G.Adj p₂ x → x = a) ∧
      (∀ x ∈ R, x ∈ vertexStar φ c → x = s) ∧ (Even R.length ↔ col c = col c') := by
  obtain ⟨g, hg, hgt, rfl⟩ := hst
  have hcg := (apply_mem_vertexStar_iff hg).mp hs.1
  have hoff : ∀ e ∈ trackEdges t, e ∉ trackEdges q :=
    Set.disjoint_left.mp (disjoint_trackEdges_of_common_ends ht.nodup (fun hcv =>
      h.last_notMem hfrom ⟨hg, hcg⟩ (mt (apply_mem_edgeImage_iff hg).mpr hs.2)
        (ht.edge_eq_of_first_mem hcv hgt (Sym2.mem_mk_left c v) hcg ▸ Sym2.mem_mk_right c v)) htq)
  have hmeet : ∀ z ∈ t, z ∈ Z → z = v := fun z hzt hzZ =>
    (htq z hzt (hZq z hzZ).1).resolve_left (hZq z hzZ).2
  have hM := ht.append_tail hZ hmeet
  have hE := ht.trackEdges_append_tail hZ
  have hc'Z : c' ∈ Z := List.mem_of_mem_getLast? hZ.getLast?_eq
  have hM2 : 2 ≤ (t ++ Z.tail).length :=
    hM.two_le_length_iff.mpr fun hc => (hZq c' hc'Z).2 hc.symm
  have hgM : g ∈ trackEdges (t ++ Z.tail) := hE.superset (Or.inl hgt)
  have hlast : lastTrackEdge (t ++ Z.tail) hM2 ∈ trackEdges Z := by
    refine (hE.subset (lastTrackEdge_mem_trackEdges hM2)).resolve_left fun hlt => hvc' ?_
    exact (hmeet c' (ends_mem_of_mem_trackEdges hlt (hM.mem_lastTrackEdge hM2)) hc'Z).symm
  have hlastH := hM.isTrackList.lastTrackEdge_mem hM2
  refine ⟨trackRung φ _ hM.isTrackList, lastRungVertex φ _ hM.isTrackList hM2, ?_, fun x hx => ?_,
    (hZp _ hlastH hlast).mpr (hM.mem_lastTrackEdge hM2),
    (apply_mem_edgeImage_iff hlastH).mpr (hZE hlast), fun x hx hp => ?_, fun x hx hxc => ?_, ?_⟩
  · rw [(apply_eq_firstRungVertex_iff hM hM2 hg hgM).mpr hcg]
    exact trackRung_isPathFrom_ends φ hM hM2
  · exact hE ▸ (mem_trackRung_iff φ hM.isTrackList).mp hx
  · obtain ⟨e, he, heM, rfl⟩ := (mem_trackRung_iff φ hM.isTrackList).mp hx
    refine (apply_eq_lastRungVertex_iff hM hM2 he heM).mpr ?_
    rcases hE.subset heM with het | heZ
    · exact (hoff e het (h.mem_of_last_adj he hp)).elim
    · exact (hZp e he heZ).mp hp
  · obtain ⟨e, he, heM, rfl⟩ := (mem_trackRung_iff φ hM.isTrackList).mp hx
    exact apply_eq_of_edge_eq φ he hg
      (hM.edge_eq_of_first_mem heM hgM ((apply_mem_vertexStar_iff he).mp hxc) hcg)
  · rw [trackRung_length]
    exact hM.even_pathLength_iff col

/-- If the branch `q` starts at `c`, then `p₁` sees every vertex of the clique at `c` outside the
rung of `q`. -/
private theorem adj_of_mem_star [Finite U] {s₂ : V} (hs₂ : s₂ ∈ vertexStar φ c)
    (hs₂q : s₂ ∉ edgeImage φ (trackEdges q)) : G.Adj p₁ s₂ := by
  by_contra hns₂
  -- suppose that `p₁` misses `s₂`, and take a vertex `s₁` of the same clique that `p₁` sees. They
  -- belong to edges `f` and `e` of `H`
  obtain ⟨s₁, ⟨hs₁, hs₁q⟩, hps₁⟩ := h.first_outside_branch
  obtain ⟨c', Z, hZ, hvc', hZq, hZE, hZp⟩ := h.exists_last_piece hfrom
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite h.isBipartite
  obtain ⟨e, he, ⟨-, hce⟩, rfl⟩ := id hs₁
  obtain ⟨f, hf, ⟨-, hcf⟩, rfl⟩ := id hs₂
  have heq : e ∉ trackEdges q := mt (apply_mem_edgeImage_iff he).mpr hs₁q
  have hfq : f ∉ trackEdges q := mt (apply_mem_edgeImage_iff hf).mpr hs₂q
  have hef : e ≠ f := by
    rintro rfl
    exact hns₂ hps₁
  have hve := h.last_notMem hfrom ⟨he, hce⟩ heq
  -- two tracks from `c` to `v` through `e` and `f`
  obtain ⟨t₁, t₂, ht₁, ht₂, he₁, hf₂, ht₁₂, hq₁, hq₂⟩ :=
    h.cyclicallyThreeConnected.exists_two_tracks_beside_branch h.branch hfrom ⟨he, hce⟩ ⟨hf, hcf⟩
      hef heq hfq
  -- each track gives a path from its first vertex to a neighbour of `p₂`, and both lengths have the
  -- same parity
  obtain ⟨R₁, a, hR₁, hK₁, hpa, haq, hlast₁, hstar₁, hpar₁⟩ :=
    h.exists_completion_path hfrom ht₁ hq₁ hZ hvc' hZq hZE hZp ⟨hs₁, hs₁q⟩
      ((apply_mem_edgeImage_iff he).mpr he₁) col
  obtain ⟨R₂, b, hR₂, hK₂, hpb, hbq, hlast₂, hstar₂, hpar₂⟩ :=
    h.exists_completion_path hfrom ht₂ hq₂ hZ hvc' hZq hZE hZp ⟨hs₂, hs₂q⟩
      ((apply_mem_edgeImage_iff hf).mpr hf₂) col
  have hne : (φ ⟨e, he⟩ : V) ≠ φ ⟨f, hf⟩ := fun hc => hns₂ (hc ▸ hps₁)
  -- both `R₁` and the path `s₁-R₂` complete `P` in the sense of `PathCompletion`
  have hc₁ : PathCompletion G K (vertexStar φ c ∩ edgeImage φ (trackEdges q)) p₁ p₂ R₁
      (φ ⟨e, he⟩) a :=
    ⟨hR₁, fun x hx => edgeImage_subset (hK₁ x hx), hps₁, hpa,
      fun x hx hp => hstar₁ x hx (h.first_adj_mem (edgeImage_subset (hK₁ x hx)) hp), hlast₁,
      fun x hx hxA => hs₁q (hstar₁ x hx hxA.1 ▸ hxA.2), fun hc => hs₁q (hc ▸ haq)⟩
  have hc₂ : PathCompletion G K (vertexStar φ c ∩ edgeImage φ (trackEdges q)) p₁ p₂
      ((φ ⟨e, he⟩ : V) :: R₂) (φ ⟨e, he⟩) b := by
    refine ⟨hR₂.cons ((adj_iff_edges_meet φ).mpr ⟨hef, c, hce, hcf⟩)
        (fun hx => hne (hstar₂ _ hx hs₁)) fun x hx hxf hadj => ?_, fun x hx => ?_, hps₁, hpb,
      fun x hx hp => ?_, fun x hx hp => ?_, fun x hx hxA => ?_, fun hc => hs₁q (hc ▸ hbq)⟩
    · obtain ⟨g, hg, hgR, rfl⟩ := hK₂ x hx
      obtain ⟨-, z, hze, hzg⟩ := (adj_iff_edges_meet φ).mp hadj
      rcases hgR with hgt | hgZ
      · refine (ht₁₂ z (ends_mem_of_mem_trackEdges he₁ hze)
          (ends_mem_of_mem_trackEdges hgt hzg)).elim (fun hzc => ?_) fun hzv => hve (hzv ▸ hze)
        exact hxf (apply_eq_of_edge_eq φ hg hf (ht₂.edge_eq_of_first_mem hgt hf₂ (hzc ▸ hzg) hcf))
      · obtain ⟨hzq, hzc⟩ := hZq z (ends_mem_of_mem_trackEdges hgZ hzg)
        obtain rfl : z = v := (hfrom.eq_or_eq_of_notMem_interior hzq
          (h.branch.notMem_interior he heq hze)).resolve_left hzc
        exact hve hze
    all_goals rcases List.mem_cons.mp hx with rfl | hx
    · exact (φ ⟨e, he⟩).property
    · exact edgeImage_subset (hK₂ x hx)
    · rfl
    · have hxf := hstar₂ x hx (h.first_adj_mem (edgeImage_subset (hK₂ x hx)) hp)
      exact (hns₂ (hxf ▸ hp)).elim
    · exact (hs₁q (h.last_adj_mem (φ ⟨e, he⟩).property hp)).elim
    · exact hlast₂ x hx hp
    · exact hs₁q hxA.2
    · exact hs₂q (hstar₂ x hx hxA.1 ▸ hxA.2)
  -- so the numbers of vertices of `R₁` and `s₁-R₂` have the same parity, which is a contradiction
  have h₁ := h.even_of_pathCompletion hc₁
  have h₂ := h.even_of_pathCompletion hc₂
  have hpar := hpar₁.trans hpar₂.symm
  simp only [List.length_cons, Nat.even_iff] at hpar h₁ h₂
  omega

omit hfrom in
/-- In the context `StarBranchContext`, if the branch-vertex `c` lies on the branch `q`, then
`PathAttachmentOutcome` holds: `p₁` is complete to the clique at `c` outside the rung. -/
theorem pathAttachmentOutcome_of_mem [Finite U] (hcq : c ∈ q) :
    PathAttachmentOutcome φ P p₁ p₂ := by
  obtain ⟨b, Q, hQ, hQfrom, hQE⟩ := h.branch.exists_from_end h.branch_two_le_length hcq
    fun hi => h.branch.notMem_branchVertices c hi h.star
  have h' : StarBranchContext J φ P p₁ p₂ c Q :=
    ⟨⟨h.toIsNonlocalAttachmentPath, h.first, by rw [hQE]; exact h.last⟩, h.star, hQ⟩
  have hQ2 := h'.branch_two_le_length
  have hb := (h.cyclicallyThreeConnected.branchEnds_mem_branchVertices hQ hQfrom).2
  obtain ⟨R, r, s, hR, hRset, hr, hs⟩ := exists_rung_meeting_stars_once φ hQfrom hQ2
  have hrmem : r ∈ vertexStar φ c ∩ {x : V | x ∈ R} := by
    rw [hr]
    exact Set.mem_singleton r
  have hrq : vertexStar φ c ∩ edgeImage φ (trackEdges Q) ⊆ {r} := by
    rw [← hRset, hr]
  refine Or.inr ⟨c, b, Q, R, r, s, h.star, hb, hQ, hQfrom, hR.isPathList, hRset, hr, hs,
    Or.inl ⟨fun x hx => h'.adj_of_mem_star hQfrom hx.1 fun hxq => hx.2 (hrq ⟨hx.1, hxq⟩), ?_, ?_⟩⟩
  · obtain ⟨x, hx, hadj⟩ := h'.last_outside_star
    exact ⟨x, ⟨by rw [hRset]; exact hx.1, fun hxr => hx.2 (hxr ▸ hrmem.1)⟩, hadj⟩
  · simpa only [hRset] using h'.edges_except_overlap hrq

end StarBranchContext

end PaperLib.PerfectGraph
