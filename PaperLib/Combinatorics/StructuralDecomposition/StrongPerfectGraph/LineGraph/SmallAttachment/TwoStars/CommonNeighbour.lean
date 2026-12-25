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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.LastEndStar
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Two cliques joined by a branch, with a common neighbour

Suppose `c₁` and `c₂` are joined by a branch `q`, and each of `p₁` and `p₂` sees an edge off `q`.
This file shows that these edges have at least two different ends off `q`. Suppose instead that they
all end in the same vertex `w`. Then they are `c₁w` and `c₂w`. Since the attachments are not local,
one end of the path, say `p₁`, sees an edge of `q`.

Consider a cycle of `H` formed by `q`, an edge from one end of `q` to `w`, and a track from the
other end of `q` to `w`. The track can be chosen so that one end of the path sees the two edges of
the cycle at its branch-vertex, and the other end of the path sees exactly one edge of the cycle.
This contradicts the result on paths attached to a cycle.

## Main results

* `StarStarContext.nontrivial_seenNeighbours_off_branch`: the edges off `q` have different ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}
  {c₁ c₂ w : W} {q : List W}

/-- If a branch with at least three vertices joins `c₁` and `c₂`, then the two cliques are
disjoint. -/
private theorem disjoint_stars_of_branch [Finite U]
    (h : StarStarContext J φ P p₁ p₂ c₁ c₂)
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hq3 : 3 ≤ q.length) :
    Disjoint (vertexStar φ c₁) (vertexStar φ c₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  obtain ⟨he, -⟩ := h.eq_edge_of_mem_star_inter ⟨hx₁, hx₂⟩
  exact hfrom.ends_edge_notMem hq3 (hq.mem_trackEdges_of_ends_mem h.cyclicallyThreeConnected hfrom
    he (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))

/-- Let `q` be a branch from `c₁` to `c₂`, and let `T` be a track from `c₁` to a neighbour `w` of
`c₂` that meets `q` only in `c₁`. With the edge `c₂w` they form a cycle of `H`. If `p₂` sees the two
edges of this cycle at `c₂`, then `p₁` does not see exactly one edge of the cycle. -/
private theorem false_of_unique_edge [Finite U]
    (h : StarStarContext J φ P p₁ p₂ c₁ c₂)
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hq3 : 3 ≤ q.length) {T : List W}
    (hT : IsTrackFrom H T c₁ w) (hTq : ∀ z ∈ T, z ∈ q → z = c₁) (hwq : w ∉ q)
    (hcw : s(c₂, w) ∈ H.edgeSet) (hp₂w : G.Adj p₂ (φ ⟨s(c₂, w), hcw⟩))
    (hp₂q : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q → c₂ ∈ e →
      G.Adj p₂ (φ ⟨e, he⟩))
    {e₀ : Sym2 W} (he₀ : e₀ ∈ H.edgeSet) (hmem₀ : e₀ ∈ trackEdges T ∪ trackEdges q)
    (hp₁ : G.Adj p₁ (φ ⟨e₀, he₀⟩))
    (honly : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges T ∪ trackEdges q →
      G.Adj p₁ (φ ⟨e, he⟩) → e = e₀) : False := by
  have hdisj := disjoint_stars_of_branch h hq hfrom hq3
  have hc₁q : c₁ ∈ q := List.mem_of_mem_head? hfrom.head?_eq
  have hc₂q : c₂ ∈ q := List.mem_of_mem_getLast? hfrom.getLast?_eq
  obtain ⟨x, Q, hQ, hQlen, hQq, hqE⟩ := hfrom.exists_without_last (by omega)
  have hxc₁ : x ≠ c₁ := (hQ.two_le_length_iff.mp (by omega)).symm
  have hxE : s(c₂, x) ∈ trackEdges q := hqE.superset (Or.inl rfl)
  have hcx : H.Adj c₂ x := hfrom.isTrackList.trackEdges_subset_edgeSet hxE
  -- the cycle consists of `T` and `Q` from `x` to `w`, and of the track `x, c₂, w`
  have hQT := hQ.reverse.append_tail hT
    fun z hzQ hz => hTq z hz (hQq z (List.mem_reverse.mp hzQ)).1
  have hBE : trackEdges (Q.reverse ++ T.tail) = trackEdges Q ∪ trackEdges T := by
    rw [hQ.reverse.trackEdges_append_tail hT, trackEdges_reverse]
  have hc₂B : c₂ ∉ Q.reverse ++ T.tail := by
    intro hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (hQq c₂ (List.mem_reverse.mp hc)).2 rfl
    · exact h.stars_ne (hTq c₂ (List.mem_of_mem_tail hc) hc₂q).symm
  generalize Q.reverse ++ T.tail = B at hQT hBE hc₂B
  have hD : IsTrackFrom H [x, c₂, w] x w := isTrackFrom_triple hcx.symm
    ((SimpleGraph.mem_edgeSet _).mp hcw)
    fun hxw => hwq (hxw ▸ ends_mem_of_mem_trackEdges hxE (Sym2.mem_mk_right _ _))
  -- `p₂` sees the two edges at `c₂`, and `p₁` sees neither of them
  have hE : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges [x, c₂, w] →
      G.Adj p₂ (φ ⟨e, he⟩) ∧ c₁ ∉ e := by
    intro e he heD
    rcases (trackEdges_triple x c₂ w).subset heD with rfl | rfl
    · refine ⟨hp₂q _ he (Sym2.eq_swap ▸ hxE) (Sym2.mem_mk_right _ _), fun hc => ?_⟩
      exact (Sym2.mem_iff.mp hc).elim hxc₁.symm h.stars_ne
    · exact ⟨hp₂w, fun hc => (Sym2.mem_iff.mp hc).elim h.stars_ne fun hc => hwq (hc ▸ hc₁q)⟩
  have he₀B : e₀ ∈ trackEdges B := by
    rw [hBE]
    refine hmem₀.elim Or.inr fun hh => Or.inl ((hqE.subset hh).resolve_left ?_)
    rintro rfl
    exact (Sym2.mem_iff.mp (h.mem_of_first_adj he₀ hp₁).2).elim h.stars_ne hxc₁.symm
  obtain ⟨d, hd, hstar⟩ := h.reverse.exists_star_of_tracks hdisj.symm hD hQT
    (by simp +contextual [hc₂B]) (by simp) hc₂B
    (fun e he heC => ⟨fun hadj => (h.mem_of_last_adj he hadj).2, fun hce => heC.elim
      (fun heD => (hE e he heD).1) fun heB => (hc₂B (ends_mem_of_mem_trackEdges heB hce)).elim⟩)
    (fun e he heD hadj => (hE e he heD).2 (h.mem_of_first_adj he hadj).2) ⟨e₀, he₀, he₀B, hp₁⟩
  obtain ⟨e, heB, f, hfB, hef, hde, hdf⟩ := exists_two_edges_of_mem_interior hQT.nodup hd
  have heq : ∀ g ∈ trackEdges B, d ∈ g → g = e₀ := fun g hgB hdg =>
    have hg := hQT.isTrackList.trackEdges_subset_edgeSet hgB
    honly g hg ((hBE.subset hgB).symm.imp_right fun hgQ => hqE.superset (Or.inr hgQ))
      ((hstar g hg hgB).mpr hdg)
  exact hef ((heq e heB hde).trans (heq f hfB hdf).symm)

/-- The case in which a branch `q` with at least three vertices joins `c₁` and `c₂`, and the only
edges off `q` seen by `p₁` and `p₂` are the edges from `c₁` and `c₂` to a vertex `w` off `q`. -/
private structure CommonNeighbourCase {V U W : Type*} {G : SimpleGraph V} (J : SimpleGraph U)
    {H : SimpleGraph W} {K : Set V} (φ : H.lineGraph ≃g G.induce K) (P : List V) (p₁ p₂ : V)
    (c₁ c₂ w : W) (q : List W) : Prop
    extends StarStarContext J φ P p₁ p₂ c₁ c₂ where
  branch : IsBranch H q
  isTrackFrom : IsTrackFrom H q c₁ c₂
  three_le : 3 ≤ q.length
  notMem_branch : w ∉ q
  mem₁ : s(c₁, w) ∈ H.edgeSet
  mem₂ : s(c₂, w) ∈ H.edgeSet
  adj₁ : G.Adj p₁ (φ ⟨s(c₁, w), mem₁⟩)
  adj₂ : G.Adj p₂ (φ ⟨s(c₂, w), mem₂⟩)
  only₁ : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∉ trackEdges q →
    G.Adj p₁ (φ ⟨e, he⟩) → e = s(c₁, w)
  only₂ : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∉ trackEdges q →
    G.Adj p₂ (φ ⟨e, he⟩) → e = s(c₂, w)

/-- The case is symmetric in the two ends of `P`. -/
private theorem CommonNeighbourCase.reverse
    (hc : CommonNeighbourCase J φ P p₁ p₂ c₁ c₂ w q) :
    CommonNeighbourCase J φ P.reverse p₂ p₁ c₂ c₁ w q.reverse :=
  ⟨hc.toStarStarContext.reverse, hc.branch.reverse, hc.isTrackFrom.reverse,
    by rw [List.length_reverse]; exact hc.three_le,
    by rw [List.mem_reverse]; exact hc.notMem_branch,
    hc.mem₂, hc.mem₁, hc.adj₂, hc.adj₁, by rw [trackEdges_reverse]; exact hc.only₂,
    by rw [trackEdges_reverse]; exact hc.only₁⟩

/-- There is a track from `c₁` to `w` that meets `q` only in `c₁` and does not use the edge
`c₁w`. -/
private theorem CommonNeighbourCase.exists_track_to_neighbour [Finite U]
    (hc : CommonNeighbourCase J φ P p₁ p₂ c₁ c₂ w q) :
    ∃ T : List W, IsTrackFrom H T c₁ w ∧ (∀ z ∈ T, z ∈ q → z = c₁) ∧
      s(c₁, w) ∉ trackEdges T := by
  have hc₁q : c₁ ∈ q := List.mem_of_mem_head? hc.isTrackFrom.head?_eq
  obtain ⟨a, haq, haw, hadj⟩ := hc.cyclicallyThreeConnected.exists_adj_notMem_of_isBranch hc.branch
    hc.isTrackFrom w
  obtain ⟨Q, hQ, hQq⟩ := ConnectedSet.exists_isTrackFrom
    (hc.cyclicallyThreeConnected.connectedSet_compl_of_isBranch hc.branch) haq hc.notMem_branch
  have hT := hQ.cons hadj fun hh => hQq c₁ hh hc₁q
  exact ⟨c₁ :: Q, hT, fun z hz hzq =>
    (List.mem_cons.mp hz).resolve_right fun hzQ => hQq z hzQ hzq, fun he =>
    haw (Sym2.congr_right.mp (hT.edge_eq_of_first_mem he (mem_trackEdges_cons_of_head? hQ.head?_eq)
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))).symm⟩

/-- In this case `p₁` sees no edge of the branch. -/
private theorem CommonNeighbourCase.false_of_adj_branch [Finite U]
    (hc : CommonNeighbourCase J φ P p₁ p₂ c₁ c₂ w q) {f : Sym2 W}
    (hf : f ∈ H.edgeSet) (hfq : f ∈ trackEdges q) (hpf : G.Adj p₁ (φ ⟨f, hf⟩)) : False := by
  have hfirst : ∀ e ∈ trackEdges q, c₁ ∈ e → e = f := fun e he hce =>
    hc.isTrackFrom.edge_eq_of_first_mem he hfq hce (hc.mem_of_first_adj hf hpf).2
  by_cases hr : ∃ (g : Sym2 W) (hg : g ∈ H.edgeSet), g ∈ trackEdges q ∧
      G.Adj p₂ (φ ⟨g, hg⟩)
  · -- `p₂` sees two edges at `c₂`, and `p₁` sees only `f` on a cycle that avoids the edge `c₁w`
    obtain ⟨g, hg, hgq, hpg⟩ := hr
    obtain ⟨T, hT, hTq, hwT⟩ := hc.exists_track_to_neighbour
    refine false_of_unique_edge hc.toStarStarContext hc.branch hc.isTrackFrom hc.three_le hT hTq
      hc.notMem_branch hc.mem₂ hc.adj₂ ?_ hf (Or.inr hfq) hpf ?_
    · intro e he heq hce
      rw [apply_eq_of_edge_eq φ he hg
        (hc.isTrackFrom.edge_eq_of_last_mem heq hgq hce (hc.mem_of_last_adj hg hpg).2)]
      exact hpg
    · intro e he heT hadj
      by_cases heq : e ∈ trackEdges q
      · exact hfirst e heq (hc.mem_of_first_adj he hadj).2
      · rcases heT with heT | heT
        · rw [hc.only₁ e he heq hadj] at heT
          exact (hwT heT).elim
        · exact (heq heT).elim
  · -- `p₁` sees two edges at `c₁`, and `p₂` sees only `c₂w` on the cycle through `q` and `w`
    refine false_of_unique_edge (T := [c₂, w]) hc.toStarStarContext.reverse hc.branch.reverse
      hc.isTrackFrom.reverse (by rw [List.length_reverse]; exact hc.three_le)
      (isTrackFrom_pair ((SimpleGraph.mem_edgeSet _).mp hc.mem₂)) ?_
      (by rw [List.mem_reverse]; exact hc.notMem_branch) hc.mem₁ hc.adj₁ ?_ hc.mem₂
      (Or.inl (by rw [trackEdges_pair]; exact Set.mem_singleton _)) hc.adj₂ ?_
    · intro z hz hzq
      rcases (by simpa using hz : z = c₂ ∨ z = w) with hz | hz
      · exact hz
      · exact (hc.notMem_branch (hz ▸ List.mem_reverse.mp hzq)).elim
    · intro e he heq hce
      rw [trackEdges_reverse] at heq
      rw [apply_eq_of_edge_eq φ he hf (hfirst e heq hce)]
      exact hpf
    · intro e he heT hadj
      rw [trackEdges_pair, trackEdges_reverse] at heT
      rcases heT with heT | heT
      · exact heT
      · exact (hr ⟨e, he, heT, hadj⟩).elim

/-- In the setting of `StarStarContext`, suppose a branch `q` joins `c₁` and `c₂`. Suppose `p₁` sees
an edge from `c₁` to a vertex off `q`, and `p₂` sees an edge from `c₂` to a vertex off `q`. Then
these edges have at least two different ends off `q`. -/
theorem StarStarContext.nontrivial_seenNeighbours_off_branch [Finite U]
    (h : StarStarContext J φ P p₁ p₂ c₁ c₂) (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂)
    (h₁ : (seenNeighbours φ p₁ c₁ \ {x | x ∈ q}).Nonempty)
    (h₂ : (seenNeighbours φ p₂ c₂ \ {x | x ∈ q}).Nonempty) :
    (seenNeighbours φ p₁ c₁ \ {x | x ∈ q} ∪ seenNeighbours φ p₂ c₂ \ {x | x ∈ q}).Nontrivial := by
  refine Set.not_subsingleton_iff.mp fun hsub => ?_
  obtain ⟨w, ⟨he₁, hp₁⟩, hwq⟩ := id h₁
  obtain ⟨w', hw'⟩ := h₂
  obtain rfl : w = w' := hsub (Or.inl ⟨⟨he₁, hp₁⟩, hwq⟩) (Or.inr hw')
  obtain ⟨he₂, hp₂⟩ := hw'.1
  have hc3 := h.cyclicallyThreeConnected
  have hadj₁ : H.Adj c₁ w := (SimpleGraph.mem_edgeSet _).mp he₁
  have hadj₂ : H.Adj c₂ w := (SimpleGraph.mem_edgeSet _).mp he₂
  have hq3 : 3 ≤ q.length := by
    obtain ⟨col⟩ := exists_boolColoring_of_isBipartite h.isBipartite
    have hcol₁ : col c₁ ≠ col w := col.valid hadj₁
    have hcol₂ : col c₂ ≠ col w := col.valid hadj₂
    obtain ⟨k, hk⟩ := (hfrom.even_pathLength_iff col).mpr
      ((Bool.eq_not.mpr hcol₁).trans (Bool.eq_not.mpr hcol₂).symm)
    have := hfrom.two_le_length_iff.mpr h.stars_ne
    simp only [pathLength] at hk
    omega
  have hc : CommonNeighbourCase J φ P p₁ p₂ c₁ c₂ w q := by
    refine ⟨h, hq, hfrom, hq3, hwq, he₁, he₂, hp₁, hp₂, fun e he heq hadj => ?_,
      fun e he heq hadj => ?_⟩
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (h.mem_of_first_adj he hadj).2
      rw [hsub (Or.inl ⟨⟨he, hadj⟩, fun hy => heq (hc3.mem_trackEdges_of_adj hq
        (List.mem_of_mem_head? hfrom.head?_eq) hy he)⟩) (Or.inr hw')]
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (h.mem_of_last_adj he hadj).2
      rw [hsub (Or.inr ⟨⟨he, hadj⟩, fun hy => heq (hc3.mem_trackEdges_of_adj hq
        (List.mem_of_mem_getLast? hfrom.getLast?_eq) hy he)⟩) (Or.inr hw')]
  -- some attachment comes from an edge that misses `w`, and this is an edge of the branch
  have hnl : ¬ edgePreimage φ (attachments G {x | x ∈ P} K) ⊆ H.incidenceSet w := fun hsub =>
    h.not_local (hc3.edgesAtBranchVertex_or_edgesInBranch_of_subset_incidenceSet hsub)
  obtain ⟨f, ⟨hf, hfK, z, hzF, hadj⟩, hfw⟩ := Set.not_subset.mp hnl
  have hwf : w ∉ f := fun hwf => hfw ⟨hf, hwf⟩
  rcases h.edges_of_disjoint (disjoint_stars_of_branch h hq hfrom hq3) z hzF _
    hfK hadj.symm with hz | hz
  · have hpf : G.Adj p₁ (φ ⟨f, hf⟩) := hz.1 ▸ hadj.symm
    refine hc.false_of_adj_branch hf (by_contra fun hfq => hwf ?_) hpf
    rw [hc.only₁ f hf hfq hpf]
    exact Sym2.mem_mk_right _ _
  · have hpf : G.Adj p₂ (φ ⟨f, hf⟩) := hz.1 ▸ hadj.symm
    refine hc.reverse.false_of_adj_branch hf (by_contra fun hfq => hwf ?_) hpf
    rw [hc.reverse.only₁ f hf hfq hpf]
    exact Sym2.mem_mk_right _ _

end PaperLib.PerfectGraph
