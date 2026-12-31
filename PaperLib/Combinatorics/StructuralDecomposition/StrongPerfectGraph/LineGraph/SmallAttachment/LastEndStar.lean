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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.TrackPieces
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.CycleAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# When an end of the path sees exactly one clique

Suppose the attachments of `P` without `p₁` lie in the rung of a branch `q`. This file shows that
`p₂` sees exactly the clique at one internal vertex of `q`, provided that `q` lies in a cycle of `H`
to which the rest of the path attaches at one vertex off `q`. Such a cycle exists when `p₁` sees an
edge of `H` that misses `q` and some track that closes `q` to a cycle. If both ends see exactly one
clique, then the first alternative of `PathAttachmentOutcome` holds.

## Main results

* `SplitAttachmentPath.exists_star_of_tracks`: the edges of a cycle seen by `p₂` if `p₁` sees the
  edges at a vertex of the cycle
* `SplitAttachmentPath.adj_iff_mem_vertexStar`: `p₂` sees one clique if it sees the edges of `q` at
  a vertex
* `SplitAttachmentPath.exists_star_of_track`: `p₂` sees one clique if `p₁` sees an edge off `q`
* `SplitAttachmentPath.outcome_of_two_stars`: the outcome when each end sees one clique

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}

namespace SplitAttachmentPath

/-- In the setting of `SplitAttachmentPath` for the sets `A₁` and `A₂`, suppose `A₁` and `A₂` are
disjoint. Let `D` and `q` be tracks from `a` to `b` that meet only in their ends, and let `w` be a
vertex of `D` off `q`. If `p₁` sees exactly the edges of this cycle at `w`, and `p₂` sees an edge of
`q` but no edge of `D`, then the edges of `q` seen by `p₂` are the two edges at an internal vertex
of `q`. -/
theorem exists_star_of_tracks {A₁ A₂ : Set V} (h : SplitAttachmentPath J φ P p₁ p₂ A₁ A₂)
    (hdisj : Disjoint A₁ A₂) {D q : List W} {a b w : W} (hD : IsTrackFrom H D a b)
    (hq : IsTrackFrom H q a b) (hDq : ∀ z ∈ D, z ∈ q → z = a ∨ z = b) (hwD : w ∈ D) (hwq : w ∉ q)
    (hp₁ : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges D ∪ trackEdges q →
      (G.Adj p₁ (φ ⟨e, he⟩) ↔ w ∈ e))
    (hp₂D : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges D → ¬ G.Adj p₂ (φ ⟨e, he⟩))
    (hp₂ : ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ G.Adj p₂ (φ ⟨e, he⟩)) :
    ∃ d ∈ interior q, ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q →
      (G.Adj p₂ (φ ⟨e, he⟩) ↔ d ∈ e) := by
  obtain ⟨D₁, D₂, hcyc, -, hE⟩ := TrackCycle.of_track hD hq hDq hwD hwq
  refine CycleWithPath.exists_star (R := P) (t := p₁) ⟨hcyc, h.isPathFrom, h.ends_ne,
    fun x hx hxC => h.notMem x hx (edgeImage_subset hxC), ?_, hE.symm ▸ hp₂D⟩ h.isBerge
    h.isBipartite hp₂
  rw [hE]
  refine fun x hx hx₂ e he heC => ⟨fun hadj => ?_, fun hx => hx.1 ▸ (hp₁ e he heC).mpr hx.2⟩
  obtain ⟨rfl, -⟩ := (h.edges_of_disjoint hdisj x hx _ (φ ⟨e, he⟩).property hadj).resolve_right
    fun hh => hx₂ hh.1
  exact ⟨rfl, (hp₁ e he heC).mp hadj⟩

section LastEnd

variable {A₁ : Set V} {q : List W}
  (h : SplitAttachmentPath J φ P p₁ p₂ A₁ (edgeImage φ (trackEdges q)))
  (hq : IsBranch H q)
include h hq

/-- In the setting of `SplitAttachmentPath`, let `A₂` be the set given to the edges of the branch
`q`. Let `d` be an internal vertex of `q`. If the edges of `q` seen by `p₂` are the edges at `d`,
then `p₂` sees exactly the clique at `d`. -/
theorem adj_iff_mem_vertexStar {d : W} (hd : d ∈ interior q)
    (hstar : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q →
      (G.Adj p₂ (φ ⟨e, he⟩) ↔ d ∈ e)) : ∀ x ∈ K, (G.Adj p₂ x ↔ x ∈ vertexStar φ d) := by
  intro x hxK
  obtain ⟨e, he, rfl⟩ := exists_edge φ hxK
  rw [apply_mem_vertexStar_iff he]
  exact ⟨fun hadj => (hstar e he (h.mem_of_last_adj he hadj)).mp hadj, fun hde =>
    (hstar e he (hq.incidenceSet_subset_trackEdges hd ⟨he, hde⟩)).mpr hde⟩

/-- In the setting of `SplitAttachmentPath`, let `A₂` be the set given to the edges of the branch
`q`. Let `D` be a track with the ends of `q` that has an interior vertex and meets `q` only in the
ends. Suppose `p₁` sees the edge `xy` of `H`, where `x` and `y` are off `q` and `x` is off `D`.
Suppose no vertex of `A₁` is given to an edge of `D` or `q`. If `p₂` sees an edge of `q`, then `p₂`
sees exactly the clique at some internal vertex of `q`. -/
theorem exists_star_of_track [Finite U] {a b : W} (hqe : IsTrackFrom H q a b)
    {D : List W} (hD : IsTrackFrom H D a b) (hDq : ∀ z ∈ D, z ∈ q → z = a ∨ z = b)
    (hD3 : 3 ≤ D.length)
    (hA₁ : Disjoint A₁ (edgeImage φ (trackEdges D ∪ trackEdges q))) {x y : W}
    (hxy : s(x, y) ∈ H.edgeSet) (hx : x ∉ q) (hy : y ∉ q) (hxD : x ∉ D)
    (hpxy : G.Adj p₁ (φ ⟨s(x, y), hxy⟩))
    (hp₂ : ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ G.Adj p₂ (φ ⟨e, he⟩)) :
    ∃ d ∈ interior q, ∀ x ∈ K, (G.Adj p₂ x ↔ x ∈ vertexStar φ d) := by
  have hconn := h.cyclicallyThreeConnected.connectedSet_compl_of_isBranch hq
  have hDe : Disjoint (trackEdges D) (trackEdges q) :=
    disjoint_trackEdges_of_common_ends hD.nodup (hD.ends_edge_notMem hD3) hDq
  obtain ⟨-, hz₁, hz₂⟩ := (mem_interior_iff_of_nodup hD.nodup hD.head?_eq hD.getLast?_eq).mp
    (getElem_mem_interior le_rfl hD3)
  obtain ⟨z, hzD, hzq⟩ : ∃ z ∈ D, z ∉ q := ⟨D[1], List.getElem_mem _, fun hzq =>
    (hDq _ (List.getElem_mem _) hzq).elim hz₁ hz₂⟩
  obtain ⟨w, c, T, hwD, hT, hwc, hTq, hTD, hTE⟩ :=
    hconn.exists_track_to_edge_set (D := {z | z ∈ D}) (E := edgePreimage φ (G.neighborSet p₁))
      ⟨z, hzD, hzq⟩ ((SimpleGraph.mem_edgeSet _).mp hxy) hx hy hxD ⟨hxy, hpxy⟩
  obtain ⟨D₁, D₂, hcyc, hDsub, hEsub⟩ :=
    TrackCycle.of_track hD hqe hDq hwD (hTq w (List.mem_of_mem_head? hT.head?_eq))
  have hends := h.edges_of_disjoint (hA₁.mono_right
    (by rw [edgeImage_union]; exact Set.subset_union_right))
  refine
    have ⟨d, hd, hstar⟩ := (hcyc.withPath_of_track hT (hT.two_le_length_iff.mpr hwc) ?_
      h.isPathFrom h.notMem ?_ ?_ ?_ ?_).exists_star h.isBerge h.isBipartite hp₂
    ⟨d, hd, h.adj_iff_mem_vertexStar hq hd hstar⟩
  · rintro z hz (hz₁ | hz₂ | hz₃)
    · exact hTD z hz (hDsub z (Or.inl hz₁))
    · exact hTD z hz (hDsub z (Or.inr hz₂))
    · exact (hTq z hz hz₃).elim
  · intro e he heT
    refine ⟨fun hadj => (hTE e heT).mp ⟨he, hadj⟩, fun hc => ?_⟩
    obtain ⟨_, hadj⟩ := (hTE e heT).mpr hc
    exact hadj
  · intro x hx hx₁ e he heT hadj
    rcases hends x hx _ (φ ⟨e, he⟩).property hadj with hh | hh
    · exact hx₁ hh.1
    · have heq := (apply_mem_edgeImage_iff he).mp hh.2
      obtain ⟨z, hz, -⟩ := exists_mem_ne_of_mem_edgeSet he w
      exact hTq z (ends_mem_of_mem_trackEdges heT hz) (ends_mem_of_mem_trackEdges heq hz)
  · intro x hx hx₂ e he heC hadj
    rcases hends x hx _ (φ ⟨e, he⟩).property hadj with hh | hh
    · exact Set.disjoint_left.mp hA₁ hh.2 ((apply_mem_edgeImage_iff he).mpr (hEsub ▸ heC))
    · exact hx₂ hh.1
  · intro e he heD hadj
    exact Set.disjoint_left.mp hDe (hEsub ▸ heD) (h.mem_of_last_adj he hadj)

end LastEnd

/-- In the setting of `SplitAttachmentPath` for the sets `A₁` and `A₂`, suppose `A₁` and `A₂` are
disjoint, `p₁` sees exactly the clique at `c₁`, and `p₂` sees exactly the clique at `c₂`. If `c₁`
and `c₂` lie in no common branch, then `PathAttachmentOutcome` holds. -/
theorem outcome_of_two_stars {A₁ A₂ : Set V}
    (h : SplitAttachmentPath J φ P p₁ p₂ A₁ A₂) (hdisj : Disjoint A₁ A₂)
    {c₁ c₂ : W} (hbranch : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (h₁ : ∀ x ∈ K, (G.Adj p₁ x ↔ x ∈ vertexStar φ c₁))
    (h₂ : ∀ x ∈ K, (G.Adj p₂ x ↔ x ∈ vertexStar φ c₂)) :
    PathAttachmentOutcome φ P p₁ p₂ := by
  refine Or.inl ⟨c₁, c₂, hbranch, fun x hx => (h₁ x (vertexStar_subset hx)).mpr hx,
    fun x hx => (h₂ x (vertexStar_subset hx)).mpr hx, fun x hx y hy hadj => ?_⟩
  rcases h.edges_of_disjoint hdisj x hx y hy hadj with hh | hh
  · exact Or.inl ⟨hh.1, (h₁ y hy).mp (hh.1 ▸ hadj)⟩
  · exact Or.inr ⟨hh.1, (h₂ y hy).mp (hh.1 ▸ hadj)⟩

end SplitAttachmentPath

end PaperLib.PerfectGraph
