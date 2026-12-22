/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# The branch between the two cliques

When `c₁` and `c₂` lie on a common branch, this file orients the branch from `c₁` to `c₂` and gives
its rung `R` with ends `r₁` and `r₂`. It also shows that the two cliques can only meet on the rung.

## Main results

* `orient_branch`: the branch can be read from `c₁` to `c₂`
* `stars_inter_subset_rung`: the two cliques meet only on the rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ : Fin n}

/-- The rung of a track from `a` to `b` is an induced path, and it meets the clique at `a` only in
its first vertex and the clique at `b` only in its last vertex. -/
theorem exists_rung_meeting_stars_once
    (hstar : ∀ d : Fin n, N d = edgeImage φ (H.incidenceSet d))
    {Q : List (Fin n)} {a b : Fin n}
    (hfrom : IsTrackFrom H Q a b) (h2 : 2 ≤ Q.length) :
    ∃ (R : List V) (r s : V), IsPathFrom G R r s ∧
      {x : V | x ∈ R} = edgeImage φ (trackEdges Q) ∧
      N a ∩ {x : V | x ∈ R} = {r} ∧ N b ∩ {x : V | x ∈ R} = {s} := by
  classical
  let r := firstRungVertex φ Q hfrom.isTrackList h2
  let s := lastRungVertex φ Q hfrom.isTrackList h2
  have hRset : {x : V | x ∈ trackRung φ Q hfrom.isTrackList} = edgeImage φ (trackEdges Q) :=
    Set.ext (fun _ => mem_trackRung_iff φ hfrom.isTrackList)
  refine ⟨trackRung φ Q hfrom.isTrackList, r, s, trackRung_isPathFrom_ends φ hfrom h2,
    hRset, ?_, ?_⟩
  · rw [hstar a, hRset]
    ext x
    constructor
    · rintro ⟨⟨e, he, hea, rfl⟩, heR⟩
      have heQ := (image_mem_iff he).mp heR
      exact congrArg (fun e : H.edgeSet => (φ e : V))
        (Subtype.ext (edge_eq_firstTrackEdge hfrom h2 heQ hea.2))
    · rintro rfl
      exact ⟨⟨_, firstTrackEdge_mem hfrom.isTrackList h2,
        ⟨firstTrackEdge_mem hfrom.isTrackList h2, firstTrackEdge_contains hfrom h2⟩, rfl⟩,
        ⟨_, firstTrackEdge_mem hfrom.isTrackList h2, firstTrackEdge_mem_trackEdges h2, rfl⟩⟩
  · rw [hstar b, hRset]
    ext x
    constructor
    · rintro ⟨⟨e, he, heb, rfl⟩, heR⟩
      have heQ := (image_mem_iff he).mp heR
      exact congrArg (fun e : H.edgeSet => (φ e : V))
        (Subtype.ext (edge_eq_lastTrackEdge hfrom h2 heQ heb.2))
    · rintro rfl
      exact ⟨⟨_, lastTrackEdge_mem hfrom.isTrackList h2,
        ⟨lastTrackEdge_mem hfrom.isTrackList h2, lastTrackEdge_contains hfrom h2⟩, rfl⟩,
        ⟨_, lastTrackEdge_mem hfrom.isTrackList h2, lastTrackEdge_mem_trackEdges h2, rfl⟩⟩

variable (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)

include h

/-- A branch containing both star vertices can be oriented from `c₁` to `c₂`. -/
theorem orient_branch {q : List (Fin n)} (hq : IsBranch H q) (h₁ : c₁ ∈ q) (h₂ : c₂ ∈ q) :
    ∃ Q, IsBranch H Q ∧ IsTrackFrom H Q c₁ c₂ ∧ trackEdges Q = trackEdges q := by
  have hne := StarStarContext.stars_ne h
  have hq2 : 2 ≤ q.length := by
    have hpos : 0 < q.length := List.length_pos_of_mem h₁
    by_contra hcon
    have : q.length = 1 := by omega
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp this
    simp only [List.mem_singleton] at h₁ h₂
    exact hne (h₁.trans h₂.symm)
  have hfrom := branch_from_ends hq hq2
  have hint₁ : c₁ ∉ interior q := fun hi => hq.2.1 c₁ hi h.star₁
  have hint₂ : c₂ ∉ interior q := fun hi => hq.2.1 c₂ hi h.star₂
  rcases mem_ends_of_mem hfrom.2.1 hfrom.2.2 h₁ hint₁ with he₁ | he₁
  · refine ⟨q, hq, ?_, rfl⟩
    rcases mem_ends_of_mem hfrom.2.1 hfrom.2.2 h₂ hint₂ with he₂ | he₂
    · exact absurd (he₁.trans he₂.symm) hne
    · rw [he₁, he₂]; exact hfrom
  · refine ⟨q.reverse, IsBranch.reverse hq, ?_,
      trackEdges_reverse q⟩
    rcases mem_ends_of_mem hfrom.2.1 hfrom.2.2 h₂ hint₂ with he₂ | he₂
    · refine ⟨(IsBranch.reverse hq).1, ?_, ?_⟩
      · rw [List.head?_reverse, he₁]; exact hfrom.2.2
      · rw [List.getLast?_reverse, he₂]; exact hfrom.2.1
    · exact absurd (he₁.trans he₂.symm) hne

/-- The two stars can only meet on the branch joining them. -/
theorem stars_inter_subset_rung {q : List (Fin n)} (hq : IsBranch H q)
    (hfrom : IsTrackFrom H q c₁ c₂) (hq2 : 2 ≤ q.length) :
    N c₁ ∩ N c₂ ⊆ edgeImage φ (trackEdges q) := by
  intro x hx
  obtain ⟨he, rfl⟩ := StarStarContext.eq_edge_of_mem_star_inter h hx
  have hadj : H.Adj c₁ c₂ := (SimpleGraph.mem_edgeSet _).mp he
  have hpair : IsBranch H [c₁, c₂] := StarStarContext.isBranch_pair h hadj
  have hpairFrom : IsTrackFrom H [c₁, c₂] c₁ c₂ := ⟨hpair.1, rfl, rfl⟩
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := h.ready.isSubdivision
  have hdeg := three_le_degree_of_three_connected J h.ready.isKConnected
  have hEq : trackEdges q = trackEdges [c₁, c₂] :=
    trackEdges_eq_of_same_ends hι htrack hlen hrev hdisj hnew hcover
      hedges hdeg hq hq2 hfrom hpair (by simp) hpairFrom h.star₁ h.star₂ (Or.inl ⟨rfl, rfl⟩)
  refine ⟨s(c₁, c₂), he, ?_, rfl⟩
  rw [hEq]
  exact ⟨0, by simp, rfl⟩

end PaperLib.PerfectGraph
