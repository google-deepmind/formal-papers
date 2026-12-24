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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.CommonEndLocal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CompletionsFromTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.DeletePairConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackThroughEdgeParts
import Mathlib.Tactic.TypeStar

/-!
# The case where no branch joins the two cliques

Suppose no branch contains both `c₁` and `c₂`. A track from `c₁` to `c₂` with end edges at
neighbours of `p₁` and `p₂` gives one path of the appearance. The theorem on tracks through
prescribed edge parts gives a second one, possibly after exchanging the two ends. Since `H` is
bipartite they have opposite parity, and both close into holes through `F`.

## Main results

* `holes_of_no_branch_between_stars`: two holes of different parity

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

variable (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)

include h

private theorem stars_disjoint (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    N c₁ ∩ N c₂ = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx₁ hx₂
  exact hnb ⟨[c₁, c₂], StarStarContext.isBranch_pair h (StarStarContext.adj_of_mem_star_inter h
      ⟨hx₁, hx₂⟩), by simp, by simp⟩

/-- If no branch contains both `c₁` and `c₂`, then no vertex of `H` lies on every edge of the parts
of the two stars seen by `p₁` and `p₂`. Otherwise these edges would be local. The attachments of `F`
lie among them, since the stars are disjoint, so the attachments would be local too. -/
private theorem not_cover_adjParts
    (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    ¬ ∃ w : Fin n, ∀ e ∈ adjPart G φ p₁ c₁ ∪ adjPart G φ p₂ c₂, w ∈ e := by
  have hAedge : ∀ e ∈ adjPart G φ p₁ c₁ ∪ adjPart G φ p₂ c₂, e ∈ H.edgeSet := by
    rintro e (⟨he, -, -⟩ | ⟨he, -, -⟩) <;> exact he
  have hdisjstars : N c₁ ∩ N c₂ = ∅ := stars_disjoint h hnb
  have hXsub : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (φ ⟨e, he⟩ : V) ∈ attachments G F K} ⊆ adjPart G φ p₁ c₁ ∪ adjPart G φ p₂ c₂ := by
    rintro e ⟨he, hxK, f, hfF, hadj⟩
    have hfP : f ∈ P := StarStarContext.mem_path h hfF
    by_cases hf₁ : f = p₁
    · exact Or.inl ⟨he, ((mem_star_iff (StarStarContext.star_eq h) he).mp
        (StarStarContext.first_adj_mem h hxK (hf₁ ▸ hadj.symm))), hf₁ ▸ hadj.symm⟩
    by_cases hf₂ : f = p₂
    · exact Or.inr ⟨he, ((mem_star_iff (StarStarContext.star_eq h) he).mp
        (StarStarContext.last_adj_mem h hxK (hf₂ ▸ hadj.symm))), hf₂ ▸ hadj.symm⟩
    · have := StarStarContext.mid_adj_mem h hfP hf₁ hf₂ hxK hadj.symm
      rw [hdisjstars] at this
      exact absurd this (Set.notMem_empty _)
  rintro ⟨w, hw⟩
  refine h.ready.not_local ?_
  have hloc : LocalForLineGraph H (adjPart G φ p₁ c₁ ∪ adjPart G φ p₂ c₂) :=
    localForLineGraph_of_subset_incidenceSet h.ready.isKConnected h.ready.isSubdivision
      (fun e he => ⟨hAedge e he, hw e he⟩)
  rcases hloc with ⟨v, hv, hsub⟩ | ⟨q, hq, hsub⟩
  · exact Or.inl ⟨v, hv, hXsub.trans hsub⟩
  · exact Or.inr ⟨q, hq, hXsub.trans hsub⟩

/-- The sets `A₁` and `A₂` are nonempty, so there is a track of `H` from `c₁` to `c₂` with first
edge in `A₁` and last edge in `A₂`. Since `A₁ ∪ A₂` is not local, no vertex `w` has
`A₁ ∪ A₂ ⊆ N_w`, so `exists_track_through_edge_parts` gives a second track with first edge in `A₁`,
second edge in `B₁` and last edge in `A₂`, possibly with `c₁` and `c₂` exchanged. Here `A₁` is the
set of vertices of `N_{c₁}` adjacent to `p₁`, `B₁ = N_{c₁} \ A₁`, and `A₂` is the set of vertices
of `N_{c₂}` adjacent to `p₂`. No edges have to be avoided, so the set of edges to avoid is
empty. -/
private theorem exists_tracks
    (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (hB : (∃ x ∈ N c₁, ¬ G.Adj p₁ x) ∨ (∃ x ∈ N c₂, ¬ G.Adj p₂ x)) :
    TracksFound G H K φ p₁ p₂ c₁ c₂ ∅ ∨ TracksFound G H K φ p₂ p₁ c₂ c₁ ∅ := by
  classical
  have hc3 : CyclicallyThreeConnected H := ⟨m, J, h.ready.isKConnected, h.ready.isSubdivision⟩
  have hnadj : ¬ H.Adj c₁ c₂ := by
    intro hadj
    exact hnb ⟨[c₁, c₂], StarStarContext.isBranch_pair h hadj, by simp, by simp⟩
  have hconn : ConnectedSet H (({c₁, c₂} : Set (Fin n))ᶜ) :=
    connected_compl_pair_of_no_common_branch H hc3 c₁ c₂ hnb
  set A₁ := adjPart G φ p₁ c₁ with hA₁def
  set B₁ := nonAdjPart G φ p₁ c₁ with hB₁def
  set A₂ := adjPart G φ p₂ c₂ with hA₂def
  set B₂ := nonAdjPart G φ p₂ c₂ with hB₂def
  -- `A₁` and `A₂` are nonempty: each end of the outside path sees the star of its own vertex.
  obtain ⟨x₁, hx₁, hx₁adj⟩ := StarStarContext.first_outside h
  obtain ⟨e₁, he₁, he₁A, -⟩ := exists_adjPart_edge (StarStarContext.star_eq h) hx₁.1 hx₁adj
  obtain ⟨x₂, hx₂, hx₂adj⟩ := StarStarContext.last_outside h
  obtain ⟨e₂, he₂, he₂A, -⟩ := exists_adjPart_edge (StarStarContext.star_eq h) hx₂.1 hx₂adj
  have hAne₁ : A₁.Nonempty := ⟨e₁, he₁A⟩
  have hAne₂ : A₂.Nonempty := ⟨e₂, he₂A⟩
  -- at least one of `B₁`, `B₂` is nonempty
  have hBne : B₁.Nonempty ∨ B₂.Nonempty := by
    rcases hB with ⟨y, hy, hny⟩ | ⟨y, hy, hny⟩
    · obtain ⟨f, hf, hfB, -⟩ := exists_nonAdjPart_edge (StarStarContext.star_eq h) hy hny
      exact Or.inl ⟨f, hfB⟩
    · obtain ⟨f, hf, hfB, -⟩ := exists_nonAdjPart_edge (StarStarContext.star_eq h) hy hny
      exact Or.inr ⟨f, hfB⟩
  -- every edge of `A₁ ∪ A₂` is an edge of `H`, so deleting its ends leaves `H` connected
  have hAedge : ∀ e ∈ A₁ ∪ A₂, e ∈ H.edgeSet := by
    rintro e (⟨he, -, -⟩ | ⟨he, -, -⟩) <;> exact he
  have hAconn : ∀ e ∈ A₁ ∪ A₂, ∀ u v : Fin n, e = s(u, v) →
      ConnectedSet H (({u, v} : Set (Fin n))ᶜ) := by
    intro e he u v huv
    exact connectedSet_compl_ends_of_mem_edgeSet H hc3 e (hAedge e he) u v huv
  have hnocover : ¬ ∃ w : Fin n, ∀ e ∈ A₁ ∪ A₂, w ∈ e := not_cover_adjParts h hnb
  -- the track of `H` from `c₁` to `c₂` with end-edges in `A₁` and `A₂`
  obtain ⟨a, haE, hea⟩ := exists_endpoint_of_mem (adjPart_union_nonAdjPart p₁ c₁) he₁A
  obtain ⟨b, hbE, heb⟩ := exists_endpoint_of_mem (adjPart_union_nonAdjPart p₂ c₂) he₂A
  have hca : H.Adj c₁ a := adj_of_mem_endpoints (adjPart_union_nonAdjPart p₁ c₁) haE
  have hcb : H.Adj c₂ b := adj_of_mem_endpoints (adjPart_union_nonAdjPart p₂ c₂) hbE
  have haS : a ∈ (({c₁, c₂} : Set (Fin n))ᶜ) := by
    rintro (h' | h')
    · exact hca.ne' h'
    · exact hnadj (h' ▸ hca)
  have hbS : b ∈ (({c₁, c₂} : Set (Fin n))ᶜ) := by
    rintro (h' | h')
    · exact hnadj (h' ▸ hcb).symm
    · exact hcb.ne' h'
  have hc₁S : c₁ ∉ (({c₁, c₂} : Set (Fin n))ᶜ) := by simp
  have hc₂S : c₂ ∉ (({c₁, c₂} : Set (Fin n))ᶜ) := by simp
  obtain ⟨Q, hQ2, hQ, hQfirst, hQlast, -⟩ :=
    exists_track_hung hconn (StarStarContext.stars_ne h) hca hcb.symm haS hbS hc₁S hc₂S
  obtain ⟨Q', hQ'2, hQ', hQ'first, hQ'last, -⟩ :=
    exists_track_hung hconn (StarStarContext.stars_ne h).symm hcb hca.symm hbS haS hc₂S hc₁S
  have hQadj₁ : G.Adj p₁ (firstRungVertex φ Q hQ.1 hQ2) := by
    have : firstTrackEdge Q hQ2 ∈ A₁ := by rw [hQfirst, ← hea]; exact he₁A
    exact this.choose_spec.2
  have hQadj₂ : G.Adj p₂ (lastRungVertex φ Q hQ.1 hQ2) := by
    have : lastTrackEdge Q hQ2 ∈ A₂ := by
      rw [hQlast, Sym2.eq_swap, ← heb]; exact he₂A
    exact this.choose_spec.2
  have hQ'adj₂ : G.Adj p₂ (firstRungVertex φ Q' hQ'.1 hQ'2) := by
    have : firstTrackEdge Q' hQ'2 ∈ A₂ := by rw [hQ'first, ← heb]; exact he₂A
    exact this.choose_spec.2
  have hQ'adj₁ : G.Adj p₁ (lastRungVertex φ Q' hQ'.1 hQ'2) := by
    have : lastTrackEdge Q' hQ'2 ∈ A₁ := by
      rw [hQ'last, Sym2.eq_swap, ← hea]; exact he₁A
    exact this.choose_spec.2
  rcases exists_track_through_edge_parts H c₁ c₂ hnadj hconn A₁ B₁ A₂ B₂
      (adjPart_union_nonAdjPart p₁ c₁) (disjoint_adjPart_nonAdjPart p₁ c₁)
          (adjPart_union_nonAdjPart p₂ c₂) (disjoint_adjPart_nonAdjPart p₂ c₂)
      hAne₁ hAne₂ hBne hAconn hnocover with
    ⟨t, ht3, htrack, htA, htB, htlast, htA'⟩ | ⟨t, ht3, htrack, htA, htB, htlast, htA'⟩
  · refine Or.inl ⟨Q, t, t[0]'(by omega), hQ2, ht3, hQ, ⟨htrack, ?_, htlast⟩, ?_, ?_, ?_,
      hQadj₁, hQadj₂, ?_, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    · exact second_vertex_eq htrack ht3 (mem_incident_of_adjPart htA)
        (mem_incident_of_nonAdjPart htB)
    · intro e _; exact Set.notMem_empty e
    · intro e _; exact Set.notMem_empty e
    · exact htA.choose_spec.2
    · exact fun hcon => htB.choose_spec.2 hcon
    · exact htA'.choose_spec.2
  · refine Or.inr ⟨Q', t, t[0]'(by omega), hQ'2, ht3, hQ', ⟨htrack, ?_, htlast⟩, ?_, ?_, ?_,
      hQ'adj₂, hQ'adj₁, ?_, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    · exact second_vertex_eq htrack ht3 (mem_incident_of_adjPart htA)
        (mem_incident_of_nonAdjPart htB)
    · intro e _; exact Set.notMem_empty e
    · intro e _; exact Set.notMem_empty e
    · exact htA.choose_spec.2
    · exact fun hcon => htB.choose_spec.2 hcon
    · exact htA'.choose_spec.2

/-- If no branch contains both `c₁` and `c₂`, and some vertex of one clique is not adjacent to the
corresponding end of `P`, then `G` has two holes of different parity. -/
theorem holes_of_no_branch_between_stars
    (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (hB : (∃ x ∈ N c₁, ¬ G.Adj p₁ x) ∨ (∃ x ∈ N c₂, ¬ G.Adj p₂ x)) :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧ C.length % 2 ≠ D.length % 2 := by
  refine holes_of_tracks h ?_ (exists_tracks h hnb hB)
  rw [stars_disjoint h hnb]
  exact Set.empty_subset _

end PaperLib.PerfectGraph
