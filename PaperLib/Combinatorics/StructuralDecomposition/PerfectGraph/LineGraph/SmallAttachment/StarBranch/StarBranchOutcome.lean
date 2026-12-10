/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.ForbiddenConfigurations
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.RungCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# A branch-vertex and a branch

This file treats the case where the attachments of `F \ {p₂}` lie at a branch-vertex `c` and those
of `F \ {p₁}` lie in a branch `q`. When `c` is on `q`, a parity argument shows that `p₁` is complete
to the clique at `c` minus the rung. When `c` is off `q`, ruling out links onto triangles shows that
`p₂` sees an adjacent pair in the rung.

## Main results

* `pathAttachmentOutcome_of_branch_vertex_branch_attachments`: the branch-vertex and branch case
* `pathAttachmentOutcome_of_branch_vertex_on_branch`: the subcase where the branch-vertex is on the
  branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

private theorem no_bad_link [Finite V] (hG : IsBerge G) {v a b d : V}
    (hl : VertexCanBeLinkedOntoTriangle G v a b d)
    (hna : ¬ G.Adj v a) (hnb : ¬ G.Adj v b) : False := by
  classical
  have := Fintype.ofFinite V
  rcases adj_two_of_linked_onto_triangle G hG v a b d hl with hh | hh | hh
  · exact hna hh.1
  · exact hna hh.1
  · exact hnb hh.1

variable (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)

include h

/-- In the context `StarBranchContext`, if the branch-vertex `c` lies on the branch `q`, then
`PathAttachmentOutcome` holds. Parity forces `p₁` to be complete to the clique at `c` outside the
rung. -/
theorem pathAttachmentOutcome_of_branch_vertex_on_branch [Finite V] (hcq : c ∈ q) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  classical
  obtain ⟨b, Q, hQ, hfrom, hQeq, hb⟩ := orient_incident h hcq
  have hQ2 : 2 ≤ Q.length := by
    have he := firstTrackEdge_mem_trackEdges (branch_two_le_length h)
    rw [← hQeq] at he
    obtain ⟨i, hi, _⟩ := he
    omega
  obtain ⟨R, r, s, hR, hRset, hinter, hlastinter⟩ := rung_intersections h hfrom hQ2
  have hRq : {x : V | x ∈ R} = edgeImage φ (trackEdges q) := by
    rw [hRset, hQeq]
  have hrmem : r ∈ N c ∩ edgeImage φ (trackEdges q) := by
    rw [← hRq, hinter]
    exact Set.mem_singleton r
  have hcomplete : ∀ x ∈ N c \ {r}, G.Adj p₁ x := by
    by_contra hn
    push Not at hn
    obtain ⟨s₂, hs₂, hns₂⟩ := hn
    obtain ⟨s₁, hs₁, has₁⟩ := first_outside_branch h
    have hs₁r : s₁ ∈ N c \ {r} :=
      ⟨hs₁.1, fun hh => hs₁.2 (hh ▸ hrmem.2)⟩
    obtain ⟨C, D, hC, hD, hparity⟩ :=
      exists_holes_of_different_parity_of_branch_vertex_on_branch h hcq R r s hR hRq hinter s₁ s₂
          hs₁r hs₂ has₁ hns₂
    obtain ⟨u, hu⟩ := h.ready.1.even_of_isHoleList hC
    obtain ⟨v, hv⟩ := h.ready.1.even_of_isHoleList hD
    simp only [holeLength] at hu hv
    omega
  refine Or.inr ⟨c, b, Q, R, r, s, h.star, hb, hQ, hfrom, hR.1,
    hRset, hinter, hlastinter, Or.inl ⟨hcomplete, ?_, ?_⟩⟩
  · obtain ⟨x, hx, ha⟩ := last_outside_star h
    refine ⟨x, ⟨?_, ?_⟩, ha⟩
    · rw [hRq]; exact hx.1
    · exact fun hh => hx.2 (hh ▸ hrmem.1)
  · have hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r} := by
      rw [← hRq, hinter]
    simpa only [hRq] using edges_except_overlap h hoverlap

private theorem two_adjacent_neighbors [Finite V] (hcq : c ∉ q) :
    ∃ r s : V, r ∈ edgeImage φ (trackEdges q) ∧ s ∈ edgeImage φ (trackEdges q) ∧
      G.Adj r s ∧ ∀ x ∈ K, G.Adj p₂ x ↔ x = r ∨ x = s := by
  classical
  have hadj : ∀ r ∈ edgeImage φ (trackEdges q), ∀ s ∈ edgeImage φ (trackEdges q),
      r ≠ s → G.Adj p₂ r → G.Adj p₂ s → G.Adj r s := by
    intro r hr s hs hrs hpr hps
    by_contra hn
    obtain ⟨a, b, d, hl, hna, hnb⟩ :=
      exists_link_of_last_end_nonadjacent_neighbours h hcq r s hr hs hrs hn hpr hps
    exact no_bad_link h.ready.1 hl hna hnb
  obtain ⟨r, hr, hpr⟩ := last_outside_star h
  obtain ⟨s, hs, hps, hsr⟩ :
      ∃ s ∈ edgeImage φ (trackEdges q), G.Adj p₂ s ∧ s ≠ r := by
    by_contra hn
    have huniq : ∀ x ∈ edgeImage φ (trackEdges q), G.Adj p₂ x → x = r := by
      intro x hx hp
      by_contra hxr
      exact hn ⟨x, hx, hp, hxr⟩
    obtain ⟨a, b, d, hl, hna, hnb⟩ := exists_link_of_last_end_unique_neighbour h hcq r hr.1
        hpr huniq
    exact no_bad_link h.ready.1 hl hna hnb
  have hrs := hadj r hr.1 s hs hsr.symm hpr hps
  refine ⟨r, s, hr.1, hs, hrs, ?_⟩
  intro x hxK
  constructor
  · intro hpx
    by_cases hxr : x = r
    · exact Or.inl hxr
    by_cases hxs : x = s
    · exact Or.inr hxs
    have hxR := StarBranchContext.last_adj_mem h hxK hpx
    rcases no_outside_triangle h hxK hr.1 hs hrs with hn | hn
    · exact (hn (hadj x hxR r hr.1 hxr hpx hpr)).elim
    · exact (hn (hadj x hxR s hs hxs hpx hps)).elim
  · rintro (rfl | rfl)
    · exact hpr
    · exact hps

private theorem complete_star [Finite V] (hcq : c ∉ q) {r s : V}
    (hr : r ∈ edgeImage φ (trackEdges q)) (hs : s ∈ edgeImage φ (trackEdges q))
    (hrs : G.Adj r s) (hneighbors : ∀ x ∈ K, G.Adj p₂ x ↔ x = r ∨ x = s) :
    ∀ x ∈ N c, G.Adj p₁ x := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨b, hb, hnb⟩ := hn
  obtain ⟨a₀, ha₀, hpa₀⟩ := first_outside_branch h
  obtain ⟨a, ha, hpa, hl⟩ := exists_link_of_mixed_clique h hcq r s hr hs hrs hneighbors
    ⟨a₀, ha₀.1, hpa₀⟩ ⟨b, hb, hnb⟩
  have haK : a ∈ K := StarBranchContext.star_subset h c ha
  have hap : ¬ G.Adj a p₂ := by
    intro hap
    exact Set.disjoint_left.mp (star_disjoint_branch h hcq) ha (StarBranchContext.last_adj_mem h
        haK hap.symm)
  have harhs := no_outside_triangle h haK hr hs hrs
  rcases adj_two_of_linked_onto_triangle G h.ready.1 a p₂ r s hl with hh | hh | hh
  · exact hap hh.1
  · exact hap hh.1
  · rcases harhs with hh' | hh'
    · exact hh' hh.1
    · exact hh' hh.2

private theorem nonincident [Finite V] (hcq : c ∉ q) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  obtain ⟨r, s, hr, hs, hrs, hneighbors⟩ := two_adjacent_neighbors h hcq
  obtain ⟨d, hd, hNd⟩ := adjacent_pair_star h hr hs hrs
  refine Or.inl ⟨c, d, no_common_branch h hcq hd,
    complete_star h hcq hr hs hrs hneighbors, ?_, ?_⟩
  · intro x hx
    apply (hneighbors x (StarBranchContext.star_subset h d hx)).mpr
    rwa [hNd] at hx
  · intro x hx y hy ha
    rcases edges_of_disjoint h (star_disjoint_branch h hcq) x hx y hy ha with hh | hh
    · exact Or.inl hh
    · refine Or.inr ⟨hh.1, ?_⟩
      rw [hNd]
      exact (hneighbors y hy).mp (hh.1 ▸ ha)

omit h in
/-- If the attachments of `F \ {p₂}` lie at the branch-vertex `c` and those of `F \ {p₁}` lie in the
branch `q`, then `PathAttachmentOutcome` holds for `P`. -/
theorem pathAttachmentOutcome_of_branch_vertex_branch_attachments [Finite V]
    (hready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    (hc : c ∈ branchVertices H) (hq : IsBranch H q)
    (hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (φ ⟨e, he⟩ : V) ∈ attachments G (F \ {p₂}) K} ⊆ incidentEdges H c)
    (hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (φ ⟨e, he⟩ : V) ∈ attachments G (F \ {p₁}) K} ⊆ trackEdges q) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  classical
  have hfirst : attachments G (F \ {p₂}) K ⊆ N c := by
    rw [hready.star_eq c]
    exact attachments_subset_image hX₁
  have ctx : StarBranchContext G m J n H K φ N F P p₁ p₂ c q :=
    ⟨hready, hc, hq, hfirst, attachments_subset_image hX₂⟩
  by_cases hcq : c ∈ q
  · exact pathAttachmentOutcome_of_branch_vertex_on_branch ctx hcq
  · exact nonincident ctx hcq

end PaperLib.PerfectGraph
