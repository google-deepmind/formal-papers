/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoBranches.DistinctBranches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoBranches.AdjacentNeighbourPairs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoBranches.TriangleLinks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoBranches.UniqueNeighbourOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.MeetingEdgesCommonEnd
import Mathlib.Tactic.TypeStar

/-!
# The neighbours of each end of the path

This file finishes the case where the two attachment sets lie in two branches. A unique neighbour at
a branch end is handled by the star cases. A unique neighbour inside the rung, or two nonadjacent
neighbours, would give a link onto a triangle, which is impossible in a Berge graph. So each end has
exactly two neighbours in the appearance, and they are adjacent.

## Main results

* `pathAttachmentOutcome_of_branches_of_star_cases`: the two-branch case, given the cases at a
  branch-vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
variable {H : SimpleGraph (Fin n)} {K : Set V}
variable {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
variable {F : Set V} {P : List V} {p₁ p₂ : V}

/-- After excluding interior attachments, the first attachment set is exactly the
neighborhood of the first end. -/
private theorem first_attachment_iff
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    (e : H.edgeSet) :
    e.1 ∈ edgeAttachments φ (F \ {p₂}) ↔ G.Adj p₁ (↑(φ e) : V) := by
  constructor
  · rintro ⟨_, hyK, x, hx, hyx⟩
    rcases adjacent_vertex_is_end h hq₁ hq₂ hX₁ hX₂ hx.1 hyK hyx.symm with hxp | hxp
    · exact hxp ▸ hyx.symm
    · exact (hx.2 hxp).elim
  · intro hpy
    have hpF : p₁ ∈ F := by
      rw [← h.vertexSet_eq]
      exact mem_of_head?_eq_some h.isPathFrom.head?_eq
    exact ⟨e.2, (φ e).2, p₁, ⟨hpF, IsNonlocalAttachmentPath.ends_ne h⟩, hpy.symm⟩

private theorem no_link_with_two_nonneighbors [Finite V] (hG : IsBerge G) {r a b c : V}
    (hlink : VertexCanBeLinkedOntoTriangle G r a b c)
    (ha : ¬ G.Adj r a) (hb : ¬ G.Adj r b) : False := by
  classical
  have := Fintype.ofFinite V
  rcases adj_two_of_linked_onto_triangle G hG r a b c hlink with h | h | h
  · exact ha h.1
  · exact ha h.1
  · exact hb h.1

/-- The first end cannot have a unique neighbour. A neighbour on an end edge is excluded by the
end-edge case, and an internal neighbour by the first triangle link. -/
private theorem not_unique_neighbor [Finite V]
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    (hstar : ∀ c ∈ branchVertices H,
      edgeAttachments φ (F \ {p₂}) ⊆ incidentEdges H c →
      PathAttachmentOutcome G n H K φ N P p₁ p₂)
    {r : V} (hrK : r ∈ K) (hpr : G.Adj p₁ r)
    (hunique : ∀ y ∈ K, G.Adj p₁ y → y = r) : False := by
  let e := φ.symm ⟨r, hrK⟩
  have her : (↑(φ e) : V) = r := congrArg Subtype.val (φ.apply_symm_apply ⟨r, hrK⟩)
  by_cases hend : ∃ c ∈ branchVertices H, c ∈ e.1
  · obtain ⟨c, hc, hce⟩ := hend
    have hinc : edgeAttachments φ (F \ {p₂}) ⊆ incidentEdges H c := by
      rintro d ⟨hd, hdatt⟩
      have hpd := (first_attachment_iff h hq₁ hq₂ hX₁ hX₂ ⟨d, hd⟩).mp ⟨hd, hdatt⟩
      have hde : d = e.1 := congrArg (fun e : H.edgeSet => e.1)
        (φ.injective (Subtype.ext ((hunique _ (φ ⟨d, hd⟩).2 hpd).trans her.symm)))
      exact ⟨hd, hde.symm ▸ hce⟩
    exact not_outcome_of_unique_neighbor h hunique (hstar c hc hinc)
  · have hint : ∀ c ∈ branchVertices H, c ∉ (φ.symm ⟨r, hrK⟩).1 := by
      intro c hc hce
      exact hend ⟨c, hc, hce⟩
    obtain ⟨a, b, c, hlink, ha, hb⟩ :=
      exists_link_of_first_end_interior_unique_neighbour h hq₁ hq₂ hX₁ hX₂ hrK hpr hunique hint
    exact no_link_with_two_nonneighbors h.1 hlink ha hb

private theorem neighbors_adjacent [Finite V]
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    {a b : V} (haK : a ∈ K) (hbK : b ∈ K)
    (hpa : G.Adj p₁ a) (hpb : G.Adj p₁ b) (hab : a ≠ b) : G.Adj a b := by
  by_contra hbad
  obtain ⟨x, y, z, hlink, hx, hy⟩ :=
    exists_link_of_first_end_nonadjacent_neighbours h hq₁ hq₂ hX₁ hX₂ haK hbK hpa hpb hab hbad
  exact no_link_with_two_nonneighbors h.1 hlink hx hy

/-- Pairwise adjacent neighbors inside one branch form a pair as soon as there
are two distinct neighbors. The common-edge endpoint form of König's argument
avoids introducing indices for the rung. -/
private theorem pair_of_adjacent_neighbors
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    (hclique : ∀ a ∈ K, ∀ b ∈ K, G.Adj p₁ a → G.Adj p₁ b → a ≠ b → G.Adj a b)
    {a b : V} (haK : a ∈ K) (hbK : b ∈ K)
    (hpa : G.Adj p₁ a) (hpb : G.Adj p₁ b) (hab : a ≠ b) :
    TwoAdjacentNeighbors G K p₁ := by
  let A := edgeAttachments φ (F \ {p₂})
  let e := φ.symm ⟨a, haK⟩
  let f := φ.symm ⟨b, hbK⟩
  have hea : (↑(φ e) : V) = a := congrArg Subtype.val (φ.apply_symm_apply ⟨a, haK⟩)
  have hfb : (↑(φ f) : V) = b := congrArg Subtype.val (φ.apply_symm_apply ⟨b, hbK⟩)
  have heA : e.1 ∈ A := (first_attachment_iff h hq₁ hq₂ hX₁ hX₂ e).mpr (hea.symm ▸ hpa)
  have hfA : f.1 ∈ A := (first_attachment_iff h hq₁ hq₂ hX₁ hX₂ f).mpr (hfb.symm ▸ hpb)
  have hAE : A ⊆ H.edgeSet := by rintro d ⟨hd, _⟩; exact hd
  have hmeet : ∀ d ∈ A, ∀ g ∈ A, ¬ DisjointEdges d g := by
    intro d hd g hg
    by_cases hdg : d = g
    · subst g
      induction d using Sym2.ind with
      | _ u v => exact fun hn => hn u ⟨by simp, by simp⟩
    · have hpd := (first_attachment_iff h hq₁ hq₂ hX₁ hX₂ ⟨d, hAE hd⟩).mp hd
      have hpg := (first_attachment_iff h hq₁ hq₂ hX₁ hX₂ ⟨g, hAE hg⟩).mp hg
      have hne : (↑(φ ⟨d, hAE hd⟩) : V) ≠ (↑(φ ⟨g, hAE hg⟩) : V) := by
        intro hv
        exact hdg (congrArg Subtype.val (φ.injective (Subtype.ext hv)))
      have hadj : H.lineGraph.Adj ⟨d, hAE hd⟩ ⟨g, hAE hg⟩ :=
        φ.map_rel_iff.mp (hclique _ (φ ⟨d, hAE hd⟩).2 _ (φ ⟨g, hAE hg⟩).2 hpd hpg hne)
      obtain ⟨_, c, hcd, hcg⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      exact fun hn => hn c ⟨hcd, hcg⟩
  obtain ⟨c, hc⟩ := exists_common_vertex h.isBipartite A hAE ⟨e.1, heA⟩ hmeet
  have hef : e.1 ≠ f.1 := by
    intro hef
    exact hab (hea.symm.trans ((congrArg (fun d : H.edgeSet => (↑(φ d) : V))
      (Subtype.ext hef)).trans hfb))
  have hint := internal_of_two_edges hq₁.1.2.1 (hX₁ heA) (hX₁ hfA) hef (hc _ heA) (hc _ hfA)
  have hstar : incidentEdges H c = {e.1, f.1} := by
    have hsub : ({e.1, f.1} : Set (Sym2 (Fin n))) ⊆ incidentEdges H c := by
      rintro d (rfl | rfl)
      · exact ⟨e.2, hc _ heA⟩
      · exact ⟨f.2, hc _ hfA⟩
    apply (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
    rw [incidentEdges_ncard, Set.ncard_pair hef]
    have hn := hq₁.2.1 c hint
    rw [mem_branchVertices_iff] at hn
    omega
  refine ⟨a, b, haK, hbK, hclique a haK b hbK hpa hpb hab, ?_⟩
  intro y hyK
  constructor
  · intro hpy
    let d := φ.symm ⟨y, hyK⟩
    have hdy : (↑(φ d) : V) = y := congrArg Subtype.val (φ.apply_symm_apply ⟨y, hyK⟩)
    have hdA : d.1 ∈ A := (first_attachment_iff h hq₁ hq₂ hX₁ hX₂ d).mpr (hdy.symm ▸ hpy)
    have hdstar : d.1 ∈ incidentEdges H c := ⟨d.2, hc _ hdA⟩
    rw [hstar] at hdstar
    rcases hdstar with hde | hdf
    · exact Or.inl (hdy.symm.trans ((congrArg (fun t : H.edgeSet => (↑(φ t) : V))
        (Subtype.ext hde)).trans hea))
    · exact Or.inr (hdy.symm.trans ((congrArg (fun t : H.edgeSet => (↑(φ t) : V))
        (Subtype.ext (show d.1 = f.1 from hdf))).trans hfb))
  · rintro (rfl | rfl)
    · exact hpa
    · exact hpb

/-- Applying the two contradictions leaves exactly two adjacent neighbors. -/
private theorem first_end_pair [Finite V]
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    (hstar : ∀ c ∈ branchVertices H,
      edgeAttachments φ (F \ {p₂}) ⊆ incidentEdges H c →
      PathAttachmentOutcome G n H K φ N P p₁ p₂) :
    TwoAdjacentNeighbors G K p₁ := by
  obtain ⟨a, haK, hpa⟩ := first_end_has_neighbor h hq₂ hX₂
  have hex : ∃ b ∈ K, G.Adj p₁ b ∧ b ≠ a := by
    by_contra hnone
    apply not_unique_neighbor h hq₁ hq₂ hX₁ hX₂ hstar haK hpa
    intro b hbK hpb
    by_contra hne
    exact hnone ⟨b, hbK, hpb, hne⟩
  obtain ⟨b, hbK, hpb, hba⟩ := hex
  apply pair_of_adjacent_neighbors h hq₁ hq₂ hX₁ hX₂ ?_ haK hbK hpa hpb hba.symm
  intro x hx y hy hpx hpy hxy
  exact neighbors_adjacent h hq₁ hq₂ hX₁ hX₂ hx hy hpx hpy hxy

/-- Suppose the attachments of `F \ {p₂}` lie in the branch `q₁` and those of `F \ {p₁}` lie in the
branch `q₂`. Suppose also that the result is known when the attachments of `F \ {p₂}`, or of `F \
{p₁}` with the path reversed, lie at a branch-vertex. Then `PathAttachmentOutcome` holds for `P`. -/
theorem pathAttachmentOutcome_of_branches_of_star_cases [Finite V]
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    (q₁ q₂ : List (Fin n)) (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    (hstar₁ : ∀ c ∈ branchVertices H,
      edgeAttachments φ (F \ {p₂}) ⊆ incidentEdges H c →
      PathAttachmentOutcome G n H K φ N P p₁ p₂)
    (hstar₂ : ∀ c ∈ branchVertices H,
      edgeAttachments φ (F \ {p₁}) ⊆ incidentEdges H c →
      PathAttachmentOutcome G n H K φ N P.reverse p₂ p₁) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  have hpair₁ := first_end_pair h hq₁ hq₂ hX₁ hX₂ hstar₁
  have hpair₂ := first_end_pair (IsNonlocalAttachmentPath.reverse h) hq₂ hq₁ hX₂ hX₁ hstar₂
  exact outcome_of_two_pairs h hq₁ hq₂ hX₁ hX₂ hpair₁ hpair₂

end PaperLib.PerfectGraph
