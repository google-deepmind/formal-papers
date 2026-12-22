/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AttachmentOutcomes
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranches.DistinctBranches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.BranchBetweenStars
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.HolesOfDifferentParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.NonadjacentStars
import Mathlib.Tactic.TypeStar

/-!
# Two branch-vertices

This file treats the case where the attachments of `F \ {p₂}` lie at a branch-vertex `c₁` and those
of `F \ {p₁}` lie at a branch-vertex `c₂`. The two vertices are either nonadjacent in `J` or
adjacent. In the adjacent case two subcases reduce to the branch-vertex and branch case, once with
the ends of the path exchanged, so the outcome holds for one of the two orientations of `P`.

## Main results

* `pathAttachmentOutcome_or_reverse_of_branch_vertices`: the case of two branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ : Fin n}

/-- Two holes of different parity contradict Bergeness. -/
private theorem no_parity_pair (hG : IsBerge G)
    (hCD : ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧ C.length % 2 ≠ D.length % 2) :
    False := by
  obtain ⟨C, D, hC, hD, hne⟩ := hCD
  obtain ⟨u, hu⟩ := hG.even_of_isHoleList hC
  obtain ⟨v, hv⟩ := hG.even_of_isHoleList hD
  omega

variable (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)

include h

private theorem nonadjacent
    (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  classical
  have hdisj : Disjoint (N c₁) (N c₂) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hnb ⟨[c₁, c₂], StarStarContext.isBranch_pair h (StarStarContext.adj_of_mem_star_inter h
        ⟨hx₁, hx₂⟩), by simp, by simp⟩
  have key : ¬ ((∃ x ∈ N c₁, ¬ G.Adj p₁ x) ∨ (∃ x ∈ N c₂, ¬ G.Adj p₂ x)) := fun hB =>
    no_parity_pair (StarStarContext.berge h) (holes_of_no_branch_between_stars h hnb hB)
  push Not at key
  refine Or.inl ⟨c₁, c₂, hnb, key.1, key.2, ?_⟩
  intro x hx y hy ha
  by_cases hx₁ : x = p₁
  · exact Or.inl ⟨hx₁, StarStarContext.first_adj_mem h hy (hx₁ ▸ ha)⟩
  by_cases hx₂ : x = p₂
  · exact Or.inr ⟨hx₂, StarStarContext.last_adj_mem h hy (hx₂ ▸ ha)⟩
  · have hm := StarStarContext.mid_adj_mem h hx hx₁ hx₂ hy ha
    exact absurd hm.2 (Set.disjoint_left.mp hdisj hm.1)

omit h in
/-- The case of `adjacent` where `p₁` sees no vertex of `N c₁` other than `r₁`. The attachments of
the reversed path without `p₁` are edges at `c₂`, and its other attachments are edges of `q`, since
they all equal `r₁`. So the reversed path has the branch-vertex outcome. -/
private theorem outcome_reverse_of_not_adj_first_end {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c₁ c₂ : Fin n} (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)
    {q : List (Fin n)} (hq : IsBranch H q) {R : List V} {r₁ : V}
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q)) (hinter₁ : ∀ x ∈ N c₁ ∩ N c₂, x = r₁)
    (hr₁R : r₁ ∈ {x : V | x ∈ R}) (hA₁ : ¬∃ x ∈ N c₁ \ {r₁}, G.Adj p₁ x) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ ∨
      PathAttachmentOutcome G n H K φ N P.reverse p₂ p₁ := by
  -- to the reversed path
  push Not at hA₁
  have hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (φ ⟨e, he⟩ : V) ∈ attachments G (F \ {p₁}) K} ⊆ H.incidenceSet c₂ := by
    rintro e ⟨he, hatt⟩
    apply (image_mem_iff (φ := φ) he).mp
    rw [← StarStarContext.star_eq h c₂]
    exact h.last hatt
  have hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (φ ⟨e, he⟩ : V) ∈ attachments G (F \ {p₂}) K} ⊆ trackEdges q := by
    rintro e ⟨he, hatt⟩
    have hmem : (φ ⟨e, he⟩ : V) = r₁ := by
      obtain ⟨hxK, z, ⟨hzF, hz₂⟩, hza⟩ := hatt
      by_cases hz₁ : z = p₁
      · by_contra hne
        exact hA₁ _ ⟨h.first ⟨hxK, z, ⟨hzF, hz₂⟩, hza⟩, hne⟩ (hz₁ ▸ hza.symm)
      · exact hinter₁ _ (StarStarContext.mid_adj_mem h (StarStarContext.mem_path h hzF) hz₁ hz₂
          hxK hza.symm)
    apply (image_mem_iff (φ := φ) he).mp
    rw [hmem, ← hRset]
    exact hr₁R
  exact Or.inr (pathAttachmentOutcome_of_branch_vertex_branch_attachments
      (IsNonlocalAttachmentPath.reverse h.ready)
    h.star₂ hq hX₁ hX₂)

private theorem adjacent {q : List (Fin n)}
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hq2 : 2 ≤ q.length) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ ∨
      PathAttachmentOutcome G n H K φ N P.reverse p₂ p₁ := by
  classical
  obtain ⟨R, r₁, r₂, hR, hRset, hi₁, hi₂⟩ :=
    exists_rung_meeting_stars_once (N := N) h.ready.star_eq hfrom hq2
  have hinterR : N c₁ ∩ N c₂ ⊆ {x : V | x ∈ R} := by
    rw [hRset]
    exact stars_inter_subset_rung h hq hfrom hq2
  have hinter₁ : ∀ x ∈ N c₁ ∩ N c₂, x = r₁ := by
    intro x hx
    have : x ∈ N c₁ ∩ {y : V | y ∈ R} := ⟨hx.1, hinterR hx⟩
    rw [hi₁] at this
    exact this
  have hinter₂ : ∀ x ∈ N c₁ ∩ N c₂, x = r₂ := by
    intro x hx
    have : x ∈ N c₂ ∩ {y : V | y ∈ R} := ⟨hx.2, hinterR hx⟩
    rw [hi₂] at this
    exact this
  have hr₁R : r₁ ∈ {x : V | x ∈ R} := by
    have : r₁ ∈ N c₁ ∩ {y : V | y ∈ R} := by rw [hi₁]; rfl
    exact this.2
  have hr₂R : r₂ ∈ {x : V | x ∈ R} := by
    have : r₂ ∈ N c₂ ∩ {y : V | y ∈ R} := by rw [hi₂]; rfl
    exact this.2
  -- the two exits from the star--branch case
  by_cases hA₁ : ∃ x ∈ N c₁ \ {r₁}, G.Adj p₁ x
  · by_cases hA₂ : ∃ x ∈ N c₂ \ {r₂}, G.Adj p₂ x
    · by_cases hB : (∃ x ∈ N c₁ \ {r₁}, ¬ G.Adj p₁ x) ∨ (∃ x ∈ N c₂ \ {r₂}, ¬ G.Adj p₂ x)
      · exact absurd (holes_of_adjacent_stars h hq hfrom hq2 hR hRset hi₁ hi₂
          hA₁ hA₂ hB) (fun hh => no_parity_pair (StarStarContext.berge h) hh)
      · push Not at hB
        obtain ⟨hB₁, hB₂⟩ := hB
        have hpar := even_path_iff_even_rung_of_stars_complete h hq hfrom hq2 hR
          hRset hi₁ hi₂ hA₁ hA₂ hB₁ hB₂
        refine Or.inl (Or.inr ⟨c₁, c₂, q, R, r₁, r₂, h.star₁, h.star₂, hq, hfrom, hR.1,
          hRset, hi₁, hi₂, ?_⟩)
        by_cases hrr : r₁ = r₂
        · -- alternative 2(d): the branch is a single vertex of `L(H)`
          have hlen : pathLength R = 0 := by
            by_contra hlen
            exact (isPathFrom_ends_ne hR (by omega)) hrr
          refine Or.inr (Or.inr (Or.inr ⟨hrr, hB₁, hB₂, ?_, ?_⟩))
          · intro x hx y hy hyr ha
            by_cases hx₁ : x = p₁
            · exact Or.inl ⟨hx₁, StarStarContext.first_adj_mem h hy (hx₁ ▸ ha), hyr⟩
            by_cases hx₂ : x = p₂
            · exact Or.inr ⟨hx₂, StarStarContext.last_adj_mem h hy (hx₂ ▸ ha),
                fun hcon => hyr (hcon.trans hrr.symm)⟩
            · exact absurd (hinter₁ y (StarStarContext.mid_adj_mem h hx hx₁ hx₂ hy ha)) hyr
          · rw [hpar, hlen]
            simp
        · -- alternative 2(b): the two stars are disjoint
          refine Or.inr (Or.inl ⟨hB₁, hB₂, ?_, hpar⟩)
          intro x hx y hy ha
          by_cases hx₁ : x = p₁
          · have hyN := StarStarContext.first_adj_mem h hy (hx₁ ▸ ha)
            by_cases hyr : y = r₁
            · exact Or.inr (Or.inr (Or.inl ⟨hx₁, hyr⟩))
            · exact Or.inl ⟨hx₁, hyN, hyr⟩
          by_cases hx₂ : x = p₂
          · have hyN := StarStarContext.last_adj_mem h hy (hx₂ ▸ ha)
            by_cases hyr : y = r₂
            · exact Or.inr (Or.inr (Or.inr ⟨hx₂, hyr⟩))
            · exact Or.inr (Or.inl ⟨hx₂, hyN, hyr⟩)
          · have hm := StarStarContext.mid_adj_mem h hx hx₁ hx₂ hy ha
            exact absurd ((hinter₁ y hm).symm.trans (hinter₂ y hm)) hrr
    · push Not at hA₂
      have hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (φ ⟨e, he⟩ : V) ∈ attachments G (F \ {p₂}) K} ⊆ H.incidenceSet c₁ := by
        rintro e ⟨he, hatt⟩
        apply (image_mem_iff (φ := φ) he).mp
        rw [← StarStarContext.star_eq h c₁]
        exact h.first hatt
      have hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (φ ⟨e, he⟩ : V) ∈ attachments G (F \ {p₁}) K} ⊆ trackEdges q := by
        rintro e ⟨he, hatt⟩
        have hmem : (φ ⟨e, he⟩ : V) = r₂ := by
          obtain ⟨hxK, z, ⟨hzF, hz₁⟩, hza⟩ := hatt
          by_cases hz₂ : z = p₂
          · by_contra hne
            exact hA₂ _ ⟨h.last ⟨hxK, z, ⟨hzF, hz₁⟩, hza⟩, hne⟩ (hz₂ ▸ hza.symm)
          · exact hinter₂ _ (StarStarContext.mid_adj_mem h (StarStarContext.mem_path h hzF) hz₁ hz₂
              hxK hza.symm)
        apply (image_mem_iff (φ := φ) he).mp
        rw [hmem, ← hRset]
        exact hr₂R
      exact Or.inl (pathAttachmentOutcome_of_branch_vertex_branch_attachments h.ready h.star₁ hq
          hX₁ hX₂)
  · exact outcome_reverse_of_not_adj_first_end h hq hRset hinter₁ hr₁R hA₁

omit h in
/-- If the attachments of `F \ {p₂}` lie at the branch-vertex `c₁` and those of `F \ {p₁}` lie at
the branch-vertex `c₂`, then `PathAttachmentOutcome` holds for `P` or for `P` reversed. -/
theorem pathAttachmentOutcome_or_reverse_of_branch_vertices
    (hready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    (hc₁ : c₁ ∈ branchVertices H) (hc₂ : c₂ ∈ branchVertices H)
    (hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₂}) K} ⊆ H.incidenceSet c₁)
    (hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₁}) K} ⊆ H.incidenceSet c₂) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ ∨
      PathAttachmentOutcome G n H K φ N P.reverse p₂ p₁ := by
  classical
  have hfirst : attachments G (F \ {p₂}) K ⊆ N c₁ := by
    rw [hready.star_eq c₁]
    exact attachments_subset_image hX₁
  have hlast : attachments G (F \ {p₁}) K ⊆ N c₂ := by
    rw [hready.star_eq c₂]
    exact attachments_subset_image hX₂
  have h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂ := ⟨hready, hc₁, hc₂, hfirst, hlast⟩
  by_cases hbr : ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q
  · obtain ⟨q, hq, hq₁, hq₂⟩ := hbr
    obtain ⟨Q, hQ, hQfrom, -⟩ := orient_branch h hq hq₁ hq₂
    have hQ2 : 2 ≤ Q.length := by
      have h0 : 0 < Q.length := List.length_pos_of_ne_nil hQfrom.1.1
      by_contra hcon
      have hone : Q.length = 1 := by omega
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hone
      subst hz
      have e₁ : z = c₁ := by simpa using hQfrom.2.1
      have e₂ : z = c₂ := by simpa using hQfrom.2.2
      exact StarStarContext.stars_ne h (e₁ ▸ e₂ ▸ rfl)
    exact adjacent h hQ hQfrom hQ2
  · exact Or.inl (nonadjacent h hbr)

end PaperLib.PerfectGraph
