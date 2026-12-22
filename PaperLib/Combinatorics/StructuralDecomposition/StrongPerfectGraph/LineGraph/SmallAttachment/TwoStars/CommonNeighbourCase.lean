/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CommonNeighbourData
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.CommonEndLocal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.BranchBetweenStars
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CommonNeighbourHoles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CompletionsFromTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Two cliques joined by a branch, with a common neighbour

This file treats the case where `c₁` and `c₂` are joined by a branch, and the two attachment sets
are single vertices given by edges `c₁w` and `c₂w` for a common neighbour `w`. Since the attachments
are not local, the rung end `r₁` is an attachment. Then a path from the clique at `w` to `r₁` can be
closed into two holes of different parity, which is impossible in a Berge graph.

## Main results

* `holes_of_common_neighbour`: two holes of different parity in this case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ w : Fin n}
  {q : List (Fin n)} {R : List V} {r₁ r₂ : V}

section CovLemmas

variable (hc : CommonNeighbourCase G m J n H K φ N F P p₁ p₂ c₁ c₂ w q R r₁ r₂)

include hc

private theorem cov_swap :
    CommonNeighbourCase G m J n H K φ N F P.reverse p₂ p₁ c₂ c₁ w q.reverse R.reverse r₂ r₁ := by
  have hrev : {x : V | x ∈ R.reverse} = {x : V | x ∈ R} := by ext x; simp
  refine ⟨StarStarContext.reverse hc.ctx,
    IsBranch.reverse hc.branch, isTrackFrom_reverse hc.from',
    by simpa using hc.len2, isPathFrom_reverse hc.rung, ?_, ?_, ?_,
    hc.adjw₂, hc.adjw₁, ?_, ?_, hc.sing₂, hc.sing₁, hc.ne₂, hc.ne₁⟩
  · rw [trackEdges_reverse, hrev]
    exact hc.setOf_mem_R_eq
  · rw [hrev]; exact hc.int₂
  · rw [hrev]; exact hc.int₁
  · rw [trackEdges_reverse]; exact hc.off₂
  · rw [trackEdges_reverse]; exact hc.off₁

/-- Only the ends of the outside path can attach to an end of the rung, so the vertex of the rung
in `X` is a neighbour of `p₁` or of `pₙ`. -/
private theorem end_of_rung_attaches : G.Adj p₁ r₁ ∨ G.Adj p₂ r₂ := by
  classical
  have hnl := hc.ctx.ready.not_local
  have hnotsub : ¬ ({e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (φ ⟨e, he⟩ : V) ∈ attachments G F K} ⊆ H.incidenceSet w) := fun hsub =>
    hnl (localForLineGraph_of_subset_incidenceSet hc.ctx.ready.isKConnected
      hc.ctx.ready.isSubdivision hsub)
  rw [Set.not_subset] at hnotsub
  obtain ⟨e, ⟨he, hatt⟩, hnw⟩ := hnotsub
  have hwe : w ∉ e := fun hcon => hnw ⟨he, hcon⟩
  have hxw : (φ ⟨e, he⟩ : V) ∉ N w := fun hcon =>
    hwe ((mem_star_iff (StarStarContext.star_eq hc.ctx) he).mp hcon)
  obtain ⟨hxK, z, hzF, hxz⟩ := hatt
  by_cases hz₁ : z = p₁
  · subst hz₁
    by_cases hxr : (φ ⟨e, he⟩ : V) = r₁
    · exact Or.inl (hxr ▸ hxz.symm)
    · exfalso
      have hmem : (φ ⟨e, he⟩ : V) ∈ N c₁ \ {r₁} :=
        ⟨StarStarContext.first_adj_mem hc.ctx hxK hxz.symm, by simpa using hxr⟩
      have := hc.sing₁ _ hmem hxz.symm
      rw [this] at hxw
      exact hxw (CommonNeighbourCase.a₁_mem_star_w hc)
  by_cases hz₂ : z = p₂
  · subst hz₂
    by_cases hxr : (φ ⟨e, he⟩ : V) = r₂
    · exact Or.inr (hxr ▸ hxz.symm)
    · exfalso
      have hmem : (φ ⟨e, he⟩ : V) ∈ N c₂ \ {r₂} :=
        ⟨StarStarContext.last_adj_mem hc.ctx hxK hxz.symm, by simpa using hxr⟩
      have := hc.sing₂ _ hmem hxz.symm
      rw [this] at hxw
      exact hxw (CommonNeighbourCase.a₂_mem_star_w hc)
  · exfalso
    have hmem := StarStarContext.mid_adj_mem hc.ctx (StarStarContext.mem_path hc.ctx hzF) hz₁ hz₂
        hxK hxz.symm
    have hrung : (φ ⟨e, he⟩ : V) ∈ R := by
      have := stars_inter_subset_rung hc.ctx hc.branch hc.from' hc.len2 hmem
      exact (CommonNeighbourCase.mem_rung_iff hc _).mpr this
    have h₁ : (φ ⟨e, he⟩ : V) ∈ N c₁ ∩ {x : V | x ∈ R} := ⟨hmem.1, hrung⟩
    rw [hc.int₁] at h₁
    rw [h₁] at hmem
    exact CommonNeighbourCase.r₁_not_mem_star₂ hc hmem.2

end CovLemmas

/-- Suppose `c₁` and `c₂` are joined by a branch `q` with rung `R`, and the attachment sets meet the
cliques at `c₁` and `c₂` through a common neighbour `w`. Then `G` has two holes of different parity.
-/
theorem holes_of_common_neighbour (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hq2 : 2 ≤ q.length)
    (hR : IsPathFrom G R r₁ r₂)
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    (hi₁ : N c₁ ∩ {x : V | x ∈ R} = {r₁}) (hi₂ : N c₂ ∩ {x : V | x ∈ R} = {r₂})
    (hw₁ : H.Adj c₁ w) (hw₂ : H.Adj c₂ w)
    (hs₁ : s(c₁, w) ∉ trackEdges q) (hs₂ : s(c₂, w) ∉ trackEdges q)
    (hsing₁ : ∀ x ∈ N c₁ \ {r₁}, G.Adj p₁ x → x = (φ ⟨s(c₁, w), hw₁⟩ : V))
    (hsing₂ : ∀ x ∈ N c₂ \ {r₂}, G.Adj p₂ x → x = (φ ⟨s(c₂, w), hw₂⟩ : V))
    (hA₁ : ∃ x ∈ N c₁ \ {r₁}, G.Adj p₁ x) (hA₂ : ∃ x ∈ N c₂ \ {r₂}, G.Adj p₂ x)
    :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧ C.length % 2 ≠ D.length % 2 := by
  have hcov : CommonNeighbourCase G m J n H K φ N F P p₁ p₂ c₁ c₂ w q R r₁ r₂ :=
    ⟨h, hq, hfrom, hq2, hR, hRset, hi₁, hi₂, hw₁, hw₂, hs₁, hs₂, hsing₁, hsing₂, hA₁, hA₂⟩
  rcases end_of_rung_attaches hcov with hadj | hadj
  · exact CommonNeighbourCase.holes_of_adj_rung_end hcov hadj
  · exact CommonNeighbourCase.holes_of_adj_rung_end (cov_swap hcov) hadj

end PaperLib.PerfectGraph
