/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.AvoidedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepTriangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Neighbours of a vertex on a step

Let `(A, C, B)` be a strip with a banister that ends in `b₀`, in a Berge graph with no nondegenerate
appearance of `K₄`. Let `v` be a vertex that is anticomplete to `B`, and let `P` be a path from `v`
to `b₀` that avoids the strip and the first vertex of the banister. Suppose the interior vertices of
`P` have no neighbours in the strip. This file shows that if `v` has a neighbour on a step, then `v`
is adjacent to both left ends of the step and to no other vertex of the step.

The banister and the step form a prism. If `v` had neighbours on only one of the two rungs, then the
part of `P` before the banister would have nonlocal attachments to this prism, and by the results on
prisms one of them would be a right end of the step. But no vertex of this part sees a vertex of
`B`. So `v` has a neighbour on each rung. If one of them is not a left end, then `v` can be linked
onto the triangle formed by `b₀` and the two right ends, so `v` sees a right end. This contradicts
that `v` is anticomplete to `B`.

## Main results

* `adj_left_ends_of_adj_step`: the neighbours on a step

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ P : List V}
  {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}

/-- Let `v` be anticomplete to `B`, with a path `P` to `b₀` as in statement 11.1. If `v` has a
neighbour on one rung of a step, then it has a neighbour on the other rung. Otherwise the part of
`P` before the banister is a connected set with a nonlocal set of attachments on the prism of the
banister and the step, and with no neighbour on `R₂`. Then `b₁` is one of its attachments, but
neither `v` nor any other vertex of `P` before the banister sees `b₁`. -/
private theorem exists_adj_second_rung (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hvB : VertexAnticomplete G v B) (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hn₁ : ∃ x ∈ R₁, G.Adj v x) :
    ∃ y ∈ R₂, G.Adj v y := by
  obtain ⟨x, hx, hvx⟩ := hn₁
  have hb₁B := hstep.rung₁.right_mem
  have hb₀R₀ := hban.last_mem
  have hvR₀ : v ∉ R₀ := fun hv => by
    rcases hban.isPathFrom.eq_or_eq_or_mem_interior hv with h | h | h
    exacts [hPavoid v hP.ends_mem.1 (Or.inr h), hvB b₁ hb₁B (h ▸ hban.isRightStar.complete b₁ hb₁B),
      hban.interior_anticomplete h (hstep.rung₁.mem_strip x hx) hvx]
  obtain ⟨F, z, hFconn, hvF, hF, hzP, hzR₀, f, hfF, hzf⟩ :=
    hP.exists_connected_prefix (Q := (· ∈ R₀)) hvR₀ hb₀R₀
  have hFanti : ∀ y ∈ F, y ≠ v → VertexAnticomplete G y (A ∪ B ∪ C) := fun y hy hyv w hw hyw =>
    hPint (hP.mem_interior_iff.mpr ⟨(hF y hy).1, hyv, fun h => (hF y hy).2 (h ▸ hb₀R₀)⟩) hw hyw
  have hFB : ∀ y ∈ F, ∀ b ∈ B, ¬ G.Adj y b := fun y hy b hb hyb => by
    by_cases hyv : y = v
    · exact hvB b hb (hyv ▸ hyb)
    · exact hFanti y hy hyv b (Or.inl (Or.inr hb)) hyb
  by_contra! hnone
  have hb₁F := (((hban.isPrism hstep).nontrivial_and_adj_iff_of_not_adj (m := 2) (i := 1)
    (j := 0) hG hK4 ?_ hFconn (fun _ y hy hmaj => ?_) ?_ (by decide) hx ⟨v, hvF, hvx⟩ hzR₀
    ⟨f, hfF, hzf.symm⟩ fun hxz => ?_).2 1 (by decide) b₁ hstep.rung₁.last_mem).mpr (Or.inr rfl)
  · obtain ⟨g, hg, hgb⟩ := hb₁F
    exact hFB g hg b₁ hb₁B hgb
  · refine fun y hy => hstep.notMem_prism (not_or.mpr ⟨(hF y hy).2, fun h => ?_⟩)
    exact hPavoid y (hF y hy).1 (Or.inl h)
  · exact (hmaj.adj_b (i := 1) (j := 2) (by decide)).elim (hFB y hy b₁ hb₁B)
      (hFB y hy b₂ hstep.rung₂.right_mem)
  · intro g hg y hy hgy
    by_cases hgv : g = v
    · exact hnone y hy (hgv ▸ hgy)
    · exact hFanti g hg hgv y (hstep.rung₂.mem_strip y hy) hgy
  · rcases ((hban.adj_rung_iff hstep.rung₁).symm x hx z hzR₀).mp hxz with h | h
    exacts [hPavoid z hzP (Or.inr h.2), hvB b₁ hb₁B (h.1 ▸ hvx)]

/-- Let `G` be Berge with no nondegenerate appearance of `K₄`, and let `a₀-R₀-b₀` be a banister. Let
`v` be anticomplete to `B`, and let `P` be a path from `v` to `b₀` that avoids the strip and `a₀`
and whose interior is anticomplete to the strip. If `v` has a neighbour on a step `a₁-R₁-b₁`,
`a₂-R₂-b₂`, then `v` is adjacent to `a₁` and `a₂`, and to no other vertex of `R₁ ∪ R₂`. A further
neighbour would link `v` onto the triangle `{b₀, b₁, b₂}`, so `v` would see `b₁` or `b₂`. -/
theorem adj_left_ends_of_adj_step (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hvB : VertexAnticomplete G v B)
    (hP : IsPathFrom G P v b₀) (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hnb : ∃ x : V, (x ∈ R₁ ∨ x ∈ R₂) ∧ G.Adj v x) :
    G.Adj v a₁ ∧ G.Adj v a₂ ∧
      ∀ x : V, (x ∈ R₁ ∨ x ∈ R₂) → G.Adj v x → (x = a₁ ∨ x = a₂) := by
  have hvb₀ : v ≠ b₀ := fun he => hvB b₁ hstep.rung₁.right_mem
    (he ▸ hban.isRightStar.complete b₁ hstep.rung₁.right_mem)
  have honly : ∀ {c₁ d₁ c₂ d₂ : V} {S₁ S₂ : List V}, IsStep G A C B c₁ S₁ d₁ c₂ S₂ d₂ →
      (∃ x ∈ S₂, G.Adj v x) → ∀ x ∈ S₁, G.Adj v x → x = c₁ := by
    intro c₁ d₁ c₂ d₂ S₁ S₂ hs hn₂ x hx hvx
    by_contra hxc
    rcases adj_two_right_ends_of_path hG hs hban.isRightStar hP hvb₀
      (fun w hw hwS => hPavoid w hw (Or.inl hwS)) hPint ⟨x, hx, hxc, hvx⟩ hn₂ with h | h | h
    exacts [hvB d₁ hs.rung₁.right_mem h.2, hvB d₂ hs.rung₂.right_mem h.2,
      hvB d₁ hs.rung₁.right_mem h.1]
  obtain ⟨⟨x₁, hx₁, hvx₁⟩, x₂, hx₂, hvx₂⟩ :
      (∃ x ∈ R₁, G.Adj v x) ∧ ∃ x ∈ R₂, G.Adj v x := by
    obtain ⟨x, hx | hx, hvx⟩ := hnb
    · exact ⟨⟨x, hx, hvx⟩, exists_adj_second_rung hG hK4 hban hvB hP hPavoid hPint hstep
        ⟨x, hx, hvx⟩⟩
    · exact ⟨exists_adj_second_rung hG hK4 hban hvB hP hPavoid hPint hstep.symm
        ⟨x, hx, hvx⟩, ⟨x, hx, hvx⟩⟩
  have h₁ := honly hstep ⟨x₂, hx₂, hvx₂⟩
  have h₂ := honly hstep.symm ⟨x₁, hx₁, hvx₁⟩
  exact ⟨h₁ x₁ hx₁ hvx₁ ▸ hvx₁, h₂ x₂ hx₂ hvx₂ ▸ hvx₂,
    fun x hx hvx => hx.imp (fun hx => h₁ x hx hvx) fun hx => h₂ x hx hvx⟩

end PaperLib.PerfectGraph
