/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.RungSuffix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepTriangle

/-!
# A vertex seeing the left end is right-diagonal

Let `v` be a vertex outside a maximal staircase that sees `a₀`, sees no other vertex of the
banister, and has a neighbour in `B ∪ C`. Then `v` is right-diagonal.

Take a step such that `v` sees its first rung away from the left end. By statement 10.4, `v` sees
the second rung as well. If it sees only the left end there, then the strip can be enlarged.
Otherwise `v` can be linked onto the triangle of `b₀` and the two right ends, so it sees both right
ends. Since the strip is step-connected, it follows that `v` is complete to `B`.

## Main results

* `rightDiagonal_of_adj_left_end_off_banister`: the vertex is right-diagonal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (the proof of 12.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}

/-- Let `v` be a vertex outside a maximal staircase that sees `a₀` and no other vertex of the
banister. If `v` sees the first rung of a step away from its left end, then `v` sees the right end
of the second rung. -/
private theorem adj_right_end_of_adj_rung (hG : EvenPrismFree G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (hv : v ∉ staircaseVertices A C B R₀)
    (hvR₀ : ∀ r ∈ R₀, G.Adj v r ↔ r = a₀) {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (h₁ : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj v y) :
    G.Adj v b₂ := by
  have hban := hK.isBanister
  have hA := hK.stepConnected.left_nonempty
  obtain ⟨ha₀, hb₀⟩ := hban.isPathFrom.ends_mem
  have hva₀ : G.Adj v a₀ := (hvR₀ a₀ ha₀).mpr rfl
  have hvb₀ : ¬ G.Adj v b₀ := fun h => hban.ends_ne hA ((hvR₀ b₀ hb₀).mp h).symm
  obtain ⟨y, hy, hvy⟩ := hstep.exists_adj_second_rung hG hban hv
    ⟨a₀, ha₀, hban.ends_ne hA, hva₀⟩ h₁
  by_cases h₂ : ∃ z ∈ R₂, z ≠ a₂ ∧ G.Adj v z
  · obtain ⟨z, hz, hza, hvz⟩ := h₂
    have hR₀ : ∀ x ∈ R₀, ∀ y ∈ B ∪ C, G.Adj x y → x = b₀ ∧ y ∈ B := by
      intro x hx y hy hxy
      rcases (hban.adj_iff (hy.elim (fun h => Or.inl (Or.inr h)) Or.inr) hx).mp hxy.symm with h | h
      · exact (hy.elim (hK.stepConnected.disjoint_left_right.notMem_of_mem_left h.1)
          (hK.stepConnected.disjoint_left_middle.notMem_of_mem_left h.1)).elim
      · exact h.symm
    rcases adj_two_right_ends_of_linking_path hG.isBerge hstep hban.isRightStar.complete
      hban.isPathFrom hban.notMem hR₀ ⟨a₀, ha₀, hva₀⟩ h₁ ⟨z, hz, Or.inl hza, hvz⟩ with h | h | h
    exacts [absurd h.1 hvb₀, absurd h.1 hvb₀, h.2]
  · push Not at h₂
    have hva₂ : G.Adj v a₂ := (by_contra fun h => h₂ y hy h hvy : y = a₂) ▸ hvy
    refine absurd (hK.eq_zero_of_joinsTriangleToRung (m := 1) hstep (isPathFrom_singleton G v)
      (fun x hx => List.mem_singleton.mp hx ▸ hv)
      ⟨fun {l} hl => ?_, h₁, fun {x} hx l z hz hza hxz => ?_⟩) (by decide)
    · fin_cases l
      exacts [hva₀, absurd rfl hl, hva₂]
    · obtain rfl := List.mem_singleton.mp hx
      fin_cases l
      exacts [Or.inl ⟨rfl, by decide, (hvR₀ z hz).mp hxz⟩, Or.inr ⟨rfl, rfl⟩,
        Or.inl ⟨rfl, by decide, by_contra fun h => h₂ z hz h hxz⟩]

/-- Let `G` be Berge with no appearance of `K₄` and no even prism. For a maximal staircase, a vertex
outside it that sees `a₀`, misses `b₀`, has no neighbour in the interior of the banister, and has a
neighbour in `B ∪ C`, is right-diagonal. -/
theorem rightDiagonal_of_adj_left_end_off_banister (hG : EvenPrismFree G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (hv : v ∉ staircaseVertices A C B R₀) (ha : G.Adj v a₀)
    (hb : ¬ G.Adj v b₀) (hint : ∀ x ∈ interior R₀, ¬ G.Adj v x) (hBC : ∃ x ∈ B ∪ C, G.Adj v x) :
    RightDiagonal G A C B a₀ R₀ v := by
  have hvR₀ : ∀ r ∈ R₀, G.Adj v r ↔ r = a₀ := by
    refine fun r hr => ⟨fun h => ?_, fun h => h ▸ ha⟩
    rcases hK.isBanister.isPathFrom.eq_or_eq_or_mem_interior hr with hr | rfl | hr
    exacts [hr, absurd h hb, absurd h (hint r hr)]
  refine hK.rightDiagonal (by_contra fun hvB => ?_) ha
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, h₁, hb₂⟩ :=
    hK.stepConnected.exists_step_adj_right hBC hvB
  exact hb₂ (adj_right_end_of_adj_rung hG hK hv hvR₀ hstep h₁)

end PaperLib.PerfectGraph
