/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# A path from an `A`-complete vertex to a neighbour of `b₀` is a banister

Let `f₁-⋯-f_k` be a path outside a staircase whose first vertex is complete to `A`. Suppose only
`f₁` has a neighbour in `A ∪ C`, only `f_k` has a neighbour in `B ∪ C`, and only `f_k` sees `b₀`.
Suppose also that `f_k` has a neighbour in `B`. If `f_k` is not complete to `B`, then some step
`a₁-R₁-b₁, a₂-R₂-b₂` has `f_k` adjacent to `b₁` and not to `b₂`. The path closes one hole with `R₁`
and one with `b₀` and `R₂`. The rungs have odd length, so the lengths of the two holes have
different parity, which is impossible. So `f_k` is complete to `B`, and the path is a banister.

## Main results

* `IsStaircase.isBanister_of_adj_b₀`: the path is a banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ f : List V} {f₁ fk : V}

/-- In a Berge graph with no even prism, let `f` be a path from `f₁` to `f_k ≠ f₁` outside a
staircase such that `f₁` is complete to `A`, only `f₁` has a neighbour in `A ∪ C`, only `f_k` has a
neighbour in `B ∪ C`, and `f_k` is the only neighbour of `b₀` in `f`. If `f_k` has a neighbour in
`B`, then `f` is a banister. -/
theorem IsStaircase.isBanister_of_adj_b₀ (hK : IsStaircase G A C B a₀ R₀ b₀) (hG : IsBerge G)
    (heven : ¬ ∃ a b R, IsEvenPrism G a b R)
    (hf : IsPathFrom G f f₁ fk) (hne : f₁ ≠ fk) (hout : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀)
    (hf₁ : VertexComplete G f₁ A) (hA : ∀ x ∈ f, ∀ y ∈ A ∪ C, G.Adj x y → x = f₁)
    (hB : ∀ x ∈ f, ∀ y ∈ B ∪ C, G.Adj x y → x = fk) (hfk : ∃ b ∈ B, G.Adj fk b)
    (hb₀ : ∀ x ∈ f, G.Adj b₀ x ↔ x = fk) : IsBanister G A C B f₁ f fk := by
  have hfS : ∀ x ∈ f, x ∉ A ∪ B ∪ C := fun x hx h => hout x hx (Or.inr h)
  refine hf.isBanister hne hfS hf₁ ?_ hA hB
  by_contra hcon
  have hban := hK.isBanister
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hfb₁, hfb₂⟩ :=
    hK.stepConnected.exists_step_right (p := G.Adj fk) hfk (not_vertexComplete_iff.mp hcon)
  have hodd := (odd_rungs_and_odd_banister G hG heven A C B hK.stepConnected a₀ b₀ R₀ hban).1
  have hlen := hf.two_le_length_of_ends_ne hne
  -- The only edges from `f` to a rung go from `f₁` to its first end and from `f_k` to its last end.
  have hcross : ∀ {a b : V} {R : List V}, IsRungOfStrip G A C B a R b → ∀ x ∈ f, ∀ y ∈ R,
      (G.Adj x y ↔ (x = f₁ ∧ y = a) ∨ (x = fk ∧ y = b ∧ G.Adj fk b)) := by
    intro a b R hR x hx y hy
    refine ⟨fun hxy => ?_, ?_⟩
    · rcases hR.mem_strip y hy with (hyA | hyB) | hyC
      · exact Or.inl ⟨hA x hx y (Or.inl hyA) hxy, hR.eq_left y hy hyA⟩
      · obtain rfl := hB x hx y (Or.inl hyB) hxy
        obtain rfl := hR.eq_right y hy hyB
        exact Or.inr ⟨rfl, rfl, hxy⟩
      · exact absurd ((hA x hx y (Or.inr hyC) hxy).symm.trans (hB x hx y (Or.inr hyC) hxy)) hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
      exacts [hf₁ _ hR.left_mem, h]
  have hrung : ∀ {a b : V} {R : List V}, IsRungOfStrip G A C B a R b → 2 ≤ R.length := fun hR =>
    hR.isPathFrom.two_le_length_of_ends_ne (hR.ends_ne hban.disjoint)
  have hodd₁ : ¬ Even (pathLength f) := by
    rw [even_pathLength_iff_of_ends_joined hG hf hstep.rung₁.isPathFrom
      (fun x hx h => hfS x hx (hstep.rung₁.mem_strip x h))
      (fun x hx y hy => by simp [hcross hstep.rung₁ x hx y hy, hfb₁])
      (by have := hrung hstep.rung₁; omega)]
    exact Nat.not_even_iff_odd.mpr (hodd _ _ _ hstep.rung₁)
  refine hodd₁ ?_
  have hQ := (isRightStar_swap.mp hban.isRightStar).isPathFrom_cons_rung
    hstep.rung₂.swap
  have hb₀f : b₀ ∉ f := fun h => hout b₀ h (Or.inl hban.last_mem)
  rw [← pathLength_reverse, even_pathLength_iff_of_ends_joined hG hf.reverse hQ
    (fun x hx h => ?_) (fun x hx y hy => ?_) (by
      have := hrung hstep.rung₂
      simp only [List.length_reverse, List.length_cons]
      omega), pathLength_cons, List.length_reverse,
    hstep.rung₂.isPathFrom.isPathList.length_eq_pathLength_add_one]
  · exact (hodd _ _ _ hstep.rung₂).add_one
  · have hxf := List.mem_reverse.mp hx
    rcases List.mem_cons.mp h with rfl | hxR
    exacts [hb₀f hxf, hfS x hxf (hstep.rung₂.mem_strip x (List.mem_reverse.mp hxR))]
  · have hxf := List.mem_reverse.mp hx
    have hb₀R : ∀ z ∈ R₂, b₀ ≠ z := fun z hz h =>
      hban.isRightStar.notMem (h ▸ hstep.rung₂.mem_strip z hz)
    rcases List.mem_cons.mp hy with rfl | hyR
    · simp [G.adj_comm x, hb₀ x hxf, hb₀R a₂ hstep.rung₂.first_mem]
    · have hyR₂ := List.mem_reverse.mp hyR
      simp [hcross hstep.rung₂ x hxf y hyR₂, hfb₂, (hb₀R y hyR₂).symm]

end PaperLib.PerfectGraph
