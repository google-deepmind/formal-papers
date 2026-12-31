/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Exchanging the two ends of a staircase

A staircase consists of a strip `(A, C, B)` and a banister path `a₀-R₀-b₀` attached to its ends.
Reading a staircase backwards gives the staircase with strip `(B, C, A)` and banister `b₀-R₀ʳ-a₀`,
where `R₀ʳ` is the reverse of `R₀`. Left-stars become right-stars and the other way round. This file
shows that maximality, strong maximality and major vertices are unchanged by this exchange, which
justifies arguments by symmetry.

## Main results

* `IsRungOfStrip.swap`, `IsStep.swap`, `StepConnected.swap`: rungs, steps and step-connected strips
* `isLeftStar_swap`, `isRightStar_swap`, `IsBanister.swap`: stars and banisters
* `IsStaircase.swap`, `maximalStaircase_swap`, `stronglyMaximalStaircase_swap`: staircases and
  maximality
* `majorForStaircase_swap`: major vertices
* `leftDiagonal_swap`, `rightDiagonal_swap`: diagonal vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A rung read backwards is a rung of the reversed strip. -/
theorem IsRungOfStrip.swap {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) : IsRungOfStrip G B C A b p.reverse a :=
  ⟨h.isPathFrom.reverse, h.right_mem, h.left_mem,
    fun w hw => h.eq_right w (List.mem_reverse.mp hw),
    fun w hw => h.eq_left w (List.mem_reverse.mp hw),
    fun w hw => h.interior_mem w (mem_interior_reverse.mp hw)⟩

/-- A step read backwards is a step of the reversed strip. -/
theorem IsStep.swap {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V}
    {R₁ R₂ : List V} (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G B C A b₁ R₁.reverse a₁ b₂ R₂.reverse a₂ := by
  refine ⟨h.rung₁.swap, h.rung₂.swap, ?_, h.adj_iff.reverse⟩
  simpa only [List.mem_reverse] using h.disjoint

/-- A step-connected strip stays step-connected when its two ends are exchanged. -/
theorem StepConnected.swap {G : SimpleGraph V} {A C B : Set V}
    (h : StepConnected G A C B) : StepConnected G B C A := by
  refine ⟨⟨h.disjoint_left_right.symm, h.disjoint_right_middle, h.disjoint_left_middle⟩,
    h.right_nonempty, h.left_nonempty, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, p, b, hr, hvp⟩ := h.exists_rung v (Set.union_comm B A ▸ hv)
    exact ⟨b, p.reverse, a, hr.swap, List.mem_reverse.mpr hvp⟩
  · intro v hv
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hv'⟩ := h.exists_step v (Set.union_comm B A ▸ hv)
    exact ⟨b₁, R₁.reverse, a₁, b₂, R₂.reverse, a₂, hs.swap,
      hv'.imp List.mem_reverse.mpr List.mem_reverse.mpr⟩
  · intro X Y hXY hd hX hY
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, h1, h2⟩ :=
      h.exists_step_of_partition X Y hXY.symm hd hX hY
    exact ⟨b₁, R₁.reverse, a₁, b₂, R₂.reverse, a₂, hs.swap, h1.symm, h2.symm⟩

/-- Left-stars of `(A, C, B)` are exactly the right-stars of `(B, C, A)`. -/
theorem isLeftStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsLeftStar G A C B v ↔ IsRightStar G B C A v :=
  ⟨fun h => ⟨Set.union_comm A B ▸ h.notMem, h.complete, h.anticomplete⟩,
    fun h => ⟨Set.union_comm B A ▸ h.notMem, h.complete, h.anticomplete⟩⟩

/-- Right-stars of `(A, C, B)` are exactly the left-stars of `(B, C, A)`. -/
theorem isRightStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsRightStar G A C B v ↔ IsLeftStar G B C A v :=
  isLeftStar_swap.symm

/-- A banister read backwards is a banister of the reversed strip. -/
theorem IsBanister.swap {G : SimpleGraph V} {A C B : Set V} {a b : V} {R : List V}
    (h : IsBanister G A C B a R b) : IsBanister G B C A b R.reverse a := by
  refine ⟨h.isPathFrom.reverse, ?_, isRightStar_swap.mp h.isRightStar,
    isLeftStar_swap.mp h.isLeftStar, ?_⟩ <;> rw [Set.union_comm B A]
  · exact fun v hv => h.notMem v (List.mem_reverse.mp hv)
  · exact fun x hx => h.interior_anticomplete (mem_interior_reverse.mp hx)

/-- Exchanging the two ends of the strip and reversing the banister does not change the vertex set
of the staircase. -/
theorem staircaseVertices_swap_ends (A C B : Set V) (R₀ : List V) :
    staircaseVertices B C A R₀.reverse = staircaseVertices A C B R₀ := by
  ext v
  simp only [staircaseVertices, Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse]
  tauto

/-- A staircase read backwards is a staircase. -/
theorem IsStaircase.swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (h : IsStaircase G A C B a₀ R₀ b₀) : IsStaircase G B C A b₀ R₀.reverse a₀ :=
  ⟨h.stepConnected.swap, h.isBanister.swap, (pathLength_reverse R₀).symm ▸ h.three_le_length⟩

/-- Maximality is invariant under the left–right exchange. -/
private theorem maximal_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (h : MaximalStaircase G A C B a₀ R₀ b₀) :
    MaximalStaircase G B C A b₀ R₀.reverse a₀ where
  toIsStaircase := h.toIsStaircase.swap
  not_ssubset {A' _ B' _ _ _} hK hA hB hC := by
    rw [Set.union_comm B A, Set.union_comm A' B']
    exact h.not_ssubset hK.swap hB hA hC

/-- A staircase is maximal exactly when the staircase read backwards is maximal. -/
theorem maximalStaircase_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} :
    MaximalStaircase G A C B a₀ R₀ b₀ ↔ MaximalStaircase G B C A b₀ R₀.reverse a₀ :=
  ⟨maximal_swap, fun h => List.reverse_reverse R₀ ▸ maximal_swap h⟩

/-- Strong maximality is invariant under the left–right exchange. -/
private theorem stronglyMaximal_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} (h : StronglyMaximalStaircase G A C B a₀ R₀ b₀) :
    StronglyMaximalStaircase G B C A b₀ R₀.reverse a₀ :=
  ⟨maximal_swap h.toMaximalStaircase, Set.union_comm A B ▸ h.nonempty_or_not_ssubset⟩

/-- A staircase is strongly maximal exactly when the staircase read backwards is strongly maximal.
-/
theorem stronglyMaximalStaircase_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} :
    StronglyMaximalStaircase G A C B a₀ R₀ b₀ ↔
      StronglyMaximalStaircase G B C A b₀ R₀.reverse a₀ :=
  ⟨stronglyMaximal_swap, fun h => List.reverse_reverse R₀ ▸ stronglyMaximal_swap h⟩

/-- Being major is invariant under the left–right exchange. -/
theorem majorForStaircase_swap {G : SimpleGraph V} {A C B : Set V} {R₀ : List V} {v : V} :
    MajorForStaircase G A C B R₀ v ↔ MajorForStaircase G B C A R₀.reverse v := by
  constructor <;> rintro ⟨h, hA, hB, z, hz, hvz⟩
  · exact ⟨by rwa [staircaseVertices_swap_ends], hB, hA, z, List.mem_reverse.mpr hz, hvz⟩
  · exact ⟨by rwa [staircaseVertices_swap_ends] at h, hB, hA, z, List.mem_reverse.mp hz, hvz⟩

/-- A vertex is left-diagonal for a staircase if and only if it is right-diagonal for the staircase
with the two ends exchanged. -/
theorem leftDiagonal_swap {G : SimpleGraph V} {A C B : Set V} {b₀ v : V} {R₀ : List V} :
    LeftDiagonal G A C B R₀ b₀ v ↔ RightDiagonal G B C A b₀ R₀.reverse v := by
  constructor <;> rintro ⟨h, hv⟩ <;> refine ⟨?_, hv⟩ <;>
    simpa only [staircaseVertices_swap_ends] using h

/-- A vertex is right-diagonal for a staircase if and only if it is left-diagonal for the staircase
with the two ends exchanged. -/
theorem rightDiagonal_swap {G : SimpleGraph V} {A C B : Set V} {a₀ v : V} {R₀ : List V} :
    RightDiagonal G A C B a₀ R₀ v ↔ LeftDiagonal G B C A R₀.reverse a₀ v := by
  rw [leftDiagonal_swap, List.reverse_reverse]

end PaperLib.PerfectGraph
