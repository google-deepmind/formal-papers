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
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Exchanging the two ends of a staircase

A staircase consists of a strip `(A, C, B)` and a banister path `a₀-R₀-b₀` attached to its ends.
Reading a staircase backwards gives the staircase with strip `(B, C, A)` and banister `b₀-R₀ʳ-a₀`,
where `R₀ʳ` is the reverse of `R₀`. Left-stars become right-stars and the other way round. This file
shows that maximality, strong maximality and major vertices are unchanged by this exchange, which
justifies arguments by symmetry.

## Main results

* `stepConnected_swap`, `isBanister_swap`, `isStaircase_swap`: the basic notions
* `maximalStaircase_swap`, `stronglyMaximalStaircase_swap`: maximality
* `majorForStaircase_swap`: major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The union `A ∪ B ∪ C` does not depend on the order of `A` and `B`. -/
theorem union3_comm (A B C : Set V) : A ∪ B ∪ C = B ∪ A ∪ C := by
  rw [Set.union_comm A B]

/-- A rung read backwards is a rung of the reversed strip. -/
theorem isRungOfStrip_swap {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) : IsRungOfStrip G B C A b p.reverse a := by
  obtain ⟨hp, ha, hb, hA, hB, hC⟩ := h
  refine ⟨isPathFrom_reverse hp, hb, ha, ?_, ?_, ?_⟩
  · intro w hw hwB
    exact hB w (List.mem_reverse.mp hw) hwB
  · intro w hw hwA
    exact hA w (List.mem_reverse.mp hw) hwA
  · intro w hw
    exact hC w (mem_interior_reverse.mp hw)

/-- A step read backwards is a step of the reversed strip. -/
theorem isStep_swap {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V}
    {R₁ R₂ : List V} (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G B C A b₁ R₁.reverse a₁ b₂ R₂.reverse a₂ := by
  obtain ⟨hr1, hr2, hdisj, hadj⟩ := h
  refine ⟨isRungOfStrip_swap hr1, isRungOfStrip_swap hr2, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_reverse] at hv ⊢
    exact hdisj v hv
  · intro u hu v hv
    simp only [List.mem_reverse] at hu hv
    exact (hadj u hu v hv).trans or_comm

/-- A step-connected strip stays step-connected when its two ends are exchanged. -/
theorem stepConnected_swap {G : SimpleGraph V} {A C B : Set V}
    (h : StepConnected G A C B) : StepConnected G B C A := by
  obtain ⟨⟨hAB, hAC, hBC⟩, ⟨hAne, hBne⟩, hrung, hstep, hpart⟩ := h
  refine ⟨⟨hAB.symm, hBC, hAC⟩, ⟨hBne, hAne⟩, ?_, ?_, ?_⟩
  · intro v hv
    rw [union3_comm B A C] at hv
    obtain ⟨a, p, b, hr, hvp⟩ := hrung v hv
    exact ⟨b, p.reverse, a, isRungOfStrip_swap hr, List.mem_reverse.mpr hvp⟩
  · intro v hv
    rw [union3_comm B A C] at hv
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hv'⟩ := hstep v hv
    exact ⟨b₁, R₁.reverse, a₁, b₂, R₂.reverse, a₂, isStep_swap hs,
      hv'.imp List.mem_reverse.mpr List.mem_reverse.mpr⟩
  · intro X Y hXY hd hX hY
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, h1, h2⟩ := hpart X Y hXY.symm hd hX hY
    exact ⟨b₁, R₁.reverse, a₁, b₂, R₂.reverse, a₂, isStep_swap hs, h1.symm, h2.symm⟩

/-- Left-stars of `(A, C, B)` are exactly the right-stars of `(B, C, A)`. -/
theorem isLeftStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsLeftStar G A C B v ↔ IsRightStar G B C A v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C], h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C] at h1, h2, h3⟩

/-- Right-stars of `(A, C, B)` are exactly the left-stars of `(B, C, A)`. -/
theorem isRightStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsRightStar G A C B v ↔ IsLeftStar G B C A v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C], h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rwa [union3_comm B A C] at h1, h2, h3⟩

/-- A banister read backwards is a banister of the reversed strip. -/
theorem isBanister_swap {G : SimpleGraph V} {A C B : Set V} {a b : V} {R : List V}
    (h : IsBanister G A C B a R b) : IsBanister G B C A b R.reverse a := by
  obtain ⟨hp, hnot, hls, hrs, hanti⟩ := h
  refine ⟨isPathFrom_reverse hp, ?_, isRightStar_swap.mp hrs,
    isLeftStar_swap.mp hls, ?_⟩
  · intro v hv
    rw [List.mem_reverse] at hv
    rw [union3_comm B A C]
    exact hnot v hv
  · intro x hx
    rw [union3_comm B A C]
    exact hanti (by simpa using mem_interior_reverse.mp hx)

/-- Exchanging the two ends of the strip and reversing the banister does not change the vertex set
of the staircase. -/
theorem staircaseVertices_swap_ends (A C B : Set V) (R₀ : List V) :
    staircaseVertices B C A R₀.reverse = staircaseVertices A C B R₀ := by
  ext v
  simp only [staircaseVertices, Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse]
  tauto

/-- A staircase read backwards is a staircase. -/
private theorem staircase_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (h : IsStaircase G A C B a₀ R₀ b₀) : IsStaircase G B C A b₀ R₀.reverse a₀ := by
  obtain ⟨hsc, hban, hlen⟩ := h
  exact ⟨stepConnected_swap hsc, isBanister_swap hban, by
    rwa [pathLength_reverse]⟩

/-- A strip with a banister is a staircase exactly when it is one read backwards. -/
theorem isStaircase_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} :
    IsStaircase G A C B a₀ R₀ b₀ ↔ IsStaircase G B C A b₀ R₀.reverse a₀ := by
  refine ⟨staircase_swap, fun h => ?_⟩
  have := staircase_swap h
  rwa [List.reverse_reverse] at this

/-- Maximality is invariant under the left–right exchange. -/
private theorem maximal_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (h : MaximalStaircase G A C B a₀ R₀ b₀) :
    MaximalStaircase G B C A b₀ R₀.reverse a₀ := by
  obtain ⟨hst, hmax⟩ := h
  refine ⟨staircase_swap hst, ?_⟩
  rintro ⟨A', C', B', a₀', R₀', b₀', hst', hA, hB, hC, hlt⟩
  refine hmax ⟨B', C', A', b₀', R₀'.reverse, a₀', staircase_swap hst', hB, hA, hC, ?_⟩
  rw [union3_comm A B C, union3_comm B' A' C']
  exact hlt

/-- A staircase is maximal exactly when the staircase read backwards is maximal. -/
theorem maximalStaircase_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} :
    MaximalStaircase G A C B a₀ R₀ b₀ ↔ MaximalStaircase G B C A b₀ R₀.reverse a₀ := by
  refine ⟨maximal_swap, fun h => ?_⟩
  have := maximal_swap h
  rwa [List.reverse_reverse] at this

/-- Strong maximality is invariant under the left–right exchange. -/
private theorem stronglyMaximal_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} (h : StronglyMaximalStaircase G A C B a₀ R₀ b₀) :
    StronglyMaximalStaircase G B C A b₀ R₀.reverse a₀ := by
  obtain ⟨hmax, hstrong⟩ := h
  refine ⟨maximal_swap hmax, ?_⟩
  rcases hstrong with hC | hno
  · exact Or.inl hC
  · refine Or.inr ?_
    rintro ⟨A', C', B', a₀', R', b₀', hst', hlt⟩
    exact hno ⟨A', C', B', a₀', R', b₀', hst', by rwa [union3_comm A B C]⟩

/-- A staircase is strongly maximal exactly when the staircase read backwards is strongly maximal.
-/
theorem stronglyMaximalStaircase_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} :
    StronglyMaximalStaircase G A C B a₀ R₀ b₀ ↔
      StronglyMaximalStaircase G B C A b₀ R₀.reverse a₀ := by
  refine ⟨stronglyMaximal_swap, fun h => ?_⟩
  have := stronglyMaximal_swap h
  rwa [List.reverse_reverse] at this

/-- Being major is invariant under the left–right exchange. -/
theorem majorForStaircase_swap {G : SimpleGraph V} {A C B : Set V} {R₀ : List V} {v : V} :
    MajorForStaircase G A C B R₀ v ↔ MajorForStaircase G B C A R₀.reverse v := by
  constructor
  · rintro ⟨h0, hA, hB, z, hz, hvz⟩
    exact ⟨by rwa [staircaseVertices_swap_ends], hB, hA, z, List.mem_reverse.2 hz, hvz⟩
  · rintro ⟨h0, hB, hA, z, hz, hvz⟩
    exact ⟨by rwa [staircaseVertices_swap_ends] at h0, hA, hB, z, List.mem_reverse.1 hz, hvz⟩

end PaperLib.PerfectGraph
