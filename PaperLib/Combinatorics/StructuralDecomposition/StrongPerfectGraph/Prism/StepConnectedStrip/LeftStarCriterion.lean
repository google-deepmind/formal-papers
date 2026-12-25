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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftEndNeighbours
import Mathlib.Tactic.TypeStar

/-!
# A test for left-stars

Let `(A, C, B)` be a step-connected strip with a banister `a₀-R₀-b₀`. A vertex outside the strip
with a neighbour in `A ∪ C`, no neighbour in `B`, and a path to `b₀` whose interior misses the
strip, is a left-star.

## Main results

* `isLeftStar_of_path_to_right_end`: the vertex is a left-star
* `IsStarLink.exists_adj_right_of_not_isLeftStar`: a vertex that is not a left-star sees `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge with no nondegenerate appearance of `K₄`, let `(A, C, B)` be a step-connected
strip, and let `a₀-R₀-b₀` be a banister. Suppose `v` is outside the strip, has a neighbour in `A ∪
C` and no neighbour in `B`, and `P` is a path from `v` to `b₀` that avoids the strip and `a₀` and
whose interior has no neighbour in the strip. Then `v` is a left-star. This is statement 11.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem isLeftStar_of_path_to_right_end (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G)
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C)
    (hvAC : ∃ x ∈ A ∪ C, G.Adj v x)
    (hvB : VertexAnticomplete G v B)
    (P : List V) (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C)) :
    IsLeftStar G A C B v := by
  have hstep_ends := fun {a₁ b₁ a₂ b₂ R₁ R₂} (hs : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) =>
    adj_left_ends_of_adj_step hG hK4 hban hvB hP hPavoid hPint hs
  have hvC : VertexAnticomplete G v C := by
    intro c hc hadj
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hcmem⟩ := hS.exists_step c (Or.inr hc)
    rcases (hstep_ends hstep ⟨c, hcmem, hadj⟩).2.2 c hcmem hadj with rfl | rfl
    · exact Set.disjoint_left.mp hS.disjoint_left_middle hstep.rung₁.left_mem hc
    · exact Set.disjoint_left.mp hS.disjoint_left_middle hstep.rung₂.left_mem hc
  obtain ⟨x, hx, hvx⟩ := hvAC
  refine ⟨hv, ?_, fun y hy => hy.elim (hvB y) (hvC y)⟩
  by_contra hcon
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hva₁, hva₂⟩ := hS.exists_step_left (p := G.Adj v)
    ⟨x, hx.resolve_right fun hx => hvC x hx hvx, hvx⟩ (not_vertexComplete_iff.mp hcon)
  exact hva₂ (hstep_ends hstep ⟨a₁, Or.inl hstep.rung₁.first_mem, hva₁⟩).2.1

/-- Let `G` be Berge with no nondegenerate appearance of `K₄`, and let `F` link the left-star `u` to
the right-star `w` of a step-connected strip. Suppose `x` has a neighbour in `F` and a neighbour in
the strip. If `x` is not a left-star, then it has a neighbour in `B`. This follows from statement
11.1, applied to a path from `x` through `F` to `w`. -/
theorem IsStarLink.exists_adj_right_of_not_isLeftStar {G : SimpleGraph V}
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G) {A C B F : Set V} {u w x : V}
    (h : IsStarLink G A C B F u w) (hxF : ∃ f ∈ F, G.Adj x f)
    (hxS : ∃ y ∈ A ∪ B ∪ C, G.Adj x y) (hxL : ¬ IsLeftStar G A C B x) : ∃ b ∈ B, G.Adj x b := by
  by_contra! hxB
  have hx : x ∉ A ∪ B ∪ C := h.notMem_strip_of_adj hxF
  obtain ⟨R₀, hban, -⟩ := h.exists_isBanister
  obtain ⟨P, hP, hPavoid, hPint⟩ :=
    h.exists_path_right hx hxF fun he => hxL (he ▸ h.isLeftStar)
  obtain ⟨y, hy, hxy⟩ := hxS
  refine hxL (isLeftStar_of_path_to_right_end G hG hK4 A C B h.stepConnected u w R₀ hban x hx
    ⟨y, ?_, hxy⟩ hxB P hP hPavoid hPint)
  exact hy.imp_left fun hy => hy.resolve_right fun hyB => hxB y hyB hxy

end PaperLib.PerfectGraph
