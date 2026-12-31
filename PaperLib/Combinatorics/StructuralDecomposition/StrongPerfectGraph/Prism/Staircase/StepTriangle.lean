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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Linking a vertex onto the right ends of a step

Let `a₁-R₁-b₁, a₂-R₂-b₂` be a step of a strip `(A, C, B)` and let `b₀` be complete to `B`. Then
`{b₀, b₁, b₂}` is a triangle. Suppose a vertex `v` has a neighbour on `R₁`, a neighbour on `R₂`, and
a neighbour on a path that ends at `b₀` and has no other edges to the strip. Then `v` can be linked
onto the triangle, so in a Berge graph it sees two of the three vertices.

## Main results

* `adj_two_right_ends_of_linking_path`: `v` has a neighbour on a path that ends at `b₀`
* `adj_two_right_ends_of_path`: the path starts at `v`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ b₀ v : V} {R₁ R₂ : List V}

/-- In a Berge graph, let `a₁-R₁-b₁`, `a₂-R₂-b₂` be a step, and let `b₀` be complete to `B`. Let `T`
be a path that ends at `b₀`, avoids the strip, and whose only edges to `B ∪ C` go from `b₀` to `B`.
Suppose `v` has a neighbour on `T`, a neighbour on `R₁` other than `a₁`, and a neighbour `x` on
`R₂`. If `x = a₂`, suppose also that `T` has no edge to `a₂`. Then `v` sees two of `b₀`, `b₁`, `b₂`.
The three paths that link `v` onto this triangle are `T` and the parts of `R₁` and `R₂` from the
neighbours of `v` to `b₁` and `b₂`. -/
theorem adj_two_right_ends_of_linking_path (hG : IsBerge G)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hb₀ : VertexComplete G b₀ B) {T : List V} {t : V}
    (hT : IsPathFrom G T t b₀) (hTS : ∀ x ∈ T, x ∉ A ∪ B ∪ C)
    (hTadj : ∀ x ∈ T, ∀ y ∈ B ∪ C, G.Adj x y → x = b₀ ∧ y ∈ B) (hvT : ∃ x ∈ T, G.Adj v x)
    (h₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj v x)
    (h₂ : ∃ x ∈ R₂, (x ≠ a₂ ∨ ∀ y ∈ T, ¬ G.Adj y a₂) ∧ G.Adj v x) :
    (G.Adj v b₀ ∧ G.Adj v b₁) ∨ (G.Adj v b₀ ∧ G.Adj v b₂) ∨ (G.Adj v b₁ ∧ G.Adj v b₂) := by
  obtain ⟨hr₁, hr₂, hdisj, hadj⟩ := hstep
  obtain ⟨x₁, hx₁, hx₁a, hvx₁⟩ := h₁
  obtain ⟨x₂, hx₂, hx₂a, hvx₂⟩ := h₂
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hx₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hx₂
  have hU₁ := hr₁.isPathFrom.drop hi₁
  have hU₂ := hr₂.isPathFrom.drop hi₂
  have hne₁ : ∀ y ∈ R₁.drop i₁, y ≠ a₁ := fun y hy he =>
    hr₁.isPathFrom.notMem_drop_head (hr₁.isPathFrom.pos_of_getElem_ne hi₁ hx₁a) (he ▸ hy)
  refine fin3_cases_of_nontrivial <| adj_two_of_linked_onto_triangle hG
    ⟨_, isTriangleLinkage_of_paths
      hT.isPathList hU₁.isPathList hU₂.isPathList
      (fun x hx hx' => hTS x hx (hr₁.mem_strip x (List.mem_of_mem_drop hx')))
      (fun x hx hx' => hTS x hx (hr₂.mem_strip x (List.mem_of_mem_drop hx')))
      (fun x hx hx' => hdisj x (List.mem_of_mem_drop hx) (List.mem_of_mem_drop hx'))
      (Or.inr hT.getLast?_eq) (Or.inr hU₁.getLast?_eq) (Or.inr hU₂.getLast?_eq)
      (hb₀ b₁ hr₁.right_mem) (hb₀ b₂ hr₂.right_mem)
      ((hadj b₁ hr₁.last_mem b₂ hr₂.last_mem).mpr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ hvT
      ⟨_, hU₁.ends_mem.1, hvx₁⟩ ⟨_, hU₂.ends_mem.1, hvx₂⟩⟩
  · intro x hx y hy hxy
    have hyR := List.mem_of_mem_drop hy
    have h := hTadj x hx y (hr₁.mem_right_or_middle hyR (hne₁ y hy)) hxy
    exact ⟨h.1, hr₁.eq_right y hyR h.2⟩
  · intro x hx y hy hxy
    have hyR := List.mem_of_mem_drop hy
    have hya : y ≠ a₂ := by
      rintro rfl
      exact hx₂a.elim (fun h => hr₂.isPathFrom.notMem_drop_head
        (hr₂.isPathFrom.pos_of_getElem_ne hi₂ h) hy) fun h => h x hx hxy
    have h := hTadj x hx y (hr₂.mem_right_or_middle hyR hya) hxy
    exact ⟨h.1, hr₂.eq_right y hyR h.2⟩
  · intro x hx y hy hxy
    exact ((hadj x (List.mem_of_mem_drop hx) y (List.mem_of_mem_drop hy)).mp hxy).resolve_left
      fun h => hne₁ x hx h.1

/-- In a Berge graph, let `a₁-R₁-b₁`, `a₂-R₂-b₂` be a step of a strip, and let `b₀` be a
right-star. Let `P` be a path from `v ≠ b₀` to `b₀` that avoids the strip and whose interior is
anticomplete to it. If `v` has a neighbour on `R₁` other than `a₁` and a neighbour on `R₂`, then `v`
sees two of `b₀`, `b₁`, `b₂`. -/
theorem adj_two_right_ends_of_path (hG : IsBerge G)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hb₀ : IsRightStar G A C B b₀) {P : List V}
    (hP : IsPathFrom G P v b₀) (hvb₀ : v ≠ b₀) (hPS : ∀ x ∈ P, x ∉ A ∪ B ∪ C)
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (h₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj v x) (h₂ : ∃ x ∈ R₂, G.Adj v x) :
    (G.Adj v b₀ ∧ G.Adj v b₁) ∨ (G.Adj v b₀ ∧ G.Adj v b₂) ∨ (G.Adj v b₁ ∧ G.Adj v b₂) := by
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hA hB =>
    hb₀.anticomplete x (Or.inl hA) (hb₀.complete x hB)
  have h2 := hP.two_le_length_of_ends_ne hvb₀
  have hT := hP.tail h2
  have hTadj : ∀ x ∈ P.tail, ∀ y ∈ A ∪ B ∪ C, G.Adj x y → x = b₀ ∧ y ∈ B := by
    intro x hx y hy hxy
    obtain ⟨hxP, hxv⟩ := hP.mem_tail_iff.mp hx
    obtain rfl : x = b₀ := by_contra fun hxb =>
      hPint (hP.mem_interior_iff.mpr ⟨hxP, hxv, hxb⟩) hy hxy
    refine ⟨rfl, ?_⟩
    rcases hy with (hy | hy) | hy
    exacts [absurd hxy (hb₀.anticomplete y (Or.inl hy)), hy,
      absurd hxy (hb₀.anticomplete y (Or.inr hy))]
  obtain ⟨x₂, hx₂, hvx₂⟩ := h₂
  refine adj_two_right_ends_of_linking_path hG hstep hb₀.complete hT
    (fun x hx => hPS x (List.mem_of_mem_tail hx))
    (fun x hx y hy => hTadj x hx y (hy.imp_left Or.inr))
    ⟨_, hT.ends_mem.1, hP.adj_second h2⟩ h₁
    ⟨x₂, hx₂, Or.inr fun y hy hya => ?_, hvx₂⟩
  exact Set.disjoint_left.mp hAB hstep.rung₂.left_mem
    (hTadj y hy a₂ (Or.inl (Or.inl hstep.rung₂.left_mem)) hya).2

end PaperLib.PerfectGraph
