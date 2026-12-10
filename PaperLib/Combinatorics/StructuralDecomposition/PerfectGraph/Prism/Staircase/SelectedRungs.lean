/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Choosing a step for a nonlocal path

Let `F` be a minimal connected set outside a maximal staircase whose attachments are not local, so
`F` is a path `f₁-⋯-f_k`. Suppose `f₁` has a neighbour in `A ∪ C` but is not complete to `A`. This
file uses step-connectedness to choose a step `a₁-R₁-b₁, a₂-R₂-b₂` such that `f₁` has a neighbour in
`R₁ \ {b₁}` and is not adjacent to `a₂`. If the step through a neighbour of `f₁` has its other end
adjacent to `f₁`, split `A` into the neighbours and nonneighbours of `f₁`, and use the partition
clause of step-connectedness.

## Main results

* `exists_selected_step`: the step

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Exchanging the two rungs of a step gives a step. -/
theorem isStep_symm {G : SimpleGraph V} {A C B : Set V}
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G A C B a₂ R₂ b₂ a₁ R₁ b₁ := by
  refine ⟨h.rung₂, h.rung₁, ?_, ?_⟩
  · intro z hz₂ hz₁
    exact h.disjoint z hz₁ hz₂
  · intro u hu v hv
    rw [G.adj_comm, h.adj_iff v hv u hu]
    tauto

/-- Every vertex of a rung lies in the strip. -/
theorem rung_mem_strip {G : SimpleGraph V} {A C B : Set V}
    {a b : V} {R : List V} (hR : IsRungOfStrip G A C B a R b) :
    ∀ z ∈ R, z ∈ A ∪ B ∪ C := by
  intro z hz
  by_cases hza : z = a
  · exact Or.inl (Or.inl (hza ▸ hR.left_mem))
  by_cases hzb : z = b
  · exact Or.inl (Or.inr (hzb ▸ hR.right_mem))
  · exact Or.inr (hR.interior_mem z
      ((mem_interior_iff_of_pathFrom hR.isPathFrom).2
        ⟨hz, hza, hzb⟩))

/-- Let the strip `(A, C, B)` be step-connected, and let `f₁` have a neighbour in `A ∪ C` without
being complete to `A`. Then there is a step `a₁-R₁-b₁, a₂-R₂-b₂` such that `f₁` has a neighbour in
`R₁ \ {b₁}` and is not adjacent to `a₂`. -/
theorem exists_selected_step [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (f₁ : V)
    (hS : StepConnected G A C B)
    (hattach : ∃ u ∈ A ∪ C, G.Adj f₁ u)
    (hnotComplete : ¬ VertexComplete G f₁ A) :
    ∃ (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧
      (∃ y ∈ R₁, y ≠ b₁ ∧ G.Adj f₁ y) ∧
      ¬ G.Adj f₁ a₂ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨y, hyAC, hf₁y⟩ := hattach
  have hyS : y ∈ A ∪ B ∪ C := hyAC.elim
    (fun hyA => Or.inl (Or.inl hyA)) Or.inr
  obtain ⟨c₁, Q₁, d₁, c₂, Q₂, d₂, hstep₀, hyQ⟩ :=
    hS.exists_step y hyS
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hyR₁⟩ :
      ∃ (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V),
        IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ y ∈ R₁ := by
    rcases hyQ with hyQ₁ | hyQ₂
    · exact ⟨c₁, d₁, c₂, d₂, Q₁, Q₂, hstep₀, hyQ₁⟩
    · exact ⟨c₂, d₂, c₁, d₁, Q₂, Q₁, isStep_symm hstep₀, hyQ₂⟩
  have hyb₁ : y ≠ b₁ := by
    intro hyb
    rcases hyAC with hyA | hyC
    · exact Set.disjoint_left.mp hS.disjoint.1 hyA (hyb ▸ hstep.rung₁.right_mem)
    · exact Set.disjoint_left.mp hS.disjoint.2.2 (hyb ▸ hstep.rung₁.right_mem) hyC
  by_cases hfa₂ : G.Adj f₁ a₂
  · have hnon : ∃ a ∈ A, ¬ G.Adj f₁ a := by
      by_contra h
      push Not at h
      exact hnotComplete h
    obtain ⟨a, haA, hfa⟩ := hnon
    let X : Set V := {x : V | x ∈ A ∧ G.Adj f₁ x}
    let Y : Set V := {x : V | x ∈ A ∧ ¬ G.Adj f₁ x}
    have hXY : X ∪ Y = A := by
      ext x
      simp only [X, Y, Set.mem_union, Set.mem_ofPred_eq]
      tauto
    have hdisj : Disjoint X Y := Set.disjoint_left.2 (by
      intro x hxX hxY
      exact hxY.2 hxX.2)
    have hXne : X.Nonempty := ⟨a₂, hstep.rung₂.left_mem, hfa₂⟩
    have hYne : Y.Nonempty := ⟨a, haA, hfa⟩
    obtain ⟨p₁, P₁, q₁, p₂, P₂, q₂, hs, hendX, hendY⟩ :=
      hS.exists_step_of_partition X Y (Or.inl hXY) hdisj hXne hYne
    have hp₁X : p₁ ∈ X := by
      rcases hendX with hp₁X | hq₁X
      · exact hp₁X
      · exact (Set.disjoint_left.mp hS.disjoint.1 hq₁X.1 hs.rung₁.right_mem).elim
    have hp₂Y : p₂ ∈ Y := by
      rcases hendY with hp₂Y | hq₂Y
      · exact hp₂Y
      · exact (Set.disjoint_left.mp hS.disjoint.1 hq₂Y.1 hs.rung₂.right_mem).elim
    have hp₁P₁ : p₁ ∈ P₁ :=
      mem_of_head?_eq_some hs.rung₁.isPathFrom.2.1
    have hp₁q₁ : p₁ ≠ q₁ := by
      intro e
      exact Set.disjoint_left.mp hS.disjoint.1 hp₁X.1 (e ▸ hs.rung₁.right_mem)
    exact ⟨p₁, q₁, p₂, q₂, P₁, P₂, hs,
      ⟨p₁, hp₁P₁, hp₁q₁, hp₁X.2⟩, hp₂Y.2⟩
  · exact ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep,
      ⟨y, hyR₁, hyb₁, hf₁y⟩, hfa₂⟩

end PaperLib.PerfectGraph
