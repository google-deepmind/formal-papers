/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.LeftEndNeighbours
import Mathlib.Tactic.TypeStar

/-!
# A test for left stars

Let `(A, C, B)` be a step-connected strip with a banister `a₀-R₀-b₀`. A vertex outside the strip
with a neighbour in `A ∪ C`, no neighbour in `B`, and a path to `b₀` whose interior misses the
strip, is a left star.

## Main results

* `isLeftStar_of_path_to_right_end`: the vertex is a left star

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no nondegenerate appearance of `K₄`, let `(A, C, B)` be a step-connected
strip, and let `a₀-R₀-b₀` be a banister. Suppose `v` is outside the strip, has a neighbour in `A ∪
C` and no neighbour in `B`, and `P` is a path from `v` to `b₀` that avoids the strip and `a₀` and
whose interior has no neighbour in the strip. Then `v` is a left star. This is statement 11.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem isLeftStar_of_path_to_right_end [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C)
    (hvAC : ∃ x ∈ A ∪ C, G.Adj v x)
    (hvB : VertexAnticomplete G v B)
    (P : List V) (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C)) :
    IsLeftStar G A C B v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hdAB, hdAC, -⟩ := hS.disjoint
  have hstep_ends : ∀ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ →
      (∃ x : V, (x ∈ R₁ ∨ x ∈ R₂) ∧ G.Adj v x) →
      G.Adj v a₁ ∧ G.Adj v a₂ ∧
        ∀ x : V, (x ∈ R₁ ∨ x ∈ R₂) → G.Adj v x → (x = a₁ ∨ x = a₂) :=
    fun a₁ R₁ b₁ a₂ R₂ b₂ hstep hnb =>
      adj_left_ends_of_adj_step G hG hK4 A C B hS a₀ b₀ R₀ hban v hvB P hP hPavoid hPint
        a₁ R₁ b₁ a₂ R₂ b₂ hstep hnb
  have hvC : VertexAnticomplete G v C := by
    intro c hc hadj
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hcmem⟩ :=
      hS.exists_step c (Set.mem_union_right _ hc)
    obtain ⟨-, -, h3⟩ := hstep_ends a₁ R₁ b₁ a₂ R₂ b₂ hstep ⟨c, hcmem, hadj⟩
    rcases h3 c hcmem hadj with rfl | rfl
    · exact Set.disjoint_left.mp hdAC hstep.rung₁.left_mem hc
    · exact Set.disjoint_left.mp hdAC hstep.rung₂.left_mem hc
  have hvBC : VertexAnticomplete G v (B ∪ C) := by
    rintro x (hx | hx)
    · exact hvB x hx
    · exact hvC x hx
  obtain ⟨x₀, hx₀mem, hx₀adj⟩ := hvAC
  have hx₀A : x₀ ∈ A := by
    rcases hx₀mem with h | h
    · exact h
    · exact absurd hx₀adj (hvC x₀ h)
  have hcomplete : VertexComplete G v A := by
    by_contra hcon
    have hcon' : ¬ ∀ x ∈ A, G.Adj v x := hcon
    push Not at hcon'
    obtain ⟨a, haA, hna⟩ := hcon'
    have hXY : {y : V | y ∈ A ∧ G.Adj v y} ∪ {y : V | y ∈ A ∧ ¬ G.Adj v y} = A := by
      ext y
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro hy
        by_cases hadj : G.Adj v y
        · exact Or.inl ⟨hy, hadj⟩
        · exact Or.inr ⟨hy, hadj⟩
    have hdisj : Disjoint {y : V | y ∈ A ∧ G.Adj v y} {y : V | y ∈ A ∧ ¬ G.Adj v y} := by
      rw [Set.disjoint_left]
      rintro y ⟨-, h1⟩ ⟨-, h2⟩
      exact h2 h1
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hend₁, hend₂⟩ :=
      hS.exists_step_of_partition {y : V | y ∈ A ∧ G.Adj v y} {y : V | y ∈ A ∧ ¬ G.Adj v y}
        (Or.inl hXY) hdisj ⟨x₀, hx₀A, hx₀adj⟩ ⟨a, haA, hna⟩
    have hadj₁ : G.Adj v a₁ := by
      rcases hend₁ with h | h
      · exact h.2
      · exact absurd h.1 (Set.disjoint_right.mp hdAB hstep.rung₁.right_mem)
    have hnadj₂ : ¬ G.Adj v a₂ := by
      rcases hend₂ with h | h
      · exact h.2
      · exact absurd h.1 (Set.disjoint_right.mp hdAB hstep.rung₂.right_mem)
    have ha₁mem : a₁ ∈ R₁ := (isPathFrom_ends_mem hstep.rung₁.isPathFrom).1
    exact hnadj₂ (hstep_ends a₁ R₁ b₁ a₂ R₂ b₂ hstep ⟨a₁, Or.inl ha₁mem, hadj₁⟩).2.1
  exact ⟨hv, hcomplete, hvBC⟩

end PaperLib.PerfectGraph
