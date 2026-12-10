/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoCompleteVertex.Descent
import Mathlib.Tactic.TypeStar

/-!
# No vertex complete to a wheel system

Let `(z, A₀)` be a frame with a wheel system `x₀, …, x_s` in a graph of the class `F₉` with no
balanced skew partition. Then no vertex outside `{z, x₀, …, x_s}` is complete to this set and has a
neighbour in `A_s`. A smallest counterexample is lowered by the descent step.

## Main results

* `no_complete_vertex_adj_wheelSystemA`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₉` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Then no vertex `y` outside `{z, x₀, …, x_s}` is complete to `{z, x₀,
…, x_s}` and has a neighbour in `A_s`. This is statement 23.3 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem no_complete_vertex_adj_wheelSystemA [Finite V] (G : SimpleGraph V) (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (s : ℕ) (hws : IsWheelSystem G z A₀ x s) :
    ¬ ∃ y : V,
        y ∉ insert z (wheelSystemX x s) ∧
        VertexComplete G y (insert z (wheelSystemX x s)) ∧
        (∃ a ∈ wheelSystemA G z A₀ x s, G.Adj y a) := by
  classical
  have := Fintype.ofFinite V
  -- Strong induction on the height over all frames and wheel systems.
  have main : ∀ n : ℕ, ∀ (z' : V) (A' : Set V) (x' : ℕ → V),
      IsFrame G z' A' → IsWheelSystem G z' A' x' n →
      ¬ ∃ y : V,
          y ∉ insert z' (wheelSystemX x' n) ∧
          VertexComplete G y (insert z' (wheelSystemX x' n)) ∧
          (∃ a ∈ wheelSystemA G z' A' x' n, G.Adj y a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z' A' x' hf hw
      rintro ⟨y, hy₁, hy₂, hy₃⟩
      obtain ⟨r, -, hrn, hfr, hwr, hz₁, hz₂, hz₃⟩ :=
        exists_lower_height_configuration G hG hbsp z' A' hf x' n hw y hy₁ hy₂
            hy₃
      exact ih r hrn y A' x' hfr hwr ⟨z', hz₁, hz₂, hz₃⟩
  exact main s z A₀ x hframe hws

end PaperLib.PerfectGraph
