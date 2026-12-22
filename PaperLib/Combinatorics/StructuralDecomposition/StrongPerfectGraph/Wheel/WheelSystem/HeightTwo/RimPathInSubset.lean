/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.RimPath
import Mathlib.Tactic.TypeStar

/-!
# From a wheel to a path

Given a wheel with hub `Y₀` whose rim lies in `{x₀, x₁, z} ∪ A`, deleting `z` from the rim gives a
path from `x₀` to `x₁` through `A`. The two complete rim edges at `z` are removed, and the parity of
complete edges keeps at least two others. This step needs the Berge hypothesis.

## Main results

* `exists_rim_path_of_inductive_wheel`: the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge and let `A` be a good set for `y`. Suppose `x₀`, `x₁` and `z` are
`Y₀`-complete, and some wheel with hub `Y₀` has `x₀`, `x₁` and `z` on its rim and its rim inside
`{x₀, x₁, z} ∪ A`. Then there is a path from `x₀` to `x₁` with interior in `A` that contains at
least two `Y₀`-complete edges. -/
theorem exists_rim_path_of_inductive_wheel [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (z : V)
    (A₀ : Set V)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2) (Y : Set V) (y : V)
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hx0 : VertexComplete G (x 0) (Y \ {y}))
    (hx1 : VertexComplete G (x 1) (Y \ {y}))
    (hcon : VertexComplete G z (Y \ {y}) ∧
      ∃ C : List V, IsWheel G C (Y \ {y}) ∧
        x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
        {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ A) :
    ∃ P : List V, IsPathFrom G P (x 0) (x 1) ∧
      (∀ w ∈ interior P, w ∈ A) ∧
      2 ≤ {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧
        EdgeComplete G (Y \ {y}) u v}.ncard := by
  classical
  obtain ⟨hz, C, hC, hx0C, hx1C, hzC, hsub⟩ := hcon
  have hne : x 0 ≠ x 1 := by
    intro he
    have := hws.inj 0 (by omega) 1 (by omega) he
    omega
  exact exists_path_of_wheel_through_vertex hG hC hzC hx0C hx1C hne
    (hws.adj 0 (by omega)) (hws.adj 1 (by omega))
    hz hx0 hx1 hsub (fun v hv => wheelSystemA_no_nbr (hA.1 hv))

end PaperLib.PerfectGraph
