/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# Moving the last term of a diamond to the hub

Let `x₀, …, x_{n+4}` be a `Y`-diamond. A common step moves the last term to the hub. The sequence
`x₀, …, x_{n+3}` and the hub `Y ∪ {x_{n+4}}` always satisfy the conditions that diamonds and squares
share, because `x_{n+4}` is not adjacent to `x_{n+3}`. If `x_{n+3}` is `X_{n+1}`-complete and has a
neighbour in `A_{n+1}`, then they form a diamond.

## Main results

* `IsYDiamond.not_adj_last`: the last two terms of a diamond are not adjacent
* `IsYDiamond.isYWheelSystem_union`: the shared conditions for the shorter sequence
* `IsYDiamond.union_singleton`: the shorter diamond

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ} {Y : Set V}

/-- In a `Y`-diamond `x₀, …, x_{n+2}`, the last two terms are not adjacent. The last term is
`Xₙ`-complete. If it were adjacent to `x_{n+1}`, then it would be `X_{n+1}`-complete, but no term of
a wheel system is complete to the earlier ones. -/
theorem IsYDiamond.not_adj_last (hd : IsYDiamond G z A₀ x (n + 2) Y) :
    ¬ G.Adj (x (n + 2)) (x (n + 1)) :=
  fun h => hd.isWheelSystem.not_vertexComplete (n + 2) (by omega) le_rfl
    (vertexComplete_wheelSystemX_of_adj le_rfl hd.vertexComplete_last h)

/-- If `x₀, …, x_{n+4}` is a `Y`-diamond, then `x₀, …, x_{n+3}` and the hub `Y ∪ {x_{n+4}}` satisfy
the conditions of `IsYWheelSystem`. -/
theorem IsYDiamond.isYWheelSystem_union (hd : IsYDiamond G z A₀ x (n + 4) Y) :
    IsYWheelSystem G z A₀ x (n + 3) (Y ∪ {x (n + 4)}) :=
  IsPartialHub.isYWheelSystem
    { isWheelSystem := hd.isWheelSystem.truncate (by omega) (Nat.le_succ _)
      nonempty := hd.nonempty.mono Set.subset_union_left
      anticonnected := hd.anticonnected.union_singleton hd.not_vertexComplete_last
      vertexComplete_lt := fun i hi => vertexComplete_union_singleton.mpr
        ⟨hd.vertexComplete_lt i (hi.trans (Nat.lt_succ_self _)),
          (hd.vertexComplete_last (x i) (self_mem_wheelSystemX x (Nat.le_of_lt_succ hi))).symm⟩
      not_vertexComplete_last := fun h =>
        hd.not_adj_last (vertexComplete_union_singleton.mp h).2.symm }
    (fun h => h.elim hd.notMem.1 (hd.isWheelSystem.ne_z _ le_rfl).symm) (by omega)

/-- Let `x₀, …, x_{n+4}` be a `Y`-diamond. If `x_{n+3}` is `X_{n+1}`-complete and has a neighbour in
`A_{n+1}`, then `x₀, …, x_{n+3}` is a `Y ∪ {x_{n+4}}`-diamond. -/
theorem IsYDiamond.union_singleton (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hX : VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1)))
    (hA : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a) :
    IsYDiamond G z A₀ x (n + 3) (Y ∪ {x (n + 4)}) :=
  ⟨hd.isYWheelSystem_union, hX, hA⟩

end PaperLib.PerfectGraph
