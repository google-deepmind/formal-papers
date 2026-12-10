/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import Mathlib.Tactic.TypeStar

/-!
# An optimal wheel with few complete edges

A wheel is optimal if its hub cannot be enlarged to the hub of another wheel. Many proofs start by
choosing an optimal wheel `(C, Y)` such that `C` has as few `Y`-complete edges as possible. This
file defines the count of `Y`-complete rim edges and shows that such a choice exists when `G` has a
wheel.

## Main definitions

* `yEdgeCount`: the number of complete rim edges

## Main results

* `exists_optimal_wheel`: the choice

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The number of `Y`-complete edges with both ends on `C`. -/
@[expose] noncomputable def yEdgeCount (G : SimpleGraph V) (Y : Set V) (C : List V) : ℕ :=
  {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ C, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard

/-- Unfolding the count of `Y`-complete edges. -/
theorem yEdgeCount_def (G : SimpleGraph V) (Y : Set V) (C : List V) :
    yEdgeCount G Y C =
      {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ C, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard := rfl

/-- If `G` has a wheel, then it has an optimal wheel `(C, Y)` such that every wheel `(C', Y)` with
the same hub has at least as many `Y`-complete edges as `C`. The hub is chosen first, then the rim.
-/
theorem exists_optimal_wheel [Finite V] (G : SimpleGraph V)
    (hex : ∃ (C : List V) (Y : Set V), IsWheel G C Y) :
    ∃ (C : List V) (Y : Set V), OptimalWheel G C Y ∧
      ∀ C' : List V, IsWheel G C' Y → yEdgeCount G Y C ≤ yEdgeCount G Y C' := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨C₁, Y₁⟩, hw₁, hmaxY⟩ :=
    exists_max_nat (fun t : List V × Set V => IsWheel G t.1 t.2) (fun t => t.2.ncard)
      (Nat.card V) (fun t _ => ncard_le_card t.2)
      (by obtain ⟨C, Y, h⟩ := hex; exact ⟨⟨C, Y⟩, h⟩)
  obtain ⟨C, hwC, hminC⟩ :=
    exists_min_nat (fun C' : List V => IsWheel G C' Y₁) (fun C' => yEdgeCount G Y₁ C')
      ⟨C₁, hw₁⟩
  refine ⟨C, Y₁, ⟨hwC, ?_⟩, fun C' hw' => hminC C' hw'⟩
  rintro ⟨C', Y', hw', hss⟩
  have h1 := hmaxY ⟨C', Y'⟩ hw'
  have h2 : Y₁.ncard < Y'.ncard := Set.ncard_lt_ncard hss (Set.toFinite _)
  simp only at h1
  omega

end PaperLib.PerfectGraph
