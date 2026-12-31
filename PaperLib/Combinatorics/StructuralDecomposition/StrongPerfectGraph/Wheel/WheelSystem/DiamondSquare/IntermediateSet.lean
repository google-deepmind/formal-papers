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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Connected sets between two sets `Aᵢ`

The height `t` of a diamond or a square is at least four. In this folder it is written as `n + 4`,
so `A_{t-3}` and `A_{t-2}` are `A_{n+1}` and `A_{n+2}`. The proofs often take a connected set `S`
with `A_{n+1} ⊆ S ⊆ A_{n+2}`. This file defines these sets. Such a set has no neighbour of `z`, and
every term up to `x_{n+2}` has a neighbour in it.

## Main definitions

* `IsIntermediateSet`: a connected set between `A_{n+1}` and `A_{n+2}`

## Main results

* `IsIntermediateSet.exists_adj`: every vertex of `X_{n+2}` has a neighbour in the set
* `IsIntermediateSet.exists_adj_of_mem_succ`: when the same holds for `X_{n+3}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ} {S : Set V}

/-- The set `S` is connected and lies between `A_{n+1}` and `A_{n+2}`. -/
structure IsIntermediateSet (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (n : ℕ)
    (S : Set V) : Prop where
  /-- The set is connected. -/
  connectedSet : ConnectedSet G S
  /-- The set contains `A_{n+1}`. -/
  lower_subset : wheelSystemA G z A₀ x (n + 1) ⊆ S
  /-- The set is contained in `A_{n+2}`. -/
  subset_upper : S ⊆ wheelSystemA G z A₀ x (n + 2)

/-- The set `A_{n+1}` itself is connected and lies between `A_{n+1}` and `A_{n+2}`. -/
theorem IsFrame.isIntermediateSet_lower (hframe : IsFrame G z A₀) (x : ℕ → V) (n : ℕ) :
    IsIntermediateSet G z A₀ x n (wheelSystemA G z A₀ x (n + 1)) :=
  ⟨connectedSet_wheelSystemA hframe.nonempty, subset_rfl, wheelSystemA_mono (Nat.le_succ _)⟩

/-- The set `A_{n+2}` itself is connected and lies between `A_{n+1}` and `A_{n+2}`. -/
theorem IsFrame.isIntermediateSet_upper (hframe : IsFrame G z A₀) (x : ℕ → V) (n : ℕ) :
    IsIntermediateSet G z A₀ x n (wheelSystemA G z A₀ x (n + 2)) :=
  ⟨connectedSet_wheelSystemA hframe.nonempty, wheelSystemA_mono (Nat.le_succ _), subset_rfl⟩

/-- For a frame, `A_{n+1}` is the smallest connected set between `A_{n+1}` and `A_{n+2}`. -/
example (hframe : IsFrame G z A₀) :
    IsLeast {S | IsIntermediateSet G z A₀ x n S} (wheelSystemA G z A₀ x (n + 1)) :=
  ⟨hframe.isIntermediateSet_lower x n, fun _ hS => hS.lower_subset⟩

namespace IsIntermediateSet

/-- No vertex of the set is adjacent to `z`. -/
theorem not_adj_center (hS : IsIntermediateSet G z A₀ x n S) {s : V} (hs : s ∈ S) : ¬ G.Adj z s :=
  wheelSystemA_no_nbr (hS.subset_upper hs)

/-- The vertex `z` is not in the set. -/
theorem center_notMem (hS : IsIntermediateSet G z A₀ x n S)
    (hws : IsWheelSystem G z A₀ x (n + 4)) : z ∉ S :=
  fun h => hws.z_notMem_wheelSystemA (by omega) (hS.subset_upper h)

/-- No term is in the set. -/
theorem term_notMem (hS : IsIntermediateSet G z A₀ x n S) (hws : IsWheelSystem G z A₀ x (n + 4))
    {i : ℕ} (hi : i ≤ n + 4) : x i ∉ S :=
  fun h => hws.term_notMem_wheelSystemA hi (hS.subset_upper h)

/-- Every vertex of `X_{n+2}` has a neighbour in the set. -/
theorem exists_adj (hS : IsIntermediateSet G z A₀ x n S) (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x (n + 4)) {y : V} (hy : y ∈ wheelSystemX x (n + 2)) :
    ∃ s ∈ S, G.Adj y s :=
  hws.exists_nbr_of_mem_wheelSystemX hframe (Nat.succ_pos n) (by omega) hS.lower_subset hy

/-- If `x_{n+3}` has a neighbour in `A_{n+1}`, then every vertex of `X_{n+3}` has a neighbour in the
set. -/
theorem exists_adj_of_mem_succ (hS : IsIntermediateSet G z A₀ x n S) (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x (n + 4))
    (h1 : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a) {y : V}
    (hy : y ∈ wheelSystemX x (n + 3)) : ∃ s ∈ S, G.Adj y s := by
  rw [wheelSystemX_succ] at hy
  rcases hy with hy | rfl
  · exact hS.exists_adj hframe hws hy
  · exact h1.imp fun _ h => ⟨hS.lower_subset h.1, h.2⟩

/-- A vertex of `A_{n+2}` with a neighbour in the set can be added to it. -/
theorem union_singleton (hS : IsIntermediateSet G z A₀ x n S) {c : V}
    (hc : c ∈ wheelSystemA G z A₀ x (n + 2)) (hcS : ∃ s ∈ S, G.Adj c s) :
    IsIntermediateSet G z A₀ x n (S ∪ {c}) :=
  ⟨hS.connectedSet.union_singleton hcS, hS.lower_subset.trans Set.subset_union_left,
    Set.union_subset hS.subset_upper (Set.singleton_subset_iff.mpr hc)⟩

end IsIntermediateSet

end PaperLib.PerfectGraph
