/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# A path with interior in a connected set

Let `S` be connected and let `u, v ∉ S` each have a neighbour in `S`. This file finds an induced
path from `u` to `v` whose interior lies in `S`. It also gives the form where every vertex of the
path is `u`, `v` or in `S`.

## Main results

* `exists_path_interior_subset`: the path
* `exists_path_mem_of_interior_in`: the other form

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `S` is connected and `u, v` each have a neighbour in `S`, then there is a path from `u`
to `v` whose interior lies in `S`. This has the same statement as `exists_path_interior_in`. -/
theorem exists_path_interior_subset {S : Set V} (hS : ConnectedSet G S) {u v : V}
    (hu : ∃ x ∈ S, G.Adj u x) (hv : ∃ x ∈ S, G.Adj v x) :
    ∃ q : List V, IsPathFrom G q u v ∧ ∀ w ∈ interior q, w ∈ S := by
  obtain ⟨a, haS, hua⟩ := hu
  obtain ⟨b, hbS, hvb⟩ := hv
  have h1 : ConnectedSet G (S ∪ {u}) :=
    connectedSet_union_singleton hS ⟨a, haS, hua⟩
  have h2 : ConnectedSet G ((S ∪ {u}) ∪ {v}) :=
    connectedSet_union_singleton h1 ⟨b, Or.inl hbS, hvb⟩
  have humem : u ∈ (S ∪ {u}) ∪ {v} := Or.inl (Or.inr rfl)
  have hvmem : v ∈ (S ∪ {u}) ∪ {v} := Or.inr rfl
  obtain ⟨q, hq, hqmem⟩ := exists_isPathFrom_of_connected h2 humem hvmem
  refine ⟨q, hq, ?_⟩
  intro w hw
  rw [mem_interior_iff_of_pathFrom hq] at hw
  obtain ⟨hwq, hwu, hwv⟩ := hw
  rcases hqmem w hwq with h | h
  · rcases h with h | h
    · exact h
    · exact absurd h hwu
  · exact absurd h hwv

/-- The same statement with the interior condition packaged as: every vertex of the path is
`u`, `v`, or in `S`. This is the form most call sites destructure. -/
theorem exists_path_mem_of_interior_in {S : Set V} (hS : ConnectedSet G S) {u v : V}
    (hu : ∃ x ∈ S, G.Adj u x) (hv : ∃ x ∈ S, G.Adj v x) :
    ∃ q : List V, IsPathFrom G q u v ∧ (∀ w ∈ q, w = u ∨ w = v ∨ w ∈ S) := by
  obtain ⟨q, hq, hint⟩ := exists_path_interior_subset hS hu hv
  refine ⟨q, hq, ?_⟩
  intro w hw
  by_cases hwu : w = u
  · exact Or.inl hwu
  by_cases hwv : w = v
  · exact Or.inr (Or.inl hwv)
  · exact Or.inr (Or.inr (hint w
      ((mem_interior_iff_of_pathFrom hq).mpr ⟨hw, hwu, hwv⟩)))

end PaperLib.PerfectGraph
