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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.TypeStar

/-!
# Dominant vertices

A vertex is dominant for two sets if it misses at most one vertex of each. This file defines
dominant vertices and anticonnected sets of dominant vertices, and it gives two facts about maximal
sets of this kind.

## Main definitions

* `IsDominantFor`: dominant vertices
* `IsDominantSet`: anticonnected sets of dominant vertices

## Main results

* `IsDominantFor.exists_maximal_isDominantSet`: every dominant vertex lies in a maximal dominant set
* `mem_of_maximal_isDominantSet`: a dominant vertex outside a maximal dominant set is complete to it

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

/-- The vertex `v` is nonadjacent to at most one vertex of `N₁` and to at most one vertex of `N₂`.
-/
@[expose] def IsDominantFor {V : Type*} (G : SimpleGraph V) (N₁ N₂ : Set V) (v : V) : Prop :=
  (N₁ \ G.neighborSet v).Subsingleton ∧ (N₂ \ G.neighborSet v).Subsingleton

/-- The set `Y` is anticonnected, and all its vertices are dominant for `N₁` and `N₂`. -/
@[expose] def IsDominantSet {V : Type*} (G : SimpleGraph V) (N₁ N₂ Y : Set V) : Prop :=
  AnticonnectedSet G Y ∧ ∀ y ∈ Y, IsDominantFor G N₁ N₂ y

variable {V : Type*} {G : SimpleGraph V} {N₁ N₂ Y : Set V} {v : V}

/-- A dominant vertex for `N₁` and `N₂` is dominant for `N₂` and `N₁`. -/
theorem IsDominantFor.symm (h : IsDominantFor G N₁ N₂ v) : IsDominantFor G N₂ N₁ v :=
  And.symm h

/-- A set is dominant for `N₁` and `N₂` exactly when it is dominant for `N₂` and `N₁`. -/
theorem isDominantSet_comm : IsDominantSet G N₁ N₂ = IsDominantSet G N₂ N₁ :=
  funext fun _ => propext (and_congr_right' (forall₂_congr fun _ _ => and_comm))

/-- Every dominant vertex lies in a maximal dominant set. -/
theorem IsDominantFor.exists_maximal_isDominantSet [Finite V] (hv : IsDominantFor G N₁ N₂ v) :
    ∃ Y, v ∈ Y ∧ Maximal (IsDominantSet G N₁ N₂) Y := by
  obtain ⟨Y, hvY, hY⟩ := (Set.toFinite {Z | IsDominantSet G N₁ N₂ Z}).exists_le_maximal
    (a := {v}) ⟨anticonnectedSet_singleton v, fun y hy => hy ▸ hv⟩
  exact ⟨Y, hvY rfl, hY⟩

/-- A dominant vertex that is not complete to a maximal dominant set belongs to the set. -/
theorem mem_of_maximal_isDominantSet (hY : Maximal (IsDominantSet G N₁ N₂) Y)
    (hv : IsDominantFor G N₁ N₂ v) (hvY : ¬ VertexComplete G v Y) : v ∈ Y := by
  refine (hY.eq_of_subset ⟨hY.prop.1.union_singleton hvY, ?_⟩
    Set.subset_union_left).symm ▸ Or.inr rfl
  rintro z (hz | rfl)
  exacts [hY.prop.2 z hz, hv]

section Examples

/-- The vertex `0` is adjacent to `1`, `3` and `4`, and there are no other edges. -/
private def dominantWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (0, 3), (0, 4)]

private instance : DecidableRel dominantWitness.Adj := fun x y => by
  unfold dominantWitness; infer_instance

/-- The vertex `0` is dominant for `{1, 2}` and `{3, 4}`, since it misses only the vertex `2`. -/
private theorem isDominantFor_dominantWitness : IsDominantFor dominantWitness {1, 2} {3, 4} 0 := by
  constructor <;> intro x hx y hy <;> revert x y <;> decide

/-- The set `{0}` is dominant for `{1, 2}` and `{3, 4}`, since it is anticonnected and `0` is
dominant. -/
example : IsDominantSet dominantWitness {1, 2} {3, 4} {0} :=
  ⟨anticonnectedSet_singleton 0, fun _ hy => hy ▸ isDominantFor_dominantWitness⟩

end Examples

end PaperLib.PerfectGraph
