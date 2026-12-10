/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Neighbourhood
import Mathlib.Tactic.TypeStar

/-!
# Components of a union of anticomplete sets

If `S` and `T` are disjoint nonempty sets with no edges between them, then `S ∪ T` is not connected.
Moreover `S ∪ T` has a component inside `S` and a component inside `T`. This small fact is used for
skew partitions and in the proof about complete edges of paths.

## Main results

* `not_connectedSet_union_and_components_of_anticomplete`: the union is not connected and has a
  component on each side

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `S` and `T` are disjoint, nonempty and anticomplete, then `S ∪ T` is not connected. Moreover
`S ∪ T` has a component contained in `S` and a component contained in `T`. -/
theorem not_connectedSet_union_and_components_of_anticomplete
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (S T : Set V)
    (hdisjoint : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty)
    (hanticomplete : H.IsAntiCompleteBetween S T) :
    ¬ ConnectedSet H (S ∪ T) ∧
      ∃ C_S C_T : Set V,
        IsComponent H (S ∪ T) C_S ∧ C_S ⊆ S ∧
        IsComponent H (S ∪ T) C_T ∧ C_T ⊆ T := by
  have := Fintype.ofFinite V
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hT
  have hnotConnected : ¬ ConnectedSet H (S ∪ T) := by
    intro hconnected
    have hsub : S ∪ T ⊆ S :=
      connectedSet_subset_of_anticomplete
        hanticomplete hconnected (Set.Subset.rfl) (Or.inl hs) hs
    exact Set.disjoint_left.mp hdisjoint (hsub (Or.inr ht)) ht
  obtain ⟨C_S, hC_S, hsC_S⟩ :=
    exists_isComponent_mem H (S ∪ T)
        (Or.inl hs)
  obtain ⟨C_T, hC_T, htC_T⟩ :=
    exists_isComponent_mem H (S ∪ T)
        (Or.inr ht)
  have hC_S_sub : C_S ⊆ S :=
    connectedSet_subset_of_anticomplete
      hanticomplete hC_S.2.1 hC_S.1 hsC_S hs
  have hanticomplete_symm : H.IsAntiCompleteBetween T S := by
    intro y hy x hx hadj
    exact hanticomplete hx hy hadj.symm
  have hC_T_union : C_T ⊆ T ∪ S := by
    intro x hx
    exact (hC_T.1 hx).symm
  have hC_T_sub : C_T ⊆ T :=
    connectedSet_subset_of_anticomplete
      hanticomplete_symm hC_T.2.1 hC_T_union htC_T ht
  exact ⟨hnotConnected, C_S, C_T, hC_S, hC_S_sub, hC_T, hC_T_sub⟩

end PaperLib.PerfectGraph
