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
import Mathlib.Tactic.TypeStar

/-!
# A separation when there is no link

This file shows that if no connected set outside `Z` has neighbours in both `S` and `T`, then the
vertices outside `Z` split into two anticomplete sets, one containing `S` and the other `T`.

## Main results

* `exists_anticomplete_partition_of_no_link`: with no link, the rest splits into two anticomplete
  parts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Let `S` and `T` be disjoint sets outside `Z`, and suppose no connected set outside `Z` has a
neighbour in `S` and a neighbour in `T`. Then the complement of `Z` is the union of two disjoint
anticomplete sets `L` and `M` with `S ⊆ L` and `T ⊆ M`. -/
theorem exists_anticomplete_partition_of_no_link [Finite V] (G : SimpleGraph V) (Z S T : Set V)
    (hSZ : ∀ x ∈ S, x ∉ Z) (hTZ : ∀ x ∈ T, x ∉ Z) (hST : Disjoint S T)
    (hno : ∀ F : Set V, ConnectedSet G F → (∀ x ∈ F, x ∉ Z) →
      (∃ s ∈ S, ∃ f ∈ F, G.Adj s f) → (∃ t ∈ T, ∃ f ∈ F, G.Adj t f) → False) :
    ∃ L M : Set V, L ∪ M = Zᶜ ∧ Disjoint L M ∧ G.IsAntiCompleteBetween L M ∧ S ⊆ L ∧ T ⊆ M := by
  have := Fintype.ofFinite V
  classical
  -- `L` is the union of the components of `Zᶜ` that meet `S`.
  set L : Set V := {x : V | ∃ C : Set V, IsComponent G Zᶜ C ∧ (C ∩ S).Nonempty ∧ x ∈ C} with hL
  refine ⟨L, Zᶜ \ L, ?_, ?_, ?_, ?_, ?_⟩
  · -- `L ∪ (Zᶜ \ L) = Zᶜ`
    have hLsub : L ⊆ Zᶜ := by
      rintro x ⟨C, hC, -, hxC⟩
      exact hC.1 hxC
    rw [Set.union_sdiff_cancel' (le_refl L) hLsub]
  · exact Set.disjoint_sdiff_right
  · -- no edge between `L` and `Zᶜ \ L`
    rintro x ⟨C, hC, hCS, hxC⟩ y ⟨hyZ, hyL⟩ hadj
    obtain ⟨D, hD, hyD⟩ := exists_isComponent_mem G Zᶜ hyZ
    by_cases hCD : C = D
    · exact hyL ⟨C, hC, hCS, hCD ▸ hyD⟩
    · exact anticomplete_of_isComponent G hC hD hCD hxC hyD hadj
  · -- `S ⊆ L`
    intro s hs
    obtain ⟨C, hC, hsC⟩ :=
      exists_isComponent_mem G Zᶜ (Set.mem_compl (hSZ s hs))
    exact ⟨C, hC, ⟨s, hsC, hs⟩, hsC⟩
  · intro t ht
    refine ⟨Set.mem_compl (hTZ t ht), ?_⟩
    rintro ⟨C, hC, ⟨s, hsC, hsS⟩, htC⟩
    -- `s ≠ t` since `S` and `T` are disjoint
    have hst : s ≠ t := by
      rintro rfl
      exact Set.disjoint_left.mp hST hsS ht
    -- a connected set containing two distinct vertices gives each of them a neighbour in it
    have hnbr : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∃ f ∈ C, G.Adj a f := by
      intro a haC b hbC hab
      obtain ⟨w⟩ := hC.2.1 ⟨a, haC⟩ ⟨b, hbC⟩
      cases w with
      | nil => exact absurd rfl hab
      | cons hadj _ => exact ⟨_, Subtype.coe_prop _, hadj⟩
    exact hno C hC.2.1 (fun x hx => hC.1 hx)
      ⟨s, hsS, hnbr s hsC t htC hst⟩ ⟨t, ht, hnbr t htC s hsC (Ne.symm hst)⟩

end PaperLib.PerfectGraph
