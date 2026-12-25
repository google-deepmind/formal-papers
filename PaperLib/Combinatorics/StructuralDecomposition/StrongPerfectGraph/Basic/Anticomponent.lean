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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar

/-!
# Anticomponents of a set that is not anticonnected

Let `B₁` be an anticomponent of a set `B`. This file proves that `B₁` is complete to `B \ B₁`. If
`B` is not anticonnected, then `B₁` is nonempty, and the largest clique in `B₁` is smaller than the
largest clique in `B`.

## Main results

* `IsAnticomponent.complete_sdiff`: `B₁` is complete to `B \ B₁`
* `IsAnticomponent.vertexComplete_of_notMem`: a vertex of `B \ B₁` is complete to `B₁`
* `AnticonnectedSet.isAnticomponent_union`, `not_anticonnectedSet_union_of_complete`: the
  anticomponents of a union of two sets complete to each other
* `IsAnticomponent.cliqueNum_lt`: `ω(B₁) < ω(B)`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The anticomponents of `A` in the complement are the components of `A`. -/
theorem isAnticomponent_compl {A C : Set V} : IsAnticomponent Gᶜ A C ↔ IsComponent G A C := by
  rw [IsAnticomponent, compl_compl]

/-- An anticomponent `B₁` of `B` is complete to `B \ B₁`: every vertex of `B₁` is adjacent to every
vertex of `B \ B₁`. -/
theorem IsAnticomponent.complete_sdiff {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁) :
    G.IsCompleteBetween B₁ (B \ B₁) := by
  intro x hx y hy
  by_contra hadj
  exact hy.2 (IsComponent.mem_of_adj hB₁ hx hy.1 ⟨fun h => hy.2 (h ▸ hx), hadj⟩)

/-- A vertex of `B` outside an anticomponent `B₁` of `B` is `B₁`-complete. -/
theorem IsAnticomponent.vertexComplete_of_notMem {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁)
    {u : V} (hu : u ∈ B) (hnu : u ∉ B₁) : VertexComplete G u B₁ :=
  fun _ hy => (hB₁.complete_sdiff hy ⟨hu, hnu⟩).symm

/-- A nonempty anticonnected set `S` is an anticomponent of `S ∪ T` for every set `T` complete to
`S`. -/
theorem AnticonnectedSet.isAnticomponent_union {S T : Set V} (hS : AnticonnectedSet G S)
    (hSne : S.Nonempty) (h : G.IsCompleteBetween S T) : IsAnticomponent G (S ∪ T) S :=
  hS.isComponent_self.of_split hSne rfl (anticomplete_compl_of_complete h)

/-- The union of two nonempty sets that are complete to each other is not anticonnected. -/
theorem not_anticonnectedSet_union_of_complete {S T : Set V} (h : G.IsCompleteBetween S T)
    (hS : S.Nonempty) (hT : T.Nonempty) : ¬ AnticonnectedSet G (S ∪ T) :=
  have ⟨_, hs⟩ := hS
  have ⟨_, ht⟩ := hT
  not_anticonnectedSet_of_meets subset_rfl h (Or.inl hs) hs (Or.inr ht) ht

/-- If `B` is not anticonnected and `B₁` is an anticomponent of `B`, then `ω(B₁) < ω(B)`. To see
this, add to a largest clique of `B₁` any vertex of `B \ B₁`, which is complete to `B₁`. -/
theorem IsAnticomponent.cliqueNum_lt [Finite V] {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁)
    (hB : ¬ AnticonnectedSet G B) : (G.induce B₁).cliqueNum < (G.induce B).cliqueNum := by
  classical
  obtain ⟨y, hy⟩ := IsComponent.sdiff_nonempty hB₁ hB
  obtain ⟨K, hKB₁, hK, hcard⟩ := exists_clique_card_eq_cliqueNum G B₁
  -- `y` is complete to `B₁ ⊇ K`, so `insert y K` is a clique of `B`
  have hins : G.IsClique (↑(insert y K) : Set V) := by
    rw [Finset.coe_insert]
    exact hK.insert fun b hb _ => hB₁.vertexComplete_of_notMem hy.1 hy.2 b (hKB₁ hb)
  have hsub : (↑(insert y K) : Set V) ⊆ B := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hy.1 (hKB₁.trans hB₁.subset)
  have hle := card_le_cliqueNum_induce G hsub hins
  rw [Finset.card_insert_of_notMem fun h => hy.2 (hKB₁ h), hcard] at hle
  omega

end PaperLib.PerfectGraph
