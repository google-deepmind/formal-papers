/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Anticomponents of a set that is not anticonnected

Let `B₁` be an anticomponent of a set `B`. This file proves four facts about it. `B₁` is complete to
`B \ B₁`. If `B` is not anticonnected, then `B₁` and `B \ B₁` are nonempty, and the largest clique
in `B₁` is smaller than the largest clique in `B`. They are used for the side `B` of a skew
partition in the proof that a minimum imperfect graph has no balanced skew partition.

## Main results

* `complete_sdiff_of_isAnticomponent`: `B₁` is complete to `B \ B₁`
* `cliqueNum_lt_of_isAnticomponent`: `ω(B₁) < ω(B)`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- An anticomponent `B₁` of `B` is complete to `B \ B₁`: every vertex of `B₁` is adjacent to every
vertex of `B \ B₁`. -/
theorem complete_sdiff_of_isAnticomponent {V : Type*} [Finite V] (G : SimpleGraph V)
    {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁) :
    G.IsCompleteBetween B₁ (B \ B₁) := by
  classical
  have := Fintype.ofFinite V
  intro x hx y hy
  by_contra hadj
  -- otherwise `y` is a `Gᶜ`-neighbour of `x ∈ B₁`, so `B₁ ∪ {y}` is anticonnected
  have hxy : y ≠ x := fun h => hy.2 (h ▸ hx)
  have hcadj : Gᶜ.Adj y x := ⟨hxy, fun h => hadj h.symm⟩
  have hcon : ConnectedSet Gᶜ (B₁ ∪ {y}) :=
    connectedSet_union_singleton
      hB₁.2.1 ⟨x, hx, hcadj⟩
  -- ... and maximality of the anticomponent collapses it back onto `B₁`
  have heq : B₁ ∪ {y} = B₁ :=
    hB₁.2.2 (B₁ ∪ {y}) Set.subset_union_left
      (Set.union_subset hB₁.1 (Set.singleton_subset_iff.mpr hy.1)) hcon
  exact hy.2 (heq ▸ (Set.mem_union_right _ rfl))

/-- If `B` is not anticonnected, then an anticomponent `B₁` of `B` is a proper subset of `B`. -/
theorem sdiff_nonempty_of_isAnticomponent {V : Type*} [Finite V] (G : SimpleGraph V)
    {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁) (hB : ¬ AnticonnectedSet G B) :
    (B \ B₁).Nonempty := by
  classical
  have := Fintype.ofFinite V
  rw [Set.nonempty_iff_ne_empty]
  intro h
  rw [Set.sdiff_eq_empty] at h
  -- `B ⊆ B₁ ⊆ B` would make `B = B₁` anticonnected
  exact hB (Set.Subset.antisymm h hB₁.1 ▸ hB₁.2.1)

/-- If `B` is not anticonnected, then every anticomponent of `B` is nonempty. -/
theorem nonempty_of_isAnticomponent {V : Type*} [Finite V] (G : SimpleGraph V)
    {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁) (hB : ¬ AnticonnectedSet G B) :
    B₁.Nonempty := by
  classical
  have := Fintype.ofFinite V
  refine nonempty_of_isComponent Gᶜ ?_ hB₁
  -- `B` is nonempty, since `∅` is anticonnected
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hB (fun a _ => absurd a.2 (Set.notMem_empty _))

private theorem one_le_cliqueNum {V : Type*} [Finite V] (G : SimpleGraph V)
    {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁) (hB : ¬ AnticonnectedSet G B) :
    1 ≤ (G.induce B₁).cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨v, hv⟩ := nonempty_of_isAnticomponent G hB₁ hB
  have := card_le_cliqueNum_induce
    (K := ({v} : Finset V)) G (by simpa using hv) (by simp)
  simpa using this

/-- If `B` is not anticonnected and `B₁` is an anticomponent of `B`, then `ω(B₁) < ω(B)`. To see
this, add to a largest clique of `B₁` any vertex of `B \ B₁`, which is complete to `B₁`. -/
theorem cliqueNum_lt_of_isAnticomponent {V : Type*} [Finite V] (G : SimpleGraph V)
    {B B₁ : Set V} (hB₁ : IsAnticomponent G B B₁) (hB : ¬ AnticonnectedSet G B) :
    (G.induce B₁).cliqueNum < (G.induce B).cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨y, hy⟩ := sdiff_nonempty_of_isAnticomponent G hB₁ hB
  obtain ⟨K, hKB₁, hK, hcard⟩ :=
    exists_clique_card_eq_cliqueNum G B₁
  have hyK : y ∉ K := fun h => hy.2 (hKB₁ (by simpa using h))
  have hcompl := complete_sdiff_of_isAnticomponent G hB₁
  -- `y` is complete to `B₁ ⊇ K`, so `insert y K` is a clique of `B`
  have hins : G.IsClique ((↑(insert y K) : Set V)) := by
    rintro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (hcompl (hKB₁ (by simpa using hb)) hy).symm
    · rcases hb with rfl | hb
      · exact hcompl (hKB₁ (by simpa using ha)) hy
      · exact hK (by simpa using ha) (by simpa using hb) hab
  have hsub : (↑(insert y K) : Set V) ⊆ B := by
    intro z hz
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
    rcases hz with rfl | hz
    · exact hy.1
    · exact hB₁.1 (hKB₁ (by simpa using hz))
  have hle := card_le_cliqueNum_induce
    G hsub hins
  rw [Finset.card_insert_of_notMem hyK, hcard] at hle
  omega

end PaperLib.PerfectGraph
