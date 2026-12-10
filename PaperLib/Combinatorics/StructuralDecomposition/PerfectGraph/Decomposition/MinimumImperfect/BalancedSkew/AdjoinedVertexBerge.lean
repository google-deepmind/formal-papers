/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AdjoinVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.BalancedSkew.AntiholeThroughNewVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.BalancedSkew.HoleThroughNewVertex
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Adjoining a vertex keeps the graph Berge

Let `(A, B)` be a balanced pair with `A ∪ B` equal to the whole vertex set, and let `B₁` be an
anticomponent of `B`. This file shows that adding to a Berge graph a new vertex whose neighbours are
exactly the vertices of `B₁` gives a Berge graph. An odd hole or odd antihole that avoids the new
vertex comes from the old graph, and the two cases through the new vertex are handled in separate
files. This is the first step in the proof that a minimum imperfect graph has no balanced skew
partition.

## Main results

* `berge_adjoinVertex`: the new graph is Berge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge, let `(A, B)` be a balanced pair with `A ∪ B` the whole vertex set, and let
`B₁` be an anticomponent of `B`. Then the graph obtained from `G` by adding a new vertex adjacent
exactly to `B₁` is Berge. -/
theorem berge_adjoinVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G) {A B B₁ : Set V}
    (hAB : A ∪ B = Set.univ) (hbal : Balanced G A B)
    (hB₁ : IsAnticomponent G B B₁) :
    IsBerge (adjoinVertex G B₁) := by
  have := Fintype.ofFinite V
  classical
  refine .of_forall_isHoleList ?_ ?_
  · -- an odd hole of `G'`
    intro c hc
    by_cases hz : (Sum.inr () : V ⊕ Unit) ∈ c
    · -- an odd hole through `z`
      exact even_holeLength_adjoinVertex hAB hbal hB₁ hc hz
    · -- the hole avoids `z`, so it *is* a hole of `G`, and `G` is Berge
      obtain ⟨ℓ, hℓ, hℓlen⟩ := exists_eq_map_inl (fun x hx heq => hz (heq ▸ hx))
      have hGℓ : IsHoleList G ℓ := (isHoleList_map_inl G B₁ ℓ).mpr (hℓ ▸ hc)
      have e : holeLength c = holeLength ℓ := by
        simp only [holeLength]
        omega
      rw [e]
      exact hG.even_of_isHoleList hGℓ
  · -- an odd antihole of `G'`
    intro c hc
    by_cases hz : (Sum.inr () : V ⊕ Unit) ∈ c
    · -- an odd antihole through `z`
      exact even_holeLength_compl_adjoinVertex hAB hbal hB₁ hc hz
    · obtain ⟨ℓ, hℓ, hℓlen⟩ := exists_eq_map_inl (fun x hx heq => hz (heq ▸ hx))
      have hGℓ : IsHoleList Gᶜ ℓ := (isHoleList_compl_map_inl G B₁ ℓ).mpr (hℓ ▸ hc)
      have e : holeLength c = holeLength ℓ := by
        simp only [holeLength]
        omega
      rw [e]
      exact hG.even_of_isHoleList_compl hGℓ

end PaperLib.PerfectGraph
