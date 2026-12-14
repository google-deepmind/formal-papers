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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# The first two vertices of an antipath

Deleting the first two vertices of an antipath leaves an anticonnected set. The first vertex is
complete to it and the second is not.

## Main results

* `head_pair_facts`: the facts about the first two vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Deleting the first two vertices leaves an anticonnected set. The first
vertex is complete to this set, and the second is not. -/
theorem head_pair_facts {G : SimpleGraph V} {x₁ x₂ : V} {R : List V}
    (h : IsPathList Gᶜ (x₁ :: x₂ :: R)) (hR : R ≠ []) :
    AnticonnectedSet G {v | v ∈ R} ∧
      x₁ ≠ x₂ ∧ x₁ ∉ R ∧ x₂ ∉ R ∧ ¬ G.Adj x₁ x₂ ∧
      VertexComplete G x₁ {v | v ∈ R} ∧
      ¬ VertexComplete G x₂ {v | v ∈ R} := by
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hx₁x₂ : ¬ G.Adj x₁ x₂ := by
    have ha := path_adj_succ h (i := 0) (by simp)
    exact ((SimpleGraph.compl_adj _ _ _).mp ha).2
  refine ⟨?_, hnd.1.1, hnd.1.2, hnd.2.1, hx₁x₂, ?_, ?_⟩
  · have hc := (isChain_of_isPathList h).drop 2
    exact connectedSet_setOf_mem_of_isChain (by simpa using hc)
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hne : x₁ ≠ R[k] := fun he => hnd.1.2 (he ▸ List.getElem_mem hk)
    have hno := path_not_adj_of_gap h
      (i := 0) (j := k+2) (by simp) (by simp only [List.length_cons]; omega)
      (by omega) (by omega)
    have hno' : ¬ Gᶜ.Adj x₁ R[k] := by simpa using hno
    by_contra hn
    exact hno' ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hn⟩)
  · intro hc
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_ne_nil hR
    have ha := path_adj_succ h (i := 1) (by simp)
    exact ((SimpleGraph.compl_adj _ _ _).mp ha).2 (hc v (by simp))

end PaperLib.PerfectGraph
