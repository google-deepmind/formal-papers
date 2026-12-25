/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import Mathlib.Tactic.TypeStar

/-!
# The complement of a double split graph

Swapping the two halves `(a, b)` and `(c, d)` of a double split graph gives a double split graph
structure on its complement. This file proves that the complement of a double split graph is a
double split graph.

## Main results

* `IsDoubleSplitGraph.compl`: the complement is a double split graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `G` is a double split graph, then so is `Gᶜ`. -/
theorem IsDoubleSplitGraph.compl (h : IsDoubleSplitGraph G) : IsDoubleSplitGraph Gᶜ := by
  obtain ⟨m, n, a, b, c, d, hm, hn, hbij, hab, hcd, hAA, hCC, hAC⟩ := h
  -- different labels that are nonadjacent in `G` are adjacent in the complement
  have hadj : ∀ x y : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n), x ≠ y →
      ¬ G.Adj (Sum.elim (Sum.elim a b) (Sum.elim c d) x)
        (Sum.elim (Sum.elim a b) (Sum.elim c d) y) →
      Gᶜ.Adj (Sum.elim (Sum.elim a b) (Sum.elim c d) x)
        (Sum.elim (Sum.elim a b) (Sum.elim c d) y) :=
    fun _ _ hxy h => ⟨fun heq => hxy (hbij.1 heq), h⟩
  refine ⟨n, m, c, d, a, b, hn, hm, ?_, fun j => hadj (.inr (.inl j)) (.inr (.inr j)) (by simp)
    (hcd j), fun i h => h.2 (hab i), fun j j' hj => ?_, fun i i' hi => ?_, fun j i => ?_⟩
  · -- the relabelling is the old one after the swap of the two halves
    have hcomp : Sum.elim (Sum.elim c d) (Sum.elim a b)
        = Sum.elim (Sum.elim a b) (Sum.elim c d) ∘ Equiv.sumComm _ _ := by
      funext x
      rcases x with x | x <;> rfl
    rw [hcomp]
    exact hbij.comp (Equiv.sumComm _ _).bijective
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := hCC j j' hj
    exact ⟨fun h => h.2 e₁, fun h => h.2 e₂, fun h => h.2 e₃, fun h => h.2 e₄⟩
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := hAA i i' hi
    exact ⟨hadj (.inl (.inl i)) (.inl (.inl i')) (by simpa using hi) e₁,
      hadj (.inl (.inl i)) (.inl (.inr i')) (by simp) e₂,
      hadj (.inl (.inr i)) (.inl (.inl i')) (by simp) e₃,
      hadj (.inl (.inr i)) (.inl (.inr i')) (by simpa using hi) e₄⟩
  · rcases hAC i j with ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂, e₃, e₄⟩
    · exact Or.inr ⟨fun h => h.2 e₁.symm, fun h => h.2 e₂.symm,
        hadj (.inr (.inl j)) (.inl (.inr i)) (by simp) fun h => e₄ h.symm,
        hadj (.inr (.inr j)) (.inl (.inl i)) (by simp) fun h => e₃ h.symm⟩
    · exact Or.inl ⟨hadj (.inr (.inl j)) (.inl (.inl i)) (by simp) fun h => e₁ h.symm,
        hadj (.inr (.inr j)) (.inl (.inr i)) (by simp) fun h => e₂ h.symm,
        fun h => h.2 e₄.symm, fun h => h.2 e₃.symm⟩

end PaperLib.PerfectGraph
