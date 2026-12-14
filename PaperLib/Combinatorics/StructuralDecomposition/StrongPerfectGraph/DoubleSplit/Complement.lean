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
double split graph. It is kept apart from the other double split results so that proofs about
degenerate appearances can use it without circular imports.

## Main results

* `isDoubleSplitGraph_compl`: the complement is a double split graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `G` is a double split graph, then so is `Gᶜ`. -/
theorem isDoubleSplitGraph_compl (h : IsDoubleSplitGraph G) : IsDoubleSplitGraph Gᶜ := by
  obtain ⟨m, n, a, b, c, d, hm, hn, hbij, hab, hcd, hAA, hCC, hAC⟩ := h
  -- All `2m + 2n` labelled vertices are distinct, because the labelling is a bijection.
  have hne : ∀ x y : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n), x ≠ y →
      Sum.elim (Sum.elim a b) (Sum.elim c d) x ≠ Sum.elim (Sum.elim a b) (Sum.elim c d) y :=
    fun _ _ hxy heq => hxy (hbij.1 heq)
  have hne_aa : ∀ i i' : Fin m, i ≠ i' → a i ≠ a i' := fun i i' hii' =>
    hne (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i')) (by simpa using hii')
  have hne_bb : ∀ i i' : Fin m, i ≠ i' → b i ≠ b i' := fun i i' hii' =>
    hne (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr i')) (by simpa using hii')
  have hne_ab : ∀ i i' : Fin m, a i ≠ b i' := fun i i' =>
    hne (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr i')) (by simp)
  have hne_ba : ∀ i i' : Fin m, b i ≠ a i' := fun i i' =>
    hne (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl i')) (by simp)
  have hne_cd : ∀ j : Fin n, c j ≠ d j := fun j =>
    hne (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr j)) (by simp)
  have hne_ca : ∀ (j : Fin n) (i : Fin m), c j ≠ a i := fun j i =>
    hne (Sum.inr (Sum.inl j)) (Sum.inl (Sum.inl i)) (by simp)
  have hne_cb : ∀ (j : Fin n) (i : Fin m), c j ≠ b i := fun j i =>
    hne (Sum.inr (Sum.inl j)) (Sum.inl (Sum.inr i)) (by simp)
  have hne_da : ∀ (j : Fin n) (i : Fin m), d j ≠ a i := fun j i =>
    hne (Sum.inr (Sum.inr j)) (Sum.inl (Sum.inl i)) (by simp)
  have hne_db : ∀ (j : Fin n) (i : Fin m), d j ≠ b i := fun j i =>
    hne (Sum.inr (Sum.inr j)) (Sum.inl (Sum.inr i)) (by simp)
  refine ⟨n, m, c, d, a, b, hn, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the relabelling is the old one precomposed with the swap of the two halves
    have hcomp : Sum.elim (Sum.elim c d) (Sum.elim a b)
        = (Sum.elim (Sum.elim a b) (Sum.elim c d)) ∘
            (Equiv.sumComm (Fin n ⊕ Fin n) (Fin m ⊕ Fin m)) := by
      funext x
      rcases x with (x | x) | (x | x) <;> rfl
    rw [hcomp]
    exact hbij.comp (Equiv.sumComm _ _).bijective
  · exact fun j => (SimpleGraph.compl_adj G _ _).mpr ⟨hne_cd j, hcd j⟩
  · exact fun i hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 (hab i)
  · intro j j' hjj'
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hCC j j' hjj'
    exact ⟨fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₁,
           fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₂,
           fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₃,
           fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₄⟩
  · intro i i' hii'
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hAA i i' hii'
    exact ⟨(SimpleGraph.compl_adj G _ _).mpr ⟨hne_aa i i' hii', e₁⟩,
           (SimpleGraph.compl_adj G _ _).mpr ⟨hne_ab i i', e₂⟩,
           (SimpleGraph.compl_adj G _ _).mpr ⟨hne_ba i i', e₃⟩,
           (SimpleGraph.compl_adj G _ _).mpr ⟨hne_bb i i' hii', e₄⟩⟩
  · intro j i
    rcases hAC i j with ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂, e₃, e₄⟩
    · -- `aᵢcⱼ`, `bᵢdⱼ` are edges of `G`, so `cⱼbᵢ`, `dⱼaᵢ` are the edges of `Ḡ`
      refine Or.inr ⟨fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₁.symm, ?_, ?_, ?_⟩
      · exact fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₂.symm
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hne_cb j i, fun hg => e₄ hg.symm⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hne_da j i, fun hg => e₃ hg.symm⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hne_ca j i, fun hg => e₁ hg.symm⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hne_db j i, fun hg => e₂ hg.symm⟩
      · exact fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₄.symm
      · exact fun hadj => ((SimpleGraph.compl_adj G _ _).mp hadj).2 e₃.symm

end PaperLib.PerfectGraph
