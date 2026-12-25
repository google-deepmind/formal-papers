/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import Mathlib.Tactic.TypeStar

/-!
# Recognizing `K₃,₃`

A 3-connected graph is `K₃,₃` as soon as it has two disjoint lists of three vertices such that each
list contains all neighbours of the vertices in the other list. This file proves this and labels the
isomorphism by the two lists.

## Main results

* `exists_k33_iso`: the labelled isomorphism from `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U : Type*} [Finite U] {J : SimpleGraph U} {r c : Fin 3 → U}

/-- If all neighbours of the vertices `r i` are among the three vertices `c j`, then the `c j` are
different and each `r i` is adjacent to all of them. -/
private theorem neighborSet_eq_range (hJ : J.IsVertexConnected 3)
    (hr : ∀ i z, J.Adj (r i) z → z = c 0 ∨ z = c 1 ∨ z = c 2) :
    Function.Injective c ∧ ∀ i, J.neighborSet (r i) = Set.range c := by
  have hc : (Set.range c).ncard ≤ 3 := by
    simpa [Set.image_univ] using Set.ncard_image_le (f := c) (Set.toFinite Set.univ)
  have hN : ∀ i, J.neighborSet (r i) = Set.range c := fun i =>
    Set.eq_of_subset_of_ncard_le (fun z hz => by rcases hr i z hz with rfl | rfl | rfl <;> simp)
      (hc.trans (hJ.three_le_ncard_neighborSet (r i))) (Set.toFinite _)
  refine ⟨Set.injOn_univ.mp ((Set.ncard_image_iff (Set.toFinite _)).mp ?_), hN⟩
  have h3 := hN 0 ▸ hJ.three_le_ncard_neighborSet (r 0)
  rw [Set.image_univ]
  simpa using le_antisymm hc h3

/-- Let `r i` and `c j` be vertices of a 3-connected graph such that all neighbours of the `r i` are
among the three vertices `c j` and conversely. Then the graph is `K₃,₃` with parts `r` and `c`. -/
theorem exists_k33_iso (hJ : J.IsVertexConnected 3)
    (hr : ∀ i z, J.Adj (r i) z → z = c 0 ∨ z = c 1 ∨ z = c 2)
    (hc : ∀ j z, J.Adj (c j) z → z = r 0 ∨ z = r 1 ∨ z = r 2) :
    ∃ g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J,
      (∀ i, g (Sum.inl i) = r i) ∧ ∀ j, g (Sum.inr j) = c j := by
  obtain ⟨hci, hNr⟩ := neighborSet_eq_range hJ hr
  obtain ⟨hri, hNc⟩ := neighborSet_eq_range hJ hc
  have hadj : ∀ i j, J.Adj (r i) (c j) := fun i j =>
    (J.mem_neighborSet _ _).mp (hNr i ▸ Set.mem_range_self j)
  have hrc : ∀ i j, r i ≠ c j := fun i j h => (h ▸ hadj i j).ne rfl
  have hcov : ∀ z, z ∈ Set.range r ∪ Set.range c := fun z => by
    have := hJ.mem_or_eq_or_eq_of_closed (C := Set.range r ∪ Set.range c) (c := r 0) (p := r 1)
      (q := r 1) (by
        rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) y hy
        exacts [Or.inl (Or.inr (hNr i ▸ hy)), Or.inl (Or.inl (hNc j ▸ hy))])
      (Or.inl ⟨0, rfl⟩) (hri.ne (by decide)) (hri.ne (by decide)) z
    rcases this with h | rfl | rfl
    exacts [h, Or.inl ⟨1, rfl⟩, Or.inl ⟨1, rfl⟩]
  have hrr : ∀ i i', ¬ J.Adj (r i) (r i') := fun i i' h => by
    obtain ⟨j, hj⟩ := (hNr i ▸ h : r i' ∈ Set.range c)
    exact hrc i' j hj.symm
  have hcc : ∀ j j', ¬ J.Adj (c j) (c j') := fun j j' h => by
    obtain ⟨i, hi⟩ := (hNc j ▸ h : c j' ∈ Set.range r)
    exact hrc i j' hi
  refine ⟨⟨Equiv.ofBijective (Sum.elim r c) ⟨hri.sumElim hci hrc, fun z => ?_⟩, ?_⟩,
    fun i => rfl, fun j => rfl⟩
  · exact (hcov z).elim (fun ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩) fun ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩
  · rintro (i | j) (i' | j')
    exacts [iff_of_false (hrr i i') (by simp), iff_of_true (hadj i j') (by simp),
      iff_of_true (hadj i' j).symm (by simp), iff_of_false (hcc j j') (by simp)]

end PaperLib.PerfectGraph
