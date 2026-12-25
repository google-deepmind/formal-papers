/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Two-vertex strips give a double split graph

Let `G` have a striation whose strips and antistrips cover all vertices and each have exactly two
vertices. This file shows that `G` is a double split graph.

## Main results

* `IsStriation.isDoubleSplitGraph_of_two_vertices`: `G` is a double split graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- In a strip `({a}, ∅, {b})`, the vertices `a` and `b` are adjacent. -/
private theorem adj_of_isStrip_pair {G : SimpleGraph V} {a b : V}
    (h : IsStrip G ⟨{a}, ∅, {b}⟩) : G.Adj a b := by
  obtain ⟨p, hp⟩ := h.exists_isSRung
  obtain ⟨a', b', hab, ha, hb⟩ := hp.exists_ends
  obtain rfl : a' = a := ha
  obtain rfl : b' = b := hb
  have hint : interior p = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv =>
    hp.mem_middle_of_mem_interior v hv
  have hlen := length_interior p
  rw [hint, List.length_nil, hab.isPathList.length_eq_pathLength_add_one] at hlen
  have hpos := hab.one_le_pathLength_of_ends_ne (h.ends_ne_of_isSRung hp hab)
  exact hab.adj_ends_iff.mpr (by omega)

/-- If `G` has a striation whose strips and antistrips cover all vertices and each have exactly two
vertices, then `G` is a double split graph. -/
theorem IsStriation.isDoubleSplitGraph_of_two_vertices {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → StripTriple V} {T : Fin n → StripTriple V}
    (hL : IsStriation G S T) (hcover : striationVertices S T = Set.univ)
    (hS : ∀ i, (S i).vertices.ncard = 2) (hT : ∀ j, (T j).vertices.ncard = 2) :
    IsDoubleSplitGraph G := by
  -- every strip is `({aᵢ}, ∅, {bᵢ})`, and every antistrip is `({cⱼ}, ∅, {dⱼ})`
  choose a b hSeq using fun i => (hL.isStrip i).exists_eq_of_ncard_eq_two (hS i)
  choose c d hTeq using fun j => IsStrip.exists_eq_of_ncard_eq_two (hL.isAntistrip j) (hT j)
  have hab : ∀ i, G.Adj (a i) (b i) := fun i =>
    adj_of_isStrip_pair (by rw [← hSeq i]; exact hL.isStrip i)
  have hcd : ∀ j, Gᶜ.Adj (c j) (d j) := fun j =>
    adj_of_isStrip_pair (by rw [← hTeq j]; exact hL.isAntistrip j)
  have ha : ∀ i, a i ∈ (S i).vertices := fun i => by rw [hSeq i]; exact Or.inl (Or.inl rfl)
  have hb : ∀ i, b i ∈ (S i).vertices := fun i => by rw [hSeq i]; exact Or.inl (Or.inr rfl)
  have hc : ∀ j, c j ∈ (T j).vertices := fun j => by rw [hTeq j]; exact Or.inl (Or.inl rfl)
  have hd : ∀ j, d j ∈ (T j).vertices := fun j => by rw [hTeq j]; exact Or.inl (Or.inr rfl)
  -- a vertex lies in only one strip or antistrip
  have hSS : ∀ {i i' v v'}, v ∈ (S i).vertices → v' ∈ (S i').vertices → v = v' →
      i = i' := fun hv hv' h => by_contra fun hne =>
    (hL.disjoint_strips hne).ne_of_mem hv hv' h
  have hTT : ∀ {j j' v v'}, v ∈ (T j).vertices → v' ∈ (T j').vertices → v = v' →
      j = j' := fun hv hv' h => by_contra fun hne =>
    (hL.disjoint_antistrips hne).ne_of_mem hv hv' h
  have hST : ∀ {i j v v'}, v ∈ (S i).vertices → v' ∈ (T j).vertices → v ≠ v' :=
    fun hv hv' => (hL.disjoint_strip_antistrip _ _).ne_of_mem hv hv'
  refine ⟨m, n, a, b, c, d, Fin.nontrivial_iff_two_le.mp hL.nontrivial_strips,
    Fin.nontrivial_iff_two_le.mp hL.nontrivial_antistrips, ⟨?_, fun v => ?_⟩, hab,
    fun j => (hcd j).2, fun i i' hne => ?_, fun j j' hne => ?_, fun i j => ?_⟩
  · refine Function.Injective.sumElim (Function.Injective.sumElim (fun i i' => hSS (ha i) (ha i'))
      (fun i i' => hSS (hb i) (hb i')) fun i i' h => ?_) (Function.Injective.sumElim
      (fun j j' => hTT (hc j) (hc j')) (fun j j' => hTT (hd j) (hd j')) fun j j' h => ?_) ?_
    · obtain rfl := hSS (ha i) (hb i') h
      exact (hab i).ne h
    · obtain rfl := hTT (hc j) (hd j') h
      exact (hcd j).ne h
    · rintro (i | i) (j | j)
      exacts [hST (ha i) (hc j), hST (ha i) (hd j), hST (hb i) (hc j), hST (hb i) (hd j)]
  · rcases hcover.superset (Set.mem_univ v) with hv | hv
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      rw [hSeq i] at hi
      rcases hi with (rfl | rfl) | hi
      exacts [⟨Sum.inl (Sum.inl i), rfl⟩, ⟨Sum.inl (Sum.inr i), rfl⟩, hi.elim]
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      rw [hTeq j] at hj
      rcases hj with (rfl | rfl) | hj
      exacts [⟨Sum.inr (Sum.inl j), rfl⟩, ⟨Sum.inr (Sum.inr j), rfl⟩, hj.elim]
  · have h := hL.anticomplete_strips hne
    exact ⟨h (ha i) (ha i'), h (ha i) (hb i'), h (hb i) (ha i'), h (hb i) (hb i')⟩
  · have h := hL.complete_antistrips hne
    exact ⟨h (hc j) (hc j'), h (hc j) (hd j'), h (hd j) (hc j'), h (hd j) (hd j')⟩
  · have hpar := hL.parallel_or_coParallel i j
    rw [hSeq i, hTeq j] at hpar
    rcases hpar with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · exact Or.inl ⟨h₁ rfl (Or.inl rfl), h₂ rfl (Or.inl rfl),
        fun h => h₄ rfl (Or.inl rfl) h.symm, fun h => h₃ rfl (Or.inl rfl) h.symm⟩
    · exact Or.inr ⟨fun h => h₄ rfl (Or.inl rfl) h.symm, fun h => h₃ rfl (Or.inl rfl) h.symm,
        h₁ rfl (Or.inl rfl), h₂ rfl (Or.inl rfl)⟩

end PaperLib.PerfectGraph
