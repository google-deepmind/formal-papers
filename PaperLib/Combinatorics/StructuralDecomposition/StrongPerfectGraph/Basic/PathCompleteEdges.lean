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
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar

/-!
# Counting complete edges of a path by position

The `T`-complete edges of a path can be counted in two ways: as positions `i` such that the `i`-th
and `(i + 1)`-th vertices form a `T`-complete edge, or as unordered pairs of vertices of the path
forming a `T`-complete edge. This file gives a bijection between the two sets that sends `i` to the
edge at position `i`.

## Main results

* `completeEdgeIndices_equiv_completeEdges`: the bijection

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Sending each complete-edge index `i` to the unordered pair `{P[i], P[i+1]}` is a bijection
onto the `T`-complete edges with both endpoints on `P`. -/
private theorem bijOn_completeEdgeIndices
    {V : Type*} (G : SimpleGraph V) (T : Set V) (P : List V) (r s : V)
    (hP : IsPathFrom G P r s) :
    Set.BijOn (fun i => s(P.getD i r, P.getD (i + 1) r))
      {i | i + 1 < P.length ∧
        ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧ EdgeComplete G T u v}
      {e | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G T u v} := by
  have hnd : P.Nodup := hP.nodup
  set F : ℕ → Sym2 V := fun i => s(P.getD i r, P.getD (i + 1) r) with hFdef
  have hFval : ∀ (i : ℕ) (h : i + 1 < P.length),
      F i = s(P[i]'(by omega), P[i + 1]'h) := by
    intro i h
    simp only [hFdef]
    rw [List.getD_eq_getElem P r (show i < P.length by omega), List.getD_eq_getElem P r h]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi1, u, v, hu, hv, hE⟩ := hi
    have hui : i < P.length := by omega
    have hu' : u = P[i]'hui := by
      rw [List.getElem?_eq_getElem hui] at hu
      exact (Option.some_injective _ hu).symm
    have hv' : v = P[i + 1]'hi1 := by
      rw [List.getElem?_eq_getElem hi1] at hv
      exact (Option.some_injective _ hv).symm
    refine ⟨u, ?_, v, ?_, ?_, hE⟩
    · rw [hu']; exact List.getElem_mem hui
    · rw [hv']; exact List.getElem_mem hi1
    · rw [hFval i hi1, hu', hv']
  · intro i hi j hj hij
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨hj1, -⟩ := hj
    rw [hFval i hi1, hFval j hj1] at hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (List.Nodup.getElem_inj_iff hnd).mp h1
    · have e1 : i = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp h1
      have e2 : i + 1 = j := (List.Nodup.getElem_inj_iff hnd).mp h2
      omega
  · intro e he
    obtain ⟨u, hu, v, hv, rfl, hE⟩ := he
    obtain ⟨a, ha, hau⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨b, hb, hbv⟩ := List.mem_iff_getElem.mp hv
    have hAdj : G.Adj (P[a]'ha) (P[b]'hb) := by rw [hau, hbv]; exact hE.1
    rcases (hP.adj_iff ha hb).mp hAdj with hab | hab
    · subst hab
      refine ⟨a, ⟨hb, u, v, ?_, ?_, hE⟩, ?_⟩
      · rw [List.getElem?_eq_getElem ha, hau]
      · rw [List.getElem?_eq_getElem hb, hbv]
      · rw [hFval a hb, hau, hbv]
    · subst hab
      refine ⟨b, ⟨ha, v, u, ?_, ?_, ?_⟩, ?_⟩
      · rw [List.getElem?_eq_getElem hb, hbv]
      · rw [List.getElem?_eq_getElem ha, hau]
      · exact ⟨hE.1.symm, hE.2.2, hE.2.1⟩
      · rw [hFval b ha, hau, hbv, Sym2.eq_swap]

/-- For a path `P`, there is a bijection from the positions `i` with `P[i] P[i + 1]` a `T`-complete
edge to the `T`-complete edges with both ends on `P`, sending `i` to the edge `P[i] P[i + 1]`. -/
theorem completeEdgeIndices_equiv_completeEdges
    {V : Type*}
    (G : SimpleGraph V) (T : Set V) (P : List V) (r s : V)
    (hP : IsPathFrom G P r s) :
    let completeEdgeIndices : Set ℕ :=
      {i | i + 1 < P.length ∧
        ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
          EdgeComplete G T u v}
    let completeEdges : Set (Sym2 V) :=
      {e | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G T u v}
    (∃ f : {i : ℕ // i ∈ completeEdgeIndices} ≃
        {e : Sym2 V // e ∈ completeEdges},
        ∀ i : {i : ℕ // i ∈ completeEdgeIndices},
          (f i).val =
            s(P[i.val]'(by
              have hi : i.val + 1 < P.length := by
                simpa only [Set.mem_ofPred_eq] using i.property.1
              omega),
              P[i.val + 1]'(by
                simpa only [Set.mem_ofPred_eq] using i.property.1))) ∧
      completeEdgeIndices.ncard = completeEdges.ncard ∧
      (0 < completeEdgeIndices.ncard →
        ∃ u ∈ P, ∃ v ∈ P, EdgeComplete G T u v) := by
  intro CEI CE
  set F : ℕ → Sym2 V := fun i => s(P.getD i r, P.getD (i + 1) r) with hFdef
  have hBij : Set.BijOn F CEI CE := bijOn_completeEdgeIndices G T P r s hP
  refine ⟨⟨Set.BijOn.equiv F hBij, ?_⟩, ?_, ?_⟩
  · intro i
    have hi1 : i.val + 1 < P.length := i.property.1
    simp only [Set.BijOn.equiv, Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, hFdef]
    rw [List.getD_eq_getElem P r (show i.val < P.length by omega), List.getD_eq_getElem P r hi1]
  · have himg : F '' CEI = CE := hBij.image_eq
    rw [← himg, hBij.injOn.ncard_image]
  · intro hpos
    have hne : CEI.Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      rw [hcon] at hpos
      simp at hpos
    obtain ⟨i, hi1, u, v, hu, hv, hE⟩ := hne
    have hui : i < P.length := by omega
    have hu' : u = P[i]'hui := by
      rw [List.getElem?_eq_getElem hui] at hu
      exact (Option.some_injective _ hu).symm
    have hv' : v = P[i + 1]'hi1 := by
      rw [List.getElem?_eq_getElem hi1] at hv
      exact (Option.some_injective _ hv).symm
    refine ⟨u, ?_, v, ?_, hE⟩
    · rw [hu']; exact List.getElem_mem hui
    · rw [hv']; exact List.getElem_mem hi1

end PaperLib.PerfectGraph
