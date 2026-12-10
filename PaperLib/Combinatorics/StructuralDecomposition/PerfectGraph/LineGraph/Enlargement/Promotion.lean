/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.TrackCutting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchFreeSide
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import Mathlib.Tactic.TypeStar

/-!
# Making the attachment vertices skeleton vertices

Before a new branch can be added between `c₁` and `c₂`, both must be vertices of the skeleton. This
file states what that means and proves it: the tracks carrying `c₁` or `c₂` in their interior are
cut at these vertices, which gives a new skeleton subdivided by the same `H`.

## Main definitions

* `Promotion`: a skeleton containing the two attachment vertices

## Main results

* `promotion_of_no_common_branch`: the new skeleton exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Data for the old skeleton with the two attachment vertices retained.
Its other vertices are branch vertices. The map `ι` identifies the two marked
vertices with the prescribed attachment vertices of `H`. -/
@[expose] def Promotion {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) (c₁ c₂ : W) : Prop :=
  ∃ (m : ℕ) (B : SimpleGraph (Fin m)) (a b : Fin m)
    (ι : Fin m → W) (T : Fin m → Fin m → List W),
    IsSubdivision J B ∧ IsSubdivisionWith B H ι T ∧ ι a = c₁ ∧ ι b = c₂ ∧
    (∀ v, v ∈ branchVertices B ∨ v = a ∨ v = b) ∧
    (¬ ∃ q, IsBranch B q ∧ a ∈ q ∧ b ∈ q)

/-- **Split the one or two old tracks containing internal attachment vertices.**

This is only the subdivision bookkeeping in that assertion. Starting from the
tracks for `IsSubdivision J H`, split a track at each marked internal vertex; the
construction is carried out in `EnlargementFromNonlocalSplitCore` and assembled in
`EnlargementFromNonlocalSplitAssembly`.
The marks lie on distinct branches when both are internal, by `hnb`. The graph
`B` retains the old skeleton vertices and these marks. No added edge, new host
`D`, connectivity conclusion, or parity claim is part of this lemma. -/
private theorem split_internal_tracks_gap {U W : Type*} [Finite U] [Finite W]
    (J : SimpleGraph U) (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsSubdivision J H) (c₁ c₂ : W)
    (hnb : ¬ ∃ q, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (hint : c₁ ∉ branchVertices H ∨ c₂ ∉ branchVertices H) :
    Promotion J H c₁ c₂ :=
  haveI := Fintype.ofFinite W
  promotionData_of_no_common_branch
    J hJ H hsub c₁ c₂ hnb hint

private theorem adjacent_of_common_branch {X : Type*} [Finite X]
    {B : SimpleGraph X} (hB : IsKConnected B 3) {a b : X} (hab : a ≠ b)
    {q : List X} (hq : IsBranch B q) (ha : a ∈ q) (hb : b ∈ q) : B.Adj a b := by
  have := Fintype.ofFinite X
  have hlen : q.length ≤ 2 := by
    by_contra hh
    have hm := mem_trackInterior_getElem q 0 (by omega)
    exact hq.2.1 _ hm (mem_branchVertices_iff.mpr (three_le_degree_of_three_connected B hB _))
  have hlen2 : q.length = 2 := by
    by_contra hn
    have hpos : 0 < q.length := List.length_pos_iff.mpr hq.1.1
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show q.length = 1 by omega)
    have ha' : a = x := by simpa using ha
    have hb' : b = x := by simpa using hb
    exact hab (ha'.trans hb'.symm)
  obtain ⟨x, y, rfl⟩ := length_eq_two hlen2
  have hxy : B.Adj x y := hq.1.2.2 0 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact hxy
  · exact hxy.symm
  · exact (hab rfl).elim

/-- Let `H` be a subdivision of a 3-connected graph `J`, and let `c₁ ≠ c₂` be vertices of `H` on no
common branch. Then there is a skeleton for `H` containing `c₁` and `c₂`, in which every other
vertex is a branch-vertex. -/
theorem promotion_of_no_common_branch {U W : Type*} [Finite U] [Finite W]
    (J : SimpleGraph U) (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsSubdivision J H) (c₁ c₂ : W) (hne : c₁ ≠ c₂)
    (hnb : ¬ ∃ q, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    Promotion J H c₁ c₂ := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  by_cases hboth : c₁ ∈ branchVertices H ∧ c₂ ∈ branchVertices H
  · let B := J.overFin rfl
    let e : J ≃g B := J.overFinIso rfl
    have hB : IsKConnected B 3 := isKConnected_of_iso e hJ
    have hBH : IsSubdivision B H := isSubdivision_of_iso_base e hsub
    obtain ⟨ι, T, hs⟩ := hBH
    have hbr := branch_eq_range hB hs
    obtain ⟨a, ha⟩ := hbr ▸ hboth.1
    obtain ⟨b, hb⟩ := hbr ▸ hboth.2
    have hab : a ≠ b := fun h => hne (ha.symm.trans ((congrArg ι h).trans hb))
    refine ⟨Fintype.card U, B, a, b, ι, T, ?_, hs, ha, hb, ?_, ?_⟩
    · exact isSubdivision_of_iso e (isSubdivision_self J)
    · intro v
      exact Or.inl (mem_branchVertices_iff.mpr (three_le_degree_of_three_connected B hB v))
    · rintro ⟨q, hq, haq, hbq⟩
      have hAdj := adjacent_of_common_branch hB hab hq haq hbq
      exact hnb ⟨T a b, isBranch_of_isSubdivisionWith hB hs hAdj,
        ha ▸ List.mem_of_head? (hs.track a b hAdj).2.1,
        hb ▸ List.mem_of_getLast? (hs.track a b hAdj).2.2⟩
  · apply split_internal_tracks_gap J hJ H hsub c₁ c₂ hnb
    tauto

end PaperLib.PerfectGraph
