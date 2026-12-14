/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An edge outside a branch meets it only at an end

An internal vertex of a branch has degree two, and both of its edges lie on the branch. So an edge
outside a branch can meet the branch only at one of its ends. This file proves this fact, which is
used in the proof about overshadowed appearances.

## Main results

* `external_edge_meets_branch_only_at_ends`: the edge meets the branch at an end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- An edge outside a branch cannot meet a branch edge at an internal vertex. -/
theorem external_edge_meets_branch_only_at_ends
    {W : Type*} [Finite W] {H : SimpleGraph W} {B : List W} {a b w : W}
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B a b)
    {e f : Sym2 W} (heB : e ∈ trackEdges B) (hfE : f ∈ H.edgeSet)
    (hfout : f ∉ trackEdges B) (hwf : w ∈ f) (hwe : w ∈ e) : w = a ∨ w = b := by
  have hwB : w ∈ B := by
    obtain ⟨i, hi, hie⟩ := heB
    rw [hie] at hwe
    rcases Sym2.mem_iff.mp hwe with h | h
    · rw [h]
      exact List.getElem_mem _
    · rw [h]
      exact List.getElem_mem _
  by_contra hends
  simp only [not_or] at hends
  obtain ⟨⟨-, hnd, hadj⟩, hhd, hlt⟩ := hfrom
  have hwint : w ∈ trackInterior B := by
    by_contra hnint
    rcases mem_ends_of_mem hhd hlt hwB hnint with h | h
    · exact hends.1 h
    · exact hends.2 h
  apply hbranch.2.1 w hwint
  obtain ⟨j, hj, hjw⟩ :=
    (mem_trackInterior_iff B w).mp hwint
  let d₁ : Sym2 W := s(B[j]'(by omega), B[j + 1]'(by omega))
  let d₂ : Sym2 W := s(B[j + 1]'(by omega), B[j + 2]'(by omega))
  have hd₁B : d₁ ∈ trackEdges B := ⟨j, by omega, rfl⟩
  have hd₂B : d₂ ∈ trackEdges B := ⟨j + 1, by omega, rfl⟩
  have hd₁E : d₁ ∈ H.edgeSet := hadj j (by omega)
  have hd₂E : d₂ ∈ H.edgeSet := hadj (j + 1) (by omega)
  have hwd₁ : w ∈ d₁ := by
    dsimp only [d₁]
    rw [← hjw]
    simp
  have hwd₂ : w ∈ d₂ := by
    dsimp only [d₂]
    rw [← hjw]
    simp
  have hd₁d₂ : d₁ ≠ d₂ := by
    intro h
    dsimp only [d₁, d₂] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · have := hnd.getElem_inj_iff.mp h
      omega
    · have := hnd.getElem_inj_iff.mp h
      omega
  have hd₁f : d₁ ≠ f := fun h => hfout (h ▸ hd₁B)
  have hd₂f : d₂ ≠ f := fun h => hfout (h ▸ hd₂B)
  have hsub : ({d₁, d₂, f} : Set (Sym2 W)) ⊆ incidentEdges H w := by
    intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨hd₁E, hwd₁⟩
    · exact ⟨hd₂E, hwd₂⟩
    · exact ⟨hfE, hwf⟩
  have hcard : ({d₁, d₂, f} : Set (Sym2 W)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨d₁, d₂, f, hd₁d₂, hd₁f, hd₂f, rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard, incidentEdges_ncard] at hle
  exact mem_branchVertices_iff.mpr hle

end PaperLib.PerfectGraph
