/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.CycleWithTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import Mathlib.Tactic.TypeStar

/-!
# A cycle avoiding the branch-vertex and a shortest track to it

When the branch-vertex `c` is off the branch `q`, this file finds a cycle of `H` through `q` that
avoids `c`, and a shortest track from `c` to the cycle that avoids the ends of `q`. These are the
host graph data used to build links onto a triangle.

## Main results

* `exists_host_data`: a cycle through the branch avoiding `c` and a shortest track to it

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- The two ends of the branch, named. -/
private theorem branch_ends (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) :
    ∃ v₁ v₂ : Fin n, IsTrackFrom H q v₁ v₂ ∧ v₁ ∈ branchVertices H ∧
      v₂ ∈ branchVertices H := by
  have hq2 := branch_two_le_length h
  have hne : q ≠ [] := h.branch.1.1
  refine ⟨q.head hne, q.getLast hne, ⟨h.branch.1, List.head?_eq_some_head hne,
    List.getLast?_eq_some_getLast hne⟩, ?_, ?_⟩ <;>
  · have := branchEnds_mem_branchVertices J h.ready.isKConnected H h.ready.isSubdivision q
      (q.head hne) (q.getLast hne) h.branch
      ⟨h.branch.1, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne⟩
      (by simp only [trackLength]; omega)
    first
      | exact this.1
      | exact this.2

/-- In the context `StarBranchContext`, if `c` is not on `q`, then `q` runs from `v₁` to `v₂`, a
return track `D` from `v₁` to `v₂` avoids `c` and closes `q` into a cycle, and a shortest track `S`
runs from `c` to an internal vertex `w` of `D` and meets the cycle only at `w`. -/
theorem exists_host_data (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q) :
    ∃ (v₁ v₂ w : Fin n) (D S : List (Fin n)) (k : ℕ),
      IsTrackFrom H q v₁ v₂ ∧ v₁ ∈ branchVertices H ∧ v₂ ∈ branchVertices H ∧
      IsTrackFrom H D v₁ v₂ ∧ c ∉ D ∧
      (∀ z ∈ D, z ∈ q → z = v₁ ∨ z = v₂) ∧
      (∀ e ∈ trackEdges D, e ∉ trackEdges q) ∧
      0 < k ∧ k + 1 < D.length ∧ D[k]? = some w ∧
      IsTrackFrom H S c w ∧ 2 ≤ S.length ∧
      (∀ x ∈ S, x ∈ D → x = w) ∧ (∀ x ∈ S, x ∉ q) ∧
      (∀ y ∈ S, H.Adj c y → S[1]? = some y) := by
  classical
  obtain ⟨v₁, v₂, hqe, hbv₁, hbv₂⟩ := branch_ends h
  have hsub : IsSubdivision J H := h.ready.isSubdivision
  have hc3 : CyclicallyThreeConnected H := ⟨m, J, h.ready.isKConnected, hsub⟩
  obtain ⟨D, S, w, k, hD, hcD, hDq, hDe, hk0, hklt, hkw, hS, hS2, hSD, hSq, hSchord⟩ :=
    exists_cycle_and_minimal_track h.ready.isKConnected hsub hc3 h.branch
      (branch_two_le_length h) hqe hbv₁ hbv₂ h.star hcq
  exact ⟨v₁, v₂, w, D, S, k, hqe, hbv₁, hbv₂, hD, hcD, hDq, hDe, hk0, hklt, hkw,
    hS, hS2, hSD, hSq, hSchord⟩

end PaperLib.PerfectGraph
