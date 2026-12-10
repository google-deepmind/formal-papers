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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A track missing an end of a branch misses its interior

An internal vertex of a branch has exactly two neighbours, and both lie on the branch. So a track
that enters the interior of a branch must follow it to an end. This file shows that a track whose
ends are not internal vertices of a branch, and which misses the far end of the branch, misses the
whole interior. It is used to choose a cycle in the result on nonlocal attachment paths.

## Main results

* `interior_disjoint_of_last_not_mem`: the track misses the interior

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

omit [Fintype W] [DecidableEq W] in
/-- If every vertex of `H` has degree at least two, then a neighbour of an internal vertex `q[j +
1]` of a branch `q` is `q[j]` or `q[j + 2]`. -/
theorem nbr_of_branch_interior [Finite W]
    {q : List W} (hq : IsBranch H q) {j : ℕ} (hj : j + 2 < q.length)
    {y : W} (hy : H.Adj (q[j + 1]'(by omega)) y) :
    y = q[j]'(by omega) ∨ y = q[j + 2]'hj := by
  have := Fintype.ofFinite W
  classical
  have hnd : q.Nodup := hq.1.2.1
  have hint : q[j + 1]'(by omega) ∈ trackInterior q :=
    (mem_trackInterior_iff q _).mpr ⟨j, by omega, rfl⟩
  have h1 : q[j]'(by omega) ∈ H.neighborSet (q[j + 1]'(by omega)) :=
    (hq.1.2.2 j (by omega)).symm
  have h2 : q[j + 2]'hj ∈ H.neighborSet (q[j + 1]'(by omega)) := hq.1.2.2 (j + 1) (by omega)
  have hne : q[j]'(by omega) ≠ q[j + 2]'hj := by
    intro hh
    have := hnd.getElem_inj_iff (hi := (by omega : j < q.length)) (hj := hj) |>.mp hh
    omega
  have hsub : ({q[j]'(by omega), q[j + 2]'hj} : Set W) ⊆ H.neighborSet (q[j + 1]'(by omega)) := by
    rintro y (rfl | hy')
    · exact h1
    · have : y = q[j + 2]'hj := hy'
      exact this ▸ h2
  have hcard : ({q[j]'(by omega), q[j + 2]'hj} : Set W).ncard = 2 := Set.ncard_pair hne
  have hle : (H.neighborSet (q[j + 1]'(by omega))).ncard ≤ 2 := by
    by_contra hh
    exact hq.2.1 _ hint (by simp only [mem_branchVertices_iff]; omega)
  have heq : ({q[j]'(by omega), q[j + 2]'hj} : Set W) = H.neighborSet (q[j + 1]'(by omega)) :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hymem : y ∈ ({q[j]'(by omega), q[j + 2]'hj} : Set W) := by rw [heq]; exact hy
  rcases hymem with hh | hh
  · exact Or.inl hh
  · exact Or.inr hh

omit [DecidableEq W] [Fintype W] in
/-- Let `q` be a branch with at least two vertices, in a graph where every vertex has degree at
least two. Let `D` be a track whose ends are not internal vertices of `q`. If `D` misses the last
vertex of `q`, then `D` misses every internal vertex of `q`. -/
theorem interior_disjoint_of_last_not_mem [Finite W]
    {q : List W} (hq : IsBranch H q) (hq2 : 2 ≤ q.length)
    {D : List W} (hD : IsTrackList H D)
    (hends : ∀ x ∈ D, (D.head? = some x ∨ D.getLast? = some x) → x ∉ trackInterior q)
    (hlast : q[q.length - 1]'(by omega) ∉ D) :
    ∀ x ∈ trackInterior q, x ∉ D := by
  have := Fintype.ofFinite W
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxq, hxD⟩ := hcon
  obtain ⟨j₀, hj₀, rfl⟩ := (mem_trackInterior_iff q x).mp hxq
  set Q : ℕ → Prop := fun j => ∃ h : j + 2 < q.length, (q[j + 1]'(by omega)) ∈ D with hQ
  have hQj₀ : Q j₀ := ⟨hj₀, hxD⟩
  set M : ℕ := Nat.findGreatest Q q.length with hM
  have hMle : M ≤ q.length := Nat.findGreatest_le _
  obtain ⟨hMlt, hMD⟩ : Q M := Nat.findGreatest_spec (m := j₀) (by omega) hQj₀
  have hgreat : ∀ k, M < k → k ≤ q.length → ¬ Q k := fun k h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  -- the vertex `q[M+1]` sits inside `D`, and is not an end of `D`
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hMD
  have hint : q[M + 1]'(by omega) ∈ trackInterior q :=
    (mem_trackInterior_iff q _).mpr ⟨M, by omega, rfl⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (hends _ hMD (Or.inl (by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk, hkeq]))) (by
        simpa using hint)
    · exact h
  have hklt : k + 1 < D.length := by
    rcases Nat.lt_or_ge (k + 1) D.length with h | h
    · exact h
    · exfalso
      refine hends _ hMD (Or.inr ?_) hint
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : D.length - 1 < D.length),
        getElem_eq_of_index_eq D (show D.length - 1 = k by omega) (by omega) hk, hkeq]
  have hadj1 : H.Adj (q[M + 1]'(by omega)) (D[k - 1]'(by omega)) := by
    have := hD.adj (k - 1) (by omega)
    rw [getElem_eq_of_index_eq D (show k - 1 + 1 = k by omega) (by omega) hk, hkeq] at this
    exact this.symm
  have hadj2 : H.Adj (q[M + 1]'(by omega)) (D[k + 1]'hklt) := by
    have := hD.adj k hklt
    rw [hkeq] at this
    exact this
  have hne : D[k - 1]'(by omega : k - 1 < D.length) ≠ D[k + 1]'hklt := by
    intro hh
    have := hD.nodup.getElem_inj_iff (hi := (by omega : k - 1 < D.length)) (hj := hklt) |>.mp hh
    omega
  have h1 := nbr_of_branch_interior hq hMlt hadj1
  have h2 := nbr_of_branch_interior hq hMlt hadj2
  have hMem : q[M + 2]'hMlt ∈ D := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact h2 ▸ List.getElem_mem hklt
    · exact h1 ▸ List.getElem_mem (by omega)
  rcases Nat.lt_or_ge (M + 3) q.length with hcase | hcase
  · exact hgreat (M + 1) (by omega) (by omega) ⟨by omega, hMem⟩
  · exact hlast (by
      rw [getElem_eq_of_index_eq q (show q.length - 1 = M + 2 by omega) (by omega) hMlt]
      exact hMem)

omit [DecidableEq W] [Fintype W] in
/-- **A track missing the far end of a branch uses no edge of the branch.** -/
private theorem trackEdges_disjoint_of_last_not_mem [Finite W]
    {q : List W} (hq : IsBranch H q) (hq2 : 2 ≤ q.length)
    {D : List W} (hD : IsTrackList H D)
    (hends : ∀ x ∈ D, (D.head? = some x ∨ D.getLast? = some x) → x ∉ trackInterior q)
    (hlast : q[q.length - 1]'(by omega) ∉ D) :
    ∀ e ∈ trackEdges q, e ∉ trackEdges D := by
  classical
  have := Fintype.ofFinite W
  intro e he heD
  obtain ⟨i, hi, rfl⟩ := he
  obtain ⟨l, hl, hle⟩ := heD
  have hmem : q[i + 1]'hi ∈ D := by
    have : q[i + 1]'hi ∈ s(D[l]'(by omega), D[l + 1]'hl) := by
      rw [← hle]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp this with hh | hh
    · exact hh ▸ List.getElem_mem _
    · exact hh ▸ List.getElem_mem _
  rcases Nat.lt_or_ge (i + 2) q.length with hcase | hcase
  · exact interior_disjoint_of_last_not_mem hq hq2 hD hends hlast _
      ((mem_trackInterior_iff q _).mpr ⟨i, hcase, rfl⟩) hmem
  · exact hlast (by
      rw [getElem_eq_of_index_eq q (show q.length - 1 = i + 1 by omega) (by omega) hi]
      exact hmem)

end PaperLib.PerfectGraph
