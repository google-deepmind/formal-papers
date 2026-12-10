/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# A shortest path between two sets

Let `P` be a shortest path inside `X` from a vertex of `A` to a vertex of a disjoint set `B`. This
file shows that `P` meets `A` only at its first vertex and `B` only at its last. It is used in the
proofs about 2-joins of minimum imperfect graphs.

## Main results

* `shortest_path_meets_ends_only`: the path meets `A` and `B` only at its ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `A` and `B` be disjoint sets, and let `P` be a path in `X` from `a ∈ A` to `b ∈ B`
that is no longer than any path in `X` from `A` to `B`. Then `a ≠ b`, `P` has length at least one,
its interior misses `A ∪ B`, and its only vertex in `A` is `a` and its only vertex in `B` is `b`. -/
theorem shortest_path_meets_ends_only
    {W : Type*} [Finite W]
    (K : SimpleGraph W) (X A B : Set W) (a b : W) (P : List W)
    (hAB : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ B)
    (hP : IsPathFrom K P a b)
    (hPX : ∀ v ∈ P, v ∈ X)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ R : List W,
      IsPathFrom K R a' b' → (∀ v ∈ R, v ∈ X) →
        pathLength P ≤ pathLength R) :
    a ≠ b ∧
      1 ≤ pathLength P ∧
        (∀ v ∈ interior P, v ∉ A ∪ B) ∧
          (∀ x ∈ P, x ∈ A ↔ x = a) ∧
            (∀ x ∈ P, x ∈ B ↔ x = b) := by
  classical
  have := Fintype.ofFinite W
  have hdisj : ∀ x, x ∈ A → x ∈ B → False := by
    intro x hxA hxB
    exact (Set.disjoint_left.mp hAB hxA) hxB
  have hab : a ≠ b := by
    intro h
    exact hdisj a ha (h ▸ hb)
  have hpos : 0 < P.length := path_length_pos hP.1
  have h0 : P[0]'hpos = a := getElem_zero_of_head? hP.2.1 hpos
  have hlast : P[P.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hP.2.2 hpos
  have hmemA : a ∈ P := mem_of_head?_eq_some hP.2.1
  have hmemB : b ∈ P := mem_of_getLast?_eq_some hP.2.2
  have hlen2 : 2 ≤ P.length := by
    by_contra hcon
    have hL : P.length = 1 := by omega
    rw [List.length_eq_one_iff] at hL
    obtain ⟨x, hx⟩ := hL
    rw [hx] at hmemA hmemB
    simp only [List.mem_singleton] at hmemA hmemB
    exact hab (hmemA.trans hmemB.symm)
  have hplen : pathLength P = P.length - 1 := rfl
  have hone : 1 ≤ pathLength P := by rw [hplen]; omega
  have hint : ∀ v ∈ interior P, v ∉ A ∪ B := by
    intro v hv hvAB
    obtain ⟨k, hk, hk1, hk2, hkv⟩ := exists_getElem_of_mem_interior hP.1 hv
    rcases hvAB with hvA | hvB
    · -- the suffix from position `k` to the end is a shorter `A`-to-`B` path
      have hij : k < P.length - 1 := by omega
      have hj : P.length - 1 < P.length := by omega
      have hRpath : IsPathFrom K ((P.drop k).take (P.length - 1 - k + 1)) v b := by
        refine ⟨isPathList_slice hP.1 hij hj, ?_, ?_⟩
        · rw [head?_slice P (le_of_lt hij) hj]
          exact congrArg some hkv
        · rw [getLast?_slice P (le_of_lt hij) hj]
          exact congrArg some hlast
      have hRX : ∀ w ∈ (P.drop k).take (P.length - 1 - k + 1), w ∈ X := by
        intro w hw
        rw [mem_slice_iff P (le_of_lt hij) hj] at hw
        obtain ⟨m, hm, _, _, rfl⟩ := hw
        exact hPX _ (List.getElem_mem hm)
      have hle := hmin v hvA b hb _ hRpath hRX
      have hRlen := length_slice P (le_of_lt hij) hj
      have hRp : pathLength ((P.drop k).take (P.length - 1 - k + 1))
          = (P.length - 1 - k + 1) - 1 := by
        rw [pathLength.eq_1, hRlen]
      rw [hplen, hRp] at hle
      omega
    · -- the prefix from the start to position `k` is a shorter `A`-to-`B` path
      have hij : (0 : ℕ) < k := hk1
      have hj : k < P.length := hk
      have hRpath : IsPathFrom K ((P.drop 0).take (k - 0 + 1)) a v := by
        refine ⟨isPathList_slice hP.1 hij hj, ?_, ?_⟩
        · rw [head?_slice P (le_of_lt hij) hj]
          exact congrArg some h0
        · rw [getLast?_slice P (le_of_lt hij) hj]
          exact congrArg some hkv
      have hRX : ∀ w ∈ (P.drop 0).take (k - 0 + 1), w ∈ X := by
        intro w hw
        rw [mem_slice_iff P (le_of_lt hij) hj] at hw
        obtain ⟨m, hm, _, _, rfl⟩ := hw
        exact hPX _ (List.getElem_mem hm)
      have hle := hmin a ha v hvB _ hRpath hRX
      have hRlen := length_slice P (le_of_lt hij) hj
      have hRp : pathLength ((P.drop 0).take (k - 0 + 1)) = (k - 0 + 1) - 1 := by
        rw [pathLength.eq_1, hRlen]
      rw [hplen, hRp] at hle
      omega
  refine ⟨hab, hone, hint, ?_, ?_⟩
  · intro x hxP
    constructor
    · intro hxA
      by_contra hxa
      by_cases hxb : x = b
      · exact hdisj x hxA (hxb ▸ hb)
      · exact hint x ((mem_interior_iff_of_pathFrom hP).mpr ⟨hxP, hxa, hxb⟩)
          (Or.inl hxA)
    · rintro rfl
      exact ha
  · intro x hxP
    constructor
    · intro hxB
      by_contra hxb
      by_cases hxa : x = a
      · exact hdisj x (hxa ▸ ha) hxB
      · exact hint x ((mem_interior_iff_of_pathFrom hP).mpr ⟨hxP, hxa, hxb⟩)
          (Or.inr hxB)
    · rintro rfl
      exact hb

end PaperLib.PerfectGraph
