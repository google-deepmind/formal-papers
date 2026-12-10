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
import Mathlib.Tactic.TypeStar

/-!
# The ends of a path are fixed by its vertex set

This file shows that two paths with the same vertex set have the same pair of ends. In a path, an
end has at most one neighbour on the path, while every interior vertex has exactly two. It also
shows that a path whose two ends are equal has only one vertex. These facts let a step that knows
only the vertex set `F` of a path speak of its two ends.

## Main results

* `ends_eq_of_vertex_set_eq`: the ends are fixed by the vertex set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The first vertex of a path list, as an indexed entry. -/
private theorem getElem_zero {A : List V} {x y : V} (hA : IsPathFrom G A x y) :
    ∃ h : 0 < A.length, A[0]'h = x := by
  have hne : A ≠ [] := hA.ne_nil
  have hpos : 0 < A.length := List.length_pos_iff.mpr hne
  refine ⟨hpos, ?_⟩
  have h := hA.head?_eq
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at h
  exact Option.some_injective _ h

/-- The last vertex of a path list, as an indexed entry. -/
private theorem getElem_last {A : List V} {x y : V} (hA : IsPathFrom G A x y) :
    ∃ h : A.length - 1 < A.length, A[A.length - 1]'h = y := by
  have hne : A ≠ [] := hA.ne_nil
  have hpos : 0 < A.length := List.length_pos_iff.mpr hne
  have hlt : A.length - 1 < A.length := by omega
  refine ⟨hlt, ?_⟩
  have h := hA.getLast?_eq
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at h
  exact Option.some_injective _ h

/-- The first vertex of a path has at most one neighbour on the path. -/
private theorem head_neighbour_unique {A : List V} {x y : V} (hA : IsPathFrom G A x y)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (hxu : G.Adj x u) (hxv : G.Adj x v) : u = v := by
  obtain ⟨h0, hx0⟩ := getElem_zero hA
  obtain ⟨ku, hku, hkeu⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨kv, hkv, hkev⟩ := List.mem_iff_getElem.mp hv
  have hadju : G.Adj (A[0]'h0) (A[ku]'hku) := by rw [hx0, hkeu]; exact hxu
  have hadjv : G.Adj (A[0]'h0) (A[kv]'hkv) := by rw [hx0, hkev]; exact hxv
  have hu1 : ku = 1 := by
    rcases (hA.adj_iff 0 ku h0 hku).mp hadju with h | h <;> omega
  have hv1 : kv = 1 := by
    rcases (hA.adj_iff 0 kv h0 hkv).mp hadjv with h | h <;> omega
  rw [← hkeu, ← hkev]
  subst hu1; subst hv1; rfl

/-- The last vertex of a path has at most one neighbour on the path. -/
private theorem last_neighbour_unique {A : List V} {x y : V} (hA : IsPathFrom G A x y)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (hyu : G.Adj y u) (hyv : G.Adj y v) : u = v := by
  obtain ⟨hl, hxl⟩ := getElem_last hA
  obtain ⟨ku, hku, hkeu⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨kv, hkv, hkev⟩ := List.mem_iff_getElem.mp hv
  have hadju : G.Adj (A[A.length - 1]'hl) (A[ku]'hku) := by rw [hxl, hkeu]; exact hyu
  have hadjv : G.Adj (A[A.length - 1]'hl) (A[kv]'hkv) := by rw [hxl, hkev]; exact hyv
  have hu1 : ku = A.length - 2 := by
    rcases (hA.adj_iff _ ku hl hku).mp hadju with h | h <;> omega
  have hv1 : kv = A.length - 2 := by
    rcases (hA.adj_iff _ kv hl hkv).mp hadjv with h | h <;> omega
  rw [← hkeu, ← hkev]
  subst hu1; subst hv1; rfl

/-- A vertex strictly inside a path has two distinct neighbours on the path. -/
private theorem interior_two_neighbours {A : List V} {x y : V} (hA : IsPathFrom G A x y)
    {k : ℕ} (hk : k < A.length) (hk0 : k ≠ 0) (hklast : k + 1 ≠ A.length) :
    ∃ u v : V, u ∈ A ∧ v ∈ A ∧ u ≠ v ∧ G.Adj (A[k]'hk) u ∧ G.Adj (A[k]'hk) v := by
  have hk1 : k - 1 < A.length := by omega
  have hk2 : k + 1 < A.length := by omega
  refine ⟨A[k - 1]'hk1, A[k + 1]'hk2, List.getElem_mem hk1, List.getElem_mem hk2, ?_, ?_, ?_⟩
  · intro h
    have := (hA.nodup.getElem_inj_iff (i := k - 1) (j := k + 1) (hi := hk1) (hj := hk2)).mp h
    omega
  · exact (hA.adj_iff k (k - 1) hk hk1).mpr (by omega)
  · exact (hA.adj_iff k (k + 1) hk hk2).mpr (by omega)

/-- **The ends of a path are determined by its vertex set.**

If two paths of `G` have the same vertex set, then their end pairs coincide. -/
theorem ends_eq_of_vertex_set_eq {A B : List V} {x y z w : V}
    (hA : IsPathFrom G A x y) (hB : IsPathFrom G B z w)
    (hset : ∀ v : V, v ∈ A ↔ v ∈ B) :
    (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  classical
  -- an end of `B` cannot sit strictly inside `A`
  have hend : ∀ t : V, t ∈ B →
      (∀ u v : V, u ∈ B → v ∈ B → G.Adj t u → G.Adj t v → u = v) → t = x ∨ t = y := by
    intro t htB huniq
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp ((hset t).mpr htB)
    by_cases hk0 : k = 0
    · left
      obtain ⟨h0, hx0⟩ := getElem_zero hA
      rw [← hke, ← hx0]
      congr 1
    · by_cases hklast : k + 1 = A.length
      · right
        obtain ⟨hl, hyl⟩ := getElem_last hA
        rw [← hke, ← hyl]
        congr 1
        omega
      · exfalso
        obtain ⟨u, v, huA, hvA, huv, hadju, hadjv⟩ :=
          interior_two_neighbours hA hk hk0 hklast
        rw [hke] at hadju hadjv
        exact huv (huniq u v ((hset u).mp huA) ((hset v).mp hvA) hadju hadjv)
  have hzB : z ∈ B := List.mem_of_mem_head? hB.head?_eq
  have hwB : w ∈ B := List.mem_of_getLast? hB.getLast?_eq
  have hz := hend z hzB (fun u v hu hv h1 h2 => head_neighbour_unique hB hu hv h1 h2)
  have hw := hend w hwB (fun u v hu hv h1 h2 => last_neighbour_unique hB hu hv h1 h2)
  -- if the two ends of `B` coincide then `B`, hence `A`, is a single vertex
  by_cases hzw : z = w
  · have hB1 : B.length = 1 := by
      obtain ⟨h0, hz0⟩ := getElem_zero hB
      obtain ⟨hl, hwl⟩ := getElem_last hB
      have : (0 : ℕ) = B.length - 1 := by
        refine (hB.nodup.getElem_inj_iff (hi := h0) (hj := hl)).mp ?_
        rw [hz0, hwl, hzw]
      omega
    have hA1 : A.length = 1 := by
      have hfin : A.toFinset = B.toFinset := by
        ext v; simpa using hset v
      have := congrArg Finset.card hfin
      rw [List.toFinset_card_of_nodup hA.nodup, List.toFinset_card_of_nodup hB.nodup] at this
      omega
    have hxy : x = y := by
      obtain ⟨h0, hx0⟩ := getElem_zero hA
      obtain ⟨hl, hyl⟩ := getElem_last hA
      rw [← hx0, ← hyl]
      congr 1
      omega
    rcases hz with h | h
    · exact Or.inl ⟨h, by rw [← hzw, h, hxy]⟩
    · exact Or.inr ⟨h, by rw [← hzw, h, ← hxy]⟩
  · rcases hz with hz1 | hz1 <;> rcases hw with hw1 | hw1
    · exact absurd (hz1.trans hw1.symm) hzw
    · exact Or.inl ⟨hz1, hw1⟩
    · exact Or.inr ⟨hz1, hw1⟩
    · exact absurd (hz1.trans hw1.symm) hzw

/-- A path whose two ends coincide is a single vertex. -/
theorem eq_of_mem_of_ends_eq {A : List V} {x y : V} (hA : IsPathFrom G A x y) (hxy : x = y) :
    ∀ z ∈ A, z = x := by
  classical
  obtain ⟨h0, hx0⟩ := getElem_zero hA
  obtain ⟨hl, hyl⟩ := getElem_last hA
  have hA1 : A.length = 1 := by
    have : (0 : ℕ) = A.length - 1 := by
      refine (hA.nodup.getElem_inj_iff (hi := h0) (hj := hl)).mp ?_
      rw [hx0, hyl, hxy]
    omega
  intro z hz
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hz
  rw [← hke, ← hx0]
  congr 1
  omega

end PaperLib.PerfectGraph
