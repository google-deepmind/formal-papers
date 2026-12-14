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
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex of degree two

Let `A, B ⊆ X` be disjoint, and let `Q` be a shortest path inside `X` from `A` to `B`. Suppose `Q`
uses every vertex of `X`, vertices of `X` outside `A ∪ B` have no neighbours outside `X`, and when
`A` and `B` are single vertices every path between them spanning `X` has odd length at least three.
This file shows that some vertex has exactly two neighbours. It is used to show that a minimum
imperfect graph has no proper 2-join, since such a graph has no vertex of degree two.

## Main results

* `exists_degree_two_of_spanning_min_path`: the vertex of degree two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A minimum-length spanning path `Q` from `A` to `B` forces `A = {a}`, `B = {b}`, and no interior
vertex of `Q` lies in `A` or `B`. -/
private theorem eq_singletons_of_spanning_min_path
    {V : Type*} {G : SimpleGraph V} {X A B : Set V} {a b : V} {Q : List V}
    (hAX : A ⊆ X) (hBX : B ⊆ X)
    (ha : a ∈ A) (hb : b ∈ B) (hAB : Disjoint A B)
    (hQ : IsPathFrom G Q a b)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ P : List V,
      IsPathFrom G P a' b' → (∀ v ∈ P, v ∈ X) → pathLength Q ≤ pathLength P)
    (hspan : {z : V | z ∈ Q} = X) :
    A = {a} ∧ B = {b} ∧
      (∀ (i : ℕ) (hi : i < Q.length), 0 < i → i < Q.length - 1 → Q[i]'hi ∉ A ∧ Q[i]'hi ∉ B) := by
  have hQl : IsPathList G Q := hQ.isPathList
  have hQpos : 0 < Q.length := path_length_pos hQl
  have hQ0 : Q[0]'hQpos = a := getElem_zero_of_head? hQ.head?_eq hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = b := getElem_last_of_getLast? hQ.getLast?_eq hQpos
  have hQX : ∀ z : V, z ∈ Q → z ∈ X := fun z hz => by rw [← hspan]; exact hz
  have hXQ : ∀ z : V, z ∈ X → z ∈ Q := fun z hz => by
    have hz' : z ∈ {t : V | t ∈ Q} := by rw [hspan]; exact hz
    exact hz'
  have hnotA : ∀ (i : ℕ) (hi : i < Q.length), 0 < i → i < Q.length - 1 → Q[i]'hi ∉ A := by
    intro i hi hi0 hil hiA
    have hlastlt : Q.length - 1 < Q.length := by omega
    have hs : IsPathFrom G ((Q.drop i).take ((Q.length - 1) - i + 1)) (Q[i]'hi) b := by
      have hs' := isPathFrom_slice hQl (i := i) (j := Q.length - 1) hil hlastlt
      refine ⟨hs'.isPathList, hs'.head?_eq, ?_⟩
      simpa only [hQlast] using hs'.getLast?_eq
    have hsX : ∀ z ∈ ((Q.drop i).take ((Q.length - 1) - i + 1)), z ∈ X := fun z hz =>
      hQX z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
    have hm := hmin (Q[i]'hi) hiA b hb _ hs hsX
    simp only [pathLength] at hm
    rw [length_slice Q (le_of_lt hil) hlastlt] at hm
    omega
  have hnotB : ∀ (i : ℕ) (hi : i < Q.length), 0 < i → i < Q.length - 1 → Q[i]'hi ∉ B := by
    intro i hi hi0 hil hiB
    have hp : IsPathFrom G ((Q.drop 0).take (i - 0 + 1)) a (Q[i]'hi) := by
      have hp' := isPathFrom_slice hQl (i := 0) (j := i) hi0 hi
      refine ⟨hp'.isPathList, ?_, hp'.getLast?_eq⟩
      simpa only [hQ0] using hp'.head?_eq
    have hpX : ∀ z ∈ ((Q.drop 0).take (i - 0 + 1)), z ∈ X := fun z hz =>
      hQX z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
    have hm := hmin a ha (Q[i]'hi) hiB _ hp hpX
    simp only [pathLength] at hm
    rw [length_slice Q (i := 0) (j := i) (by omega) hi] at hm
    omega
  have hAeq : A = ({a} : Set V) := by
    apply Set.Subset.antisymm
    · intro x hxA
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp (hXQ x (hAX hxA))
      by_cases hi0 : i = 0
      · subst i
        simp only [Set.mem_singleton_iff]
        exact hix.symm.trans hQ0
      by_cases hilast : i = Q.length - 1
      · subst i
        exact False.elim ((Set.disjoint_left.mp hAB hxA) ((hix.symm.trans hQlast).symm ▸ hb))
      · exact False.elim (hnotA i hi (by omega) (by omega) (by simpa only [hix] using hxA))
    · intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact ha
  have hBeq : B = ({b} : Set V) := by
    apply Set.Subset.antisymm
    · intro x hxB
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp (hXQ x (hBX hxB))
      by_cases hi0 : i = 0
      · subst i
        exact False.elim ((Set.disjoint_right.mp hAB hxB) ((hix.symm.trans hQ0).symm ▸ ha))
      by_cases hilast : i = Q.length - 1
      · subst i
        simp only [Set.mem_singleton_iff]
        exact hix.symm.trans hQlast
      · exact False.elim (hnotB i hi (by omega) (by omega) (by simpa only [hix] using hxB))
    · intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact hb
  exact ⟨hAeq, hBeq, fun i hi hi0 hil => ⟨hnotA i hi hi0 hil, hnotB i hi hi0 hil⟩⟩

/-- Let `A, B ⊆ X` be disjoint and let `Q` be a path from `a ∈ A` to `b ∈ B` inside `X`, of minimum
length among such paths, with vertex set `X`. Suppose no vertex of `X` outside `A ∪ B` has a
neighbour outside `X`, and if `A = {a'}` and `B = {b'}` then every path from `a'` to `b'` with
vertex set `X` has odd length at least three. Then some vertex of `G` has exactly two neighbours. -/
theorem exists_degree_two_of_spanning_min_path
    {V : Type*}
    (G : SimpleGraph V) (X A B : Set V) (a b : V) (Q : List V)
    (hAX : A ⊆ X) (hBX : B ⊆ X)
    (ha : a ∈ A) (hb : b ∈ B) (hAB : Disjoint A B)
    (hQ : IsPathFrom G Q a b)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ P : List V,
      IsPathFrom G P a' b' → (∀ v ∈ P, v ∈ X) →
        pathLength Q ≤ pathLength P)
    (hspan : {z : V | z ∈ Q} = X)
    (hside : ∀ a' b' : V, A = {a'} → B = {b'} → ∀ P : List V,
      IsPathFrom G P a' b' → {z : V | z ∈ P} = X →
        Odd (pathLength P) ∧ 3 ≤ pathLength P)
    (houtside : ∀ v ∈ X, v ∉ A → v ∉ B → ∀ u, u ∉ X → ¬ G.Adj v u) :
    ∃ v : V, (G.neighborSet v).ncard = 2 := by
  classical
  have hQl : IsPathList G Q := hQ.isPathList
  have hQX : ∀ z : V, z ∈ Q → z ∈ X := fun z hz => by rw [← hspan]; exact hz
  have hXQ : ∀ z : V, z ∈ X → z ∈ Q := fun z hz => by
    have hz' : z ∈ {t : V | t ∈ Q} := by rw [hspan]; exact hz
    exact hz'
  obtain ⟨hAeq, hBeq, hnotAB⟩ :=
    eq_singletons_of_spanning_min_path hAX hBX ha hb hAB hQ hmin hspan
  obtain ⟨_, hlen⟩ := hside a b hAeq hBeq Q hQ hspan
  have hQlen : 4 ≤ Q.length := by rw [pathLength.eq_1] at hlen; omega
  let x : V := Q[0]'(by omega)
  let v : V := Q[1]'(by omega)
  let y : V := Q[2]'(by omega)
  have hxy : x ≠ y := path_ne_of_ne_index hQl (by omega) (by omega) (by omega)
  have hvX : v ∈ X := hQX _ (List.getElem_mem _)
  obtain ⟨hvA, hvB⟩ := hnotAB 1 (by omega) (by omega) (by omega)
  have hvx : G.Adj v x :=
    (hQl.adj_iff (i := 1) (j := 0) (by omega) (by omega)).mpr (Or.inr (by omega))
  have hvy : G.Adj v y := path_adj_succ hQl (i := 1) (by omega)
  refine ⟨v, ?_⟩
  have hnbr : G.neighborSet v = ({x, y} : Set V) := by
    apply Set.Subset.antisymm
    · intro z hz
      rw [SimpleGraph.mem_neighborSet] at hz
      by_cases hzX : z ∈ X
      · obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp (hXQ z hzX)
        have hadj : G.Adj (Q[1]'(by omega)) (Q[k]'hk) := by simpa only [v, ← hkz] using hz
        have hk' := (hQl.adj_iff (i := 1) (j := k) (by omega) hk).mp hadj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hk' with hk2 | hk0
        · right
          have hkeq : k = 2 := by omega
          calc z = Q[k]'hk := hkz.symm
            _ = Q[2]'(by omega) := by subst k; rfl
            _ = y := rfl
        · left
          have hkeq : k = 0 := by omega
          calc z = Q[k]'hk := hkz.symm
            _ = Q[0]'(by omega) := by subst k; rfl
            _ = x := rfl
      · exact False.elim (houtside v hvX hvA hvB z hzX hz)
    · intro z hz
      rw [SimpleGraph.mem_neighborSet]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hvx
      · exact hvy
  rw [hnbr, Set.ncard_pair hxy]

end PaperLib.PerfectGraph
