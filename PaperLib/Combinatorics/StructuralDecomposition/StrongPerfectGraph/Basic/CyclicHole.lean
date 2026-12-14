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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Gluing a cyclic family of paths into a hole

This file shows that `m ≥ 3` disjoint induced paths, laid end to end around a cycle with exactly one
edge between consecutive paths and no edges between other pairs, form a hole. It also computes the
length of that hole. It is used to find the holes through a strip system that control parity.

## Main results

* `isHoleList_flatMap_of_cyclic`: the paths form a hole
* `holeLength_flatMap`: the length of the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ## A linear chain of paths concatenates to a path -/

/-- Every vertex of a flattened list of lists belongs to one of the indexed blocks. -/
private theorem exists_getElem_of_mem_flatMap_id {V : Type*} {Q : List (List V)} {y : V}
    (hy : y ∈ Q.flatMap id) : ∃ j, ∃ hj : j < Q.length, y ∈ Q[j]'hj := by
  rw [List.mem_flatMap] at hy
  obtain ⟨l, hl, hyl⟩ := hy
  rw [List.mem_iff_getElem] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  exact ⟨j, hj, hyl⟩

/-- A linear family of induced paths, pairwise vertex-disjoint, in which the only edges
between consecutive blocks join the last vertex of one to the first vertex of the next and
there are no edges at all between non-consecutive blocks, concatenates to an induced path. -/
private theorem chain_isPathFrom {V : Type*} (G : SimpleGraph V) :
    ∀ (Q : List (List V)) (s t : ℕ → V), Q ≠ [] →
    (∀ (i : ℕ) (hi : i < Q.length), IsPathFrom G (Q[i]'hi) (s i) (t i)) →
    (∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i ≠ j →
        ∀ x ∈ Q[i]'hi, x ∉ Q[j]'hj) →
    (∀ (i : ℕ) (hi : i < Q.length) (hi1 : i + 1 < Q.length),
        ∀ x ∈ Q[i]'hi, ∀ y ∈ Q[i + 1]'hi1, (G.Adj x y ↔ (x = t i ∧ y = s (i + 1)))) →
    (∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i + 1 < j →
        ∀ x ∈ Q[i]'hi, ∀ y ∈ Q[j]'hj, ¬ G.Adj x y) →
    IsPathFrom G (Q.flatMap id) (s 0) (t (Q.length - 1)) := by
  intro Q
  induction Q with
  | nil => intro s t hne _ _ _ _; exact absurd rfl hne
  | cons a Q' ih =>
    intro s t _ hpath hdisj hlink hfar
    by_cases hQ' : Q' = []
    · subst hQ'
      have h0 : IsPathFrom G a (s 0) (t 0) := hpath 0 (by simp)
      simpa using h0
    · have hQpos : 0 < Q'.length := by
        cases Q' with
        | nil => exact absurd rfl hQ'
        | cons _ _ => simp
      have hpath' : ∀ (i : ℕ) (hi : i < Q'.length),
          IsPathFrom G (Q'[i]'hi) (s (i + 1)) (t (i + 1)) := by
        intro i hi
        exact hpath (i + 1) (by simp only [List.length_cons]; omega)
      have hdisj' : ∀ (i j : ℕ) (hi : i < Q'.length) (hj : j < Q'.length), i ≠ j →
          ∀ x ∈ Q'[i]'hi, x ∉ Q'[j]'hj := by
        intro i j hi hj hij x hx
        exact hdisj (i + 1) (j + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) (by omega) x hx
      have hlink' : ∀ (i : ℕ) (hi : i < Q'.length) (hi1 : i + 1 < Q'.length),
          ∀ x ∈ Q'[i]'hi, ∀ y ∈ Q'[i + 1]'hi1,
            (G.Adj x y ↔ (x = t (i + 1) ∧ y = s (i + 1 + 1))) := by
        intro i hi hi1 x hx y hy
        exact hlink (i + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) x hx y hy
      have hfar' : ∀ (i j : ℕ) (hi : i < Q'.length) (hj : j < Q'.length), i + 1 < j →
          ∀ x ∈ Q'[i]'hi, ∀ y ∈ Q'[j]'hj, ¬ G.Adj x y := by
        intro i j hi hj hij x hx y hy
        exact hfar (i + 1) (j + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) (by omega) x hx y hy
      have hQlen : Q'.length - 1 + 1 = Q'.length := by omega
      have IH : IsPathFrom G (Q'.flatMap id) (s 1) (t Q'.length) := by
        have h := ih (fun i => s (i + 1)) (fun i => t (i + 1)) hQ' hpath' hdisj' hlink' hfar'
        simp only [hQlen] at h
        exact h
      have ha : IsPathFrom G a (s 0) (t 0) := hpath 0 (by simp)
      have hs1 : s 1 ∈ Q'[0]'hQpos := by
        have h := hpath' 0 hQpos
        exact List.mem_of_mem_head? (by rw [h.head?_eq]; rfl)
      have hdisjG : ∀ x ∈ a, x ∉ Q'.flatMap id := by
        intro x hx hmem
        obtain ⟨j, hj, hxj⟩ := exists_getElem_of_mem_flatMap_id hmem
        exact hdisj 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
          (by omega) x hx hxj
      have hcross : ∀ x ∈ a, ∀ y ∈ Q'.flatMap id, (G.Adj x y ↔ (x = t 0 ∧ y = s 1)) := by
        intro x hx y hy
        obtain ⟨j, hj, hyj⟩ := exists_getElem_of_mem_flatMap_id hy
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact hlink 0 (by simp) (by simp only [List.length_cons]; omega) x hx y hyj
        · constructor
          · intro hadj
            exact absurd hadj
              (hfar 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
                (by omega) x hx y hyj)
          · rintro ⟨-, rfl⟩
            exact absurd hyj (hdisj' 0 j hQpos hj (by omega) (s 1) hs1)
      have hglue := glue_path ha IH hdisjG hcross
      rw [List.flatMap_cons]
      simpa using hglue

/-! ## The cyclic version: a hole -/

/-- Removing the first block of a cyclic family of at least three paths leaves a linear chain. -/
private theorem cyclic_tail_isPathFrom {V : Type*} {G : SimpleGraph V}
    {P₀ : List V} {Q : List (List V)} {s t : ℕ → V} (hQ2 : 2 ≤ Q.length)
    (hpath : ∀ (i : ℕ) (hi : i < (P₀ :: Q).length), IsPathFrom G ((P₀ :: Q)[i]'hi) (s i) (t i))
    (hdisj : ∀ (i j : ℕ) (hi : i < (P₀ :: Q).length) (hj : j < (P₀ :: Q).length), i ≠ j →
        ∀ x ∈ (P₀ :: Q)[i]'hi, x ∉ (P₀ :: Q)[j]'hj)
    (hlink' : ∀ (i j : ℕ) (hi : i < (P₀ :: Q).length) (hj : j < (P₀ :: Q).length),
        j = (i + 1) % (P₀ :: Q).length →
        ∀ x ∈ (P₀ :: Q)[i]'hi, ∀ y ∈ (P₀ :: Q)[j]'hj, (G.Adj x y ↔ (x = t i ∧ y = s j)))
    (hfar : ∀ (i j : ℕ) (hi : i < (P₀ :: Q).length) (hj : j < (P₀ :: Q).length), i ≠ j →
        j ≠ (i + 1) % (P₀ :: Q).length → i ≠ (j + 1) % (P₀ :: Q).length →
        ∀ x ∈ (P₀ :: Q)[i]'hi, ∀ y ∈ (P₀ :: Q)[j]'hj, ¬ G.Adj x y) :
    IsPathFrom G (Q.flatMap id) (s 1) (t Q.length) := by
  have hQne : Q ≠ [] := by
    intro h; rw [h] at hQ2; simp at hQ2
  have hpath' : ∀ (i : ℕ) (hi : i < Q.length),
      IsPathFrom G (Q[i]'hi) (s (i + 1)) (t (i + 1)) := fun i hi =>
    hpath (i + 1) (by simp only [List.length_cons]; omega)
  have hdisj' : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i ≠ j →
      ∀ x ∈ Q[i]'hi, x ∉ Q[j]'hj := fun i j hi hj hij x hx =>
    hdisj (i + 1) (j + 1) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega) (by omega) x hx
  have hlinkQ : ∀ (i : ℕ) (hi : i < Q.length) (hi1 : i + 1 < Q.length),
      ∀ x ∈ Q[i]'hi, ∀ y ∈ Q[i + 1]'hi1,
        (G.Adj x y ↔ (x = t (i + 1) ∧ y = s (i + 1 + 1))) := by
    intro i hi hi1 x hx y hy
    have hxP : x ∈ (P₀ :: Q)[i + 1]'(by simp only [List.length_cons]; omega) := hx
    have hyP : y ∈ (P₀ :: Q)[i + 1 + 1]'(by simp only [List.length_cons]; omega) := hy
    refine hlink' (i + 1) (i + 1 + 1) _ _ ?_ x hxP y hyP
    rw [Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]
  have hfarQ : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i + 1 < j →
      ∀ x ∈ Q[i]'hi, ∀ y ∈ Q[j]'hj, ¬ G.Adj x y := by
    intro i j hi hj hij x hx y hy
    have hxP : x ∈ (P₀ :: Q)[i + 1]'(by simp only [List.length_cons]; omega) := hx
    have hyP : y ∈ (P₀ :: Q)[j + 1]'(by simp only [List.length_cons]; omega) := hy
    have hmod1 : (i + 1 + 1) % (P₀ :: Q).length = i + 1 + 1 := by
      rw [Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]
    have hmod2 : (j + 1 + 1) % (P₀ :: Q).length = 0 ∨
        (j + 1 + 1) % (P₀ :: Q).length = j + 1 + 1 := by
      have hle : j + 1 + 1 ≤ (P₀ :: Q).length := by simp only [List.length_cons]; omega
      rcases eq_or_lt_of_le hle with h | h
      · left; rw [h]; exact Nat.mod_self _
      · right; exact Nat.mod_eq_of_lt h
    refine hfar (i + 1) (j + 1) _ _ (by omega) (by omega) (by omega) x hxP y hyP
  have hQlen : Q.length - 1 + 1 = Q.length := by omega
  have h := chain_isPathFrom G Q (fun i => s (i + 1)) (fun i => t (i + 1)) hQne
    hpath' hdisj' hlinkQ hfarQ
  simp only [hQlen] at h
  exact h

/-- In a cyclic family `P₀ :: Q` of paths, the only edges between `P₀` and the flattened tail `Q`
are the two linking edges at the ends of `P₀`. -/
private theorem cyclic_cross_adj_iff {V : Type*} {G : SimpleGraph V}
    {P₀ : List V} {Q : List (List V)} {s t : ℕ → V} (hQ2 : 2 ≤ Q.length)
    (hpath : ∀ (i : ℕ) (hi : i < (P₀ :: Q).length), IsPathFrom G ((P₀ :: Q)[i]'hi) (s i) (t i))
    (hdisj : ∀ (i j : ℕ) (hi : i < (P₀ :: Q).length) (hj : j < (P₀ :: Q).length), i ≠ j →
        ∀ x ∈ (P₀ :: Q)[i]'hi, x ∉ (P₀ :: Q)[j]'hj)
    (hlink' : ∀ (i j : ℕ) (hi : i < (P₀ :: Q).length) (hj : j < (P₀ :: Q).length),
        j = (i + 1) % (P₀ :: Q).length →
        ∀ x ∈ (P₀ :: Q)[i]'hi, ∀ y ∈ (P₀ :: Q)[j]'hj, (G.Adj x y ↔ (x = t i ∧ y = s j)))
    (hfar : ∀ (i j : ℕ) (hi : i < (P₀ :: Q).length) (hj : j < (P₀ :: Q).length), i ≠ j →
        j ≠ (i + 1) % (P₀ :: Q).length → i ≠ (j + 1) % (P₀ :: Q).length →
        ∀ x ∈ (P₀ :: Q)[i]'hi, ∀ y ∈ (P₀ :: Q)[j]'hj, ¬ G.Adj x y) :
    ∀ x ∈ P₀, ∀ y ∈ Q.flatMap id,
      (G.Adj x y ↔ (x = t 0 ∧ y = s 1) ∨ (x = s 0 ∧ y = t Q.length)) := by
  have hlenP : (P₀ :: Q).length = Q.length + 1 := by simp
  have hmemP : ∀ (j : ℕ) (hj : j < Q.length) (y : V), y ∈ Q[j]'hj →
      ∀ (k : ℕ) (hk : k < (P₀ :: Q).length), k = j + 1 → y ∈ (P₀ :: Q)[k]'hk := by
    intro j hj y hy k hk hkj; subst hkj; exact hy
  have hs1 : s 1 ∈ (P₀ :: Q)[1]'(by simp only [List.length_cons]; omega) := by
    have h := hpath 1 (by simp only [List.length_cons]; omega)
    exact List.mem_of_mem_head? (by rw [h.head?_eq]; rfl)
  have htQ : t Q.length ∈ (P₀ :: Q)[Q.length]'(by simp only [List.length_cons]; omega) := by
    have h := hpath Q.length (by simp only [List.length_cons]; omega)
    exact List.mem_of_mem_getLast? (by rw [h.getLast?_eq]; rfl)
  intro x hx y hy
  obtain ⟨j, hj, hyj⟩ := exists_getElem_of_mem_flatMap_id hy
  have hxP : x ∈ (P₀ :: Q)[0]'(by simp only [List.length_cons]; omega) := hx
  have hyP : y ∈ (P₀ :: Q)[j + 1]'(by simp only [List.length_cons]; omega) :=
    hmemP j hj y hyj (j + 1) _ rfl
  by_cases hj0 : j = 0
  · subst hj0
    have hyP1 : y ∈ (P₀ :: Q)[1]'(by simp only [List.length_cons]; omega) := hyP
    have hlk := hlink' 0 1 (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)
      (by rw [Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]) x hxP y hyP1
    have hne2 : ¬ (x = s 0 ∧ y = t Q.length) := by
      rintro ⟨-, rfl⟩
      exact hdisj Q.length 1 (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) (by omega) _ htQ hyP1
    rw [hlk]; tauto
  · by_cases hjl : j + 1 = Q.length
    · have hyPl : y ∈ (P₀ :: Q)[Q.length]'(by simp only [List.length_cons]; omega) :=
        hmemP j hj y hyj Q.length _ (by omega)
      have hlk := hlink' Q.length 0 (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
        (by rw [hlenP, Nat.mod_self]) y hyPl x hxP
      have hne1 : ¬ (x = t 0 ∧ y = s 1) := by
        rintro ⟨-, rfl⟩
        exact hdisj 1 Q.length (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) (by omega) _ hs1 hyPl
      rw [SimpleGraph.adj_comm, hlk]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact absurd h hne1
        · exact ⟨h2, h1⟩
    · have hmod2 : (j + 1 + 1) % (P₀ :: Q).length = j + 1 + 1 := by
        rw [Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]
      have hnadj : ¬ G.Adj x y := by
        refine hfar 0 (j + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) (by omega) ?_ (by omega) x hxP y hyP
        rw [Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]
        omega
      have hne1 : ¬ (x = t 0 ∧ y = s 1) := by
        rintro ⟨-, rfl⟩
        exact hdisj 1 (j + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) (by omega) _ hs1 hyP
      have hne2 : ¬ (x = s 0 ∧ y = t Q.length) := by
        rintro ⟨-, rfl⟩
        exact hdisj Q.length (j + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) (by omega) _ htQ hyP
      constructor
      · intro h; exact absurd h hnadj
      · rintro (h | h)
        · exact absurd h hne1
        · exact absurd h hne2

/-- Let `P₀, …, P_{m-1}` with `m ≥ 3` be pairwise disjoint paths of `G`, where `Pᵢ` runs from `sᵢ`
to `tᵢ`. Suppose the only edge between `Pᵢ` and `P_{i+1}` is `tᵢ s_{i+1}`, with indices modulo `m`,
and there are no edges between other pairs. Then the concatenation of the paths is a hole of `G`. -/
theorem isHoleList_flatMap_of_cyclic {V : Type*} (G : SimpleGraph V)
    (P : List (List V)) (s t : ℕ → V)
    (hm : 3 ≤ P.length)
    (hpath : ∀ (i : ℕ) (hi : i < P.length), IsPathFrom G (P[i]'hi) (s i) (t i))
    (hdisj : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j →
        ∀ x ∈ P[i]'hi, x ∉ P[j]'hj)
    (hlink : ∀ (i : ℕ) (hi : i < P.length),
        ∀ x ∈ P[i]'hi, ∀ y ∈ P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)),
          (G.Adj x y ↔ (x = t i ∧ y = s ((i + 1) % P.length))))
    (hfar : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j →
        j ≠ (i + 1) % P.length → i ≠ (j + 1) % P.length →
        ∀ x ∈ P[i]'hi, ∀ y ∈ P[j]'hj, ¬ G.Adj x y)
    (h4 : 4 ≤ (P.flatMap id).length) :
    IsHoleList G (P.flatMap id) := by
  have hlink' : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), j = (i + 1) % P.length →
      ∀ x ∈ P[i]'hi, ∀ y ∈ P[j]'hj, (G.Adj x y ↔ (x = t i ∧ y = s j)) := by
    intro i j hi hj hji x hx y hy
    subst hji
    exact hlink i hi x hx y hy
  obtain ⟨P₀, Q, rfl⟩ : ∃ P₀ Q, P = P₀ :: Q := by
    cases P with
    | nil => simp at hm
    | cons a l => exact ⟨a, l, rfl⟩
  have hQ2 : 2 ≤ Q.length := by simp only [List.length_cons] at hm; omega
  have hchain := cyclic_tail_isPathFrom hQ2 hpath hdisj hlink' hfar
  have hP₀ : IsPathFrom G P₀ (s 0) (t 0) := hpath 0 (by simp)
  have hdisjPQ : ∀ x ∈ P₀, x ∉ Q.flatMap id := by
    intro x hx hmem
    obtain ⟨j, hj, hxj⟩ := exists_getElem_of_mem_flatMap_id hmem
    exact hdisj 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
      (by omega) x hx hxj
  have hcross := cyclic_cross_adj_iff hQ2 hpath hdisj hlink' hfar
  have hlen4 : 4 ≤ P₀.length + (Q.flatMap id).length := by
    simpa [List.flatMap_cons] using h4
  have hhole := glue_hole hP₀ hchain hdisjPQ hcross hlen4
  rw [List.flatMap_cons]
  simpa using hhole

/-- The length of the concatenated hole is the sum of the numbers of vertices of the paths. -/
theorem holeLength_flatMap {V : Type*} (P : List (List V)) :
    holeLength (P.flatMap id) = (P.map List.length).sum := by
  simp [holeLength]

end PaperLib.PerfectGraph
