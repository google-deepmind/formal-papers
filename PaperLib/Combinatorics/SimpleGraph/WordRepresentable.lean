/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.List.Rotate

/-!
# Word-Representable Simple Graphs and the Representation Number

This module develops the theory of word-representable simple graphs on arbitrary vertex types:
alternation of distinct letters in a word, word representations of a simple graph, $k$-uniform
word-representability, the representation number $\mathcal{R}(G) \in \mathbb{N} \cup \{\infty\}$,
monotone invariance under induced subgraph embeddings and cyclic shifts, occurrence-position
characterizations, extremal values on complete and edgeless graphs, and the open lower-bound
conjecture for toroidal grid graphs $C_m \square C_n$.

## Main declarations

* `SimpleGraph.AlternatesIn`, `SimpleGraph.alternatesIn_def`, `SimpleGraph.alternatesIn_comm`,
  `SimpleGraph.not_alternatesIn_self`, `SimpleGraph.not_alternatesIn_nil`,
  `SimpleGraph.alternatesIn_map_iff`, `SimpleGraph.alternatesIn_filter_iff`,
  `SimpleGraph.alternatesIn_rotate_iff`: alternation of two distinct vertices in a word and its
  invariance under injective relabeling, letter filtering, and cyclic rotation of equinumerous
  letters.
* `SimpleGraph.occPos`, `SimpleGraph.occPos_le_length`, `SimpleGraph.occPos_lt_length_iff`,
  `SimpleGraph.occPos_eq_length_iff`, `SimpleGraph.getElem_occPos`,
  `SimpleGraph.occPos_strictMono`, `SimpleGraph.occPos_eq_iff`, `SimpleGraph.occPos_map`,
  `SimpleGraph.occPos_append_left`, `SimpleGraph.occPos_append_right`,
  `SimpleGraph.occPos_filter_lt_iff`: zero-indexed occurrence positions of a letter in a word and
  their behavior under injective relabeling, concatenation, and filtering.
* `SimpleGraph.Represents`, `SimpleGraph.Represents.rotate`, `SimpleGraph.IsKRepresentable`,
  `SimpleGraph.WordRepresentable`, `SimpleGraph.repNumber`, `SimpleGraph.repNumber_eq_top_iff`:
  graph representation by a word, cyclic-rotation invariance of uniform representations,
  $k$-uniform representability, word-representability, and the extended representation number
  in `ℕ∞`.
* `SimpleGraph.Represents.exists_between_occPos`, `SimpleGraph.Represents.occPos_lt_succ`,
  `SimpleGraph.alternatesIn_iff_occPos_two`, `SimpleGraph.alternatesIn_iff_occPos_three`:
  occurrence-order inequalities along edges and interleaving characterizations for $2$- and
  $3$-uniform words.
* `SimpleGraph.IsKRepresentable.of_embedding`, `SimpleGraph.IsKRepresentable.of_iso`,
  `SimpleGraph.repNumber_le_of_embedding`, `SimpleGraph.repNumber_congr`,
  `SimpleGraph.three_le_repNumber_iff`, `SimpleGraph.repNumber_eq_of_isKRepresentable`,
  `SimpleGraph.repNumber_top`, `SimpleGraph.repNumber_bot`: hereditary monotonicity, isomorphism
  invariance, lower-bound criteria, and complete/edgeless benchmarks.
* `SimpleGraph.ToroidalGridWordRepConjecture`, `SimpleGraph.toroidalGridWordRepConjecture_def`:
  the open conjecture that $\mathcal{R}(C_m \square C_n) \ge 4$ for $m, n \ge 3$ with
  $m + n \ge 8$.

## References

* Nawaf Shafi Alshammari, Sergey Kitaev, Artem Pyatkin, *On the representation number of grid
  graphs and cylindric grid graphs*, arXiv:2507.16469 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Alternation of Letters in Words -/

section Alternation

variable {V W : Type*}

private def AltPrefix : List V → V → V → Prop
  | [], _, _ => True
  | z :: zs, x, y =>
    (z = x ∧ AltPrefix zs y x) ∨ (z ≠ x ∧ z ≠ y ∧ AltPrefix zs x y)

private lemma altPrefix_filter_iff {w : List V} {p : V → Bool} {x y : V}
    (hx : p x = true) (hy : p y = true) :
    AltPrefix (w.filter p) x y ↔ AltPrefix w x y := by
  induction w generalizing x y with
  | nil => simp [AltPrefix]
  | cons z zs ih =>
    by_cases hpz : p z = true
    · simp only [List.filter_cons_of_pos hpz, AltPrefix]
      exact or_congr (and_congr_right fun _ ↦ ih hy hx)
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih hx hy)
    · have hpz' : p z = false := Bool.eq_false_iff.mpr hpz
      have hzx : z ≠ x := fun h ↦ by subst h; simp [hx] at hpz'
      have hzy : z ≠ y := fun h ↦ by subst h; simp [hy] at hpz'
      simp only [List.filter_cons_of_neg hpz, AltPrefix, hzx, hzy, false_and, ne_eq,
        not_false_eq_true, true_and, false_or]
      exact ih hx hy

private lemma altPrefix_map_iff {w : List V} {f : V → W} (hf : Function.Injective f) (x y : V) :
    AltPrefix (w.map f) (f x) (f y) ↔ AltPrefix w x y := by
  induction w generalizing x y with
  | nil => simp [AltPrefix]
  | cons z zs ih =>
    simp only [List.map_cons, AltPrefix, hf.eq_iff, ne_eq]
    exact or_congr (and_congr_right fun _ ↦ ih y x)
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih x y)

private lemma altPrefix_append_iff [DecidableEq V] {w₁ w₂ : List V} {x y : V} (hxy : x ≠ y) :
    AltPrefix (w₁ ++ w₂) x y ↔
      AltPrefix w₁ x y ∧
        (Even (w₁.count x + w₁.count y) ∧ AltPrefix w₂ x y ∨
          Odd (w₁.count x + w₁.count y) ∧ AltPrefix w₂ y x) := by
  induction w₁ generalizing x y with
  | nil =>
    simp [AltPrefix]
  | cons z zs ih =>
    simp only [List.cons_append, AltPrefix]
    by_cases hzx : z = x
    · subst hzx
      rw [ih hxy.symm]
      have hcnt : (z :: zs).count z + (z :: zs).count y = zs.count y + zs.count z + 1 := by
        simp [hxy]
        omega
      simp only [hxy, ne_eq, not_true_eq_false, false_and, or_false, true_and, hcnt,
        Nat.even_add_one, Nat.odd_add_one, Nat.not_even_iff_odd, Nat.not_odd_iff_even]
      tauto
    · by_cases hzy : z = y
      · subst hzy
        simp [hzx]
      · rw [ih hxy]
        have hcnt : (z :: zs).count x + (z :: zs).count y = zs.count x + zs.count y := by
          simp [hzx, hzy]
        simp only [hzx, hzy, false_and, ne_eq, not_false_eq_true, true_and, false_or, hcnt]

private lemma altPrefix_iff_index {w : List V} {x y : V} (hxy : x ≠ y) :
    AltPrefix w x y ↔
      (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
        i < j → w[i] = x → w[j] = x → ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = y) ∧
      (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
        i < j → w[i] = y → w[j] = y → ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = x) ∧
      (∀ (j : ℕ) (hj : j < w.length),
        w[j] = y → ∃ (i : ℕ) (hi : i < w.length), i < j ∧ w[i] = x) := by
  induction w generalizing x y with
  | nil =>
    simp [AltPrefix]
  | cons z zs ih =>
    simp only [AltPrefix]
    constructor
    · intro h
      rcases h with ⟨rfl, hzs⟩ | ⟨hzx, hzy, hzs⟩
      · obtain ⟨h1, h2, h3⟩ := (ih hxy.symm).mp hzs
        refine ⟨?_, ?_, ?_⟩
        · intro i j hi hj hij hwi hwj
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwj
              obtain ⟨k', hk', hkj, hwk⟩ := h3 j' (Nat.lt_of_succ_lt_succ hj) hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_pos _, Nat.succ_lt_succ hkj, hwk⟩
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwi hwj
              obtain ⟨k', hk', hik, hkj, hwk⟩ :=
                h2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik, Nat.succ_lt_succ hkj, hwk⟩
        · intro i j hi hj hij hwi hwj
          cases i with
          | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hxy
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwi hwj
              obtain ⟨k', hk', hik, hkj, hwk⟩ :=
                h1 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik, Nat.succ_lt_succ hkj, hwk⟩
        · intro j hj hwj
          cases j with
          | zero => simp only [List.getElem_cons_zero] at hwj; exact absurd hwj hxy
          | succ j' => exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := (ih hxy).mp hzs
        refine ⟨?_, ?_, ?_⟩
        · intro i j hi hj hij hwi hwj
          cases i with
          | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hzx
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwi hwj
              obtain ⟨k', hk', hik, hkj, hwk⟩ :=
                h1 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik, Nat.succ_lt_succ hkj, hwk⟩
        · intro i j hi hj hij hwi hwj
          cases i with
          | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hzy
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hwi hwj
              obtain ⟨k', hk', hik, hkj, hwk⟩ :=
                h2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
              exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hik, Nat.succ_lt_succ hkj, hwk⟩
        · intro j hj hwj
          cases j with
          | zero => simp only [List.getElem_cons_zero] at hwj; exact absurd hwj hzy
          | succ j' =>
            simp only [List.getElem_cons_succ] at hwj
            obtain ⟨i', hi', hij', hwi⟩ := h3 j' (Nat.lt_of_succ_lt_succ hj) hwj
            exact ⟨i' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hij', hwi⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hzx : z = x
      · subst hzx
        refine Or.inl ⟨rfl, (ih hxy.symm).mpr ⟨?_, ?_, ?_⟩⟩
        · intro i j hi hj hij hwi hwj
          obtain ⟨k, hk, hik, hkj, hwk⟩ :=
            h2 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              (Nat.succ_lt_succ hij) hwi hwj
          cases k with
          | zero => omega
          | succ k' =>
            exact ⟨k', Nat.lt_of_succ_lt_succ hk, Nat.lt_of_succ_lt_succ hik,
              Nat.lt_of_succ_lt_succ hkj, hwk⟩
        · intro i j hi hj hij hwi hwj
          obtain ⟨k, hk, hik, hkj, hwk⟩ :=
            h1 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              (Nat.succ_lt_succ hij) hwi hwj
          cases k with
          | zero => omega
          | succ k' =>
            exact ⟨k', Nat.lt_of_succ_lt_succ hk, Nat.lt_of_succ_lt_succ hik,
              Nat.lt_of_succ_lt_succ hkj, hwk⟩
        · intro j hj hwj
          obtain ⟨k, hk, _, hkj, hwk⟩ :=
            h1 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_pos _) rfl hwj
          cases k with
          | zero => omega
          | succ k' =>
            exact ⟨k', Nat.lt_of_succ_lt_succ hk, Nat.lt_of_succ_lt_succ hkj, hwk⟩
      · have hzy : z ≠ y := by
          intro hzy; subst hzy
          obtain ⟨i, hi, hi0, _⟩ := h3 0 (Nat.succ_pos _) rfl
          omega
        refine Or.inr ⟨hzx, hzy, (ih hxy).mpr ⟨?_, ?_, ?_⟩⟩
        · intro i j hi hj hij hwi hwj
          obtain ⟨k, hk, hik, hkj, hwk⟩ :=
            h1 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              (Nat.succ_lt_succ hij) hwi hwj
          cases k with
          | zero => omega
          | succ k' =>
            exact ⟨k', Nat.lt_of_succ_lt_succ hk, Nat.lt_of_succ_lt_succ hik,
              Nat.lt_of_succ_lt_succ hkj, hwk⟩
        · intro i j hi hj hij hwi hwj
          obtain ⟨k, hk, hik, hkj, hwk⟩ :=
            h2 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              (Nat.succ_lt_succ hij) hwi hwj
          cases k with
          | zero => omega
          | succ k' =>
            exact ⟨k', Nat.lt_of_succ_lt_succ hk, Nat.lt_of_succ_lt_succ hik,
              Nat.lt_of_succ_lt_succ hkj, hwk⟩
        · intro j hj hwj
          obtain ⟨i, hi, hij', hwi⟩ := h3 (j + 1) (Nat.succ_lt_succ hj) hwj
          cases i with
          | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hzx
          | succ i' =>
            exact ⟨i', Nat.lt_of_succ_lt_succ hi, Nat.lt_of_succ_lt_succ hij', hwi⟩

/-- Two letters `x` and `y` **alternate** in a word `w` if `x ≠ y`, both appear in `w`, every
pair of occurrences of `x` encloses an occurrence of `y`, and every pair of occurrences of `y`
encloses an occurrence of `x`. -/
def AlternatesIn (w : List V) (x y : V) : Prop :=
  x ≠ y ∧ x ∈ w ∧ y ∈ w ∧
    (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      i < j → w[i] = x → w[j] = x →
      ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = y) ∧
    (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      i < j → w[i] = y → w[j] = y →
      ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = x)

/-- Definitional unfolding of `SimpleGraph.AlternatesIn`. -/
lemma alternatesIn_def (w : List V) (x y : V) :
    AlternatesIn w x y ↔
      x ≠ y ∧ x ∈ w ∧ y ∈ w ∧
        (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
          i < j → w[i] = x → w[j] = x →
          ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = y) ∧
        (∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
          i < j → w[i] = y → w[j] = y →
          ∃ (k : ℕ) (hk : k < w.length), i < k ∧ k < j ∧ w[k] = x) :=
  Iff.rfl

private theorem alternatesIn_iff_altPrefix {w : List V} {x y : V} :
    AlternatesIn w x y ↔ x ≠ y ∧ x ∈ w ∧ y ∈ w ∧ (AltPrefix w x y ∨ AltPrefix w y x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hxy, hx, hy, h1, h2⟩
    refine ⟨hxy, hx, hy, ?_⟩
    by_cases hfirst : ∀ (j : ℕ) (hj : j < w.length), w[j] = y →
        ∃ (i : ℕ) (hi : i < w.length), i < j ∧ w[i] = x
    · exact Or.inl ((altPrefix_iff_index hxy).mpr ⟨h1, h2, hfirst⟩)
    · push Not at hfirst
      obtain ⟨j₀, hj₀, hwj₀, hno⟩ := hfirst
      refine Or.inr ((altPrefix_iff_index hxy.symm).mpr ⟨h2, h1, fun i hi hwi ↦ ?_⟩)
      by_cases hij : i < j₀
      · exact False.elim (hno i hi hij hwi)
      · have hne : j₀ ≠ i := fun h ↦ hxy (hwi.symm.trans (h ▸ hwj₀))
        exact ⟨j₀, hj₀, by omega, hwj₀⟩
  · rintro ⟨hxy, hx, hy, hprefix⟩
    refine ⟨hxy, hx, hy, ?_⟩
    rcases hprefix with h1 | h2
    · obtain ⟨a, b, _⟩ := (altPrefix_iff_index hxy).mp h1
      exact ⟨a, b⟩
    · obtain ⟨a, b, _⟩ := (altPrefix_iff_index hxy.symm).mp h2
      exact ⟨b, a⟩

/-- Distinctness of alternating letters. -/
lemma AlternatesIn.ne {w : List V} {x y : V} (h : AlternatesIn w x y) : x ≠ y := h.1

/-- Membership of the first letter when two letters alternate in a word. -/
lemma AlternatesIn.mem_left {w : List V} {x y : V} (h : AlternatesIn w x y) : x ∈ w := h.2.1

/-- Membership of the second letter when two letters alternate in a word. -/
lemma AlternatesIn.mem_right {w : List V} {x y : V} (h : AlternatesIn w x y) : y ∈ w := h.2.2.1

/-- Alternation in a word is symmetric. -/
lemma AlternatesIn.symm {w : List V} {x y : V} (h : AlternatesIn w x y) : AlternatesIn w y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- Commutativity of `SimpleGraph.AlternatesIn`. -/
@[grind =] lemma alternatesIn_comm (w : List V) (x y : V) :
    AlternatesIn w x y ↔ AlternatesIn w y x :=
  ⟨AlternatesIn.symm, AlternatesIn.symm⟩

/-- No letter alternates with itself in any word. -/
@[simp] lemma not_alternatesIn_self (w : List V) (x : V) : ¬ AlternatesIn w x x :=
  fun h ↦ h.1 rfl

/-- No two letters alternate in the empty word. -/
@[simp] lemma not_alternatesIn_nil (x y : V) : ¬ AlternatesIn ([] : List V) x y :=
  fun h ↦ List.not_mem_nil h.mem_left

/-- Injective relabeling preserves and reflects alternation of letters. -/
lemma alternatesIn_map_iff {w : List V} {f : V → W}
    (hf : Function.Injective f) (x y : V) :
    AlternatesIn (w.map f) (f x) (f y) ↔ AlternatesIn w x y := by
  rw [alternatesIn_iff_altPrefix, alternatesIn_iff_altPrefix]
  simp only [ne_eq, hf.eq_iff, List.mem_map_of_injective hf, altPrefix_map_iff hf]

/-- Filtering a word by a predicate that retains `x` and `y` preserves and reflects alternation
between `x` and `y`. -/
lemma alternatesIn_filter_iff {w : List V} {p : V → Bool} {x y : V}
    (hx : p x = true) (hy : p y = true) :
    AlternatesIn (w.filter p) x y ↔ AlternatesIn w x y := by
  rw [alternatesIn_iff_altPrefix, alternatesIn_iff_altPrefix]
  simp only [List.mem_filter, hx, hy, and_true, altPrefix_filter_iff hx hy,
    altPrefix_filter_iff hy hx]

/-- Cyclic rotation of a word preserves and reflects alternation between any two letters that
appear the same number of times in the word. -/
theorem alternatesIn_rotate_iff [DecidableEq V] {w : List V} {x y : V}
    (hcnt : w.count x = w.count y) (k : ℕ) :
    AlternatesIn (w.rotate k) x y ↔ AlternatesIn w x y := by
  by_cases hlen : w.length = 0
  · rw [List.length_eq_zero_iff] at hlen; subst hlen; simp [AlternatesIn]
  · have hrot : w.rotate k = w.drop (k % w.length) ++ w.take (k % w.length) := by
      rw [← List.rotate_mod]
      exact List.rotate_eq_drop_append_take (Nat.mod_lt k (Nat.pos_of_ne_zero hlen)).le
    have hsplit : w = w.take (k % w.length) ++ w.drop (k % w.length) :=
      (List.take_append_drop (k % w.length) w).symm
    have hmem : ∀ z : V, z ∈ w.drop (k % w.length) ++ w.take (k % w.length) ↔ z ∈ w := by
      intro z
      rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]
    rw [alternatesIn_iff_altPrefix, alternatesIn_iff_altPrefix]
    simp only [hrot, hmem]
    refine and_congr_right fun hxy ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    set a := w.take (k % w.length)
    set b := w.drop (k % w.length)
    have hcnt' : a.count x + b.count x = a.count y + b.count y := by
      have hx : w.count x = a.count x + b.count x := by
        conv_lhs => rw [hsplit]
        exact List.count_append
      have hy : w.count y = a.count y + b.count y := by
        conv_lhs => rw [hsplit]
        exact List.count_append
      omega
    have hpar : Even (a.count x + a.count y) ↔ Even (b.count x + b.count y) := by
      have heven : Even ((a.count x + a.count y) + (b.count x + b.count y)) := by
        refine ⟨a.count x + b.count x, ?_⟩
        omega
      rwa [Nat.even_add] at heven
    have hodd : Odd (a.count x + a.count y) ↔ Odd (b.count x + b.count y) := by
      rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hpar]
    have h1 := altPrefix_append_iff (w₁ := b) (w₂ := a) hxy
    have h2 := altPrefix_append_iff (w₁ := b) (w₂ := a) hxy.symm
    have h3 : AltPrefix w x y ↔
        AltPrefix a x y ∧
          (Even (a.count x + a.count y) ∧ AltPrefix b x y ∨
            Odd (a.count x + a.count y) ∧ AltPrefix b y x) := by
      conv_lhs => rw [hsplit]
      exact altPrefix_append_iff hxy
    have h4 : AltPrefix w y x ↔
        AltPrefix a y x ∧
          (Even (a.count y + a.count x) ∧ AltPrefix b y x ∨
            Odd (a.count y + a.count x) ∧ AltPrefix b x y) := by
      conv_lhs => rw [hsplit]
      exact altPrefix_append_iff hxy.symm
    rw [h1, h2, h3, h4]
    have hcomm1 : a.count y + a.count x = a.count x + a.count y := Nat.add_comm _ _
    have hcomm2 : b.count y + b.count x = b.count x + b.count y := Nat.add_comm _ _
    rw [hcomm1, hcomm2, hpar, hodd]
    constructor
    · rintro (⟨hb, (⟨heb, ha⟩ | ⟨hob, ha⟩)⟩ | ⟨hb, (⟨heb, ha⟩ | ⟨hob, ha⟩)⟩)
      · exact Or.inl ⟨ha, Or.inl ⟨heb, hb⟩⟩
      · exact Or.inr ⟨ha, Or.inr ⟨hob, hb⟩⟩
      · exact Or.inr ⟨ha, Or.inl ⟨heb, hb⟩⟩
      · exact Or.inl ⟨ha, Or.inr ⟨hob, hb⟩⟩
    · rintro (⟨ha, (⟨hea, hb⟩ | ⟨hoa, hb⟩)⟩ | ⟨ha, (⟨hea, hb⟩ | ⟨hoa, hb⟩)⟩)
      · exact Or.inl ⟨hb, Or.inl ⟨hea, ha⟩⟩
      · exact Or.inr ⟨hb, Or.inr ⟨hoa, ha⟩⟩
      · exact Or.inr ⟨hb, Or.inl ⟨hea, ha⟩⟩
      · exact Or.inl ⟨hb, Or.inr ⟨hoa, ha⟩⟩

end Alternation

/-! ### 2. Occurrence Positions in Words -/

section OccPos

variable {V : Type*}

/-- Zero-indexed position of the `k`-th occurrence (counting from `0`) of letter `x` in word `w`,
returning `w.length` if `x` appears at most `k` times in `w`. -/
noncomputable def occPos : List V → V → ℕ → ℕ
  | [], _, _ => 0
  | a :: as, x, k =>
    by
      classical
      exact if a = x then
        match k with
        | 0 => 0
        | k' + 1 => occPos as x k' + 1
      else occPos as x k + 1

@[simp, grind =] lemma occPos_nil (x : V) (k : ℕ) : occPos ([] : List V) x k = 0 := by
  rw [occPos]

lemma occPos_cons_eq (a : V) (as : List V) (k : ℕ) :
    occPos (a :: as) a k = match k with | 0 => 0 | k' + 1 => occPos as a k' + 1 := by
  cases k <;> simp [occPos]

@[simp, grind =] lemma occPos_cons_zero (a : V) (as : List V) :
    occPos (a :: as) a 0 = 0 := by
  simp [occPos_cons_eq]

@[simp, grind =] lemma occPos_cons_succ (a : V) (as : List V) (k : ℕ) :
    occPos (a :: as) a (k + 1) = occPos as a k + 1 := by
  simp [occPos_cons_eq]

lemma occPos_cons_ne {a x : V} (h : a ≠ x) (as : List V) (k : ℕ) :
    occPos (a :: as) x k = occPos as x k + 1 := by
  simp [occPos, h]

/-- Every occurrence position in `w` is bounded above by `w.length`. -/
lemma occPos_le_length (w : List V) (x : V) (k : ℕ) : occPos w x k ≤ w.length := by
  induction w generalizing k with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      cases k with
      | zero => simp
      | succ k' =>
        simp only [occPos_cons_succ, List.length_cons]
        exact Nat.succ_le_succ (ih k')
    · simp only [occPos_cons_ne hax, List.length_cons]
      exact Nat.succ_le_succ (ih k)

/-- `occPos w x k < w.length` holds if and only if `x` occurs strictly more than `k` times
in `w`. -/
lemma occPos_lt_length_iff [DecidableEq V] {w : List V} {x : V} {k : ℕ} :
    occPos w x k < w.length ↔ k < w.count x := by
  induction w generalizing k with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      cases k with
      | zero => simp
      | succ k' =>
        simp only [occPos_cons_succ, List.length_cons, List.count_cons_self,
          Nat.succ_lt_succ_iff]
        exact ih
    · have hcnt : (a :: as).count x = as.count x := by simp [hax]
      simp only [occPos_cons_ne hax, List.length_cons, hcnt, Nat.succ_lt_succ_iff]
      exact ih

/-- `occPos w x k = w.length` holds if and only if `x` occurs at most `k` times in `w`. -/
lemma occPos_eq_length_iff [DecidableEq V] {w : List V} {x : V} {k : ℕ} :
    occPos w x k = w.length ↔ w.count x ≤ k := by
  have hle : occPos w x k ≤ w.length := occPos_le_length w x k
  have hlt : occPos w x k < w.length ↔ k < w.count x := occPos_lt_length_iff
  omega

/-- When `k < w.count x`, the entry of `w` at `occPos w x k` is `x`. -/
lemma getElem_occPos [DecidableEq V] {w : List V} {x : V} {k : ℕ} (hk : k < w.count x) :
    w[occPos w x k]'(occPos_lt_length_iff.mpr hk) = x := by
  induction w generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.count_cons_self, Nat.succ_lt_succ_iff] at hk
        simp only [occPos_cons_succ, List.getElem_cons_succ]
        exact ih hk
    · have hk' : k < as.count x := by simpa [List.count_cons, hax] using hk
      simp only [occPos_cons_ne hax, List.getElem_cons_succ]
      exact ih hk'

/-- Earlier occurrences of the same letter appear strictly to the left of later occurrences. -/
lemma occPos_strictMono [DecidableEq V] {w : List V} {x : V} {i j : ℕ}
    (hij : i < j) (hj : j < w.count x) :
    occPos w x i < occPos w x j := by
  induction w generalizing i j with
  | nil => simp at hj
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp only [List.count_cons_self] at hj
      cases j with
      | zero => omega
      | succ j' =>
        cases i with
        | zero =>
          simp only [occPos_cons_zero, occPos_cons_succ]
          exact Nat.succ_pos _
        | succ i' =>
          simp only [occPos_cons_succ, Nat.succ_lt_succ_iff]
          exact ih (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
    · have hj' : j < as.count x := by simpa [List.count_cons, hax] using hj
      simp only [occPos_cons_ne hax, Nat.succ_lt_succ_iff]
      exact ih hij hj'

/-- Unique characterization of `pos < w.length ∧ occPos w x k = pos`: `w[pos] = x` and the
prefix `w.take pos` contains exactly `k` occurrences of `x`. -/
theorem occPos_eq_iff [DecidableEq V] {w : List V} {x : V} {k pos : ℕ} :
    pos < w.length ∧ occPos w x k = pos ↔
      ∃ (hpos : pos < w.length), w[pos] = x ∧ (w.take pos).count x = k := by
  induction w generalizing k pos with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      cases k with
      | zero =>
        simp only [occPos_cons_zero, List.length_cons]
        constructor
        · rintro ⟨_, rfl⟩; exact ⟨Nat.succ_pos _, rfl, by simp⟩
        · rintro ⟨hpos, hw, hcnt⟩
          cases pos with
          | zero => exact ⟨Nat.succ_pos _, rfl⟩
          | succ pos' =>
            simp only [List.take_succ_cons, List.count_cons_self] at hcnt
            omega
      | succ k' =>
        simp only [occPos_cons_succ, List.length_cons]
        constructor
        · rintro ⟨hpos, rfl⟩
          obtain ⟨hpos', hw', hcnt'⟩ := ih.mp ⟨Nat.lt_of_succ_lt_succ hpos, rfl⟩
          exact ⟨Nat.succ_lt_succ hpos', hw', by simp [hcnt']⟩
        · rintro ⟨hpos, hw, hcnt⟩
          cases pos with
          | zero => simp at hcnt
          | succ pos' =>
            simp only [List.getElem_cons_succ] at hw
            simp only [List.take_succ_cons, List.count_cons_self, Nat.succ.injEq] at hcnt
            obtain ⟨_, heq⟩ := ih.mpr ⟨Nat.lt_of_succ_lt_succ hpos, hw, hcnt⟩
            exact ⟨hpos, congrArg Nat.succ heq⟩
    · simp only [occPos_cons_ne hax, List.length_cons]
      constructor
      · rintro ⟨hpos, rfl⟩
        obtain ⟨hpos', hw', hcnt'⟩ := ih.mp ⟨Nat.lt_of_succ_lt_succ hpos, rfl⟩
        refine ⟨Nat.succ_lt_succ hpos', hw', ?_⟩
        simp [List.take_succ_cons, hax, hcnt']
      · rintro ⟨hpos, hw, hcnt⟩
        cases pos with
        | zero => simp only [List.getElem_cons_zero] at hw; exact absurd hw hax
        | succ pos' =>
          simp only [List.getElem_cons_succ] at hw
          have hcnt' : (as.take pos').count x = k := by
            simpa [List.take_succ_cons, hax] using hcnt
          obtain ⟨_, heq⟩ := ih.mpr ⟨Nat.lt_of_succ_lt_succ hpos, hw, hcnt'⟩
          exact ⟨hpos, congrArg Nat.succ heq⟩

/-- Injective relabeling preserves occurrence positions. -/
lemma occPos_map {W : Type*} {w : List V} {f : V → W}
    (hf : Function.Injective f) (x : V) (k : ℕ) :
    occPos (w.map f) (f x) k = occPos w x k := by
  induction w generalizing k with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      cases k with
      | zero => simp
      | succ k' => simp [ih k']
    · simp [occPos_cons_ne hax, occPos_cons_ne (hf.ne hax), ih k]

/-- If `x` occurs strictly more than `k` times in `w₁`, its `k`-th occurrence in `w₁ ++ w₂`
lies inside the prefix `w₁` at `occPos w₁ x k`. -/
lemma occPos_append_left [DecidableEq V] {w₁ w₂ : List V} {x : V} {k : ℕ}
    (hk : k < w₁.count x) :
    occPos (w₁ ++ w₂) x k = occPos w₁ x k := by
  induction w₁ generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.count_cons_self, Nat.succ_lt_succ_iff] at hk
        simp [ih hk]
    · have hk' : k < as.count x := by simpa [List.count_cons, hax] using hk
      simp [occPos_cons_ne hax, ih hk']

/-- If `x` occurs at most `k` times in `w₁`, its `k`-th occurrence position in `w₁ ++ w₂` shifts
by `w₁.length` to the `(k - w₁.count x)`-th occurrence position in `w₂`. -/
lemma occPos_append_right [DecidableEq V] {w₁ w₂ : List V} {x : V} {k : ℕ}
    (hk : w₁.count x ≤ k) :
    occPos (w₁ ++ w₂) x k = w₁.length + occPos w₂ x (k - w₁.count x) := by
  induction w₁ generalizing k with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp only [List.count_cons_self] at hk
      cases k with
      | zero => omega
      | succ k' =>
        have hk' : as.count a ≤ k' := Nat.le_of_succ_le_succ hk
        simp only [List.cons_append, occPos_cons_succ, List.length_cons, List.count_cons_self,
          Nat.succ_sub_succ_eq_sub, ih hk']
        omega
    · have hk' : as.count x ≤ k := by simpa [List.count_cons, hax] using hk
      have hcnt : (a :: as).count x = as.count x := by simp [hax]
      simp only [List.cons_append, occPos_cons_ne hax, List.length_cons, hcnt, ih hk']
      omega

/-- Filtering a word by a predicate that retains `x` and `y` preserves and reflects strict order
between occurrence positions of `x` and `y`. -/
theorem occPos_filter_lt_iff {w : List V} {p : V → Bool} {x y : V}
    (hx : p x = true) (hy : p y = true) {i j : ℕ} :
    occPos (w.filter p) x i < occPos (w.filter p) y j ↔ occPos w x i < occPos w y j := by
  induction w generalizing i j with
  | nil => simp
  | cons a as ih =>
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa]
      by_cases hax : a = x
      · subst hax
        by_cases hay : a = y
        · subst hay
          cases i with
          | zero =>
            cases j with
            | zero => simp
            | succ j' => simp
          | succ i' =>
            cases j with
            | zero => simp
            | succ j' =>
              simp only [occPos_cons_succ, Nat.succ_lt_succ_iff]
              exact ih
        · cases i with
          | zero => simp [occPos_cons_ne hay]
          | succ i' =>
            simp only [occPos_cons_succ, occPos_cons_ne hay, Nat.succ_lt_succ_iff]
            exact ih
      · by_cases hay : a = y
        · subst hay
          cases j with
          | zero => simp [occPos_cons_ne hax]
          | succ j' =>
            simp only [occPos_cons_ne hax, occPos_cons_succ, Nat.succ_lt_succ_iff]
            exact ih
        · simp only [occPos_cons_ne hax, occPos_cons_ne hay, Nat.succ_lt_succ_iff]
          exact ih
    · have hax : a ≠ x := fun h ↦ hpa (h ▸ hx)
      have hay : a ≠ y := fun h ↦ hpa (h ▸ hy)
      rw [List.filter_cons_of_neg hpa, occPos_cons_ne hax, occPos_cons_ne hay,
        Nat.succ_lt_succ_iff]
      exact ih

end OccPos

/-! ### 3. Word-Representability and Representation Number -/

section WordRepresentable

variable {V W : Type*}

/-- Multiplicity of letter `v` in word `w` without requiring `[DecidableEq V]`. -/
noncomputable def letterCount (w : List V) (v : V) : ℕ :=
  w.countP fun u ↦ by classical exact decide (u = v)

/-- When `[DecidableEq V]` is available, `SimpleGraph.letterCount` coincides with `List.count`. -/
@[simp, grind =] lemma letterCount_eq_count [DecidableEq V] (w : List V) (v : V) :
    letterCount w v = w.count v := by
  rw [letterCount, List.count_eq_countP]
  congr 1
  funext u
  exact decide_eq_decide.mpr Iff.rfl

/-- A word `w` over `V` **represents** a simple graph `G` on `V` if every vertex of `V` appears in
`w`, and any two distinct vertices alternate in `w` if and only if they are adjacent in `G`. -/
def Represents (w : List V) (G : SimpleGraph V) : Prop :=
  (∀ v : V, v ∈ w) ∧ ∀ ⦃x y : V⦄, x ≠ y → (AlternatesIn w x y ↔ G.Adj x y)

/-- Definitional unfolding of `SimpleGraph.Represents`. -/
lemma represents_def (w : List V) (G : SimpleGraph V) :
    G.Represents w ↔
      (∀ v : V, v ∈ w) ∧ ∀ ⦃x y : V⦄, x ≠ y → (AlternatesIn w x y ↔ G.Adj x y) :=
  Iff.rfl

/-- Every vertex of `G` occurs in any word representing `G`. -/
lemma Represents.mem {G : SimpleGraph V} {w : List V} (hw : G.Represents w) (v : V) :
    v ∈ w :=
  hw.1 v

/-- Two distinct vertices alternate in a representing word if and only if they are adjacent. -/
lemma Represents.alternatesIn_iff {G : SimpleGraph V} {w : List V} (hw : G.Represents w)
    {x y : V} (hxy : x ≠ y) :
    AlternatesIn w x y ↔ G.Adj x y :=
  hw.2 hxy

/-- Adjacent vertices alternate in any representing word. -/
lemma Represents.alternatesIn_of_adj {G : SimpleGraph V} {w : List V} (hw : G.Represents w)
    {x y : V} (hadj : G.Adj x y) :
    AlternatesIn w x y :=
  (hw.2 (G.ne_of_adj hadj)).mpr hadj

/-- Cyclic rotation preserves graph representation for any uniform word (in which all vertices
appear with equal multiplicity). -/
theorem Represents.rotate [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hw : G.Represents w) (hunif : ∀ x y : V, w.count x = w.count y) (r : ℕ) :
    G.Represents (w.rotate r) := by
  refine ⟨fun v ↦ List.mem_rotate.mpr (hw.1 v), fun {x y} hxy ↦ ?_⟩
  rw [alternatesIn_rotate_iff (hunif x y) r, hw.2 hxy]

/-- A simple graph `G` is **$k$-word-representable** (`0 < k`) if there exists a $k$-uniform word
representing `G` (every vertex appears exactly `k` times). -/
def IsKRepresentable (G : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∃ w : List V, (∀ v : V, letterCount w v = k) ∧ G.Represents w

/-- Definitional unfolding of `SimpleGraph.IsKRepresentable`. -/
lemma isKRepresentable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKRepresentable k ↔
      0 < k ∧ ∃ w : List V, (∀ v : V, letterCount w v = k) ∧ G.Represents w :=
  Iff.rfl

/-- Positivity of `k` when `G` is $k$-word-representable. -/
lemma IsKRepresentable.pos {G : SimpleGraph V} {k : ℕ} (h : G.IsKRepresentable k) : 0 < k :=
  h.1

/-- No graph is $0$-word-representable. -/
@[simp] lemma not_isKRepresentable_zero (G : SimpleGraph V) : ¬ G.IsKRepresentable 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Characterization of `SimpleGraph.IsKRepresentable` using `List.count` when `[DecidableEq V]`
is available. -/
lemma isKRepresentable_iff_count [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.IsKRepresentable k ↔ 0 < k ∧ ∃ w : List V, (∀ v : V, w.count v = k) ∧ G.Represents w := by
  simp [IsKRepresentable]

/-- A simple graph `G` is **word-representable** if there exists a word over `V`
representing `G`. -/
def WordRepresentable (G : SimpleGraph V) : Prop :=
  ∃ w : List V, G.Represents w

/-- Definitional unfolding of `SimpleGraph.WordRepresentable`. -/
lemma wordRepresentable_def (G : SimpleGraph V) :
    G.WordRepresentable ↔ ∃ w : List V, G.Represents w :=
  Iff.rfl

/-- Every $k$-word-representable graph is word-representable. -/
lemma IsKRepresentable.wordRepresentable {G : SimpleGraph V} {k : ℕ} (h : G.IsKRepresentable k) :
    G.WordRepresentable :=
  let ⟨_, w, _, hw⟩ := h
  ⟨w, hw⟩

/-- The **representation number** $\mathcal{R}(G) \in \mathbb{N} \cup \{\infty\}$ of a simple graph
`G`, defined as the minimum $k \ge 1$ for which `G` is $k$-word-representable, and `⊤` (`∞`) when
no such $k$ exists. -/
noncomputable def repNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsKRepresentable k), (k : ℕ∞)

/-- Definitional unfolding of `SimpleGraph.repNumber`. -/
lemma repNumber_def (G : SimpleGraph V) :
    G.repNumber = ⨅ (k : ℕ) (_ : G.IsKRepresentable k), (k : ℕ∞) := by
  rw [repNumber]

/-- Lower-bound characterization of `SimpleGraph.repNumber`. -/
@[simp] lemma le_repNumber_iff {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ G.repNumber ↔ ∀ k : ℕ, G.IsKRepresentable k → n ≤ (k : ℕ∞) := by
  simp [repNumber]

/-- The representation number of `G` equals `⊤` (`∞`) if and only if `G` is not
$k$-word-representable for any `k : ℕ`. -/
@[simp] theorem repNumber_eq_top_iff {G : SimpleGraph V} :
    G.repNumber = ⊤ ↔ ∀ k : ℕ, ¬ G.IsKRepresentable k := by
  rw [← top_le_iff, le_repNumber_iff]
  simp

/-- If `G` is $k$-word-representable, then $\mathcal{R}(G) \le k$. -/
lemma repNumber_le_of_isKRepresentable {G : SimpleGraph V} {k : ℕ} (h : G.IsKRepresentable k) :
    G.repNumber ≤ k :=
  le_repNumber_iff.mp le_rfl k h

/-- `3 ≤ G.repNumber` holds if and only if `G` is neither $1$- nor $2$-word-representable. -/
theorem three_le_repNumber_iff {G : SimpleGraph V} :
    3 ≤ G.repNumber ↔ ¬ G.IsKRepresentable 1 ∧ ¬ G.IsKRepresentable 2 := by
  rw [le_repNumber_iff]
  refine ⟨fun h ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
  · have hle := h 1 h1
    exact absurd (Nat.cast_le.mp hle) (by decide)
  · have hle := h 2 h2
    exact absurd (Nat.cast_le.mp hle) (by decide)
  · have hkpos := hk.1
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hcases : k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl
      · exact h1 hk
      · exact h2 hk
    exact Nat.cast_le.mpr hk3

/-- If `G` is $k$-word-representable and $\mathcal{R}(G) \ge k$, then $\mathcal{R}(G) = k$. -/
lemma repNumber_eq_of_isKRepresentable {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsKRepresentable k) (hlb : (k : ℕ∞) ≤ G.repNumber) :
    G.repNumber = k :=
  le_antisymm (repNumber_le_of_isKRepresentable hk) hlb

/-! #### Occurrence Inequalities Along Edges -/

/-- If `w` represents `G` and `x` is adjacent to `y`, then between any two consecutive
occurrences `i` and `i + 1` of `x` in `w`, there is an occurrence `j` of `y`. -/
theorem Represents.exists_between_occPos [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hw : G.Represents w) {x y : V} (hadj : G.Adj x y) {i : ℕ} (hi : i + 1 < w.count x) :
    ∃ j : ℕ, j < w.count y ∧
      occPos w x i < occPos w y j ∧ occPos w y j < occPos w x (i + 1) := by
  have hxy : x ≠ y := G.ne_of_adj hadj
  have halt : AlternatesIn w x y := (hw.2 hxy).mpr hadj
  obtain ⟨_, _, _, hbetween, _⟩ := alternatesIn_def w x y |>.mp halt
  have hi0 : i < w.count x := Nat.lt_of_succ_lt hi
  obtain ⟨k, hklen, hik, hki1, hwk⟩ := hbetween (occPos w x i) (occPos w x (i + 1))
    (occPos_lt_length_iff.mpr hi0) (occPos_lt_length_iff.mpr hi)
    (occPos_strictMono (Nat.lt_succ_self i) hi)
    (getElem_occPos hi0) (getElem_occPos hi)
  set j := (w.take k).count y
  have hjpos : occPos w y j = k := (occPos_eq_iff.mpr ⟨hklen, hwk, rfl⟩).2
  have hjlt : j < w.count y := occPos_lt_length_iff.mp (hjpos ▸ hklen)
  exact ⟨j, hjlt, hjpos ▸ hik, hjpos ▸ hki1⟩

private lemma exists_ge_between_occPos [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hw : G.Represents w) {x y : V} (hadj : G.Adj x y) :
    ∀ {i : ℕ}, i + 1 < w.count x →
      ∃ (j : ℕ), i ≤ j ∧ j < w.count y ∧
        occPos w x i < occPos w y j ∧ occPos w y j < occPos w x (i + 1)
  | 0, hi => by
    obtain ⟨j, hj, h1, h2⟩ := hw.exists_between_occPos hadj hi
    exact ⟨j, Nat.zero_le j, hj, h1, h2⟩
  | i + 1, hi => by
    obtain ⟨j₀, hij₀, hj₀, _, hj₀x⟩ :=
      exists_ge_between_occPos hw hadj (Nat.lt_of_succ_lt hi)
    obtain ⟨j₁, hj₁, hxj₁, hj₁x⟩ := hw.exists_between_occPos hadj hi
    have hj₀₁ : j₀ < j₁ := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hlt
      · omega
      · have := occPos_strictMono hlt hj₀
        omega
    exact ⟨j₁, by omega, hj₁, hxj₁, hj₁x⟩

/-- If `w` represents `G` and `x` is adjacent to `y`, then the `i`-th occurrence of `y` appears
strictly before the `(i + 1)`-st occurrence of `x` (`y^i < x^{i+1}`). -/
theorem Represents.occPos_lt_succ [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hw : G.Represents w) {x y : V} (hadj : G.Adj x y) {i : ℕ}
    (hi : i + 1 < w.count x) :
    occPos w y i < occPos w x (i + 1) := by
  obtain ⟨j, hij, hj, _, hjx⟩ := exists_ge_between_occPos hw hadj hi
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact hjx
  · exact (occPos_strictMono hij' hj).trans hjx

private lemma take_count_lt_and_occPos_eq [DecidableEq V] {w : List V} {z : V} {p : ℕ}
    (hp : p < w.length) (hwp : w[p] = z) :
    (w.take p).count z < w.count z ∧ occPos w z ((w.take p).count z) = p := by
  refine ⟨?_, (occPos_eq_iff.mpr ⟨hp, hwp, rfl⟩).2⟩
  have hsum : (w.take p).count z + (w.drop p).count z = w.count z := by
    rw [← List.count_append, List.take_append_drop]
  have hdrop : 1 ≤ (w.drop p).count z := by
    rw [List.drop_eq_getElem_cons hp, hwp, List.count_cons_self]
    omega
  omega

private lemma eq_occPos_of_count_eq_two [DecidableEq V] {w : List V} {z : V}
    (hz : w.count z = 2) {p : ℕ} (hp : p < w.length) (hwp : w[p] = z) :
    p = occPos w z 0 ∨ p = occPos w z 1 := by
  obtain ⟨hcnt, heq⟩ := take_count_lt_and_occPos_eq hp hwp
  rcases (by omega : (w.take p).count z = 0 ∨ (w.take p).count z = 1) with h | h
  · exact Or.inl (h ▸ heq.symm)
  · exact Or.inr (h ▸ heq.symm)

private lemma eq_occPos_of_count_eq_three [DecidableEq V] {w : List V} {z : V}
    (hz : w.count z = 3) {p : ℕ} (hp : p < w.length) (hwp : w[p] = z) :
    p = occPos w z 0 ∨ p = occPos w z 1 ∨ p = occPos w z 2 := by
  obtain ⟨hcnt, heq⟩ := take_count_lt_and_occPos_eq hp hwp
  rcases (by omega :
      (w.take p).count z = 0 ∨ (w.take p).count z = 1 ∨ (w.take p).count z = 2) with h | h | h
  · exact Or.inl (h ▸ heq.symm)
  · exact Or.inr (Or.inl (h ▸ heq.symm))
  · exact Or.inr (Or.inr (h ▸ heq.symm))

private lemma alternatesIn_of_occPos_two_ord [DecidableEq V] {w : List V} {x y : V}
    (hxy : x ≠ y) (hx : w.count x = 2) (hy : w.count y = 2)
    (hord : occPos w x 0 < occPos w y 0 ∧ occPos w y 0 < occPos w x 1 ∧
      occPos w x 1 < occPos w y 1) :
    AlternatesIn w x y := by
  refine ⟨hxy, List.count_pos_iff.mp (by omega), List.count_pos_iff.mp (by omega), ?_, ?_⟩
  · intro i j hi hj hij hwi hwj
    rcases eq_occPos_of_count_eq_two hx hi hwi with rfl | rfl <;>
    rcases eq_occPos_of_count_eq_two hx hj hwj with rfl | rfl
    all_goals try omega
    exact ⟨occPos w y 0, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
      getElem_occPos (by omega)⟩
  · intro i j hi hj hij hwi hwj
    rcases eq_occPos_of_count_eq_two hy hi hwi with rfl | rfl <;>
    rcases eq_occPos_of_count_eq_two hy hj hwj with rfl | rfl
    all_goals try omega
    exact ⟨occPos w x 1, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
      getElem_occPos (by omega)⟩

/-- In a word where both `x` and `y` occur `2` times, `x` and `y` alternate if and only if
`x ≠ y` and their two occurrence positions strictly interleave. -/
theorem alternatesIn_iff_occPos_two [DecidableEq V] {w : List V} {x y : V}
    (hx : w.count x = 2) (hy : w.count y = 2) :
    AlternatesIn w x y ↔
      x ≠ y ∧
        ((occPos w x 0 < occPos w y 0 ∧ occPos w y 0 < occPos w x 1 ∧
          occPos w x 1 < occPos w y 1) ∨
         (occPos w y 0 < occPos w x 0 ∧ occPos w x 0 < occPos w y 1 ∧
          occPos w y 1 < occPos w x 1)) := by
  refine ⟨?_, fun ⟨hxy, hord⟩ ↦ hord.elim (alternatesIn_of_occPos_two_ord hxy hx hy)
    fun h ↦ (alternatesIn_of_occPos_two_ord hxy.symm hy hx h).symm⟩
  rintro ⟨hxy, _, _, hbx, hby⟩
  refine ⟨hxy, ?_⟩
  obtain ⟨k1, hk1, hxk1, k1hx, hwk1⟩ := hbx (occPos w x 0) (occPos w x 1)
    (occPos_lt_length_iff.mpr (by omega)) (occPos_lt_length_iff.mpr (by omega))
    (occPos_strictMono (by omega) (by omega))
    (getElem_occPos (by omega)) (getElem_occPos (by omega))
  obtain ⟨m1, hm1, hym1, m1hy, hwm1⟩ := hby (occPos w y 0) (occPos w y 1)
    (occPos_lt_length_iff.mpr (by omega)) (occPos_lt_length_iff.mpr (by omega))
    (occPos_strictMono (by omega) (by omega))
    (getElem_occPos (by omega)) (getElem_occPos (by omega))
  rcases eq_occPos_of_count_eq_two hy hk1 hwk1 with rfl | rfl <;>
  rcases eq_occPos_of_count_eq_two hx hm1 hwm1 with rfl | rfl <;>
  omega

private lemma alternatesIn_of_occPos_three_ord [DecidableEq V] {w : List V} {x y : V}
    (hxy : x ≠ y) (hx : w.count x = 3) (hy : w.count y = 3)
    (hord : occPos w x 0 < occPos w y 0 ∧ occPos w y 0 < occPos w x 1 ∧
      occPos w x 1 < occPos w y 1 ∧ occPos w y 1 < occPos w x 2 ∧
      occPos w x 2 < occPos w y 2) :
    AlternatesIn w x y := by
  refine ⟨hxy, List.count_pos_iff.mp (by omega), List.count_pos_iff.mp (by omega), ?_, ?_⟩
  · intro i j hi hj hij hwi hwj
    rcases eq_occPos_of_count_eq_three hx hi hwi with rfl | rfl | rfl <;>
    rcases eq_occPos_of_count_eq_three hx hj hwj with rfl | rfl | rfl
    all_goals try omega
    · exact ⟨occPos w y 0, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
        getElem_occPos (by omega)⟩
    · exact ⟨occPos w y 0, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
        getElem_occPos (by omega)⟩
    · exact ⟨occPos w y 1, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
        getElem_occPos (by omega)⟩
  · intro i j hi hj hij hwi hwj
    rcases eq_occPos_of_count_eq_three hy hi hwi with rfl | rfl | rfl <;>
    rcases eq_occPos_of_count_eq_three hy hj hwj with rfl | rfl | rfl
    all_goals try omega
    · exact ⟨occPos w x 1, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
        getElem_occPos (by omega)⟩
    · exact ⟨occPos w x 1, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
        getElem_occPos (by omega)⟩
    · exact ⟨occPos w x 2, occPos_lt_length_iff.mpr (by omega), by omega, by omega,
        getElem_occPos (by omega)⟩

/-- In a word where both `x` and `y` occur `3` times, `x` and `y` alternate if and only if
`x ≠ y` and their three occurrence positions strictly interleave. -/
theorem alternatesIn_iff_occPos_three [DecidableEq V] {w : List V} {x y : V}
    (hx : w.count x = 3) (hy : w.count y = 3) :
    AlternatesIn w x y ↔
      x ≠ y ∧
        ((occPos w x 0 < occPos w y 0 ∧ occPos w y 0 < occPos w x 1 ∧
          occPos w x 1 < occPos w y 1 ∧ occPos w y 1 < occPos w x 2 ∧
          occPos w x 2 < occPos w y 2) ∨
         (occPos w y 0 < occPos w x 0 ∧ occPos w x 0 < occPos w y 1 ∧
          occPos w y 1 < occPos w x 1 ∧ occPos w x 1 < occPos w y 2 ∧
          occPos w y 2 < occPos w x 2)) := by
  refine ⟨?_, fun ⟨hxy, hord⟩ ↦ hord.elim (alternatesIn_of_occPos_three_ord hxy hx hy)
    fun h ↦ (alternatesIn_of_occPos_three_ord hxy.symm hy hx h).symm⟩
  rintro ⟨hxy, _, _, hbx, hby⟩
  refine ⟨hxy, ?_⟩
  have hx01 : occPos w x 0 < occPos w x 1 := occPos_strictMono (by omega) (by omega)
  have hx12 : occPos w x 1 < occPos w x 2 := occPos_strictMono (by omega) (by omega)
  have hy01 : occPos w y 0 < occPos w y 1 := occPos_strictMono (by omega) (by omega)
  have hy12 : occPos w y 1 < occPos w y 2 := occPos_strictMono (by omega) (by omega)
  obtain ⟨k1, hk1, hxk1, k1hx, hwk1⟩ := hbx (occPos w x 0) (occPos w x 1)
    (occPos_lt_length_iff.mpr (by omega)) (occPos_lt_length_iff.mpr (by omega)) hx01
    (getElem_occPos (by omega)) (getElem_occPos (by omega))
  obtain ⟨k2, hk2, hxk2, k2hx, hwk2⟩ := hbx (occPos w x 1) (occPos w x 2)
    (occPos_lt_length_iff.mpr (by omega)) (occPos_lt_length_iff.mpr (by omega)) hx12
    (getElem_occPos (by omega)) (getElem_occPos (by omega))
  obtain ⟨m1, hm1, hym1, m1hy, hwm1⟩ := hby (occPos w y 0) (occPos w y 1)
    (occPos_lt_length_iff.mpr (by omega)) (occPos_lt_length_iff.mpr (by omega)) hy01
    (getElem_occPos (by omega)) (getElem_occPos (by omega))
  obtain ⟨m2, hm2, hym2, m2hy, hwm2⟩ := hby (occPos w y 1) (occPos w y 2)
    (occPos_lt_length_iff.mpr (by omega)) (occPos_lt_length_iff.mpr (by omega)) hy12
    (getElem_occPos (by omega)) (getElem_occPos (by omega))
  rcases eq_occPos_of_count_eq_three hy hk1 hwk1 with rfl | rfl | rfl <;>
  rcases eq_occPos_of_count_eq_three hy hk2 hwk2 with rfl | rfl | rfl <;>
  rcases eq_occPos_of_count_eq_three hx hm1 hwm1 with rfl | rfl | rfl <;>
  rcases eq_occPos_of_count_eq_three hx hm2 hwm2 with rfl | rfl | rfl <;>
  omega

/-! #### Hereditary Monotonicity and Isomorphism Invariance -/

/-- If `H` is $k$-word-representable and `G` embeds as an induced subgraph of `H`, then `G` is
also $k$-word-representable (by deleting all letters outside the image of `G`). -/
theorem IsKRepresentable.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hH : H.IsKRepresentable k) (f : G ↪g H) : G.IsKRepresentable k := by
  classical
  obtain ⟨hk, w, hcnt, hrep⟩ := hH
  let pull : W → Option V := fun y ↦
    if hy : ∃ x, f x = y then some (Classical.choose hy) else none
  let p : W → Bool := fun y ↦ decide (∃ x, f x = y)
  have hpull_map : ∀ l : List W, (l.filterMap pull).map f = l.filter p := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      by_cases ha : ∃ x, f x = a
      · have hspec : f (Classical.choose ha) = a := Classical.choose_spec ha
        have hpull : pull a = some (Classical.choose ha) := by simp [pull, ha]
        have hpos : p a = true := decide_eq_true ha
        simp only [List.filterMap_cons, hpull, List.map_cons, hspec,
          List.filter_cons_of_pos hpos, ih]
      · have hpull : pull a = none := by simp [pull, ha]
        have hneg : ¬ p a = true := by simp [p, ha]
        simp only [List.filterMap_cons, hpull, List.filter_cons_of_neg hneg, ih]
  let w' : List V := w.filterMap pull
  have hw'_map : w'.map f = w.filter p := hpull_map w
  refine ⟨hk, w', ?_, ?_, ?_⟩
  · intro v
    have hfv : p (f v) = true := decide_eq_true ⟨v, rfl⟩
    rw [letterCount_eq_count]
    calc w'.count v
        = (w'.map f).count (f v) := (List.count_map_of_injective w' f f.injective v).symm
      _ = (w.filter p).count (f v) := by rw [hw'_map]
      _ = w.count (f v) := List.count_filter hfv
      _ = letterCount w (f v) := (letterCount_eq_count w (f v)).symm
      _ = k := hcnt (f v)
  · intro v
    have hfv : p (f v) = true := decide_eq_true ⟨v, rfl⟩
    rw [← List.mem_map_of_injective f.injective, hw'_map, List.mem_filter]
    exact ⟨hrep.1 (f v), hfv⟩
  · intro x y hxy
    have hfx : p (f x) = true := decide_eq_true ⟨x, rfl⟩
    have hfy : p (f y) = true := decide_eq_true ⟨y, rfl⟩
    rw [← alternatesIn_map_iff f.injective, hw'_map,
      alternatesIn_filter_iff (x := f x) (y := f y) hfx hfy,
      hrep.2 (f.injective.ne hxy), f.map_rel_iff]

/-- Graph isomorphisms preserve $k$-word-representability. -/
lemma IsKRepresentable.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hH : H.IsKRepresentable k) (e : G ≃g H) : G.IsKRepresentable k :=
  hH.of_embedding e.toEmbedding

/-- The representation number is monotone under induced subgraph embeddings. -/
theorem repNumber_le_of_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.repNumber ≤ H.repNumber := by
  rw [le_repNumber_iff]
  intro k hk
  exact repNumber_le_of_isKRepresentable (hk.of_embedding f)

/-- Graph isomorphisms preserve the representation number. -/
lemma repNumber_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.repNumber = H.repNumber :=
  le_antisymm (repNumber_le_of_embedding e.toEmbedding)
    (repNumber_le_of_embedding e.symm.toEmbedding)

/-! #### Complete and Edgeless Benchmarks -/

/-- Every finite complete graph is $1$-word-representable. -/
theorem IsKRepresentable.top_one (V : Type*) [Finite V] :
    (⊤ : SimpleGraph V).IsKRepresentable 1 := by
  classical
  cases nonempty_fintype V
  let l : List V := Finset.univ.toList
  have hnodup : l.Nodup := Finset.univ.nodup_toList
  have hmem : ∀ v : V, v ∈ l := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  refine ⟨Nat.one_pos, l, fun v ↦ ?_, hmem, fun {x y} hxy ↦ ?_⟩
  · rw [letterCount_eq_count, List.count_eq_one_of_mem hnodup (hmem v)]
  · simp only [top_adj, hxy, ne_eq, not_false_eq_true, iff_true]
    rw [alternatesIn_def]
    refine ⟨hxy, hmem x, hmem y, ?_, ?_⟩
    · intro i j hi hj hij hwi hwj
      have := hnodup.getElem_inj_iff.mp (hwi.trans hwj.symm)
      omega
    · intro i j hi hj hij hwi hwj
      have := hnodup.getElem_inj_iff.mp (hwi.trans hwj.symm)
      omega

/-- Every finite complete graph has representation number `1`. -/
@[simp] theorem repNumber_top (V : Type*) [Finite V] : (⊤ : SimpleGraph V).repNumber = 1 := by
  refine le_antisymm
    (by simpa using repNumber_le_of_isKRepresentable (IsKRepresentable.top_one V)) ?_
  rw [le_repNumber_iff]
  intro k hk
  exact Nat.cast_le.mpr hk.1

/-- Every finite edgeless graph is $2$-word-representable (via `l ++ l.reverse`). -/
theorem IsKRepresentable.bot_two (V : Type*) [Finite V] :
    (⊥ : SimpleGraph V).IsKRepresentable 2 := by
  classical
  cases nonempty_fintype V
  let l : List V := Finset.univ.toList
  have hnodup : l.Nodup := Finset.univ.nodup_toList
  have hmem : ∀ v : V, v ∈ l := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  refine ⟨by decide, l ++ l.reverse, ?_, ?_, ?_⟩
  · intro v
    rw [letterCount_eq_count, List.count_append, List.count_reverse,
      List.count_eq_one_of_mem hnodup (hmem v)]
  · intro v
    exact List.mem_append_left _ (hmem v)
  · intro x y hxy
    simp only [bot_adj, iff_false]
    intro halt
    obtain ⟨_, _, _, hbx, hby⟩ := (alternatesIn_def _ _ _).mp halt
    have hxl : x ∈ l := hmem x
    have hyl : y ∈ l := hmem y
    have hidx : l.idxOf x ≠ l.idxOf y := fun h ↦ hxy ((List.idxOf_inj hxl).mp h)
    set i := l.idxOf x
    set j := l.idxOf y
    have hi : i < l.length := List.idxOf_lt_length_iff.mpr hxl
    have hj : j < l.length := List.idxOf_lt_length_iff.mpr hyl
    have hlen_app : (l ++ l.reverse).length = l.length + l.length := by simp
    have hwi : (l ++ l.reverse)[i]'(by omega) = x := by
      rw [List.getElem_append_left hi]; exact List.getElem_idxOf hi
    have hwi2 : (l ++ l.reverse)[l.length + (l.length - 1 - i)]'(by omega) = x := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem_reverse]
      have : l.length - 1 - (l.length - 1 - i) = i := by omega
      simp only [this]
      exact List.getElem_idxOf hi
    have hwj : (l ++ l.reverse)[j]'(by omega) = y := by
      rw [List.getElem_append_left hj]; exact List.getElem_idxOf hj
    have hwj2 : (l ++ l.reverse)[l.length + (l.length - 1 - j)]'(by omega) = y := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem_reverse]
      have : l.length - 1 - (l.length - 1 - j) = j := by omega
      simp only [this]
      exact List.getElem_idxOf hj
    have huniq_x : ∀ (k : ℕ) (hk : k < (l ++ l.reverse).length),
        (l ++ l.reverse)[k] = x → k = i ∨ k = l.length + (l.length - 1 - i) := by
      intro k hk hwk
      by_cases hkl : k < l.length
      · rw [List.getElem_append_left hkl] at hwk
        exact Or.inl (hnodup.getElem_inj_iff.mp (hwk.trans (List.getElem_idxOf hi).symm))
      · rw [List.getElem_append_right (Nat.not_lt.mp hkl), List.getElem_reverse] at hwk
        have heq : l.length - 1 - (k - l.length) = i :=
          hnodup.getElem_inj_iff.mp (hwk.trans (List.getElem_idxOf hi).symm)
        right; omega
    have huniq_y : ∀ (k : ℕ) (hk : k < (l ++ l.reverse).length),
        (l ++ l.reverse)[k] = y → k = j ∨ k = l.length + (l.length - 1 - j) := by
      intro k hk hwk
      by_cases hkl : k < l.length
      · rw [List.getElem_append_left hkl] at hwk
        exact Or.inl (hnodup.getElem_inj_iff.mp (hwk.trans (List.getElem_idxOf hj).symm))
      · rw [List.getElem_append_right (Nat.not_lt.mp hkl), List.getElem_reverse] at hwk
        have heq : l.length - 1 - (k - l.length) = j :=
          hnodup.getElem_inj_iff.mp (hwk.trans (List.getElem_idxOf hj).symm)
        right; omega
    rcases Nat.lt_or_gt_of_ne hidx with hij | hji
    · obtain ⟨k, hk, hjk, hkj2, hwk⟩ := hby j (l.length + (l.length - 1 - j))
        (by omega) (by omega) (by omega) hwj hwj2
      rcases huniq_x k hk hwk with rfl | rfl <;> omega
    · obtain ⟨k, hk, hik, hki2, hwk⟩ := hbx i (l.length + (l.length - 1 - i))
        (by omega) (by omega) (by omega) hwi hwi2
      rcases huniq_y k hk hwk with rfl | rfl <;> omega

/-- Any $1$-word-representable graph is complete (`G = ⊤`). -/
theorem IsKRepresentable.eq_top_of_one {G : SimpleGraph V} (h : G.IsKRepresentable 1) : G = ⊤ := by
  classical
  obtain ⟨_, w, hcnt, hrep⟩ := h
  have hnodup : w.Nodup := List.nodup_iff_count_le_one.mpr fun x ↦ by
    have := hcnt x
    rw [letterCount_eq_count] at this
    omega
  ext x y
  simp only [top_adj]
  refine ⟨fun hadj ↦ G.ne_of_adj hadj, fun hxy ↦ ?_⟩
  rw [← hrep.2 hxy, alternatesIn_def]
  refine ⟨hxy, hrep.1 x, hrep.1 y, ?_, ?_⟩
  · intro i j hi hj hij hwi hwj
    have := hnodup.getElem_inj_iff.mp (hwi.trans hwj.symm)
    omega
  · intro i j hi hj hij hwi hwj
    have := hnodup.getElem_inj_iff.mp (hwi.trans hwj.symm)
    omega

/-- Every finite edgeless graph on at least two vertices has representation number `2`. -/
@[simp] theorem repNumber_bot (V : Type*) [Finite V] [Nontrivial V] :
    (⊥ : SimpleGraph V).repNumber = 2 := by
  refine le_antisymm
    (by simpa using repNumber_le_of_isKRepresentable (IsKRepresentable.bot_two V)) ?_
  rw [le_repNumber_iff]
  intro k hk
  have hk2 : 2 ≤ k := by
    have hkpos := hk.1
    by_contra hlt
    have hk1 : k = 1 := by omega
    have htop : (⊥ : SimpleGraph V) = ⊤ := IsKRepresentable.eq_top_of_one (hk1 ▸ hk)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have hadj : (⊥ : SimpleGraph V).Adj x y := by rw [htop]; exact hxy
    simp at hadj
  exact Nat.cast_le.mpr hk2

/-! ### 4. Open Conjecture for Toroidal Grid Graphs -/

/-- **Toroidal Grid Graph Word-Representability Conjecture**: for all integers $m, n \ge 3$ with
$m + n \ge 8$, the toroidal grid graph $C_m \square C_n$ has representation number at least $4$. -/
def ToroidalGridWordRepConjecture : Prop :=
  ∀ {m n : ℕ}, 3 ≤ m → 3 ≤ n → 8 ≤ m + n →
    4 ≤ (SimpleGraph.cycleGraph m □ SimpleGraph.cycleGraph n).repNumber

/-- Definitional unfolding of `SimpleGraph.ToroidalGridWordRepConjecture`. -/
@[simp, grind =] lemma toroidalGridWordRepConjecture_def :
    ToroidalGridWordRepConjecture ↔
      ∀ {m n : ℕ}, 3 ≤ m → 3 ≤ n → 8 ≤ m + n →
        4 ≤ (SimpleGraph.cycleGraph m □ SimpleGraph.cycleGraph n).repNumber :=
  Iff.rfl

end WordRepresentable

end SimpleGraph
