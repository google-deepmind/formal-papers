module

public import PaperLib.NumberTheory.Collatz.Accelerated

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Periodic Cycles and the Weak Collatz Conjecture

This module defines the open-conjecture predicate `Nat.WeakCollatzConjecture` (asserting that
every positive periodic orbit under the compressed Collatz map enters the $\{1, 2\}$ cycle),
establishes its equivalence with cycle-freeness for the accelerated Syracuse map
`collatzSyracuseStep`, proves that the full Collatz conjecture `PaperLib.Nat.CollatzConjecture`
implies `Nat.WeakCollatzConjecture`, and verifies termination on periodic orbits bounded by $9$.

## Main declarations

- `Nat.WeakCollatzConjecture`, `Nat.weakCollatzConjecture_def`,
  `Nat.weakCollatzConjecture_iff`: open-conjecture predicate for cycle-freeness of the compressed
  Collatz map on positive integers.
- `Nat.weakCollatzConjecture_iff_syracuse`: equivalence between `Nat.WeakCollatzConjecture` and
  the statement that $1$ is the unique odd natural number periodic under `collatzSyracuseStep`.
- `Nat.CollatzConjecture.weakCollatzConjecture`: implication `CollatzConjecture →
  WeakCollatzConjecture`.
- `Nat.collatzStep_periodic_terminates_of_le_nine`: termination for periodic orbits starting at
  $1 \le n \le 9$.

## References

* Franciszek Kobus, *Certain Representation of the Rationals With Bounded Partial Quotients*,
  arXiv:2504.07970 (2025) (source licensed under CC BY 4.0).
-/

namespace Nat

open PaperLib.Nat

/-! ### 1. The Weak Collatz Conjecture -/

/-- **The Weak Collatz Conjecture** (cycle-freeness of the $3n + 1$ map on positive integers):
every positive integer $n \ge 1$ that is periodic under the compressed Collatz map $T$ enters the
$\{1, 2\}$ cycle (i.e., satisfies `CollatzTerminates n`). -/
@[expose] public def WeakCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n = n) → CollatzTerminates n

/-- Definitional equality for `Nat.WeakCollatzConjecture`. -/
public theorem weakCollatzConjecture_def :
    WeakCollatzConjecture =
      (∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n = n) → CollatzTerminates n) :=
  rfl

/-- Unfolding characterization of `Nat.WeakCollatzConjecture`. -/
public theorem weakCollatzConjecture_iff :
    WeakCollatzConjecture ↔
      ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n = n) → CollatzTerminates n :=
  Iff.rfl

private lemma iterate_mod_eq_of_fixed {α : Type*} {f : α → α} {x : α} {k : ℕ}
    (hfix : f^[k] x = x) (t : ℕ) : f^[t] x = f^[t % k] x := by
  have hdiv := Nat.div_add_mod t k
  have hmul : ∀ q : ℕ, f^[k * q + t % k] x = f^[t % k] x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_right_comm, add_comm (k * q + t % k) k,
        Function.iterate_add_apply, ih, ← Function.iterate_add_apply, add_comm,
        Function.iterate_add_apply, hfix]
  conv_lhs => rw [← hdiv]
  exact hmul (t / k)

private theorem exists_iterate_collatzStep_eq_iterate_collatzSyracuseStep {n : ℕ} (hn : Odd n)
    (k : ℕ) : ∃ m : ℕ, (1 ≤ k → 1 ≤ m) ∧ collatzStep^[m] n = collatzSyracuseStep^[k] n := by
  induction k with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨m, _, hm⟩ := ih
    have hodd : Odd (collatzSyracuseStep^[k] n) := odd_iterate_collatzSyracuseStep hn k
    have hv : 1 ≤ multiplicity 2 (3 * collatzSyracuseStep^[k] n + 1) :=
      one_le_multiplicity_two_three_mul_add_one hodd
    refine ⟨multiplicity 2 (3 * collatzSyracuseStep^[k] n + 1) + m, fun _ ↦ by omega, ?_⟩
    rw [Function.iterate_add_apply, hm, iterate_collatzStep_multiplicity_eq_syracuse hodd,
      Function.iterate_succ_apply']

/-- Equivalence between `Nat.WeakCollatzConjecture` and Syracuse cycle-freeness: `1` is the
unique odd natural number periodic under `collatzSyracuseStep`. -/
public theorem weakCollatzConjecture_iff_syracuse :
    WeakCollatzConjecture ↔
      ∀ n : ℕ, Odd n → (∃ k : ℕ, 1 ≤ k ∧ collatzSyracuseStep^[k] n = n) → n = 1 := by
  rw [weakCollatzConjecture_iff]
  constructor
  · intro hw n hn ⟨k, hk1, hfix⟩
    have hn1 : 1 ≤ n := by
      obtain ⟨a, rfl⟩ := hn
      omega
    obtain ⟨m, hm1, hm⟩ := exists_iterate_collatzStep_eq_iterate_collatzSyracuseStep hn k
    have hterm : CollatzTerminates n := hw n hn1 ⟨m, hm1 hk1, hm.trans hfix⟩
    obtain ⟨r, hr⟩ := (collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one hn).mp hterm
    have hmul : ∀ q : ℕ, collatzSyracuseStep^[q * k] n = n := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q + 1) * k = q * k + k by ring, Function.iterate_add_apply, hfix, ih]
    have hle : r ≤ r * k := Nat.le_mul_of_pos_right r hk1
    have hsplit : r * k = (r * k - r) + r := by omega
    have h1 : collatzSyracuseStep^[r * k] n = 1 := by
      rw [hsplit, Function.iterate_add_apply, hr, collatzSyracuseStep_iterate_one]
    exact (hmul r).symm.trans h1
  · intro hs n hn1 ⟨k, hk1, hfix⟩
    set v := multiplicity 2 n
    set m := n.divMaxPow 2
    have hfact : 2 ^ v * m = n := pow_multiplicity_mul_divMaxPow 2 n
    have hm_odd : Odd m := not_even_iff_odd.mp fun hev ↦
      not_dvd_divMaxPow (by omega : 1 < 2) (by omega : n ≠ 0) (even_iff_two_dvd.mp hev)
    have hstep_v : collatzStep^[v] n = m := by
      conv_lhs => rw [← hfact]
      exact iterate_collatzStep_two_pow_mul v m
    have hm_fix : collatzStep^[k] m = m := by
      rw [← hstep_v, ← Function.iterate_add_apply, add_comm k v, Function.iterate_add_apply, hfix]
    choose t _ ht using fun i : ℕ ↦
      exists_iterate_collatzStep_eq_iterate_collatzSyracuseStep hm_odd i
    let f : Fin (k + 1) → Fin k := fun i ↦ ⟨t i.val % k, Nat.mod_lt _ hk1⟩
    have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hmod : t i.val % k = t j.val % k := congrArg Fin.val hfeq
    have hsyr_eq : collatzSyracuseStep^[i.val] m = collatzSyracuseStep^[j.val] m := by
      rw [← ht i.val, ← ht j.val, iterate_mod_eq_of_fixed hm_fix (t i.val),
        iterate_mod_eq_of_fixed hm_fix (t j.val), hmod]
    have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hex_one : ∃ a : ℕ, collatzSyracuseStep^[a] m = 1 := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · refine ⟨i.val, hs (collatzSyracuseStep^[i.val] m)
          (odd_iterate_collatzSyracuseStep hm_odd i.val) ⟨j.val - i.val, by omega, ?_⟩⟩
        rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega, hsyr_eq]
      · refine ⟨j.val, hs (collatzSyracuseStep^[j.val] m)
          (odd_iterate_collatzSyracuseStep hm_odd j.val) ⟨i.val - j.val, by omega, ?_⟩⟩
        rw [← Function.iterate_add_apply, show i.val - j.val + j.val = i.val by omega, ← hsyr_eq]
    have hm_term : CollatzTerminates m :=
      (collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one hm_odd).mpr hex_one
    exact CollatzTerminates.of_iterate v (by simpa [hstep_v] using hm_term)

/-- The full Collatz conjecture implies the Weak Collatz Conjecture. -/
public theorem CollatzConjecture.weakCollatzConjecture (hcc : CollatzConjecture) :
    WeakCollatzConjecture := by
  rw [weakCollatzConjecture_iff]
  intro n hn1 _
  exact (collatzConjecture_iff_exists_zero_le.mp hcc) n hn1

/-! ### 2. Small-Integer Cycle-Freeness -/

/-- Unconditional cycle-freeness for `1 ≤ n ≤ 9`: every periodic orbit starting at
$1 \le n \le 9$ terminates at $1$. -/
public theorem collatzStep_periodic_terminates_of_le_nine {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9)
    (_hper : ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n = n) :
    CollatzTerminates n := by
  obtain ⟨k, _, hk⟩ := collatzStep_hits_one_of_le_nine hn1 hn9
  exact ⟨k, hk⟩

end Nat
