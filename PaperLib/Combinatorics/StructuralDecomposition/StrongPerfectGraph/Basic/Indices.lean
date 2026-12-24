/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm

/-!
# Small facts about indices

Positions on a hole are counted modulo its length, and the paths of a prism are indexed by
`Fin 3`. This file collects the index arithmetic and the case checks that several parts of the proof
share.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A common summand on the left can be cancelled modulo `n`. -/
theorem mod_add_left_cancel {a s t n : ℕ} (h : (a + s) % n = (a + t) % n) : s % n = t % n :=
  Nat.ModEq.add_left_cancel' a h

/-- `(m - 1 + b) % m = a` when `b` is the cyclic successor of `a`. -/
theorem pred_add_succ_mod_eq {m a b : ℕ} (ha : a < m) (h : b = (a + 1) % m) : (m - 1 + b) % m =
    a := by
  rcases (by omega : a + 1 < m ∨ a + 1 = m) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    subst h
    rw [show m - 1 + (a + 1) = m + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  · rw [h1, Nat.mod_self] at h
    subst h
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    omega

/-- To prove a symmetric statement for all pairs of distinct indices in `Fin 3`, it is enough to
prove it for the pairs `01`, `02` and `12`. -/
theorem fin3_pairs {motive : Fin 3 → Fin 3 → Prop}
    (hsymm : ∀ i j : Fin 3, motive i j → motive j i)
    (h01 : motive 0 1) (h02 : motive 0 2) (h12 : motive 1 2) :
    ∀ i j : Fin 3, i ≠ j → motive i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact hsymm _ _ h01
      | exact hsymm _ _ h02
      | exact hsymm _ _ h12

/-- For `i < n`, the cyclic successor `(i + 1) % n` is `0` if `i + 1 = n` and `i + 1` otherwise. -/
theorem succ_mod_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  by_cases h : i + 1 = n
  · simp [h]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

/-- Three distinct objects cannot each be equal to one of two objects `B₁` and `B₂`. -/
theorem false_of_three_ne_of_mem_pair {α : Type*} {A B C B₁ B₂ : α} (hABne : A ≠ B)
    (hACne : A ≠ C) (hBCne : B ≠ C) (h1 : A = B₁ ∨ A = B₂) (h2 : B = B₁ ∨ B = B₂)
    (h3 : C = B₁ ∨ C = B₂) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact hABne (h1.trans h2.symm)
  · exact hABne (h1.trans h2.symm)
  · exact hACne (h1.trans h3.symm)
  · exact hBCne (h2.trans h3.symm)
  · exact hBCne (h2.trans h3.symm)
  · exact hACne (h1.trans h3.symm)
  · exact hABne (h1.trans h2.symm)
  · exact hABne (h1.trans h2.symm)

/-- Two distinct vertices lying on the same `Sym2` pin it down. -/
theorem eq_sym2_of_mem_mem {W : Type*} {a b : W} {e : Sym2 W} (hab : a ≠ b) (ha : a ∈ e) (hb : b
    ∈ e) :
    e = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩

/-- Any two indices in `Fin 3` miss a third one. -/
theorem fin3_exists_third : ∀ i j : Fin 3, i ≠ j → ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by decide

/-- Three distinct indices in `Fin 3` are the images of `0`, `1` and `2` under a permutation. -/
theorem fin3_exists_perm : ∀ i j m : Fin 3, i ≠ j → i ≠ m → j ≠ m →
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = m := by decide

/-- Three pairwise distinct indices exhaust `Fin 3`. -/
theorem fin3_eq_of_pairwise_ne : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (l = i ∨ l = j ∨ l = k) := by decide

/-- On a cycle of length `n + 1`, for indices `i ≤ j ≤ n`, being cyclically
consecutive means `j = i + 1` or (the wrap-around) `i = 0` and `j = n`. -/
theorem succ_mod_adj_iff {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j) :
    (j = (i + 1) % (n + 1) ∨ i = (j + 1) % (n + 1)) ↔ (j = i + 1 ∨ (i = 0 ∧ j = n)) := by
  have h1 : (i + 1) % (n + 1) = if i = n then 0 else i + 1 := by
    by_cases h : i = n
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  have h2 : (j + 1) % (n + 1) = if j = n then 0 else j + 1 := by
    by_cases h : j = n
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  split_ifs <;> omega

/-- A common summand on the right can be cancelled modulo `n`. -/
theorem mod_add_right_cancel {n a b c : ℕ} (h : (a + c) % n = (b + c) % n) :
    a % n = b % n := Nat.ModEq.add_right_cancel' c h

/-- Every element of `Fin 4` is `0`, `1`, `2` or `3`. -/
theorem fin4_cases : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide

/-- If some index below `n` satisfies `Q`, then there is a greatest one. -/
theorem exists_greatest_index_below {Q : ℕ → Prop} : ∀ n : ℕ, (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  classical
  intro n
  induction n with
  | zero => rintro ⟨k, hk, -⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hex
    by_cases hQ : Q n
    · exact ⟨n, by omega, hQ, fun m hm _ => by omega⟩
    · have hex' : ∃ k, k < n ∧ Q k := by
        obtain ⟨k, hk, hQk⟩ := hex
        refine ⟨k, ?_, hQk⟩
        rcases (by omega : k < n ∨ k = n) with h | h
        · exact h
        · exact absurd (h ▸ hQk) hQ
      obtain ⟨k, hk, hQk, hmax⟩ := ih hex'
      refine ⟨k, by omega, hQk, ?_⟩
      intro m hm hQm
      rcases (by omega : m < n ∨ m = n) with h | h
      · exact hmax m h hQm
      · exact absurd (h ▸ hQm) hQ

/-- On a cycle of length `≥ 6` with `ab` a
cyclically consecutive pair, a cyclic neighbour `e` of `a` other than `b` and a cyclic neighbour
`f` of `b` other than `a` are at cyclic distance `3`, hence not cyclically consecutive. -/
theorem hole_index_no_short_chord {n a b e f : ℕ} (hn6 : 6 ≤ n) (ha : a < n) (hb : b < n)
    (he : e < n) (hf : f < n)
    (hst : b = (a + 1) % n ∨ a = (b + 1) % n)
    (hsz : e = (a + 1) % n ∨ a = (e + 1) % n) (heb : e ≠ b)
    (htz : f = (b + 1) % n ∨ b = (f + 1) % n) (hfa : f ≠ a) :
    ¬ (f = (e + 1) % n ∨ e = (f + 1) % n) := by
  simp only [succ_mod_eq ha, succ_mod_eq hb, succ_mod_eq he,
    succ_mod_eq hf] at hst hsz htz ⊢
  split_ifs at hst hsz htz ⊢ <;> omega

/-- A cycle of length at least four has no triangle: three indices below `n` cannot be pairwise
cyclically consecutive. -/
theorem no_three_cyclically_adjacent {n i j k : ℕ} (h4 : 4 ≤ n) (hi : i < n) (hj : j < n)
    (hk : k < n)
    (e1 : j = (i + 1) % n ∨ i = (j + 1) % n)
    (e2 : k = (j + 1) % n ∨ j = (k + 1) % n)
    (e3 : k = (i + 1) % n ∨ i = (k + 1) % n) : False := by
  rw [succ_mod_eq hi, succ_mod_eq hj] at e1
  rw [succ_mod_eq hj, succ_mod_eq hk] at e2
  rw [succ_mod_eq hi, succ_mod_eq hk] at e3
  split_ifs at e1 e2 e3 <;> omega

/-- The cyclic successor map is injective below `n`. -/
theorem succ_mod_inj {n p q : ℕ} (hp : p < n) (hq : q < n)
    (h : (p + 1) % n = (q + 1) % n) : p = q := by
  rw [succ_mod_eq hp, succ_mod_eq hq] at h
  split_ifs at h <;> omega

end PaperLib.PerfectGraph
