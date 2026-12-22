module

public import PaperLib.Combinatorics.SignedPermutation.Eulerian
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brenti's Type-$B$ Worpitzky Identity

This module proves Brenti's type-$B$ Worpitzky identity for the hyperoctahedral Eulerian numbers
$E^B_{n, k}$:
\[
  (1 + 2m)^n = \sum_{k=0}^{n} \binom{n + m - k}{n} E^B_{n, k}
\]
for all $n, m \in \mathbb{N}$, lifts it to a universal polynomial identity in $K[X]$ over any
field $K$ of characteristic zero via falling factorials (`descPochhammer`), and derives scalar
evaluation and concrete small-rank row checks for $B_2$ and $B_3$.

## Main declarations

- `SignedPerm.worpitzkyB_nat`: Brenti's type-$B$ Worpitzky identity
  $(1 + 2m)^n = \sum_{k=0}^{n} \binom{n + m - k}{n} E^B_{n, k}$ on natural numbers.
- `SignedPerm.worpitzkyB_poly`, `SignedPerm.worpitzkyB_eval`: universal polynomial form in $K[X]$
  and scalar evaluation over any field $K$ of characteristic zero.
- `SignedPerm.eulerianB_three_one`, `SignedPerm.eulerianB_three_two`,
  `SignedPerm.typeB_eulerian_witness_two`, `SignedPerm.typeB_eulerian_witness_three`: concrete
  evaluations $(1, 6, 1)$ on $B_2$ and $(1, 23, 23, 1)$ on $B_3$.

## References

* Eli Bagno, David Garber, *Type-B analogue of Bell numbers using Rota's Umbral calculus
  approach*, arXiv:2406.16393 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset
open Polynomial

namespace SignedPerm

section WorpitzkyB

private lemma worpitzkyB_binom_step (n k m : ℕ) (hk : k ≤ n) :
    (2 * k + 1) * (n + m + 1 - k).choose (n + 1) +
      (2 * (n - k) + 1) * (n + m - k).choose (n + 1) =
    (2 * m + 1) * (n + m - k).choose n := by
  have h1 : n + m + 1 - k = (n + m - k) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hpos : 0 < n + 1 := Nat.succ_pos n
  apply Nat.eq_of_mul_eq_mul_left hpos
  have habs : (n + 1) * (n + m - k).choose (n + 1) = (m - k) * (n + m - k).choose n := by
    by_cases hmk : k ≤ m
    · have hsub : n + m - k - n = m - k := by omega
      have hsucc := Nat.choose_succ_right_eq (n + m - k) n
      rw [hsub] at hsucc
      linarith
    · have hlt : n + m - k < n + 1 := by omega
      have hzero : m - k = 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, hzero, mul_zero, zero_mul]
  by_cases hmk : k ≤ m
  · have habsZ : ((n + 1 : ℤ) * ((n + m - k).choose (n + 1) : ℤ)) =
        ((m : ℤ) - (k : ℤ)) * ((n + m - k).choose n : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) habs
      push_cast [hmk] at this
      exact this
    have hcast :
        (((n + 1) * ((2 * k + 1) * ((n + m - k).choose n + (n + m - k).choose (n + 1)) +
          (2 * (n - k) + 1) * (n + m - k).choose (n + 1)) : ℕ) : ℤ) =
        (((n + 1) * ((2 * m + 1) * (n + m - k).choose n) : ℕ) : ℤ) := by
      push_cast [hk]
      calc
        ((n : ℤ) + 1) * ((2 * (k : ℤ) + 1) *
            (((n + m - k).choose n : ℤ) + ((n + m - k).choose (n + 1) : ℤ)) +
            (2 * ((n : ℤ) - (k : ℤ)) + 1) * ((n + m - k).choose (n + 1) : ℤ))
            = (2 * (k : ℤ) + 1) * ((n : ℤ) + 1) * ((n + m - k).choose n : ℤ) +
              (2 * (n : ℤ) + 2) *
                (((n : ℤ) + 1) * ((n + m - k).choose (n + 1) : ℤ)) := by ring
        _ = (2 * (k : ℤ) + 1) * ((n : ℤ) + 1) * ((n + m - k).choose n : ℤ) +
              (2 * (n : ℤ) + 2) *
                (((m : ℤ) - (k : ℤ)) * ((n + m - k).choose n : ℤ)) := by
            rw [habsZ]
        _ = ((n : ℤ) + 1) * ((2 * (m : ℤ) + 1) * ((n + m - k).choose n : ℤ)) := by ring
    exact Nat.cast_injective hcast
  · have hlt1 : n + m - k < n := by omega
    have hlt2 : n + m - k < n + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

/-- Brenti's type-$B$ Worpitzky identity on natural numbers: for all $n, m \in \mathbb{N}$,
\[
  (1 + 2m)^n = \sum_{k=0}^{n} \binom{n + m - k}{n} E^B_{n, k}.
\] -/
theorem worpitzkyB_nat (n m : ℕ) :
    (1 + 2 * m) ^ n = ∑ k ∈ Finset.range (n + 1), (n + m - k).choose n * eulerianB n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hlhs :
        ∑ k ∈ Finset.range (n + 1), (n + m - k).choose n * eulerianB n k * (1 + 2 * m) =
          ∑ k ∈ Finset.range (n + 1),
            ((2 * k + 1) * (n + m + 1 - k).choose (n + 1) * eulerianB n k +
              (2 * (n - k) + 1) * (n + m - k).choose (n + 1) * eulerianB n k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hstep := worpitzkyB_binom_step n k m hkn
      have hcomm : (n + m - k).choose n * eulerianB n k * (1 + 2 * m) =
          ((2 * m + 1) * (n + m - k).choose n) * eulerianB n k := by ring
      rw [hcomm, ← hstep, add_mul]
    rw [hlhs, Finset.sum_add_distrib]
    have hsplit_rhs :
        ∑ k ∈ Finset.range (n + 2), (n + 1 + m - k).choose (n + 1) * eulerianB (n + 1) k =
          (n + 1 + m).choose (n + 1) * eulerianB (n + 1) 0 +
            ∑ k ∈ Finset.range (n + 1),
              (n + 1 + m - (k + 1)).choose (n + 1) * eulerianB (n + 1) (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit_rhs]
    simp_rw [eulerianB_succ_succ, mul_add]
    rw [Finset.sum_add_distrib]
    have hfirst_lhs :
        ∑ k ∈ Finset.range (n + 1),
            (2 * k + 1) * (n + m + 1 - k).choose (n + 1) * eulerianB n k =
          (n + 1 + m).choose (n + 1) * eulerianB (n + 1) 0 +
            ∑ k ∈ Finset.range n,
              (2 * (k + 1) + 1) * (n + m + 1 - (k + 1)).choose (n + 1) *
                eulerianB n (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [eulerianB_zero_right, mul_zero, zero_add, one_mul, Nat.sub_zero, mul_one]
      have harg : n + m + 1 = n + 1 + m := by omega
      rw [harg, add_comm]
    have hfirst_rhs :
        ∑ k ∈ Finset.range (n + 1),
            (n + 1 + m - (k + 1)).choose (n + 1) * ((2 * k + 3) * eulerianB n (k + 1)) =
          ∑ k ∈ Finset.range n,
            (2 * (k + 1) + 1) * (n + m + 1 - (k + 1)).choose (n + 1) *
              eulerianB n (k + 1) := by
      rw [Finset.sum_range_succ]
      rw [eulerianB_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : n + 1 + m - (k + 1) = n + m + 1 - (k + 1) := by omega
      rw [harg]
      ring
    have hsecond :
        ∑ k ∈ Finset.range (n + 1),
            (2 * (n - k) + 1) * (n + m - k).choose (n + 1) * eulerianB n k =
          ∑ k ∈ Finset.range (n + 1),
            (n + 1 + m - (k + 1)).choose (n + 1) * ((2 * (n - k) + 1) * eulerianB n k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : n + 1 + m - (k + 1) = n + m - k := by omega
      rw [harg]
      ring
    rw [hfirst_lhs, hfirst_rhs, ← hsecond, add_assoc]

private lemma descPochhammer_eval_natCast {R : Type*} [CommRing R] (n a : ℕ) :
    (descPochhammer R n).eval (a : R) = ((a.descFactorial n : ℕ) : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, eval_mul, ih, eval_sub, eval_X, eval_natCast,
      Nat.descFactorial_succ]
    by_cases h : n ≤ a
    · have hsub : ((a - n : ℕ) : R) = (a : R) - (n : R) := Nat.cast_sub h
      push_cast
      rw [hsub, mul_comm]
    · have hlt : a < n := not_le.mp h
      have hzero : a.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      rw [hzero, Nat.cast_zero, zero_mul, mul_zero, Nat.cast_zero]

/-- Universal polynomial form of Brenti's type-$B$ Worpitzky identity over any field `K` of
characteristic zero:
\[
  X^n = \sum_{k=0}^{n} \frac{E^B_{n, k}}{n!} \,
    (X)_{\mathrm{desc}, n}\!\left(n - k + \frac{X - 1}{2}\right)
\]
where the substituted falling factorial polynomial is
`(descPochhammer K n).comp (C ((n : K) - (k : K)) + C (2 : K)⁻¹ * (X - 1))`. -/
theorem worpitzkyB_poly {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (X : K[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C ((eulerianB n k : K) / (n.factorial : K)) *
          (descPochhammer K n).comp (C ((n : K) - (k : K)) + C (2 : K)⁻¹ * (X - 1)) := by
  suffices hQ :
      (X : ℚ[X]) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          C ((eulerianB n k : ℚ) / (n.factorial : ℚ)) *
            (descPochhammer ℚ n).comp (C ((n : ℚ) - (k : ℚ)) + C (2 : ℚ)⁻¹ * (X - 1)) by
    have hmap := congrArg (Polynomial.map (Rat.castHom K)) hQ
    simp only [Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_comp, descPochhammer_map, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_natCast, map_C, map_div₀, map_natCast, map_inv₀,
      map_ofNat, map_sub] at hmap
    simpa only [C_sub, C_eq_natCast] using hmap
  set lhs : ℚ[X] := X ^ n
  set rhs : ℚ[X] :=
    ∑ k ∈ Finset.range (n + 1),
      C ((eulerianB n k : ℚ) / (n.factorial : ℚ)) *
        (descPochhammer ℚ n).comp (C ((n : ℚ) - (k : ℚ)) + C (2 : ℚ)⁻¹ * (X - 1))
  have heval : ∀ m : ℕ, lhs.eval (1 + 2 * (m : ℚ)) = rhs.eval (1 + 2 * (m : ℚ)) := by
    intro m
    have hnat := congrArg (Nat.cast (R := ℚ)) (worpitzkyB_nat n m)
    push_cast at hnat
    have hrhs_eval : rhs.eval (1 + 2 * (m : ℚ)) =
        ∑ k ∈ Finset.range (n + 1),
          ((eulerianB n k : ℚ) / (n.factorial : ℚ)) *
            (descPochhammer ℚ n).eval
              ((n : ℚ) - (k : ℚ) + (2 : ℚ)⁻¹ * (1 + 2 * (m : ℚ) - 1)) := by
      change (Polynomial.evalRingHom (1 + 2 * (m : ℚ))) rhs = _
      simp only [rhs, map_sum, map_mul, coe_evalRingHom, eval_C, eval_comp, eval_add,
        eval_mul, eval_sub, eval_X, eval_one]
    have hlhs_eval : lhs.eval (1 + 2 * (m : ℚ)) = (1 + 2 * (m : ℚ)) ^ n := by
      simp [lhs]
    rw [hlhs_eval, hrhs_eval, hnat]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have harg : (n : ℚ) - (k : ℚ) + (2 : ℚ)⁻¹ * (1 + 2 * (m : ℚ) - 1) =
        ((n + m - k : ℕ) : ℚ) := by
      have hsub : ((n + m - k : ℕ) : ℚ) = (n : ℚ) + (m : ℚ) - (k : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hsub]
      ring
    rw [harg, descPochhammer_eval_natCast]
    have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hdesc : (((n + m - k).descFactorial n : ℕ) : ℚ) =
        ((n + m - k).choose n : ℚ) * (n.factorial : ℚ) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (n + m - k) n
      exact_mod_cast (h.trans (mul_comm _ _))
    rw [hdesc]
    field_simp
  by_contra hne
  have hsub_ne : lhs - rhs ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ m : ℕ, (1 + 2 * (m : ℚ)) ∈ (lhs - rhs).roots := by
    intro m
    rw [mem_roots hsub_ne, IsRoot.def, eval_sub, heval m, sub_self]
  let S : Finset ℚ :=
    (Finset.range ((lhs - rhs).roots.card + 1)).image (fun m : ℕ ↦ 1 + 2 * (m : ℚ))
  have hinj : Function.Injective (fun m : ℕ ↦ (1 + 2 * (m : ℚ))) := by
    intro m₁ m₂ h
    have : (m₁ : ℚ) = (m₂ : ℚ) := by linarith
    exact Nat.cast_injective this
  have hScard : S.card = (lhs - rhs).roots.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : S.val ≤ (lhs - rhs).roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ S
    · have hc1 : Multiset.count a S.val = 1 :=
        Multiset.nodup_iff_count_eq_one.mp S.nodup a ha
      rw [hc1]
      rw [Finset.mem_image] at ha
      obtain ⟨m, -, rfl⟩ := ha
      exact Multiset.one_le_count_iff_mem.mpr (hroots m)
    · have hc0 : Multiset.count a S.val = 0 := Multiset.count_eq_zero.mpr ha
      rw [hc0]
      exact Nat.zero_le _
  have hle := Multiset.card_le_card hsub
  rw [Finset.card_def] at hScard
  omega

/-- Scalar evaluation of Brenti's type-$B$ Worpitzky identity at any `x : K` over a field `K` of
characteristic zero. -/
theorem worpitzkyB_eval {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((eulerianB n k : K) / (n.factorial : K)) *
          (descPochhammer K n).eval ((n : K) - (k : K) + (2 : K)⁻¹ * (x - 1)) := by
  have h := congrArg (Polynomial.evalRingHom x) (worpitzkyB_poly (K := K) n)
  simpa only [map_pow, map_sum, map_mul, coe_evalRingHom, eval_X, eval_C, eval_comp,
    eval_add, eval_mul, eval_sub, eval_one] using h

/-- Interior evaluation $E^B_{3, 1} = 23$ on the hyperoctahedral group $B_3$. -/
@[simp, grind =] theorem eulerianB_three_one : eulerianB 3 1 = 23 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, eulerianB_succ_succ,
    eulerianB_two_one, eulerianB_zero_right]

/-- Interior evaluation $E^B_{3, 2} = 23$ on the hyperoctahedral group $B_3$. -/
@[simp, grind =] theorem eulerianB_three_two : eulerianB 3 2 = 23 := by
  rw [show (2 : ℕ) = 3 - 1 from rfl, eulerianB_symm (by decide), eulerianB_three_one]

/-- Concrete witness on $B_2$: $E^B_{2, 0} = 1$, $E^B_{2, 1} = 6$, $E^B_{2, 2} = 1$, and Brenti's
Worpitzky identity at $n = 2, m = 3$ ($7^2 = 10 \cdot 1 + 6 \cdot 6 + 3 \cdot 1$). -/
theorem typeB_eulerian_witness_two :
    eulerianB 2 0 = 1 ∧ eulerianB 2 1 = 6 ∧ eulerianB 2 2 = 1 ∧
      (1 + 2 * 3) ^ 2 = ∑ k ∈ Finset.range 3, (2 + 3 - k).choose 2 * eulerianB 2 k :=
  ⟨eulerianB_zero_right 2, eulerianB_two_one, eulerianB_self 2, worpitzkyB_nat 2 3⟩

/-- Concrete row evaluation on $B_3$: $(E^B_{3, 0}, E^B_{3, 1}, E^B_{3, 2}, E^B_{3, 3}) =
(1, 23, 23, 1)$. -/
theorem typeB_eulerian_witness_three :
    eulerianB 3 0 = 1 ∧ eulerianB 3 1 = 23 ∧ eulerianB 3 2 = 23 ∧ eulerianB 3 3 = 1 :=
  ⟨eulerianB_zero_right 3, eulerianB_three_one, eulerianB_three_two, eulerianB_self 3⟩

end WorpitzkyB

end SignedPerm
