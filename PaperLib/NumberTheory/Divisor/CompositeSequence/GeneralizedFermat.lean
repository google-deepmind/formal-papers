module

public import PaperLib.NumberTheory.Pseudoprime.Overpseudoprime
public import Mathlib.NumberTheory.Fermat

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Generalized Fermat Numbers, Primover Divisors, and Proth's Theorem

This module develops basic arithmetic, divisor multiplicative-order rigidity, and primover
properties of generalized Fermat numbers $F_n(a) = a^{2^n} + 1$, together with Proth's primality
theorem for integers of the form $P = k 2^n + 1$ with $k$ odd and $k < 2^n$:

1. **Generalized Fermat numbers (`PaperLib.Nat.genFermatNumber`)**: $F_n(a) = a^{2^n} + 1$,
   specializing at $a = 2$ to `Nat.fermatNumber n`, with recurrence
   $F_{n+1}(a) = (F_n(a) - 1)^2 + 1$, parity, and strict monotonicity for $a > 1$.
2. **Divisor order rigidity & primover criterion**: every divisor $d > 2$ of $F_n(a)$ is coprime
   to $a$ and has multiplicative order $\mathrm{ord}_d(a) = 2^{n+1}$; consequently every odd
   divisor $d > 1$ of $F_n(a)$ is primover to base $a$ and satisfies $2^{n+1} \mid d - 1$.
3. **Proth's theorem (`PaperLib.Nat.proth_primality`, `PaperLib.Nat.proth_primality_iff`)**: if
   $P = k 2^n + 1$ with $k$ odd and $k < 2^n$, then $a^{(P - 1) / 2} \equiv -1 \pmod{P}$ for
   some $a$ implies $P$ is prime (and is equivalent to $P$ being prime whenever
   $\left(\frac{a}{P}\right) = -1$), with concrete witnesses (`13`, `41`) and a sharpness
   counterexample (`91 = 45 * 2^1 + 1` with base `10`).

## Main declarations

- `PaperLib.Nat.genFermatNumber`,
  `PaperLib.Nat.genFermatNumber_zero`, `PaperLib.Nat.genFermatNumber_two_eq`,
  `PaperLib.Nat.one_le_genFermatNumber`, `PaperLib.Nat.two_le_genFermatNumber`,
  `PaperLib.Nat.genFermatNumber_pos`, `PaperLib.Nat.genFermatNumber_ne_zero`,
  `PaperLib.Nat.genFermatNumber_ne_one`, `PaperLib.Nat.genFermatNumber_succ`,
  `PaperLib.Nat.odd_genFermatNumber_of_even`, `PaperLib.Nat.even_genFermatNumber_of_odd`,
  `PaperLib.Nat.genFermatNumber_strictMono`, `PaperLib.Nat.genFermatNumber_mono`.
- `PaperLib.Nat.orderOf_zmod_eq_of_dvd_genFermatNumber`,
  `PaperLib.Nat.isPrimover_of_dvd_genFermatNumber`,
  `PaperLib.Nat.dvd_sub_one_of_dvd_genFermatNumber`.
- `PaperLib.Nat.proth_primality`, `PaperLib.Nat.proth_primality_iff`,
  `PaperLib.Nat.not_prime_91_proth_sharpness`.

## References

* Tejas R. Rao, *Effective Primality Test for $p2^n+1$, $p$ prime, $n>1$*, arXiv:1811.06070
  (2018) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Nat

/-! ### 1. Generalized Fermat Numbers -/

section GenFermat

/-- The `n`-th generalized Fermat number in base `a`, defined as `a ^ (2 ^ n) + 1`. -/
@[expose] def genFermatNumber (a n : ℕ) : ℕ :=
  a ^ (2 ^ n) + 1

/-- At `n = 0`, the generalized Fermat number `genFermatNumber a 0` equals `a + 1`. -/
@[simp]
theorem genFermatNumber_zero (a : ℕ) : genFermatNumber a 0 = a + 1 := by
  simp [genFermatNumber]

/-- In base `2`, `genFermatNumber 2 n` coincides with `Nat.fermatNumber n`. -/
@[simp]
theorem genFermatNumber_two_eq (n : ℕ) : genFermatNumber 2 n = _root_.Nat.fermatNumber n :=
  rfl

/-- Every generalized Fermat number is at least `1`. -/
theorem one_le_genFermatNumber (a n : ℕ) : 1 ≤ genFermatNumber a n :=
  _root_.Nat.le_add_left 1 _

/-- Every generalized Fermat number is positive. -/
theorem genFermatNumber_pos (a n : ℕ) : 0 < genFermatNumber a n :=
  one_le_genFermatNumber a n

/-- Every generalized Fermat number is nonzero. -/
theorem genFermatNumber_ne_zero (a n : ℕ) : genFermatNumber a n ≠ 0 :=
  (genFermatNumber_pos a n).ne'

/-- For `1 ≤ a`, every generalized Fermat number is at least `2`. -/
theorem two_le_genFermatNumber {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : 2 ≤ genFermatNumber a n := by
  have h1 : 1 ≤ a ^ (2 ^ n) := _root_.Nat.one_le_pow (2 ^ n) a ha
  unfold genFermatNumber
  omega

/-- For `1 ≤ a`, every generalized Fermat number is not equal to `1`. -/
theorem genFermatNumber_ne_one {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : genFermatNumber a n ≠ 1 := by
  have := two_le_genFermatNumber ha n
  omega

/-- Recurrence relation `genFermatNumber a (n + 1) = (genFermatNumber a n - 1) ^ 2 + 1`. -/
theorem genFermatNumber_succ (a n : ℕ) :
    genFermatNumber a (n + 1) = (genFermatNumber a n - 1) ^ 2 + 1 := by
  rw [genFermatNumber, pow_succ, mul_comm, pow_mul', genFermatNumber, add_tsub_cancel_right]

/-- If `a` is even, then `genFermatNumber a n` is odd. -/
theorem odd_genFermatNumber_of_even {a : ℕ} (ha : Even a) (n : ℕ) :
    Odd (genFermatNumber a n) :=
  (ha.pow_of_ne_zero (pow_pos two_pos n).ne').add_one

/-- If `a` is odd, then `genFermatNumber a n` is even. -/
theorem even_genFermatNumber_of_odd {a : ℕ} (ha : Odd a) (n : ℕ) :
    Even (genFermatNumber a n) :=
  (ha.pow).add_one

/-- For `1 < a`, the sequence `n ↦ genFermatNumber a n` is strictly increasing. -/
theorem genFermatNumber_strictMono {a : ℕ} (ha : 1 < a) : StrictMono (genFermatNumber a) := by
  intro m n hmn
  unfold genFermatNumber
  gcongr
  norm_num

/-- For `1 ≤ a`, the sequence `n ↦ genFermatNumber a n` is monotone. -/
theorem genFermatNumber_mono {a : ℕ} (ha : 1 ≤ a) : Monotone (genFermatNumber a) := by
  rcases eq_or_lt_of_le ha with rfl | hgt
  · intro m n _
    simp [genFermatNumber]
  · exact (genFermatNumber_strictMono hgt).monotone

end GenFermat

/-! ### 2. Multiplicative Order and Primover Property of Divisors -/

section GenFermatDivisors

/-- Every divisor `d > 2` of `genFermatNumber a n` is coprime to `a` and has multiplicative order
`orderOf (a : ZMod d) = 2 ^ (n + 1)`. -/
theorem orderOf_zmod_eq_of_dvd_genFermatNumber {a n d : ℕ} (hd2 : 2 < d)
    (hdvd : d ∣ genFermatNumber a n) :
    a.Coprime d ∧ orderOf (a : ZMod d) = 2 ^ (n + 1) := by
  have : Fact (2 < d) := ⟨hd2⟩
  have ha1 : (a : ZMod d) ^ (2 ^ n) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a ^ (2 ^ n) + 1) d).mpr hdvd
  have hord : orderOf (a : ZMod d) = 2 ^ (n + 1) := by
    apply orderOf_eq_prime_pow
    · rw [ha1]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, ha1, neg_one_sq]
  have hpow1 : (a : ZMod d) ^ (2 ^ (n + 1)) = 1 := hord ▸ pow_orderOf_eq_one (a : ZMod d)
  have hcp : a.Coprime d := by
    refine _root_.Nat.coprime_of_dvd fun q hq hqa hqd ↦ ?_
    have : NeZero q := ⟨hq.ne_zero⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq_pow : q ∣ a ^ (2 ^ (n + 1)) := dvd_pow hqa (pow_ne_zero (n + 1) two_ne_zero)
    have hq_cast : (a : ZMod q) ^ (2 ^ (n + 1)) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (a ^ (2 ^ (n + 1))) q).mpr hq_pow
    have hq1 : (a : ZMod q) ^ (2 ^ (n + 1)) = 1 := by
      simpa only [map_pow, map_natCast, map_one] using congrArg (ZMod.castHom hqd (ZMod q)) hpow1
    exact absurd (hq1.symm.trans hq_cast) one_ne_zero
  exact ⟨hcp, hord⟩

/-- Every odd divisor `d > 1` of `genFermatNumber a n` is primover to base `a`. -/
theorem isPrimover_of_dvd_genFermatNumber {a n d : ℕ} (hd_odd : Odd d) (hd1 : 1 < d)
    (hdvd : d ∣ genFermatNumber a n) : IsPrimover d a := by
  have hd2 : 2 < d := by
    obtain ⟨m, rfl⟩ := hd_odd
    omega
  obtain ⟨hcp, hord⟩ := orderOf_zmod_eq_of_dvd_genFermatNumber hd2 hdvd
  refine ⟨hd1, hcp, fun e hed he1 ↦ ?_⟩
  have he_odd : Odd e := hd_odd.of_dvd_nat hed
  have he2 : 2 < e := by
    obtain ⟨m, rfl⟩ := he_odd
    omega
  rw [(orderOf_zmod_eq_of_dvd_genFermatNumber he2 (hed.trans hdvd)).2, hord]

/-- Every odd divisor `d > 1` of `genFermatNumber a n` satisfies `2 ^ (n + 1) ∣ d - 1`. -/
theorem dvd_sub_one_of_dvd_genFermatNumber {a n d : ℕ} (hd_odd : Odd d) (hd1 : 1 < d)
    (hdvd : d ∣ genFermatNumber a n) : 2 ^ (n + 1) ∣ d - 1 := by
  have hd2 : 2 < d := by
    obtain ⟨m, rfl⟩ := hd_odd
    omega
  have hprim : IsPrimover d a := isPrimover_of_dvd_genFermatNumber hd_odd hd1 hdvd
  rw [← (orderOf_zmod_eq_of_dvd_genFermatNumber hd2 hdvd).2]
  exact hprim.orderOf_dvd_sub_one

end GenFermatDivisors

/-! ### 3. Proth's Primality Theorem -/

section Proth

/-- **Proth's primality theorem (sufficiency)**: if `P = k * 2 ^ n + 1` with `k` odd and
`k < 2 ^ n`, and `a ^ ((P - 1) / 2) ≡ -1 (mod P)` for some `a : ℕ`, then `P` is prime. -/
theorem proth_primality {k n a : ℕ} (hk_odd : Odd k) (hk_lt : k < 2 ^ n)
    (ha : (a : ZMod (k * 2 ^ n + 1)) ^ ((k * 2 ^ n + 1 - 1) / 2) = -1) :
    (k * 2 ^ n + 1).Prime := by
  set P := k * 2 ^ n + 1
  have hk_pos : 1 ≤ k := hk_odd.pos
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hk_lt
    omega
  have hn_ne0 : n ≠ 0 := _root_.Nat.ne_of_gt hn_pos
  have hP_gt2 : 2 < P := by
    have _h2n : 2 ≤ 2 ^ n := _root_.Nat.le_self_pow hn_ne0 2
    dsimp [P]
    nlinarith
  have hP_odd : Odd P := by
    dsimp [P]
    exact (Even.mul_left (even_two.pow_of_ne_zero hn_ne0) k).add_one
  have hhalf : (P - 1) / 2 = k * 2 ^ (n - 1) := by
    have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← _root_.Nat.sub_add_cancel hn_pos, pow_succ]
    have hP1 : P - 1 = 2 * (k * 2 ^ (n - 1)) := by
      dsimp [P]
      rw [h2n]
      ring
    rw [hP1, _root_.Nat.mul_div_right _ two_pos]
  have ha_half : (a : ZMod P) ^ (k * 2 ^ (n - 1)) = -1 := by
    rwa [← hhalf]
  have hprime_gt : ∀ q : ℕ, q.Prime → q ∣ P → 2 ^ n < q := by
    intro q hq hqP
    have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (hP_odd.ne_two_of_dvd_nat hqP).symm⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq_half : (a : ZMod q) ^ (k * 2 ^ (n - 1)) = -1 := by
      have h := congrArg (ZMod.castHom hqP (ZMod q)) ha_half
      simpa only [map_pow, map_natCast, map_neg, map_one] using h
    have hq_full : (a : ZMod q) ^ (k * 2 ^ n) = 1 := by
      have h2n : k * 2 ^ n = (k * 2 ^ (n - 1)) * 2 := by
        conv_lhs => rw [← _root_.Nat.sub_add_cancel hn_pos, pow_succ]
        ring
      rw [h2n, pow_mul, hq_half, neg_one_sq]
    have hfin_ord : IsOfFinOrder (a : ZMod q) :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨k * 2 ^ n, _root_.Nat.mul_pos hk_pos (pow_pos two_pos n), hq_full⟩
    have hord_pos : 0 < orderOf (a : ZMod q) := orderOf_pos_iff.mpr hfin_ord
    have hord_dvd_full : orderOf (a : ZMod q) ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hq_full
    have hord_ndvd_half : ¬ orderOf (a : ZMod q) ∣ k * 2 ^ (n - 1) := by
      intro hdvd
      have h1 : (a : ZMod q) ^ (k * 2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      rw [hq_half] at h1
      exact ZMod.neg_one_ne_one h1
    have h2n_dvd_ord : 2 ^ n ∣ orderOf (a : ZMod q) := by
      obtain ⟨r, m, hm_odd, hord_eq⟩ := _root_.Nat.exists_eq_two_pow_mul_odd hord_pos.ne'
      have hr_le : r ≤ n := by
        have h2r : 2 ^ r ∣ k * 2 ^ n := by
          rw [hord_eq] at hord_dvd_full
          exact (dvd_mul_right (2 ^ r) m).trans hord_dvd_full
        have hcop_2r : (2 ^ r).Coprime k := hk_odd.coprime_two_left.pow_left r
        have h2r_n : 2 ^ r ∣ 2 ^ n := hcop_2r.dvd_of_dvd_mul_left h2r
        exact (_root_.Nat.pow_dvd_pow_iff_le_right one_lt_two).mp h2r_n
      have hr_ge : n ≤ r := by
        by_contra hlt
        have hr_le_sub : r ≤ n - 1 := by omega
        have hm_dvd_k : m ∣ k := by
          rw [hord_eq] at hord_dvd_full
          have hm_dvd : m ∣ k * 2 ^ n := (dvd_mul_left m (2 ^ r)).trans hord_dvd_full
          have hcop_mn : m.Coprime (2 ^ n) :=
            (_root_.Nat.coprime_comm.mp hm_odd.coprime_two_left).pow_right n
          exact hcop_mn.dvd_of_dvd_mul_right (k := m) (m := k) (n := 2 ^ n) hm_dvd
        have h2r_dvd : 2 ^ r ∣ 2 ^ (n - 1) := _root_.Nat.pow_dvd_pow 2 hr_le_sub
        have hord_dvd : orderOf (a : ZMod q) ∣ k * 2 ^ (n - 1) := by
          rw [hord_eq, mul_comm]
          exact mul_dvd_mul hm_dvd_k h2r_dvd
        exact hord_ndvd_half hord_dvd
      rw [hord_eq]
      exact (_root_.Nat.pow_dvd_pow 2 hr_ge).trans (dvd_mul_right _ _)
    have ha_q_ne0 : (a : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (_root_.Nat.mul_pos hk_pos (pow_pos two_pos _)).ne', zero_eq_neg] at hq_half
      exact one_ne_zero hq_half
    have hord_dvd_q1 : orderOf (a : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha_q_ne0
    have h2n_dvd_q1 : 2 ^ n ∣ q - 1 := h2n_dvd_ord.trans hord_dvd_q1
    have hle : 2 ^ n ≤ q - 1 := _root_.Nat.le_of_dvd (by have := hq.one_lt; omega) h2n_dvd_q1
    omega
  by_contra hnot_prime
  obtain ⟨q, hq_prime, hqP⟩ := _root_.Nat.exists_prime_and_dvd (by omega : P ≠ 1)
  have hq_gt : 2 ^ n < q := hprime_gt q hq_prime hqP
  obtain ⟨d, hdP⟩ := hqP
  have hd_ne0 : d ≠ 0 := by rintro rfl; simp at hdP
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    subst hd1
    rw [mul_one] at hdP
    exact hnot_prime (hdP ▸ hq_prime)
  obtain ⟨r, hr_prime, hrd⟩ := _root_.Nat.exists_prime_and_dvd hd_ne1
  have hrP : r ∣ P := hdP ▸ hrd.trans (dvd_mul_left d q)
  have hr_gt : 2 ^ n < r := hprime_gt r hr_prime hrP
  have hr_le_d : r ≤ d := _root_.Nat.le_of_dvd (_root_.Nat.pos_of_ne_zero hd_ne0) hrd
  have h2n_lt_d : 2 ^ n < d := lt_of_lt_of_le hr_gt hr_le_d
  have hP_gt : 2 ^ n * 2 ^ n < P := by
    rw [hdP]
    exact _root_.Nat.mul_lt_mul'' hq_gt h2n_lt_d
  have hP_le : P ≤ 2 ^ n * 2 ^ n := by
    have _hk_le : k + 1 ≤ 2 ^ n := hk_lt
    dsimp [P]
    nlinarith
  omega

/-- **Proth's primality theorem (biconditional)**: if `P = k * 2 ^ n + 1` with `k` odd,
`k < 2 ^ n`, and Jacobi symbol `jacobiSym (a : ℤ) P = -1`, then `a ^ ((P - 1) / 2) ≡ -1 (mod P)`
if and only if `P` is prime. -/
theorem proth_primality_iff {k n a : ℕ} (hk_odd : Odd k) (hk_lt : k < 2 ^ n)
    (hjac : jacobiSym (a : ℤ) (k * 2 ^ n + 1) = -1) :
    (a : ZMod (k * 2 ^ n + 1)) ^ ((k * 2 ^ n + 1 - 1) / 2) = -1 ↔ (k * 2 ^ n + 1).Prime := by
  refine ⟨proth_primality hk_odd hk_lt, fun hP ↦ ?_⟩
  set P := k * 2 ^ n + 1
  have hk_pos : 1 ≤ k := hk_odd.pos
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hk_lt
    omega
  have hn_ne0 : n ≠ 0 := _root_.Nat.ne_of_gt hn_pos
  have hP_gt2 : 2 < P := by
    have _h2n : 2 ≤ 2 ^ n := _root_.Nat.le_self_pow hn_ne0 2
    dsimp [P]
    nlinarith
  have hP_odd : Odd P := by
    dsimp [P]
    exact (Even.mul_left (even_two.pow_of_ne_zero hn_ne0) k).add_one
  have : Fact P.Prime := ⟨hP⟩
  have hdiv : (P - 1) / 2 = P / 2 := by
    obtain ⟨m, hm⟩ := hP_odd
    omega
  rw [hdiv, ← Int.cast_natCast a, ← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym,
    hjac, Int.cast_neg, Int.cast_one]

private theorem proth_witness_13 : (3 * 2 ^ 2 + 1).Prime :=
  proth_primality (k := 3) (n := 2) (a := 2) (by decide) (by decide) (by decide)

private theorem proth_witness_41 : (5 * 2 ^ 3 + 1).Prime :=
  proth_primality (k := 5) (n := 3) (a := 3) (by decide) (by decide) (by decide)

/-- Sharpness counterexample for Proth's inequality `k < 2 ^ n`: `91 = 45 * 2 ^ 1 + 1` satisfies
`10 ^ ((91 - 1) / 2) ≡ -1 (mod 91)` while `91 = 7 * 13` is composite. -/
theorem not_prime_91_proth_sharpness :
    ((10 : ℕ) : ZMod (45 * 2 ^ 1 + 1)) ^ ((45 * 2 ^ 1 + 1 - 1) / 2) = -1 ∧
      ¬ (45 * 2 ^ 1 + 1).Prime := by
  refine ⟨?_, by norm_num⟩
  have h3 : ((10 : ℕ) : ZMod 91) ^ 3 = -1 := by decide
  have h45 : ((10 : ℕ) : ZMod 91) ^ 45 = -1 := by
    rw [show (45 : ℕ) = 3 * 15 by norm_num, pow_mul, h3]
    decide
  exact h45

end Proth

end Nat

end PaperLib
