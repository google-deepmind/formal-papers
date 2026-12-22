module

public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction

import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate

/-!
# Half-Interval Coprime Sums and Berndt's $L(2, \chi_D)$ Character Sum Formula

This module develops two complementary arithmetic theories on $[1, \lfloor n/2 \rfloor]$:

1. **Half-interval coprime integer sums (`Nat.halfIntervalCoprimeSum`)**:
   Defines $S(n) = \sum_{1 \le a \le \lfloor n/2 \rfloor,\, \gcd(a, n) = 1} a$ and establishes exact
   closed-form identities for $8 S(n)$ via Möbius inversion in every congruence class modulo $4$:
   * for odd $n$: $8 S(n) = n \varphi(n) - \prod_{p \mid n} (1 - p)$;
   * for $4 \mid n$: $8 S(n) = n \varphi(n)$;
   * for $n > 2$ with $2 \mid n$ and $4 \nmid n$:
     $8 S(n) = n \varphi(n) - 2 \prod_{p \mid n} (1 - p)$ (sharp at $n = 2$);
   * for any fundamental discriminant $D \neq 1$:
     $8 S(\lvert D \rvert) = \lvert D \rvert \varphi(\lvert D \rvert) -
       \mu(\lvert D \rvert) \varphi(\lvert D \rvert)$.
2. **Berndt's $L(2, \chi_D)$ formula (`DirichletCharacter.sum_Icc_half_kroneckerSym_mul`)**:
   For every positive fundamental discriminant $D > 1$ with primitive quadratic Kronecker
   character $\chi_D$, relates the weighted half-interval sum
   $\sum_{a=1}^{\lfloor D/2 \rfloor} \left(\frac{D}{a}\right) a$ to $L(2, \chi_D)$ via the
   $k = 2$ periodic Bernoulli Fourier expansion (`Bernoulli.hasSum_exp_div_intCast_pow`) evaluated
   at $a / D$ and $a / D + 1 / 2$ together with Cohen's discriminant Gauss sum theorem
   (`TauCeti.sum_kroneckerSym_mul_stdAddChar_mul_of_isFundamentalDiscr`), yielding exact evaluations
   of $L(2, \chi_5)$ and $L(2, \chi_8)$.

## Main declarations

* `Nat.halfIntervalCoprimeSum`, `Nat.halfIntervalCoprimeSum_def`,
  `Nat.halfIntervalCoprimeSum_zero`, `Nat.halfIntervalCoprimeSum_one`,
  `Nat.halfIntervalCoprimeSum_two`: half-interval coprime sum and base-case simp rules.
* `Nat.eight_mul_halfIntervalCoprimeSum_of_odd`,
  `Nat.eight_mul_halfIntervalCoprimeSum_of_four_dvd`,
  `Nat.eight_mul_halfIntervalCoprimeSum_of_two_dvd_not_four_dvd`,
  `Nat.eight_mul_halfIntervalCoprimeSum_of_isFundamentalDiscr`: exact closed forms for
  `8 * halfIntervalCoprimeSum n`.
* `DirichletCharacter.LFunction_two_im_eq_zero`, `DirichletCharacter.LFunction_two_re_pos`,
  `DirichletCharacter.LFunction_two_eq_LSeries`,
  `DirichletCharacter.LFunction_two_eulerProduct_hasProd`: $L(2, \chi_D)$ analytic and Euler
  product API for `TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD`.
* `DirichletCharacter.sum_Icc_half_kroneckerSym_mul`,
  `DirichletCharacter.sum_Icc_half_kroneckerSym_mul_re`: Berndt's $L(2, \chi_D)$ character sum
  formula for fundamental discriminants $D > 1$ in complex and real forms.
* `Nat.halfIntervalCoprimeSum_two_eq_one`, `Nat.halfIntervalCoprimeSum_nine`,
  `Nat.halfIntervalCoprimeSum_twelve`, `DirichletCharacter.LFunction_two_kronecker_five`,
  `DirichletCharacter.LFunction_two_kronecker_eight`: concrete positive and sharpness witnesses.

## References

* Ján Mináč, Lyle Muller, Tung T. Nguyen, Nguyễn Duy Tân, *On the Paley graph of a quadratic
  character*, arXiv:2212.02005 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### 1. Half-interval coprime integer sums -/

/-- The sum of all positive integers `a ≤ ⌊n / 2⌋` coprime to `n`. -/
def halfIntervalCoprimeSum (n : ℕ) : ℕ :=
  ∑ a ∈ (Finset.Icc 1 (n / 2)).filter (Nat.Coprime · n), a

/-- Definitional unfolding of `Nat.halfIntervalCoprimeSum`. -/
theorem halfIntervalCoprimeSum_def (n : ℕ) :
    halfIntervalCoprimeSum n =
      ∑ a ∈ (Finset.Icc 1 (n / 2)).filter (Nat.Coprime · n), a := rfl

/-- At `n = 0`, `halfIntervalCoprimeSum 0 = 0`. -/
@[simp, grind =]
theorem halfIntervalCoprimeSum_zero : halfIntervalCoprimeSum 0 = 0 := by
  simp [halfIntervalCoprimeSum_def]

/-- At `n = 1`, `halfIntervalCoprimeSum 1 = 0`. -/
@[simp, grind =]
theorem halfIntervalCoprimeSum_one : halfIntervalCoprimeSum 1 = 0 := by
  simp [halfIntervalCoprimeSum_def]

/-- At `n = 2`, `halfIntervalCoprimeSum 2 = 1`. -/
@[simp, grind =]
theorem halfIntervalCoprimeSum_two : halfIntervalCoprimeSum 2 = 1 := by decide

private lemma sum_divisors_moebius_mul_div_int (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) = (n.totient : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have htot : ∀ k : ℕ, 0 < k → ∑ i ∈ k.divisors, (i.totient : ℤ) = (k : ℤ) :=
      fun k _ ↦ by exact_mod_cast Nat.sum_totient k
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp
      htot n (Nat.pos_of_ne_zero hn)
    rwa [← Nat.sum_divisorsAntidiagonal (f := fun d k ↦ (μ d : ℤ) * (k : ℤ))]

private lemma sum_divisors_moebius_mul_self_int {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℤ) * (d : ℤ) = ∏ p ∈ n.primeFactors, (1 - (p : ℤ)) := by
  have h := (ArithmeticFunction.isMultiplicative_id.natCast.prodPrimeFactors_one_sub
    (ArithmeticFunction.id : ArithmeticFunction ℤ) hn).symm
  exact h.trans (Finset.prod_congr rfl fun p _ ↦ by simp)

private lemma sum_divisors_moebius_eq_zero_of_one_lt {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ite_eq_right hn.ne'] at h
  exact h

private lemma two_mul_sum_Icc_one (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, (k : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih]
    push_cast; ring

private lemma eight_mul_sum_Icc_one_div_two (q : ℕ) :
    8 * ∑ k ∈ Finset.Icc 1 (q / 2), (k : ℤ) =
      (q : ℤ) ^ 2 + if Even q then 2 * (q : ℤ) else -1 := by
  have h := congrArg (4 * ·) (two_mul_sum_Icc_one (q / 2))
  rw [← mul_assoc, show (4 : ℤ) * 2 = 8 by norm_num] at h
  rw [h]
  rcases Nat.even_or_odd' q with ⟨r, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul r), show (2 * r) / 2 = r by omega]; push_cast; ring
  · rw [ite_eq_right (by rw [Nat.not_even_iff_odd]; exact ⟨r, rfl⟩),
      show (2 * r + 1) / 2 = r by omega]; push_cast; ring

private lemma eight_mul_halfIntervalCoprimeSum_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    8 * (halfIntervalCoprimeSum n : ℤ) =
      ∑ d ∈ n.divisors, (μ d : ℤ) * (d : ℤ) *
        (((n / d : ℕ) : ℤ) ^ 2 + if Even (n / d) then 2 * ((n / d : ℕ) : ℤ) else -1) := by
  have hcop (a : ℕ) :
      (if Nat.Coprime a n then (1 : ℤ) else 0) =
        ∑ d ∈ n.divisors, if d ∣ a then (μ d : ℤ) else 0 := by
    have h1 : (if Nat.Coprime a n then (1 : ℤ) else 0) =
        (1 : ArithmeticFunction ℤ) (a.gcd n) := by
      simp [Nat.Coprime, ArithmeticFunction.one_apply]
    have h2 := congrArg (fun f : ArithmeticFunction ℤ ↦ f (a.gcd n))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h2
    rw [h1, ← h2, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp [Nat.mem_divisors, hn, Nat.gcd_ne_zero_right hn, Nat.dvd_gcd_iff, and_comm]
  have hsum :
      (halfIntervalCoprimeSum n : ℤ) =
        ∑ a ∈ Finset.Icc 1 (n / 2), (a : ℤ) * (if Nat.Coprime a n then 1 else 0) := by
    rw [halfIntervalCoprimeSum_def, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, Finset.mul_sum]
  simp_rw [hcop, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hterm :
      ∑ a ∈ Finset.Icc 1 (n / 2), (a : ℤ) * (if d ∣ a then (μ d : ℤ) else 0) =
        (μ d : ℤ) * ((d : ℤ) * ∑ k ∈ Finset.Icc 1 ((n / d) / 2), (k : ℤ)) := by
    have hite :
        ∑ a ∈ Finset.Icc 1 (n / 2), (a : ℤ) * (if d ∣ a then (μ d : ℤ) else 0) =
          ∑ a ∈ (Finset.Icc 1 (n / 2)).filter (d ∣ ·), (a : ℤ) * (μ d : ℤ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    rw [hite, show ∑ a ∈ (Finset.Icc 1 (n / 2)).filter (d ∣ ·), (a : ℤ) * (μ d : ℤ) =
        (μ d : ℤ) * ∑ a ∈ (Finset.Icc 1 (n / 2)).filter (d ∣ ·), (a : ℤ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    congr 1; rw [Finset.mul_sum]; symm
    refine Finset.sum_bij (fun k _ ↦ d * k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ Nat.mul_left_cancel hd_pos h) (fun a ha ↦ ?_) (fun _ _ ↦ by push_cast; rfl)
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hd_pos hk.1, ?_⟩, dvd_mul_right d k⟩
      rw [Nat.le_div_iff_mul_le two_pos] at hk ⊢
      calc (d * k) * 2 = d * (k * 2) := by ring
        _ ≤ d * (n / d) := Nat.mul_le_mul_left d hk.2
        _ = n := Nat.mul_div_cancel' hd_dvd
    · rw [Finset.mem_filter, Finset.mem_Icc] at ha
      obtain ⟨⟨ha1, ha2⟩, ⟨k, rfl⟩⟩ := ha
      refine ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < d * k), ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le two_pos] at ha2 ⊢
      exact Nat.le_of_mul_le_mul_left
        (calc d * (k * 2) = (d * k) * 2 := by ring
          _ ≤ n := ha2
          _ = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm) hd_pos
  rw [← Finset.mul_sum, hterm,
    show 8 * ((μ d : ℤ) * ((d : ℤ) * ∑ k ∈ Finset.Icc 1 ((n / d) / 2), (k : ℤ))) =
      (μ d : ℤ) * (d : ℤ) * (8 * ∑ k ∈ Finset.Icc 1 ((n / d) / 2), (k : ℤ)) by ring,
    eight_mul_sum_Icc_one_div_two]

private lemma sum_divisors_moebius_mul_self_mul_div_sq (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) * (d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2 =
      (n : ℤ) * (n.totient : ℤ) := by
  have h :
      ∑ d ∈ n.divisors, (μ d : ℤ) * (d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2 =
        (n : ℤ) * ∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmul : (d : ℤ) * ((n / d : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    calc (μ d : ℤ) * (d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2
      _ = ((d : ℤ) * ((n / d : ℕ) : ℤ)) * ((μ d : ℤ) * ((n / d : ℕ) : ℤ)) := by ring
      _ = (n : ℤ) * ((μ d : ℤ) * ((n / d : ℕ) : ℤ)) := by rw [hmul]
  rw [h, sum_divisors_moebius_mul_div_int n]

/-- For every odd natural number `n`,
`8 * halfIntervalCoprimeSum n = n * φ(n) - ∏ p ∈ n.primeFactors, (1 - p)`. -/
theorem eight_mul_halfIntervalCoprimeSum_of_odd {n : ℕ} (hn : Odd n) :
    8 * (halfIntervalCoprimeSum n : ℤ) =
      (n : ℤ) * (n.totient : ℤ) - ∏ p ∈ n.primeFactors, (1 - (p : ℤ)) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  rw [eight_mul_halfIntervalCoprimeSum_eq_sum_divisors hn0]
  have hodd : ∀ d ∈ n.divisors, ¬ Even (n / d) := fun d hd hev ↦
    Nat.not_even_iff_odd.mpr (hn.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))) hev
  have hsplit :
      ∑ d ∈ n.divisors, (μ d : ℤ) * (d : ℤ) *
          (((n / d : ℕ) : ℤ) ^ 2 + if Even (n / d) then 2 * ((n / d : ℕ) : ℤ) else -1) =
        ∑ d ∈ n.divisors, (μ d : ℤ) * (d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2 -
          ∑ d ∈ n.divisors, (μ d : ℤ) * (d : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [ite_eq_right (hodd d hd)]; ring
  rw [hsplit, sum_divisors_moebius_mul_self_mul_div_sq n,
    sum_divisors_moebius_mul_self_int hn0]

/-- For every natural number `n` divisible by `4`,
`8 * halfIntervalCoprimeSum n = n * φ(n)`. -/
theorem eight_mul_halfIntervalCoprimeSum_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    8 * halfIntervalCoprimeSum n = n * n.totient := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · zify
    rw [eight_mul_halfIntervalCoprimeSum_eq_sum_divisors hn0]
    have hgt : 1 < n := by obtain ⟨k, rfl⟩ := hn; omega
    have hterm : ∀ d ∈ n.divisors,
        (μ d : ℤ) * (d : ℤ) *
            (((n / d : ℕ) : ℤ) ^ 2 + if Even (n / d) then 2 * ((n / d : ℕ) : ℤ) else -1) =
          (μ d : ℤ) * (d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2 + 2 * (n : ℤ) * (μ d : ℤ) := by
      intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      by_cases hev : Even (n / d)
      · rw [ite_eq_left hev]
        have hmul : (d : ℤ) * ((n / d : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        calc (μ d : ℤ) * (d : ℤ) * (((n / d : ℕ) : ℤ) ^ 2 + 2 * ((n / d : ℕ) : ℤ))
          _ = (μ d : ℤ) * (d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2 +
              2 * ((d : ℤ) * ((n / d : ℕ) : ℤ)) * (μ d : ℤ) := by ring
          _ = (μ d : ℤ) * (d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2 + 2 * (n : ℤ) * (μ d : ℤ) := by
              rw [hmul]
      · have hcop : Nat.Coprime 4 (n / d) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp hev)).pow_left 2
        have h4d : 4 ∣ d := hcop.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' hdvd])
        have hnsq : ¬ Squarefree d := fun hsq ↦
          (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 (dvd_trans (by decide : 2 * 2 ∣ 4) h4d))
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_divisors_moebius_mul_self_mul_div_sq n,
      sum_divisors_moebius_eq_zero_of_one_lt hgt, mul_zero, add_zero]

/-- For every natural number `n > 2` with `2 ∣ n` and `¬ 4 ∣ n`,
`8 * halfIntervalCoprimeSum n = n * φ(n) - 2 * ∏ p ∈ n.primeFactors, (1 - p)`. -/
theorem eight_mul_halfIntervalCoprimeSum_of_two_dvd_not_four_dvd {n : ℕ}
    (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) (hn : 2 < n) :
    8 * (halfIntervalCoprimeSum n : ℤ) =
      (n : ℤ) * (n.totient : ℤ) - 2 * ∏ p ∈ n.primeFactors, (1 - (p : ℤ)) := by
  obtain ⟨m, rfl⟩ := h2
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ h4 ⟨k, by omega⟩
  have hm_gt : 1 < m := by omega
  have hm0 : m ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  rw [eight_mul_halfIntervalCoprimeSum_eq_sum_divisors h2m0]
  have hsplit :
      ∑ d ∈ (2 * m).divisors, (μ d : ℤ) * (d : ℤ) *
          (((2 * m / d : ℕ) : ℤ) ^ 2 +
            if Even (2 * m / d) then 2 * ((2 * m / d : ℕ) : ℤ) else -1) =
        ∑ d ∈ (2 * m).divisors, (μ d : ℤ) * (d : ℤ) * ((2 * m / d : ℕ) : ℤ) ^ 2 +
          ∑ d ∈ (2 * m).divisors, (μ d : ℤ) * (d : ℤ) *
            (if Even (2 * m / d) then 2 * ((2 * m / d : ℕ) : ℤ) else -1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sum_divisors_moebius_mul_self_mul_div_sq (2 * m)]
  have heven_iff (d : ℕ) (hd : d ∈ (2 * m).divisors) : Even (2 * m / d) ↔ d ∣ m := by
    have hd_dvd : d ∣ 2 * m := Nat.dvd_of_mem_divisors hd
    constructor
    · rintro ⟨k, hk⟩
      have hmul : d * (k + k) = 2 * m := by rw [← hk, Nat.mul_div_cancel' hd_dvd]
      exact ⟨k, Nat.eq_of_mul_eq_mul_left two_pos (by linarith)⟩
    · rintro ⟨k, rfl⟩
      rw [show 2 * (d * k) = d * (2 * k) by ring,
        Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hd)]
      exact even_two_mul k
  have hrem_split :
      ∑ d ∈ (2 * m).divisors, (μ d : ℤ) * (d : ℤ) *
          (if Even (2 * m / d) then 2 * ((2 * m / d : ℕ) : ℤ) else -1) =
        (∑ d ∈ (2 * m).divisors.filter (· ∣ m), (μ d : ℤ) * (d : ℤ) * (2 * ((2 * m / d : ℕ) : ℤ))) +
          ∑ d ∈ (2 * m).divisors.filter (¬ · ∣ m), -((μ d : ℤ) * (d : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (2 * m).divisors (· ∣ m)]
    congr 1
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [ite_eq_left ((heven_iff d (Finset.mem_filter.mp hd).1).mpr (Finset.mem_filter.mp hd).2)]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [ite_eq_right (mt (heven_iff d (Finset.mem_filter.mp hd).1).mp
        (Finset.mem_filter.mp hd).2)]
      ring
  have hpart1 :
      ∑ d ∈ (2 * m).divisors.filter (· ∣ m),
          (μ d : ℤ) * (d : ℤ) * (2 * ((2 * m / d : ℕ) : ℤ)) = 0 := by
    have hfilt : (2 * m).divisors.filter (· ∣ m) = m.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, h2m0, not_false_eq_true, and_true, hm0]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨dvd_mul_of_dvd_right h 2, h⟩⟩
    rw [hfilt]
    have hcongr :
        ∑ d ∈ m.divisors, (μ d : ℤ) * (d : ℤ) * (2 * ((2 * m / d : ℕ) : ℤ)) =
          2 * ((2 * m : ℕ) : ℤ) * ∑ d ∈ m.divisors, (μ d : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hmul : (d : ℤ) * ((2 * m / d : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hd) 2)
      calc (μ d : ℤ) * (d : ℤ) * (2 * ((2 * m / d : ℕ) : ℤ))
        _ = 2 * ((d : ℤ) * ((2 * m / d : ℕ) : ℤ)) * (μ d : ℤ) := by ring
        _ = 2 * ((2 * m : ℕ) : ℤ) * (μ d : ℤ) := by rw [hmul]
    rw [hcongr, sum_divisors_moebius_eq_zero_of_one_lt hm_gt, mul_zero]
  have hpart2 :
      ∑ d ∈ (2 * m).divisors.filter (¬ · ∣ m), -((μ d : ℤ) * (d : ℤ)) =
        2 * ∏ p ∈ m.primeFactors, (1 - (p : ℤ)) := by
    rw [← sum_divisors_moebius_mul_self_int hm0, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun k _ ↦ 2 * k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun d hd ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hk), h2m0⟩, fun hkm ↦
        Nat.not_even_iff_odd.mpr (hm_odd.of_dvd_nat hkm) (even_two_mul k)⟩
    · rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have h2d : 2 ∣ d := by
        by_contra hnd2
        have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr
          (Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hnd2))
        exact hd.2 (hcop.dvd_of_dvd_mul_left hd.1.1)
      obtain ⟨k, rfl⟩ := h2d
      exact ⟨k, Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left two_pos).mp hd.1.1, hm0⟩, rfl⟩
    · have hcop : Nat.Coprime 2 k :=
        Nat.coprime_two_left.mpr (hm_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hk))
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      push_cast; ring
  have hpf : ∏ p ∈ (2 * m).primeFactors, (1 - (p : ℤ)) = -∏ p ∈ m.primeFactors, (1 - (p : ℤ)) := by
    rw [Nat.primeFactors_mul two_ne_zero hm0,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors (Nat.coprime_two_left.mpr hm_odd)),
      Nat.prime_two.primeFactors, Finset.prod_singleton]
    ring
  rw [hrem_split, hpart1, hpart2, zero_add, hpf]; ring

/-- For every fundamental discriminant `D ≠ 1`,
`8 * halfIntervalCoprimeSum |D| = |D| * φ(|D|) - μ(|D|) * φ(|D|)`. -/
theorem eight_mul_halfIntervalCoprimeSum_of_isFundamentalDiscr {D : ℤ}
    (hD : D.IsFundamentalDiscr) (hD1 : D ≠ 1) :
    8 * (halfIntervalCoprimeSum D.natAbs : ℤ) =
      (D.natAbs : ℤ) * (D.natAbs.totient : ℤ) - (μ D.natAbs : ℤ) * (D.natAbs.totient : ℤ) := by
  set n := D.natAbs
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hD1_mod, hDsf⟩ | ⟨hD0_mod, _, _⟩
  · have hodd : Odd n := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
    have hsf : Squarefree n := Int.squarefree_natAbs.mpr hDsf
    have hn_gt : 1 < n := by
      rcases Int.natAbs_eq D with h | h <;> omega
    have hprod_tot : ∏ p ∈ n.primeFactors, (1 - (p : ℤ)) = (μ n : ℤ) * (n.totient : ℤ) := by
      have htot_eq : (n.totient : ℤ) = ∏ p ∈ n.primeFactors, ((p : ℤ) - 1) := by
        have hmul := congrArg (Nat.cast : ℕ → ℤ) (Nat.totient_mul_prod_primeFactors n)
        simp only [Nat.cast_mul, Nat.cast_prod] at hmul
        rw [show (∏ p ∈ n.primeFactors, (p : ℤ)) = (n : ℤ) by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]] at hmul
        have hn_pos : (n : ℤ) ≠ 0 := by omega
        refine mul_right_cancel₀ hn_pos ?_
        calc (n.totient : ℤ) * (n : ℤ)
          _ = (n : ℤ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℤ) := hmul
          _ = (∏ p ∈ n.primeFactors, ((p : ℤ) - 1)) * (n : ℤ) := by
              rw [mul_comm]; congr 1
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le; omega
      have hμ_eq : (μ n : ℤ) = ∏ p ∈ n.primeFactors, (μ p : ℤ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
        exact ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors
          n n.primeFactors Finset.Subset.rfl
      rw [htot_eq, hμ_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]; ring
    rw [eight_mul_halfIntervalCoprimeSum_of_odd hodd, hprod_tot]
  · have h4 : 4 ∣ n := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero hD0_mod)
    have hnsq : ¬ Squarefree n := fun hsq ↦
      (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 (dvd_trans (by decide : 2 * 2 ∣ 4) h4))
    have hμ0 : μ n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
    have h8 := congrArg (Nat.cast : ℕ → ℤ) (eight_mul_halfIntervalCoprimeSum_of_four_dvd h4)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h8
    rw [h8, hμ0]; ring

end Nat

namespace DirichletCharacter

open Complex Finset
open scoped Real ComplexOrder LSeries.notation

/-! ### 2. $L(2, \chi_D)$ helpers and Berndt's character sum formula -/

section LFunctionTwo

/-- For any fundamental discriminant `D`, the continued `L`-function value
`L(2, χ_D)` is real (has zero imaginary part). -/
theorem LFunction_two_im_eq_zero {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) :
    ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2).im = 0 := by
  simpa using DirichletCharacter.LFunction_im_eq_zero_of_isQuadratic
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD) (2 : ℝ)
    (.inl (by norm_num))

/-- For any fundamental discriminant `D`, `0 < (L(2, χ_D)).re`. -/
theorem LFunction_two_re_pos {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) :
    0 < ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2).re := by
  by_cases hD1 : D = 1
  · exact (Complex.lt_def.mp (DirichletCharacter.LFunction_pos_of_one_lt
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD)
      (s := 2) (by norm_num))).1
  · exact (Complex.lt_def.mp (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_LFunction_pos
      hD hD1 (s := 2) (by norm_num))).1

/-- On `s = 2`, the continued `L`-function of `fundamentalDiscriminantCharCast ℂ D hD` agrees with
its `LSeries`. -/
theorem LFunction_two_eq_LSeries {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) :
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2 =
      LSeries ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD) ·) 2 :=
  DirichletCharacter.LFunction_eq_LSeries _ (by norm_num)

/-- Euler product `HasProd` representation for `L(2, χ_D)` over `Nat.Primes`. -/
theorem LFunction_two_eulerProduct_hasProd {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD) p *
          (p : ℂ) ^ (-(2 : ℂ)))⁻¹)
      ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2) := by
  rw [LFunction_two_eq_LSeries hD]
  exact DirichletCharacter.LSeries_eulerProduct_hasProd _ (by norm_num)

end LFunctionTwo

section BerndtFormula

private lemma kroneckerSym_neg_of_pos {D : ℤ} (hD_pos : 0 < D) (m : ℤ) :
    TauCeti.kroneckerSym D (-m) = TauCeti.kroneckerSym D m := by
  rw [neg_eq_neg_one_mul, TauCeti.kroneckerSym_mul_right_of_ne_neg_one (by omega : D ≠ -1),
    TauCeti.kroneckerSym_neg_one_right, ite_eq_right (not_lt.mpr hD_pos.le), one_mul]

private lemma kroneckerSym_natAbs_sub_of_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hD_pos : 0 < D) (a : ℤ) :
    TauCeti.kroneckerSym D ((D.natAbs : ℤ) - a) = TauCeti.kroneckerSym D a := by
  have hmod : ((D.natAbs : ℤ) - a) % D = (-a) % D := by
    rw [Int.natCast_natAbs, abs_of_pos hD_pos, sub_eq_add_neg, Int.add_emod, Int.emod_self,
      zero_add, Int.emod_emod]
  rw [TauCeti.kroneckerSym_mod_right' (hD.emod_four_eq_zero_or_one.imp
      (fun h ↦ Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero h)) id) hmod,
    kroneckerSym_neg_of_pos hD_pos]

private lemma kroneckerSym_half_eq_zero_of_even {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hD_gt : 1 < D) (heven : 2 ∣ D.natAbs) :
    TauCeti.kroneckerSym D ((D.natAbs / 2 : ℕ) : ℤ) = 0 := by
  have h4 : 4 ≤ D.natAbs := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  have hdvd : (D.natAbs / 2 : ℕ) ∣ D.natAbs := by
    obtain ⟨k, hk⟩ := heven; rw [hk, Nat.mul_div_cancel_left k two_pos]; exact dvd_mul_left k 2
  rw [TauCeti.kroneckerSym_eq_zero_iff, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
    Nat.gcd_eq_right hdvd]
  omega

private lemma sum_range_kroneckerSym_eq_zero {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hD_ne : D ≠ 1) :
    ∑ a ∈ Finset.range D.natAbs, (TauCeti.kroneckerSym D a : ℂ) = 0 := by
  let χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  have hχ_ne : χ ≠ 1 := by
    rwa [Ne, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]
  have hsum : ∑ a ∈ Finset.range D.natAbs, χ (a : ZMod D.natAbs) = 0 := by
    rw [← ZMod.sum_val_eq_sum_range (fun a : ℕ ↦ χ (a : ZMod D.natAbs))]
    simpa only [ZMod.natCast_zmod_val] using MulChar.sum_eq_zero_of_ne_one hχ_ne
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hsum
  dsimp only [χ]
  rw [show ((a : ℕ) : ZMod D.natAbs) = ((a : ℤ) : ZMod D.natAbs) by simp,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]

private lemma sum_Icc_reflect_eq_half {n : ℕ} (f : ℕ → ℂ)
    (hf_half : 2 ∣ n → f (n / 2) = 0) :
    ∑ a ∈ Finset.Icc (n / 2 + 1) (n - 1), f (n - a) = ∑ b ∈ Finset.Icc 1 (n / 2), f b := by
  by_cases hn2 : n < 2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  · by_cases heven : 2 ∣ n
    · have hmem : n / 2 ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      symm; rw [← Finset.add_sum_erase _ _ hmem, hf_half heven, zero_add]; symm
      refine Finset.sum_bij (fun a _ ↦ n - a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
        (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at ha; rw [Finset.mem_erase, Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at ha₁ ha₂; omega
      · rw [Finset.mem_erase, Finset.mem_Icc] at hb
        exact ⟨n - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · refine Finset.sum_bij (fun a _ ↦ n - a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
        (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at ha; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at ha₁ ha₂; omega
      · rw [Finset.mem_Icc] at hb
        exact ⟨n - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma sum_Icc_half_kroneckerSym_eq_zero {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hD_gt : 1 < D) :
    ∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (TauCeti.kroneckerSym D a : ℂ) = 0 := by
  set n := D.natAbs
  have hrange : Finset.range n =
      insert 0 (Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have h0_not : 0 ∉ Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hk0 : TauCeti.kroneckerSym D 0 = 0 := by
    rw [TauCeti.kroneckerSym_zero_right]; split_ifs <;> omega
  have htot := sum_range_kroneckerSym_eq_zero hD (by omega)
  rw [hrange, Finset.sum_insert h0_not, Finset.sum_union hdisj, Nat.cast_zero, hk0,
    Int.cast_zero, zero_add] at htot
  have hcongr :
      ∑ a ∈ Finset.Icc (n / 2 + 1) (n - 1), (TauCeti.kroneckerSym D a : ℂ) =
        ∑ a ∈ Finset.Icc (n / 2 + 1) (n - 1), (TauCeti.kroneckerSym D (n - a : ℕ) : ℂ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    rw [show ((n - a : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) by omega,
      kroneckerSym_natAbs_sub_of_pos hD (by omega)]
  have hright :
      ∑ a ∈ Finset.Icc (n / 2 + 1) (n - 1), (TauCeti.kroneckerSym D a : ℂ) =
        ∑ b ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D b : ℂ) :=
    hcongr.trans (sum_Icc_reflect_eq_half (fun b ↦ (TauCeti.kroneckerSym D b : ℂ)) fun heven ↦ by
      rw [kroneckerSym_half_eq_zero_of_even hD hD_gt heven, Int.cast_zero])
  rw [hright, ← two_mul, mul_eq_zero] at htot
  exact htot.resolve_left two_ne_zero

private lemma bernoulliFun_two_diff_fract_lt {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a < n) :
    bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) - bernoulliFun 2 (Int.fract ((a : ℝ) / n)) =
      (a : ℝ) / n - 1 / 4 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : Int.fract ((a : ℝ) / n) = (a : ℝ) / n :=
    Int.fract_eq_self.mpr ⟨by positivity,
      (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : a < n))⟩
  have h2 : Int.fract ((a : ℝ) / n + 1 / 2) = (a : ℝ) / n + 1 / 2 := by
    refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
    have ha_lt : (a : ℝ) / n < 1 / 2 := by
      rw [div_lt_div_iff₀ hn_pos two_pos]; exact_mod_cast (by omega : a * 2 < 1 * n)
    linarith
  rw [h1, h2, bernoulliFun_two, bernoulliFun_two]; ring

private lemma bernoulliFun_two_diff_fract_gt {n a : ℕ} (ha1 : n < 2 * a) (ha2 : a < n) :
    bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) - bernoulliFun 2 (Int.fract ((a : ℝ) / n)) =
      ((n - a : ℕ) : ℝ) / n - 1 / 4 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1 : Int.fract ((a : ℝ) / n) = (a : ℝ) / n :=
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hn_pos).mpr (by exact_mod_cast ha2)⟩
  have ha_gt : (1 / 2 : ℝ) < (a : ℝ) / n := by
    rw [div_lt_div_iff₀ two_pos hn_pos]; exact_mod_cast (by omega : 1 * n < a * 2)
  have ha_lt1 : (a : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast ha2)
  have h2 : Int.fract ((a : ℝ) / n + 1 / 2) = (a : ℝ) / n - 1 / 2 :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by ring⟩⟩
  rw [h1, h2, bernoulliFun_two, bernoulliFun_two, Nat.cast_sub ha2.le]
  field_simp [hn_ne]; ring

private lemma sum_Icc_kroneckerSym_bernoulli_diff {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hD_gt : 1 < D) :
    ∑ a ∈ Finset.Icc 1 (D.natAbs - 1), (TauCeti.kroneckerSym D a : ℂ) *
        ((bernoulliFun 2 (Int.fract ((a : ℝ) / D.natAbs + 1 / 2)) : ℂ) -
          (bernoulliFun 2 (Int.fract ((a : ℝ) / D.natAbs)) : ℂ)) =
      (2 / (D.natAbs : ℂ)) *
        ∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (TauCeti.kroneckerSym D a : ℂ) * (a : ℂ) := by
  set n := D.natAbs
  have hIcc : Finset.Icc 1 (n - 1) = Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hleft :
      ∑ a ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D a : ℂ) *
          ((bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) : ℂ) -
            (bernoulliFun 2 (Int.fract ((a : ℝ) / n)) : ℂ)) =
        ∑ a ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D a : ℂ) * ((a : ℂ) / n) := by
    have hcongr :
        ∑ a ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D a : ℂ) *
            ((bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) : ℂ) -
              (bernoulliFun 2 (Int.fract ((a : ℝ) / n)) : ℂ)) =
          ∑ a ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D a : ℂ) * ((a : ℂ) / n - 1 / 4) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      rcases lt_or_eq_of_le (by omega : 2 * a ≤ n) with hlt | heq
      · rw [← ofReal_sub, bernoulliFun_two_diff_fract_lt ha.1 hlt]; push_cast; rfl
      · have hev : 2 ∣ n := ⟨a, heq.symm⟩
        rw [show a = n / 2 by omega, kroneckerSym_half_eq_zero_of_even hD hD_gt hev]; simp
    rw [hcongr]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_Icc_half_kroneckerSym_eq_zero hD hD_gt,
      zero_mul, sub_zero]
  have hright :
      ∑ a ∈ Finset.Icc (n / 2 + 1) (n - 1), (TauCeti.kroneckerSym D a : ℂ) *
          ((bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) : ℂ) -
            (bernoulliFun 2 (Int.fract ((a : ℝ) / n)) : ℂ)) =
        ∑ a ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D a : ℂ) * ((a : ℂ) / n) := by
    have hcongr :
        ∑ a ∈ Finset.Icc (n / 2 + 1) (n - 1), (TauCeti.kroneckerSym D a : ℂ) *
            ((bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) : ℂ) -
              (bernoulliFun 2 (Int.fract ((a : ℝ) / n)) : ℂ)) =
          ∑ a ∈ Finset.Icc (n / 2 + 1) (n - 1),
            (TauCeti.kroneckerSym D (n - a : ℕ) : ℂ) * (((n - a : ℕ) : ℂ) / n - 1 / 4) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      rw [← ofReal_sub, bernoulliFun_two_diff_fract_gt (by omega : n < 2 * a) (by omega : a < n),
        show ((n - a : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) by omega,
        kroneckerSym_natAbs_sub_of_pos hD (by omega)]
      push_cast; rfl
    rw [hcongr, sum_Icc_reflect_eq_half
      (fun b ↦ (TauCeti.kroneckerSym D b : ℂ) * ((b : ℂ) / n - 1 / 4)) fun heven ↦ by
        rw [kroneckerSym_half_eq_zero_of_even hD hD_gt heven, Int.cast_zero, zero_mul]]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_Icc_half_kroneckerSym_eq_zero hD hD_gt,
      zero_mul, sub_zero]
  rw [hIcc, Finset.sum_union hdisj, hleft, hright, ← two_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma hasSum_kroneckerSym_sub_LFunction_two {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hD_gt : 1 < D) :
    HasSum
      (fun m : {m : ℤ // m ≠ 0} ↦
        (((-1 : ℂ) ^ m.val - 1) * (TauCeti.kroneckerSym D m.val : ℂ)) / (m.val : ℂ) ^ 2)
      (-4 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) *
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2) := by
  let χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  have hL_has : HasSum (LSeries.term ↗χ 2) (χ.LFunction 2) := by
    rw [LFunction_two_eq_LSeries hD]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)).LSeriesHasSum
  have hu_eq (k : ℕ) :
      LSeries.term ↗χ 2 k = if k = 0 then 0 else (TauCeti.kroneckerSym D k : ℂ) / (k : ℂ) ^ 2 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · dsimp only [χ]
      rw [LSeries.term_of_ne_zero hk, ite_eq_right hk,
        show ((k : ℕ) : ZMod D.natAbs) = ((k : ℤ) : ZMod D.natAbs) by simp,
        TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
        TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast, Complex.cpow_ofNat]
  have h2m (m : ℕ) :
      LSeries.term ↗χ 2 (2 * m) = ((TauCeti.kroneckerSym D 2 : ℂ) / 4) * LSeries.term ↗χ 2 m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [hu_eq (2 * m), hu_eq m, ite_eq_right (by omega), ite_eq_right hm, Nat.cast_mul,
        TauCeti.kroneckerSym_mul_right_of_ne_neg_one (by omega)]
      push_cast; ring
  have h_mul2 :
      HasSum (fun m : ℕ ↦ LSeries.term ↗χ 2 (2 * m))
        (((TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) := by
    simpa only [h2m] using hL_has.mul_left ((TauCeti.kroneckerSym D 2 : ℂ) / 4)
  have h_even :
      HasSum (fun k : ℕ ↦ if _root_.Even k then LSeries.term ↗χ 2 k else 0)
        (((TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) := by
    have hinj : Function.Injective (2 * · : ℕ → ℕ) := fun _ _ h ↦ Nat.mul_left_cancel two_pos h
    refine (hinj.hasSum_iff (f := fun k : ℕ ↦ if _root_.Even k then LSeries.term ↗χ 2 k else 0)
      fun k hk ↦ ?_).mp (h_mul2.congr_fun fun m ↦ ?_)
    · refine ite_eq_right fun hev ↦ hk ?_
      obtain ⟨m, rfl⟩ := hev
      exact ⟨m, two_mul m⟩
    · dsimp only [Function.comp_apply]
      exact ite_eq_left (even_two_mul m)
  have h_comb :
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k - 1) * LSeries.term ↗χ 2 k)
        (-2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) := by
    have h_eq :
        (fun k : ℕ ↦ ((-1 : ℂ) ^ k - 1) * LSeries.term ↗χ 2 k) =
          fun k : ℕ ↦ (-2) * LSeries.term ↗χ 2 k +
            2 * (if _root_.Even k then LSeries.term ↗χ 2 k else 0) := by
      ext k
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 : (-1 : ℂ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [ite_eq_left (by rw [← two_mul]; exact even_two_mul r), h1]; ring
      · have h1 : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        rw [ite_eq_right (by rw [Nat.not_even_iff_odd]; exact ⟨r, rfl⟩), h1]; ring
    rw [h_eq, show -2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2 =
        (-2) * χ.LFunction 2 + 2 * (((TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) by ring]
    exact (hL_has.mul_left (-2)).add (h_even.mul_left 2)
  have h_pos :
      HasSum (fun k : ℕ ↦ (((-1 : ℂ) ^ (k + 1 : ℤ) - 1) *
          (TauCeti.kroneckerSym D (k + 1 : ℤ) : ℂ)) / ((k + 1 : ℤ) : ℂ) ^ 2)
        (-2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr h_comb
    simp only [Finset.sum_range_one, LSeries.term_zero, mul_zero, sub_zero] at hshift
    refine hshift.congr_fun fun k ↦ ?_
    rw [hu_eq (k + 1), ite_eq_right (Nat.succ_ne_zero k),
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    push_cast; ring
  have h_neg :
      HasSum (fun k : ℕ ↦ (((-1 : ℂ) ^ (-(k + 1 : ℤ)) - 1) *
          (TauCeti.kroneckerSym D (-(k + 1 : ℤ)) : ℂ)) / ((-(k + 1 : ℤ) : ℤ) : ℂ) ^ 2)
        (-2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) := by
    refine h_pos.congr_fun fun k ↦ ?_
    rw [kroneckerSym_neg_of_pos (by omega), zpow_neg, ← inv_zpow, inv_neg, inv_one]
    push_cast; ring
  let e : ℕ ⊕ ℕ ≃ {m : ℤ // m ≠ 0} :=
    { toFun := Sum.elim
        (fun k ↦ ⟨Int.ofNat (k + 1), Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k)⟩)
        (fun k ↦ ⟨Int.negSucc k, Int.negSucc_ne_zero k⟩)
      invFun := fun m ↦ match m.val with
        | Int.ofNat k => Sum.inl (k - 1)
        | Int.negSucc k => Sum.inr k
      left_inv := fun x ↦ by rcases x with k | k <;> rfl
      right_inv := fun ⟨m, hm⟩ ↦ by
        cases m with
        | ofNat k =>
          cases k with
          | zero => exact absurd rfl hm
          | succ k => rfl
        | negSucc k => rfl }
  have h_pos' :
      HasSum (fun k : ℕ ↦ (((-1 : ℂ) ^ Int.ofNat (k + 1) - 1) *
          (TauCeti.kroneckerSym D (Int.ofNat (k + 1)) : ℂ)) / ((Int.ofNat (k + 1) : ℤ) : ℂ) ^ 2)
        (-2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) := by
    simpa only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] using h_pos
  have h_neg' :
      HasSum (fun k : ℕ ↦ (((-1 : ℂ) ^ Int.negSucc k - 1) *
          (TauCeti.kroneckerSym D (Int.negSucc k) : ℂ)) / ((Int.negSucc k : ℤ) : ℂ) ^ 2)
        (-2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) := by
    simpa only [Int.negSucc_eq] using h_neg
  rw [← e.hasSum_iff, show -4 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2 =
      (-2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) +
        (-2 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2) by ring]
  exact HasSum.sum h_pos' h_neg'

/-- **Berndt's $L(2, \chi_D)$ character sum formula (complex form).**
For every fundamental discriminant `D > 1` with primitive Kronecker character
`χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD`,
`∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (kroneckerSym D a : ℂ) * a =
  -((D.natAbs : ℂ) * Real.sqrt D.natAbs / π ^ 2) *
    (1 - (kroneckerSym D 2 : ℂ) / 4) * χ.LFunction 2`. -/
theorem sum_Icc_half_kroneckerSym_mul {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hD_gt : 1 < D) :
    ∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (TauCeti.kroneckerSym D a : ℂ) * (a : ℂ) =
      -((D.natAbs : ℂ) * (Real.sqrt D.natAbs : ℂ) / (Real.pi : ℂ) ^ 2) *
        (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) *
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2 := by
  set n := D.natAbs
  have hn_pos : 0 < n := NeZero.pos n
  have hn_C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hpi_C : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiff_has : ∀ a ∈ Finset.Icc 1 (n - 1),
      HasSum
        (fun m : {m : ℤ // m ≠ 0} ↦
          ((TauCeti.kroneckerSym D a : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) * ((a : ℝ) / n : ℂ))) *
            (((-1 : ℂ) ^ m.val - 1) / (m.val : ℂ) ^ 2))
        ((2 * (Real.pi : ℂ) ^ 2) * ((TauCeti.kroneckerSym D a : ℂ) *
          ((bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) : ℂ) -
            (bernoulliFun 2 (Int.fract ((a : ℝ) / n)) : ℂ)))) := by
    intro a _
    have h1 := Bernoulli.hasSum_exp_div_intCast_pow (k := 2) (by decide) ((a : ℝ) / n)
    have h2 := Bernoulli.hasSum_exp_div_intCast_pow (k := 2) (by decide) ((a : ℝ) / n + 1 / 2)
    have hpref : -(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / (Nat.factorial 2 : ℂ) =
        2 * (Real.pi : ℂ) ^ 2 := by
      rw [mul_pow, mul_pow, Complex.I_sq, show (Nat.factorial 2 : ℂ) = 2 by norm_num]; ring
    rw [hpref] at h1 h2
    have hsub := (h2.sub h1).mul_left (TauCeti.kroneckerSym D a : ℂ)
    have htarget : (TauCeti.kroneckerSym D a : ℂ) *
          (2 * (Real.pi : ℂ) ^ 2 * (bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) : ℂ) -
            2 * (Real.pi : ℂ) ^ 2 * (bernoulliFun 2 (Int.fract ((a : ℝ) / n)) : ℂ)) =
        2 * (Real.pi : ℂ) ^ 2 * ((TauCeti.kroneckerSym D a : ℂ) *
          ((bernoulliFun 2 (Int.fract ((a : ℝ) / n + 1 / 2)) : ℂ) -
            (bernoulliFun 2 (Int.fract ((a : ℝ) / n)) : ℂ))) := by ring
    rw [htarget] at hsub
    refine hsub.congr_fun fun m ↦ ?_
    have hexp_half :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) * (((a : ℝ) / n +
            1 / 2 : ℝ) : ℂ)) =
          (-1 : ℂ) ^ m.val *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) *
                (((a : ℝ) / n : ℝ) : ℂ)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) * (((a : ℝ) / n + 1 / 2 : ℝ) : ℂ) =
          (m.val : ℂ) * ((Real.pi : ℂ) * Complex.I) +
            2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) * (((a : ℝ) / n : ℝ) : ℂ) by
          push_cast; ring,
        Complex.exp_add, exp_intCast_mul, Complex.exp_pi_mul_I]
    push_cast at hexp_half ⊢; rw [hexp_half]; ring
  have hsum_all := hasSum_sum hdiff_has
  have hgauss (m : ℤ) :
      ∑ a ∈ Finset.Icc 1 (n - 1), (TauCeti.kroneckerSym D a : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((a : ℝ) / n : ℂ)) =
        (TauCeti.kroneckerSym D m : ℂ) * (Real.sqrt n : ℂ) := by
    have hG :
        ∑ x : ZMod n, (TauCeti.kroneckerSym D x.val : ℂ) * ZMod.stdAddChar ((m : ZMod n) * x) =
          (TauCeti.kroneckerSym D m : ℂ) * (D : ℂ) ^ (1 / 2 : ℂ) :=
      TauCeti.sum_kroneckerSym_mul_stdAddChar_mul_of_isFundamentalDiscr hD m
    have hD_sqrt : (D : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt n : ℂ) := by
      have hDn : (D : ℂ) = ((n : ℝ) : ℂ) := by
        have hDnZ : D = (n : ℤ) := (Int.natAbs_of_nonneg (by omega : 0 ≤ D)).symm
        calc (D : ℂ) = ((n : ℤ) : ℂ) := congrArg Int.cast hDnZ
          _ = ((n : ℝ) : ℂ) := by simp
      rw [hDn, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
    have hG_range :
        ∑ a ∈ Finset.range n, (TauCeti.kroneckerSym D a : ℂ) *
            ZMod.stdAddChar ((m : ZMod n) * (a : ZMod n)) =
          (TauCeti.kroneckerSym D m : ℂ) * (Real.sqrt n : ℂ) := by
      rw [← ZMod.sum_val_eq_sum_range (fun a : ℕ ↦ (TauCeti.kroneckerSym D a : ℂ) *
          ZMod.stdAddChar ((m : ZMod n) * (a : ZMod n))), ← hD_sqrt]
      simpa only [ZMod.natCast_zmod_val] using hG
    have hk0 : TauCeti.kroneckerSym D 0 = 0 := by
      rw [TauCeti.kroneckerSym_zero_right]; split_ifs <;> omega
    have hsplit_range :
        ∑ x ∈ Finset.range n, (TauCeti.kroneckerSym D x : ℂ) *
            ZMod.stdAddChar ((m : ZMod n) * (x : ZMod n)) =
          ∑ a ∈ Finset.Icc 1 (n - 1), (TauCeti.kroneckerSym D a : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((a : ℝ) / n : ℂ)) := by
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hn_pos, zero_add,
        Finset.sum_insert (by simp), Nat.cast_zero, hk0, Int.cast_zero, zero_mul, zero_add,
        show Finset.Ico 1 n = Finset.Icc 1 (n - 1) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show (m : ZMod n) * (a : ZMod n) = (((m * (a : ℤ) : ℤ)) : ZMod n) by push_cast; rfl,
        ZMod.stdAddChar_coe]
      congr 2; push_cast; ring
    exact hsplit_range.symm.trans hG_range
  have hlhs :
      HasSum
        (fun m : {m : ℤ // m ≠ 0} ↦
          ∑ a ∈ Finset.Icc 1 (n - 1),
            ((TauCeti.kroneckerSym D a : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) * ((a : ℝ) / n : ℂ))) *
              (((-1 : ℂ) ^ m.val - 1) / (m.val : ℂ) ^ 2))
        ((Real.sqrt n : ℂ) * (-4 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) *
          (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2)) := by
    refine ((hasSum_kroneckerSym_sub_LFunction_two hD hD_gt).mul_left (Real.sqrt n : ℂ)).congr_fun
      fun m ↦ ?_
    rw [← Finset.sum_mul, hgauss m.val]; ring
  have heq := hsum_all.unique hlhs
  rw [← Finset.mul_sum, sum_Icc_kroneckerSym_bernoulli_diff hD hD_gt] at heq
  have hcoef : (4 : ℂ) * (Real.pi : ℂ) ^ 2 / (n : ℂ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hcoef
  calc (4 : ℂ) * (Real.pi : ℂ) ^ 2 / (n : ℂ) *
        ∑ a ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D a : ℂ) * (a : ℂ)
    _ = 2 * (Real.pi : ℂ) ^ 2 * ((2 / (n : ℂ)) *
        ∑ a ∈ Finset.Icc 1 (n / 2), (TauCeti.kroneckerSym D a : ℂ) * (a : ℂ)) := by ring
    _ = (Real.sqrt n : ℂ) * (-4 * (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) *
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2) := heq
    _ = (4 : ℂ) * (Real.pi : ℂ) ^ 2 / (n : ℂ) *
        (-((n : ℂ) * (Real.sqrt n : ℂ) / (Real.pi : ℂ) ^ 2) *
          (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) *
          (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2) := by
      field_simp [hn_C, hpi_C]

/-- **Berndt's $L(2, \chi_D)$ character sum formula (real-valued form).**
For every fundamental discriminant `D > 1` with primitive Kronecker character
`χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD`,
`∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (kroneckerSym D a : ℝ) * a =
  -((D.natAbs : ℝ) * Real.sqrt D.natAbs / π ^ 2) * (1 - (kroneckerSym D 2 : ℝ) / 4) *
    (χ.LFunction 2).re`. -/
theorem sum_Icc_half_kroneckerSym_mul_re {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hD_gt : 1 < D) :
    ∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (TauCeti.kroneckerSym D a : ℝ) * (a : ℝ) =
      -((D.natAbs : ℝ) * Real.sqrt D.natAbs / Real.pi ^ 2) *
        (1 - (TauCeti.kroneckerSym D 2 : ℝ) / 4) *
        ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2).re := by
  have h := congrArg Complex.re (sum_Icc_half_kroneckerSym_mul hD hD_gt)
  set Lre := ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2).re
  have hL : (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 2 =
      (Lre : ℂ) := Complex.ext rfl (by simp [Lre, LFunction_two_im_eq_zero hD])
  have hlhs :
      (∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (TauCeti.kroneckerSym D a : ℂ) * (a : ℂ)).re =
        ∑ a ∈ Finset.Icc 1 (D.natAbs / 2), (TauCeti.kroneckerSym D a : ℝ) * (a : ℝ) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  have hrhs :
      (-((D.natAbs : ℂ) * (Real.sqrt D.natAbs : ℂ) / (Real.pi : ℂ) ^ 2) *
          (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * (Lre : ℂ)).re =
        -((D.natAbs : ℝ) * Real.sqrt D.natAbs / Real.pi ^ 2) *
          (1 - (TauCeti.kroneckerSym D 2 : ℝ) / 4) * Lre := by
    rw [show -((D.natAbs : ℂ) * (Real.sqrt D.natAbs : ℂ) / (Real.pi : ℂ) ^ 2) *
          (1 - (TauCeti.kroneckerSym D 2 : ℂ) / 4) * (Lre : ℂ) =
        (((-((D.natAbs : ℝ) * Real.sqrt D.natAbs / Real.pi ^ 2) *
          (1 - (TauCeti.kroneckerSym D 2 : ℝ) / 4) * Lre : ℝ)) : ℂ) by
      simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_pow, ofReal_sub,
        ofReal_one, ofReal_natCast, ofReal_intCast, ofReal_ofNat],
      Complex.ofReal_re]
  rw [hL, hlhs, hrhs] at h; exact h

end BerndtFormula

end DirichletCharacter

/-! ### 3. Concrete positive and sharpness witnesses -/

namespace Nat

open Finset

/-- Sharpness witness at `n = 2`: `halfIntervalCoprimeSum 2 = 1`, `2 ∣ 2`, and `¬ 4 ∣ 2`, yet the
formula of `eight_mul_halfIntervalCoprimeSum_of_two_dvd_not_four_dvd` fails without `2 < n`
(`8 ≠ 4`). -/
theorem halfIntervalCoprimeSum_two_eq_one :
    halfIntervalCoprimeSum 2 = 1 ∧ 2 ∣ 2 ∧ ¬ 4 ∣ 2 ∧
      8 * (halfIntervalCoprimeSum 2 : ℤ) ≠
        (2 : ℤ) * (Nat.totient 2 : ℤ) - 2 * ∏ p ∈ Nat.primeFactors 2, (1 - (p : ℤ)) := by
  refine ⟨halfIntervalCoprimeSum_two, dvd_refl 2, by decide, ?_⟩
  rw [halfIntervalCoprimeSum_two, Nat.totient_two, Nat.prime_two.primeFactors,
    Finset.prod_singleton]
  norm_num

/-- Positive odd witness at `n = 9`: `halfIntervalCoprimeSum 9 = 1 + 2 + 4 = 7`. -/
theorem halfIntervalCoprimeSum_nine : halfIntervalCoprimeSum 9 = 7 := by decide

/-- Positive `4 ∣ n` witness at `n = 12`: `halfIntervalCoprimeSum 12 = 1 + 5 = 6`. -/
theorem halfIntervalCoprimeSum_twelve : halfIntervalCoprimeSum 12 = 6 := by decide

end Nat

namespace DirichletCharacter

/-- Exact special-value witness at `D = 5`: `L(2, χ_5) = 4 π² / (25 √5)`. -/
theorem LFunction_two_kronecker_five (h5 : Int.IsFundamentalDiscr 5) :
    have : NeZero (5 : ℤ).natAbs := ⟨by decide⟩
    ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ 5 h5).LFunction 2).re =
      4 * Real.pi ^ 2 / (25 * Real.sqrt 5) := by
  intro _
  have h := sum_Icc_half_kroneckerSym_mul_re h5 (by decide : (1 : ℤ) < 5)
  have hk2 : TauCeti.kroneckerSym 5 2 = -1 := by rw [TauCeti.kroneckerSym_two_right]; decide
  have h_sum : ∑ a ∈ Finset.Icc 1 ((5 : ℤ).natAbs / 2),
      (TauCeti.kroneckerSym 5 a : ℝ) * (a : ℝ) = -1 := by
    rw [show (5 : ℤ).natAbs / 2 = 2 by decide, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, show (1 + 1 : ℕ) = 2 by rfl,
      show ((1 : ℕ) : ℤ) = 1 by rfl, TauCeti.kroneckerSym_one_right,
      show ((2 : ℕ) : ℤ) = 2 by rfl, hk2]
    norm_num
  rw [h_sum, hk2, show ((5 : ℤ).natAbs : ℝ) = 5 by norm_num] at h
  simp only [Int.cast_neg, Int.cast_one] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi, hsq5] at h ⊢; linarith

/-- Exact special-value witness at `D = 8`: `L(2, χ_8) = π² / (8 √2)`. -/
theorem LFunction_two_kronecker_eight (h8 : Int.IsFundamentalDiscr 8) :
    have : NeZero (8 : ℤ).natAbs := ⟨by decide⟩
    ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ 8 h8).LFunction 2).re =
      Real.pi ^ 2 / (8 * Real.sqrt 2) := by
  intro _
  have h := sum_Icc_half_kroneckerSym_mul_re h8 (by decide : (1 : ℤ) < 8)
  have hk2 : TauCeti.kroneckerSym 8 2 = 0 := by rw [TauCeti.kroneckerSym_two_right]; decide
  have hk3 : TauCeti.kroneckerSym 8 3 = -1 := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, TauCeti.kroneckerSym_eq_jacobiSym _ (by decide)]; norm_num
  have hk4 : TauCeti.kroneckerSym 8 4 = 0 := by rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have h_sum : ∑ a ∈ Finset.Icc 1 ((8 : ℤ).natAbs / 2),
      (TauCeti.kroneckerSym 8 a : ℝ) * (a : ℝ) = -2 := by
    rw [show (8 : ℤ).natAbs / 2 = 4 by decide,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 4), Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      show (1 + 1 + 1 + 1 : ℕ) = 4 by rfl, show (1 + 1 + 1 : ℕ) = 3 by rfl,
      show (1 + 1 : ℕ) = 2 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, TauCeti.kroneckerSym_one_right,
      show ((2 : ℕ) : ℤ) = 2 by rfl, hk2, show ((3 : ℕ) : ℤ) = 3 by rfl, hk3,
      show ((4 : ℕ) : ℤ) = 4 by rfl, hk4]
    norm_num
  have hsq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [h_sum, hk2, show ((8 : ℤ).natAbs : ℝ) = 8 by norm_num, hsq8] at h
  simp only [Int.cast_zero] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi, hsq2] at h ⊢; linarith

end DirichletCharacter
