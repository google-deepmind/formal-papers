module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Defs

import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.NumberTheory.Multiplicity
import TauCeti.Data.ZMod.OrderOf

/-!
# Prime-Power Projections, Factorial Valuations, and Unified Lifting the Exponent

This module develops the $p$-adic valuation and prime-power projection API connecting
$\mathrm{ordProj}[p]\, n = p^{v_p(n)}$ and $\mathrm{ordCompl}[p]\, n = n / \mathrm{ordProj}[p]\, n$
with `padicValNat`, establishes Legendre's exact base-$p$ digit-sum identity
$(p - 1) v_p(n!) + s_p(n) = n$ together with strict integer and real upper bounds on $(n!)_p$,
classifies the $2$-adic valuations and $2$-parts of $t^f - 1$ and $t^f + 1$ across residue classes
modulo $4$ and exponent parities, and proves unified Lifting-the-Exponent (LTE) valuation and
prime-part formulas across odd and dyadic primes via the threshold modulus `Nat.lteModulus`.

## Main declarations

- `Nat.ordProj_eq_pow_padicValNat`, `Nat.ordCompl_eq_div_pow_padicValNat`, `Nat.ordProj_pow`,
  `Nat.ordCompl_pow`, `Nat.ordProj_ordProj`, `Nat.ordProj_ordCompl`, `Nat.ordCompl_ordProj`,
  `Nat.ordCompl_ordCompl`, `Nat.div_ordCompl_eq_ordProj`: valuation bridges, power laws, and
  idempotency/orthogonality identities for `ordProj` and `ordCompl`.
- `Nat.one_le_sum_digits`, `Nat.sub_one_mul_padicValNat_factorial_add_sum_digits`,
  `Nat.sub_one_mul_padicValNat_factorial_lt`, `Nat.padicValNat_factorial_le_sub_one_div_sub_one`,
  `Nat.ordProj_factorial_pow_lt`, `Nat.ordProj_factorial_lt_rpow`,
  `Nat.sub_one_mul_lt_of_prime_pow_dvd_pow_mul_factorial`,
  `Nat.lt_add_div_sub_one_real_of_prime_pow_dvd_pow_mul_factorial`: Legendre's base-$p$ digit-sum
  identity and strict factorial $p$-part bounds.
- `Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_one`,
  `Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_odd`,
  `Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_even`,
  `Nat.padicValNat_two_pow_add_one_of_odd`, `Nat.padicValNat_two_pow_add_one_of_odd_of_even`:
  complete $2$-adic valuation and $2$-part classification for $t^f - 1$ and $t^f + 1$.
- `Nat.lteModulus`, `Nat.instNontrivialZModLteModulus`,
  `Nat.dvd_pow_sub_one_iff_dvd_pow_ordCompl_sub_one`,
  `Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one`,
  `Nat.ordProj_pow_sub_one_of_lteModulus_dvd_sub_one`,
  `Nat.eq_orderOf_zmod_of_dvd_pow_sub_one_of_minimal`,
  `Nat.padicValNat_pow_sub_one_of_minimal_lteModulus_dvd`,
  `Nat.ordProj_pow_sub_one_of_minimal_lteModulus_dvd`,
  `Nat.ordProj_pow_sub_one_of_orderOf_lteModulus`,
  `Nat.lteModulus_mul_ordProj_dvd_ordProj_pow_sub_one`,
  `Nat.mul_ordProj_le_ordProj_pow_sub_one`,
  `Nat.padicValNat_pow_add_one_eq_padicValNat_pow_two_mul_sub_one`,
  `Nat.mul_ordProj_le_ordProj_pow_add_one_of_odd_prime`: unified Lifting-the-Exponent valuation
  and $r$-part formulas for $t^f - 1$ and $t^f + 1$, with dyadic sharpness witnesses.

## References

* Eva Belmont, Daniel C. Isaksen, Hana Jia Kong, *$\mathbb{R}$-motivic $v_1$-periodic homotopy*,
  arXiv:2204.05937 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

section OrdProjPadicVal
/-- For a prime $p$ and any $n \in \mathbb{N}$, $\mathrm{ordProj}[p]\, n = p^{v_p(n)}$. -/
theorem ordProj_eq_pow_padicValNat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ordProj[p] n = p ^ padicValNat p n := by
  rw [factorization_def n hp, ← padicValNat_def]

/-- For a prime $p$ and any $n \in \mathbb{N}$, $\mathrm{ordCompl}[p]\, n = n / p^{v_p(n)}$. -/
theorem ordCompl_eq_div_pow_padicValNat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ordCompl[p] n = n / p ^ padicValNat p n := by
  rw [← ordProj_eq_pow_padicValNat hp]

/-- For all $n, p \in \mathbb{N}$, the $p$-primary projection $\mathrm{ordProj}[p]\, n$ is
nonzero. -/
theorem ordProj_ne_zero (n p : ℕ) : ordProj[p] n ≠ 0 :=
  (ordProj_pos n p).ne'

/-- If $p \nmid n$, then $\mathrm{ordProj}[p]\, n = 1$. -/
theorem ordProj_eq_one_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : ordProj[p] n = 1 := by
  rw [factorization_eq_zero_of_not_dvd h, pow_zero]

/-- For any prime $p$, $\mathrm{ordProj}[p]\, p = p$. -/
theorem ordProj_self {p : ℕ} (hp : p.Prime) : ordProj[p] p = p := by
  simpa using ordProj_self_pow (k := 1) hp

/-- For all $a, k, p \in \mathbb{N}$, $\mathrm{ordProj}[p](a^k) = (\mathrm{ordProj}[p]\, a)^k$. -/
theorem ordProj_pow (a k p : ℕ) : ordProj[p] (a ^ k) = (ordProj[p] a) ^ k := by
  rw [factorization_pow, smul_apply, smul_eq_mul, mul_comm, pow_mul]

/-- For all $a, k, p \in \mathbb{N}$,
$\mathrm{ordCompl}[p](a^k) = (\mathrm{ordCompl}[p]\, a)^k$. -/
theorem ordCompl_pow (a k p : ℕ) : ordCompl[p] (a ^ k) = (ordCompl[p] a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ordCompl_mul, ih, pow_succ]

/-- If $b \ne 0$ and $a \mid b$, then $\mathrm{ordProj}[p]\, a \le \mathrm{ordProj}[p]\, b$. -/
theorem ordProj_le_ordProj_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) (p : ℕ) :
    ordProj[p] a ≤ ordProj[p] b :=
  le_of_dvd (ordProj_pos b p) (ordProj_dvd_ordProj_of_dvd hb hab p)

/-- For a prime $p$ and any $n \in \mathbb{N}$, $v_p(\mathrm{ordProj}[p]\, n) = v_p(n)$. -/
theorem padicValNat_ordProj {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (ordProj[p] n) = padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ordProj_eq_pow_padicValNat hp, padicValNat_def, Nat.multiplicity_prime_pow]

/-- For a prime $p$ and any $n \in \mathbb{N}$, $v_p(\mathrm{ordCompl}[p]\, n) = 0$. -/
theorem padicValNat_ordCompl {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (ordCompl[p] n) = 0 := by
  rw [padicValNat_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact multiplicity_eq_zero_of_not_dvd (not_dvd_ordCompl hp hn)

/-- Idempotency of $p$-primary projection:
$\mathrm{ordProj}[p](\mathrm{ordProj}[p]\, n) = \mathrm{ordProj}[p]\, n$. -/
theorem ordProj_ordProj (n p : ℕ) : ordProj[p] (ordProj[p] n) = ordProj[p] n := by
  by_cases hp : p.Prime
  · exact ordProj_self_pow hp
  · simp [hp]

/-- Orthogonality $\mathrm{ordProj}[p](\mathrm{ordCompl}[p]\, n) = 1$. -/
theorem ordProj_ordCompl (n p : ℕ) : ordProj[p] (ordCompl[p] n) = 1 := by
  rw [factorization_ordCompl, Finsupp.erase_same, pow_zero]

/-- Orthogonality $\mathrm{ordCompl}[p](\mathrm{ordProj}[p]\, n) = 1$. -/
theorem ordCompl_ordProj (n p : ℕ) : ordCompl[p] (ordProj[p] n) = 1 := by
  by_cases hp : p.Prime
  · exact ordCompl_self_pow hp
  · simp [hp]

/-- Idempotency of $p'$-complement:
$\mathrm{ordCompl}[p](\mathrm{ordCompl}[p]\, n) = \mathrm{ordCompl}[p]\, n$. -/
theorem ordCompl_ordCompl (n p : ℕ) : ordCompl[p] (ordCompl[p] n) = ordCompl[p] n := by
  rw [ordProj_ordCompl, Nat.div_one]

/-- For $n \ne 0$, dividing $n$ by $\mathrm{ordCompl}[p]\, n$ recovers $\mathrm{ordProj}[p]\, n$. -/
theorem div_ordCompl_eq_ordProj {n : ℕ} (p : ℕ) (hn : n ≠ 0) :
    n / ordCompl[p] n = ordProj[p] n :=
  Nat.div_div_self (ordProj_dvd n p) hn
end OrdProjPadicVal

section FactorialPrimePartBound
/-- For any $p \in \mathbb{N}$ and $n \ge 1$, the sum of `Nat.digits` of $n$ in base $p$ is at
least $1$. -/
theorem one_le_sum_digits (p : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (p.digits n).sum := by
  have hn0 : n ≠ 0 := by omega
  have hnil : p.digits n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hn0)⟩

/-- Legendre's exact base-$p$ digit-sum identity: for every prime $p$ and $n \in \mathbb{N}$,
$(p - 1) v_p(n!) + s_p(n) = n$. -/
theorem sub_one_mul_padicValNat_factorial_add_sum_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial + (p.digits n).sum = n := by
  rw [padicValNat_def, hp.sub_one_mul_multiplicity_factorial,
    Nat.sub_add_cancel (Nat.digit_sum_le p n)]

/-- For every prime $p$ and $n \ge 1$, $(p - 1) v_p(n!) < n$. -/
theorem sub_one_mul_padicValNat_factorial_lt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (p - 1) * padicValNat p n.factorial < n := by
  have hleg := sub_one_mul_padicValNat_factorial_add_sum_digits hp n
  have hdig := one_le_sum_digits p hn
  omega

/-- For every prime $p$ and $n \ge 1$, $v_p(n!) \le (n - 1) / (p - 1)$. -/
theorem padicValNat_factorial_le_sub_one_div_sub_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    padicValNat p n.factorial ≤ (n - 1) / (p - 1) := by
  have hlt := sub_one_mul_padicValNat_factorial_lt hp hn
  have hle : padicValNat p n.factorial * (p - 1) ≤ n - 1 := by rw [mul_comm]; omega
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr hle

/-- Integer power form of Legendre's factorial bound: for prime $p$ and $n \ge 1$,
$(p^{v_p(n!)})^{p - 1} < p^n$. -/
theorem pow_padicValNat_factorial_pow_lt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (p ^ padicValNat p n.factorial) ^ (p - 1) < p ^ n := by
  rw [← pow_mul, mul_comm]
  exact Nat.pow_lt_pow_right hp.one_lt (sub_one_mul_padicValNat_factorial_lt hp hn)

/-- Prime-part power form of Legendre's factorial bound: for prime $p$ and $n \ge 1$,
$(\mathrm{ordProj}[p]\, n!)^{p - 1} < p^n$. -/
theorem ordProj_factorial_pow_lt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (ordProj[p] n.factorial) ^ (p - 1) < p ^ n := by
  rw [ordProj_eq_pow_padicValNat hp]
  exact pow_padicValNat_factorial_pow_lt hp hn

/-- Real valuation form of Legendre's factorial bound: for prime $p$ and $n \ge 1$,
$v_p(n!) < n / (p - 1)$ in $\mathbb{R}$. -/
theorem padicValNat_factorial_lt_div_sub_one_real {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (padicValNat p n.factorial : ℝ) < (n : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [lt_div_iff₀ hp1]
  have hcast : (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast sub_one_mul_padicValNat_factorial_lt hp hn
  rwa [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, mul_comm] at hcast

/-- Real power form of Legendre's factorial bound: for prime $p$ and $n \ge 1$,
$p^{v_p(n!)} < p^{n / (p - 1)}$ in $\mathbb{R}$. -/
theorem pow_padicValNat_factorial_lt_rpow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ((p ^ padicValNat p n.factorial : ℕ) : ℝ) < (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt)
    (padicValNat_factorial_lt_div_sub_one_real hp hn)

/-- Real $p$-part form of Legendre's factorial bound: for prime $p$ and $n \ge 1$,
$\mathrm{ordProj}[p]\, n! < p^{n / (p - 1)}$ in $\mathbb{R}$. -/
theorem ordProj_factorial_lt_rpow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ((ordProj[p] n.factorial : ℕ) : ℝ) < (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) := by
  rw [ordProj_eq_pow_padicValNat hp]
  exact pow_padicValNat_factorial_lt_rpow hp hn

/-- If $p$ is prime, $n \ge 1$, and $p^a \mid p^b \cdot n!$, then $(p - 1) a < (p - 1) b + n$. -/
theorem sub_one_mul_lt_of_prime_pow_dvd_pow_mul_factorial {p n a b : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hdvd : p ^ a ∣ p ^ b * n.factorial) :
    (p - 1) * a < (p - 1) * b + n := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : p ^ b * n.factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero b hp.ne_zero) (Nat.factorial_ne_zero n)
  have hle : a ≤ padicValNat p (p ^ b * n.factorial) := by
    rw [padicValNat_def]
    exact (multiplicity_dvd_iff_le hne).mp hdvd
  rw [padicValNat_def, Nat.multiplicity_mul (pow_ne_zero b hp.ne_zero) (Nat.factorial_ne_zero n),
    Nat.multiplicity_prime_pow, ← padicValNat_def] at hle
  have hmul := Nat.mul_le_mul_left (p - 1) hle
  have hlt := sub_one_mul_padicValNat_factorial_lt hp hn
  linarith

/-- Real form of the factorial divisibility bound: if $p$ is prime, $n \ge 1$, and
$p^a \mid p^b \cdot n!$, then $a < b + n / (p - 1)$ in $\mathbb{R}$. -/
theorem lt_add_div_sub_one_real_of_prime_pow_dvd_pow_mul_factorial {p n a b : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hdvd : p ^ a ∣ p ^ b * n.factorial) :
    (a : ℝ) < (b : ℝ) + (n : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp1]
  have hcast : (((p - 1) * a : ℕ) : ℝ) < (((p - 1) * b + n : ℕ) : ℝ) := by
    exact_mod_cast sub_one_mul_lt_of_prime_pow_dvd_pow_mul_factorial hp hn hdvd
  push_cast [Nat.cast_sub hp.one_lt.le] at hcast
  linarith
end FactorialPrimePartBound

section DyadicPowerValuation
private lemma emultiplicity_two_eq_padicValInt {z : ℤ} (hz : z ≠ 0) :
    emultiplicity ((2 : ℕ) : ℤ) z = padicValInt 2 z := by
  rw [← Int.emultiplicity_natAbs, padicValInt,
    multiplicity_eq_emultiplicity (Int.natAbs_ne_zero.mpr hz)]

/-- Any natural number congruent to $2$ modulo $4$ has $2$-adic valuation equal to $1$. -/
theorem padicValNat_two_eq_one_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    padicValNat 2 n = 1 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  have hn0 : n ≠ 0 := by omega
  have h2 : 2 ^ 1 ∣ n := by omega
  have h4 : ¬ 2 ^ 2 ∣ n := by omega
  rw [padicValNat_def]
  have hle1 : 1 ≤ multiplicity 2 n := (multiplicity_dvd_iff_le hn0).mp h2
  have hlt2 : ¬ 2 ≤ multiplicity 2 n := mt (multiplicity_dvd_iff_le hn0).mpr h4
  omega

/-- If $t \ge 1$, $2 \mid t$, and $f \ge 1$, then $v_2(t^f - 1) = 0$. -/
theorem padicValNat_two_pow_sub_one_of_dvd {t f : ℕ} (ht : 1 ≤ t) (hdvd : 2 ∣ t) (hf : 1 ≤ f) :
    padicValNat 2 (t ^ f - 1) = 0 := by
  rw [padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd fun h2 ↦
    not_dvd_of_dvd_pow_sub_one prime_two hf ht h2 hdvd

/-- If $t \ge 1$, $2 \mid t$, and $f \ge 1$, then $\mathrm{ordProj}[2](t^f - 1) = 1$. -/
theorem ordProj_two_pow_sub_one_of_dvd {t f : ℕ} (ht : 1 ≤ t) (hdvd : 2 ∣ t) (hf : 1 ≤ f) :
    ordProj[2] (t ^ f - 1) = 1 := by
  rw [ordProj_eq_pow_padicValNat prime_two, padicValNat_two_pow_sub_one_of_dvd ht hdvd hf, pow_zero]

/-- If $2 \mid t$ and $f \ge 1$, then $v_2(t^f + 1) = 0$. -/
theorem padicValNat_two_pow_add_one_of_dvd {t f : ℕ} (ht : 2 ∣ t) (hf : 1 ≤ f) :
    padicValNat 2 (t ^ f + 1) = 0 := by
  rw [padicValNat_def]
  refine multiplicity_eq_zero_of_not_dvd fun h2 ↦ ?_
  have h1 : 2 ∣ (t ^ f + 1) - t ^ f := Nat.dvd_sub h2 (dvd_pow ht (by omega))
  simp at h1

/-- If $2 \mid t$ and $f \ge 1$, then $\mathrm{ordProj}[2](t^f + 1) = 1$. -/
theorem ordProj_two_pow_add_one_of_dvd {t f : ℕ} (ht : 2 ∣ t) (hf : 1 ≤ f) :
    ordProj[2] (t ^ f + 1) = 1 := by
  rw [ordProj_eq_pow_padicValNat prime_two, padicValNat_two_pow_add_one_of_dvd ht hf, pow_zero]

/-- If $t \ge 2$, $f \ge 1$, and $4 \mid t - 1$, then $v_2(t^f - 1) = v_2(t - 1) + v_2(f)$. -/
theorem padicValNat_two_pow_sub_one_of_four_dvd_sub_one {t f : ℕ} (ht : 2 ≤ t) (hf : 1 ≤ f)
    (h4 : 4 ∣ t - 1) :
    padicValNat 2 (t ^ f - 1) = padicValNat 2 (t - 1) + padicValNat 2 f := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  have h4z : (4 : ℤ) ∣ (t : ℤ) - 1 := by
    rw [← Nat.cast_one, ← Int.ofNat_sub (by omega : 1 ≤ t)]
    exact Int.natCast_dvd_natCast.mpr h4
  have h2z : ¬ (2 : ℤ) ∣ (t : ℤ) := by omega
  have hlt1 : 1 < t ^ f := one_lt_pow₀ (by omega : 1 < t) (by omega : f ≠ 0)
  have htf_ne : (t : ℤ) ^ f - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hlt1.ne')
  have ht_ne : (t : ℤ) - 1 ≠ 0 := by omega
  have hem := Int.two_pow_sub_pow' (x := (t : ℤ)) (y := 1) f h4z h2z
  rw [one_pow, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl] at hem
  have hf_em : emultiplicity ((2 : ℕ) : ℤ) (f : ℤ) = (padicValNat 2 f : ℕ∞) := by
    rw [Int.natCast_emultiplicity, padicValNat_def, ← multiplicity_eq_emultiplicity (by omega)]
  rw [emultiplicity_two_eq_padicValInt htf_ne,
    emultiplicity_two_eq_padicValInt ht_ne, hf_em] at hem
  have hcast1 : padicValInt 2 ((t : ℤ) ^ f - 1) = padicValNat 2 (t ^ f - 1) := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Int.ofNat_sub hlt1.le, padicValInt.of_nat,
      ← padicValNat_def]
  have hcast2 : padicValInt 2 ((t : ℤ) - 1) = padicValNat 2 (t - 1) := by
    rw [← Nat.cast_one, ← Int.ofNat_sub (by omega : 1 ≤ t), padicValInt.of_nat, ← padicValNat_def]
  rw [hcast1, hcast2, ← Nat.cast_add] at hem
  exact Nat.cast_injective hem

/-- If $t \ge 2$, $f \ge 1$, and $t \equiv 1 \pmod 4$, then
$v_2(t^f - 1) = v_2(t - 1) + v_2(f)$. -/
theorem padicValNat_two_pow_sub_one_of_mod_four_eq_one {t f : ℕ} (ht : 2 ≤ t) (hf : 1 ≤ f)
    (hmod : t % 4 = 1) :
    padicValNat 2 (t ^ f - 1) = padicValNat 2 (t - 1) + padicValNat 2 f :=
  padicValNat_two_pow_sub_one_of_four_dvd_sub_one ht hf (by omega)

/-- If $t \ge 2$, $f \ge 1$, and $t \equiv 1 \pmod 4$, then $(t^f - 1)_2 = f_2 (t - 1)_2$. -/
theorem ordProj_two_pow_sub_one_of_mod_four_eq_one {t f : ℕ} (ht : 2 ≤ t) (hf : 1 ≤ f)
    (hmod : t % 4 = 1) :
    ordProj[2] (t ^ f - 1) = ordProj[2] f * ordProj[2] (t - 1) := by
  rw [ordProj_eq_pow_padicValNat prime_two, ordProj_eq_pow_padicValNat prime_two,
    ordProj_eq_pow_padicValNat prime_two,
    padicValNat_two_pow_sub_one_of_mod_four_eq_one ht hf hmod, add_comm, pow_add]

/-- If $t \equiv 1 \pmod 4$, then $v_2(t^f + 1) = 1$ for every $f \in \mathbb{N}$. -/
theorem padicValNat_two_pow_add_one_of_mod_four_eq_one {t : ℕ} (hmod : t % 4 = 1) (f : ℕ) :
    padicValNat 2 (t ^ f + 1) = 1 := by
  apply padicValNat_two_eq_one_of_mod_four_eq_two
  have hpow : t ^ f % 4 = 1 := by rw [Nat.pow_mod, hmod, one_pow]; decide
  omega

/-- If $t \equiv 1 \pmod 4$, then $(t^f + 1)_2 = 2$ for every $f \in \mathbb{N}$. -/
theorem ordProj_two_pow_add_one_of_mod_four_eq_one {t : ℕ} (hmod : t % 4 = 1) (f : ℕ) :
    ordProj[2] (t ^ f + 1) = 2 := by
  rw [ordProj_eq_pow_padicValNat prime_two, padicValNat_two_pow_add_one_of_mod_four_eq_one hmod f,
    pow_one]

/-- If $t \equiv 3 \pmod 4$ and $f$ is odd, then $v_2(t^f - 1) = 1$. -/
theorem padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_odd {t f : ℕ} (hmod : t % 4 = 3)
    (hf : Odd f) : padicValNat 2 (t ^ f - 1) = 1 := by
  apply padicValNat_two_eq_one_of_mod_four_eq_two
  obtain ⟨k, rfl⟩ := hf
  have hsq : t ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hmod]
  have hpow : t ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hmod]; decide
  have hle : 1 ≤ t ^ (2 * k + 1) := by omega
  omega

/-- If $t \equiv 3 \pmod 4$ and $f$ is odd, then $(t^f - 1)_2 = 2$. -/
theorem ordProj_two_pow_sub_one_of_mod_four_eq_three_of_odd {t f : ℕ} (hmod : t % 4 = 3)
    (hf : Odd f) : ordProj[2] (t ^ f - 1) = 2 := by
  rw [ordProj_eq_pow_padicValNat prime_two,
    padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_odd hmod hf, pow_one]

/-- If $f$ is odd, then $v_2(t^f + 1) = v_2(t + 1)$ for every $t \in \mathbb{N}$. -/
theorem padicValNat_two_pow_add_one_of_odd {t f : ℕ} (hf : Odd f) :
    padicValNat 2 (t ^ f + 1) = padicValNat 2 (t + 1) := by
  by_cases h2t : 2 ∣ t
  · rw [padicValNat_two_pow_add_one_of_dvd h2t hf.pos, ← pow_one t,
      padicValNat_two_pow_add_one_of_dvd h2t le_rfl]
  · have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    rcases (by omega : t % 4 = 1 ∨ t % 4 = 3) with hmod1 | hmod3
    · rw [padicValNat_two_pow_add_one_of_mod_four_eq_one hmod1 f,
        padicValNat_two_eq_one_of_mod_four_eq_two (by omega)]
    · have h4z : (4 : ℤ) ∣ (t : ℤ) - (-1 : ℤ) := by omega
      have h2z : ¬ (2 : ℤ) ∣ (t : ℤ) := by omega
      have hem := Int.two_pow_sub_pow' (x := (t : ℤ)) (y := -1) f h4z h2z
      rw [hf.neg_one_pow, sub_neg_eq_add, sub_neg_eq_add, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl]
        at hem
      have hf0 : ¬ 2 ∣ f := Nat.not_even_iff_odd.mpr hf ∘ even_iff_two_dvd.mpr
      have hf_em : emultiplicity ((2 : ℕ) : ℤ) (f : ℤ) = 0 := by
        rw [Int.natCast_emultiplicity, ← multiplicity_eq_emultiplicity (Odd.pos hf).ne',
          multiplicity_eq_zero_of_not_dvd hf0, Nat.cast_zero]
      rw [emultiplicity_two_eq_padicValInt (by positivity),
        emultiplicity_two_eq_padicValInt (by positivity), hf_em, add_zero] at hem
      have hcast1 : padicValInt 2 ((t : ℤ) ^ f + 1) = padicValNat 2 (t ^ f + 1) := by
        rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, padicValInt.of_nat, ← padicValNat_def]
      have hcast2 : padicValInt 2 ((t : ℤ) + 1) = padicValNat 2 (t + 1) := by
        rw [← Nat.cast_one, ← Nat.cast_add, padicValInt.of_nat, ← padicValNat_def]
      rw [hcast1, hcast2] at hem
      exact Nat.cast_injective hem

/-- If $f$ is odd, then $(t^f + 1)_2 = (t + 1)_2$ for every $t \in \mathbb{N}$. -/
theorem ordProj_two_pow_add_one_of_odd {t f : ℕ} (hf : Odd f) :
    ordProj[2] (t ^ f + 1) = ordProj[2] (t + 1) := by
  rw [ordProj_eq_pow_padicValNat prime_two, ordProj_eq_pow_padicValNat prime_two,
    padicValNat_two_pow_add_one_of_odd hf]

/-- If $t \ge 2$ is odd and $f \ge 1$ is even, then
$v_2(t^f - 1) = v_2(t^2 - 1) + v_2(f / 2)$. -/
theorem padicValNat_two_pow_sub_one_of_odd_of_even {t f : ℕ} (ht : 2 ≤ t) (ht_odd : Odd t)
    (hf : 1 ≤ f) (hf_even : Even f) :
    padicValNat 2 (t ^ f - 1) = padicValNat 2 (t ^ 2 - 1) + padicValNat 2 (f / 2) := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  simp only [padicValNat_def]
  have h2t : ¬ 2 ∣ t := ht_odd.not_two_dvd_nat
  have hlte := Nat.multiplicity_pow_two_sub_one (by omega : 1 < t) h2t (by omega : f ≠ 0) hf_even
  have hsq : t ^ 2 - 1 = (t + 1) * (t - 1) := by simpa using Nat.sq_sub_sq t 1
  have hmul : multiplicity 2 (t ^ 2 - 1) = multiplicity 2 (t + 1) + multiplicity 2 (t - 1) := by
    rw [hsq, Nat.multiplicity_mul (by omega) (by omega)]
  have h2f : 2 ∣ f := even_iff_two_dvd.mp hf_even
  have hf_div : multiplicity 2 (f / 2) = multiplicity 2 f - 1 := Nat.multiplicity_div h2f
  have hf_pos : 1 ≤ multiplicity 2 f := one_le_multiplicity_of_dvd (by omega) h2f
  omega

/-- If $t \equiv 3 \pmod 4$ and $f \ge 1$ is even, then $v_2(t^f - 1) = v_2(t + 1) + v_2(f)$. -/
theorem padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_even {t f : ℕ}
    (hmod : t % 4 = 3) (hf : 1 ≤ f) (hf_even : Even f) :
    padicValNat 2 (t ^ f - 1) = padicValNat 2 (t + 1) + padicValNat 2 f := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  have h2t : ¬ 2 ∣ t := by omega
  have hlte := Nat.multiplicity_pow_two_sub_one (by omega : 1 < t) h2t (by omega : f ≠ 0) hf_even
  have ht1 : multiplicity 2 (t - 1) = 1 :=
    padicValNat_def.symm.trans (padicValNat_two_eq_one_of_mod_four_eq_two (by omega))
  simp only [padicValNat_def]
  omega

/-- If $t \equiv 3 \pmod 4$ and $f \ge 1$ is even, then $(t^f - 1)_2 = f_2 (t + 1)_2$. -/
theorem ordProj_two_pow_sub_one_of_mod_four_eq_three_of_even {t f : ℕ}
    (hmod : t % 4 = 3) (hf : 1 ≤ f) (hf_even : Even f) :
    ordProj[2] (t ^ f - 1) = ordProj[2] f * ordProj[2] (t + 1) := by
  rw [ordProj_eq_pow_padicValNat prime_two, ordProj_eq_pow_padicValNat prime_two,
    ordProj_eq_pow_padicValNat prime_two,
    padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_even hmod hf hf_even, add_comm, pow_add]

/-- If $t$ is odd and $f$ is even, then $v_2(t^f + 1) = 1$. -/
theorem padicValNat_two_pow_add_one_of_odd_of_even {t f : ℕ} (ht : Odd t) (hf_even : Even f) :
    padicValNat 2 (t ^ f + 1) = 1 := by
  apply padicValNat_two_eq_one_of_mod_four_eq_two
  obtain ⟨k, hk⟩ := hf_even
  rw [show f = k * 2 by omega, pow_mul]
  obtain ⟨m, hm⟩ := ht.pow (n := k)
  rw [hm, show (2 * m + 1) ^ 2 + 1 = 4 * (m ^ 2 + m) + 2 by ring]
  omega

/-- If $t$ is odd and $f$ is even, then $(t^f + 1)_2 = 2$. -/
theorem ordProj_two_pow_add_one_of_odd_of_even {t f : ℕ} (ht : Odd t) (hf_even : Even f) :
    ordProj[2] (t ^ f + 1) = 2 := by
  rw [ordProj_eq_pow_padicValNat prime_two, padicValNat_two_pow_add_one_of_odd_of_even ht hf_even,
    pow_one]
end DyadicPowerValuation

section LiftingTheExponentPrimePart
/-- Lifting-the-Exponent threshold modulus associated to $r \in \mathbb{N}$: $4$ when $r = 2$, and
$r$ otherwise. -/
def lteModulus (r : ℕ) : ℕ := if r = 2 then 4 else r

/-- Definitional unfolding of `Nat.lteModulus`. -/
theorem lteModulus_def (r : ℕ) : lteModulus r = if r = 2 then 4 else r := by rfl

/-- At $r = 2$, `Nat.lteModulus 2 = 4`. -/
@[simp, grind =] theorem lteModulus_two : lteModulus 2 = 4 := by rfl

/-- For $r \ne 2$, `Nat.lteModulus r = r`. -/
@[simp, grind =] theorem lteModulus_of_ne_two {r : ℕ} (hr : r ≠ 2) : lteModulus r = r := by
  simp [lteModulus_def, hr]

/-- Every prime $r$ divides `Nat.lteModulus r`. -/
theorem Prime.dvd_lteModulus {r : ℕ} (hr : r.Prime) : r ∣ lteModulus r := by
  by_cases hr2 : r = 2
  · subst hr2; decide
  · rw [lteModulus_of_ne_two hr2]

/-- For every prime $r$, `2 < Nat.lteModulus r` (so `ZMod (lteModulus r)` has at least $3$
elements). -/
theorem Prime.two_lt_lteModulus {r : ℕ} (hr : r.Prime) : 2 < lteModulus r := by
  by_cases hr2 : r = 2
  · subst hr2; decide
  · rw [lteModulus_of_ne_two hr2]; exact lt_of_le_of_ne hr.two_le (Ne.symm hr2)

/-- For every prime $r$, `Nat.lteModulus r` is positive. -/
theorem Prime.lteModulus_pos {r : ℕ} (hr : r.Prime) : 0 < lteModulus r :=
  lt_trans zero_lt_two hr.two_lt_lteModulus

/-- For every prime $r$, `ZMod (Nat.lteModulus r)` is nontrivial. -/
instance instNontrivialZModLteModulus (r : ℕ) [Fact r.Prime] :
    Nontrivial (ZMod (lteModulus r)) :=
  ZMod.nontrivial_iff.mpr (lt_trans one_lt_two (Fact.out : r.Prime).two_lt_lteModulus).ne'

/-- For a prime $r$, $v_r(\mathrm{lteModulus}(r))$ equals $2$ if $r = 2$ and $1$ otherwise. -/
theorem Prime.padicValNat_lteModulus {r : ℕ} (hr : r.Prime) :
    padicValNat r (lteModulus r) = if r = 2 then 2 else 1 := by
  rw [padicValNat_def]
  by_cases hr2 : r = 2
  · subst hr2
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    simp only [lteModulus_two, ↓reduceIte, show (4 : ℕ) = 2 ^ 2 from rfl]
    exact Nat.multiplicity_prime_pow 2
  · simp [hr2, Nat.multiplicity_self hr.one_lt]

/-- For every prime $r$, the $r$-part of `Nat.lteModulus r` equals `Nat.lteModulus r`. -/
theorem Prime.ordProj_lteModulus {r : ℕ} (hr : r.Prime) :
    ordProj[r] (lteModulus r) = lteModulus r := by
  rw [ordProj_eq_pow_padicValNat hr, hr.padicValNat_lteModulus]
  by_cases hr2 : r = 2
  · subst hr2; rfl
  · simp [hr2]

/-- In `ZMod r` for a prime $r$, every element satisfies $x^f = x^{\mathrm{ordCompl}[r]\, f}$. -/
theorem zmod_pow_eq_pow_ordCompl {r : ℕ} [Fact r.Prime] (x : ZMod r) (f : ℕ) :
    x ^ f = x ^ (ordCompl[r] f) := by
  have hcard : ∀ (y : ZMod r) (k : ℕ), y ^ (r ^ k) = y := fun y k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  nth_rw 1 [← ordProj_mul_ordCompl_eq_self f r]
  rw [mul_comm, pow_mul, hcard]

/-- For a prime $r$ and $t \ge 1$, $r \mid t^f - 1 \iff r \mid t^{\mathrm{ordCompl}[r]\, f} - 1$. -/
theorem dvd_pow_sub_one_iff_dvd_pow_ordCompl_sub_one {r t f : ℕ} (hr : r.Prime) (ht : 1 ≤ t) :
    r ∣ t ^ f - 1 ↔ r ∣ t ^ (ordCompl[r] f) - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ht, orderOf_dvd_iff_pow_eq_one,
    ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ht, orderOf_dvd_iff_pow_eq_one,
    zmod_pow_eq_pow_ordCompl]

/-- For a prime $r$ and all $t, f \in \mathbb{N}$,
$r \mid t^f + 1 \iff r \mid t^{\mathrm{ordCompl}[r]\, f} + 1$. -/
theorem dvd_pow_add_one_iff_dvd_pow_ordCompl_add_one {r t f : ℕ} (hr : r.Prime) :
    r ∣ t ^ f + 1 ↔ r ∣ t ^ (ordCompl[r] f) + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [zmod_pow_eq_pow_ordCompl]

/-- Unified Lifting the Exponent under threshold divisibility: if $r$ is prime, $t \ge 2$,
$f \ge 1$, and `lteModulus r ∣ t - 1`, then $v_r(t^f - 1) = v_r(t - 1) + v_r(f)$. -/
theorem padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one {r t f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t - 1) :
    padicValNat r (t ^ f - 1) = padicValNat r (t - 1) + padicValNat r f := by
  by_cases hr2 : r = 2
  · subst hr2; exact padicValNat_two_pow_sub_one_of_four_dvd_sub_one ht hf hdvd
  · have : Fact r.Prime := ⟨hr⟩
    rw [lteModulus_of_ne_two hr2] at hdvd
    have hodd : Odd r := hr.odd_of_ne_two hr2
    have hnot_t : ¬ r ∣ t :=
      not_dvd_of_dvd_pow_sub_one hr zero_lt_one (by omega) (by simpa using hdvd)
    simp only [padicValNat_def]
    simpa using Nat.multiplicity_pow_sub_pow (p := r) hodd (by omega : 1 < t) hdvd hnot_t
      (by omega : f ≠ 0)

/-- Unified Lifting the Exponent under threshold congruence: for prime $r$, $t \ge 2$, $f \ge 1$,
and `t ≡ 1 [MOD lteModulus r]`, $v_r(t^f - 1) = v_r(t - 1) + v_r(f)$. -/
theorem padicValNat_pow_sub_one_of_modEq_one_lteModulus {r t f : ℕ} (hr : r.Prime) (ht : 2 ≤ t)
    (hf : 1 ≤ f) (hmod : t ≡ 1 [MOD lteModulus r]) :
    padicValNat r (t ^ f - 1) = padicValNat r (t - 1) + padicValNat r f :=
  padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hr ht hf
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ t)).mp hmod.symm)

/-- Prime-part Lifting the Exponent under threshold divisibility: if $r$ is prime, $t \ge 2$,
$f \ge 1$, and `lteModulus r ∣ t - 1`, then $(t^f - 1)_r = f_r (t - 1)_r$. -/
theorem ordProj_pow_sub_one_of_lteModulus_dvd_sub_one {r t f : ℕ} (hr : r.Prime) (ht : 2 ≤ t)
    (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t - 1) :
    ordProj[r] (t ^ f - 1) = ordProj[r] f * ordProj[r] (t - 1) := by
  rw [ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr,
    padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hr ht hf hdvd, add_comm, pow_add]

/-- Prime-part Lifting the Exponent under threshold congruence: for prime $r$, $t \ge 2$,
$f \ge 1$, and `t ≡ 1 [MOD lteModulus r]`, $(t^f - 1)_r = f_r (t - 1)_r$. -/
theorem ordProj_pow_sub_one_of_modEq_one_lteModulus {r t f : ℕ} (hr : r.Prime) (ht : 2 ≤ t)
    (hf : 1 ≤ f) (hmod : t ≡ 1 [MOD lteModulus r]) :
    ordProj[r] (t ^ f - 1) = ordProj[r] f * ordProj[r] (t - 1) :=
  ordProj_pow_sub_one_of_lteModulus_dvd_sub_one hr ht hf
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ t)).mp hmod.symm)

/-- If $t \ge 1$ and $d \ge 1$ is minimal with $m \mid t^d - 1$, then $d$ equals the
multiplicative order of $t$ in $\mathbb{Z}/m\mathbb{Z}$. -/
theorem eq_orderOf_zmod_of_dvd_pow_sub_one_of_minimal {m t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    (hdvd : m ∣ t ^ d - 1) (hmin : ∀ k : ℕ, 1 ≤ k → k < d → ¬ m ∣ t ^ k - 1) :
    d = orderOf (t : ZMod m) := by
  have hord_dvd : orderOf (t : ZMod m) ∣ d :=
    (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ht d).mp hdvd
  have hpos : 0 < orderOf (t : ZMod m) := pos_of_dvd_of_pos hord_dvd hd
  rcases lt_or_eq_of_le (le_of_dvd hd hord_dvd) with hlt | heq
  · exact (hmin _ hpos hlt ((ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ht _).mpr dvd_rfl)).elim
  · exact heq.symm

/-- Intermediate-exponent Lifting the Exponent: for prime $r$, $t \ge 2$, $f \ge 1$,
`lteModulus r ∣ t ^ d - 1`, and $d \mid f$, $v_r(t^f - 1) = v_r(t^d - 1) + v_r(f / d)$. -/
theorem padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one {r t d f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ d - 1) (hdf : d ∣ f) :
    padicValNat r (t ^ f - 1) = padicValNat r (t ^ d - 1) + padicValNat r (f / d) := by
  have hd : 1 ≤ d := Nat.pos_of_dvd_of_pos hdf hf
  have htd : 2 ≤ t ^ d := le_trans ht (Nat.le_self_pow (by omega : d ≠ 0) t)
  have hfd : 1 ≤ f / d := Nat.div_pos (le_of_dvd hf hdf) hd
  rw [show t ^ f = (t ^ d) ^ (f / d) by rw [← pow_mul, Nat.mul_div_cancel' hdf],
    padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hr htd hfd hdvd]

/-- Intermediate-exponent prime-part Lifting the Exponent: for prime $r$, $t \ge 2$, $f \ge 1$,
`lteModulus r ∣ t ^ d - 1`, and $d \mid f$, $(t^f - 1)_r = (f / d)_r (t^d - 1)_r$. -/
theorem ordProj_pow_sub_one_of_lteModulus_dvd_pow_sub_one {r t d f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ d - 1) (hdf : d ∣ f) :
    ordProj[r] (t ^ f - 1) = ordProj[r] (f / d) * ordProj[r] (t ^ d - 1) := by
  rw [ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr,
    padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one hr ht hf hdvd hdf, add_comm, pow_add]

/-- Upper bound for prime $r$ when `¬ lteModulus r ∣ t ^ f - 1`: $v_r(t^f - 1) \le 1$ if $r = 2$,
and $0$ otherwise. -/
theorem padicValNat_pow_sub_one_le_of_not_lteModulus_dvd {r t f : ℕ} (hr : r.Prime)
    (hndvd : ¬ lteModulus r ∣ t ^ f - 1) :
    padicValNat r (t ^ f - 1) ≤ if r = 2 then 1 else 0 := by
  rw [padicValNat_def]
  by_cases hr2 : r = 2
  · subst hr2
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    simp only [↓reduceIte]
    have hne : t ^ f - 1 ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
    have hnot2 : ¬ 2 ≤ multiplicity 2 (t ^ f - 1) := mt (multiplicity_dvd_iff_le hne).mpr hndvd
    omega
  · rw [lteModulus_of_ne_two hr2] at hndvd
    simp [hr2, multiplicity_eq_zero_of_not_dvd hndvd]

/-- For prime $r$, if `¬ lteModulus r ∣ t ^ f - 1`, then $(t^f - 1)_r < \mathrm{lteModulus}(r)$. -/
theorem ordProj_pow_sub_one_lt_lteModulus_of_not_dvd {r t f : ℕ} (hr : r.Prime)
    (hndvd : ¬ lteModulus r ∣ t ^ f - 1) :
    ordProj[r] (t ^ f - 1) < lteModulus r := by
  have hle := padicValNat_pow_sub_one_le_of_not_lteModulus_dvd hr hndvd
  rw [← hr.ordProj_lteModulus, ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr,
    hr.padicValNat_lteModulus]
  refine Nat.pow_lt_pow_right hr.one_lt ?_
  split_ifs at hle ⊢ <;> omega

/-- Complete Lifting-the-Exponent valuation formula for prime $r$, $t \ge 2$, $d \ge 1$, $f \ge 1$
at the minimal positive exponent $d$ satisfying `lteModulus r ∣ t ^ d - 1`. -/
theorem padicValNat_pow_sub_one_of_minimal_lteModulus_dvd {r t d f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hd : 1 ≤ d) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ d - 1)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < d → ¬ lteModulus r ∣ t ^ k - 1) :
    padicValNat r (t ^ f - 1) =
      if d ∣ f then padicValNat r (t ^ d - 1) + padicValNat r (f / d)
      else if r = 2 then 1 else 0 := by
  have hd_eq : d = orderOf (t : ZMod (lteModulus r)) :=
    eq_orderOf_zmod_of_dvd_pow_sub_one_of_minimal (by omega) hd hdvd hmin
  split_ifs with hdf hr2
  · exact padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one hr ht hf hdvd hdf
  · subst hr2
    have hnot4 : ¬ lteModulus 2 ∣ t ^ f - 1 := by
      rwa [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega), ← hd_eq]
    have hle1 : padicValNat 2 (t ^ f - 1) ≤ 1 := by
      simpa using padicValNat_pow_sub_one_le_of_not_lteModulus_dvd prime_two hnot4
    have hnot2t : ¬ 2 ∣ t :=
      not_dvd_of_dvd_pow_sub_one prime_two hd (by omega) (dvd_trans (by decide : 2 ∣ 4) hdvd)
    have hodd_t : Odd t := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hnot2t)
    have h2_dvd : 2 ∣ t ^ f - 1 := by obtain ⟨m, hm⟩ := hodd_t.pow (n := f); omega
    have hne : t ^ f - 1 ≠ 0 :=
      Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by omega : 1 < t) (by omega : f ≠ 0))
    have : Fact (Nat.Prime 2) := ⟨prime_two⟩
    have hge1 : 1 ≤ padicValNat 2 (t ^ f - 1) := by
      rw [padicValNat_def]; exact one_le_multiplicity_of_dvd hne h2_dvd
    omega
  · have hnot_r : ¬ lteModulus r ∣ t ^ f - 1 := by
      rwa [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega), ← hd_eq]
    have hle0 := padicValNat_pow_sub_one_le_of_not_lteModulus_dvd hr hnot_r
    simpa [hr2] using hle0

/-- Complete Lifting-the-Exponent $r$-part formula for prime $r$, $t \ge 2$, $d \ge 1$, $f \ge 1$
at the minimal positive exponent $d$ satisfying `lteModulus r ∣ t ^ d - 1`. -/
theorem ordProj_pow_sub_one_of_minimal_lteModulus_dvd {r t d f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hd : 1 ≤ d) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ d - 1)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < d → ¬ lteModulus r ∣ t ^ k - 1) :
    ordProj[r] (t ^ f - 1) =
      if d ∣ f then ordProj[r] (f / d) * ordProj[r] (t ^ d - 1)
      else if r = 2 then 2 else 1 := by
  rw [ordProj_eq_pow_padicValNat hr,
    padicValNat_pow_sub_one_of_minimal_lteModulus_dvd hr ht hd hf hdvd hmin]
  split_ifs with hdf hr2
  · rw [ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr, add_comm, pow_add]
  · subst hr2; rfl
  · exact pow_zero r

/-- Lifting-the-Exponent $r$-part formula specialized to
$d = \mathrm{ord}_{\mathbb{Z}/r_0\mathbb{Z}}(t)$ when $t$ has positive multiplicative order modulo
`lteModulus r`. -/
theorem ordProj_pow_sub_one_of_orderOf_lteModulus {r t f : ℕ} (hr : r.Prime) (ht : 2 ≤ t)
    (hf : 1 ≤ f) (hord : 0 < orderOf (t : ZMod (lteModulus r))) :
    ordProj[r] (t ^ f - 1) =
      if orderOf (t : ZMod (lteModulus r)) ∣ f then
        ordProj[r] (f / orderOf (t : ZMod (lteModulus r))) *
          ordProj[r] (t ^ orderOf (t : ZMod (lteModulus r)) - 1)
      else if r = 2 then 2 else 1 :=
  ordProj_pow_sub_one_of_minimal_lteModulus_dvd hr ht hord hf
    ((ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega) _).mpr dvd_rfl)
    fun k hk1 hklt hkdvd ↦ not_le_of_gt hklt
      (le_of_dvd hk1 ((ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega) k).mp hkdvd))

/-- Valuation lower bound for prime $r$, $t \ge 2$, $f \ge 1$ when `lteModulus r ∣ t ^ f - 1`:
$v_r(\mathrm{lteModulus}(r)) + v_r(f) \le v_r(t^f - 1)$. -/
theorem padicValNat_lteModulus_add_le_padicValNat_pow_sub_one {r t f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ f - 1) :
    padicValNat r (lteModulus r) + padicValNat r f ≤ padicValNat r (t ^ f - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  rw [hr.padicValNat_lteModulus]
  by_cases hr2 : r = 2
  · subst hr2
    simp only [↓reduceIte, padicValNat_def]
    have hnot2t : ¬ 2 ∣ t :=
      not_dvd_of_dvd_pow_sub_one prime_two hf (by omega) (dvd_trans (by decide : 2 ∣ 4) hdvd)
    rcases Nat.even_or_odd f with hf_even | hf_odd
    · have hge :=
        Nat.multiplicity_pow_two_sub_one_ge (by omega : 1 < t) hnot2t (by omega : f ≠ 0) hf_even
      omega
    · rw [multiplicity_eq_zero_of_not_dvd hf_odd.not_two_dvd_nat, add_zero]
      have hne : t ^ f - 1 ≠ 0 :=
        Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by omega : 1 < t) (by omega : f ≠ 0))
      exact (multiplicity_dvd_iff_le hne).mp hdvd
  · simp only [hr2, ↓reduceIte]
    rw [lteModulus_of_ne_two hr2] at hdvd
    have hdvd' : lteModulus r ∣ t ^ (ordCompl[r] f) - 1 := by
      rw [lteModulus_of_ne_two hr2]
      exact (dvd_pow_sub_one_iff_dvd_pow_ordCompl_sub_one hr (by omega)).mp hdvd
    rw [padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one hr ht hf hdvd' (ordCompl_dvd f r),
      div_ordCompl_eq_ordProj r (by omega), padicValNat_ordProj hr]
    have hne' : t ^ (ordCompl[r] f) - 1 ≠ 0 :=
      Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by omega : 1 < t) (ordCompl_pos r (by omega)).ne')
    have hge1 : 1 ≤ padicValNat r (t ^ (ordCompl[r] f) - 1) := by
      rw [lteModulus_of_ne_two hr2] at hdvd'
      rw [padicValNat_def]; exact one_le_multiplicity_of_dvd hne' hdvd'
    omega

/-- Divisibility lower bound for prime $r$, $t \ge 2$, $f \ge 1$ when `lteModulus r ∣ t ^ f - 1`:
`lteModulus r * ordProj[r] f ∣ ordProj[r] (t ^ f - 1)`. -/
theorem lteModulus_mul_ordProj_dvd_ordProj_pow_sub_one {r t f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ f - 1) :
    lteModulus r * ordProj[r] f ∣ ordProj[r] (t ^ f - 1) := by
  rw [← hr.ordProj_lteModulus, ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr,
    ordProj_eq_pow_padicValNat hr, ← pow_add]
  exact pow_dvd_pow r (padicValNat_lteModulus_add_le_padicValNat_pow_sub_one hr ht hf hdvd)

/-- Prime-part lower bound for prime $r$, $t \ge 2$, $f \ge 1$ when `lteModulus r ∣ t ^ f - 1`:
`lteModulus r * ordProj[r] f ≤ ordProj[r] (t ^ f - 1)`. -/
theorem lteModulus_mul_ordProj_le_ordProj_pow_sub_one {r t f : ℕ} (hr : r.Prime)
    (ht : 2 ≤ t) (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ f - 1) :
    lteModulus r * ordProj[r] f ≤ ordProj[r] (t ^ f - 1) :=
  le_of_dvd (ordProj_pos _ r) (lteModulus_mul_ordProj_dvd_ordProj_pow_sub_one hr ht hf hdvd)

/-- Weakened prime-part lower bound for prime $r$, $t \ge 2$, $f \ge 1$ when
`lteModulus r ∣ t ^ f - 1`: `r * ordProj[r] f ≤ ordProj[r] (t ^ f - 1)`. -/
theorem mul_ordProj_le_ordProj_pow_sub_one {r t f : ℕ} (hr : r.Prime) (ht : 2 ≤ t)
    (hf : 1 ≤ f) (hdvd : lteModulus r ∣ t ^ f - 1) :
    r * ordProj[r] f ≤ ordProj[r] (t ^ f - 1) :=
  le_trans (Nat.mul_le_mul_right _ (le_of_dvd hr.lteModulus_pos hr.dvd_lteModulus))
    (lteModulus_mul_ordProj_le_ordProj_pow_sub_one hr ht hf hdvd)

/-- Lifting the Exponent for $t^f + 1$ across all primes: if $r$ is prime, $r \mid t + 1$, and $f$
is odd, then $v_r(t^f + 1) = v_r(t + 1) + v_r(f)$. -/
theorem padicValNat_pow_add_one_of_dvd_add_one {r t f : ℕ} (hr : r.Prime) (hdvd : r ∣ t + 1)
    (hf : Odd f) :
    padicValNat r (t ^ f + 1) = padicValNat r (t + 1) + padicValNat r f := by
  by_cases hr2 : r = 2
  · subst hr2
    have hf0 : padicValNat 2 f = 0 := by
      rw [padicValNat_def, multiplicity_eq_zero_of_not_dvd hf.not_two_dvd_nat]
    rw [padicValNat_two_pow_add_one_of_odd hf, hf0, add_zero]
  · have : Fact r.Prime := ⟨hr⟩
    have hodd : Odd r := hr.odd_of_ne_two hr2
    have hnot_t : ¬ r ∣ t := fun hrt ↦ hr.not_dvd_one (by simpa using Nat.dvd_sub hdvd hrt)
    simp only [padicValNat_def]
    simpa using Nat.multiplicity_pow_add_pow (p := r) hodd hdvd hnot_t hf

/-- Prime-part Lifting the Exponent for $t^f + 1$ across all primes $r$ when $r \mid t + 1$ and $f$
is odd: $(t^f + 1)_r = f_r (t + 1)_r$. -/
theorem ordProj_pow_add_one_of_dvd_add_one {r t f : ℕ} (hr : r.Prime) (hdvd : r ∣ t + 1)
    (hf : Odd f) : ordProj[r] (t ^ f + 1) = ordProj[r] f * ordProj[r] (t + 1) := by
  rw [ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr,
    padicValNat_pow_add_one_of_dvd_add_one hr hdvd hf, add_comm, pow_add]

/-- If $r \ne 2$ is prime, $r \mid t + 1$, and $f$ is even, then $v_r(t^f + 1) = 0$. -/
theorem padicValNat_pow_add_one_eq_zero_of_odd_prime_of_dvd_add_one_of_even {r t f : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hdvd : r ∣ t + 1) (hf : Even f) :
    padicValNat r (t ^ f + 1) = 0 := by
  rw [padicValNat_def]
  refine multiplicity_eq_zero_of_not_dvd fun hr_add ↦ ?_
  have ht_mod : (t : ZMod r) = -1 := by
    have h0 : ((t + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff (t + 1) r).mpr hdvd
    push_cast at h0; exact eq_neg_of_add_eq_zero_left h0
  have hf_mod : ((t ^ f + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_add
  push_cast at hf_mod
  rw [ht_mod, hf.neg_one_pow] at hf_mod
  have hr_dvd_2 : r ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa [one_add_one_eq_two] using hf_mod)
  exact hr2 ((prime_dvd_prime_iff_eq hr prime_two).mp hr_dvd_2)

private lemma one_le_and_two_le_of_odd_prime_dvd_pow_add_one {r t f : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hdvd : r ∣ t ^ f + 1) : 1 ≤ f ∧ 2 ≤ t := by
  have hf : 1 ≤ f := by
    rcases eq_or_ne f 0 with rfl | hf0
    · exact absurd ((prime_dvd_prime_iff_eq hr prime_two).mp (by simpa using hdvd)) hr2
    · omega
  refine ⟨hf, ?_⟩
  rcases t with _ | _ | t
  · exact absurd (by simpa [zero_pow (by omega : f ≠ 0)] using hdvd) hr.not_dvd_one
  · exact absurd ((prime_dvd_prime_iff_eq hr prime_two).mp (by simpa using hdvd)) hr2
  · omega

/-- For an odd prime $r \ne 2$, if $r \mid t^f + 1$, then $v_r(t^f + 1) = v_r(t^{2f} - 1)$. -/
theorem padicValNat_pow_add_one_eq_padicValNat_pow_two_mul_sub_one {r t f : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hdvd : r ∣ t ^ f + 1) :
    padicValNat r (t ^ f + 1) = padicValNat r (t ^ (2 * f) - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨hf, ht⟩ := one_le_and_two_le_of_odd_prime_dvd_pow_add_one hr hr2 hdvd
  have hprod : t ^ (2 * f) - 1 = (t ^ f + 1) * (t ^ f - 1) := by
    rw [mul_comm 2 f, pow_mul]; simpa using Nat.sq_sub_sq (t ^ f) 1
  have hnot_sub : ¬ r ∣ t ^ f - 1 := fun hr_sub ↦ by
    have h2 : r ∣ (t ^ f + 1) - (t ^ f - 1) := Nat.dvd_sub hdvd hr_sub
    have hpos : 1 ≤ t ^ f := Nat.one_le_pow f t (by omega)
    rw [show (t ^ f + 1) - (t ^ f - 1) = 2 by omega] at h2
    exact hr2 ((prime_dvd_prime_iff_eq hr prime_two).mp h2)
  have hsub_ne : t ^ f - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by omega : 1 < t) (by omega : f ≠ 0))
  simp only [padicValNat_def]
  rw [hprod, Nat.multiplicity_mul (by positivity) hsub_ne,
    multiplicity_eq_zero_of_not_dvd hnot_sub, add_zero]

/-- For an odd prime $r \ne 2$, if $r \mid t^f + 1$, then $(t^f + 1)_r = (t^{2f} - 1)_r$. -/
theorem ordProj_pow_add_one_eq_ordProj_pow_two_mul_sub_one {r t f : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hdvd : r ∣ t ^ f + 1) :
    ordProj[r] (t ^ f + 1) = ordProj[r] (t ^ (2 * f) - 1) := by
  rw [ordProj_eq_pow_padicValNat hr, ordProj_eq_pow_padicValNat hr,
    padicValNat_pow_add_one_eq_padicValNat_pow_two_mul_sub_one hr hr2 hdvd]

/-- For an odd prime $r \ne 2$, if $r \mid t^f + 1$, then $r f_r \le (t^f + 1)_r$. -/
theorem mul_ordProj_le_ordProj_pow_add_one_of_odd_prime {r t f : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hdvd : r ∣ t ^ f + 1) :
    r * ordProj[r] f ≤ ordProj[r] (t ^ f + 1) := by
  obtain ⟨hf, ht⟩ := one_le_and_two_le_of_odd_prime_dvd_pow_add_one hr hr2 hdvd
  rw [ordProj_pow_add_one_eq_ordProj_pow_two_mul_sub_one hr hr2 hdvd]
  have hdvd2 : lteModulus r ∣ t ^ (2 * f) - 1 := by
    rw [lteModulus_of_ne_two hr2, mul_comm 2 f, pow_mul, show (t ^ f) ^ 2 - 1 =
      (t ^ f + 1) * (t ^ f - 1) by simpa using Nat.sq_sub_sq (t ^ f) 1]
    exact dvd_mul_of_dvd_left hdvd _
  have hle := lteModulus_mul_ordProj_le_ordProj_pow_sub_one hr ht (by omega : 1 ≤ 2 * f) hdvd2
  have hnot2 : ¬ r ∣ 2 := fun h ↦ hr2 ((prime_dvd_prime_iff_eq hr prime_two).mp h)
  have hp2 : ordProj[r] (2 * f) = ordProj[r] f := by
    rw [ordProj_mul r (by decide) (by omega), ordProj_eq_one_of_not_dvd hnot2, one_mul]
  rwa [lteModulus_of_ne_two hr2, hp2] at hle

/-- Concrete dyadic sharpness at $(t, f) = (3, 2)$: $2 \mid 3 - 1$, yet
$(3^2 - 1)_2 = 8 \ne 4 = 2_2 (3 - 1)_2$. -/
theorem ordProj_two_three_sq_sub_one_ne :
    2 ∣ 3 - 1 ∧ ordProj[2] (3 ^ 2 - 1) = 8 ∧ ordProj[2] 2 * ordProj[2] (3 - 1) = 4 ∧
      ordProj[2] (3 ^ 2 - 1) ≠ ordProj[2] 2 * ordProj[2] (3 - 1) := by
  have h8 : ordProj[2] (3 ^ 2 - 1) = 8 := by
    simpa using ordProj_self_pow (p := 2) (k := 3) prime_two
  have h2 : ordProj[2] 2 = 2 := ordProj_self prime_two
  exact ⟨by decide, h8, by rw [show 3 - 1 = 2 from rfl, h2],
    by rw [h8, show 3 - 1 = 2 from rfl, h2]; decide⟩

/-- Concrete dyadic sharpness at $(t, f) = (3, 1)$: $2 \mid 3^1 - 1$, yet
$(3^1 - 1)_2 = 2 < 4 = \mathrm{lteModulus}(2) \cdot 1_2$. -/
theorem ordProj_two_three_pow_one_sub_one_lt :
    2 ∣ 3 ^ 1 - 1 ∧ ordProj[2] (3 ^ 1 - 1) = 2 ∧ lteModulus 2 * ordProj[2] 1 = 4 ∧
      ordProj[2] (3 ^ 1 - 1) < lteModulus 2 * ordProj[2] 1 := by
  have h2 : ordProj[2] (3 ^ 1 - 1) = 2 := by simpa using ordProj_self prime_two
  have h4 : lteModulus 2 * ordProj[2] 1 = 4 := by simp
  exact ⟨by decide, h2, h4, by omega⟩

/-- Nontrivial dyadic sharpness witness over `ZMod (lteModulus 2)`: at $(t, f) = (3, 2)$,
$2 \mid t - 1$ while $(t : \mathrm{ZMod}\,4) \ne 1$, and
$v_2(3^2 - 1) = 3 \ne 2 = v_2(3 - 1) + v_2(2)$. -/
theorem exists_nontrivial_pow_sub_one_padicValNat_ne_add :
    Nontrivial (ZMod (lteModulus 2)) ∧ ∃ t f : ℕ,
      2 ≤ t ∧ 1 ≤ f ∧ 2 ∣ t - 1 ∧ (t : ZMod (lteModulus 2)) ≠ 1 ∧
        padicValNat 2 (t ^ f - 1) ≠ padicValNat 2 (t - 1) + padicValNat 2 f := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  refine ⟨inferInstance, 3, 2, by decide, by decide, by decide, by decide, ?_⟩
  rw [show 3 ^ 2 - 1 = 2 ^ 3 from rfl, show 3 - 1 = 2 from rfl, padicValNat_def, padicValNat_def,
    Nat.multiplicity_prime_pow 3, Nat.multiplicity_self one_lt_two]
  decide

/-- Nontrivial dyadic sharpness witness for the lower bound $(t^f - 1)_r \ge r_0 f_r$:
at $(t, f) = (3, 1)$, $2 \mid t^f - 1$ while `¬ lteModulus 2 ∣ t ^ f - 1`, and
$(3^1 - 1)_2 < \mathrm{lteModulus}(2) \cdot 1_2$. -/
theorem exists_nontrivial_ordProj_pow_sub_one_lt_lteModulus_mul_ordProj :
    Nontrivial (ZMod (lteModulus 2)) ∧ ∃ t f : ℕ,
      2 ≤ t ∧ 1 ≤ f ∧ 2 ∣ t ^ f - 1 ∧ ¬ lteModulus 2 ∣ t ^ f - 1 ∧
        ordProj[2] (t ^ f - 1) < lteModulus 2 * ordProj[2] f := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  obtain ⟨hdvd, _, _, hlt⟩ := ordProj_two_three_pow_one_sub_one_lt
  exact ⟨inferInstance, 3, 1, by decide, by decide, hdvd, by decide, hlt⟩

/-- Nontrivial positive witness over `ZMod (lteModulus 2)`: at $(t, f) = (5, 2)$,
$(t : \mathrm{ZMod}\,4) = 1$ with $v_2(f) > 0$, and $v_2(5^2 - 1) = v_2(5 - 1) + v_2(2)$. -/
theorem exists_nontrivial_lteModulus_two_padicValNat_eq_add :
    Nontrivial (ZMod (lteModulus 2)) ∧ ∃ t f : ℕ,
      2 ≤ t ∧ 1 ≤ f ∧ (t : ZMod (lteModulus 2)) = 1 ∧ 0 < padicValNat 2 f ∧
        padicValNat 2 (t ^ f - 1) = padicValNat 2 (t - 1) + padicValNat 2 f := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  exact ⟨inferInstance, 5, 2, by decide, by decide, by decide,
    by rw [padicValNat_def, Nat.multiplicity_self one_lt_two]; decide,
    padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one prime_two (by decide) (by decide) (by decide)⟩
end LiftingTheExponentPrimePart

end Nat

end
