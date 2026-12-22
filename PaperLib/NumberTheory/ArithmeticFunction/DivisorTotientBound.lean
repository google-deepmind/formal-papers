module

public import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalDivisorMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# The Divisor–Totient Product Bound and Power-GCD Sum Bounds

This module establishes the sharp Hardy--Wright divisor--totient product inequality
$\sigma_1(n)\,\varphi(n) \le n^2$ for all $n \in \mathbb{N}$ (Hardy--Wright Theorem 329 with
exact constant $1$), deduces the pointwise upper bound $\sigma_{-1}(n) \le n / \varphi(n)$ for
$n \neq 0$, and proves exact divisor-sum identities and sharp upper bounds for power-GCD sums
$\sum_{r=1}^{q} \gcd(r, q)^m$ arising in metric Diophantine approximation.

## Main declarations

* `ArithmeticFunction.sigma_one_prime_pow`: exact geometric-sum identity
  $(p - 1)\,\sigma_1(p^k) = p^{k+1} - 1$ for every prime $p$ and $k \in \mathbb{N}$.
* `ArithmeticFunction.sigma_one_mul_totient_prime_pow_le`: prime-power case
  $\sigma_1(p^k)\,\varphi(p^k) \le (p^k)^2$.
* `ArithmeticFunction.sigma_one_mul_totient_le_sq`: the global divisor--totient product bound
  $\sigma_1(n)\,\varphi(n) \le n^2$ for all $n \in \mathbb{N}$.
* `Nat.reciprocalDivisorSum_le_div_totient`: pointwise bound
  $\sigma_{-1}(n) \le n / \varphi(n)$ for every $n \neq 0$.
* `Nat.sum_Icc_gcd_pow_eq_sum_divisors`, `Nat.sum_Icc_gcd_pow_eq_sum_divisors_real`: exact
  divisor-sum identity $\sum_{r=1}^{q} \gcd(r, q)^m = \sum_{d \mid q} d^m \varphi(q / d)$ for
  $q \ge 1$ (over `ℕ` and `ℝ`).
* `Nat.sum_Icc_gcd_sq_le_mul_sigma`: quadratic GCD sum bound
  $\sum_{r=1}^{q} \gcd(r, q)^2 \le q\,\sigma_1(q)$.
* `Nat.sum_Icc_gcd_sq_le`: sharp quadratic GCD sum bound
  $\sum_{r=1}^{q} \gcd(r, q)^2 \le q^3 / \varphi(q)$ for $q \ge 1$.
* `Nat.sum_Icc_gcd_pow_le_zeta_two_mul`, `Nat.sum_Icc_gcd_pow_le_two_mul`: higher-power GCD sum
  bounds $\sum_{r=1}^{q} \gcd(r, q)^m \le (\pi^2 / 6)\,q^m$ and $\le 2\,q^m$ for $q \ge 1$ and
  $m \ge 3$.
* `ArithmeticFunction.sigma_one_mul_totient_six`, `Nat.sum_Icc_gcd_sq_four`,
  `Nat.sum_Icc_gcd_cube_four`: concrete non-vacuity and strictness witnesses.

## References

* Demi Allen, Felipe A. Ramírez, *Independence inheritance and Diophantine approximation for
  systems of linear forms*, arXiv:2109.03929 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### The Divisor–Totient Product Bound -/

namespace ArithmeticFunction

section DivisorTotient

/-- Exact geometric-sum identity for `sigma 1` at a prime power:
`(p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1` for every prime `p` and `k : ℕ`. -/
theorem sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hp.pos
    have hpow2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow (k + 2) p hp.pos
    zify [hp1, hpow, hpow2]
    ring

/-- Prime-power case of the divisor--totient product bound:
`sigma 1 (p ^ k) * (p ^ k).totient ≤ (p ^ k) ^ 2` for every prime `p` and `k : ℕ`. -/
theorem sigma_one_mul_totient_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ k) * (p ^ k).totient ≤ (p ^ k) ^ 2 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.totient_prime_pow_succ hp m]
    calc sigma 1 (p ^ (m + 1)) * (p ^ m * (p - 1))
        = p ^ m * ((p - 1) * sigma 1 (p ^ (m + 1))) := by ring
      _ = p ^ m * (p ^ (m + 2) - 1) := by rw [sigma_one_prime_pow hp (m + 1)]
      _ ≤ p ^ m * p ^ (m + 2) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (p ^ (m + 1)) ^ 2 := by ring

/-- Exact Hardy--Wright divisor--totient product bound:
`sigma 1 n * n.totient ≤ n ^ 2` for all `n : ℕ`. -/
theorem sigma_one_mul_totient_le_sq (n : ℕ) :
    sigma 1 n * n.totient ≤ n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ => exact sigma_one_mul_totient_prime_pow_le hp k
  | zero => simp
  | one => simp
  | coprime a b _ _ hcop ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]
    calc (sigma 1 a * sigma 1 b) * (a.totient * b.totient)
        = (sigma 1 a * a.totient) * (sigma 1 b * b.totient) := by ring
      _ ≤ a ^ 2 * b ^ 2 := Nat.mul_le_mul ha hb
      _ = (a * b) ^ 2 := by ring

end DivisorTotient

section Witnesses

/-- Concrete witness at `n = 6` showing strictness of `sigma_one_mul_totient_le_sq`:
`sigma 1 6 * Nat.totient 6 = 24` and `24 < 6 ^ 2`. -/
theorem sigma_one_mul_totient_six :
    sigma 1 6 * Nat.totient 6 = 24 ∧ 24 < 6 ^ 2 := by
  have hsig : sigma 1 6 = 12 := by decide
  have htot : Nat.totient 6 = 2 := by decide
  rw [hsig, htot]
  norm_num

end Witnesses

end ArithmeticFunction

/-! ### Reciprocal Divisor Sum and Power-GCD Sum Bounds -/

namespace Nat

section ReciprocalBound

/-- Pointwise upper bound on the reciprocal divisor sum in terms of Euler's totient:
for every `n ≠ 0`, `reciprocalDivisorSum n ≤ (n : ℝ) / (n.totient : ℝ)`. -/
theorem reciprocalDivisorSum_le_div_totient {n : ℕ} (hn : n ≠ 0) :
    reciprocalDivisorSum n ≤ (n : ℝ) / (n.totient : ℝ) := by
  rw [reciprocalDivisorSum_eq_sigma_div hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
  rw [div_le_div_iff₀ hn_pos htot_pos]
  exact_mod_cast (by
    simpa [sq] using ArithmeticFunction.sigma_one_mul_totient_le_sq n :
      ArithmeticFunction.sigma 1 n * n.totient ≤ n * n)

end ReciprocalBound

section GcdPowerSums

private lemma sum_Icc_gcd_pow_eq_sum_range (q m : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q) ^ m = ∑ r ∈ Finset.range q, (Nat.gcd q r) ^ m := by
  have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hIcc, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hhead : (Nat.gcd q q) ^ m = (Nat.gcd q 0) ^ m := by simp
  have htail : ∑ r ∈ Finset.Ico 1 q, (Nat.gcd r q) ^ m =
      ∑ r ∈ Finset.Ico 1 q, (Nat.gcd q r) ^ m :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Nat.gcd_comm]
  rw [hhead, htail]

/-- Exact divisor-sum identity for power-GCD sums over `Finset.Icc 1 q`:
for `1 ≤ q` and `m : ℕ`,
`∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q) ^ m = ∑ d ∈ q.divisors, d ^ m * (q / d).totient`. -/
theorem sum_Icc_gcd_pow_eq_sum_divisors (q m : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q) ^ m = ∑ d ∈ q.divisors, d ^ m * (q / d).totient := by
  have hq0 : q ≠ 0 := by omega
  rw [sum_Icc_gcd_pow_eq_sum_range q m hq]
  have hmaps : ∀ r ∈ Finset.range q, q.gcd r ∈ q.divisors := fun r _ ↦
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q r, hq0⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hfiber : ∑ r ∈ (Finset.range q).filter (fun r ↦ q.gcd r = d), (q.gcd r) ^ m =
      ((Finset.range q).filter (fun r ↦ q.gcd r = d)).card * d ^ m := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  rw [hfiber, ← Nat.totient_div_of_dvd hdvd, mul_comm]

/-- Real-cast version of `Nat.sum_Icc_gcd_pow_eq_sum_divisors`: for `1 ≤ q` and `m : ℕ`,
`∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m` equals
`∑ d ∈ q.divisors, (d : ℝ) ^ m * ((q / d).totient : ℝ)`. -/
theorem sum_Icc_gcd_pow_eq_sum_divisors_real (q m : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m =
      ∑ d ∈ q.divisors, (d : ℝ) ^ m * ((q / d).totient : ℝ) := by
  exact_mod_cast sum_Icc_gcd_pow_eq_sum_divisors q m hq

/-- Natural-number quadratic GCD sum bound by `q * ArithmeticFunction.sigma 1 q`:
`∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q) ^ 2 ≤ q * ArithmeticFunction.sigma 1 q`. -/
theorem sum_Icc_gcd_sq_le_mul_sigma (q : ℕ) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q) ^ 2 ≤ q * ArithmeticFunction.sigma 1 q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
  rw [sum_Icc_gcd_pow_eq_sum_divisors q 2 hq, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  calc d ^ 2 * (q / d).totient
      ≤ d ^ 2 * (q / d) := Nat.mul_le_mul_left _ (Nat.totient_le (q / d))
    _ = d * (d * (q / d)) := by ring
    _ = d * q := by rw [Nat.mul_div_cancel' hdvd]
    _ = q * d := by ring

/-- Sharp quadratic GCD sum bound: for every `1 ≤ q`,
`∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 / (q.totient : ℝ)`. -/
theorem sum_Icc_gcd_sq_le (q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 / (q.totient : ℝ) := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [le_div_iff₀ htot_pos]
  have hnat : (∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q) ^ 2) * q.totient ≤ q ^ 3 := by
    calc (∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q) ^ 2) * q.totient
        ≤ (q * ArithmeticFunction.sigma 1 q) * q.totient :=
          Nat.mul_le_mul_right _ (sum_Icc_gcd_sq_le_mul_sigma q)
      _ = q * (ArithmeticFunction.sigma 1 q * q.totient) := by ring
      _ ≤ q * q ^ 2 := Nat.mul_le_mul_left _ (ArithmeticFunction.sigma_one_mul_totient_le_sq q)
      _ = q ^ 3 := by ring
  exact_mod_cast hnat

private lemma sum_Icc_gcd_pow_le_mul_sum_divisors_inv_sq {q m : ℕ} (hq : 1 ≤ q) (hm : 3 ≤ m) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m ≤
      (q : ℝ) ^ m * ∑ e ∈ q.divisors, (1 : ℝ) / (e : ℝ) ^ 2 := by
  have hq0 : q ≠ 0 := by omega
  have hnat_swap : ∑ d ∈ q.divisors, d ^ m * (q / d).totient =
      ∑ e ∈ q.divisors, (q / e) ^ m * e.totient := by
    rw [← Nat.sum_div_divisors q (fun e ↦ (q / e) ^ m * e.totient)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    rw [Nat.div_div_self hd_dvd hq0]
  have hreal_eq : ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m =
      ∑ e ∈ q.divisors, ((q / e : ℕ) : ℝ) ^ m * (e.totient : ℝ) := by
    rw [sum_Icc_gcd_pow_eq_sum_divisors_real q m hq]
    exact_mod_cast hnat_swap
  rw [hreal_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
  have he_real_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  have he_ge_one : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
  have hcast_div : ((q / e : ℕ) : ℝ) = (q : ℝ) / (e : ℝ) :=
    Nat.cast_div he_dvd he_real_pos.ne'
  have htot_le : (e.totient : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.totient_le e
  have hm1 : m = (m - 1) + 1 := by omega
  have hpow_le : (e : ℝ) ^ 2 ≤ (e : ℝ) ^ (m - 1) :=
    pow_le_pow_right₀ he_ge_one (by omega)
  have hdiv_pow : ((q : ℝ) / (e : ℝ)) ^ m * (e : ℝ) = (q : ℝ) ^ m / (e : ℝ) ^ (m - 1) := by
    rw [div_pow, eq_div_iff (pow_ne_zero _ he_real_pos.ne')]
    calc (q : ℝ) ^ m / (e : ℝ) ^ m * (e : ℝ) * (e : ℝ) ^ (m - 1)
        = (q : ℝ) ^ m / (e : ℝ) ^ m * ((e : ℝ) ^ (m - 1) * (e : ℝ)) := by ring
      _ = (q : ℝ) ^ m / (e : ℝ) ^ m * (e : ℝ) ^ ((m - 1) + 1) := by rw [← pow_succ]
      _ = (q : ℝ) ^ m / (e : ℝ) ^ m * (e : ℝ) ^ m := by rw [← hm1]
      _ = (q : ℝ) ^ m := div_mul_cancel₀ _ (pow_ne_zero _ he_real_pos.ne')
  calc ((q / e : ℕ) : ℝ) ^ m * (e.totient : ℝ)
      ≤ ((q / e : ℕ) : ℝ) ^ m * (e : ℝ) :=
        mul_le_mul_of_nonneg_left htot_le (by positivity)
    _ = ((q : ℝ) / (e : ℝ)) ^ m * (e : ℝ) := by rw [hcast_div]
    _ = (q : ℝ) ^ m / (e : ℝ) ^ (m - 1) := hdiv_pow
    _ ≤ (q : ℝ) ^ m / (e : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = (q : ℝ) ^ m * ((1 : ℝ) / (e : ℝ) ^ 2) := by ring

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ n _ =>
    have hbound : ∀ k : ℕ, 1 ≤ k →
        ∑ e ∈ Finset.Icc 1 k, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 2 - 1 / (k : ℝ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_ne m 0 with rfl | hm0
        · norm_num
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have ih_m := ihm hm1
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hm_pos.ne', hm1_pos.ne']; ring
          rw [hdiff]
          gcongr
          linarith
        linarith
    have hn1 := hbound (n + 1) (by omega)
    have hnonneg : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Sharp zeta-two power-GCD sum bound: for `1 ≤ q` and `3 ≤ m`,
`∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m ≤ (Real.pi ^ 2 / 6) * (q : ℝ) ^ m`. -/
theorem sum_Icc_gcd_pow_le_zeta_two_mul {q m : ℕ} (hq : 1 ≤ q) (hm : 3 ≤ m) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m ≤ (Real.pi ^ 2 / 6) * (q : ℝ) ^ m := by
  have hsum : ∑ e ∈ q.divisors, (1 : ℝ) / (e : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    calc ∑ e ∈ q.divisors, (1 : ℝ) / (e : ℝ) ^ 2
        ≤ ∑' e : ℕ, (1 : ℝ) / (e : ℝ) ^ 2 :=
          hasSum_zeta_two.summable.sum_le_tsum q.divisors fun _ _ ↦ by positivity
      _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  calc ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m
      ≤ (q : ℝ) ^ m * ∑ e ∈ q.divisors, (1 : ℝ) / (e : ℝ) ^ 2 :=
        sum_Icc_gcd_pow_le_mul_sum_divisors_inv_sq hq hm
    _ ≤ (q : ℝ) ^ m * (Real.pi ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (Real.pi ^ 2 / 6) * (q : ℝ) ^ m := by ring

/-- Elementary factor-two power-GCD sum bound: for `1 ≤ q` and `3 ≤ m`,
`∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m ≤ 2 * (q : ℝ) ^ m`. -/
theorem sum_Icc_gcd_pow_le_two_mul {q m : ℕ} (hq : 1 ≤ q) (hm : 3 ≤ m) :
    ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m ≤ 2 * (q : ℝ) ^ m := by
  have hq0 : q ≠ 0 := by omega
  have hsub : q.divisors ⊆ Finset.Icc 1 q := fun e he ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, Nat.divisor_le he⟩
  have hsum : ∑ e ∈ q.divisors, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Icc_inv_sq_le_two q)
  calc ∑ r ∈ Finset.Icc 1 q, (Nat.gcd r q : ℝ) ^ m
      ≤ (q : ℝ) ^ m * ∑ e ∈ q.divisors, (1 : ℝ) / (e : ℝ) ^ 2 :=
        sum_Icc_gcd_pow_le_mul_sum_divisors_inv_sq hq hm
    _ ≤ (q : ℝ) ^ m * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (q : ℝ) ^ m := by ring

end GcdPowerSums

section Witnesses

/-- Concrete witness at `q = 4` evaluating the quadratic GCD sum and showing strictness of
`Nat.sum_Icc_gcd_sq_le`: `∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 2 = 22 < 64 / φ(4) = 32`. -/
theorem sum_Icc_gcd_sq_four :
    ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 2 = 22 ∧
      ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 2 < (4 : ℝ) ^ 3 / ((4 : ℕ).totient : ℝ) := by
  have hsum_nat : ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4) ^ 2 = 22 := by decide
  have hsum_real : ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 2 = 22 := by exact_mod_cast hsum_nat
  have htot : (4 : ℕ).totient = 2 := by decide
  refine ⟨hsum_real, ?_⟩
  rw [hsum_real, htot]
  norm_num

/-- Concrete witness at `q = 4, m = 3` evaluating the cubic GCD sum and showing strictness of
`Nat.sum_Icc_gcd_pow_le_zeta_two_mul`:
`∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 3 = 74 < (π ^ 2 / 6) * 4 ^ 3`. -/
theorem sum_Icc_gcd_cube_four :
    ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 3 = 74 ∧
      ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 3 < (Real.pi ^ 2 / 6) * (4 : ℝ) ^ 3 := by
  have hsum_nat : ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4) ^ 3 = 74 := by decide
  have hsum_real : ∑ r ∈ Finset.Icc 1 4, (Nat.gcd r 4 : ℝ) ^ 3 = 74 := by exact_mod_cast hsum_nat
  refine ⟨hsum_real, ?_⟩
  rw [hsum_real]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

end Witnesses

end Nat
