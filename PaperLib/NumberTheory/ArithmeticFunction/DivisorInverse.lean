module

public import PaperLib.NumberTheory.ArithmeticFunction.BellSeries
public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic

/-!
# Dirichlet Inverse of $\sigma_k$, Cube-Free Factorizations, and Lambert Series

This module develops four reusable components in multiplicative number theory and formal power
series:

1. **Dirichlet inverse of the divisor power sum $\sigma_k$**: defines
   `ArithmeticFunction.sigmaInverse` ($\sigma_k^{-1} \in \mathcal{A}(\mathbb{Z})$), proves its
   convolution identities $\sigma_k^{-1} = \mu * (\mu \cdot_{\mathrm{pt}} \mathrm{pow}_k)$ and
   $\zeta * \sigma_k^{-1} = \mu \cdot_{\mathrm{pt}} \mathrm{pow}_k$, deduces the divisor sum
   $\sum_{d \mid n} \sigma_k^{-1}(d) = \mu(n)\,n^k$, establishes multiplicativity and the factored
   Bell series $B_p(\sigma_k^{-1})(X) = (1 - X)(1 - p^k X)$, derives exact prime-power formulas
   ($\sigma_k^{-1}(p) = -(p^k + 1)$, $\sigma_k^{-1}(p^2) = p^k$, $\sigma_k^{-1}(p^r) = 0$ for
   $r \ge 3$), shows vanishing on cube-divisible integers, and evaluates $\sigma_k^{-1}$ on
   squarefree integers and $ab^2$ decompositions.
2. **Jordan totient product and decomposition formulas**: establishes the prime-factor product
   $J_k(n) = \prod_{p \in \mathcal{P}(n)} p^{k(v_p(n) - 1)}(p^k - 1)$ in $\mathbb{Z}$ and closed
   forms on squarefree integers and $ab^2$ products (supplementing the characteristic-zero field
   Euler product `ArithmeticFunction.jordanTotient_eq_prod` from `TauCeti`).
3. **Cube-free numbers and canonical $a b^2$ decompositions**: defines `Nat.Cubefree` with a
   decidable predicate, prime-factorization characterization, concrete witnesses ($18 = 2 \cdot 9$
   cubefree non-squarefree, $8$ non-cubefree), the prime-exponent trichotomy
   `Nat.primeExponent_trichotomy`, and unique squarefree-times-square factorization
   `Nat.existsUnique_squarefree_mul_sq_of_cubefree` and
   `Nat.existsUnique_squarefree_mul_sq_of_cubefree_not_squarefree`.
4. **Formal Lambert series identities**: proves coefficientwise geometric expansion
   `PowerSeries.hasSum_lambertTerm_pow` in `PowerSeries.WithPiTopology` together with the formal
   Lambert series identities `PowerSeries.lambertSeries_moebius`,
   `PowerSeries.lambertSeries_jordanTotient`, and `PowerSeries.lambertSeries_sigmaInverse`.

## Main declarations

* `ArithmeticFunction.sigmaInverse`, `ArithmeticFunction.sigmaInverse_def`,
  `ArithmeticFunction.sigmaInverse_one`, `ArithmeticFunction.sigma_mul_sigmaInverse`,
  `ArithmeticFunction.sigmaInverse_mul_sigma`, `ArithmeticFunction.sigmaInverse_eq_ringInverse`:
  Dirichlet inverse of $\sigma_k$ and unit relations.
* `ArithmeticFunction.sigmaInverse_eq_moebius_mul_moebius_pmul_pow`,
  `ArithmeticFunction.zeta_mul_sigmaInverse`, `ArithmeticFunction.sum_divisors_sigmaInverse`,
  `ArithmeticFunction.sigmaInverse_apply_of_one_lt`,
  `ArithmeticFunction.sigmaInverse_apply_eq_sum_divisors`,
  `ArithmeticFunction.sigmaInverse_apply_eq_sum_divisors'`,
  `ArithmeticFunction.isMultiplicative_sigmaInverse`: Möbius factorization, divisor sums, and
  multiplicativity of $\sigma_k^{-1}$.
* `ArithmeticFunction.bellSeries_sigmaInverse`,
  `ArithmeticFunction.sum_range_sigmaInverse_prime_pow`,
  `ArithmeticFunction.sigmaInverse_apply_prime_pow_succ`,
  `ArithmeticFunction.sigmaInverse_apply_prime`,
  `ArithmeticFunction.sigmaInverse_apply_prime_sq`,
  `ArithmeticFunction.sigmaInverse_apply_prime_pow_of_three_le`,
  `ArithmeticFunction.sigmaInverse_apply_prime_pow`,
  `ArithmeticFunction.sigmaInverse_eq_zero_of_prime_cube_dvd`,
  `ArithmeticFunction.sigma_apply_of_squarefree`,
  `ArithmeticFunction.sigmaInverse_apply_of_squarefree`,
  `ArithmeticFunction.sigmaInverse_apply_of_squarefree_eq_prod`,
  `ArithmeticFunction.sigmaInverse_apply_of_squarefree_mul_sq`: Bell series, prime-power closed
  forms, cube-divisible vanishing, and squarefree / $ab^2$ evaluations.
* `ArithmeticFunction.jordanTotient_eq_prod_primeFactors`,
  `ArithmeticFunction.jordanTotient_apply_of_squarefree`,
  `ArithmeticFunction.jordanTotient_apply_of_squarefree_mul_sq`: product and $ab^2$ formulas for
  Jordan's totient $J_k$.
* `Nat.Cubefree`, `Nat.cubefree_def`, `Nat.cubefree_iff`, `Nat.Cubefree.ne_zero`,
  `Nat.cubefree_iff_factorization_le_two`, `Nat.instDecidablePredCubefree`,
  `Squarefree.cubefree`, `Nat.not_cubefree_zero`, `Nat.cubefree_one`, `Nat.Prime.cubefree`,
  `Nat.cubefree_two_mul_nine`, `Nat.not_cubefree_eight`, `Nat.exists_cubefree_not_squarefree`,
  `Nat.exists_not_cubefree`, `Nat.primeExponent_trichotomy`,
  `Nat.existsUnique_squarefree_mul_sq_of_cubefree`,
  `Nat.existsUnique_squarefree_mul_sq_of_cubefree_not_squarefree`: cube-free integers,
  prime-exponent trichotomy, and unique $n = ab^2$ factorization.
* `PowerSeries.hasSum_lambertTerm_pow`, `PowerSeries.lambertSeries_moebius`,
  `PowerSeries.lambertSeries_jordanTotient`, `PowerSeries.lambertSeries_sigmaInverse`: geometric
  expansion of Lambert terms and classical Lambert series identities.

## References

* Zhichen Liu, *Prime-Detecting Identities from Dirichlet Inversion*, arXiv:2609.33278 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ArithmeticFunction

open scoped zeta Moebius sigma omega

/-! ### Dirichlet inverse of `σ k` -/

section SigmaInverse

/-- The Dirichlet inverse of the divisor power sum `σ k` in `ArithmeticFunction ℤ`. -/
def sigmaInverse (k : ℕ) : ArithmeticFunction ℤ :=
  dirichletInverse (σ k : ArithmeticFunction ℤ) ⟨1, by simp, by simp⟩

/-- Definitional unfolding of `ArithmeticFunction.sigmaInverse`. -/
theorem sigmaInverse_def (k : ℕ) :
    sigmaInverse k = dirichletInverse (σ k : ArithmeticFunction ℤ) ⟨1, by simp, by simp⟩ :=
  rfl

/-- At `n = 1`, `sigmaInverse k 1 = 1` for every `k : ℕ`. -/
@[simp, grind =]
theorem sigmaInverse_one (k : ℕ) : sigmaInverse k 1 = 1 := by
  rw [sigmaInverse_def, dirichletInverse, coe_mk, dirichletInverseFun_apply_one]
  rfl

/-- Right-inverse relation `(σ k : ArithmeticFunction ℤ) * sigmaInverse k = 1`. -/
theorem sigma_mul_sigmaInverse (k : ℕ) :
    (σ k : ArithmeticFunction ℤ) * sigmaInverse k = 1 := by
  rw [sigmaInverse_def]
  exact self_mul_dirichletInverse (σ k : ArithmeticFunction ℤ) ⟨1, by simp, by simp⟩

/-- Left-inverse relation `sigmaInverse k * (σ k : ArithmeticFunction ℤ) = 1`. -/
theorem sigmaInverse_mul_sigma (k : ℕ) :
    sigmaInverse k * (σ k : ArithmeticFunction ℤ) = 1 := by
  rw [mul_comm, sigma_mul_sigmaInverse]

/-- Over any ring `R`, `(σ k : ArithmeticFunction R) * (sigmaInverse k : ArithmeticFunction R) = 1`.
-/
theorem coe_sigma_mul_coe_sigmaInverse {R : Type*} [Ring R] (k : ℕ) :
    (σ k : ArithmeticFunction R) * (sigmaInverse k : ArithmeticFunction R) = 1 := by
  rw [← coe_coe, ← intCoe_mul, sigma_mul_sigmaInverse, intCoe_one]

/-- Over any ring `R`, `(sigmaInverse k : ArithmeticFunction R) * (σ k : ArithmeticFunction R) = 1`.
-/
theorem coe_sigmaInverse_mul_coe_sigma {R : Type*} [Ring R] (k : ℕ) :
    (sigmaInverse k : ArithmeticFunction R) * (σ k : ArithmeticFunction R) = 1 := by
  rw [← coe_coe, ← intCoe_mul, sigmaInverse_mul_sigma, intCoe_one]

/-- `sigmaInverse k` coincides with `Ring.inverse (σ k : ArithmeticFunction ℤ)`. -/
theorem sigmaInverse_eq_ringInverse (k : ℕ) :
    sigmaInverse k = Ring.inverse (σ k : ArithmeticFunction ℤ) := by
  have hunit : IsUnit (σ k : ArithmeticFunction ℤ) :=
    isUnit_iff_isUnit_apply_one.mpr (by simp)
  exact ((Ring.eq_mul_inverse_iff_mul_eq (sigmaInverse k) 1
    (σ k : ArithmeticFunction ℤ) hunit).mpr (sigmaInverse_mul_sigma k)).trans (one_mul _)

/-- Convolution factorization `sigmaInverse k = μ * (μ.pmul (ArithmeticFunction.pow k))` in
`ArithmeticFunction ℤ`. -/
theorem sigmaInverse_eq_moebius_mul_moebius_pmul_pow (k : ℕ) :
    sigmaInverse k = μ * (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
  have hpow : (ArithmeticFunction.pow k : ArithmeticFunction ℤ).IsCompletelyMultiplicative :=
    (isCompletelyMultiplicative_pow k).natCast
  have hσ : (σ k : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
    rw [← natCoe_mul, zeta_mul_pow_eq_sigma]
  have hinv : (σ k : ArithmeticFunction ℤ) *
      (μ * (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ)) = 1 := by
    have hpow_inv := hpow.mul_moebius_pmul
    rw [intCoe_int] at hpow_inv
    rw [hσ, mul_mul_mul_comm, coe_zeta_mul_moebius, hpow_inv, mul_one]
  calc
    sigmaInverse k
      = sigmaInverse k * ((σ k : ArithmeticFunction ℤ) *
          (μ * (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ))) := by
          rw [hinv, mul_one]
    _ = (sigmaInverse k * (σ k : ArithmeticFunction ℤ)) *
          (μ * (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ)) :=
          (mul_assoc _ _ _).symm
    _ = μ * (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
          rw [sigmaInverse_mul_sigma, one_mul]

/-- Convolving `ζ` with `sigmaInverse k` yields `(μ).pmul (ArithmeticFunction.pow k)` in
`ArithmeticFunction ℤ`. -/
theorem zeta_mul_sigmaInverse (k : ℕ) :
    (ζ : ArithmeticFunction ℤ) * sigmaInverse k =
      (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
  rw [sigmaInverse_eq_moebius_mul_moebius_pmul_pow, ← mul_assoc, coe_zeta_mul_moebius, one_mul]

/-- Divisor-sum identity for `sigmaInverse`:
`∑ d ∈ n.divisors, sigmaInverse k d = μ n * (n : ℤ) ^ k` for all `k, n : ℕ`. -/
theorem sum_divisors_sigmaInverse (k n : ℕ) :
    ∑ d ∈ n.divisors, sigmaInverse k d = μ n * (n : ℤ) ^ k := by
  rw [← coe_zeta_mul_apply, zeta_mul_sigmaInverse, pmul_apply, natCoe_apply, pow_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- Recursive proper-divisor formula for `sigmaInverse k n` when `1 < n`. -/
theorem sigmaInverse_apply_of_one_lt {k n : ℕ} (hn : 1 < n) :
    sigmaInverse k n = - ∑ d ∈ n.properDivisors, (σ k (n / d) : ℤ) * sigmaInverse k d := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [sigmaInverse_def]
  change dirichletInverseFun (σ k : ArithmeticFunction ℤ) ⟨1, by simp, by simp⟩ n = _
  rw [dirichletInverseFun_apply_ne _ ⟨1, by simp, by simp⟩ hn0 hn1]
  change -1 * ∑ d ∈ n.properDivisors,
      (σ k : ArithmeticFunction ℤ) (n / d) *
        dirichletInverseFun (σ k : ArithmeticFunction ℤ) ⟨1, by simp, by simp⟩ d = _
  rw [neg_mul, one_mul]
  rfl

/-- Divisor-sum formula `sigmaInverse k n = ∑ d ∈ n.divisors, μ (n / d) * μ d * (d : ℤ) ^ k`. -/
theorem sigmaInverse_apply_eq_sum_divisors (k n : ℕ) :
    sigmaInverse k n = ∑ d ∈ n.divisors, μ (n / d) * μ d * (d : ℤ) ^ k := by
  rw [sigmaInverse_eq_moebius_mul_moebius_pmul_pow, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' fun x y ↦
      μ x * ((μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ) y)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [pmul_apply, natCoe_apply, pow_apply, ite_eq_right (fun h ↦ hd0 h.2), Nat.cast_pow,
    mul_assoc]

/-- Swapped divisor-sum formula
`sigmaInverse k n = ∑ d ∈ n.divisors, μ d * μ (n / d) * ((n / d : ℕ) : ℤ) ^ k`. -/
theorem sigmaInverse_apply_eq_sum_divisors' (k n : ℕ) :
    sigmaInverse k n = ∑ d ∈ n.divisors, μ d * μ (n / d) * ((n / d : ℕ) : ℤ) ^ k := by
  rw [sigmaInverse_apply_eq_sum_divisors, ← Nat.sum_div_divisors]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hnd : n / (n / d) = d := Nat.div_div_self hd_dvd hn0
  rw [hnd]

/-- `sigmaInverse k` is a multiplicative arithmetic function for every `k : ℕ`. -/
@[arith_mult]
theorem isMultiplicative_sigmaInverse (k : ℕ) : (sigmaInverse k).IsMultiplicative := by
  rw [sigmaInverse_eq_moebius_mul_moebius_pmul_pow]
  exact isMultiplicative_moebius.mul (isMultiplicative_moebius.pmul isMultiplicative_pow.natCast)

/-- Closed rational form for the Bell series of `sigmaInverse k` at any prime `p` over a
commutative ring `R`: `bellSeries p (sigmaInverse k) = (1 - X) * (1 - C (p ^ k) * X)`. -/
theorem bellSeries_sigmaInverse {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bellSeries p (sigmaInverse k : ArithmeticFunction R) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) := by
  have hprod : bellSeries p (σ k : ArithmeticFunction R) *
      bellSeries p (sigmaInverse k : ArithmeticFunction R) = 1 := by
    rw [← bellSeries_mul hp, coe_sigma_mul_coe_sigmaInverse, bellSeries_one hp]
  calc
    bellSeries p (sigmaInverse k : ArithmeticFunction R)
      = ((1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) *
          bellSeries p (σ k : ArithmeticFunction R)) *
          bellSeries p (sigmaInverse k : ArithmeticFunction R) := by
          rw [one_sub_X_mul_one_sub_C_pow_mul_X_mul_bellSeries_sigma hp k, one_mul]
    _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X)) *
          (bellSeries p (σ k : ArithmeticFunction R) *
            bellSeries p (sigmaInverse k : ArithmeticFunction R)) := mul_assoc _ _ _
    _ = (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) := by
          rw [hprod, mul_one]

/-- Partial sum of `sigmaInverse k` along powers of a prime `p`:
`∑ i ∈ Finset.range (r + 1), sigmaInverse k (p ^ i) = μ (p ^ r) * (p ^ r : ℤ) ^ k`. -/
theorem sum_range_sigmaInverse_prime_pow {k p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), sigmaInverse k (p ^ i) = μ (p ^ r) * (p ^ r : ℤ) ^ k := by
  rw [← Nat.sum_divisors_prime_pow hp, sum_divisors_sigmaInverse, Nat.cast_pow]

/-- Telescoping prime-power successor formula for `sigmaInverse k`. -/
theorem sigmaInverse_apply_prime_pow_succ {k p : ℕ} (hp : p.Prime) (r : ℕ) :
    sigmaInverse k (p ^ (r + 1)) =
      μ (p ^ (r + 1)) * (p ^ (r + 1) : ℤ) ^ k - μ (p ^ r) * (p ^ r : ℤ) ^ k := by
  have h1 := sum_range_sigmaInverse_prime_pow (k := k) hp (r + 1)
  have h0 := sum_range_sigmaInverse_prime_pow (k := k) hp r
  rw [Finset.sum_range_succ, h0] at h1
  exact eq_sub_of_add_eq' h1

/-- Evaluation of `sigmaInverse k` at a prime `p`: `sigmaInverse k p = -((p : ℤ) ^ k + 1)`. -/
theorem sigmaInverse_apply_prime {k p : ℕ} (hp : p.Prime) :
    sigmaInverse k p = -((p : ℤ) ^ k + 1) := by
  have h := sigmaInverse_apply_prime_pow_succ (k := k) hp 0
  rw [zero_add, _root_.pow_one, _root_.pow_zero, moebius_apply_prime hp, moebius_apply_one,
    _root_.pow_one, _root_.pow_zero] at h
  rw [h]
  ring

/-- Evaluation of `sigmaInverse k` at a prime square `p ^ 2`:
`sigmaInverse k (p ^ 2) = (p : ℤ) ^ k`. -/
theorem sigmaInverse_apply_prime_sq {k p : ℕ} (hp : p.Prime) :
    sigmaInverse k (p ^ 2) = (p : ℤ) ^ k := by
  have h := sigmaInverse_apply_prime_pow_succ (k := k) hp 1
  have hμ2 : μ (p ^ 2) = 0 := by rw [moebius_apply_prime_pow hp (by decide)]; simp
  rw [show (1 + 1 : ℕ) = 2 from rfl, hμ2, zero_mul, zero_sub, _root_.pow_one,
    moebius_apply_prime hp, neg_one_mul, neg_neg, _root_.pow_one] at h
  exact h

/-- Vanishing of `sigmaInverse k` at `p ^ r` for every prime `p` and `3 ≤ r`. -/
theorem sigmaInverse_apply_prime_pow_of_three_le {k p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) :
    sigmaInverse k (p ^ r) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h := sigmaInverse_apply_prime_pow_succ (k := k) hp (m + 2)
  have hμ1 : μ (p ^ (m + 3)) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  have hμ2 : μ (p ^ (m + 2)) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  rw [show m + 2 + 1 = m + 3 by omega, hμ1, hμ2] at h
  simpa using h

/-- Complete prime-power evaluation of `sigmaInverse k` at `p ^ r` for all `r : ℕ`. -/
theorem sigmaInverse_apply_prime_pow {k p r : ℕ} (hp : p.Prime) :
    sigmaInverse k (p ^ r) =
      if r = 0 then 1
      else if r = 1 then -((p : ℤ) ^ k + 1)
      else if r = 2 then (p : ℤ) ^ k
      else 0 := by
  rcases r with _ | _ | _ | m
  · simp
  · simp [sigmaInverse_apply_prime hp]
  · simp [sigmaInverse_apply_prime_sq hp]
  · simp [sigmaInverse_apply_prime_pow_of_three_le hp (by omega : 3 ≤ m + 3)]

/-- `sigmaInverse k n = 0` whenever `p ^ 3 ∣ n` for some prime `p`. -/
theorem sigmaInverse_eq_zero_of_prime_cube_dvd {k n p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ n) :
    sigmaInverse k n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h3 : 3 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hp3
  have hcop : (p ^ n.factorization p).Coprime (ordCompl[p] n) :=
    (Nat.coprime_ordCompl hp hn).pow_left _
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p,
    (isMultiplicative_sigmaInverse k).map_mul_of_coprime hcop,
    sigmaInverse_apply_prime_pow_of_three_le hp h3, zero_mul]

/-- Euler-product evaluation of `σ k` at a squarefree integer `n`:
`σ k n = ∏ p ∈ n.primeFactors, (p ^ k + 1)`. -/
theorem sigma_apply_of_squarefree {k n : ℕ} (hn : Squarefree n) :
    σ k n = ∏ p ∈ n.primeFactors, (p ^ k + 1) := by
  rw [← isMultiplicative_sigma.prod_primeFactors hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h1 := sigma_apply_prime_pow (k := k) (i := 1) hp'
  rw [_root_.pow_one, Finset.sum_range_succ, Finset.sum_range_one, zero_mul, _root_.pow_zero,
    one_mul] at h1
  rw [h1, add_comm]

/-- Product evaluation of `sigmaInverse k` at a squarefree integer `n`:
`sigmaInverse k n = ∏ p ∈ n.primeFactors, (-((p : ℤ) ^ k + 1))`. -/
theorem sigmaInverse_apply_of_squarefree_eq_prod {k n : ℕ} (hn : Squarefree n) :
    sigmaInverse k n = ∏ p ∈ n.primeFactors, (-((p : ℤ) ^ k + 1)) := by
  rw [← (isMultiplicative_sigmaInverse k).prod_primeFactors hn]
  exact Finset.prod_congr rfl fun p hp ↦ sigmaInverse_apply_prime (Nat.prime_of_mem_primeFactors hp)

/-- Evaluation of `sigmaInverse k` at a squarefree integer `n`:
`sigmaInverse k n = μ n * (σ k n : ℤ)`. -/
theorem sigmaInverse_apply_of_squarefree {k n : ℕ} (hn : Squarefree n) :
    sigmaInverse k n = μ n * (σ k n : ℤ) := by
  rw [sigmaInverse_apply_of_squarefree_eq_prod hn, sigma_apply_of_squarefree hn, Nat.cast_prod]
  have hneg : ∏ p ∈ n.primeFactors, (-((p : ℤ) ^ k + 1)) =
      ∏ p ∈ n.primeFactors, (-1 : ℤ) * ((p : ℤ) ^ k + 1) :=
    Finset.prod_congr rfl fun p _ ↦ by ring
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, moebius_apply_of_squarefree hn,
    ← cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero |>.mpr hn,
    cardDistinctFactors_eq_card_primeFactors]
  refine congrArg (· * _) rfl

/-- Evaluation of `sigmaInverse k` at `a * b ^ 2` where `a` and `b` are coprime squarefree
integers: `sigmaInverse k (a * b ^ 2) = μ a * (σ k a : ℤ) * (b : ℤ) ^ k`. -/
theorem sigmaInverse_apply_of_squarefree_mul_sq {k a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hab : a.Coprime b) :
    sigmaInverse k (a * b ^ 2) = μ a * (σ k a : ℤ) * (b : ℤ) ^ k := by
  rw [(isMultiplicative_sigmaInverse k).map_mul_of_coprime (hab.pow_right 2),
    sigmaInverse_apply_of_squarefree ha]
  congr 1
  have hb_prod : b ^ 2 = ∏ p ∈ b.primeFactors, p ^ 2 := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hb]
  rw [hb_prod, (isMultiplicative_sigmaInverse k).map_prod (fun p ↦ p ^ 2) b.primeFactors]
  · calc
      ∏ p ∈ b.primeFactors, sigmaInverse k (p ^ 2)
        = ∏ p ∈ b.primeFactors, (p : ℤ) ^ k :=
          Finset.prod_congr rfl fun p hp ↦
            sigmaInverse_apply_prime_sq (Nat.prime_of_mem_primeFactors hp)
      _ = (∏ p ∈ b.primeFactors, (p : ℤ)) ^ k := by rw [Finset.prod_pow]
      _ = (b : ℤ) ^ k := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hb]
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow 2 2

end SigmaInverse

/-! ### Jordan totient product and decomposition lemmas -/

section JordanTotientProduct

/-- Prime-factorization product formula for Jordan's totient: for every `k : ℕ` and nonzero
`n : ℕ`,
`jordanTotient k n =`
`∏ p ∈ n.primeFactors, (p : ℤ) ^ (k * (n.factorization p - 1)) * ((p : ℤ) ^ k - 1)`. -/
theorem jordanTotient_eq_prod_primeFactors (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    jordanTotient k n =
      ∏ p ∈ n.primeFactors, (p : ℤ) ^ (k * (n.factorization p - 1)) * ((p : ℤ) ^ k - 1) := by
  rw [(isMultiplicative_jordanTotient k).multiplicative_factorization _ hn, Finsupp.prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv_ne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  exact jordanTotient_apply_prime_pow hp_prime hv_ne

/-- Product evaluation of Jordan's totient at a squarefree integer `n`:
`jordanTotient k n = ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k - 1)`. -/
theorem jordanTotient_apply_of_squarefree {k n : ℕ} (hn : Squarefree n) :
    jordanTotient k n = ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k - 1) := by
  rw [← (isMultiplicative_jordanTotient k).prod_primeFactors hn]
  exact Finset.prod_congr rfl fun p hp ↦
    jordanTotient_apply_prime k (Nat.prime_of_mem_primeFactors hp)

/-- Product evaluation of Jordan's totient at `a * b ^ 2` where `a` and `b` are coprime squarefree
integers:
`jordanTotient k (a * b ^ 2) = (b : ℤ) ^ k * ∏ p ∈ (a * b).primeFactors, ((p : ℤ) ^ k - 1)`. -/
theorem jordanTotient_apply_of_squarefree_mul_sq {k a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hab : a.Coprime b) :
    jordanTotient k (a * b ^ 2) =
      (b : ℤ) ^ k * ∏ p ∈ (a * b).primeFactors, ((p : ℤ) ^ k - 1) := by
  rw [(isMultiplicative_jordanTotient k).map_mul_of_coprime (hab.pow_right 2),
    jordanTotient_apply_of_squarefree ha]
  have hb_prod : b ^ 2 = ∏ p ∈ b.primeFactors, p ^ 2 := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hb]
  have hb_eval :
      jordanTotient k (b ^ 2) = (b : ℤ) ^ k * ∏ p ∈ b.primeFactors, ((p : ℤ) ^ k - 1) := by
    rw [hb_prod, (isMultiplicative_jordanTotient k).map_prod (fun p ↦ p ^ 2) b.primeFactors]
    · have hp_eval : ∀ p ∈ b.primeFactors,
          jordanTotient k (p ^ 2) = (p : ℤ) ^ k * ((p : ℤ) ^ k - 1) := by
        intro p hp
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [jordanTotient_apply_prime_pow hp' (by decide), show 2 - 1 = 1 from rfl, mul_one]
      rw [Finset.prod_congr rfl hp_eval, Finset.prod_mul_distrib, Finset.prod_pow,
        ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hb]
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow 2 2
  rw [hb_eval, hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  ring

end JordanTotientProduct

end ArithmeticFunction

/-! ### Cube-free numbers and canonical `n = a * b ^ 2` decomposition -/

namespace Nat

section Cubefree

/-- A natural number `n` is cube-free if no prime cube `p ^ 3` divides `n`. In particular,
`0` is not cube-free (`2 ^ 3 ∣ 0`) and `1` is cube-free. -/
def Cubefree (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n

/-- Definitional unfolding of `Nat.Cubefree`. -/
theorem cubefree_def (n : ℕ) : n.Cubefree = ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n :=
  rfl

/-- Characterization of `Nat.Cubefree`. -/
@[simp, grind =]
theorem cubefree_iff {n : ℕ} : n.Cubefree ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n :=
  Iff.rfl

/-- Every cube-free natural number is nonzero. -/
theorem Cubefree.ne_zero {n : ℕ} (hn : n.Cubefree) : n ≠ 0 := by
  rintro rfl
  exact hn 2 prime_two (dvd_zero _)

/-- A nonzero natural number `n` is cube-free if and only if every prime-factor multiplicity
`n.factorization p` is at most `2`. -/
theorem cubefree_iff_factorization_le_two {n : ℕ} (hn : n ≠ 0) :
    n.Cubefree ↔ ∀ p : ℕ, n.factorization p ≤ 2 := by
  rw [cubefree_iff]
  refine ⟨fun h p ↦ ?_, fun h p hp hdvd ↦ ?_⟩
  · by_cases hp : p.Prime
    · have hndvd : ¬ p ^ 3 ∣ n := h p hp
      rw [hp.pow_dvd_iff_le_factorization hn] at hndvd
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]
      omega
  · have h3 : 3 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
    have h2 := h p
    omega

/-- Bounded divisibility characterization of `Nat.Cubefree`: `n` is cube-free if and only if
`n ≠ 0` and no integer `d` with `2 ≤ d < n + 1` has `d ^ 3 ∣ n`. -/
theorem cubefree_iff_ne_zero_and_forall_lt {n : ℕ} :
    n.Cubefree ↔ n ≠ 0 ∧ ∀ d < n + 1, 2 ≤ d → ¬ d ^ 3 ∣ n := by
  refine ⟨fun h ↦ ⟨h.ne_zero, fun d _ hd2 hdvd ↦ ?_⟩, ?_⟩
  · have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
    exact h d.minFac hp ((pow_dvd_pow_of_dvd (Nat.minFac_dvd d) 3).trans hdvd)
  · rintro ⟨hn0, h⟩ p hp hdvd
    have hple : p ≤ n := le_trans (Nat.le_self_pow (by decide) p)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
    exact h p (Nat.lt_succ_of_le hple) hp.two_le hdvd

/-- Decidability of `Nat.Cubefree` via bounded divisibility checks. -/
instance instDecidablePredCubefree : DecidablePred Cubefree := fun n ↦
  decidable_of_iff' (n ≠ 0 ∧ ∀ d < n + 1, 2 ≤ d → ¬ d ^ 3 ∣ n)
    cubefree_iff_ne_zero_and_forall_lt

/-- Every squarefree natural number is cube-free. -/
theorem _root_.Squarefree.cubefree {n : ℕ} (hn : Squarefree n) : n.Cubefree := by
  rw [cubefree_iff_factorization_le_two hn.ne_zero]
  intro p
  exact (hn.natFactorization_le_one p).trans (by decide)

/-- Zero is not cube-free. -/
theorem not_cubefree_zero : ¬ Cubefree 0 :=
  fun h ↦ h.ne_zero rfl

/-- `1` is cube-free. -/
theorem cubefree_one : Cubefree 1 :=
  squarefree_one.cubefree

/-- Every prime number is cube-free. -/
theorem Prime.cubefree {p : ℕ} (hp : p.Prime) : p.Cubefree :=
  hp.squarefree.cubefree

/-- Concrete witness of a cube-free integer that is not squarefree: `Cubefree (2 * 9)`. -/
theorem cubefree_two_mul_nine : Cubefree (2 * 9) := by
  decide

/-- Concrete witness of a nonzero non-cube-free integer: `¬ Cubefree 8`. -/
theorem not_cubefree_eight : ¬ Cubefree 8 := by
  decide

/-- There exists a cube-free natural number that is not squarefree (namely `2 * 9 = 18`). -/
theorem exists_cubefree_not_squarefree : ∃ n : ℕ, n.Cubefree ∧ ¬ Squarefree n :=
  ⟨2 * 9, cubefree_two_mul_nine, fun h ↦
    (Nat.squarefree_iff_prime_squarefree.mp h 3 prime_three) ⟨2, by ring⟩⟩

/-- There exists a natural number that is not cube-free (namely `8`). -/
theorem exists_not_cubefree : ∃ n : ℕ, ¬ n.Cubefree :=
  ⟨8, not_cubefree_eight⟩

/-- Prime-exponent trichotomy for natural numbers `1 < n`: every `n > 1` is either squarefree,
divisible by a prime cube `p ^ 3`, or cube-free and not squarefree, and these three cases are
pairwise mutually exclusive. -/
theorem primeExponent_trichotomy {n : ℕ} (hn : 1 < n) :
    (Squarefree n ∨ (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) ∨ (n.Cubefree ∧ ¬ Squarefree n)) ∧
      ¬ (Squarefree n ∧ (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n)) ∧
      ¬ (Squarefree n ∧ (n.Cubefree ∧ ¬ Squarefree n)) ∧
      ¬ ((∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) ∧ (n.Cubefree ∧ ¬ Squarefree n)) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hsf : Squarefree n
    · exact Or.inl hsf
    · by_cases hcf : n.Cubefree
      · exact Or.inr (Or.inr ⟨hcf, hsf⟩)
      · rw [cubefree_iff_factorization_le_two hn0] at hcf
        push Not at hcf
        obtain ⟨p, hp⟩ := hcf
        have hp_ne0 : n.factorization p ≠ 0 := Nat.ne_of_gt (lt_trans (by decide : 0 < 2) hp)
        have hp_mem : p ∈ n.primeFactors :=
          Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hp_ne0
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp3 : p ^ 3 ∣ n := (hp_prime.pow_dvd_iff_le_factorization hn0).mpr hp
        exact Or.inr (Or.inl ⟨p, hp_prime, hp3⟩)
  · rintro ⟨hsf, p, hp, hp3⟩
    exact hsf.cubefree p hp hp3
  · rintro ⟨hsf, _, hnsf⟩
    exact hnsf hsf
  · rintro ⟨⟨p, hp, hp3⟩, hcf, _⟩
    exact hcf p hp hp3

private lemma factorization_eq_of_squarefree_sub {a b : ℕ} (hsf : Squarefree a)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (ha : a = ∏ p ∈ s, p)
    (hmem : ∀ p : ℕ, p ∈ s ↔ b.factorization p = 1) (hb : Squarefree b) :
    b.factorization = a.factorization := by
  ext p
  have hb1 : b.factorization p ≤ 1 := hb.natFactorization_le_one p
  have ha1 : a.factorization p ≤ 1 := hsf.natFactorization_le_one p
  have hp_a : p ∈ a.primeFactors ↔ p ∈ s := by rw [ha, Nat.primeFactors_prod hs]
  by_cases hp1 : b.factorization p = 1
  · have hpa : p ∈ a.primeFactors := hp_a.mpr ((hmem p).mpr hp1)
    have hpa_ne0 : a.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization a ▸ hpa)
    omega
  · have hb0 : b.factorization p = 0 := by omega
    have hna : p ∉ a.primeFactors := mt hp_a.mp (mt (hmem p).mp hp1)
    have ha0 : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization a ▸ hna)
    omega

/-- Unique canonical decomposition of a cube-free natural number `n` as `n = a * b ^ 2` with
`Squarefree a`, `Squarefree b`, and `a.Coprime b`. -/
theorem existsUnique_squarefree_mul_sq_of_cubefree {n : ℕ} (hn : n.Cubefree) :
    ∃! x : ℕ × ℕ, Squarefree x.1 ∧ Squarefree x.2 ∧ x.1.Coprime x.2 ∧ n = x.1 * x.2 ^ 2 := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hle2 : ∀ p : ℕ, n.factorization p ≤ 2 := (cubefree_iff_factorization_le_two hn0).mp hn
  let s₁ := n.primeFactors.filter fun p ↦ n.factorization p = 1
  let s₂ := n.primeFactors.filter fun p ↦ n.factorization p = 2
  let a := ∏ p ∈ s₁, p
  let b := ∏ p ∈ s₂, p
  have hs₁_prime : ∀ p ∈ s₁, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hs₂_prime : ∀ p ∈ s₂, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have ha_sf : Squarefree a :=
    (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hb_sf : Squarefree b :=
    (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hab_cop : a.Coprime b := by
    rw [← Nat.disjoint_primeFactors ha_sf.ne_zero hb_sf.ne_zero,
      Nat.primeFactors_prod hs₁_prime, Nat.primeFactors_prod hs₂_prime]
    exact hdisj
  have hunion : s₁ ∪ s₂ = n.primeFactors := by
    ext p
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    have hv_pos : 1 ≤ n.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    have hv_le2 : n.factorization p ≤ 2 := hle2 p
    rcases (by omega : n.factorization p = 1 ∨ n.factorization p = 2) with h1 | h2
    · exact Or.inl ⟨hp, h1⟩
    · exact Or.inr ⟨hp, h2⟩
  have hprod_eq : n = a * b ^ 2 := by
    have ha_eq : a = ∏ p ∈ s₁, p ^ n.factorization p :=
      Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, _root_.pow_one]
    have hb_eq : b ^ 2 = ∏ p ∈ s₂, p ^ n.factorization p := by
      dsimp only [b]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [ha_eq, hb_eq, ← Finset.prod_union hdisj, hunion,
      ← Nat.prod_primeFactors_pow_factorization hn0]
  refine ⟨(a, b), ⟨ha_sf, hb_sf, hab_cop, hprod_eq⟩, ?_⟩
  rintro ⟨a', b'⟩ hspec
  dsimp only at hspec
  rcases hspec with ⟨ha', hb', hab', hn'⟩
  have hfac_eq : ∀ p : ℕ, n.factorization p = a'.factorization p + 2 * b'.factorization p := by
    intro p
    rw [hn', Nat.factorization_mul ha'.ne_zero (pow_ne_zero 2 hb'.ne_zero),
      Nat.factorization_pow, add_apply, smul_apply, smul_eq_mul]
  have hnotboth : ∀ p : ℕ, ¬ (a'.factorization p ≠ 0 ∧ b'.factorization p ≠ 0) := by
    intro p ⟨hpa, hpb⟩
    exact Finset.disjoint_left.mp hab'.disjoint_primeFactors
      (Finsupp.mem_support_iff.mpr hpa) (Finsupp.mem_support_iff.mpr hpb)
  have hmem_s1 : ∀ p : ℕ, p ∈ s₁ ↔ a'.factorization p = 1 := by
    intro p
    have ha1 := ha'.natFactorization_le_one p
    have hb1 := hb'.natFactorization_le_one p
    have hnb := hnotboth p
    simp only [s₁, Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff,
      ne_eq, hfac_eq p]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hmem_s2 : ∀ p : ℕ, p ∈ s₂ ↔ b'.factorization p = 1 := by
    intro p
    have ha1 := ha'.natFactorization_le_one p
    have hb1 := hb'.natFactorization_le_one p
    have hnb := hnotboth p
    simp only [s₂, Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff,
      ne_eq, hfac_eq p]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have ha_fac := factorization_eq_of_squarefree_sub ha_sf hs₁_prime rfl hmem_s1 ha'
  have hb_fac := factorization_eq_of_squarefree_sub hb_sf hs₂_prime rfl hmem_s2 hb'
  exact Prod.ext (Nat.eq_of_factorization_eq' ha'.ne_zero ha_sf.ne_zero ha_fac)
    (Nat.eq_of_factorization_eq' hb'.ne_zero hb_sf.ne_zero hb_fac)

/-- Unique canonical decomposition of a cube-free non-squarefree natural number `n` as
`n = a * b ^ 2` with `Squarefree a`, `Squarefree b`, `a.Coprime b`, and `1 < b`. -/
theorem existsUnique_squarefree_mul_sq_of_cubefree_not_squarefree {n : ℕ}
    (hcf : n.Cubefree) (hnsf : ¬ Squarefree n) :
    ∃! x : ℕ × ℕ,
      Squarefree x.1 ∧ Squarefree x.2 ∧ x.1.Coprime x.2 ∧ 1 < x.2 ∧ n = x.1 * x.2 ^ 2 := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hn⟩, huniq⟩ := existsUnique_squarefree_mul_sq_of_cubefree hcf
  have hb1 : b ≠ 1 := by
    rintro rfl
    rw [one_pow, mul_one] at hn
    exact hnsf (hn ▸ ha)
  have hb_gt : 1 < b := by
    have hb0 := hb.ne_zero
    omega
  refine ⟨(a, b), ⟨ha, hb, hab, hb_gt, hn⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hab', _, hn'⟩
  exact huniq (a', b') ⟨ha', hb', hab', hn'⟩

end Cubefree

end Nat

/-! ### Lambert series identities -/

namespace PowerSeries

open scoped ArithmeticFunction.Moebius

section WithPiTopology

open scoped PowerSeries.WithPiTopology

/-- Coefficientwise geometric series expansion in `PowerSeries.WithPiTopology`: for every `1 ≤ r`
and `a : R`, `∑' m : ℕ, C a * X ^ (r * (m + 1)) = lambertTerm a r r`. -/
theorem hasSum_lambertTerm_pow {R : Type*} [Semiring R] [TopologicalSpace R] (a : R)
    {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun m : ℕ ↦ PowerSeries.C a * PowerSeries.X ^ (r * (m + 1)))
      (PaperLib.PowerSeries.lambertTerm a r r) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff R]
  intro n
  have hr0 : r ≠ 0 := by omega
  have hterm : ∀ m : ℕ,
      PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ (r * (m + 1))) =
        if n = r * (m + 1) then a else 0 :=
    fun m ↦ PowerSeries.coeff_C_mul_X_pow a (r * (m + 1)) n
  simp_rw [hterm, PaperLib.PowerSeries.coeff_lambertTerm]
  by_cases hcond : r ≠ 0 ∧ r ≤ n ∧ r ∣ (n - r)
  · rw [ite_eq_left hcond]
    have hdvd : r ∣ n := by
      rw [← Nat.sub_add_cancel hcond.2.1]
      exact dvd_add hcond.2.2 dvd_rfl
    have hq_pos : 1 ≤ n / r := Nat.div_pos hcond.2.1 (by omega)
    let m₀ : ℕ := n / r - 1
    have hm₀ : n = r * (m₀ + 1) := by
      rw [show m₀ + 1 = n / r by omega]
      exact (Nat.mul_div_cancel' hdvd).symm
    have hsingle : (fun m : ℕ ↦ if n = r * (m + 1) then a else 0) =
        fun m ↦ if m = m₀ then a else 0 := by
      ext m
      by_cases hm : m = m₀
      · subst hm; simp [hm₀]
      · have hne : n ≠ r * (m + 1) := by
          intro heq
          have heq' : r * (m₀ + 1) = r * (m + 1) := hm₀.symm.trans heq
          have hm1 : m₀ + 1 = m + 1 := Nat.eq_of_mul_eq_mul_left (by omega) heq'
          exact hm (by omega)
        simp [hm, hne]
    rw [hsingle]
    exact hasSum_ite_eq m₀ a
  · rw [ite_eq_right hcond]
    have hzero : (fun m : ℕ ↦ if n = r * (m + 1) then a else (0 : R)) = 0 := by
      ext m
      have hne : n ≠ r * (m + 1) := by
        intro heq
        apply hcond
        refine ⟨hr0, ?_, ?_⟩
        · rw [heq, mul_add, mul_one]
          exact Nat.le_add_left r (r * m)
        · rw [heq, mul_add, mul_one, Nat.add_sub_cancel]
          exact dvd_mul_right r m
      simp [hne]
    rw [hzero]
    exact hasSum_zero

end WithPiTopology

section ClassicalIdentities

/-- Möbius Lambert series identity: `∑_{r ≥ 1} μ(r) X^r / (1 - X^r) = X`. -/
theorem lambertSeries_moebius (R : Type*) [Ring R] :
    PaperLib.PowerSeries.lambertSeries (fun r ↦ (μ r : R)) = PowerSeries.X := by
  ext n
  rw [PaperLib.PowerSeries.coeff_lambertSeries, PowerSeries.coeff_X, ← Int.cast_sum]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases hn1 : n = 1
    · subst hn1; simp
    · have hsum : ∑ d ∈ n.divisors, μ d = 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply_ne hn1]
      rw [hsum, Int.cast_zero, ite_eq_right hn1]

/-- Jordan totient Lambert series identity:
`∑_{r ≥ 1} J_k(r) X^r / (1 - X^r) = ∑_{n ≥ 1} n^k X^n`. -/
theorem lambertSeries_jordanTotient (R : Type*) [Ring R] (k : ℕ) :
    PaperLib.PowerSeries.lambertSeries (fun r ↦ (ArithmeticFunction.jordanTotient k r : R)) =
      PowerSeries.mk fun n ↦ (ArithmeticFunction.pow k n : R) := by
  ext n
  rw [PaperLib.PowerSeries.coeff_lambertSeries, PowerSeries.coeff_mk, ← Int.cast_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.sum_divisors_jordanTotient k hn, ArithmeticFunction.pow_apply,
      ite_eq_right (fun h ↦ hn h.2), Int.cast_pow, Int.cast_natCast, Nat.cast_pow]

/-- Divisor-inverse Lambert series identity:
`∑_{r ≥ 1} σ_k^{-1}(r) X^r / (1 - X^r) = ∑_{n ≥ 1} μ(n) n^k X^n`. -/
theorem lambertSeries_sigmaInverse (R : Type*) [Ring R] (k : ℕ) :
    PaperLib.PowerSeries.lambertSeries (fun r ↦ (ArithmeticFunction.sigmaInverse k r : R)) =
      PowerSeries.mk fun n ↦ (μ n : R) * (n : R) ^ k := by
  ext n
  rw [PaperLib.PowerSeries.coeff_lambertSeries, PowerSeries.coeff_mk, ← Int.cast_sum,
    ArithmeticFunction.sum_divisors_sigmaInverse, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

end ClassicalIdentities

end PowerSeries
