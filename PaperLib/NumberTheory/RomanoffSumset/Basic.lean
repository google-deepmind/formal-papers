module

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Romanoff-Type Sumsets, Divisor-Reciprocal Sums, and Density Bridges

Reusable additive and analytic number theory infrastructure (under standard Lean axioms) for
Romanoff-type sumsets $\{p^2 + q^2 + a_k + a_l : p, q \text{ prime},\; k, l \ge 1\}$:

1. **Divisor-reciprocal sums** (`Nat.divisorRecipSum`): Euler-product factorization over prime
   powers, geometric-series majorant $(1 - 1 / q)^{-1}$, and the logarithmic inequality
   $\log(\sum_{d \mid n} 1 / d) \le 2 \sum_{q \mid n,\; q\text{ prime}} 1 / q$.
2. **Prime-square divisibility sumsets** (`Nat.primeSquareSumset`): definition, exponential growth
   $2^{k-1} \le a_k$, counting upper bound $A(X) \le 1 + \log X / \log 2$ for strictly
   increasing positive divisibility sequences $a_k \mid a_{k+1}$, Chebyshev quadratic prime bound
   $\pi(\lfloor \sqrt{x} \rfloor_+)^2 \le 256 x / (\log x)^2$, and EReal limit characterizations.
3. **Continuous-$x$ asymptotic density bridges**: exact coincidence of
   `ProbabilityTheory.lowerAsymptoticDensity`, `Dynamics.upperNaturalDensity`, and
   `ProbabilityTheory.HasAsymptoticDensity` with real-cutoff `liminf` / `limsup` / `Tendsto` of
   `Dynamics.prefixCardIcc S ⌊x⌋₊ / x` as $x \to \infty$ over $\mathbb{R}$.
4. **Fixed-modulus prime equidistribution ratio**:
   $\pi(x; q, u) / \pi(\lfloor x \rfloor_+) \to 1 / \varphi(q)$ as $x \to \infty$ for fixed
   $q \ge 1$ and $\gcd(u, q) = 1$, deduced from Chebotarev density over $\mathbb{Q}$ and the
   Prime Number Theorem.

## Main declarations

- `Nat.divisorRecipSum`, `Nat.divisorRecipSum_mul_of_coprime`,
  `Nat.divisorRecipSum_eq_prod_primeFactors`,
  `Nat.log_divisorRecipSum_le_two_mul_sum_inv_primeFactors`.
- `Nat.primeSquareSumset`, `Nat.two_pow_sub_one_le_of_divSeq`, `Nat.card_filter_pos_divSeq_le`,
  `Nat.primeCounting_floor_sqrt_sq_le`, `Nat.limsup_log_div_lt_top_iff`,
  `Nat.sSup_divisorRecipSum_lt_top_iff`, `Nat.sSup_divisorRecipSum_eq_top_iff`.
- `ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div`,
  `Dynamics.upperNaturalDensity_eq_limsup_prefixCardIcc_div`,
  `ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div`.
- `Nat.tendsto_primeCountingMod_div_primeCounting_floor`.

## References

* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped NumberField Topology

namespace Nat

/-! ### 1. Divisor-Reciprocal Sums and Euler-Product Logarithmic Bound -/

/-- Sum of divisor reciprocals $\sum_{d \mid n} 1 / d$ of a natural number $n$. -/
noncomputable def divisorRecipSum (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ)⁻¹

/-- Definitional formula for `Nat.divisorRecipSum`. -/
theorem divisorRecipSum_def (n : ℕ) :
    divisorRecipSum n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := rfl

@[simp, grind =]
theorem divisorRecipSum_zero : divisorRecipSum 0 = 0 := by
  simp [divisorRecipSum_def]

@[simp, grind =]
theorem divisorRecipSum_one : divisorRecipSum 1 = 1 := by
  simp [divisorRecipSum_def]

/-- For every nonzero natural number $n$, $1 \le \sum_{d \mid n} 1 / d$. -/
theorem one_le_divisorRecipSum {n : ℕ} (hn : n ≠ 0) : 1 ≤ divisorRecipSum n := by
  rw [divisorRecipSum_def]
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn
  calc (1 : ℝ) = ((1 : ℕ) : ℝ)⁻¹ := by norm_num
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ)⁻¹ :=
        Finset.single_le_sum (f := fun d : ℕ ↦ (d : ℝ)⁻¹) (fun _ _ ↦ by positivity) h1

/-- Nonnegativity of `Nat.divisorRecipSum`. -/
theorem divisorRecipSum_nonneg (n : ℕ) : 0 ≤ divisorRecipSum n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Positivity of `Nat.divisorRecipSum` for positive $n$. -/
theorem divisorRecipSum_pos {n : ℕ} (hn : 0 < n) : 0 < divisorRecipSum n :=
  lt_of_lt_of_le zero_lt_one (one_le_divisorRecipSum hn.ne')

/-- Multiplicativity of `Nat.divisorRecipSum` on coprime factors. -/
theorem divisorRecipSum_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    divisorRecipSum (m * n) = divisorRecipSum m * divisorRecipSum n := by
  calc divisorRecipSum (m * n)
      = ∑ x ∈ (m.divisors ×ˢ n.divisors).attach, ((x.val.1 * x.val.2 : ℕ) : ℝ)⁻¹ := by
          rw [divisorRecipSum_def, Nat.Coprime.divisors_mul hmn, Finset.sum_map]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = ∑ p ∈ m.divisors ×ˢ n.divisors, ((p.1 * p.2 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p ↦ ((p.1 * p.2 : ℕ) : ℝ)⁻¹)
    _ = divisorRecipSum m * divisorRecipSum n := by
          rw [divisorRecipSum_def, divisorRecipSum_def, Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          push_cast
          ring

private lemma divisorRecipSum_prod_of_pairwise_coprime {s : Finset ℕ} {g : ℕ → ℕ}
    (hcop : (s : Set ℕ).Pairwise fun p q ↦ (g p).Coprime (g q)) :
    divisorRecipSum (∏ p ∈ s, g p) = ∏ p ∈ s, divisorRecipSum (g p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_prod : (g a).Coprime (∏ p ∈ s, g p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hne : a ≠ p := (ne_of_mem_of_not_mem hp ha).symm
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp) hne
    rw [divisorRecipSum_mul_of_coprime hcop_prod,
      ih (hcop.mono (Finset.subset_insert a s))]

/-- Value of `Nat.divisorRecipSum` on a prime power $q^e$. -/
theorem divisorRecipSum_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    divisorRecipSum (q ^ e) = ∑ j ∈ Finset.range (e + 1), (q : ℝ)⁻¹ ^ j := by
  rw [divisorRecipSum_def, Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, inv_pow]

/-- Upper bound $\sum_{d \mid q^e} 1 / d \le (1 - 1 / q)^{-1}$ for a prime $q$. -/
theorem divisorRecipSum_prime_pow_le {q : ℕ} (hq : q.Prime) (e : ℕ) :
    divisorRecipSum (q ^ e) ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
  rw [divisorRecipSum_prime_pow hq]
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hinv_lt1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
  have h1sub_pos : 0 < 1 - (q : ℝ)⁻¹ := sub_pos.mpr hinv_lt1
  rw [inv_eq_one_div (1 - (q : ℝ)⁻¹), le_div_iff₀ h1sub_pos, geom_sum_mul_neg]
  exact sub_le_self 1 (by positivity)

/-- Euler-product factorization of `Nat.divisorRecipSum` over prime powers of $n > 0$. -/
theorem divisorRecipSum_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    divisorRecipSum n = ∏ q ∈ n.primeFactors, divisorRecipSum (q ^ (n.factorization q)) := by
  have hprod : ∏ q ∈ n.primeFactors, q ^ (n.factorization q) = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'
  conv_lhs => rw [← hprod]
  refine divisorRecipSum_prod_of_pairwise_coprime fun p hp q hq hpq ↦ ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hcop : p.Coprime q :=
    hp_pr.coprime_iff_not_dvd.mpr fun hd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd)
  exact hcop.pow _ _

/-- Logarithmic divisor-reciprocal bound: for every positive integer $n$,
$\log(\sum_{d \mid n} 1 / d) \le 2 \sum_{q \mid n,\; q\text{ prime}} 1 / q$. -/
theorem log_divisorRecipSum_le_two_mul_sum_inv_primeFactors {n : ℕ} (hn : 0 < n) :
    Real.log (divisorRecipSum n) ≤ 2 * ∑ q ∈ n.primeFactors, (q : ℝ)⁻¹ := by
  have hprod_le :
      divisorRecipSum n ≤ ∏ q ∈ n.primeFactors, (1 + ((q : ℝ) - 1)⁻¹) := by
    rw [divisorRecipSum_eq_prod_primeFactors hn]
    refine Finset.prod_le_prod₀ (fun q _ ↦ divisorRecipSum_nonneg _) fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_pr.two_le
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hqm1 : (q : ℝ) - 1 ≠ 0 := by linarith
    refine (divisorRecipSum_prime_pow_le hq_pr _).trans_eq ?_
    field_simp
    ring
  have hprod_pos : 0 < ∏ q ∈ n.primeFactors, (1 + ((q : ℝ) - 1)⁻¹) :=
    Finset.prod_pos fun q hq ↦ by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
  calc Real.log (divisorRecipSum n)
      ≤ Real.log (∏ q ∈ n.primeFactors, (1 + ((q : ℝ) - 1)⁻¹)) :=
          Real.log_le_log (divisorRecipSum_pos hn) hprod_le
    _ = ∑ q ∈ n.primeFactors, Real.log (1 + ((q : ℝ) - 1)⁻¹) := by
          refine Real.log_prod fun q hq ↦ ?_
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
          have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          positivity
    _ ≤ ∑ q ∈ n.primeFactors, ((q : ℝ) - 1)⁻¹ := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
          have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    _ ≤ ∑ q ∈ n.primeFactors, 2 * (q : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
          have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          have hq0 : (0 : ℝ) < q := by linarith
          rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hq1 hq0]
          linarith
    _ = 2 * ∑ q ∈ n.primeFactors, (q : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm

/-- Lower bound for `Nat.divisorRecipSum` when every prime in `s` divides `n`:
`1 + ∑ p ∈ s, 1 / p ≤ divisorRecipSum n`. -/
theorem one_add_sum_inv_le_divisorRecipSum {n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ n) :
    1 + ∑ p ∈ s, (p : ℝ)⁻¹ ≤ divisorRecipSum n := by
  have hsub : insert 1 s ⊆ n.divisors := fun d hd ↦ by
    rcases Finset.mem_insert.mp hd with rfl | hds
    · exact Nat.one_mem_divisors.mpr hn.ne'
    · exact Nat.mem_divisors.mpr ⟨(hs d hds).2, hn.ne'⟩
  have h1_not_mem : 1 ∉ s := fun h1 ↦ (hs 1 h1).1.ne_one rfl
  have hsum : ∑ d ∈ insert 1 s, (d : ℝ)⁻¹ = 1 + ∑ p ∈ s, (p : ℝ)⁻¹ := by
    rw [Finset.sum_insert h1_not_mem]; norm_num
  rw [← hsum, divisorRecipSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

/-! ### 2. Prime-Square Divisibility Sumsets and Growth / Supremum Equivalences -/

/-- The Romanoff-type prime-square sumset
$\mathcal{S}(A) = \{p^2 + q^2 + a_k + a_l : p, q \text{ prime},\; k, l \ge 1\}$. -/
def primeSquareSumset (a : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧ n = p ^ 2 + q ^ 2 + a k + a l}

/-- Definitional formula for `Nat.primeSquareSumset`. -/
theorem primeSquareSumset_def (a : ℕ → ℕ) :
    primeSquareSumset a =
      {n : ℕ | ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧ n = p ^ 2 + q ^ 2 + a k + a l} :=
  rfl

/-- Membership characterization for `Nat.primeSquareSumset`. -/
@[simp, grind =]
theorem mem_primeSquareSumset {a : ℕ → ℕ} {n : ℕ} :
    n ∈ primeSquareSumset a ↔
      ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧ n = p ^ 2 + q ^ 2 + a k + a l :=
  Iff.rfl

/-- Every element of `Nat.primeSquareSumset a` is at least `10` when `a` is positive on `k ≥ 1`. -/
theorem ten_le_of_mem_primeSquareSumset {a : ℕ → ℕ} (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    {n : ℕ} (hn : n ∈ primeSquareSumset a) : 10 ≤ n := by
  rcases mem_primeSquareSumset.mp hn with ⟨p, q, k, l, hp, hq, hk, hl, rfl⟩
  have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hq2 : 4 ≤ q ^ 2 := by nlinarith [hq.two_le]
  have hak : 1 ≤ a k := hpos k hk
  have hal : 1 ≤ a l := hpos l hl
  omega

/-- Every strictly increasing positive divisibility sequence on `k ≥ 1` satisfies
$2^{k - 1} \le a_k$ for all $k \ge 1$. -/
theorem two_pow_sub_one_le_of_divSeq {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) :
    ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ a k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hpos 1 le_rfl
  | succ m hm ih =>
    obtain ⟨c, hc⟩ := hdvd m hm
    have ham_pos : 0 < a m := hpos m hm
    have hlt : a m * 1 < a m * c := by simpa [hc] using hmono m hm
    have hc2 : 2 ≤ c := by
      have hc1 : 1 < c := (Nat.mul_lt_mul_left ham_pos).mp hlt
      omega
    have hstep : 2 * a m ≤ a (m + 1) := by
      rw [hc, mul_comm (a m) c]
      exact Nat.mul_le_mul_right (a m) hc2
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    simpa [Nat.add_sub_cancel, hpow] using (Nat.mul_le_mul_left 2 ih).trans hstep

/-- Counting upper bound for indices $k \ge 1$ with $a_k \le X$ along a strictly increasing
positive divisibility sequence: $A(X) \le 1 + \log X / \log 2$ for $X \ge 1$. -/
theorem card_filter_pos_divSeq_le {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    {X : ℝ} (hX : 1 ≤ X) :
    let K := ⌊Real.log X / Real.log 2⌋₊ + 1
    (((Finset.Icc 1 K).filter (fun k ↦ (a k : ℝ) ≤ X)).card : ℝ) ≤ 1 + Real.log X / Real.log 2 ∧
      ∀ k : ℕ, 1 ≤ k → (a k : ℝ) ≤ X → k ∈ (Finset.Icc 1 K).filter (fun k ↦ (a k : ℝ) ≤ X) := by
  intro K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hratio_nn : 0 ≤ Real.log X / Real.log 2 := div_nonneg hlogX_nn hlog2_pos.le
  constructor
  · have hle : ((Finset.Icc 1 K).filter (fun k ↦ (a k : ℝ) ≤ X)).card ≤ K := by
      calc _ ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
        _ = K := by rw [Nat.card_Icc]; omega
    calc (((Finset.Icc 1 K).filter (fun k ↦ (a k : ℝ) ≤ X)).card : ℝ)
        ≤ (K : ℝ) := by exact_mod_cast hle
      _ = (⌊Real.log X / Real.log 2⌋₊ : ℝ) + 1 := by simp [K]
      _ ≤ Real.log X / Real.log 2 + 1 := add_le_add_left (Nat.floor_le hratio_nn) 1
      _ = 1 + Real.log X / Real.log 2 := add_comm _ _
  · intro k hk hakX
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, ?_⟩, hakX⟩
    have hpow_nat : (2 : ℝ) ^ (k - 1) ≤ a k := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (two_pow_sub_one_le_of_divSeq hpos hmono hdvd k hk)
    have hpow : (2 : ℝ) ^ (k - 1) ≤ X := hpow_nat.trans hakX
    have hlog_pow : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log X := by
      have h1 : Real.log ((2 : ℝ) ^ (k - 1)) ≤ Real.log X :=
        Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h1
    have hkm1 : k - 1 ≤ ⌊Real.log X / Real.log 2⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hlog2_pos).mpr hlog_pow)
    dsimp [K]
    omega

/-- Quadratic Chebyshev prime-counting upper bound on $[1, \sqrt{x}]$: for every $x \ge 16$,
$\pi(\lfloor \sqrt{x} \rfloor_+)^2 \le 256 x / (\log x)^2$. -/
theorem primeCounting_floor_sqrt_sq_le {x : ℝ} (hx : 16 ≤ x) :
    (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) ^ 2 ≤ 256 * x / (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hsqrt4 : 4 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hpi := Nat.primeCounting_floor_le_mul_div_log hsqrt4
  have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
  have hle : (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) ≤ 16 * Real.sqrt x / Real.log x := by
    rw [hlog_sq] at hpi
    linarith [show 8 * Real.sqrt x / (Real.log x / 2) = 16 * Real.sqrt x / Real.log x by ring]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  calc (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) ^ 2
      ≤ (16 * Real.sqrt x / Real.log x) ^ 2 := hsq
    _ = 256 * (Real.sqrt x) ^ 2 / (Real.log x) ^ 2 := by ring
    _ = 256 * x / (Real.log x) ^ 2 := by rw [Real.sq_sqrt hx_pos.le]

/-- Equivalence between `EReal` `Filter.limsup < ⊤` for $(\log a_k) / k$ and a uniform upper bound
for $k \ge 1$. -/
theorem limsup_log_div_lt_top_iff (a : ℕ → ℕ) :
    Filter.limsup (fun k : ℕ ↦ ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ ↔
      ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → Real.log (a k : ℝ) / (k : ℝ) ≤ C := by
  constructor
  · intro hlt
    obtain ⟨B, hB_lt, _⟩ := EReal.exists_between_coe_real hlt
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal) < (B : EReal) :=
      Filter.eventually_lt_of_limsup_lt hB_lt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let C0 : ℝ := Finset.sup' (Finset.Icc 1 (max N 1))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩
      fun k ↦ Real.log (a k : ℝ) / (k : ℝ)
    refine ⟨max B C0, fun k hk ↦ ?_⟩
    by_cases hkN : N ≤ k
    · have hkB : ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal) < (B : EReal) := hN k hkN
      exact (EReal.coe_lt_coe_iff.mp hkB).le.trans (le_max_left B C0)
    · push Not at hkN
      have hmem : k ∈ Finset.Icc 1 (max N 1) :=
        Finset.mem_Icc.mpr ⟨hk, le_trans hkN.le (le_max_left N 1)⟩
      exact (Finset.le_sup' (fun j ↦ Real.log (a j : ℝ) / (j : ℝ)) hmem).trans
        (le_max_right B C0)
  · rintro ⟨C, hC⟩
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal)) :=
      Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ bot_le
    have hle : Filter.limsup
        (fun k : ℕ ↦ ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop ≤ (C : EReal) := by
      refine Filter.limsup_le_of_le hcob ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact EReal.coe_le_coe_iff.mpr (hC k hk)
    exact lt_of_le_of_lt hle (EReal.coe_lt_top C)

/-- Equivalence between `EReal` `sSup < ⊤` for `Nat.divisorRecipSum` on $k \ge 1$ and
boundedness in $\mathbb{R}$. -/
theorem sSup_divisorRecipSum_lt_top_iff (a : ℕ → ℕ) :
    sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) < ⊤ ↔
      ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → divisorRecipSum (a k) ≤ C := by
  constructor
  · intro hlt
    obtain ⟨B, hB_lt, _⟩ := EReal.exists_between_coe_real hlt
    refine ⟨B, fun k hk ↦ ?_⟩
    have hmem : ((divisorRecipSum (a k) : ℝ) : EReal) ∈
        (fun j : ℕ ↦ ((divisorRecipSum (a j) : ℝ) : EReal)) '' Set.Ici 1 :=
      ⟨k, hk, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_sSup hmem).trans hB_lt.le)
  · rintro ⟨C, hC⟩
    have hle : sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) ≤
        (C : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨k, hk, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hC k hk)
    exact lt_of_le_of_lt hle (EReal.coe_lt_top C)

/-- Equivalence between `EReal` `sSup = ⊤` for `Nat.divisorRecipSum` on $k \ge 1$ and
unboundedness in $\mathbb{R}$. -/
theorem sSup_divisorRecipSum_eq_top_iff (a : ℕ → ℕ) :
    sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) = ⊤ ↔
      ∀ M : ℝ, ∃ k : ℕ, 1 ≤ k ∧ M < divisorRecipSum (a k) := by
  rw [← not_lt_top_iff, sSup_divisorRecipSum_lt_top_iff]
  push Not
  rfl

end Nat

/-! ### 3. Continuous-x Asymptotic Density Bridges -/

section RealDensityBridges

open Dynamics

private lemma natInitialCount_eq_prefixCard_local (S : Set ℕ) (n : ℕ) :
    ProbabilityTheory.natInitialCount S n = prefixCard S n := by
  classical
  rw [ProbabilityTheory.natInitialCount_eq_card_filter, prefixCard_eq_card_filter]

private lemma tendsto_abs_prefixCardIcc_floor_div_sub_zero (S : Set ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (prefixCardIcc S ⌊x⌋₊ : ℝ) / x - (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr hN1
  have hN_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_succ : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hcard_le : (prefixCardIcc S ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast prefixCardIcc_le S ⌊x⌋₊
  have hdiff_nonpos :
      (prefixCardIcc S ⌊x⌋₊ : ℝ) / x - (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) ≤ 0 := by
    refine sub_nonpos.mpr ?_
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN_pos hN_le_x
  rw [Real.norm_eq_abs, abs_of_nonpos hdiff_nonpos, neg_sub]
  calc (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) - (prefixCardIcc S ⌊x⌋₊ : ℝ) / x
      = (prefixCardIcc S ⌊x⌋₊ : ℝ) * (x - (⌊x⌋₊ : ℝ)) / ((⌊x⌋₊ : ℝ) * x) := by
          field_simp [hN_pos.ne', (by linarith : x ≠ 0)]
    _ ≤ (⌊x⌋₊ : ℝ) * 1 / ((⌊x⌋₊ : ℝ) * x) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hcard_le (by linarith) (by linarith) hN_pos.le
    _ = 1 / x := by
          field_simp [hN_pos.ne']

private lemma isBoundedUnder_le_prefixCardIcc_div_real (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) := by
  refine Filter.isBoundedUnder_of ⟨1, fun x ↦ ?_⟩
  rcases le_or_gt 1 x with hx | hx
  · have hle : (prefixCardIcc S ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast prefixCardIcc_le S ⌊x⌋₊
    exact (div_le_one (by linarith)).mpr (hle.trans (Nat.floor_le (by linarith)))
  · by_cases hx0 : x ≤ 0
    · rw [Nat.floor_of_nonpos hx0, prefixCardIcc_zero, Nat.cast_zero, zero_div]
      exact zero_le_one
    · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
      rw [hfl, prefixCardIcc_zero, Nat.cast_zero, zero_div]
      exact zero_le_one

private lemma isBoundedUnder_ge_prefixCardIcc_div_real (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) := by
  refine Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  exact div_nonneg (Nat.cast_nonneg _) hx0

private lemma isBoundedUnder_le_prefixCardIcc_div_floor (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, fun x ↦ prefixCardIcc_div_le_one S ⌊x⌋₊⟩

private lemma isBoundedUnder_ge_prefixCardIcc_div_floor (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, fun x ↦ prefixCardIcc_div_nonneg S ⌊x⌋₊⟩

private lemma isCoboundedUnder_le_prefixCardIcc_div_real (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ))
    (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      exact div_nonneg (Nat.cast_nonneg _) hx0)

private lemma isCoboundedUnder_ge_prefixCardIcc_div_real (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) :=
  Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (x := (1 : ℝ))
    (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hle : (prefixCardIcc S ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast prefixCardIcc_le S ⌊x⌋₊
      exact (div_le_one (by linarith)).mpr (hle.trans (Nat.floor_le (by linarith))))

private lemma tendsto_natFloor_atTop :
    Filter.Tendsto (Nat.floor : ℝ → ℕ) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun n ↦
    (Filter.eventually_ge_atTop (n : ℝ)).mono fun _ hx ↦ Nat.le_floor hx

private lemma limsup_comp_natFloor {f : ℕ → ℝ}
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f)
    (hc : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f)
    (hb_comp : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x : ℝ ↦ f ⌊x⌋₊))
    (hc_comp : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun x : ℝ ↦ f ⌊x⌋₊)) :
    Filter.limsup (fun x : ℝ ↦ f ⌊x⌋₊) Filter.atTop = Filter.limsup f Filter.atTop := by
  refine le_antisymm ?_ ?_
  · refine (Filter.limsup_le_iff hc_comp hb_comp).mpr fun y hy ↦ ?_
    exact tendsto_natFloor_atTop.eventually (Filter.eventually_lt_of_limsup_lt hy hb)
  · refine (Filter.limsup_le_iff hc hb).mpr fun y hy ↦ ?_
    have hev := tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_lt_of_limsup_lt hy hb_comp)
    exact hev.mono fun n hn ↦ by simpa using hn

private lemma liminf_comp_natFloor {f : ℕ → ℝ}
    (hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f)
    (hc : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f)
    (hb_comp : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun x : ℝ ↦ f ⌊x⌋₊))
    (hc_comp : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun x : ℝ ↦ f ⌊x⌋₊)) :
    Filter.liminf (fun x : ℝ ↦ f ⌊x⌋₊) Filter.atTop = Filter.liminf f Filter.atTop := by
  refine le_antisymm ?_ ?_
  · refine (Filter.le_liminf_iff hc hb).mpr fun y hy ↦ ?_
    have hev := tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_lt_of_lt_liminf hy hb_comp)
    exact hev.mono fun n hn ↦ by simpa using hn
  · refine (Filter.le_liminf_iff hc_comp hb_comp).mpr fun y hy ↦ ?_
    exact tendsto_natFloor_atTop.eventually (Filter.eventually_lt_of_lt_liminf hy hb)

/-- Continuous-$x$ characterization of `Dynamics.upperNaturalDensity`:
$\overline{d}(S) = \limsup_{x \to \infty,\, x \in \mathbb{R}} |S \cap [1, x]| / x$. -/
theorem Dynamics.upperNaturalDensity_eq_limsup_prefixCardIcc_div (S : Set ℕ) :
    Dynamics.upperNaturalDensity S =
      Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop := by
  rw [Dynamics.upperNaturalDensity_def]
  have hcomp :
      Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) Filter.atTop =
        Filter.limsup (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ)) Filter.atTop :=
    limsup_comp_natFloor
      (isBoundedUnder_prefixCardIcc_div S)
      (isCoboundedUnder_prefixCardIcc_div S)
      (isBoundedUnder_le_prefixCardIcc_div_floor S)
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun x ↦ prefixCardIcc_div_nonneg S ⌊x⌋₊)
  rw [← hcomp]
  have hdiff := tendsto_abs_prefixCardIcc_floor_div_sub_zero S
  refine le_antisymm ?_ ?_
  · have hadd :
        Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) Filter.atTop ≤
          Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop +
            Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) -
              (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop := by
      have hsub := hdiff.neg
      have heq : (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) =
          (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) +
            (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) -
              (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) := by
        ext x; simp only [Pi.add_apply]; ring
      rw [heq]
      exact limsup_add_le
        (isBoundedUnder_ge_prefixCardIcc_div_real S)
        (isBoundedUnder_le_prefixCardIcc_div_real S)
        (by
          refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (-1 : ℝ)) ?_
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
          have hnn := prefixCardIcc_div_nonneg S ⌊x⌋₊
          have hle : (prefixCardIcc S ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
            exact_mod_cast prefixCardIcc_le S ⌊x⌋₊
          have h1 : (prefixCardIcc S ⌊x⌋₊ : ℝ) / x ≤ 1 :=
            (div_le_one (by linarith)).mpr (hle.trans (Nat.floor_le (by linarith)))
          linarith)
        (by simpa [neg_sub] using hsub.isBoundedUnder_le)
    simpa [show Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) -
        (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop = 0 from by
      simpa [neg_sub] using hdiff.neg.limsup_eq] using hadd
  · have hadd :
        Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop ≤
          Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) Filter.atTop +
            Filter.limsup (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x -
              (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) Filter.atTop := by
      have heq : (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) =
          (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) +
            (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x -
              (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) := by
        ext x; simp only [Pi.add_apply]; ring
      rw [heq]
      exact limsup_add_le
        (isBoundedUnder_ge_prefixCardIcc_div_floor S)
        (isBoundedUnder_le_prefixCardIcc_div_floor S)
        (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (-1 : ℝ)) (by
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
          have hle1 := prefixCardIcc_div_le_one S ⌊x⌋₊
          have hnn : 0 ≤ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x :=
            div_nonneg (Nat.cast_nonneg _) (by linarith)
          linarith))
        hdiff.isBoundedUnder_le
    simpa [hdiff.limsup_eq] using hadd

/-- Discrete bridge equating `ProbabilityTheory.lowerAsymptoticDensity` with
`Filter.liminf (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ)) Filter.atTop`. -/
theorem ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div_nat (S : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity S =
      Filter.liminf (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ)) Filter.atTop := by
  rw [ProbabilityTheory.lowerAsymptoticDensity_def]
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦ ProbabilityTheory.natInitialDensity S N - (prefixCardIcc S N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [Real.norm_eq_abs, ProbabilityTheory.natInitialDensity_def,
      natInitialCount_eq_prefixCard_local, ← sub_div, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (abs_prefixCard_sub_prefixCardIcc_le_one S N) hN_pos.le
  have hb_ge1 := ProbabilityTheory.isBoundedUnder_ge_natInitialDensity S
  have hb_le1 := ProbabilityTheory.isBoundedUnder_le_natInitialDensity S
  have hb_ge2 : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ)) :=
    Filter.isBoundedUnder_of ⟨0, prefixCardIcc_div_nonneg S⟩
  have hb_le2 := isBoundedUnder_prefixCardIcc_div S
  refine le_antisymm ?_ ?_
  · have heq : (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ)) =
        ProbabilityTheory.natInitialDensity S +
          (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ) -
            ProbabilityTheory.natInitialDensity S N) := by
      ext N; simp only [Pi.add_apply]; ring
    have hle := le_liminf_add (u := ProbabilityTheory.natInitialDensity S)
      (v := fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ) -
        ProbabilityTheory.natInitialDensity S N)
      hb_ge1 hb_le1 (by simpa [neg_sub] using hdiff.neg.isBoundedUnder_ge)
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := (1 : ℝ)) fun N ↦ by
        have hle1 := prefixCardIcc_div_le_one S N
        have hnn := ProbabilityTheory.natInitialDensity_nonneg S N
        linarith)
    rw [← heq] at hle
    simpa [show Filter.liminf (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ) -
        ProbabilityTheory.natInitialDensity S N) Filter.atTop = 0 from by
      simpa [neg_sub] using hdiff.neg.liminf_eq] using hle
  · have heq : ProbabilityTheory.natInitialDensity S =
        (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ)) +
          (fun N : ℕ ↦ ProbabilityTheory.natInitialDensity S N -
            (prefixCardIcc S N : ℝ) / (N : ℝ)) := by
      ext N; simp only [Pi.add_apply]; ring
    have hle := le_liminf_add
      (u := fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ))
      (v := fun N : ℕ ↦ ProbabilityTheory.natInitialDensity S N -
        (prefixCardIcc S N : ℝ) / (N : ℝ))
      hb_ge2 hb_le2 hdiff.isBoundedUnder_ge
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := (1 : ℝ)) fun N ↦ by
        have hle1 := ProbabilityTheory.natInitialDensity_le_one S N
        have hnn := prefixCardIcc_div_nonneg S N
        linarith)
    rw [← heq] at hle
    simpa [hdiff.liminf_eq] using hle

/-- Continuous-$x$ characterization of `ProbabilityTheory.lowerAsymptoticDensity`:
$\underline{d}(S) = \liminf_{x \to \infty,\, x \in \mathbb{R}} |S \cap [1, x]| / x$. -/
theorem ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div (S : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity S =
      Filter.liminf (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop := by
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div_nat]
  have hcomp :
      Filter.liminf (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) Filter.atTop =
        Filter.liminf (fun N : ℕ ↦ (prefixCardIcc S N : ℝ) / (N : ℝ)) Filter.atTop :=
    liminf_comp_natFloor
      (Filter.isBoundedUnder_of ⟨0, prefixCardIcc_div_nonneg S⟩)
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop (prefixCardIcc_div_le_one S))
      (isBoundedUnder_ge_prefixCardIcc_div_floor S)
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun x ↦ prefixCardIcc_div_le_one S ⌊x⌋₊)
  rw [← hcomp]
  have hdiff := tendsto_abs_prefixCardIcc_floor_div_sub_zero S
  refine le_antisymm ?_ ?_
  · have heq : (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) =
        (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) +
          (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x -
            (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) := by
      ext x; simp only [Pi.add_apply]; ring
    have hle := le_liminf_add
      (u := fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ))
      (v := fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x -
        (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ))
      (isBoundedUnder_ge_prefixCardIcc_div_floor S)
      (isBoundedUnder_le_prefixCardIcc_div_floor S)
      hdiff.isBoundedUnder_ge
      (Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (x := (1 : ℝ)) (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hnn := prefixCardIcc_div_nonneg S ⌊x⌋₊
        have hle : (prefixCardIcc S ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
          exact_mod_cast prefixCardIcc_le S ⌊x⌋₊
        have h1 : (prefixCardIcc S ⌊x⌋₊ : ℝ) / x ≤ 1 :=
          (div_le_one (by linarith)).mpr (hle.trans (Nat.floor_le (by linarith)))
        linarith))
    rw [← heq] at hle
    simpa [hdiff.liminf_eq] using hle
  · have heq : (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) =
        (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) +
          (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) -
            (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) := by
      ext x; simp only [Pi.add_apply]; ring
    have hle := le_liminf_add
      (u := fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x)
      (v := fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) -
        (prefixCardIcc S ⌊x⌋₊ : ℝ) / x)
      (isBoundedUnder_ge_prefixCardIcc_div_real S)
      (isBoundedUnder_le_prefixCardIcc_div_real S)
      (by simpa [neg_sub] using hdiff.neg.isBoundedUnder_ge)
      (Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (x := (1 : ℝ)) (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hle1 := prefixCardIcc_div_le_one S ⌊x⌋₊
        have hnn : 0 ≤ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x :=
          div_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith))
    rw [← heq] at hle
    simpa [show Filter.liminf (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) -
        (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop = 0 from by
      simpa [neg_sub] using hdiff.neg.liminf_eq] using hle

/-- Equivalence between `ProbabilityTheory.HasAsymptoticDensity S d` and continuous-$x$
convergence $\lim_{x \to \infty,\, x \in \mathbb{R}} |S \cap [1, x]| / x = d$. -/
theorem ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div {S : Set ℕ} {d : ℝ} :
    ProbabilityTheory.HasAsymptoticDensity S d ↔
      Filter.Tendsto (fun x : ℝ ↦ (prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds d) := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper,
    ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div,
    Dynamics.upperNaturalDensity_eq_limsup_prefixCardIcc_div]
  constructor
  · rintro ⟨hl, hu⟩
    exact tendsto_of_le_liminf_of_limsup_le hl.symm.le hu.le
      (isBoundedUnder_le_prefixCardIcc_div_real S)
      (isBoundedUnder_ge_prefixCardIcc_div_real S)
  · intro ht
    exact ⟨ht.liminf_eq, ht.limsup_eq⟩

end RealDensityBridges

/-! ### 4. Fixed-Modulus Prime Number Theorem in Arithmetic Progressions -/

namespace Nat

/-- Fixed-modulus prime number theorem in arithmetic progressions in ratio form: for any fixed
modulus $q \ge 1$ and integer $u$ coprime to $q$,
$\pi(x; q, u) / \pi(\lfloor x \rfloor_+) \to 1 / \varphi(q)$ as $x \to \infty$. -/
theorem tendsto_primeCountingMod_div_primeCounting_floor {q : ℕ} (hq : 1 ≤ q) {u : ℤ}
    (hu : IsCoprime u (q : ℤ)) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Nat.primeCountingMod x q u : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds (1 / (q.totient : ℝ))) := by
  have hne : NeZero q := ⟨by omega⟩
  set r : ℕ := (u : ZMod q).val
  have hr_cast : (r : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val _
  have hr_mod : (r : ℤ) ≡ u [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    exact hr_cast
  have hr_unit : IsUnit (r : ZMod q) := by
    rcases hu with ⟨a, b, hab⟩
    have hz := congr_arg (Int.cast : ℤ → ZMod q) hab
    push_cast at hz
    rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at hz
    exact hr_cast.symm ▸ IsUnit.of_mul_eq_one (a : ZMod q) hz
  have hcard_eq : ∀ x : ℝ, 0 ≤ x →
      (Nat.primeCountingMod x q u : ℝ) =
        TauCeti.primeCount ℚ
          {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal % q = r % q}
          x := by
    classical
    intro x hx
    rw [Nat.primeCountingMod_def, TauCeti.primeCount_eq_card]
    congr 1
    symm
    refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hv ⊢
      have hle : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
        (TauCeti.mem_normLE
          (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mp hv.1
      have hp : (Ideal.absNorm v.asIdeal).Prime := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator v
      have hmod : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≡ u [ZMOD q] :=
        (Int.natCast_modEq_iff.mpr hv.2).trans hr_mod
      exact ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hle⟩, hp, hmod⟩
    · intro v₁ _ v₂ _ heq
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at heq
      have hpeq : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₁ =
          Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₂ := Subtype.ext heq
      exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective hpeq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2.1
      refine ⟨v, Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE
        (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦
          Ideal.absNorm w.asIdeal)).mpr ?_, ?_⟩, hv⟩
      · rw [hv]
        exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx)
      · change Ideal.absNorm v.asIdeal % q = r % q
        rw [hv]
        exact Int.natCast_modEq_iff.mp (hp.2.2.trans hr_mod.symm)
  have ht_num : Filter.Tendsto
      (fun x : ℝ ↦ (Nat.primeCountingMod x q u : ℝ) / (x / Real.log x))
      Filter.atTop (nhds (1 / (q.totient : ℝ))) := by
    refine (NumberField.Chebotarev.tendsto_primeCount_primesCongruent q r hr_unit).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [hcard_eq x hx]
  have ht_div := ht_num.div Nat.tendsto_primeCounting_floor_div_div_log one_ne_zero
  rw [div_one] at ht_div
  refine ht_div.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hden_ne : x / Real.log x ≠ 0 := (_root_.div_pos hx_pos hlog_pos).ne'
  exact div_div_div_cancel_right₀ hden_ne _ _

end Nat
