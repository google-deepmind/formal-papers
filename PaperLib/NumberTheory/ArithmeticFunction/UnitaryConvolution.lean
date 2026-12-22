module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.Data.Nat.ExactDivisor

import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Exact Divisors, Cohen's Unitary Convolution Algebra, and Unitary Totient

For $n \ge 1$, a divisor $d \mid n$ is *unitary* (or *exact*) when $\gcd(d, n / d) = 1$, collecting
the full prime power $p^{v_p(n)}$ of each prime dividing it. Building on
`TauCeti.Nat.IsExactDivisor`, `TauCeti.Nat.prodPrimePow`, and
`TauCeti.Nat.ExactDivisor.primeFactorsEquiv`, this module develops unitary divisor combinatorics,
Eckford Cohen's unitary convolution algebra on `ArithmeticFunction R`, unitary Möbius inversion,
unitary divisor power sums, and Cohen's unitary totient function:

1. **Unitary divisors and powerset bijection**: defines `Nat.unitaryDivisors` ($\mathcal{D}^*(n)$)
   and `Nat.unitaryDivisorsAntidiagonal` ($\mathcal{A}^*(n)$), bridges $n \neq 0$ membership to
   `TauCeti.Nat.IsExactDivisor`, constructs `Nat.unitaryDivisorsEquivPowersetPrimeFactors`, deduces
   $\#\mathcal{D}^*(n) = 2^{\omega(n)}$, characterizes squarefreeness via
   $\mathcal{D}^*(n) = \mathcal{D}(n)$, and evaluates $\mathcal{D}^*(p^k)$ and $\mathcal{A}^*(p^k)$.
2. **Cohen's unitary convolution algebra**: defines `ArithmeticFunction.unitaryMul`
   ($f \circledast g$, scoped infix `⊛`), proves its semiring, commutativity, scalar, and cast laws,
   equips `ArithmeticFunction.UnitaryAlgebra R` with `Semiring`, `CommSemiring`, `Ring`, `CommRing`,
   and `Algebra` instances, proves agreement with Dirichlet convolution on squarefree inputs, and
   proves multiplicativity preservation with $(f \circledast g)(p^k) = f(p^k) + g(p^k)$ ($k \ge 1$).
3. **Unitary Möbius, unitary divisor sums, and unitary totient**: defines
   `ArithmeticFunction.unitaryMoebius` ($\mu^*$), `ArithmeticFunction.unitarySigma` ($\sigma_k^*$),
   `Nat.unitaryGcd` ($(a, n)_*$), and `ArithmeticFunction.unitaryTotient` ($\varphi^*$), proving
   $\mu^* \circledast \zeta = \zeta \circledast \mu^* = 1$, unitary Möbius inversion, closed forms
   for $\sigma_k^*$, divisibility-greatest characterization of $(a, n)_*$,
   $\varphi^* \circledast \zeta = \mathrm{id}$, $\varphi^* = \mathrm{id} \circledast \mu^*$,
   multiplicativity, $\varphi^*(p^r) = p^r - 1$, the prime-factor product formula, and agreement
   with Euler's totient $\varphi$ on squarefree integers.

## Main declarations

- `Nat.unitaryDivisors`, `Nat.unitaryDivisorsAntidiagonal`, `Nat.card_unitaryDivisors`,
  `Nat.mem_unitaryDivisors_iff_isExactDivisor`, `Nat.unitaryDivisorsEquivPowersetPrimeFactors`,
  `Nat.unitaryDivisors_eq_divisors_iff_squarefree`, `Nat.unitaryDivisors_prime_pow`,
  `Nat.unitaryDivisorsAntidiagonal_prime_pow`.
- `ArithmeticFunction.unitaryMul`, `ArithmeticFunction.UnitaryAlgebra`,
  `ArithmeticFunction.unitaryMul_assoc`, `ArithmeticFunction.unitaryMul_comm`,
  `ArithmeticFunction.unitaryMul_apply_of_squarefree`, `ArithmeticFunction.unitaryMul_zeta_apply`,
  `ArithmeticFunction.IsMultiplicative.unitaryMul`,
  `ArithmeticFunction.IsMultiplicative.unitaryMul_apply_prime_pow`.
- `ArithmeticFunction.unitaryMoebius`, `ArithmeticFunction.isMultiplicative_unitaryMoebius`,
  `ArithmeticFunction.unitaryMoebius_unitaryMul_zeta`, `ArithmeticFunction.unitarySigma`,
  `ArithmeticFunction.eq_unitaryMul_zeta_iff_eq_unitaryMul_unitaryMoebius`,
  `ArithmeticFunction.isMultiplicative_unitarySigma`, `ArithmeticFunction.unitarySigma_zero_apply`,
  `ArithmeticFunction.unitarySigma_apply_prime_pow`.
- `Nat.unitaryGcd`, `Nat.dvd_unitaryGcd_iff`, `Nat.mem_unitaryDivisors_unitaryGcd_iff`,
  `ArithmeticFunction.unitaryTotient`, `ArithmeticFunction.unitaryTotient_unitaryMul_zeta`,
  `ArithmeticFunction.coe_unitaryTotient_int_eq_id_unitaryMul_unitaryMoebius`,
  `ArithmeticFunction.isMultiplicative_unitaryTotient`,
  `ArithmeticFunction.unitaryTotient_apply_prime_pow`,
  `ArithmeticFunction.unitaryTotient_eq_prod_primeFactors`,
  `ArithmeticFunction.unitaryTotient_eq_totient_of_squarefree`.

## References

* Octavio A. Agustín-Aquino, *Wang-Sun Formula in
  $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$*, arXiv:2207.14495 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.omega ArithmeticFunction.Omega

/-! ### Unitary divisors, exact-divisor bijection, and unitary greatest common divisor -/

namespace Nat

/-- Finite set $\mathcal{D}^*(n)$ of unitary (exact) divisors of $n$ (empty when $n = 0$). -/
def unitaryDivisors (n : ℕ) : Finset ℕ := {d ∈ n.divisors | d.Coprime (n / d)}

/-- Unfolded `Finset.filter` definition of `Nat.unitaryDivisors`. -/
theorem unitaryDivisors_def (n : ℕ) :
    n.unitaryDivisors = {d ∈ n.divisors | d.Coprime (n / d)} := by rfl

/-- Membership in `n.unitaryDivisors` is equivalent to `d ∣ n`, `d.Coprime (n / d)`, and
`n ≠ 0`. -/
@[simp, grind =] theorem mem_unitaryDivisors {n d : ℕ} :
    d ∈ n.unitaryDivisors ↔ d ∣ n ∧ d.Coprime (n / d) ∧ n ≠ 0 := by
  rw [unitaryDivisors_def, mem_filter, mem_divisors]; tauto

/-- At $n = 0$, $\mathcal{D}^*(0) = \emptyset$. -/
@[simp] theorem unitaryDivisors_zero : unitaryDivisors 0 = ∅ := by ext; simp

/-- At $n = 1$, $\mathcal{D}^*(1) = \{1\}$. -/
@[simp] theorem unitaryDivisors_one : unitaryDivisors 1 = {1} := by
  ext d; simp only [mem_unitaryDivisors, dvd_one, mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, Nat.coprime_one_left _, one_ne_zero⟩⟩

/-- For $n \neq 0$, `d ∈ n.unitaryDivisors` iff `TauCeti.Nat.IsExactDivisor d n`. -/
theorem mem_unitaryDivisors_iff_isExactDivisor {n d : ℕ} (hn : n ≠ 0) :
    d ∈ n.unitaryDivisors ↔ TauCeti.Nat.IsExactDivisor d n := by
  rw [mem_unitaryDivisors, TauCeti.Nat.isExactDivisor_iff, and_iff_left hn]

/-- Finite set $\mathcal{A}^*(n)$ of coprime divisor pairs multiplying to $n$. -/
def unitaryDivisorsAntidiagonal (n : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ n.divisorsAntidiagonal | p.1.Coprime p.2}

/-- Unfolded `Finset.filter` definition of `Nat.unitaryDivisorsAntidiagonal`. -/
theorem unitaryDivisorsAntidiagonal_def (n : ℕ) :
    n.unitaryDivisorsAntidiagonal = {p ∈ n.divisorsAntidiagonal | p.1.Coprime p.2} := by rfl

/-- Membership in `n.unitaryDivisorsAntidiagonal` is equivalent to `p.1 * p.2 = n`,
`p.1.Coprime p.2`, and `n ≠ 0`. -/
@[simp, grind =] theorem mem_unitaryDivisorsAntidiagonal {n : ℕ} {p : ℕ × ℕ} :
    p ∈ n.unitaryDivisorsAntidiagonal ↔ p.1 * p.2 = n ∧ p.1.Coprime p.2 ∧ n ≠ 0 := by
  rw [unitaryDivisorsAntidiagonal_def, mem_filter, mem_divisorsAntidiagonal]; tauto

/-- At $n = 0$, $\mathcal{A}^*(0) = \emptyset$. -/
@[simp] theorem unitaryDivisorsAntidiagonal_zero : unitaryDivisorsAntidiagonal 0 = ∅ := by ext; simp

/-- At $n = 1$, $\mathcal{A}^*(1) = \{(1, 1)\}$. -/
@[simp] theorem unitaryDivisorsAntidiagonal_one : unitaryDivisorsAntidiagonal 1 = {(1, 1)} := by
  ext ⟨a, b⟩; simp only [mem_unitaryDivisorsAntidiagonal, mul_eq_one, mem_singleton, Prod.mk.injEq]
  exact ⟨fun h ↦ h.1, fun ⟨ha, hb⟩ ↦ by
    subst ha hb; exact ⟨⟨rfl, rfl⟩, Nat.coprime_one_left 1, one_ne_zero⟩⟩

/-- `Nat.unitaryDivisorsAntidiagonal` is symmetric under swapping pair coordinates. -/
theorem swap_mem_unitaryDivisorsAntidiagonal {n : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ n.unitaryDivisorsAntidiagonal ↔ p ∈ n.unitaryDivisorsAntidiagonal := by
  simp [mul_comm, coprime_comm]

/-- Product over `n.unitaryDivisorsAntidiagonal` rewritten over `n.unitaryDivisors`. -/
@[to_additive /-- Sum over `n.unitaryDivisorsAntidiagonal` rewritten over `n.unitaryDivisors`. -/]
theorem prod_unitaryDivisorsAntidiagonal {M : Type*} [CommMonoid M] (f : ℕ → ℕ → M) {n : ℕ} :
    ∏ p ∈ n.unitaryDivisorsAntidiagonal, f p.1 p.2 = ∏ d ∈ n.unitaryDivisors, f d (n / d) := by
  have hmap : n.unitaryDivisors.map ⟨fun d ↦ (d, n / d), fun _ _ ↦ congr_arg Prod.fst⟩ =
      n.unitaryDivisorsAntidiagonal := by
    ext ⟨a, b⟩
    simp only [mem_map, mem_unitaryDivisors, Prod.ext_iff, mem_unitaryDivisorsAntidiagonal]
    refine ⟨fun ⟨d, ⟨hd, hcop, hn⟩, ha, hb⟩ ↦ ?_, fun ⟨rfl, hcop, hn⟩ ↦ ?_⟩
    · subst ha hb; exact ⟨Nat.mul_div_cancel' hd, hcop, hn⟩
    · have hdiv : a * b / a = b := Nat.mul_div_cancel_left b (left_ne_zero_of_mul hn).bot_lt
      exact ⟨a, ⟨⟨b, rfl⟩, hdiv.symm ▸ hcop, hn⟩, rfl, hdiv⟩
  rw [← hmap, Finset.prod_map]; rfl

/-- Explicit bijection between `n.unitaryDivisors` ($n \neq 0$) and `n.primeFactors.powerset`,
sending $d \mapsto \mathcal{P}(d)$ with inverse $S \mapsto \prod_{p \in S} p^{v_p(n)}$
(`TauCeti.Nat.prodPrimePow`), built via `TauCeti.Nat.ExactDivisor.primeFactorsEquiv`. -/
def unitaryDivisorsEquivPowersetPrimeFactors {n : ℕ} (hn : n ≠ 0) :
    n.unitaryDivisors ≃ n.primeFactors.powerset :=
  Equiv.trans ⟨fun d ↦ ⟨d.val, (mem_unitaryDivisors_iff_isExactDivisor hn).mp d.property⟩,
      fun Q ↦ ⟨Q.val, (mem_unitaryDivisors_iff_isExactDivisor hn).mpr Q.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ <|
    (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm)

/-- The forward map of `unitaryDivisorsEquivPowersetPrimeFactors` sends a unitary divisor `d` to
`d.1.primeFactors`. -/
@[simp, grind =]
theorem coe_unitaryDivisorsEquivPowersetPrimeFactors {n : ℕ} (hn : n ≠ 0) (d : n.unitaryDivisors) :
    ((unitaryDivisorsEquivPowersetPrimeFactors hn d : n.primeFactors.powerset) : Finset ℕ) =
      d.val.primeFactors := by simp [unitaryDivisorsEquivPowersetPrimeFactors]

/-- The inverse map of `unitaryDivisorsEquivPowersetPrimeFactors` sends a subset `S` of prime
factors to `TauCeti.Nat.prodPrimePow n S.1`. -/
@[simp, grind =]
theorem coe_unitaryDivisorsEquivPowersetPrimeFactors_symm {n : ℕ} (hn : n ≠ 0)
    (S : n.primeFactors.powerset) :
    ((unitaryDivisorsEquivPowersetPrimeFactors hn).symm S : ℕ) =
      TauCeti.Nat.prodPrimePow n S.val := by simp [unitaryDivisorsEquivPowersetPrimeFactors]

/-- For $n \ge 1$, the number of unitary divisors of $n$ is $2^{\omega(n)}$. -/
theorem card_unitaryDivisors {n : ℕ} (hn : n ≠ 0) : #n.unitaryDivisors = 2 ^ ω n := by
  rw [← Fintype.card_coe, Fintype.card_congr (unitaryDivisorsEquivPowersetPrimeFactors hn),
    Fintype.card_coe, card_powerset, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- For $n \ge 1$, $\mathcal{D}^*(n) = \mathcal{D}(n)$ if and only if $n$ is squarefree. -/
theorem unitaryDivisors_eq_divisors_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    n.unitaryDivisors = n.divisors ↔ Squarefree n := by
  refine ⟨fun h ↦ Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpsq ↦ ?_, fun hsq ↦ ?_⟩
  · have hpmem : p ∈ n.divisors := mem_divisors.mpr ⟨(dvd_mul_left p p).trans hpsq, hn⟩
    rw [← h, mem_unitaryDivisors_iff_isExactDivisor hn] at hpmem
    exact hpmem.not_sq_dvd hp.ne_one (sq p ▸ hpsq)
  · ext d; simp only [mem_unitaryDivisors, mem_divisors]
    exact ⟨fun ⟨hd, _, hn0⟩ ↦ ⟨hd, hn0⟩, fun ⟨hd, hn0⟩ ↦
      ⟨hd, Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hd).symm ▸ hsq), hn0⟩⟩

/-- On squarefree `n`, `n.unitaryDivisorsAntidiagonal = n.divisorsAntidiagonal`. -/
theorem unitaryDivisorsAntidiagonal_eq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    n.unitaryDivisorsAntidiagonal = n.divisorsAntidiagonal := by
  ext ⟨a, b⟩; simp only [mem_unitaryDivisorsAntidiagonal, mem_divisorsAntidiagonal]
  exact ⟨fun ⟨hab, _, hn0⟩ ↦ ⟨hab, hn0⟩,
    fun ⟨hab, hn0⟩ ↦ ⟨hab, Nat.coprime_of_squarefree_mul (hab.symm ▸ hn), hn0⟩⟩

/-- At a positive prime power $p^k$ ($k \ge 1$), the unitary divisors are $\{1, p^k\}$. -/
theorem unitaryDivisors_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).unitaryDivisors = {1, p ^ k} := by
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  ext d; simp only [mem_unitaryDivisors_iff_isExactDivisor hpk0, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases (Nat.dvd_prime_pow hp).mp h.dvd with ⟨j, _, rfl⟩
    have hfp := ((TauCeti.Nat.isExactDivisor_iff_factorization hpk0).mp h).2 p
    rw [hp.factorization_pow, hp.factorization_pow, Finsupp.single_eq_same,
      Finsupp.single_eq_same] at hfp
    rcases hfp with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    exacts [TauCeti.Nat.isExactDivisor_one, TauCeti.Nat.isExactDivisor_self hpk0]

/-- At a prime power $p^k$ ($k \ge 1$), $\mathcal{A}^*(p^k) = \{(1, p^k), (p^k, 1)\}$. -/
theorem unitaryDivisorsAntidiagonal_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).unitaryDivisorsAntidiagonal = {(1, p ^ k), (p ^ k, 1)} := by
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  ext ⟨a, b⟩; simp only [mem_unitaryDivisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  refine ⟨fun ⟨hab, hcop, _⟩ ↦ ?_, ?_⟩
  · have ha0 : 0 < a := (left_ne_zero_of_mul (hab.symm ▸ hpk0)).bot_lt
    have ha : a ∈ (p ^ k).unitaryDivisors :=
      mem_unitaryDivisors.mpr ⟨⟨b, hab.symm⟩, by rwa [← hab, Nat.mul_div_cancel_left b ha0], hpk0⟩
    rcases Finset.mem_insert.mp (unitaryDivisors_prime_pow hp hk ▸ ha) with rfl | ha_eq
    · exact Or.inl ⟨rfl, by simpa using hab⟩
    · rw [Finset.mem_singleton.mp ha_eq] at hab ⊢
      exact Or.inr ⟨rfl, by nlinarith [pow_pos hp.pos k]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨one_mul _, Nat.coprime_one_left _, hpk0⟩, ⟨mul_one _, Nat.coprime_one_right _, hpk0⟩]

/-- For $n \neq 0$ and $a \in \mathbb{N}$, $\{d \in \mathcal{D}^*(n) : d \mid a\}$ is nonempty. -/
theorem filter_dvd_unitaryDivisors_nonempty (a : ℕ) {n : ℕ} (hn : n ≠ 0) :
    {d ∈ n.unitaryDivisors | d ∣ a}.Nonempty := ⟨1, mem_filter.mpr ⟨by simp [hn], one_dvd a⟩⟩

/-- Unitary gcd $(a, n)_*$: $0$ at $n = 0$, and $\max\{d \in \mathcal{D}^*(n) : d \mid a\}$ for
$n \ge 1$. -/
def unitaryGcd (a n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else ({d ∈ n.unitaryDivisors | d ∣ a}).max' (filter_dvd_unitaryDivisors_nonempty a hn)

/-- Unfolded conditional definition of `Nat.unitaryGcd`. -/
theorem unitaryGcd_def (a n : ℕ) : unitaryGcd a n = if hn : n = 0 then 0
    else ({d ∈ n.unitaryDivisors | d ∣ a}).max' (filter_dvd_unitaryDivisors_nonempty a hn) := by rfl

/-- By definition, $(a, 0)_* = 0$. -/
@[simp] theorem unitaryGcd_zero_right (a : ℕ) : unitaryGcd a 0 = 0 := dite_eq_left rfl

private theorem unitaryGcd_mem_filter_dvd (a : ℕ) {n : ℕ} (hn : n ≠ 0) :
    unitaryGcd a n ∈ {d ∈ n.unitaryDivisors | d ∣ a} := by
  rw [unitaryGcd_def, dite_eq_right hn]; exact max'_mem _ _

/-- For $n \neq 0$, $(a, n)_*$ is a unitary divisor of $n$. -/
theorem unitaryGcd_mem_unitaryDivisors (a : ℕ) {n : ℕ} (hn : n ≠ 0) :
    unitaryGcd a n ∈ n.unitaryDivisors := (mem_filter.mp (unitaryGcd_mem_filter_dvd a hn)).1

private theorem isExactDivisor_unitaryGcd (a : ℕ) {n : ℕ} (hn : n ≠ 0) :
    TauCeti.Nat.IsExactDivisor (unitaryGcd a n) n :=
  (mem_unitaryDivisors_iff_isExactDivisor hn).mp (unitaryGcd_mem_unitaryDivisors a hn)

/-- For $n \neq 0$, $(a, n)_*$ divides $a$. -/
theorem unitaryGcd_dvd_left {a n : ℕ} (hn : n ≠ 0) : unitaryGcd a n ∣ a :=
  (mem_filter.mp (unitaryGcd_mem_filter_dvd a hn)).2

/-- For all $a, n \in \mathbb{N}$, $(a, n)_*$ divides $n$. -/
theorem unitaryGcd_dvd_right (a n : ℕ) : unitaryGcd a n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  exact (isExactDivisor_unitaryGcd a hn).dvd

/-- For $d \in \mathcal{D}^*(n)$, $d \mid (a, n)_*$ if and only if $d \mid a$. -/
theorem dvd_unitaryGcd_iff {a n d : ℕ} (hd : d ∈ n.unitaryDivisors) :
    d ∣ unitaryGcd a n ↔ d ∣ a := by
  have hn : n ≠ 0 := (mem_unitaryDivisors.mp hd).2.2
  refine ⟨fun h ↦ h.trans (unitaryGcd_dvd_left hn), fun hda ↦ ?_⟩
  have hlcm_ex := ((mem_unitaryDivisors_iff_isExactDivisor hn).mp hd).lcm
    (isExactDivisor_unitaryGcd a hn)
  have hlcm_mem : d.lcm (unitaryGcd a n) ∈ {x ∈ n.unitaryDivisors | x ∣ a} :=
    mem_filter.mpr ⟨(mem_unitaryDivisors_iff_isExactDivisor hn).mpr hlcm_ex,
      Nat.lcm_dvd hda (unitaryGcd_dvd_left hn)⟩
  have hlcm_le : d.lcm (unitaryGcd a n) ≤ unitaryGcd a n := by
    conv_rhs => rw [unitaryGcd_def, dite_eq_right hn]
    exact le_max' _ _ hlcm_mem
  have heq : d.lcm (unitaryGcd a n) = unitaryGcd a n :=
    Nat.le_antisymm hlcm_le (Nat.le_of_dvd hlcm_ex.pos (Nat.dvd_lcm_right d _))
  exact heq ▸ Nat.dvd_lcm_left d (unitaryGcd a n)

/-- Unitary divisors of $(a, n)_*$ are precisely the unitary divisors of $n$ that divide $a$. -/
theorem mem_unitaryDivisors_unitaryGcd_iff {a n d : ℕ} :
    d ∈ (unitaryGcd a n).unitaryDivisors ↔ d ∈ n.unitaryDivisors ∧ d ∣ a := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hg_ex := isExactDivisor_unitaryGcd a hn
  rw [mem_unitaryDivisors_iff_isExactDivisor hg_ex.ne_zero]
  refine ⟨fun hd ↦ ?_, fun ⟨hd, hda⟩ ↦ ?_⟩
  · have hdn : d ∣ n := hd.dvd.trans hg_ex.dvd
    have hdiv : n / d = (n / unitaryGcd a n) * (unitaryGcd a n / d) :=
      Nat.eq_of_mul_eq_mul_left hd.pos <| by
        rw [Nat.mul_div_cancel' hdn, ← mul_assoc, mul_comm d, mul_assoc,
          Nat.mul_div_cancel' hd.dvd, Nat.div_mul_cancel hg_ex.dvd]
    exact ⟨(mem_unitaryDivisors_iff_isExactDivisor hn).mpr ⟨hdn,
      hdiv ▸ (hg_ex.coprime.coprime_dvd_left hd.dvd).mul_right hd.coprime⟩,
      hd.dvd.trans (unitaryGcd_dvd_left hn)⟩
  · have hdg : d ∣ unitaryGcd a n := (dvd_unitaryGcd_iff hd).mpr hda
    obtain ⟨hdn, hcop, _⟩ := mem_unitaryDivisors.mp hd
    obtain ⟨k, hk⟩ := hg_ex.dvd
    have hd_pos : 0 < d := ((mem_unitaryDivisors_iff_isExactDivisor hn).mp hd).pos
    exact ⟨hdg, hcop.coprime_dvd_right ⟨k, Nat.eq_of_mul_eq_mul_left hd_pos <|
      (Nat.mul_div_cancel' hdn).trans (hk.trans (by rw [← mul_assoc, Nat.mul_div_cancel' hdg]))⟩⟩

private theorem isExactDivisor_mul_of_coprime {d m a b : ℕ} (hab : a.Coprime b)
    (hd : TauCeti.Nat.IsExactDivisor d a) (hm : TauCeti.Nat.IsExactDivisor m b) :
    TauCeti.Nat.IsExactDivisor (d * m) (a * b) :=
  ⟨mul_dvd_mul hd.dvd hm.dvd, (Nat.div_mul_div_comm hd.dvd hm.dvd) ▸
    (hd.coprime.mul_right
      ((hab.coprime_dvd_left hd.dvd).coprime_dvd_right (Nat.div_dvd_of_dvd hm.dvd))).mul_left
      (((hab.symm.coprime_dvd_left hm.dvd).coprime_dvd_right
        (Nat.div_dvd_of_dvd hd.dvd)).mul_right hm.coprime)⟩

private theorem exists_mul_of_isExactDivisor_mul {x a b : ℕ} (hab : a.Coprime b)
    (hx : TauCeti.Nat.IsExactDivisor x (a * b)) :
    ∃ d m, TauCeti.Nat.IsExactDivisor d a ∧ TauCeti.Nat.IsExactDivisor m b ∧ x = d * m := by
  set d := x.gcd a; set m := x.gcd b
  have hx_eq : d * m = x := by rw [← hab.gcd_mul x, Nat.gcd_eq_left hx.dvd]
  have hcop : (d * m).Coprime ((a / d) * (b / m)) := by
    rw [Nat.div_mul_div_comm (Nat.gcd_dvd_right x a) (Nat.gcd_dvd_right x b), hx_eq]
    exact hx.coprime
  obtain ⟨hcop_d, hcop_m⟩ := Nat.coprime_mul_iff_left.mp hcop
  exact ⟨d, m, ⟨Nat.gcd_dvd_right x a, (Nat.coprime_mul_iff_right.mp hcop_d).1⟩,
    ⟨Nat.gcd_dvd_right x b, (Nat.coprime_mul_iff_right.mp hcop_m).2⟩, hx_eq.symm⟩

/-- Fiber characterization of `Nat.unitaryGcd` for `d ∈ n.unitaryDivisors` and `a < n`. -/
theorem unitaryGcd_eq_iff {a n d : ℕ} (hd : d ∈ n.unitaryDivisors) (ha : a < n) :
    unitaryGcd a n = d ↔ ∃ b < n / d, a = d * b ∧ unitaryGcd b (n / d) = 1 := by
  obtain ⟨hdn_dvd, hcop, hn0⟩ := mem_unitaryDivisors.mp hd
  have hd_ex : TauCeti.Nat.IsExactDivisor d n := ⟨hdn_dvd, hcop⟩
  set m := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' hdn_dvd
  have hm0 : m ≠ 0 := right_ne_zero_of_mul (hdm.symm ▸ hn0)
  refine ⟨fun hg_eq_d ↦ ?_, ?_⟩
  · obtain ⟨b, hb_eq⟩ : d ∣ a := hg_eq_d ▸ unitaryGcd_dvd_left hn0
    refine ⟨b, Nat.lt_of_mul_lt_mul_left (a := d) (by rwa [← hb_eq, hdm]), hb_eq, ?_⟩
    have hu_ex := isExactDivisor_unitaryGcd b hm0
    have hdu_ex := hdm ▸ isExactDivisor_mul_of_coprime hcop
      (TauCeti.Nat.isExactDivisor_self hd_ex.ne_zero) hu_ex
    have hdu_g : d * unitaryGcd b m ∣ unitaryGcd a n :=
      (dvd_unitaryGcd_iff ((mem_unitaryDivisors_iff_isExactDivisor hn0).mpr hdu_ex)).mpr
        (hb_eq ▸ mul_dvd_mul_left d (unitaryGcd_dvd_left hm0))
    rw [hg_eq_d] at hdu_g
    exact Nat.le_antisymm
      (Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd hd_ex.pos hdu_g).trans_eq (mul_one d).symm)
        hd_ex.pos) hu_ex.pos
  · rintro ⟨b, _, rfl, hb1⟩
    have hg_dm : TauCeti.Nat.IsExactDivisor (unitaryGcd (d * b) n) (d * m) :=
      hdm.symm ▸ isExactDivisor_unitaryGcd (d * b) hn0
    obtain ⟨d', m', hd'_ex, hm'_ex, hg_eq⟩ := exists_mul_of_isExactDivisor_mul hcop hg_dm
    have hm'_db : m' ∣ d * b := (dvd_mul_left m' d').trans (hg_eq ▸ unitaryGcd_dvd_left hn0)
    have hm'_b : m' ∣ b := (hcop.coprime_dvd_right hm'_ex.dvd).symm.dvd_of_dvd_mul_left hm'_db
    have hm'1 : m' = 1 := Nat.dvd_one.mp <| hb1 ▸
      (dvd_unitaryGcd_iff ((mem_unitaryDivisors_iff_isExactDivisor hm0).mpr hm'_ex)).mpr hm'_b
    exact Nat.dvd_antisymm (by rw [hg_eq, hm'1, mul_one]; exact hd'_ex.dvd)
      ((dvd_unitaryGcd_iff hd).mpr (dvd_mul_right d b))

end Nat

/-! ### Cohen's unitary convolution algebra and prime-power additivity -/

namespace ArithmeticFunction

/-- Cohen's unitary convolution $f \circledast g$ over a semiring $R$. -/
def unitaryMul {R : Type*} [Semiring R] (f g : ArithmeticFunction R) : ArithmeticFunction R where
  toFun n := ∑ x ∈ n.unitaryDivisorsAntidiagonal, f x.1 * g x.2
  map_zero' := by simp

/-- Scoped infix notation `f ⊛ g` for `ArithmeticFunction.unitaryMul f g`. -/
scoped[ArithmeticFunction.Unitary] infixl:70 " ⊛ " => ArithmeticFunction.unitaryMul

open scoped ArithmeticFunction.Unitary

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.unitaryMul`. -/
theorem unitaryMul_def {R : Type*} [Semiring R] (f g : ArithmeticFunction R) :
    f ⊛ g = ⟨fun n ↦ ∑ x ∈ n.unitaryDivisorsAntidiagonal, f x.1 * g x.2, by simp⟩ := by rfl

/-- Pointwise evaluation of unitary convolution `(f ⊛ g) n` as a sum over
`n.unitaryDivisorsAntidiagonal`. -/
@[simp, grind =] theorem unitaryMul_apply {R : Type*} [Semiring R]
    {f g : ArithmeticFunction R} {n : ℕ} :
    (f ⊛ g) n = ∑ x ∈ n.unitaryDivisorsAntidiagonal, f x.1 * g x.2 := by rfl

section UnitaryMulSemiring

variable {R : Type*} [Semiring R]

/-- Right zero absorption for unitary convolution: $f \circledast 0 = 0$. -/
@[simp] theorem unitaryMul_zero (f : ArithmeticFunction R) : f ⊛ 0 = 0 := by ext n; simp

/-- Left zero absorption for unitary convolution: $0 \circledast f = 0$. -/
@[simp] theorem zero_unitaryMul (f : ArithmeticFunction R) : 0 ⊛ f = 0 := by ext n; simp

/-- Left distributivity of unitary convolution over addition. -/
theorem unitaryMul_add (f g h : ArithmeticFunction R) : f ⊛ (g + h) = f ⊛ g + f ⊛ h := by
  ext; simp [mul_add, sum_add_distrib]

/-- Right distributivity of unitary convolution over addition. -/
theorem add_unitaryMul (f g h : ArithmeticFunction R) : (f + g) ⊛ h = f ⊛ h + g ⊛ h := by
  ext n; simp [add_mul, sum_add_distrib]

/-- Left identity law for unitary convolution: $1 \circledast f = f$. -/
@[simp] theorem one_unitaryMul (f : ArithmeticFunction R) : 1 ⊛ f = f := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [unitaryMul_apply]
  refine (Finset.sum_eq_single (1, n) ?_ ?_).trans (by simp)
  · rintro ⟨a, b⟩ hab hne; rw [Nat.mem_unitaryDivisorsAntidiagonal] at hab
    simp [show a ≠ 1 from fun ha ↦ hne (Prod.ext ha (by simpa [ha] using hab.1))]
  · exact fun hnot ↦ (hnot (Nat.mem_unitaryDivisorsAntidiagonal.mpr
      ⟨one_mul n, Nat.coprime_one_left n, hn⟩)).elim

/-- Right identity law for unitary convolution: $f \circledast 1 = f$. -/
@[simp] theorem unitaryMul_one (f : ArithmeticFunction R) : f ⊛ 1 = f := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [unitaryMul_apply]
  refine (Finset.sum_eq_single (n, 1) ?_ ?_).trans (by simp)
  · rintro ⟨a, b⟩ hab hne; rw [Nat.mem_unitaryDivisorsAntidiagonal] at hab
    simp [show b ≠ 1 from fun hb ↦ hne (Prod.ext (by simpa [hb] using hab.1) hb)]
  · exact fun hnot ↦ (hnot (Nat.mem_unitaryDivisorsAntidiagonal.mpr
      ⟨mul_one n, Nat.coprime_one_right n, hn⟩)).elim

/-- Associativity of unitary convolution over any semiring $R$. -/
theorem unitaryMul_assoc (f g h : ArithmeticFunction R) : (f ⊛ g) ⊛ h = f ⊛ (g ⊛ h) := by
  ext n; simp only [unitaryMul_apply, sum_mul, mul_sum, sum_sigma']
  refine Finset.sum_nbij'
    (fun ⟨⟨_, c⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b * c), (b, c)⟩)
    (fun ⟨⟨a, _⟩, ⟨b, c⟩⟩ ↦ ⟨(a * b, c), (a, b)⟩) ?_ ?_ ?_ ?_
    (fun ⟨⟨_, c⟩, ⟨a, b⟩⟩ _ ↦ mul_assoc (f a) (g b) (h c))
  · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ habc
    rw [mem_sigma, Nat.mem_unitaryDivisorsAntidiagonal,
      Nat.mem_unitaryDivisorsAntidiagonal] at habc ⊢
    obtain ⟨⟨habc_eq, hab_c, hn0⟩, ⟨hab_eq, ha_b, _⟩⟩ := habc
    dsimp only at habc_eq hab_c hab_eq ha_b ⊢; subst hab_eq
    obtain ⟨hac, hbc⟩ := Nat.coprime_mul_iff_left.mp hab_c
    exact ⟨⟨by rw [← mul_assoc, habc_eq], ha_b.mul_right hac, hn0⟩,
      ⟨rfl, hbc, right_ne_zero_of_mul (by rwa [← mul_assoc, habc_eq])⟩⟩
  · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ habc
    rw [mem_sigma, Nat.mem_unitaryDivisorsAntidiagonal,
      Nat.mem_unitaryDivisorsAntidiagonal] at habc ⊢
    obtain ⟨⟨habc_eq, ha_bc, hn0⟩, ⟨hbc_eq, hb_c, _⟩⟩ := habc
    dsimp only at habc_eq ha_bc hbc_eq hb_c ⊢; subst hbc_eq
    obtain ⟨hab, hac⟩ := Nat.coprime_mul_iff_right.mp ha_bc
    exact ⟨⟨by rw [mul_assoc, habc_eq], Nat.coprime_mul_iff_left.mpr ⟨hac, hb_c⟩, hn0⟩,
      ⟨rfl, hab, left_ne_zero_of_mul (by rwa [mul_assoc, habc_eq])⟩⟩
  · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ habc
    obtain ⟨_, hab⟩ := mem_sigma.mp habc
    obtain ⟨hab_eq, _, _⟩ := Nat.mem_unitaryDivisorsAntidiagonal.mp hab
    dsimp only at hab_eq ⊢; subst hab_eq; rfl
  · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ habc
    obtain ⟨_, hbc⟩ := mem_sigma.mp habc
    obtain ⟨hbc_eq, _, _⟩ := Nat.mem_unitaryDivisorsAntidiagonal.mp hbc
    dsimp only at hbc_eq ⊢; subst hbc_eq; rfl

/-- Left scalar compatibility `(c • f) ⊛ g = c • (f ⊛ g)`. -/
@[simp] theorem smul_unitaryMul {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (f g : ArithmeticFunction R) : (c • f) ⊛ g = c • (f ⊛ g) := by
  ext n; simp [smul_sum, smul_mul_assoc]

/-- Right scalar compatibility `f ⊛ (c • g) = c • (f ⊛ g)`. -/
@[simp] theorem unitaryMul_smul {S : Type*} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    (c : S) (f g : ArithmeticFunction R) : f ⊛ (c • g) = c • (f ⊛ g) := by
  ext n; simp [smul_sum, mul_smul_comm]

/-- Coercion from `ArithmeticFunction ℕ` to `ArithmeticFunction R` commutes with `⊛`. -/
@[simp, norm_cast] theorem natCoe_unitaryMul (f g : ArithmeticFunction ℕ) :
    ((f ⊛ g : ArithmeticFunction ℕ) : ArithmeticFunction R) =
      (f : ArithmeticFunction R) ⊛ (g : ArithmeticFunction R) := by ext n; simp

/-- On squarefree integers $n$, unitary convolution agrees with Dirichlet convolution. -/
theorem unitaryMul_apply_of_squarefree {f g : ArithmeticFunction R} {n : ℕ} (hn : Squarefree n) :
    (f ⊛ g) n = (f * g) n := by
  rw [unitaryMul_apply, ArithmeticFunction.mul_apply,
    Nat.unitaryDivisorsAntidiagonal_eq_of_squarefree hn]

/-- Unitary convolution with $\zeta$ sums $f$ over unitary divisors $d \in \mathcal{D}^*(n)$. -/
theorem unitaryMul_zeta_apply (f : ArithmeticFunction ℕ) (n : ℕ) :
    (f ⊛ ζ) n = ∑ d ∈ n.unitaryDivisors, f d := by
  rw [unitaryMul_apply, Nat.sum_unitaryDivisorsAntidiagonal fun a b ↦ f a * ζ b]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hd_dvd, _, hn0⟩ := Nat.mem_unitaryDivisors.mp hd
  rw [zeta_apply_ne (right_ne_zero_of_mul (Nat.mul_div_cancel' hd_dvd ▸ hn0)), mul_one]

end UnitaryMulSemiring

/-- Coercion from `ArithmeticFunction ℤ` to `ArithmeticFunction R` commutes with `⊛`. -/
@[simp, norm_cast] theorem intCoe_unitaryMul {R : Type*} [Ring R] (f g : ArithmeticFunction ℤ) :
    ((f ⊛ g : ArithmeticFunction ℤ) : ArithmeticFunction R) =
      (f : ArithmeticFunction R) ⊛ (g : ArithmeticFunction R) := by ext n; simp

section UnitaryMulCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring $R$, unitary convolution is commutative. -/
theorem unitaryMul_comm (f g : ArithmeticFunction R) : f ⊛ g = g ⊛ f := by
  ext n
  have hswap : n.unitaryDivisorsAntidiagonal.map (Equiv.prodComm _ _).toEmbedding =
      n.unitaryDivisorsAntidiagonal := by ext ⟨a, b⟩; simp [mul_comm, Nat.coprime_comm]
  rw [unitaryMul_apply, ← hswap, sum_map]; simp [mul_comm]

/-- Over a commutative semiring $R$, unitary convolution preserves multiplicativity. -/
@[arith_mult] theorem IsMultiplicative.unitaryMul {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (f ⊛ g).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [hf.1, hg.1], fun {m n} hm hn cop ↦ ?_⟩
  simp only [unitaryMul_apply, sum_mul_sum, ← sum_product']; symm
  refine Finset.sum_nbij' (fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ ↦ (a1 * a2, b1 * b2))
    (fun ⟨a, b⟩ ↦ ((a.gcd m, b.gcd m), (a.gcd n, b.gcd n))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ h
    simp only [mem_product, Nat.mem_unitaryDivisorsAntidiagonal] at h ⊢
    obtain ⟨⟨rfl, hc1, hm0⟩, ⟨rfl, hc2, hn0⟩⟩ := h
    exact ⟨by ring, (hc1.mul_right ((cop.coprime_dvd_left
      (dvd_mul_right a1 b1)).coprime_dvd_right (dvd_mul_left b2 a2))).mul_left
      (((cop.symm.coprime_dvd_left (dvd_mul_right a2 b2)).coprime_dvd_right
        (dvd_mul_left b1 a1)).mul_right hc2), mul_ne_zero hm0 hn0⟩
  · rintro ⟨a, b⟩ h
    simp only [Nat.mem_unitaryDivisorsAntidiagonal, mem_product] at h ⊢
    obtain ⟨hab_eq, hab_cop, _⟩ := h
    exact ⟨⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop hab_eq,
        (hab_cop.coprime_dvd_left (Nat.gcd_dvd_left a m)).coprime_dvd_right
          (Nat.gcd_dvd_left b m), hm⟩,
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop.symm (mul_comm n m ▸ hab_eq),
        (hab_cop.coprime_dvd_left (Nat.gcd_dvd_left a n)).coprime_dvd_right
          (Nat.gcd_dvd_left b n), hn⟩⟩
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ h
    simp only [mem_product, Nat.mem_unitaryDivisorsAntidiagonal] at h
    obtain ⟨⟨rfl, _, _⟩, ⟨rfl, _, _⟩⟩ := h; ext <;> dsimp only
    · rw [mul_comm a1 a2, (cop.symm.coprime_dvd_left (dvd_mul_right a2 b2)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_right a1 b1)]
    · rw [mul_comm b1 b2, (cop.symm.coprime_dvd_left (dvd_mul_left b2 a2)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_left b1 a1)]
    · rw [(cop.coprime_dvd_left (dvd_mul_right a1 b1)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_right a2 b2)]
    · rw [(cop.coprime_dvd_left (dvd_mul_left b1 a1)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_left b2 a2)]
  · rintro ⟨a, b⟩ h; obtain ⟨hab_eq, _, _⟩ := Nat.mem_unitaryDivisorsAntidiagonal.mp h
    ext <;> dsimp only
    · rw [← cop.gcd_mul a, Nat.gcd_eq_left ⟨b, hab_eq.symm⟩]
    · rw [← cop.gcd_mul b, Nat.gcd_eq_left ⟨a, by rw [← hab_eq, mul_comm]⟩]
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ h
    simp only [mem_product, Nat.mem_unitaryDivisorsAntidiagonal] at h
    obtain ⟨⟨rfl, _, _⟩, ⟨rfl, _, _⟩⟩ := h
    rw [hf.map_mul_of_coprime
        ((cop.coprime_dvd_left (dvd_mul_right a1 b1)).coprime_dvd_right (dvd_mul_right a2 b2)),
      hg.map_mul_of_coprime
        ((cop.coprime_dvd_left (dvd_mul_left b1 a1)).coprime_dvd_right (dvd_mul_left b2 a2))]
    ring

/-- For multiplicative $f, g$, $(f \circledast g)(p^k) = f(p^k) + g(p^k)$ ($p$ prime, $k \ge 1$). -/
theorem IsMultiplicative.unitaryMul_apply_prime_pow {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (f ⊛ g) (p ^ k) = f (p ^ k) + g (p ^ k) := by
  have hne : (1, p ^ k) ≠ (p ^ k, 1) := fun h ↦
    (Nat.one_lt_pow hk hp.one_lt).ne (congr_arg Prod.fst h)
  rw [unitaryMul_apply, Nat.unitaryDivisorsAntidiagonal_prime_pow hp hk,
    Finset.sum_pair hne, hf.map_one, hg.map_one, one_mul, mul_one, add_comm]

end UnitaryMulCommSemiring

/-- Type wrapper around `ArithmeticFunction R` carrying unitary convolution algebra instances
while leaving Dirichlet convolution `*` intact on `ArithmeticFunction R`. -/
structure UnitaryAlgebra (R : Type*) [Zero R] where
  /-- Wrap an `ArithmeticFunction R` as an element of `UnitaryAlgebra R`. -/
  of ::
  /-- Underlying `ArithmeticFunction R` of an element of `UnitaryAlgebra R`. -/
  toArithmeticFunction : ArithmeticFunction R

namespace UnitaryAlgebra

/-- Canonical equivalence between `UnitaryAlgebra R` and `ArithmeticFunction R`. -/
def equiv (R : Type*) [Zero R] : UnitaryAlgebra R ≃ ArithmeticFunction R :=
  ⟨toArithmeticFunction, of, fun f ↦ by cases f; rfl, fun _ ↦ rfl⟩

section Zero

variable {R : Type*} [Zero R]

/-- Extensionality for `UnitaryAlgebra R`: elements with equal underlying arithmetic functions are
equal. -/
@[ext] theorem ext {f g : UnitaryAlgebra R} (h : f.toArithmeticFunction = g.toArithmeticFunction) :
    f = g := by cases f; cases g; congr

/-- The forward map of `UnitaryAlgebra.equiv R` extracts `toArithmeticFunction`. -/
@[simp, grind =]
theorem equiv_apply (f : UnitaryAlgebra R) : equiv R f = f.toArithmeticFunction := by rfl

/-- The inverse map of `UnitaryAlgebra.equiv R` wraps an arithmetic function via `of`. -/
@[simp, grind =]
theorem equiv_symm_apply (f : ArithmeticFunction R) : (equiv R).symm f = of f := by rfl

/-- Zero element of `UnitaryAlgebra R`. -/
instance instZero : Zero (UnitaryAlgebra R) := ⟨of 0⟩

/-- Default `Inhabited` instance on `UnitaryAlgebra R`. -/
instance instInhabited : Inhabited (UnitaryAlgebra R) := ⟨0⟩

end Zero

section Semiring

variable {R : Type*} [Semiring R]

/-- Multiplicative identity $\delta_1$ of `UnitaryAlgebra R`. -/
instance instOne : One (UnitaryAlgebra R) := ⟨of 1⟩

/-- Pointwise addition on `UnitaryAlgebra R`. -/
instance instAdd : Add (UnitaryAlgebra R) :=
  ⟨fun f g ↦ of (f.toArithmeticFunction + g.toArithmeticFunction)⟩

/-- Unitary convolution multiplication on `UnitaryAlgebra R`. -/
instance instMul : Mul (UnitaryAlgebra R) :=
  ⟨fun f g ↦ of (f.toArithmeticFunction ⊛ g.toArithmeticFunction)⟩

/-- Scalar multiplication on `UnitaryAlgebra R`. -/
instance instSMul {S : Type*} [SMulZeroClass S R] : SMul S (UnitaryAlgebra R) :=
  ⟨fun c f ↦ of (c • f.toArithmeticFunction)⟩

/-- Natural-number cast into `UnitaryAlgebra R`. -/
instance instNatCast : NatCast (UnitaryAlgebra R) := ⟨fun n ↦ of n⟩

/-- Multiplication in `UnitaryAlgebra R` corresponds to unitary convolution `⊛` on underlying
arithmetic functions. -/
@[simp, grind =] theorem toArithmeticFunction_mul (f g : UnitaryAlgebra R) :
    (f * g).toArithmeticFunction = f.toArithmeticFunction ⊛ g.toArithmeticFunction := by rfl

/-- Additive commutative monoid structure on `UnitaryAlgebra R`. -/
instance instAddCommMonoid : AddCommMonoid (UnitaryAlgebra R) where
  add_assoc _ _ _ := ext <| add_assoc _ _ _
  zero_add _ := ext <| zero_add _
  add_zero _ := ext <| add_zero _
  add_comm _ _ := ext <| add_comm _ _
  nsmul n f := n • f
  nsmul_zero _ := ext <| zero_smul ℕ _
  nsmul_succ n _ := ext <| succ_nsmul _ n

/-- Unitary convolution `Semiring` structure on `UnitaryAlgebra R`. -/
instance instSemiring : Semiring (UnitaryAlgebra R) where
  __ := instAddCommMonoid
  zero_mul _ := ext <| zero_unitaryMul _
  mul_zero _ := ext <| unitaryMul_zero _
  left_distrib _ _ _ := ext <| unitaryMul_add _ _ _
  right_distrib _ _ _ := ext <| add_unitaryMul _ _ _
  one_mul _ := ext <| one_unitaryMul _
  mul_one _ := ext <| unitaryMul_one _
  mul_assoc _ _ _ := ext <| unitaryMul_assoc _ _ _
  natCast n := of n
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)

/-- Left `S`-module structure on `UnitaryAlgebra R`. -/
instance instModule {S : Type*} [Semiring S] [Module S R] : Module S (UnitaryAlgebra R) where
  one_smul _ := ext <| one_smul S _
  mul_smul c d _ := ext <| mul_smul c d _
  smul_zero c := ext <| smul_zero c
  smul_add c _ _ := ext <| smul_add c _ _
  add_smul c d _ := ext <| add_smul c d _
  zero_smul _ := ext <| zero_smul S _

/-- `S`-algebra structure on `UnitaryAlgebra R` over a commutative semiring $S$. -/
instance instAlgebra {S : Type*} [CommSemiring S] [Algebra S R] : Algebra S (UnitaryAlgebra R) :=
  Algebra.ofModule (fun c _ _ ↦ ext <| smul_unitaryMul c _ _)
    (fun c _ _ ↦ ext <| unitaryMul_smul c _ _)

end Semiring

/-- Unitary convolution `CommSemiring` structure on `UnitaryAlgebra R`. -/
instance instCommSemiring {R : Type*} [CommSemiring R] : CommSemiring (UnitaryAlgebra R) :=
  { instSemiring with mul_comm := fun _ _ ↦ ext <| unitaryMul_comm _ _ }

section Ring

variable {R : Type*} [Ring R]

/-- Pointwise negation on `UnitaryAlgebra R`. -/
instance instNeg : Neg (UnitaryAlgebra R) := ⟨fun f ↦ of (-f.toArithmeticFunction)⟩

/-- Pointwise subtraction on `UnitaryAlgebra R`. -/
instance instSub : Sub (UnitaryAlgebra R) :=
  ⟨fun f g ↦ of (f.toArithmeticFunction - g.toArithmeticFunction)⟩

/-- Integer cast into `UnitaryAlgebra R`, sending $z$ to $z \cdot \delta_1$. -/
instance instIntCast : IntCast (UnitaryAlgebra R) := ⟨fun z ↦ of (z • (1 : ArithmeticFunction R))⟩

private theorem nsmul_one_eq_natCast (n : ℕ) :
    n • (1 : ArithmeticFunction R) = (n : ArithmeticFunction R) := by
  induction n with | zero => simp | succ k ih => rw [succ_nsmul, ih, Nat.cast_succ]

/-- Unitary convolution `Ring` structure on `UnitaryAlgebra R` over any ring $R$. -/
instance instRing : Ring (UnitaryAlgebra R) where
  __ := instSemiring
  sub_eq_add_neg _ _ := ext <| sub_eq_add_neg _ _
  zsmul z f := z • f
  zsmul_zero' _ := ext <| zero_smul ℤ _
  zsmul_succ' n _ := ext <| SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := ext <| SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := ext <| neg_add_cancel _
  intCast z := of (z • (1 : ArithmeticFunction R))
  intCast_ofNat n := ext <| by
    change (n : ℤ) • (1 : ArithmeticFunction R) = (n : ArithmeticFunction R)
    rw [natCast_zsmul, nsmul_one_eq_natCast]
  intCast_negSucc n := ext <| by
    change Int.negSucc n • (1 : ArithmeticFunction R) = -((n + 1 : ℕ) : ArithmeticFunction R)
    rw [SubNegMonoid.zsmul_neg', Nat.succ_eq_add_one, natCast_zsmul, nsmul_one_eq_natCast]

end Ring

/-- Unitary convolution `CommRing` structure on `UnitaryAlgebra R` over a commutative ring $R$. -/
instance instCommRing {R : Type*} [CommRing R] : CommRing (UnitaryAlgebra R) :=
  { instRing with mul_comm := fun _ _ ↦ ext <| unitaryMul_comm _ _ }

end UnitaryAlgebra

/-! ### Unitary Möbius inversion, unitary divisor sums, and Cohen's unitary totient -/

section UnitaryMoebius

/-- Unitary Möbius function $\mu^*$: $\mu^*(0) = 0$, $\mu^*(n) = (-1)^{\omega(n)}$ ($n \ge 1$). -/
def unitaryMoebius : ArithmeticFunction ℤ := ⟨fun n ↦ if n = 0 then 0 else (-1) ^ ω n, rfl⟩

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.unitaryMoebius`. -/
theorem unitaryMoebius_def :
    unitaryMoebius = ⟨fun n ↦ if n = 0 then 0 else (-1) ^ ω n, rfl⟩ := by rfl

/-- At $n = 0$, $\mu^*(0) = 0$. -/
theorem unitaryMoebius_zero : unitaryMoebius 0 = 0 := by rfl

/-- For $n \neq 0$, $\mu^*(n) = (-1)^{\omega(n)}$. -/
@[simp, grind =] theorem unitaryMoebius_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    unitaryMoebius n = (-1) ^ ω n := ite_eq_right hn

/-- At $n = 1$, $\mu^*(1) = 1$. -/
theorem unitaryMoebius_one : unitaryMoebius 1 = 1 := by simp

/-- The unitary Möbius function $\mu^*$ is multiplicative. -/
@[arith_mult] theorem isMultiplicative_unitaryMoebius : unitaryMoebius.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨unitaryMoebius_one, fun {m n} hm hn hmn ↦ ?_⟩
  rw [unitaryMoebius_apply_of_ne_zero (mul_ne_zero hm hn), unitaryMoebius_apply_of_ne_zero hm,
    unitaryMoebius_apply_of_ne_zero hn, cardDistinctFactors_mul hmn, pow_add]

/-- At every prime power $p^k$ ($k \ge 1$), $\mu^*(p^k) = -1$. -/
theorem unitaryMoebius_apply_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    unitaryMoebius (p ^ k) = -1 := by
  rw [unitaryMoebius_apply_of_ne_zero (pow_ne_zero k hp.ne_zero),
    cardDistinctFactors_apply_prime_pow hp hk, pow_one]

/-- On squarefree integers $n$, $\mu^*(n) = \mu(n)$. -/
theorem unitaryMoebius_apply_of_squarefree {n : ℕ} (hn : Squarefree n) :
    unitaryMoebius n = μ n := by
  rw [unitaryMoebius_apply_of_ne_zero hn.ne_zero, moebius_apply_of_squarefree hn,
    (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn]

/-- In `ArithmeticFunction ℤ`, $\mu^* \circledast \zeta = 1$. -/
@[simp]
theorem unitaryMoebius_unitaryMul_zeta : unitaryMoebius ⊛ (ζ : ArithmeticFunction ℤ) = 1 := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_unitaryMoebius.unitaryMul isMultiplicative_zeta.natCast) _
    isMultiplicative_one]
  intro p k hp; rcases eq_or_ne k 0 with rfl | hk; · simp
  rw [isMultiplicative_unitaryMoebius.unitaryMul_apply_prime_pow
      isMultiplicative_zeta.natCast hp hk, unitaryMoebius_apply_prime_pow hp hk,
    natCoe_apply, zeta_apply_ne (pow_ne_zero k hp.ne_zero), Nat.cast_one, neg_add_cancel,
    one_apply_ne (Nat.one_lt_pow hk hp.one_lt).ne']

/-- In `ArithmeticFunction ℤ`, $\zeta \circledast \mu^* = 1$. -/
@[simp]
theorem zeta_unitaryMul_unitaryMoebius : (ζ : ArithmeticFunction ℤ) ⊛ unitaryMoebius = 1 := by
  rw [unitaryMul_comm, unitaryMoebius_unitaryMul_zeta]

/-- Over any ring $R$, $\mu^* \circledast \zeta = 1$ in `ArithmeticFunction R`. -/
@[simp] theorem coe_unitaryMoebius_unitaryMul_coe_zeta {R : Type*} [Ring R] :
    (unitaryMoebius : ArithmeticFunction R) ⊛ (ζ : ArithmeticFunction R) = 1 := by
  rw [← coe_coe, ← intCoe_unitaryMul, unitaryMoebius_unitaryMul_zeta, intCoe_one]

/-- Over any ring $R$, $\zeta \circledast \mu^* = 1$ in `ArithmeticFunction R`. -/
@[simp] theorem coe_zeta_unitaryMul_coe_unitaryMoebius {R : Type*} [Ring R] :
    (ζ : ArithmeticFunction R) ⊛ (unitaryMoebius : ArithmeticFunction R) = 1 := by
  rw [← coe_coe, ← intCoe_unitaryMul, zeta_unitaryMul_unitaryMoebius, intCoe_one]

/-- Unitary Möbius inversion: $g = f \circledast \zeta \iff f = g \circledast \mu^*$. -/
theorem eq_unitaryMul_zeta_iff_eq_unitaryMul_unitaryMoebius {R : Type*} [Ring R]
    {f g : ArithmeticFunction R} : g = f ⊛ ζ ↔ f = g ⊛ unitaryMoebius :=
  ⟨by rintro rfl; rw [unitaryMul_assoc, coe_zeta_unitaryMul_coe_unitaryMoebius, unitaryMul_one],
    by rintro rfl; rw [unitaryMul_assoc, coe_unitaryMoebius_unitaryMul_coe_zeta, unitaryMul_one]⟩

end UnitaryMoebius

section UnitarySigma

/-- Unitary divisor power sum $\sigma_k^* := \mathrm{pow}_k \circledast \zeta$. -/
def unitarySigma (k : ℕ) : ArithmeticFunction ℕ := pow k ⊛ ζ

/-- Unfolded unitary-convolution definition of `ArithmeticFunction.unitarySigma`. -/
theorem unitarySigma_def (k : ℕ) : unitarySigma k = pow k ⊛ ζ := by rfl

/-- For all $k, n \in \mathbb{N}$, $\sigma_k^*(n) = \sum_{d \in \mathcal{D}^*(n)} d^k$. -/
@[simp, grind =] theorem unitarySigma_apply {k n : ℕ} :
    unitarySigma k n = ∑ d ∈ n.unitaryDivisors, d ^ k := by
  rw [unitarySigma_def, unitaryMul_zeta_apply]
  exact Finset.sum_congr rfl fun d hd ↦ by
    simp [((Nat.mem_unitaryDivisors_iff_isExactDivisor
      (Nat.mem_unitaryDivisors.mp hd).2.2).mp hd).ne_zero]

/-- For every $k \in \mathbb{N}$, $\sigma_k^*$ is multiplicative. -/
@[arith_mult] theorem isMultiplicative_unitarySigma {k : ℕ} : (unitarySigma k).IsMultiplicative :=
  isMultiplicative_pow.unitaryMul isMultiplicative_zeta

/-- For $n \ge 1$, the unitary divisor-count function satisfies $\sigma_0^*(n) = 2^{\omega(n)}$. -/
theorem unitarySigma_zero_apply {n : ℕ} (hn : n ≠ 0) : unitarySigma 0 n = 2 ^ ω n := by
  rw [unitarySigma_apply]; simp [Nat.card_unitaryDivisors hn]

/-- At every prime power $p^r$ ($r \ge 1$), $\sigma_k^*(p^r) = p^{kr} + 1$. -/
theorem unitarySigma_apply_prime_pow {k p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    unitarySigma k (p ^ r) = p ^ (k * r) + 1 := by
  rw [unitarySigma_def, isMultiplicative_pow.unitaryMul_apply_prime_pow
    isMultiplicative_zeta hp hr, pow_apply, ite_eq_right (fun h ↦ pow_ne_zero r hp.ne_zero h.2),
    zeta_apply_ne (pow_ne_zero r hp.ne_zero), ← pow_mul, mul_comm r k]

end UnitarySigma

section UnitaryTotient

/-- Cohen's unitary totient $\varphi^* \in \mathcal{A}(\mathbb{N})$, counting residue classes in
$\mathbb{Z}/n\mathbb{Z}$ with $(\mathrm{rep}(x), n)_* = 1$ ($0$ at $n = 0$). -/
def unitaryTotient : ArithmeticFunction ℕ :=
  ⟨fun n ↦ if hn : n = 0 then 0
    else let _ : NeZero n := ⟨hn⟩; #{x : ZMod n | x.val.unitaryGcd n = 1}, rfl⟩

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.unitaryTotient`. -/
theorem unitaryTotient_def : unitaryTotient = ⟨fun n ↦ if hn : n = 0 then 0
    else let _ : NeZero n := ⟨hn⟩; #{x : ZMod n | x.val.unitaryGcd n = 1}, rfl⟩ := by rfl

/-- At $n = 0$, $\varphi^*(0) = 0$. -/
theorem unitaryTotient_zero : unitaryTotient 0 = 0 := by rfl

/-- For $n \neq 0$, $\varphi^*(n) = \#\{x : \mathrm{ZMod}\,n \mid (x.\mathrm{val}, n)_* = 1\}$. -/
theorem unitaryTotient_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    unitaryTotient n = (let _ : NeZero n := ⟨hn⟩; #{x : ZMod n | x.val.unitaryGcd n = 1}) := by
  change (if h : n = 0 then 0
      else let _ : NeZero n := ⟨h⟩; #{x : ZMod n | x.val.unitaryGcd n = 1}) = _
  rw [dite_eq_right hn]

private theorem unitaryTotient_eq_card_filter_range {n : ℕ} (hn : n ≠ 0) :
    unitaryTotient n = #{a ∈ Finset.range n | a.unitaryGcd n = 1} := by
  let _ : NeZero n := ⟨hn⟩; rw [unitaryTotient_apply_of_ne_zero hn]
  refine Finset.card_bij (fun (x : ZMod n) _ ↦ x.val)
    (fun x hx ↦ by rw [mem_filter] at hx ⊢; exact ⟨mem_range.mpr (ZMod.val_lt x), hx.2⟩)
    (fun _ _ _ _ h ↦ ZMod.val_injective n h) fun a ha ↦ ?_
  rw [mem_filter, mem_range] at ha
  refine ⟨(a : ZMod n), ?_, ZMod.val_natCast_of_lt ha.1⟩
  rw [mem_filter, ZMod.val_natCast_of_lt ha.1]; exact ⟨mem_univ _, ha.2⟩

/-- At $n = 1$, $\varphi^*(1) = 1$. -/
@[simp] theorem unitaryTotient_one : unitaryTotient 1 = 1 := by
  rw [unitaryTotient_eq_card_filter_range one_ne_zero]
  have h0 : Nat.unitaryGcd 0 1 = 1 := by
    simpa using Nat.unitaryGcd_mem_unitaryDivisors 0 one_ne_zero
  suffices {a ∈ Finset.range 1 | a.unitaryGcd 1 = 1} = {0} by rw [this, Finset.card_singleton]
  ext a; simp only [mem_filter, mem_range, Nat.lt_one_iff, mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, h0⟩⟩

/-- Unitary divisor-sum identity: $\varphi^* \circledast \zeta = \mathrm{id}$. -/
theorem unitaryTotient_unitaryMul_zeta : unitaryTotient ⊛ ζ = ArithmeticFunction.id := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [unitaryMul_zeta_apply, id_apply]
  have hpart : n = ∑ d ∈ n.unitaryDivisors, #{a ∈ Finset.range n | a.unitaryGcd n = d} :=
    (Finset.card_range n).symm.trans <| Finset.card_eq_sum_card_fiberwise
      (fun a _ ↦ Nat.unitaryGcd_mem_unitaryDivisors a hn)
  have himg : n.unitaryDivisors.image (fun d ↦ n / d) = n.unitaryDivisors := by
    ext d; simp only [mem_image, Nat.mem_unitaryDivisors_iff_isExactDivisor hn]
    exact ⟨fun ⟨_, hc, hcd⟩ ↦ hcd ▸ hc.div hn,
      fun hd ↦ ⟨n / d, hd.div hn, Nat.div_div_self hd.dvd hn⟩⟩
  rw [← himg, Finset.sum_image fun x hx y hy ↦ (Nat.div_eq_iff_eq_of_dvd_dvd hn
    (Nat.mem_unitaryDivisors.mp hx).1 (Nat.mem_unitaryDivisors.mp hy).1).mp]
  refine (Finset.sum_congr rfl fun d hd ↦ ?_).trans hpart.symm
  obtain ⟨hd_dvd, _, _⟩ := Nat.mem_unitaryDivisors.mp hd
  have hd_pos : 0 < d := ((Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp hd).pos
  rw [unitaryTotient_eq_card_filter_range (right_ne_zero_of_mul (Nat.mul_div_cancel' hd_dvd ▸ hn))]
  refine Finset.card_bij (fun b _ ↦ d * b) ?_ (fun _ _ _ _ ↦ Nat.mul_left_cancel hd_pos) ?_
  · intro b hb; rw [mem_filter, mem_range] at hb ⊢
    have hlt : d * b < n :=
      (Nat.mul_lt_mul_of_pos_left hb.1 hd_pos).trans_eq (Nat.mul_div_cancel' hd_dvd)
    exact ⟨hlt, (Nat.unitaryGcd_eq_iff hd hlt).mpr ⟨b, hb.1, rfl, hb.2⟩⟩
  · intro a ha; rw [mem_filter, mem_range] at ha
    obtain ⟨b, hb_lt, rfl, hb1⟩ := (Nat.unitaryGcd_eq_iff hd ha.1).mp ha.2
    exact ⟨b, mem_filter.mpr ⟨mem_range.mpr hb_lt, hb1⟩, rfl⟩

/-- Unitary Möbius formula: $\varphi^* = \mathrm{id} \circledast \mu^*$. -/
theorem coe_unitaryTotient_int_eq_id_unitaryMul_unitaryMoebius :
    (unitaryTotient : ArithmeticFunction ℤ) =
      (ArithmeticFunction.id : ArithmeticFunction ℤ) ⊛ unitaryMoebius := by
  refine (eq_unitaryMul_zeta_iff_eq_unitaryMul_unitaryMoebius (R := ℤ)).mp ?_
  rw [← natCoe_unitaryMul, unitaryTotient_unitaryMul_zeta]

/-- Cohen's unitary totient function $\varphi^*$ is multiplicative. -/
@[arith_mult] theorem isMultiplicative_unitaryTotient : unitaryTotient.IsMultiplicative := by
  have hint : (unitaryTotient : ArithmeticFunction ℤ).IsMultiplicative := by
    rw [coe_unitaryTotient_int_eq_id_unitaryMul_unitaryMoebius]
    exact isMultiplicative_id.natCast.unitaryMul isMultiplicative_unitaryMoebius
  refine ⟨?_, fun hmn ↦ ?_⟩
  · have h1 := hint.1; rw [natCoe_apply] at h1; exact Int.ofNat.inj h1
  · have h2 := hint.2 hmn; simp only [natCoe_apply, ← Nat.cast_mul] at h2; exact Int.ofNat.inj h2

/-- At every prime power $p^r$ ($r \ge 1$), $\varphi^*(p^r) = p^r - 1$. -/
theorem unitaryTotient_apply_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    unitaryTotient (p ^ r) = p ^ r - 1 := by
  have h := congr_arg (· (p ^ r)) coe_unitaryTotient_int_eq_id_unitaryMul_unitaryMoebius
  simp only [natCoe_apply] at h
  rw [isMultiplicative_id.natCast.unitaryMul_apply_prime_pow isMultiplicative_unitaryMoebius hp hr,
    natCoe_apply, id_apply, unitaryMoebius_apply_prime_pow hp hr, ← sub_eq_add_neg,
    ← Nat.cast_one, ← Nat.cast_sub (Nat.one_lt_pow hr hp.one_lt).le] at h
  exact Int.ofNat.inj h

/-- For $n \ge 1$, $\varphi^*(n) = \prod_{p \in \mathcal{P}(n)} (p^{v_p(n)} - 1)$. -/
theorem unitaryTotient_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    unitaryTotient n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
  rw [isMultiplicative_unitaryTotient.multiplicative_factorization _ hn, Finsupp.prod,
    Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp ↦
    unitaryTotient_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
      (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))

/-- On squarefree integers $n$, Cohen's unitary totient equals Euler's totient $\varphi(n)$. -/
theorem unitaryTotient_eq_totient_of_squarefree {n : ℕ} (hn : Squarefree n) :
    unitaryTotient n = n.totient := by
  let φ : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
  have hid : (φ : ArithmeticFunction ℤ) * ζ = ArithmeticFunction.id := by
    rw [← natCoe_mul]; congr 1; ext m; rcases eq_or_ne m 0 with rfl | hm; · simp
    rw [mul_zeta_apply, id_apply]; exact Nat.sum_totient m
  have htot : (φ : ArithmeticFunction ℤ) = (ArithmeticFunction.id : ArithmeticFunction ℤ) * μ := by
    rw [← hid, mul_assoc, coe_zeta_mul_moebius, mul_one]
  have h := congr_arg (· n) coe_unitaryTotient_int_eq_id_unitaryMul_unitaryMoebius
  simp only [natCoe_apply, unitaryMul_apply_of_squarefree hn, ArithmeticFunction.mul_apply] at h
  have htot_n := congr_arg (· n) htot
  simp only [natCoe_apply, ArithmeticFunction.mul_apply] at htot_n
  refine Int.ofNat.inj (h.trans ((Finset.sum_congr rfl fun x hx ↦ ?_).trans htot_n.symm))
  rw [unitaryMoebius_apply_of_squarefree (hn.squarefree_of_dvd
    (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)))]

end UnitaryTotient

/-! ### Composite and prime-square witnesses -/

section Witnesses

/-- At $n = 4 = 2^2$, $\mathcal{D}^*(4) \neq \mathcal{D}(4)$ (non-squarefree strict inclusion). -/
theorem unitaryDivisors_four_ne_divisors : Nat.unitaryDivisors 4 ≠ Nat.divisors 4 := fun h ↦
  (by decide : ¬ Squarefree 4) ((Nat.unitaryDivisors_eq_divisors_iff_squarefree (by decide)).mp h)

/-- At $n = 4 = 2^2$, $\varphi^*(4) = 3 \neq 2 = \varphi(4)$. -/
theorem unitaryTotient_four : unitaryTotient 4 = 3 := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, unitaryTotient_apply_prime_pow Nat.prime_two (by decide)]; rfl

/-- At the composite modulus $n = 12 = 2^2 \cdot 3$, $\varphi^*(12) = (4 - 1)(3 - 1) = 6$. -/
theorem unitaryTotient_twelve : unitaryTotient 12 = 6 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 from rfl,
    isMultiplicative_unitaryTotient.map_mul_of_coprime (by decide),
    unitaryTotient_apply_prime_pow Nat.prime_two (by decide),
    unitaryTotient_apply_prime_pow Nat.prime_three (by decide)]; rfl

end Witnesses

end ArithmeticFunction
