module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Friendly Numbers, Solitary Numbers, and Rational Abundancy Products

Foundational definitions and elementary arithmetic properties for friendly pairs, friendly numbers,
solitary numbers, exact prime-power divisors, and rational abundancy products:
* `PaperLib.FriendlyNumbers.Nat.isExactDivisor_prime_pow_iff_dvd_not_dvd` and
  `PaperLib.FriendlyNumbers.Nat.isExactDivisor_four_iff`: divisibility-nondivisibility
  characterizations of exact prime-power divisors $p^k \parallel n$ and $4 \parallel n$;
* `PaperLib.Nat.AreFriends`, `PaperLib.Nat.IsFriendly`, and `PaperLib.Nat.IsSolitary`: definitions,
  `Decidable` instance, unfolding lemmas (`areFriends_def`, `areFriends_iff`, `isFriendly_def`,
  `isFriendly_iff`, `isSolitary_def`, `isSolitary_iff`), symmetry, cross-multiplication
  $\sigma_1(m) n = \sigma_1(n) m$, and boundary exclusions at $0$ and $1$;
* `PaperLib.Nat.isSolitary_of_coprime_sigma_one`, `PaperLib.Nat.Prime.pow_isSolitary`, and
  `PaperLib.Nat.Prime.isSolitary`: coprimality criterion $\gcd(n, \sigma_1(n)) = 1$ implying that
  $n$ is solitary, hence every prime power $p^k$ and every prime $p$ is solitary;
* concrete witnesses: friendly pairs $(6, 28)$ and $(30, 140)$, and solitary numbers
  $1, 2, 3, 4, 5, 7$;
* rational abundancy product identities (`PaperLib.Nat.abundancyIndex_prime_pow_eq_geom_sum`,
  `PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_geom_sum`,
  `PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_sub_div`), prime-base antitonicity
  (`PaperLib.Nat.abundancyIndex_prime_pow_le_of_le`,
  `PaperLib.Nat.abundancyIndex_prod_prime_pow_le_of_le`), and strict Euler-product upper bounds in
  $\mathbb{Q}$ (`PaperLib.Nat.abundancyIndex_prod_prime_pow_lt`,
  `PaperLib.Nat.abundancyIndex_lt_prod_primeFactors_of_two_le`).

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Exact divisors: `PaperLib.FriendlyNumbers.Nat.isExactDivisor_prime_pow_iff_dvd_not_dvd`,
  `PaperLib.FriendlyNumbers.Nat.isExactDivisor_four_iff`.
- Friendly & solitary predicates and API: `PaperLib.Nat.AreFriends`, `PaperLib.Nat.areFriends_def`,
  `PaperLib.Nat.areFriends_iff`, `PaperLib.Nat.AreFriends.pos_left`,
  `PaperLib.Nat.AreFriends.pos_right`, `PaperLib.Nat.AreFriends.ne`,
  `PaperLib.Nat.AreFriends.abundancyIndex_eq`, `PaperLib.Nat.AreFriends.symm`,
  `PaperLib.Nat.areFriends_comm`, `PaperLib.Nat.AreFriends.sigma_one_mul_eq`,
  `PaperLib.Nat.not_areFriends_self`, `PaperLib.Nat.not_areFriends_zero_left`,
  `PaperLib.Nat.not_areFriends_zero_right`, `PaperLib.Nat.IsFriendly`,
  `PaperLib.Nat.isFriendly_def`, `PaperLib.Nat.isFriendly_iff`, `PaperLib.Nat.IsFriendly.pos`,
  `PaperLib.Nat.IsFriendly.ne_zero`, `PaperLib.Nat.not_isFriendly_zero`,
  `PaperLib.Nat.not_isFriendly_one`, `PaperLib.Nat.IsSolitary`, `PaperLib.Nat.isSolitary_def`,
  `PaperLib.Nat.isSolitary_iff`, `PaperLib.Nat.IsSolitary.pos`, `PaperLib.Nat.IsSolitary.ne_zero`,
  `PaperLib.Nat.IsSolitary.not_isFriendly`, `PaperLib.Nat.not_isSolitary_zero`,
  `PaperLib.Nat.isSolitary_one`.
- Coprimality criterion & witnesses: `PaperLib.Nat.isSolitary_of_coprime_sigma_one`,
  `PaperLib.Nat.Prime.pow_isSolitary`, `PaperLib.Nat.Prime.isSolitary`,
  `PaperLib.Nat.areFriends_six_twentyEight`, `PaperLib.Nat.isFriendly_six`,
  `PaperLib.Nat.isFriendly_twentyEight`, `PaperLib.Nat.areFriends_thirty_oneHundredForty`,
  `PaperLib.Nat.isFriendly_thirty`, `PaperLib.Nat.isFriendly_oneHundredForty`,
  `PaperLib.Nat.isSolitary_two`, `PaperLib.Nat.isSolitary_three`, `PaperLib.Nat.isSolitary_four`,
  `PaperLib.Nat.isSolitary_five`, `PaperLib.Nat.isSolitary_seven`.
- Rational abundancy products: `PaperLib.Nat.abundancyIndex_prime_pow_eq_geom_sum`,
  `PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_geom_sum`,
  `PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_sub_div`,
  `PaperLib.Nat.abundancyIndex_prime_pow_le_of_le`,
  `PaperLib.Nat.abundancyIndex_prod_prime_pow_le_of_le`,
  `PaperLib.Nat.abundancyIndex_prod_prime_pow_lt`,
  `PaperLib.Nat.abundancyIndex_lt_prod_primeFactors_of_two_le`.

## References

* Sagar Mandal, *A note on solitary numbers*, arXiv:2503.11694 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.FriendlyNumbers.Nat

/-- For a prime $p$ and nonzero $k, n \in \mathbb{N}$, `TauCeti.Nat.IsExactDivisor (p ^ k) n`
holds if and only if $p^k \mid n$ and $p^{k + 1} \nmid n$. -/
theorem isExactDivisor_prime_pow_iff_dvd_not_dvd {p k n : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hn : n ≠ 0) :
    TauCeti.Nat.IsExactDivisor (p ^ k) n ↔ p ^ k ∣ n ∧ ¬ p ^ (k + 1) ∣ n := by
  rw [_root_.Nat.isExactDivisor_prime_pow_iff_factorization_eq hp hk hn,
    hp.pow_dvd_iff_le_factorization hn, hp.pow_dvd_iff_le_factorization hn]
  omega

/-- For nonzero $n \in \mathbb{N}$, `TauCeti.Nat.IsExactDivisor 4 n` holds if and only if $4 \mid n$
and $8 \nmid n$. -/
theorem isExactDivisor_four_iff {n : ℕ} (hn : n ≠ 0) :
    TauCeti.Nat.IsExactDivisor 4 n ↔ 4 ∣ n ∧ ¬ 8 ∣ n := by
  simpa only [show (4 : ℕ) = 2 ^ 2 from rfl, show (8 : ℕ) = 2 ^ (2 + 1) from rfl] using
    isExactDivisor_prime_pow_iff_dvd_not_dvd _root_.Nat.prime_two (by decide) hn

end PaperLib.FriendlyNumbers.Nat

namespace PaperLib.Nat

open _root_.Nat Finset
open scoped ArithmeticFunction.sigma

section FriendlyAndSolitary

/-- Two natural numbers $m$ and $n$ form a *friendly pair* (`PaperLib.Nat.AreFriends m n`) when
both are positive, distinct, and share the same abundancy index $I(m) = I(n)$. -/
@[expose] def AreFriends (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ m ≠ n ∧ m.abundancyIndex = n.abundancyIndex
deriving Decidable

/-- Definitional unfolding of `PaperLib.Nat.AreFriends`. -/
theorem areFriends_def (m n : ℕ) :
    AreFriends m n ↔ 0 < m ∧ 0 < n ∧ m ≠ n ∧ m.abundancyIndex = n.abundancyIndex :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.Nat.AreFriends`. -/
@[grind =]
theorem areFriends_iff {m n : ℕ} :
    AreFriends m n ↔ 0 < m ∧ 0 < n ∧ m ≠ n ∧ m.abundancyIndex = n.abundancyIndex :=
  Iff.rfl

/-- The left component of a friendly pair is positive. -/
theorem AreFriends.pos_left {m n : ℕ} (h : AreFriends m n) : 0 < m := h.1

/-- The right component of a friendly pair is positive. -/
theorem AreFriends.pos_right {m n : ℕ} (h : AreFriends m n) : 0 < n := h.2.1

/-- The two components of a friendly pair are distinct. -/
theorem AreFriends.ne {m n : ℕ} (h : AreFriends m n) : m ≠ n := h.2.2.1

/-- Two friendly numbers have equal abundancy indices. -/
theorem AreFriends.abundancyIndex_eq {m n : ℕ} (h : AreFriends m n) :
    m.abundancyIndex = n.abundancyIndex := h.2.2.2

/-- Symmetry of the friendly-pair relation. -/
theorem AreFriends.symm {m n : ℕ} (h : AreFriends m n) : AreFriends n m :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Commutativity of `PaperLib.Nat.AreFriends`. -/
theorem areFriends_comm {m n : ℕ} : AreFriends m n ↔ AreFriends n m :=
  ⟨AreFriends.symm, AreFriends.symm⟩

/-- Cross-multiplication identity $\sigma_1(m) n = \sigma_1(n) m$ for a friendly pair $(m, n)$. -/
theorem AreFriends.sigma_one_mul_eq {m n : ℕ} (h : AreFriends m n) :
    σ 1 m * n = σ 1 n * m := by
  have hab : (σ 1 m : ℚ) / (m : ℚ) = (σ 1 n : ℚ) / (n : ℚ) := by
    simpa only [abundancyIndex_eq_sigma_one_div] using h.abundancyIndex_eq
  have hm0 : (m : ℚ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr h.pos_left.ne'
  have hn0 : (n : ℚ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr h.pos_right.ne'
  exact_mod_cast (div_eq_div_iff hm0 hn0).mp hab

/-- No natural number is friendly with itself. -/
@[simp]
theorem not_areFriends_self (n : ℕ) : ¬ AreFriends n n := fun h ↦ h.ne rfl

/-- $0$ is not friendly with any natural number on the left. -/
@[simp]
theorem not_areFriends_zero_left (n : ℕ) : ¬ AreFriends 0 n :=
  fun h ↦ lt_irrefl 0 h.pos_left

/-- $0$ is not friendly with any natural number on the right. -/
@[simp]
theorem not_areFriends_zero_right (n : ℕ) : ¬ AreFriends n 0 :=
  fun h ↦ lt_irrefl 0 h.pos_right

/-- A natural number $n$ is *friendly* if there exists $m \in \mathbb{N}$ such that
`PaperLib.Nat.AreFriends n m`. -/
def IsFriendly (n : ℕ) : Prop := ∃ m, AreFriends n m

/-- Definitional unfolding of `PaperLib.Nat.IsFriendly`. -/
theorem isFriendly_def (n : ℕ) : IsFriendly n ↔ ∃ m, AreFriends n m := Iff.rfl

/-- Unfolding characterization of `PaperLib.Nat.IsFriendly`. -/
@[grind =]
theorem isFriendly_iff {n : ℕ} : IsFriendly n ↔ ∃ m, AreFriends n m := Iff.rfl

/-- Every friendly number is positive. -/
theorem IsFriendly.pos {n : ℕ} (h : IsFriendly n) : 0 < n :=
  let ⟨_, hm⟩ := h; hm.pos_left

/-- Every friendly number is nonzero. -/
theorem IsFriendly.ne_zero {n : ℕ} (h : IsFriendly n) : n ≠ 0 := h.pos.ne'

/-- $0$ is not friendly. -/
@[simp]
theorem not_isFriendly_zero : ¬ IsFriendly 0 := fun h ↦ lt_irrefl 0 h.pos

/-- $1$ is not friendly, since every $m > 1$ has $I(m) > 1 = I(1)$. -/
@[simp]
theorem not_isFriendly_one : ¬ IsFriendly 1 := by
  rintro ⟨m, hm⟩
  have hm1 : 1 < m := by have hpos := hm.pos_right; have hne := hm.ne; omega
  have hlt := abundancyIndex_lt_mul_right one_ne_zero hm1
  rw [one_mul, ← hm.abundancyIndex_eq] at hlt
  exact lt_irrefl _ hlt

/-- A natural number $n$ is *solitary* if $n > 0$ and $n$ is not friendly. -/
def IsSolitary (n : ℕ) : Prop := 0 < n ∧ ¬ IsFriendly n

/-- Definitional unfolding of `PaperLib.Nat.IsSolitary`. -/
theorem isSolitary_def (n : ℕ) : IsSolitary n ↔ 0 < n ∧ ¬ IsFriendly n := Iff.rfl

/-- Unfolding characterization of `PaperLib.Nat.IsSolitary`. -/
@[grind =]
theorem isSolitary_iff {n : ℕ} : IsSolitary n ↔ 0 < n ∧ ¬ IsFriendly n := Iff.rfl

/-- Every solitary number is positive. -/
theorem IsSolitary.pos {n : ℕ} (h : IsSolitary n) : 0 < n := h.1

/-- Every solitary number is nonzero. -/
theorem IsSolitary.ne_zero {n : ℕ} (h : IsSolitary n) : n ≠ 0 := h.1.ne'

/-- A solitary number is not friendly. -/
theorem IsSolitary.not_isFriendly {n : ℕ} (h : IsSolitary n) : ¬ IsFriendly n := h.2

/-- $0$ is not solitary. -/
@[simp]
theorem not_isSolitary_zero : ¬ IsSolitary 0 := fun h ↦ lt_irrefl 0 h.pos

/-- $1$ is solitary. -/
@[simp]
theorem isSolitary_one : IsSolitary 1 := ⟨_root_.Nat.one_pos, not_isFriendly_one⟩

/-- Any positive $n \in \mathbb{N}$ coprime to $\sigma_1(n)$ is solitary. -/
theorem isSolitary_of_coprime_sigma_one {n : ℕ} (hn : 0 < n) (hcop : n.Coprime (σ 1 n)) :
    IsSolitary n := by
  refine ⟨hn, fun ⟨m, hm⟩ ↦ ?_⟩
  have hdvd : n ∣ σ 1 n * m := ⟨σ 1 m, by rw [hm.sigma_one_mul_eq, mul_comm]⟩
  obtain ⟨k, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hk1 : 1 < k := by
    have hpos := hm.pos_right
    have hne := hm.ne
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hpos
    · rcases eq_or_ne k 1 with rfl | hk1'
      · exact absurd (mul_one n).symm hne
      · omega
  exact (abundancyIndex_lt_mul_right hn.ne' hk1).ne hm.abundancyIndex_eq

/-- Every prime power $p^k$ ($p$ prime, $k \in \mathbb{N}$) is solitary. -/
theorem Prime.pow_isSolitary {p : ℕ} (hp : p.Prime) (k : ℕ) : IsSolitary (p ^ k) :=
  isSolitary_of_coprime_sigma_one (pow_pos hp.pos k) ((hp.coprime_sigma_one_pow k).pow_left k)

/-- Every prime $p$ is solitary. -/
theorem Prime.isSolitary {p : ℕ} (hp : p.Prime) : IsSolitary p := by
  simpa only [pow_one] using Prime.pow_isSolitary hp 1

/-- $(6, 28)$ is a friendly pair, with common abundancy index $2$. -/
theorem areFriends_six_twentyEight : AreFriends 6 28 := by decide +kernel

/-- $6$ is friendly. -/
theorem isFriendly_six : IsFriendly 6 := ⟨28, areFriends_six_twentyEight⟩

/-- $28$ is friendly. -/
theorem isFriendly_twentyEight : IsFriendly 28 := ⟨6, areFriends_six_twentyEight.symm⟩

/-- $(30, 140)$ is a friendly pair, with common abundancy index $12 / 5$. -/
theorem areFriends_thirty_oneHundredForty : AreFriends 30 140 := by decide +kernel

/-- $30$ is friendly. -/
theorem isFriendly_thirty : IsFriendly 30 := ⟨140, areFriends_thirty_oneHundredForty⟩

/-- $140$ is friendly. -/
theorem isFriendly_oneHundredForty : IsFriendly 140 :=
  ⟨30, areFriends_thirty_oneHundredForty.symm⟩

/-- $2$ is solitary. -/
theorem isSolitary_two : IsSolitary 2 := Prime.isSolitary _root_.Nat.prime_two

/-- $3$ is solitary. -/
theorem isSolitary_three : IsSolitary 3 := Prime.isSolitary _root_.Nat.prime_three

/-- $4 = 2^2$ is solitary. -/
theorem isSolitary_four : IsSolitary 4 := by
  simpa using Prime.pow_isSolitary _root_.Nat.prime_two 2

/-- $5$ is solitary. -/
theorem isSolitary_five : IsSolitary 5 := Prime.isSolitary _root_.Nat.prime_five

/-- $7$ is solitary. -/
theorem isSolitary_seven : IsSolitary 7 := Prime.isSolitary _root_.Nat.prime_seven

end FriendlyAndSolitary

section RationalAbundancyProducts

/-- Geometric-sum formula $I(p^a) = \sum_{j=0}^a p^{-j}$ in $\mathbb{Q}$ for a prime $p$. -/
theorem abundancyIndex_prime_pow_eq_geom_sum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).abundancyIndex = ∑ j ∈ Finset.range (a + 1), ((p : ℚ) ^ j)⁻¹ := by
  rw [abundancyIndex_eq_sum_one_div_divisors (pow_ne_zero a hp.ne_zero),
    divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, _root_.Nat.cast_pow, one_div]

private lemma abundancyIndex_prod_prime_pow_fin {k : ℕ} {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex = ∏ i : Fin k, (p i ^ γ i).abundancyIndex := by
  classical
  let f : ℕ → ℕ := fun q ↦ if h : ∃ i : Fin k, p i = q then γ h.choose else 0
  have hf : ∀ i : Fin k, f (p i) = γ i := fun i ↦ by
    have hex : ∃ j : Fin k, p j = p i := ⟨i, rfl⟩
    simp only [f, dite_eq_left hex]
    exact congrArg γ (hpinj hex.choose_spec)
  have hS : ∀ q ∈ Finset.univ.image p, q.Prime := fun q hq ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp i
  have h1 : (∏ i : Fin k, p i ^ γ i) = ∏ q ∈ Finset.univ.image p, q ^ f q := by
    rw [Finset.prod_image hpinj.injOn]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hf i]
  have h2 : (∏ i : Fin k, (p i ^ γ i).abundancyIndex) =
      ∏ q ∈ Finset.univ.image p, (q ^ f q).abundancyIndex := by
    rw [Finset.prod_image hpinj.injOn]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hf i]
  rw [h1, h2]
  exact abundancyIndex_prod_prime_pow hS f

/-- Product of geometric sums $I(\prod_i p_i^{\gamma_i}) = \prod_i \sum_{j=0}^{\gamma_i} p_i^{-j}$
in $\mathbb{Q}$ for pairwise distinct primes $p_0, \dots, p_{k-1}$. -/
theorem abundancyIndex_prod_prime_pow_eq_geom_sum {k : ℕ} {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex =
      ∏ i : Fin k, ∑ j ∈ Finset.range (γ i + 1), ((p i : ℚ) ^ j)⁻¹ := by
  rw [abundancyIndex_prod_prime_pow_fin hp hpinj]
  exact Finset.prod_congr rfl fun i _ ↦ abundancyIndex_prime_pow_eq_geom_sum (hp i) (γ i)

/-- Closed-form product formula
$I(\prod_i p_i^{\gamma_i}) = \prod_i \frac{p_i^{\gamma_i + 1} - 1}{p_i^{\gamma_i}(p_i - 1)}$ in
$\mathbb{Q}$ for pairwise distinct primes $p_0, \dots, p_{k-1}$. -/
theorem abundancyIndex_prod_prime_pow_eq_sub_div {k : ℕ} {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex =
      ∏ i : Fin k, ((p i : ℚ) ^ (γ i + 1) - 1) / ((p i : ℚ) ^ γ i * ((p i : ℚ) - 1)) := by
  rw [abundancyIndex_prod_prime_pow_fin hp hpinj]
  exact Finset.prod_congr rfl fun i _ ↦ (hp i).abundancyIndex_pow_eq_sub_div (γ i)

/-- Prime-base antitonicity at a fixed exponent: for primes $p \le q$ and $a \in \mathbb{N}$,
$I(q^a) \le I(p^a)$. -/
theorem abundancyIndex_prime_pow_le_of_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (a : ℕ) :
    (q ^ a).abundancyIndex ≤ (p ^ a).abundancyIndex := by
  rw [abundancyIndex_prime_pow_eq_geom_sum hq a, abundancyIndex_prime_pow_eq_geom_sum hp a]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact inv_anti₀ (pow_pos (_root_.Nat.cast_pos.mpr hp.pos) j)
    (pow_le_pow_left₀ (_root_.Nat.cast_nonneg p) (_root_.Nat.cast_le.mpr hpq) j)

/-- Prime-base antitonicity for finite products of prime powers: for pairwise distinct primes
$p_0, \dots, p_{k-1}$ and pairwise distinct primes $q_0, \dots, q_{k-1}$ satisfying $p_i \le q_i$
for all $i$, $I(\prod_i q_i^{\gamma_i}) \le I(\prod_i p_i^{\gamma_i})$. -/
theorem abundancyIndex_prod_prime_pow_le_of_le {k : ℕ} {p q γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p)
    (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (hpq : ∀ i, p i ≤ q i) :
    (∏ i : Fin k, q i ^ γ i).abundancyIndex ≤ (∏ i : Fin k, p i ^ γ i).abundancyIndex := by
  rw [abundancyIndex_prod_prime_pow_fin hq hqinj, abundancyIndex_prod_prime_pow_fin hp hpinj]
  exact Finset.prod_le_prod₀ (fun i _ ↦ abundancyIndex_nonneg _)
    fun i _ ↦ abundancyIndex_prime_pow_le_of_le (hp i) (hq i) (hpq i) (γ i)

private lemma prime_pow_abundancyIndex_bounds {p : ℕ} (hp : p.Prime) (a : ℕ) :
    0 < (p ^ a).abundancyIndex ∧
      (p ^ a).abundancyIndex < (p : ℚ) / ((p : ℚ) - 1) := by
  refine ⟨abundancyIndex_pos (pow_pos hp.pos a), ?_⟩
  rw [hp.abundancyIndex_pow_eq_sub_div a]
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := _root_.Nat.ofNat_le_cast.mpr hp.two_le
  have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [div_lt_div_iff₀ (mul_pos (pow_pos hp0 a) hp1) hp1]
  have hlt : ((p : ℚ) ^ (a + 1) - 1) * ((p : ℚ) - 1) <
      (p : ℚ) ^ (a + 1) * ((p : ℚ) - 1) :=
    mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) hp1
  have hring : (p : ℚ) * ((p : ℚ) ^ a * ((p : ℚ) - 1)) =
      (p : ℚ) ^ (a + 1) * ((p : ℚ) - 1) := by ring
  linarith

/-- Strict rational Euler-product upper bound for a nonempty finite product of distinct prime
powers: $I(\prod_i p_i^{\gamma_i}) < \prod_i \frac{p_i}{p_i - 1}$ in $\mathbb{Q}$. -/
theorem abundancyIndex_prod_prime_pow_lt {k : ℕ} (hk : 0 < k) {p γ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin k, p i ^ γ i).abundancyIndex <
      ∏ i : Fin k, (p i : ℚ) / ((p i : ℚ) - 1) := by
  rw [abundancyIndex_prod_prime_pow_fin hp hpinj]
  exact Finset.prod_lt_prod_of_nonempty₀
    (fun i _ ↦ (prime_pow_abundancyIndex_bounds (hp i) (γ i)).1)
    (fun i _ ↦ (prime_pow_abundancyIndex_bounds (hp i) (γ i)).2)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- Strict rational Euler-product upper bound for every $n \ge 2$:
$I(n) < \prod_{p \mid n} \frac{p}{p - 1}$ in $\mathbb{Q}$. -/
theorem abundancyIndex_lt_prod_primeFactors_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    n.abundancyIndex < ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty :=
    ⟨n.minFac, mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, hn0⟩⟩
  rw [abundancyIndex_eq_prod_primeFactors hn0]
  exact Finset.prod_lt_prod_of_nonempty₀
    (fun p hp ↦ (prime_pow_abundancyIndex_bounds (prime_of_mem_primeFactors hp) _).1)
    (fun p hp ↦ (prime_pow_abundancyIndex_bounds (prime_of_mem_primeFactors hp) _).2) hne

end RationalAbundancyProducts

end PaperLib.Nat
