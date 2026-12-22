module

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient

import Mathlib.Data.Finset.NatDivisors

/-!
# Generalized GCD, $s$-Power-Free Integers, Klee's Totient, and Power-Divisor Counts

This module develops the foundational arithmetic functions and divisor-counting infrastructure for
Eckford Cohen's $s$-power generalizations of Euler's totient, the divisor-counting function, and
Ramanujan sums:

1. **Generalized greatest common divisor and $s$-power-free integers**: defines `Nat.genGcd`
   ($(m, n)_s$, returning $0$ when $s = 0$ or $m = n = 0$, and otherwise the largest $l^s$ with
   $l \ge 1$ dividing both $m$ and $n$) and `Nat.IsPowerFree` ($s$-power-free positive integers),
   establishing divisibility universality (`Nat.pow_dvd_genGcd_iff`), $s$-coprimality
   characterizations (`Nat.genGcd_eq_one_iff`, `Nat.genGcd_eq_one_iff_prime`), the power identity
   `(m ^ s, n ^ s)_s = (m.gcd n) ^ s` (`Nat.genGcd_pow_eq_pow_gcd`) with its gcd--lcm product
   law (`Nat.genGcd_pow_mul_lcm`), homogeneous scaling (`Nat.genGcd_mul_pow_left`), shift
   invariance (`Nat.genGcd_sub_pow_right`), coprime splitting (`Nat.genGcd_mul_coprime_right`), and
   cancellation of $s$-power-free factors (`Nat.isPowerFree_pow_dvd_iff`).
2. **Klee's totient function**: defines `ArithmeticFunction.kleeTotient` ($\Phi_s$), establishes
   $\Phi_1 = \varphi$ (`ArithmeticFunction.kleeTotient_one_left`), proves the divisor-sum identity
   $\sum_{d \mid n} \Phi_s(d^s) = n^s$ (`ArithmeticFunction.sum_divisors_kleeTotient_pow`),
   identifies $\Phi_s(r^s) = J_s(r)$ (`ArithmeticFunction.kleeTotient_pow_eq_jordanTotient`) with
   Jordan's totient `ArithmeticFunction.jordanTotient`, proves the Möbius summation formula
   `ArithmeticFunction.kleeTotient_eq_sum_moebius_int`, and proves multiplicativity
   (`ArithmeticFunction.isMultiplicative_kleeTotient`).
3. **Power-divisor count and elementary interval/divisor counts**: defines
   `ArithmeticFunction.powDivisorCount` ($\tau_s(n) = \#\{l \ge 1 : l^s \mid n\}$ for $s \ge 1$),
   identifies $\tau_1 = \sigma_0$ and $\tau_s(r^s) = \sigma_0(r)$
   (`ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero`), proves multiplicativity
   (`ArithmeticFunction.isMultiplicative_powDivisorCount`) and quotient monotonicity
   (`ArithmeticFunction.powDivisorCount_div_pow_le`), and establishes the elementary
   interval-multiple counts (`Nat.card_Icc_dvd_and_dvd`, `Nat.card_Icc_add_dvd_and_dvd_le`) and
   filtered-divisor counts (`Nat.card_divisors_filter_dvd`, `Nat.card_pow_divisors_filter_dvd`).

## Main declarations

- `PaperLib.Nat.genGcd`, `PaperLib.Nat.pow_dvd_genGcd_iff`, `PaperLib.Nat.genGcd_pow_eq_pow_gcd`,
  `PaperLib.Nat.genGcd_pow_mul_lcm`, `PaperLib.Nat.genGcd_mul_pow_left`,
  `PaperLib.Nat.genGcd_sub_pow_right`, `PaperLib.Nat.genGcd_mul_coprime_right`:
  generalized $s$-th power GCD and its divisibility and algebraic identities.
- `PaperLib.Nat.IsPowerFree`, `PaperLib.Nat.isPowerFree_pow_dvd_iff`: $s$-power-free integers and
  $s$-th power divisibility cancellation.
- `PaperLib.ArithmeticFunction.kleeTotient`,
  `PaperLib.ArithmeticFunction.sum_divisors_kleeTotient_pow`,
  `PaperLib.ArithmeticFunction.kleeTotient_pow_eq_jordanTotient`,
  `PaperLib.ArithmeticFunction.kleeTotient_eq_sum_moebius_int`,
  `PaperLib.ArithmeticFunction.isMultiplicative_kleeTotient`: Klee's totient $\Phi_s$, its
  relation to Jordan's totient $J_s$, Möbius formula, and multiplicativity.
- `PaperLib.ArithmeticFunction.powDivisorCount`,
  `PaperLib.ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero`,
  `PaperLib.ArithmeticFunction.powDivisorCount_div_pow_le`,
  `PaperLib.ArithmeticFunction.isMultiplicative_powDivisorCount`: $s$-th power divisor count
  $\tau_s$.
- `PaperLib.Nat.card_Icc_dvd_and_dvd`, `PaperLib.Nat.card_Icc_add_dvd_and_dvd_le`,
  `PaperLib.Nat.card_divisors_filter_dvd`, `PaperLib.Nat.card_pow_divisors_filter_dvd`:
  elementary multiple and divisor counting identities.

## References

- E. Cohen, *An extension of Ramanujan's sum*, Duke Math. J. **16** (1949), 85–90,
  `doi:10.1215/s0012-7094-49-01607-5`.
- E. Cohen, *Some totient functions*, Duke Math. J. **23** (1956), 515–522,
  `doi:10.1215/s0012-7094-56-02348-1`.
- V. L. Klee, *A generalization of Euler's $\varphi$-function*, Amer. Math. Monthly **55** (1948),
  358–359, `doi:10.2307/2304963`.
- P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer, 1986,
  `doi:10.1007/978-1-4613-8620-9`.
* Arya Chandran, K Vishnu Namboothiri, *Some asymptotic formulae involving Cohen-Ramanujan
  expansions*, arXiv:2303.09363 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Nat

/-! ### Generalized GCD -/

section GenGcd

/-- When `s ≠ 0` and `(m, n) ≠ (0, 0)`, the set of `s`-th power divisors of `gcd m n` is
nonempty (it contains `1 = 1 ^ s`). -/
theorem filter_pow_divisors_nonempty {s m n : ℕ} (h : ¬ (s = 0 ∨ (m = 0 ∧ n = 0))) :
    ((m.gcd n).divisors.filter fun d ↦ ∃ l < d + 1, 1 ≤ l ∧ d = l ^ s).Nonempty := by
  have hgcd : m.gcd n ≠ 0 := by
    rw [ne_eq, Nat.gcd_eq_zero_iff]
    tauto
  refine ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hgcd, ?_⟩⟩
  exact ⟨1, by omega, le_rfl, (one_pow s).symm⟩

/-- The generalized $s$-th power greatest common divisor $(m, n)_s$: returns $0$ when $s = 0$
or $m = n = 0$, and otherwise the largest $s$-th power $l^s$ ($l \ge 1$) dividing both $m$ and $n$.
-/
@[expose]
def genGcd (s m n : ℕ) : ℕ :=
  if h : s = 0 ∨ (m = 0 ∧ n = 0) then 0
  else ((m.gcd n).divisors.filter fun d ↦ ∃ l < d + 1, 1 ≤ l ∧ d = l ^ s).max'
    (filter_pow_divisors_nonempty h)

/-- Unfolded conditional definition of `Nat.genGcd`. -/
theorem genGcd_def (s m n : ℕ) :
    genGcd s m n = if h : s = 0 ∨ (m = 0 ∧ n = 0) then 0
      else ((m.gcd n).divisors.filter fun d ↦ ∃ l < d + 1, 1 ≤ l ∧ d = l ^ s).max'
        (filter_pow_divisors_nonempty h) := by
  rfl

/-- By convention, the $0$-th power generalized GCD vanishes identically. -/
@[simp]
theorem genGcd_zero_left (m n : ℕ) : genGcd 0 m n = 0 := by
  rw [genGcd_def, dite_eq_left]
  exact Or.inl rfl

/-- At $(0, 0)$, the generalized GCD vanishes for every $s \in \mathbb{N}$. -/
@[simp]
theorem genGcd_zero_zero (s : ℕ) : genGcd s 0 0 = 0 := by
  rw [genGcd_def, dite_eq_left]
  exact Or.inr ⟨rfl, rfl⟩

/-- Symmetry of the generalized GCD: $(m, n)_s = (n, m)_s$. -/
theorem genGcd_comm (s m n : ℕ) : genGcd s m n = genGcd s n m := by
  by_cases h : s = 0 ∨ (m = 0 ∧ n = 0)
  · have h' : s = 0 ∨ (n = 0 ∧ m = 0) := by tauto
    rw [genGcd_def, dite_eq_left h, genGcd_def, dite_eq_left h']
  · have h' : ¬ (s = 0 ∨ (n = 0 ∧ m = 0)) := by tauto
    rw [genGcd_def, dite_eq_right h, genGcd_def, dite_eq_right h']
    simp_rw [Nat.gcd_comm m n]

private theorem genGcd_mem_filter {s m n : ℕ} (hs : 1 ≤ s) (hmn : m ≠ 0 ∨ n ≠ 0) :
    genGcd s m n ∈ (m.gcd n).divisors.filter fun d ↦ ∃ l < d + 1, 1 ≤ l ∧ d = l ^ s := by
  have h : ¬ (s = 0 ∨ (m = 0 ∧ n = 0)) := by omega
  rw [genGcd_def, dite_eq_right h]
  exact Finset.max'_mem _ _

/-- For $1 \le s$ and $(m, n) \neq (0, 0)$, the generalized GCD $(m, n)_s$ is strictly positive. -/
theorem genGcd_pos {s m n : ℕ} (hs : 1 ≤ s) (hmn : m ≠ 0 ∨ n ≠ 0) :
    0 < genGcd s m n := by
  have hmem := Finset.mem_filter.mp (genGcd_mem_filter hs hmn)
  exact Nat.pos_of_mem_divisors hmem.1

/-- The generalized GCD $(m, n)_s$ vanishes if and only if $s = 0$ or $m = n = 0$. -/
theorem genGcd_eq_zero_iff {s m n : ℕ} : genGcd s m n = 0 ↔ s = 0 ∨ (m = 0 ∧ n = 0) := by
  by_cases h : s = 0 ∨ (m = 0 ∧ n = 0)
  · rw [genGcd_def, dite_eq_left h]
    exact iff_of_true rfl h
  · have h' : 1 ≤ s ∧ (m ≠ 0 ∨ n ≠ 0) := by omega
    exact iff_of_false (genGcd_pos h'.1 h'.2).ne' h

/-- Positivity characterization of `Nat.genGcd`. -/
theorem genGcd_pos_iff {s m n : ℕ} : 0 < genGcd s m n ↔ 1 ≤ s ∧ (m ≠ 0 ∨ n ≠ 0) := by
  rw [pos_iff_ne_zero, ne_eq, genGcd_eq_zero_iff]
  omega

/-- For $1 \le s$, $(m, n)_s$ divides $\gcd(m, n)$. -/
theorem genGcd_dvd_gcd {s m n : ℕ} (hs : 1 ≤ s) : genGcd s m n ∣ m.gcd n := by
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩
    simp
  · have hmn' : m ≠ 0 ∨ n ≠ 0 := by tauto
    exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (genGcd_mem_filter hs hmn')).1

/-- For $1 \le s$, $(m, n)_s$ divides $m$. -/
theorem genGcd_dvd_left {s m n : ℕ} (hs : 1 ≤ s) : genGcd s m n ∣ m :=
  (genGcd_dvd_gcd hs).trans (Nat.gcd_dvd_left m n)

/-- For $1 \le s$, $(m, n)_s$ divides $n$. -/
theorem genGcd_dvd_right {s m n : ℕ} (hs : 1 ≤ s) : genGcd s m n ∣ n :=
  (genGcd_dvd_gcd hs).trans (Nat.gcd_dvd_right m n)

/-- For $1 \le s$ and $(m, n) \neq (0, 0)$, $(m, n)_s = l^s$ for some $l \ge 1$. -/
theorem exists_pow_eq_genGcd {s m n : ℕ} (hs : 1 ≤ s) (hmn : m ≠ 0 ∨ n ≠ 0) :
    ∃ l, 1 ≤ l ∧ genGcd s m n = l ^ s := by
  obtain ⟨_, l, _, hl, heq⟩ := Finset.mem_filter.mp (genGcd_mem_filter hs hmn)
  exact ⟨l, hl, heq⟩

private theorem lcm_pow {l k s : ℕ} : (l.lcm k) ^ s = (l ^ s).lcm (k ^ s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  rcases eq_or_ne l 0 with rfl | hl
  · simp [Nat.zero_pow hspos]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Nat.zero_pow hspos]
  have hlcm : l.lcm k ≠ 0 := Nat.lcm_ne_zero hl hk
  refine Nat.eq_of_factorization_eq (pow_ne_zero s hlcm)
    (Nat.lcm_ne_zero (pow_ne_zero s hl) (pow_ne_zero s hk)) fun p ↦ ?_
  rw [Nat.factorization_pow, Nat.factorization_lcm (pow_ne_zero s hl) (pow_ne_zero s hk),
    Nat.factorization_pow, Nat.factorization_pow, smul_apply, Finsupp.sup_apply,
    smul_apply, smul_apply, Nat.factorization_lcm hl hk, Finsupp.sup_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rcases le_total (l.factorization p) (k.factorization p) with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (Nat.mul_le_mul_left s h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (Nat.mul_le_mul_left s h)]

/-- Divisibility characterization of the generalized GCD: for $1 \le s$ and $(m, n) \neq (0, 0)$,
$l^s \mid (m, n)_s$ if and only if $l^s \mid m$ and $l^s \mid n$. -/
theorem pow_dvd_genGcd_iff {s m n l : ℕ} (hs : 1 ≤ s) (hmn : m ≠ 0 ∨ n ≠ 0) :
    l ^ s ∣ genGcd s m n ↔ l ^ s ∣ m ∧ l ^ s ∣ n := by
  refine ⟨fun h ↦ ⟨h.trans (genGcd_dvd_left hs), h.trans (genGcd_dvd_right hs)⟩, ?_⟩
  rintro ⟨hlm, hln⟩
  rcases eq_or_ne l 0 with rfl | hl
  · rw [zero_pow (by omega), zero_dvd_iff] at hlm hln
    exact absurd ⟨hlm, hln⟩ (not_and_or.mpr hmn)
  obtain ⟨k, hk, heq⟩ := exists_pow_eq_genGcd hs hmn
  have hkm : k ^ s ∣ m := heq ▸ genGcd_dvd_left hs
  have hkn : k ^ s ∣ n := heq ▸ genGcd_dvd_right hs
  have hlcm_dvd : (l.lcm k) ^ s ∣ m.gcd n := by
    rw [lcm_pow]
    exact Nat.dvd_gcd (Nat.lcm_dvd hlm hkm) (Nat.lcm_dvd hln hkn)
  have hlcm_pos : 1 ≤ l.lcm k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hl (by omega))
  have hlcm_mem : (l.lcm k) ^ s ∈
      (m.gcd n).divisors.filter fun d ↦ ∃ t < d + 1, 1 ≤ t ∧ d = t ^ s := by
    have hgcd : m.gcd n ≠ 0 := by rwa [ne_eq, Nat.gcd_eq_zero_iff, not_and_or]
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hlcm_dvd, hgcd⟩, ?_⟩
    have hself : l.lcm k ≤ (l.lcm k) ^ s := Nat.le_self_pow (by omega) (l.lcm k)
    exact ⟨l.lcm k, by omega, hlcm_pos, rfl⟩
  have hle : (l.lcm k) ^ s ≤ genGcd s m n := by
    have h' : ¬ (s = 0 ∨ (m = 0 ∧ n = 0)) := by omega
    rw [genGcd_def, dite_eq_right h']
    exact Finset.le_max' _ _ hlcm_mem
  have hge : genGcd s m n ≤ (l.lcm k) ^ s := by
    rw [heq]
    exact Nat.pow_le_pow_left (Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right l k)) s
  have heq' : genGcd s m n = (l.lcm k) ^ s := le_antisymm hge hle
  rw [heq']
  exact pow_dvd_pow_of_dvd (Nat.dvd_lcm_left l k) s

/-- Generalized coprimality characterization: for $1 \le s$ and $(m, n) \neq (0, 0)$, $(m, n)_s = 1$
if and only if no $l > 1$ has $l^s$ dividing both $m$ and $n$. -/
theorem genGcd_eq_one_iff {s m n : ℕ} (hs : 1 ≤ s) (hmn : m ≠ 0 ∨ n ≠ 0) :
    genGcd s m n = 1 ↔ ∀ l : ℕ, 1 < l → ¬ (l ^ s ∣ m ∧ l ^ s ∣ n) := by
  refine ⟨fun h1 l hl ⟨hlm, hln⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hdvd : l ^ s ∣ 1 := h1 ▸ (pow_dvd_genGcd_iff hs hmn).mpr ⟨hlm, hln⟩
    have hpow1 : l ^ s = 1 := Nat.dvd_one.mp hdvd
    have hgt : 1 < l ^ s := Nat.one_lt_pow (by omega) hl
    omega
  · obtain ⟨l, hl1, heq⟩ := exists_pow_eq_genGcd hs hmn
    have hl_le : l ≤ 1 := by
      by_contra hlt
      push Not at hlt
      exact hno l hlt ⟨heq ▸ genGcd_dvd_left hs, heq ▸ genGcd_dvd_right hs⟩
    have hl_eq : l = 1 := le_antisymm hl_le hl1
    rw [heq, hl_eq, one_pow]

/-- Prime characterization of generalized coprimality: for $1 \le s$, $(m, n)_s = 1$ if and only
if no prime $p$ satisfies $p^s \mid m$ and $p^s \mid n$. -/
theorem genGcd_eq_one_iff_prime {s m n : ℕ} (hs : 1 ≤ s) :
    genGcd s m n = 1 ↔ ∀ p : ℕ, p.Prime → ¬ (p ^ s ∣ m ∧ p ^ s ∣ n) := by
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩
    refine iff_of_false (by simp) fun h ↦ h 2 Nat.prime_two ⟨dvd_zero _, dvd_zero _⟩
  · have hmn' : m ≠ 0 ∨ n ≠ 0 := by tauto
    rw [genGcd_eq_one_iff hs hmn']
    refine ⟨fun h p hp ↦ h p hp.one_lt, fun h l hl ⟨hlm, hln⟩ ↦ ?_⟩
    have hp_min := Nat.minFac_prime hl.ne'
    have hpl : l.minFac ^ s ∣ l ^ s := pow_dvd_pow_of_dvd (Nat.minFac_dvd l) s
    exact h _ hp_min ⟨hpl.trans hlm, hpl.trans hln⟩

/-- When $n = 1$ and $1 \le s$, $(m, 1)_s = 1$ for every $m \in \mathbb{N}$. -/
@[simp]
theorem genGcd_one_right {s : ℕ} (hs : 1 ≤ s) (m : ℕ) : genGcd s m 1 = 1 := by
  rw [genGcd_eq_one_iff_prime hs]
  intro p hp ⟨_, hp1⟩
  have hlt : 1 < p ^ s := Nat.one_lt_pow (by omega) hp.one_lt
  have hle : p ^ s ≤ 1 := Nat.le_of_dvd one_pos hp1
  omega

/-- When $m = 1$ and $1 \le s$, $(1, n)_s = 1$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem genGcd_one_middle {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : genGcd s 1 n = 1 := by
  rw [genGcd_comm, genGcd_one_right hs]

/-- At $s = 1$ and $(m, n) \neq (0, 0)$, the generalized GCD reduces to `Nat.gcd`. -/
theorem genGcd_one_left {m n : ℕ} (hmn : m ≠ 0 ∨ n ≠ 0) :
    genGcd 1 m n = Nat.gcd m n := by
  refine Nat.dvd_antisymm (genGcd_dvd_gcd le_rfl) ?_
  have hg : (m.gcd n) ^ 1 ∣ m ∧ (m.gcd n) ^ 1 ∣ n := by
    simpa only [pow_one] using ⟨Nat.gcd_dvd_left m n, Nat.gcd_dvd_right m n⟩
  simpa only [pow_one] using (pow_dvd_genGcd_iff le_rfl hmn).mpr hg

/-- Power homogeneity of the generalized GCD: $(m^s, n^s)_s = \gcd(m, n)^s$ for $1 \le s$. -/
theorem genGcd_pow_eq_pow_gcd {s : ℕ} (hs : 1 ≤ s) (m n : ℕ) :
    genGcd s (m ^ s) (n ^ s) = (Nat.gcd m n) ^ s := by
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩
    simp [Nat.zero_pow (by omega : 0 < s)]
  · have hmn' : m ^ s ≠ 0 ∨ n ^ s ≠ 0 := by
      rcases not_and_or.mp hmn with hm | hn
      · exact Or.inl (pow_ne_zero s hm)
      · exact Or.inr (pow_ne_zero s hn)
    refine Nat.dvd_antisymm ?_ ((pow_dvd_genGcd_iff hs hmn').mpr
      ⟨pow_dvd_pow_of_dvd (Nat.gcd_dvd_left m n) s,
       pow_dvd_pow_of_dvd (Nat.gcd_dvd_right m n) s⟩)
    obtain ⟨l, _, heq⟩ := exists_pow_eq_genGcd hs hmn'
    rw [heq]
    have hlm : l ∣ m := (Nat.pow_dvd_pow_iff (by omega)).mp (heq ▸ genGcd_dvd_left hs)
    have hln : l ∣ n := (Nat.pow_dvd_pow_iff (by omega)).mp (heq ▸ genGcd_dvd_right hs)
    exact pow_dvd_pow_of_dvd (Nat.dvd_gcd hlm hln) s

private theorem gcd_pow_left_right {s : ℕ} (m n : ℕ) :
    (Nat.gcd m n) ^ s = Nat.gcd (m ^ s) (n ^ s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Nat.zero_pow hspos]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.zero_pow hspos]
  refine Nat.eq_of_factorization_eq (pow_ne_zero s (Nat.gcd_ne_zero_left hm))
    (Nat.gcd_ne_zero_left (pow_ne_zero s hm)) fun p ↦ ?_
  rw [Nat.factorization_pow, Nat.factorization_gcd (pow_ne_zero s hm) (pow_ne_zero s hn),
    Nat.factorization_gcd hm hn, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, Finsupp.inf_apply, Finsupp.inf_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rcases le_total (m.factorization p) (n.factorization p) with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (Nat.mul_le_mul_left s h)]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (Nat.mul_le_mul_left s h)]

/-- Generalized GCD--LCM identity: for $1 \le s$, $(m^s, n^s)_s \cdot [m^s, n^s] = m^s n^s$. -/
theorem genGcd_pow_mul_lcm {s : ℕ} (hs : 1 ≤ s) (m n : ℕ) :
    genGcd s (m ^ s) (n ^ s) * Nat.lcm (m ^ s) (n ^ s) = m ^ s * n ^ s := by
  rw [genGcd_pow_eq_pow_gcd hs, gcd_pow_left_right, Nat.gcd_mul_lcm]

/-- Homogeneous scaling of `Nat.genGcd` by $e^s$: for $1 \le s$, $1 \le e$, and
$(m, n) \neq (0, 0)$, $(e^s m, e^s n)_s = e^s (m, n)_s$. -/
theorem genGcd_mul_pow_left {s e m n : ℕ} (hs : 1 ≤ s) (he : 1 ≤ e) (hmn : m ≠ 0 ∨ n ≠ 0) :
    genGcd s (e ^ s * m) (e ^ s * n) = e ^ s * genGcd s m n := by
  have hepow : 0 < e ^ s := pow_pos he s
  have hemn : e ^ s * m ≠ 0 ∨ e ^ s * n ≠ 0 := by
    rcases hmn with hm | hn
    · exact Or.inl (mul_ne_zero hepow.ne' hm)
    · exact Or.inr (mul_ne_zero hepow.ne' hn)
  obtain ⟨l, _, heq⟩ := exists_pow_eq_genGcd hs hmn
  obtain ⟨k, _, heq'⟩ := exists_pow_eq_genGcd hs hemn
  refine Nat.dvd_antisymm ?_ ?_
  · have hedvd : e ^ s ∣ k ^ s :=
      heq' ▸ (pow_dvd_genGcd_iff hs hemn).mpr ⟨dvd_mul_right _ m, dvd_mul_right _ n⟩
    obtain ⟨t, rfl⟩ := (Nat.pow_dvd_pow_iff (by omega)).mp hedvd
    have hkm : e ^ s * t ^ s ∣ e ^ s * m := by
      rw [← mul_pow]
      exact heq' ▸ genGcd_dvd_left hs
    have hkn : e ^ s * t ^ s ∣ e ^ s * n := by
      rw [← mul_pow]
      exact heq' ▸ genGcd_dvd_right hs
    have htm : t ^ s ∣ m := (Nat.mul_dvd_mul_iff_left hepow).mp hkm
    have htn : t ^ s ∣ n := (Nat.mul_dvd_mul_iff_left hepow).mp hkn
    rw [heq', mul_pow]
    exact Nat.mul_dvd_mul_left _ ((pow_dvd_genGcd_iff hs hmn).mpr ⟨htm, htn⟩)
  · rw [heq, ← mul_pow]
    exact (pow_dvd_genGcd_iff hs hemn).mpr
      ⟨mul_pow e l s ▸ Nat.mul_dvd_mul_left _ (heq ▸ genGcd_dvd_left hs),
       mul_pow e l s ▸ Nat.mul_dvd_mul_left _ (heq ▸ genGcd_dvd_right hs)⟩

/-- For $1 \le s$ and $1 \le r$, $(0, r^s)_s = r^s$. -/
theorem genGcd_self_pow_right {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    genGcd s 0 (r ^ s) = r ^ s := by
  have hrpow : r ^ s ≠ 0 := pow_ne_zero s (by omega)
  exact Nat.dvd_antisymm (genGcd_dvd_right hs)
    ((pow_dvd_genGcd_iff hs (Or.inr hrpow)).mpr ⟨dvd_zero _, dvd_rfl⟩)

/-- Shift invariance of `Nat.genGcd`: for $1 \le s$ and $1 \le m \le r^s$,
$(r^s - m, r^s)_s = (m, r^s)_s$. -/
theorem genGcd_sub_pow_right {s m r : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hle : m ≤ r ^ s) :
    genGcd s (r ^ s - m) (r ^ s) = genGcd s m (r ^ s) := by
  have hrpow : r ^ s ≠ 0 := by omega
  obtain ⟨l, _, heq1⟩ := exists_pow_eq_genGcd (m := r ^ s - m) hs (Or.inr hrpow)
  obtain ⟨k, _, heq2⟩ := exists_pow_eq_genGcd (m := m) hs (Or.inr hrpow)
  refine Nat.dvd_antisymm ?_ ?_
  · have h1 : l ^ s ∣ r ^ s := heq1 ▸ genGcd_dvd_right hs
    have h2 : l ^ s ∣ r ^ s - m := heq1 ▸ genGcd_dvd_left hs
    have hm_dvd : l ^ s ∣ m := by
      rw [← Nat.sub_sub_self hle]
      exact Nat.dvd_sub h1 h2
    exact heq1 ▸ (pow_dvd_genGcd_iff hs (Or.inr hrpow)).mpr ⟨hm_dvd, h1⟩
  · have h1 : k ^ s ∣ r ^ s := heq2 ▸ genGcd_dvd_right hs
    have h2 : k ^ s ∣ m := heq2 ▸ genGcd_dvd_left hs
    have hsub_dvd : k ^ s ∣ r ^ s - m := Nat.dvd_sub h1 h2
    exact heq2 ▸ (pow_dvd_genGcd_iff hs (Or.inr hrpow)).mpr ⟨hsub_dvd, h1⟩

/-- Modular reduction in the first argument: for $1 \le s$ and $m \neq 0$,
$(a \bmod m, m)_s = (a, m)_s$. -/
theorem genGcd_mod_left {s a m : ℕ} (hs : 1 ≤ s) (hm : m ≠ 0) :
    genGcd s (a % m) m = genGcd s a m := by
  have h1 : ¬ (s = 0 ∨ (a % m = 0 ∧ m = 0)) := by omega
  have h2 : ¬ (s = 0 ∨ (a = 0 ∧ m = 0)) := by omega
  have hgcd : (a % m).gcd m = a.gcd m := by
    rw [← Nat.gcd_rec m a, Nat.gcd_comm]
  rw [genGcd_def, dite_eq_right h1, genGcd_def, dite_eq_right h2]
  simp_rw [hgcd]

/-- Coprime splitting for generalized coprimality: for $1 \le s$ and $\gcd(m, n) = 1$,
$(a, mn)_s = 1$ if and only if $(a, m)_s = 1$ and $(a, n)_s = 1$. -/
theorem genGcd_mul_eq_one_iff_of_coprime {s a m n : ℕ} (hs : 1 ≤ s) (hmn : Nat.Coprime m n) :
    genGcd s a (m * n) = 1 ↔ genGcd s a m = 1 ∧ genGcd s a n = 1 := by
  simp only [genGcd_eq_one_iff_prime hs]
  constructor
  · intro h
    exact ⟨fun p hp ⟨hpa, hpm⟩ ↦ h p hp ⟨hpa, hpm.trans (dvd_mul_right m n)⟩,
      fun p hp ⟨hpa, hpn⟩ ↦ h p hp ⟨hpa, hpn.trans (dvd_mul_left n m)⟩⟩
  · rintro ⟨hm, hn⟩ p hp ⟨hpa, hpmn⟩
    by_cases hpm : p ∣ m
    · have hpn_not : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
      have hcop : Nat.Coprime (p ^ s) n := (hp.coprime_iff_not_dvd.mpr hpn_not).pow_left s
      exact hm p hp ⟨hpa, hcop.dvd_of_dvd_mul_right hpmn⟩
    · have hcop : Nat.Coprime (p ^ s) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left s
      exact hn p hp ⟨hpa, hcop.dvd_of_dvd_mul_left hpmn⟩

/-- Coprime $s$-th power splitting: for $1 \le s$ and $\gcd(r_1, r_2) = 1$,
$(a, (r_1 r_2)^s)_s = 1$ if and only if $(a, r_1^s)_s = 1$ and $(a, r_2^s)_s = 1$. -/
theorem genGcd_mul_coprime_right {s a r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr : Nat.Coprime r₁ r₂) :
    genGcd s a ((r₁ * r₂) ^ s) = 1 ↔
      genGcd s a (r₁ ^ s) = 1 ∧ genGcd s a (r₂ ^ s) = 1 := by
  rw [mul_pow]
  exact genGcd_mul_eq_one_iff_of_coprime hs (hr.pow s s)

end GenGcd

/-! ### $s$-Power-Free Integers -/

section PowerFree

/-- A positive integer $k$ is $s$-power-free if no prime $p$ satisfies $p^s \mid k$. -/
@[expose]
def IsPowerFree (s k : ℕ) : Prop :=
  k ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ s ∣ k)

/-- Unfolded definition of `PaperLib.Nat.IsPowerFree`. -/
theorem isPowerFree_def (s k : ℕ) :
    IsPowerFree s k = (k ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ s ∣ k)) := by
  rfl

/-- Characterization of `PaperLib.Nat.IsPowerFree` as a non-zero integer with no prime $s$-th power
divisors. -/
@[grind =]
theorem isPowerFree_iff (s k : ℕ) :
    IsPowerFree s k ↔ k ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ s ∣ k) :=
  Iff.rfl

/-- No integer is $0$-power-free, since $p^0 = 1$ divides every integer. -/
theorem isPowerFree_zero_left (k : ℕ) : ¬ IsPowerFree 0 k := by
  intro ⟨_, h⟩
  exact h 2 Nat.prime_two (by simp)

/-- For $1 \le s$, $1$ is $s$-power-free. -/
theorem isPowerFree_one_right {s : ℕ} (hs : 1 ≤ s) : IsPowerFree s 1 := by
  refine ⟨one_ne_zero, fun p hp hpd ↦ ?_⟩
  have hgt : 1 < p ^ s := Nat.one_lt_pow (by omega) hp.one_lt
  have hle : p ^ s ≤ 1 := Nat.le_of_dvd one_pos hpd
  omega

/-- An integer is $1$-power-free if and only if it equals $1$. -/
theorem isPowerFree_one_left_iff (k : ℕ) : IsPowerFree 1 k ↔ k = 1 := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
  · by_contra hk1
    have hp := Nat.minFac_prime hk1
    exact h k.minFac hp (by simpa only [pow_one] using Nat.minFac_dvd k)
  · rintro rfl
    exact isPowerFree_one_right le_rfl

/-- An integer is $2$-power-free if and only if it is squarefree. -/
theorem isPowerFree_two_left_iff (k : ℕ) : IsPowerFree 2 k ↔ Squarefree k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [isPowerFree_iff, not_squarefree_zero]
  · rw [Nat.squarefree_iff_prime_squarefree]
    simp only [isPowerFree_iff, hk0, ne_eq, not_false_eq_true, true_and, sq]

/-- Cancellation of an $s$-power-free factor from $s$-th power divisibility: for $1 \le s$,
$s$-power-free $k$, and $1 \le m$, $d^s \mid m^s k$ if and only if $d \mid m$. -/
theorem isPowerFree_pow_dvd_iff {s k m d : ℕ} (hs : 1 ≤ s) (hk : IsPowerFree s k)
    (hm : 1 ≤ m) : d ^ s ∣ m ^ s * k ↔ d ∣ m := by
  refine ⟨fun hdvd ↦ ?_, fun hdm ↦ (pow_dvd_pow_of_dvd hdm s).trans (dvd_mul_right _ k)⟩
  have hm0 : m ≠ 0 := by omega
  have hmk0 : m ^ s * k ≠ 0 := mul_ne_zero (pow_ne_zero s hm0) hk.1
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [zero_pow (by omega), zero_dvd_iff] at hdvd
    exact absurd hdvd hmk0
  · exact (Nat.factorization_le_iff_dvd hd0 hm0).mp (Finsupp.le_def.mpr fun p ↦ by
    by_cases hp : p.Prime
    · have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero s hd0) hmk0).mpr hdvd p
      rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero s hm0) hk.1,
        Nat.factorization_pow, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul] at hle
      have hk_lt : k.factorization p < s := by
        by_contra hge
        push Not at hge
        exact hk.2 p hp ((hp.pow_dvd_iff_le_factorization hk.1).mpr hge)
      have hmul_lt : s * d.factorization p < s * (m.factorization p + 1) := by
        calc
          s * d.factorization p ≤ s * m.factorization p + k.factorization p := hle
          _ < s * m.factorization p + s := by omega
          _ = s * (m.factorization p + 1) := by ring
      have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp])

end PowerFree

/-! ### Elementary Interval-Multiple and Divisor-Counting Lemmas -/

section Counting

/-- For $1 \le k$, the number of multiples of $k$ in $\{1, \dots, N\}$ equals
$\lfloor N / k \rfloor$. -/
theorem card_Icc_dvd {k N : ℕ} (hk : 1 ≤ k) :
    ((Finset.Icc 1 N).filter (fun n ↦ k ∣ n)).card = N / k := by
  rw [← Finset.card_range (N / k)]
  refine Finset.card_bij (fun n _ ↦ n / k - 1) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    obtain ⟨q, rfl⟩ := hn.2
    have hq_pos : 0 < q := by
      rcases eq_or_ne q 0 with rfl | hq
      · simp at hn
      · exact Nat.pos_of_ne_zero hq
    rw [Nat.mul_div_right _ hk]
    have hq_le : q ≤ N / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hn.1.2)
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    obtain ⟨q₁, rfl⟩ := hn₁.2
    obtain ⟨q₂, rfl⟩ := hn₂.2
    rw [Nat.mul_div_right _ hk, Nat.mul_div_right _ hk] at heq
    have hq₁ : 0 < q₁ := by
      rcases eq_or_ne q₁ 0 with rfl | hq
      · simp at hn₁
      · exact Nat.pos_of_ne_zero hq
    have hq₂ : 0 < q₂ := by
      rcases eq_or_ne q₂ 0 with rfl | hq
      · simp at hn₂
      · exact Nat.pos_of_ne_zero hq
    have hq : q₁ = q₂ := by omega
    rw [hq]
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨k * (j + 1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right k (j + 1)⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      · calc
          k * (j + 1) ≤ k * (N / k) := Nat.mul_le_mul_left k (by omega)
          _ ≤ N := Nat.mul_div_le N k
    · rw [Nat.mul_div_right _ hk]
      omega

/-- For $1 \le d, e$, the number of $n \in \{1, \dots, N\}$ divisible by both $d$ and $e$ equals
$\lfloor N / [d, e] \rfloor$. -/
theorem card_Icc_dvd_and_dvd {d e N : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n)).card = N / Nat.lcm d e := by
  have hlcm : 1 ≤ Nat.lcm d e :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  simp_rw [← Nat.lcm_dvd_iff]
  exact card_Icc_dvd hlcm

/-- For $1 \le d, e$ and $h \in \mathbb{N}$, the number of $n \in \{1, \dots, N\}$ with
$d \mid n + h$ and $e \mid n + h$ is at most $\lfloor (N + h) / [d, e] \rfloor$. -/
theorem card_Icc_add_dvd_and_dvd_le {d e N h : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n + h ∧ e ∣ n + h)).card ≤ (N + h) / Nat.lcm d e := by
  rw [← card_Icc_dvd_and_dvd hd he (N := N + h)]
  refine Finset.card_le_card_of_injOn (fun n ↦ n + h) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

/-- For $n \neq 0$ and $\delta \mid n$, the number of divisors of $n$ divisible by $\delta$ equals
$\sigma_0(n / \delta)$. -/
theorem card_divisors_filter_dvd {n δ : ℕ} (hn : n ≠ 0) (hδ : δ ∣ n) :
    (n.divisors.filter (δ ∣ ·)).card = ArithmeticFunction.sigma 0 (n / δ) := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have hδ0 : δ ≠ 0 := fun h ↦ hn (by rw [h, zero_dvd_iff] at hδ; exact hδ)
  have hδpos : 0 < δ := Nat.pos_of_ne_zero hδ0
  have hnd0 : n / δ ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hδ).mpr ⟨hn, hδ0⟩
  refine Finset.card_bij (fun d _ ↦ d / δ) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    refine ⟨?_, hnd0⟩
    obtain ⟨t, rfl⟩ := hd.2
    rw [Nat.mul_div_right t hδpos]
    exact (Nat.mul_dvd_mul_iff_left hδpos).mp (hd.1.1.trans (Nat.mul_div_cancel' hδ).symm.dvd)
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter] at hd₁ hd₂
    calc
      d₁ = δ * (d₁ / δ) := (Nat.mul_div_cancel' hd₁.2).symm
      _ = δ * (d₂ / δ) := by rw [heq]
      _ = d₂ := Nat.mul_div_cancel' hd₂.2
  · intro t ht
    rw [Nat.mem_divisors] at ht
    refine ⟨δ * t, ?_, Nat.mul_div_right t hδpos⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hdvd : δ * t ∣ n := (Nat.mul_dvd_mul_left δ ht.1).trans (Nat.mul_div_cancel' hδ).dvd
    exact ⟨⟨hdvd, hn⟩, dvd_mul_right δ t⟩

end Counting

end Nat

/-! ### Klee's Totient Function and Power-Divisor Count -/

namespace ArithmeticFunction

open _root_.ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma ArithmeticFunction.zeta

section KleeTotient

/-- Klee's totient function $\Phi_s \in \mathcal{A}(\mathbb{N})$: vanishes at $s = 0$ or $n = 0$,
and for $s, n \ge 1$ counts $m \in \{1, \dots, n\}$ satisfying $(m, n)_s = 1$. -/
@[expose]
def kleeTotient (s : ℕ) : ArithmeticFunction ℕ where
  toFun n := if s = 0 then 0 else ((Finset.Icc 1 n).filter (Nat.genGcd s · n = 1)).card
  map_zero' := by simp

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.kleeTotient`. -/
theorem kleeTotient_def (s : ℕ) :
    kleeTotient s =
      ⟨fun n ↦ if s = 0 then 0 else ((Finset.Icc 1 n).filter (Nat.genGcd s · n = 1)).card,
        by simp⟩ := by
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.kleeTotient` at `s, n : ℕ`. -/
@[simp, grind =]
theorem kleeTotient_apply (s n : ℕ) :
    kleeTotient s n = if s = 0 then 0 else ((Finset.Icc 1 n).filter (Nat.genGcd s · n = 1)).card :=
  rfl

/-- For $s = 0$, Klee's totient vanishes identically: `kleeTotient 0 = 0`. -/
theorem kleeTotient_zero_left : kleeTotient 0 = 0 := by
  ext n
  simp

/-- For $1 \le s$, `kleeTotient s 1 = 1`. -/
theorem kleeTotient_one_right {s : ℕ} (hs : 1 ≤ s) : kleeTotient s 1 = 1 := by
  rw [kleeTotient_apply, ite_eq_right (by omega)]
  have heq : (Finset.Icc 1 1).filter (Nat.genGcd s · 1 = 1) = {1} := by
    ext m
    simp [Nat.genGcd_one_right hs]
  rw [heq, Finset.card_singleton]

/-- At $s = 1$, Klee's totient coincides with Euler's totient `ArithmeticFunction.totient`. -/
theorem kleeTotient_one_left : kleeTotient 1 = totient := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [kleeTotient_apply, ite_eq_right one_ne_zero, totient_apply, Nat.totient_eq_card_coprime]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    refine Finset.card_bij (fun m _ ↦ m % n) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt m hn_pos, ?_⟩
      rw [Nat.genGcd_one_left (Or.inr hn)] at hm
      rw [Nat.Coprime, Nat.gcd_comm, ← hm.2, ← Nat.gcd_rec n m, Nat.gcd_comm]
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      rcases lt_or_eq_of_le hm₁.1.2 with h₁ | rfl <;> rcases lt_or_eq_of_le hm₂.1.2 with h₂ | rfl
      · simpa only [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using heq
      · rw [Nat.mod_self, Nat.mod_eq_of_lt h₁] at heq
        omega
      · rw [Nat.mod_self, Nat.mod_eq_of_lt h₂] at heq
        omega
      · rfl
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rcases eq_or_ne a 0 with rfl | ha0
      · have hn1 : n = 1 := Nat.coprime_zero_right n |>.mp ha.2
        subst hn1
        exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
          Nat.genGcd_one_right le_rfl 1⟩, Nat.mod_self 1⟩
      · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, ha.1.le⟩, ?_⟩,
          Nat.mod_eq_of_lt ha.1⟩
        rw [Nat.genGcd_one_left (Or.inr hn), Nat.gcd_comm]
        exact ha.2

/-- Upper bound: $\Phi_s(n) \le n$ for all $s, n \in \mathbb{N}$. -/
theorem kleeTotient_le (s n : ℕ) : kleeTotient s n ≤ n := by
  rw [kleeTotient_apply]
  split_ifs
  · exact Nat.zero_le n
  · exact (Finset.card_filter_le _ _).trans (by simp)

/-- Positivity: for $1 \le s$ and $1 \le n$, $0 < \Phi_s(n)$. -/
theorem kleeTotient_pos {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) : 0 < kleeTotient s n := by
  rw [kleeTotient_apply, ite_eq_right (by omega)]
  refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩⟩
  exact Nat.genGcd_one_middle hs n

/-- Divisor-sum identity for Klee's totient on $s$-th powers: for $1 \le s$ and $1 \le n$,
$\sum_{d \mid n} \Phi_s(d^s) = n^s$. -/
theorem sum_divisors_kleeTotient_pow {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, kleeTotient s (d ^ s) = n ^ s := by
  have hn0 : n ≠ 0 := by omega
  have hns0 : n ^ s ≠ 0 := pow_ne_zero s hn0
  rw [← Nat.sum_div_divisors n (fun d ↦ kleeTotient s (d ^ s))]
  have hcard : n ^ s = (Finset.Icc 1 (n ^ s)).card := by simp
  rw [hcard]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.Icc 1 (n ^ s)) (t := n.divisors.image (· ^ s))
    (f := fun m ↦ Nat.genGcd s m (n ^ s)) fun m _ ↦ by
      obtain ⟨l, _, heq⟩ := Nat.exists_pow_eq_genGcd hs (Or.inr hns0)
      have hldvd : l ∣ n := (Nat.pow_dvd_pow_iff (by omega)).mp (heq ▸ Nat.genGcd_dvd_right hs)
      exact Finset.mem_image.mpr ⟨l, Nat.mem_divisors.mpr ⟨hldvd, hn0⟩, heq.symm⟩
  rw [hpart, Finset.sum_image]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hds_pos : 0 < d ^ s := pow_pos hd_pos s
    have hnd_pos : 0 < (n / d) ^ s := pow_pos (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos) s
    have hmul_eq : d ^ s * (n / d) ^ s = n ^ s := by
      rw [← mul_pow, Nat.mul_div_cancel' hd_dvd]
    rw [kleeTotient_apply, ite_eq_right (by omega)]
    refine Finset.card_bij (fun a _ ↦ d ^ s * a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hds_pos.ne' (by omega)), ?_⟩, ?_⟩
      · calc
          d ^ s * a ≤ d ^ s * (n / d) ^ s := Nat.mul_le_mul_left _ ha.1.2
          _ = n ^ s := hmul_eq
      · rw [← hmul_eq, Nat.genGcd_mul_pow_left hs hd_pos (Or.inr hnd_pos.ne'), ha.2, mul_one]
    · intro a₁ _ a₂ _ heq
      exact Nat.mul_left_cancel hds_pos heq
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hdvd_m : d ^ s ∣ m := hm.2 ▸ Nat.genGcd_dvd_left hs
      obtain ⟨a, rfl⟩ := hdvd_m
      have ha_pos : 1 ≤ a := by
        rcases eq_or_ne a 0 with rfl | ha0
        · simp at hm
        · exact Nat.pos_of_ne_zero ha0
      have ha_le : a ≤ (n / d) ^ s := by
        rw [← hmul_eq] at hm
        exact Nat.le_of_mul_le_mul_left hm.1.2 hds_pos
      have ha_gcd : Nat.genGcd s a ((n / d) ^ s) = 1 := by
        have hmul := hm.2
        rw [← hmul_eq, Nat.genGcd_mul_pow_left hs hd_pos (Or.inr hnd_pos.ne')] at hmul
        exact Nat.eq_of_mul_eq_mul_left hds_pos (hmul.trans (mul_one _).symm)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_gcd⟩, rfl⟩
  · intro x _ y _ hxy
    exact Nat.pow_left_injective (by omega) hxy

/-- Identification of Klee's totient on $s$-th powers with Jordan's totient:
for $1 \le s$ and $r \in \mathbb{N}$, $\Phi_s(r^s) = J_s(r)$. -/
theorem kleeTotient_pow_eq_jordanTotient {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    (kleeTotient s (r ^ s) : ℤ) = jordanTotient s r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_pow (by omega), _root_.ArithmeticFunction.map_zero,
        _root_.ArithmeticFunction.map_zero, Nat.cast_zero]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have h1 : ∑ d ∈ r.divisors, (kleeTotient s (d ^ s) : ℤ) = (r : ℤ) ^ s := by
        exact_mod_cast sum_divisors_kleeTotient_pow hs hr1
      have h2 := sum_divisors_jordanTotient s hr0
      rw [← Nat.insert_self_properDivisors hr0, Finset.sum_insert Nat.self_notMem_properDivisors]
        at h1 h2
      have hprop : ∑ d ∈ r.properDivisors, (kleeTotient s (d ^ s) : ℤ) =
          ∑ d ∈ r.properDivisors, jordanTotient s d :=
        Finset.sum_congr rfl fun d hd ↦ ih d (Nat.mem_properDivisors.mp hd).2
      rw [hprop] at h1
      exact add_right_cancel (h1.trans h2.symm)

/-- Möbius summation formula for Klee's totient: for $1 \le s$ and $1 \le n$,
$\Phi_s(n) = \sum_{d^s \mid n} \mu(d)\,\lfloor n / d^s \rfloor$. -/
theorem kleeTotient_eq_sum_moebius_int {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (kleeTotient s n : ℤ) =
      ∑ d ∈ n.divisors.filter (fun d ↦ d ^ s ∣ n), μ d * ((n / d ^ s : ℕ) : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  let S := n.divisors.filter (fun d ↦ d ^ s ∣ n)
  have hind : ∀ m ∈ Finset.Icc 1 n,
      (if Nat.genGcd s m n = 1 then (1 : ℤ) else 0) =
        ∑ d ∈ S, (if d ^ s ∣ m then μ d else 0) := by
    intro m _
    obtain ⟨l, hl1, hl_eq⟩ := Nat.exists_pow_eq_genGcd hs (Or.inr hn0)
    have hfilt : S.filter (fun d ↦ d ^ s ∣ m) = l.divisors := by
      ext d
      simp only [S, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨⟨_, hdn⟩, hdm⟩ ↦ ?_, fun hdl ↦ ?_⟩
      · have hdl_pow : d ^ s ∣ l ^ s :=
          hl_eq ▸ (Nat.pow_dvd_genGcd_iff hs (Or.inr hn0)).mpr ⟨hdm, hdn⟩
        exact ⟨(Nat.pow_dvd_pow_iff (by omega)).mp hdl_pow, by omega⟩
      · have hdl_pow : d ^ s ∣ Nat.genGcd s m n :=
          hl_eq ▸ pow_dvd_pow_of_dvd hdl.1 s
        have hdm : d ^ s ∣ m := hdl_pow.trans (Nat.genGcd_dvd_left hs)
        have hdn : d ^ s ∣ n := hdl_pow.trans (Nat.genGcd_dvd_right hs)
        have hd_dvd_pow : d ∣ d ^ s := dvd_pow_self d (by omega)
        exact ⟨⟨⟨hd_dvd_pow.trans hdn, hn0⟩, hdn⟩, hdm⟩
    rw [← Finset.sum_filter, hfilt]
    have hmu : ∑ d ∈ l.divisors, μ d = (1 : ArithmeticFunction ℤ) l := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    rw [hmu, ArithmeticFunction.one_apply]
    have hl_iff : l = 1 ↔ Nat.genGcd s m n = 1 := by
      rw [hl_eq]
      refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
      by_contra hne
      have hgt : 1 < l := by omega
      have hp := Nat.one_lt_pow (by omega : s ≠ 0) hgt
      omega
    simp only [hl_iff]
  calc
    (kleeTotient s n : ℤ)
      = ((Finset.Icc 1 n).filter (Nat.genGcd s · n = 1)).card := by
        rw [kleeTotient_apply, ite_eq_right (by omega)]
    _ = ∑ m ∈ Finset.Icc 1 n, (if Nat.genGcd s m n = 1 then (1 : ℤ) else 0) := by
        simp
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ S, (if d ^ s ∣ m then μ d else 0) := by
        exact_mod_cast Finset.sum_congr rfl hind
    _ = ∑ d ∈ S, ∑ m ∈ Finset.Icc 1 n, (if d ^ s ∣ m then μ d else 0) := Finset.sum_comm
    _ = ∑ d ∈ S, μ d * ((n / d ^ s : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hds_pos : 1 ≤ d ^ s := Nat.one_le_pow s d hd_pos
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          Nat.card_Icc_dvd hds_pos]

private theorem kleeTotient_eq_card_zmod {s n : ℕ} (hs : 1 ≤ s) [NeZero n] :
    kleeTotient s n = (Finset.univ.filter fun x : ZMod n ↦ Nat.genGcd s x.val n = 1).card := by
  have hn : n ≠ 0 := NeZero.ne n
  have hn_pos : 0 < n := NeZero.pos n
  rw [kleeTotient_apply, ite_eq_right (by omega)]
  refine Finset.card_bij (fun a _ ↦ (a : ZMod n)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.genGcd_mod_left hs hn]
    exact ha.2
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    rcases lt_or_eq_of_le ha₁.1.2 with h₁ | rfl <;> rcases lt_or_eq_of_le ha₂.1.2 with h₂ | rfl
    · simpa only [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using hval
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h₁] at hval
      omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h₂] at hval
      omega
    · rfl
  · intro x hx
    rw [Finset.mem_filter] at hx
    rcases eq_or_ne x.val 0 with hx0 | hx0
    · refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, le_rfl⟩, ?_⟩, ?_⟩
      · have h0 := hx.2
        rw [hx0] at h0
        rw [← Nat.genGcd_mod_left hs hn, Nat.mod_self]
        exact h0
      · apply ZMod.val_injective n
        rw [ZMod.val_natCast, Nat.mod_self, hx0]
    · refine ⟨x.val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx0, (ZMod.val_lt x).le⟩, hx.2⟩,
        ZMod.natCast_zmod_val x⟩

/-- Klee's totient $\Phi_s$ is a multiplicative arithmetic function for every $s \ge 1$. -/
@[arith_mult]
theorem isMultiplicative_kleeTotient {s : ℕ} (hs : 1 ≤ s) :
    (kleeTotient s).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨kleeTotient_one_right hs, fun {m n} hm hn hmn ↦ ?_⟩
  let _ : NeZero m := ⟨hm⟩
  let _ : NeZero n := ⟨hn⟩
  let _ : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [kleeTotient_eq_card_zmod hs, kleeTotient_eq_card_zmod hs, kleeTotient_eq_card_zmod hs,
    ← Finset.card_product]
  let e := ZMod.chineseRemainder hmn
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hfst : (e x).1.val = x.val % m := by
      have hx_cast : (e x).1 = (x.val : ZMod m) := by
        simpa only [ZMod.natCast_zmod_val, Prod.fst_natCast] using
          congrArg Prod.fst (map_natCast e x.val)
      rw [hx_cast, ZMod.val_natCast]
    have hsnd : (e x).2.val = x.val % n := by
      have hx_cast : (e x).2 = (x.val : ZMod n) := by
        simpa only [ZMod.natCast_zmod_val, Prod.snd_natCast] using
          congrArg Prod.snd (map_natCast e x.val)
      rw [hx_cast, ZMod.val_natCast]
    have hsplit := (Nat.genGcd_mul_eq_one_iff_of_coprime hs hmn).mp hx.2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, hfst, hsnd,
      Nat.genGcd_mod_left hs hm, Nat.genGcd_mod_left hs hn]
    exact ⟨⟨Finset.mem_univ _, hsplit.1⟩, ⟨Finset.mem_univ _, hsplit.2⟩⟩
  · rintro ⟨y, z⟩ hyz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hyz
    refine ⟨e.symm (y, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply _⟩
    set x := e.symm (y, z)
    have hy_eq : y = (x.val : ZMod m) := by
      have h1 := congrArg Prod.fst (e.apply_symm_apply (y, z))
      have h2 : (e x).1 = (x.val : ZMod m) := by
        simpa only [ZMod.natCast_zmod_val, Prod.fst_natCast] using
          congrArg Prod.fst (map_natCast e x.val)
      exact h1.symm.trans h2
    have hz_eq : z = (x.val : ZMod n) := by
      have h1 := congrArg Prod.snd (e.apply_symm_apply (y, z))
      have h2 : (e x).2 = (x.val : ZMod n) := by
        simpa only [ZMod.natCast_zmod_val, Prod.snd_natCast] using
          congrArg Prod.snd (map_natCast e x.val)
      exact h1.symm.trans h2
    have hy_val : y.val = x.val % m := by rw [hy_eq, ZMod.val_natCast]
    have hz_val : z.val = x.val % n := by rw [hz_eq, ZMod.val_natCast]
    rw [Nat.genGcd_mul_eq_one_iff_of_coprime hs hmn, ← Nat.genGcd_mod_left hs hm,
      ← Nat.genGcd_mod_left hs hn, ← hy_val, ← hz_val]
    exact ⟨hyz.1.2, hyz.2.2⟩

end KleeTotient

/-! ### Power-Divisor Count $\tau_s$ -/

section PowDivisorCount

/-- The $s$-th power divisor count $\tau_s \in \mathcal{A}(\mathbb{N})$: vanishes at $s = 0$ or
$n = 0$, and for $s, n \ge 1$ counts positive integers $l \ge 1$ such that $l^s \mid n$. -/
@[expose]
def powDivisorCount (s : ℕ) : ArithmeticFunction ℕ where
  toFun n := if s = 0 then 0 else (n.divisors.filter (fun l ↦ l ^ s ∣ n)).card
  map_zero' := by simp

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.powDivisorCount`. -/
theorem powDivisorCount_def (s : ℕ) :
    powDivisorCount s =
      ⟨fun n ↦ if s = 0 then 0 else (n.divisors.filter (fun l ↦ l ^ s ∣ n)).card, by simp⟩ := by
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.powDivisorCount` at `s, n : ℕ`. -/
@[simp, grind =]
theorem powDivisorCount_apply (s n : ℕ) :
    powDivisorCount s n = if s = 0 then 0 else (n.divisors.filter (fun l ↦ l ^ s ∣ n)).card :=
  rfl

/-- For $s = 0$, `powDivisorCount 0 = 0`. -/
theorem powDivisorCount_zero_left : powDivisorCount 0 = 0 := by
  ext n
  simp

/-- For $1 \le s$, `powDivisorCount s 1 = 1`. -/
theorem powDivisorCount_one_right {s : ℕ} (hs : 1 ≤ s) : powDivisorCount s 1 = 1 := by
  rw [powDivisorCount_apply, ite_eq_right (by omega)]
  have heq : (1 : ℕ).divisors.filter (fun l ↦ l ^ s ∣ 1) = {1} := by
    ext l
    simp [show s ≠ 0 by omega]
  rw [heq, Finset.card_singleton]

/-- At $s = 1$, `powDivisorCount 1` coincides with the divisor count `σ 0`. -/
theorem powDivisorCount_one_left : powDivisorCount 1 = σ 0 := by
  ext n
  rw [powDivisorCount_apply, ite_eq_right one_ne_zero, sigma_zero_apply]
  have heq : n.divisors.filter (fun l ↦ l ^ 1 ∣ n) = n.divisors := by
    ext l
    simp only [Finset.mem_filter, pow_one, and_iff_left_iff_imp]
    exact Nat.dvd_of_mem_divisors
  rw [heq]

/-- On $s$-th powers with $1 \le s$, `powDivisorCount s (r ^ s)` equals `σ 0 r`. -/
theorem powDivisorCount_pow_eq_sigma_zero {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    powDivisorCount s (r ^ s) = σ 0 r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Nat.zero_pow (by omega : 0 < s)]
  · have hrs0 : r ^ s ≠ 0 := pow_ne_zero s hr0
    rw [powDivisorCount_apply, ite_eq_right (by omega), sigma_zero_apply]
    have heq : (r ^ s).divisors.filter (fun l ↦ l ^ s ∣ r ^ s) = r.divisors := by
      ext l
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨⟨_, _⟩, hl⟩ ↦ ⟨(Nat.pow_dvd_pow_iff (by omega)).mp hl, hr0⟩, fun ⟨hl, _⟩ ↦ ?_⟩
      have hpow : l ^ s ∣ r ^ s := pow_dvd_pow_of_dvd hl s
      exact ⟨⟨(dvd_pow_self l (by omega)).trans hpow, hrs0⟩, hpow⟩
    rw [heq]

/-- Positivity: for $1 \le s$ and $1 \le n$, $0 < \tau_s(n)$. -/
theorem powDivisorCount_pos {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    0 < powDivisorCount s n := by
  rw [powDivisorCount_apply, ite_eq_right (by omega)]
  refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
    ⟨Nat.one_mem_divisors.mpr (by omega), by simp⟩⟩

/-- Upper bound: $\tau_s(n) \le n$ for all $s, n \in \mathbb{N}$. -/
theorem powDivisorCount_le (s n : ℕ) : powDivisorCount s n ≤ n := by
  rw [powDivisorCount_apply]
  split_ifs
  · exact Nat.zero_le n
  · exact (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self n)

/-- Divisibility monotonicity: for $a \mid b$ with $b \neq 0$, $\tau_s(a) \le \tau_s(b)$. -/
theorem powDivisorCount_le_of_dvd {s a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    powDivisorCount s a ≤ powDivisorCount s b := by
  rw [powDivisorCount_apply, powDivisorCount_apply]
  split_ifs
  · exact le_rfl
  · refine Finset.card_le_card fun l hl ↦ ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hl ⊢
    exact ⟨⟨hl.1.1.trans hab, hb⟩, hl.2.trans hab⟩

/-- Quotient monotonicity on $s$-th powers: for $1 \le s$ and $d \mid r$,
$\tau_s(r^s / d^s) \le \tau_s(r^s)$. -/
theorem powDivisorCount_div_pow_le {s d r : ℕ} (hs : 1 ≤ s) (hd : d ∣ r) :
    powDivisorCount s (r ^ s / d ^ s) ≤ powDivisorCount s (r ^ s) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Nat.zero_pow (by omega : 0 < s)]
  · have hds : d ^ s ∣ r ^ s := pow_dvd_pow_of_dvd hd s
    exact powDivisorCount_le_of_dvd (Nat.div_dvd_of_dvd hds) (pow_ne_zero s hr0)

/-- The $s$-th power divisor count $\tau_s$ is multiplicative for every $s \ge 1$. -/
@[arith_mult]
theorem isMultiplicative_powDivisorCount {s : ℕ} (hs : 1 ≤ s) :
    (powDivisorCount s).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨powDivisorCount_one_right hs, fun {m n} hm hn hmn ↦ ?_⟩
  rw [powDivisorCount_apply, powDivisorCount_apply, powDivisorCount_apply,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ← Finset.card_product]
  symm
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hab ⊢
    refine ⟨⟨mul_dvd_mul hab.1.1.1 hab.2.1.1, mul_ne_zero hm hn⟩, ?_⟩
    rw [mul_pow]
    exact mul_dvd_mul hab.1.2 hab.2.2
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
    exact hmn.mul_injOn_divisors (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h₁.1.1, h₁.2.1⟩))
      (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h₂.1.1, h₂.2.1⟩)) heq
  · intro l hl
    simp only [Finset.mem_filter, Nat.mem_divisors] at hl
    set a := l.gcd m
    set b := l.gcd n
    have hab : a * b = l := (hmn.gcd_mul l).symm.trans (Nat.gcd_eq_left hl.1.1)
    have ha_dvd : a ∣ m := Nat.gcd_dvd_right l m
    have hb_dvd : b ∣ n := Nat.gcd_dvd_right l n
    have ha_pow : a ^ s ∣ m := by
      have hcop : Nat.Coprime (a ^ s) n := (hmn.coprime_dvd_left ha_dvd).pow_left s
      have hdvd : a ^ s ∣ m * n := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left l m) s).trans hl.2
      exact hcop.dvd_of_dvd_mul_right hdvd
    have hb_pow : b ^ s ∣ n := by
      have hcop : Nat.Coprime (b ^ s) m := (hmn.symm.coprime_dvd_left hb_dvd).pow_left s
      have hdvd : b ^ s ∣ m * n := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left l n) s).trans hl.2
      exact hcop.dvd_of_dvd_mul_left hdvd
    refine ⟨(a, b), ?_, hab⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨ha_dvd, hm⟩, ha_pow⟩, ⟨⟨hb_dvd, hn⟩, hb_pow⟩⟩

end PowDivisorCount

end ArithmeticFunction

namespace Nat

/-! ### Power-Divisor Filtering and Concrete Witnesses -/

section PowerDivisorCounting

/-- For $1 \le s$, $n \neq 0$, and $\delta^s \mid n$, the number of integers $l \ge 1$ with
$l^s \mid n$ and $\delta \mid l$ equals $\tau_s(n / \delta^s)$. -/
theorem card_pow_divisors_filter_dvd {s n δ : ℕ} (hs : 1 ≤ s) (hn : n ≠ 0) (hδ : δ ^ s ∣ n) :
    (n.divisors.filter fun l ↦ l ^ s ∣ n ∧ δ ∣ l).card =
      ArithmeticFunction.powDivisorCount s (n / δ ^ s) := by
  have hδpow0 : δ ^ s ≠ 0 := fun h ↦ hn (by rw [h, zero_dvd_iff] at hδ; exact hδ)
  have hδ0 : δ ≠ 0 := fun h ↦ hδpow0 (by rw [h, zero_pow (by omega)])
  have hδpos : 0 < δ := Nat.pos_of_ne_zero hδ0
  have hδpow_pos : 0 < δ ^ s := pow_pos hδpos s
  have hnd0 : n / δ ^ s ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hδ).mpr ⟨hn, hδpow0⟩
  rw [ArithmeticFunction.powDivisorCount_apply, ite_eq_right (by omega)]
  refine Finset.card_bij (fun l _ ↦ l / δ) ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Nat.mem_divisors] at hl ⊢
    obtain ⟨t, rfl⟩ := hl.2.2
    rw [Nat.mul_div_right t hδpos]
    have htp : t ^ s ∣ n / δ ^ s := by
      have hmul : δ ^ s * t ^ s ∣ δ ^ s * (n / δ ^ s) := by
        rw [← mul_pow, Nat.mul_div_cancel' hδ]
        exact hl.2.1
      exact (Nat.mul_dvd_mul_iff_left hδpow_pos).mp hmul
    exact ⟨⟨(dvd_pow_self t (by omega)).trans htp, hnd0⟩, htp⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_filter] at hl₁ hl₂
    calc
      l₁ = δ * (l₁ / δ) := (Nat.mul_div_cancel' hl₁.2.2).symm
      _ = δ * (l₂ / δ) := by rw [heq]
      _ = l₂ := Nat.mul_div_cancel' hl₂.2.2
  · intro t ht
    simp only [Finset.mem_filter, Nat.mem_divisors] at ht
    refine ⟨δ * t, ?_, Nat.mul_div_right t hδpos⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hpow : (δ * t) ^ s ∣ n := by
      rw [mul_pow]
      exact (Nat.mul_dvd_mul_left (δ ^ s) ht.2).trans (Nat.mul_div_cancel' hδ).dvd
    exact ⟨⟨(dvd_pow_self (δ * t) (by omega)).trans hpow, hn⟩, hpow, dvd_mul_right δ t⟩

/-- Equivalent $s$-th power divisibility form of `Nat.card_pow_divisors_filter_dvd`:
for $1 \le s$, $n \neq 0$, and $\delta^s \mid n$, the number of $l \ge 1$ with $l^s \mid n$ and
$\delta^s \mid l^s$ equals $\tau_s(n / \delta^s)$. -/
theorem card_pow_divisors_filter_pow_dvd {s n δ : ℕ} (hs : 1 ≤ s) (hn : n ≠ 0) (hδ : δ ^ s ∣ n) :
    (n.divisors.filter fun l ↦ l ^ s ∣ n ∧ δ ^ s ∣ l ^ s).card =
      ArithmeticFunction.powDivisorCount s (n / δ ^ s) := by
  simp_rw [Nat.pow_dvd_pow_iff (by omega : s ≠ 0)]
  exact card_pow_divisors_filter_dvd hs hn hδ

end PowerDivisorCounting

section Witnesses

/-- Concrete witness: $(12, 18)_2 = 1$, since $\gcd(12, 18) = 6$ is squarefree. -/
theorem genGcd_two_twelve_eighteen : genGcd 2 12 18 = 1 := by decide

/-- Concrete witness: $(12, 24)_2 = 4 = 2^2$. -/
theorem genGcd_two_twelve_twentyFour : genGcd 2 12 24 = 4 := by decide

/-- Positive witness: $6$ is $2$-power-free (squarefree). -/
theorem isPowerFree_two_six : IsPowerFree 2 6 := by
  refine ⟨by decide, fun p hp hpd ↦ ?_⟩
  have hle : p ^ 2 ≤ 6 := Nat.le_of_dvd (by decide) hpd
  have hp_le : p ≤ 2 := by nlinarith
  have hp2 : p = 2 := le_antisymm hp_le hp.two_le
  subst hp2
  exact absurd hpd (by decide)

/-- Negative witness: $12$ is not $2$-power-free, since $2^2 \mid 12$. -/
theorem not_isPowerFree_two_twelve : ¬ IsPowerFree 2 12 := fun h ↦
  h.2 2 Nat.prime_two (by decide)

end Witnesses

end Nat

namespace ArithmeticFunction

section Witnesses

/-- Concrete witness: $\Phi_2(4) = 3 = J_2(2)$ (whereas $\varphi(4) = 2$). -/
theorem kleeTotient_two_four : kleeTotient 2 4 = 3 := by decide

/-- Concrete witness: $\tau_2(12) = 2$, counting $1^2 \mid 12$ and $2^2 \mid 12$. -/
theorem powDivisorCount_two_twelve : powDivisorCount 2 12 = 2 := by decide

end Witnesses

end ArithmeticFunction

end PaperLib
