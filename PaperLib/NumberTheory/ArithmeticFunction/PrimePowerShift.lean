module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Shifted Prime-Power Arithmetic Functions $\varphi^+$ and $\sigma^+$

This module defines the prime-power-shifted Euler totient function $\varphi^+$ and sum-of-divisors
function $\sigma^+$ introduced by Sándor and Atanassov (2024):
$$
  \varphi^+(n) = \prod_{p \mid n} \bigl(\varphi(p^{v_p(n)}) + 1\bigr), \qquad
  \sigma^+(n) = \prod_{p \mid n} \bigl(\sigma(p^{v_p(n)}) + 1\bigr),
$$
with $\varphi^+(1) = \sigma^+(1) = 1$ and $\varphi^+(0) = \sigma^+(0) = 0$.

## Main declarations

- `Nat.totientPlus`, `ArithmeticFunction.totientPlus`: the prime-power-shifted totient
  function $\varphi^+$ on `ℕ` and as an element of `ArithmeticFunction ℕ`.
- `ArithmeticFunction.isMultiplicative_totientPlus`, `Nat.totientPlus_prime_pow`,
  `Nat.totientPlus_prime`, `Nat.totientPlus_eq_self_of_squarefree`: coprime multiplicativity,
  prime-power closed forms, and identity on squarefree numbers for $\varphi^+$.
- `Nat.sigmaPlus`, `ArithmeticFunction.sigmaPlus`: the prime-power-shifted sum-of-divisors
  function $\sigma^+$ on `ℕ` and as an element of `ArithmeticFunction ℕ`.
- `ArithmeticFunction.isMultiplicative_sigmaPlus`, `Nat.sigmaPlus_prime_pow`,
  `Nat.sigmaPlus_prime`, `Nat.sigma_lt_sigmaPlus`, `Nat.sigmaPlus_lt_two_pow_mul_sigma`:
  coprime multiplicativity, prime-power closed forms, and comparison bounds against $\sigma$
  for $\sigma^+$.

## References

* Sagar Mandal, *Divisibility and Sequence Properties of $σ^+$ and $φ^+$*, arXiv:2508.11660
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

section Helpers

private lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have hprod_ne : ∏ p ∈ n.primeFactors, p ^ n.factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  refine Nat.eq_of_factorization_eq hprod_ne hn fun q ↦ ?_
  rw [← Nat.support_factorization]
  have h := Nat.factorization_prod_pow_eq_self fun p hp ↦
    (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
  exact DFunLike.congr_fun h q

private lemma finset_prod_lt_prod_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hlt with ⟨_, hmem, _⟩
    simp at hmem
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hlea : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hga : 0 < g a := lt_of_lt_of_le hfa hlea
    have hfs : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hles : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      Finset.prod_le_prod fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    rcases hlt with ⟨i, hi, hilt⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Nat.mul_lt_mul_of_lt_of_le' hilt hles hfs
    · refine Nat.mul_lt_mul_of_le_of_lt hlea ?_ hga
      exact ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)) ⟨i, his, hilt⟩

private lemma pairwise_coprime_primeFactors_pow (n : ℕ) :
    Set.Pairwise (↑n.primeFactors : Set ℕ) fun p q ↦
      (p ^ n.factorization p).Coprime (q ^ n.factorization q) := by
  intro p hp q hq hpq
  have hp' : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hp)).1
  have hq' : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hq)).1
  exact ((Nat.coprime_primes hp' hq').2 hpq).pow _ _

private lemma totient_prod_primeFactors (n : ℕ) :
    Nat.totient (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, Nat.totient (p ^ n.factorization p) := by
  have hcop := pairwise_coprime_primeFactors_pow n
  revert hcop
  induction n.primeFactors using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul, ih]
    · exact hcop.mono (by simp)
    · refine Nat.Coprime.prod_right fun b hb ↦ ?_
      refine hcop (by simp) (by simp [hb]) ?_
      rintro rfl
      exact ha hb

end Helpers

section TotientPlus

/-- The prime-power-shifted Euler totient function $\varphi^+(n)$, defined by $\varphi^+(0) = 0$
and $\varphi^+(n) = \prod_{p \mid n} (\varphi(p^{v_p(n)}) + 1)$ for $n \ge 1$. -/
def totientPlus (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (Nat.totient (p ^ n.factorization p) + 1)

/-- Unfolded definition of `Nat.totientPlus`. -/
theorem totientPlus_def (n : ℕ) :
    n.totientPlus =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, (Nat.totient (p ^ n.factorization p) + 1) := by
  rfl

/-- At $0$, `totientPlus 0 = 0`. -/
@[simp]
theorem totientPlus_zero : totientPlus 0 = 0 := by
  simp [totientPlus_def]

/-- At $1$, the empty prime-factor product gives `totientPlus 1 = 1`. -/
@[simp]
theorem totientPlus_one : totientPlus 1 = 1 := by
  simp [totientPlus_def]

/-- For nonzero $n$, `n.totientPlus` is the product of $\varphi(p^{v_p(n)}) + 1$ over
`n.primeFactors`. -/
theorem totientPlus_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n.totientPlus = ∏ p ∈ n.primeFactors, (Nat.totient (p ^ n.factorization p) + 1) := by
  simp [totientPlus_def, hn]

/-- For every positive integer $n$, `0 < n.totientPlus`. -/
theorem totientPlus_pos {n : ℕ} (hn : 0 < n) : 0 < n.totientPlus := by
  rw [totientPlus_eq_prod_primeFactors hn.ne']
  exact Finset.prod_pos fun p _ ↦ Nat.succ_pos _

/-- For every nonzero $n$, `n.totientPlus ≠ 0`. -/
theorem totientPlus_ne_zero {n : ℕ} (hn : n ≠ 0) : n.totientPlus ≠ 0 :=
  (totientPlus_pos (Nat.pos_of_ne_zero hn)).ne'

/-- `Nat.totientPlus` is multiplicative on coprime natural numbers. -/
theorem totientPlus_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).totientPlus = m.totientPlus * n.totientPlus := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [totientPlus_eq_prod_primeFactors hmn, totientPlus_eq_prod_primeFactors hm,
    totientPlus_eq_prod_primeFactors hn, h.primeFactors_mul,
    Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp h.disjoint_primeFactors hp
    have hpn : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, add_apply, hpn, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp h.disjoint_primeFactors hp
    have hpm : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, add_apply, hpm, zero_add]

/-- Prime-power closed form $\varphi^+(p^k) = p^{k-1}(p - 1) + 1$ for prime $p$ and $k \ge 1$. -/
theorem totientPlus_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).totientPlus = p ^ (k - 1) * (p - 1) + 1 := by
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [totientPlus_eq_prod_primeFactors hpk, Nat.primeFactors_prime_pow hk.ne' hp,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.totient_prime_pow hp hk]

/-- Prime-power closed form $\varphi^+(p^k) = p^k - p^{k-1} + 1$ for prime $p$ and $k \ge 1$. -/
theorem totientPlus_prime_pow_sub {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).totientPlus = p ^ k - p ^ (k - 1) + 1 := by
  rw [totientPlus_prime_pow hp hk, Nat.mul_sub_left_distrib, mul_one,
    ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]

/-- At any prime $p$, $\varphi^+(p) = p$. -/
@[simp]
theorem totientPlus_prime {p : ℕ} (hp : p.Prime) : p.totientPlus = p := by
  have h := totientPlus_prime_pow hp one_pos
  rw [pow_one, Nat.sub_self, pow_zero, one_mul, Nat.sub_add_cancel hp.one_lt.le] at h
  exact h

/-- For every squarefree natural number $n$, $\varphi^+(n) = n$. -/
theorem totientPlus_eq_self_of_squarefree {n : ℕ} (hn : Squarefree n) :
    n.totientPlus = n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  rw [totientPlus_eq_prod_primeFactors hn0]
  calc
    ∏ p ∈ n.primeFactors, (Nat.totient (p ^ n.factorization p) + 1)
      = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hne : n.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
        have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero hne
        have hle : n.factorization p ≤ 1 := by
          by_contra! hgt
          have hdvd : p * p ∣ n := by
            rw [← sq]
            exact dvd_trans (pow_dvd_pow p hgt) (Nat.ordProj_dvd n p)
          exact hprime.ne_one (Nat.isUnit_iff.mp (hn p hdvd))
        have heq : n.factorization p = 1 := le_antisymm hle hpos
        rw [heq, pow_one, Nat.totient_prime hprime]
        exact Nat.sub_add_cancel hprime.one_lt.le
    _ = n := prod_primeFactors_pow_self hn0

/-- For every natural number $n$, $\varphi(n) \le \varphi^+(n)$. -/
theorem totient_le_totientPlus (n : ℕ) : n.totient ≤ n.totientPlus := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [totientPlus_eq_prod_primeFactors hn]
  conv_lhs => rw [← prod_primeFactors_pow_self hn, totient_prod_primeFactors]
  exact Finset.prod_le_prod fun _ _ ↦ Nat.le_succ _

/-- For every $n > 1$, $\varphi(n) < \varphi^+(n)$. -/
theorem totient_lt_totientPlus {n : ℕ} (hn : 1 < n) : n.totient < n.totientPlus := by
  have hn0 : n ≠ 0 := by omega
  rw [totientPlus_eq_prod_primeFactors hn0]
  conv_lhs => rw [← prod_primeFactors_pow_self hn0, totient_prod_primeFactors]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  refine finset_prod_lt_prod_nat n.primeFactors _ _ (fun q hq ↦ ?_) (fun _ _ ↦ Nat.le_succ _)
    ⟨p, hp, Nat.lt_succ_self _⟩
  exact Nat.totient_pos.mpr (pow_pos (Nat.mem_primeFactors.mp hq).1.pos _)

end TotientPlus

section SigmaPlus

/-- The prime-power-shifted sum-of-divisors function $\sigma^+(n)$, defined by $\sigma^+(0) = 0$
and $\sigma^+(n) = \prod_{p \mid n} (\sigma(p^{v_p(n)}) + 1)$ for $n \ge 1$. -/
def sigmaPlus (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (ArithmeticFunction.sigma 1 (p ^ n.factorization p) + 1)

/-- Unfolded definition of `Nat.sigmaPlus`. -/
theorem sigmaPlus_def (n : ℕ) :
    n.sigmaPlus =
      if n = 0 then 0 else
        ∏ p ∈ n.primeFactors, (ArithmeticFunction.sigma 1 (p ^ n.factorization p) + 1) := by
  rfl

/-- At $0$, `sigmaPlus 0 = 0`. -/
@[simp]
theorem sigmaPlus_zero : sigmaPlus 0 = 0 := by
  simp [sigmaPlus_def]

/-- At $1$, the empty prime-factor product gives `sigmaPlus 1 = 1`. -/
@[simp]
theorem sigmaPlus_one : sigmaPlus 1 = 1 := by
  simp [sigmaPlus_def]

/-- For nonzero $n$, `n.sigmaPlus` is the product of $\sigma(p^{v_p(n)}) + 1$ over
`n.primeFactors`. -/
theorem sigmaPlus_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n.sigmaPlus =
      ∏ p ∈ n.primeFactors, (ArithmeticFunction.sigma 1 (p ^ n.factorization p) + 1) := by
  simp [sigmaPlus_def, hn]

/-- For every positive integer $n$, `0 < n.sigmaPlus`. -/
theorem sigmaPlus_pos {n : ℕ} (hn : 0 < n) : 0 < n.sigmaPlus := by
  rw [sigmaPlus_eq_prod_primeFactors hn.ne']
  exact Finset.prod_pos fun p _ ↦ Nat.succ_pos _

/-- For every nonzero $n$, `n.sigmaPlus ≠ 0`. -/
theorem sigmaPlus_ne_zero {n : ℕ} (hn : n ≠ 0) : n.sigmaPlus ≠ 0 :=
  (sigmaPlus_pos (Nat.pos_of_ne_zero hn)).ne'

/-- `Nat.sigmaPlus` is multiplicative on coprime natural numbers. -/
theorem sigmaPlus_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).sigmaPlus = m.sigmaPlus * n.sigmaPlus := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [sigmaPlus_eq_prod_primeFactors hmn, sigmaPlus_eq_prod_primeFactors hm,
    sigmaPlus_eq_prod_primeFactors hn, h.primeFactors_mul,
    Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp h.disjoint_primeFactors hp
    have hpn : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, add_apply, hpn, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp h.disjoint_primeFactors hp
    have hpm : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, add_apply, hpm, zero_add]

/-- Prime-power closed form $\sigma^+(p^k) = \sigma(p^k) + 1$ for prime $p$ and $k \ge 1$. -/
theorem sigmaPlus_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).sigmaPlus = ArithmeticFunction.sigma 1 (p ^ k) + 1 := by
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [sigmaPlus_eq_prod_primeFactors hpk, Nat.primeFactors_prime_pow hk.ne' hp,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- At any prime $p$, $\sigma^+(p) = p + 2$. -/
@[simp]
theorem sigmaPlus_prime {p : ℕ} (hp : p.Prime) : p.sigmaPlus = p + 2 := by
  have h := sigmaPlus_prime_pow hp one_pos
  rw [pow_one, ← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  omega

/-- For every natural number $n$, $\sigma(n) \le \sigma^+(n)$. -/
theorem sigma_le_sigmaPlus (n : ℕ) : ArithmeticFunction.sigma 1 n ≤ n.sigmaPlus := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [sigmaPlus_eq_prod_primeFactors hn]
  conv_lhs => rw [← prod_primeFactors_pow_self hn,
    ArithmeticFunction.isMultiplicative_sigma.map_prod _ n.primeFactors
      (pairwise_coprime_primeFactors_pow n)]
  exact Finset.prod_le_prod fun _ _ ↦ Nat.le_succ _

/-- For every $n > 1$, $\sigma(n) < \sigma^+(n)$. -/
theorem sigma_lt_sigmaPlus {n : ℕ} (hn : 1 < n) : ArithmeticFunction.sigma 1 n < n.sigmaPlus := by
  have hn0 : n ≠ 0 := by omega
  rw [sigmaPlus_eq_prod_primeFactors hn0]
  conv_lhs => rw [← prod_primeFactors_pow_self hn0,
    ArithmeticFunction.isMultiplicative_sigma.map_prod _ n.primeFactors
      (pairwise_coprime_primeFactors_pow n)]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  refine finset_prod_lt_prod_nat n.primeFactors _ _ (fun q hq ↦ ?_) (fun _ _ ↦ Nat.le_succ _)
    ⟨p, hp, Nat.lt_succ_self _⟩
  simp only [ArithmeticFunction.sigma_apply, pow_one]
  exact Finset.sum_pos (fun _ hd ↦ Nat.pos_of_mem_divisors hd)
    ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ (Nat.mem_primeFactors.mp hq).1.ne_zero)⟩

/-- For every $n > 1$, $n < \sigma^+(n)$. -/
theorem lt_sigmaPlus {n : ℕ} (hn : 1 < n) : n < n.sigmaPlus := by
  have hn0 : n ≠ 0 := by omega
  have hle : n ≤ ArithmeticFunction.sigma 1 n := by
    simp only [ArithmeticFunction.sigma_apply, pow_one]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩)
  exact lt_of_le_of_lt hle (sigma_lt_sigmaPlus hn)

/-- For every $n > 1$, $\sigma^+(n) < 2^{\omega(n)} \sigma(n)$. -/
theorem sigmaPlus_lt_two_pow_mul_sigma {n : ℕ} (hn : 1 < n) :
    n.sigmaPlus < 2 ^ n.primeFactors.card * ArithmeticFunction.sigma 1 n := by
  have hn0 : n ≠ 0 := by omega
  rw [sigmaPlus_eq_prod_primeFactors hn0]
  have hfactor : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0,
      ArithmeticFunction.isMultiplicative_sigma.map_prod _ n.primeFactors
        (pairwise_coprime_primeFactors_pow n)]
  rw [hfactor]
  have htwo : (2 : ℕ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by
    simp
  rw [htwo, ← Finset.prod_mul_distrib]
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr hn
  refine finset_prod_lt_prod_nat n.primeFactors _ _ (fun _ _ ↦ Nat.succ_pos _)
    (fun p hp ↦ ?_) ⟨p₀, hp₀, ?_⟩
  · have hpos : 1 ≤ ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
      simp only [ArithmeticFunction.sigma_apply, pow_one]
      exact Finset.sum_pos (fun _ hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero)⟩
    omega
  · have hprime : p₀.Prime := (Nat.mem_primeFactors.mp hp₀).1
    have hexp : 1 ≤ n.factorization p₀ :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by simpa [Nat.support_factorization] using hp₀)))
    have hge : 1 + p₀ ≤ ArithmeticFunction.sigma 1 (p₀ ^ n.factorization p₀) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hprime]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n.factorization p₀ + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [Finset.mem_range]
        · simp [Finset.mem_range]; omega
      calc
        1 + p₀ = ∑ j ∈ ({0, 1} : Finset ℕ), p₀ ^ j := by
          rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one]
        _ ≤ ∑ j ∈ Finset.range (n.factorization p₀ + 1), p₀ ^ j :=
          Finset.sum_le_sum_of_subset hsub
    have hp2 : 2 ≤ p₀ := hprime.two_le
    omega

end SigmaPlus

end Nat

namespace ArithmeticFunction

/-- The prime-power-shifted Euler totient function $\varphi^+$ bundled in `ArithmeticFunction ℕ`. -/
def totientPlus : ArithmeticFunction ℕ :=
  ⟨Nat.totientPlus, Nat.totientPlus_zero⟩

/-- Unfolded definition of `ArithmeticFunction.totientPlus`. -/
theorem totientPlus_def : totientPlus = ⟨Nat.totientPlus, Nat.totientPlus_zero⟩ := by
  rfl

/-- Evaluation of `ArithmeticFunction.totientPlus` at `n`. -/
@[simp]
theorem totientPlus_apply (n : ℕ) : totientPlus n = n.totientPlus := by
  rfl

/-- `ArithmeticFunction.totientPlus` is multiplicative. -/
theorem isMultiplicative_totientPlus : totientPlus.IsMultiplicative :=
  ⟨Nat.totientPlus_one, fun h ↦ Nat.totientPlus_mul h⟩

/-- The prime-power-shifted sum-of-divisors function $\sigma^+$ bundled in
`ArithmeticFunction ℕ`. -/
def sigmaPlus : ArithmeticFunction ℕ :=
  ⟨Nat.sigmaPlus, Nat.sigmaPlus_zero⟩

/-- Unfolded definition of `ArithmeticFunction.sigmaPlus`. -/
theorem sigmaPlus_def : sigmaPlus = ⟨Nat.sigmaPlus, Nat.sigmaPlus_zero⟩ := by
  rfl

/-- Evaluation of `ArithmeticFunction.sigmaPlus` at `n`. -/
@[simp]
theorem sigmaPlus_apply (n : ℕ) : sigmaPlus n = n.sigmaPlus := by
  rfl

/-- `ArithmeticFunction.sigmaPlus` is multiplicative. -/
theorem isMultiplicative_sigmaPlus : sigmaPlus.IsMultiplicative :=
  ⟨Nat.sigmaPlus_one, fun h ↦ Nat.sigmaPlus_mul h⟩

end ArithmeticFunction
