module

public import PaperLib.NumberTheory.LehmerSequence.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Homogeneous

import TauCeti.Algebra.BigOperators.ZPow

/-!
# Cyclotomic Lehmer Numbers, Möbius Inversion, and Integrality

This module introduces the complex, rational, and integer cyclotomic Lehmer numbers $\phi_k$
associated to a Lehmer pair $(\zeta, \eta, c_1, c_2)$, bridges the complex cyclotomic Lehmer
numbers directly with the homogeneous cyclotomic values `TauCeti.homogeneousCyclotomic`, and
establishes divisor product factorizations
$\prod_{d \mid k} \phi_d(\zeta, \eta) = \zeta^k - \eta^k$ and
$\prod_{d \mid n} \phi_d = \widetilde{u}_n$, multiplicative Möbius inversion formulas in
$\mathbb{C}$ and $\mathbb{Q}$ for $k \ge 3$, integrality $\phi_k \in \mathbb{Z}$ for $k \ge 3$,
and additive Möbius inversion identities for $p$-adic valuations $\nu_p(\phi_k)$.

## Main declarations

* `lehmerCyclotomicComplex`, `lehmerCyclotomicRat`, `lehmerCyclotomicInt`: complex cyclotomic
  Lehmer number $\phi_k(\zeta, \eta)$, rational cyclotomic Lehmer quotient
  $\phi_k^{\mathbb{Q}}(c_1, c_2)$, and integer cyclotomic Lehmer number $\phi_k$.
* `lehmerCyclotomicComplex_eq_pow_mul_eval_cyclotomic`,
  `lehmerCyclotomicComplex_eq_homogeneousCyclotomic`,
  `prod_divisors_lehmerCyclotomicComplex_eq_sub_pow`: cyclotomic polynomial representation, direct
  bridge with `TauCeti.homogeneousCyclotomic`, and divisor product identity
  $\prod_{d \mid k} \phi_d(\zeta, \eta) = \zeta^k - \eta^k$.
* `sum_divisors_moebius_div`, `sum_filter_even_moebius_div_eq`: Möbius divisor and even-divisor
  cancellation sums $\sum_{d \mid k} \mu(k / d) = 0$ ($k \ge 2$) and
  $\sum_{s \mid t,\, s \text{ even}} \mu(t / s) = [t = 2]$ ($t \ge 1$).
* `IsLehmerPair.lehmerCyclotomicComplex_eq_prod_sub_pow_moebius`,
  `IsLehmerPair.lehmerCyclotomicComplex_eq_prod_lehmerSeqInt_moebius`,
  `IsLehmerPair.cast_lehmerCyclotomicInt`: multiplicative Möbius inversion and integrality
  $(\phi_k : \mathbb{C}) = \phi_k(\zeta, \eta)$ for $k \ge 3$.
* `IsLehmerPair.prod_divisors_lehmerCyclotomicInt`,
  `IsLehmerPair.sum_divisors_padicValInt_lehmerCyclotomicInt`,
  `IsLehmerPair.padicValInt_lehmerCyclotomicInt_eq_sum`: integer divisor product factorization
  $\prod_{d \mid n} \phi_d = \widetilde{u}_n$ and additive $p$-adic valuation inversion formulas.
-/

@[expose] public section

section LehmerCyclotomicDefinitions

open Finset Polynomial
open scoped ArithmeticFunction.Moebius

/-- The complex cyclotomic Lehmer number
$\phi_k(\zeta, \eta) = \prod_{1 \le h \le k,\, \gcd(h, k) = 1} (\zeta - e^{2 \pi i h / k} \eta)$
associated to $\zeta, \eta \in \mathbb{C}$ and $k \in \mathbb{N}$. -/
noncomputable def lehmerCyclotomicComplex (ζ η : ℂ) (k : ℕ) : ℂ :=
  ∏ h ∈ (Icc 1 k).filter (fun h ↦ Nat.Coprime h k),
    (ζ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) * η)

/-- Definitional unfolding of `lehmerCyclotomicComplex`. -/
lemma lehmerCyclotomicComplex_def (ζ η : ℂ) (k : ℕ) :
    lehmerCyclotomicComplex ζ η k =
      ∏ h ∈ (Icc 1 k).filter (fun h ↦ Nat.Coprime h k),
        (ζ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) * η) :=
  rfl

/-- At $k = 0$, the index set is empty so $\phi_0(\zeta, \eta) = 1$. -/
@[simp, grind =]
theorem lehmerCyclotomicComplex_zero (ζ η : ℂ) :
    lehmerCyclotomicComplex ζ η 0 = 1 := by
  simp [lehmerCyclotomicComplex_def]

/-- At $k = 1$, $\phi_1(\zeta, \eta) = \zeta - \eta$. -/
@[simp, grind =]
theorem lehmerCyclotomicComplex_one (ζ η : ℂ) :
    lehmerCyclotomicComplex ζ η 1 = ζ - η := by
  have hset : (Icc 1 1).filter (fun h ↦ Nat.Coprime h 1) = {1} := by decide
  rw [lehmerCyclotomicComplex_def, hset, prod_singleton]
  simp [Complex.exp_two_pi_mul_I]

/-- At $k = 2$, $\phi_2(\zeta, \eta) = \zeta + \eta$. -/
@[simp, grind =]
theorem lehmerCyclotomicComplex_two (ζ η : ℂ) :
    lehmerCyclotomicComplex ζ η 2 = ζ + η := by
  have hset : (Icc 1 2).filter (fun h ↦ Nat.Coprime h 2) = {1} := by decide
  rw [lehmerCyclotomicComplex_def, hset, prod_singleton]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 / 2) = -1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [Nat.cast_one, Nat.cast_ofNat, hexp]
  ring

private lemma injOn_coprime_exp {k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn (fun h : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (k : ℂ)))
      ((Icc 1 k).filter (fun h ↦ Nat.Coprime h k)) := by
  intro h₁ hh₁ h₂ hh₂ heq
  simp only [mem_coe, mem_filter, mem_Icc] at hh₁ hh₂
  have hh₁_lt : h₁ < k := lt_of_le_of_ne hh₁.1.2 fun h ↦ by
    subst h; rw [Nat.coprime_self] at hh₁; omega
  have hh₂_lt : h₂ < k := lt_of_le_of_ne hh₂.1.2 fun h ↦ by
    subst h; rw [Nat.coprime_self] at hh₂; omega
  have hprim := Complex.isPrimitiveRoot_exp k (by omega)
  have hpow (h : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ h := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  dsimp only at heq
  rw [hpow h₁, hpow h₂] at heq
  exact hprim.pow_inj hh₁_lt hh₂_lt heq

private lemma image_Icc_coprime_exp {k : ℕ} (hk : 2 ≤ k) :
    ((Icc 1 k).filter (fun h ↦ Nat.Coprime h k)).image
      (fun h : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (k : ℂ))) =
      primitiveRoots k ℂ := by
  ext z
  simp only [mem_image, mem_filter, mem_Icc, mem_primitiveRoots (by omega : 0 < k),
    Complex.isPrimitiveRoot_iff _ k (by omega)]
  constructor
  · rintro ⟨h, ⟨⟨hh1, hhk⟩, hcop⟩, rfl⟩
    have hhlt : h < k := lt_of_le_of_ne hhk fun heq ↦ by
      subst heq; rw [Nat.coprime_self] at hcop; omega
    exact ⟨h, hhlt, hcop, by congr 1; ring⟩
  · rintro ⟨h, hhlt, hcop, rfl⟩
    have hhpos : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      subst h0; rw [Nat.coprime_zero_left] at hcop; omega
    exact ⟨h, ⟨⟨hhpos, hhlt.le⟩, hcop⟩, by congr 1; ring⟩

private lemma card_Icc_filter_coprime {k : ℕ} (hk : 1 ≤ k) :
    ((Icc 1 k).filter (fun h ↦ Nat.Coprime h k)).card = k.totient := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  · have hk2 : 2 ≤ k := by omega
    have himg := card_image_of_injOn (injOn_coprime_exp hk2)
    rw [image_Icc_coprime_exp hk2, Complex.card_primitiveRoots] at himg
    exact himg.symm

/-- Homogeneous cyclotomic polynomial representation: for $\eta \ne 0$ and $k \ge 1$,
$\phi_k(\zeta, \eta) = \eta^{\varphi(k)} \Phi_k(\zeta / \eta)$. -/
theorem lehmerCyclotomicComplex_eq_pow_mul_eval_cyclotomic {ζ η : ℂ} (hη : η ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    lehmerCyclotomicComplex ζ η k =
      η ^ k.totient * (Polynomial.cyclotomic k ℂ).eval (ζ / η) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [lehmerCyclotomicComplex_one, Nat.totient_one, pow_one, cyclotomic_one,
      eval_sub, eval_X, eval_one]
    field_simp [hη]
  · have hk2 : 2 ≤ k := by omega
    have hprim := Complex.isPrimitiveRoot_exp k (by omega)
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hprim, eval_prod,
      ← image_Icc_coprime_exp hk2, prod_image (injOn_coprime_exp hk2),
      ← card_Icc_filter_coprime hk, ← prod_const, ← prod_mul_distrib, lehmerCyclotomicComplex_def]
    refine prod_congr rfl fun h _ ↦ ?_
    simp only [eval_sub, eval_X, eval_C]
    field_simp [hη]

/-- Bridge between `lehmerCyclotomicComplex` and the homogeneous cyclotomic value
`TauCeti.homogeneousCyclotomic`: for all $\zeta, \eta \in \mathbb{C}$ and $k \in \mathbb{N}$,
$\phi_k(\zeta, \eta) = \Phi_k(\zeta, \eta)$. -/
theorem lehmerCyclotomicComplex_eq_homogeneousCyclotomic (ζ η : ℂ) (k : ℕ) :
    lehmerCyclotomicComplex ζ η k = TauCeti.homogeneousCyclotomic k ζ η := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [lehmerCyclotomicComplex_zero, TauCeti.homogeneousCyclotomic_zero]
  · by_cases hη : η = 0
    · subst hη
      rw [TauCeti.homogeneousCyclotomic_zero_right, lehmerCyclotomicComplex_def]
      simp only [mul_zero, sub_zero, prod_const, card_Icc_filter_coprime hk]
    · rw [lehmerCyclotomicComplex_eq_pow_mul_eval_cyclotomic hη hk,
        TauCeti.homogeneousCyclotomic_eq_eval_div_mul_pow k ζ hη, mul_comm]

/-- Divisor product factorization $\prod_{d \mid k} \phi_d(\zeta, \eta) = \zeta^k - \eta^k$ for
every $k \ge 1$ and $\zeta, \eta \in \mathbb{C}$. -/
theorem prod_divisors_lehmerCyclotomicComplex_eq_sub_pow (ζ η : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ∏ d ∈ k.divisors, lehmerCyclotomicComplex ζ η d = ζ ^ k - η ^ k := by
  simp_rw [lehmerCyclotomicComplex_eq_homogeneousCyclotomic]
  exact TauCeti.prod_homogeneousCyclotomic_eq_pow_sub_pow hk ζ η

/-- The rational cyclotomic Lehmer quotient
$\phi_k^{\mathbb{Q}}(c_1, c_2) = \prod_{d \mid k} (\widetilde{u}_d : \mathbb{Q})^{\mu(k / d)}$
associated to integer Lehmer parameters $(c_1, c_2)$ and $k \in \mathbb{N}$. -/
def lehmerCyclotomicRat (c₁ c₂ : ℤ) (k : ℕ) : ℚ :=
  ∏ d ∈ k.divisors, (lehmerSeqInt c₁ c₂ d : ℚ) ^ μ (k / d)

/-- Definitional unfolding of `lehmerCyclotomicRat`. -/
lemma lehmerCyclotomicRat_def (c₁ c₂ : ℤ) (k : ℕ) :
    lehmerCyclotomicRat c₁ c₂ k =
      ∏ d ∈ k.divisors, (lehmerSeqInt c₁ c₂ d : ℚ) ^ μ (k / d) :=
  rfl

/-- At $k = 0$, `lehmerCyclotomicRat` equals $1$. -/
@[simp, grind =]
theorem lehmerCyclotomicRat_zero (c₁ c₂ : ℤ) : lehmerCyclotomicRat c₁ c₂ 0 = 1 := by
  simp [lehmerCyclotomicRat_def]

/-- At $k = 1$, `lehmerCyclotomicRat` equals $1$. -/
@[simp, grind =]
theorem lehmerCyclotomicRat_one (c₁ c₂ : ℤ) : lehmerCyclotomicRat c₁ c₂ 1 = 1 := by
  simp [lehmerCyclotomicRat_def]

/-- At $k = 2$, `lehmerCyclotomicRat` equals $1$. -/
@[simp, grind =]
theorem lehmerCyclotomicRat_two (c₁ c₂ : ℤ) : lehmerCyclotomicRat c₁ c₂ 2 = 1 := by
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  rw [lehmerCyclotomicRat_def, hdiv, prod_pair (by decide)]
  simp

/-- The integer cyclotomic Lehmer number $\phi_k$ associated to parameters $(c_1, c_2)$: equal to
the reduced numerator of `lehmerCyclotomicRat` (which has reduced denominator $1$ for every Lehmer
pair and $k \ge 3$). -/
def lehmerCyclotomicInt (c₁ c₂ : ℤ) (k : ℕ) : ℤ :=
  (lehmerCyclotomicRat c₁ c₂ k).num

/-- Definitional unfolding of `lehmerCyclotomicInt`. -/
lemma lehmerCyclotomicInt_def (c₁ c₂ : ℤ) (k : ℕ) :
    lehmerCyclotomicInt c₁ c₂ k = (lehmerCyclotomicRat c₁ c₂ k).num :=
  rfl

/-- At $k = 0$, `lehmerCyclotomicInt` equals $1$. -/
@[simp, grind =]
theorem lehmerCyclotomicInt_zero (c₁ c₂ : ℤ) : lehmerCyclotomicInt c₁ c₂ 0 = 1 := by
  simp [lehmerCyclotomicInt_def]

/-- At $k = 1$, `lehmerCyclotomicInt` equals $1$. -/
@[simp, grind =]
theorem lehmerCyclotomicInt_one (c₁ c₂ : ℤ) : lehmerCyclotomicInt c₁ c₂ 1 = 1 := by
  simp [lehmerCyclotomicInt_def]

/-- At $k = 2$, `lehmerCyclotomicInt` equals $1$. -/
@[simp, grind =]
theorem lehmerCyclotomicInt_two (c₁ c₂ : ℤ) : lehmerCyclotomicInt c₁ c₂ 2 = 1 := by
  simp [lehmerCyclotomicInt_def]

end LehmerCyclotomicDefinitions

section LehmerCyclotomicMoebiusInversion

open Finset
open scoped ArithmeticFunction.Moebius

/-- For every integer $k \ge 2$, the Möbius divisor sum $\sum_{d \mid k} \mu(k / d)$ vanishes. -/
theorem sum_divisors_moebius_div {k : ℕ} (hk : 2 ≤ k) :
    ∑ d ∈ k.divisors, μ (k / d) = 0 := by
  have h1 : ∑ d ∈ k.divisors, μ (k / d) = ∑ d ∈ k.divisors, μ d := by
    rw [← Nat.sum_divisorsAntidiagonal' (fun d _ ↦ μ d),
      Nat.sum_divisorsAntidiagonal (fun d _ ↦ μ d)]
  rw [h1]
  have h2 :
      (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) k = 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    simp [show k ≠ 1 by omega]
  rwa [ArithmeticFunction.coe_mul_zeta_apply] at h2

/-- For every integer $t \ge 1$, the even-divisor Möbius sum
$\sum_{s \mid t,\, s \text{ even}} \mu(t / s)$ equals $1$ when $t = 2$ and $0$ otherwise. -/
theorem sum_filter_even_moebius_div_eq {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ t.divisors.filter Even, μ (t / s) = if t = 2 then 1 else 0 := by
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ht_odd
  · have hbij : ∑ s ∈ (m + m).divisors.filter Even, μ ((m + m) / s) =
        ∑ e ∈ m.divisors, μ (m / e) := by
      refine Finset.sum_bij (fun s _ ↦ s / 2) ?_ ?_ ?_ ?_
      · intro s hs
        rw [mem_filter, Nat.mem_divisors] at hs
        obtain ⟨⟨hdvd, _⟩, r, rfl⟩ := hs
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        rw [show (r + r) / 2 = r by omega]
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by simpa [two_mul] using hdvd)
      · intro s₁ hs₁ s₂ hs₂ heq
        obtain ⟨r₁, rfl⟩ := (mem_filter.mp hs₁).2
        obtain ⟨r₂, rfl⟩ := (mem_filter.mp hs₂).2
        omega
      · intro e he
        rw [Nat.mem_divisors] at he
        refine ⟨2 * e, ?_, by omega⟩
        rw [mem_filter, Nat.mem_divisors]
        exact ⟨⟨by simpa [two_mul] using Nat.mul_dvd_mul_left 2 he.1, by omega⟩, even_two_mul e⟩
      · intro s hs
        obtain ⟨r, rfl⟩ := (mem_filter.mp hs).2
        have hdiv : (m + m) / (r + r) = m / ((r + r) / 2) := by
          rw [show (r + r) / 2 = r by omega, ← two_mul m, ← two_mul r,
            Nat.mul_div_mul_left _ _ (by decide)]
        exact congrArg μ hdiv
    rw [hbij]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · rw [sum_divisors_moebius_div (by omega), ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hm1]
  · have hempty : t.divisors.filter Even = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs hev
      exact Nat.not_even_iff_odd.mpr ht_odd
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) (Nat.dvd_of_mem_divisors hs)))
    rw [hempty, sum_empty]
    symm
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    subst h
    exact absurd (by decide : Even 2) (Nat.not_even_iff_odd.mpr ht_odd)

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (c₁ c₂) in
/-- Non-vanishing of the complex cyclotomic Lehmer number $\phi_k(\zeta, \eta) \ne 0$ for any
Lehmer pair $(\zeta, \eta, c_1, c_2)$ and $k \ge 1$. -/
theorem lehmerCyclotomicComplex_ne_zero [hP : IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 1 ≤ k) : lehmerCyclotomicComplex ζ η k ≠ 0 := by
  intro h0
  have hprod := prod_divisors_lehmerCyclotomicComplex_eq_sub_pow ζ η hk
  have hdvd : lehmerCyclotomicComplex ζ η k ∣
      ∏ d ∈ k.divisors, lehmerCyclotomicComplex ζ η d :=
    dvd_prod_of_mem _ (Nat.mem_divisors_self k (by omega))
  rw [hprod, h0, zero_dvd_iff, sub_eq_zero] at hdvd
  have hdiv : (ζ / η) ^ k = 1 := by
    rw [div_pow, hdvd, div_self (pow_ne_zero k (eta_ne_zero ζ η c₁ c₂))]
  exact hP.div_pow_ne_one hk hdiv

variable (c₁ c₂) in
/-- Multiplicative Möbius inversion for `lehmerCyclotomicComplex` of a Lehmer pair
$(\zeta, \eta, c_1, c_2)$:
$\phi_k(\zeta, \eta) = \prod_{d \mid k} (\zeta^d - \eta^d)^{\mu(k / d)}$ for $k \ge 1$. -/
theorem lehmerCyclotomicComplex_eq_prod_sub_pow_moebius [hP : IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 1 ≤ k) :
    lehmerCyclotomicComplex ζ η k =
      ∏ d ∈ k.divisors, (ζ ^ d - η ^ d) ^ μ (k / d) := by
  have hf : ∀ n : ℕ, 0 < n → lehmerCyclotomicComplex ζ η n ≠ 0 :=
    fun _ hn ↦ lehmerCyclotomicComplex_ne_zero c₁ c₂ hn
  have hg : ∀ n : ℕ, 0 < n → ζ ^ n - η ^ n ≠ 0 := by
    intro n hn hsub
    have hpow := sub_eq_zero.mp hsub
    have hdiv : (ζ / η) ^ n = 1 := by
      rw [div_pow, hpow, div_self (pow_ne_zero n (eta_ne_zero ζ η c₁ c₂))]
    exact hP.div_pow_ne_one hn hdiv
  have hprod : ∀ n > 0,
      ∏ d ∈ n.divisors, lehmerCyclotomicComplex ζ η d = ζ ^ n - η ^ n :=
    fun n hn ↦ prod_divisors_lehmerCyclotomicComplex_eq_sub_pow ζ η hn
  have hinv := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf hg).mp hprod k hk
  rw [← hinv, ← Nat.prod_divisorsAntidiagonal' (fun x y ↦ (ζ ^ y - η ^ y) ^ μ x),
    Nat.prod_divisorsAntidiagonal (fun x y ↦ (ζ ^ y - η ^ y) ^ μ x)]

variable (ζ η c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and $k \ge 3$,
$\phi_k(\zeta, \eta) = \prod_{d \mid k} (\widetilde{u}_d : \mathbb{C})^{\mu(k / d)}$. -/
theorem lehmerCyclotomicComplex_eq_prod_lehmerSeqInt_moebius [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 3 ≤ k) :
    lehmerCyclotomicComplex ζ η k =
      ∏ d ∈ k.divisors, (lehmerSeqInt c₁ c₂ d : ℂ) ^ μ (k / d) := by
  rw [lehmerCyclotomicComplex_eq_prod_sub_pow_moebius c₁ c₂ (by omega)]
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  have hterm : ∀ d ∈ k.divisors, ζ ^ d - η ^ d =
      (ζ - η) * (if Even d then ζ + η else 1) * (lehmerSeqInt c₁ c₂ d : ℂ) := by
    intro d _
    rw [cast_lehmerSeqInt ζ η c₁ c₂ d]
    rcases Nat.even_or_odd d with hd | hd
    · simp only [hd, ↓reduceIte, lehmerSeqComplex_of_even _ _ hd]
      have hsq : (ζ - η) * (ζ + η) = ζ ^ 2 - η ^ 2 := by ring
      rw [hsq, mul_div_cancel₀ _ (sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂))]
    · simp only [Nat.not_even_iff_odd.mpr hd, ↓reduceIte, mul_one,
        lehmerSeqComplex_of_odd _ _ hd, mul_div_cancel₀ _ hsub]
  have hcongr : ∏ d ∈ k.divisors, (ζ ^ d - η ^ d) ^ μ (k / d) =
      (∏ d ∈ k.divisors, (ζ - η) ^ μ (k / d)) *
        (∏ d ∈ k.divisors, (if Even d then ζ + η else 1) ^ μ (k / d)) *
        (∏ d ∈ k.divisors, (lehmerSeqInt c₁ c₂ d : ℂ) ^ μ (k / d)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun d hd ↦ ?_
    rw [hterm d hd, mul_zpow, mul_zpow]
  rw [hcongr]
  have hfirst : ∏ d ∈ k.divisors, (ζ - η) ^ μ (k / d) = 1 := by
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hsub.isUnit, sum_divisors_moebius_div (by omega),
      zpow_zero]
  have hsecond : ∏ d ∈ k.divisors, (if Even d then ζ + η else 1) ^ μ (k / d) = 1 := by
    rw [← prod_filter_mul_prod_filter_not k.divisors Even]
    have hnot : ∏ d ∈ k.divisors.filter (fun d ↦ ¬ Even d),
        (if Even d then ζ + η else 1) ^ μ (k / d) = 1 := by
      refine prod_eq_one fun d hd ↦ ?_
      rw [mem_filter] at hd
      simp [hd.2]
    have hev : ∏ d ∈ k.divisors.filter Even,
        (if Even d then ζ + η else 1) ^ μ (k / d) =
        ∏ d ∈ k.divisors.filter Even, (ζ + η) ^ μ (k / d) := by
      refine prod_congr rfl fun d hd ↦ ?_
      rw [mem_filter] at hd
      simp [hd.2]
    rw [hnot, mul_one, hev, Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hadd.isUnit,
      sum_filter_even_moebius_div_eq (by omega), ite_eq_right_iff.mpr (by omega), zpow_zero]
  rw [hfirst, hsecond, one_mul, one_mul]

variable (ζ η c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and $k \ge 3$, casting `lehmerCyclotomicRat` to
$\mathbb{C}$ gives `lehmerCyclotomicComplex`. -/
theorem cast_lehmerCyclotomicRat_eq_lehmerCyclotomicComplex [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 3 ≤ k) :
    (lehmerCyclotomicRat c₁ c₂ k : ℂ) = lehmerCyclotomicComplex ζ η k := by
  rw [lehmerCyclotomicComplex_eq_prod_lehmerSeqInt_moebius ζ η c₁ c₂ hk, lehmerCyclotomicRat_def]
  push_cast
  rfl

end IsLehmerPair

end LehmerCyclotomicMoebiusInversion

section LehmerCyclotomicIntegrality

open Finset Polynomial

private lemma isIntegral_zeta_sq_aux {ζ η : ℂ} {c₁ c₂ : ℤ} (h1 : (ζ + η) ^ 2 = (c₁ : ℂ))
    (h2 : ζ * η = (c₂ : ℂ)) : IsIntegral ℤ (ζ ^ 2) := by
  let p : ℤ[X] := X ^ 2 + (C (2 * c₂ - c₁) * X + C (c₂ ^ 2))
  refine ⟨p, monic_X_pow_add (lt_of_le_of_lt (degree_add_le _ _) (max_lt
    (lt_of_le_of_lt (degree_C_mul_X_le _) (by decide))
    (lt_of_le_of_lt degree_C_le (by decide)))), ?_⟩
  have hp : p.eval₂ (Int.castRingHom ℂ) (ζ ^ 2) = 0 := by
    simp only [p, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom]
    push_cast
    rw [← h1, ← h2]
    ring
  simpa [show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl] using hp

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (c₁ c₂) in
private lemma isIntegral_lehmerCyclotomicComplex [hP : IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 3 ≤ k) :
    IsIntegral ℤ (lehmerCyclotomicComplex ζ η k) := by
  have hsq_int : IsIntegral ℤ (lehmerCyclotomicComplex ζ η k ^ 2) := by
    rw [lehmerCyclotomicComplex_def, ← prod_pow]
    refine IsIntegral.prod _ fun h _ ↦ ?_
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (k : ℂ))
    have hω_pow : ω ^ k = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_natCast_mul]
      have harg : (k : ℂ) * (2 * Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) =
          (h : ℂ) * (2 * Real.pi * Complex.I) := by
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]
      rw [harg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hω_int : IsIntegral ℤ ω :=
      ⟨X ^ k - 1, monic_X_pow_sub_C 1 (by omega), by simp [hω_pow]⟩
    have hexpand : (ζ - ω * η) ^ 2 =
        ζ ^ 2 - algebraMap ℤ ℂ (2 * c₂) * ω + ω ^ 2 * η ^ 2 := by
      simp only [eq_intCast]
      push_cast
      rw [← hP.mul_eq]
      ring
    rw [hexpand]
    have hζ2 : IsIntegral ℤ (ζ ^ 2) := isIntegral_zeta_sq_aux hP.add_sq_eq hP.mul_eq
    have hη2 : IsIntegral ℤ (η ^ 2) := isIntegral_zeta_sq_aux
      (by rw [add_comm]; exact hP.add_sq_eq) (by rw [mul_comm]; exact hP.mul_eq)
    exact (hζ2.sub (isIntegral_algebraMap.mul hω_int)).add ((hω_int.pow 2).mul hη2)
  rw [← cast_lehmerCyclotomicRat_eq_lehmerCyclotomicComplex ζ η c₁ c₂ hk] at hsq_int ⊢
  have hrat_sq : IsIntegral ℤ ((lehmerCyclotomicRat c₁ c₂ k) ^ 2) := by
    refine (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp ?_
    simpa using hsq_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat_sq
  have hrat_int : IsIntegral ℤ (lehmerCyclotomicRat c₁ c₂ k) := by
    refine ⟨X ^ 2 - C z, monic_X_pow_sub_C z (by decide), ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [hz, sub_self]
  exact hrat_int.algebraMap

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and $k \ge 3$, `lehmerCyclotomicRat` has reduced
denominator $1$, hence lies in $\mathbb{Z}$. -/
theorem lehmerCyclotomicRat_den_eq_one [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 3 ≤ k) : (lehmerCyclotomicRat c₁ c₂ k).den = 1 := by
  have hint : IsIntegral ℤ (lehmerCyclotomicRat c₁ c₂ k : ℂ) := by
    rw [cast_lehmerCyclotomicRat_eq_lehmerCyclotomicComplex ζ η c₁ c₂ hk]
    exact isIntegral_lehmerCyclotomicComplex c₁ c₂ hk
  have hrat : IsIntegral ℤ (lehmerCyclotomicRat c₁ c₂ k) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  rw [← hz]
  exact Rat.den_intCast z

variable (ζ η) in
/-- Rational Möbius inversion identity for the integer cyclotomic Lehmer number $\phi_k$ of a
Lehmer pair $(\zeta, \eta, c_1, c_2)$ ($k \ge 3$):
$(\phi_k : \mathbb{Q}) = \prod_{d \mid k} (\widetilde{u}_d : \mathbb{Q})^{\mu(k / d)}$. -/
theorem cast_lehmerCyclotomicInt_rat [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 3 ≤ k) :
    (lehmerCyclotomicInt c₁ c₂ k : ℚ) = lehmerCyclotomicRat c₁ c₂ k := by
  rw [lehmerCyclotomicInt_def]
  have hnum := Rat.num_div_den (lehmerCyclotomicRat c₁ c₂ k)
  rw [lehmerCyclotomicRat_den_eq_one ζ η hk, Nat.cast_one, div_one] at hnum
  exact hnum

variable (ζ η c₁ c₂) in
/-- Integrality of the cyclotomic Lehmer number of a Lehmer pair $(\zeta, \eta, c_1, c_2)$ for
$k \ge 3$: $(\phi_k : \mathbb{C}) = \phi_k(\zeta, \eta)$. -/
theorem cast_lehmerCyclotomicInt [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 3 ≤ k) :
    (lehmerCyclotomicInt c₁ c₂ k : ℂ) = lehmerCyclotomicComplex ζ η k := by
  rw [← Rat.cast_intCast (α := ℂ), cast_lehmerCyclotomicInt_rat ζ η hk,
    cast_lehmerCyclotomicRat_eq_lehmerCyclotomicComplex ζ η c₁ c₂ hk]

variable (ζ η) in
/-- Non-vanishing of the integer cyclotomic Lehmer number $\phi_k \ne 0$ for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every $k \in \mathbb{N}$. -/
theorem lehmerCyclotomicInt_ne_zero [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    lehmerCyclotomicInt c₁ c₂ k ≠ 0 := by
  by_cases hk : 3 ≤ k
  · intro h0
    have hc := cast_lehmerCyclotomicInt ζ η c₁ c₂ hk
    rw [h0, Int.cast_zero] at hc
    exact lehmerCyclotomicComplex_ne_zero c₁ c₂ (by omega) hc.symm
  · interval_cases k <;> simp

end IsLehmerPair

end LehmerCyclotomicIntegrality

section LehmerCyclotomicDivisorProductsAndValuations

open Finset
open scoped ArithmeticFunction.Moebius

private lemma padicValRat_prod_of_ne_zero {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have ha_ne : f a ≠ 0 := hf a (mem_cons_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (mem_cons_of_mem hi)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 := prod_ne_zero_iff.mpr hs_ne
    rw [prod_cons, sum_cons, padicValRat.mul ha_ne hprod_ne, ih hs_ne]

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- For every Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every $k \in \mathbb{N}$,
`lehmerCyclotomicRat` equals the rational cast of `lehmerCyclotomicInt`. -/
theorem cast_lehmerCyclotomicInt_rat_all [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    (lehmerCyclotomicInt c₁ c₂ k : ℚ) = lehmerCyclotomicRat c₁ c₂ k := by
  by_cases hk : 3 ≤ k
  · exact cast_lehmerCyclotomicInt_rat ζ η hk
  · interval_cases k <;> simp

variable (ζ η) in
/-- Divisor product factorization of the integer Lehmer sequence of a Lehmer pair
$(\zeta, \eta, c_1, c_2)$ into integer cyclotomic Lehmer numbers:
$\widetilde{u}_n = \prod_{d \mid n} \phi_d$ for every $n \ge 1$. -/
theorem prod_divisors_lehmerCyclotomicInt [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, lehmerCyclotomicInt c₁ c₂ d = lehmerSeqInt c₁ c₂ n := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_prod]
  have hcongr : ∏ d ∈ n.divisors, (lehmerCyclotomicInt c₁ c₂ d : ℚ) =
      ∏ d ∈ n.divisors, lehmerCyclotomicRat c₁ c₂ d :=
    prod_congr rfl fun d _ ↦ cast_lehmerCyclotomicInt_rat_all ζ η d
  rw [hcongr]
  have hf : ∀ m : ℕ, 0 < m → lehmerCyclotomicRat c₁ c₂ m ≠ 0 := by
    intro m _
    rw [← cast_lehmerCyclotomicInt_rat_all ζ η m]
    exact Int.cast_ne_zero.mpr (lehmerCyclotomicInt_ne_zero ζ η m)
  have hg : ∀ m : ℕ, 0 < m → (lehmerSeqInt c₁ c₂ m : ℚ) ≠ 0 :=
    fun _ hm ↦ Int.cast_ne_zero.mpr (lehmerSeqInt_ne_zero ζ η hm)
  have hmoeb : ∀ m > 0,
      ∏ x ∈ m.divisorsAntidiagonal, (lehmerSeqInt c₁ c₂ x.snd : ℚ) ^ μ x.fst =
        lehmerCyclotomicRat c₁ c₂ m := by
    intro m _
    rw [Nat.prod_divisorsAntidiagonal' (fun x y ↦ (lehmerSeqInt c₁ c₂ y : ℚ) ^ μ x),
      lehmerCyclotomicRat_def]
  exact (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf hg).mpr hmoeb n hn

variable (ζ η) in
/-- Divisibility $\phi_k \mid \widetilde{u}_k$ in $\mathbb{Z}$ for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and $k \ge 1$. -/
theorem lehmerCyclotomicInt_dvd_lehmerSeqInt [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 1 ≤ k) :
    lehmerCyclotomicInt c₁ c₂ k ∣ lehmerSeqInt c₁ c₂ k := by
  rw [← prod_divisors_lehmerCyclotomicInt ζ η hk]
  exact dvd_prod_of_mem _ (Nat.mem_divisors_self k (by omega))

variable (ζ η) in
/-- Divisor sum identity for $p$-adic valuations of integer cyclotomic Lehmer numbers of a Lehmer
pair $(\zeta, \eta, c_1, c_2)$ ($n \ge 1$):
$\sum_{d \mid n} \nu_p(\phi_d) = \nu_p(\widetilde{u}_n)$. -/
theorem sum_divisors_padicValInt_lehmerCyclotomicInt [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, padicValInt p (lehmerCyclotomicInt c₁ c₂ d) =
      padicValInt p (lehmerSeqInt c₁ c₂ n) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← prod_divisors_lehmerCyclotomicInt ζ η hn]
  apply Nat.cast_injective (R := ℤ)
  rw [← padicValRat.of_int, Int.cast_prod, padicValRat_prod_of_ne_zero _ _ fun d _ ↦
    Int.cast_ne_zero.mpr (lehmerCyclotomicInt_ne_zero ζ η d)]
  simp [padicValRat.of_int]

variable (ζ η) in
/-- Additive Möbius inversion for the $p$-adic valuation of `lehmerCyclotomicRat` for any Lehmer
pair $(\zeta, \eta, c_1, c_2)$ and every $k \in \mathbb{N}$:
$\nu_p(\phi_k^{\mathbb{Q}}(c_1, c_2)) = \sum_{d \mid k} \mu(k / d) \nu_p(\widetilde{u}_d)$. -/
theorem padicValRat_lehmerCyclotomicRat_eq_sum [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) {k : ℕ} :
    padicValRat p (lehmerCyclotomicRat c₁ c₂ k) =
      ∑ d ∈ k.divisors, μ (k / d) * (padicValInt p (lehmerSeqInt c₁ c₂ d) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [lehmerCyclotomicRat_def, padicValRat_prod_of_ne_zero]
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [padicValRat.zpow, padicValRat.of_int]
  · intro d hd
    have hu_ne : lehmerSeqInt c₁ c₂ d ≠ 0 :=
      lehmerSeqInt_ne_zero ζ η (Nat.pos_of_mem_divisors hd)
    exact zpow_ne_zero _ (Int.cast_ne_zero.mpr hu_ne)

variable (ζ η) in
/-- Additive Möbius inversion for the $p$-adic valuation of the integer cyclotomic Lehmer number
$\phi_k$ of a Lehmer pair $(\zeta, \eta, c_1, c_2)$ for every $k \in \mathbb{N}$:
$\nu_p(\phi_k) = \sum_{d \mid k} \mu(k / d) \nu_p(\widetilde{u}_d)$. -/
theorem padicValInt_lehmerCyclotomicInt_eq_sum [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (padicValInt p (lehmerCyclotomicInt c₁ c₂ k) : ℤ) =
      ∑ d ∈ k.divisors, μ (k / d) * (padicValInt p (lehmerSeqInt c₁ c₂ d) : ℤ) := by
  rw [← padicValRat.of_int, cast_lehmerCyclotomicInt_rat_all ζ η k,
    padicValRat_lehmerCyclotomicRat_eq_sum ζ η hp]

-- Non-vacuity witness: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` and
-- every `k ≥ 3`, `(lehmerCyclotomicInt 1 (-1) k : ℂ) = lehmerCyclotomicComplex ζ η k`.
example {k : ℕ} (hk : 3 ≤ k) :
    (lehmerCyclotomicInt 1 (-1) k : ℂ) =
      lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta k :=
  cast_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta 1 (-1) hk

end IsLehmerPair

end LehmerCyclotomicDivisorProductsAndValuations
