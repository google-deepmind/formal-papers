module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Cai's Generalized Euler Function and Jacobi–Möbius Divisor Identities

This file develops the basic theory of Cai's generalized Euler totient function
$\varphi_e(n) = \#\{1 \le i \le \lfloor n / e \rfloor : \gcd(i, n) = 1\}$
(`Nat.generalizedTotient`), together with the Möbius inversion formula, prime-power splitting
recurrences, Liao–Luo's exact divisibility reduction, floor-division identities in terms of
Jacobi symbols, and the multiplicative Euler-product formula for the Dirichlet convolution
$\mu * \left(\frac{a}{\cdot}\right)$.

## Main declarations

- `Nat.generalizedTotient`: Cai's generalized Euler function
  $\varphi_e(n) = \#\{i \in [1, \lfloor n/e \rfloor] : \gcd(i, n) = 1\}$.
- `Nat.generalizedTotient_one_left`, `Nat.two_mul_generalizedTotient_two_left`,
  `Nat.generalizedTotient_self`: evaluations at $e = 1$, $e = 2$, and $e = n$.
- `Nat.cast_generalizedTotient_eq_sum_moebius`, `Nat.ratCast_generalizedTotient_eq_sum_moebius`,
  `Nat.sum_divisors_mul_of_coprime`:
  Möbius inversion formula $\varphi_e(n) = \sum_{d \mid n} \mu(n / d)\lfloor d / e \rfloor$ and
  coprime divisor-sum splitting.
- `Nat.cast_generalizedTotient_mul_prime`, `Nat.generalizedTotient_prime_pow_mul`:
  prime-factor reduction recurrences for $\varphi_e(p m)$ and $\varphi_e(p^a m)$ when $p \mid e$.
- `Nat.mul_generalizedTotient_eq_totient_of_factorization_lt`: Liao–Luo's identity
  $e\,\varphi_e(n) = \varphi(n)$ whenever $e \mid n$ and $v_p(e) < v_p(n)$ for every prime
  $p \mid n$.
- `Nat.four_mul_div_four_of_odd`, `Nat.eight_mul_div_eight_of_odd`,
  `Nat.six_mul_div_six_of_coprime_six`, `Nat.twelve_mul_div_twelve_of_coprime_six`,
  `Nat.ratCast_div_eight_of_odd`, `Nat.ratCast_div_twelve_of_coprime_six`:
  exact floor-division identities expressing $\lfloor m / e \rfloor$ via Jacobi symbols for
  $e \in \{4, 6, 8, 12\}$.
- `Nat.sum_moebius_mul_jacobiSym`, `Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one`,
  `Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one`:
  Euler-product evaluation of $\sum_{d \mid n} \mu(n / d)\left(\frac{a}{d}\right)$ and its
  sign-character evaluations.

## References

* Shichun Yang, Qunying Liao, Shan Du, Huili Wang, *The Explicit Formula and Parity for Some
  Generalized Euler Functions*, arXiv:2112.11725 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.omega
open scoped NumberTheorySymbols

namespace Nat

section Definition

/-- Cai's generalized Euler totient function $\varphi_e(n)$, counting positive integers
$i \le \lfloor n / e \rfloor$ that are coprime to $n$. -/
def generalizedTotient (e n : ℕ) : ℕ :=
  #{i ∈ Finset.Icc 1 (n / e) | n.Coprime i}

/-- Unfolding lemma for `Nat.generalizedTotient`. -/
theorem generalizedTotient_def (e n : ℕ) :
    generalizedTotient e n = #{i ∈ Finset.Icc 1 (n / e) | n.Coprime i} :=
  rfl

@[simp]
theorem generalizedTotient_zero_left (n : ℕ) : generalizedTotient 0 n = 0 := by
  simp [generalizedTotient]

@[simp]
theorem generalizedTotient_zero_right (e : ℕ) : generalizedTotient e 0 = 0 := by
  simp [generalizedTotient]

/-- When $n < e$, the interval $[1, \lfloor n / e \rfloor]$ is empty and $\varphi_e(n) = 0$. -/
theorem generalizedTotient_eq_zero_of_lt {e n : ℕ} (h : n < e) : generalizedTotient e n = 0 := by
  simp [generalizedTotient, Nat.div_eq_of_lt h]

/-- For every $n > 0$, $\varphi_n(n) = 1$. -/
@[simp]
theorem generalizedTotient_self {n : ℕ} (hn : 0 < n) : generalizedTotient n n = 1 := by
  rw [generalizedTotient, Nat.div_self hn, Finset.Icc_self, Finset.filter_singleton,
    ite_eq_left (Nat.coprime_one_right n), Finset.card_singleton]

/-- For every $n$, $\varphi_1(n) = \varphi(n)$ is Euler's totient function. -/
@[simp]
theorem generalizedTotient_one_left (n : ℕ) : generalizedTotient 1 n = n.totient := by
  rcases n with _ | _ | k
  · simp
  · simp [generalizedTotient]
  · rw [generalizedTotient, Nat.div_one, Nat.totient]
    refine congrArg Finset.card ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi1, hile⟩, hcop⟩
      refine ⟨lt_of_le_of_ne hile ?_, hcop⟩
      rintro rfl
      simp at hcop
    · rintro ⟨hilt, hcop⟩
      refine ⟨⟨?_, hilt.le⟩, hcop⟩
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      simp at hcop

/-- For $n > 2$, $2\,\varphi_2(n) = \varphi(n)$. -/
theorem two_mul_generalizedTotient_two_left {n : ℕ} (hn : 2 < n) :
    2 * generalizedTotient 2 n = n.totient := by
  set S := Finset.filter (fun i ↦ n.Coprime i) (Finset.Icc 1 (n / 2))
  set T := Finset.filter (fun i ↦ n.Coprime i) (Finset.Icc (n / 2 + 1) (n - 1))
  have hS_card : S.card = generalizedTotient 2 n := rfl
  have hST_card : S.card = T.card := by
    refine Finset.card_bij (fun i _ ↦ n - i) ?_ ?_ ?_
    · intro i hi
      simp only [S, T, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      rcases hi with ⟨⟨hi1, hile⟩, hcop⟩
      refine ⟨⟨?_, by omega⟩, (Nat.coprime_self_sub_right (by omega)).2 hcop⟩
      by_contra hlt
      have h2i : n = 2 * i := by omega
      have hdvd : i ∣ n := ⟨2, by omega⟩
      have hgcd : n.gcd i = i := Nat.gcd_eq_right hdvd
      have hi_eq_1 : i = 1 := by
        have : n.gcd i = 1 := hcop
        omega
      omega
    · intro a ha b hb hab
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      simp only [S, T, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      rcases hj with ⟨⟨hj1, hj2⟩, hcop⟩
      refine ⟨n - j, ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_right (by omega)).2 hcop⟩,
        by omega⟩
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S, T, Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : S ∪ T = Finset.filter (fun i ↦ n.Coprime i) (Finset.range n) := by
    ext x
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro (⟨⟨_, _⟩, hcop⟩ | ⟨⟨_, _⟩, hcop⟩) <;> exact ⟨by omega, hcop⟩
    · rintro ⟨hxlt, hcop⟩
      have hxpos : 1 ≤ x := by
        by_contra h0
        have hx0 : x = 0 := by omega
        subst hx0
        have : n = 1 := by simpa using hcop
        omega
      by_cases hxle : x ≤ n / 2
      · exact Or.inl ⟨⟨hxpos, hxle⟩, hcop⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hcop⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hST_card, ← two_mul, hS_card] at hcard
  exact hcard

/-- Rational form of `Nat.two_mul_generalizedTotient_two_left`: for $n > 2$,
$\varphi_2(n) = \varphi(n) / 2$. -/
theorem ratCast_generalizedTotient_two_left {n : ℕ} (hn : 2 < n) :
    (generalizedTotient 2 n : ℚ) = (n.totient : ℚ) / 2 := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (two_mul_generalizedTotient_two_left hn)
  push_cast at h
  linarith

end Definition

section MoebiusFormula

/-- For every positive integer $n$, the divisor sum
$\sum_{d \mid n} \mu(n / d) \lfloor d / e \rfloor$ equals $\varphi_e(n)$. -/
theorem cast_generalizedTotient_eq_sum_moebius {e n : ℕ} (hn : 0 < n) :
    (generalizedTotient e n : ℤ) =
      ∑ d ∈ n.divisors, μ (n / d) * ((d / e : ℕ) : ℤ) := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have h1 : (generalizedTotient e n : ℤ) =
      ∑ i ∈ Finset.Icc 1 (n / e), ∑ k ∈ (Nat.gcd i n).divisors, μ k := by
    rw [generalizedTotient, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∑ k ∈ (Nat.gcd i n).divisors, μ k = if Nat.gcd i n = 1 then 1 else 0 := by
      have h0 := congrArg (fun f : ArithmeticFunction ℤ ↦ f (Nat.gcd i n))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h0
      exact h0
    rw [hsum]
    by_cases hcop : n.Coprime i
    · have hgcd : Nat.gcd i n = 1 := by rwa [Nat.gcd_comm]
      simp [hcop, hgcd]
    · have hgcd : Nat.gcd i n ≠ 1 := by
        intro h
        exact hcop (by rwa [Nat.Coprime, Nat.gcd_comm])
      simp [hcop, hgcd]
  have h2 : ∑ i ∈ Finset.Icc 1 (n / e), ∑ k ∈ (Nat.gcd i n).divisors, μ k =
      ∑ k ∈ n.divisors, μ k * ((n / (e * k) : ℕ) : ℤ) := by
    calc ∑ i ∈ Finset.Icc 1 (n / e), ∑ k ∈ (Nat.gcd i n).divisors, μ k
        = ∑ i ∈ Finset.Icc 1 (n / e), ∑ k ∈ n.divisors, if k ∣ i then μ k else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k
          simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
          have hi0 : i ≠ 0 := by
            simp only [Finset.mem_Icc] at hi
            omega
          exact ⟨fun ⟨⟨hki, hkn⟩, _⟩ ↦ ⟨⟨hkn, hn.ne'⟩, hki⟩,
            fun ⟨⟨hkn, _⟩, hki⟩ ↦ ⟨⟨hki, hkn⟩, Nat.gcd_ne_zero_left hi0⟩⟩
      _ = ∑ k ∈ n.divisors, ∑ i ∈ Finset.Icc 1 (n / e), if k ∣ i then μ k else 0 :=
          Finset.sum_comm
      _ = ∑ k ∈ n.divisors, μ k * ((n / (e * k) : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2
          have hcard : #{i ∈ Finset.Icc 1 (n / e) | k ∣ i} = (n / e) / k := by
            have hbij : Finset.card (Finset.Icc 1 ((n / e) / k)) =
                #{i ∈ Finset.Icc 1 (n / e) | k ∣ i} := by
              refine Finset.card_bij (fun j _ ↦ k * j) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
                refine ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero hkpos.ne' (by omega)), ?_⟩,
                  dvd_mul_right k j⟩
                calc k * j ≤ k * ((n / e) / k) := Nat.mul_le_mul_left k hj.2
                  _ ≤ n / e := Nat.mul_div_le (n / e) k
              · intro a _ b _ hab
                exact Nat.eq_of_mul_eq_mul_left hkpos hab
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_Icc] at hi
                rcases hi.2 with ⟨j, rfl⟩
                refine ⟨j, ?_, rfl⟩
                rw [Finset.mem_Icc]
                refine ⟨?_, (Nat.le_div_iff_mul_le hkpos).2 (by simpa [mul_comm] using hi.1.2)⟩
                by_contra hj0
                have : j = 0 := by omega
                subst this
                omega
            rw [← hbij, Nat.card_Icc]
            exact Nat.add_sub_cancel _ 1
          rw [hcard, Nat.div_div_eq_div_mul]
  rw [h1, h2]
  rw [← Nat.sum_divisorsAntidiagonal' (fun k d ↦ μ k * ((d / e : ℕ) : ℤ))]
  rw [Nat.sum_divisorsAntidiagonal (fun k d ↦ μ k * ((d / e : ℕ) : ℤ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.div_div_eq_div_mul, mul_comm k e]

/-- Rational form of `Nat.cast_generalizedTotient_eq_sum_moebius`. -/
theorem ratCast_generalizedTotient_eq_sum_moebius {e n : ℕ} (hn : 0 < n) :
    (generalizedTotient e n : ℚ) =
      ∑ d ∈ n.divisors, (μ (n / d) : ℚ) * ((d / e : ℕ) : ℚ) := by
  have h := congrArg (fun z : ℤ ↦ (z : ℚ)) (cast_generalizedTotient_eq_sum_moebius (e := e) hn)
  rw [Int.cast_natCast, Int.cast_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Int.cast_mul, Int.cast_natCast]

/-- Splitting a divisor sum over a coprime product $a \cdot b$. -/
theorem sum_divisors_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℤ) :
    ∑ d ∈ (a * b).divisors, f d = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x * y) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun d _ ↦ (d.gcd a, d.gcd b)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    rcases Nat.mem_divisors.1 hd with ⟨hdab, hab0⟩
    exact ⟨⟨Nat.gcd_dvd_right d a, left_ne_zero_of_mul hab0⟩,
      ⟨Nat.gcd_dvd_right d b, right_ne_zero_of_mul hab0⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    have hdvd1 := (Nat.mem_divisors.1 hd₁).1
    have hdvd2 := (Nat.mem_divisors.1 hd₂).1
    have hmul1 : d₁ = d₁.gcd a * d₁.gcd b := by
      rw [← hab.gcd_mul d₁, Nat.gcd_eq_left hdvd1]
    have hmul2 : d₂ = d₂.gcd a * d₂.gcd b := by
      rw [← hab.gcd_mul d₂, Nat.gcd_eq_left hdvd2]
    rw [hmul1, hmul2, h1, h2]
  · intro xy hxy
    rcases xy with ⟨x, y⟩
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
    rcases hxy with ⟨⟨hxa, ha0⟩, ⟨hyb, hb0⟩⟩
    refine ⟨x * y, Nat.mem_divisors.2 ⟨mul_dvd_mul hxa hyb, mul_ne_zero ha0 hb0⟩, ?_⟩
    have hxy_cop_a : y.Coprime a := (hab.coprime_dvd_right hyb).symm
    have hxy_cop_b : x.Coprime b := hab.coprime_dvd_left hxa
    refine Prod.ext ?_ ?_
    · rw [hxy_cop_a.gcd_mul_right_cancel x, Nat.gcd_eq_left hxa]
    · rw [hxy_cop_b.gcd_mul_left_cancel y, Nat.gcd_eq_left hyb]
  · intro d hd
    have hdvd := (Nat.mem_divisors.1 hd).1
    congr 1
    rw [← hab.gcd_mul d, Nat.gcd_eq_left hdvd]

/-- For a prime $p \mid e$ and a positive integer $m$ not divisible by $p$,
$\varphi_e(p m) = \varphi_{e / p}(m) - \varphi_e(m)$. -/
theorem cast_generalizedTotient_mul_prime {e p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : ¬ p ∣ m) (hpe : p ∣ e) :
    (generalizedTotient e (p * m) : ℤ) =
      (generalizedTotient (e / p) m : ℤ) - (generalizedTotient e m : ℤ) := by
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.2 hpm
  have hpm_pos : 0 < p * m := Nat.mul_pos hp.pos hm
  rw [cast_generalizedTotient_eq_sum_moebius hpm_pos,
    cast_generalizedTotient_eq_sum_moebius hm,
    cast_generalizedTotient_eq_sum_moebius hm]
  rw [sum_divisors_mul_of_coprime hcop, show p = p ^ 1 by simp, Nat.divisors_prime_pow hp]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.mul_div_mul_left m d hp.pos]
    rcases hpe with ⟨e', rfl⟩
    rw [Nat.mul_div_cancel_left e' hp.pos, Nat.mul_div_mul_left d e' hp.pos]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hcop' : p.Coprime (m / d) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd)
    rw [Nat.mul_div_assoc p hd_dvd, isMultiplicative_moebius.map_mul_of_coprime hcop',
      moebius_apply_prime hp]
    ring

/-- For a prime $p \mid e$, an integer $a \ge 2$, and a positive integer $m$ not divisible by $p$,
$\varphi_e(p^a m) = \varphi_{e / p}(p^{a - 1} m)$. -/
theorem generalizedTotient_prime_pow_mul {e p a m : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hm : 0 < m)
    (hpm : ¬ p ∣ m) (hpe : p ∣ e) :
    generalizedTotient e (p ^ a * m) = generalizedTotient (e / p) (p ^ (a - 1) * m) := by
  have h1 : 0 < p ^ a * m := Nat.mul_pos (pow_pos hp.pos _) hm
  have h2 : 0 < p ^ (a - 1) * m := Nat.mul_pos (pow_pos hp.pos _) hm
  have hcop : (p ^ a).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left a
  have hcop' : (p ^ (a - 1)).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left (a - 1)
  suffices h : (generalizedTotient e (p ^ a * m) : ℤ) =
      (generalizedTotient (e / p) (p ^ (a - 1) * m) : ℤ) by exact_mod_cast h
  rw [cast_generalizedTotient_eq_sum_moebius h1, cast_generalizedTotient_eq_sum_moebius h2]
  rw [sum_divisors_mul_of_coprime hcop, sum_divisors_mul_of_coprime hcop',
    Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rcases hpe with ⟨e', rfl⟩
  rw [Nat.mul_div_cancel_left e' hp.pos]
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega]
  conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∀ i ∈ Finset.range (k + 1),
      ∑ d ∈ m.divisors, μ (p ^ (k + 2) * m / (p ^ i * d)) * ((p ^ i * d / (p * e') : ℕ) : ℤ) =
        0 := by
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.1 hi
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hpow : p ^ i ∣ p ^ (k + 2) := Nat.pow_dvd_pow p (by omega)
    rw [Nat.mul_div_mul_comm hpow hd_dvd, Nat.pow_div (by omega) hp.pos]
    have hsq : ¬ Squarefree (p ^ (k + 2 - i) * (m / d)) := by
      intro hsf
      have hsfp : Squarefree (p ^ (k + 2 - i)) := hsf.squarefree_of_dvd (dvd_mul_right _ _)
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)] at hsfp
      omega
    simp [moebius_eq_zero_of_not_squarefree hsq]
  have hzero' : ∀ i ∈ Finset.range k,
      ∑ d ∈ m.divisors, μ (p ^ (k + 1) * m / (p ^ i * d)) * ((p ^ i * d / e' : ℕ) : ℤ) = 0 := by
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hpow : p ^ i ∣ p ^ (k + 1) := Nat.pow_dvd_pow p (by omega)
    rw [Nat.mul_div_mul_comm hpow hd_dvd, Nat.pow_div (by omega) hp.pos]
    have hsq : ¬ Squarefree (p ^ (k + 1 - i) * (m / d)) := by
      intro hsf
      have hsfp : Squarefree (p ^ (k + 1 - i)) := hsf.squarefree_of_dvd (dvd_mul_right _ _)
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)] at hsfp
      omega
    simp [moebius_eq_zero_of_not_squarefree hsq]
  rw [Finset.sum_eq_zero hzero, Finset.sum_eq_zero hzero', zero_add, zero_add]
  congr 1 <;> refine Finset.sum_congr rfl fun d hd ↦ ?_
  · have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hpow1 : p ^ (k + 1) ∣ p ^ (k + 2) := Nat.pow_dvd_pow p (by omega)
    have hpow2 : p ^ k ∣ p ^ (k + 1) := Nat.pow_dvd_pow p (by omega)
    rw [Nat.mul_div_mul_comm hpow1 hd_dvd, Nat.pow_div (by omega) hp.pos,
      Nat.mul_div_mul_comm hpow2 hd_dvd, Nat.pow_div (by omega) hp.pos,
      show k + 2 - (k + 1) = 1 by omega, show k + 1 - k = 1 by omega,
      show p ^ (k + 1) * d = p * (p ^ k * d) by ring, Nat.mul_div_mul_left _ _ hp.pos]
  · rw [Nat.mul_div_mul_left m d (pow_pos hp.pos (k + 2)),
      Nat.mul_div_mul_left m d (pow_pos hp.pos (k + 1)),
      show p ^ (k + 2) * d = p * (p ^ (k + 1) * d) by ring, Nat.mul_div_mul_left _ _ hp.pos]

/-- Liao–Luo exact divisibility reduction: if $e \mid n$ and $v_p(e) < v_p(n)$ for every prime
divisor $p$ of $n$, then $e\,\varphi_e(n) = \varphi(n)$. -/
theorem mul_generalizedTotient_eq_totient_of_factorization_lt {e n : ℕ} (he : 0 < e) (hn : 0 < n)
    (hdvd : e ∣ n) (hfac : ∀ p ∈ n.primeFactors, e.factorization p < n.factorization p) :
    e * generalizedTotient e n = n.totient := by
  suffices h : ((e * generalizedTotient e n : ℕ) : ℤ) = (n.totient : ℤ) by exact_mod_cast h
  rw [Nat.cast_mul, cast_generalizedTotient_eq_sum_moebius hn, Finset.mul_sum]
  have hsum : ∑ d ∈ n.divisors, (e : ℤ) * (μ (n / d) * ((d / e : ℕ) : ℤ)) =
      ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    by_cases hsf : Squarefree (n / d)
    · have hed : e ∣ d := by
        rw [← Nat.factorization_le_iff_dvd he.ne' (Nat.pos_of_mem_divisors hd).ne']
        intro p
        by_cases hpn : p ∈ n.primeFactors
        · have hle : (n / d).factorization p ≤ 1 := by
            have hprime := Nat.prime_of_mem_primeFactors hpn
            by_contra hgt
            push Not at hgt
            have hp2 : p ^ 2 ∣ n / d :=
              (hprime.pow_dvd_iff_le_factorization (Nat.div_pos
                (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
                (Nat.pos_of_mem_divisors hd)).ne').2 hgt
            have hsf2 : Squarefree (p ^ 2) := hsf.squarefree_of_dvd hp2
            rw [Nat.squarefree_pow_iff hprime.ne_one (by decide)] at hsf2
            omega
          have hsub := Nat.factorization_div (Nat.dvd_of_mem_divisors hd)
          have hfp := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hsub
          simp only [Finsupp.coe_tsub, Pi.sub_apply] at hfp
          have hlt := hfac p hpn
          omega
        · have he0 : e.factorization p = 0 := by
            by_contra hne
            have hpe : p ∈ e.primeFactors := Finsupp.mem_support_iff.2 hne
            exact hpn (Nat.primeFactors_mono hdvd hn.ne' hpe)
          omega
      have hmul : (e : ℤ) * ((d / e : ℕ) : ℤ) = (d : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hed
      calc (e : ℤ) * (μ (n / d) * ((d / e : ℕ) : ℤ))
          = μ (n / d) * ((e : ℤ) * ((d / e : ℕ) : ℤ)) := by ring
        _ = μ (n / d) * (d : ℤ) := by rw [hmul]
    · simp [moebius_eq_zero_of_not_squarefree hsf]
  rw [hsum]
  have htot : (n.totient : ℤ) = ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) := by
    rw [← generalizedTotient_one_left, cast_generalizedTotient_eq_sum_moebius hn]
    simp
  exact htot.symm

/-- Rational form of `Nat.mul_generalizedTotient_eq_totient_of_factorization_lt`. -/
theorem ratCast_generalizedTotient_eq_totient_div {e n : ℕ} (he : 0 < e) (hn : 0 < n)
    (hdvd : e ∣ n) (hfac : ∀ p ∈ n.primeFactors, e.factorization p < n.factorization p) :
    (generalizedTotient e n : ℚ) = (n.totient : ℚ) / (e : ℚ) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ))
    (mul_generalizedTotient_eq_totient_of_factorization_lt he hn hdvd hfac)
  push_cast at h
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp
  linarith

end MoebiusFormula

section JacobiFloorIdentities

/-- For any odd natural number $m$, $J(-1 \mid m) = 1$ if $m \equiv 1 \pmod 4$ and $-1$ if
$m \equiv 3 \pmod 4$. -/
theorem jacobiSym_neg_one_eq_ite {m : ℕ} (hm : Odd m) :
    J(-1 | m) = if m % 4 = 1 then 1 else -1 := by
  have hm2 : m % 2 = 1 := Nat.odd_iff.1 hm
  rw [jacobiSym.at_neg_one hm, ZMod.χ₄_nat_mod_four]
  have hmod : m % 4 = 1 ∨ m % 4 = 3 := Nat.odd_mod_four_iff.1 hm2
  rcases hmod with h | h
  · simp [h]
  · simp only [h, OfNat.ofNat_ne_one, ↓reduceIte]
    decide

/-- For any odd natural number $m$, $J(-2 \mid m) = 1$ if $m \equiv 1, 3 \pmod 8$ and $-1$ if
$m \equiv 5, 7 \pmod 8$. -/
theorem jacobiSym_neg_two_eq_ite {m : ℕ} (hm : Odd m) :
    J(-2 | m) = if m % 8 = 1 ∨ m % 8 = 3 then 1 else -1 := by
  have hm2 : m % 2 = 1 := Nat.odd_iff.1 hm
  rw [jacobiSym.at_neg_two hm, ZMod.χ₈'_nat_eq_if_mod_eight]
  simp [show m % 2 ≠ 0 by omega]

/-- For any natural number $m$ coprime to $6$, $J(-3 \mid m) = 1$ if $m \equiv 1 \pmod 3$ and
$-1$ if $m \equiv 2 \pmod 3$. -/
theorem jacobiSym_neg_three_eq_ite {m : ℕ} (hm : m.Coprime 6) :
    J(-3 | m) = if m % 3 = 1 then 1 else -1 := by
  have hm2 : Odd m := Nat.odd_iff.2 (by
    have hcop2 : m.Coprime 2 := hm.coprime_dvd_right (by decide)
    exact Nat.two_dvd_ne_zero.1 (Nat.prime_two.coprime_iff_not_dvd.1 hcop2.symm))
  have hm3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hm.coprime_dvd_right (by decide)).symm
  rw [TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one (by decide) hm2]
  simp only [Int.reduceAbs]
  rw [jacobiSym.mod_left (m : ℤ) 3, ← Int.natCast_emod]
  have h3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h
  · simp [h]
  · simp only [h, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_ofNat]
    rw [jacobiSym.at_two (by decide : Odd (3 : ℕ))]
    decide

/-- For any odd natural number $m$, $4 \lfloor m / 4 \rfloor = m - 2 + J(-1 \mid m)$. -/
theorem four_mul_div_four_of_odd {m : ℕ} (hm : Odd m) :
    (4 * (m / 4 : ℕ) : ℤ) = (m : ℤ) - 2 + J(-1 | m) := by
  rw [jacobiSym_neg_one_eq_ite hm]
  have hmod : m % 4 = 1 ∨ m % 4 = 3 := Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hm)
  have hdiv : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
  rcases hmod with h | h <;> simp [h] <;> omega

/-- For any odd natural number $m$,
$8 \lfloor m / 8 \rfloor = m - 4 + 2 J(-2 \mid m) + J(-1 \mid m)$. -/
theorem eight_mul_div_eight_of_odd {m : ℕ} (hm : Odd m) :
    (8 * (m / 8 : ℕ) : ℤ) = (m : ℤ) - 4 + 2 * J(-2 | m) + J(-1 | m) := by
  rw [jacobiSym_neg_two_eq_ite hm, jacobiSym_neg_one_eq_ite hm]
  have h2 : m % 2 = 1 := Nat.odd_iff.1 hm
  have hdiv : 8 * (m / 8) + m % 8 = m := Nat.div_add_mod m 8
  have h8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · have h4 : m % 4 = 1 := by omega
    simp [h, h4]; omega
  · have h4 : m % 4 = 3 := by omega
    simp [h, h4]; omega
  · have h4 : m % 4 = 1 := by omega
    simp [h, h4]; omega
  · have h4 : m % 4 = 3 := by omega
    simp [h, h4]; omega

/-- Rational form of `Nat.eight_mul_div_eight_of_odd`. -/
theorem ratCast_div_eight_of_odd {m : ℕ} (hm : Odd m) :
    ((m / 8 : ℕ) : ℚ) = ((m : ℚ) - 4 + 2 * (J(-2 | m) : ℚ) + (J(-1 | m) : ℚ)) / 8 := by
  have h := congrArg (fun z : ℤ ↦ (z : ℚ)) (eight_mul_div_eight_of_odd hm)
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_add, Int.cast_sub,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_mul, Int.cast_ofNat] at h
  linarith

/-- For any natural number $m$ coprime to $6$,
$6 \lfloor m / 6 \rfloor = m - 3 + 2 J(-3 \mid m)$. -/
theorem six_mul_div_six_of_coprime_six {m : ℕ} (hm : m.Coprime 6) :
    (6 * (m / 6 : ℕ) : ℤ) = (m : ℤ) - 3 + 2 * J(-3 | m) := by
  rw [jacobiSym_neg_three_eq_ite hm]
  have h2 : m % 2 = 1 := by
    have hcop2 : m.Coprime 2 := hm.coprime_dvd_right (by decide)
    exact Nat.two_dvd_ne_zero.1 (Nat.prime_two.coprime_iff_not_dvd.1 hcop2.symm)
  have h3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hm.coprime_dvd_right (by decide)).symm
  have hdiv : 6 * (m / 6) + m % 6 = m := Nat.div_add_mod m 6
  have h6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
  rcases h6 with h | h
  · have hm3 : m % 3 = 1 := by omega
    simp [hm3]; omega
  · have hm3 : m % 3 = 2 := by omega
    simp [hm3]; omega

/-- For any natural number $m$ coprime to $6$,
$12 \lfloor m / 12 \rfloor = m - 6 + 3 J(-1 \mid m) + 2 J(-3 \mid m)$. -/
theorem twelve_mul_div_twelve_of_coprime_six {m : ℕ} (hm : m.Coprime 6) :
    (12 * (m / 12 : ℕ) : ℤ) = (m : ℤ) - 6 + 3 * J(-1 | m) + 2 * J(-3 | m) := by
  have hm2 : Odd m := Nat.odd_iff.2 (by
    have hcop2 : m.Coprime 2 := hm.coprime_dvd_right (by decide)
    exact Nat.two_dvd_ne_zero.1 (Nat.prime_two.coprime_iff_not_dvd.1 hcop2.symm))
  have h3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hm.coprime_dvd_right (by decide)).symm
  rw [jacobiSym_neg_one_eq_ite hm2, jacobiSym_neg_three_eq_ite hm]
  have hdiv : 12 * (m / 12) + m % 12 = m := Nat.div_add_mod m 12
  have h2 : m % 2 = 1 := Nat.odd_iff.1 hm2
  have h12 : m % 12 = 1 ∨ m % 12 = 5 ∨ m % 12 = 7 ∨ m % 12 = 11 := by omega
  rcases h12 with h | h | h | h
  · have h4 : m % 4 = 1 := by omega
    have hm3 : m % 3 = 1 := by omega
    simp [h4, hm3]; omega
  · have h4 : m % 4 = 1 := by omega
    have hm3 : m % 3 = 2 := by omega
    simp [h4, hm3]; omega
  · have h4 : m % 4 = 3 := by omega
    have hm3 : m % 3 = 1 := by omega
    simp [h4, hm3]; omega
  · have h4 : m % 4 = 3 := by omega
    have hm3 : m % 3 = 2 := by omega
    simp [h4, hm3]; omega

/-- Rational form of `Nat.twelve_mul_div_twelve_of_coprime_six`. -/
theorem ratCast_div_twelve_of_coprime_six {m : ℕ} (hm : m.Coprime 6) :
    ((m / 12 : ℕ) : ℚ) = ((m : ℚ) - 6 + 3 * (J(-1 | m) : ℚ) + 2 * (J(-3 | m) : ℚ)) / 12 := by
  have h := congrArg (fun z : ℤ ↦ (z : ℚ)) (twelve_mul_div_twelve_of_coprime_six hm)
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_add, Int.cast_sub,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_mul, Int.cast_ofNat, Int.cast_mul,
    Int.cast_ofNat] at h
  linarith

end JacobiFloorIdentities

section MoebiusJacobiConvolution

/-- The Jacobi symbol $d \mapsto J(a \mid d)$ as a multiplicative arithmetic function (vanishing
at $0$). -/
private def jacobiArith (a : ℤ) : ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else J(a | d)
  map_zero' := rfl

private theorem isMultiplicative_jacobiArith (a : ℤ) : (jacobiArith a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [jacobiArith], fun {m n} hm hn _ ↦ ?_⟩
  simp [jacobiArith, mul_ne_zero hm hn, hm, hn, jacobiSym.mul_right' a hm hn]

/-- Multiplicative Euler-product evaluation of the Dirichlet convolution of the Möbius function
with the Jacobi symbol: for any integer $a$ and any nonzero $n \in \mathbb{N}$,
$\sum_{d \mid n} \mu(n / d) J(a \mid d) = \prod_{p \mid n} (J(a \mid p)^{v_p(n)} -
J(a \mid p)^{v_p(n) - 1})$. -/
theorem sum_moebius_mul_jacobiSym (a : ℤ) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, μ (n / d) * J(a | d) =
      ∏ p ∈ n.primeFactors,
        (J(a | p) ^ (n.factorization p) - J(a | p) ^ (n.factorization p - 1)) := by
  have hconv : ∑ d ∈ n.divisors, μ (n / d) * J(a | d) = (μ * jacobiArith a) n := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun k d ↦ μ k * jacobiArith a d)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp [jacobiArith, (Nat.pos_of_mem_divisors hd).ne']
  rw [hconv]
  have hmult : (μ * jacobiArith a).IsMultiplicative :=
    isMultiplicative_moebius.mul (isMultiplicative_jacobiArith a)
  rw [hmult.multiplicative_factorization (μ * jacobiArith a) hn, Finsupp.prod]
  refine Finset.prod_congr (Nat.support_factorization n) fun p hp ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hprime hn
    (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ : ∃ k, n.factorization p = k + 1 := ⟨n.factorization p - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y ↦ μ x * jacobiArith a y),
    Nat.divisors_prime_pow hprime]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∀ i ∈ Finset.range k,
      μ (p ^ (k + 1) / p ^ i) * jacobiArith a (p ^ i) = 0 := by
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    rw [Nat.pow_div (by omega) hprime.pos]
    have hsf : ¬ Squarefree (p ^ (k + 1 - i)) := by
      rw [Nat.squarefree_pow_iff hprime.ne_one (by omega)]
      omega
    simp [moebius_eq_zero_of_not_squarefree hsf]
  rw [Finset.sum_eq_zero hzero, zero_add]
  have hdiv1 : p ^ (k + 1) / p ^ k = p := by
    rw [Nat.pow_div (by omega) hprime.pos]
    simp
  have hdiv2 : p ^ (k + 1) / p ^ (k + 1) = 1 := Nat.div_self (pow_pos hprime.pos _)
  rw [hdiv1, hdiv2, moebius_apply_prime hprime, moebius_apply_one]
  simp only [jacobiArith, ArithmeticFunction.coe_mk, pow_ne_zero _ hprime.ne_zero, ite_false,
    jacobiSym.pow_right]
  ring

/-- If some prime divisor $p$ of $n$ satisfies $f(p) = 1$, then the Euler product
$\prod_{p \mid n} (f(p)^{v_p(n)} - f(p)^{v_p(n) - 1})$ vanishes. -/
theorem prod_pow_sub_pow_pred_eq_zero_of_exists_one {n : ℕ} {f : ℕ → ℤ}
    (h : ∃ p ∈ n.primeFactors, f p = 1) :
    ∏ p ∈ n.primeFactors, (f p ^ (n.factorization p) - f p ^ (n.factorization p - 1)) = 0 := by
  rcases h with ⟨p, hp, hfp⟩
  refine Finset.prod_eq_zero hp ?_
  simp [hfp]

/-- If every prime divisor $p$ of $n$ satisfies $f(p) = -1$, then the Euler product
$\prod_{p \mid n} (f(p)^{v_p(n)} - f(p)^{v_p(n) - 1})$ equals $(-1)^{\Omega(n)} 2^{\omega(n)}$. -/
theorem prod_pow_sub_pow_pred_eq_of_forall_neg_one {n : ℕ} {f : ℕ → ℤ}
    (h : ∀ p ∈ n.primeFactors, f p = -1) :
    ∏ p ∈ n.primeFactors, (f p ^ (n.factorization p) - f p ^ (n.factorization p - 1)) =
      (-1 : ℤ) ^ (Ω n) * (2 : ℤ) ^ (ω n) := by
  have hterm : ∀ p ∈ n.primeFactors,
      f p ^ (n.factorization p) - f p ^ (n.factorization p - 1) =
        (-1 : ℤ) ^ (n.factorization p) * 2 := by
    intro p hp
    rw [h p hp]
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hp
    have hpos : 0 < n.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk⟩ : ∃ k, n.factorization p = k + 1 := ⟨n.factorization p - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, cardDistinctFactors_eq_card_primeFactors,
    cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

end MoebiusJacobiConvolution

end Nat
