module

public import PaperLib.NumberTheory.ArithmeticFunction.PrimeDivisorSum
public import Mathlib.Data.ZMod.Basic

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.MoebiusAsymptotics.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Endpoint

/-!
# Alladi–Erdős Prime-Divisor Parity Character Sums and Dirichlet Series Boundary Convergence

Formalizes the prime-divisor parity character $n \mapsto (-1)^{B(n)}$ attached to
$B(n) = \sum_{p \mid n} v_p(n)\,p$ (`ArithmeticFunction.sumPrimeFactors`), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional parity bound**: the Alladi–Erdős parity bound
   `ArithmeticFunction.alladi_erdos_sum_neg_one_pow_sumPrimeFactors`, proved via truncated Perron
   contour integration and the de la Vallée Poussin zero-free reciprocal zeta bound.
2. **Parity corollaries**: mean-value vanishing
   (`ArithmeticFunction.tendsto_sum_neg_one_pow_sumPrimeFactors_div`), mod-2 equidistribution
   (`ArithmeticFunction.tendsto_card_sumPrimeFactors_mod_two_div`), and even prime-shift
   stability (`ArithmeticFunction.exists_abs_sum_neg_one_pow_add_even_prime_le`).
3. **Ordered boundary convergence**: $\sum_{n=1}^N (-1)^{B(n)} / n \to 0$ at $s = 1$
   (`ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div_complex` and
   `ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div`).
4. **Prime-shift sharpness**: divergence and failure of the subexponential bound for $a = 1$
   (`ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_add_one_prime_atTop` and
   `ArithmeticFunction.not_exists_exp_sqrt_log_bound_prime_shift`).

## Main declarations

* `ArithmeticFunction.alladi_erdos_sum_neg_one_pow_sumPrimeFactors`
* `ArithmeticFunction.tendsto_sum_neg_one_pow_sumPrimeFactors_div`
* `ArithmeticFunction.tendsto_card_sumPrimeFactors_mod_two_div`
* `ArithmeticFunction.exists_abs_sum_neg_one_pow_add_even_prime_le`
* `ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div_complex`
* `ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div`
* `ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_add_one_prime_atTop`
* `ArithmeticFunction.not_exists_exp_sqrt_log_bound_prime_shift`

## References

* K. Alladi and P. Erdős, *On an additive arithmetic function*, Pacific J. Math. 71 (1977),
  no. 2, 275–294, Theorem 3.1.
* D. J. Newman, *Simple analytic proof of the prime number theorem*, Amer. Math. Monthly 87
  (1980), no. 9, 693–696.
* Snehal Shekatkar, Tian An Wong, *Shifts of the prime divisor function of Alladi and
  Erd\H{o}s*, arXiv:1710.10875 (2017) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped BigOperators LSeries.notation Topology ArithmeticFunction.zeta

namespace ArithmeticFunction

/-! ### 1. Parity Character and Analytic Continuation -/

section ParityDirichletSeries

private noncomputable def parityBChar : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (-1 : ℂ) ^ sumPrimeFactors n
  map_zero' := ite_eq_left rfl

private lemma parityBChar_apply {n : ℕ} (hn : n ≠ 0) :
    parityBChar n = (-1 : ℂ) ^ sumPrimeFactors n :=
  ite_eq_right hn

private lemma parityBChar_isCompletelyMultiplicative :
    parityBChar.IsCompletelyMultiplicative := by
  refine IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn ↦ ?_⟩
  · simp [parityBChar_apply one_ne_zero]
  · rw [parityBChar_apply (mul_ne_zero hm hn), parityBChar_apply hm, parityBChar_apply hn,
      sumPrimeFactors_mul hm hn, _root_.pow_add]

private lemma parityBChar_isMultiplicative : parityBChar.IsMultiplicative :=
  parityBChar_isCompletelyMultiplicative.isMultiplicative

private lemma norm_parityBChar_le_one (n : ℕ) : ‖parityBChar n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [parityBChar_apply hn, norm_pow, norm_neg, norm_one, one_pow]

private noncomputable def sqInd : ArithmeticFunction ℂ where
  toFun n := by classical exact if n ≠ 0 ∧ IsSquare n then 1 else 0
  map_zero' := by simp

private lemma sqInd_apply {n : ℕ} (hn : n ≠ 0) :
    sqInd n = if IsSquare n then (1 : ℂ) else 0 := by
  classical
  change (if n ≠ 0 ∧ IsSquare n then (1 : ℂ) else 0) = _
  simp [hn]

private lemma isSquare_left_of_mul_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) (hmn : IsSquare (m * n)) : IsSquare m := by
  rw [Nat.isSquare_iff_even_factorization] at hmn ⊢
  intro p hp
  have hp_mn := hmn p hp
  rw [Nat.factorization_mul hm hn, add_apply] at hp_mn
  by_cases hpn : p ∣ n
  · have hpm : ¬ p ∣ m := fun hpm ↦ hp.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hpm hpn))
    rw [Nat.factorization_eq_zero_of_not_dvd hpm]; exact Even.zero
  · rwa [Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hp_mn

private lemma isSquare_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  refine ⟨fun h ↦ ⟨isSquare_left_of_mul_coprime hm hn hcop h,
      isSquare_left_of_mul_coprime hn hm hcop.symm (mul_comm m n ▸ h)⟩, fun ⟨hm', hn'⟩ ↦ ?_⟩
  rw [Nat.isSquare_iff_even_factorization] at hm' hn' ⊢
  intro p hp
  rw [Nat.factorization_mul hm hn, add_apply]
  exact (hm' p hp).add (hn' p hp)

private lemma sqInd_isMultiplicative : sqInd.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn hcop ↦ ?_⟩
  · simp [sqInd_apply one_ne_zero]
  · rw [sqInd_apply (mul_ne_zero hm hn), sqInd_apply hm, sqInd_apply hn]
    have hiff := isSquare_mul_of_coprime hm hn hcop
    split_ifs <;> simp_all

private lemma sqInd_prime_pow {p k : ℕ} (hp : p.Prime) :
    sqInd (p ^ k) = if Even k then (1 : ℂ) else 0 := by
  rw [sqInd_apply (pow_ne_zero k hp.ne_zero)]
  have his : IsSquare (p ^ k) ↔ Even k := by
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨p ^ j, by rw [hj, pow_add]⟩⟩
    rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact pow_ne_zero k hp.ne_zero (by simpa using hm)
    have hfac := congrArg (fun x : ℕ ↦ x.factorization p) hm
    rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_mul hm0 hm0,
      add_apply] at hfac
    exact ⟨m.factorization p, by omega⟩
  split_ifs <;> simp_all

private noncomputable def powTwoInd : ArithmeticFunction ℂ where
  toFun n := by classical exact if ∃ k : ℕ, n = 2 ^ k then 1 else 0
  map_zero' := by
    classical
    change (if ∃ k : ℕ, (0 : ℕ) = 2 ^ k then (1 : ℂ) else 0) = 0
    exact ite_eq_right fun ⟨k, hk⟩ ↦ (pow_ne_zero k two_ne_zero) hk.symm

private lemma powTwoInd_apply_two_pow (k : ℕ) : powTwoInd (2 ^ k) = 1 := by
  classical
  change (if ∃ j : ℕ, 2 ^ k = 2 ^ j then (1 : ℂ) else 0) = 1
  exact ite_eq_left ⟨k, rfl⟩

private lemma powTwoInd_apply_of_not_two_pow {n : ℕ} (hn : ¬ ∃ k : ℕ, n = 2 ^ k) :
    powTwoInd n = 0 := by
  classical
  change (if ∃ k : ℕ, n = 2 ^ k then (1 : ℂ) else 0) = 0
  exact ite_eq_right hn

private lemma powTwoInd_isMultiplicative : powTwoInd.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨powTwoInd_apply_two_pow 0, fun {m n} hm hn _ ↦ ?_⟩
  by_cases hmn : ∃ k : ℕ, m * n = 2 ^ k
  · obtain ⟨k, hk⟩ := hmn
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨n, hk.symm⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨m, by rw [mul_comm, hk]⟩
    rw [hk, hi, hj, powTwoInd_apply_two_pow, powTwoInd_apply_two_pow, powTwoInd_apply_two_pow,
      mul_one]
  · rw [powTwoInd_apply_of_not_two_pow hmn]
    by_cases hm2 : ∃ i : ℕ, m = 2 ^ i
    · have hn2 : ¬ ∃ j : ℕ, n = 2 ^ j := by
        rintro ⟨j, rfl⟩; obtain ⟨i, rfl⟩ := hm2; exact hmn ⟨i + j, by ring⟩
      rw [powTwoInd_apply_of_not_two_pow hn2, mul_zero]
    · rw [powTwoInd_apply_of_not_two_pow hm2, zero_mul]

private lemma powTwoInd_prime_pow {p k : ℕ} (hp : p.Prime) :
    powTwoInd (p ^ k) = if p = 2 ∨ k = 0 then (1 : ℂ) else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, ← pow_zero 2, powTwoInd_apply_two_pow 0]; simp
  · rcases eq_or_ne p 2 with rfl | hp2
    · simp [powTwoInd_apply_two_pow k]
    · have hnot : ¬ ∃ j : ℕ, p ^ k = 2 ^ j := by
        rintro ⟨j, hj⟩
        have hdvd : p ∣ 2 ^ j := hj ▸ dvd_pow_self p hk
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
      rw [powTwoInd_apply_of_not_two_pow hnot, ite_eq_right (by tauto)]

private def twoStep : ArithmeticFunction ℂ where
  toFun n := if n = 1 ∨ n = 2 then 1 else 0
  map_zero' := by simp

private lemma twoStep_isMultiplicative : twoStep.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [twoStep], fun {m n} hm hn hcop ↦ ?_⟩
  change (if m * n = 1 ∨ m * n = 2 then (1 : ℂ) else 0) =
    (if m = 1 ∨ m = 2 then 1 else 0) * (if n = 1 ∨ n = 2 then 1 else 0)
  by_cases hm1 : m = 1
  · subst hm1; simp
  by_cases hm2 : m = 2
  · subst hm2
    by_cases hn1 : n = 1
    · subst hn1; simp
    by_cases hn2 : n = 2
    · subst hn2; simp at hcop
    · simp [show 2 * n ≠ 1 by omega, show 2 * n ≠ 2 by omega, hn1, hn2]
  · have hmn1 : m * n ≠ 1 := fun h1 ↦ hm1 (mul_eq_one.mp h1).1
    have hmn2 : m * n ≠ 2 := fun h2 ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp ⟨n, h2.symm⟩ with rfl | rfl <;> contradiction
    simp [hmn1, hmn2, hm1, hm2]

private lemma twoStep_prime_pow {p k : ℕ} (hp : p.Prime) :
    twoStep (p ^ k) = if k = 0 ∨ (p = 2 ∧ k = 1) then (1 : ℂ) else 0 := by
  change (if p ^ k = 1 ∨ p ^ k = 2 then (1 : ℂ) else 0) = _
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rcases eq_or_ne p 2 with rfl | hp2
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp
      · have h2k : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [ite_eq_right (by omega), ite_eq_right (by tauto)]
    · have hpk : 3 ≤ p ^ k := by
        calc 3 ≤ p ^ 1 := by simpa using (by have := hp.two_le; omega : 3 ≤ p)
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hk)
      rw [ite_eq_right (by omega), ite_eq_right (by tauto)]

private lemma sum_twoStep_mul_powTwoInd_two_pow (m : ℕ) :
    (powTwoInd * twoStep) (2 ^ m) = if m = 0 then (1 : ℂ) else 2 := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦ powTwoInd x * twoStep y,
    Nat.sum_divisors_prime_pow Nat.prime_two]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      powTwoInd (2 ^ j) * twoStep (2 ^ m / 2 ^ j) = if m - j ≤ 1 then (1 : ℂ) else 0 := by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.pow_div hjm (by decide), powTwoInd_prime_pow Nat.prime_two,
      twoStep_prime_pow Nat.prime_two, ite_eq_left (Or.inl rfl), one_mul]
    by_cases hle : m - j ≤ 1 <;> [rw [ite_eq_left (by omega), ite_eq_left hle];
      rw [ite_eq_right (by omega), ite_eq_right hle]]
  rw [Finset.sum_congr rfl hterm]
  rcases m with _ | m
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, ite_eq_right (Nat.succ_ne_zero m),
      Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (by rw [Finset.mem_range] at hj; omega)),
      zero_add, ite_eq_left (by omega), ite_eq_left (by omega)]
    norm_num

private lemma sum_sqInd_powTwoInd_twoStep_two_pow :
    ∀ k : ℕ, (sqInd * (powTwoInd * twoStep)) (2 ^ k) = (k + 1 : ℂ) := by
  have hsum_eq (k : ℕ) :
      (sqInd * (powTwoInd * twoStep)) (2 ^ k) =
        ∑ j ∈ Finset.range (k + 1), if Even j then (if j = k then (1 : ℂ) else 2) else 0 := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y ↦ sqInd x * (powTwoInd * twoStep) y,
      Nat.sum_divisors_prime_pow Nat.prime_two]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.pow_div hjk (by decide), sqInd_prime_pow Nat.prime_two,
      sum_twoStep_mul_powTwoInd_two_pow]
    by_cases hev : Even j <;> by_cases hjk_eq : j = k <;> simp [hev, hjk_eq]
    omega
  intro k; rw [hsum_eq]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; norm_num
  | more k ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdiff :
        (∑ j ∈ Finset.range (k + 1), if Even j then (if j = k + 2 then (1 : ℂ) else 2) else 0) -
          (∑ j ∈ Finset.range (k + 1), if Even j then (if j = k then (1 : ℂ) else 2) else 0) =
          if Even k then 1 else 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k (fun j hj hjk ↦ ?_)
        (fun hk ↦ absurd (Finset.self_mem_range_succ k) hk)]
      · by_cases hk : Even k <;> simp [hk]; norm_num
      · have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
        by_cases hj_ev : Even j <;> simp [hj_ev, hjlt.ne, show j ≠ k + 2 by omega]
    have hlhs : ∑ j ∈ Finset.range (k + 1),
        (if Even j then (if j = k + 2 then (1 : ℂ) else 2) else 0) =
        (k + 1 : ℂ) + if Even k then 1 else 0 := by linear_combination ih + hdiff
    rw [hlhs]
    by_cases hk : Even k <;> simp [hk, Nat.even_add_one] <;> ring

private lemma sum_range_neg_one_pow :
    ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j) = if Even k then 1 else 0 := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  | more k ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hev2 : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    by_cases hk : Even k
    · rw [ite_eq_left hk, ite_eq_left (hev2.mpr hk), hk.add_one.neg_one_pow,
        (hev2.mpr hk).neg_one_pow]; ring
    · have hk1 : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
      have hk2 : Odd (k + 2) := Nat.not_even_iff_odd.mp (mt hev2.mp hk)
      rw [ite_eq_right hk, ite_eq_right (mt hev2.mp hk), hk1.neg_one_pow, hk2.neg_one_pow]; ring

private lemma parityBChar_mul_zeta_eq :
    parityBChar * (ζ : ArithmeticFunction ℂ) = sqInd * (powTwoInd * twoStep) := by
  have hL : (parityBChar * (ζ : ArithmeticFunction ℂ)).IsMultiplicative :=
    parityBChar_isMultiplicative.mul isMultiplicative_zeta.natCast
  have hR : (sqInd * (powTwoInd * twoStep)).IsMultiplicative :=
    sqInd_isMultiplicative.mul (powTwoInd_isMultiplicative.mul twoStep_isMultiplicative)
  ext n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    have hlhs : (parityBChar * (ζ : ArithmeticFunction ℂ)) (p ^ k) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (j * p) := by
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal fun x y ↦ parityBChar x * (ζ : ArithmeticFunction ℂ) y,
        Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdiv_ne : p ^ k / p ^ j ≠ 0 := by
        rw [Nat.pow_div hjk hp.pos]; exact pow_ne_zero _ hp.ne_zero
      rw [natCoe_apply, zeta_apply, ite_eq_right hdiv_ne, Nat.cast_one, mul_one,
        parityBChar_apply (pow_ne_zero j hp.ne_zero), sumPrimeFactors_apply_prime_pow hp]
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [sum_sqInd_powTwoInd_twoStep_two_pow, hlhs]
      have hterm : ∀ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (j * 2) = 1 := fun j _ ↦ by
        rw [mul_comm, pow_mul]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; ring
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hlhs_odd : (parityBChar * (ζ : ArithmeticFunction ℂ)) (p ^ k) =
          if Even k then (1 : ℂ) else 0 := by
        rw [hlhs, Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, pow_mul, hp_odd.neg_one_pow],
          sum_range_neg_one_pow]
      have hrhs_odd : (sqInd * (powTwoInd * twoStep)) (p ^ k) =
          if Even k then (1 : ℂ) else 0 := by
        rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal fun x y ↦ sqInd x * (powTwoInd * twoStep) y,
          Nat.sum_divisors_prime_pow hp]
        have hpt (m : ℕ) : (powTwoInd * twoStep) (p ^ m) = if m = 0 then (1 : ℂ) else 0 := by
          rw [ArithmeticFunction.mul_apply,
            Nat.sum_divisorsAntidiagonal fun x y ↦ powTwoInd x * twoStep y,
            Nat.sum_divisors_prime_pow hp]
          rcases m with _ | m
          · rw [Finset.sum_range_one, pow_zero, Nat.div_one, ← Nat.pow_zero p,
              powTwoInd_prime_pow hp, twoStep_prime_pow hp]; simp
          · rw [ite_eq_right (Nat.succ_ne_zero m)]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [Nat.pow_div hjm hp.pos, powTwoInd_prime_pow hp, twoStep_prime_pow hp]
            rcases eq_or_ne j 0 with rfl | hj0 <;> [simp [hp2]; simp [hp2, hj0]]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
            have hjlt : j < k := Finset.mem_range.mp hj
            rw [Nat.pow_div hjlt.le hp.pos, hpt, ite_eq_right (by omega), mul_zero]),
          zero_add, Nat.div_self (pow_pos hp.pos k), ← Nat.pow_zero p, hpt, ite_eq_left rfl,
          mul_one, sqInd_prime_pow hp]
      rw [hlhs_odd, hrhs_odd]
  | coprime a b ha1 hb1 hab iha ihb =>
    rw [hL.map_mul_of_coprime hab, hR.map_mul_of_coprime hab, iha, ihb]

private lemma cpow_natCast_pow_two (m : ℕ) (s : ℂ) :
    ((m ^ 2 : ℕ) : ℂ) ^ s = (m : ℂ) ^ (2 * s) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_zero]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [Complex.zero_cpow hs, Complex.zero_cpow (mul_ne_zero two_ne_zero hs)]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hm_pos 2).ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hm_pos.ne'),
      ← Complex.ofReal_log (pow_pos hm_pos 2).le, ← Complex.ofReal_log hm_pos.le,
      Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact congrArg Complex.exp (by ring)

private lemma LSeriesHasSum_sqInd {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗sqInd s (riemannZeta (2 * s)) := by
  have hzeta : HasSum (LSeries.term ↗ζ (2 * s)) (riemannZeta (2 * s)) :=
    LSeriesHasSum_zeta (by simp; linarith)
  refine ((Nat.pow_left_injective two_ne_zero).hasSum_iff ?_).mp ?_
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnsq : ¬ IsSquare n := fun ⟨m, hm⟩ ↦ hn ⟨m, by simp [hm, sq]⟩
      rw [LSeries.term_of_ne_zero hn0, sqInd_apply hn0, ite_eq_right hnsq, zero_div]
  · refine hzeta.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
      rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm, sqInd_apply hm2,
        ite_eq_left ⟨m, sq m⟩, zeta_apply, ite_eq_right hm, Nat.cast_one,
        cpow_natCast_pow_two m s]

private lemma cpow_two_pow_nat (k : ℕ) (s : ℂ) :
    ((2 ^ k : ℕ) : ℂ) ^ s = ((2 : ℂ) ^ s) ^ k := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log h2pos.le,
    Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_natCast_mul]
  exact congrArg Complex.exp (by ring)

private lemma LSeriesHasSum_powTwoInd {s : ℂ} (hs : 0 < s.re) :
    LSeriesHasSum ↗powTwoInd s ((1 - (2 : ℂ) ^ (-s))⁻¹) := by
  have hnorm : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ((Nat.pow_right_injective (by decide : 2 ≤ 2)).hasSum_iff ?_).mp
    ((hasSum_geometric_of_norm_lt_one hnorm).congr_fun fun k ↦ ?_)
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnot : ¬ ∃ k : ℕ, n = 2 ^ k := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      rw [LSeries.term_of_ne_zero hn0, powTwoInd_apply_of_not_two_pow hnot, zero_div]
  · dsimp only [Function.comp_def]
    rw [LSeries.term_of_ne_zero (pow_ne_zero k two_ne_zero), powTwoInd_apply_two_pow k,
      cpow_two_pow_nat k s, one_div, ← inv_pow, ← Complex.cpow_neg (2 : ℂ) s]

private lemma LSeriesHasSum_twoStep (s : ℂ) :
    LSeriesHasSum ↗twoStep s (1 + (2 : ℂ) ^ (-s)) := by
  have hsupp : ∀ n ∉ ({1, 2} : Finset ℕ), LSeries.term ↗twoStep s n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0]
      change (if n = 1 ∨ n = 2 then (1 : ℂ) else 0) / (n : ℂ) ^ s = 0
      rw [ite_eq_right (by tauto), zero_div]
  have hsum : HasSum (LSeries.term ↗twoStep s)
      (∑ n ∈ ({1, 2} : Finset ℕ), LSeries.term ↗twoStep s n) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have hval : (∑ n ∈ ({1, 2} : Finset ℕ), LSeries.term ↗twoStep s n) = 1 + (2 : ℂ) ^ (-s) := by
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), LSeries.term_of_ne_zero one_ne_zero,
      LSeries.term_of_ne_zero two_ne_zero]
    change (if (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 then (1 : ℂ) else 0) / ((1 : ℕ) : ℂ) ^ s +
        (if (2 : ℕ) = 1 ∨ (2 : ℕ) = 2 then (1 : ℂ) else 0) / ((2 : ℕ) : ℂ) ^ s = _
    simp [Complex.cpow_neg]
  rwa [hval] at hsum

private lemma two_cpow_sub_one_ne_zero {s : ℂ} (hs : 0 < s.re) : (2 : ℂ) ^ s - 1 ≠ 0 := by
  have h2norm : 1 < ‖(2 : ℂ) ^ s‖ := by
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.one_lt_rpow (by norm_num) hs
  intro h; have h1 : (2 : ℂ) ^ s = 1 := sub_eq_zero.mp h; rw [h1, norm_one] at h2norm; linarith

private lemma LSeriesHasSum_parityBChar {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗parityBChar s
      (((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s)) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hL : LSeriesSummable ↗parityBChar s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ norm_parityBChar_le_one n) hs
  have hLHS : LSeriesHasSum ↗(parityBChar * (ζ : ArithmeticFunction ℂ)) s
      (LSeries ↗parityBChar s * riemannZeta s) :=
    LSeriesHasSum_mul hL.LSeriesHasSum (LSeriesHasSum_zeta hs)
  have hRHS : LSeriesHasSum ↗(sqInd * (powTwoInd * twoStep)) s
      (riemannZeta (2 * s) * ((1 - (2 : ℂ) ^ (-s))⁻¹ * (1 + (2 : ℂ) ^ (-s)))) :=
    LSeriesHasSum_mul (LSeriesHasSum_sqInd hs)
      (LSeriesHasSum_mul (LSeriesHasSum_powTwoInd hs0) (LSeriesHasSum_twoStep s))
  rw [← parityBChar_mul_zeta_eq] at hRHS
  have heq : LSeries ↗parityBChar s * riemannZeta s =
      riemannZeta (2 * s) * ((1 - (2 : ℂ) ^ (-s))⁻¹ * (1 + (2 : ℂ) ^ (-s))) :=
    hLHS.unique hRHS
  have h2s_ne : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hratio : (1 - (2 : ℂ) ^ (-s))⁻¹ * (1 + (2 : ℂ) ^ (-s)) =
      ((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) := by
    rw [Complex.cpow_neg]; field_simp [h2s_ne, two_cpow_sub_one_ne_zero hs0]
  have hval : LSeries ↗parityBChar s =
      ((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s) := by
    rw [hratio] at heq
    rw [← mul_div_cancel_right₀ (LSeries ↗parityBChar s) (riemannZeta_ne_zero_of_one_lt_re hs),
      heq]; ring
  rw [← hval]; exact hL.LSeriesHasSum

private noncomputable def parityZetaFn (s : ℂ) : ℂ :=
  ((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * riemannZeta (2 * s) * (s - 1) * (riemannZeta₁ s)⁻¹

private lemma LSeries_parityBChar_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗parityBChar s = parityZetaFn s := by
  have hs1 : s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [Complex.one_re] at hre; linarith
  have hL := (LSeriesHasSum_parityBChar hs).LSeries_eq
  rw [hL, parityZetaFn, div_eq_mul_inv (riemannZeta (2 * s)),
    inv_riemannZeta_eq_sub_mul_of_ne_one hs1]
  ring

private lemma analyticAt_const_two_cpow (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) s := by
  have heq : (fun z : ℂ ↦ (2 : ℂ) ^ z) = fun z : ℂ ↦ Complex.exp (Complex.log 2 * z) := by
    funext z; exact Complex.cpow_def_of_ne_zero (by norm_num) z
  rw [heq]
  exact (analyticAt_const.mul analyticAt_id).cexp

private lemma riemannZeta₁_ne_zero_of_re_eq_one {s : ℂ} (hs : s.re = 1) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  · have hmul := riemannZeta_eq_inv_sub_mul hs1
    intro h0
    rw [h0, mul_zero] at hmul
    exact riemannZeta_ne_zero_of_one_le_re hs.ge hmul

end ParityDirichletSeries

/-! ### 2. Unconditional Alladi–Erdős Parity Bound -/

section ParityBound

private lemma norm_inv_le_two_div_one_add_abs {z : ℂ} (hz : 3 / 4 ≤ z.re) :
    ‖z‖⁻¹ ≤ 2 / (1 + |z.im|) := by
  have hz_pos : 0 < ‖z‖ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4)
      (hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  have hsq : (1 + |z.im|) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hre2 : (3 / 4 : ℝ) ^ 2 ≤ z.re ^ 2 := by nlinarith
    nlinarith [sq_nonneg (|z.im| - 1 / 3), sq_abs z.im]
  have hle : 1 + |z.im| ≤ 2 * ‖z‖ := by
    by_contra hlt; push Not at hlt; nlinarith [abs_nonneg z.im]
  rw [inv_eq_one_div, div_le_div_iff₀ hz_pos (by positivity)]
  linarith

private lemma two_cpow_ratio_bound {s : ℂ} (hlo : 3 / 4 ≤ s.re) (hhi : s.re ≤ 2) :
    (2 : ℂ) ^ s - 1 ≠ 0 ∧ ‖((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1)‖ ≤ 10 := by
  have hnorm : ‖(2 : ℂ) ^ s‖ = (2 : ℝ) ^ s.re := by
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have h2_34 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
    have hpow4 : (3 / 2 : ℝ) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
  have hge32 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ s.re :=
    h2_34.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hlo)
  have hle4 : (2 : ℝ) ^ s.re ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hhi).trans_eq (by norm_num)
  have hden_ge : (1 / 2 : ℝ) ≤ ‖(2 : ℂ) ^ s - 1‖ := by
    have htri := norm_sub_norm_le ((2 : ℂ) ^ s) 1
    rw [norm_one, hnorm] at htri
    linarith
  have hne : (2 : ℂ) ^ s - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnum_le : ‖(2 : ℂ) ^ s + 1‖ ≤ 5 :=
    (norm_add_le ((2 : ℂ) ^ s) 1).trans (by rw [norm_one, hnorm]; linarith)
  have hinv_le : ‖(2 : ℂ) ^ s - 1‖⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num) hden_ge).trans_eq (by norm_num)
  refine ⟨hne, ?_⟩
  rw [norm_div, div_eq_mul_inv]
  exact (mul_le_mul hnum_le hinv_le (inv_nonneg.mpr (norm_nonneg _))
    (by positivity)).trans_eq (by norm_num)

private lemma parityZetaFn_rect_prop
    {c₀ C₀ C_ζ c_z u r T c : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hC_ζ : 0 < C_ζ)
    (hc_z_pos : 0 < c_z) (hsqrt_u_pos : 0 < Real.sqrt u)
    (hr4 : r ≤ 1 / 4) (hc2 : c ≤ 2) (h1rc : 1 - r ≤ c) (hT_nn : -T ≤ T)
    (hr_eq : r = c_z / Real.sqrt u)
    (hcz2 : 2 * c_z ^ 2 ≤ c₀)
    (hlogT4 : Real.log (T + 4) + 2 ≤ 2 * c_z * Real.sqrt u)
    (h2cu : 2 * c_z * Real.sqrt u ≤ u)
    (hζ_inv : ∀ z : ℂ, 1 - c₀ / (Real.log (|z.im| + 4) + 2) ≤ z.re → z.re ≤ 2 →
      riemannZeta₁ z ≠ 0 ∧
        ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ ≤ C₀ * (Real.log (|z.im| + 4) + 2))
    (hζ_bd : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖riemannZeta s‖ ≤ C_ζ)
    (y : ℝ) (hy_pos : 0 < y) :
    let rect : Set ℂ := Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T
    (∀ s ∈ rect, 3 / 4 ≤ s.re ∧ 1 - r ≤ s.re ∧ s.re ≤ 2 ∧ riemannZeta₁ s ≠ 0 ∧
        (2 : ℂ) ^ s - 1 ≠ 0 ∧ ‖parityZetaFn s‖ ≤ 10 * C_ζ * C₀ * u) ∧
      DifferentiableOn ℂ (fun s ↦ parityZetaFn s * ((y : ℂ) ^ s / s)) rect := by
  intro rect
  have hrect_zf : ∀ s ∈ rect,
      3 / 4 ≤ s.re ∧ 1 - r ≤ s.re ∧ s.re ≤ 2 ∧ riemannZeta₁ s ≠ 0 ∧
        (2 : ℂ) ^ s - 1 ≠ 0 ∧ ‖parityZetaFn s‖ ≤ 10 * C_ζ * C₀ * u := by
    intro s hs
    have hsre : s.re ∈ Set.Icc (1 - r) c := by
      have h1 := hs.1; rwa [Set.uIcc_of_le h1rc] at h1
    have hsim : |s.im| ≤ T := by
      have h2 := hs.2; rw [Set.uIcc_of_le hT_nn] at h2; exact abs_le.mpr h2
    have hlg_le : Real.log (|s.im| + 4) + 2 ≤ 2 * c_z * Real.sqrt u := by
      linarith [Real.log_le_log (by linarith [abs_nonneg s.im])
        (by linarith : |s.im| + 4 ≤ T + 4)]
    have hr_le : r ≤ c₀ / (Real.log (|s.im| + 4) + 2) := by
      have hlg_pos : 0 < Real.log (|s.im| + 4) + 2 := by
        linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ |s.im| + 4)]
      have hsq : c_z * (2 * c_z) = 2 * c_z ^ 2 := by ring
      have hc_div : c_z ≤ c₀ / (2 * c_z) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith only [hcz2, hsq])
      calc r = c_z / Real.sqrt u := hr_eq
        _ ≤ (c₀ / (2 * c_z)) / Real.sqrt u := div_le_div_of_nonneg_right hc_div hsqrt_u_pos.le
        _ = c₀ / (2 * c_z * Real.sqrt u) := by ring
        _ ≤ c₀ / (Real.log (|s.im| + 4) + 2) := div_le_div_of_nonneg_left hc₀.le hlg_pos hlg_le
    have hs34 : 3 / 4 ≤ s.re := by linarith [hsre.1]
    have hs2 : s.re ≤ 2 := by linarith [hsre.2]
    obtain ⟨hne1, hbd1⟩ := hζ_inv s (by linarith [hsre.1]) hs2
    obtain ⟨h2ne, h2bd⟩ := two_cpow_ratio_bound hs34 hs2
    have h2s_re : 3 / 2 ≤ (2 * s).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    have hζ2_bd : ‖riemannZeta (2 * s)‖ ≤ C_ζ := hζ_bd (2 * s) h2s_re
    have hbd1' : ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C₀ * u :=
      hbd1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀.le)
    have hP_bd : ‖parityZetaFn s‖ ≤ 10 * C_ζ * C₀ * u := by
      have hassoc : parityZetaFn s =
          (((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1)) * riemannZeta (2 * s) *
            ((s - 1) * (riemannZeta₁ s)⁻¹) := by
        simp only [parityZetaFn]; ring
      rw [hassoc, norm_mul, norm_mul]
      calc ‖((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1)‖ * ‖riemannZeta (2 * s)‖ *
            ‖(s - 1) * (riemannZeta₁ s)⁻¹‖
          ≤ (10 * C_ζ) * (C₀ * u) :=
            mul_le_mul (mul_le_mul h2bd hζ2_bd (norm_nonneg _) (by positivity))
              hbd1' (norm_nonneg _) (by positivity)
        _ = 10 * C_ζ * C₀ * u := by ring
    exact ⟨hs34, hsre.1, hs2, hne1, h2ne, hP_bd⟩
  refine ⟨hrect_zf, fun s hs ↦ ?_⟩
  obtain ⟨hs34, _, _, hne1, h2ne, _⟩ := hrect_zf s hs
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs34; linarith
  have h2s_ne1 : 2 * s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.one_re] at hre
    linarith
  have hyc0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z + 1) s :=
    (analyticAt_const_two_cpow s).differentiableAt.add_const 1
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z - 1) s :=
    (analyticAt_const_two_cpow s).differentiableAt.sub_const 1
  have hzeta2 : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z)) s :=
    (differentiableAt_riemannZeta h2s_ne1).comp s (differentiableAt_id.const_mul 2)
  have hP_diff : DifferentiableAt ℂ parityZetaFn s :=
    ((((hnum.div hden h2ne).mul hzeta2).mul (differentiableAt_id.sub_const 1)).mul
      (differentiable_riemannZeta₁.differentiableAt.inv hne1))
  exact (hP_diff.mul ((differentiableAt_id.const_cpow (Or.inl hyc0)).div
    differentiableAt_id hs0)).differentiableWithinAt

private lemma abs_sum_parity_le_of_large
    {c₀ C₀ C_ζ C_p K_abs c_z : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hC_ζ : 0 < C_ζ) (hC_p : 0 < C_p) (hK_abs : 0 < K_abs)
    (hc_z_pos : 0 < c_z) (hc_z_le20 : c_z ≤ 1 / 20) (hc_z_c₀ : c_z ≤ c₀ / 4)
    (hζ_inv : ∀ z : ℂ, 1 - c₀ / (Real.log (|z.im| + 4) + 2) ≤ z.re → z.re ≤ 2 →
      riemannZeta₁ z ≠ 0 ∧
        ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ ≤ C₀ * (Real.log (|z.im| + 4) + 2))
    (hζ_bd : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖riemannZeta s‖ ≤ C_ζ)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ),
      3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T,
            LSeries f ((c : ℂ) + t * Complex.I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Finset.Icc 1 N, f n‖ ≤ C_p * y * Real.log y / T)
    (hK : ∀ x : ℝ, 3 ≤ x →
      (Real.log x) ^ (2 : ℝ) * Real.exp (-(c_z / 2) * Real.sqrt (Real.log x)) ≤ K_abs)
    {x : ℝ} (hx : 2 ≤ x)
    (hu_8 : 8 < Real.log x)
    (hu_T : 2 * ((Real.log 4 / c_z) ^ 2 + 1) < Real.log x)
    (hu_log2 : 2 * (((Real.log 2 + 2) / c_z) ^ 2 + 1) < Real.log x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n| ≤
      2 * (C_p + 8 * (10 * C_ζ * C₀)) * K_abs * x *
        Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) := by
  have hx_gt3 : 3 < x := by
    have h2e : (2 : ℝ) ^ (8 : ℕ) ≤ Real.exp 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.exp_one_gt_d9]) 8
    have hre8 : Real.exp 8 < x := by
      simpa [Real.log_exp] using (Real.exp_lt_exp.mpr hu_8).trans_eq (Real.exp_log (by linarith))
    linarith [show (3 : ℝ) < 2 ^ 8 by norm_num]
  let N : ℕ := ⌊x⌋₊
  have hN3_nat : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
  set y : ℝ := (N : ℝ) + 1 / 2
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3_nat
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hx_le_2y : x ≤ 2 * y := by
    have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    dsimp only [y]; linarith
  have hy_le_2x : y ≤ 2 * x := by
    have : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp only [y]; linarith
  set u : ℝ := Real.log y
  have hlogx_le_2u : Real.log x ≤ 2 * u := by
    have h1 := Real.log_le_log (by linarith) hx_le_2y
    rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
    have h2 : Real.log 2 ≤ u := Real.log_le_log zero_lt_two (by linarith)
    linarith
  have hu4 : 4 ≤ u := by linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := hsqrt4 ▸ Real.sqrt_le_sqrt hu4
  have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
  have hsqrt_u_le : Real.sqrt u ≤ u := by
    simpa [Real.sqrt_sq (by linarith : 0 ≤ u)] using Real.sqrt_le_sqrt (by nlinarith : u ≤ u ^ 2)
  have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
    have h2 := Real.sqrt_le_sqrt (by linarith : Real.log x / 4 ≤ u)
    rwa [Real.sqrt_div (by linarith), hsqrt4] at h2
  set r : ℝ := c_z / Real.sqrt u
  set T : ℝ := Real.exp (c_z * Real.sqrt u)
  set c : ℝ := 1 + 1 / u
  have hr_pos : 0 < r := by positivity
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hc2 : c ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one (by linarith : 0 < u)).mpr (by linarith)
    dsimp only [c]; linarith
  have hr4 : r ≤ 1 / 4 := (div_le_self hc_z_pos.le (by linarith)).trans (by linarith)
  have hT4 : 4 ≤ T := by
    have huT : (Real.log 4 / c_z) ^ 2 ≤ u := by linarith
    have hsq : Real.log 4 / c_z ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg (by norm_num)) hc_z_pos.le)]
      exact Real.sqrt_le_sqrt huT
    have hlog4 : Real.log 4 ≤ c_z * Real.sqrt u := by rwa [div_le_iff₀ hc_z_pos, mul_comm] at hsq
    exact (Real.exp_log (by norm_num)).symm.le.trans (Real.exp_le_exp.mpr hlog4)
  have hlogT4 : Real.log (T + 4) + 2 ≤ 2 * c_z * Real.sqrt u := by
    have hu2 : ((Real.log 2 + 2) / c_z) ^ 2 ≤ u := by linarith
    have hsq : (Real.log 2 + 2) / c_z ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (div_nonneg (by linarith [Real.log_nonneg one_le_two]) hc_z_pos.le)]
      exact Real.sqrt_le_sqrt hu2
    have hlog2 : Real.log 2 + 2 ≤ c_z * Real.sqrt u := by
      rwa [div_le_iff₀ hc_z_pos, mul_comm] at hsq
    have h1 := Real.log_le_log (by linarith : 0 < T + 4) (by linarith : T + 4 ≤ 2 * T)
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hlog1T_le : Real.log (1 + T) ≤ u := by
    have h1 := Real.log_le_log (by linarith : 0 < 1 + T) (by linarith : 1 + T ≤ T + 4)
    nlinarith
  have hper := hperron N T ↗parityBChar hN3_nat (by linarith) norm_parityBChar_le_one
  dsimp only at hper
  set C_eff : ℝ := 10 * C_ζ * C₀
  have hC_eff : 0 < C_eff := by positivity
  set H : ℂ → ℂ := fun s ↦ parityZetaFn s * ((y : ℂ) ^ s / s)
  set rect : Set ℂ := Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T
  have hcz2 : 2 * c_z ^ 2 ≤ c₀ := by nlinarith
  have h2cu : 2 * c_z * Real.sqrt u ≤ u := by nlinarith
  obtain ⟨hrect_zf, hH_diff⟩ := parityZetaFn_rect_prop hc₀ hC₀ hC_ζ hc_z_pos hsqrt_u_pos hr4 hc2
    (by linarith) (by linarith) rfl hcz2 hlogT4 h2cu hζ_inv hζ_bd y hy_pos
  have hyc_le : y ^ c ≤ 3 * y := by
    dsimp only [c]
    rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel (by linarith : Real.log y ≠ 0)]
    nlinarith [Real.exp_one_lt_d9]
  have hy_mr : y ^ (1 - r) = y * Real.exp (-c_z * Real.sqrt u) := by
    rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos]
    congr 2
    have hmul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
    dsimp only [r, u]
    rw [mul_neg, neg_mul, neg_inj]
    calc Real.log y * (c_z / Real.sqrt (Real.log y))
        = (c_z / Real.sqrt (Real.log y)) * (Real.sqrt u * Real.sqrt u) := by rw [hmul]; ring
      _ = c_z * Real.sqrt (Real.log y) := by dsimp only [u]; field_simp
  set M_v : ℝ := 2 * C_eff * u * y * Real.exp (-c_z * Real.sqrt u)
  set M_h : ℝ := 3 * C_eff * u * y * Real.exp (-c_z * Real.sqrt u)
  have hhoriz : ∀ (s_im : ℝ), |s_im| = T → ∀ σ ∈ Set.Icc (1 - r) c,
      ‖H ((σ : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ M_h := fun s_im hsim σ hσ ↦ by
    let z : ℂ := (σ : ℂ) + (s_im : ℂ) * Complex.I
    have hz_mem : z ∈ rect :=
      ⟨by simpa [z, rect, Set.uIcc_of_le (by linarith : 1 - r ≤ c)] using hσ,
       by simpa [z, rect, Set.uIcc_of_le (by linarith : -T ≤ T)] using abs_le.mp hsim.le⟩
    obtain ⟨_, _, _, _, _, hF⟩ := hrect_zf z hz_mem
    have hcpow : ‖(y : ℂ) ^ z‖ ≤ 3 * y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show z.re = σ by simp [z]]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2).trans hyc_le
    have hinv : ‖z‖⁻¹ ≤ Real.exp (-c_z * Real.sqrt u) := by
      have h1 : T ≤ ‖z‖ := by simpa [z, hsim] using Complex.abs_im_le_norm z
      rw [show (-c_z * Real.sqrt u) = -(c_z * Real.sqrt u) by ring, Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    calc ‖H z‖ = ‖parityZetaFn z‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) := by
          simp only [H, div_eq_mul_inv, norm_mul, norm_inv]
      _ ≤ (C_eff * u) * ((3 * y) * Real.exp (-c_z * Real.sqrt u)) :=
          mul_le_mul hF (mul_le_mul hcpow hinv (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = M_h := by dsimp only [M_h]; ring
  have hshift :=
    MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_one
      (H := H) (G := H) (R := 0) hr_pos hc1 (by linarith : 0 < T) hH_diff
      (fun _ _ _ ↦ by simp)
      (fun t ht ↦ by
        let z : ℂ := ((1 - r : ℝ) : ℂ) + (t : ℂ) * Complex.I
        have hz_mem : z ∈ rect := ⟨by simp [z],
          by simpa [z, rect, Set.uIcc_of_le (by linarith : -T ≤ T)] using ht⟩
        obtain ⟨_, _, _, _, _, hF⟩ := hrect_zf z hz_mem
        have hz_re : z.re = 1 - r := by simp [z]
        have hcpow : ‖(y : ℂ) ^ z‖ = y * Real.exp (-c_z * Real.sqrt u) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hz_re, hy_mr]
        have hinv : ‖z‖⁻¹ ≤ 2 / (1 + |t|) := by
          have h0 := norm_inv_le_two_div_one_add_abs (z := z) (by rw [hz_re]; linarith)
          simpa only [z, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] using h0
        calc ‖H z‖ = ‖parityZetaFn z‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) := by
              simp only [H, div_eq_mul_inv, norm_mul, norm_inv]
          _ ≤ (C_eff * u) * ((y * Real.exp (-c_z * Real.sqrt u)) * (2 / (1 + |t|))) := by
              refine mul_le_mul hF ?_ (by positivity) (by positivity)
              rw [hcpow]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = M_v / (1 + |t|) := by dsimp only [M_v]; ring)
      (hhoriz T (abs_of_pos (by linarith)))
      (hhoriz (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
  have hint_eq :
      (∫ t in (-T)..T,
          LSeries ↗parityBChar ((c : ℂ) + t * Complex.I) * TauCeti.perronIntegrand y c t) =
        ∫ t in (-T)..T, H ((c : ℂ) + t * Complex.I) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hs_gt1 : 1 < ((c : ℂ) + t * Complex.I).re := by simp [hc1]
    rw [LSeries_parityBChar_eq hs_gt1, TauCeti.perronIntegrand_def]
  rw [hint_eq] at hper
  rw [sub_zero] at hshift
  have hsum_norm : ‖∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ)‖ ≤
      (C_p + 8 * C_eff) * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) := by
    have htri : ‖∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ)‖ ≤
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * Complex.I))‖ +
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * Complex.I)) -
            ∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ)‖ := by
      have h1 := norm_sub_le
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * Complex.I)))
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * Complex.I)) -
          ∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ))
      have heq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * Complex.I)) -
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * Complex.I)) -
            ∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ)) =
          ∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ) := by abel
      rwa [heq] at h1
    have hpi1 : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have hu1 : 1 ≤ u := by linarith only [hu4]
    have huu2 : u ≤ u ^ 2 := by
      conv_lhs => rw [← mul_one u]
      rw [sq]; exact mul_le_mul_of_nonneg_left hu1 (zero_le_one.trans hu1)
    have h1_le : M_v * Real.log (1 + T) / Real.pi ≤
        2 * C_eff * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog1T_le (by positivity))
        one_pos hpi1).trans_eq (by dsimp only [M_v]; ring)
    have h2_le : M_h * (c - (1 - r)) / Real.pi ≤
        6 * C_eff * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) :=
      ((div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith only [hc2, hr4] : c - (1 - r) ≤ 2)
          (by positivity)) one_pos hpi1).trans_eq (by dsimp only [M_h]; ring)).trans
          (by gcongr : 6 * C_eff * y * u * Real.exp (-c_z * Real.sqrt u) ≤ _)
    have hper_le : C_p * y * Real.log y / T ≤
        C_p * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) := by
      rw [div_eq_mul_inv, show (-c_z * Real.sqrt u) = -(c_z * Real.sqrt u) by ring,
        Real.exp_neg]
      change C_p * y * u * T⁻¹ ≤ C_p * y * u ^ 2 * T⁻¹; gcongr
    exact htri.trans ((add_le_add (hshift.trans (add_le_add h1_le h2_le))
      (hper.trans hper_le)).trans_eq (by ring))
  have hS_eq : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n| =
      ‖∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ)‖ := by
    have hcast : ∑ n ∈ Finset.Icc 1 N, (parityBChar n : ℂ) =
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [parityBChar_apply (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hK_bd : u ^ 2 * Real.exp (-(c_z / 2) * Real.sqrt u) ≤ K_abs := by
    simpa only [Real.rpow_two, u] using hK y hy3
  have hexp_split : Real.exp (-c_z * Real.sqrt u) =
      Real.exp (-(c_z / 2) * Real.sqrt u) * Real.exp (-(c_z / 2) * Real.sqrt u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_x := Real.exp_le_exp.mpr
    (by nlinarith only [hc_z_pos, hsqrt_rel] :
      -(c_z / 2) * Real.sqrt u ≤ -(c_z / 4) * Real.sqrt (Real.log x))
  rw [hS_eq]
  have h1 := (hsum_norm.trans_eq (by rw [hexp_split]; ring)).trans
    (by gcongr : (C_p + 8 * C_eff) * y * (u ^ 2 * Real.exp (-(c_z / 2) * Real.sqrt u)) *
      Real.exp (-(c_z / 2) * Real.sqrt u) ≤
      (C_p + 8 * C_eff) * (2 * x) * K_abs * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)))
  exact h1.trans_eq (by dsimp only [C_eff]; ring)

/-- **Alladi–Erdős prime-divisor parity bound** (Alladi and Erdős, *Pacific J. Math.* 71 (1977),
no. 2, Theorem 3.1, p. 285): there exist constants $c > 0$ and $C > 0$ such that for all
$x \ge 2$,
$$\left\lvert \sum_{1 \le n \le x} (-1)^{B(n)} \right\rvert \le C x \exp(-c \sqrt{\log x}).$$ -/
theorem alladi_erdos_sum_neg_one_pow_sumPrimeFactors :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hζ_inv⟩ := exists_inv_riemannZeta_zeroFree_bound
  let C_ζ : ℝ := 3
  have hC_ζ : 0 < C_ζ := by norm_num
  have hζ_bd : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖riemannZeta s‖ ≤ C_ζ := fun s hs ↦
    (RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith)).trans (by
      have h1 : 1 / (s.re - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      dsimp only [C_ζ]; linarith)
  obtain ⟨C_p, hC_p, hperron⟩ := exists_perron_bounded_error_log
  let c_z : ℝ := min (c₀ / 4) (1 / 20)
  have hc_z_pos : 0 < c_z := lt_min (by positivity) (by norm_num)
  have hc_z_le20 : c_z ≤ 1 / 20 := min_le_right _ _
  have hc_z_c₀ : c_z ≤ c₀ / 4 := min_le_left _ _
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 4 / c_z) ^ 2 + 1))
    (2 * (((Real.log 2 + 2) / c_z) ^ 2 + 1)))
  obtain ⟨K_abs, hK_abs, hK⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (c_z / 2) 2 (by positivity)
  let C_big : ℝ := 2 * (C_p + 8 * (10 * C_ζ * C₀)) * K_abs
  let C_small : ℝ := Real.exp (c_z / 4 * Real.sqrt u₀)
  refine ⟨c_z / 4, max C_big C_small, by positivity, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsmall : Real.log x ≤ u₀
  · have hsum_le : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n| ≤ x := by
      calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n|
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(-1 : ℝ) ^ sumPrimeFactors n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (⌊x⌋₊ : ℝ) := by
            have h1 : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, |(-1 : ℝ) ^ sumPrimeFactors n| = 1 :=
              fun n _ ↦ by simp
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            simp
        _ ≤ x := Nat.floor_le (by linarith)
    have hexp_ge : 1 ≤ C_small * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) := by
      dsimp only [C_small]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n|
        ≤ x := hsum_le
      _ ≤ x * (C_small * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by linarith) hexp_ge
      _ = C_small * (x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x))) := by ring
      _ ≤ max C_big C_small * x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) := by
          have := mul_le_mul_of_nonneg_right (le_max_right C_big C_small)
            (show 0 ≤ x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) by positivity)
          linarith
  · push Not at hsmall
    have hu_8 : 8 < Real.log x := lt_of_le_of_lt (le_max_left _ _) hsmall
    have hu_T : 2 * ((Real.log 4 / c_z) ^ 2 + 1) < Real.log x :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hsmall
    have hu_log2 : 2 * (((Real.log 2 + 2) / c_z) ^ 2 + 1) < Real.log x :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hsmall
    have hbig := abs_sum_parity_le_of_large hc₀ hC₀ hC_ζ hC_p hK_abs hc_z_pos hc_z_le20 hc_z_c₀
      hζ_inv hζ_bd hperron hK hx hu_8 hu_T hu_log2
    have hle_big : C_big * x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) ≤
        max C_big C_small * x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) := by
      gcongr; exact le_max_left C_big C_small
    exact hbig.trans hle_big

end ParityBound

/-! ### 3. Corollaries of the Parity Bound -/

section ParityCorollaries

/-- The mean value of $(-1)^{B(n)}$ over $1 \le n \le x$ converges to $0$ as $x \to \infty$. -/
theorem tendsto_sum_neg_one_pow_sumPrimeFactors_div :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n) / x)
      Filter.atTop (nhds 0) := by
  obtain ⟨c₀, C, hc₀, _, hbound⟩ := alladi_erdos_sum_neg_one_pow_sumPrimeFactors
  have hlog : Tendsto (fun x : ℝ ↦ -(c₀ * Real.sqrt (Real.log x))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc₀)
  have hexp : Tendsto (fun x : ℝ ↦ C * Real.exp (-c₀ * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_atBot.comp hlog).const_mul C
    simpa only [Function.comp_def, ← neg_mul, mul_zero] using h0
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n|
      ≤ C * x * Real.exp (-c₀ * Real.sqrt (Real.log x)) := hbound x hx
    _ = C * Real.exp (-c₀ * Real.sqrt (Real.log x)) * x := by ring

private lemma tendsto_natFloor_div_self :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ ↦ (1 : ℝ) - 1 / x) atTop (𝓝 1) := by
    simpa only [sub_zero, id_eq] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [show (1 : ℝ) - 1 / x = (x - 1) / x by field_simp]
    exact (div_le_div_iff_of_pos_right hx0).mpr (by linarith [Nat.lt_floor_add_one x])
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)

private lemma zmod_two_natCast_eq_one_iff {m : ℕ} : (m : ZMod 2) = 1 ↔ Odd m := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ by omega⟩
    have h0 : ((t + t : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff (t + t) 2).mpr ⟨t, (two_mul t).symm⟩
    exact absurd (h0.symm.trans h) zero_ne_one
  · refine ⟨fun _ ↦ ⟨t, rfl⟩, fun _ ↦ ?_⟩
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

private lemma card_filter_sumPrimeFactors_zmod_two (x : ℝ) (r : ZMod 2) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ (sumPrimeFactors n : ZMod 2) = r)).card : ℝ) =
      ((⌊x⌋₊ : ℝ) + (if r = 0 then 1 else -1) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n) / 2 := by
  have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ (sumPrimeFactors n : ZMod 2) = r)).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (1 + (if r = 0 then (1 : ℝ) else -1) * (-1 : ℝ) ^ sumPrimeFactors n) / 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hcases r with rfl | rfl
    · have hiff : (sumPrimeFactors n : ZMod 2) = 0 ↔ Even (sumPrimeFactors n) :=
        (ZMod.natCast_eq_zero_iff (sumPrimeFactors n) 2).trans even_iff_two_dvd.symm
      rcases Nat.even_or_odd (sumPrimeFactors n) with hev | hod
      · rw [ite_eq_left (hiff.mpr hev), hev.neg_one_pow]; norm_num
      · rw [ite_eq_right (mt hiff.mp (Nat.not_even_iff_odd.mpr hod)), hod.neg_one_pow]; norm_num
    · have hiff : (sumPrimeFactors n : ZMod 2) = 1 ↔ Odd (sumPrimeFactors n) :=
        zmod_two_natCast_eq_one_iff
      rcases Nat.even_or_odd (sumPrimeFactors n) with hev | hod
      · rw [ite_eq_right (mt hiff.mp (Nat.not_odd_iff_even.mpr hev)), hev.neg_one_pow]; norm_num
      · rw [ite_eq_left (hiff.mpr hod), hod.neg_one_pow]; norm_num
  rw [hcard, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, show ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) = (⌊x⌋₊ : ℝ) by simp [Nat.card_Icc]]

/-- Asymptotic equidistribution of $B(n) \bmod 2$: each residue $r \in \mathbb{Z}/2\mathbb{Z}$
has natural density $1/2$. -/
theorem tendsto_card_sumPrimeFactors_mod_two_div :
    ∀ r : ZMod 2,
      Filter.Tendsto
        (fun x : ℝ ↦
          (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ (sumPrimeFactors n : ZMod 2) = r)).card : ℝ) / x)
        Filter.atTop (nhds (1 / 2)) := by
  intro r
  let s : ℝ := if r = 0 then 1 else -1
  have hlim : Tendsto
      (fun x : ℝ ↦
        ((⌊x⌋₊ : ℝ) / x +
          s * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ sumPrimeFactors n) / x)) / 2)
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_natFloor_div_self.add
      (tendsto_sum_neg_one_pow_sumPrimeFactors_div.const_mul s)).div_const 2
  refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [card_filter_sumPrimeFactors_zmod_two x r]
  dsimp only [s]
  ring

private lemma neg_one_zpow_sumPrimeFactors_add_even_prime {a : ℤ} (ha : Even a) (n : ℕ) :
    (-1 : ℝ) ^ ((sumPrimeFactors n : ℤ) + if n.Prime then a else 0) =
      (-1 : ℝ) ^ sumPrimeFactors n := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
  have hev : Even (if n.Prime then a else 0) := by split_ifs <;> [exact ha; exact Even.zero]
  rw [hev.neg_one_zpow, mul_one]

/-- Adding an even shift $a \in 2\mathbb{Z}$ to $B(p)$ at primes $p$ preserves the
Alladi–Erdős parity sum and hence its $O(x \exp(-c_0 \sqrt{\log x}))$ upper bound. -/
theorem exists_abs_sum_neg_one_pow_add_even_prime_le {a : ℤ} (ha : Even a) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (-1 : ℝ) ^ ((sumPrimeFactors n : ℤ) + if n.Prime then a else 0)| ≤
          C * x * Real.exp (-c₀ * Real.sqrt (Real.log x)) := by
  simpa only [neg_one_zpow_sumPrimeFactors_add_even_prime ha] using
    alladi_erdos_sum_neg_one_pow_sumPrimeFactors

end ParityCorollaries

/-! ### 4. Unconditional Ordered Convergence at `s = 1` -/

section UnconditionalBoundaryConvergence

/-- Unconditional ordered boundary convergence of the complex Dirichlet series
$\sum_{n=1}^N (-1)^{B(n)} / n \to 0$ at $s = 1$. -/
theorem tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div_complex :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ sumPrimeFactors n / (n : ℂ))
      Filter.atTop (nhds 0) := by
  have hF1 : parityZetaFn 1 = 0 := by simp [parityZetaFn]
  have hF : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ parityZetaFn s := by
    intro s hs
    have h2s_ne1 : 2 * s ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.one_re, hs] at hre
      norm_num at hre
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z + 1) s :=
      (analyticAt_const_two_cpow s).add analyticAt_const
    have hden : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z - 1) s :=
      (analyticAt_const_two_cpow s).sub analyticAt_const
    have hzeta2 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z)) s :=
      (analyticOn_riemannZeta (2 * s) h2s_ne1).comp (analyticAt_const.mul analyticAt_id)
    have hzeta1 : AnalyticAt ℂ (fun z : ℂ ↦ (riemannZeta₁ z)⁻¹) s :=
      (differentiable_riemannZeta₁.analyticAt s).inv (riemannZeta₁_ne_zero_of_re_eq_one hs)
    exact (((hnum.div hden (two_cpow_sub_one_ne_zero (by linarith))).mul hzeta2).mul
      (analyticAt_id.sub analyticAt_const)).mul hzeta1
  have hseries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum ↗parityBChar s (parityZetaFn s) := by
    intro s hs
    have hL := LSeriesHasSum_parityBChar hs
    rwa [← hL.LSeries_eq, LSeries_parityBChar_eq hs] at hL
  have hmain := TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one_of_analyticAt
    (a := ↗parityBChar) (M := 1) (fun n _ ↦ norm_parityBChar_le_one n) hF hseries
  rw [hF1] at hmain
  refine hmain.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  rw [parityBChar_apply (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)]

/-- Unconditional ordered boundary convergence of the real Dirichlet series
$\sum_{n=1}^N (-1)^{B(n)} / n \to 0$ at $s = 1$. -/
theorem tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ sumPrimeFactors n / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp
    tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div_complex)
  simp only [Function.comp_def, Complex.zero_re] at hre
  refine hre.congr fun N ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have heq : (-1 : ℂ) ^ sumPrimeFactors n / (n : ℂ) =
      (((-1 : ℝ) ^ sumPrimeFactors n / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.ofReal_re]

end UnconditionalBoundaryConvergence

/-! ### 5. Sharpness Counterexample Under Prime-Shifted Parity (`a = 1`) -/

section PrimeShiftSharpness

private lemma sub_neg_one_pow_sumPrimeFactors_add_one_prime (n : ℕ) :
    (-1 : ℝ) ^ (sumPrimeFactors n + if n.Prime then 1 else 0) -
        (-1 : ℝ) ^ sumPrimeFactors n =
      if n.Prime then (if n = 2 then -2 else 2) else 0 := by
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, ite_eq_left hp, sumPrimeFactors_apply_prime hp]
    rcases eq_or_ne n 2 with rfl | hn2
    · norm_num
    · rw [ite_eq_right hn2, pow_add, pow_one, (hp.odd_of_ne_two hn2).neg_one_pow]; ring
  · rw [ite_eq_right hp, ite_eq_right hp, add_zero, sub_self]

/-- For the odd prime shift $a = 1$, the ordered reciprocal sum
$\sum_{n=1}^N (-1)^{B(n) + \mathbf{1}_{\mathrm{prime}}(n)} / n$ diverges to $+\infty$. -/
theorem tendsto_sum_Icc_neg_one_pow_add_one_prime_atTop :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ (sumPrimeFactors n + if n.Prime then 1 else 0) / (n : ℝ))
      Filter.atTop Filter.atTop := by
  have hmert : Tendsto (fun N : ℕ ↦ EulerProduct.mertensSecondSum (N : ℝ)) atTop atTop := by
    have hm := EulerProduct.tendsto_mertensSecondSum_sub_log_log.comp tendsto_natCast_atTop_atTop
    have hl := Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, sub_add_cancel] using hm.add_atTop hl
  have hshift : Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ sumPrimeFactors n / (n : ℝ)) +
          (2 * EulerProduct.mertensSecondSum (N : ℝ) - 2))
      atTop atTop :=
    tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div.add_atTop
      ((hmert.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hdiff :
      (∑ n ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ (sumPrimeFactors n + if n.Prime then 1 else 0) / (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ sumPrimeFactors n / (n : ℝ)) =
        2 * EulerProduct.mertensSecondSum (N : ℝ) - 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm (n : ℕ) :
        (-1 : ℝ) ^ (sumPrimeFactors n + if n.Prime then 1 else 0) / (n : ℝ) -
          (-1 : ℝ) ^ sumPrimeFactors n / (n : ℝ) =
          (if n.Prime then 2 / (n : ℝ) else 0) - if n = 2 then 2 else 0 := by
      rw [← sub_div, sub_neg_one_pow_sumPrimeFactors_add_one_prime]
      by_cases hn2 : n = 2
      · subst hn2; norm_num [Nat.prime_two]
      · by_cases hp : n.Prime <;> simp [hp, hn2]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have h2 : (∑ n ∈ Finset.Icc 1 N, if n = 2 then (2 : ℝ) else 0) = 2 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨by decide, hN⟩)]
    have hmert_eq : (∑ n ∈ Finset.Icc 1 N, if n.Prime then (2 : ℝ) / (n : ℝ) else 0) =
        2 * EulerProduct.mertensSecondSum (N : ℝ) := by
      rw [EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, Finset.mul_sum,
        Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
      have hIcc0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc0, Finset.sum_insert (by simp), ite_eq_right Nat.not_prime_zero, zero_add]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    rw [h2, hmert_eq]
  linarith

private lemma summable_exp_neg_sqrt_log_div (c₀ : ℝ) (hc₀ : 0 < c₀) :
    Summable
      (fun n : ℕ ↦ if 2 ≤ n then Real.exp (-c₀ * Real.sqrt (Real.log n)) / (n : ℝ) else 0) := by
  let f : ℕ → ℝ := fun n ↦ if 2 ≤ n then Real.exp (-c₀ * Real.sqrt (Real.log n)) / (n : ℝ) else 0
  have hf_nonneg : 0 ≤ᶠ[atTop] f := Eventually.of_forall fun n ↦ by
    dsimp [f]; split_ifs <;> positivity
  have hf_anti : ∀ᶠ k in atTop, f (k + 1) ≤ f k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    dsimp [f]; rw [ite_eq_left hk, ite_eq_left (by omega : 2 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
    have hexp : Real.exp (-c₀ * Real.sqrt (Real.log ((k + 1 : ℕ) : ℝ))) ≤
        Real.exp (-c₀ * Real.sqrt (Real.log (k : ℝ))) := by
      rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) hc₀.le
    exact div_le_div₀ (Real.exp_nonneg _) hexp hk_pos (by exact_mod_cast Nat.le_succ k)
  refine (summable_condensed_iff_of_eventually_nonneg hf_nonneg hf_anti).mp ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := 24 / (c₀ ^ 4 * (Real.log 2) ^ 2)
  refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C₁).of_nonneg_of_le
    (fun k ↦ by dsimp [f]; split_ifs <;> positivity) fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [f]
  · have hk2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hk0)
    dsimp [f]; rw [ite_eq_left hk2]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2k_pos.ne', Real.log_pow]
    set u : ℝ := c₀ * Real.sqrt ((k : ℝ) * Real.log 2)
    have hexp_le : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp (x := u) (by positivity) 4
    have hu4 : u ^ 4 = c₀ ^ 4 * (Real.log 2) ^ 2 * (k : ℝ) ^ 2 := by
      have hsq : Real.sqrt ((k : ℝ) * Real.log 2) ^ 2 = (k : ℝ) * Real.log 2 :=
        Real.sq_sqrt (by positivity)
      calc u ^ 4 = c₀ ^ 4 * (Real.sqrt ((k : ℝ) * Real.log 2) ^ 2) ^ 2 := by dsimp [u]; ring
        _ = c₀ ^ 4 * (Real.log 2) ^ 2 * (k : ℝ) ^ 2 := by rw [hsq]; ring
    rw [hu4, show (Nat.factorial 4 : ℝ) = 24 by norm_num] at hexp_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hden_pos : 0 < c₀ ^ 4 * (Real.log 2) ^ 2 * (k : ℝ) ^ 2 := by positivity
    calc Real.exp (-c₀ * Real.sqrt ((k : ℝ) * Real.log 2))
        = (Real.exp u)⁻¹ := by dsimp [u]; rw [neg_mul, Real.exp_neg]
      _ ≤ (c₀ ^ 4 * (Real.log 2) ^ 2 * (k : ℝ) ^ 2 / 24)⁻¹ :=
          inv_anti₀ (div_pos hden_pos (by norm_num)) hexp_le
      _ = C₁ * (1 / (k : ℝ) ^ 2) := by dsimp [C₁]; field_simp

private lemma abel_sum_Icc_div (b : ℕ → ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.Icc 1 N, b k / (k : ℝ)) =
        (∑ k ∈ Finset.Icc 1 N, b k) / (N : ℝ) +
          ∑ k ∈ Finset.Icc 1 (N - 1),
            (∑ j ∈ Finset.Icc 1 k, b j) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  refine Nat.le_induction (by simp) fun N hN ih ↦ ?_
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hsplit_N :
      ∑ k ∈ Finset.Icc 1 N, (∑ j ∈ Finset.Icc 1 k, b j) / ((k : ℝ) * ((k : ℝ) + 1)) =
        (∑ k ∈ Finset.Icc 1 (N - 1),
            (∑ j ∈ Finset.Icc 1 k, b j) / ((k : ℝ) * ((k : ℝ) + 1))) +
          (∑ j ∈ Finset.Icc 1 N, b j) / ((N : ℝ) * ((N : ℝ) + 1)) := by
    nth_rw 1 [← Nat.sub_add_cancel hN]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1), Nat.sub_add_cancel hN]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.add_sub_cancel, hsplit_N,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1) b]
  push_cast; field_simp [hN0, hN1_ne]; ring

/-- Sharpness counterexample: dropping the evenness assumption on the prime shift $a$ invalidates
the exponential-root-log bound—no $c_0, C > 0$ satisfy
$\left\lvert \sum_{1 \le n \le x} (-1)^{B(n) + \mathbf{1}_{\mathrm{prime}}(n)} \right\rvert
\le C x \exp(-c_0 \sqrt{\log x})$ for all $x \ge 2$. -/
theorem not_exists_exp_sqrt_log_bound_prime_shift :
    ¬ ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (-1 : ℝ) ^ (sumPrimeFactors n + if n.Prime then 1 else 0)| ≤
          C * x * Real.exp (-c₀ * Real.sqrt (Real.log x)) := by
  rintro ⟨c₀, C, hc₀, hC, hbound⟩
  let b : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (sumPrimeFactors n + if n.Prime then 1 else 0)
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, b k
  let f : ℕ → ℝ := fun n ↦ if 2 ≤ n then Real.exp (-c₀ * Real.sqrt (Real.log n)) / (n : ℝ) else 0
  have hf_sum := summable_exp_neg_sqrt_log_div c₀ hc₀
  let M : ℝ := C + 1 / 2 + C * ∑' n : ℕ, f n
  have hub : ∀ N : ℕ, 2 ≤ N → ∑ k ∈ Finset.Icc 1 N, b k / (k : ℝ) ≤ M := by
    intro N hN
    rw [abel_sum_Icc_div b N (by omega)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hexpN : Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ))]
    have hhead : S N / (N : ℝ) ≤ C := by
      have hbN := hbound (N : ℝ) (by exact_mod_cast hN); rw [Nat.floor_natCast] at hbN
      calc S N / (N : ℝ) ≤ |S N| / (N : ℝ) := div_le_div_of_nonneg_right (le_abs_self _) hN_pos.le
        _ ≤ C * (N : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) / (N : ℝ) :=
            div_le_div_of_nonneg_right hbN hN_pos.le
        _ = C * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by field_simp [hN_pos.ne']
        _ ≤ C := by nlinarith [hexpN]
    have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hS1 : S 1 / ((1 : ℝ) * ((1 : ℝ) + 1)) = 1 / 2 := by
      simp [S, b, Nat.not_prime_one]; norm_num
    have htail : ∑ k ∈ Finset.Icc 2 (N - 1), S k / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        C * ∑' n : ℕ, f n := by
      calc ∑ k ∈ Finset.Icc 2 (N - 1), S k / ((k : ℝ) * ((k : ℝ) + 1))
          ≤ ∑ k ∈ Finset.Icc 2 (N - 1), C * f k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hbk := hbound (k : ℝ) (by exact_mod_cast hk2); rw [Nat.floor_natCast] at hbk
            calc S k / ((k : ℝ) * ((k : ℝ) + 1))
                ≤ |S k| / ((k : ℝ) * ((k : ℝ) + 1)) :=
                  div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
              _ ≤ (C * (k : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (k : ℝ)))) /
                    ((k : ℝ) * ((k : ℝ) + 1)) :=
                  div_le_div_of_nonneg_right hbk (by positivity)
              _ = C * (Real.exp (-c₀ * Real.sqrt (Real.log (k : ℝ))) / ((k : ℝ) + 1)) := by
                  field_simp [hk_pos.ne']
              _ ≤ C * f k := by
                  dsimp [f]; rw [ite_eq_left hk2]
                  exact mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (Real.exp_nonneg _) hk_pos (by linarith)) hC.le
        _ = C * ∑ k ∈ Finset.Icc 2 (N - 1), f k := (Finset.mul_sum _ _ _).symm
        _ ≤ C * ∑' n : ℕ, f n := mul_le_mul_of_nonneg_left
            (hf_sum.sum_le_tsum _ fun n _ ↦ by dsimp [f]; split_ifs <;> positivity) hC.le
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one]
    change S N / (N : ℝ) + (S 1 / ((1 : ℝ) * ((1 : ℝ) + 1)) +
        ∑ k ∈ Finset.Icc 2 (N - 1), S k / ((k : ℝ) * ((k : ℝ) + 1))) ≤ M
    rw [hS1]; dsimp only [M]; linarith [hhead, htail]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_sum_Icc_neg_one_pow_add_one_prime_atTop (M + 1))
  have hge := hN₀ (max N₀ 2) (le_max_left _ _)
  have hle := hub (max N₀ 2) (le_max_right _ _)
  change M + 1 ≤ ∑ k ∈ Finset.Icc 1 (max N₀ 2), b k / (k : ℝ) at hge
  linarith

end PrimeShiftSharpness

end ArithmeticFunction
