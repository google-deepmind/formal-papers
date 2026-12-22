module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import PaperLib.NumberTheory.CongruentPrimes.SquarefreeReciprocal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Uniform Logarithmic Asymptotic for Squarefree Coprime Totient Sums

This module establishes the modulus-uniform logarithmic asymptotic for the squarefree coprime
reciprocal totient sum $S_W(x) = \sum_{u \le x,\, \mu(u)^2 = 1,\, \gcd(u, W) = 1} \varphi(u)^{-1}$,
making explicit the $O(\tau(W)(1 + \log W) + 1)$ error dependence on the $W$-trick modulus $W$.

## Main declarations

- `PaperLib.SemiprimeSieve.exists_abs_sqfreeTotientSum_sub_log_le_uniform`: there exists an
  absolute constant $C > 0$ such that for all $W \ge 1$ and $x \ge 1$,
  $|S_W(x) - (\varphi(W)/W) \log x| \le C (\tau(W)(1 + \log W) + 1)$.

## References

- J. Maynard, *Small gaps between primes*, Ann. of Math. **181** (2015), no. 1, 383--413.
  DOI: 10.4007/annals.2015.181.1.7.
- K. Sono, *Small gaps between the set of products of at most two primes*, J. Math. Soc. Japan
  **72** (2020), no. 1, 81--118. DOI: 10.2969/jmsj/74937493.
* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

namespace PaperLib.SemiprimeSieve

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def fW (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun u ↦ if 1 ≤ u ∧ Squarefree u ∧ u.Coprime W then (u.totient : ℝ)⁻¹ else 0, by simp⟩

private noncomputable def gW (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if 1 ≤ n ∧ n.Coprime W then (n : ℝ)⁻¹ else 0, by simp⟩

private noncomputable def muW (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if 1 ≤ d ∧ d.Coprime W then (μ d : ℝ) / (d : ℝ) else 0, by simp⟩

private noncomputable def convW (W : ℕ) : ArithmeticFunction ℝ :=
  fW W * muW W

private lemma isMultiplicative_fW (W : ℕ) : (fW W).IsMultiplicative := by
  refine ⟨by simp [fW], fun {a b} hab ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0; · simp [fW]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [fW]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
  simp only [fW, ArithmeticFunction.coe_mk, ha1, hb1, hab1, true_and,
    Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left, Nat.totient_mul hab, Nat.cast_mul]
  split_ifs <;> simp_all [mul_comm]

private lemma isMultiplicative_muW (W : ℕ) : (muW W).IsMultiplicative := by
  refine ⟨by simp [muW], fun {a b} hab ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0; · simp [muW]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [muW]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
  have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
  simp only [muW, ArithmeticFunction.coe_mk, ha1, hb1, hab1, true_and,
    Nat.coprime_mul_iff_left, hmu, Nat.cast_mul]
  split_ifs <;> simp_all; ring

private lemma isMultiplicative_convW (W : ℕ) : (convW W).IsMultiplicative :=
  (isMultiplicative_fW W).mul (isMultiplicative_muW W)

private lemma muW_mul_gW (W : ℕ) : muW W * gW W = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  by_cases hcop : n.Coprime W
  · rw [ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        muW W x.1 * gW W x.2 = ((μ x.1 : ℝ) * (ζ x.2 : ℝ)) * (n : ℝ)⁻¹ := by
      intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hx10 : x.1 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, zero_mul])
      have hx20 : x.2 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, mul_zero])
      have hcop' : x.1.Coprime W ∧ x.2.Coprime W :=
        Nat.coprime_mul_iff_left.mp (hmul ▸ hcop)
      have hz : ((ζ : ArithmeticFunction ℕ) x.2 : ℝ) = 1 := by
        simp [ArithmeticFunction.zeta_apply_ne hx20]
      change (if 1 ≤ x.1 ∧ x.1.Coprime W then (μ x.1 : ℝ) / (x.1 : ℝ) else 0) *
          (if 1 ≤ x.2 ∧ x.2.Coprime W then (x.2 : ℝ)⁻¹ else 0) = _
      rw [ite_eq_left ⟨Nat.pos_of_ne_zero hx10, hcop'.1⟩,
        ite_eq_left ⟨Nat.pos_of_ne_zero hx20, hcop'.2⟩, hz, mul_one,
        div_eq_mul_inv, mul_assoc, ← mul_inv, ← Nat.cast_mul, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hmz : (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (ζ x.2 : ℝ)) =
        (1 : ArithmeticFunction ℝ) n := by
      rw [← ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ), ArithmeticFunction.mul_apply]
      rfl
    rw [hmz]
    rcases eq_or_ne n 1 with rfl | hn1 <;> simp [*]
  · have hn1 : n ≠ 1 := fun h ↦ hcop (h ▸ Nat.coprime_one_left W)
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne hn1]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hnot : ¬ (x.1.Coprime W ∧ x.2.Coprime W) := fun hc ↦
      hcop (hmul ▸ Nat.coprime_mul_iff_left.mpr hc)
    change (if 1 ≤ x.1 ∧ x.1.Coprime W then (μ x.1 : ℝ) / (x.1 : ℝ) else 0) *
        (if 1 ≤ x.2 ∧ x.2.Coprime W then (x.2 : ℝ)⁻¹ else 0) = 0
    by_cases hc1 : x.1.Coprime W
    · have hc2 : ¬ x.2.Coprime W := fun h2 ↦ hnot ⟨hc1, h2⟩
      rw [ite_eq_right (fun h : 1 ≤ x.2 ∧ x.2.Coprime W ↦ hc2 h.2), mul_zero]
    · rw [ite_eq_right (fun h : 1 ≤ x.1 ∧ x.1.Coprime W ↦ hc1 h.2), zero_mul]

private lemma convW_mul_gW (W : ℕ) : convW W * gW W = fW W := by
  rw [convW, mul_assoc, muW_mul_gW, mul_one]

private lemma not_coprime_pow_of_dvd {W p k : ℕ} (hp : p.Prime) (hdvd : p ∣ W) (hk : 1 ≤ k) :
    ¬ (p ^ k).Coprime W := fun hc ↦
  hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) hdvd)

private lemma convW_prime_pow_of_dvd {W p e : ℕ} (hp : p.Prime) (hdvd : p ∣ W) (he : 1 ≤ e) :
    convW W (p ^ e) = 0 := by
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp
  rw [Nat.pow_div hi_le hp.pos]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [muW, not_coprime_pow_of_dvd hp hdvd he]
  · simp [fW, not_coprime_pow_of_dvd hp hdvd (Nat.pos_of_ne_zero hi0)]

private lemma convW_prime_of_not_dvd {W p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ W) :
    convW W p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hcop : p.Coprime W := hp.coprime_iff_not_dvd.mpr hndvd
  conv_lhs => rw [← pow_one p]
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_one]
  dsimp
  rw [pow_one, Nat.div_one, Nat.div_self hp.pos]
  have hf1 : fW W 1 = 1 := (isMultiplicative_fW W).map_one
  have hm1 : muW W 1 = 1 := (isMultiplicative_muW W).map_one
  have hfp : fW W p = ((p : ℝ) - 1)⁻¹ := by
    change (if 1 ≤ p ∧ Squarefree p ∧ p.Coprime W then (p.totient : ℝ)⁻¹ else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hp.squarefree, hcop⟩, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
      Nat.cast_one]
  have hmp : muW W p = -1 / (p : ℝ) := by
    change (if 1 ≤ p ∧ p.Coprime W then (μ p : ℝ) / (p : ℝ) else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hcop⟩, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
      Int.cast_one]
  rw [hf1, hm1, hfp, hmp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

private lemma convW_prime_sq_of_not_dvd {W p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ W) :
    convW W (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hcop : p.Coprime W := hp.coprime_iff_not_dvd.mpr hndvd
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  dsimp
  have hdiv1 : p ^ 2 / p ^ 1 = p := by rw [sq, pow_one, Nat.mul_div_right p hp.pos]
  rw [Nat.div_one, hdiv1, pow_one, Nat.div_self (pow_pos hp.pos 2)]
  have hnsq : ¬ Squarefree (p ^ 2) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by norm_num)]; omega
  have hmu2 : μ (p ^ 2) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by norm_num)]; simp
  have hfp2 : fW W (p ^ 2) = 0 := by simp [fW, hnsq]
  have hmp2 : muW W (p ^ 2) = 0 := by simp [muW, hmu2]
  have hfp : fW W p = ((p : ℝ) - 1)⁻¹ := by
    change (if 1 ≤ p ∧ Squarefree p ∧ p.Coprime W then (p.totient : ℝ)⁻¹ else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hp.squarefree, hcop⟩, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
      Nat.cast_one]
  have hmp : muW W p = -1 / (p : ℝ) := by
    change (if 1 ≤ p ∧ p.Coprime W then (μ p : ℝ) / (p : ℝ) else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hcop⟩, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
      Int.cast_one]
  rw [hfp2, hmp2, hfp, hmp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

private lemma convW_prime_pow_of_three_le {W p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    convW W (p ^ e) = 0 := by
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp
  rw [Nat.pow_div hi_le hp.pos]
  by_cases hi2 : 2 ≤ i
  · have hnsq : ¬ Squarefree (p ^ i) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
    simp [fW, hnsq]
  · have hmu : μ (p ^ (e - i)) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]; omega
    simp [muW, hmu]

private def coprimePrimesLE (W P : ℕ) : Finset ℕ :=
  (Finset.Icc 2 P).filter (fun p ↦ p.Prime ∧ ¬ p ∣ W)

private def cubeFreeExps (W P : ℕ) : Finset (coprimePrimesLE W P → ℕ) :=
  Fintype.piFinset (fun _ : coprimePrimesLE W P ↦ ({0, 1, 2} : Finset ℕ))

private def evalPrimeExps {W P : ℕ} (e : coprimePrimesLE W P → ℕ) : ℕ :=
  ∏ p : coprimePrimesLE W P, p.val ^ e p

private lemma prime_of_mem_coprimePrimesLE {W P p : ℕ} (hp : p ∈ coprimePrimesLE W P) :
    p.Prime := ((Finset.mem_filter.mp hp).2).1

private lemma not_dvd_of_mem_coprimePrimesLE {W P p : ℕ} (hp : p ∈ coprimePrimesLE W P) :
    ¬ p ∣ W := ((Finset.mem_filter.mp hp).2).2

private lemma evalPrimeExps_pos {W P : ℕ} (e : coprimePrimesLE W P → ℕ) :
    0 < evalPrimeExps e :=
  Finset.prod_pos fun p _ ↦ pow_pos (prime_of_mem_coprimePrimesLE p.property).pos (e p)

private lemma evalPrimeExps_injective (W P : ℕ) :
    Function.Injective (evalPrimeExps (W := W) (P := P)) := by
  intro e₁ e₂ h
  funext q
  have hfact : ∀ e : coprimePrimesLE W P → ℕ, (evalPrimeExps e).factorization q.val = e q := by
    intro e
    unfold evalPrimeExps
    rw [Nat.factorization_prod_apply
      (fun p _ ↦ (pow_pos (prime_of_mem_coprimePrimesLE p.property).pos _).ne')]
    rw [Finset.sum_eq_single q (fun p _ hpq ↦ ?_) (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    · rw [(prime_of_mem_coprimePrimesLE q.property).factorization_pow, Finsupp.single_eq_same]
    · rw [(prime_of_mem_coprimePrimesLE p.property).factorization_pow,
        Finsupp.single_eq_of_ne (fun hv ↦ hpq (Subtype.ext hv.symm))]
  rw [← hfact e₁, h, hfact e₂]

private lemma convW_evalPrimeExps {W P : ℕ} (e : coprimePrimesLE W P → ℕ) :
    convW W (evalPrimeExps e) = ∏ p : coprimePrimesLE W P, convW W (p.val ^ e p) := by
  unfold evalPrimeExps
  refine (isMultiplicative_convW W).map_prod (fun p : coprimePrimesLE W P ↦ p.val ^ e p)
    Finset.univ fun p _ q _ hpq ↦ ?_
  have hne : p.val ≠ q.val := fun hv ↦ hpq (Subtype.ext hv)
  exact ((Nat.coprime_primes (prime_of_mem_coprimePrimesLE p.property)
    (prime_of_mem_coprimePrimesLE q.property)).mpr hne).pow (e p) (e q)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_cubeFreeExps_convW (W P : ℕ) :
    ∑ e ∈ cubeFreeExps W P, convW W (evalPrimeExps e) = 1 := by
  simp_rw [convW_evalPrimeExps, cubeFreeExps]
  rw [Finset.sum_prod_piFinset ({0, 1, 2} : Finset ℕ)
    (fun (p : coprimePrimesLE W P) (k : ℕ) ↦ convW W (p.val ^ k))]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  have hp : p.val.Prime := prime_of_mem_coprimePrimesLE p.property
  have hnd : ¬ p.val ∣ W := not_dvd_of_mem_coprimePrimesLE p.property
  have h012 : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
  rw [h012, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    pow_zero, pow_one, (isMultiplicative_convW W).map_one,
    convW_prime_of_not_dvd hp hnd, convW_prime_sq_of_not_dvd hp hnd]
  ring

private noncomputable def convMomentConst : ℝ :=
  Real.exp (∑' n : ℕ, 4 * ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹)

private lemma convMomentConst_pos : 0 < convMomentConst :=
  Real.exp_pos _

private lemma prime_rpow_term_le {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) ^ (1 / 3 : ℝ) + (p : ℝ) ^ (2 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      4 * ((p : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hc_pos : 0 < (p : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hab : (p : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hbc : (p : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (4 / 3 : ℝ) = (p : ℝ) ^ 2 := by
    rw [← Real.rpow_add hp_pos]; norm_num
  rw [show 4 * ((p : ℝ) ^ (4 / 3 : ℝ))⁻¹ = 4 / (p : ℝ) ^ (4 / 3 : ℝ) by ring,
    div_le_div_iff₀ (mul_pos hp_pos hp1_pos) hc_pos]
  nlinarith [hc_pos.le]

private lemma sum_cubeFreeExps_abs_convW_mul_rpow_le (W P : ℕ) :
    ∑ e ∈ cubeFreeExps W P, |convW W (evalPrimeExps e)| * (evalPrimeExps e : ℝ) ^ (1 / 3 : ℝ) ≤
      convMomentConst := by
  have hterm : ∀ e ∈ cubeFreeExps W P,
      |convW W (evalPrimeExps e)| * (evalPrimeExps e : ℝ) ^ (1 / 3 : ℝ) =
        ∏ p : coprimePrimesLE W P,
          |convW W (p.val ^ e p)| * ((p.val ^ e p : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    intro e _
    rw [convW_evalPrimeExps, Finset.abs_prod]
    unfold evalPrimeExps
    rw [Nat.cast_prod, finset_prod_rpow_nonneg _ _ (fun _ _ ↦ by positivity),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl hterm, cubeFreeExps,
    Finset.sum_prod_piFinset ({0, 1, 2} : Finset ℕ)
      (fun (p : coprimePrimesLE W P) (k : ℕ) ↦
        |convW W (p.val ^ k)| * ((p.val ^ k : ℕ) : ℝ) ^ (1 / 3 : ℝ))]
  have hprod_le : (∏ p : coprimePrimesLE W P, ∑ k ∈ ({0, 1, 2} : Finset ℕ),
        |convW W (p.val ^ k)| * ((p.val ^ k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤
      ∏ p : coprimePrimesLE W P, Real.exp (4 * ((p.val : ℝ) ^ (4 / 3 : ℝ))⁻¹) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun p _ ↦ ?_
    have hp : p.val.Prime := prime_of_mem_coprimePrimesLE p.property
    have hnd : ¬ p.val ∣ W := not_dvd_of_mem_coprimePrimesLE p.property
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast hp.two_le
    have hden : 0 < (p.val : ℝ) * ((p.val : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    have hpos_div : 0 < 1 / ((p.val : ℝ) * ((p.val : ℝ) - 1)) := _root_.div_pos one_pos hden
    have h012 : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
    rw [h012, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, pow_zero, pow_one, (isMultiplicative_convW W).map_one, abs_one,
      Nat.cast_one, Real.one_rpow, mul_one, convW_prime_of_not_dvd hp hnd,
      convW_prime_sq_of_not_dvd hp hnd, abs_of_pos hpos_div,
      show (-1 : ℝ) / ((p.val : ℝ) * ((p.val : ℝ) - 1)) =
          -(1 / ((p.val : ℝ) * ((p.val : ℝ) - 1))) by
        ring,
      abs_neg, abs_of_pos hpos_div]
    have hrpow2 : (((p.val ^ 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = (p.val : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hrpow2, show 1 + (1 / ((p.val : ℝ) * ((p.val : ℝ) - 1)) * (p.val : ℝ) ^ (1 / 3 : ℝ) +
        1 / ((p.val : ℝ) * ((p.val : ℝ) - 1)) * (p.val : ℝ) ^ (2 / 3 : ℝ)) =
        1 + ((p.val : ℝ) ^ (1 / 3 : ℝ) + (p.val : ℝ) ^ (2 / 3 : ℝ)) /
          ((p.val : ℝ) * ((p.val : ℝ) - 1)) by ring]
    exact (add_le_add_right (prime_rpow_term_le hp) 1).trans
      (by linarith [Real.add_one_le_exp (4 * ((p.val : ℝ) ^ (4 / 3 : ℝ))⁻¹)])
  refine hprod_le.trans ?_
  rw [← Real.exp_sum, Finset.sum_coe_sort (coprimePrimesLE W P)
    (fun p ↦ 4 * ((p : ℝ) ^ (4 / 3 : ℝ))⁻¹)]
  exact Real.exp_le_exp.mpr <|
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)).mul_left 4).sum_le_tsum
      (coprimePrimesLE W P) fun _ _ ↦ by positivity

private lemma mem_image_cubeFreeExps_of_convW_ne_zero {W P m : ℕ} (hm1 : 1 ≤ m) (hmP : m ≤ P)
    (hne : convW W m ≠ 0) :
    m ∈ (cubeFreeExps W P).image evalPrimeExps := by
  have hm0 : m ≠ 0 := by omega
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm0
  have hmult : convW W m = ∏ p ∈ m.primeFactors, convW W (p ^ m.factorization p) := by
    conv_lhs => rw [← hprod]
    refine (isMultiplicative_convW W).map_prod (fun p ↦ p ^ m.factorization p) m.primeFactors
      fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hp_mem : ∀ p ∈ m.primeFactors, p ∈ coprimePrimesLE W P ∧ m.factorization p ≤ 2 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hfac_pos : 1 ≤ m.factorization p := hpp.factorization_pos_of_dvd hm0 hdvd
    have hp_ne : convW W (p ^ m.factorization p) ≠ 0 := fun hz ↦
      hne (by rw [hmult, Finset.prod_eq_zero hp hz])
    have hnd : ¬ p ∣ W := fun hdW ↦ hp_ne (convW_prime_pow_of_dvd hpp hdW hfac_pos)
    have hle2 : m.factorization p ≤ 2 := by
      by_contra hgt; exact hp_ne (convW_prime_pow_of_three_le hpp (by omega))
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpp.two_le, (Nat.le_of_dvd hm1 hdvd).trans hmP⟩, hpp, hnd⟩, hle2⟩
  let e : coprimePrimesLE W P → ℕ := fun p ↦ m.factorization p.val
  have hz_not_mem : ∀ p : ℕ, p.Prime → p ∉ m.primeFactors → m.factorization p = 0 :=
    fun p hp hnot ↦ Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
      hnot (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
  refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
  · rw [cubeFreeExps, Fintype.mem_piFinset]
    intro p
    by_cases hp : p.val ∈ m.primeFactors
    · have h2 := (hp_mem p.val hp).2
      simp only [e, Finset.mem_insert, Finset.mem_singleton]; omega
    · simp [e, hz_not_mem p.val (prime_of_mem_coprimePrimesLE p.property) hp]
  · unfold evalPrimeExps
    rw [Finset.prod_coe_sort (coprimePrimesLE W P) (fun p ↦ p ^ m.factorization p)]
    exact (Finset.prod_subset (fun p hp ↦ (hp_mem p hp).1) fun p hpP hp ↦ by
      simp [hz_not_mem p (prime_of_mem_coprimePrimesLE hpP) hp]).symm.trans hprod

private lemma log_le_three_mul_rpow_one_third {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 3 * t ^ (1 / 3 : ℝ) := by
  set u := t ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu3 : u ^ (3 : ℕ) = t := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  rw [← hu3, Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma convW_partial_bounds (W : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, |convW W m| ≤ convMomentConst) ∧
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, |convW W m| * Real.log (m : ℝ) ≤ 3 * convMomentConst) ∧
    |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, convW W m - 1) * Real.log x| ≤ 3 * convMomentConst := by
  set P := ⌊x⌋₊
  set S := (cubeFreeExps W P).image evalPrimeExps
  have hS_sum : ∑ m ∈ S, convW W m = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ evalPrimeExps_injective W P h)]
    exact sum_cubeFreeExps_convW W P
  have hS_mom : ∑ m ∈ S, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) ≤ convMomentConst := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ evalPrimeExps_injective W P h)]
    exact sum_cubeFreeExps_abs_convW_mul_rpow_le W P
  have hS_pos : ∀ m ∈ S, 1 ≤ m := by
    rintro m hm; rcases Finset.mem_image.mp hm with ⟨e, _, rfl⟩; exact evalPrimeExps_pos e
  set Sle := S.filter (· ≤ P)
  set Sgt := S.filter (fun m ↦ ¬ m ≤ P)
  have hSle_sub : Sle ⊆ Finset.Icc 1 P := fun m hm ↦
    Finset.mem_Icc.mpr ⟨hS_pos m (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hIcc_eq_Sle : ∑ m ∈ Finset.Icc 1 P, convW W m = ∑ m ∈ Sle, convW W m := by
    symm; refine Finset.sum_subset hSle_sub fun m hm hmnot ↦ ?_
    by_contra hne; rcases Finset.mem_Icc.mp hm with ⟨hm1, hmP⟩
    exact hmnot (Finset.mem_filter.mpr
      ⟨mem_image_cubeFreeExps_of_convW_ne_zero hm1 hmP hne, hmP⟩)
  have hIcc_mom :
      ∑ m ∈ Finset.Icc 1 P, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) ≤ convMomentConst := by
    have heq : ∑ m ∈ Finset.Icc 1 P, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) =
        ∑ m ∈ Sle, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) := by
      symm; refine Finset.sum_subset hSle_sub fun m hm hmnot ↦ ?_
      by_cases hne : convW W m = 0
      · simp [hne]
      · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmP⟩
        exact absurd (Finset.mem_filter.mpr
          ⟨mem_image_cubeFreeExps_of_convW_ne_zero hm1 hmP hne, hmP⟩) hmnot
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
      fun _ _ _ ↦ by positivity).trans hS_mom
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.sum_le_sum fun m hm ↦ ?_).trans hIcc_mom
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hm1 (by norm_num))
  · calc ∑ m ∈ Finset.Icc 1 P, |convW W m| * Real.log (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 P, 3 * (|convW W m| * (m : ℝ) ^ (1 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
          have hlog := mul_le_mul_of_nonneg_left (log_le_three_mul_rpow_one_third hm_pos)
            (abs_nonneg (convW W m))
          linarith
      _ = 3 * ∑ m ∈ Finset.Icc 1 P, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * convMomentConst := mul_le_mul_of_nonneg_left hIcc_mom (by norm_num)
  · have hsplit : ∑ m ∈ Sle, convW W m + ∑ m ∈ Sgt, convW W m = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hS_sum]
    have hdiff : ∑ m ∈ Finset.Icc 1 P, convW W m - 1 = - ∑ m ∈ Sgt, convW W m := by
      rw [hIcc_eq_Sle]; linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [hdiff, neg_mul, abs_neg, abs_mul, abs_of_nonneg hlogx_nn]
    calc |∑ m ∈ Sgt, convW W m| * Real.log x
        ≤ (∑ m ∈ Sgt, |convW W m|) * Real.log x :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hlogx_nn
      _ = ∑ m ∈ Sgt, |convW W m| * Real.log x := Finset.sum_mul _ _ _
      _ ≤ ∑ m ∈ Sgt, 3 * (|convW W m| * (m : ℝ) ^ (1 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hnotP : ¬ m ≤ P := (Finset.mem_filter.mp hm).2
          have hxm : x < (m : ℝ) := by
            by_contra hle; push Not at hle
            exact hnotP ((Nat.le_floor_iff (by linarith)).mpr hle)
          have hlog_le : Real.log x ≤ 3 * (m : ℝ) ^ (1 / 3 : ℝ) :=
            (Real.log_le_log (by linarith) hxm.le).trans
              (log_le_three_mul_rpow_one_third (by linarith))
          have hmul := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg (convW W m))
          linarith
      _ = 3 * ∑ m ∈ Sgt, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * convMomentConst := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
            fun _ _ _ ↦ by positivity).trans hS_mom) (by norm_num)

private lemma log_succ_le_harmonic {M : ℕ} :
    Real.log ((M : ℝ) + 1) ≤ ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hq : (((M + 1 : ℕ) : ℝ) + 1) / ((M : ℝ) + 1) = 1 + ((M + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hm1.ne']
    have hlog := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (((M + 1 : ℕ) : ℝ) + 1) / ((M : ℝ) + 1))
    rw [Real.log_div (by positivity) hm1.ne', hq] at hlog
    linarith

private lemma harmonic_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ ≤ Real.log (M : ℝ) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set a : ℝ := ((1 + k : ℕ) : ℝ)
    set b : ℝ := ((1 + k + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
    have hsub : a / b - 1 = -b⁻¹ := by field_simp [hb.ne']; linarith
    rw [Real.log_div ha.ne' hb.ne', hsub] at hlog
    have hcast : ((1 + (k + 1) : ℕ) : ℝ) = b := by dsimp [b]; push_cast; ring
    rw [hcast]
    linarith [ih (by omega)]

private lemma abs_harmonic_floor_div_sub_log_le {d : ℕ} {y : ℝ} (hd : 1 ≤ d) (hy : 1 ≤ y) :
    |(∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹) - Real.log y| ≤ 1 + Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  by_cases hdy : (d : ℝ) ≤ y
  · set M := ⌊y⌋₊ / d
    have hM1 : 1 ≤ M := Nat.div_pos ((Nat.le_floor_iff (by linarith)).mpr hdy) hd
    have hMy : (M : ℝ) ≤ y / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact (by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ d : (M : ℝ) * d ≤ ⌊y⌋₊).trans
        (Nat.floor_le (by linarith))
    have hyM1 : y / (d : ℝ) ≤ (M : ℝ) + 1 := by
      rw [div_le_iff₀ hd_pos]
      have hdiv_lt : ⌊y⌋₊ + 1 ≤ (M + 1) * d := by
        have hmod : d * M + ⌊y⌋₊ % d = ⌊y⌋₊ := Nat.div_add_mod ⌊y⌋₊ d
        have hrem : ⌊y⌋₊ % d < d := Nat.mod_lt ⌊y⌋₊ hd
        nlinarith
      exact (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hdiv_lt)
    have hlow : Real.log (y / (d : ℝ)) ≤ ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ :=
      (Real.log_le_log (_root_.div_pos (by linarith) hd_pos) hyM1).trans log_succ_le_harmonic
    have hhigh : ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ ≤ Real.log (y / (d : ℝ)) + 1 := by
      linarith [harmonic_le_log_add_one hM1, Real.log_le_log (Nat.cast_pos.mpr hM1) hMy]
    rw [Real.log_div (by linarith) hd_pos.ne'] at hlow hhigh
    rw [abs_le]; constructor <;> linarith
  · push Not at hdy
    have hfl_lt : ⌊y⌋₊ < d := by
      by_contra hge; push Not at hge
      linarith [(by exact_mod_cast hge : (d : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))]
    rw [Nat.div_eq_of_lt hfl_lt]
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (Real.log_nonneg hy)]
    linarith [Real.log_le_log (by linarith) hdy.le]

private noncomputable def coprimeHarmonic (W : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (·.Coprime W), (n : ℝ)⁻¹

private lemma sum_divisors_moebius_div_eq_totient_div {W : ℕ} (hW : 1 ≤ W) :
    ∑ d ∈ W.divisors, (μ d : ℝ) / (d : ℝ) = (W.totient : ℝ) / (W : ℝ) := by
  have hW0 : W ≠ 0 := by omega
  let invId : ArithmeticFunction ℝ := ⟨fun d ↦ (d : ℝ)⁻¹, by simp⟩
  have hmult : invId.IsMultiplicative :=
    ⟨by simp [invId], fun {_ _} _ ↦ by simp [invId, Nat.cast_mul, mul_comm]⟩
  have hsub := hmult.prodPrimeFactors_one_sub invId hW0
  have htotR : (W.totient : ℝ) = (W : ℝ) * ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congr_arg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors W)
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] using this
  have hdiv : (W.totient : ℝ) / (W : ℝ) = ∏ p ∈ W.primeFactors, (1 - invId p) := by
    rw [htotR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hW0)]
    rfl
  rw [hdiv, hsub]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [invId, div_eq_mul_inv]

private lemma coprimeHarmonic_eq_sum_divisors {W : ℕ} (hW : 1 ≤ W) (y : ℝ) :
    coprimeHarmonic W y =
      ∑ d ∈ W.divisors, ((μ d : ℝ) / (d : ℝ)) * ∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹ := by
  have hW0 : W ≠ 0 := by omega
  unfold coprimeHarmonic
  rw [Finset.sum_filter]
  have hind : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (if n.Coprime W then (n : ℝ)⁻¹ else 0) =
        ∑ d ∈ W.divisors, if d ∣ n then (μ d : ℝ) * (n : ℝ)⁻¹ else 0 := by
    intro n _
    have hgcd0 : Nat.gcd n W ≠ 0 := Nat.gcd_ne_zero_right hW0
    have hmz : ∑ d ∈ (Nat.gcd n W).divisors, (μ d : ℝ) = if n.Coprime W then 1 else 0 := by
      have h1 : (∑ d ∈ (Nat.gcd n W).divisors, (μ d : ℝ)) =
          ((μ * ζ : ArithmeticFunction ℝ) (Nat.gcd n W)) := by
        rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
      rw [h1, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    have hflt : (Nat.gcd n W).divisors = W.divisors.filter (· ∣ n) := by
      ext d; simp [Nat.mem_divisors, hW0, hgcd0, Nat.dvd_gcd_iff]; tauto
    calc (if n.Coprime W then (n : ℝ)⁻¹ else 0)
        = (if n.Coprime W then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by split_ifs <;> ring
      _ = (∑ d ∈ W.divisors.filter (· ∣ n), (μ d : ℝ)) * (n : ℝ)⁻¹ := by rw [← hflt, hmz]
      _ = ∑ d ∈ W.divisors, if d ∣ n then (μ d : ℝ) * (n : ℝ)⁻¹ else 0 := by
          rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_congr rfl hind, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  have himg : (Finset.Icc 1 ⌊y⌋₊).filter (d ∣ ·) = (Finset.Icc 1 (⌊y⌋₊ / d)).image (d * ·) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hny⟩, ⟨l, rfl⟩⟩
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun hl0 ↦ by simp [hl0] at hn1
      exact ⟨l, ⟨hl1, (Nat.le_div_iff_mul_le hd_pos).mpr (mul_comm d l ▸ hny)⟩, rfl⟩
    · rintro ⟨l, ⟨hl1, hly⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd_pos hl1, mul_comm d l ▸ (Nat.le_div_iff_mul_le hd_pos).mp hly⟩,
        dvd_mul_right d l⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hd_pos.ne' h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_mul, mul_inv, div_eq_mul_inv]; ring

private lemma abs_coprimeHarmonic_sub_log_le {W : ℕ} (hW : 1 ≤ W) {y : ℝ} (hy : 1 ≤ y) :
    |coprimeHarmonic W y - (W.totient : ℝ) / (W : ℝ) * Real.log y| ≤
      (W.divisors.card : ℝ) * (1 + Real.log (W : ℝ)) := by
  have heq : coprimeHarmonic W y - (W.totient : ℝ) / (W : ℝ) * Real.log y =
      ∑ d ∈ W.divisors, ((μ d : ℝ) / (d : ℝ)) *
        ((∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹) - Real.log y) := by
    rw [coprimeHarmonic_eq_sum_divisors hW y, ← sum_divisors_moebius_div_eq_totient_div hW,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ W.divisors, |((μ d : ℝ) / (d : ℝ)) *
          ((∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹) - Real.log y)|
      ≤ ∑ _d ∈ W.divisors, (1 + Real.log (W : ℝ)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ W := Nat.le_of_dvd hW (Nat.dvd_of_mem_divisors hd)
        have hmu_le : |(μ d : ℝ) / (d : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d)]
          have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (div_le_one (by positivity)).mpr (h1.trans (by exact_mod_cast hd_pos))
        have hharm := abs_harmonic_floor_div_sub_log_le hd_pos hy
        have hlog_le : Real.log (d : ℝ) ≤ Real.log (W : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hd_pos) (by exact_mod_cast hd_le)
        rw [abs_mul]
        exact (mul_le_mul hmu_le (hharm.trans (by linarith)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    _ = (W.divisors.card : ℝ) * (1 + Real.log (W : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hm, Nat.le_floor_iff hx, Nat.cast_mul, ← le_div_iff₀ hm_pos]
    exact Nat.floor_le (div_nonneg hx hm_pos.le)
  · rw [Nat.le_floor_iff (div_nonneg hx hm_pos.le), le_div_iff₀ hm_pos, ← Nat.cast_mul]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ m : ((⌊x⌋₊ / m * m : ℕ) : ℝ) ≤ ⌊x⌋₊).trans
      (Nat.floor_le hx)

private lemma sqfreeTotientSum_eq_sum_convW_mul_coprimeHarmonic (W : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Nat.sqfreeTotientSum W x =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, convW W m * coprimeHarmonic W (x / (m : ℝ)) := by
  set N := ⌊x⌋₊
  have hfW_sum : Nat.sqfreeTotientSum W x = ∑ u ∈ Finset.Icc 1 N, fW W u := by
    rw [Nat.sqfreeTotientSum_def, Nat.sqfreeCoprimeFinset_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun u hu ↦ by
      simp only [fW, ArithmeticFunction.coe_mk, (Finset.mem_Icc.mp hu).1, true_and]
  rw [hfW_sum, ← convW_mul_gW W]
  have hconv : ∑ u ∈ Finset.Icc 1 N, (convW W * gW W) u =
      ∑ u ∈ Finset.Icc 1 N, ∑ m ∈ u.divisors, convW W m * gW W (u / m) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal fun a b ↦ convW W a * gW W b]
  rw [hconv]
  have hswap : (∑ u ∈ Finset.Icc 1 N, ∑ m ∈ u.divisors, convW W m * gW W (u / m)) =
      ∑ m ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / m), convW W m * gW W q := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun ⟨u, m⟩ ↦ ⟨m, u / m⟩) (fun ⟨m, q⟩ ↦ ⟨m * q, m⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨u, m⟩ hum
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hum ⊢
      rcases hum with ⟨⟨hu1, huN⟩, hm_dvd, hu0⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hu0 (by simpa [h0] using hm_dvd)
      exact ⟨⟨hm1, (Nat.le_of_dvd hu1 hm_dvd).trans huN⟩,
        Nat.div_pos (Nat.le_of_dvd hu1 hm_dvd) hm1, Nat.div_le_div_right huN⟩
    · rintro ⟨m, q⟩ hmq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmq ⊢
      rcases hmq with ⟨⟨hm1, _⟩, hq1, hqN⟩
      exact ⟨⟨Nat.mul_pos hm1 hq1, mul_comm m q ▸ (Nat.le_div_iff_mul_le hm1).mp hqN⟩,
        dvd_mul_right m q, (Nat.mul_pos hm1 hq1).ne'⟩
    · rintro ⟨u, m⟩ hum
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hum
      exact Sigma.ext (Nat.mul_div_cancel' hum.2.1) HEq.rfl
    · rintro ⟨m, q⟩ hmq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hmq
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hmq.1.1))
    · rintro ⟨_, _⟩ _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  unfold coprimeHarmonic
  rw [floor_div_natCast_eq hx (Finset.mem_Icc.mp hm).1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun q hq ↦ by simp [gW, (Finset.mem_Icc.mp hq).1]

/-- Uniform logarithmic asymptotic for `Nat.sqfreeTotientSum W x`: there is an absolute constant
$C > 0$ such that for all $W \ge 1$ and $x \ge 1$,
$|S_W(x) - (\varphi(W)/W) \log x| \le C \cdot (d(W)(1 + \log W) + 1)$. -/
theorem exists_abs_sqfreeTotientSum_sub_log_le_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℕ}, 1 ≤ W → ∀ x : ℝ, 1 ≤ x →
      |Nat.sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤
        C * ((W.divisors.card : ℝ) * (1 + Real.log (W : ℝ)) + 1) := by
  refine ⟨6 * convMomentConst + 1, by positivity [convMomentConst_pos],
    fun {W} hW x hx ↦ ?_⟩
  let MW : ℝ := (W.divisors.card : ℝ) * (1 + Real.log (W : ℝ))
  have hMW_nn : 0 ≤ MW := mul_nonneg (by positivity)
    (add_nonneg zero_le_one (Real.log_natCast_nonneg W))
  set N := ⌊x⌋₊
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_nn : 0 ≤ cW := by positivity
  have hcW_le : cW ≤ 1 := by
    dsimp [cW]; rw [div_le_one (Nat.cast_pos.mpr hW)]; exact_mod_cast Nat.totient_le W
  obtain ⟨h_sum_abs, h_sum_log, h_tail⟩ := convW_partial_bounds W hx
  rw [sqfreeTotientSum_eq_sum_convW_mul_coprimeHarmonic W (by linarith)]
  have hdecomp : (∑ m ∈ Finset.Icc 1 N, convW W m * coprimeHarmonic W (x / (m : ℝ))) -
        cW * Real.log x =
      (∑ m ∈ Finset.Icc 1 N, convW W m * (coprimeHarmonic W (x / (m : ℝ)) -
        cW * Real.log (x / (m : ℝ)))) -
      cW * (∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ)) +
      cW * ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x) := by
    have hlog_eq : ∀ m ∈ Finset.Icc 1 N,
        convW W m * (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ))) =
          convW W m * coprimeHarmonic W (x / (m : ℝ)) - cW * (convW W m * Real.log x) +
            cW * (convW W m * Real.log (m : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
      rw [Real.log_div (by linarith) hm_pos.ne']; ring
    rw [Finset.sum_congr rfl hlog_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hdecomp]
  have hp1 : |∑ m ∈ Finset.Icc 1 N, convW W m *
        (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ)))| ≤
      convMomentConst * MW := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 N, |convW W m *
          (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ)))|
        ≤ ∑ m ∈ Finset.Icc 1 N, |convW W m| * MW := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hmx : (m : ℝ) ≤ x :=
            (by exact_mod_cast hmN : (m : ℝ) ≤ N).trans (Nat.floor_le (by linarith))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_coprimeHarmonic_sub_log_le hW ((one_le_div hm_pos).mpr hmx)) (abs_nonneg _)
      _ = (∑ m ∈ Finset.Icc 1 N, |convW W m|) * MW := (Finset.sum_mul _ _ _).symm
      _ ≤ convMomentConst * MW := mul_le_mul_of_nonneg_right h_sum_abs hMW_nn
  have hp2 : |cW * ∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ)| ≤ 3 * convMomentConst := by
    rw [abs_mul, abs_of_nonneg hcW_nn]
    have h_in : |∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ)| ≤ 3 * convMomentConst :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun m _ ↦ by
        rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg m)]).trans h_sum_log
    nlinarith [abs_nonneg (∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ))]
  have hp3 : |cW * ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x)| ≤
      3 * convMomentConst := by
    rw [abs_mul, abs_of_nonneg hcW_nn]
    nlinarith [abs_nonneg ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x)]
  have htri1 := abs_add_le
    ((∑ m ∈ Finset.Icc 1 N, convW W m *
        (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ)))) -
      cW * ∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ))
    (cW * ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x))
  have htri2 := abs_sub
    (∑ m ∈ Finset.Icc 1 N, convW W m *
      (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ))))
    (cW * ∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ))
  nlinarith [convMomentConst_pos, hMW_nn]

end

end PaperLib.SemiprimeSieve
