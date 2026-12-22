module

public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator

/-!
# Adams's Congruence for Bernoulli Numerators

This module proves **Adams's Congruence** (1878) for the numerators of even Bernoulli numbers
using formal power series and Hurwitz coefficients in $\mathbb{Q}\llbracket X \rrbracket$,
together with the prime-power factorization of $\gcd\bigl(p - 1, \lvert \mathrm{num}(B_{p-1})
\rvert\bigr)$ for odd primes $p \ge 3$:

1. **Hurwitz-regularized integrality**: for every integer $a \ge 1$, every $m \ge 1$, and every
   prime $q \nmid a$, expressing $(B(a X) - B(X))$ in terms of $U = \exp(X) - 1$ yields
   $q \nmid \mathrm{den}\bigl((a^m - 1) B_m / m\bigr)$
   (`Bernoulli.not_dvd_den_pow_sub_one_mul_bernoulli_div`).
2. **Adams's Theorem (1878)**: using a generator of $(\mathbb{Z}/q\mathbb{Z})^\times$,
   if $q$ is prime, $k \ge 1$, and $(q - 1) \nmid 2 k$, then $q \nmid \mathrm{den}(B_{2k} / (2k))$,
   $v_q(B_{2k} / (2k)) \ge 0$, and $q^{v_q(2k)} \mid \lvert \mathrm{num}(B_{2k}) \rvert$
   (`Bernoulli.not_dvd_den_bernoulli_div_nat`, `Bernoulli.padicValRat_bernoulli_div_nonneg`,
   `Bernoulli.prime_pow_dvd_num_bernoulli_of_not_dvd`).
3. **GCD criterion and prime-power factorization**: for every odd prime $p \ge 3$ and every prime
   $q$, $q^{v_q(\gcd(p - 1, \lvert \mathrm{num}(B_{p - 1}) \rvert))}$ equals $q^{v_q(p - 1)}$
   when $(q - 1) \nmid (p - 1)$ and $1$ when $(q - 1) \mid (p - 1)$
   (`Bernoulli.prime_dvd_gcd_sub_one_num_bernoulli_iff`,
   `Bernoulli.factorization_gcd_sub_one_num_bernoulli`), together with concrete witnesses at
   $B_{10}$ and $B_{22}$.

## Main declarations

- `Bernoulli.not_dvd_den_pow_sub_one_mul_bernoulli_div`: $q$-integrality of $(a^m - 1) B_m / m$ for
  every $a \ge 1$, $m \ge 1$, and prime $q \nmid a$
- `Bernoulli.not_dvd_den_bernoulli_div_nat`: Adams's $q$-integrality of $B_{2k} / (2k)$ when
  $(q - 1) \nmid 2k$
- `Bernoulli.padicValRat_bernoulli_div_nonneg`: nonnegativity $0 \le v_q(B_{2k} / (2k))$ when
  $(q - 1) \nmid 2k$
- `Bernoulli.prime_pow_dvd_num_bernoulli_of_not_dvd`: Adams's congruence
  $q^{v_q(2k)} \mid \lvert \mathrm{num}(B_{2k}) \rvert$ when $(q - 1) \nmid 2k$
- `Bernoulli.prime_dvd_gcd_sub_one_num_bernoulli_iff`,
  `Bernoulli.factorization_gcd_sub_one_num_bernoulli`: exact prime divisibility and prime-power
  factorization of $\gcd(p - 1, \lvert \mathrm{num}(B_{p - 1}) \rvert)$ for primes $p \ge 3$
- `Bernoulli.five_dvd_bernoulli_ten_num_natAbs`,
  `Bernoulli.not_three_dvd_bernoulli_ten_num_natAbs`,
  `Bernoulli.eleven_dvd_bernoulli_twentytwo_num_natAbs`,
  `Bernoulli.gcd_ten_bernoulli_ten_num_natAbs`: concrete divisibility and non-divisibility
  witnesses

## References

* Andrei K. Svinin, *On a certain arithmetic function defined via Bernoulli numbers*,
  arXiv:2607.18607 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Bernoulli

section HurwitzRegularizedIntegrality

private noncomputable def hurwitzCoeff (f : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n f

private lemma hurwitzCoeff_one (n : ℕ) :
    hurwitzCoeff 1 n = if n = 0 then 1 else 0 := by
  simp only [hurwitzCoeff, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

private lemma hurwitzCoeff_neg (f : PowerSeries ℚ) (n : ℕ) :
    hurwitzCoeff (-f) n = -hurwitzCoeff f n := by
  simp only [hurwitzCoeff, map_neg, mul_neg]

private lemma hurwitzCoeff_smul (c : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    hurwitzCoeff (c • f) n = c * hurwitzCoeff f n := by
  simp only [hurwitzCoeff, PowerSeries.coeff_smul]
  ring

private lemma hurwitzCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) (n : ℕ) :
    hurwitzCoeff (∑ i ∈ s, f i) n = ∑ i ∈ s, hurwitzCoeff (f i) n := by
  simp only [hurwitzCoeff, map_sum, Finset.mul_sum]

private lemma hurwitzCoeff_mul (f g : PowerSeries ℚ) (n : ℕ) :
    hurwitzCoeff (f * g) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * hurwitzCoeff f k * hurwitzCoeff g (n - k) := by
  rw [hurwitzCoeff, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfac : (n.factorial : ℚ) =
      (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  dsimp only
  rw [hurwitzCoeff, hurwitzCoeff, hfac]
  ring

private lemma hurwitzCoeff_exp_sub_one_int (n : ℕ) :
    ∃ z : ℤ, hurwitzCoeff (PowerSeries.exp ℚ - 1) n = z := by
  rw [hurwitzCoeff, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp⟩
  · refine ⟨1, ?_⟩
    rw [ite_eq_right hn.ne', sub_zero, one_div, mul_inv_cancel₀ hn_ne, Int.cast_one]

private lemma hurwitzCoeff_exp_sub_one_pow_int (k n : ℕ) :
    ∃ z : ℤ, hurwitzCoeff ((PowerSeries.exp ℚ - 1) ^ k) n = z := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, hurwitzCoeff_one]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ k ih =>
    rw [pow_succ, hurwitzCoeff_mul]
    choose z1 hz1 using ih
    choose z2 hz2 using hurwitzCoeff_exp_sub_one_int
    refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * z1 j * z2 (n - j), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hz1 j, hz2 (n - j)]

private lemma hurwitzCoeff_sum_ico_int (a : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∃ z : ℤ,
      hurwitzCoeff (∑ j ∈ s, (a.choose j : ℚ) • (PowerSeries.exp ℚ - 1) ^ f j) n = z := by
  rw [hurwitzCoeff_sum]
  choose z hz using fun j ↦ hurwitzCoeff_exp_sub_one_pow_int (f j) n
  refine ⟨∑ j ∈ s, (a.choose j : ℤ) * z j, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hurwitzCoeff_smul, hz j]

/-- For every integer $a \ge 1$, every $m \ge 1$, and every prime $q \nmid a$, the reduced
denominator of $(a^m - 1) \frac{B_m}{m}$ is not divisible by $q$. -/
theorem not_dvd_den_pow_sub_one_mul_bernoulli_div {a m q : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hq : q.Prime) (hndvd : ¬ q ∣ a) :
    ¬ q ∣ (((a : ℚ) ^ m - 1) * (bernoulli m / (m : ℚ))).den := by
  have hfq : Fact q.Prime := ⟨hq⟩
  let U : PowerSeries ℚ := PowerSeries.exp ℚ - 1
  let P : PowerSeries ℚ := ∑ j ∈ Finset.Ico 1 (a + 1), (a.choose j : ℚ) • U ^ (j - 1)
  let Q : PowerSeries ℚ := ∑ j ∈ Finset.Ico 2 (a + 1), (a.choose j : ℚ) • U ^ (j - 2)
  have hU_const : PowerSeries.constantCoeff U = 0 := by
    simp [U]
  have hUP : PowerSeries.exp ℚ ^ a - 1 = U * P := by
    have hexp_eq : PowerSeries.exp ℚ = U + 1 := by
      simp [U]
    rw [hexp_eq, add_pow, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ a + 1)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjpow : U ^ j = U * U ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    rw [hjpow, PowerSeries.smul_eq_C_mul, map_natCast]
    ring
  have hPQ : P = PowerSeries.C (a : ℚ) + U * Q := by
    dsimp only [P, Q]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < a + 1), Nat.choose_one_right,
      Nat.sub_self, pow_zero, PowerSeries.smul_eq_C_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjpow : U ^ (j - 1) = U * U ^ (j - 2) := by
      conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
    rw [hjpow, mul_smul_comm]
  have hC_sub_P : PowerSeries.C (a : ℚ) - P = -(U * Q) := by
    rw [hPQ]; ring
  have hP_const : PowerSeries.constantCoeff P = (a : ℚ) := by
    rw [hPQ, map_add, PowerSeries.constantCoeff_C, map_mul, hU_const, zero_mul, add_zero]
  have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_unit : IsUnit P :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hP_const]; exact ha_ne.isUnit)
  let uP : (PowerSeries ℚ)ˣ := hP_unit.unit
  let H : PowerSeries ℚ := -Q * ((uP⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
  have hHP : H * P = -Q := by
    have hinv : ((uP⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (uP : PowerSeries ℚ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      H * P = (-Q * ((uP⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) * (uP : PowerSeries ℚ) := rfl
      _ = -Q * (((uP⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (uP : PowerSeries ℚ)) := by ring
      _ = -Q := by rw [hinv, mul_one]
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (PowerSeries.coeff 1) h0
    simp [U] at h1
  have hUP_ne : U * P ≠ 0 := mul_ne_zero hU_ne hP_unit.ne_zero
  have hB_eq : PowerSeries.rescale (a : ℚ) (bernoulliPowerSeries ℚ) - bernoulliPowerSeries ℚ =
      PowerSeries.X * H := by
    apply mul_right_cancel₀ hUP_ne
    have hB1 : bernoulliPowerSeries ℚ * U = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
    have hBa : PowerSeries.rescale (a : ℚ) (bernoulliPowerSeries ℚ) * (U * P) =
        PowerSeries.C (a : ℚ) * PowerSeries.X := by
      have hres := congr_arg (PowerSeries.rescale (a : ℚ)) hB1
      have hexp_a : PowerSeries.rescale (a : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ a :=
        (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) a).symm
      rw [map_mul, show PowerSeries.rescale (a : ℚ) U = PowerSeries.exp ℚ ^ a - 1 by
        simp [U, map_sub, map_one, hexp_a], hUP, PowerSeries.rescale_X] at hres
      exact hres
    calc
      (PowerSeries.rescale (a : ℚ) (bernoulliPowerSeries ℚ) - bernoulliPowerSeries ℚ) * (U * P)
          = PowerSeries.rescale (a : ℚ) (bernoulliPowerSeries ℚ) * (U * P) -
              (bernoulliPowerSeries ℚ * U) * P := by ring
      _ = PowerSeries.X * (PowerSeries.C (a : ℚ) - P) := by rw [hBa, hB1]; ring
      _ = PowerSeries.X * -(U * Q) := by rw [hC_sub_P]
      _ = (PowerSeries.X * H) * (U * P) := by
            calc
              PowerSeries.X * -(U * Q) = PowerSeries.X * U * (-Q) := by ring
              _ = PowerSeries.X * U * (H * P) := by rw [hHP]
              _ = (PowerSeries.X * H) * (U * P) := by ring
  let Rq : Subring ℚ := (Rat.padicValuation q).integer
  have ha_inv_mem : (a : ℚ)⁻¹ ∈ Rq := by
    change Rat.padicValuation q (a : ℚ)⁻¹ ≤ 1
    rw [Rat.padicValuation_le_one_iff, Rat.inv_natCast_den_of_pos (by omega)]
    exact hndvd
  have hP_int : ∀ n : ℕ, ∃ z : ℤ, hurwitzCoeff P n = z :=
    fun n ↦ hurwitzCoeff_sum_ico_int a (Finset.Ico 1 (a + 1)) (fun j ↦ j - 1) n
  have hnegQ_int : ∀ n : ℕ, ∃ z : ℤ, hurwitzCoeff (-Q) n = z := fun n ↦ by
    obtain ⟨z, hz⟩ := hurwitzCoeff_sum_ico_int a (Finset.Ico 2 (a + 1)) (fun j ↦ j - 2) n
    exact ⟨-z, by rw [hurwitzCoeff_neg, hz, Int.cast_neg]⟩
  have hH_mem : ∀ n : ℕ, hurwitzCoeff H n ∈ Rq := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨qInt, hqInt⟩ := hnegQ_int n
      choose pInt hpInt using hP_int
      have hP0 : hurwitzCoeff P 0 = (a : ℚ) := by
        rw [hurwitzCoeff, Nat.factorial_zero, Nat.cast_one, one_mul,
          PowerSeries.coeff_zero_eq_constantCoeff, hP_const]
      have hHP_n := congr_arg (fun f ↦ hurwitzCoeff f n) hHP
      rw [hurwitzCoeff_mul, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, hP0, hqInt] at hHP_n
      have hsolve : hurwitzCoeff H n = (a : ℚ)⁻¹ *
          ((qInt : ℚ) - ∑ k ∈ Finset.range n,
            (n.choose k : ℚ) * hurwitzCoeff H k * hurwitzCoeff P (n - k)) := by
        rw [← hHP_n]
        field_simp [ha_ne]
        ring
      rw [hsolve]
      refine Rq.mul_mem ha_inv_mem (Rq.sub_mem (intCast_mem Rq qInt) (Rq.sum_mem fun k hk ↦ ?_))
      refine Rq.mul_mem (Rq.mul_mem (natCast_mem Rq _) (ih k (Finset.mem_range.mp hk))) ?_
      rw [hpInt (n - k)]
      exact intCast_mem Rq _
  have hm_eq : hurwitzCoeff H (m - 1) = ((a : ℚ) ^ m - 1) * (bernoulli m / (m : ℚ)) := by
    have hm_sub : (m - 1) + 1 = m := by omega
    have hcoeff := congr_arg (PowerSeries.coeff m) hB_eq
    rw [← hm_sub, PowerSeries.coeff_succ_X_mul, hm_sub] at hcoeff
    rw [map_sub, PowerSeries.coeff_rescale] at hcoeff
    simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply] at hcoeff
    have hmul := congr_arg (((m - 1).factorial : ℚ) * ·) hcoeff
    have hm_fac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpred_ne : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change _ = hurwitzCoeff H (m - 1) at hmul
    rw [← hmul, hm_fac]
    field_simp [hm_ne, hpred_ne]
  exact Rat.padicValuation_le_one_iff.mp (hm_eq ▸ hH_mem (m - 1))

end HurwitzRegularizedIntegrality

section AdamsTheorem

/-- **Adams's congruence (rational integrality form)**: if $q$ is prime, $k \ge 1$, and
$(q - 1) \nmid 2k$, then $q$ does not divide the reduced denominator of $B_{2k} / (2k)$. -/
theorem not_dvd_den_bernoulli_div_nat {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (hndvd : ¬ (q - 1) ∣ 2 * k) :
    ¬ q ∣ (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)).den := by
  have hfq : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hg_pow : g ^ (2 * k) ≠ 1 := by
    intro heq
    exact hndvd (hg ▸ orderOf_dvd_iff_pow_eq_one.mpr heq)
  let a : ℕ := (g : ZMod q).val
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (by
    intro h0
    apply hg_pow
    ext
    simp [a] at h0)
  have ha_lt : a < q := ZMod.val_lt _
  have hq_ndvd_a : ¬ q ∣ a := Nat.not_dvd_of_pos_of_lt ha_pos ha_lt
  have hreg := not_dvd_den_pow_sub_one_mul_bernoulli_div ha_pos (by omega : 1 ≤ 2 * k) hq hq_ndvd_a
  have hmod_ne : ((a ^ (2 * k) - 1 : ℕ) : ZMod q) ≠ 0 := by
    have hpow_le : 1 ≤ a ^ (2 * k) := Nat.one_le_pow (2 * k) a ha_pos
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_one, sub_ne_zero]
    intro heq
    apply hg_pow
    ext
    simpa [a, ZMod.natCast_zmod_val] using heq
  have hq_ndvd_n : ¬ q ∣ (a ^ (2 * k) - 1) := by
    rwa [← ZMod.natCast_eq_zero_iff]
  have hn_pos : 1 ≤ a ^ (2 * k) - 1 := Nat.pos_of_ne_zero fun h0 ↦ hq_ndvd_n (h0 ▸ dvd_zero q)
  let Rq : Subring ℚ := (Rat.padicValuation q).integer
  have hinv_mem : ((a ^ (2 * k) - 1 : ℕ) : ℚ)⁻¹ ∈ Rq := by
    change Rat.padicValuation q ((a ^ (2 * k) - 1 : ℕ) : ℚ)⁻¹ ≤ 1
    rw [Rat.padicValuation_le_one_iff, Rat.inv_natCast_den_of_pos hn_pos]
    exact hq_ndvd_n
  have hprod_mem : ((a : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)) ∈ Rq :=
    Rat.padicValuation_le_one_iff.mpr hreg
  have hcast : ((a ^ (2 * k) - 1 : ℕ) : ℚ) = (a : ℚ) ^ (2 * k) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ ha_pos), Nat.cast_pow, Nat.cast_one]
  have hn_ne : ((a ^ (2 * k) - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : bernoulli (2 * k) / ((2 * k : ℕ) : ℚ) ∈ Rq := by
    have heq : bernoulli (2 * k) / ((2 * k : ℕ) : ℚ) =
        ((a ^ (2 * k) - 1 : ℕ) : ℚ)⁻¹ *
          (((a : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ))) := by
      rw [← hcast, inv_mul_cancel_left₀ hn_ne]
    rw [heq]
    exact Rq.mul_mem hinv_mem hprod_mem
  exact Rat.padicValuation_le_one_iff.mp hmem

/-- **Adams's congruence ($q$-adic valuation form)**: if $q$ is prime, $k \ge 1$, and
$(q - 1) \nmid 2k$, then $0 \le v_q(B_{2k} / (2k))$. -/
theorem padicValRat_bernoulli_div_nonneg {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (hndvd : ¬ (q - 1) ∣ 2 * k) :
    0 ≤ padicValRat q (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)) := by
  have hnd := not_dvd_den_bernoulli_div_nat hq hk hndvd
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hnd, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

/-- **Adams's congruence (1878)**: if $q$ is prime, $k \ge 1$, and $(q - 1) \nmid 2k$, then
$q^{v_q(2k)}$ divides the reduced numerator $\lvert \mathrm{num}(B_{2k}) \rvert$. -/
theorem prime_pow_dvd_num_bernoulli_of_not_dvd {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (hndvd : ¬ (q - 1) ∣ 2 * k) :
    q ^ (2 * k).factorization q ∣ (bernoulli (2 * k)).num.natAbs := by
  have hfq : Fact q.Prime := ⟨hq⟩
  have hnonneg := padicValRat_bernoulli_div_nonneg hq hk hndvd
  have hB_ne : bernoulli (2 * k) ≠ 0 := bernoulli_two_mul_ne_zero k
  have h2k_ne : ((2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [padicValRat.div hB_ne h2k_ne, sub_nonneg, padicValRat.of_nat,
    ← Nat.factorization_def (2 * k) hq] at hnonneg
  have hle : ((2 * k).factorization q : ℤ) ≤
      ((bernoulli (2 * k)).num.natAbs).factorization q := by
    rw [padicValRat_def, padicValInt, ← Nat.factorization_def _ hq] at hnonneg
    omega
  have hnum_ne : (bernoulli (2 * k)).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hB_ne)
  exact (hq.pow_dvd_iff_le_factorization hnum_ne).mpr (Int.ofNat_le.mp hle)

/-- For an odd prime $p \ge 3$ and a prime $q \mid (p - 1)$, $q$ divides
$\gcd(p - 1, \lvert \mathrm{num}(B_{p - 1}) \rvert)$ if and only if $(q - 1) \nmid (p - 1)$. -/
theorem prime_dvd_gcd_sub_one_num_bernoulli_iff {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq_dvd : q ∣ p - 1) :
    q ∣ Nat.gcd (p - 1) (bernoulli (p - 1)).num.natAbs ↔ ¬ (q - 1) ∣ (p - 1) := by
  have hfq : Fact q.Prime := ⟨hq⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨k, hk_eq⟩ := Nat.Prime.odd_of_ne_two hp hp2
  have hk : 1 ≤ k := by omega
  have hp1 : p - 1 = 2 * k := by omega
  refine ⟨fun hgcd hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · have hq_num : q ∣ (bernoulli (2 * k)).num.natAbs :=
      hp1 ▸ hgcd.trans (Nat.gcd_dvd_right _ _)
    have hq_not := not_dvd_num_bernoulli (p := q) (k := k) hk (hp1 ▸ hdvd)
    exact hq_not (Int.natCast_dvd.mpr hq_num)
  · refine Nat.dvd_gcd hq_dvd ?_
    have hpow := prime_pow_dvd_num_bernoulli_of_not_dvd hq hk (hp1 ▸ hndvd)
    have hfac : 1 ≤ (p - 1).factorization q :=
      (hq.dvd_iff_one_le_factorization (by omega)).mp hq_dvd
    have hq_pow : q ∣ q ^ (2 * k).factorization q := by
      simpa [hp1] using dvd_pow_self q (by omega : (p - 1).factorization q ≠ 0)
    exact hp1 ▸ hq_pow.trans hpow

/-- Exact prime-power factorization of $\gcd(p - 1, \lvert \mathrm{num}(B_{p - 1}) \rvert)$ for
any prime $p \ge 3$ and any prime $q$: its $q$-adic valuation equals $v_q(p - 1)$ when
$(q - 1) \nmid (p - 1)$, and $0$ otherwise. -/
theorem factorization_gcd_sub_one_num_bernoulli {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) :
    (Nat.gcd (p - 1) (bernoulli (p - 1)).num.natAbs).factorization q =
      if ¬ (q - 1) ∣ (p - 1) then (p - 1).factorization q else 0 := by
  have hfq : Fact q.Prime := ⟨hq⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨k, hk_eq⟩ := Nat.Prime.odd_of_ne_two hp hp2
  have hk : 1 ≤ k := by omega
  have hp1 : p - 1 = 2 * k := by omega
  have hg_ne : Nat.gcd (p - 1) (bernoulli (p - 1)).num.natAbs ≠ 0 := by
    intro h0
    have hp1_0 := (Nat.gcd_eq_zero_iff.mp h0).1
    omega
  by_cases hndvd : ¬ (q - 1) ∣ (p - 1)
  · rw [ite_eq_left hndvd]
    have hpow_num : q ^ (p - 1).factorization q ∣ (bernoulli (p - 1)).num.natAbs := by
      simpa [hp1] using prime_pow_dvd_num_bernoulli_of_not_dvd hq hk (hp1 ▸ hndvd)
    have hpow_gcd : q ^ (p - 1).factorization q ∣
        Nat.gcd (p - 1) (bernoulli (p - 1)).num.natAbs :=
      Nat.dvd_gcd (Nat.ordProj_dvd (p - 1) q) hpow_num
    refine le_antisymm ?_ ((hq.pow_dvd_iff_le_factorization hg_ne).mp hpow_gcd)
    exact (Nat.factorization_le_iff_dvd hg_ne (by omega)).mpr (Nat.gcd_dvd_left _ _) q
  · rw [ite_eq_right hndvd]
    push Not at hndvd
    have hq_not_num : ¬ q ∣ (bernoulli (p - 1)).num.natAbs := fun hnum ↦
      (hp1 ▸ not_dvd_num_bernoulli (p := q) (k := k) hk (hp1 ▸ hndvd)) (Int.natCast_dvd.mpr hnum)
    have hq_not_gcd : ¬ q ∣ Nat.gcd (p - 1) (bernoulli (p - 1)).num.natAbs :=
      fun hgcd ↦ hq_not_num (hgcd.trans (Nat.gcd_dvd_right _ _))
    exact Nat.factorization_eq_zero_of_not_dvd hq_not_gcd

end AdamsTheorem

section ConcreteWitnesses

/-- Concrete Adams numerator divisibility witness at $B_{10}$: $5 \mid \lvert \mathrm{num}(B_{10})
\rvert$. -/
theorem five_dvd_bernoulli_ten_num_natAbs : 5 ∣ (bernoulli 10).num.natAbs := by
  have hp : Nat.Prime 11 := by decide
  have hq : Nat.Prime 5 := by decide
  have hgcd := (prime_dvd_gcd_sub_one_num_bernoulli_iff hp (by decide) hq (by decide)).mpr
    (by decide)
  exact hgcd.trans (Nat.gcd_dvd_right _ _)

/-- Concrete non-divisibility witness at $B_{10}$: $3 \nmid \lvert \mathrm{num}(B_{10}) \rvert$
since $(3 - 1) \mid 10$ places $3$ in $\mathrm{den}(B_{10})$. -/
theorem not_three_dvd_bernoulli_ten_num_natAbs : ¬ 3 ∣ (bernoulli 10).num.natAbs := by
  have hfq : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnot := not_dvd_num_bernoulli (p := 3) (k := 5) (by decide) (by decide)
  exact fun h3 ↦ hnot (Int.natCast_dvd.mpr h3)

/-- Concrete Adams numerator divisibility witness at $B_{22}$:
$11 \mid \lvert \mathrm{num}(B_{22}) \rvert$. -/
theorem eleven_dvd_bernoulli_twentytwo_num_natAbs : 11 ∣ (bernoulli 22).num.natAbs := by
  have hp : Nat.Prime 23 := by decide
  have hq : Nat.Prime 11 := by decide
  have hgcd := (prime_dvd_gcd_sub_one_num_bernoulli_iff hp (by decide) hq (by decide)).mpr
    (by decide)
  exact hgcd.trans (Nat.gcd_dvd_right _ _)

/-- Concrete GCD evaluation witness for $p = 11$:
$\gcd(10, \lvert \mathrm{num}(B_{10}) \rvert) = 5$. -/
theorem gcd_ten_bernoulli_ten_num_natAbs :
    Nat.gcd 10 (bernoulli 10).num.natAbs = 5 := by
  set g := Nat.gcd 10 (bernoulli 10).num.natAbs
  have hp : Nat.Prime 11 := by decide
  have hg_ne : g ≠ 0 := by
    intro h0
    have h10 := (Nat.gcd_eq_zero_iff.mp h0).1
    omega
  refine Nat.factorization_inj hg_ne (by decide) ?_
  ext q
  by_cases hq : q.Prime
  · have hfac := factorization_gcd_sub_one_num_bernoulli hp (by decide) hq
    change g.factorization q = _ at hfac
    rw [hfac]
    have hq_mem : q ∣ 10 → q = 2 ∨ q = 5 := fun hq10 ↦ by
      have hle : q ≤ 10 := Nat.le_of_dvd (by decide) hq10
      interval_cases q <;> first | (left; rfl) | (right; rfl) |
        exact False.elim ((by decide : ¬ Nat.Prime _) hq) |
        exact False.elim ((by decide : ¬ _ ∣ 10) hq10)
    by_cases hq10 : q ∣ 10
    · rcases hq_mem hq10 with rfl | rfl
      · rw [ite_eq_right (by decide)]
        exact (Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)).symm
      · rw [ite_eq_left (by decide), Nat.Prime.factorization_self (by decide),
          show (11 - 1 : ℕ) = 2 * 5 by decide,
          Nat.factorization_mul (by decide) (by decide), FunLike.coe_add, Pi.add_apply,
          Nat.Prime.factorization_self (by decide),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add]
    · have h10_fac : (11 - 1 : ℕ).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by simpa using hq10)
      have h5_fac : (5 : ℕ).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hq5 ↦ hq10 (hq5.trans (by decide))
      simp [h10_fac, h5_fac]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

end ConcreteWitnesses

end Bernoulli
