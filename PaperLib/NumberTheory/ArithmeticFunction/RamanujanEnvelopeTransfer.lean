/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ColossallyAbundant.TiedPrimeBridge
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Unconditional Transfer of Ramanujan's Asymptotic Lower Bound from Colossally Abundant Numbers

This module establishes the unconditional analytic transfer (under standard Lean axioms) from a
two-sided asymptotic bound for Ramanujan's normalized divisor-sum quantity $T(n)$ along colossally
abundant numbers to a lower bound of the same form for all sufficiently large integers $n$.

## Main declarations

- `PaperLib.ArithmeticFunction.ramanujanOscR_holder_half`: unconditional $\frac{1}{2}$-Hölder
  continuity of Ramanujan's oscillatory zeta-zero comparison function `Complex.ramanujanOscR`.
- `PaperLib.ArithmeticFunction.exists_const_greatestPrimeFactor_le_log_of_isColossallyAbundant`:
  unconditional Chebyshev bound $P^+(M) \le C \log M$ for colossally abundant $M \ge 2$.
- `PaperLib.ArithmeticFunction.exists_ca_bracket_mul_le_gpf_sq`: consecutive colossally abundant
  bracket $55440 \le N \le n \le M$ with common parameter $\varepsilon > 0$ and
  $M \le N \cdot P^+(M)^2$.
- `PaperLib.ArithmeticFunction.eventually_ramanujanT_ge_sub_of_ca_asymptotic`: unconditional
  transfer showing that if $c_1 \le R(u) \le c_2$ for all $u \in \mathbb{R}$ and
  $|T(n) - R(\log\log n)| \le C_0 / \log\log n$ holds for all sufficiently large colossally
  abundant $n$, then $R(\log\log n) - (2 C_0 + 2) / \log\log n \le T(n)$ holds for all
  sufficiently large integers $n$.

-, Section
:
  - `PaperLib.ArithmeticFunction.ramanujanOscR_holder_half`.
  -
    `PaperLib.ArithmeticFunction.exists_const_greatestPrimeFactor_le_log_of_isColossallyAbundant`.
  -
    `PaperLib.ArithmeticFunction.exists_ca_bracket_mul_le_gpf_sq`.
  -
    `PaperLib.ArithmeticFunction.eventually_ramanujanT_ge_sub_of_ca_asymptotic`.

## References

- L. Alaoglu and P. Erdős (1944), *On highly composite and similar numbers*, Trans. Amer. Math.
  Soc. 56, 448–469, DOI `10.1090/s0002-9947-1944-0011087-2`.
- G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) 63, 187–213.
- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, Theorem 1.1.
-/

public section

open Finset Filter Set
open scoped Topology

namespace PaperLib.ArithmeticFunction

private lemma abs_cos_sub_cos_le_two_mul_sqrt (a b : ℝ) :
    |Real.cos a - Real.cos b| ≤ 2 * Real.sqrt |a - b| := by
  have h1 : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  have h2 : |Real.cos a - Real.cos b| ≤ 2 := by
    have htri := abs_sub (Real.cos a) (Real.cos b)
    linarith [Real.abs_cos_le_one a, Real.abs_cos_le_one b]
  have hsq : |Real.cos a - Real.cos b| ^ 2 ≤ (2 * Real.sqrt |a - b|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    have habs_nn : 0 ≤ |Real.cos a - Real.cos b| := abs_nonneg _
    nlinarith
  nlinarith [abs_nonneg (Real.cos a - Real.cos b), Real.sqrt_nonneg |a - b|]

private lemma summable_sqrt_zetaZeroPosOrd_div :
    Summable (fun k : ℕ ↦
      Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) := by
  have hratio :
      ∀ᶠ k : ℕ in Filter.atTop,
        (1 / 2 : ℝ) ≤
          Complex.zetaZeroPosOrd k /
            (2 * Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1)) :=
    Complex.tendsto_zetaZeroPosOrd_div.eventually (Ici_mem_nhds (by norm_num))
  have hlog_o :
      ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ Real.pi * x ^ (1 / 4 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound Real.pi_pos
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  have hlog_nat :
      ∀ᶠ k : ℕ in Filter.atTop,
        Real.log ((k : ℝ) + 1) ≤ Real.pi * ((k : ℝ) + 1) ^ (1 / 4 : ℝ) :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop).eventually hlog_o
  have hev_le :
      ∀ᶠ k : ℕ in Filter.atTop,
        ‖Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)‖ ≤
          (((k : ℝ) + 1) ^ (9 / 8 : ℝ))⁻¹ := by
    filter_upwards [hratio, hlog_nat, Filter.eventually_ge_atTop (2 : ℕ)] with k hk hlk hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hden_pos : 0 < 2 * Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1) := by positivity
    have ht_ge :
        Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1) ≤ Complex.zetaZeroPosOrd k := by
      have hmul := (le_div_iff₀ hden_pos).mp hk
      have hsimp :
          1 / 2 * (2 * Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1)) =
            Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1) := by ring
      linarith
    have hpow_le : ((k : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ Complex.zetaZeroPosOrd k := by
      have h1 :
          ((k : ℝ) + 1) ^ (3 / 4 : ℝ) * Real.log ((k : ℝ) + 1) ≤
            Real.pi * ((k : ℝ) + 1) := by
        calc
          ((k : ℝ) + 1) ^ (3 / 4 : ℝ) * Real.log ((k : ℝ) + 1)
              ≤ ((k : ℝ) + 1) ^ (3 / 4 : ℝ) * (Real.pi * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlk (Real.rpow_nonneg hk_pos.le _)
          _ = Real.pi * (((k : ℝ) + 1) ^ (3 / 4 : ℝ) * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) := by ring
          _ = Real.pi * ((k : ℝ) + 1) := by
            rw [← Real.rpow_add hk_pos]
            norm_num
      exact ((le_div_iff₀ hlog_pos).mpr h1).trans ht_ge
    have ht_pos : 0 < Complex.zetaZeroPosOrd k := Complex.zetaZeroPosOrd_pos k
    have hsq_pos : 0 < Real.sqrt (Complex.zetaZeroPosOrd k) := Real.sqrt_pos.mpr ht_pos
    have hnorm :
        ‖Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)‖ =
          Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) :=
      Real.norm_of_nonneg (by positivity)
    rw [hnorm]
    have hstep1 :
        Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) ≤
          (Complex.zetaZeroPosOrd k * Real.sqrt (Complex.zetaZeroPosOrd k))⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_eq_one_div, one_div_mul_eq_div,
        le_div_iff₀ (mul_pos ht_pos hsq_pos)]
      have hsq : Real.sqrt (Complex.zetaZeroPosOrd k) * Real.sqrt (Complex.zetaZeroPosOrd k) =
          Complex.zetaZeroPosOrd k := Real.mul_self_sqrt ht_pos.le
      nlinarith
    have hrpow_t :
        Complex.zetaZeroPosOrd k ^ (3 / 2 : ℝ) =
          Complex.zetaZeroPosOrd k * Real.sqrt (Complex.zetaZeroPosOrd k) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hstep2 :
        ((k : ℝ) + 1) ^ (9 / 8 : ℝ) ≤
          Complex.zetaZeroPosOrd k * Real.sqrt (Complex.zetaZeroPosOrd k) := by
      rw [← hrpow_t]
      calc
        ((k : ℝ) + 1) ^ (9 / 8 : ℝ)
            = (((k : ℝ) + 1) ^ (3 / 4 : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_mul hk_pos.le]
          norm_num
        _ ≤ Complex.zetaZeroPosOrd k ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) hpow_le (by norm_num)
    exact hstep1.trans
      (inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) hstep2)
  have hdom : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (9 / 8 : ℝ))⁻¹) := by
    have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (9 / 8 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  exact hdom.of_norm_bounded_eventually_nat hev_le

/-- **Unconditional $\frac{1}{2}$-Hölder continuity of `Complex.ramanujanOscR`**: there exists a
constant $L \ge 0$ such that $|R(u) - R(v)| \le L \sqrt{|u - v|}$ for all $u, v \in \mathbb{R}$. -/
theorem ramanujanOscR_holder_half :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℝ,
      |Complex.ramanujanOscR u - Complex.ramanujanOscR v| ≤ L * Real.sqrt |u - v| := by
  have hsum := summable_sqrt_zetaZeroPosOrd_div
  set S : ℝ := ∑' k : ℕ,
    Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  refine ⟨Real.exp Real.eulerMascheroniConstant * (4 * S), by positivity, fun u v ↦ ?_⟩
  rw [Complex.ramanujanOscR_def, Complex.ramanujanOscR_def]
  have hsub :
      Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - Complex.zetaZeroOscSum u) -
        Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - Complex.zetaZeroOscSum v) =
      Real.exp Real.eulerMascheroniConstant *
        (Complex.zetaZeroOscSum v - Complex.zetaZeroOscSum u) := by ring
  rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdiff_sum :
      Complex.zetaZeroOscSum v - Complex.zetaZeroOscSum u =
        ∑' k : ℕ, (Complex.zetaZeroOscTerm v k - Complex.zetaZeroOscTerm u k) := by
    rw [Complex.zetaZeroOscSum_def, Complex.zetaZeroOscSum_def,
      ← (Complex.summable_zetaZeroOscTerm v).tsum_sub (Complex.summable_zetaZeroOscTerm u)]
  rw [hdiff_sum]
  have hterm_le : ∀ k : ℕ,
      ‖Complex.zetaZeroOscTerm v k - Complex.zetaZeroOscTerm u k‖ ≤
        (4 * Real.sqrt |u - v|) *
          (Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) := by
    intro k
    rw [Real.norm_eq_abs, Complex.zetaZeroOscTerm_def, Complex.zetaZeroOscTerm_def,
      ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < 1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)]
    have hcos := abs_cos_sub_cos_le_two_mul_sqrt
      (Complex.zetaZeroPosOrd k * v) (Complex.zetaZeroPosOrd k * u)
    have ht_pos : 0 < Complex.zetaZeroPosOrd k := Complex.zetaZeroPosOrd_pos k
    have hvu : |Complex.zetaZeroPosOrd k * v - Complex.zetaZeroPosOrd k * u| =
        Complex.zetaZeroPosOrd k * |u - v| := by
      rw [← mul_sub, abs_mul, abs_of_pos ht_pos, abs_sub_comm]
    rw [hvu, Real.sqrt_mul ht_pos.le] at hcos
    have hnum :
        2 * |Real.cos (Complex.zetaZeroPosOrd k * v) - Real.cos (Complex.zetaZeroPosOrd k * u)| ≤
          4 * Real.sqrt |u - v| * Real.sqrt (Complex.zetaZeroPosOrd k) := by
      nlinarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have htsum_sub :=
    (Complex.summable_zetaZeroOscTerm v).sub (Complex.summable_zetaZeroOscTerm u)
  have hle_norm :
      |∑' k : ℕ, (Complex.zetaZeroOscTerm v k - Complex.zetaZeroOscTerm u k)| ≤
        ∑' k : ℕ, ‖Complex.zetaZeroOscTerm v k - Complex.zetaZeroOscTerm u k‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htsum_sub.norm
  have hbound :
      ∑' k : ℕ, ‖Complex.zetaZeroOscTerm v k - Complex.zetaZeroOscTerm u k‖ ≤
        4 * S * Real.sqrt |u - v| := by
    calc
      ∑' k : ℕ, ‖Complex.zetaZeroOscTerm v k - Complex.zetaZeroOscTerm u k‖
          ≤ ∑' k : ℕ, (4 * Real.sqrt |u - v|) *
              (Real.sqrt (Complex.zetaZeroPosOrd k) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) :=
        htsum_sub.norm.tsum_le_tsum hterm_le (hsum.mul_left _)
      _ = (4 * Real.sqrt |u - v|) * S := tsum_mul_left
      _ = 4 * S * Real.sqrt |u - v| := by ring
  have hfin := hle_norm.trans hbound
  nlinarith [Real.exp_pos Real.eulerMascheroniConstant]

/-- **Chebyshev greatest-prime-factor bound on colossally abundant numbers**: there exists a
constant $C \ge 1$ such that every colossally abundant integer $M \ge 2$ satisfies
$P^+(M) \le C \log M$. -/
theorem exists_const_greatestPrimeFactor_le_log_of_isColossallyAbundant :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℕ, 2 ≤ M → M.IsColossallyAbundant →
      (M.greatestPrimeFactor : ℝ) ≤ C * Real.log (M : ℝ) := by
  have hlim :
      Tendsto (fun x : ℝ ↦ (Real.log (x + 1) + 2 * Real.sqrt x * Real.log x) / x)
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) atTop (𝓝 0) := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have hcomp := ho.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_id)
      have hmul : Tendsto (fun x : ℝ ↦ (x + 1) / x) atTop (𝓝 1) := by
        have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) + 1 / x) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at hinv
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      simpa using (hcomp.mul hmul).congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Function.comp_apply, id_eq, Real.rpow_one]
        field_simp [hx.ne', (by linarith : x + 1 ≠ 0)])
    have h2 : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x * Real.log x / x) atTop (𝓝 0) := by
      have ho :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2m := (tendsto_const_nhds (x := (2 : ℝ))).mul ho
      rw [mul_zero] at h2m
      refine h2m.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
      have hx2 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx]
        norm_num
      have hx2_ne : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      field_simp [hx.ne', hx2_ne]
      rw [sq, hx2]
    simpa [add_div] using h1.add h2
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds
    (half_pos (Real.log_pos one_lt_two))))
  set C : ℝ := max 1 (max (2 / Real.log 2) (max Q₀ 2 / Real.log 2))
  refine ⟨C, le_max_left _ _, fun M hM2 hMca ↦ ?_⟩
  set q := M.greatestPrimeFactor
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogM_ge : Real.log 2 ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM2)
  by_cases hq_ge : max Q₀ 2 ≤ (q : ℝ)
  · have hq_pos : (0 : ℝ) < (q : ℝ) :=
      lt_of_lt_of_le (by positivity) ((le_max_right Q₀ 2).trans hq_ge)
    have htheta_le_logM : Chebyshev.theta (q : ℝ) ≤ Real.log (M : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log q]
      have hsub : Nat.primesLE q ⊆ M.primeFactors := by
        intro p hp
        have ⟨hple, hpr⟩ := Nat.mem_primesLE.mp hp
        exact Nat.mem_primeFactors_of_prime_le_greatestPrimeFactor hMca hM2 hpr hple
      have hsum_le :
          ∑ p ∈ Nat.primesLE q, Real.log (p : ℝ) ≤
            ∑ p ∈ M.primeFactors, (M.factorization p : ℝ) * Real.log (p : ℝ) := by
        refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_)
        · have hp_mem : p ∈ M.primeFactors := hsub hp
          have hfac1 : (1 : ℝ) ≤ (M.factorization p : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero
              (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp_mem))
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
          nlinarith
        · exact mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
      have hlogM_eq :
          Real.log (M : ℝ) = ∑ p ∈ M.primeFactors, (M.factorization p : ℝ) * Real.log (p : ℝ) := by
        have hM_ne : M ≠ 0 := by omega
        have hprod : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hM_ne
        conv_lhs => rw [← hprod]
        rw [Nat.cast_prod, Real.log_prod fun p hp ↦ by
          exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Nat.cast_pow, Real.log_pow]
      linarith
    have hge := Chebyshev.theta_ge q
    have hsmall := hQ₀ (q : ℝ) ((le_max_left Q₀ 2).trans hq_ge)
    have hsmall_mul :
        Real.log ((q : ℝ) + 1) + 2 * Real.sqrt (q : ℝ) * Real.log (q : ℝ) <
          Real.log 2 / 2 * (q : ℝ) := (div_lt_iff₀ hq_pos).mp hsmall
    have hq_le : (q : ℝ) ≤ (2 / Real.log 2) * Real.log (M : ℝ) := by
      have h1 : Real.log 2 / 2 * (q : ℝ) ≤ Real.log (M : ℝ) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith
    have hC_ge : 2 / Real.log 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact hq_le.trans (mul_le_mul_of_nonneg_right hC_ge (by linarith))
  · push Not at hq_ge
    have hC_ge : max Q₀ 2 / Real.log 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hq_le : (q : ℝ) ≤ (max Q₀ 2 / Real.log 2) * Real.log (M : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      have hQ2 : 0 ≤ max Q₀ 2 := le_trans (by norm_num) (le_max_right Q₀ 2)
      nlinarith
    exact hq_le.trans (mul_le_mul_of_nonneg_right hC_ge (by linarith))

/-- **Tied-prime colossally abundant bracket gap bound**: every integer $n \ge 55440$ is bracketed
by colossally abundant numbers $55440 \le N \le n \le M$ at a common parameter $\varepsilon > 0$
satisfying $M \le N \cdot P^+(M)^2$. -/
theorem exists_ca_bracket_mul_le_gpf_sq {n : ℕ} (hn : 55440 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N M : ℕ, 55440 ≤ N ∧ N ≤ n ∧ n ≤ M ∧
      Nat.IsColossallyAbundantAt ε N ∧ Nat.IsColossallyAbundantAt ε M ∧
      M ≤ N * M.greatestPrimeFactor ^ 2 := by
  obtain ⟨ε, hε, N, M, h55N, hNn, hnM, hN_ca, hM_ca⟩ :=
    Nat.exists_ca_bracket_of_le Nat.isColossallyAbundant_55440 hn
  refine ⟨ε, hε, N, M, h55N, hNn, hnM, hN_ca, hM_ca, ?_⟩
  obtain ⟨N₀, _, hset⟩ := Nat.isColossallyAbundantAt_eq_image_powerset hε
  have hN_mem : N ∈ {m : ℕ | Nat.IsColossallyAbundantAt ε m} := hN_ca
  have hM_mem : M ∈ {m : ℕ | Nat.IsColossallyAbundantAt ε m} := hM_ca
  rw [hset] at hN_mem hM_mem
  obtain ⟨TN, hTN_sub, hN_eq⟩ := hN_mem
  obtain ⟨TM, hTM_sub, hM_eq⟩ := hM_mem
  have hN₀_le_N : N₀ ≤ N := by
    rw [← hN_eq]
    refine Nat.le_mul_of_pos_right N₀ (Finset.prod_pos fun p hp ↦ ?_)
    exact (hTN_sub hp).1.pos
  have hcard_le : TM.card ≤ 2 := by
    have h1 : TM.card ≤ (Nat.caTiedPrimes ε).ncard := by
      rw [← Set.ncard_coe_finset TM]
      exact Set.ncard_le_ncard hTM_sub (Nat.caTiedPrimes_finite hε)
    exact h1.trans (Nat.ncard_caTiedPrimes_le_two ε)
  have hM1 : 1 < M := by omega
  have hgpf_pos : 1 ≤ M.greatestPrimeFactor := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
    have hle : p ≤ M.greatestPrimeFactor :=
      Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem
    exact hp_pr.one_lt.le.trans hle
  have hprod_le : ∏ p ∈ TM, p ≤ M.greatestPrimeFactor ^ 2 := by
    have hle_pow : ∏ p ∈ TM, p ≤ ∏ _p ∈ TM, M.greatestPrimeFactor := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hp_pr : p.Prime := (hTM_sub hp).1
      have hp_dvd : p ∣ M := by
        rw [← hM_eq]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) N₀
      have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
      exact Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem
    rw [Finset.prod_const] at hle_pow
    exact hle_pow.trans (Nat.pow_le_pow_right hgpf_pos hcard_le)
  calc
    M = N₀ * ∏ p ∈ TM, p := hM_eq.symm
    _ ≤ N * M.greatestPrimeFactor ^ 2 := Nat.mul_le_mul hN₀_le_N hprod_le

private lemma ramanujanT_ge_of_robinQuotient_le {n K : ℕ} (hn : 3 ≤ n) (hK : 3 ≤ K)
    (hG : n.robinQuotient ≤ K.robinQuotient) :
    K.ramanujanT *
        ((Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) /
          (Real.log (Real.log (K : ℝ)) * Real.sqrt (Real.log (K : ℝ)))) ≤ n.ramanujanT := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK_r : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hlogK_gt1 : 1 < Real.log (K : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hllK_pos : 0 < Real.log (Real.log (K : ℝ)) := Real.log_pos hlogK_gt1
  have hsqn_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hsqK_pos : 0 < Real.sqrt (Real.log (K : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hAn_pos : 0 < Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
    mul_pos hlln_pos hsqn_pos
  have hAK_pos : 0 < Real.log (Real.log (K : ℝ)) * Real.sqrt (Real.log (K : ℝ)) :=
    mul_pos hllK_pos hsqK_pos
  rw [Nat.ramanujanT_eq_exp_sub_robinQuotient_mul hn,
    Nat.ramanujanT_eq_exp_sub_robinQuotient_mul hK]
  have hcancel :
      (Real.exp Real.eulerMascheroniConstant - K.robinQuotient) * Real.log (Real.log (K : ℝ)) *
          Real.sqrt (Real.log (K : ℝ)) *
          ((Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) /
            (Real.log (Real.log (K : ℝ)) * Real.sqrt (Real.log (K : ℝ)))) =
        (Real.exp Real.eulerMascheroniConstant - K.robinQuotient) *
          (Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by
    field_simp [hAK_pos.ne']
  rw [hcancel, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hAn_pos.le

private lemma eventually_log_transfer_bounds {Cg L C₀ : ℝ} (hCg1 : 1 ≤ Cg) (hL : 0 ≤ L)
    (N_ca : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      2 * Real.log (Cg * x) ≤ x / 2 ∧
      2 * Real.log (2 * Cg * x) ≤ 4 * Real.log x ∧
      (Complex.ramanujanC2 + 1) * (12 * Real.log x / x) ≤ 1 / Real.log x ∧
      L * Real.sqrt (8 * Real.log x / x) ≤ 1 / Real.log x ∧
      Real.log (max (N_ca : ℝ) 55440) + 1 ≤ x / 2 ∧
      Real.exp 2 ≤ x / 2 ∧
      2 * Real.log 2 ≤ Real.log x ∧
      C₀ / (Real.log x / 2) ≤ min 1 (Complex.ramanujanC1 / 2) := by
  have hlog_Cg_x : ∀ᶠ x : ℝ in Filter.atTop, 2 * Real.log (Cg * x) ≤ x / 2 := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
      (by positivity : (0 : ℝ) < 1 / (4 * Cg))
    have hcomp := (tendsto_id.const_mul_atTop (by linarith : (0 : ℝ) < Cg)).eventually ho
    filter_upwards [hcomp, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hCgx : 1 ≤ Cg * x := by nlinarith
    simp only [Real.rpow_one, id_eq] at hx
    rw [Real.norm_of_nonneg (Real.log_nonneg hCgx),
      Real.norm_of_nonneg (by positivity)] at hx
    have hmul : 1 / (4 * Cg) * (Cg * x) = x / 4 := by field_simp [(by linarith : Cg ≠ 0)]
    linarith
  have hlog_2Cg :
      ∀ᶠ x : ℝ in Filter.atTop, 2 * Real.log (2 * Cg * x) ≤ 4 * Real.log x := by
    filter_upwards [Filter.eventually_ge_atTop (2 * Cg)] with x hx
    have h2Cg_pos : 0 < 2 * Cg := by linarith
    have hx_pos : 0 < x := lt_of_lt_of_le h2Cg_pos hx
    have h1 : Real.log (2 * Cg * x) = Real.log (2 * Cg) + Real.log x :=
      Real.log_mul h2Cg_pos.ne' hx_pos.ne'
    have h2 : Real.log (2 * Cg) ≤ Real.log x := Real.log_le_log h2Cg_pos hx
    linarith
  have hll_sq_div :
      ∀ᶠ x : ℝ in Filter.atTop,
        (Complex.ramanujanC2 + 1) * (12 * Real.log x / x) ≤ 1 / Real.log x := by
    have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      have ho :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have hsq := ho.mul ho
      rw [mul_zero] at hsq
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hx2 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        norm_num
      field_simp [(Real.rpow_pos_of_pos hx _).ne', hx.ne']
      rw [hx2]
    have hc2_pos : 0 < (Complex.ramanujanC2 + 1) * 12 := by
      have := Complex.ramanujanC2_gt
      linarith
    filter_upwards [hlim.eventually (Iio_mem_nhds (inv_pos.mpr hc2_pos)),
      Filter.eventually_gt_atTop (Real.exp 1)] with x hx hx_e
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_e
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have h1 : (Complex.ramanujanC2 + 1) * 12 * ((Real.log x) ^ 2 / x) < 1 := by
      have := mul_lt_mul_of_pos_left hx hc2_pos
      rwa [mul_inv_cancel₀ hc2_pos.ne'] at this
    rw [le_div_iff₀ hlogx_pos]
    have hmul :
        (Complex.ramanujanC2 + 1) * (12 * Real.log x / x) * Real.log x =
          (Complex.ramanujanC2 + 1) * 12 * ((Real.log x) ^ 2 / x) := by ring
    linarith
  have hholder_small :
      ∀ᶠ x : ℝ in Filter.atTop,
        L * Real.sqrt (8 * Real.log x / x) ≤ 1 / Real.log x := by
    have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 3 / x) atTop (𝓝 0) := by
      have ho :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
      have hcube : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 3 : ℝ)) ^ 3) atTop (𝓝 0) := by
        simpa [zero_pow (by norm_num : 3 ≠ 0)] using ho.pow 3
      refine hcube.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hx3 : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        norm_num
      rw [div_pow, hx3]
    have hL_pos : 0 < 8 * (L + 1) ^ 2 := by positivity
    filter_upwards [hlim.eventually (Iio_mem_nhds (inv_pos.mpr hL_pos)),
      Filter.eventually_gt_atTop (Real.exp 1)] with x hx hx_e
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_e
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have h1 : 8 * (L + 1) ^ 2 * ((Real.log x) ^ 3 / x) < 1 := by
      have := mul_lt_mul_of_pos_left hx hL_pos
      rwa [mul_inv_cancel₀ hL_pos.ne'] at this
    rw [le_div_iff₀ hlogx_pos]
    have hsq :
        (L * Real.sqrt (8 * Real.log x / x) * Real.log x) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), one_pow]
      have hL_le : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
      have hrw :
          L ^ 2 * (8 * Real.log x / x) * Real.log x ^ 2 =
            8 * L ^ 2 * ((Real.log x) ^ 3 / x) := by ring
      rw [hrw]
      have hnn : 0 ≤ (Real.log x) ^ 3 / x := by positivity
      nlinarith
    nlinarith [Real.sqrt_nonneg (8 * Real.log x / x)]
  have hc1_pos : 0 < Complex.ramanujanC1 / 2 := half_pos Complex.ramanujanC1_pos
  have hm_pos : 0 < min 1 (Complex.ramanujanC1 / 2) := lt_min one_pos hc1_pos
  have hC₀_ev :
      ∀ᶠ x : ℝ in Filter.atTop,
        C₀ / (Real.log x / 2) ≤ min 1 (Complex.ramanujanC1 / 2) := by
    filter_upwards [Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop
        (max 2 (2 * C₀ / min 1 (Complex.ramanujanC1 / 2))))] with x hx
    have hlogx2 : 2 ≤ Real.log x := (le_max_left _ _).trans hx
    have hhalf_pos : 0 < Real.log x / 2 := by linarith
    rw [div_le_iff₀ hhalf_pos]
    have h2 : 2 * C₀ / min 1 (Complex.ramanujanC1 / 2) ≤ Real.log x := (le_max_right _ _).trans hx
    have h3 := (div_le_iff₀ hm_pos).mp h2
    linarith
  filter_upwards [hlog_Cg_x, hlog_2Cg, hll_sq_div, hholder_small, hC₀_ev,
    Filter.eventually_ge_atTop (2 * (Real.log (max (N_ca : ℝ) 55440) + 1)),
    Filter.eventually_ge_atTop (2 * Real.exp 2),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (2 * Real.log 2))] with
    x h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, by linarith, by linarith, h8, h5⟩

private lemma ramanujanT_lower_of_robinQuotient_le_left
    {n N : ℕ} {C₀ L : ℝ}
    (hn3 : 3 ≤ n) (hN3 : 3 ≤ N) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hHolder : ∀ u v : ℝ,
      |Complex.ramanujanOscR u - Complex.ramanujanOscR v| ≤ L * Real.sqrt |u - v|)
    (hR_lo : Complex.ramanujanC1 ≤ Complex.ramanujanOscR (Real.log (Real.log (N : ℝ))))
    (hN_bd : |N.ramanujanT - Complex.ramanujanOscR (Real.log (Real.log (N : ℝ)))| ≤
      C₀ / Real.log (Real.log (N : ℝ)))
    (hlogN_gt1 : 1 < Real.log (N : ℝ))
    (hlogN_le_logn : Real.log (N : ℝ) ≤ Real.log (n : ℝ))
    (hllN_ge_half : Real.log (Real.log (n : ℝ)) / 2 ≤ Real.log (Real.log (N : ℝ)))
    (hll_diff : Real.log (Real.log (n : ℝ)) - Real.log (Real.log (N : ℝ)) ≤
      8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
    (h4n : L * Real.sqrt (8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
      1 / Real.log (Real.log (n : ℝ)))
    (hC₀_small : C₀ / (Real.log (Real.log (n : ℝ)) / 2) ≤ Complex.ramanujanC1 / 2)
    (hG_N : n.robinQuotient ≤ N.robinQuotient) :
    Complex.ramanujanOscR (Real.log (Real.log (n : ℝ))) -
      (2 * C₀ + 2) / Real.log (Real.log (n : ℝ)) ≤ n.ramanujanT := by
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hllN_le_lln : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlogN_le_logn
  have hT_N_ge :
      Complex.ramanujanOscR (Real.log (Real.log (N : ℝ))) -
        C₀ / Real.log (Real.log (N : ℝ)) ≤ N.ramanujanT := by
    linarith [(abs_le.mp hN_bd).1]
  have hC₀_le_half : C₀ / Real.log (Real.log (N : ℝ)) ≤
      C₀ / (Real.log (Real.log (n : ℝ)) / 2) :=
    div_le_div_of_nonneg_left hC₀ (by linarith) hllN_ge_half
  have hT_N_nn : 0 ≤ N.ramanujanT := by linarith [Complex.ramanujanC1_pos]
  have hratio_ge1 :
      1 ≤ (Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) /
        (Real.log (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) := by
    rw [one_le_div (mul_pos hllN_pos (Real.sqrt_pos.mpr (by linarith)))]
    exact mul_le_mul hllN_le_lln (Real.sqrt_le_sqrt hlogN_le_logn)
      (Real.sqrt_nonneg _) hlln_pos.le
  have hTn_ge_TN : N.ramanujanT ≤ n.ramanujanT := by
    have h1 := ramanujanT_ge_of_robinQuotient_le hn3 hN3 hG_N
    nlinarith
  have hR_diff :
      |Complex.ramanujanOscR (Real.log (Real.log (n : ℝ))) -
        Complex.ramanujanOscR (Real.log (Real.log (N : ℝ)))| ≤
        1 / Real.log (Real.log (n : ℝ)) := by
    have h1 := hHolder (Real.log (Real.log (n : ℝ))) (Real.log (Real.log (N : ℝ)))
    have habs :
        |Real.log (Real.log (n : ℝ)) - Real.log (Real.log (N : ℝ))| ≤
          8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hllN_le_lln)]
      exact hll_diff
    exact h1.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habs) hL).trans h4n)
  have hC₀_le : C₀ / Real.log (Real.log (N : ℝ)) ≤ 2 * C₀ / Real.log (Real.log (n : ℝ)) := by
    have h2 : C₀ / (Real.log (Real.log (n : ℝ)) / 2) =
        2 * C₀ / Real.log (Real.log (n : ℝ)) := by ring
    linarith
  have h1_le : (1 : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 2 / Real.log (Real.log (n : ℝ)) :=
    div_le_div_of_nonneg_right (by norm_num) hlln_pos.le
  have hR_sub := (abs_le.mp hR_diff).2
  have hdiv_add :
      (2 * C₀ + 2) / Real.log (Real.log (n : ℝ)) =
        2 * C₀ / Real.log (Real.log (n : ℝ)) + 2 / Real.log (Real.log (n : ℝ)) := by ring
  linarith

private lemma ramanujanT_lower_of_robinQuotient_le_right
    {n M : ℕ} {C₀ L : ℝ}
    (hn3 : 3 ≤ n) (hM3 : 3 ≤ M) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hHolder : ∀ u v : ℝ,
      |Complex.ramanujanOscR u - Complex.ramanujanOscR v| ≤ L * Real.sqrt |u - v|)
    (hR_lo : Complex.ramanujanC1 ≤ Complex.ramanujanOscR (Real.log (Real.log (M : ℝ))))
    (hR_hi : Complex.ramanujanOscR (Real.log (Real.log (M : ℝ))) ≤ Complex.ramanujanC2)
    (hM_bd : |M.ramanujanT - Complex.ramanujanOscR (Real.log (Real.log (M : ℝ)))| ≤
      C₀ / Real.log (Real.log (M : ℝ)))
    (hlogn_gt1 : 1 < Real.log (n : ℝ))
    (hlogn_le_logM : Real.log (n : ℝ) ≤ Real.log (M : ℝ))
    (hllM_ge1 : 1 ≤ Real.log (Real.log (M : ℝ)))
    (hlog_diff : Real.log (M : ℝ) - Real.log (n : ℝ) ≤ 4 * Real.log (Real.log (n : ℝ)))
    (hll_diff : Real.log (Real.log (M : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
      8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
    (h3n : (Complex.ramanujanC2 + 1) * (12 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
      1 / Real.log (Real.log (n : ℝ)))
    (h4n : L * Real.sqrt (8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
      1 / Real.log (Real.log (n : ℝ)))
    (hC₀_small : C₀ / Real.log (Real.log (M : ℝ)) ≤ min 1 (Complex.ramanujanC1 / 2))
    (hG_M : n.robinQuotient ≤ M.robinQuotient) :
    Complex.ramanujanOscR (Real.log (Real.log (n : ℝ))) -
      (2 * C₀ + 2) / Real.log (Real.log (n : ℝ)) ≤ n.ramanujanT := by
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hlln_le_llM : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (M : ℝ)) :=
    Real.log_le_log (by linarith) hlogn_le_logM
  have hllM_pos : 0 < Real.log (Real.log (M : ℝ)) := lt_of_lt_of_le hlln_pos hlln_le_llM
  have hT_M_ge :
      Complex.ramanujanOscR (Real.log (Real.log (M : ℝ))) -
        C₀ / Real.log (Real.log (M : ℝ)) ≤ M.ramanujanT := by
    linarith [(abs_le.mp hM_bd).1]
  have hT_M_le : M.ramanujanT ≤ Complex.ramanujanC2 + 1 := by
    have h1 := hC₀_small.trans (min_le_left _ _)
    linarith [(abs_le.mp hM_bd).2]
  have hT_M_nn : 0 ≤ M.ramanujanT := by
    have h1 := hC₀_small.trans (min_le_right _ _)
    linarith [Complex.ramanujanC1_pos]
  set a := 8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
  set b := 4 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have hll_ratio : 1 - a ≤ Real.log (Real.log (n : ℝ)) / Real.log (Real.log (M : ℝ)) := by
    have h1 : (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (n : ℝ))) /
        Real.log (Real.log (M : ℝ)) ≤ a :=
      (div_le_self (sub_nonneg.mpr hlln_le_llM) hllM_ge1).trans hll_diff
    have h2 : Real.log (Real.log (n : ℝ)) / Real.log (Real.log (M : ℝ)) =
        1 - (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (n : ℝ))) /
          Real.log (Real.log (M : ℝ)) := by
      field_simp [hllM_pos.ne']
      ring
    linarith
  have hlog_ratio : 1 - b ≤ Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (Real.log (M : ℝ)) := by
    have h1 : (Real.log (M : ℝ) - Real.log (n : ℝ)) / Real.log (M : ℝ) ≤ b :=
      div_le_div₀ (by positivity) hlog_diff (by linarith) hlogn_le_logM
    have h2 : Real.log (n : ℝ) / Real.log (M : ℝ) =
        1 - (Real.log (M : ℝ) - Real.log (n : ℝ)) / Real.log (M : ℝ) := by
      field_simp [(by linarith : Real.log (M : ℝ) ≠ 0)]
      ring
    have h3 : 1 - b ≤ Real.log (n : ℝ) / Real.log (M : ℝ) := by linarith
    have hr_le1 : Real.log (n : ℝ) / Real.log (M : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr hlogn_le_logM
    have hr_nn : 0 ≤ Real.log (n : ℝ) / Real.log (M : ℝ) := by positivity
    have hsq_ge : Real.log (n : ℝ) / Real.log (M : ℝ) ≤
        Real.sqrt (Real.log (n : ℝ) / Real.log (M : ℝ)) := by
      nth_rw 1 [← Real.sqrt_sq hr_nn]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_div (by linarith)] at hsq_ge
    linarith
  have hratio_ge :
      1 - (a + b) ≤
        (Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) /
          (Real.log (Real.log (M : ℝ)) * Real.sqrt (Real.log (M : ℝ))) := by
    rw [mul_div_mul_comm]
    by_cases h1a : 0 ≤ 1 - a
    · by_cases h1b : 0 ≤ 1 - b
      · have hprod := mul_le_mul hll_ratio hlog_ratio h1b (by positivity)
        nlinarith
      · exact (by linarith : 1 - (a + b) ≤ 0).trans (by positivity)
    · exact (by linarith : 1 - (a + b) ≤ 0).trans (by positivity)
  have hTn_ge : M.ramanujanT * (1 - (a + b)) ≤ n.ramanujanT :=
    (mul_le_mul_of_nonneg_left hratio_ge hT_M_nn).trans
      (ramanujanT_ge_of_robinQuotient_le hn3 hM3 hG_M)
  have hab_eq : a + b = 12 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    simp only [a, b]; ring
  have hloss : M.ramanujanT * (a + b) ≤ 1 / Real.log (Real.log (n : ℝ)) := by
    rw [hab_eq]
    exact (mul_le_mul_of_nonneg_right hT_M_le (by positivity)).trans h3n
  have hR_diff :
      |Complex.ramanujanOscR (Real.log (Real.log (n : ℝ))) -
        Complex.ramanujanOscR (Real.log (Real.log (M : ℝ)))| ≤
        1 / Real.log (Real.log (n : ℝ)) := by
    have h1 := hHolder (Real.log (Real.log (n : ℝ))) (Real.log (Real.log (M : ℝ)))
    have habs :
        |Real.log (Real.log (n : ℝ)) - Real.log (Real.log (M : ℝ))| ≤
          8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlln_le_llM)]
      exact hll_diff
    exact h1.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habs) hL).trans h4n)
  have hC₀_le : C₀ / Real.log (Real.log (M : ℝ)) ≤ 2 * C₀ / Real.log (Real.log (n : ℝ)) :=
    (div_le_div_of_nonneg_left hC₀ hlln_pos hlln_le_llM).trans
      (div_le_div_of_nonneg_right (by linarith) hlln_pos.le)
  have hR_sub := (abs_le.mp hR_diff).2
  have hdiv_add :
      (2 * C₀ + 2) / Real.log (Real.log (n : ℝ)) =
        2 * C₀ / Real.log (Real.log (n : ℝ)) + 1 / Real.log (Real.log (n : ℝ)) +
          1 / Real.log (Real.log (n : ℝ)) := by ring
  linarith

/-- **Unconditional CA-to-all-integers lower-envelope transfer**: if $R(u) \in [c_1, c_2]$ for all
$u \in \mathbb{R}$ and $|T(n) - R(\log\log n)| \le C_0 / \log\log n$ holds for all sufficiently
large colossally abundant numbers $n$, then
$$R(\log\log n) - \frac{2 C_0 + 2}{\log\log n} \le T(n)$$
holds for all sufficiently large integers $n$. -/
theorem eventually_ramanujanT_ge_sub_of_ca_asymptotic
    (hR_lo : ∀ u : ℝ, Complex.ramanujanC1 ≤ Complex.ramanujanOscR u)
    (hR_hi : ∀ u : ℝ, Complex.ramanujanOscR u ≤ Complex.ramanujanC2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hev_ca : ∀ᶠ n : ℕ in Filter.atTop,
      n.IsColossallyAbundant →
        |n.ramanujanT - Complex.ramanujanOscR (Real.log (Real.log (n : ℝ)))| ≤
          C₀ / Real.log (Real.log (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Complex.ramanujanOscR (Real.log (Real.log (n : ℝ))) -
        (2 * C₀ + 2) / Real.log (Real.log (n : ℝ)) ≤ n.ramanujanT := by
  obtain ⟨N_ca, hN_asymp⟩ := Filter.eventually_atTop.mp hev_ca
  obtain ⟨L, hL, hHolder⟩ := ramanujanOscR_holder_half
  obtain ⟨Cg, hCg1, hCg⟩ := exists_const_greatestPrimeFactor_le_log_of_isColossallyAbundant
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (eventually_log_transfer_bounds hCg1 hL (C₀ := C₀) N_ca)
  set N_big : ℕ := max 55440 (⌈Real.exp (max X₀ 2)⌉₊ + 3)
  filter_upwards [Filter.eventually_ge_atTop N_big] with n hn_big
  have hn55 : 55440 ≤ n := (le_max_left _ _).trans hn_big
  have hn_gt_exp : Real.exp (max X₀ 2) < (n : ℝ) := by
    have h1 : Real.exp (max X₀ 2) ≤ (⌈Real.exp (max X₀ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (max X₀ 2)⌉₊ : ℝ) + 3 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right 55440 _).trans hn_big
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans hn_gt_exp
  have hlogn_gt : max X₀ 2 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hn_gt_exp
  have hlogn_ge_X₀ : X₀ ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlogn_gt.le
  obtain ⟨_, h2n, h3n, h4n, h5n, h6n, h7n, h8n⟩ := hX₀ (Real.log (n : ℝ)) hlogn_ge_X₀
  obtain ⟨ε, hε, N, M, h55N, hNn, hnM, hN_ca, hM_ca, hM_le⟩ :=
    exists_ca_bracket_mul_le_gpf_sq hn55
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_le_logM : Real.log (n : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast hnM)
  have hlogN_le_logn : Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hNn)
  have h1M := (hX₀ (Real.log (M : ℝ)) (hlogn_ge_X₀.trans hlogn_le_logM)).1
  have hM_isCA : M.IsColossallyAbundant := ⟨ε, hε, hM_ca⟩
  have hN_isCA : N.IsColossallyAbundant := ⟨ε, hε, hN_ca⟩
  have hgpf_le : (M.greatestPrimeFactor : ℝ) ≤ Cg * Real.log (M : ℝ) :=
    hCg M (by omega) hM_isCA
  have hM1 : 1 < M := by omega
  have hgpf_pos : (0 : ℝ) < (M.greatestPrimeFactor : ℝ) := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
    have hge : p ≤ M.greatestPrimeFactor :=
      Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem
    exact_mod_cast lt_of_lt_of_le hp_pr.pos hge
  have hlogM_le_logN :
      Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 2 * Real.log (Cg * Real.log (M : ℝ)) := by
    have hcast : (M : ℝ) ≤ (N : ℝ) * (M.greatestPrimeFactor : ℝ) ^ 2 := by exact_mod_cast hM_le
    have h1 := Real.log_le_log hM_pos hcast
    rw [Real.log_mul hN_pos.ne' (pow_pos hgpf_pos 2).ne', Real.log_pow] at h1
    push_cast at h1
    have h2 := Real.log_le_log hgpf_pos hgpf_le
    linarith
  have hlogM_le_2logn : Real.log (M : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hlogN_ge_half : Real.log (n : ℝ) / 2 ≤ Real.log (N : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    have : (2 : ℝ) < Real.log (n : ℝ) := (le_max_right _ _).trans_lt hlogn_gt
    linarith
  have hlogM_sub_logN : Real.log (M : ℝ) - Real.log (N : ℝ) ≤ 4 * Real.log (Real.log (n : ℝ)) := by
    have hCgM_pos : 0 < Cg * Real.log (M : ℝ) := mul_pos (by linarith) (by linarith)
    have hCgM : Cg * Real.log (M : ℝ) ≤ 2 * Cg * Real.log (n : ℝ) := by nlinarith
    have hle := Real.log_le_log hCgM_pos hCgM
    linarith
  have hN_ge_Nca : N_ca ≤ N := by
    have hmax_pos : (0 : ℝ) < max (N_ca : ℝ) 55440 :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 55440) (le_max_right _ _)
    have hlogN_gt : Real.log (max (N_ca : ℝ) 55440) < Real.log (N : ℝ) := by linarith
    have hcast : max (N_ca : ℝ) 55440 < (N : ℝ) :=
      (Real.log_lt_log_iff hmax_pos hN_pos).mp hlogN_gt
    have hNca_lt : (N_ca : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hcast
    exact Nat.le_of_lt (by exact_mod_cast hNca_lt)
  have hM_ge_Nca : N_ca ≤ M := hN_ge_Nca.trans (hNn.trans hnM)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hllN_ge_half : Real.log (Real.log (n : ℝ)) / 2 ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 := Real.log_le_log (by linarith) hlogN_ge_half
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith
  have hllN_le_lln : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlogN_le_logn
  have hlln_le_llM : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (M : ℝ)) :=
    Real.log_le_log (by linarith) hlogn_le_logM
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    Real.log_pos (by linarith [le_max_right X₀ 2])
  have hllM_sub_llN :
      Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N : ℝ)) ≤
        8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hdiv_pos : (0 : ℝ) < Real.log (M : ℝ) / Real.log (N : ℝ) :=
      div_pos (by linarith) (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    have h2 : Real.log (M : ℝ) / Real.log (N : ℝ) - 1 =
        (Real.log (M : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      field_simp [(by linarith : Real.log (N : ℝ) ≠ 0)]
    rw [h2] at h1
    have h3 :
        (Real.log (M : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
          (4 * Real.log (Real.log (n : ℝ))) / (Real.log (n : ℝ) / 2) :=
      div_le_div₀ (by positivity) hlogM_sub_logN (by linarith) hlogN_ge_half
    have h4 :
        (4 * Real.log (Real.log (n : ℝ))) / (Real.log (n : ℝ) / 2) =
          8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by ring
    linarith
  have hG_le : n.robinQuotient ≤ max N.robinQuotient M.robinQuotient :=
    Nat.robinQuotient_le_max_of_caScore_le (by omega) hNn hnM
      (hN_ca.le_caScore (by omega)) (hM_ca.le_caScore (by omega))
  rcases le_max_iff.mp hG_le with hG_N | hG_M
  · exact ramanujanT_lower_of_robinQuotient_le_left (by omega) (by omega) hC₀ hL hHolder
      (hR_lo _) (hN_asymp N hN_ge_Nca hN_isCA) hlogN_gt1 hlogN_le_logn hllN_ge_half
      (by linarith) h4n (h8n.trans (min_le_right _ _)) hG_N
  · have hllM_ge1 : 1 ≤ Real.log (Real.log (M : ℝ)) := by
      have : 2 ≤ Real.log (Real.log (N : ℝ)) := by
        have := Real.log_le_log (Real.exp_pos 2) (by linarith : Real.exp 2 ≤ Real.log (N : ℝ))
        rwa [Real.log_exp] at this
      linarith
    have hC₀_M : C₀ / Real.log (Real.log (M : ℝ)) ≤ min 1 (Complex.ramanujanC1 / 2) :=
      (div_le_div_of_nonneg_left hC₀ (by linarith)
        (hllN_ge_half.trans (hllN_le_lln.trans hlln_le_llM))).trans h8n
    exact ramanujanT_lower_of_robinQuotient_le_right (by omega) (by omega) hC₀ hL hHolder
      (hR_lo _) (hR_hi _) (hN_asymp M hM_ge_Nca hM_isCA) (by linarith) hlogn_le_logM hllM_ge1
      (by linarith) (by linarith) h3n h4n hC₀_M hG_M

end PaperLib.ArithmeticFunction
