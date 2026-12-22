module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import PaperLib.NumberTheory.SelbergDelange.SatheSelberg
import PaperLib.NumberTheory.SteinhausMultiplicative.LandauShell
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform Sathe–Selberg Lower Bound on Homogeneous $\Omega$-Shells

This module proves the uniform Sathe–Selberg lower bound for the homogeneous prime-factor shells
$N_\Omega(m, x) = \{1 \le n \le \lfloor x \rfloor : \Omega(n) = m\}$
(`SteinhausMultiplicative.omegaShell m x`) across the range $1 \le m \le 2 \log\log x$ under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the elementary
prime-shell (`m = 1`) and factorial-growth bounds needed for the two-sided uniform theorem in
`UniformSatheSelberg`.

## Main declarations

- `SteinhausMultiplicative.pow_div_factorial_ge_sqrt_of_le_two_mul`
- `SteinhausMultiplicative.exists_card_omegaShell_one_bounds`
- `SteinhausMultiplicative.exists_uniform_omegaShell_lower_bound`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Finset Set Topology
open scoped Nat Real

namespace SteinhausMultiplicative

/-! ### 1. Elementary Iterated-Logarithm, Factorial, and Prime-Shell (`m = 1`) Helpers -/

private lemma exp_one_lt_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : Real.exp 1 < Real.log x := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact (show Real.exp 1 < Real.log 16 by
    rw [hlog16]; linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]).trans_le
    (Real.log_le_log (by positivity) hx)

private lemma sum_Icc_inv_sub_inv {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Icc K N, (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) = ((K : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [Finset.sum_Icc_succ_top (by omega : K ≤ m + 1), ih]; push_cast; ring

private lemma sum_Icc_inv_sq_le {K N : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Icc K N, ((k : ℝ) ^ 2)⁻¹ ≤ ((K : ℝ) - 1)⁻¹ := by
  rcases le_or_gt K N with hKN | hNK
  · calc ∑ k ∈ Finset.Icc K N, ((k : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Icc K N, (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) := Finset.sum_le_sum fun k hk ↦ by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK.trans (Finset.mem_Icc.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          rw [inv_sub_inv hk1.ne' hk0.ne', sub_sub_cancel, one_div]
          exact inv_anti₀ (mul_pos hk1 hk0) (by nlinarith)
      _ = ((K : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ := sum_Icc_inv_sub_inv hKN
      _ ≤ ((K : ℝ) - 1)⁻¹ := by linarith [show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
  · rw [Finset.Icc_eq_empty (not_le.mpr hNK), Finset.sum_empty]
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact inv_nonneg.mpr (by linarith)

private lemma log_factorial_le (j : ℕ) :
    Real.log (j.factorial : ℝ) ≤ ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) - (j : ℝ) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hstep : 1 ≤ ((k : ℝ) + 2) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      have hdiv_pos : 0 < ((k : ℝ) + 1) / ((k : ℝ) + 2) := div_pos hk1_pos hk2_pos
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have hlog_inv : Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          -Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv] at h1
      have hsub : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(1 / ((k : ℝ) + 2)) := by
        field_simp [hk2_pos.ne']; ring
      rw [hsub] at h1
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg h1) hk2_pos.le
      rw [neg_neg, neg_neg, mul_one_div_cancel hk2_pos.ne'] at hmul
      exact hmul
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne', mul_sub] at hstep
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hfac_pos.ne']
    have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hc2 : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [hc1, hc2]
    linarith

private lemma pow_div_factorial_ge_of_le_two_mul {L : ℝ} (hL : 0 < L) {j : ℕ}
    (hj : (j : ℝ) ≤ 2 * L) :
    Real.exp ((1 - Real.log 2) * (j : ℝ) - 1 - Real.log (2 * L + 1)) ≤
      L ^ j / (j.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
  have hquot_pos : 0 < L ^ j / (j.factorial : ℝ) := div_pos (pow_pos hL j) hfac_pos
  rw [← Real.exp_log hquot_pos, Real.log_div (pow_pos hL j).ne' hfac_pos.ne', Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hlog_fac := log_factorial_le j
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.factorial_zero, Nat.cast_one, Real.log_one]
    have hlog_nn : 0 ≤ Real.log (2 * L + 1) := Real.log_nonneg (by linarith)
    linarith
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
    have hj1_pos : 0 < (j : ℝ) + 1 := by linarith
    have hlog_j1 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * L) + 1 / (j : ℝ) := by
      have h1 : (j : ℝ) + 1 = (j : ℝ) * (1 + 1 / (j : ℝ)) := by field_simp
      rw [h1, Real.log_mul (by positivity) (by positivity)]
      have hlog_j : Real.log (j : ℝ) ≤ Real.log (2 * L) := Real.log_le_log (by positivity) hj
      have hlog_add : Real.log (1 + 1 / (j : ℝ)) ≤ 1 / (j : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (j : ℝ))]
      linarith
    have hmul_j : (j : ℝ) * Real.log ((j : ℝ) + 1) ≤
        (j : ℝ) * Real.log 2 + (j : ℝ) * Real.log L + 1 := by
      have h := mul_le_mul_of_nonneg_left hlog_j1 (by positivity : 0 ≤ (j : ℝ))
      rw [mul_add, mul_one_div_cancel (by positivity), Real.log_mul two_ne_zero hL.ne',
        mul_add] at h
      exact h
    have hlog_j1_hi : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * L + 1) :=
      Real.log_le_log hj1_pos (by linarith)
    have hexp_j1 : ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) =
        (j : ℝ) * Real.log ((j : ℝ) + 1) + Real.log ((j : ℝ) + 1) := by ring
    linarith

private lemma factorial_le_pow_self : ∀ j : ℕ, j.factorial ≤ j ^ j
  | 0 => by simp
  | j + 1 => by
    have ih : j.factorial ≤ (j + 1) ^ j :=
      (factorial_le_pow_self j).trans (Nat.pow_le_pow_left (Nat.le_succ j) j)
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (j + 1) ih

/-- Whenever $L \ge 40000$ and $1 \le j \le 2 L$, the Poisson weight $L^j / j!$ dominates
$\sqrt{L}$. -/
theorem pow_div_factorial_ge_sqrt_of_le_two_mul {L : ℝ} (hL : 40000 ≤ L) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : (j : ℝ) ≤ 2 * L) :
    √L ≤ L ^ j / (j.factorial : ℝ) := by
  have hL_pos : 0 < L := by linarith
  have hsL_pos : 0 < √L := Real.sqrt_pos.mpr hL_pos
  have hsL_ge200 : 200 ≤ √L := by
    have h200 : (200 : ℝ) = √((200 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h200]; exact Real.sqrt_le_sqrt (by linarith)
  by_cases hj_sq : (j : ℝ) ≤ √L
  · have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
    have hfac_le : (j.factorial : ℝ) ≤ √L ^ j := by
      calc (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast factorial_le_pow_self j
        _ ≤ √L ^ j := pow_le_pow_left₀ (Nat.cast_nonneg j) hj_sq j
    rw [le_div_iff₀ hfac_pos, show L ^ j = √L ^ j * √L ^ j by
      rw [← mul_pow, Real.mul_self_sqrt hL_pos.le]]
    have hs_pow : √L ≤ √L ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ √L) hj1
    exact mul_le_mul hs_pow hfac_le hfac_pos.le (pow_nonneg hsL_pos.le j)
  · push Not at hj_sq
    refine le_trans ?_ (pow_div_factorial_ge_of_le_two_mul hL_pos hj2)
    rw [← Real.exp_log hsL_pos]
    apply Real.exp_le_exp.mpr
    have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have h1mlog2 : (3 / 10 : ℝ) * √L ≤ (1 - Real.log 2) * (j : ℝ) :=
      mul_le_mul (by linarith) hj_sq.le hsL_pos.le (by linarith)
    have hlog_sL : Real.log √L ≤ √L / 20 + 3 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hsL_pos (by norm_num : (0 : ℝ) < 20))
      rw [Real.log_div hsL_pos.ne' (by norm_num)] at h
      have hlog20 : Real.log 20 ≤ 4 := by
        have h20 : (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
        have hl := Real.log_le_log (by norm_num) h20
        rw [Real.log_pow] at hl; norm_num at hl; linarith
      linarith
    have hlog_2L1 : Real.log (2 * L + 1) ≤ 2 * Real.log √L + 1 := by
      have hle : 2 * L + 1 ≤ Real.exp 1 * L := by
        have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have hl := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (Real.exp_pos 1).ne' hL_pos.ne', Real.log_exp] at hl
      have hlogL : Real.log L = 2 * Real.log √L := by
        conv_lhs => rw [← Real.sq_sqrt hL_pos.le]
        rw [Real.log_pow]; norm_num
      linarith
    linarith

/-- Prime-number-theorem two-sided Chebyshev bounds on `omegaShell 1 x` for large $x \ge X_1$. -/
theorem exists_card_omegaShell_one_bounds :
    ∃ X₁ : ℝ, 16 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (1 / 2 : ℝ) * (x / Real.log x) ≤ ((omegaShell 1 x).card : ℝ) ∧
      ((omegaShell 1 x).card : ℝ) ≤ (3 / 2 : ℝ) * (x / Real.log x) := by
  have hden_ne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx
    have : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx)
    positivity
  have hlim : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp
      ArithmeticFunction.primeCounting_floor_isEquivalent_div_log
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  refine ⟨max 16 M, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx16 : 16 ≤ x := (le_max_left 16 M).trans hx
  have hlog : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx16)
  have hq_pos : 0 < x / Real.log x := div_pos (by linarith) hlog
  have hd := (hM x ((le_max_right 16 M).trans hx)).le
  rw [Real.dist_eq, abs_le] at hd
  rw [card_omegaShell_one]
  exact ⟨(le_div_iff₀ hq_pos).mp (by linarith), (div_le_iff₀ hq_pos).mp (by linarith)⟩

/-! ### 2. Banded Squarefree Reciprocal Sums and Uniform Lower Bound -/

private def primesBand (K₀ N : ℕ) : Finset ℕ :=
  (Finset.Ioc K₀ N).filter Nat.Prime

private lemma mem_primesBand {K₀ N p : ℕ} :
    p ∈ primesBand K₀ N ↔ K₀ < p ∧ p ≤ N ∧ p.Prime := by
  simp only [primesBand, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

private def sqfreeBandOmegaSet (j K₀ N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N ^ j)).filter fun b ↦
    Squarefree b ∧ ArithmeticFunction.cardDistinctFactors b = j ∧
      ∀ p ∈ b.primeFactors, K₀ < p ∧ p ≤ N

private lemma sqfreeBand_le_pow {b j K₀ N : ℕ} (hbsq : Squarefree b)
    (hbom : ArithmeticFunction.cardDistinctFactors b = j)
    (hpf : ∀ p ∈ b.primeFactors, K₀ < p ∧ p ≤ N) : b ≤ N ^ j := by
  calc b = ∏ p ∈ b.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hbsq).symm
    _ ≤ ∏ _ ∈ b.primeFactors, N := Finset.prod_le_prod fun p hp ↦ (hpf p hp).2
    _ = N ^ j := by
        rw [Finset.prod_const, ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hbom]

private lemma sum_primesBand_inv_sq_le {K₀ N : ℕ} (hK₀ : 1 ≤ K₀) :
    ∑ p ∈ primesBand K₀ N, ((p : ℝ) ^ 2)⁻¹ ≤ (K₀ : ℝ)⁻¹ := by
  have hsub : primesBand K₀ N ⊆ Finset.Icc (K₀ + 1) N := fun p hp ↦ by
    obtain ⟨h1, h2, _⟩ := mem_primesBand.mp hp
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  calc ∑ p ∈ primesBand K₀ N, ((p : ℝ) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N, ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (((K₀ + 1 : ℕ) : ℝ) - 1)⁻¹ := sum_Icc_inv_sq_le (by omega)
    _ = (K₀ : ℝ)⁻¹ := by push_cast; ring

private lemma mem_sqfreeBand_div {m p j K₀ N : ℕ} (hj : 1 ≤ j)
    (hm : m ∈ sqfreeBandOmegaSet j K₀ N) (hp_pr : p.Prime) (hpm : p ∣ m) :
    m / p ∈ sqfreeBandOmegaSet (j - 1) K₀ N ∧ p ∈ primesBand K₀ N := by
  simp only [sqfreeBandOmegaSet, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  obtain ⟨⟨hm1, _⟩, hmsq, hmom, hpf⟩ := hm
  have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
  have hsq' : Squarefree (p * (m / p)) := hmul.symm ▸ hmsq
  have hcop : p.Coprime (m / p) := Nat.coprime_of_squarefree_mul hsq'
  have hb1 : 1 ≤ m / p := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hbom : ArithmeticFunction.cardDistinctFactors (m / p) = j - 1 := by
    have hc := ArithmeticFunction.cardDistinctFactors_mul hcop
    rw [hmul, ArithmeticFunction.cardDistinctFactors_apply_prime hp_pr] at hc; omega
  have hpf_b : ∀ q ∈ (m / p).primeFactors, K₀ < q ∧ q ≤ N := fun q hq ↦ by
    rw [Nat.mem_primeFactors] at hq
    exact hpf q (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1.trans (Nat.div_dvd_of_dvd hpm), by omega⟩)
  have hpb := hpf p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpm, by omega⟩)
  exact ⟨⟨⟨hb1, sqfreeBand_le_pow hsq'.of_mul_right hbom hpf_b⟩, hsq'.of_mul_right, hbom, hpf_b⟩,
    mem_primesBand.mpr ⟨hpb.1, hpb.2, hp_pr⟩⟩

private lemma sqfreeBandOmegaSet_zero (K₀ N : ℕ) : sqfreeBandOmegaSet 0 K₀ N = {1} := by
  ext m
  simp only [sqfreeBandOmegaSet, pow_zero, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton,
    ArithmeticFunction.cardDistinctFactors_eq_zero]
  exact ⟨fun ⟨⟨_, _⟩, _, _, _⟩ ↦ by omega,
    by rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, le_rfl, by simp⟩⟩

private lemma factorial_mul_sum_sqfreeBand_inv_le : ∀ j K₀ N : ℕ,
    (j.factorial : ℝ) * ∑ b ∈ sqfreeBandOmegaSet j K₀ N, (b : ℝ)⁻¹ ≤
      (∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹) ^ j
  | 0, K₀, N => by simp [sqfreeBandOmegaSet_zero]
  | j + 1, K₀, N => by
    set S := (sqfreeBandOmegaSet (j + 1) K₀ N ×ˢ primesBand K₀ N).filter (fun mp ↦ mp.2 ∣ mp.1)
    have hstep : ((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 1) K₀ N, (m : ℝ)⁻¹ ≤
        (∑ b ∈ sqfreeBandOmegaSet j K₀ N, (b : ℝ)⁻¹) * ∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹ := by
      have hlhs : ((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 1) K₀ N, (m : ℝ)⁻¹ =
          ∑ mp ∈ S, (mp.1 : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        simp only [S, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hpf : (primesBand K₀ N).filter (fun p ↦ p ∣ m) = m.primeFactors := by
          ext p; simp only [Finset.mem_filter, mem_primesBand, Nat.mem_primeFactors]
          simp only [sqfreeBandOmegaSet, Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨fun ⟨⟨_, _, hpr⟩, hpm⟩ ↦ ⟨hpr, hpm, by omega⟩, fun ⟨hpr, hpm, hm0⟩ ↦
            let hb := hm.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpm, hm0⟩)
            ⟨⟨hb.1, hb.2, hpr⟩, hpm⟩⟩
        rw [← Finset.sum_filter, hpf, Finset.sum_const, nsmul_eq_mul,
          ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
          (Finset.mem_filter.mp hm).2.2.1]
      let ψ : ℕ × ℕ → ℕ × ℕ := fun mp ↦ (mp.1 / mp.2, mp.2)
      have hmaps : ∀ mp ∈ S, ψ mp ∈ sqfreeBandOmegaSet j K₀ N ×ˢ primesBand K₀ N := by
        rintro ⟨m, p⟩ hmp
        obtain ⟨⟨hm_mem, hp_mem⟩, hpm⟩ := (Finset.mem_filter.mp hmp).imp_left Finset.mem_product.mp
        have hdiv := (mem_sqfreeBand_div (Nat.succ_pos j) hm_mem
          (mem_primesBand.mp hp_mem).2.2 hpm).1
        rw [Nat.succ_sub_one] at hdiv
        exact Finset.mem_product.mpr ⟨hdiv, hp_mem⟩
      have hinj : ∀ mp₁ ∈ S, ∀ mp₂ ∈ S, ψ mp₁ = ψ mp₂ → mp₁ = mp₂ := by
        rintro ⟨m₁, p₁⟩ h₁ ⟨m₂, p₂⟩ h₂ heq
        obtain ⟨hb_eq, rfl⟩ := Prod.mk.inj heq
        exact Prod.ext
          (by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2, hb_eq,
                Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2]) rfl
      let g : ℕ × ℕ → ℝ := fun bp ↦ (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
      calc ((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 1) K₀ N, (m : ℝ)⁻¹
          = ∑ mp ∈ S, g (ψ mp) := by
            rw [hlhs]; refine Finset.sum_congr rfl fun ⟨m, p⟩ hmp ↦ ?_
            have hmul : (p : ℝ) * ((m / p : ℕ) : ℝ) = m := by
              exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hmp).2
            simp only [g, ψ, ← hmul, mul_inv, mul_comm]
        _ = ∑ bp ∈ S.image ψ, g bp := (Finset.sum_image hinj).symm
        _ ≤ ∑ bp ∈ sqfreeBandOmegaSet j K₀ N ×ˢ primesBand K₀ N, g bp :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun _ _ _ ↦ by positivity
        _ = (∑ b ∈ sqfreeBandOmegaSet j K₀ N, (b : ℝ)⁻¹) * ∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹ := by
            simp only [g, Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have ih := factorial_mul_sum_sqfreeBand_inv_le j K₀ N
    have hP_nn : 0 ≤ ∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc ((j + 1).factorial : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 1) K₀ N, (m : ℝ)⁻¹
        = (j.factorial : ℝ) *
            (((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 1) K₀ N, (m : ℝ)⁻¹) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (j.factorial : ℝ) *
            ((∑ b ∈ sqfreeBandOmegaSet j K₀ N, (b : ℝ)⁻¹) * ∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((j.factorial : ℝ) * ∑ b ∈ sqfreeBandOmegaSet j K₀ N, (b : ℝ)⁻¹) *
            ∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹ := by ring
      _ ≤ (∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹) ^ j * ∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right ih hP_nn
      _ = (∑ p ∈ primesBand K₀ N, (p : ℝ)⁻¹) ^ (j + 1) := (pow_succ _ _).symm

private lemma factorial_mul_sum_sqfreeBand_inv_ge : ∀ j N : ℕ,
    (∑ p ∈ primesBand 200 N, (p : ℝ)⁻¹) ^ j -
      (1 / 100 : ℝ) * ((j * (j - 1) : ℕ) : ℝ) * (∑ p ∈ primesBand 200 N, (p : ℝ)⁻¹) ^ (j - 2) ≤
      (j.factorial : ℝ) * ∑ b ∈ sqfreeBandOmegaSet j 200 N, (b : ℝ)⁻¹
  | 0, N => by simp [sqfreeBandOmegaSet_zero]
  | 1, N => by
    have hset : sqfreeBandOmegaSet 1 200 N = primesBand 200 N := by
      ext m
      simp only [sqfreeBandOmegaSet, pow_one, Finset.mem_filter, Finset.mem_Icc,
        mem_primesBand, ArithmeticFunction.cardDistinctFactors_eq_one_iff]
      refine ⟨fun ⟨⟨_, hmN⟩, hsq, hpp, hpf⟩ ↦ ?_, fun ⟨hmK, hmN, hpr⟩ ↦ ?_⟩
      · have hpr := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq, hpp⟩
        exact ⟨(hpf m (hpr.primeFactors.symm ▸ Finset.mem_singleton_self m)).1, hmN, hpr⟩
      · obtain ⟨hsq, hpp⟩ := Nat.squarefree_and_prime_pow_iff_prime.mpr hpr
        exact ⟨⟨hpr.one_le, hmN⟩, hsq, hpp, fun q hq ↦ by
          rw [hpr.primeFactors, Finset.mem_singleton] at hq; subst hq; exact ⟨hmK, hmN⟩⟩
    simp [hset]
  | j + 2, N => by
    set P := ∑ p ∈ primesBand 200 N, (p : ℝ)⁻¹
    have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hstep :
        (∑ b ∈ sqfreeBandOmegaSet (j + 1) 200 N, (b : ℝ)⁻¹) * P -
          (1 / 100 : ℝ) * ∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹ ≤
          ((j + 2 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 2) 200 N, (m : ℝ)⁻¹ := by
      set S_all := sqfreeBandOmegaSet (j + 1) 200 N ×ˢ primesBand 200 N
      set Good := S_all.filter (fun bp ↦ ¬bp.2 ∣ bp.1)
      set Bad := S_all.filter (fun bp ↦ bp.2 ∣ bp.1)
      have hsplit : (∑ b ∈ sqfreeBandOmegaSet (j + 1) 200 N, (b : ℝ)⁻¹) * P =
          ∑ bp ∈ Good, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ +
          ∑ bp ∈ Bad, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ := by
        have hprod : (∑ b ∈ sqfreeBandOmegaSet (j + 1) 200 N, (b : ℝ)⁻¹) * P =
            ∑ bp ∈ S_all, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ := by
          rw [Finset.sum_product, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
        rw [hprod, ← Finset.sum_filter_add_sum_filter_not S_all (fun bp ↦ bp.2 ∣ bp.1), add_comm]
      have hgood_le : ∑ bp ∈ Good, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ ≤
          ((j + 2 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 2) 200 N, (m : ℝ)⁻¹ := by
        have hrhs : ((j + 2 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 2) 200 N, (m : ℝ)⁻¹ =
            ∑ x ∈ (sqfreeBandOmegaSet (j + 2) 200 N).sigma (fun m ↦ m.primeFactors),
              (x.1 : ℝ)⁻¹ := by
          rw [Finset.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          dsimp only; rw [Finset.sum_const, nsmul_eq_mul,
            ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
            (Finset.mem_filter.mp hm).2.2.1]
        let f : ℕ × ℕ → (m : ℕ) × (fun _ ↦ ℕ) m := fun bp ↦ ⟨bp.2 * bp.1, bp.2⟩
        have hmaps : ∀ bp ∈ Good, f bp ∈
            (sqfreeBandOmegaSet (j + 2) 200 N).sigma (fun m ↦ m.primeFactors) := by
          rintro ⟨b, p⟩ hbp
          simp only [Good, S_all, sqfreeBandOmegaSet, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, mem_primesBand, Finset.mem_sigma, f] at hbp ⊢
          obtain ⟨⟨⟨⟨hb1, _⟩, hbsq, hbom, hpf⟩, hpK, hpN, hp_pr⟩, hnpb⟩ := hbp
          have hcop : p.Coprime b := hp_pr.coprime_iff_not_dvd.mpr hnpb
          have hmsq : Squarefree (p * b) := (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, hbsq⟩
          have hmom : ArithmeticFunction.cardDistinctFactors (p * b) = j + 2 := by
            have hm := ArithmeticFunction.cardDistinctFactors_mul hcop
            rw [ArithmeticFunction.cardDistinctFactors_apply_prime hp_pr, hbom] at hm; omega
          have hpf_m : ∀ q ∈ (p * b).primeFactors, 200 < q ∧ q ≤ N := fun q hq ↦ by
            rw [Nat.mem_primeFactors] at hq
            rcases hq.1.dvd_mul.mp hq.2.1 with hqp | hqb
            · rw [(Nat.prime_dvd_prime_iff_eq hq.1 hp_pr).mp hqp]; exact ⟨hpK, hpN⟩
            · exact hpf q (Nat.mem_primeFactors.mpr ⟨hq.1, hqb, by omega⟩)
          have hne : p * b ≠ 0 := mul_ne_zero hp_pr.ne_zero (by omega)
          refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hne, sqfreeBand_le_pow hmsq hmom hpf_m⟩,
            hmsq, hmom, hpf_m⟩, Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_right p b, hne⟩⟩
        have hinj : ∀ bp₁ ∈ Good, ∀ bp₂ ∈ Good, f bp₁ = f bp₂ → bp₁ = bp₂ := by
          rintro ⟨b₁, p₁⟩ h₁ ⟨b₂, p₂⟩ _ heq
          obtain ⟨hmul_eq, hp_eq⟩ := Sigma.mk.inj_iff.mp heq
          have hp_eq' : p₁ = p₂ := eq_of_heq hp_eq; subst hp_eq'
          have hp_pos : 0 < p₁ :=
            (mem_primesBand.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2).2.2.pos
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp_pos hmul_eq) rfl
        let g : (m : ℕ) × (fun _ ↦ ℕ) m → ℝ := fun x ↦ (x.1 : ℝ)⁻¹
        calc ∑ bp ∈ Good, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
            = ∑ bp ∈ Good, g (f bp) := Finset.sum_congr rfl fun ⟨b, p⟩ _ ↦ by
                simp only [g, f, Nat.cast_mul, mul_inv, mul_comm]
          _ = ∑ x ∈ Good.image f, g x := (Finset.sum_image hinj).symm
          _ ≤ ∑ x ∈ (sqfreeBandOmegaSet (j + 2) 200 N).sigma (fun m ↦ m.primeFactors), g x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                fun _ _ _ ↦ by positivity
          _ = ((j + 2 : ℕ) : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 2) 200 N, (m : ℝ)⁻¹ := hrhs.symm
      have hbad_le : ∑ bp ∈ Bad, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ ≤
          (1 / 100 : ℝ) * ∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹ := by
        let ψ : ℕ × ℕ → ℕ × ℕ := fun bp ↦ (bp.1 / bp.2, bp.2)
        set Target := sqfreeBandOmegaSet j 200 N ×ˢ primesBand 200 N
        have hmaps : ∀ bp ∈ Bad, ψ bp ∈ Target := by
          rintro ⟨b, p⟩ hbp
          obtain ⟨⟨hb_mem, hp_mem⟩, hpb⟩ :=
            (Finset.mem_filter.mp hbp).imp_left Finset.mem_product.mp
          have hdiv := (mem_sqfreeBand_div (Nat.succ_pos j) hb_mem
            (mem_primesBand.mp hp_mem).2.2 hpb).1
          rw [Nat.succ_sub_one] at hdiv
          exact Finset.mem_product.mpr ⟨hdiv, hp_mem⟩
        have hinj : ∀ bp₁ ∈ Bad, ∀ bp₂ ∈ Bad, ψ bp₁ = ψ bp₂ → bp₁ = bp₂ := by
          rintro ⟨b₁, p₁⟩ h₁ ⟨b₂, p₂⟩ h₂ heq
          obtain ⟨hd_eq, rfl⟩ := Prod.mk.inj heq
          exact Prod.ext
            (by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2, hd_eq,
                  Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2]) rfl
        let h : ℕ × ℕ → ℝ := fun dp ↦ (dp.1 : ℝ)⁻¹ * ((dp.2 : ℝ) ^ 2)⁻¹
        calc ∑ bp ∈ Bad, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
            = ∑ bp ∈ Bad, h (ψ bp) := Finset.sum_congr rfl fun ⟨b, p⟩ hbp ↦ by
                have hmul : (p : ℝ) * ((b / p : ℕ) : ℝ) = b := by
                  exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hbp).2
                simp only [h, ψ, ← hmul]; ring
          _ = ∑ dp ∈ Bad.image ψ, h dp := (Finset.sum_image hinj).symm
          _ ≤ ∑ dp ∈ Target, h dp :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                fun _ _ _ ↦ by positivity
          _ = (∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹) *
                ∑ p ∈ primesBand 200 N, ((p : ℝ) ^ 2)⁻¹ := by
              simp only [Target, h, Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / 100 : ℝ) * ∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹ := by
              have hnn : 0 ≤ ∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹ :=
                Finset.sum_nonneg fun _ _ ↦ by positivity
              have hsq_le : ∑ p ∈ primesBand 200 N, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 100 :=
                (sum_primesBand_inv_sq_le (by omega)).trans (by norm_num)
              linarith [mul_le_mul_of_nonneg_left hsq_le hnn]
      linarith
    have ih1 := factorial_mul_sum_sqfreeBand_inv_ge (j + 1) N
    have hup := factorial_mul_sum_sqfreeBand_inv_le j 200 N
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (j + 1).factorial)
    have hfac1 : ((j + 2).factorial : ℝ) = ((j + 1).factorial : ℝ) * ((j + 2 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; ring
    have hfac2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hstep_fac : ((j + 1).factorial : ℝ) *
          (∑ b ∈ sqfreeBandOmegaSet (j + 1) 200 N, (b : ℝ)⁻¹) * P -
          (1 / 100 : ℝ) * ((j + 1 : ℕ) : ℝ) *
            ((j.factorial : ℝ) * ∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹) ≤
          ((j + 2).factorial : ℝ) * ∑ m ∈ sqfreeBandOmegaSet (j + 2) 200 N, (m : ℝ)⁻¹ := by
      have hl : ((j + 1).factorial : ℝ) *
            (∑ b ∈ sqfreeBandOmegaSet (j + 1) 200 N, (b : ℝ)⁻¹) * P -
            (1 / 100 : ℝ) * ((j + 1 : ℕ) : ℝ) *
              ((j.factorial : ℝ) * ∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹) =
          ((j + 1).factorial : ℝ) * ((∑ b ∈ sqfreeBandOmegaSet (j + 1) 200 N, (b : ℝ)⁻¹) * P -
            (1 / 100 : ℝ) * ∑ d ∈ sqfreeBandOmegaSet j 200 N, (d : ℝ)⁻¹) := by
        rw [hfac2]; ring
      rw [hl]; exact hmul.trans_eq (by rw [hfac1]; ring)
    have hterm1 : P ^ (j + 2) - (1 / 100 : ℝ) * (((j + 1) * j : ℕ) : ℝ) * P ^ j ≤
        ((j + 1).factorial : ℝ) * (∑ b ∈ sqfreeBandOmegaSet (j + 1) 200 N, (b : ℝ)⁻¹) * P := by
      have hmulP := mul_le_mul_of_nonneg_right ih1 hP_nn
      cases j with
      | zero => simpa [pow_two] using hmulP
      | succ j' =>
        rw [show j' + 1 + 1 - 1 = j' + 1 by omega, show j' + 1 + 1 - 2 = j' by omega] at hmulP
        have hrew : P ^ (j' + 1 + 2) -
              (1 / 100 : ℝ) * (((j' + 1 + 1) * (j' + 1) : ℕ) : ℝ) * P ^ (j' + 1) =
            (P ^ (j' + 1 + 1) -
              (1 / 100 : ℝ) * (((j' + 1 + 1) * (j' + 1) : ℕ) : ℝ) * P ^ j') * P := by
          rw [sub_mul, ← pow_succ, mul_assoc ((1 / 100 : ℝ) * _), ← pow_succ]
        rw [hrew]; simpa [mul_assoc] using hmulP
    have hterm2 := mul_le_mul_of_nonneg_left hup
      (by positivity : 0 ≤ (1 / 100 : ℝ) * ((j + 1 : ℕ) : ℝ))
    have hcoeff : (((j + 1) * j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) ≤
        (((j + 2) * (j + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hcomb : (1 / 100 : ℝ) * (((j + 1) * j : ℕ) : ℝ) * P ^ j +
          (1 / 100 : ℝ) * ((j + 1 : ℕ) : ℝ) * P ^ j ≤
          (1 / 100 : ℝ) * (((j + 2) * (j + 1) : ℕ) : ℝ) * P ^ j := by
      nlinarith [mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hP_nn j)]
    rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
    linarith

private lemma sum_sqfreeBand_log_div_le {j K₀ N : ℕ} (hj : 1 ≤ j) :
    ∑ b ∈ sqfreeBandOmegaSet j K₀ N, Real.log (b : ℝ) * (b : ℝ)⁻¹ ≤
      (∑ p ∈ primesBand K₀ N, Real.log (p : ℝ) / (p : ℝ)) *
        ∑ d ∈ sqfreeBandOmegaSet (j - 1) K₀ N, (d : ℝ)⁻¹ := by
  set S := (sqfreeBandOmegaSet j K₀ N ×ˢ primesBand K₀ N).filter (fun bp ↦ bp.2 ∣ bp.1)
  have hlhs : ∑ b ∈ sqfreeBandOmegaSet j K₀ N, Real.log (b : ℝ) * (b : ℝ)⁻¹ =
      ∑ bp ∈ S, Real.log (bp.2 : ℝ) * (bp.1 : ℝ)⁻¹ := by
    simp only [S, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [sqfreeBandOmegaSet, Finset.mem_filter, Finset.mem_Icc] at hb
    have hpf : (primesBand K₀ N).filter (fun p ↦ p ∣ b) = b.primeFactors := by
      ext p; simp only [Finset.mem_filter, mem_primesBand, Nat.mem_primeFactors]
      exact ⟨fun ⟨⟨_, _, hpr⟩, hpb⟩ ↦ ⟨hpr, hpb, by omega⟩, fun ⟨hpr, hpb, hb0⟩ ↦
        let hp := hb.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, hb0⟩)
        ⟨⟨hp.1, hp.2, hpr⟩, hpb⟩⟩
    have hlog : Real.log (b : ℝ) = ∑ p ∈ b.primeFactors, Real.log (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hb.2.1]
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp; exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Finset.sum_filter, hpf, hlog, Finset.sum_mul]
  let ψ : ℕ × ℕ → ℕ × ℕ := fun bp ↦ (bp.1 / bp.2, bp.2)
  set Target := sqfreeBandOmegaSet (j - 1) K₀ N ×ˢ primesBand K₀ N
  have hmaps : ∀ bp ∈ S, ψ bp ∈ Target := by
    rintro ⟨b, p⟩ hbp
    obtain ⟨⟨hb_mem, hp_mem⟩, hpb⟩ := (Finset.mem_filter.mp hbp).imp_left Finset.mem_product.mp
    exact Finset.mem_product.mpr
      ⟨(mem_sqfreeBand_div hj hb_mem (mem_primesBand.mp hp_mem).2.2 hpb).1, hp_mem⟩
  have hinj : ∀ bp₁ ∈ S, ∀ bp₂ ∈ S, ψ bp₁ = ψ bp₂ → bp₁ = bp₂ := by
    rintro ⟨b₁, p₁⟩ h₁ ⟨b₂, p₂⟩ h₂ heq
    obtain ⟨hd_eq, rfl⟩ := Prod.mk.inj heq
    exact Prod.ext
      (by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2, hd_eq,
            Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2]) rfl
  let g : ℕ × ℕ → ℝ := fun dp ↦ (dp.1 : ℝ)⁻¹ * (Real.log (dp.2 : ℝ) / (dp.2 : ℝ))
  calc ∑ b ∈ sqfreeBandOmegaSet j K₀ N, Real.log (b : ℝ) * (b : ℝ)⁻¹
      = ∑ bp ∈ S, g (ψ bp) := by
        rw [hlhs]; refine Finset.sum_congr rfl fun ⟨b, p⟩ hbp ↦ ?_
        have hmul : (p : ℝ) * ((b / p : ℕ) : ℝ) = b := by
          exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hbp).2
        simp only [g, ψ, ← hmul]; ring
    _ = ∑ dp ∈ S.image ψ, g dp := (Finset.sum_image hinj).symm
    _ ≤ ∑ dp ∈ Target, g dp := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun ⟨_, p⟩ hdp _ ↦ mul_nonneg (by positivity) (div_nonneg
            (Real.log_nonneg (by
              exact_mod_cast (mem_primesBand.mp (Finset.mem_product.mp hdp).2).2.2.one_le))
            (by positivity))
    _ = (∑ p ∈ primesBand K₀ N, Real.log (p : ℝ) / (p : ℝ)) *
          ∑ d ∈ sqfreeBandOmegaSet (j - 1) K₀ N, (d : ℝ)⁻¹ := by
        rw [mul_comm]; simp only [Target, g, Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma factorial_mul_sum_sqfreeOmegaSet_inv_ge_band {j : ℕ} (hj1 : 1 ≤ j)
    {y : ℝ} (hy : 729 ≤ y)
    {P : ℝ} (hP_eq : P = ∑ p ∈ primesBand 200 ⌊y ^ ((1 : ℝ) / 6)⌋₊, (p : ℝ)⁻¹)
    (hP_ge : 20 ≤ P) (hj_le_P : (j : ℝ) ≤ (27 / 10 : ℝ) * P) (hlog_y_ge : 350 ≤ Real.log y) :
    (3 / 10 : ℝ) * P ^ j ≤
      (j.factorial : ℝ) * ∑ b ∈ ArithmeticFunction.sqfreeOmegaSet j ⌊y⌋₊, (b : ℝ)⁻¹ := by
  set w := y ^ ((1 : ℝ) / 6)
  set N := ⌊w⌋₊
  have hy_pos : 0 < y := by linarith
  have hw_ge3 : 3 ≤ w := by
    have h729 : (3 : ℝ) = (729 : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), mul_one_div_cancel (by norm_num), Real.rpow_one]
    rw [h729]; exact Real.rpow_le_rpow (by norm_num) hy (by norm_num)
  have hlog_w_eq : Real.log w = Real.log y / 6 := by dsimp [w]; rw [Real.log_rpow hy_pos]; ring
  have hP_pos : 0 < P := by linarith
  have hband_ge : (9 / 10 : ℝ) * P ^ j ≤
      (j.factorial : ℝ) * ∑ b ∈ sqfreeBandOmegaSet j 200 N, (b : ℝ)⁻¹ := by
    have hge := factorial_mul_sum_sqfreeBand_inv_ge j N
    rw [← hP_eq] at hge
    refine le_trans ?_ hge
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp only [Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, sub_zero, pow_one]; linarith
    · have hP_pow : P ^ j = P ^ (j - 2) * P ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hj2]
      have hjj : ((j * (j - 1) : ℕ) : ℝ) ≤ 8 * P ^ 2 := by
        have h1 : ((j * (j - 1) : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
          exact (by exact_mod_cast Nat.mul_le_mul_left j (Nat.sub_le j 1) :
            ((j * (j - 1) : ℕ) : ℝ) ≤ (j : ℝ) * j).trans_eq (sq _).symm
        nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le_P 2]
      have hsub : (1 / 100 : ℝ) * ((j * (j - 1) : ℕ) : ℝ) * P ^ (j - 2) ≤ (1 / 10 : ℝ) * P ^ j := by
        rw [hP_pow]
        calc (1 / 100 : ℝ) * ((j * (j - 1) : ℕ) : ℝ) * P ^ (j - 2)
            ≤ ((1 / 10 : ℝ) * P ^ 2) * P ^ (j - 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hP_pos.le _)
          _ = (1 / 10 : ℝ) * (P ^ (j - 2) * P ^ 2) := by ring
      linarith
  set S_all := sqfreeBandOmegaSet j 200 N
  set S_le := S_all.filter (fun b : ℕ ↦ (b : ℝ) ≤ y)
  set S_gt := S_all.filter (fun b : ℕ ↦ ¬(b : ℝ) ≤ y)
  have hsplit : ∑ b ∈ S_all, (b : ℝ)⁻¹ = ∑ b ∈ S_le, (b : ℝ)⁻¹ + ∑ b ∈ S_gt, (b : ℝ)⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not S_all (fun b : ℕ ↦ (b : ℝ) ≤ y) _).symm
  have htail : (j.factorial : ℝ) * ∑ b ∈ S_gt, (b : ℝ)⁻¹ ≤ (3 / 5 : ℝ) * P ^ j := by
    have hlog_y_pos : 0 < Real.log y := by linarith
    have hmarkov : Real.log y * ∑ b ∈ S_gt, (b : ℝ)⁻¹ ≤
        ∑ b ∈ S_all, Real.log (b : ℝ) * (b : ℝ)⁻¹ := by
      calc Real.log y * ∑ b ∈ S_gt, (b : ℝ)⁻¹
          = ∑ b ∈ S_gt, Real.log y * (b : ℝ)⁻¹ := Finset.mul_sum _ _ _
        _ ≤ ∑ b ∈ S_gt, Real.log (b : ℝ) * (b : ℝ)⁻¹ := Finset.sum_le_sum fun b hb ↦
            mul_le_mul_of_nonneg_right
              (Real.log_le_log hy_pos (lt_of_not_ge (Finset.mem_filter.mp hb).2).le) (by positivity)
        _ ≤ ∑ b ∈ S_all, Real.log (b : ℝ) * (b : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b hb _ ↦ by
              simp only [S_all, sqfreeBandOmegaSet, Finset.mem_filter, Finset.mem_Icc] at hb
              exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hb.1.1)) (by positivity)
    have hlog_p_le : ∑ p ∈ primesBand 200 N, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log w + 7 := by
      have hsub_p : primesBand 200 N ⊆ Nat.primesLE N := fun p hp ↦
        let ⟨_, h2, h3⟩ := mem_primesBand.mp hp; Nat.mem_primesLE.mpr ⟨h2, h3⟩
      have h1 : ∑ p ∈ primesBand 200 N, Real.log (p : ℝ) / (p : ℝ) ≤
          ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun p hp _ ↦
          div_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by
            exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)) (Nat.cast_nonneg p)
      have h2 :=
        (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le (x := w) (by linarith))).2
      linarith
    have hfac_prev := factorial_mul_sum_sqfreeBand_inv_le (j - 1) 200 N
    rw [← hP_eq] at hfac_prev
    have hsum_log := sum_sqfreeBand_log_div_le (K₀ := 200) (N := N) hj1
    have hfac_eq : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1; simp [Nat.factorial_succ, mul_comm]
    have hlogw7_nn : 0 ≤ Real.log w + 7 := by linarith [Real.log_nonneg (by linarith : 1 ≤ w)]
    have h1 : Real.log y * ((j.factorial : ℝ) * ∑ b ∈ S_gt, (b : ℝ)⁻¹) ≤
        (j : ℝ) * (Real.log w + 7) * P ^ (j - 1) := by
      calc Real.log y * ((j.factorial : ℝ) * ∑ b ∈ S_gt, (b : ℝ)⁻¹)
          = (j.factorial : ℝ) * (Real.log y * ∑ b ∈ S_gt, (b : ℝ)⁻¹) := by ring
        _ ≤ (j.factorial : ℝ) * ∑ b ∈ S_all, Real.log (b : ℝ) * (b : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg _)
        _ ≤ (j.factorial : ℝ) * ((∑ p ∈ primesBand 200 N, Real.log (p : ℝ) / (p : ℝ)) *
              ∑ d ∈ sqfreeBandOmegaSet (j - 1) 200 N, (d : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg _)
        _ = (j : ℝ) * (∑ p ∈ primesBand 200 N, Real.log (p : ℝ) / (p : ℝ)) *
              (((j - 1).factorial : ℝ) * ∑ d ∈ sqfreeBandOmegaSet (j - 1) 200 N, (d : ℝ)⁻¹) := by
            rw [hfac_eq]; ring
        _ ≤ (j : ℝ) * (Real.log w + 7) * P ^ (j - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog_p_le (Nat.cast_nonneg j)) hfac_prev
              (by positivity) (mul_nonneg (Nat.cast_nonneg j) hlogw7_nn)
    have hP_pow1 : P ^ j = P * P ^ (j - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1; simp [pow_succ']
    have h2 : (j : ℝ) * (Real.log w + 7) * P ^ (j - 1) ≤ Real.log y * ((3 / 5 : ℝ) * P ^ j) := by
      rw [hP_pow1, hlog_w_eq]
      have hcoef : (j : ℝ) * (Real.log y / 6 + 7) ≤ (3 / 5 : ℝ) * Real.log y * P := by
        have h := mul_le_mul hj_le_P (by linarith : Real.log y / 6 + 7 ≤ Real.log y / 5)
          (by linarith) (by positivity)
        have hlin : (27 / 10 : ℝ) * P * (Real.log y / 5) ≤ (3 / 5 : ℝ) * Real.log y * P := by
          have hPlog : 0 ≤ P * Real.log y := mul_nonneg hP_pos.le hlog_y_pos.le
          nlinarith
        exact h.trans hlin
      calc (j : ℝ) * (Real.log y / 6 + 7) * P ^ (j - 1)
          ≤ ((3 / 5 : ℝ) * Real.log y * P) * P ^ (j - 1) :=
            mul_le_mul_of_nonneg_right hcoef (pow_nonneg hP_pos.le _)
        _ = Real.log y * ((3 / 5 : ℝ) * (P * P ^ (j - 1))) := by ring
    exact le_of_mul_le_mul_left (h1.trans h2) hlog_y_pos
  have hsub_om : S_le ⊆ ArithmeticFunction.sqfreeOmegaSet j ⌊y⌋₊ := fun b hb ↦ by
    obtain ⟨hb_all, hby⟩ := Finset.mem_filter.mp hb
    simp only [S_all, sqfreeBandOmegaSet, Finset.mem_filter, Finset.mem_Icc] at hb_all
    exact ArithmeticFunction.mem_sqfreeOmegaSet.mpr
      ⟨hb_all.1.1, (Nat.le_floor_iff hy_pos.le).mpr hby, hb_all.2.1, hb_all.2.2.1⟩
  have hle_fac : (j.factorial : ℝ) * ∑ b ∈ S_le, (b : ℝ)⁻¹ ≤
      (j.factorial : ℝ) * ∑ b ∈ ArithmeticFunction.sqfreeOmegaSet j ⌊y⌋₊, (b : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_om fun (_ : ℕ) _ _ ↦ by positivity)
      (Nat.cast_nonneg j.factorial)
  rw [hsplit, mul_add] at hband_ge
  linarith

/-- Uniform Sathe–Selberg lower bound on `omegaShell m x` for all sufficiently large $x \ge x_1$
and all integers $2 \le m \le 2 \log\log x$. -/
theorem exists_uniform_omegaShell_lower_bound :
    ∃ x₁ c₁ : ℝ, 16 ≤ x₁ ∧ 0 < c₁ ∧
      ∀ (x : ℝ) (m : ℕ), x₁ ≤ x → 2 ≤ m → (m : ℝ) ≤ 2 * Real.log (Real.log x) →
        c₁ * (x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
          ((m - 1).factorial : ℝ)) ≤ ((omegaShell m x).card : ℝ) := by
  have htheta_ev : ∀ᶠ t : ℝ in atTop, (3 / 4 : ℝ) * t ≤ Chebyshev.theta t := by
    have hlim : Tendsto (fun t : ℝ ↦ Chebyshev.theta t / t) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one
        (eventually_ge_atTop (2 : ℝ) |>.mono fun t ht ↦ by linarith)).mp
        ArithmeticFunction.theta_isEquivalent_id
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
    filter_upwards [eventually_ge_atTop (max M₀ 2)] with t ht
    have hd := (hM₀ t ((le_max_left M₀ 2).trans ht)).le
    rw [Real.dist_eq, abs_le] at hd
    exact (le_div_iff₀ (by linarith [le_max_right M₀ 2])).mp (by linarith)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp htheta_ev
  set X₀ := max 2 A₀
  have hX₀ : 2 ≤ X₀ := le_max_left _ _
  have hX₀_pos : 0 < X₀ := by linarith
  have htheta : ∀ t : ℝ, X₀ ≤ t → (3 / 4 : ℝ) * t ≤ Chebyshev.theta t :=
    fun t ht ↦ hA₀ t ((le_max_right 2 A₀).trans ht)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := ArithmeticFunction.exists_sum_primesLE_log_div_sq_le
  obtain ⟨B, hB0, hB⟩ := ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le
  set S₂₀₀ : ℝ := ∑ p ∈ Nat.primesLE 200, (p : ℝ)⁻¹
  have hS₂₀₀_nn : 0 ≤ S₂₀₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  set K_loss : ℝ := B + S₂₀₀ + 4
  have hK_loss_pos : 0 < K_loss := by dsimp [K_loss]; linarith
  set c_exp : ℝ := Real.exp (-4 * K_loss)
  have hc_exp_pos : 0 < c_exp := Real.exp_pos _
  set L_min : ℝ := max 40000 (max (4 * K_loss) ((10 * C₂ / c_exp + 1) ^ 2))
  set x₁ : ℝ := max 16 (max (729 * X₀) (Real.exp (max (2 * Real.log X₀ + 700) (Real.exp L_min))))
  refine ⟨x₁, (1 / 10 : ℝ) * c_exp, le_max_left _ _, by positivity, fun x m hx hm2 hm_le ↦ ?_⟩
  have hx_pos : 0 < x := by linarith [(le_max_left 16 _).trans hx]
  have hx_X₀ : 729 * X₀ ≤ x := (le_max_left _ _).trans ((le_max_right 16 _).trans hx)
  have hlog_x_ge : max (2 * Real.log X₀ + 700) (Real.exp L_min) ≤ Real.log x := by
    rw [← Real.log_exp (max (2 * Real.log X₀ + 700) (Real.exp L_min))]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ((le_max_right 16 _).trans hx))
  have hlog_x_X₀ : 2 * Real.log X₀ + 700 ≤ Real.log x := (le_max_left _ _).trans hlog_x_ge
  have hlog_x_pos : 0 < Real.log x := by linarith [Real.log_nonneg (by linarith : 1 ≤ X₀)]
  have hL_ge : L_min ≤ Real.log (Real.log x) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hlog_x_ge)
  set L := Real.log (Real.log x)
  have hL_40000 : 40000 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL_K : 4 * K_loss ≤ L := (le_max_left _ _).trans ((le_max_right 40000 _).trans hL_ge)
  have hL_C₂ : (10 * C₂ / c_exp + 1) ^ 2 ≤ L :=
    (le_max_right _ _).trans ((le_max_right 40000 _).trans hL_ge)
  set j := m - 1
  have hj1 : 1 ≤ j := by omega
  have hj_le : (j : ℝ) ≤ 2 * L := (by exact_mod_cast Nat.sub_le m 1 : (j : ℝ) ≤ m).trans hm_le
  set y := x / X₀
  have hy_729 : 729 ≤ y := (le_div_iff₀ hX₀_pos).mpr hx_X₀
  have hy_pos : 0 < y := by linarith
  have hlog_y_ge_half : Real.log x / 2 ≤ Real.log y := by
    rw [Real.log_div hx_pos.ne' hX₀_pos.ne']; linarith
  have hlog_y_350 : 350 ≤ Real.log y := by linarith [Real.log_nonneg (by linarith : 1 ≤ X₀)]
  set w := y ^ ((1 : ℝ) / 6)
  have hw_pos : 0 < w := by dsimp [w]; exact Real.rpow_pos_of_pos hy_pos _
  have hw_ge201 : 201 ≤ w := by
    have hlog_w : 350 / 6 ≤ Real.log w := by dsimp [w]; rw [Real.log_rpow hy_pos]; linarith
    have h201 : Real.log 201 ≤ 350 / 6 := by
      have hl := Real.log_le_log (by norm_num) (by norm_num : (201 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ))
      rw [Real.log_pow] at hl; norm_num at hl; linarith [Real.log_two_lt_d9]
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 201), ← Real.exp_log hw_pos]
    exact Real.exp_le_exp.mpr (h201.trans hlog_w)
  set P := ∑ p ∈ primesBand 200 ⌊w⌋₊, (p : ℝ)⁻¹
  have hP_sdiff : primesBand 200 ⌊w⌋₊ = Nat.primesLE ⌊w⌋₊ \ Nat.primesLE 200 := by
    ext p; simp only [mem_primesBand, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h3⟩, fun ⟨h4, _⟩ ↦ by omega⟩,
      fun ⟨⟨h2, h3⟩, hnot⟩ ↦ ⟨by by_contra hle; exact hnot ⟨by omega, h3⟩, h2, h3⟩⟩
  have hsub200 : Nat.primesLE 200 ⊆ Nat.primesLE ⌊w⌋₊ := fun p hp ↦
    let ⟨hp1, hp2⟩ := Nat.mem_primesLE.mp hp
    Nat.mem_primesLE.mpr ⟨hp1.trans (Nat.le_floor (by norm_num; linarith)), hp2⟩
  have hP_sub : P = (∑ p ∈ Nat.primesLE ⌊w⌋₊, (p : ℝ)⁻¹) - S₂₀₀ := by
    dsimp [P, S₂₀₀]; rw [hP_sdiff, Finset.sum_sdiff_eq_sub hsub200]
  have hll_w_ge : L - 4 ≤ Real.log (Real.log w) := by
    have h1 : Real.log x / 12 ≤ Real.log w := by dsimp [w]; rw [Real.log_rpow hy_pos]; linarith
    have hll := Real.log_le_log (by positivity) h1
    rw [Real.log_div hlog_x_pos.ne' (by norm_num)] at hll
    have hlog12 : Real.log 12 ≤ 4 := by
      have hl := Real.log_le_log (by norm_num) (by norm_num : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ))
      rw [Real.log_pow] at hl; norm_num at hl; linarith [Real.log_two_lt_d9]
    linarith
  have hP_ge_LK : L - K_loss ≤ P := by
    have hmert := (abs_le.mp (hB w (by linarith))).1
    dsimp [K_loss]; linarith [hP_sub, hll_w_ge]
  have hP_20 : 20 ≤ P := by linarith
  have hj_le_P : (j : ℝ) ≤ (27 / 10 : ℝ) * P := by linarith
  have hband := factorial_mul_sum_sqfreeOmegaSet_inv_ge_band hj1 hy_729 rfl hP_20 hj_le_P
    hlog_y_350
  dsimp only [y] at hband
  have hpow_ratio : c_exp * L ^ j ≤ P ^ j := by
    set u := K_loss / L
    have hu_half : u ≤ 1 / 2 := (div_le_iff₀ hL_pos).mpr (by linarith)
    have h1mu_pos : 0 < 1 - u := by linarith [div_pos hK_loss_pos hL_pos]
    have hlog_1mu : -2 * u ≤ Real.log (1 - u) := by
      have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_comm₀ h1mu_pos (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith [div_pos hK_loss_pos hL_pos]
      have hexp_u : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
      have hlog := Real.log_le_log (inv_pos.mpr h1mu_pos) (hinv_le.trans hexp_u)
      rw [Real.log_inv, Real.log_exp] at hlog; linarith
    have hexp_j : c_exp ≤ (1 - u) ^ j := by
      rw [← Real.exp_log (pow_pos h1mu_pos j), Real.log_pow]
      apply Real.exp_le_exp.mpr
      have hju : (j : ℝ) * u ≤ 2 * K_loss := by
        calc (j : ℝ) * (K_loss / L) ≤ (2 * L) * (K_loss / L) :=
              mul_le_mul_of_nonneg_right hj_le (div_pos hK_loss_pos hL_pos).le
          _ = 2 * K_loss := by field_simp [hL_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hlog_1mu (Nat.cast_nonneg j)]
    calc c_exp * L ^ j ≤ (1 - u) ^ j * L ^ j := mul_le_mul_of_nonneg_right hexp_j (by positivity)
      _ = ((1 - u) * L) ^ j := (mul_pow _ _ _).symm
      _ = (L - K_loss) ^ j := by
          rw [show (1 - u) * L = L - K_loss by dsimp [u]; field_simp [hL_pos.ne']]
      _ ≤ P ^ j := pow_le_pow_left₀ (by linarith) hP_ge_LK j
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
  have hrecip_ge : (3 / 10 : ℝ) * c_exp * (L ^ j / (j.factorial : ℝ)) ≤
      ∑ b ∈ ArithmeticFunction.sqfreeOmegaSet j ⌊x / X₀⌋₊, (b : ℝ)⁻¹ := by
    rw [show (3 / 10 : ℝ) * c_exp * (L ^ j / (j.factorial : ℝ)) =
        ((3 / 10 : ℝ) * c_exp * L ^ j) / (j.factorial : ℝ) by ring,
      div_le_iff₀ hfac_pos, mul_comm _ (j.factorial : ℝ)]
    have hmul_c : (3 / 10 : ℝ) * c_exp * L ^ j = (3 / 10 : ℝ) * (c_exp * L ^ j) := by ring
    rw [hmul_c]
    exact (mul_le_mul_of_nonneg_left hpow_ratio (by norm_num)).trans hband
  have htheta' : ∀ t : ℝ, X₀ ≤ t → (1 - 1 / 4 : ℝ) * t ≤ Chebyshev.theta t :=
    fun t ht ↦ by norm_num; exact htheta t ht
  have hsqf_log := ArithmeticFunction.sum_sqfreeOmegaSet_log_ge_of_theta_ge hX₀ htheta' hC₂ hm2
    (by linarith : 2 * X₀ ≤ x)
  have hsqrt_L : 10 * C₂ / c_exp + 1 ≤ √L := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 10 * C₂ / c_exp + 1)] using
      Real.sqrt_le_sqrt hL_C₂
  have hLj_ge : 10 * C₂ / c_exp ≤ L ^ j / (j.factorial : ℝ) :=
    (by linarith : 10 * C₂ / c_exp ≤ √L).trans
      (pow_div_factorial_ge_sqrt_of_le_two_mul hL_40000 hj1 hj_le)
  have hC₂_absorb : C₂ * x ≤ (1 / 10 : ℝ) * c_exp * x * (L ^ j / (j.factorial : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hLj_ge (by positivity : 0 ≤ (1 / 10 : ℝ) * c_exp * x)
    have h2 : (1 / 10 : ℝ) * c_exp * x * (10 * C₂ / c_exp) = C₂ * x := by
      field_simp [hc_exp_pos.ne']
    linarith
  have hmain_ge : (1 / 10 : ℝ) * c_exp * x * (L ^ j / (j.factorial : ℝ)) ≤
      ((ArithmeticFunction.sqfreeOmegaSet m ⌊x⌋₊).card : ℝ) * Real.log x := by
    have hmul := mul_le_mul_of_nonneg_left hrecip_ge (by positivity : 0 ≤ (3 / 4 : ℝ) * x)
    linarith [hsqf_log, hC₂_absorb,
      show 0 ≤ c_exp * x * (L ^ j / (j.factorial : ℝ)) by positivity]
  have hcard_le : ((ArithmeticFunction.sqfreeOmegaSet m ⌊x⌋₊).card : ℝ) ≤
      ((omegaShell m x).card : ℝ) := by
    have h1 : (ArithmeticFunction.sqfreeOmegaSet m ⌊x⌋₊).card =
        ArithmeticFunction.squarefreeCardDistinctFactorsCount m x := by
      rw [ArithmeticFunction.squarefreeCardDistinctFactorsCount_def]
      refine congrArg Finset.card (Finset.ext fun n ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_Icc,
        ArithmeticFunction.mem_sqfreeOmegaSet, and_assoc]
    rw [h1]; exact_mod_cast squarefreeCardDistinctFactorsCount_le_card_omegaShell m x
  have hgoal : (1 / 10 : ℝ) * c_exp * (x / Real.log x * L ^ j / (j.factorial : ℝ)) * Real.log x ≤
      ((omegaShell m x).card : ℝ) * Real.log x := by
    calc (1 / 10 : ℝ) * c_exp * (x / Real.log x * L ^ j / (j.factorial : ℝ)) * Real.log x
        = (1 / 10 : ℝ) * c_exp * x * (L ^ j / (j.factorial : ℝ)) := by
          field_simp [hlog_x_pos.ne', hfac_pos.ne']
      _ ≤ ((ArithmeticFunction.sqfreeOmegaSet m ⌊x⌋₊).card : ℝ) * Real.log x := hmain_ge
      _ ≤ ((omegaShell m x).card : ℝ) * Real.log x :=
          mul_le_mul_of_nonneg_right hcard_le hlog_x_pos.le
  exact le_of_mul_le_mul_right hgoal hlog_x_pos

end SteinhausMultiplicative

end

end
