module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.TwoStepPrime
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Pretentious Minor-Arc Bounds and Totient Estimates

Montgomery–Vaughan minor-arc bounds for twisted Dirichlet character exponential sums and
supporting elementary analytic estimates:
* Explicit Mertens-type upper bound on $d / \varphi(d)$ (`PaperLib.Nat.div_totient_le_log_log`).
* Discrete Abel partial summation on integer intervals (`PaperLib.Pretentious.abel_sum_Icc_eq`).
* Montgomery–Vaughan minor-arc harmonic exponential sum bound
  (`PaperLib.Pretentious.norm_sum_Icc_div_mul_stdExp_le_of_no_majorArc`).

## Main declarations

* `PaperLib.Nat.div_totient_le_log_log`
* `PaperLib.Pretentious.abel_sum_Icc_eq`
* `PaperLib.Pretentious.norm_sum_Icc_div_mul_stdExp_le_of_no_majorArc`
-/

public section

open scoped BigOperators ArithmeticFunction

namespace PaperLib

/-- Elementary Mertens upper bound on $d / \varphi(d)$: for $3 \le d$,
$(d : \mathbb{R}) / d.\mathrm{totient} \le 2^{21} \log(\log d)$. -/
theorem Nat.div_totient_le_log_log {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) / (d.totient : ℝ) ≤ (2 : ℝ) ^ 21 * Real.log (Real.log (d : ℝ)) := by
  have hd_pos : 0 < d := by omega
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  by_cases hd16 : d < 16
  · have htot1 : (1 : ℝ) ≤ d.totient := by
      exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hle_d : (d : ℝ) / (d.totient : ℝ) ≤ 15 := by
      calc (d : ℝ) / (d.totient : ℝ) ≤ d := div_le_self (Nat.cast_nonneg d) htot1
        _ ≤ 15 := by exact_mod_cast (by omega : d ≤ 15)
    have hlog3_gt : (1.039 : ℝ) < Real.log 3 := by
      have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hlogd_gt : (1.039 : ℝ) < Real.log d :=
      hlog3_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
    have hll_gt : (0.03 : ℝ) ≤ Real.log (Real.log d) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < Real.log d)
      have h2 : (Real.log d)⁻¹ ≤ 1 / 1.039 := by
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hlogd_gt.le
      linarith
    nlinarith
  · have hd_ge16 : 16 ≤ d := by omega
    have hlogd_gt : (2.77 : ℝ) < Real.log d := by
      have h1 := Real.log_le_log (by positivity)
        (show (2 : ℝ) ^ (4 : ℕ) ≤ d by exact_mod_cast hd_ge16)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    let Z : ℕ := ⌈Real.log (d : ℝ)⌉₊ + 2
    have hZ2 : 2 ≤ Z := by dsimp [Z]; omega
    have hZ_gt_log : Real.log (d : ℝ) ≤ (Z : ℝ) - 1 := by
      have := Nat.le_ceil (Real.log (d : ℝ)); dsimp [Z]; push_cast; linarith
    have hZ_le_sq : (Z : ℝ) ≤ (Real.log d) ^ 2 := by
      have hfl := Nat.ceil_lt_add_one
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d))
      dsimp [Z]; push_cast; nlinarith [sq_nonneg (Real.log d - 2.77)]
    rw [Nat.div_totient_eq_prod_primeFactors hd_pos.ne',
      ← Finset.prod_filter_mul_prod_filter_not d.primeFactors (· ≤ Z)]
    have hfac_nn {P : ℕ → Prop} [DecidablePred P] :
        ∀ p ∈ d.primeFactors.filter P, 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := fun p hp ↦ by
      have : (2 : ℝ) ≤ p :=
        by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      exact div_nonneg (by positivity) (by linarith)
    have hsmall : ∏ p ∈ d.primeFactors.filter (· ≤ Z), (p : ℝ) / ((p : ℝ) - 1) ≤
        Real.exp 10 * Real.log (Z : ℝ) := by
      have hpt : ∀ p ∈ d.primeFactors.filter (· ≤ Z),
          (p : ℝ) / ((p : ℝ) - 1) ≤
            Real.exp ((p : ℝ)⁻¹ + 2 / ((p : ℝ) * Real.sqrt p)) := fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        have hp_pos : (0 : ℝ) < p := by linarith
        have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ (1 + (p : ℝ)⁻¹) * (1 + 2 / (p : ℝ) ^ 2) := by
          rw [div_le_iff₀ (by linarith)]
          have hd' : ((p : ℝ) - 1) * ((1 + (p : ℝ)⁻¹) * (1 + 2 / (p : ℝ) ^ 2)) - p =
              ((p : ℝ) ^ 2 - 2) / (p : ℝ) ^ 3 := by field_simp [hp_pos.ne']; ring
          linarith [div_nonneg (by nlinarith : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 2) (pow_nonneg hp_pos.le 3)]
        have h2 : 2 / (p : ℝ) ^ 2 ≤ 2 / ((p : ℝ) * Real.sqrt p) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) (by
            rw [sq]; exact mul_le_mul_of_nonneg_left
              (Real.sqrt_le_iff.mpr ⟨hp_pos.le, by nlinarith⟩) hp_pos.le)
        have hstep : (1 + (p : ℝ)⁻¹) * (1 + 2 / (p : ℝ) ^ 2) ≤
            (1 + (p : ℝ)⁻¹) * (1 + 2 / ((p : ℝ) * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_left (by linarith [h2]) (by positivity)
        exact (h1.trans hstep).trans
          ((mul_le_mul (by simpa [add_comm] using Real.add_one_le_exp (p : ℝ)⁻¹)
            (by simpa [add_comm] using Real.add_one_le_exp (2 / ((p : ℝ) * Real.sqrt p)))
            (by positivity) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm)
      refine (Finset.prod_le_prod₀ hfac_nn hpt).trans ?_
      rw [← Real.exp_sum, Finset.sum_add_distrib]
      have hs1 : ∑ p ∈ d.primeFactors.filter (· ≤ Z), (p : ℝ)⁻¹ ≤
          Real.log (Real.log (Z : ℝ)) + 6 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primesLE.mpr
          ⟨(Finset.mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩)
          fun _ _ _ ↦ by positivity).trans (Nat.sum_primesLE_inv_le hZ2)
      have hs2 : ∑ p ∈ d.primeFactors.filter (· ≤ Z), 2 / ((p : ℝ) * Real.sqrt p) ≤ 4 := by
        have hsub : d.primeFactors.filter (· ≤ Z) ⊆ Finset.Icc 2 Z := fun p hp ↦
          Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le,
            (Finset.mem_filter.mp hp).2⟩
        refine (show _ ≤ ∑ m ∈ Finset.Icc 2 Z, 2 * (1 / ((m : ℝ) * Real.sqrt m)) by
          simpa [div_eq_mul_inv] using
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
        rw [← Finset.mul_sum]; linarith [Real.sum_Icc_two_inv_mul_sqrt_le Z]
      have hlogZ_pos : 0 < Real.log (Z : ℝ) :=
        Real.log_pos (lt_of_lt_of_le one_lt_two (by exact_mod_cast hZ2))
      exact (Real.exp_le_exp.mpr (by linarith : _ ≤ 10 + Real.log (Real.log (Z : ℝ)))).trans_eq
        (by rw [Real.exp_add, Real.exp_log hlogZ_pos])
    have hlarge : ∏ p ∈ d.primeFactors.filter (¬ · ≤ Z), (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp 2 := by
      have hd_log_pos : 0 < Real.log (d : ℝ) := by linarith
      have hpt : ∀ p ∈ d.primeFactors.filter (¬ · ≤ Z),
          (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (1 / Real.log (d : ℝ)) := fun p hp ↦ by
        have hpZ : Z < p := not_le.mp (Finset.mem_filter.mp hp).2
        have hp1 : Real.log (d : ℝ) ≤ (p : ℝ) - 1 := by
          linarith [hZ_gt_log, show (Z : ℝ) + 1 ≤ p by exact_mod_cast hpZ]
        rw [show (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) by
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring]
        exact (add_le_add_right (one_div_le_one_div_of_le hd_log_pos hp1) 1).trans
          (by simpa [add_comm] using Real.add_one_le_exp (1 / Real.log (d : ℝ)))
      have hcard : (d.primeFactors.card : ℝ) ≤ 2 * Real.log (d : ℝ) := by
        have h2pow : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
          exact_mod_cast (calc 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
            _ ≤ ∏ p ∈ d.primeFactors, p :=
              Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
            _ ≤ d := Nat.le_of_dvd hd_pos (Nat.prod_primeFactors_dvd d))
        have hl := Real.log_le_log (by positivity) h2pow; rw [Real.log_pow] at hl; nlinarith
      refine (Finset.prod_le_prod₀ hfac_nn hpt).trans ?_
      rw [Finset.prod_const, ← Real.exp_nsmul, nsmul_eq_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hcard) (by positivity)).trans_eq
        (by field_simp [hd_log_pos.ne']))
    have hexp12 : Real.exp 12 ≤ (2 : ℝ) ^ 20 := by
      calc Real.exp 12 = (Real.exp 1) ^ (12 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 3 ^ (12 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) 12
        _ ≤ (2 : ℝ) ^ 20 := by norm_num
    have hlogZ_le : Real.log (Z : ℝ) ≤ 2 * Real.log (Real.log d) := by
      simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) hZ_le_sq
    calc _ ≤ (Real.exp 10 * Real.log (Z : ℝ)) * Real.exp 2 :=
          mul_le_mul hsmall hlarge (Finset.prod_nonneg hfac_nn) (by positivity)
      _ = Real.exp 12 * Real.log (Z : ℝ) := by rw [mul_right_comm, ← Real.exp_add]; norm_num
      _ ≤ (2 : ℝ) ^ 20 * (2 * Real.log (Real.log d)) :=
          mul_le_mul hexp12 hlogZ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z)))
            (by positivity)
      _ = (2 : ℝ) ^ 21 * Real.log (Real.log d) := by ring

private lemma Nat.div_totient_le_log_log_of_le {d M : ℕ} (hd1 : 1 ≤ d) (hM : 16 ≤ M)
    (hdM : d ≤ 4 * M) :
    (d : ℝ) / (d.totient : ℝ) ≤ (2 : ℝ) ^ 22 * Real.log (Real.log (M : ℝ)) := by
  have hlogM_gt : (2.77 : ℝ) < Real.log M := by
    have h1 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (4 : ℕ) ≤ M by exact_mod_cast hM)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hllM_gt1 : (1 : ℝ) < Real.log (Real.log M) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  by_cases hd3 : 3 ≤ d
  · have hbase := Nat.div_totient_le_log_log hd3
    have hlogd_le : Real.log (d : ℝ) ≤ (Real.log M) ^ 2 := by
      have hlog4M : Real.log (4 * (M : ℝ)) < 1.4 + Real.log M := by
        rw [Real.log_mul (by norm_num) (by positivity),
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      have h1 : Real.log (d : ℝ) ≤ Real.log (4 * (M : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hdM)
      nlinarith [sq_nonneg (Real.log M - 2.77)]
    have hll_le : Real.log (Real.log (d : ℝ)) ≤ 2 * Real.log (Real.log M) := by
      have hlogd_pos : 0 < Real.log (d : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      simpa [Real.log_pow] using Real.log_le_log hlogd_pos hlogd_le
    nlinarith
  · have htot1 : (1 : ℝ) ≤ d.totient := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hle2 : (d : ℝ) / (d.totient : ℝ) ≤ 2 := by
      calc (d : ℝ) / (d.totient : ℝ) ≤ d := div_le_self (Nat.cast_nonneg d) htot1
        _ ≤ 2 := by exact_mod_cast (by omega : d ≤ 2)
    nlinarith

namespace Pretentious

/-- Discrete Abel partial summation on `Finset.Icc (N + 1) M` for a ring-valued sequence
`a : ℕ → R` acting by scalar multiplication on an `R`-module-valued sequence `b : ℕ → E`. -/
theorem abel_sum_Icc_eq {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {N M : ℕ} (hNM : N < M) (a : ℕ → R) (b : ℕ → E) :
    ∑ n ∈ Finset.Icc (N + 1) M, a n • b n =
      a M • (∑ n ∈ Finset.Icc (N + 1) M, b n) +
        ∑ n ∈ Finset.Ico (N + 1) M, (a n - a (n + 1)) • (∑ j ∈ Finset.Icc (N + 1) n, b j) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = N + 1 + k := ⟨M - (N + 1), by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k + 1) (Finset.Icc (N + 1) (N + 1 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k) (Finset.Ico (N + 1) (N + 1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hIco,
      Finset.sum_insert (by simp), ih (by omega), show N + 1 + (k + 1) = N + 1 + k + 1 by omega]
    simp only [smul_add, sub_smul]
    abel

private lemma norm_sum_Ioc_nat_stdExp_le_expSumCap (A B : ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (hB : (B : ℝ) - A ≤ Y) (β : ℝ) :
    ‖∑ k ∈ Finset.Ioc A B, CircleMethod.stdExp ((k : ℝ) * β)‖ ≤ Real.expSumCap Y β := by
  by_cases hAB : A ≤ B
  · have hsum : ∑ k ∈ Finset.Ioc A B, CircleMethod.stdExp ((k : ℝ) * β) =
        ∑ m ∈ Finset.Ioc (A : ℤ) (B : ℤ), CircleMethod.stdExp ((m : ℝ) * β) := by
      refine Finset.sum_nbij' (Nat.cast : ℕ → ℤ) Int.toNat
        (fun k hk ↦ by simp only [Finset.mem_Ioc] at hk ⊢; omega)
        (fun m hm ↦ by simp only [Finset.mem_Ioc] at hm ⊢; omega)
        (fun _ _ ↦ by simp)
        (fun m hm ↦ by simp only [Finset.mem_Ioc] at hm; omega)
        (fun k _ ↦ by simp)
    rw [hsum]
    exact (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by exact_mod_cast hAB) β).trans
      (Real.expSumCap_mono_left (by push_cast; exact hB) β)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact Real.expSumCap_nonneg hY β

private lemma sum_offdiag_twoStep_expSumCap_le {M P P' : ℕ} {Y α : ℝ}
    (hM : 16 ≤ M) (hP : 2 ≤ P) (hP' : P' ≤ 2 * P) (h2PM : 2 * P ≤ M) (hY : 0 ≤ Y) :
    ∑ p₁ ∈ (Finset.Ioc P P').filter Nat.Prime,
      ∑ p₂ ∈ ((Finset.Ioc P P').filter Nat.Prime).filter (· ≠ p₁),
        Real.log p₁ * Real.log p₂ * Real.expSumCap Y (((p₁ : ℝ) - p₂) * α) ≤
      (2 : ℝ) ^ 63 * (Real.log (Real.log M)) ^ 2 * (P : ℝ) *
        ∑ h ∈ Finset.Icc 1 (2 * P), Real.expSumCap Y ((h : ℝ) * α) := by
  set Pr : Finset ℕ := (Finset.Ioc P P').filter Nat.Prime
  let L2P : ℝ := Real.log ((2 * P : ℕ) : ℝ)
  have hL2P_pos : 0 < L2P := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * P))
  have hlog_le : ∀ p ∈ Pr, Real.log p ≤ L2P := fun p hp ↦
    Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
      (Nat.cast_le.mpr ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans hP'))
  have hstep1 : ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (· ≠ p₁),
      Real.log p₁ * Real.log p₂ * Real.expSumCap Y (((p₁ : ℝ) - p₂) * α) ≤
      L2P ^ 2 * ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (· ≠ p₁), Real.expSumCap Y (((p₁ : ℝ) - p₂) * α) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul (hlog_le p₁ hp₁)
      (hlog_le p₂ (Finset.mem_filter.mp hp₂).1) (Real.log_natCast_nonneg p₂) hL2P_pos.le)
      (Real.expSumCap_nonneg hY _)
  set S_lt : Finset (ℕ × ℕ) := (Pr ×ˢ Pr).filter (fun x ↦ x.2 < x.1)
  have hsymm : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (· ≠ p₁), Real.expSumCap Y (((p₁ : ℝ) - p₂) * α)) =
      2 * ∑ x ∈ S_lt, Real.expSumCap Y (((x.1 : ℝ) - x.2) * α) := by
    have hsplit : ∀ p₁ ∈ Pr,
        ∑ p₂ ∈ Pr.filter (· ≠ p₁), Real.expSumCap Y (((p₁ : ℝ) - p₂) * α) =
          (∑ p₂ ∈ Pr.filter (· < p₁), Real.expSumCap Y (((p₁ : ℝ) - p₂) * α)) +
            ∑ p₂ ∈ Pr.filter (p₁ < ·), Real.expSumCap Y (((p₁ : ℝ) - p₂) * α) := fun p₁ _ ↦ by
      have hu : Pr.filter (· ≠ p₁) = Pr.filter (· < p₁) ∪ Pr.filter (p₁ < ·) := by
        ext p₂; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨h, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h, ·⟩) (⟨h, ·⟩),
          fun h ↦ h.elim (fun ⟨hp, hl⟩ ↦ ⟨hp, hl.ne⟩) (fun ⟨hp, hg⟩ ↦ ⟨hp, hg.ne'⟩)⟩
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun p₂ h1 h2 ↦
        (Finset.mem_filter.mp h1).2.asymm (Finset.mem_filter.mp h2).2)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (· < p₁), Real.expSumCap Y (((p₁ : ℝ) - p₂) * α)) =
        ∑ x ∈ S_lt, Real.expSumCap Y (((x.1 : ℝ) - x.2) * α) := by
      dsimp [S_lt]; conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
    have h2 : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (p₁ < ·), Real.expSumCap Y (((p₁ : ℝ) - p₂) * α)) =
        ∑ x ∈ S_lt, Real.expSumCap Y (((x.1 : ℝ) - x.2) * α) := by
      dsimp [S_lt]; conv_rhs => rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      split_ifs with hlt
      · rw [show ((p₁ : ℝ) - p₂) * α = -(((p₂ : ℝ) - p₁) * α) by ring, Real.expSumCap_neg_right]
      · rfl
    rw [h1, h2, two_mul]
  have hfib : (∑ x ∈ S_lt, Real.expSumCap Y (((x.1 : ℝ) - x.2) * α)) =
      ∑ h ∈ Finset.Icc 1 (2 * P),
        ((S_lt.filter (fun x ↦ x.1 - x.2 = h)).card : ℝ) * Real.expSumCap Y ((h : ℝ) * α) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ ↦ x.1 - x.2) fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hprod, hlt⟩
      have hx1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).1).2
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, (Nat.sub_le x.1 x.2).trans (hx1.trans hP')⟩]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    trans ∑ _x ∈ S_lt.filter (fun x ↦ x.1 - x.2 = h), Real.expSumCap Y ((h : ℝ) * α)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Finset.mem_filter.mp hx with ⟨hx_lt, hsub⟩
      rw [← hsub, Nat.cast_sub (Finset.mem_filter.mp hx_lt).2.le]
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_h : ∀ h ∈ Finset.Icc 1 (2 * P),
      L2P ^ 2 * ((S_lt.filter (fun x ↦ x.1 - x.2 = h)).card : ℝ) ≤
        (2 : ℝ) ^ 62 * (Real.log (Real.log M)) ^ 2 * (P : ℝ) := fun h hh ↦ by
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hh2P⟩
    set F_h := S_lt.filter (fun x ↦ x.1 - x.2 = h)
    have hcard_ts : F_h.card ≤ Nat.twoStepPrimeCount 1 (h : ℤ) ((2 * P : ℕ) : ℝ) := by
      rw [Nat.twoStepPrimeCount_def, Nat.floor_natCast]
      refine Finset.card_le_card_of_injOn Prod.snd (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      · rcases Finset.mem_filter.mp hx with ⟨hxS, hsub⟩
        rcases Finset.mem_filter.mp hxS with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨hx1, hx2⟩
        have hp1 := (Finset.mem_filter.mp hx1).2; have hp2 := (Finset.mem_filter.mp hx2).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hp2.pos,
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).2.trans hP'⟩,
            Nat.isTwoStepPrime_iff.mpr ⟨hp2, by omega, ?_⟩⟩)
        simpa [one_mul, show (x.2 : ℤ) + (h : ℤ) = (x.1 : ℤ) by omega] using hp1
      · rcases Finset.mem_filter.mp hx with ⟨hxS, _⟩
        rcases Finset.mem_filter.mp hy with ⟨hyS, _⟩
        have := (Finset.mem_filter.mp hxS).2; have := (Finset.mem_filter.mp hyS).2
        exact Prod.ext (by omega) hxy
    have hts := Nat.twoStepPrimeCount_le le_rfl (by omega : (h : ℤ) ≠ 0)
      (by exact_mod_cast (by omega : 3 ≤ 2 * P) : (3 : ℝ) ≤ ((2 * P : ℕ) : ℝ))
    rw [show 2 * 1 * (h : ℤ).natAbs = 2 * h by omega] at hts
    have hmul_ts := mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hcard_ts).trans hts) (sq_nonneg L2P)
    rw [show L2P ^ 2 * ((2 : ℝ) ^ 16 *
        (((2 * h : ℕ) : ℝ) / (2 * h).totient) ^ 2 * (((2 * P : ℕ) : ℝ) / L2P ^ 2)) =
        (2 : ℝ) ^ 17 * (((2 * h : ℕ) : ℝ) / (2 * h).totient) ^ 2 * (P : ℝ) by
      have hne : L2P ^ 2 ≠ 0 := (sq_pos_of_pos hL2P_pos).ne'
      push_cast; field_simp [hne]] at hmul_ts
    have htot_sq : (((2 * h : ℕ) : ℝ) / (2 * h).totient) ^ 2 ≤
        ((2 : ℝ) ^ 22 * Real.log (Real.log M)) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (Nat.div_totient_le_log_log_of_le (d := 2 * h) (M := M) (by omega) hM (by omega)) 2
    exact hmul_ts.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htot_sq (by positivity)) (Nat.cast_nonneg P)).trans
      (by have : (2 : ℝ) ^ 61 ≤ (2 : ℝ) ^ 62 := by norm_num
          nlinarith [mul_nonneg (sq_nonneg (Real.log (Real.log M))) (Nat.cast_nonneg P)]))
  calc _ ≤ 2 * ∑ h ∈ Finset.Icc 1 (2 * P),
          (L2P ^ 2 * ((S_lt.filter (fun x ↦ x.1 - x.2 = h)).card : ℝ)) *
            Real.expSumCap Y ((h : ℝ) * α) :=
        hstep1.trans_eq (by
          rw [hsymm, hfib, ← mul_assoc, mul_comm (L2P ^ 2) 2, mul_assoc, Finset.mul_sum]
          exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))
    _ ≤ 2 * ∑ h ∈ Finset.Icc 1 (2 * P),
          ((2 : ℝ) ^ 62 * (Real.log (Real.log M)) ^ 2 * (P : ℝ)) *
            Real.expSumCap Y ((h : ℝ) * α) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh ↦
          mul_le_mul_of_nonneg_right (hcard_h h hh) (Real.expSumCap_nonneg hY _)) zero_le_two
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma sum_Icc_norm_sq_prime_stdExp_le {q M P P' : ℕ}
    (ψ : DirichletCharacter ℂ q) (hP : 1 ≤ P) (α : ℝ) :
    ∑ k ∈ Finset.Icc 1 (M / P),
      ‖∑ p ∈ ((Finset.Ioc P P').filter Nat.Prime).filter (fun p ↦ k ≤ M / p),
        (Real.log p : ℂ) * ψ p * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ^ 2 ≤
      ∑ p₁ ∈ (Finset.Ioc P P').filter Nat.Prime, ∑ p₂ ∈ (Finset.Ioc P P').filter Nat.Prime,
        Real.log p₁ * Real.log p₂ * Real.expSumCap ((M : ℝ) / P) (((p₁ : ℝ) - p₂) * α) := by
  set Pr : Finset ℕ := (Finset.Ioc P P').filter Nat.Prime
  set Y : ℝ := (M : ℝ) / P
  have hY_nn : 0 ≤ Y := div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg P)
  have hsq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hterm : ∀ k ∈ Finset.Icc 1 (M / P),
      ‖∑ p ∈ Pr.filter (fun p ↦ k ≤ M / p),
        (Real.log p : ℂ) * ψ p * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ^ 2 =
      ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr, if k ≤ M / p₁ ∧ k ≤ M / p₂ then
        (Real.log p₁ * Real.log p₂) *
          ((ψ p₁ * star (ψ p₂)) * CircleMethod.stdExp ((k : ℝ) * (((p₁ : ℝ) - p₂) * α))).re
        else 0 := fun k _ ↦ by
    rw [hsq_re, Finset.sum_filter, star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases h1 : k ≤ M / p₁ <;> by_cases h2 : k ≤ M / p₂
    · simp only [h1, h2, and_self, ↓reduceIte, star_mul', CircleMethod.star_stdExp]
      rw [show star (Real.log p₂ : ℂ) = (Real.log p₂ : ℂ) by
        rw [Complex.star_def, Complex.conj_ofReal]]
      have hexp : (Real.log p₁ : ℂ) * ψ p₁ * CircleMethod.stdExp (((k * p₁ : ℕ) : ℝ) * α) *
          ((Real.log p₂ : ℂ) * star (ψ p₂) * CircleMethod.stdExp (-(((k * p₂ : ℕ) : ℝ) * α))) =
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ((ψ p₁ * star (ψ p₂)) * CircleMethod.stdExp ((k : ℝ) * (((p₁ : ℝ) - p₂) * α))) := by
        calc _ = ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) * ((ψ p₁ * star (ψ p₂)) *
              (CircleMethod.stdExp (((k * p₁ : ℕ) : ℝ) * α) *
                CircleMethod.stdExp (-(((k * p₂ : ℕ) : ℝ) * α)))) := by push_cast; ring
          _ = _ := by rw [← CircleMethod.stdExp_add]; congr 3; push_cast; ring
      rw [hexp, Complex.re_ofReal_mul]
    all_goals simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun p₂ _ ↦ ?_
  rw [← Finset.sum_filter]
  have hdiv1 : M / p₁ ≤ M / P :=
    Nat.div_le_div_left (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).1.le hP
  have hfilt : (Finset.Icc 1 (M / P)).filter (fun k ↦ k ≤ M / p₁ ∧ k ≤ M / p₂) =
      Finset.Ioc 0 (min (M / p₁) (M / p₂)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, le_min_iff]; omega
  rw [hfilt, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_)
    (mul_nonneg (Real.log_natCast_nonneg p₁) (Real.log_natCast_nonneg p₂))
  rw [norm_mul, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one p₁)).trans (ψ.norm_le_one p₂))).trans
    (norm_sum_Ioc_nat_stdExp_le_expSumCap 0 _ hY_nn
      (by rw [Nat.cast_zero, sub_zero]
          exact (Nat.cast_le.mpr ((min_le_left _ _).trans hdiv1)).trans Nat.cast_div_le) _)

private lemma norm_dyadic_prime_bilinear_le {q M R P P' r : ℕ}
    (ψ : DirichletCharacter ℂ q) {a : ℤ} {α : ℝ}
    (hM : 16 ≤ M) (hR : 2 ≤ R) (hRP : R ≤ P) (hP' : P' ≤ 2 * P)
    (hPM : (P : ℝ) ≤ (M : ℝ) / ((R : ℝ) * (Real.log M) ^ 2))
    (hrR : R ≤ r) (hrM : (r : ℝ) ≤ (M : ℝ) / ((R : ℝ) * (Real.log M) ^ 2))
    (hcop : IsCoprime a (r : ℤ)) (hα : |α - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ p ∈ (Finset.Ioc P P').filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (M / p),
          (Real.log p : ℂ) * ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ≤
      (2 : ℝ) ^ 36 * (M : ℝ) *
        (Real.sqrt (Real.log M) / Real.sqrt P + Real.log (Real.log M) / Real.sqrt R) := by
  have hP2 : 2 ≤ P := hR.trans hRP
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlogM_gt2 : (2 : ℝ) < Real.log M := by
    have h1 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (4 : ℕ) ≤ M by exact_mod_cast hM)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hlogM_pos : 0 < Real.log M := by linarith
  have h2PM : 2 * P ≤ M := by
    have hden : (8 : ℝ) ≤ (R : ℝ) * (Real.log M) ^ 2 := by
      have : (2 : ℝ) ≤ R := by exact_mod_cast hR
      nlinarith
    have h1 := hPM.trans (div_le_div_of_nonneg_left hM_pos.le (by norm_num) hden)
    exact_mod_cast (show (2 * (P : ℝ)) ≤ M by linarith)
  set Pr : Finset ℕ := (Finset.Ioc P P').filter Nat.Prime
  set Y : ℝ := (M : ℝ) / P
  have hY_pos : 0 < Y := div_pos hM_pos hP_pos
  set S : ℕ → ℂ := fun k ↦ ∑ p ∈ Pr.filter (fun p ↦ k ≤ M / p),
    (Real.log p : ℂ) * ψ p * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)
  have hswap : (∑ p ∈ Pr, ∑ k ∈ Finset.Icc 1 (M / p),
      (Real.log p : ℂ) * ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)) =
      ∑ k ∈ Finset.Icc 1 (M / P), ψ k * S k := by
    have h1 : ∀ p ∈ Pr, ∑ k ∈ Finset.Icc 1 (M / p),
        (Real.log p : ℂ) * ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α) =
        ∑ k ∈ Finset.Icc 1 (M / P), if k ≤ M / p then
          ψ k * ((Real.log p : ℂ) * ψ p * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)) else 0 := by
      intro p hp
      have hdiv : M / p ≤ M / P :=
        Nat.div_le_div_left (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le (by omega)
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun k _ ↦ by rw [Nat.cast_mul, map_mul]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [S]; rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_filter]
  set B : ℝ := ‖∑ k ∈ Finset.Icc 1 (M / P), ψ k * S k‖
  have hcs : B ^ 2 ≤ Y * ∑ k ∈ Finset.Icc 1 (M / P), ‖S k‖ ^ 2 := by
    have htri : B ≤ ∑ k ∈ Finset.Icc 1 (M / P), 1 * ‖S k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one k))
    calc B ^ 2 ≤ (∑ k ∈ Finset.Icc 1 (M / P), 1 * ‖S k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ _k ∈ Finset.Icc 1 (M / P), (1 : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (M / P), ‖S k‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ Y * ∑ k ∈ Finset.Icc 1 (M / P), ‖S k‖ ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, one_pow, mul_one]
          exact mul_le_mul_of_nonneg_right Nat.cast_div_le
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiag_off : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
      Real.log p₁ * Real.log p₂ * Real.expSumCap Y (((p₁ : ℝ) - p₂) * α)) ≤
      4 * (M : ℝ) * Real.log M + (2 : ℝ) ^ 63 * (Real.log (Real.log M)) ^ 2 * (P : ℝ) *
        ∑ h ∈ Finset.Icc 1 (2 * P), Real.expSumCap Y ((h : ℝ) * α) := by
    have hsp : ∀ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
        Real.log p₁ * Real.log p₂ * Real.expSumCap Y (((p₁ : ℝ) - p₂) * α) =
        (Real.log p₁) ^ 2 * Y + ∑ p₂ ∈ Pr.filter (· ≠ p₁),
          Real.log p₁ * Real.log p₂ * Real.expSumCap Y (((p₁ : ℝ) - p₂) * α) := fun p₁ hp₁ ↦ by
      rw [← Finset.add_sum_erase _ _ hp₁]; congr 1
      · rw [sub_self, zero_mul, Real.expSumCap_of_distInt_eq_zero (by simp [Real.distInt_def]), sq]
      · exact Finset.sum_congr (by ext p₂; simp [Finset.mem_erase, Finset.mem_filter, and_comm])
          fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
    refine add_le_add ?_ (sum_offdiag_twoStep_expSumCap_le hM hP2 hP' h2PM hY_pos.le)
    rw [← Finset.sum_mul]
    have hsubP : Pr ⊆ Nat.primesLE (2 * P) := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans hP',
        (Finset.mem_filter.mp hp).2⟩
    have hsum_sq : ∑ p ∈ Pr, (Real.log p) ^ 2 ≤ Real.log M * (4 * (P : ℝ)) := by
      calc ∑ p ∈ Pr, (Real.log p) ^ 2
          ≤ ∑ p ∈ Pr, Real.log M * Real.log p := Finset.sum_le_sum fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr⟩
            rw [sq]; exact mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
              (Nat.cast_le.mpr (((Finset.mem_Ioc.mp hIoc).2.trans hP').trans h2PM)))
              (Real.log_natCast_nonneg p)
        _ ≤ Real.log M * Chebyshev.theta ((2 * P : ℕ) : ℝ) := by
            rw [Chebyshev.theta_eq_sum_primesLE_log (2 * P), ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsubP fun p _ _ ↦ Real.log_natCast_nonneg p)
              hlogM_pos.le
        _ ≤ Real.log M * (4 * (P : ℝ)) := mul_le_mul_of_nonneg_left
            ((Chebyshev.theta_le_log4_mul_x (by positivity)).trans (by
              have : Real.log 4 ≤ 2 := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
                push_cast; linarith [Real.log_two_lt_d9]
              push_cast; nlinarith)) hlogM_pos.le
    exact (mul_le_mul_of_nonneg_right hsum_sq hY_pos.le).trans_eq
      (by dsimp [Y]; field_simp [hP_pos.ne'])
  have hcap_bd : (M : ℝ) * ∑ h ∈ Finset.Icc 1 (2 * P), Real.expSumCap Y ((h : ℝ) * α) ≤
      70 * (M : ℝ) ^ 2 / R := by
    have hconst := CircleMethod.sum_Icc_expSumCap_const_le (q := r) (M := 2 * P)
      (by omega) (by omega) hY_pos.le hcop hα
    have hlogr : 1 + Real.log r ≤ 2 * Real.log M := by
      have hden : (1 : ℝ) ≤ (R : ℝ) * (Real.log M) ^ 2 := by
        have : (2 : ℝ) ≤ R := by exact_mod_cast hR
        nlinarith
      linarith [Real.log_le_log hr_pos (hrM.trans (div_le_self hM_pos.le hden))]
    have h1_fac : (3 * ((2 * P : ℕ) : ℝ) / r + 1) = 6 * (P : ℝ) / r + 1 := by push_cast; ring
    have h2_fac : 2 * Y + 4 * (r : ℝ) * (1 + Real.log r) ≤
        2 * (M : ℝ) / P + 8 * (r : ℝ) * Real.log M := by
      rw [show 2 * (M : ℝ) / P = 2 * Y by dsimp [Y]; ring]
      nlinarith [mul_le_mul_of_nonneg_left hlogr (show (0 : ℝ) ≤ 4 * (r : ℝ) by positivity)]
    have hstep : ∑ h ∈ Finset.Icc 1 (2 * P), Real.expSumCap Y ((h : ℝ) * α) ≤
        (6 * (P : ℝ) / r + 1) * (2 * (M : ℝ) / P + 8 * (r : ℝ) * Real.log M) := by
      rw [h1_fac] at hconst
      exact hconst.trans (mul_le_mul_of_nonneg_left h2_fac (by positivity))
    have hPR : (P : ℝ) * Real.log M ≤ (M : ℝ) / R := by
      have h1 := (le_div_iff₀ (by positivity : 0 < (R : ℝ) * (Real.log M) ^ 2)).mp hPM
      rw [le_div_iff₀ hR_pos]; nlinarith
    have hrR2 : (r : ℝ) * Real.log M ≤ (M : ℝ) / R := by
      have h1 := (le_div_iff₀ (by positivity : 0 < (R : ℝ) * (Real.log M) ^ 2)).mp hrM
      rw [le_div_iff₀ hR_pos]; nlinarith
    refine (mul_le_mul_of_nonneg_left hstep hM_pos.le).trans ?_
    rw [show (M : ℝ) * ((6 * (P : ℝ) / r + 1) *
        (2 * (M : ℝ) / P + 8 * (r : ℝ) * Real.log M)) =
        12 * (M : ℝ) ^ 2 / r + 2 * (M : ℝ) ^ 2 / P +
          48 * (M : ℝ) * ((P : ℝ) * Real.log M) + 8 * (M : ℝ) * ((r : ℝ) * Real.log M) by
      field_simp [hr_pos.ne', hP_pos.ne']; ring]
    have t1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 12 * (M : ℝ) ^ 2) hR_pos
      (Nat.cast_le.mpr hrR)
    have t2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (M : ℝ) ^ 2) hR_pos
      (Nat.cast_le.mpr hRP)
    have t3 : 48 * (M : ℝ) * ((P : ℝ) * Real.log M) ≤ 48 * (M : ℝ) ^ 2 / R :=
      (mul_le_mul_of_nonneg_left hPR (by positivity)).trans_eq (by ring)
    have t4 : 8 * (M : ℝ) * ((r : ℝ) * Real.log M) ≤ 8 * (M : ℝ) ^ 2 / R :=
      (mul_le_mul_of_nonneg_left hrR2 (by positivity)).trans_eq (by ring)
    have hsum70 : 12 * (M : ℝ) ^ 2 / R + 2 * (M : ℝ) ^ 2 / R +
        48 * (M : ℝ) ^ 2 / R + 8 * (M : ℝ) ^ 2 / R = 70 * (M : ℝ) ^ 2 / R := by ring
    linarith [t1, t2, t3, t4, hsum70]
  have hB_sq : B ^ 2 ≤ ((2 : ℝ) ^ 36 * (M : ℝ) *
      (Real.sqrt (Real.log M) / Real.sqrt P + Real.log (Real.log M) / Real.sqrt R)) ^ 2 := by
    have hm := hcs.trans (mul_le_mul_of_nonneg_left
      ((sum_Icc_norm_sq_prime_stdExp_le ψ (by omega) α).trans hdiag_off) hY_pos.le)
    have hYP : Y * ((2 : ℝ) ^ 63 * (Real.log (Real.log M)) ^ 2 * (P : ℝ) *
        ∑ h ∈ Finset.Icc 1 (2 * P), Real.expSumCap Y ((h : ℝ) * α)) =
        (2 : ℝ) ^ 63 * (Real.log (Real.log M)) ^ 2 *
          ((M : ℝ) * ∑ h ∈ Finset.Icc 1 (2 * P), Real.expSumCap Y ((h : ℝ) * α)) := by
      calc _ = (2 : ℝ) ^ 63 * (Real.log (Real.log M)) ^ 2 * ((Y * (P : ℝ)) *
                ∑ h ∈ Finset.Icc 1 (2 * P), Real.expSumCap Y ((h : ℝ) * α)) := by ring
        _ = _ := by rw [show Y * (P : ℝ) = M from div_mul_cancel₀ _ hP_pos.ne']
    rw [mul_add, show Y * (4 * (M : ℝ) * Real.log M) = 4 * (M : ℝ) ^ 2 * Real.log M / P by
      dsimp [Y]; ring, hYP] at hm
    have h1 : B ^ 2 ≤ 4 * (M : ℝ) ^ 2 * Real.log M / P +
        70 * (2 : ℝ) ^ 63 * (M : ℝ) ^ 2 * (Real.log (Real.log M)) ^ 2 / R := by
      have hoff := mul_le_mul_of_nonneg_left hcap_bd
        (by positivity : 0 ≤ (2 : ℝ) ^ 63 * (Real.log (Real.log M)) ^ 2)
      linarith [show (2 : ℝ) ^ 63 * (Real.log (Real.log M)) ^ 2 * (70 * (M : ℝ) ^ 2 / R) =
        70 * (2 : ℝ) ^ 63 * (M : ℝ) ^ 2 * (Real.log (Real.log M)) ^ 2 / R by ring]
    have hll_nn : 0 ≤ Real.log (Real.log M) := Real.log_nonneg (by linarith)
    have hsq1 : (Real.sqrt (Real.log M) / Real.sqrt P) ^ 2 = Real.log M / P := by
      rw [div_pow, Real.sq_sqrt hlogM_pos.le, Real.sq_sqrt hP_pos.le]
    have hsq2 : (Real.log (Real.log M) / Real.sqrt R) ^ 2 = (Real.log (Real.log M)) ^ 2 / R := by
      rw [div_pow, Real.sq_sqrt hR_pos.le]
    have hcross_nn : 0 ≤ 2 * (Real.sqrt (Real.log M) / Real.sqrt P) *
        (Real.log (Real.log M) / Real.sqrt R) := by positivity
    have hc4 : (4 : ℝ) ≤ (2 : ℝ) ^ 72 := by norm_num
    have hc70 : 70 * (2 : ℝ) ^ 63 ≤ (2 : ℝ) ^ 72 := by norm_num
    calc B ^ 2 ≤ (2 : ℝ) ^ 72 * (M : ℝ) ^ 2 *
            (Real.log M / P + (Real.log (Real.log M)) ^ 2 / R) := by
          refine h1.trans ?_; rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
          exact add_le_add
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc4 (sq_nonneg _))
                hlogM_pos.le) hP_pos.le)
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc70 (sq_nonneg _))
                (sq_nonneg _)) hR_pos.le)
      _ ≤ (2 : ℝ) ^ 72 * (M : ℝ) ^ 2 *
            (Real.sqrt (Real.log M) / Real.sqrt P + Real.log (Real.log M) / Real.sqrt R) ^ 2 :=
          mul_le_mul_of_nonneg_left (by rw [add_sq, hsq1, hsq2]; linarith) (by positivity)
      _ = _ := by ring
  rw [hswap]
  have hll_nn : 0 ≤ Real.log (Real.log M) := Real.log_nonneg (by linarith)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hB_sq).trans_eq (Real.sqrt_sq (by positivity)))

private lemma norm_sum_Icc_mul_stdExp_le_of_ratApprox {q M R r : ℕ}
    (ψ : DirichletCharacter ℂ q) {a : ℤ} {α : ℝ}
    (hM : 16 ≤ M) (hR : 2 ≤ R) (hrR : R ≤ r)
    (hrM : (r : ℝ) ≤ (M : ℝ) / ((R : ℝ) * (Real.log M) ^ 2))
    (hcop : IsCoprime a (r : ℤ)) (hα : |α - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 M, ψ n * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      (2 : ℝ) ^ 42 * (M : ℝ) *
        ((Real.log R + Real.log (Real.log M) + 1) / Real.log M +
          Real.log (Real.log M) / Real.sqrt R) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hlogM_gt2 : (2 : ℝ) < Real.log M := by
    have h1 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (4 : ℕ) ≤ M by exact_mod_cast hM)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hlogM_pos : 0 < Real.log M := by linarith
  have hll_nn : 0 ≤ Real.log (Real.log M) := Real.log_nonneg (by linarith)
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  set L : ℝ := Real.log M
  set S : ℂ := ∑ n ∈ Finset.Icc 1 M, ψ n * CircleMethod.stdExp ((n : ℝ) * α)
  have hinner (d : ℕ) : ‖∑ k ∈ Finset.Icc 1 (M / d),
      ψ (k * d) * CircleMethod.stdExp (((k * d : ℕ) : ℝ) * α)‖ ≤ (M : ℝ) / d := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ ?_).trans ?_)
    · rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact ψ.norm_le_one _
    · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact Nat.cast_div_le
  have hlog_step : L * ‖S‖ ≤
      ‖∑ n ∈ Finset.Icc 1 M,
          ((L - Real.log (n : ℝ) : ℝ) : ℂ) * (ψ n * CircleMethod.stdExp ((n : ℝ) * α))‖ +
        ‖∑ n ∈ Finset.Icc 1 M,
          (Real.log (n : ℝ) : ℂ) * (ψ n * CircleMethod.stdExp ((n : ℝ) * α))‖ := by
    have hsplit : (L : ℂ) * S =
        (∑ n ∈ Finset.Icc 1 M,
            ((L - Real.log (n : ℝ) : ℝ) : ℂ) * (ψ n * CircleMethod.stdExp ((n : ℝ) * α))) +
          ∑ n ∈ Finset.Icc 1 M,
            (Real.log (n : ℝ) : ℂ) * (ψ n * CircleMethod.stdExp ((n : ℝ) * α)) := by
      dsimp [S]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    calc L * ‖S‖ = ‖(L : ℂ) * S‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogM_pos]
      _ ≤ _ := by rw [hsplit]; exact norm_add_le _ _
  have hdiff_log : ‖∑ n ∈ Finset.Icc 1 M,
      ((L - Real.log (n : ℝ) : ℝ) : ℂ) * (ψ n * CircleMethod.stdExp ((n : ℝ) * α))‖ ≤ M := by
    have h1 : ∀ n ∈ Finset.Icc 1 M,
        ‖((L - Real.log (n : ℝ) : ℝ) : ℂ) * (ψ n * CircleMethod.stdExp ((n : ℝ) * α))‖ ≤
          L - Real.log (n : ℝ) := fun n hn ↦ by
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
      have hle : Real.log (n : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr hn1) (Nat.cast_le.mpr hnM)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle),
        norm_mul, CircleMethod.norm_stdExp, mul_one]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hle) (ψ.norm_le_one n)
    calc _ ≤ ∑ n ∈ Finset.Icc 1 M, (L - Real.log (n : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum h1)
      _ = (M : ℝ) * L - ∑ n ∈ Finset.Ioc 0 M, Real.log (n : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, show Finset.Icc 1 M = Finset.Ioc 0 M by ext n; simp; omega]
      _ ≤ M := by linarith [Real.le_sum_log_nat (N := M)]
  have hswap_vm : (∑ n ∈ Finset.Icc 1 M,
      (Real.log (n : ℝ) : ℂ) * (ψ n * CircleMethod.stdExp ((n : ℝ) * α))) =
      ∑ d ∈ Finset.Icc 1 M, (Λ d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (M / d),
          ψ (k * d) * CircleMethod.stdExp (((k * d : ℕ) : ℝ) * α) := by
    let F : ℕ → ℕ → ℂ := fun d k ↦
      (Λ d : ℂ) * (ψ (((d * k : ℕ) : ZMod q)) * CircleMethod.stdExp (((d * k : ℕ) : ℝ) * α))
    trans ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, F d (n / d)
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d hd ↦ by
        dsimp [F]; rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    · rw [Nat.sum_Icc_sum_divisors (F := F)]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp [F]; rw [show (d * k : ℕ) = k * d from mul_comm d k, Nat.cast_mul]
  rw [hswap_vm] at hlog_step
  nth_rw 2 [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Nat.Prime] at hlog_step
  have hnonprime : ‖∑ d ∈ (Finset.Icc 1 M).filter (¬ Nat.Prime ·), (Λ d : ℂ) *
      ∑ k ∈ Finset.Icc 1 (M / d), ψ (k * d) * CircleMethod.stdExp (((k * d : ℕ) : ℝ) * α)‖ ≤
      8 * (M : ℝ) := by
    have htri : ‖∑ d ∈ (Finset.Icc 1 M).filter (¬ Nat.Prime ·), (Λ d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (M / d), ψ (k * d) * CircleMethod.stdExp (((k * d : ℕ) : ℝ) * α)‖ ≤
        (M : ℝ) * ∑ d ∈ (Finset.Icc 1 M).filter (¬ Nat.Prime ·), Λ d / (d : ℝ) := by
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_mul_of_nonneg_left (hinner d) ArithmeticFunction.vonMangoldt_nonneg).trans_eq
        (by ring)
    set S_pp : Finset ℕ := (Finset.Icc 1 M).filter (fun d ↦ ¬ d.Prime ∧ IsPrimePow d)
    have hsub_pp : ∑ d ∈ (Finset.Icc 1 M).filter (¬ Nat.Prime ·), Λ d / (d : ℝ) =
        ∑ d ∈ S_pp, Λ d / (d : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hpr : d.Prime
      · simp [hpr]
      · by_cases hpp : IsPrimePow d
        · simp [hpr, hpp]
        · simp [hpr, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    have hpp_img : S_pp ⊆ ((Nat.primesLE M ×ˢ Finset.Icc 2 (M + 1)).image
        (fun x : ℕ × ℕ ↦ x.1 ^ x.2)) := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, hnot, hpp⟩
      rcases Finset.mem_Icc.mp hdIcc with ⟨_, hdM⟩
      obtain ⟨p, k, hp_pr, hk0, hpk⟩ := (isPrimePow_nat_iff d).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra! hk1; rw [← hpk, show k = 1 by omega, pow_one] at hnot; exact hnot hp_pr
      have hkM : k ≤ M + 1 := by
        have h1 := (Nat.lt_pow_self (by decide : 1 < 2) (n := k)).le
        have h2 : 2 ^ k ≤ M := (Nat.pow_le_pow_left hp_pr.two_le k).trans (hpk ▸ hdM)
        omega
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_self_pow (by omega) p).trans (hpk ▸ hdM), hp_pr⟩,
          Finset.mem_Icc.mpr ⟨hk2, hkM⟩⟩, hpk⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 ^ x.2)
        ↑(Nat.primesLE M ×ˢ Finset.Icc 2 (M + 1)) := fun x hx y hy hxy ↦ by
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_product.mp hy with ⟨hy1, _⟩
      have hpx := (Nat.mem_primesLE.mp hx1).2; have hpy := (Nat.mem_primesLE.mp hy1).2
      have hkx : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp hx2).1; omega
      have hxy' : x.1 ^ x.2 = y.1 ^ y.2 := hxy
      have hp_eq : x.1 = y.1 :=
        (Nat.prime_dvd_prime_iff_eq hpx hpy).mp (hpx.dvd_of_dvd_pow (hxy' ▸ dvd_pow_self x.1 hkx))
      exact Prod.ext hp_eq (Nat.pow_right_injective hpx.one_lt (by simpa [hp_eq] using hxy'))
    have hsum_pp : ∑ d ∈ S_pp, Λ d / (d : ℝ) ≤ 8 := by
      calc _ ≤ ∑ d ∈ (Nat.primesLE M ×ˢ Finset.Icc 2 (M + 1)).image (fun x ↦ x.1 ^ x.2),
              Λ d / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpp_img fun _ _ _ ↦
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
        _ = ∑ p ∈ Nat.primesLE M, ∑ k ∈ Finset.Icc 2 (M + 1), Real.log (p : ℝ) / (p : ℝ) ^ k := by
            rw [Finset.sum_image hinj, Finset.sum_product]
            refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ ?_
            rw [ArithmeticFunction.vonMangoldt_apply_pow
              (by have := (Finset.mem_Icc.mp hk).1; omega),
              ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2, Nat.cast_pow]
        _ ≤ ∑ p ∈ Nat.primesLE M, 4 / ((p : ℝ) * Real.sqrt p) := Finset.sum_le_sum fun p hp ↦ by
            have hpr := (Nat.mem_primesLE.mp hp).2
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
            have hp_pos : (0 : ℝ) < p := by linarith
            have hgeom : ∑ k ∈ Finset.Icc 2 (M + 1), (p : ℝ)⁻¹ ^ k ≤ 2 / (p : ℝ) ^ 2 := by
              have hshift : Finset.Icc 2 (M + 1) = (Finset.range M).image (· + 2) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 2, by omega, by omega⟩,
                  fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
              rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
                Finset.sum_congr rfl fun j _ ↦
                  show (p : ℝ)⁻¹ ^ (j + 2) = (p : ℝ)⁻¹ ^ 2 * (p : ℝ)⁻¹ ^ j by
                    rw [pow_add, mul_comm],
                ← Finset.mul_sum]
              have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
              have hgs : ∑ j ∈ Finset.range M, (p : ℝ)⁻¹ ^ j ≤ 2 := by
                rw [geom_sum_eq hlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
                have hden : (1 : ℝ) / 2 ≤ 1 - (p : ℝ)⁻¹ := by
                  linarith [show (p : ℝ)⁻¹ ≤ 1 / 2 by rw [one_div]; exact inv_anti₀ two_pos hp2]
                exact (div_le_div₀ zero_le_one
                  (by linarith [pow_nonneg (inv_nonneg.mpr hp_pos.le) M])
                  (by positivity) hden).trans_eq (by norm_num)
              exact (mul_le_mul_of_nonneg_left hgs (by positivity)).trans_eq (by rw [inv_pow]; ring)
            have hlog_sqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt p := by
              have hsq : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt p) := by
                nth_rw 1 [← Real.sq_sqrt hp_pos.le, Real.log_pow]; push_cast; ring
              rw [hsq]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)]
            rw [show ∑ k ∈ Finset.Icc 2 (M + 1), Real.log (p : ℝ) / (p : ℝ) ^ k =
                Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (M + 1), (p : ℝ)⁻¹ ^ k by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, inv_pow]]
            exact (mul_le_mul hlog_sqrt hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)).trans_eq (by
              have hsq := Real.mul_self_sqrt hp_pos.le
              field_simp [hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']; nlinarith [hsq])
        _ ≤ 4 * ∑ m ∈ Finset.Icc 2 M, 1 / ((m : ℝ) * Real.sqrt m) := by
            rw [Finset.mul_sum,
              Finset.sum_congr rfl (g := fun p : ℕ ↦ 4 * (1 / ((p : ℝ) * Real.sqrt p)))
                fun _ _ ↦ by ring]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp ↦ Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,
                (Nat.mem_primesLE.mp hp).1⟩) fun _ _ _ ↦ by positivity
        _ ≤ 8 := by linarith [Real.sum_Icc_two_inv_mul_sqrt_le M]
    exact htri.trans (by rw [hsub_pp]; linarith [mul_le_mul_of_nonneg_left hsum_pp hM_pos.le])
  set Q₁ : ℕ := ⌊(M : ℝ) / ((R : ℝ) * L ^ 2)⌋₊
  have hQ₁_ge_R : R ≤ Q₁ := hrR.trans (Nat.le_floor hrM)
  have hQ₁_ge2 : 2 ≤ Q₁ := hR.trans hQ₁_ge_R
  have hQ₁_le_M : Q₁ ≤ M := Nat.floor_le_of_le (div_le_self hM_pos.le (by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith))
  have hPr_eq : (Finset.Icc 1 M).filter Nat.Prime = Nat.primesLE M := by
    ext p; rw [Nat.primesLE_eq_filter_Icc_one]
  have hsplit_prime : (Finset.Icc 1 M).filter Nat.Prime =
      Nat.primesLE R ∪ (Nat.primesLE M \ Nat.primesLE Q₁) ∪ (Finset.Ioc R Q₁).filter Nat.Prime := by
    ext p; simp only [hPr_eq, Nat.mem_primesLE, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_Ioc, not_and]
    constructor
    · rintro ⟨hpM, hpr⟩
      by_cases hpR : p ≤ R
      · exact Or.inl (Or.inl ⟨hpR, hpr⟩)
      · by_cases hpQ : p ≤ Q₁
        · exact Or.inr ⟨⟨by omega, hpQ⟩, hpr⟩
        · exact Or.inl (Or.inr ⟨⟨hpM, hpr⟩, fun hle _ ↦ hpQ hle⟩)
    · rintro ((⟨hpR, hpr⟩ | ⟨⟨hpM, hpr⟩, _⟩) | ⟨⟨_, hpQ⟩, hpr⟩)
      · exact ⟨hpR.trans (hQ₁_ge_R.trans hQ₁_le_M), hpr⟩
      · exact ⟨hpM, hpr⟩
      · exact ⟨hpQ.trans hQ₁_le_M, hpr⟩
  have hdisj12 : Disjoint (Nat.primesLE R) (Nat.primesLE M \ Nat.primesLE Q₁) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      (Finset.mem_sdiff.mp hp2).2 (Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hp1).1.trans hQ₁_ge_R, (Nat.mem_primesLE.mp hp1).2⟩)
  have hdisj123 : Disjoint (Nat.primesLE R ∪ (Nat.primesLE M \ Nat.primesLE Q₁))
      ((Finset.Ioc R Q₁).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p hp12 hp3 ↦ by
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp3).1 with ⟨hpR, hpQ⟩
      rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · rw [Nat.mem_primesLE] at hp1; omega
      · exact (Finset.mem_sdiff.mp hp2).2
          (Nat.mem_primesLE.mpr ⟨hpQ, (Finset.mem_filter.mp hp3).2⟩)
  have h_small_p : ‖∑ p ∈ Nat.primesLE R, (Λ p : ℂ) *
      ∑ k ∈ Finset.Icc 1 (M / p), ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ≤
      (M : ℝ) * (Real.log R + 7) := by
    have h1 : ‖∑ p ∈ Nat.primesLE R, (Λ p : ℂ) *
        ∑ k ∈ Finset.Icc 1 (M / p), ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ≤
        (M : ℝ) * ∑ p ∈ Nat.primesLE R, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg p)]
      exact (mul_le_mul_of_nonneg_left (hinner p) (Real.log_natCast_nonneg p)).trans_eq (by ring)
    have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
      (by exact_mod_cast hR : (2 : ℝ) ≤ R))).2
    rw [Nat.floor_natCast] at hmert
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
  have h_large_p : ‖∑ p ∈ Nat.primesLE M \ Nat.primesLE Q₁, (Λ p : ℂ) *
      ∑ k ∈ Finset.Icc 1 (M / p), ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ≤
      (M : ℝ) * (Real.log R + 2 * Real.log L + 15) := by
    have h1 : ‖∑ p ∈ Nat.primesLE M \ Nat.primesLE Q₁, (Λ p : ℂ) *
        ∑ k ∈ Finset.Icc 1 (M / p), ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ≤
        (M : ℝ) * ((∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / p) -
          ∑ p ∈ Nat.primesLE Q₁, Real.log (p : ℝ) / p) := by
      rw [← Finset.sum_sdiff_eq_sub (f := fun p : ℕ ↦ Real.log (p : ℝ) / p) (fun p hp ↦ by
        rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hQ₁_le_M, hp.2⟩), Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      rw [ArithmeticFunction.vonMangoldt_apply_prime
        (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg p)]
      exact (mul_le_mul_of_nonneg_left (hinner p) (Real.log_natCast_nonneg p)).trans_eq (by ring)
    have hmM := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
      (by exact_mod_cast (by omega : 2 ≤ M) : (2 : ℝ) ≤ M))).2
    have hmQ := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
      (by exact_mod_cast hQ₁_ge2 : (2 : ℝ) ≤ Q₁))).1
    rw [Nat.floor_natCast] at hmM hmQ
    have hQ₁_pos : (0 : ℝ) < Q₁ := Nat.cast_pos.mpr (by omega)
    have hMQ : (M : ℝ) / Q₁ ≤ 2 * (R : ℝ) * L ^ 2 := by
      rw [div_le_iff₀ hQ₁_pos]
      have hlt2 := lt_of_lt_of_le (Nat.lt_floor_add_one ((M : ℝ) / ((R : ℝ) * L ^ 2)))
        (by exact_mod_cast (by omega : Q₁ + 1 ≤ 2 * Q₁) : (Q₁ : ℝ) + 1 ≤ 2 * Q₁)
      linarith [(div_lt_iff₀ (by positivity : 0 < (R : ℝ) * L ^ 2)).mp hlt2]
    have hlog_MQ : L - Real.log Q₁ ≤ Real.log 2 + Real.log R + 2 * Real.log L := by
      rw [← Real.log_div hM_pos.ne' hQ₁_pos.ne']
      refine (Real.log_le_log (div_pos hM_pos hQ₁_pos) hMQ).trans_eq ?_
      rw [Real.log_mul (by positivity) (pow_ne_zero 2 hlogM_pos.ne'),
        Real.log_mul (by positivity) hR_pos.ne', Real.log_pow]; push_cast; ring
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) hM_pos.le)
  have h_mid_p : ‖∑ p ∈ (Finset.Ioc R Q₁).filter Nat.Prime, (Λ p : ℂ) *
      ∑ k ∈ Finset.Icc 1 (M / p), ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ≤
      (2 : ℝ) ^ 36 * (M : ℝ) *
        (4 * Real.sqrt L / Real.sqrt R + 3 * L * Real.log L / Real.sqrt R) := by
    let J : ℕ := Nat.log 2 Q₁ + 1
    let idx : Finset ℕ := (Finset.range J).filter (fun j ↦ R * 2 ^ j < Q₁)
    let block : ℕ → Finset ℕ := fun j ↦
      (Finset.Ioc (R * 2 ^ j) (min Q₁ (R * 2 ^ (j + 1)))).filter Nat.Prime
    have hbiUnion : (Finset.Ioc R Q₁).filter Nat.Prime = idx.biUnion block := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion,
        Finset.mem_range, idx, block]
      constructor
      · rintro ⟨⟨hpR, hpQ⟩, hpr⟩
        let j : ℕ := Nat.log 2 ((p - 1) / R)
        have hdiv_pos : 0 < (p - 1) / R := Nat.div_pos (by omega) (by omega)
        have hpow_le : 2 ^ j ≤ (p - 1) / R := Nat.pow_log_le_self 2 hdiv_pos.ne'
        have hRj_lt : R * 2 ^ j < p := by
          have h1 : R * 2 ^ j ≤ R * ((p - 1) / R) := Nat.mul_le_mul_left R hpow_le
          have h2 : R * ((p - 1) / R) ≤ p - 1 := Nat.mul_div_le (p - 1) R
          omega
        have hp_le_R : p ≤ R * 2 ^ (j + 1) := by
          have := Nat.lt_mul_div_succ (p - 1) (by omega : 0 < R)
          exact (by omega : p ≤ R * ((p - 1) / R + 1)).trans
            (Nat.mul_le_mul_left R (Nat.lt_pow_succ_log_self (by decide) _))
        have hj_lt : j < J := by
          have h2j : 2 ^ j ≤ Q₁ := by nlinarith [Nat.le_mul_of_pos_left (2 ^ j) (by omega : 0 < R)]
          have := Nat.le_log_of_pow_le (by decide) h2j; omega
        exact ⟨j, ⟨hj_lt, hRj_lt.trans_le hpQ⟩, ⟨⟨hRj_lt, le_min hpQ hp_le_R⟩, hpr⟩⟩
      · rintro ⟨j, _, ⟨⟨hp_lo, hp_hi⟩, hpr⟩⟩
        exact ⟨⟨(Nat.le_mul_of_pos_right R (by positivity)).trans_lt hp_lo,
          hp_hi.trans (min_le_left _ _)⟩, hpr⟩
    have hdisj_blk : (idx : Set ℕ).PairwiseDisjoint block := fun i _ j _ hij ↦ by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hpi hpj
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1 with ⟨hi_lo, hi_hi⟩
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1 with ⟨hj_lo, hj_hi⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : p ≤ R * 2 ^ (i + 1) := hi_hi.trans (min_le_right _ _)
        have h2 : R * 2 ^ (i + 1) ≤ R * 2 ^ j :=
          Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by decide) hlt)
        omega
      · have h1 : p ≤ R * 2 ^ (j + 1) := hj_hi.trans (min_le_right _ _)
        have h2 : R * 2 ^ (j + 1) ≤ R * 2 ^ i :=
          Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by decide) hgt)
        omega
    rw [hbiUnion, Finset.sum_biUnion hdisj_blk]
    have hblk_bd : ∀ j ∈ idx, ‖∑ p ∈ block j, (Λ p : ℂ) *
        ∑ k ∈ Finset.Icc 1 (M / p), ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)‖ ≤
        (2 : ℝ) ^ 36 * (M : ℝ) *
          (Real.sqrt L / Real.sqrt ((R * 2 ^ j : ℕ) : ℝ) + Real.log L / Real.sqrt R) :=
        fun j hj ↦ by
      have hterm_eq : (∑ p ∈ block j, (Λ p : ℂ) *
          ∑ k ∈ Finset.Icc 1 (M / p), ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α)) =
          ∑ p ∈ block j, ∑ k ∈ Finset.Icc 1 (M / p),
            (Real.log (p : ℝ) : ℂ) * ψ (k * p) * CircleMethod.stdExp (((k * p : ℕ) : ℝ) * α) :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm_eq]
      exact norm_dyadic_prime_bilinear_le (P := R * 2 ^ j) (P' := min Q₁ (R * 2 ^ (j + 1)))
        ψ hM hR (Nat.le_mul_of_pos_right R (by positivity))
        ((min_le_right _ _).trans_eq (by ring))
        ((Nat.cast_le.mpr (Finset.mem_filter.mp hj).2.le).trans (Nat.floor_le (by positivity)))
        hrR hrM hcop hα
    have hJ_le : (J : ℝ) ≤ 3 * L := by
      have hl := Real.log_le_log (by positivity)
        (show (2 : ℝ) ^ (Nat.log 2 Q₁) ≤ M by
          exact_mod_cast (Nat.pow_log_le_self 2 (by omega : Q₁ ≠ 0)).trans hQ₁_le_M)
      rw [Real.log_pow] at hl; dsimp [J]; push_cast; nlinarith [Real.log_two_gt_d9]
    have hgeom_sqrt : ∑ j ∈ Finset.range J, (1 : ℝ) / Real.sqrt ((R * 2 ^ j : ℕ) : ℝ) ≤
        4 / Real.sqrt R := by
      have hsqrt_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
      simp_rw [show ∀ j : ℕ, (1 : ℝ) / Real.sqrt ((R * 2 ^ j : ℕ) : ℝ) =
          (1 / Real.sqrt R) * ((1 / Real.sqrt 2) ^ j) from fun j ↦ by
        push_cast; rw [Real.sqrt_mul (Nat.cast_nonneg R), hsqrt_pow j, one_div_pow]; ring,
        ← Finset.mul_sum]
      have hsqrt2_gt : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hlt1 : (1 : ℝ) / Real.sqrt 2 < 1 := div_lt_one (by positivity) |>.mpr (by linarith)
      have hsum_r : ∑ j ∈ Finset.range J, ((1 : ℝ) / Real.sqrt 2) ^ j ≤ 4 := by
        rw [geom_sum_eq hlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        have hden : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 := by
          linarith [one_div_le_one_div_of_le (by norm_num) hsqrt2_gt.le]
        exact (div_le_div₀ zero_le_one
          (by linarith [pow_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2) J])
          (by positivity) hden).trans_eq (by norm_num)
      exact (mul_le_mul_of_nonneg_left hsum_r (by positivity)).trans_eq (by ring)
    calc _ ≤ ∑ j ∈ idx, (2 : ℝ) ^ 36 * (M : ℝ) *
            (Real.sqrt L / Real.sqrt ((R * 2 ^ j : ℕ) : ℝ) + Real.log L / Real.sqrt R) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hblk_bd)
      _ = (2 : ℝ) ^ 36 * (M : ℝ) *
            (Real.sqrt L * (∑ j ∈ idx, 1 / Real.sqrt ((R * 2 ^ j : ℕ) : ℝ)) +
              (idx.card : ℝ) * (Real.log L / Real.sqrt R)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 2; simp_rw [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
      _ ≤ (2 : ℝ) ^ 36 * (M : ℝ) *
            (Real.sqrt L * (4 / Real.sqrt R) + (3 * L) * (Real.log L / Real.sqrt R)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity).trans hgeom_sqrt)
              (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
              ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
                (Finset.card_range J))).trans hJ_le) (by positivity))) (by positivity)
      _ = _ := by ring
  have hprime_tot : ‖∑ d ∈ (Finset.Icc 1 M).filter Nat.Prime, (Λ d : ℂ) *
      ∑ k ∈ Finset.Icc 1 (M / d), ψ (k * d) * CircleMethod.stdExp (((k * d : ℕ) : ℝ) * α)‖ ≤
      (M : ℝ) * (2 * Real.log R + 2 * Real.log L + 22) +
        (2 : ℝ) ^ 36 * (M : ℝ) *
          (4 * Real.sqrt L / Real.sqrt R + 3 * L * Real.log L / Real.sqrt R) := by
    rw [hsplit_prime, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add ((add_le_add h_small_p h_large_p).trans_eq (by ring)) h_mid_p)
  have hL_tot : L * ‖S‖ ≤
      (M : ℝ) * (2 * Real.log R + 2 * Real.log L + 31) +
        (2 : ℝ) ^ 36 * (M : ℝ) *
          (4 * Real.sqrt L / Real.sqrt R + 3 * L * Real.log L / Real.sqrt R) := by
    have htri_pr := norm_add_le
      (∑ d ∈ (Finset.Icc 1 M).filter Nat.Prime, (Λ d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (M / d), ψ (k * d) * CircleMethod.stdExp (((k * d : ℕ) : ℝ) * α))
      (∑ d ∈ (Finset.Icc 1 M).filter (¬ Nat.Prime ·), (Λ d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (M / d), ψ (k * d) * CircleMethod.stdExp (((k * d : ℕ) : ℝ) * α))
    linarith
  have hsqrt_le : 4 * Real.sqrt L / (Real.sqrt R * L) ≤ 4 / Real.sqrt R := by
    have hsq := Real.mul_self_sqrt hlogM_pos.le
    have h1_le : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith)
    rw [show 4 * Real.sqrt L / (Real.sqrt R * L) = (4 / Real.sqrt R) * (1 / Real.sqrt L) by
      nth_rw 2 [← hsq]
      field_simp [(Real.sqrt_pos.mpr hR_pos).ne', (Real.sqrt_pos.mpr hlogM_pos).ne']]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h1_le (Real.sqrt_nonneg _))
  have hll_ge1 : (1 : ℝ) ≤ Real.log L := by
    have h1 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (4 : ℕ) ≤ M by exact_mod_cast hM)
    rw [Real.log_pow] at h1; push_cast at h1
    exact (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]))
  refine le_of_mul_le_mul_left ?_ hlogM_pos
  have hc31 : (M : ℝ) * (2 * Real.log R + 2 * Real.log L + 31) ≤
      (2 : ℝ) ^ 41 * (M : ℝ) * (Real.log R + Real.log L + 1) := by
    have hc : (31 : ℝ) ≤ (2 : ℝ) ^ 41 := by norm_num
    nlinarith
  have hc36 : (2 : ℝ) ^ 36 * (M : ℝ) *
      (4 * Real.sqrt L / Real.sqrt R + 3 * L * Real.log L / Real.sqrt R) ≤
      (2 : ℝ) ^ 41 * (M : ℝ) * (L * (Real.log L / Real.sqrt R)) := by
    have h4_bd : 4 * Real.sqrt L / Real.sqrt R ≤ 4 * L * Real.log L / Real.sqrt R := by
      rw [show 4 * Real.sqrt L / Real.sqrt R = L * (4 * Real.sqrt L / (Real.sqrt R * L)) by
        field_simp [hlogM_pos.ne', (Real.sqrt_pos.mpr hR_pos).ne']]
      exact (mul_le_mul_of_nonneg_left
        (hsqrt_le.trans (by gcongr; linarith : 4 / Real.sqrt R ≤ 4 * Real.log L / Real.sqrt R))
        hlogM_pos.le).trans_eq (by ring)
    have hc7 : 7 * (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 41 := by norm_num
    have hterm_nn : 0 ≤ (M : ℝ) * (L * (Real.log L / Real.sqrt R)) := by positivity
    calc _ ≤ (2 : ℝ) ^ 36 * (M : ℝ) * (7 * L * Real.log L / Real.sqrt R) := by
          gcongr
          linarith [show 4 * L * Real.log L / Real.sqrt R + 3 * L * Real.log L / Real.sqrt R =
            7 * L * Real.log L / Real.sqrt R by ring]
      _ = (7 * (2 : ℝ) ^ 36) * ((M : ℝ) * (L * (Real.log L / Real.sqrt R))) := by ring
      _ ≤ (2 : ℝ) ^ 41 * ((M : ℝ) * (L * (Real.log L / Real.sqrt R))) :=
          mul_le_mul_of_nonneg_right hc7 hterm_nn
      _ = _ := by ring
  have hc42 : (2 : ℝ) ^ 41 ≤ (2 : ℝ) ^ 42 := by norm_num
  have hsum_nn : 0 ≤ Real.log R + Real.log L + 1 + L * (Real.log L / Real.sqrt R) := by positivity
  calc L * ‖S‖ ≤ (2 : ℝ) ^ 41 * ((M : ℝ) * (Real.log R + Real.log L + 1 +
          L * (Real.log L / Real.sqrt R))) := by linarith
    _ ≤ (2 : ℝ) ^ 42 * ((M : ℝ) * (Real.log R + Real.log L + 1 +
          L * (Real.log L / Real.sqrt R))) :=
        mul_le_mul_of_nonneg_right hc42 (mul_nonneg hM_pos.le hsum_nn)
    _ = L * ((2 : ℝ) ^ 42 * (M : ℝ) *
          ((Real.log R + Real.log L + 1) / L + Real.log L / Real.sqrt R)) := by
        field_simp [hlogM_pos.ne']

/-- Montgomery–Vaughan minor-arc bound for harmonic exponential sums of Dirichlet characters:
when every scale $M \in [U, V]$ only admits rational approximations $a/r$ to $\alpha$ with
$r \ge R_0$, the sum $\sum_{U < h \le V} \psi(h) e(h\alpha)/h$ is bounded by
$O\bigl((\log R_0 + \log\log V)\frac{\log V}{\log U} + \frac{\log V \log\log V}{\sqrt{R_0}}\bigr)$.
-/
theorem norm_sum_Icc_div_mul_stdExp_le_of_no_majorArc {q U V R₀ : ℕ}
    (ψ : DirichletCharacter ℂ q) {α : ℝ}
    (hU : 16 ≤ U) (hUV : U < V) (hR₀ : 2 ≤ R₀)
    (hminor : ∀ M ∈ Finset.Icc U V,
      ∃ (r : ℕ) (a : ℤ), R₀ ≤ r ∧
        (r : ℝ) ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2) ∧
        IsCoprime a (r : ℤ) ∧ |α - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ h ∈ Finset.Icc (U + 1) V, (ψ h / (h : ℂ)) * CircleMethod.stdExp ((h : ℝ) * α)‖ ≤
      (2 : ℝ) ^ 44 *
        ((Real.log R₀ + Real.log (Real.log V) + 1) * ((Real.log V + 1) / Real.log U + 1) +
          (Real.log V + 1) * Real.log (Real.log V) / Real.sqrt R₀ + 1) := by
  have hU_pos : (0 : ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr (by omega)
  have hlogU_gt2 : (2 : ℝ) < Real.log U := by
    have h1 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (4 : ℕ) ≤ U by exact_mod_cast hU)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hlogV_ge : Real.log U ≤ Real.log V := Real.log_le_log hU_pos (Nat.cast_le.mpr hUV.le)
  have hlogU_pos : 0 < Real.log U := by linarith
  have hlogV_pos : 0 < Real.log V := by linarith
  have hllV_nn : 0 ≤ Real.log (Real.log V) := Real.log_nonneg (by linarith)
  have hlogR₀_nn : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R₀))
  have habel := abel_sum_Icc_eq hUV (fun h ↦ (((h : ℝ)⁻¹ : ℝ) : ℂ))
    (fun h ↦ ψ h * CircleMethod.stdExp ((h : ℝ) * α))
  simp only [smul_eq_mul] at habel
  rw [show (∑ h ∈ Finset.Icc (U + 1) V, (ψ h / (h : ℂ)) * CircleMethod.stdExp ((h : ℝ) * α)) =
      ∑ h ∈ Finset.Icc (U + 1) V,
        (((h : ℝ)⁻¹ : ℝ) : ℂ) * (ψ h * CircleMethod.stdExp ((h : ℝ) * α)) from
    Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring, habel]
  let S_part : ℕ → ℂ := fun M ↦ ∑ h ∈ Finset.Icc (U + 1) M, ψ h * CircleMethod.stdExp ((h : ℝ) * α)
  have hS_bd : ∀ M ∈ Finset.Icc U V, ‖S_part M‖ ≤
      (2 : ℝ) ^ 42 * (M : ℝ) *
        ((Real.log R₀ + Real.log (Real.log V) + 1) / Real.log M +
          Real.log (Real.log V) / Real.sqrt R₀) + (U : ℝ) := fun M hM ↦ by
    rcases Finset.mem_Icc.mp hM with ⟨hUM, hMV⟩
    obtain ⟨r, a, hrR, hrM, hcop, hα⟩ := hminor M hM
    have hsplit_S : S_part M =
        (∑ h ∈ Finset.Icc 1 M, ψ h * CircleMethod.stdExp ((h : ℝ) * α)) -
          (∑ h ∈ Finset.Icc 1 U, ψ h * CircleMethod.stdExp ((h : ℝ) * α)) := by
      have hI : Finset.Icc 1 M = Finset.Icc 1 U ∪ Finset.Icc (U + 1) M := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      dsimp [S_part]
      rw [hI, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega)]; ring
    have hbd_U : ‖∑ h ∈ Finset.Icc 1 U, ψ h * CircleMethod.stdExp ((h : ℝ) * α)‖ ≤ U := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ ?_).trans
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]))
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact ψ.norm_le_one _
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hlogM_pos : 0 < Real.log M :=
      lt_of_lt_of_le hlogU_pos (Real.log_le_log hU_pos (Nat.cast_le.mpr hUM))
    have hll_le : Real.log (Real.log M) ≤ Real.log (Real.log V) :=
      Real.log_le_log hlogM_pos (Real.log_le_log hM_pos (Nat.cast_le.mpr hMV))
    rw [hsplit_S]; refine (norm_sub_le _ _).trans (add_le_add ?_ hbd_U)
    exact (norm_sum_Icc_mul_stdExp_le_of_ratApprox ψ (hU.trans hUM) hR₀ hrR hrM hcop hα).trans
      (by gcongr)
  have hsum_inv : ∑ M ∈ Finset.Ico (U + 1) V, (1 : ℝ) / M ≤ Real.log V + 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico (U + 1) V) (t := Finset.Icc 1 V)
      (fun M hM ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Ico] at hM; omega,
        (Finset.mem_Ico.mp hM).2.le⟩) (fun _ _ _ ↦ by positivity)).trans
      (by simpa [one_div] using Nat.sum_Icc_inv_le_log_add_one (by omega : 1 ≤ V))
  have hsum_inv_log : ∑ M ∈ Finset.Ico (U + 1) V, (1 : ℝ) / (M * Real.log M) ≤
      (Real.log V + 1) / Real.log U := by
    calc _ ≤ ∑ M ∈ Finset.Ico (U + 1) V, (1 / Real.log U) * (1 / (M : ℝ)) :=
          Finset.sum_le_sum fun M hM ↦ by
            have hUM : U ≤ M := by have := (Finset.mem_Ico.mp hM).1; omega
            rw [show (1 / Real.log U) * (1 / (M : ℝ)) = 1 / ((M : ℝ) * Real.log U) by ring]
            exact one_div_le_one_div_of_le
              (mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hUM)) hlogU_pos)
              (mul_le_mul_of_nonneg_left (Real.log_le_log hU_pos (Nat.cast_le.mpr hUM))
                (Nat.cast_nonneg M))
      _ = (1 / Real.log U) * ∑ M ∈ Finset.Ico (U + 1) V, (1 : ℝ) / M := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.log U) * (Real.log V + 1) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = _ := by ring
  have hsum_U : (U : ℝ) / V + ∑ M ∈ Finset.Ico (U + 1) V, ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * U ≤ 1 := by
    have htele : ∑ M ∈ Finset.Ico (U + 1) V, ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) =
        ((U + 1 : ℕ) : ℝ)⁻¹ - (V : ℝ)⁻¹ := by
      simpa [← Finset.sum_neg_distrib, Nat.cast_add, Nat.cast_one] using
        congrArg Neg.neg (Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ)⁻¹) (by omega : U + 1 ≤ V))
    rw [← Finset.sum_mul, htele]
    have hle1 : (U : ℝ) / ((U + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_succ U
    linarith [show (U : ℝ) / V + ((((U + 1 : ℕ) : ℝ)⁻¹ - (V : ℝ)⁻¹) * U) =
      (U : ℝ) / ((U + 1 : ℕ) : ℝ) by ring]
  let C₁ : ℝ := Real.log R₀ + Real.log (Real.log V) + 1
  let C₂ : ℝ := Real.log (Real.log V) / Real.sqrt R₀
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; linarith
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hV_term : ‖(((V : ℝ)⁻¹ : ℝ) : ℂ) * S_part V‖ ≤
      (2 : ℝ) ^ 42 * (C₁ + C₂) + (U : ℝ) / V := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (V : ℝ)⁻¹ * ‖S_part V‖
        ≤ (V : ℝ)⁻¹ * ((2 : ℝ) ^ 42 * (V : ℝ) * (C₁ / Real.log V + C₂) + U) :=
          mul_le_mul_of_nonneg_left (hS_bd V (Finset.mem_Icc.mpr ⟨hUV.le, le_rfl⟩)) (by positivity)
      _ = (2 : ℝ) ^ 42 * (C₁ / Real.log V + C₂) + (U : ℝ) / V := by field_simp [hV_pos.ne']
      _ ≤ (2 : ℝ) ^ 42 * (C₁ + C₂) + (U : ℝ) / V := by
          gcongr; exact div_le_self hC₁_nn (by linarith)
  have hIco_term : ‖∑ M ∈ Finset.Ico (U + 1) V,
      ((((M : ℝ)⁻¹ : ℝ) : ℂ) - ((((M + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) * S_part M‖ ≤
      (2 : ℝ) ^ 42 * (C₁ * ((Real.log V + 1) / Real.log U) + C₂ * (Real.log V + 1)) +
        ∑ M ∈ Finset.Ico (U + 1) V, ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * U := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun M : ℕ ↦ (2 : ℝ) ^ 42 * (C₁ * (1 / ((M : ℝ) * Real.log M)) +
        C₂ * (1 / (M : ℝ))) + ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * U) fun M hM ↦ ?_).trans ?_)
    · have hM_Icc : M ∈ Finset.Icc U V := by
        rcases Finset.mem_Ico.mp hM with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h2.le⟩
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by rw [Finset.mem_Ico] at hM; omega)
      have hdiff_nn : 0 ≤ (M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ hM_pos (by linarith))
      have hdiff_M : ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * (M : ℝ) ≤ 1 / (M : ℝ) := by
        rw [show ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * (M : ℝ) = 1 / ((M : ℝ) + 1) by
          field_simp [hM_pos.ne', (by positivity : (M : ℝ) + 1 ≠ 0)]; ring]
        exact one_div_le_one_div_of_le hM_pos (by linarith)
      rw [← Complex.ofReal_sub, Nat.cast_add, Nat.cast_one, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
      calc _ ≤ ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) *
              ((2 : ℝ) ^ 42 * (M : ℝ) * (C₁ / Real.log M + C₂) + U) :=
            mul_le_mul_of_nonneg_left (hS_bd M hM_Icc) hdiff_nn
        _ = (2 : ℝ) ^ 42 * (C₁ / Real.log M + C₂) * (((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * (M : ℝ)) +
              ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * U := by ring
        _ ≤ (2 : ℝ) ^ 42 * (C₁ / Real.log M + C₂) * (1 / (M : ℝ)) +
              ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * U := by
            have : 0 ≤ Real.log M := (hlogU_pos.trans_le
              (Real.log_le_log hU_pos (Nat.cast_le.mpr (Finset.mem_Icc.mp hM_Icc).1))).le
            gcongr
        _ = (2 : ℝ) ^ 42 * (C₁ * (1 / ((M : ℝ) * Real.log M)) + C₂ * (1 / (M : ℝ))) +
              ((M : ℝ)⁻¹ - (M + 1 : ℝ)⁻¹) * U := by ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; gcongr
  calc _ ≤ ‖(((V : ℝ)⁻¹ : ℝ) : ℂ) * S_part V‖ +
          ‖∑ M ∈ Finset.Ico (U + 1) V,
            ((((M : ℝ)⁻¹ : ℝ) : ℂ) - ((((M + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) * S_part M‖ :=
        norm_add_le _ _
    _ ≤ (2 : ℝ) ^ 42 * (C₁ * ((Real.log V + 1) / Real.log U + 1) +
          C₂ * (Real.log V + 2)) + 1 := by linarith [hV_term, hIco_term, hsum_U]
    _ ≤ (2 : ℝ) ^ 44 * (C₁ * ((Real.log V + 1) / Real.log U + 1) +
          (Real.log V + 1) * C₂ + 1) := by
        have hC₂_le : C₂ * (Real.log V + 2) ≤ 2 * ((Real.log V + 1) * C₂) := by nlinarith
        have hc42 : (2 : ℝ) ^ 42 * 2 ≤ (2 : ℝ) ^ 44 := by norm_num
        have hc42' : (1 : ℝ) ≤ (2 : ℝ) ^ 44 := by norm_num
        nlinarith [mul_nonneg hC₁_nn (by positivity : 0 ≤ (Real.log V + 1) / Real.log U + 1),
          mul_nonneg (by positivity : 0 ≤ Real.log V + 1) hC₂_nn]
    _ = _ := by dsimp [C₁, C₂]; ring


end Pretentious

end PaperLib
