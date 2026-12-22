module

public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Statistics.CoinBetting.BinaryInverse
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
import PaperLib.Statistics.CoinBetting.MixtureMartingale
import PaperLib.Statistics.Sequential.InformationBound
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Maurer's Bernoulli-KL PAC-Bayes Generalization Inequality

This module formalizes Maurer's (2004) non-asymptotic PAC-Bayes-kl generalization bound and its
explicit `binaryKLUpperInv` form for `[0, 1]`-valued losses on general measurable spaces:

1. **Stirling and binomial MGF bound**: pointwise Stirling bound on
   `\binom{N}{m}(m/N)^m(1 - m/N)^{N-m}` and Maurer's `2 * √N` binomial sum estimate for `N ≥ 8`.
2. **Single-hypothesis exponential binary-KL moment bound**: for any `[0, 1]`-valued measurable
   function `f` and sample size `N ≥ 8`,
   `∫⁻ x, EReal.exp (N * binaryKL (empiricalExpectation x f) (∫ z, f z ∂P_X)) ∂P_X^⊗N ≤ 2 * √N`.
3. **Posterior Jensen inequality for `binaryKL`**: joint convexity of `binaryKL` over probability
   measures `Q`.
4. **Simultaneous PAC-Bayes-kl and `binaryKLUpperInv` inequalities**: measurable-event finite-KL
   form (`pacBayes_binaryKL`), unconditional `ℝ≥0∞` extended form (`pacBayes_binaryKL_top`),
   unconditional inverse form (`pacBayes_binaryKLInv`), and outer-measure simultaneous bounds
   (`pacBayes_binaryKL_outer`, `pacBayes_binaryKLInv_outer`).

## Main declarations

* `ProbabilityTheory.integral_mem_Icc`, `ProbabilityTheory.empiricalExpectation_mem_Icc`
* `ProbabilityTheory.choose_mul_div_pow_le_inv_sqrt_two_pi`,
  `ProbabilityTheory.sum_choose_mul_div_pow_le_two_mul_sqrt`
* `ProbabilityTheory.lintegral_erealExp_mul_binaryKL_le`,
  `ProbabilityTheory.lintegral_exp_mul_toReal_binaryKL_le`
* `ProbabilityTheory.binaryKL_integral_le_lintegral`
* `ProbabilityTheory.pacBayes_binaryKL`, `ProbabilityTheory.pacBayes_binaryKL_top`,
  `ProbabilityTheory.pacBayes_binaryKLInv`, `ProbabilityTheory.pacBayes_binaryKL_outer`,
  `ProbabilityTheory.pacBayes_binaryKLInv_outer`

## References

* Diego García-Pérez, Emilio Parrado-Hernández, John Shawe-Taylor, *Some theoretical
  improvements on the tightness of PAC-Bayes risk certificates for neural networks*,
  arXiv:2510.07935 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Unit-interval helpers and Maurer's binomial MGF bound -/

section HelpersAndStirling

/-- The expectation of a `[0, 1]`-valued function under a probability measure lies in `[0, 1]`. -/
theorem integral_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z, f z ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun z ↦ (hf z).1, ?_⟩
  by_cases hint : Integrable f μ
  · exact (integral_mono hint (integrable_const 1) fun z ↦ (hf z).2).trans_eq (by simp)
  · rw [integral_undef hint]
    exact zero_le_one

/-- The empirical expectation of a `[0, 1]`-valued function over any finite sample lies in
`[0, 1]`. -/
theorem empiricalExpectation_mem_Icc {κ α : Type*} [Fintype κ] (x : κ → α)
    {f : α → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    empiricalExpectation x f ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalExpectation_def]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ (hf (x i)).1), ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · simp [h0]
  · rw [inv_mul_le_one₀ (Nat.cast_pos.mpr hpos)]
    calc ∑ i : κ, f (x i) ≤ ∑ _ : κ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hf (x i)).2
      _ = Fintype.card κ := by simp

private lemma factorial_eq_stirlingSeq {k : ℕ} (hk : 1 ≤ k) :
    (Nat.factorial k : ℝ) =
      Stirling.stirlingSeq k * (Real.sqrt (2 * k) * ((k : ℝ) / Real.exp 1) ^ k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]

/-- Pointwise Stirling upper bound on the binomial maximum-likelihood term: for `1 ≤ m < n`,
`\binom{n}{m}(m/n)^m(1 - m/n)^{n - m} ≤ (1 / √(2π)) * √(n / (m * (n - m)))`. -/
theorem choose_mul_div_pow_le_inv_sqrt_two_pi {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (n.choose m : ℝ) * ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) ≤
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / (m * (n - m))) := by
  set r : ℕ := n - m
  have hr : 1 ≤ r := Nat.sub_pos_of_lt hmn
  have hn : 1 ≤ n := hm.trans hmn.le
  have hmr : m + r = n := Nat.add_sub_of_le hmn.le
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_cast : (r : ℝ) = (n : ℝ) - m := Nat.cast_sub hmn.le
  have hchoose_eq : (n.choose m : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial r : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hmn.le
    have hcast : (n.choose m : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial r : ℝ)) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast (mul_assoc (n.choose m) (Nat.factorial m) (Nat.factorial r)).symm.trans hnat
    exact eq_div_of_mul_eq (by positivity) hcast
  have h1sub : 1 - (m : ℝ) / n = (r : ℝ) / n := by rw [hr_cast, one_sub_div hn_pos.ne']
  have hSm_pos : 0 < Stirling.stirlingSeq m :=
    Nat.sub_add_cancel hm ▸ Stirling.stirlingSeq'_pos (m - 1)
  have hSr_pos : 0 < Stirling.stirlingSeq r :=
    Nat.sub_add_cancel hr ▸ Stirling.stirlingSeq'_pos (r - 1)
  have hlhs_eq :
      (n.choose m : ℝ) * ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ r =
        (Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq r)) *
          (Real.sqrt (2 * n) / (Real.sqrt (2 * m) * Real.sqrt (2 * r))) := by
    rw [hchoose_eq, h1sub, factorial_eq_stirlingSeq hn, factorial_eq_stirlingSeq hm,
      factorial_eq_stirlingSeq hr]
    simp only [div_pow]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    field_simp [hm_pos.ne', hr_pos.ne', hn_pos.ne', hSm_pos.ne', hSr_pos.ne', hexp_pos.ne']
    have hexp_mul : Real.exp 1 ^ m * Real.exp 1 ^ r = Real.exp 1 ^ n := by rw [← pow_add, hmr]
    have hn_pow : (n : ℝ) ^ m * (n : ℝ) ^ r = (n : ℝ) ^ n := by rw [← pow_add, hmr]
    rw [mul_assoc (Stirling.stirlingSeq n * (n : ℝ) ^ n), hexp_mul, ← hn_pow]
    ring
  have hS_ant : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq m := by
    have h1 := Stirling.stirlingSeq'_antitone (show m - 1 ≤ n - 1 by omega)
    simpa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hn] using h1
  have hS_ratio :
      Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq r) ≤
        1 / Real.sqrt Real.pi := by
    calc Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq r)
        ≤ Stirling.stirlingSeq m / (Stirling.stirlingSeq m * Stirling.stirlingSeq r) := by gcongr
      _ = 1 / Stirling.stirlingSeq r := by field_simp [hSm_pos.ne']
      _ ≤ 1 / Real.sqrt Real.pi := by gcongr; exact Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsqrt_eq :
      Real.sqrt (2 * n) / (Real.sqrt (2 * m) * Real.sqrt (2 * r)) =
        (1 / Real.sqrt 2) * Real.sqrt ((n : ℝ) / (m * r)) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
      Real.sqrt_div hn_pos.le, Real.sqrt_mul hm_pos.le]
    field_simp
  have hpi_eq :
      (1 / Real.sqrt Real.pi) * ((1 / Real.sqrt 2) * Real.sqrt ((n : ℝ) / (m * r))) =
        (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / (m * (n - m))) := by
    rw [← hr_cast, Real.sqrt_mul zero_le_two, mul_comm (Real.sqrt 2) (Real.sqrt Real.pi)]
    ring
  rw [hlhs_eq, hsqrt_eq, ← hpi_eq]
  exact mul_le_mul_of_nonneg_right hS_ratio (by positivity)

private lemma sum_Ico_inv_sqrt_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / Real.sqrt m ≤ 2 * Real.sqrt k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp; norm_num
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt k := by
      have hsq : 2 * Real.sqrt ((k : ℝ) * (k + 1)) ≤ 2 * (k : ℝ) + 1 := by
        have hnonneg : 0 ≤ 2 * (k : ℝ) + 1 := by positivity
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) * (k + 1) by positivity)]
      have hmul : Real.sqrt k * Real.sqrt ((k + 1 : ℕ) : ℝ) = Real.sqrt ((k : ℝ) * (k + 1)) := by
        push_cast; rw [Real.sqrt_mul hk_pos.le]
      have hsqrt_k1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hsqrt_k1, sub_mul, mul_assoc, Real.mul_self_sqrt (by positivity),
        mul_assoc, hmul]
      push_cast at hsq ⊢
      linarith
    linarith

private lemma sum_sqrt_div_mul_sub_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Ico 1 n, Real.sqrt ((n : ℝ) / (m * (n - m))) ≤
      4 * Real.sqrt n - 2 * Real.sqrt 2 := by
  set h : ℕ := n / 2
  have hh_ge : 1 ≤ h := by omega
  have hh_lt : h + 1 ≤ n := by omega
  have hsub_le : n - h ≤ h + 1 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ m ∈ Finset.Ico 1 (h + 1),
      Real.sqrt ((n : ℝ) / (m * (n - m))) ≤ Real.sqrt 2 * ((1 : ℝ) / Real.sqrt m) := by
    intro m hm; rw [Finset.mem_Ico] at hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
    have h2m : 2 * (m : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
    have hnm_pos : (0 : ℝ) < (n : ℝ) - m := by linarith
    have hdiv : (n : ℝ) / (m * (n - m)) ≤ 2 / m := by
      rw [div_le_div_iff₀ (mul_pos hm_pos hnm_pos) hm_pos]; nlinarith
    have hsqrt := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_div zero_le_two] at hsqrt
    simpa only [mul_one_div] using hsqrt
  have hleft :
      ∑ m ∈ Finset.Ico 1 (h + 1), Real.sqrt ((n : ℝ) / (m * (n - m))) ≤
        Real.sqrt 2 * (2 * Real.sqrt h - 1) := by
    calc ∑ m ∈ Finset.Ico 1 (h + 1), Real.sqrt ((n : ℝ) / (m * (n - m)))
        ≤ ∑ m ∈ Finset.Ico 1 (h + 1), Real.sqrt 2 * ((1 : ℝ) / Real.sqrt m) :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt 2 * ∑ m ∈ Finset.Ico 1 (h + 1), (1 : ℝ) / Real.sqrt m := by rw [Finset.mul_sum]
      _ ≤ Real.sqrt 2 * (2 * Real.sqrt h - 1) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_sqrt_le hh_ge) (Real.sqrt_nonneg 2)
  have hright_eq :
      ∑ m ∈ Finset.Ico (h + 1) n, Real.sqrt ((n : ℝ) / (m * (n - m))) =
        ∑ k ∈ Finset.Ico 1 (n - h), Real.sqrt ((n : ℝ) / (k * (n - k))) := by
    refine Finset.sum_nbij' (fun m ↦ n - m) (fun k ↦ n - k)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega)
      (fun m hm ↦ by
        rw [Finset.mem_Ico] at hm; rw [Nat.cast_sub hm.2.le, sub_sub_cancel, mul_comm])
  have hright :
      ∑ m ∈ Finset.Ico (h + 1) n, Real.sqrt ((n : ℝ) / (m * (n - m))) ≤
        Real.sqrt 2 * (2 * Real.sqrt h - 1) := by
    rw [hright_eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hsub_le)
      fun _ _ _ ↦ Real.sqrt_nonneg _).trans hleft
  have hsplit := (Finset.sum_Ico_consecutive
    (fun m ↦ Real.sqrt ((n : ℝ) / (m * (n - m)))) (by omega : 1 ≤ h + 1) hh_lt).symm
  have hh_half : (h : ℝ) ≤ (n : ℝ) / 2 := by
    have hcast : (2 : ℝ) * h ≤ n := by exact_mod_cast (by omega : 2 * h ≤ n)
    linarith
  have hmul : Real.sqrt 2 * Real.sqrt h ≤ Real.sqrt n :=
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hh_half).trans_eq (Real.sqrt_div hn_pos.le 2))
      (Real.sqrt_nonneg 2)).trans_eq (mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two))
  linarith

/-- **Maurer's binomial MGF bound**: for every integer `N ≥ 8`,
`∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * (m / N) ^ m * (1 - m / N) ^ (N - m) ≤ 2 * √N`. -/
theorem sum_choose_mul_div_pow_le_two_mul_sqrt {N : ℕ} (hN : 8 ≤ N) :
    ∑ m ∈ Finset.range (N + 1),
      (N.choose m : ℝ) * ((m : ℝ) / N) ^ m * (1 - (m : ℝ) / N) ^ (N - m) ≤
        2 * Real.sqrt N := by
  let term : ℕ → ℝ := fun m ↦
    (N.choose m : ℝ) * ((m : ℝ) / N) ^ m * (1 - (m : ℝ) / N) ^ (N - m)
  change ∑ m ∈ Finset.range (N + 1), term m ≤ 2 * Real.sqrt N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hterm0 : term 0 = 1 := by simp [term]
  have htermN : term N = 1 := by simp [term, div_self hN_pos.ne']
  have hsplit : ∑ m ∈ Finset.range (N + 1), term m =
      term 0 + (∑ m ∈ Finset.Ico 1 N, term m) + term N := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico,
      ← Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
  have hmid :
      ∑ m ∈ Finset.Ico 1 N, term m ≤
        (1 / Real.sqrt (2 * Real.pi)) * (4 * Real.sqrt N - 2 * Real.sqrt 2) := by
    calc ∑ m ∈ Finset.Ico 1 N, term m
        ≤ ∑ m ∈ Finset.Ico 1 N,
            (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((N : ℝ) / (m * (N - m))) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          exact choose_mul_div_pow_le_inv_sqrt_two_pi hm.1 hm.2
      _ = (1 / Real.sqrt (2 * Real.pi)) *
            ∑ m ∈ Finset.Ico 1 N, Real.sqrt ((N : ℝ) / (m * (N - m))) := by rw [Finset.mul_sum]
      _ ≤ (1 / Real.sqrt (2 * Real.pi)) * (4 * Real.sqrt N - 2 * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_div_mul_sub_le (by omega)) (by positivity)
  have hsimp_mid :
      (1 / Real.sqrt (2 * Real.pi)) * (4 * Real.sqrt N - 2 * Real.sqrt 2) =
        (2 * Real.sqrt 2 * Real.sqrt N - 2) / Real.sqrt Real.pi := by
    rw [Real.sqrt_mul zero_le_two]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    rw [show (4 : ℝ) = 2 * (Real.sqrt 2 * Real.sqrt 2) by rw [hsq]; norm_num]
    ring
  have hfinal : 2 + (2 * Real.sqrt 2 * Real.sqrt N - 2) / Real.sqrt Real.pi ≤ 2 * Real.sqrt N := by
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsqrt2_lt_pi : Real.sqrt 2 ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt (by linarith)
    have hsqrt8_le_n : Real.sqrt 8 ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hN)
    have hsqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrtpi_gt : (1.77 : ℝ) < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hbase : (3 : ℝ) ≤ Real.sqrt Real.pi * (Real.sqrt 8 - 1) := by nlinarith
    have hmono : (Real.sqrt Real.pi - Real.sqrt 2) * Real.sqrt 8 ≤
        (Real.sqrt Real.pi - Real.sqrt 2) * Real.sqrt N :=
      mul_le_mul_of_nonneg_left hsqrt8_le_n (sub_nonneg.mpr hsqrt2_lt_pi)
    have hid : (Real.sqrt Real.pi - Real.sqrt 2) * Real.sqrt 8 =
        Real.sqrt Real.pi * (Real.sqrt 8 - 1) + Real.sqrt Real.pi - 4 := by
      rw [hsqrt8_eq]; nlinarith [Real.sq_sqrt zero_le_two]
    have hmul_le :
        2 * Real.sqrt 2 * Real.sqrt N - 2 ≤ (2 * Real.sqrt N - 2) * Real.sqrt Real.pi := by
      linarith
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hsqrt_pi_pos]
    exact hmul_le
  linarith [hsplit, hterm0, htermN, hmid, hsimp_mid, hfinal]

end HelpersAndStirling

/-! ### 2. Single-hypothesis exponential binary-KL moment bound -/

section SingleHypothesisMoment

private lemma mul_log_div_sub_kl (a b : ℝ) (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha hb]; ring

private lemma binaryKLDiv_eq_split_kl {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binaryKLDiv p q = (p * Real.log p + (1 - p) * Real.log (1 - p)) -
      p * Real.log q - (1 - p) * Real.log (1 - q) := by
  rw [binaryKLDiv_def, mul_log_div_sub_kl p q hq0.ne',
    mul_log_div_sub_kl (1 - p) (1 - q) (sub_pos.mpr hq1).ne']
  ring

private lemma convexOn_binaryKLDiv_left {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p ↦ binaryKLDiv p μ) := by
  refine ⟨convex_Icc 0 1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [binaryKLDiv_eq_split_kl hμ0 hμ1, binaryKLDiv_eq_split_kl hμ0 hμ1,
    binaryKLDiv_eq_split_kl hμ0 hμ1]
  have h1 := Real.convexOn_mul_log.2 hp₁.1 hp₂.1 ha hb hab
  have h2 := Real.convexOn_mul_log.2 (sub_nonneg.mpr hp₁.2) (sub_nonneg.mpr hp₂.2) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  rw [show 1 - (a * p₁ + b * p₂) = a * (1 - p₁) + b * (1 - p₂) by linear_combination -hab]
  linarith [show (a * p₁ + b * p₂) * Real.log μ =
      a * (p₁ * Real.log μ) + b * (p₂ * Real.log μ) by ring,
    show (a * (1 - p₁) + b * (1 - p₂)) * Real.log (1 - μ) =
      a * ((1 - p₁) * Real.log (1 - μ)) + b * ((1 - p₂) * Real.log (1 - μ)) by ring]

private lemma convexOn_exp_mul_binaryKLDiv_div {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) N)
      (fun s ↦ Real.exp ((N : ℝ) * binaryKLDiv (s / N) μ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨convex_Icc 0 (N : ℝ), fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hp₁ : s₁ / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs₁.1 hN_pos.le, (div_le_one hN_pos).mpr hs₁.2⟩
  have hp₂ : s₂ / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs₂.1 hN_pos.le, (div_le_one hN_pos).mpr hs₂.2⟩
  have hkl := (convexOn_binaryKLDiv_left hμ0 hμ1).2 hp₁ hp₂ ha hb hab
  simp only [smul_eq_mul] at hkl
  have hmul_kl : (N : ℝ) * binaryKLDiv ((a * s₁ + b * s₂) / N) μ ≤
      a * ((N : ℝ) * binaryKLDiv (s₁ / N) μ) + b * ((N : ℝ) * binaryKLDiv (s₂ / N) μ) := by
    rw [show (a * s₁ + b * s₂) / N = a * (s₁ / N) + b * (s₂ / N) by ring]
    exact (mul_le_mul_of_nonneg_left hkl hN_pos.le).trans_eq (by ring)
  have hexp_conv := convexOn_exp.2 (Set.mem_univ ((N : ℝ) * binaryKLDiv (s₁ / N) μ))
    (Set.mem_univ ((N : ℝ) * binaryKLDiv (s₂ / N) μ)) ha hb hab
  simp only [smul_eq_mul] at hexp_conv
  exact (Real.exp_le_exp.mpr hmul_kl).trans hexp_conv

private lemma convexOn_apply_add_sum_le_bool_sum :
    ∀ (m : ℕ) (a : ℝ) (G : ℝ → ℝ),
      ConvexOn ℝ (Set.Icc a (a + m)) G →
      ∀ (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        G (a + ∑ i : Fin m, x i) ≤
          ∑ b : Fin m → Bool,
            (∏ i : Fin m, (if b i then x i else 1 - x i)) *
              G (a + ∑ i : Fin m, (if b i then (1 : ℝ) else 0)) := by
  intro m
  induction m with
  | zero => intro a G _ x _; simp
  | succ m ih =>
    intro a G hG x hx
    set t : ℝ := x 0
    set x' : Fin m → ℝ := fun j ↦ x j.succ
    set S' : ℝ := a + ∑ j : Fin m, x' j
    have hx' : ∀ j, x' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hx j.succ
    have hsum_x' : ∑ j : Fin m, x' j ∈ Set.Icc (0 : ℝ) m :=
      ⟨Finset.sum_nonneg fun j _ ↦ (hx' j).1,
        (Finset.sum_le_sum fun j _ ↦ (hx' j).2).trans_eq (by simp)⟩
    have hS'_mem : S' ∈ Set.Icc a (a + ((m + 1 : ℕ) : ℝ)) := by
      push_cast; exact ⟨by linarith [hsum_x'.1], by linarith [hsum_x'.2]⟩
    have hS'1_mem : S' + 1 ∈ Set.Icc a (a + ((m + 1 : ℕ) : ℝ)) := by
      push_cast; exact ⟨by linarith [hsum_x'.1], by linarith [hsum_x'.2]⟩
    have hconv := hG.2 hS'_mem hS'1_mem (sub_nonneg.mpr (hx 0).2) (hx 0).1 (by ring)
    simp only [smul_eq_mul] at hconv
    have hcomb : (1 - t) * S' + t * (S' + 1) = a + ∑ i : Fin (m + 1), x i := by
      rw [Fin.sum_univ_succ]; dsimp only [t, x', S']; ring
    rw [hcomb] at hconv
    have ih_lo := ih a G
      (hG.subset (Set.Icc_subset_Icc_right (by push_cast; linarith)) (convex_Icc _ _)) x' hx'
    have ih_hi := ih (a + 1) G
      (hG.subset (Set.Icc_subset_Icc (by linarith) (by push_cast; linarith)) (convex_Icc _ _))
      x' hx'
    have hbound :
        (1 - t) * G S' + t * G (S' + 1) ≤
          t * (∑ b' : Fin m → Bool,
            (∏ j : Fin m, (if b' j then x' j else 1 - x' j)) *
              G (a + 1 + ∑ j : Fin m, (if b' j then (1 : ℝ) else 0))) +
          (1 - t) * (∑ b' : Fin m → Bool,
            (∏ j : Fin m, (if b' j then x' j else 1 - x' j)) *
              G (a + ∑ j : Fin m, (if b' j then (1 : ℝ) else 0))) := by
      rw [add_comm]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ih_lo (sub_nonneg.mpr (hx 0).2))
      rw [show S' + 1 = (a + 1) + ∑ j : Fin m, x' j by dsimp only [S']; ring]
      exact mul_le_mul_of_nonneg_left ih_hi (hx 0).1
    refine hconv.trans (hbound.trans_eq ?_)
    let f : (Fin (m + 1) → Bool) → ℝ := fun b ↦
      (∏ i : Fin (m + 1), (if b i then x i else 1 - x i)) *
        G (a + ∑ i : Fin (m + 1), (if b i then (1 : ℝ) else 0))
    have heq_sum :
        ∑ b : Fin (m + 1) → Bool, f b =
          ∑ p : Bool × (Fin m → Bool), f (Fin.cons (α := fun _ ↦ Bool) p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool))
        (fun p ↦ f (Fin.cons (α := fun _ ↦ Bool) p.1 p.2)) f (fun _ ↦ rfl)).symm
    rw [heq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only [f]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b' _ ↦ ?_; dsimp only [t, x']; rw [← add_assoc]; ring
    · refine Finset.sum_congr rfl fun b' _ ↦ ?_; dsimp only [t, x']; ring

private lemma prod_bool_pow_exp_mul_binaryKLDiv {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {m : ℕ} (hm : m ≤ N) :
    μ ^ m * (1 - μ) ^ (N - m) * Real.exp ((N : ℝ) * binaryKLDiv ((m : ℝ) / N) μ) =
      ((m : ℝ) / N) ^ m * (1 - (m : ℝ) / N) ^ (N - m) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.cast_zero, zero_div, sub_zero, one_pow,
      mul_one, binaryKLDiv_zero_left]
    rw [show (N : ℝ) * (-Real.log (1 - μ)) = Real.log (1 - μ) * (-(N : ℝ)) by ring,
      Real.exp_mul, Real.exp_log (sub_pos.mpr hμ1), Real.rpow_neg (sub_pos.mpr hμ1).le,
      Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero N (sub_pos.mpr hμ1).ne')]
  · rcases eq_or_lt_of_le hm with rfl | hmn
    · simp only [Nat.sub_self, pow_zero, mul_one, div_self hN_pos.ne', one_pow,
        binaryKLDiv_one_left]
      rw [show (m : ℝ) * (-Real.log μ) = Real.log μ * (-(m : ℝ)) by ring,
        Real.exp_mul, Real.exp_log hμ0, Real.rpow_neg hμ0.le, Real.rpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero m hμ0.ne')]
    · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have h1m_pos : 0 < 1 - (m : ℝ) / N :=
        sub_pos.mpr ((div_lt_one hN_pos).mpr (by exact_mod_cast hmn))
      have hmn_cast : (N : ℝ) * (1 - (m : ℝ) / N) = ((N - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmn.le]; field_simp [hN_pos.ne']
      rw [binaryKLDiv_def]
      have harg : (N : ℝ) * ((m : ℝ) / N * Real.log ((m : ℝ) / N / μ) +
          (1 - (m : ℝ) / N) * Real.log ((1 - (m : ℝ) / N) / (1 - μ))) =
          Real.log ((m : ℝ) / N / μ) * (m : ℝ) +
            Real.log ((1 - (m : ℝ) / N) / (1 - μ)) * ((N - m : ℕ) : ℝ) := by
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hN_pos.ne', ← mul_assoc, hmn_cast]; ring
      rw [harg, Real.exp_add, Real.exp_mul, Real.exp_mul,
        Real.exp_log (div_pos (div_pos hm_r hN_pos) hμ0),
        Real.exp_log (div_pos h1m_pos (sub_pos.mpr hμ1)),
        Real.rpow_natCast, Real.rpow_natCast]
      simp only [div_pow]
      field_simp [hμ0.ne', (sub_pos.mpr hμ1).ne']

private lemma sum_bool_weight_eq_choose {N : ℕ} (g : ℕ → ℝ) :
    ∑ b : Fin N → Bool, g (Finset.univ.filter (fun i ↦ b i = true)).card =
      ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * g m := by
  let e : (Fin N → Bool) ≃ Finset (Fin N) :=
    { toFun := fun b ↦ Finset.univ.filter (fun i ↦ b i = true)
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  have h1 : ∑ b : Fin N → Bool, g (Finset.univ.filter (fun i ↦ b i = true)).card =
      ∑ s : Finset (Fin N), g s.card :=
    Fintype.sum_equiv e (fun b ↦ g (e b).card) (fun s ↦ g s.card) (fun _ ↦ rfl)
  rw [h1]
  have huniv : (Finset.univ : Finset (Finset (Fin N))) =
      (Finset.range (N + 1)).biUnion (fun m ↦ Finset.powersetCard m Finset.univ) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m ↦ Finset.powersetCard m (Finset.univ : Finset (Fin N))) := by
    intro m₁ _ m₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)
  rw [huniv, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcon : ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), g s.card =
      ∑ _s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), g m :=
    Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hcon, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f μ :=
  .of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]; exact (hf x).2)

private lemma erealExp_coe_eq_ofReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    EReal.exp (x : EReal) = ENNReal.ofReal (Real.exp x.toReal) := by
  lift x to ℝ≥0 using hx; rfl

private lemma erealExp_coe_mul_eq_ofReal {N : ℕ} {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    EReal.exp (((N : ℝ≥0∞) * x : ℝ≥0∞) : EReal) =
      ENNReal.ofReal (Real.exp ((N : ℝ) * x.toReal)) := by
  rw [erealExp_coe_eq_ofReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hx),
    ENNReal.toReal_mul, ENNReal.toReal_natCast]

private lemma ofReal_exp_mul_toReal_le_erealExp {N : ℕ} (x : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp ((N : ℝ) * x.toReal)) ≤
      EReal.exp (((N : ℝ≥0∞) * x : ℝ≥0∞) : EReal) := by
  by_cases hx : x = ⊤
  · subst hx
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [ENNReal.toReal_top, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
        ENNReal.mul_top (Nat.cast_ne_zero.mpr hN.ne')]
      simp
  · exact (erealExp_coe_mul_eq_ofReal hx).symm.le

private lemma bool_prod_filter_eq_pow {N : ℕ} (b : Fin N → Bool) (μ : ℝ) :
    (∏ i : Fin N, (if b i then μ else 1 - μ)) =
      μ ^ (Finset.univ.filter (fun i ↦ b i = true)).card *
        (1 - μ) ^ (N - (Finset.univ.filter (fun i ↦ b i = true)).card) := by
  set s : Finset (Fin N) := Finset.univ.filter (fun i ↦ b i = true)
  have hadd : s.card + (Finset.univ.filter (fun i ↦ ¬ b i = true)).card = N := by
    simpa [s, Finset.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N))) (p := fun i ↦ b i = true)
  have hcompl : (Finset.univ.filter (fun i ↦ ¬ b i = true)).card = N - s.card := by omega
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ b i = true)]
  have h1 : ∏ i ∈ s, (if b i then μ else 1 - μ) = μ ^ s.card :=
    (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]).trans
      (Finset.prod_const μ)
  have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ b i = true), (if b i then μ else 1 - μ) =
      (1 - μ) ^ (N - s.card) :=
    (Finset.prod_congr rfl fun i hi ↦ by
        simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2]).trans
      ((Finset.prod_const (1 - μ)).trans (by rw [hcompl]))
  rw [h1, h2]

private lemma lintegral_prod_bool_weight {α : Type*} [MeasurableSpace α] (P_X : Measure α)
    [IsProbabilityMeasure P_X] {N : ℕ} {f : α → ℝ} (hf_meas : Measurable f)
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (b : Fin N → Bool) :
    ∫⁻ x : Fin N → α,
        ENNReal.ofReal (∏ i : Fin N, (if b i then f (x i) else 1 - f (x i)))
        ∂(Measure.pi fun _ : Fin N ↦ P_X) =
      ENNReal.ofReal (∏ i : Fin N, (if b i then ∫ z, f z ∂P_X else 1 - ∫ z, f z ∂P_X)) := by
  let w : Bool → ℝ → ℝ := fun c u ↦ if c then u else 1 - u
  have hf_int : Integrable f P_X := integrable_of_mem_Icc P_X hf_meas hf
  have hw_mem : ∀ c u, u ∈ Set.Icc (0 : ℝ) 1 → w c u ∈ Set.Icc (0 : ℝ) 1 := fun c u hu ↦ by
    cases c <;> simp only [w, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
    · exact hu
  have hw_int : ∀ c : Bool, Integrable (fun z ↦ w c (f z)) P_X := fun c ↦
    integrable_of_mem_Icc P_X (by cases c <;> [exact measurable_const.sub hf_meas; exact hf_meas])
      fun z ↦ hw_mem c (f z) (hf z)
  have hprod_int : Integrable (fun x : Fin N → α ↦ ∏ i : Fin N, w (b i) (f (x i)))
      (Measure.pi fun _ : Fin N ↦ P_X) :=
    Integrable.fin_nat_prod fun i ↦ hw_int (b i)
  have hprod_nn : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ P_X),
      0 ≤ ∏ i : Fin N, w (b i) (f (x i)) :=
    Filter.Eventually.of_forall fun x ↦
      Finset.prod_nonneg fun i _ ↦ (hw_mem (b i) (f (x i)) (hf (x i))).1
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn,
    integral_fin_nat_prod_eq_prod (fun i z ↦ w (b i) (f z))]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases b i <;> simp only [w, ↓reduceIte, Bool.false_eq_true]
  rw [integral_sub (integrable_const 1) hf_int, integral_const, probReal_univ, one_smul]

/-- **Single-hypothesis exponential binary-KL moment bound** (`EReal.exp` form): for `N ≥ 8` and
any measurable `[0, 1]`-valued function `f : α → [0, 1]` with mean `μ = ∫ z, f z ∂P_X`,
`∫⁻ x, EReal.exp (N * binaryKL (empiricalExpectation x f) μ) ∂P_X^⊗N ≤ ENNReal.ofReal (2 * √N)`. -/
theorem lintegral_erealExp_mul_binaryKL_le {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X] {N : ℕ} (hN : 8 ≤ N)
    {f : α → ℝ} (hf_meas : Measurable f) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ x : Fin N → α,
      EReal.exp (((N : ℝ≥0∞) *
        binaryKL ⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩
          ⟨∫ z, f z ∂P_X, integral_mem_Icc P_X hf⟩ : ℝ≥0∞) : EReal)
      ∂(Measure.pi fun _ : Fin N ↦ P_X) ≤ ENNReal.ofReal (2 * Real.sqrt N) := by
  set μ : ℝ := ∫ z, f z ∂P_X
  have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := integral_mem_Icc P_X hf
  set μUnit : unitInterval := ⟨μ, hμ_mem⟩
  have h1_le_2sqrt : ENNReal.ofReal 1 ≤ ENNReal.ofReal (2 * Real.sqrt N) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt_ge : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have hf_int : Integrable f P_X := integrable_of_mem_Icc P_X hf_meas hf
  rcases hμ_mem.1.eq_or_lt with hμ0 | hμ0
  · have hae_z : ∀ᵐ z ∂P_X, f z = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun z ↦ (hf z).1)
        hf_int).mp hμ0.symm
    have hae_x : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ P_X), ∀ i : Fin N, f (x i) = 0 := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin N ↦ P_X) i).quasiMeasurePreserving.ae hae_z
    have hae_one : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ P_X),
        EReal.exp (((N : ℝ≥0∞) *
          binaryKL ⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩
            μUnit : ℝ≥0∞) : EReal) = 1 := by
      filter_upwards [hae_x] with x hx
      have hunit0 :
          (⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩ : unitInterval) = 0 :=
        Subtype.ext (by simp [empiricalExpectation_def, hx])
      rw [hunit0, show μUnit = 0 from Subtype.ext hμ0.symm, binaryKL_self, mul_zero]; simp
    rw [lintegral_congr_ae hae_one, lintegral_one, measure_univ, ← ENNReal.ofReal_one]
    exact h1_le_2sqrt
  · rcases hμ_mem.2.eq_or_lt with hμ1 | hμ1
    · have hmean_g : ∫ z, (1 - f z) ∂P_X = 0 := by
        rw [integral_sub (integrable_const 1) hf_int, integral_const, probReal_univ, one_smul]
        linarith
      have hae_z : ∀ᵐ z ∂P_X, f z = 1 :=
        ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun z ↦
          sub_nonneg.mpr (hf z).2) ((integrable_const 1).sub hf_int)).mp hmean_g).mono
          fun z hz ↦ by simp only [Pi.zero_apply] at hz; linarith
      have hae_x : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ P_X), ∀ i : Fin N, f (x i) = 1 := by
        rw [ae_all_iff]; intro i
        exact (measurePreserving_eval (fun _ : Fin N ↦ P_X) i).quasiMeasurePreserving.ae hae_z
      have hae_one : ∀ᵐ x ∂(Measure.pi fun _ : Fin N ↦ P_X),
          EReal.exp (((N : ℝ≥0∞) *
            binaryKL ⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩
              μUnit : ℝ≥0∞) : EReal) = 1 := by
        filter_upwards [hae_x] with x hx
        have hunit1 :
            (⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩ : unitInterval) = 1 :=
          Subtype.ext (by
            simp only [empiricalExpectation_def, hx, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, mul_one]
            rw [Fintype.card_fin]
            exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)))
        rw [hunit1, show μUnit = 1 from Subtype.ext hμ1, binaryKL_self, mul_zero]; simp
      rw [lintegral_congr_ae hae_one, lintegral_one, measure_univ, ← ENNReal.ofReal_one]
      exact h1_le_2sqrt
    · let G : ℝ → ℝ := fun s ↦ Real.exp ((N : ℝ) * binaryKLDiv (s / N) μ)
      have hG_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) N) G :=
        convexOn_exp_mul_binaryKLDiv_div (by omega) hμ0 hμ1
      let w : Bool → ℝ → ℝ := fun b u ↦ if b then u else 1 - u
      have hw_nonneg : ∀ b u, u ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ w b u := fun b u hu ↦ by
        cases b <;> [exact sub_nonneg.mpr hu.2; exact hu.1]
      have hw_meas : ∀ b : Bool, Measurable (fun z ↦ w b (f z)) := fun b ↦ by
        cases b <;> [exact measurable_const.sub hf_meas; exact hf_meas]
      have hemp_div : ∀ x : Fin N → α,
          empiricalExpectation x f = (∑ i : Fin N, f (x i)) / N := fun x ↦ by
        rw [empiricalExpectation_def, inv_mul_eq_div, Fintype.card_fin]
      have hint_eq : ∀ x : Fin N → α,
          EReal.exp (((N : ℝ≥0∞) *
            binaryKL ⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩
              μUnit : ℝ≥0∞) : EReal) =
            ENNReal.ofReal (G (∑ i : Fin N, f (x i))) := fun x ↦ by
        set pUnit : unitInterval := ⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩
        rw [erealExp_coe_mul_eq_ofReal (binaryKL_ne_top_of_pos_of_lt_one pUnit hμ0 hμ1),
          toReal_binaryKL_eq_binaryKLDiv pUnit hμ0 hμ1]
        dsimp only [G, pUnit]
        rw [hemp_div x]
      have hpoint : ∀ x : Fin N → α,
          ENNReal.ofReal (G (∑ i : Fin N, f (x i))) ≤
            ∑ b : Fin N → Bool,
              ENNReal.ofReal (G (∑ i : Fin N, (if b i then (1 : ℝ) else 0))) *
                ENNReal.ofReal (∏ i : Fin N, w (b i) (f (x i))) := by
        intro x
        have hconv_x := ENNReal.ofReal_le_ofReal (by
          simpa only [zero_add] using convexOn_apply_add_sum_le_bool_sum N 0 G
            (by simpa only [zero_add] using hG_conv) (fun i ↦ f (x i)) (fun i ↦ hf (x i)))
        refine hconv_x.trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg
          (Finset.prod_nonneg fun i _ ↦ hw_nonneg (b i) (f (x i)) (hf (x i)))
          (by dsimp only [G]; positivity)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mul_comm (∏ i : Fin N, w (b i) (f (x i))),
          ENNReal.ofReal_mul (by dsimp only [G]; positivity)]
      calc ∫⁻ x : Fin N → α,
              EReal.exp (((N : ℝ≥0∞) *
                binaryKL ⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩
                  μUnit : ℝ≥0∞) : EReal)
              ∂(Measure.pi fun _ : Fin N ↦ P_X)
          = ∫⁻ x : Fin N → α, ENNReal.ofReal (G (∑ i : Fin N, f (x i)))
              ∂(Measure.pi fun _ : Fin N ↦ P_X) := lintegral_congr hint_eq
        _ ≤ ∫⁻ x : Fin N → α,
              ∑ b : Fin N → Bool,
                ENNReal.ofReal (G (∑ i : Fin N, (if b i then (1 : ℝ) else 0))) *
                  ENNReal.ofReal (∏ i : Fin N, w (b i) (f (x i)))
              ∂(Measure.pi fun _ : Fin N ↦ P_X) := lintegral_mono hpoint
        _ = ∑ b : Fin N → Bool,
              ∫⁻ x : Fin N → α,
                ENNReal.ofReal (G (∑ i : Fin N, (if b i then (1 : ℝ) else 0))) *
                  ENNReal.ofReal (∏ i : Fin N, w (b i) (f (x i)))
              ∂(Measure.pi fun _ : Fin N ↦ P_X) := by
            refine lintegral_finsetSum Finset.univ fun b _ ↦ ?_
            refine Measurable.mul measurable_const (ENNReal.measurable_ofReal.comp ?_)
            exact Finset.measurable_fun_prod Finset.univ fun i _ ↦
              (hw_meas (b i)).comp (measurable_pi_apply i)
        _ = ∑ b : Fin N → Bool,
              ENNReal.ofReal (G (∑ i : Fin N, (if b i then (1 : ℝ) else 0))) *
                ENNReal.ofReal (∏ i : Fin N, w (b i) μ) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact congrArg _ (lintegral_prod_bool_weight P_X hf_meas hf b)
        _ = ENNReal.ofReal (∑ b : Fin N → Bool,
              (∏ i : Fin N, w (b i) μ) * G (∑ i : Fin N, (if b i then (1 : ℝ) else 0))) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦
              mul_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nonneg (b i) μ hμ_mem)
                (by dsimp only [G]; positivity)]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← ENNReal.ofReal_mul (by dsimp only [G]; positivity), mul_comm (G _)]
        _ ≤ ENNReal.ofReal (2 * Real.sqrt N) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hrewrite :
                ∑ b : Fin N → Bool,
                  (∏ i : Fin N, w (b i) μ) * G (∑ i : Fin N, (if b i then (1 : ℝ) else 0)) =
                  ∑ b : Fin N → Bool,
                    ((Finset.univ.filter (fun i ↦ b i = true)).card |> fun m ↦
                      μ ^ m * (1 - μ) ^ (N - m) * G (m : ℝ)) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              have hs_sum : ∑ i : Fin N, (if b i then (1 : ℝ) else 0) =
                  ((Finset.univ.filter (fun i ↦ b i = true)).card : ℝ) := by
                rw [← Finset.sum_filter (p := fun i ↦ b i = true)]; simp
              dsimp only [w]; rw [hs_sum, bool_prod_filter_eq_pow b μ]
            rw [hrewrite, sum_bool_weight_eq_choose (fun m ↦ μ ^ m * (1 - μ) ^ (N - m) * G (m : ℝ))]
            have hterm_eq :
                ∑ m ∈ Finset.range (N + 1),
                  (N.choose m : ℝ) * (μ ^ m * (1 - μ) ^ (N - m) * G (m : ℝ)) =
                  ∑ m ∈ Finset.range (N + 1),
                    (N.choose m : ℝ) * ((m : ℝ) / N) ^ m * (1 - (m : ℝ) / N) ^ (N - m) :=
              Finset.sum_congr rfl fun m hm ↦ by
                have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                rw [prod_bool_pow_exp_mul_binaryKLDiv (by omega) hμ0 hμ1 hm_le]; ring
            exact hterm_eq ▸ sum_choose_mul_div_pow_le_two_mul_sqrt hN

/-- **Single-hypothesis exponential binary-KL moment bound** (real `.toReal` form). -/
theorem lintegral_exp_mul_toReal_binaryKL_le {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X] {N : ℕ} (hN : 8 ≤ N)
    {f : α → ℝ} (hf_meas : Measurable f) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ x : Fin N → α,
      ENNReal.ofReal (Real.exp ((N : ℝ) *
        (binaryKL ⟨empiricalExpectation x f, empiricalExpectation_mem_Icc x hf⟩
          ⟨∫ z, f z ∂P_X, integral_mem_Icc P_X hf⟩).toReal))
      ∂(Measure.pi fun _ : Fin N ↦ P_X) ≤ ENNReal.ofReal (2 * Real.sqrt N) :=
  (lintegral_mono fun _ ↦ ofReal_exp_mul_toReal_le_erealExp _).trans
    (lintegral_erealExp_mul_binaryKL_le P_X hN hf_meas hf)

end SingleHypothesisMoment

/-! ### 3. Posterior Jensen inequality for `binaryKL` -/

section PosteriorJensen

private lemma mul_log_sub_mul_le_mul_log_div {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) :
    a * Real.log t - b * (t - 1) ≤ a * Real.log (a / b) - a + b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_sub, zero_div, Real.log_zero, sub_zero]
    linarith [mul_pos hb ht]
  · have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos ht hb) ha_pos)) ha
    have hlog_eq : a * Real.log (t * b / a) = a * Real.log t - a * Real.log (a / b) := by
      rw [Real.log_div (mul_pos ht hb).ne' ha_pos.ne', Real.log_mul ht.ne' hb.ne',
        Real.log_div ha_pos.ne' hb.ne']
      ring
    have hrhs_eq : a * (t * b / a - 1) = b * t - a := by field_simp [ha_pos.ne']
    rw [hlog_eq, hrhs_eq] at hlog
    linarith

private lemma measurable_binaryKL_pair {ℋ : Type*} [MeasurableSpace ℋ]
    {p q : ℋ → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (fun h ↦ binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩) :=
  lowerSemicontinuous_binaryKL.measurable.comp
    ((hp_meas.subtype_mk (h := hp)).prodMk (hq_meas.subtype_mk (h := hq)))

private lemma integrable_toReal_binaryKL {ℋ : Type*} [MeasurableSpace ℋ]
    (Q : Measure ℋ) {p q : ℋ → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1)
    (htop : ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q ≠ ⊤) :
    Integrable (fun h ↦ (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal) Q ∧
      ENNReal.ofReal (∫ h, (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal ∂Q) =
        ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q := by
  have hbm : Measurable (fun h ↦ binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩) :=
    measurable_binaryKL_pair hp_meas hq_meas hp hq
  have hae_fin : ∀ᵐ h ∂Q, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ≠ ⊤ :=
    (ae_lt_top hbm htop).mono fun _ h ↦ h.ne
  have hae_eq : (fun h ↦ ENNReal.ofReal (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal) =ᵐ[Q]
      fun h ↦ binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ :=
    hae_fin.mono fun _ h ↦ ENNReal.ofReal_toReal h
  have hint : Integrable (fun h ↦ (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal) Q := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hbm.ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), lintegral_congr_ae hae_eq]
    exact htop
  refine ⟨hint, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), lintegral_congr_ae hae_eq]

private lemma binaryKL_variational_pointwise {p q t₁ t₂ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hfin : binaryKL ⟨p, hp⟩ ⟨q, hq⟩ ≠ ⊤) :
    (p * Real.log t₁ - q * (t₁ - 1)) +
      ((1 - p) * Real.log t₂ - (1 - q) * (t₂ - 1)) ≤
      (binaryKL ⟨p, hp⟩ ⟨q, hq⟩).toReal := by
  rcases hq.1.eq_or_lt with hq0 | hq0
  · have hp0 : p = 0 := by
      by_contra hpne
      have hqu : (⟨q, hq⟩ : unitInterval) = 0 := Subtype.ext hq0.symm
      have hpne' : (⟨p, hp⟩ : unitInterval) ≠ 0 := fun h' ↦ hpne (congrArg Subtype.val h')
      simp [hqu, binaryKL_zero_right, hpne'] at hfin
    rw [show (⟨p, hp⟩ : unitInterval) = 0 from Subtype.ext hp0,
      show (⟨q, hq⟩ : unitInterval) = 0 from Subtype.ext hq0.symm,
      binaryKL_self, ENNReal.toReal_zero]
    simp only [← hq0, hp0, zero_mul, sub_zero, zero_add, one_mul]
    linarith [Real.log_le_sub_one_of_pos ht₂]
  · rcases hq.2.eq_or_lt with hq1 | hq1
    · have hp1 : p = 1 := by
        by_contra hpne
        have hqu : (⟨q, hq⟩ : unitInterval) = 1 := Subtype.ext hq1
        have hpne' : (⟨p, hp⟩ : unitInterval) ≠ 1 := fun h' ↦ hpne (congrArg Subtype.val h')
        simp [hqu, binaryKL_one_right, hpne'] at hfin
      rw [show (⟨p, hp⟩ : unitInterval) = 1 from Subtype.ext hp1,
        show (⟨q, hq⟩ : unitInterval) = 1 from Subtype.ext hq1,
        binaryKL_self, ENNReal.toReal_zero]
      simp only [hq1, hp1, sub_self, zero_mul, add_zero, one_mul]
      linarith [Real.log_le_sub_one_of_pos ht₁]
    · have h1 := mul_log_sub_mul_le_mul_log_div hp.1 hq0 ht₁
      have h2 := mul_log_sub_mul_le_mul_log_div (sub_nonneg.mpr hp.2) (sub_pos.mpr hq1) ht₂
      rw [toReal_binaryKL_eq_binaryKLDiv ⟨p, hp⟩ hq0 hq1, binaryKLDiv_def]
      linarith

private lemma binaryKL_integral_le_lintegral_of_lt_one {ℋ : Type*} [MeasurableSpace ℋ]
    (Q : Measure ℋ) [IsProbabilityMeasure Q] {p q : ℋ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1)
    (hR1 : ∫ h, q h ∂Q < 1) (hP0 : ∫ h, p h ∂Q = 0) :
    binaryKL ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp⟩ ⟨∫ h, q h ∂Q, integral_mem_Icc Q hq⟩ ≤
      ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q := by
  set R : ℝ := ∫ h, q h ∂Q
  have hbm : Measurable (fun h ↦ binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩) :=
    measurable_binaryKL_pair hp_meas hq_meas hp hq
  by_cases htop : ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q = ⊤
  · simp [htop]
  obtain ⟨hψ_int, hψ_eq⟩ := integrable_toReal_binaryKL Q hp_meas hq_meas hp hq htop
  have hae_fin : ∀ᵐ h ∂Q, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ≠ ⊤ :=
    (ae_lt_top hbm htop).mono fun _ h ↦ h.ne
  have hp_int : Integrable p Q := integrable_of_mem_Icc Q hp_meas hp
  have hq_int : Integrable q Q := integrable_of_mem_Icc Q hq_meas hq
  have hae_p0 : ∀ᵐ h ∂Q, p h = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun h ↦ (hp h).1) hp_int).mp hP0
  let φ : ℋ → ℝ := fun h ↦ -Real.log (1 - R) - ((1 - q h) / (1 - R) - 1)
  have hφ_int : Integrable φ Q :=
    (integrable_const (-Real.log (1 - R))).sub
      ((((integrable_const 1).sub hq_int).div_const (1 - R)).sub (integrable_const 1))
  have hae_le : φ ≤ᵐ[Q] fun h ↦ (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal := by
    filter_upwards [hae_fin, hae_p0] with h hfin hp0
    have hpunit : (⟨p h, hp h⟩ : unitInterval) = 0 := Subtype.ext hp0
    have hq_lt1 : q h < 1 := by
      by_contra hge; push Not at hge
      have hqu : (⟨q h, hq h⟩ : unitInterval) = 1 := Subtype.ext (le_antisymm (hq h).2 hge)
      simp [hpunit, hqu, binaryKL_one_right] at hfin
    rw [hpunit, binaryKL_zero_left hq_lt1, ENNReal.toReal_ofReal
      (neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hq_lt1).le (by linarith [(hq h).1])))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq_lt1) (sub_pos.mpr hR1))
    rw [Real.log_div (sub_pos.mpr hq_lt1).ne' (sub_pos.mpr hR1).ne'] at hlog
    dsimp only [φ]; linarith
  have hφ_integral : ∫ h, φ h ∂Q = -Real.log (1 - R) := by
    have h1_sub : ∫ h, (1 - q h) ∂Q = 1 - R := by
      rw [integral_sub (f := fun _ ↦ (1 : ℝ)) (g := q) (integrable_const 1) hq_int,
        integral_const, probReal_univ, one_smul]
    have h2_int : ∫ h, (1 - q h) / (1 - R) ∂Q = 1 := by
      rw [integral_div, h1_sub, div_self (sub_pos.mpr hR1).ne']
    have hsub_int : ∫ h, ((1 - q h) / (1 - R) - 1) ∂Q = 0 := by
      rw [integral_sub (f := fun h ↦ (1 - q h) / (1 - R)) (g := fun _ ↦ (1 : ℝ))
        (((integrable_const 1).sub hq_int).div_const (1 - R)) (integrable_const 1),
        h2_int, integral_const, probReal_univ, one_smul, sub_self]
    rw [integral_sub (f := fun _ ↦ -Real.log (1 - R)) (g := fun h ↦ (1 - q h) / (1 - R) - 1)
        (integrable_const _)
        ((((integrable_const 1).sub hq_int).div_const (1 - R)).sub (integrable_const 1)),
      hsub_int, integral_const, probReal_univ, one_smul, sub_zero]
  have hreal_le : -Real.log (1 - R) ≤ ∫ h, (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal ∂Q :=
    hφ_integral ▸ integral_mono_ae hφ_int hψ_int hae_le
  rw [show (⟨∫ h, p h ∂Q, integral_mem_Icc Q hp⟩ : unitInterval) = 0 from Subtype.ext hP0,
    binaryKL_zero_left (show (⟨R, integral_mem_Icc Q hq⟩ : unitInterval) < 1 from hR1),
    ← hψ_eq]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma binaryKL_integral_le_lintegral_interior {ℋ : Type*} [MeasurableSpace ℋ]
    (Q : Measure ℋ) [IsProbabilityMeasure Q] {p q : ℋ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1)
    (hP0 : 0 < ∫ h, p h ∂Q) (hP1 : ∫ h, p h ∂Q < 1)
    (hR0 : 0 < ∫ h, q h ∂Q) (hR1 : ∫ h, q h ∂Q < 1) :
    binaryKL ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp⟩ ⟨∫ h, q h ∂Q, integral_mem_Icc Q hq⟩ ≤
      ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q := by
  set P : ℝ := ∫ h, p h ∂Q
  set R : ℝ := ∫ h, q h ∂Q
  have hbm : Measurable (fun h ↦ binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩) :=
    measurable_binaryKL_pair hp_meas hq_meas hp hq
  by_cases htop : ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q = ⊤
  · simp [htop]
  obtain ⟨hψ_int, hψ_eq⟩ := integrable_toReal_binaryKL Q hp_meas hq_meas hp hq htop
  have hae_fin : ∀ᵐ h ∂Q, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ≠ ⊤ :=
    (ae_lt_top hbm htop).mono fun _ h ↦ h.ne
  have hp_int : Integrable p Q := integrable_of_mem_Icc Q hp_meas hp
  have hq_int : Integrable q Q := integrable_of_mem_Icc Q hq_meas hq
  let t₁ : ℝ := P / R
  let t₂ : ℝ := (1 - P) / (1 - R)
  have ht₁_pos : 0 < t₁ := div_pos hP0 hR0
  have ht₂_pos : 0 < t₂ := div_pos (sub_pos.mpr hP1) (sub_pos.mpr hR1)
  let φ : ℋ → ℝ := fun h ↦
    (p h * Real.log t₁ - q h * (t₁ - 1)) + ((1 - p h) * Real.log t₂ - (1 - q h) * (t₂ - 1))
  have h1a : Integrable (fun h ↦ p h * Real.log t₁) Q := hp_int.mul_const _
  have h1b : Integrable (fun h ↦ q h * (t₁ - 1)) Q := hq_int.mul_const _
  have h2a : Integrable (fun h ↦ (1 - p h) * Real.log t₂) Q :=
    ((integrable_const 1).sub hp_int).mul_const _
  have h2b : Integrable (fun h ↦ (1 - q h) * (t₂ - 1)) Q :=
    ((integrable_const 1).sub hq_int).mul_const _
  have hφ_int : Integrable φ Q := (h1a.sub h1b).add (h2a.sub h2b)
  have hae_le : φ ≤ᵐ[Q] fun h ↦ (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal :=
    hae_fin.mono fun h hfin ↦ binaryKL_variational_pointwise (hp h) (hq h) ht₁_pos ht₂_pos hfin
  have hφ_integral : ∫ h, φ h ∂Q = binaryKLDiv P R := by
    have hI1 : ∫ h, (p h * Real.log t₁ - q h * (t₁ - 1)) ∂Q = P * Real.log t₁ - R * (t₁ - 1) := by
      rw [integral_sub (f := fun h ↦ p h * Real.log t₁) (g := fun h ↦ q h * (t₁ - 1)) h1a h1b,
        integral_mul_const, integral_mul_const]
    have hI2 : ∫ h, ((1 - p h) * Real.log t₂ - (1 - q h) * (t₂ - 1)) ∂Q =
        (1 - P) * Real.log t₂ - (1 - R) * (t₂ - 1) := by
      rw [integral_sub (f := fun h ↦ (1 - p h) * Real.log t₂)
          (g := fun h ↦ (1 - q h) * (t₂ - 1)) h2a h2b,
        integral_mul_const, integral_mul_const,
        integral_sub (f := fun _ ↦ (1 : ℝ)) (g := p) (integrable_const 1) hp_int,
        integral_sub (f := fun _ ↦ (1 : ℝ)) (g := q) (integrable_const 1) hq_int,
        integral_const, probReal_univ, one_smul]
    rw [integral_add (f := fun h ↦ p h * Real.log t₁ - q h * (t₁ - 1))
        (g := fun h ↦ (1 - p h) * Real.log t₂ - (1 - q h) * (t₂ - 1))
        (h1a.sub h1b) (h2a.sub h2b), hI1, hI2]
    dsimp only [t₁, t₂]
    rw [binaryKLDiv_def]
    field_simp [hR0.ne', (sub_pos.mpr hR1).ne']
    ring
  have hreal_le : binaryKLDiv P R ≤ ∫ h, (binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩).toReal ∂Q :=
    hφ_integral ▸ integral_mono_ae hφ_int hψ_int hae_le
  rw [binaryKL_eq_ofReal_binaryKLDiv ⟨P, integral_mem_Icc Q hp⟩ hR0 hR1, ← hψ_eq]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma binaryKL_integral_le_lintegral_zero_right {ℋ : Type*} [MeasurableSpace ℋ]
    (Q : Measure ℋ) [IsProbabilityMeasure Q] {p q : ℋ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1)
    (hR0 : ∫ h, q h ∂Q = 0) :
    binaryKL ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp⟩ ⟨∫ h, q h ∂Q, integral_mem_Icc Q hq⟩ ≤
      ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q := by
  have hP_mem := integral_mem_Icc Q hp
  have hR_mem := integral_mem_Icc Q hq
  rcases hP_mem.1.eq_or_lt with hP0 | hP0
  · rw [show (⟨∫ h, p h ∂Q, hP_mem⟩ : unitInterval) = 0 from Subtype.ext hP0.symm,
      show (⟨∫ h, q h ∂Q, hR_mem⟩ : unitInterval) = 0 from Subtype.ext hR0, binaryKL_self]
    exact bot_le
  · have hp_int : Integrable p Q := integrable_of_mem_Icc Q hp_meas hp
    have hq_int : Integrable q Q := integrable_of_mem_Icc Q hq_meas hq
    have hae_q0 : ∀ᵐ h ∂Q, q h = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun h ↦ (hq h).1)
        hq_int).mp hR0
    let A : Set ℋ := {h | q h = 0 ∧ 0 < p h}
    have hQA_ne : Q A ≠ 0 := by
      intro hQA0
      have hae_notA : ∀ᵐ h ∂Q, h ∉ A := mem_ae_iff.mpr (by convert hQA0; ext x; simp)
      have hae_p0 : ∀ᵐ h ∂Q, p h = 0 := by
        filter_upwards [hae_q0, hae_notA] with h hq0 hnot
        exact le_antisymm (by by_contra hgt; exact hnot ⟨hq0, not_le.mp hgt⟩) (hp h).1
      linarith [integral_eq_zero_of_ae hae_p0]
    have hA_top : ∀ h ∈ A, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ = ⊤ := fun h ⟨hq0, hp0⟩ ↦ by
      have hqu : (⟨q h, hq h⟩ : unitInterval) = 0 := Subtype.ext hq0
      have hpu : (⟨p h, hp h⟩ : unitInterval) ≠ 0 := fun h' ↦ hp0.ne' (congrArg Subtype.val h')
      simp [hqu, binaryKL_zero_right, hpu]
    have hA_meas : MeasurableSet A :=
      (measurableSet_eq_fun hq_meas measurable_const).inter
        (measurableSet_lt measurable_const hp_meas)
    have hrhs_top : ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q = ⊤ := by
      rw [← top_le_iff]
      calc ⊤ = ⊤ * Q A := (ENNReal.top_mul hQA_ne).symm
        _ = ∫⁻ _h in A, (⊤ : ℝ≥0∞) ∂Q := (setLIntegral_const A ⊤).symm
        _ ≤ ∫⁻ h in A, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q :=
            setLIntegral_mono' hA_meas fun h hh ↦ le_of_eq (hA_top h hh).symm
        _ ≤ ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q := setLIntegral_le_lintegral A _
    rw [hrhs_top]
    exact le_top

private lemma binaryKL_integral_symm_transfer {ℋ : Type*} [MeasurableSpace ℋ]
    (Q : Measure ℋ) [IsProbabilityMeasure Q] {p q : ℋ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1) :
    (binaryKL ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp⟩ ⟨∫ h, q h ∂Q, integral_mem_Icc Q hq⟩ =
      binaryKL ⟨∫ h, (1 - p h) ∂Q, integral_mem_Icc Q
          fun h ↦ ⟨sub_nonneg.mpr (hp h).2, sub_le_self 1 (hp h).1⟩⟩
        ⟨∫ h, (1 - q h) ∂Q, integral_mem_Icc Q
          fun h ↦ ⟨sub_nonneg.mpr (hq h).2, sub_le_self 1 (hq h).1⟩⟩) ∧
    (∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q =
      ∫⁻ h, binaryKL ⟨1 - p h, ⟨sub_nonneg.mpr (hp h).2, sub_le_self 1 (hp h).1⟩⟩
        ⟨1 - q h, ⟨sub_nonneg.mpr (hq h).2, sub_le_self 1 (hq h).1⟩⟩ ∂Q) := by
  have hp_int : Integrable p Q := integrable_of_mem_Icc Q hp_meas hp
  have hq_int : Integrable q Q := integrable_of_mem_Icc Q hq_meas hq
  have hp_sub : ∫ h, (1 - p h) ∂Q = 1 - ∫ h, p h ∂Q := by
    rw [integral_sub (integrable_const 1) hp_int, integral_const, probReal_univ, one_smul]
  have hq_sub : ∫ h, (1 - q h) ∂Q = 1 - ∫ h, q h ∂Q := by
    rw [integral_sub (integrable_const 1) hq_int, integral_const, probReal_univ, one_smul]
  constructor
  · rw [← binaryKL_symm ⟨∫ h, p h ∂Q, _⟩ ⟨∫ h, q h ∂Q, _⟩]
    congr 1 <;> exact Subtype.ext (by simp [unitInterval.coe_symm_eq, hp_sub, hq_sub])
  · refine lintegral_congr fun h ↦ ?_
    rw [← binaryKL_symm ⟨p h, hp h⟩ ⟨q h, hq h⟩]; rfl

/-- **Integral Jensen inequality for `binaryKL`**: for any probability measure `Q` on `ℋ` and
measurable `[0, 1]`-valued functions `p, q : ℋ → [0, 1]`,
`binaryKL (∫ h, p h ∂Q) (∫ h, q h ∂Q) ≤ ∫⁻ h, binaryKL (p h) (q h) ∂Q`. -/
theorem binaryKL_integral_le_lintegral {ℋ : Type*} [MeasurableSpace ℋ]
    (Q : Measure ℋ) [IsProbabilityMeasure Q] {p q : ℋ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1) :
    binaryKL ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp⟩ ⟨∫ h, q h ∂Q, integral_mem_Icc Q hq⟩ ≤
      ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q := by
  have hP_mem := integral_mem_Icc Q hp
  have hR_mem := integral_mem_Icc Q hq
  have hp_int : Integrable p Q := integrable_of_mem_Icc Q hp_meas hp
  have hq_int : Integrable q Q := integrable_of_mem_Icc Q hq_meas hq
  have hp'_meas : Measurable (fun h ↦ 1 - p h) := measurable_const.sub hp_meas
  have hq'_meas : Measurable (fun h ↦ 1 - q h) := measurable_const.sub hq_meas
  have hp' : ∀ h, 1 - p h ∈ Set.Icc (0 : ℝ) 1 := fun h ↦
    ⟨sub_nonneg.mpr (hp h).2, sub_le_self 1 (hp h).1⟩
  have hq' : ∀ h, 1 - q h ∈ Set.Icc (0 : ℝ) 1 := fun h ↦
    ⟨sub_nonneg.mpr (hq h).2, sub_le_self 1 (hq h).1⟩
  have hsymm := binaryKL_integral_symm_transfer Q hp_meas hq_meas hp hq
  rcases hR_mem.1.eq_or_lt with hR0 | hR0
  · exact binaryKL_integral_le_lintegral_zero_right Q hp_meas hq_meas hp hq hR0.symm
  · rcases hR_mem.2.eq_or_lt with hR1 | hR1
    · rw [hsymm.1, hsymm.2]
      refine binaryKL_integral_le_lintegral_zero_right Q hp'_meas hq'_meas hp' hq' ?_
      rw [integral_sub (integrable_const 1) hq_int, integral_const, probReal_univ, one_smul, hR1,
        sub_self]
    · rcases hP_mem.1.eq_or_lt with hP0 | hP0
      · exact binaryKL_integral_le_lintegral_of_lt_one Q hp_meas hq_meas hp hq hR1 hP0.symm
      · rcases hP_mem.2.eq_or_lt with hP1 | hP1
        · rw [hsymm.1, hsymm.2]
          refine binaryKL_integral_le_lintegral_of_lt_one Q hp'_meas hq'_meas hp' hq' ?_ ?_
          · rw [integral_sub (integrable_const 1) hq_int, integral_const, probReal_univ, one_smul]
            linarith
          · rw [integral_sub (integrable_const 1) hp_int, integral_const, probReal_univ, one_smul,
              hP1, sub_self]
        · exact binaryKL_integral_le_lintegral_interior Q hp_meas hq_meas hp hq hP0 hP1 hR0 hR1

end PosteriorJensen

/-! ### 4. Maurer's PAC-Bayes-kl and `binaryKLUpperInv` Generalization Bounds -/

section MaurerPacBayes

private lemma measurable_integral_kernel_bernoulli {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α] (P_X : Measure α) [IsProbabilityMeasure P_X]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) :
    Measurable (fun h ↦ ∫ z, L h z ∂P_X) :=
  hL.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_empiricalExpectation_bernoulli {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α] {N : ℕ}
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) (x : Fin N → α) :
    Measurable (fun h ↦ empiricalExpectation x (L h)) := by
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    hL.comp (measurable_id.prodMk measurable_const))

private lemma measurable_joint_erealExp_mul_binaryKL {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α] (P_X : Measure α) [IsProbabilityMeasure P_X]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    Measurable (fun p : (Fin N → α) × ℋ ↦
      EReal.exp (((N : ℝ≥0∞) *
        binaryKL ⟨empiricalExpectation p.1 (L p.2), empiricalExpectation_mem_Icc p.1 (hL_bdd p.2)⟩
          ⟨∫ z, L p.2 z ∂P_X, integral_mem_Icc P_X (hL_bdd p.2)⟩ : ℝ≥0∞) : EReal)) := by
  have hemp_meas : Measurable (fun p : (Fin N → α) × ℋ ↦ empiricalExpectation p.1 (L p.2)) := by
    simp_rw [empiricalExpectation_def]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
      hL.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  have hrisk_meas : Measurable (fun p : (Fin N → α) × ℋ ↦ ∫ z, L p.2 z ∂P_X) :=
    (measurable_integral_kernel_bernoulli P_X hL).comp measurable_snd
  have hkl_meas : Measurable (fun p : (Fin N → α) × ℋ ↦
      binaryKL ⟨empiricalExpectation p.1 (L p.2), empiricalExpectation_mem_Icc p.1 (hL_bdd p.2)⟩
        ⟨∫ z, L p.2 z ∂P_X, integral_mem_Icc P_X (hL_bdd p.2)⟩) :=
    lowerSemicontinuous_binaryKL.measurable.comp
      ((hemp_meas.subtype_mk (h := fun p ↦ empiricalExpectation_mem_Icc p.1 (hL_bdd p.2))).prodMk
        (hrisk_meas.subtype_mk (h := fun p ↦ integral_mem_Icc P_X (hL_bdd p.2))))
  have hexp_mono : Monotone (fun x : ℝ≥0∞ ↦ EReal.exp (x : EReal)) :=
    fun _ _ h ↦ EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  exact hexp_mono.measurable.comp (measurable_const.mul hkl_meas)

/-- **Unconditional extended-real Maurer PAC-Bayes-kl inequality**: for any jointly measurable loss
`L : ℋ → α → [0, 1]`, sample size `N ≥ 8`, and confidence parameter `δ > 0`, there exists a
measurable event `E ⊆ (Fin N → α)` with `(Measure.pi fun _ : Fin N ↦ P_X).real E ≥ 1 - δ` such
that simultaneously for all `x ∈ E` and every probability measure `Q` on `ℋ` (without assuming
`klDiv Q P ≠ ∞`),
`(N : ℝ≥0∞) * binaryKL (∫ h, empiricalExpectation x (L h) ∂Q) (∫ h, (∫ z, L h z ∂P_X) ∂Q) ≤
  klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt N / δ))`. -/
theorem pacBayes_binaryKL_top
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 8 ≤ N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin N → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
        (N : ℝ≥0∞) *
          binaryKL
            ⟨∫ h, empiricalExpectation x (L h) ∂Q,
              integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
            ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
              integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩ ≤
          klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt N / δ)) := by
  let Pn : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ P_X
  let F : (Fin N → α) × ℋ → ℝ≥0∞ := fun p ↦
    EReal.exp (((N : ℝ≥0∞) *
      binaryKL ⟨empiricalExpectation p.1 (L p.2), empiricalExpectation_mem_Icc p.1 (hL_bdd p.2)⟩
        ⟨∫ z, L p.2 z ∂P_X, integral_mem_Icc P_X (hL_bdd p.2)⟩ : ℝ≥0∞) : EReal)
  have hF_meas : Measurable F := measurable_joint_erealExp_mul_binaryKL P_X hL hL_bdd N
  let M : (Fin N → α) → ℝ≥0∞ := fun x ↦ ∫⁻ h, F (x, h) ∂P
  have hM_meas : Measurable M := hF_meas.lintegral_prod_right
  have hM_int_le : ∫⁻ x, M x ∂Pn ≤ ENNReal.ofReal (2 * Real.sqrt N) := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hinner : ∀ h : ℋ, ∫⁻ x, F (x, h) ∂Pn ≤ ENNReal.ofReal (2 * Real.sqrt N) := fun h ↦
      lintegral_erealExp_mul_binaryKL_le P_X hN
        (hL.comp (measurable_const.prodMk measurable_id)) (hL_bdd h)
    exact (lintegral_mono hinner).trans_eq (by simp)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hthresh_pos : 0 < 2 * Real.sqrt N / δ :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hN_pos)) hδ0
  set ε : ℝ≥0∞ := ENNReal.ofReal (2 * Real.sqrt N / δ)
  let E_bad : Set (Fin N → α) := {x | ε ≤ M x}
  have hE_bad_meas : MeasurableSet E_bad := measurableSet_le measurable_const hM_meas
  have hmarkov : Pn E_bad ≤ ENNReal.ofReal δ := by
    have hmul := (mul_meas_ge_le_lintegral hM_meas ε).trans hM_int_le
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hthresh_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)] at hmul
    refine hmul.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hthresh_pos]
    congr 1; field_simp [hδ0.ne']
  have hE_bad_real : Pn.real E_bad ≤ δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov).trans_eq
      (ENNReal.toReal_ofReal hδ0.le)
  let E : Set (Fin N → α) := E_badᶜ
  have hE_meas : MeasurableSet E := hE_bad_meas.compl
  have hE_prob : 1 - δ ≤ Pn.real E := by
    have hcompl : Pn.real E_bad = 1 - Pn.real E := by
      rw [← compl_compl E_bad]; exact probReal_compl_eq_one_sub hE_meas
    linarith
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ ↦ ?_⟩
  have hMx_lt : M x < ε := by simpa [E, E_bad] using hx
  have hMx_ne_top : M x ≠ ⊤ := (lt_trans hMx_lt ENNReal.ofReal_lt_top).ne
  let g : ℋ → ℝ≥0∞ := fun h ↦
    (N : ℝ≥0∞) *
      binaryKL ⟨empiricalExpectation x (L h), empiricalExpectation_mem_Icc x (hL_bdd h)⟩
        ⟨∫ z, L h z ∂P_X, integral_mem_Icc P_X (hL_bdd h)⟩
  have hkl_pair_meas : Measurable (fun h ↦
      binaryKL ⟨empiricalExpectation x (L h), empiricalExpectation_mem_Icc x (hL_bdd h)⟩
        ⟨∫ z, L h z ∂P_X, integral_mem_Icc P_X (hL_bdd h)⟩) :=
    measurable_binaryKL_pair (measurable_empiricalExpectation_bernoulli hL x)
      (measurable_integral_kernel_bernoulli P_X hL)
      (fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h))
      (fun h ↦ integral_mem_Icc P_X (hL_bdd h))
  have hdv := @lintegral_le_klDiv_add_ofReal_log_lintegral_exp ℋ _ Q P _ _ g
    (measurable_const.mul hkl_pair_meas) hMx_ne_top
  change ∫⁻ h, g h ∂Q ≤ klDiv Q P + ENNReal.ofReal (Real.log (M x).toReal) at hdv
  have hMx_ge1 : 1 ≤ M x :=
    (by simp : (1 : ℝ≥0∞) = ∫⁻ _h : ℋ, 1 ∂P).trans_le
      (lintegral_mono fun _ ↦ EReal.one_le_exp_iff.mpr (EReal.coe_ennreal_nonneg _))
  have hMx_toReal_pos : 0 < (M x).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hMx_ge1).ne' hMx_ne_top
  have hlog_le : Real.log (M x).toReal ≤ Real.log (2 * Real.sqrt N / δ) :=
    Real.log_le_log hMx_toReal_pos (ENNReal.toReal_le_of_le_ofReal hthresh_pos.le hMx_lt.le)
  have hjensen :
      (N : ℝ≥0∞) *
        binaryKL
          ⟨∫ h, empiricalExpectation x (L h) ∂Q,
            integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
          ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
            integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩ ≤
        ∫⁻ h, g h ∂Q :=
    (mul_le_mul_right (binaryKL_integral_le_lintegral Q
      (measurable_empiricalExpectation_bernoulli hL x)
      (measurable_integral_kernel_bernoulli P_X hL)
      (fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h))
      (fun h ↦ integral_mem_Icc P_X (hL_bdd h))) N).trans_eq
      (lintegral_const_mul (N : ℝ≥0∞) (μ := Q) hkl_pair_meas).symm
  exact hjensen.trans (hdv.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hlog_le)))

/-- **Maurer's PAC-Bayes-kl inequality** (finite-KL measurable-event form): under the hypotheses of
`pacBayes_binaryKL_top`, there exists a measurable event `E ⊆ (Fin N → α)` with
`(Measure.pi fun _ : Fin N ↦ P_X).real E ≥ 1 - δ` such that for all `x ∈ E` and every probability
measure `Q` on `ℋ` with `klDiv Q P ≠ ∞`,
`binaryKL (∫ h, empiricalExpectation x (L h) ∂Q) (∫ h, (∫ z, L h z ∂P_X) ∂Q) ≤
  ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt N / δ)) / N)`. -/
theorem pacBayes_binaryKL
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 8 ≤ N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin N → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        binaryKL
          ⟨∫ h, empiricalExpectation x (L h) ∂Q,
            integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
          ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
            integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩ ≤
          ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt N / δ)) / N) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ := pacBayes_binaryKL_top P P_X hN hL hL_bdd hδ0
  by_cases hδ_big : 2 * Real.sqrt N / δ ≤ 1
  · have hE_zero : 1 - δ ≤ 0 := by
      have hsqrt_ge : 1 ≤ Real.sqrt N := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
      have h2_le_δ : 2 ≤ δ := by
        have := (div_le_one hδ0).mp hδ_big
        linarith
      linarith
    refine ⟨∅, MeasurableSet.empty, by simpa using hE_zero, fun x hx ↦ False.elim hx⟩
  · have hthresh_gt1 : 1 < 2 * Real.sqrt N / δ := lt_of_not_ge hδ_big
    have hlog_nn : 0 ≤ Real.log (2 * Real.sqrt N / δ) := (Real.log_pos hthresh_gt1).le
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    refine ⟨E, hE_meas, hE_prob, fun x hx Q _ hkl ↦ ?_⟩
    have hmul := hE_bd x hx Q
    rw [← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nn] at hmul
    rw [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast,
      ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top N)), mul_comm]
    exact hmul

/-- **Explicit `binaryKLUpperInv` Maurer PAC-Bayes inequality**: unconditional measurable-event
form requiring no `klDiv Q P ≠ ∞` assumption on `Q`. -/
theorem pacBayes_binaryKLInv
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 8 ≤ N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin N → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
        ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
          binaryKLUpperInv
            ⟨∫ h, empiricalExpectation x (L h) ∂Q,
              integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
            ((klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt N / δ))) / (N : ℝ≥0∞)) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ := pacBayes_binaryKL_top P P_X hN hL hL_bdd hδ0
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ ↦ ?_⟩
  let empU : unitInterval :=
    ⟨∫ h, empiricalExpectation x (L h) ∂Q,
      integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
  let popU : unitInterval :=
    ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
      integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩
  let C : ℝ≥0∞ := (klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt N / δ))) / (N : ℝ≥0∞)
  have hdiv : binaryKL empU popU ≤ C := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top N)), mul_comm]
    exact hE_bd x hx Q
  rcases le_or_gt empU popU with hpq | hqp
  · exact (le_binaryKLUpperInv_iff hpq C).mpr hdiv
  · exact (show (popU : ℝ) ≤ empU from hqp.le).trans (le_binaryKLUpperInv empU C)

/-- **Outer-measure PAC-Bayes-kl bound**: direct outer-measure lower bound on the possibly
non-measurable event where Maurer's `binaryKL` inequality holds simultaneously for all `Q`. -/
theorem pacBayes_binaryKL_outer
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 8 ≤ N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      (Measure.pi fun _ : Fin N ↦ P_X)
        {x : Fin N → α | ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
          (N : ℝ≥0∞) *
            binaryKL
              ⟨∫ h, empiricalExpectation x (L h) ∂Q,
                integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
              ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
                integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩ ≤
            klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt N / δ))} := by
  obtain ⟨E, _, hE_prob, hE_bd⟩ := pacBayes_binaryKL_top P P_X hN hL hL_bdd hδ0
  exact (ENNReal.ofReal_le_of_le_toReal hE_prob).trans (measure_mono hE_bd)

/-- **Outer-measure `binaryKLUpperInv` PAC-Bayes bound**: direct outer-measure lower bound on the
possibly non-measurable event where Maurer's explicit `binaryKLUpperInv` bound holds simultaneously
for every probability measure `Q`. -/
theorem pacBayes_binaryKLInv_outer
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 8 ≤ N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      (Measure.pi fun _ : Fin N ↦ P_X)
        {x : Fin N → α | ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
          ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
            binaryKLUpperInv
              ⟨∫ h, empiricalExpectation x (L h) ∂Q,
                integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
              ((klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt N / δ))) / (N : ℝ≥0∞))} := by
  obtain ⟨E, _, hE_prob, hE_bd⟩ := pacBayes_binaryKLInv P P_X hN hL hL_bdd hδ0
  exact (ENNReal.ofReal_le_of_le_toReal hE_prob).trans (measure_mono hE_bd)

end MaurerPacBayes

/-! ### 5. Non-vacuity witness -/

section Witness

private lemma isProbabilityMeasure_twoPoint_bernoulli {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]

private lemma integral_bool_twoPoint_bernoulli {μ : Measure Bool} [IsFiniteMeasure μ]
    (f : Bool → ℝ) :
    ∫ b, f b ∂μ = μ.real {true} * f true + μ.real {false} * f false := by
  rw [integral_fintype (f := f) (μ := μ) Integrable.of_finite, Fintype.sum_bool]
  simp [smul_eq_mul]

/-- **Non-vacuity witness**: on `Bool`, there exist non-uniform probability measures `P ≠ Q`, a
data law `P_X`, and a binary loss `L : Bool → Bool → [0, 1]` with `0 < klDiv Q P < ∞`, strictly
positive expected risk, and a nonempty measurable event on `Fin 8 → Bool` of probability `≥ 1 / 2`
satisfying both `pacBayes_binaryKL` and `pacBayes_binaryKLInv` at `N = 8, δ = 1 / 2`. -/
theorem exists_pacBayes_binaryKL_nontrivial_witness :
    ∃ (P Q P_X : Measure Bool) (L : Bool → Bool → ℝ)
      (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P_X ∧
      P ≠ Q ∧ P {true} ≠ P {false} ∧
      klDiv Q P ≠ ∞ ∧ 0 < (klDiv Q P).toReal ∧
      Measurable (Function.uncurry L) ∧
      (0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q) ∧
      (∀ [IsProbabilityMeasure Q] [IsProbabilityMeasure P_X],
        ∃ E : Set (Fin 8 → Bool), MeasurableSet E ∧
          1 / 2 ≤ (Measure.pi fun _ : Fin 8 ↦ P_X).real E ∧ E.Nonempty ∧
          ∀ x ∈ E,
            binaryKL
              ⟨∫ h, empiricalExpectation x (L h) ∂Q,
                integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
              ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
                integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩ ≤
              ENNReal.ofReal
                (((klDiv Q P).toReal + Real.log (2 * Real.sqrt 8 / (1 / 2))) / 8) ∧
            ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
              binaryKLUpperInv
                ⟨∫ h, empiricalExpectation x (L h) ∂Q,
                  integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
                ((klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt 8 / (1 / 2)))) /
                  (8 : ℝ≥0∞))) := by
  let P : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
  let Q : Measure Bool := (2 / 3 : ℝ≥0) • Measure.dirac true + (1 / 3 : ℝ≥0) • Measure.dirac false
  let P_X : Measure Bool :=
    (1 / 4 : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint_bernoulli (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_twoPoint_bernoulli (by norm_num)
  have hPX_prob : IsProbabilityMeasure P_X := isProbabilityMeasure_twoPoint_bernoulli (by norm_num)
  have hP_nonunif : P {true} ≠ P {false} := by
    intro h
    have h' := congr_arg ENNReal.toReal h
    simp [P] at h'
    norm_num at h'
  have hPQ_ne : P ≠ Q := by
    intro heq
    have h1 := congr_arg (fun m : Measure Bool ↦ m.real {true}) heq
    simp [P, Q, Measure.real] at h1
    norm_num at h1
  have hP_pos : ∀ b : Bool, P {b} ≠ 0 := fun b ↦ by cases b <;> simp [P]
  have hkl_eq : klDiv Q P = ENNReal.ofReal
      ((∑ b : Bool, Q.real {b} * Real.log (Q.real {b} / P.real {b})) +
        P.real Set.univ - Q.real Set.univ) :=
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_pos
  have hkl_ne_top : klDiv Q P ≠ ∞ := by rw [hkl_eq]; exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (klDiv Q P).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ hPQ_ne ?_) hkl_ne_top
    exact (klDiv_eq_zero_iff.mp h0).symm
  let L : Bool → Bool → ℝ := fun h z ↦ if h == z then 0 else 1
  have hL_meas : Measurable (Function.uncurry L) := Measurable.of_discrete
  have hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1 := fun h z ↦ by
    cases h <;> cases z <;> simp [L]
  have hPX_true : P_X.real {true} = 1 / 4 := by simp [P_X, Measure.real]
  have hPX_false : P_X.real {false} = 3 / 4 := by simp [P_X, Measure.real]
  have hQ_true : Q.real {true} = 2 / 3 := by simp [Q, Measure.real]
  have hQ_false : Q.real {false} = 1 / 3 := by simp [Q, Measure.real]
  have hrisk_pos : 0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q := by
    rw [integral_bool_twoPoint_bernoulli, integral_bool_twoPoint_bernoulli,
      integral_bool_twoPoint_bernoulli, hQ_true, hQ_false, hPX_true, hPX_false]
    simp [L]; norm_num
  refine ⟨P, Q, P_X, L, hL_bdd, hP_prob, hQ_prob, hPX_prob, hPQ_ne, hP_nonunif,
    hkl_ne_top, hkl_pos, hL_meas, hrisk_pos, fun [IsProbabilityMeasure Q]
      [IsProbabilityMeasure P_X] ↦ ?_⟩
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_binaryKL_top P P_X (N := 8) (by norm_num) hL_meas hL_bdd (δ := 1 / 2) (by norm_num)
  have hE_prob' : 1 / 2 ≤ (Measure.pi fun _ : Fin 8 ↦ P_X).real E := by
    norm_num at hE_prob; exact hE_prob
  have hE_ne : E.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob'; norm_num at hE_prob'
  refine ⟨E, hE_meas, hE_prob', hE_ne, fun x hx ↦ ?_⟩
  have hbd := hE_bd x hx Q
  norm_num only [Nat.cast_ofNat] at hbd
  have hkl_le :
      binaryKL
        ⟨∫ h, empiricalExpectation x (L h) ∂Q,
          integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
        ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
          integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩ ≤
        ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt 8 / (1 / 2))) / 8) := by
    have hlog_nn : 0 ≤ Real.log (2 * Real.sqrt 8 / (1 / 2)) := by
      refine Real.log_nonneg ?_
      have h1 : 1 ≤ Real.sqrt 8 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hmul := hbd
    rw [← ENNReal.ofReal_toReal hkl_ne_top, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nn]
      at hmul
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8),
      show ENNReal.ofReal (8 : ℝ) = (8 : ℝ≥0∞) by norm_num,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
    exact hmul
  refine ⟨hkl_le, ?_⟩
  let empU : unitInterval :=
    ⟨∫ h, empiricalExpectation x (L h) ∂Q,
      integral_mem_Icc Q fun h ↦ empiricalExpectation_mem_Icc x (hL_bdd h)⟩
  let popU : unitInterval :=
    ⟨∫ h, (∫ z, L h z ∂P_X) ∂Q,
      integral_mem_Icc Q fun h ↦ integral_mem_Icc P_X (hL_bdd h)⟩
  let C : ℝ≥0∞ :=
    (klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt 8 / (1 / 2)))) / (8 : ℝ≥0∞)
  have hdiv : binaryKL empU popU ≤ C := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
    exact hbd
  rcases le_or_gt empU popU with hpq | hqp
  · exact (le_binaryKLUpperInv_iff hpq C).mpr hdiv
  · exact (show (popU : ℝ) ≤ empU from hqp.le).trans (le_binaryKLUpperInv empU C)

end Witness

end ProbabilityTheory
