module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding Sample-Mean Concentration, Stochastic Bandits, and the UCB1 Policy

This module develops Chernoff–Hoeffding concentration inequalities for empirical sample means of
bounded independent random variables, the finite-armed stochastic multi-armed bandit model
(optimal arm mean, suboptimality gaps, pull counts, and pseudo-regret decomposition), and the
upper confidence bound policy UCB1 with its finite-time logarithmic regret guarantee under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.empiricalSampleMean`,
  `ProbabilityTheory.measureReal_empiricalSampleMean_sub_ge_le_of_mem_Icc`,
  `ProbabilityTheory.measureReal_sub_empiricalSampleMean_ge_le_of_mem_Icc`,
  `ProbabilityTheory.measureReal_abs_empiricalSampleMean_sub_ge_le_of_mem_Icc`,
  `ProbabilityTheory.measureReal_empiricalSampleMean_sub_ge_le`,
  `ProbabilityTheory.measureReal_add_le_empiricalSampleMean_le`,
  `ProbabilityTheory.measureReal_sub_empiricalSampleMean_ge_le`,
  `ProbabilityTheory.measureReal_empiricalSampleMean_add_lt_le`,
  `ProbabilityTheory.measureReal_abs_empiricalSampleMean_sub_ge_le`.
- `ProbabilityTheory.optimalArmMean`, `ProbabilityTheory.armGap`,
  `ProbabilityTheory.armPullCount`, `ProbabilityTheory.sum_armPullCount_eq`,
  `ProbabilityTheory.banditPseudoRegret`,
  `ProbabilityTheory.banditPseudoRegret_eq_sum_armGap_mul_integral`,
  `ProbabilityTheory.banditPseudoRegret_nonneg`.
- `ProbabilityTheory.ucbBonus`, `ProbabilityTheory.ucbScore`,
  `ProbabilityTheory.exp_neg_two_mul_sq_sqrt_neg_log_div`,
  `ProbabilityTheory.exp_neg_two_mul_ucbBonus_sq`, `ProbabilityTheory.IsUCB1Play`,
  `ProbabilityTheory.ucb1Play`, `ProbabilityTheory.isUCB1Play_ucb1Play`,
  `ProbabilityTheory.integral_armPullCount_le_of_isUCB1Play`,
  `ProbabilityTheory.banditPseudoRegret_le_of_isUCB1Play`,
  `ProbabilityTheory.banditPseudoRegret_ucb1Play_le`.
- `ProbabilityTheory.exists_bernoulliTwoArm_ucb1Play_regret_le`,
  `ProbabilityTheory.exists_bernoulliTwoArm_ucb1Play_lt_uniform`.

Following W. Hoeffding (*J. Amer. Statist. Assoc.* 58
(1963), 13–30), H. Robbins (*Bull. Amer. Math. Soc.* 58 (1952), 527–535), P. Auer,
N. Cesa-Bianchi, and P. Fischer (*Machine Learning* 47 (2002), 235–256), and T. Lattimore and
C. Szepesvári (*Bandit Algorithms*, Cambridge University Press, 2020, Ch. 7):

- `empiricalSampleMean`, `empiricalSampleMean_def`,
  `empiricalSampleMean_apply`, `empiricalSampleMean_zero`, `empiricalSampleMean_one`.
- `measureReal_empiricalSampleMean_sub_ge_le_of_mem_Icc`,
  `measureReal_sub_empiricalSampleMean_ge_le_of_mem_Icc`,
  `measureReal_abs_empiricalSampleMean_sub_ge_le_of_mem_Icc`.
- `measureReal_empiricalSampleMean_sub_ge_le`,
  `measureReal_add_le_empiricalSampleMean_le`, `measureReal_sub_empiricalSampleMean_ge_le`,
  `measureReal_empiricalSampleMean_add_lt_le`, `measureReal_abs_empiricalSampleMean_sub_ge_le`.
- `optimalArmMean`, `armGap`, `armPullCount`,
  `sum_armPullCount_eq`, `banditPseudoRegret`.
- `banditPseudoRegret_eq_sum_armGap_mul_integral`,
  `banditPseudoRegret_nonneg`.
- `ucbBonus`, `ucbScore`, `IsUCB1Play`, `ucb1Play`.
- `exp_neg_two_mul_sq_sqrt_neg_log_div`,
  `sqrt_neg_log_rpow_neg_two_div`, `sqrt_neg_log_rpow_neg_four_div`,
  `exp_neg_two_mul_ucbBonus_sq`.
- `ucb1Play_of_lt_card`, `isUCB1Play_ucb1Play`.
- `integral_armPullCount_le_of_isUCB1Play`.
- `banditPseudoRegret_le_of_isUCB1Play`,
  `banditPseudoRegret_ucb1Play_le`.
- `exists_bernoulliTwoArm_ucb1Play_regret_le`,
  `exists_bernoulliTwoArm_ucb1Play_lt_uniform`.

## References

* Rui Wang, Zeming Wei, Xiyue Zhang, Meng Sun, *Stabilizing Multi-Attack Adversarial Training
  via Bandit Optimization*, arXiv:2511.12265 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Empirical sample mean and Chernoff–Hoeffding concentration -/

section SampleMean

variable {Ω : Type*}

/-- Empirical sample mean $\frac{1}{n} \sum_{i = 0}^{n - 1} X_i(\omega)$ of the first $n$
observations of $X : \mathbb{N} \to \Omega \to \mathbb{R}$, equal to $0$ when $n = 0$. -/
noncomputable def empiricalSampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / n

lemma empiricalSampleMean_def (X : ℕ → Ω → ℝ) :
    empiricalSampleMean X = fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n := by rfl

lemma empiricalSampleMean_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalSampleMean X n ω = (∑ i ∈ Finset.range n, X i ω) / n := by rfl

lemma empiricalSampleMean_zero (X : ℕ → Ω → ℝ) (ω : Ω) : empiricalSampleMean X 0 ω = 0 := by
  simp [empiricalSampleMean_apply]

lemma empiricalSampleMean_one (X : ℕ → Ω → ℝ) (ω : Ω) : empiricalSampleMean X 1 ω = X 0 ω := by
  simp [empiricalSampleMean_apply]

end SampleMean

section HoeffdingBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Upper-tail Chernoff–Hoeffding inequality for the empirical sample mean of independent random
variables almost surely valued in $[a, b]$ ($a < b$) with mean $\mu$ on $\{0, \dots, n - 1\}$. -/
theorem measureReal_empiricalSampleMean_sub_ge_le_of_mem_Icc {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) {a b μ : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    (hX_meas : ∀ i < n, AEMeasurable (X i) P) (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ empiricalSampleMean X n ω - μ} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂P) (fun _ ↦ measurable_id.sub_const _)
  have hY_subG : ∀ i < n, HasSubgaussianMGF (Y i) ((‖b - a‖₊ / 2) ^ 2) P := fun i hi ↦
    hasSubgaussianMGF_of_mem_Icc (hX_meas i hi) (hX_bdd i hi)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hset : {ω | ε ≤ empiricalSampleMean X n ω - μ} =
      {ω | (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, Y i ω} := by
    ext ω
    have hsum : ∑ i ∈ Finset.range n, Y i ω = (∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * μ := by
      calc ∑ i ∈ Finset.range n, Y i ω = ∑ i ∈ Finset.range n, (X i ω - μ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [Y, hX_mean i (Finset.mem_range.mp hi)]
        _ = (∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * μ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Set.mem_ofPred_eq, empiricalSampleMean_apply, hsum, le_sub_iff_add_le,
      le_div_iff₀ hn_pos]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep hY_subG
    (mul_nonneg hn_pos.le hε)).trans_eq ?_
  have hcoe : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 4 := by
    simp [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab.le)]; ring
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  congr 1; rw [hcoe]; field_simp [hn_pos.ne', hba_ne]; ring

/-- Lower-tail Chernoff–Hoeffding inequality for the empirical sample mean of independent random
variables almost surely valued in $[a, b]$ ($a < b$) with mean $\mu$ on $\{0, \dots, n - 1\}$. -/
theorem measureReal_sub_empiricalSampleMean_ge_le_of_mem_Icc {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) {a b μ : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    (hX_meas : ∀ i < n, AEMeasurable (X i) P) (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ μ - empiricalSampleMean X n ω} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ -X i ω
  have hZ_bdd : ∀ i < n, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (-b) (-a) := fun i hi ↦ by
    filter_upwards [hX_bdd i hi] with ω hω using ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have h := measureReal_empiricalSampleMean_sub_ge_le_of_mem_Icc
    (h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) (neg_lt_neg hab) hn
    (fun i hi ↦ (hX_meas i hi).neg) hZ_bdd
    (fun i hi ↦ by dsimp [Z]; rw [integral_neg, hX_mean i hi]) hε
  have hset : {ω | ε ≤ μ - empiricalSampleMean X n ω} =
      {ω | ε ≤ empiricalSampleMean Z n ω - (-μ)} := by
    ext ω
    simp [Z, empiricalSampleMean_apply, Finset.sum_neg_distrib, neg_div, sub_eq_add_neg,
      add_comm]
  rw [hset]; exact h.trans_eq (by congr 1; ring)

/-- Two-sided Chernoff–Hoeffding inequality for the empirical sample mean of independent random
variables almost surely valued in $[a, b]$ ($a < b$) with mean $\mu$ on $\{0, \dots, n - 1\}$. -/
theorem measureReal_abs_empiricalSampleMean_sub_ge_le_of_mem_Icc {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) {a b μ : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    (hX_meas : ∀ i < n, AEMeasurable (X i) P) (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |empiricalSampleMean X n ω - μ|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hsub : {ω | ε ≤ |empiricalSampleMean X n ω - μ|} ⊆
      {ω | ε ≤ empiricalSampleMean X n ω - μ} ∪ {ω | ε ≤ μ - empiricalSampleMean X n ω} :=
    fun _ hω ↦ (le_abs.mp (Set.mem_ofPred_eq.mp hω)).imp id fun h2 ↦ by simpa using h2
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_empiricalSampleMean_sub_ge_le_of_mem_Icc h_indep hab hn hX_meas hX_bdd
    hX_mean hε, measureReal_sub_empiricalSampleMean_ge_le_of_mem_Icc h_indep hab hn hX_meas hX_bdd
    hX_mean hε]

/-- Upper-tail Chernoff–Hoeffding inequality `P(X̄_n - μ ≥ ε) ≤ exp(-2 n ε²)` on `[0, 1]`. -/
theorem measureReal_empiricalSampleMean_sub_ge_le {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hX_meas : ∀ i < n, AEMeasurable (X i) P)
    (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ empiricalSampleMean X n ω - μ} ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
  (measureReal_empiricalSampleMean_sub_ge_le_of_mem_Icc h_indep zero_lt_one hn hX_meas hX_bdd
    hX_mean hε).trans_eq (by congr 1; ring)

/-- Shifted upper-tail Chernoff–Hoeffding inequality `P(μ + ε ≤ X̄_n) ≤ exp(-2 n ε²)` on
`[0, 1]`. -/
theorem measureReal_add_le_empiricalSampleMean_le {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hX_meas : ∀ i < n, AEMeasurable (X i) P)
    (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | μ + ε ≤ empiricalSampleMean X n ω} ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hset : {ω | μ + ε ≤ empiricalSampleMean X n ω} =
      {ω | ε ≤ empiricalSampleMean X n ω - μ} := by ext ω; simp [add_comm μ ε, le_sub_iff_add_le]
  rw [hset]; exact measureReal_empiricalSampleMean_sub_ge_le h_indep hn hX_meas hX_bdd hX_mean hε

/-- Lower-tail Chernoff–Hoeffding inequality `P(μ - X̄_n ≥ ε) ≤ exp(-2 n ε²)` on `[0, 1]`. -/
theorem measureReal_sub_empiricalSampleMean_ge_le {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hX_meas : ∀ i < n, AEMeasurable (X i) P)
    (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ μ - empiricalSampleMean X n ω} ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
  (measureReal_sub_empiricalSampleMean_ge_le_of_mem_Icc h_indep zero_lt_one hn hX_meas hX_bdd
    hX_mean hε).trans_eq (by congr 1; ring)

/-- Strict lower-tail Chernoff–Hoeffding inequality `P(X̄_n + ε < μ) ≤ exp(-2 n ε²)` on
`[0, 1]`. -/
theorem measureReal_empiricalSampleMean_add_lt_le {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hX_meas : ∀ i < n, AEMeasurable (X i) P)
    (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | empiricalSampleMean X n ω + ε < μ} ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hsub : {ω | empiricalSampleMean X n ω + ε < μ} ⊆
      {ω | ε ≤ μ - empiricalSampleMean X n ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_sub_empiricalSampleMean_ge_le h_indep hn hX_meas hX_bdd hX_mean hε)

/-- Two-sided Chernoff–Hoeffding inequality `P(|X̄_n - μ| ≥ ε) ≤ 2 exp(-2 n ε²)` on `[0, 1]`. -/
theorem measureReal_abs_empiricalSampleMean_sub_ge_le {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hX_meas : ∀ i < n, AEMeasurable (X i) P)
    (hX_bdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i < n, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |empiricalSampleMean X n ω - μ|} ≤ 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
  (measureReal_abs_empiricalSampleMean_sub_ge_le_of_mem_Icc h_indep zero_lt_one hn hX_meas hX_bdd
    hX_mean hε).trans_eq (by congr 2; ring)

end HoeffdingBounds

/-! ### Stochastic multi-armed bandit model, pull counts, gaps, and pseudo-regret -/

section BanditGaps

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Optimal expected arm reward $\mu^* = \max_{a \in A} \mu(a)$ across a finite nonempty arm
set. -/
noncomputable def optimalArmMean (μ : A → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty μ

lemma optimalArmMean_def (μ : A → ℝ) :
    optimalArmMean μ = Finset.univ.sup' Finset.univ_nonempty μ := by rfl

lemma le_optimalArmMean (μ : A → ℝ) (a : A) : μ a ≤ optimalArmMean μ :=
  Finset.le_sup' μ (Finset.mem_univ a)

lemma optimalArmMean_le_iff (μ : A → ℝ) (c : ℝ) : optimalArmMean μ ≤ c ↔ ∀ a, μ a ≤ c := by
  simp [optimalArmMean_def]

lemma exists_eq_optimalArmMean (μ : A → ℝ) : ∃ a : A, μ a = optimalArmMean μ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ; exact ⟨a, ha.symm⟩

/-- Suboptimality gap $\Delta_a = \mu^* - \mu(a)$ of arm $a \in A$. -/
noncomputable def armGap (μ : A → ℝ) (a : A) : ℝ := optimalArmMean μ - μ a

lemma armGap_def (μ : A → ℝ) : armGap μ = fun a ↦ optimalArmMean μ - μ a := by rfl

lemma armGap_apply (μ : A → ℝ) (a : A) : armGap μ a = optimalArmMean μ - μ a := by rfl

lemma armGap_nonneg (μ : A → ℝ) (a : A) : 0 ≤ armGap μ a := sub_nonneg.mpr (le_optimalArmMean μ a)

@[simp] lemma armGap_eq_zero_iff (μ : A → ℝ) (a : A) : armGap μ a = 0 ↔ μ a = optimalArmMean μ :=
  ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ sub_eq_zero.mpr h.symm⟩

lemma armGap_pos_iff (μ : A → ℝ) (a : A) : 0 < armGap μ a ↔ μ a < optimalArmMean μ := sub_pos

lemma exists_armGap_eq_zero (μ : A → ℝ) : ∃ a : A, armGap μ a = 0 ∧ μ a = optimalArmMean μ := by
  obtain ⟨a, ha⟩ := exists_eq_optimalArmMean μ; exact ⟨a, (armGap_eq_zero_iff μ a).mpr ha, ha⟩

end BanditGaps

section BanditRegret

variable {Ω A : Type*}

/-- Number of pulls $N_a(T, \omega) = |\{t < T : \mathrm{play}_t(\omega) = a\}|$ of arm $a \in A$
during the first $T$ rounds. -/
def armPullCount [DecidableEq A] (play : ℕ → Ω → A) (T : ℕ) (a : A) (ω : Ω) : ℕ :=
  ((Finset.range T).filter (fun t ↦ play t ω = a)).card

lemma armPullCount_def [DecidableEq A] (play : ℕ → Ω → A) :
    armPullCount play = fun T a ω ↦ ((Finset.range T).filter (fun t ↦ play t ω = a)).card := by
  rfl

lemma armPullCount_apply [DecidableEq A] (play : ℕ → Ω → A) (T : ℕ) (a : A) (ω : Ω) :
    armPullCount play T a ω = ((Finset.range T).filter (fun t ↦ play t ω = a)).card := by rfl

@[simp, grind =] lemma armPullCount_zero [DecidableEq A] (play : ℕ → Ω → A) (a : A) (ω : Ω) :
    armPullCount play 0 a ω = 0 := by simp [armPullCount_apply]

@[simp, grind =]
lemma armPullCount_succ [DecidableEq A] (play : ℕ → Ω → A) (T : ℕ) (a : A) (ω : Ω) :
    armPullCount play (T + 1) a ω = armPullCount play T a ω + if play T ω = a then 1 else 0 := by
  rw [armPullCount_apply, armPullCount_apply, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

lemma armPullCount_mono [DecidableEq A] (play : ℕ → Ω → A) (a : A) (ω : Ω) :
    Monotone (fun T ↦ armPullCount play T a ω) := fun _ _ hst ↦
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hst))

lemma armPullCount_le [DecidableEq A] (play : ℕ → Ω → A) (T : ℕ) (a : A) (ω : Ω) :
    armPullCount play T a ω ≤ T := by
  simpa [armPullCount_apply] using Finset.card_filter_le (Finset.range T) (fun t ↦ play t ω = a)

/-- Across all arms in $A$, the pull counts before round $T$ sum to $T$. -/
@[simp] lemma sum_armPullCount_eq [Fintype A] [DecidableEq A] (play : ℕ → Ω → A) (T : ℕ) (ω : Ω) :
    ∑ a : A, armPullCount play T a ω = T := by
  induction T with
  | zero => simp
  | succ t ih => simp [Finset.sum_add_distrib, ih]

private lemma armPullCount_eq_sum_indicator [DecidableEq A] (play : ℕ → Ω → A)
    (T : ℕ) (a : A) (ω : Ω) :
    armPullCount play T a ω =
      ∑ t ∈ Finset.range T, ({ω' | play t ω' = a}).indicator (1 : Ω → ℕ) ω := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [armPullCount_succ, ih, Finset.sum_range_succ]
    by_cases h : play t ω = a <;> simp [Set.indicator, h]

private lemma integrable_cast_armPullCount [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [DecidableEq A] {P : Measure Ω} [IsProbabilityMeasure P]
    {play : ℕ → Ω → A} {T : ℕ} (hplay : ∀ t < T, AEMeasurable (play t) P) (a : A) :
    Integrable (fun ω ↦ (armPullCount play T a ω : ℝ)) P := by
  have hfun : (fun ω ↦ (armPullCount play T a ω : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.range T, ({ω' | play t ω' = a}).indicator (1 : Ω → ℝ) ω := by
    ext ω; rw [armPullCount_eq_sum_indicator]; push_cast
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : play t ω = a <;> simp [Set.indicator, h]
  rw [hfun]
  exact integrable_finsetSum _ fun t ht ↦ (integrable_const (1 : ℝ)).indicator₀
    ((hplay t (Finset.mem_range.mp ht)).nullMeasurable (measurableSet_singleton a))

/-- Pseudo-regret $T \mu^* - \mathbb{E}\!\left[\sum_{t = 0}^{T - 1} \mu(\mathrm{play}_t)\right]$
of a sequential arm-selection policy over horizon $T$. -/
noncomputable def banditPseudoRegret [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    (μ : A → ℝ) (play : ℕ → Ω → A) (P : Measure Ω) (T : ℕ) : ℝ :=
  (T : ℝ) * optimalArmMean μ - ∫ ω, (∑ t ∈ Finset.range T, μ (play t ω)) ∂P

lemma banditPseudoRegret_def [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    (μ : A → ℝ) (play : ℕ → Ω → A) (P : Measure Ω) :
    banditPseudoRegret μ play P = fun (T : ℕ) ↦
      (T : ℝ) * optimalArmMean μ - ∫ ω, (∑ t ∈ Finset.range T, μ (play t ω)) ∂P := by rfl

lemma banditPseudoRegret_apply [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    (μ : A → ℝ) (play : ℕ → Ω → A) (P : Measure Ω) (T : ℕ) :
    banditPseudoRegret μ play P T =
      (T : ℝ) * optimalArmMean μ - ∫ ω, (∑ t ∈ Finset.range T, μ (play t ω)) ∂P := by rfl

@[simp, grind =] lemma banditPseudoRegret_zero [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    (μ : A → ℝ) (play : ℕ → Ω → A) (P : Measure Ω) :
    banditPseudoRegret μ play P 0 = 0 := by simp [banditPseudoRegret_apply]

/-- **Pseudo-regret decomposition identity**: for any probability measure `P` and any policy whose
decisions before horizon `T` are almost everywhere measurable, pseudo-regret equals the sum over
all arms of the suboptimality gap times the expected pull count. -/
theorem banditPseudoRegret_eq_sum_armGap_mul_integral [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (μ : A → ℝ) {play : ℕ → Ω → A} {T : ℕ} (hplay : ∀ t < T, AEMeasurable (play t) P) :
    banditPseudoRegret μ play P T =
      ∑ a : A, armGap μ a * ∫ ω, (armPullCount play T a ω : ℝ) ∂P := by
  have hrew : ∀ n ω, ∑ t ∈ Finset.range n, μ (play t ω) =
      ∑ a : A, μ a * (armPullCount play n a ω : ℝ) := by
    intro n ω; induction n with
    | zero => simp
    | succ t ih =>
      have hstep : μ (play t ω) = ∑ a : A, μ a * (if play t ω = a then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single (play t ω)]
        · simp
        · intro a _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [Finset.sum_range_succ, ih, hstep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [armPullCount_succ]; split_ifs <;> push_cast <;> ring
  have hint_pull : ∀ a : A, Integrable (fun ω ↦ (armPullCount play T a ω : ℝ)) P :=
    integrable_cast_armPullCount hplay
  have hT_eq : (T : ℝ) * optimalArmMean μ =
      ∑ a : A, optimalArmMean μ * ∫ ω, (armPullCount play T a ω : ℝ) ∂P := by
    have hsum_int : ∑ a : A, ∫ ω, (armPullCount play T a ω : ℝ) ∂P = T := by
      rw [← integral_finsetSum Finset.univ (fun a _ ↦ hint_pull a)]
      have hconst : (fun ω ↦ ∑ a : A, (armPullCount play T a ω : ℝ)) = fun _ ↦ (T : ℝ) :=
        funext fun ω ↦ by exact_mod_cast sum_armPullCount_eq play T ω
      rw [hconst, integral_const]; simp
    rw [← Finset.mul_sum, hsum_int, mul_comm]
  rw [banditPseudoRegret_apply, funext (hrew T),
    integral_finsetSum Finset.univ (fun a _ ↦ (hint_pull a).const_mul (μ a)), hT_eq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, armGap_apply]; ring

/-- Pseudo-regret over horizon `T` is nonnegative whenever policy decisions before `T` are almost
everywhere measurable. -/
theorem banditPseudoRegret_nonneg [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (μ : A → ℝ) {play : ℕ → Ω → A} {T : ℕ} (hplay : ∀ t < T, AEMeasurable (play t) P) :
    0 ≤ banditPseudoRegret μ play P T := by
  classical
  rw [banditPseudoRegret_eq_sum_armGap_mul_integral μ hplay]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (armGap_nonneg μ a) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)

end BanditRegret

/-! ### UCB1 confidence radius, canonical policy, and logarithmic regret bound -/

section UCB1Radius

/-- Exploration bonus $\sqrt{c \ln r / n}$ at 1-indexed round $r \in \mathbb{N}$ and pull count
$n \in \mathbb{N}$ with multiplier $c \in \mathbb{R}$. -/
noncomputable def ucbBonus (c : ℝ) (r n : ℕ) : ℝ := √(c * Real.log r / n)

lemma ucbBonus_def (c : ℝ) : ucbBonus c = fun (r n : ℕ) ↦ √(c * Real.log r / n) := by rfl

lemma ucbBonus_apply (c : ℝ) (r n : ℕ) : ucbBonus c r n = √(c * Real.log r / n) := by rfl

lemma ucbBonus_nonneg (c : ℝ) (r n : ℕ) : 0 ≤ ucbBonus c r n := Real.sqrt_nonneg _

/-- UCB1 index $\hat{\mu} + \sqrt{2 \ln r / n}$ combining an empirical mean $\hat{\mu}$ with
`ucbBonus 2 r n`. -/
noncomputable def ucbScore (μHat : ℝ) (r n : ℕ) : ℝ := μHat + ucbBonus 2 r n

lemma ucbScore_def : ucbScore = fun μHat r n ↦ μHat + ucbBonus 2 r n := by rfl

lemma ucbScore_apply (μHat : ℝ) (r n : ℕ) :
    ucbScore μHat r n = μHat + ucbBonus 2 r n := by rfl

/-- **Hoeffding confidence-radius inversion**: for $\delta \in (0, 1]$ and $n \ge 1$, setting
$U = \sqrt{-\ln \delta / (2 n)}$ yields $\exp(-2 n U^2) = \delta$. -/
theorem exp_neg_two_mul_sq_sqrt_neg_log_div {δ : ℝ} {n : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : 1 ≤ n) :
    Real.exp (-2 * (n : ℝ) * (√(-Real.log δ / (2 * (n : ℝ)))) ^ 2) = δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrad : 0 ≤ -Real.log δ / (2 * (n : ℝ)) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ0.le hδ1)) (by positivity)
  rw [Real.sq_sqrt hrad, show -2 * (n : ℝ) * (-Real.log δ / (2 * (n : ℝ))) = Real.log δ by
    field_simp [hn_pos.ne'], Real.exp_log hδ0]

/-- At $\delta = r^{-2}$ ($r \ge 1$), $\sqrt{-\ln \delta / (2 n)} = \sqrt{\ln r / n}$. -/
theorem sqrt_neg_log_rpow_neg_two_div {r n : ℕ} (hr : 1 ≤ r) :
    √(-Real.log ((r : ℝ) ^ (-2 : ℝ)) / (2 * (n : ℝ))) = √(Real.log r / (n : ℝ)) := by
  rw [Real.log_rpow (Nat.cast_pos.mpr (by omega))]; congr 1; ring

/-- At $\delta = r^{-4}$ ($r \ge 1$), $\sqrt{-\ln \delta / (2 n)}$ equals `ucbBonus 2 r n`. -/
theorem sqrt_neg_log_rpow_neg_four_div {r n : ℕ} (hr : 1 ≤ r) :
    √(-Real.log ((r : ℝ) ^ (-4 : ℝ)) / (2 * (n : ℝ))) = ucbBonus 2 r n := by
  rw [Real.log_rpow (Nat.cast_pos.mpr (by omega)), ucbBonus_apply]; congr 1; ring

/-- Evaluating the Hoeffding tail bound at `ucbBonus 2 r n` for $r \ge 1$ and $n \ge 1$ yields
$\exp(-2 n (\mathrm{ucbBonus}\,2\,r\,n)^2) = r^{-4}$. -/
theorem exp_neg_two_mul_ucbBonus_sq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    Real.exp (-2 * (n : ℝ) * (ucbBonus 2 r n) ^ 2) = (r : ℝ) ^ (-4 : ℝ) := by
  rw [← sqrt_neg_log_rpow_neg_four_div hr]
  exact exp_neg_two_mul_sq_sqrt_neg_log_div (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hr) (by norm_num)) hn

end UCB1Radius

section UCB1Spec

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- Specification of a valid UCB1 policy `play : ℕ → Ω → A` on a reward table `X : A → ℕ → Ω → ℝ`:
decisions are measurable, each arm is pulled once during the first `Fintype.card A` rounds, and
every subsequent round selects an arm maximizing `ucbScore` at round `t + 1`. -/
structure IsUCB1Play [MeasurableSpace A] [Fintype A] [DecidableEq A]
    (X : A → ℕ → Ω → ℝ) (play : ℕ → Ω → A) : Prop where
  /-- Every round's selected arm `play t` is measurable. -/
  measurable_play : ∀ t, Measurable (play t)
  /-- After the initial `Fintype.card A` rounds, every arm has been pulled once. -/
  armPullCount_card : ∀ a ω, armPullCount play (Fintype.card A) a ω = 1
  /-- In every round `t ≥ Fintype.card A`, `play t ω` maximizes `ucbScore` at round `t + 1`. -/
  ucbScore_le : ∀ t, Fintype.card A ≤ t → ∀ ω b,
    ucbScore (empiricalSampleMean (X b) (armPullCount play t b ω) ω)
      (t + 1) (armPullCount play t b ω) ≤
    ucbScore (empiricalSampleMean (X (play t ω)) (armPullCount play t (play t ω) ω) ω)
      (t + 1) (armPullCount play t (play t ω) ω)

lemma isUCB1Play_iff [MeasurableSpace A] [Fintype A] [DecidableEq A]
    (X : A → ℕ → Ω → ℝ) (play : ℕ → Ω → A) :
    IsUCB1Play X play ↔ (∀ t, Measurable (play t)) ∧
      (∀ a ω, armPullCount play (Fintype.card A) a ω = 1) ∧
      (∀ t, Fintype.card A ≤ t → ∀ ω b,
        ucbScore (empiricalSampleMean (X b) (armPullCount play t b ω) ω)
          (t + 1) (armPullCount play t b ω) ≤
        ucbScore (empiricalSampleMean (X (play t ω)) (armPullCount play t (play t ω) ω) ω)
          (t + 1) (armPullCount play t (play t ω) ω)) :=
  ⟨fun h ↦ ⟨h.measurable_play, h.armPullCount_card, h.ucbScore_le⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma measurable_armPullCount_of_measurableSet [DecidableEq A]
    {play : ℕ → Ω → A} {t : ℕ} (h : ∀ s < t, ∀ b, MeasurableSet {ω | play s ω = b}) (b : A) :
    Measurable (fun ω ↦ armPullCount play t b ω) := by
  rw [show (fun ω ↦ armPullCount play t b ω) = fun ω ↦ ∑ s ∈ Finset.range t,
      ({ω' | play s ω' = b}).indicator (1 : Ω → ℕ) ω from
    funext fun ω ↦ armPullCount_eq_sum_indicator play t b ω]
  exact Finset.measurable_sum _ fun s hs ↦
    measurable_const.indicator (h s (Finset.mem_range.mp hs) b)

end UCB1Spec

section UCB1Policy

variable {Ω A : Type*} [Fintype A] [Nonempty A]

private lemma maxSet_nonempty (f : A → ℝ) :
    (Finset.univ.filter (fun a ↦ Finset.univ.sup' Finset.univ_nonempty f ≤ f a)).Nonempty :=
  let ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  ⟨a, Finset.mem_filter.mpr ⟨ha, hmax.le⟩⟩

variable [LinearOrder A]

private noncomputable def ucb1Argmax (f : A → ℝ) : A :=
  (Finset.univ.filter (fun a ↦ Finset.univ.sup' Finset.univ_nonempty f ≤ f a)).min'
    (maxSet_nonempty f)

private lemma le_ucb1Argmax (f : A → ℝ) (b : A) : f b ≤ f (ucb1Argmax f) :=
  (Finset.le_sup' f (Finset.mem_univ b)).trans
    (Finset.mem_filter.mp (Finset.min'_mem _ (maxSet_nonempty f))).2

private lemma ucb1Argmax_eq_iff (f : A → ℝ) (a : A) :
    ucb1Argmax f = a ↔ (∀ b, f b ≤ f a) ∧ (∀ b, b < a → f b < f a) := by
  let S := Finset.univ.filter (fun c ↦ Finset.univ.sup' Finset.univ_nonempty f ≤ f c)
  have hS : S.Nonempty := maxSet_nonempty f
  change S.min' hS = a ↔ _
  refine ⟨fun h ↦ ?_, fun ⟨hmax, hlt⟩ ↦ ?_⟩
  · have ha_sup : Finset.univ.sup' Finset.univ_nonempty f ≤ f a :=
      (Finset.mem_filter.mp (h ▸ Finset.min'_mem S hS : a ∈ S)).2
    refine ⟨fun b ↦ (Finset.le_sup' f (Finset.mem_univ b)).trans ha_sup, fun b hba ↦ ?_⟩
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge (h ▸ Finset.min'_le S b (Finset.mem_filter.mpr
      ⟨Finset.mem_univ b, ha_sup.trans hnot⟩)) hba
  · have ha_mem : a ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, Finset.sup'_le Finset.univ_nonempty f fun b _ ↦ hmax b⟩
    refine le_antisymm (Finset.min'_le S a ha_mem) (Finset.le_min' S hS a fun b hb ↦ ?_)
    by_contra hba; push Not at hba
    linarith [hlt b hba, (Finset.mem_filter.mp hb).2, Finset.le_sup' f (Finset.mem_univ a)]

private noncomputable def ucb1Prefix (X : A → ℕ → Ω → ℝ) : (t : ℕ) → Ω → Fin t → A
  | 0, _ => Fin.elim0
  | t + 1, ω =>
    let prev := ucb1Prefix X t ω
    Fin.snoc prev <|
      if ht : t < Fintype.card A then (Fintype.orderIsoFinOfCardEq A rfl) ⟨t, ht⟩
      else
        let cnt : A → ℕ := fun b ↦
          ((Finset.univ : Finset (Fin t)).filter (fun s ↦ prev s = b)).card
        ucb1Argmax (fun b ↦ ucbScore (empiricalSampleMean (X b) (cnt b) ω) (t + 1) (cnt b))

private lemma ucb1Prefix_eq_last (X : A → ℕ → Ω → ℝ) : ∀ (t : ℕ) (ω : Ω) (s : Fin t),
    ucb1Prefix X t ω s = ucb1Prefix X (s.val + 1) ω (Fin.last s.val)
  | 0, _, s => s.elim0
  | t + 1, ω, s => Fin.lastCases rfl (fun i ↦ by
      simp only [ucb1Prefix, Fin.snoc_castSucc, Fin.val_castSucc]
      exact ucb1Prefix_eq_last X t ω i) s

/-- Canonical deterministic tie-breaking UCB1 policy on a finite linearly ordered arm set `A`:
during rounds `t < Fintype.card A`, pull the `t`-th arm in increasing order of `A`, and in each
round `t ≥ Fintype.card A`, pull the least arm maximizing `ucbScore` at round `t + 1`. -/
noncomputable def ucb1Play (X : A → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : A :=
  ucb1Prefix X (t + 1) ω (Fin.last t)

/-- During the initial `Fintype.card A` rounds, `ucb1Play` enumerates `A` via its canonical order
isomorphism with `Fin (Fintype.card A)`. -/
lemma ucb1Play_of_lt_card (X : A → ℕ → Ω → ℝ) {t : ℕ} (ht : t < Fintype.card A) (ω : Ω) :
    ucb1Play X t ω = (Fintype.orderIsoFinOfCardEq A rfl) ⟨t, ht⟩ := by
  simp [ucb1Play, ucb1Prefix, ht]

private lemma ucb1Play_of_card_le (X : A → ℕ → Ω → ℝ) {t : ℕ} (ht : Fintype.card A ≤ t) (ω : Ω) :
    ucb1Play X t ω = ucb1Argmax (fun b ↦ ucbScore
      (empiricalSampleMean (X b) (armPullCount (ucb1Play X) t b ω) ω)
      (t + 1) (armPullCount (ucb1Play X) t b ω)) := by
  rw [ucb1Play, ucb1Prefix, Fin.snoc_last,
    dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge ht)]
  apply congrArg ucb1Argmax; funext b; dsimp only
  have hcard : ((Finset.univ : Finset (Fin t)).filter (fun s ↦ ucb1Prefix X t ω s = b)).card =
      armPullCount (ucb1Play X) t b ω := by
    rw [armPullCount_apply]
    refine Finset.card_bij (fun (s : Fin t) _ ↦ s.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
      exact ⟨s.isLt, by simpa [ucb1Play, ← ucb1Prefix_eq_last] using hs⟩
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ucb1Prefix_eq_last]; exact hk.2⟩, rfl⟩
  rw [hcard]

private lemma measurableSet_ucb1Play_eq [MeasurableSpace Ω] {X : A → ℕ → Ω → ℝ}
    (hX : ∀ a s, Measurable (X a s)) : ∀ t a, MeasurableSet {ω | ucb1Play X t ω = a} := by
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro a; by_cases ht : t < Fintype.card A
    · have hconst : {ω : Ω | ucb1Play X t ω = a} =
          {ω : Ω | (Fintype.orderIsoFinOfCardEq A rfl) ⟨t, ht⟩ = a} := by
        ext ω; simp [ucb1Play_of_lt_card X ht ω]
      rw [hconst]; by_cases heq : (Fintype.orderIsoFinOfCardEq A rfl) ⟨t, ht⟩ = a <;> simp [heq]
    · have hle : Fintype.card A ≤ t := le_of_not_gt ht
      have hcnt : ∀ b, Measurable (fun ω ↦ armPullCount (ucb1Play X) t b ω) :=
        measurable_armPullCount_of_measurableSet ih
      let g : A → Ω → ℝ := fun b ω ↦
        ucbScore (empiricalSampleMean (X b) (armPullCount (ucb1Play X) t b ω) ω)
          (t + 1) (armPullCount (ucb1Play X) t b ω)
      have hscore : ∀ b, Measurable (g b) := fun b ↦ by
        have hdecomp : g b = fun ω ↦ ∑ n ∈ Finset.range (t + 1),
            ({ω' | armPullCount (ucb1Play X) t b ω' = n}).indicator
              (fun ω' ↦ ucbScore (empiricalSampleMean (X b) n ω') (t + 1) n) ω := by
          ext ω; rw [Finset.sum_eq_single (armPullCount (ucb1Play X) t b ω)]
          · simp [g, Set.indicator]
          · intro n _ hne; simp [Set.indicator, hne.symm]
          · intro habs
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (armPullCount_le _ t b ω))) habs
        rw [hdecomp]; refine Finset.measurable_sum _ fun n _ ↦ ?_
        have hm : Measurable (fun ω' ↦ ucbScore (empiricalSampleMean (X b) n ω') (t + 1) n) := by
          simp only [ucbScore_apply, empiricalSampleMean_apply]
          exact ((Finset.measurable_sum _ fun i _ ↦ hX b i).div_const _).add measurable_const
        exact hm.indicator (hcnt b (measurableSet_singleton n))
      have heq : {ω | ucb1Play X t ω = a} =
          (⋂ b : A, {ω | g b ω ≤ g a ω}) ∩ (⋂ b ∈ Finset.univ.filter (· < a),
            {ω | g b ω < g a ω}) := by
        ext ω; simp [g, ucb1Play_of_card_le X hle ω, ucb1Argmax_eq_iff]
      rw [heq]
      exact (MeasurableSet.iInter fun b ↦ measurableSet_le (hscore b) (hscore a)).inter
        (Finset.measurableSet_biInter _ fun b _ ↦ measurableSet_lt (hscore b) (hscore a))

/-- Whenever every entry `X a s` of the reward table is measurable, the canonical policy
`ucb1Play X` satisfies `IsUCB1Play X (ucb1Play X)`. -/
theorem isUCB1Play_ucb1Play [MeasurableSpace Ω] [MeasurableSpace A]
    {X : A → ℕ → Ω → ℝ} (hX : ∀ a s, Measurable (X a s)) :
    IsUCB1Play X (ucb1Play X) where
  measurable_play t := by
    classical
    intro U _
    have hpre : ucb1Play X t ⁻¹' U =
        ⋃ a ∈ Finset.univ.filter (fun a ↦ a ∈ U), {ω | ucb1Play X t ω = a} := by ext ω; simp
    rw [hpre]; exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_ucb1Play_eq hX t a
  armPullCount_card a ω := by
    rw [armPullCount_apply]
    let e := Fintype.orderIsoFinOfCardEq A rfl
    have hfilter : (Finset.range (Fintype.card A)).filter (fun t ↦ ucb1Play X t ω = a) =
        {(e.symm a).val} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨ht, heq⟩ ↦ congrArg Fin.val (e.injective
          ((ucb1Play_of_lt_card X ht ω ▸ heq).trans (e.apply_symm_apply a).symm)),
        fun h ↦ h ▸ ⟨(e.symm a).isLt,
          (ucb1Play_of_lt_card X (e.symm a).isLt ω).trans (e.apply_symm_apply a)⟩⟩
    rw [hfilter, Finset.card_singleton]
  ucbScore_le t ht ω b := by
    let g : A → ℝ := fun c ↦
      ucbScore (empiricalSampleMean (X c) (armPullCount (ucb1Play X) t c ω) ω)
        (t + 1) (armPullCount (ucb1Play X) t c ω)
    change g b ≤ g (ucb1Play X t ω); rw [ucb1Play_of_card_le X ht ω]; exact le_ucb1Argmax g b

end UCB1Policy

section UCB1Regret

private lemma armPullCount_le_add_sum_Ico {Ω A : Type*} [DecidableEq A] (play : ℕ → Ω → A)
    (K T ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : A) (ω : Ω) (hK : armPullCount play K a ω = 1) :
    armPullCount play T a ω ≤
      ℓ + ∑ t ∈ Finset.Ico K T,
        if play t ω = a ∧ ℓ ≤ armPullCount play t a ω then 1 else 0 := by
  by_cases hKT : K ≤ T
  · induction T, hKT using Nat.le_induction with
    | base => rw [Finset.Ico_self, Finset.sum_empty, hK]; omega
    | succ n hKn ih =>
      rw [armPullCount_succ, Finset.sum_Ico_succ_top hKn]
      by_cases hp : play n ω = a <;> by_cases hge : ℓ ≤ armPullCount play n a ω <;>
        simp only [hp, hge, and_self, and_false, false_and, ↓reduceIte] <;> omega
  · have hle := armPullCount_mono play a ω (le_of_not_ge hKT)
    rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hKT)]; simp [hK] at hle ⊢; omega

private lemma sum_Ico_two_mul_div_pow_four_le_two {K T : ℕ} (hK : 1 ≤ K) :
    ∑ t ∈ Finset.Ico K T, (2 * (t : ℝ) / ((t : ℝ) + 1) ^ 4) ≤ 2 := by
  have htele : ∑ t ∈ Finset.Ico K T, (2 / (t : ℝ) - 2 / ((t : ℝ) + 1)) ≤ 2 := by
    by_cases hKT : K ≤ T
    · have heq : ∑ t ∈ Finset.Ico K T, (2 / (t : ℝ) - 2 / ((t : ℝ) + 1)) =
          2 / (K : ℝ) - 2 / (T : ℝ) := by
        induction T, hKT using Nat.le_induction with
        | base => simp
        | succ n hKn ih => rw [Finset.sum_Ico_succ_top hKn, ih, Nat.cast_add, Nat.cast_one]; ring
      have hK_le : 2 / (K : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        linarith [Nat.one_le_cast (α := ℝ) |>.mpr hK]
      linarith [heq, (by positivity : 0 ≤ 2 / (T : ℝ))]
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hKT)]; norm_num
  refine (Finset.sum_le_sum fun t ht ↦ ?_).trans htele
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp ht).1; omega)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [div_sub_div _ _ ht_pos.ne' ht1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (t : ℝ)]

variable {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Auer–Cesa-Bianchi–Fischer expected pull-count bound**: for any valid UCB1 policy `play` on a
stochastic bandit with independent `[0, 1]`-valued rewards per arm, any horizon `T ≥ 1`, and any
suboptimal arm `a` (`0 < armGap μ a`), the expected number of pulls of `a` is at most
`8 * Real.log T / (armGap μ a) ^ 2 + 3`. -/
theorem integral_armPullCount_le_of_isUCB1Play [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {X : A → ℕ → Ω → ℝ} {μ : A → ℝ} {play : ℕ → Ω → A}
    (hX_meas : ∀ a s, AEMeasurable (X a s) P) (hX_indep : ∀ a, iIndepFun (X a) P)
    (hX_bdd : ∀ a s, ∀ᵐ ω ∂P, X a s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ a s, ∫ ω, X a s ω ∂P = μ a)
    (hplay : IsUCB1Play X play) {T : ℕ} (hT : 1 ≤ T) {a : A} (ha : 0 < armGap μ a) :
    ∫ ω, (armPullCount play T a ω : ℝ) ∂P ≤ 8 * Real.log T / (armGap μ a) ^ 2 + 3 := by
  obtain ⟨aStar, haStar_gap, haStar_mean⟩ := exists_armGap_eq_zero μ
  have hne_arm : a ≠ aStar := by intro h; rw [h, haStar_gap] at ha; exact lt_irrefl 0 ha
  let K : ℕ := Fintype.card A
  have hK2 : 2 ≤ K := Fintype.one_lt_card_iff.mpr ⟨a, aStar, hne_arm⟩
  let Δ : ℝ := armGap μ a
  have hΔ_eq : Δ = μ aStar - μ a := by
    change armGap μ a = μ aStar - μ a; rw [armGap_apply, haStar_mean]
  have hratio_nonneg : 0 ≤ 8 * Real.log T / Δ ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hT))) (sq_nonneg Δ)
  let ℓ : ℕ := ⌊8 * Real.log T / Δ ^ 2⌋₊ + 1
  have hℓ_pos : 1 ≤ ℓ := Nat.succ_le_succ (Nat.zero_le _)
  have hℓ_gt : 8 * Real.log T / Δ ^ 2 < (ℓ : ℝ) := by
    simpa [ℓ] using Nat.lt_floor_add_one (8 * Real.log T / Δ ^ 2)
  have hℓ_le : (ℓ : ℝ) ≤ 8 * Real.log T / Δ ^ 2 + 1 := by
    simpa [ℓ] using add_le_add_right (Nat.floor_le hratio_nonneg) 1
  let E : ℕ → Set Ω := fun t ↦ {ω | play t ω = a ∧ ℓ ≤ armPullCount play t a ω}
  have hE_meas : ∀ t, MeasurableSet (E t) := fun t ↦
    (hplay.measurable_play t (measurableSet_singleton a)).inter
      (measurable_armPullCount_of_measurableSet
        (fun s _ b ↦ hplay.measurable_play s (measurableSet_singleton b)) a measurableSet_Ici)
  have hptw : ∀ ω, (armPullCount play T a ω : ℝ) ≤
      (ℓ : ℝ) + ∑ t ∈ Finset.Ico K T, (E t).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    refine (Nat.cast_le.mpr (armPullCount_le_add_sum_Ico play K T ℓ hℓ_pos a ω
      (hplay.armPullCount_card a ω))).trans_eq ?_
    push_cast; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hc : play t ω = a ∧ ℓ ≤ armPullCount play t a ω <;> simp [E, Set.indicator, hc]
  have hint_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico K T, (E t).indicator (1 : Ω → ℝ) ω) P :=
    integrable_finsetSum _ fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas t)
  have hint_le : ∫ ω, (armPullCount play T a ω : ℝ) ∂P ≤
      (ℓ : ℝ) + ∑ t ∈ Finset.Ico K T, P.real (E t) := by
    refine (integral_mono (integrable_cast_armPullCount
      (fun t _ ↦ (hplay.measurable_play t).aemeasurable) a)
      ((integrable_const (ℓ : ℝ)).add hint_sum) hptw).trans_eq ?_
    rw [integral_add' (integrable_const (ℓ : ℝ)) hint_sum, integral_const, smul_eq_mul,
      probReal_univ, one_mul,
      integral_finsetSum (Finset.Ico K T) (f := fun t ↦ (E t).indicator (1 : Ω → ℝ))
        (fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas t))]
    exact congrArg ((ℓ : ℝ) + ·)
      (Finset.sum_congr rfl fun t _ ↦ integral_indicator_one (hE_meas t))
  have hstep : ∀ t ∈ Finset.Ico K T, P.real (E t) ≤ 2 * (t : ℝ) / ((t : ℝ) + 1) ^ 4 := by
    intro t ht; rcases Finset.mem_Ico.mp ht with ⟨hKt, htT⟩
    let r : ℕ := t + 1
    have hr_one : 1 ≤ r := by omega
    let bad : ℕ → Set Ω := fun s ↦
      {ω | ucbBonus 2 r s ≤ μ aStar - empiricalSampleMean (X aStar) s ω} ∪
      {ω | ucbBonus 2 r s ≤ empiricalSampleMean (X a) s ω - μ a}
    have hcover : E t ⊆ ⋃ s ∈ Finset.Icc 1 t, bad s := by
      intro ω ⟨hpa, hge⟩
      let sStar := armPullCount play t aStar ω
      let sa := armPullCount play t a ω
      have hsStar : 1 ≤ sStar ∧ sStar ≤ t :=
        ⟨(hplay.armPullCount_card aStar ω).symm.trans_le (armPullCount_mono play aStar ω hKt),
          armPullCount_le play t aStar ω⟩
      have hsa : 1 ≤ sa ∧ sa ≤ t := ⟨hℓ_pos.trans hge, armPullCount_le play t a ω⟩
      have hopt : ucbScore (empiricalSampleMean (X aStar) sStar ω) r sStar ≤
          ucbScore (empiricalSampleMean (X a) sa ω) r sa := by
        simpa [sStar, sa, r, hpa] using hplay.ucbScore_le t hKt ω aStar
      have hmargin : 2 * ucbBonus 2 r sa < Δ := by
        have hsa_pos : (0 : ℝ) < sa := Nat.cast_pos.mpr hsa.1
        have hlog_le : Real.log r ≤ Real.log T :=
          Real.log_le_log (Nat.cast_pos.mpr hr_one) (Nat.cast_le.mpr htT)
        have hlogr : 0 ≤ Real.log r := Real.log_nonneg (Nat.one_le_cast.mpr hr_one)
        have hsq : (2 * ucbBonus 2 r sa) ^ 2 < Δ ^ 2 := by
          rw [ucbBonus_apply, mul_pow, Real.sq_sqrt (by positivity),
            show (2 : ℝ) ^ 2 * (2 * Real.log r / sa) = 8 * Real.log r / sa by ring,
            div_lt_iff₀ hsa_pos]
          nlinarith [(div_lt_iff₀ (sq_pos_of_pos ha)).mp hℓ_gt,
            (Nat.cast_le.mpr hge : (ℓ : ℝ) ≤ sa), sq_pos_of_pos ha]
        nlinarith [ucbBonus_nonneg 2 r sa, ha]
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_Icc, bad, Set.mem_union, Set.mem_ofPred_eq,
        not_exists, not_or, not_le] at hnot
      simp only [ucbScore_apply] at hopt
      linarith [(hnot sStar hsStar).1, (hnot sa hsa).2, hΔ_eq]
    have hbad : ∀ s ∈ Finset.Icc 1 t, P.real (bad s) ≤ 2 / ((t : ℝ) + 1) ^ 4 := fun s hs ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have htail1 := (measureReal_sub_empiricalSampleMean_ge_le (hX_indep aStar) hs1
        (fun i _ ↦ hX_meas aStar i) (fun i _ ↦ hX_bdd aStar i) (fun i _ ↦ hX_mean aStar i)
        (ucbBonus_nonneg 2 r s)).trans_eq (exp_neg_two_mul_ucbBonus_sq hr_one hs1)
      have htail2 := (measureReal_empiricalSampleMean_sub_ge_le (hX_indep a) hs1
        (fun i _ ↦ hX_meas a i) (fun i _ ↦ hX_bdd a i) (fun i _ ↦ hX_mean a i)
        (ucbBonus_nonneg 2 r s)).trans_eq (exp_neg_two_mul_ucbBonus_sq hr_one hs1)
      have hrpow : (r : ℝ) ^ (-4 : ℝ) = 1 / ((t : ℝ) + 1) ^ 4 := by
        rw [show (r : ℝ) = (t : ℝ) + 1 by simp [r], show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
      rw [hrpow] at htail1 htail2
      have hunion := measureReal_union_le (μ := P)
        {ω | ucbBonus 2 r s ≤ μ aStar - empiricalSampleMean (X aStar) s ω}
        {ω | ucbBonus 2 r s ≤ empiricalSampleMean (X a) s ω - μ a}
      dsimp only [bad]
      linarith [show 1 / ((t : ℝ) + 1) ^ 4 + 1 / ((t : ℝ) + 1) ^ 4 = 2 / ((t : ℝ) + 1) ^ 4 by
        ring]
    refine (measureReal_mono hcover (measure_ne_top P _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hbad).trans_eq ?_))
    rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]; ring
  linarith [(Finset.sum_le_sum hstep).trans (sum_Ico_two_mul_div_pow_four_le_two (by omega))]

/-- **UCB1 logarithmic pseudo-regret bound**: for any valid UCB1 policy `play` on a finite-armed
stochastic bandit with independent `[0, 1]`-valued rewards per arm and any horizon `T ≥ 1`,
pseudo-regret is bounded by $\sum_{a : \Delta_a > 0} (8 \ln T / \Delta_a + 3 \Delta_a)$. -/
theorem banditPseudoRegret_le_of_isUCB1Play [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {X : A → ℕ → Ω → ℝ} {μ : A → ℝ} {play : ℕ → Ω → A}
    (hX_meas : ∀ a s, AEMeasurable (X a s) P) (hX_indep : ∀ a, iIndepFun (X a) P)
    (hX_bdd : ∀ a s, ∀ᵐ ω ∂P, X a s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ a s, ∫ ω, X a s ω ∂P = μ a)
    (hplay : IsUCB1Play X play) {T : ℕ} (hT : 1 ≤ T) :
    banditPseudoRegret μ play P T ≤
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < armGap μ a),
        (8 * Real.log T / armGap μ a + 3 * armGap μ a) := by
  rw [banditPseudoRegret_eq_sum_armGap_mul_integral μ
    (fun t _ ↦ (hplay.measurable_play t).aemeasurable)]
  have hfilter : ∑ a : A, armGap μ a * ∫ ω, (armPullCount play T a ω : ℝ) ∂P =
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < armGap μ a),
        armGap μ a * ∫ ω, (armPullCount play T a ω : ℝ) ∂P := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    simp [le_antisymm hnot (armGap_nonneg μ a)]
  rw [hfilter]; refine Finset.sum_le_sum fun a ha ↦ ?_
  have hpos : 0 < armGap μ a := (Finset.mem_filter.mp ha).2
  refine (mul_le_mul_of_nonneg_left (integral_armPullCount_le_of_isUCB1Play hX_meas hX_indep
    hX_bdd hX_mean hplay hT hpos) hpos.le).trans_eq ?_
  have hne : armGap μ a ≠ 0 := hpos.ne'; field_simp [hne]

/-- **Canonical UCB1 logarithmic pseudo-regret bound**: on any finite linearly ordered arm set `A`
with measurable independent `[0, 1]`-valued rewards per arm, `ucb1Play X` achieves pseudo-regret
at most $\sum_{a : \Delta_a > 0} (8 \ln T / \Delta_a + 3 \Delta_a)$ for all $T \ge 1$. -/
theorem banditPseudoRegret_ucb1Play_le [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [LinearOrder A]
    {X : A → ℕ → Ω → ℝ} {μ : A → ℝ}
    (hX_meas : ∀ a s, Measurable (X a s)) (hX_indep : ∀ a, iIndepFun (X a) P)
    (hX_bdd : ∀ a s, ∀ᵐ ω ∂P, X a s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ a s, ∫ ω, X a s ω ∂P = μ a) {T : ℕ} (hT : 1 ≤ T) :
    banditPseudoRegret μ (ucb1Play X) P T ≤
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < armGap μ a),
        (8 * Real.log T / armGap μ a + 3 * armGap μ a) :=
  banditPseudoRegret_le_of_isUCB1Play (fun a s ↦ (hX_meas a s).aemeasurable) hX_indep hX_bdd
    hX_mean (isUCB1Play_ucb1Play hX_meas) hT

end UCB1Regret

/-! ### Stochastic Bernoulli bandit witnesses and uniform-exploration separation -/

section Witnesses

private noncomputable abbrev bernoulliTwoArmMeasure : Measure ((Fin 2 × ℕ) → Bool) :=
  Measure.infinitePi fun q ↦
    bernoulliMeasure true false (if q.1 = 0 then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩)

private def bernoulliTwoArmRewards (a : Fin 2) (s : ℕ) (ω : (Fin 2 × ℕ) → Bool) : ℝ :=
  if ω (a, s) then 1 else 0

private noncomputable def bernoulliTwoArmMeans (a : Fin 2) : ℝ := if a = 0 then 3 / 4 else 1 / 4

private lemma bernoulliTwoArm_measurable (a : Fin 2) (s : ℕ) :
    Measurable (bernoulliTwoArmRewards a s) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply (a, s))

private lemma bernoulliTwoArm_indep (a : Fin 2) :
    iIndepFun (bernoulliTwoArmRewards a) bernoulliTwoArmMeasure := by
  change iIndepFun (fun s ω ↦ if ω (a, s) then (1 : ℝ) else 0) bernoulliTwoArmMeasure
  exact iIndepFun.precomp (Prod.mk_right_injective a)
    (iIndepFun_infinitePi
      (P := fun q : Fin 2 × ℕ ↦ bernoulliMeasure true false
        (if q.1 = 0 then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩))
      (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ measurable_of_countable _))

private lemma bernoulliTwoArm_bdd (a : Fin 2) (s : ℕ) :
    ∀ᵐ ω ∂bernoulliTwoArmMeasure, bernoulliTwoArmRewards a s ω ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall fun ω ↦ by
    simp only [bernoulliTwoArmRewards]; cases ω (a, s) <;> norm_num

private lemma bernoulliTwoArm_mean (a : Fin 2) (s : ℕ) :
    ∫ ω, bernoulliTwoArmRewards a s ω ∂bernoulliTwoArmMeasure = bernoulliTwoArmMeans a := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hint := (integral_map (μ := bernoulliTwoArmMeasure)
    (measurable_pi_apply (a, s)).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable).symm
  change ∫ ω, f (ω (a, s)) ∂bernoulliTwoArmMeasure = bernoulliTwoArmMeans a
  rw [hint, Measure.infinitePi_map_eval, integral_bernoulliMeasure]
  fin_cases a <;> simp [f, bernoulliTwoArmMeans]

private lemma bernoulliTwoArm_gaps_and_ucb :
    armGap bernoulliTwoArmMeans 0 = 0 ∧ armGap bernoulliTwoArmMeans 1 = 1 / 2 ∧
      ∀ {T : ℕ}, 1 ≤ T →
        banditPseudoRegret bernoulliTwoArmMeans (ucb1Play bernoulliTwoArmRewards)
          bernoulliTwoArmMeasure T ≤ 16 * Real.log T + 3 / 2 := by
  have hopt : optimalArmMean bernoulliTwoArmMeans = 3 / 4 := by
    refine le_antisymm (optimalArmMean_le_iff _ _ |>.mpr fun a ↦ ?_) ?_
    · fin_cases a <;> norm_num [bernoulliTwoArmMeans]
    · exact (show (3 / 4 : ℝ) = bernoulliTwoArmMeans 0 by simp [bernoulliTwoArmMeans]).trans_le
        (le_optimalArmMean bernoulliTwoArmMeans 0)
  have hg0 : armGap bernoulliTwoArmMeans 0 = 0 := by
    simp [armGap_apply, hopt, bernoulliTwoArmMeans]
  have hg1 : armGap bernoulliTwoArmMeans 1 = 1 / 2 := by
    simp [armGap_apply, hopt, bernoulliTwoArmMeans]; norm_num
  refine ⟨hg0, hg1, fun {T} hT ↦ ?_⟩
  have hbound := banditPseudoRegret_ucb1Play_le bernoulliTwoArm_measurable
    bernoulliTwoArm_indep bernoulliTwoArm_bdd bernoulliTwoArm_mean hT
  have hfilter :
      Finset.univ.filter (fun a : Fin 2 ↦ 0 < armGap bernoulliTwoArmMeans a) = {1} := by
    ext a; fin_cases a <;> simp [hg0, hg1]
  rw [hfilter, Finset.sum_singleton, hg1] at hbound; exact hbound.trans_eq (by ring)

/-- **Joint non-vacuity witness**: there exists an infinite-horizon stochastic two-arm Bernoulli
bandit on `Fin 2` with distinct means `3 / 4` and `1 / 4` (`armGap μ 1 = 1 / 2 > 0`) jointly
satisfying all measurability, independence, boundedness, and expectation hypotheses, on which
`ucb1Play` achieves logarithmic pseudo-regret `16 * log T + 3 / 2` for every `T ≥ 1`. -/
theorem exists_bernoulliTwoArm_ucb1Play_regret_le :
    ∃ (P : Measure ((Fin 2 × ℕ) → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → ℕ → ((Fin 2 × ℕ) → Bool) → ℝ) (μ : Fin 2 → ℝ),
      (∀ a s, Measurable (X a s)) ∧ (∀ a, iIndepFun (X a) P) ∧
      (∀ a s, ∀ᵐ ω ∂P, X a s ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a s, ∫ ω, X a s ω ∂P = μ a) ∧ 0 < armGap μ 1 ∧ IsUCB1Play X (ucb1Play X) ∧
      ∀ T : ℕ, 1 ≤ T → banditPseudoRegret μ (ucb1Play X) P T ≤ 16 * Real.log T + 3 / 2 :=
  ⟨bernoulliTwoArmMeasure, inferInstance, bernoulliTwoArmRewards, bernoulliTwoArmMeans,
    bernoulliTwoArm_measurable, bernoulliTwoArm_indep, bernoulliTwoArm_bdd,
    bernoulliTwoArm_mean, by rw [bernoulliTwoArm_gaps_and_ucb.2.1]; norm_num,
    isUCB1Play_ucb1Play bernoulliTwoArm_measurable,
    fun _ hT ↦ bernoulliTwoArm_gaps_and_ucb.2.2 hT⟩

/-- **Linear-versus-logarithmic regret separation**: there exists a stochastic two-arm Bernoulli
bandit `(P, X, μ)` on `(Fin 2 × ℕ) → Bool` satisfying all measurability, independence, `[0, 1]`
boundedness, and expectation hypotheses with `μ 0 = 3 / 4` and `μ 1 = 1 / 4`, together with a
measurable uniform round-robin policy suffering exact linear pseudo-regret `m / 2` over horizon
`2 * m`, whereas `ucb1Play X` achieves strictly smaller pseudo-regret for every `m ≥ 8321`. -/
theorem exists_bernoulliTwoArm_ucb1Play_lt_uniform :
    ∃ (P : Measure ((Fin 2 × ℕ) → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → ℕ → ((Fin 2 × ℕ) → Bool) → ℝ) (μ : Fin 2 → ℝ)
      (playUniform : ℕ → ((Fin 2 × ℕ) → Bool) → Fin 2),
      (∀ a s, Measurable (X a s)) ∧ (∀ a, iIndepFun (X a) P) ∧
      (∀ a s, ∀ᵐ ω ∂P, X a s ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a s, ∫ ω, X a s ω ∂P = μ a) ∧ μ 0 = 3 / 4 ∧ μ 1 = 1 / 4 ∧
      (∀ t, Measurable (playUniform t)) ∧
      (∀ m : ℕ, banditPseudoRegret μ playUniform P (2 * m) = (m : ℝ) / 2) ∧
      ∀ m : ℕ, 8321 ≤ m →
        banditPseudoRegret μ (ucb1Play X) P (2 * m) <
          banditPseudoRegret μ playUniform P (2 * m) := by
  let playUniform : ℕ → ((Fin 2 × ℕ) → Bool) → Fin 2 :=
    fun t _ ↦ ⟨t % 2, Nat.mod_lt t (by omega)⟩
  have hmeas_unif : ∀ t, Measurable (playUniform t) := fun _ ↦ measurable_const
  obtain ⟨hgap0, hgap1, hucb_fn⟩ := bernoulliTwoArm_gaps_and_ucb
  have hpull_unif : ∀ m ω, armPullCount playUniform (2 * m) 1 ω = m := fun m ω ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, armPullCount_succ, armPullCount_succ, ih]
      have h0 : playUniform (2 * k) ω ≠ 1 := by simp [playUniform]
      have h1 : playUniform (2 * k + 1) ω = 1 := by simp [playUniform, Nat.add_mod]
      simp [h0, h1]
  have hreg_unif : ∀ m : ℕ,
      banditPseudoRegret bernoulliTwoArmMeans playUniform bernoulliTwoArmMeasure (2 * m) =
        (m : ℝ) / 2 := fun m ↦ by
    rw [banditPseudoRegret_eq_sum_armGap_mul_integral bernoulliTwoArmMeans
      (fun t _ ↦ (hmeas_unif t).aemeasurable), Fin.sum_univ_two, hgap0, hgap1]
    simp [hpull_unif]; ring
  refine ⟨bernoulliTwoArmMeasure, inferInstance, bernoulliTwoArmRewards, bernoulliTwoArmMeans,
    playUniform, bernoulliTwoArm_measurable, bernoulliTwoArm_indep, bernoulliTwoArm_bdd,
    bernoulliTwoArm_mean, by simp [bernoulliTwoArmMeans], by simp [bernoulliTwoArmMeans],
    hmeas_unif, hreg_unif, fun m hm ↦ ?_⟩
  rw [hreg_unif m]
  have hucb := hucb_fn (show 1 ≤ 2 * m by omega)
  let x : ℝ := √((2 * m : ℕ) : ℝ)
  have hx_sq : x ^ 2 = 2 * (m : ℝ) := by
    simpa [x] using Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ))
  have hx_ge : 129 ≤ x := by
    have hm_real : (8321 : ℝ) ≤ m := Nat.cast_le.mpr hm
    nlinarith [Real.sqrt_nonneg ((2 * m : ℕ) : ℝ)]
  have hlog_le : Real.log ((2 * m : ℕ) : ℝ) ≤ 2 * x := by
    have hrpow := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hrpow; linarith
  linarith [(by nlinarith : 16 * (2 * x) + 3 / 2 < (m : ℝ) / 2)]

end Witnesses

end ProbabilityTheory
