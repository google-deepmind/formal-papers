/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ubriaco Fractional-Order Information Gain and Fractional Entropy

This module formalizes the fractional-order information gain function
$$I_U^\alpha(p) = (-\log p)^\alpha,$$
its probability elasticity / sensitivity
$$\mathcal{E}_\alpha(p) = \left|\frac{d I_U^\alpha(p) / dp}{I_U^\alpha(p) / p}\right|
  = \frac{\alpha}{-\log p},$$
the scalar Ubriaco entropy kernel $h_U^\alpha(p) = p (-\log p)^\alpha$, and the discrete Ubriaco
fractional entropy
$$H_U^\alpha(\nu) = \sum_{x \in X} \nu(x) (-\log \nu(x))^\alpha$$
introduced by Ubriaco (2009) for fractional order $\alpha \in [0, 1]$. It establishes the Shannon
limit at $\alpha = 1$, order monotonicity of $h_U^\alpha(p)$ across the threshold $p = e^{-1}$,
concavity on $[0, 1]$ via second-derivative analysis, the pointwise maximum bound
$h_U^\alpha(p) \le \alpha^\alpha e^{-\alpha}$ (attained uniquely at $p = e^{-\alpha}$), uniform
and cardinality upper bounds via Jensen's inequality and pointwise maximization, and symmetry and
peak bounds for binary distributions.

## Main declarations

- `ubriacoInfoGain`, `ubriacoInfoGain_def`, `ubriacoInfoGain_one`, `ubriacoInfoGain_zero_order`,
  `ubriacoInfoGain_one_order`, `ubriacoInfoGain_inv_exp_one`, `ubriacoInfoGain_nonneg`,
  `ubriacoInfoGain_pos`, `ubriacoInfoGain_strictAntiOn`,
  `ubriacoInfoGain_strictMonoOn_order_of_lt_inv_exp`,
  `ubriacoInfoGain_strictAntiOn_order_of_inv_exp_lt`.
- `ubriacoInfoGainSensitivity`, `ubriacoInfoGainSensitivity_def`,
  `hasDerivAt_ubriacoInfoGain`, `ubriacoInfoGainSensitivity_eq`,
  `ubriacoInfoGainSensitivity_pos`, `ubriacoInfoGainSensitivity_strictMonoOn`.
- `ubriacoEntropyFn`, `ubriacoEntropyFn_def`, `ubriacoEntropyFn_zero`, `ubriacoEntropyFn_one`,
  `ubriacoEntropyFn_inv_exp_one`, `ubriacoEntropyFn_one_order`, `ubriacoEntropyFn_zero_order`,
  `ubriacoEntropyFn_nonneg`, `ubriacoEntropyFn_pos`,
  `ubriacoEntropyFn_strictMonoOn_order_of_lt_inv_exp`,
  `ubriacoEntropyFn_monoOn_order_of_le_inv_exp`,
  `ubriacoEntropyFn_strictAntiOn_order_of_inv_exp_lt`,
  `continuousOn_ubriacoEntropyFn`, `concaveOn_ubriacoEntropyFn`,
  `ubriacoEntropyFn_exp_neg`, `ubriacoEntropyFn_le`, `ubriacoEntropyFn_eq_max_iff`.
- `ubriacoEntropy`, `ubriacoEntropy_def`, `ubriacoEntropy_one`, `ubriacoEntropy_zero_order`,
  `ubriacoEntropy_zero_order_of_isProbDist`, `ubriacoEntropy_zero`, `ubriacoEntropy_pi_single`,
  `ubriacoEntropy_comp_equiv`, `ubriacoEntropy_nonneg`, `ubriacoEntropy_eq_zero_iff`,
  `ubriacoEntropy_uniform`, `ubriacoEntropy_le_uniform`, `ubriacoEntropy_le_card_mul`.
- `ubriacoBinaryEntropy`, `ubriacoBinaryEntropy_def`, `ubriacoBinaryEntropy_one_sub`,
  `ubriacoBinaryEntropy_half`, `ubriacoBinaryEntropy_le_half`,
  `ubriacoBinaryEntropy_strictAntiOn_order`.

## References

- M. R. Ubriaco, *Entropies based on fractional calculus*, Physics Letters A 373 (2009),
  no. 30, 2516–2519, DOI:10.1016/j.physleta.2009.05.026.
* Poulami Paul, Chanchal Kundu, *Fractional order entropy-based decision-making models under
  risk*, arXiv:2507.02683 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Ubriaco fractional information gain and elasticity -/

section InfoGain

/-- Ubriaco fractional-order information gain $I_U^\alpha(p) = (-\log p)^\alpha$ of order
$\alpha \in \mathbb{R}$ at probability $p \in \mathbb{R}$. -/
@[expose] def ubriacoInfoGain (α p : ℝ) : ℝ := (-Real.log p) ^ α

/-- Definitional unfolding of `InformationTheory.ubriacoInfoGain`. -/
lemma ubriacoInfoGain_def (α p : ℝ) : ubriacoInfoGain α p = (-Real.log p) ^ α := rfl

@[simp, grind =] lemma ubriacoInfoGain_one {α : ℝ} (hα : α ≠ 0) :
    ubriacoInfoGain α 1 = 0 := by
  simp [ubriacoInfoGain_def, Real.zero_rpow hα]

@[simp, grind =] lemma ubriacoInfoGain_zero_order (p : ℝ) :
    ubriacoInfoGain 0 p = 1 := by
  simp [ubriacoInfoGain_def]

@[simp, grind =] lemma ubriacoInfoGain_one_order (p : ℝ) :
    ubriacoInfoGain 1 p = -Real.log p := by
  simp [ubriacoInfoGain_def]

@[simp, grind =] lemma ubriacoInfoGain_inv_exp_one (α : ℝ) :
    ubriacoInfoGain α (Real.exp 1)⁻¹ = 1 := by
  simp [ubriacoInfoGain_def, Real.log_inv, Real.log_exp]

/-- Nonnegativity of `ubriacoInfoGain α p` for $p \in (0, 1]$. -/
lemma ubriacoInfoGain_nonneg (α : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ ubriacoInfoGain α p := by
  rw [ubriacoInfoGain_def]
  exact Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)) α

/-- Strict positivity of `ubriacoInfoGain α p` for $p \in (0, 1)$. -/
lemma ubriacoInfoGain_pos (α : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ubriacoInfoGain α p := by
  rw [ubriacoInfoGain_def]
  exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hp0 hp1)) α

/-- For any positive fractional order $\alpha > 0$, $p \mapsto I_U^\alpha(p)$ is strictly
antitone on $(0, 1]$. -/
lemma ubriacoInfoGain_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (ubriacoInfoGain α) (Ioc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  simp only [ubriacoInfoGain_def]
  have hlog : -Real.log q < -Real.log p :=
    neg_lt_neg (Real.log_lt_log hp.1 hpq)
  have hq_nonneg : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2)
  exact Real.rpow_lt_rpow hq_nonneg hlog hα

/-- For $0 < p < e^{-1}$, we have $-\log p > 1$, so $\alpha \mapsto I_U^\alpha(p)$ is strictly
increasing on $\mathbb{R}$. -/
lemma ubriacoInfoGain_strictMonoOn_order_of_lt_inv_exp {p : ℝ}
    (hp0 : 0 < p) (hpe : p < (Real.exp 1)⁻¹) :
    StrictMono (fun α ↦ ubriacoInfoGain α p) := by
  intro α β hαβ
  simp only [ubriacoInfoGain_def]
  have hbase : 1 < -Real.log p := by
    have hlt : Real.log p < Real.log (Real.exp 1)⁻¹ := Real.log_lt_log hp0 hpe
    rw [Real.log_inv, Real.log_exp] at hlt
    linarith
  exact Real.rpow_lt_rpow_of_exponent_lt hbase hαβ

/-- For $e^{-1} < p < 1$, we have $0 < -\log p < 1$, so $\alpha \mapsto I_U^\alpha(p)$ is strictly
decreasing on $\mathbb{R}$. -/
lemma ubriacoInfoGain_strictAntiOn_order_of_inv_exp_lt {p : ℝ}
    (hpe : (Real.exp 1)⁻¹ < p) (hp1 : p < 1) :
    StrictAnti (fun α ↦ ubriacoInfoGain α p) := by
  intro α β hαβ
  simp only [ubriacoInfoGain_def]
  have hpos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg (lt_trans (by positivity) hpe) hp1)
  have hlt : -Real.log p < 1 := by
    have hgt : Real.log (Real.exp 1)⁻¹ < Real.log p := Real.log_lt_log (by positivity) hpe
    rw [Real.log_inv, Real.log_exp] at hgt
    linarith
  exact Real.rpow_lt_rpow_of_exponent_gt hpos hlt hαβ

/-- Probability elasticity / sensitivity of the Ubriaco information gain function:
$$\mathcal{E}_\alpha(p) = \left|\frac{d I_U^\alpha(p) / dp}{I_U^\alpha(p) / p}\right|.$$ -/
@[expose] def ubriacoInfoGainSensitivity (α p : ℝ) : ℝ :=
  |deriv (ubriacoInfoGain α) p / (ubriacoInfoGain α p / p)|

/-- Definitional unfolding of `InformationTheory.ubriacoInfoGainSensitivity`. -/
lemma ubriacoInfoGainSensitivity_def (α p : ℝ) :
    ubriacoInfoGainSensitivity α p =
      |deriv (ubriacoInfoGain α) p / (ubriacoInfoGain α p / p)| := rfl

/-- Derivative of $p \mapsto I_U^\alpha(p) = (-\log p)^\alpha$ at $p \in (0, 1)$. -/
theorem hasDerivAt_ubriacoInfoGain (α : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (ubriacoInfoGain α) (-α * (-Real.log p) ^ (α - 1) / p) p := by
  have hlog : HasDerivAt (fun t ↦ -Real.log t) (-p⁻¹) p :=
    (Real.hasDerivAt_log hp0.ne').neg
  have hneg_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hrpow : HasDerivAt (fun t ↦ (-Real.log t) ^ α)
      (-p⁻¹ * α * (-Real.log p) ^ (α - 1)) p :=
    HasDerivAt.rpow_const hlog (Or.inl hneg_pos.ne')
  convert hrpow using 1
  · rfl
  · ring

/-- Closed-form elasticity formula $\mathcal{E}_\alpha(p) = \alpha / (-\log p)$ for $p \in (0, 1)$
and $\alpha \ge 0$. -/
theorem ubriacoInfoGainSensitivity_eq {α p : ℝ} (hα : 0 ≤ α) (hp0 : 0 < p) (hp1 : p < 1) :
    ubriacoInfoGainSensitivity α p = α / (-Real.log p) := by
  have hneg_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  rw [ubriacoInfoGainSensitivity_def, (hasDerivAt_ubriacoInfoGain α hp0 hp1).deriv,
    ubriacoInfoGain_def]
  have hrpow_split : (-Real.log p) ^ α = (-Real.log p) ^ (α - 1) * (-Real.log p) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring]
    rw [Real.rpow_add hneg_pos, Real.rpow_one]
  have hpow_ne : (-Real.log p) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hneg_pos _).ne'
  have hquot :
      (-α * (-Real.log p) ^ (α - 1) / p) / (((-Real.log p) ^ α) / p) = -(α / (-Real.log p)) := by
    rw [hrpow_split]
    field_simp [hp0.ne', hneg_pos.ne', hpow_ne]
  rw [hquot, abs_neg, abs_of_nonneg (div_nonneg hα hneg_pos.le)]

/-- Strict positivity of $\mathcal{E}_\alpha(p)$ on $p \in (0, 1)$ for $\alpha > 0$. -/
lemma ubriacoInfoGainSensitivity_pos {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ubriacoInfoGainSensitivity α p := by
  rw [ubriacoInfoGainSensitivity_eq hα.le hp0 hp1]
  exact div_pos hα (neg_pos.mpr (Real.log_neg hp0 hp1))

/-- For $\alpha > 0$, the elasticity $p \mapsto \mathcal{E}_\alpha(p)$ is strictly increasing on
$(0, 1)$. -/
lemma ubriacoInfoGainSensitivity_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (ubriacoInfoGainSensitivity α) (Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  rw [ubriacoInfoGainSensitivity_eq hα.le hp.1 hp.2,
    ubriacoInfoGainSensitivity_eq hα.le hq.1 hq.2]
  have hq_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq.1 hq.2)
  have hlt : -Real.log q < -Real.log p := neg_lt_neg (Real.log_lt_log hp.1 hpq)
  exact div_lt_div_of_pos_left hα hq_pos hlt

end InfoGain

/-! ### 2. Scalar Ubriaco entropy function and concavity -/

section EntropyFn

/-- Scalar Ubriaco entropy function $h_U^\alpha(p) = p (-\log p)^\alpha$. -/
@[expose] def ubriacoEntropyFn (α p : ℝ) : ℝ := p * (-Real.log p) ^ α

/-- Definitional unfolding of `InformationTheory.ubriacoEntropyFn`. -/
lemma ubriacoEntropyFn_def (α p : ℝ) : ubriacoEntropyFn α p = p * (-Real.log p) ^ α := rfl

@[simp, grind =] lemma ubriacoEntropyFn_zero (α : ℝ) :
    ubriacoEntropyFn α 0 = 0 := by
  simp [ubriacoEntropyFn_def]

@[simp, grind =] lemma ubriacoEntropyFn_one {α : ℝ} (hα : α ≠ 0) :
    ubriacoEntropyFn α 1 = 0 := by
  simp [ubriacoEntropyFn_def, Real.zero_rpow hα]

@[simp, grind =] lemma ubriacoEntropyFn_inv_exp_one (α : ℝ) :
    ubriacoEntropyFn α (Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ := by
  simp [ubriacoEntropyFn_def, Real.log_inv, Real.log_exp]

@[simp, grind =] lemma ubriacoEntropyFn_one_order (p : ℝ) :
    ubriacoEntropyFn 1 p = Real.negMulLog p := by
  simp [ubriacoEntropyFn_def, Real.negMulLog]

@[simp, grind =] lemma ubriacoEntropyFn_zero_order (p : ℝ) :
    ubriacoEntropyFn 0 p = p := by
  simp [ubriacoEntropyFn_def]

/-- Nonnegativity of $h_U^\alpha(p)$ on $p \in [0, 1]$. -/
lemma ubriacoEntropyFn_nonneg (α : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ ubriacoEntropyFn α p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp
  · rw [ubriacoEntropyFn_def]
    exact mul_nonneg hp0 (ubriacoInfoGain_nonneg α hp0' hp1)

/-- Strict positivity of $h_U^\alpha(p)$ on $p \in (0, 1)$. -/
lemma ubriacoEntropyFn_pos (α : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ubriacoEntropyFn α p := by
  rw [ubriacoEntropyFn_def]
  exact mul_pos hp0 (ubriacoInfoGain_pos α hp0 hp1)

/-- When $0 < p < e^{-1}$, $h_U^\alpha(p)$ strictly increases with $\alpha$ (equivalently, decreases
as $\alpha$ decreases). -/
theorem ubriacoEntropyFn_strictMonoOn_order_of_lt_inv_exp {p : ℝ}
    (hp0 : 0 < p) (hpe : p < (Real.exp 1)⁻¹) :
    StrictMono (fun α ↦ ubriacoEntropyFn α p) := by
  intro α β hαβ
  simpa only [ubriacoEntropyFn_def, ubriacoInfoGain_def] using
    mul_lt_mul_of_pos_left (ubriacoInfoGain_strictMonoOn_order_of_lt_inv_exp hp0 hpe hαβ) hp0

/-- When $0 < p \le e^{-1}$, $h_U^\alpha(p)$ is monotone nondecreasing in $\alpha$ (weakly
decreases as $\alpha$ decreases). -/
theorem ubriacoEntropyFn_monoOn_order_of_le_inv_exp {p : ℝ}
    (hp0 : 0 < p) (hpe : p ≤ (Real.exp 1)⁻¹) :
    Monotone (fun α ↦ ubriacoEntropyFn α p) := by
  rcases eq_or_lt_of_le hpe with rfl | hlt
  · intro α β _
    simp
  · exact (ubriacoEntropyFn_strictMonoOn_order_of_lt_inv_exp hp0 hlt).monotone

/-- When $e^{-1} < p < 1$, $h_U^\alpha(p)$ strictly decreases with $\alpha$ (strictly increases
as $\alpha$ decreases). -/
theorem ubriacoEntropyFn_strictAntiOn_order_of_inv_exp_lt {p : ℝ}
    (hpe : (Real.exp 1)⁻¹ < p) (hp1 : p < 1) :
    StrictAnti (fun α ↦ ubriacoEntropyFn α p) := by
  intro α β hαβ
  have hp0 : 0 < p := lt_trans (by positivity) hpe
  simpa only [ubriacoEntropyFn_def, ubriacoInfoGain_def] using
    mul_lt_mul_of_pos_left (ubriacoInfoGain_strictAntiOn_order_of_inv_exp_lt hpe hp1 hαβ) hp0

private lemma hasDerivAt_ubriacoEntropyFn_Ioo (α : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (ubriacoEntropyFn α)
      ((-Real.log p) ^ α - α * (-Real.log p) ^ (α - 1)) p := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 p := hasDerivAt_id p
  have h2 := hasDerivAt_ubriacoInfoGain α hp0 hp1
  have hmul : HasDerivAt (fun t ↦ t * ubriacoInfoGain α t)
      (1 * ubriacoInfoGain α p + p * (-α * (-Real.log p) ^ (α - 1) / p)) p := h1.mul h2
  convert hmul using 1
  · ext t; simp [ubriacoEntropyFn_def, ubriacoInfoGain_def]
  · simp only [ubriacoInfoGain_def, one_mul]
    field_simp [hp0.ne']
    ring

private lemma hasDerivAt_ubriacoEntropyFn_deriv_Ioo (α : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t ↦ (-Real.log t) ^ α - α * (-Real.log t) ^ (α - 1))
      (-α * (-Real.log p) ^ (α - 2) / p * ((-Real.log p) + (1 - α))) p := by
  have hneg_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hlog : HasDerivAt (fun t ↦ -Real.log t) (-p⁻¹) p := (Real.hasDerivAt_log hp0.ne').neg
  have h1 : HasDerivAt (fun t ↦ (-Real.log t) ^ α)
      (-p⁻¹ * α * (-Real.log p) ^ (α - 1)) p :=
    HasDerivAt.rpow_const hlog (Or.inl hneg_pos.ne')
  have h2 : HasDerivAt (fun t ↦ α * (-Real.log t) ^ (α - 1))
      (α * (-p⁻¹ * (α - 1) * (-Real.log p) ^ (α - 1 - 1))) p :=
    (HasDerivAt.rpow_const hlog (Or.inl hneg_pos.ne')).const_mul α
  have hsub := h1.sub h2
  convert hsub using 1
  have hrpow_split : (-Real.log p) ^ (α - 1) = (-Real.log p) ^ (α - 2) * (-Real.log p) := by
    conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring]
    rw [Real.rpow_add hneg_pos, Real.rpow_one]
  have hsub2 : α - 1 - 1 = α - 2 := by ring
  rw [hsub2, hrpow_split]
  field_simp [hp0.ne']
  ring

private lemma tendsto_ubriacoEntropyFn_nhdsGT_zero (α : ℝ) :
    Tendsto (ubriacoEntropyFn α) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ α * Real.exp (-1 * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α 1 zero_lt_one
  have hlog_tend : Tendsto (fun p : ℝ ↦ -Real.log p) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hcomp : Tendsto (fun p : ℝ ↦ (-Real.log p) ^ α * Real.exp (-1 * -Real.log p))
      (𝓝[>] 0) (𝓝 0) := h1.comp hlog_tend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  simp only [ubriacoEntropyFn_def, neg_one_mul, neg_neg, Real.exp_log hp, mul_comm]

/-- Continuity of $p \mapsto h_U^\alpha(p)$ on $[0, 1]$ for every $\alpha \ge 0$. -/
theorem continuousOn_ubriacoEntropyFn {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (ubriacoEntropyFn α) (Icc (0 : ℝ) 1) := by
  by_cases hα_zero : α = 0
  · subst hα_zero
    have h0 : ubriacoEntropyFn 0 = id := funext ubriacoEntropyFn_zero_order
    rw [h0]
    exact continuousOn_id
  · intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      have hgt : Tendsto (ubriacoEntropyFn α) (𝓝[>] (0 : ℝ)) (𝓝 (ubriacoEntropyFn α 0)) := by
        rw [ubriacoEntropyFn_zero]
        exact tendsto_ubriacoEntropyFn_nhdsGT_zero α
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE (zero_lt_one : (0 : ℝ) < 1)]
      exact continuousWithinAt_Ioi_iff_Ici.mp hgt
    · have hp0' : p ≠ 0 := hp0
      have hlog_cont : ContinuousAt (fun t : ℝ ↦ -Real.log t) p :=
        (Real.continuousAt_log hp0').neg
      have hrpow_cont : ContinuousAt (fun t : ℝ ↦ (-Real.log t) ^ α) p :=
        ContinuousAt.rpow_const hlog_cont (Or.inr hα)
      exact (continuousAt_id.mul hrpow_cont).continuousWithinAt

/-- Concavity of $p \mapsto h_U^\alpha(p)$ on $[0, 1]$ for every $\alpha \in [0, 1]$. -/
theorem concaveOn_ubriacoEntropyFn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (ubriacoEntropyFn α) := by
  by_cases hα_zero : α = 0
  · subst hα_zero
    have h0 : ubriacoEntropyFn 0 = id := funext ubriacoEntropyFn_zero_order
    rw [h0]
    exact concaveOn_id (convex_Icc (0 : ℝ) 1)
  · refine concaveOn_of_deriv2_nonpos (convex_Icc (0 : ℝ) 1)
      (continuousOn_ubriacoEntropyFn hα0) ?_ ?_ ?_
    · rw [interior_Icc]
      intro p hp
      exact (hasDerivAt_ubriacoEntropyFn_Ioo α hp.1 hp.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro p hp
      have hderiv_eq :
          deriv (ubriacoEntropyFn α) =ᶠ[𝓝 p]
            fun t ↦ (-Real.log t) ^ α - α * (-Real.log t) ^ (α - 1) := by
        filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht
        exact (hasDerivAt_ubriacoEntropyFn_Ioo α ht.1 ht.2).deriv
      exact ((hasDerivAt_ubriacoEntropyFn_deriv_Ioo α hp.1 hp.2).congr_of_eventuallyEq
        hderiv_eq).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro p hp
      have hderiv_eq :
          deriv (ubriacoEntropyFn α) =ᶠ[𝓝 p]
            fun t ↦ (-Real.log t) ^ α - α * (-Real.log t) ^ (α - 1) := by
        filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht
        exact (hasDerivAt_ubriacoEntropyFn_Ioo α ht.1 ht.2).deriv
      have hd2 :
          deriv^[2] (ubriacoEntropyFn α) p =
            -α * (-Real.log p) ^ (α - 2) / p * ((-Real.log p) + (1 - α)) := by
        change deriv (deriv (ubriacoEntropyFn α)) p = _
        rw [hderiv_eq.deriv_eq, (hasDerivAt_ubriacoEntropyFn_deriv_Ioo α hp.1 hp.2).deriv]
      rw [hd2]
      have hneg_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp.1 hp.2)
      have hpow_pos : 0 < (-Real.log p) ^ (α - 2) := Real.rpow_pos_of_pos hneg_pos _
      have hpos1 : 0 ≤ α * (-Real.log p) ^ (α - 2) / p :=
        div_nonneg (mul_nonneg hα0 hpow_pos.le) hp.1.le
      have hfactor1 : -α * (-Real.log p) ^ (α - 2) / p ≤ 0 := by
        linarith [show -α * (-Real.log p) ^ (α - 2) / p =
          -(α * (-Real.log p) ^ (α - 2) / p) by ring]
      have hfactor2 : 0 ≤ (-Real.log p) + (1 - α) := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hfactor1 hfactor2

/-- Exact evaluation of `ubriacoEntropyFn` at $t = e^{-q}$ for any $q \in \mathbb{R}$. -/
theorem ubriacoEntropyFn_exp_neg (q : ℝ) :
    ubriacoEntropyFn q (Real.exp (-q)) = q ^ q * Real.exp (-q) := by
  rw [ubriacoEntropyFn_def, Real.log_exp, neg_neg, mul_comm]

/-- Pointwise upper bound on `ubriacoEntropyFn`: for $t \in [0, 1]$ and $q \ge 0$,
$h_U^q(t) \le q^q e^{-q}$. -/
theorem ubriacoEntropyFn_le {q t : ℝ} (hq : 0 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ubriacoEntropyFn q t ≤ q ^ q * Real.exp (-q) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simpa [ubriacoEntropyFn_zero_order] using ht1
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [ubriacoEntropyFn_zero]
      exact mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.exp_pos _).le
    · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
      · rw [ubriacoEntropyFn_one hq_pos.ne']
        exact mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.exp_pos _).le
      · set u := -Real.log t
        have hu : 0 < u := neg_pos.mpr (Real.log_neg ht_pos ht_lt)
        have hterm_pos : 0 < ubriacoEntropyFn q t :=
          ubriacoEntropyFn_pos q ht_pos ht_lt
        have hmax_pos : 0 < q ^ q * Real.exp (-q) :=
          mul_pos (Real.rpow_pos_of_pos hq_pos q) (Real.exp_pos (-q))
        rw [← Real.log_le_log_iff hterm_pos hmax_pos, ubriacoEntropyFn_def,
          Real.log_mul ht_pos.ne' (Real.rpow_pos_of_pos hu q).ne',
          Real.log_rpow hu,
          Real.log_mul (Real.rpow_pos_of_pos hq_pos q).ne' (Real.exp_pos (-q)).ne',
          Real.log_rpow hq_pos, Real.log_exp]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu hq_pos)
        rw [Real.log_div hu.ne' hq_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
        have hdiv : q * (u / q - 1) = u - q := by field_simp [hq_pos.ne']
        linarith

/-- For $q > 0$ and $t \in [0, 1]$, `ubriacoEntropyFn q t = q ^ q * Real.exp (-q)` iff
$t = e^{-q}$. -/
theorem ubriacoEntropyFn_eq_max_iff {q t : ℝ} (hq : 0 < q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ubriacoEntropyFn q t = q ^ q * Real.exp (-q) ↔ t = Real.exp (-q) := by
  constructor
  · intro heq
    have hmax_pos : 0 < q ^ q * Real.exp (-q) :=
      mul_pos (Real.rpow_pos_of_pos hq q) (Real.exp_pos (-q))
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [ubriacoEntropyFn_zero] at heq; linarith
    · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
      · rw [ubriacoEntropyFn_one hq.ne'] at heq; linarith
      · set u := -Real.log t
        have hu : 0 < u := neg_pos.mpr (Real.log_neg ht_pos ht_lt)
        have hlog_eq : Real.log (ubriacoEntropyFn q t) = Real.log (q ^ q * Real.exp (-q)) :=
          congrArg Real.log heq
        rw [ubriacoEntropyFn_def,
          Real.log_mul ht_pos.ne' (Real.rpow_pos_of_pos hu q).ne',
          Real.log_rpow hu,
          Real.log_mul (Real.rpow_pos_of_pos hq q).ne' (Real.exp_pos (-q)).ne',
          Real.log_rpow hq, Real.log_exp] at hlog_eq
        have huq : u = q := by
          by_contra hne
          have hdiv_ne : u / q ≠ 1 := by
            intro h1
            apply hne
            exact (div_eq_one_iff_eq hq.ne').mp h1
          have hlt := Real.log_lt_sub_one_of_pos (div_pos hu hq) hdiv_ne
          rw [Real.log_div hu.ne' hq.ne'] at hlt
          have hmul := mul_lt_mul_of_pos_left hlt hq
          have hdiv : q * (u / q - 1) = u - q := by field_simp [hq.ne']
          linarith
        have hlog_t : Real.log t = -q := by
          have : -Real.log t = q := huq
          linarith
        rw [← Real.exp_log ht_pos, hlog_t]
  · intro ht_eq
    rw [ht_eq]
    exact ubriacoEntropyFn_exp_neg q

end EntropyFn

/-! ### 3. Discrete Ubriaco fractional entropy -/

section DiscreteEntropy

variable {X Y : Type*}

/-- Discrete Ubriaco fractional entropy
$$H_U^\alpha(\nu) = \sum_{x \in X} \nu(x) (-\log \nu(x))^\alpha$$
of order $\alpha \in \mathbb{R}$ for a weight vector $\nu : X \to \mathbb{R}$. -/
@[expose] def ubriacoEntropy [Fintype X] (α : ℝ) (ν : X → ℝ) : ℝ :=
  ∑ x : X, ubriacoEntropyFn α (ν x)

/-- Definitional unfolding of `InformationTheory.ubriacoEntropy`. -/
lemma ubriacoEntropy_def [Fintype X] (α : ℝ) (ν : X → ℝ) :
    ubriacoEntropy α ν = ∑ x : X, ubriacoEntropyFn α (ν x) := rfl

/-- At $\alpha = 1$, Ubriaco fractional entropy coincides with natural-base discrete Shannon
entropy `InformationTheory.finiteShannonEntropy`. -/
@[simp, grind =] lemma ubriacoEntropy_one [Fintype X] (ν : X → ℝ) :
    ubriacoEntropy 1 ν = finiteShannonEntropy ν := by
  simp [ubriacoEntropy_def, finiteShannonEntropy_eq_sum_negMulLog]

/-- At $\alpha = 0$, `ubriacoEntropy 0 ν = ∑ x, ν x`. -/
@[simp, grind =] lemma ubriacoEntropy_zero_order [Fintype X] (ν : X → ℝ) :
    ubriacoEntropy 0 ν = ∑ x : X, ν x := by
  simp [ubriacoEntropy_def]

/-- For any discrete probability distribution $\nu$, `ubriacoEntropy 0 ν = 1`. -/
lemma ubriacoEntropy_zero_order_of_isProbDist [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    ubriacoEntropy 0 ν = 1 := by
  rw [ubriacoEntropy_zero_order, hν.sum_eq_one]

@[simp, grind =] lemma ubriacoEntropy_zero [Fintype X] (α : ℝ) :
    ubriacoEntropy α (0 : X → ℝ) = 0 := by
  simp [ubriacoEntropy_def]

/-- Dirac point-mass distributions have zero Ubriaco fractional entropy for every $\alpha > 0$. -/
@[simp, grind =] lemma ubriacoEntropy_pi_single [Fintype X] [DecidableEq X] {α : ℝ}
    (hα : 0 < α) (x₀ : X) :
    ubriacoEntropy α (Pi.single x₀ (1 : ℝ)) = 0 := by
  rw [ubriacoEntropy_def, Finset.sum_eq_single x₀]
  · simp [ubriacoEntropyFn_one hα.ne']
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x₀))

/-- Invariance of `ubriacoEntropy` under relabeling by an equivalence `e : Y ≃ X`. -/
lemma ubriacoEntropy_comp_equiv [Fintype X] [Fintype Y] (α : ℝ) (ν : X → ℝ) (e : Y ≃ X) :
    ubriacoEntropy α (ν ∘ e) = ubriacoEntropy α ν := by
  simpa only [ubriacoEntropy_def, Function.comp_apply] using
    Equiv.sum_comp e (fun x ↦ ubriacoEntropyFn α (ν x))

/-- Nonnegativity of `ubriacoEntropy α ν` on any probability distribution $\nu$. -/
lemma ubriacoEntropy_nonneg [Fintype X] (α : ℝ) {ν : X → ℝ} (hν : IsProbDist ν) :
    0 ≤ ubriacoEntropy α ν := by
  rw [ubriacoEntropy_def]
  exact Finset.sum_nonneg fun x _ ↦ ubriacoEntropyFn_nonneg α (hν.nonneg x) (hν.le_one x)

/-- For $\alpha > 0$ and a discrete probability distribution $\nu$, $H_U^\alpha(\nu) = 0$ if and
only if $\nu$ is a deterministic point mass `Pi.single x₀ 1`. -/
theorem ubriacoEntropy_eq_zero_iff [Fintype X] [DecidableEq X] {α : ℝ} (hα : 0 < α)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    ubriacoEntropy α ν = 0 ↔ ∃ x₀ : X, ν = Pi.single x₀ 1 := by
  constructor
  · intro hzero
    rw [ubriacoEntropy_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
        ubriacoEntropyFn_nonneg α (hν.nonneg x) (hν.le_one x))] at hzero
    obtain ⟨x₀, hx₀_pos⟩ := hν.exists_pos
    have hx₀_term := hzero x₀ (Finset.mem_univ x₀)
    have hlog_zero : -Real.log (ν x₀) = 0 := by
      by_contra hne
      have hpos : 0 < (-Real.log (ν x₀)) ^ α :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne
          (neg_nonneg.mpr (Real.log_nonpos hx₀_pos.le (hν.le_one x₀))) (Ne.symm hne)) α
      rw [ubriacoEntropyFn_def] at hx₀_term
      linarith [mul_pos hx₀_pos hpos]
    have hx₀_one : ν x₀ = 1 := by
      have : Real.log (ν x₀) = 0 := by linarith
      exact (Real.log_eq_zero.mp this).resolve_left hx₀_pos.ne' |>.resolve_right (by linarith)
    refine ⟨x₀, funext fun x ↦ ?_⟩
    by_cases hxx₀ : x = x₀
    · subst hxx₀; simp [hx₀_one]
    · rw [Pi.single_eq_of_ne hxx₀]
      have hsum_rest : ∑ y ∈ Finset.univ.erase x₀, ν y = 0 := by
        have htot := hν.sum_eq_one
        rw [← Finset.add_sum_erase Finset.univ ν (Finset.mem_univ x₀), hx₀_one] at htot
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hν.nonneg y)).mp hsum_rest x
        (Finset.mem_erase.mpr ⟨hxx₀, Finset.mem_univ x⟩)
  · rintro ⟨x₀, rfl⟩
    exact ubriacoEntropy_pi_single hα x₀

/-- Value of `ubriacoEntropy` on the uniform distribution `fun _ : X ↦ (Fintype.card X : ℝ)⁻¹`. -/
lemma ubriacoEntropy_uniform [Fintype X] [Nonempty X] (α : ℝ) :
    ubriacoEntropy α (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      (Real.log (Fintype.card X)) ^ α := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  simp [ubriacoEntropy_def, ubriacoEntropyFn_def, Real.log_inv]

/-- Uniform upper bound $H_U^\alpha(\nu) \le (\log |X|)^\alpha$ for every discrete probability
distribution $\nu$ and every $\alpha \in [0, 1]$, via Jensen's inequality. -/
theorem ubriacoEntropy_le_uniform [Fintype X] [Nonempty X] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    ubriacoEntropy α ν ≤ (Real.log (Fintype.card X)) ^ α := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen := (concaveOn_ubriacoEntropyFn hα0 hα1).le_map_sum
    (t := Finset.univ) (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp)
    (fun x _ ↦ hν.mem_Icc x)
  simp only [smul_eq_mul] at hjensen
  have hsum_eq : ∑ i : X, (Fintype.card X : ℝ)⁻¹ * ν i = (Fintype.card X : ℝ)⁻¹ := by
    rw [← Finset.mul_sum, hν.sum_eq_one, mul_one]
  rw [hsum_eq] at hjensen
  have hle := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rw [Finset.mul_sum] at hle
  rw [← ubriacoEntropy_uniform (X := X) α, ubriacoEntropy_def]
  convert hle using 1
  · exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  · simp [ubriacoEntropy_def]

/-- Total upper bound $H_U^\alpha(\nu) \le |X| \alpha^\alpha e^{-\alpha}$ for every discrete
probability distribution $\nu$ and every $\alpha \ge 0$. -/
theorem ubriacoEntropy_le_card_mul [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    ubriacoEntropy α ν ≤ (Fintype.card X : ℝ) * (α ^ α * Real.exp (-α)) := by
  rw [ubriacoEntropy_def]
  calc
    ∑ x : X, ubriacoEntropyFn α (ν x)
        ≤ ∑ _x : X, (α ^ α * Real.exp (-α)) :=
          Finset.sum_le_sum fun x _ ↦
            ubriacoEntropyFn_le hα (hν.nonneg x) (hν.le_one x)
    _ = (Fintype.card X : ℝ) * (α ^ α * Real.exp (-α)) := by
          simp [Finset.sum_const, nsmul_eq_mul]

end DiscreteEntropy

/-! ### 4. Binary Ubriaco fractional entropy -/

section BinaryEntropy

/-- Binary Ubriaco fractional entropy $H_U^\alpha(p, 1 - p) = h_U^\alpha(p) + h_U^\alpha(1 - p)$. -/
@[expose] def ubriacoBinaryEntropy (α p : ℝ) : ℝ :=
  ubriacoEntropyFn α p + ubriacoEntropyFn α (1 - p)

/-- Definitional unfolding of `InformationTheory.ubriacoBinaryEntropy`. -/
lemma ubriacoBinaryEntropy_def (α p : ℝ) :
    ubriacoBinaryEntropy α p = ubriacoEntropyFn α p + ubriacoEntropyFn α (1 - p) := rfl

/-- Reflection symmetry $H_U^\alpha(1 - p) = H_U^\alpha(p)$. -/
lemma ubriacoBinaryEntropy_one_sub (α p : ℝ) :
    ubriacoBinaryEntropy α (1 - p) = ubriacoBinaryEntropy α p := by
  simp [ubriacoBinaryEntropy_def, add_comm]

/-- Value of binary Ubriaco entropy at the symmetric midpoint $p = 1/2$. -/
@[simp, grind =] lemma ubriacoBinaryEntropy_half (α : ℝ) :
    ubriacoBinaryEntropy α (2⁻¹ : ℝ) = (Real.log 2) ^ α := by
  have hhalf : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [ubriacoBinaryEntropy_def, hhalf, ← two_mul, ubriacoEntropyFn_def, Real.log_inv, neg_neg]
  ring

/-- Binary Ubriaco entropy attains its maximum at $p = 1/2$ for every $\alpha \in [0, 1]$ and
$p \in [0, 1]$. -/
theorem ubriacoBinaryEntropy_le_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ubriacoBinaryEntropy α p ≤ ubriacoBinaryEntropy α (1 / 2 : ℝ) := by
  have hconc := concaveOn_ubriacoEntropyFn hα0 hα1
  have hmid := hconc.2 ⟨hp0, hp1⟩ ⟨sub_nonneg.mpr hp1, sub_le_self 1 hp0⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have havg : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  rw [havg] at hmid
  rw [ubriacoBinaryEntropy_def, ubriacoBinaryEntropy_def]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf]
  linarith

/-- When both outcome probabilities exceed $e^{-1}$, i.e. $1 - e^{-1} < p < e^{-1}$ (which is
impossible since $1 - e^{-1} > e^{-1}$), or whenever $p, 1 - p \in (e^{-1}, 1)$, binary Ubriaco
entropy strictly decreases as $\alpha$ increases. -/
theorem ubriacoBinaryEntropy_strictAntiOn_order {p : ℝ}
    (hp_gt : (Real.exp 1)⁻¹ < p) (hq_gt : (Real.exp 1)⁻¹ < 1 - p) :
    StrictAnti (fun α ↦ ubriacoBinaryEntropy α p) := by
  have hp1 : p < 1 := by
    have : 0 < (Real.exp 1)⁻¹ := by positivity
    linarith
  have hq1 : 1 - p < 1 := by
    have : 0 < (Real.exp 1)⁻¹ := by positivity
    linarith
  intro α β hαβ
  simp only [ubriacoBinaryEntropy_def]
  exact add_lt_add
    (ubriacoEntropyFn_strictAntiOn_order_of_inv_exp_lt hp_gt hp1 hαβ)
    (ubriacoEntropyFn_strictAntiOn_order_of_inv_exp_lt hq_gt hq1 hαβ)

end BinaryEntropy

end InformationTheory
