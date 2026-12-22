/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis

import PaperLib.Data.EReal.Scaling
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Data.EReal.Operations

/-!
# $q$-Logarithm, $q$-Product, and Generalized $S_\delta$ and $S_{q,\delta}$ Entropies

This module develops the extended-real $q$-deformed calculus ($\ln_q$, $\exp_q$, $\otimes_q$) on
$[0, \infty]$ and $[-\infty, \infty]$, Tsallis nonadditivity and $q$-logarithmic representations of
$H_q$, and the generalized $S_\delta$ and $S_{q,\delta}$ entropies together with their sharp
uniform-maximality characterization across $(q, \delta)$ and counterexamples beyond $\delta = 1$.

## Main declarations

- `qLog`, `qLog_def`, `qExp`, `qExp_def`, `qProd`, `qProd_def`, `qLog_one`, `qExp_one`, `qProd_one`,
  `qLog_of_ne_one`, `qExp_of_ne_one`, `qLog_one_right`, `qExp_zero`, `qLog_zero_of_lt_one`,
  `qLog_zero_of_one_lt`, `qLog_top_of_lt_one`, `qLog_top_of_one_lt`, `qLog_ofReal_of_pos`,
  `qExp_coe_of_pos`, `mem_range_qLog_iff`, `range_qLog_eq_Ici`, `range_qLog_eq_univ`,
  `range_qLog_eq_Iic`, `qExp_qLog`, `qLog_qExp`, `qLog_strictMono`, `qLog_injective`,
  `qLog_le_qLog_iff`, `qLog_lt_qLog_iff`, `qExp_strictMonoOn`, `qProd_comm`, `qProd_one_left`,
  `qProd_one_right`, `qLog_qProd`, `qProd_exp_add`, `qProd_of_lt_one`, `qProd_assoc_of_mem_range`,
  `qProd_of_le_one_assoc`.
- `tsallisEntropy_nonadditive`, `tsallisEntropy_eq_sum_qLog`,
  `tsallisEntropy_eq_neg_sum_rpow_qLog`, `tsallisEntropy_eq_neg_sum_mul_qLog_two_sub`.
- `tsallisDeltaEntropy`, `tsallisQDeltaEntropy`, `tendsto_tsallisDeltaEntropy_one`,
  `continuousAt_tsallisDeltaEntropy_one`, `tendsto_tsallisQDeltaEntropy_one_left`,
  `continuousAt_tsallisQDeltaEntropy_one_left`, `tsallisDeltaEntropy_le_uniform`,
  `tsallisDeltaEntropy_eq_uniform_iff`, `tsallisQDeltaEntropy_le_uniform`,
  `tsallisQDeltaEntropy_eq_uniform_iff`, `tsallisQDeltaEntropy_zero_one_eq_uniform_iff`,
  `tsallisDeltaEntropy_two_nonuniform_fin_two_gt`,
  `exists_tsallisDeltaEntropy_gt_uniform_fin_two`, `not_concaveOn_tsallisDeltaTerm_of_one_lt`.

## References

* Leandro Lyra Braga Dognini, Constantino Tsallis, *Generalized Algebra Grounded on Nonadditive
  Entropies*, arXiv:2508.13324 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter Finset ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Extended-real $q$-logarithm, $q$-exponential, and $q$-product -/

section QCalculus

/-- The $q$-logarithm $\ln_q : [0, \infty] \to [-\infty, \infty]$, equal to $\log z$ at $q = 1$
and $(z^{1 - q} - 1) / (1 - q)$ for $q \ne 1$ in extended-real arithmetic. -/
def qLog (q : ℝ) (z : ℝ≥0∞) : EReal :=
  if q = 1 then ENNReal.log z else (((z ^ (1 - q) : ℝ≥0∞) : EReal) - 1) / ((1 - q : ℝ) : EReal)

/-- Definitional unfolding of `InformationTheory.qLog`. -/
lemma qLog_def (q : ℝ) (z : ℝ≥0∞) :
    qLog q z = if q = 1 then ENNReal.log z
      else (((z ^ (1 - q) : ℝ≥0∞) : EReal) - 1) / ((1 - q : ℝ) : EReal) := rfl

/-- The $q$-exponential $\exp_q : [-\infty, \infty] \to [0, \infty]$, equal to $\exp z$ at $q = 1$
and $\max(0, 1 + (1 - q)z)^{1 / (1 - q)}$ for $q \ne 1$. -/
def qExp (q : ℝ) (z : EReal) : ℝ≥0∞ :=
  if q = 1 then EReal.exp z else ((1 + ((1 - q : ℝ) : EReal) * z).toENNReal) ^ (1 - q)⁻¹

/-- Definitional unfolding of `InformationTheory.qExp`. -/
lemma qExp_def (q : ℝ) (z : EReal) :
    qExp q z = if q = 1 then EReal.exp z
      else ((1 + ((1 - q : ℝ) : EReal) * z).toENNReal) ^ (1 - q)⁻¹ := rfl

/-- The $q$-product $x \otimes_q y = \exp_q(\ln_q x + \ln_q y)$ when $\ln_q x + \ln_q y$ lies
in the range of $\ln_q$, and $0$ otherwise. -/
def qProd (q : ℝ) (x y : ℝ≥0∞) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (qLog q x + qLog q y ∈ Set.range (qLog q)) (Classical.propDecidable _)
    (qExp q (qLog q x + qLog q y)) 0

/-- Definitional unfolding of `InformationTheory.qProd`. -/
lemma qProd_def (q : ℝ) (x y : ℝ≥0∞) :
    qProd q x y =
      @ite ℝ≥0∞ (qLog q x + qLog q y ∈ Set.range (qLog q)) (Classical.propDecidable _)
        (qExp q (qLog q x + qLog q y)) 0 := rfl

/-- At $q = 1$, `qLog 1 z` reduces to `ENNReal.log z`. -/
@[simp, grind =] lemma qLog_one (z : ℝ≥0∞) : qLog 1 z = ENNReal.log z := by simp [qLog_def]

/-- At $q = 1$, `qExp 1 z` reduces to `EReal.exp z`. -/
@[simp, grind =] lemma qExp_one (z : EReal) : qExp 1 z = EReal.exp z := by simp [qExp_def]

/-- For $q \ne 1$, explicit quotient form of `qLog q z`. -/
@[simp, grind =] lemma qLog_of_ne_one {q : ℝ} (hq : q ≠ 1) (z : ℝ≥0∞) :
    qLog q z = (((z ^ (1 - q) : ℝ≥0∞) : EReal) - 1) / ((1 - q : ℝ) : EReal) := by
  simp [qLog_def, hq]

/-- For $q \ne 1$, explicit power form of `qExp q z`. -/
@[simp, grind =] lemma qExp_of_ne_one {q : ℝ} (hq : q ≠ 1) (z : EReal) :
    qExp q z = ((1 + ((1 - q : ℝ) : EReal) * z).toENNReal) ^ (1 - q)⁻¹ := by
  simp [qExp_def, hq]

/-- For every $q \in \mathbb{R}$, $\ln_q(1) = 0$. -/
@[simp, grind =] lemma qLog_one_right (q : ℝ) : qLog q 1 = 0 := by
  by_cases hq : q = 1
  · subst hq; simp
  · rw [qLog_of_ne_one hq, ENNReal.one_rpow, EReal.coe_ennreal_one, ← EReal.coe_one,
      ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.zero_div]

/-- For every $q \in \mathbb{R}$, $\exp_q(0) = 1$. -/
@[simp, grind =] lemma qExp_zero (q : ℝ) : qExp q 0 = 1 := by
  by_cases hq : q = 1
  · subst hq; simp
  · simp [hq, ← EReal.coe_one]

/-- For $q < 1$, $\ln_q(0) = -(1 - q)^{-1}$. -/
@[simp] lemma qLog_zero_of_lt_one {q : ℝ} (hq : q < 1) :
    qLog q 0 = ((-(1 - q)⁻¹ : ℝ) : EReal) := by
  rw [qLog_of_ne_one hq.ne, ENNReal.zero_rpow_of_pos (sub_pos.mpr hq), EReal.coe_ennreal_zero,
    zero_sub, ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_div, neg_div, one_div]

/-- For $q > 1$, $\ln_q(0) = \bot$. -/
@[simp] lemma qLog_zero_of_one_lt {q : ℝ} (hq : 1 < q) : qLog q 0 = ⊥ := by
  rw [qLog_of_ne_one hq.ne', ENNReal.zero_rpow_of_neg (sub_neg.mpr hq), EReal.coe_ennreal_top,
    ← EReal.coe_one, EReal.top_sub_coe,
    EReal.top_div_of_neg_ne_bot (EReal.coe_neg'.mpr (sub_neg.mpr hq)) (EReal.coe_ne_bot _)]

/-- For $q < 1$, $\ln_q(\top) = \top$. -/
@[simp] lemma qLog_top_of_lt_one {q : ℝ} (hq : q < 1) : qLog q ⊤ = ⊤ := by
  rw [qLog_of_ne_one hq.ne, ENNReal.top_rpow_of_pos (sub_pos.mpr hq), EReal.coe_ennreal_top,
    ← EReal.coe_one, EReal.top_sub_coe,
    EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (sub_pos.mpr hq)) (EReal.coe_ne_top _)]

/-- For $q > 1$, $\ln_q(\top) = (q - 1)^{-1}$. -/
@[simp] lemma qLog_top_of_one_lt {q : ℝ} (hq : 1 < q) :
    qLog q ⊤ = (((q - 1)⁻¹ : ℝ) : EReal) := by
  rw [qLog_of_ne_one hq.ne', ENNReal.top_rpow_of_neg (sub_neg.mpr hq), EReal.coe_ennreal_zero,
    zero_sub, ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_div]
  congr 1; rw [neg_div, one_div, ← inv_neg]; congr 1; ring

/-- Value of `qLog q (ENNReal.ofReal x)` for $q \ne 1$ and $x > 0$. -/
lemma qLog_ofReal_of_pos {q x : ℝ} (hq : q ≠ 1) (hx : 0 < x) :
    qLog q (ENNReal.ofReal x) = (((x ^ (1 - q) - 1) / (1 - q) : ℝ) : EReal) := by
  rw [qLog_of_ne_one hq, ENNReal.ofReal_rpow_of_pos hx, EReal.coe_ennreal_ofReal,
    max_eq_left (Real.rpow_nonneg hx.le _), ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_div]

/-- Value of `qExp q (x : EReal)` for $q \ne 1$ when $1 + (1 - q)x > 0$. -/
lemma qExp_coe_of_pos {q x : ℝ} (hq : q ≠ 1) (hx : 0 < 1 + (1 - q) * x) :
    qExp q (x : EReal) = ENNReal.ofReal ((1 + (1 - q) * x) ^ (1 - q)⁻¹) := by
  rw [qExp_of_ne_one hq, ← EReal.coe_one, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.real_coe_toENNReal, ENNReal.ofReal_rpow_of_pos hx]

/-- Left-inverse identity $\exp_q(\ln_q z) = z$ for every $q \in \mathbb{R}$ and
$z \in [0, \infty]$. -/
@[simp, grind =] theorem qExp_qLog (q : ℝ) (z : ℝ≥0∞) : qExp q (qLog q z) = z := by
  by_cases hq : q = 1
  · subst hq; simp
  · have hr : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [qLog_of_ne_one hq, qExp_of_ne_one hq,
      EReal.mul_div_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_zero.mpr hr),
      add_comm, ← EReal.coe_one, EReal.sub_add_cancel, EReal.toENNReal_coe,
      ENNReal.rpow_rpow_inv hr]

/-- Exact characterization of the range of $\ln_q$: $z \in \mathrm{range}(\ln_q)$ if and only if
$0 \le 1 + (1 - q)z$ in $[-\infty, \infty]$, valid for all $q \in \mathbb{R}$. -/
theorem mem_range_qLog_iff (q : ℝ) (z : EReal) :
    z ∈ Set.range (qLog q) ↔ 0 ≤ 1 + ((1 - q : ℝ) : EReal) * z := by
  by_cases hq : q = 1
  · subst hq
    simpa [qLog_one] using iff_of_true (ENNReal.log_surjective z) (zero_le_one (α := EReal))
  · have hr : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    have hsurj := ENNReal.rpow_left_surjective hr
    have hsub_iff : ∀ u v : EReal, u - (1 : ℝ) = v ↔ u = (1 : ℝ) + v := fun u v ↦
      ⟨fun h ↦ by rw [add_comm, ← h, EReal.sub_add_cancel],
       fun h ↦ by rw [h, add_comm, EReal.add_sub_cancel_right]⟩
    calc
      z ∈ Set.range (qLog q)
        ↔ ∃ w : ℝ≥0∞, (((w ^ (1 - q) : ℝ≥0∞) : EReal) - 1) / ((1 - q : ℝ) : EReal) = z := by
          simp [qLog_of_ne_one hq]
      _ ↔ ∃ u : ℝ≥0∞, ((u : EReal) - 1) / ((1 - q : ℝ) : EReal) = z := by
          constructor <;> rintro ⟨w, hw⟩
          · exact ⟨w ^ (1 - q), hw⟩
          · obtain ⟨v, rfl⟩ := hsurj w; exact ⟨v, hw⟩
      _ ↔ ∃ u : ℝ≥0∞, (u : EReal) - (1 : ℝ) = ((1 - q : ℝ) : EReal) * z := by
          refine exists_congr fun u ↦ ?_
          rw [EReal.div_eq_iff (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
            (EReal.coe_ne_zero.mpr hr), mul_comm, EReal.coe_one]
      _ ↔ ∃ u : ℝ≥0∞, (u : EReal) = 1 + ((1 - q : ℝ) : EReal) * z := by
          refine exists_congr fun u ↦ ?_
          simpa only [EReal.coe_one] using hsub_iff (u : EReal) (((1 - q : ℝ) : EReal) * z)
      _ ↔ 1 + ((1 - q : ℝ) : EReal) * z ∈ Set.range ((↑) : ℝ≥0∞ → EReal) :=
          Set.mem_range.symm
      _ ↔ 0 ≤ 1 + ((1 - q : ℝ) : EReal) * z := by rw [EReal.range_coe_ennreal, Set.mem_Ici]

private lemma zero_le_one_add_iff_neg_one_le (x : EReal) :
    (0 : EReal) ≤ 1 + x ↔ ((-1 : ℝ) : EReal) ≤ x := by
  induction x with
  | bot =>
    rw [EReal.add_bot]
    exact iff_of_false (by simp) (not_le.mpr (EReal.bot_lt_coe (-1 : ℝ)))
  | coe r =>
    rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonneg, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | top =>
    rw [← EReal.coe_one, EReal.coe_add_top]
    simp

/-- For $q < 1$, $\mathrm{range}(\ln_q) = [-(1 - q)^{-1}, \infty]$. -/
theorem range_qLog_eq_Ici {q : ℝ} (hq : q < 1) :
    Set.range (qLog q) = Set.Ici ((-(1 - q)⁻¹ : ℝ) : EReal) := by
  ext z
  have hr : 0 < 1 - q := sub_pos.mpr hq
  have hle : (((-1 : ℝ) : EReal) ≤ ((1 - q : ℝ) : EReal) * z) ↔
      ((-(1 - q)⁻¹ : ℝ) : EReal) ≤ z := by
    have h := EReal.coe_mul_le_coe_mul_iff hr ((-(1 - q)⁻¹ : ℝ) : EReal) z
    rwa [← EReal.coe_mul, mul_neg, mul_inv_cancel₀ hr.ne'] at h
  rw [Set.mem_Ici, mem_range_qLog_iff, zero_le_one_add_iff_neg_one_le, hle]

/-- At $q = 1$, $\mathrm{range}(\ln_1) = \mathrm{univ}$. -/
theorem range_qLog_eq_univ : Set.range (qLog 1) = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true, Set.mem_range, qLog_one]
  exact ENNReal.log_surjective z

/-- For $q > 1$, $\mathrm{range}(\ln_q) = [-\infty, (q - 1)^{-1}]$. -/
theorem range_qLog_eq_Iic {q : ℝ} (hq : 1 < q) :
    Set.range (qLog q) = Set.Iic (((q - 1)⁻¹ : ℝ) : EReal) := by
  ext z
  have hr : 1 - q < 0 := sub_neg.mpr hq
  have hmul : (1 - q) * (q - 1)⁻¹ = -1 := by
    rw [show (1 - q : ℝ) = -(q - 1) by ring, neg_mul, mul_inv_cancel₀ (sub_pos.mpr hq).ne']
  have hle : (((-1 : ℝ) : EReal) ≤ ((1 - q : ℝ) : EReal) * z) ↔
      z ≤ (((q - 1)⁻¹ : ℝ) : EReal) := by
    have h := EReal.coe_mul_le_coe_mul_iff_of_neg hr (x := (((q - 1)⁻¹ : ℝ) : EReal)) (y := z)
    rwa [← EReal.coe_mul, hmul] at h
  rw [Set.mem_Iic, mem_range_qLog_iff, zero_le_one_add_iff_neg_one_le, hle]

/-- Right-inverse identity $\ln_q(\exp_q z) = z$ on $\mathrm{range}(\ln_q)$. -/
theorem qLog_qExp {q : ℝ} {z : EReal} (hz : z ∈ Set.range (qLog q)) :
    qLog q (qExp q z) = z := by
  rcases hz with ⟨w, rfl⟩
  rw [qExp_qLog]

/-- For every $q \in \mathbb{R}$, $\ln_q$ is strictly increasing on $[0, \infty]$. -/
theorem qLog_strictMono (q : ℝ) : StrictMono (qLog q) := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · intro x y hxy
    have hr : 0 < 1 - q := sub_pos.mpr hlt
    rw [qLog_of_ne_one hlt.ne, qLog_of_ne_one hlt.ne, EReal.div_coe_lt_div_coe_iff hr]
    have hpow : ((x ^ (1 - q) : ℝ≥0∞) : EReal) < ((y ^ (1 - q) : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_strictMono (ENNReal.strictMono_rpow_of_pos hr hxy)
    simpa [sub_eq_add_neg, EReal.coe_one] using EReal.add_lt_add_right_coe hpow (-1 : ℝ)
  · intro x y hxy
    simpa [qLog_one] using ENNReal.log_strictMono hxy
  · intro x y hxy
    have hq1 : 0 < q - 1 := sub_pos.mpr hgt
    have hr : 1 - q < 0 := sub_neg.mpr hgt
    rw [qLog_of_ne_one hgt.ne', qLog_of_ne_one hgt.ne']
    refine EReal.div_lt_div_right_of_neg (EReal.coe_neg'.mpr hr) (EReal.coe_ne_bot _) ?_
    have hpow : y ^ (1 - q) < x ^ (1 - q) := by
      rw [show (1 - q : ℝ) = -(q - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg,
        ENNReal.inv_lt_inv]
      exact ENNReal.strictMono_rpow_of_pos hq1 hxy
    simpa [sub_eq_add_neg, EReal.coe_one] using
      EReal.add_lt_add_right_coe (EReal.coe_ennreal_strictMono hpow) (-1 : ℝ)

/-- For every $q \in \mathbb{R}$, $\ln_q$ is monotone on $[0, \infty]$. -/
theorem qLog_monotone (q : ℝ) : Monotone (qLog q) := (qLog_strictMono q).monotone

/-- For every $q \in \mathbb{R}$, $\ln_q$ is injective on $[0, \infty]$. -/
theorem qLog_injective (q : ℝ) : Function.Injective (qLog q) := (qLog_strictMono q).injective

/-- Order reflection $\ln_q x \le \ln_q y \iff x \le y$. -/
@[simp] theorem qLog_le_qLog_iff {q : ℝ} {x y : ℝ≥0∞} : qLog q x ≤ qLog q y ↔ x ≤ y :=
  (qLog_strictMono q).le_iff_le

/-- Strict order reflection $\ln_q x < \ln_q y \iff x < y$. -/
@[simp] theorem qLog_lt_qLog_iff {q : ℝ} {x y : ℝ≥0∞} : qLog q x < qLog q y ↔ x < y :=
  (qLog_strictMono q).lt_iff_lt

/-- Injectivity equivalence $\ln_q x = \ln_q y \iff x = y$. -/
@[simp] theorem qLog_eq_qLog_iff {q : ℝ} {x y : ℝ≥0∞} : qLog q x = qLog q y ↔ x = y :=
  (qLog_injective q).eq_iff

/-- Sign equivalence $\ln_q x \le 0 \iff x \le 1$. -/
@[simp] theorem qLog_le_zero_iff {q : ℝ} {x : ℝ≥0∞} : qLog q x ≤ 0 ↔ x ≤ 1 := by
  simpa only [qLog_one_right] using qLog_le_qLog_iff (q := q) (x := x) (y := 1)

/-- Sign equivalence $0 \le \ln_q x \iff 1 \le x$. -/
@[simp] theorem zero_le_qLog_iff {q : ℝ} {x : ℝ≥0∞} : 0 ≤ qLog q x ↔ 1 ≤ x := by
  simpa only [qLog_one_right] using qLog_le_qLog_iff (q := q) (x := 1) (y := x)

/-- Strict sign equivalence $\ln_q x < 0 \iff x < 1$. -/
@[simp] theorem qLog_lt_zero_iff {q : ℝ} {x : ℝ≥0∞} : qLog q x < 0 ↔ x < 1 := by
  simpa only [qLog_one_right] using qLog_lt_qLog_iff (q := q) (x := x) (y := 1)

/-- Strict sign equivalence $0 < \ln_q x \iff 1 < x$. -/
@[simp] theorem zero_lt_qLog_iff {q : ℝ} {x : ℝ≥0∞} : 0 < qLog q x ↔ 1 < x := by
  simpa only [qLog_one_right] using qLog_lt_qLog_iff (q := q) (x := 1) (y := x)

/-- On $\mathrm{range}(\ln_q)$, $\exp_q$ is strictly increasing. -/
theorem qExp_strictMonoOn (q : ℝ) : StrictMonoOn (qExp q) (Set.range (qLog q)) := by
  rintro a ⟨x, rfl⟩ b ⟨y, rfl⟩ hab
  rw [qExp_qLog, qExp_qLog]
  exact qLog_lt_qLog_iff.mp hab

private lemma qProd_of_mem {q : ℝ} {x y : ℝ≥0∞} (h : qLog q x + qLog q y ∈ Set.range (qLog q)) :
    qProd q x y = qExp q (qLog q x + qLog q y) := by
  rw [qProd_def]; split_ifs; rfl

private lemma qProd_of_not_mem {q : ℝ} {x y : ℝ≥0∞}
    (h : qLog q x + qLog q y ∉ Set.range (qLog q)) : qProd q x y = 0 := by
  rw [qProd_def]; split_ifs; rfl

/-- At $q = 1$, $x \otimes_1 y = x y$ unconditionally in $[0, \infty]$. -/
@[simp, grind =] theorem qProd_one (x y : ℝ≥0∞) : qProd 1 x y = x * y := by
  have hmem : qLog 1 x + qLog 1 y ∈ Set.range (qLog 1) := by
    rw [range_qLog_eq_univ]; trivial
  rw [qProd_of_mem hmem, qLog_one, qLog_one, ← ENNReal.log_mul_add, qExp_one, ENNReal.exp_log]

/-- Commutativity $x \otimes_q y = y \otimes_q x$. -/
@[grind =] theorem qProd_comm (q : ℝ) (x y : ℝ≥0∞) : qProd q x y = qProd q y x := by
  by_cases h : qLog q x + qLog q y ∈ Set.range (qLog q)
  · have h' : qLog q y + qLog q x ∈ Set.range (qLog q) := by rwa [add_comm]
    rw [qProd_of_mem h, qProd_of_mem h', add_comm (qLog q x) (qLog q y)]
  · have h' : qLog q y + qLog q x ∉ Set.range (qLog q) := by rwa [add_comm]
    rw [qProd_of_not_mem h, qProd_of_not_mem h']

/-- Left unit $1 \otimes_q y = y$. -/
@[simp, grind =] theorem qProd_one_left (q : ℝ) (y : ℝ≥0∞) : qProd q 1 y = y := by
  have hmem : qLog q 1 + qLog q y ∈ Set.range (qLog q) := by
    rw [qLog_one_right, zero_add]; exact ⟨y, rfl⟩
  rw [qProd_of_mem hmem, qLog_one_right, zero_add, qExp_qLog]

/-- Right unit $x \otimes_q 1 = x$. -/
@[simp, grind =] theorem qProd_one_right (q : ℝ) (x : ℝ≥0∞) : qProd q x 1 = x := by
  rw [qProd_comm, qProd_one_left]

/-- Logarithm law $\ln_q(x \otimes_q y) = \ln_q x + \ln_q y$ whenever the sum lies in
$\mathrm{range}(\ln_q)$. -/
theorem qLog_qProd {q : ℝ} {x y : ℝ≥0∞} (h : qLog q x + qLog q y ∈ Set.range (qLog q)) :
    qLog q (qProd q x y) = qLog q x + qLog q y := by
  rw [qProd_of_mem h, qLog_qExp h]

/-- Exponential-sum law $\exp_q(a) \otimes_q \exp_q(b) = \exp_q(a + b)$ when $a, b, a + b \in
\mathrm{range}(\ln_q)$. -/
theorem qProd_exp_add {q : ℝ} {a b : EReal} (ha : a ∈ Set.range (qLog q))
    (hb : b ∈ Set.range (qLog q)) (hab : a + b ∈ Set.range (qLog q)) :
    qProd q (qExp q a) (qExp q b) = qExp q (a + b) := by
  have hmem : qLog q (qExp q a) + qLog q (qExp q b) ∈ Set.range (qLog q) := by
    rwa [qLog_qExp ha, qLog_qExp hb]
  rw [qProd_of_mem hmem, qLog_qExp ha, qLog_qExp hb]

private lemma one_add_sub_one_add_sub_one (u v : ℝ≥0∞) :
    1 + (((u : EReal) - 1) + ((v : EReal) - 1)) = ((u + v : ℝ≥0∞) : EReal) - 1 := by
  induction u using ENNReal.recTopCoe <;> induction v using ENNReal.recTopCoe
  · rw [← EReal.coe_one, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_top,
      EReal.coe_add_top, top_add, EReal.coe_ennreal_top, EReal.top_sub_coe]
  · rename_i b
    rw [← EReal.coe_one, EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real,
      EReal.top_sub_coe, ← EReal.coe_sub, EReal.top_add_coe, EReal.coe_add_top,
      top_add, EReal.coe_ennreal_top, EReal.top_sub_coe]
  · rename_i a
    rw [← EReal.coe_one, EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real,
      EReal.top_sub_coe, ← EReal.coe_sub, EReal.coe_add_top, EReal.coe_add_top,
      add_top, EReal.coe_ennreal_top, EReal.top_sub_coe]
  · simp only [EReal.coe_ennreal_add, EReal.coe_nnreal_eq_coe_real]
    rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring

private lemma one_add_coe_mul_sum_qLog_of_lt_one {q : ℝ} (hq : q < 1) (x y : ℝ≥0∞) :
    1 + ((1 - q : ℝ) : EReal) * (qLog q x + qLog q y) =
      ((x ^ (1 - q) + y ^ (1 - q) : ℝ≥0∞) : EReal) - 1 := by
  have hr : 0 < 1 - q := sub_pos.mpr hq
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hr.le) (EReal.coe_ne_top _),
    qLog_of_ne_one hq.ne, qLog_of_ne_one hq.ne,
    EReal.mul_div_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_zero.mpr hr.ne'),
    EReal.mul_div_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_zero.mpr hr.ne')]
  exact one_add_sub_one_add_sub_one (x ^ (1 - q)) (y ^ (1 - q))

/-- Explicit Tsallis cutoff formula $x \otimes_q y = (x^{1 - q} + y^{1 - q} - 1)^{1 / (1 - q)}$
in $[0, \infty]$ (with truncated subtraction) for every $q < 1$ and $x, y \in [0, \infty]$. -/
theorem qProd_of_lt_one {q : ℝ} (hq : q < 1) (x y : ℝ≥0∞) :
    qProd q x y = (x ^ (1 - q) + y ^ (1 - q) - 1) ^ (1 - q)⁻¹ := by
  have h1 : 1 + ((1 - q : ℝ) : EReal) * (qLog q x + qLog q y) =
      ((x ^ (1 - q) + y ^ (1 - q) : ℝ≥0∞) : EReal) - 1 :=
    one_add_coe_mul_sum_qLog_of_lt_one hq x y
  have hto : (1 + ((1 - q : ℝ) : EReal) * (qLog q x + qLog q y)).toENNReal =
      x ^ (1 - q) + y ^ (1 - q) - 1 := by
    rw [h1, ← EReal.coe_ennreal_one, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg 1),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
  by_cases hmem : qLog q x + qLog q y ∈ Set.range (qLog q)
  · rw [qProd_of_mem hmem, qExp_of_ne_one hq.ne, hto]
  · rw [qProd_of_not_mem hmem]
    have hlt : 1 + ((1 - q : ℝ) : EReal) * (qLog q x + qLog q y) < 0 :=
      lt_of_not_ge ((mem_range_qLog_iff q (qLog q x + qLog q y)).not.mp hmem)
    have hzero : x ^ (1 - q) + y ^ (1 - q) - 1 = 0 := by
      rw [← hto, EReal.toENNReal_of_nonpos hlt.le]
    rw [hzero, ENNReal.zero_rpow_of_pos (inv_pos.mpr (sub_pos.mpr hq))]

/-- Conditional associativity of $\otimes_q$ for all $q \in \mathbb{R}$ when both intermediate
$\ln_q$-sums remain in $\mathrm{range}(\ln_q)$. -/
theorem qProd_assoc_of_mem_range {q : ℝ} {x y z : ℝ≥0∞}
    (hxy : qLog q x + qLog q y ∈ Set.range (qLog q))
    (hyz : qLog q y + qLog q z ∈ Set.range (qLog q)) :
    qProd q (qProd q x y) z = qProd q x (qProd q y z) := by
  by_cases hxyz : qLog q x + qLog q y + qLog q z ∈ Set.range (qLog q)
  · have hl : qLog q (qProd q x y) + qLog q z ∈ Set.range (qLog q) := by
      rwa [qLog_qProd hxy]
    have hr : qLog q x + qLog q (qProd q y z) ∈ Set.range (qLog q) := by
      rwa [qLog_qProd hyz, ← add_assoc]
    rw [qProd_of_mem hl, qProd_of_mem hr, qLog_qProd hxy, qLog_qProd hyz, add_assoc]
  · have hl : qLog q (qProd q x y) + qLog q z ∉ Set.range (qLog q) := by
      rwa [qLog_qProd hxy]
    have hr : qLog q x + qLog q (qProd q y z) ∉ Set.range (qLog q) := by
      rwa [qLog_qProd hyz, ← add_assoc]
    rw [qProd_of_not_mem hl, qProd_of_not_mem hr]

/-- Associativity of $\otimes_q$ on $[1, \infty]$ for every $q \le 1$. -/
theorem qProd_of_le_one_assoc {q : ℝ} (hq : q ≤ 1) {x y z : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    qProd q (qProd q x y) z = qProd q x (qProd q y z) := by
  rcases hq.lt_or_eq with hlt | rfl
  · have hmem : ∀ a b : ℝ≥0∞, 1 ≤ a → 1 ≤ b → qLog q a + qLog q b ∈ Set.range (qLog q) := by
      intro a b ha hb
      rw [mem_range_qLog_iff]
      have hsum : (0 : EReal) ≤ qLog q a + qLog q b :=
        add_nonneg (zero_le_qLog_iff.mpr ha) (zero_le_qLog_iff.mpr hb)
      exact le_trans zero_le_one (le_add_of_nonneg_right
        (EReal.mul_nonneg (EReal.coe_nonneg.mpr (sub_pos.mpr hlt).le) hsum))
    exact qProd_assoc_of_mem_range (hmem x y hx hy) (hmem y z hy hz)
  · simp [mul_assoc]

/-- Sharp cutoff witness showing that associativity of $\otimes_q$ can fail for $q = 0 < 1$ when
factors lie below $1$: $(1/4 \otimes_0 1/4) \otimes_0 2 = 1 \ne 1/2 =
1/4 \otimes_0 (1/4 \otimes_0 2)$. -/
theorem qProd_zero_cutoff_nonassoc :
    qProd 0 (qProd 0 (ENNReal.ofReal (1 / 4)) (ENNReal.ofReal (1 / 4))) 2 ≠
      qProd 0 (ENNReal.ofReal (1 / 4)) (qProd 0 (ENNReal.ofReal (1 / 4)) 2) := by
  have hq0 : ∀ a b : ℝ≥0∞, qProd 0 a b = a + b - 1 := fun a b ↦ by
    rw [qProd_of_lt_one zero_lt_one]
    simp
  have hlhs : qProd 0 (qProd 0 (ENNReal.ofReal (1 / 4)) (ENNReal.ofReal (1 / 4))) 2 = 1 := by
    rw [hq0, hq0, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one]
    norm_num
    rw [ENNReal.ofReal_of_nonpos (by norm_num), zero_add,
      show (2 : ℝ≥0∞) - 1 = 1 by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ zero_le_one]; norm_num]
  have hrhs : qProd 0 (ENNReal.ofReal (1 / 4)) (qProd 0 (ENNReal.ofReal (1 / 4)) 2) =
      ENNReal.ofReal (1 / 2) := by
    rw [hq0, hq0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_sub _ zero_le_one]
    norm_num
  rw [hlhs, hrhs, ← ENNReal.ofReal_one]
  intro heq
  have h := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by norm_num)] at h
  norm_num at h

end QCalculus

/-! ### 2. Tsallis nonadditivity and $q$-logarithmic representations -/

section TsallisQLog

variable {X Y : Type*}

private lemma mul_log_mul_eq_add (a b : ℝ) :
    (a * b) * Real.log (a * b) = (a * Real.log a) * b + a * (b * Real.log b) := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Real.log_mul ha hb]; ring

/-- **Tsallis nonadditivity (pseudo-additivity) for product distributions**: for every $q \in
\mathbb{R}$ and any two finite probability distributions $\mu$ on $X$ and $\nu$ on $Y$,
$H_q(\mu \otimes \nu) = H_q(\mu) + H_q(\nu) + (1 - q) H_q(\mu) H_q(\nu)$. -/
theorem tsallisEntropy_nonadditive [Fintype X] [Fintype Y] (q : ℝ)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tsallisEntropy q (fun p : X × Y ↦ μ p.1 * ν p.2) =
      tsallisEntropy q μ + tsallisEntropy q ν +
        (1 - q) * tsallisEntropy q μ * tsallisEntropy q ν := by
  by_cases hq : q = 1
  · subst hq
    simp only [tsallisEntropy_one, sub_self, zero_mul, add_zero, finiteShannonEntropy_def]
    rw [Fintype.sum_prod_type]
    simp_rw [mul_log_mul_eq_add, Finset.sum_add_distrib]
    have hs1 : ∑ x : X, ∑ y : Y, μ x * Real.log (μ x) * ν y = ∑ x : X, μ x * Real.log (μ x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, hν.sum_eq_one, mul_one]
    have hs2 : ∑ x : X, ∑ y : Y, μ x * (ν y * Real.log (ν y)) = ∑ y : Y, ν y * Real.log (ν y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    rw [hs1, hs2]; ring
  · rw [tsallisEntropy_of_ne_one hq, tsallisEntropy_of_ne_one hq, tsallisEntropy_of_ne_one hq,
      Fintype.sum_prod_type]
    have hprod : ∑ x : X, ∑ y : Y, (μ x * ν y) ^ q =
        (∑ x : X, (μ x) ^ q) * (∑ y : Y, (ν y) ^ q) := by
      have hmul : ∀ x y, (μ x * ν y) ^ q = (μ x) ^ q * (ν y) ^ q := fun x y ↦
        Real.mul_rpow (hμ.nonneg x) (hν.nonneg y)
      simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod]
    have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hne]; ring

private lemma qLog_ENNReal_ofReal_inv_toReal {q p : ℝ} (hq : q ≠ 1) (hp : 0 < p) :
    (qLog q (ENNReal.ofReal p)⁻¹).toReal = ((1 / p) ^ (1 - q) - 1) / (1 - q) := by
  rw [← ENNReal.ofReal_inv_of_pos hp, ← one_div,
    qLog_ofReal_of_pos hq (one_div_pos.mpr hp), EReal.toReal_coe]

private lemma rpow_one_sub_div_of_pos (q : ℝ) {p : ℝ} (hp : 0 < p) :
    p * ((1 / p) ^ (1 - q) - 1) / (1 - q) = (p ^ q - p) / (1 - q) := by
  have h1 : p * (1 / p) ^ (1 - q) = p ^ q := by
    rw [one_div, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]
    conv_lhs => lhs; rw [← Real.rpow_one p]
    rw [← Real.rpow_add hp]
    congr 1; ring
  rw [mul_sub, mul_one, h1]

/-- First $q$-logarithmic representation $H_q(\nu) = \sum_x \nu(x) \ln_q(1/\nu(x))$ under
$q > 0$ or full support $\forall x, \nu(x) > 0$. -/
theorem tsallisEntropy_eq_sum_qLog [Fintype X] {q : ℝ} {ν : X → ℝ}
    (hν : IsProbDist ν) (hq : 0 < q ∨ ∀ x, 0 < ν x) :
    tsallisEntropy q ν = ∑ x : X, ν x * (qLog q (ENNReal.ofReal (ν x))⁻¹).toReal := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [tsallisEntropy_one, finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · rw [qLog_one, ENNReal.log_inv, ENNReal.log_ofReal_of_pos hxpos, ← EReal.coe_neg,
        EReal.toReal_coe, mul_neg]
  · rw [tsallisEntropy_of_ne_one hq1]
    have hsum : (1 - ∑ x : X, (ν x) ^ q) / (q - 1) =
        ∑ x : X, ((ν x) ^ q - ν x) / (1 - q) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hν.sum_eq_one]
      have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      have hne' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
      field_simp [hne, hne']; ring
    rw [hsum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · have hq0 : q ≠ 0 := by
        rcases hq with hqp | hpos
        · exact hqp.ne'
        · exact absurd hx0.symm (hpos x).ne'
      simp [← hx0, Real.zero_rpow hq0]
    · rw [qLog_ENNReal_ofReal_inv_toReal hq1 hxpos, mul_div_assoc',
        rpow_one_sub_div_of_pos q hxpos]

/-- Second $q$-logarithmic representation $H_q(\nu) = -\sum_x \nu(x)^q \ln_q(\nu(x))$ under
$q > 0$ or full support $\forall x, \nu(x) > 0$. -/
theorem tsallisEntropy_eq_neg_sum_rpow_qLog [Fintype X] {q : ℝ} {ν : X → ℝ}
    (hν : IsProbDist ν) (hq : 0 < q ∨ ∀ x, 0 < ν x) :
    tsallisEntropy q ν = -∑ x : X, (ν x) ^ q * (qLog q (ENNReal.ofReal (ν x))).toReal := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [tsallisEntropy_one, finiteShannonEntropy_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · rw [Real.rpow_one, qLog_one, ENNReal.log_ofReal_of_pos hxpos, EReal.toReal_coe]
  · rw [tsallisEntropy_of_ne_one hq1]
    have hsum : (1 - ∑ x : X, (ν x) ^ q) / (q - 1) =
        -∑ x : X, ((ν x) - (ν x) ^ q) / (1 - q) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hν.sum_eq_one]
      have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      have hne' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
      field_simp [hne, hne']; ring
    rw [hsum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · have hq0 : q ≠ 0 := by
        rcases hq with hqp | hpos
        · exact hqp.ne'
        · exact absurd hx0.symm (hpos x).ne'
      simp [← hx0, Real.zero_rpow hq0]
    · rw [qLog_ofReal_of_pos hq1 hxpos, EReal.toReal_coe, mul_div_assoc', mul_sub, mul_one,
        ← Real.rpow_add hxpos, show q + (1 - q) = 1 by ring, Real.rpow_one]

/-- Dual-order $q$-logarithmic representation $H_q(\nu) = -\sum_x \nu(x) \ln_{2 - q}(\nu(x))$
under $q > 0$ or full support $\forall x, \nu(x) > 0$. -/
theorem tsallisEntropy_eq_neg_sum_mul_qLog_two_sub [Fintype X] {q : ℝ} {ν : X → ℝ}
    (hν : IsProbDist ν) (hq : 0 < q ∨ ∀ x, 0 < ν x) :
    tsallisEntropy q ν = -∑ x : X, ν x * (qLog (2 - q) (ENNReal.ofReal (ν x))).toReal := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [tsallisEntropy_one, finiteShannonEntropy_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · norm_num [qLog_one, ENNReal.log_ofReal_of_pos hxpos]
  · have h2q : 2 - q ≠ 1 := fun h ↦ hq1 (by linarith)
    rw [tsallisEntropy_of_ne_one hq1]
    have hsum : (1 - ∑ x : X, (ν x) ^ q) / (q - 1) =
        -∑ x : X, ((ν x) ^ q - ν x) / (q - 1) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hν.sum_eq_one]
      have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      field_simp [hne]; ring
    rw [hsum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · have hq0 : q ≠ 0 := by
        rcases hq with hqp | hpos
        · exact hqp.ne'
        · exact absurd hx0.symm (hpos x).ne'
      simp [← hx0, Real.zero_rpow hq0]
    · rw [qLog_ofReal_of_pos h2q hxpos, EReal.toReal_coe, show 1 - (2 - q) = q - 1 by ring,
        mul_div_assoc', mul_sub, mul_one]
      have hpow : ν x * (ν x) ^ (q - 1) = (ν x) ^ q := by
        conv_lhs => lhs; rw [← Real.rpow_one (ν x)]
        rw [← Real.rpow_add hxpos, show (1 : ℝ) + (q - 1) = q by ring]
      rw [hpow]

end TsallisQLog

/-! ### 3. Generalized $S_\delta$ and $S_{q,\delta}$ entropies and sharp uniform maximality -/

section DeltaAndQDelta

variable {X Y : Type*}

/-- Generalized Tsallis entropy $S_\delta(\nu) = \sum_{x \in X} \nu(x) (\log(1/\nu(x)))^\delta$
for $\delta \in \mathbb{R}$. -/
def tsallisDeltaEntropy [Fintype X] (δ : ℝ) (ν : X → ℝ) : ℝ :=
  ∑ x : X, ν x * (Real.log (1 / ν x)) ^ δ

/-- Definitional unfolding of `InformationTheory.tsallisDeltaEntropy`. -/
lemma tsallisDeltaEntropy_def [Fintype X] (δ : ℝ) (ν : X → ℝ) :
    tsallisDeltaEntropy δ ν = ∑ x : X, ν x * (Real.log (1 / ν x)) ^ δ := rfl

/-- Generalized two-parameter Tsallis entropy $S_{q,\delta}(\nu) = \sum_x \nu(x)
\bigl(\ln_q(1/\nu(x))\bigr)^\delta$, reducing to $S_\delta(\nu)$ at $q = 1$. -/
def tsallisQDeltaEntropy [Fintype X] (q δ : ℝ) (ν : X → ℝ) : ℝ :=
  if q = 1 then tsallisDeltaEntropy δ ν
  else ∑ x : X, ν x * (((1 / ν x) ^ (1 - q) - 1) / (1 - q)) ^ δ

/-- Definitional unfolding of `InformationTheory.tsallisQDeltaEntropy`. -/
lemma tsallisQDeltaEntropy_def [Fintype X] (q δ : ℝ) (ν : X → ℝ) :
    tsallisQDeltaEntropy q δ ν =
      if q = 1 then tsallisDeltaEntropy δ ν
      else ∑ x : X, ν x * (((1 / ν x) ^ (1 - q) - 1) / (1 - q)) ^ δ := rfl

/-- Zero weight yields zero `tsallisDeltaEntropy`. -/
@[simp, grind =] lemma tsallisDeltaEntropy_zero [Fintype X] (δ : ℝ) :
    tsallisDeltaEntropy δ (0 : X → ℝ) = 0 := by simp [tsallisDeltaEntropy_def]

/-- Dirac distribution has zero `tsallisDeltaEntropy` for every $\delta > 0$. -/
@[simp, grind =] lemma tsallisDeltaEntropy_pi_single [Fintype X] [DecidableEq X]
    {δ : ℝ} (hδ : 0 < δ) (x₀ : X) :
    tsallisDeltaEntropy δ (Pi.single x₀ (1 : ℝ)) = 0 := by
  rw [tsallisDeltaEntropy_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x = x₀
  · subst hx; simp [Real.zero_rpow hδ.ne']
  · simp [Pi.single_eq_of_ne hx]

/-- At $\delta = 1$, $S_1(\nu)$ equals the natural-base discrete Shannon entropy. -/
@[simp, grind =] lemma tsallisDeltaEntropy_one [Fintype X] (ν : X → ℝ) :
    tsallisDeltaEntropy 1 ν = finiteShannonEntropy ν := by
  simp only [tsallisDeltaEntropy_def, Real.rpow_one, one_div, Real.log_inv, mul_neg,
    Finset.sum_neg_distrib, finiteShannonEntropy_def]

/-- Equivalence invariance of `tsallisDeltaEntropy`. -/
theorem tsallisDeltaEntropy_comp_equiv [Fintype X] [Fintype Y] (δ : ℝ) (e : X ≃ Y)
    (ν : Y → ℝ) : tsallisDeltaEntropy δ (ν ∘ e) = tsallisDeltaEntropy δ ν := by
  rw [tsallisDeltaEntropy_def, tsallisDeltaEntropy_def]
  exact Equiv.sum_comp e (fun y ↦ ν y * (Real.log (1 / ν y)) ^ δ)

/-- Value of `tsallisDeltaEntropy` on the uniform distribution on a nonempty finite set. -/
theorem tsallisDeltaEntropy_uniform [Fintype X] [Nonempty X] (δ : ℝ) :
    tsallisDeltaEntropy δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      (Real.log (Fintype.card X)) ^ δ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [tsallisDeltaEntropy_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, one_div, inv_inv]

/-- Nonnegativity of `tsallisDeltaEntropy` for every $\delta \in \mathbb{R}$ on probability
distributions. -/
theorem tsallisDeltaEntropy_nonneg [Fintype X] (δ : ℝ) {ν : X → ℝ}
    (hν : IsProbDist ν) : 0 ≤ tsallisDeltaEntropy δ ν := by
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · refine mul_nonneg hxpos.le (Real.rpow_nonneg (Real.log_nonneg ?_) _)
    exact one_le_div hxpos |>.mpr (hν.le_one x)

/-- Continuity at $\delta = 1$ without requiring positivity: $S_\delta(\nu) \to H(\nu)$ as
$\delta \to 1$ for every $\nu : X \to \mathbb{R}$. -/
theorem tendsto_tsallisDeltaEntropy_one [Fintype X] (ν : X → ℝ) :
    Tendsto (fun δ : ℝ ↦ tsallisDeltaEntropy δ ν) (𝓝 1) (𝓝 (finiteShannonEntropy ν)) := by
  rw [← tsallisDeltaEntropy_one ν]
  simp only [tsallisDeltaEntropy_def]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_const_nhds.mul ?_
  exact tendsto_const_nhds.rpow tendsto_id (Or.inr zero_lt_one)

/-- `tsallisDeltaEntropy · ν` is continuous at $\delta = 1$ for every $\nu : X \to \mathbb{R}$. -/
theorem continuousAt_tsallisDeltaEntropy_one [Fintype X] (ν : X → ℝ) :
    ContinuousAt (fun δ : ℝ ↦ tsallisDeltaEntropy δ ν) 1 := by
  rw [ContinuousAt, tsallisDeltaEntropy_one]
  exact tendsto_tsallisDeltaEntropy_one ν

/-- Zero weight yields zero `tsallisQDeltaEntropy`. -/
@[simp, grind =] lemma tsallisQDeltaEntropy_zero [Fintype X] (q δ : ℝ) :
    tsallisQDeltaEntropy q δ (0 : X → ℝ) = 0 := by
  by_cases hq : q = 1 <;> simp [tsallisQDeltaEntropy_def, hq]

/-- Dirac distribution has zero `tsallisQDeltaEntropy` for every $\delta > 0$. -/
@[simp, grind =] lemma tsallisQDeltaEntropy_pi_single [Fintype X] [DecidableEq X]
    (q : ℝ) {δ : ℝ} (hδ : 0 < δ) (x₀ : X) :
    tsallisQDeltaEntropy q δ (Pi.single x₀ (1 : ℝ)) = 0 := by
  by_cases hq : q = 1
  · subst hq; simp [tsallisQDeltaEntropy_def, hδ]
  · rw [tsallisQDeltaEntropy_def]
    simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x = x₀
    · subst hx; simp [Real.zero_rpow hδ.ne']
    · simp [Pi.single_eq_of_ne hx]

/-- At $q = 1$, $S_{1,\delta}(\nu) = S_\delta(\nu)$. -/
@[simp, grind =] lemma tsallisQDeltaEntropy_one_left [Fintype X] (δ : ℝ) (ν : X → ℝ) :
    tsallisQDeltaEntropy 1 δ ν = tsallisDeltaEntropy δ ν := by simp [tsallisQDeltaEntropy_def]

/-- For $q \ne 1$, explicit sum formula for `tsallisQDeltaEntropy`. -/
lemma tsallisQDeltaEntropy_of_ne_one [Fintype X] {q : ℝ} (hq : q ≠ 1) (δ : ℝ) (ν : X → ℝ) :
    tsallisQDeltaEntropy q δ ν =
      ∑ x : X, ν x * (((1 / ν x) ^ (1 - q) - 1) / (1 - q)) ^ δ := by
  simp [tsallisQDeltaEntropy_def, hq]

/-- At $\delta = 1$ with $q > 0$, $S_{q,1}(\nu) = H_q(\nu)$ for every probability distribution. -/
theorem tsallisQDeltaEntropy_one_right_of_pos [Fintype X] {q : ℝ} (hq : 0 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) : tsallisQDeltaEntropy q 1 ν = tsallisEntropy q ν := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [tsallisQDeltaEntropy_of_ne_one hq1, tsallisEntropy_eq_sum_qLog hν (Or.inl hq)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · rw [Real.rpow_one, qLog_ENNReal_ofReal_inv_toReal hq1 hxpos]

/-- At $\delta = 1$, $S_{q,1}(\nu) = H_q(\nu)$ under $q > 0$ or full support
$\forall x, \nu(x) > 0$. -/
theorem tsallisQDeltaEntropy_one_right [Fintype X] {q : ℝ} {ν : X → ℝ} (hν : IsProbDist ν)
    (hq : 0 < q ∨ ∀ x, 0 < ν x) : tsallisQDeltaEntropy q 1 ν = tsallisEntropy q ν := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [tsallisQDeltaEntropy_of_ne_one hq1, tsallisEntropy_eq_sum_qLog hν hq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · rw [Real.rpow_one, qLog_ENNReal_ofReal_inv_toReal hq1 hxpos]

/-- At $(q, \delta) = (1, 1)$, $S_{1,1}(\nu) = H(\nu)$. -/
@[grind =] lemma tsallisQDeltaEntropy_one_one [Fintype X] (ν : X → ℝ) :
    tsallisQDeltaEntropy 1 1 ν = finiteShannonEntropy ν := by simp

/-- Equivalence invariance of `tsallisQDeltaEntropy`. -/
theorem tsallisQDeltaEntropy_comp_equiv [Fintype X] [Fintype Y] (q δ : ℝ) (e : X ≃ Y)
    (ν : Y → ℝ) : tsallisQDeltaEntropy q δ (ν ∘ e) = tsallisQDeltaEntropy q δ ν := by
  by_cases hq : q = 1
  · subst hq; simpa only [tsallisQDeltaEntropy_one_left] using tsallisDeltaEntropy_comp_equiv δ e ν
  · simp only [tsallisQDeltaEntropy_of_ne_one hq]
    exact Equiv.sum_comp e (fun y ↦ ν y * (((1 / ν y) ^ (1 - q) - 1) / (1 - q)) ^ δ)

/-- Uniform value of `tsallisQDeltaEntropy` for $q \ne 1$. -/
theorem tsallisQDeltaEntropy_uniform_of_ne_one [Fintype X] [Nonempty X] {q : ℝ} (hq : q ≠ 1)
    (δ : ℝ) :
    tsallisQDeltaEntropy q δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      (((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q)) ^ δ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [tsallisQDeltaEntropy_of_ne_one hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, one_div, inv_inv]

/-- Uniform value of `tsallisQDeltaEntropy` in unified $q$-logarithmic form for all
$q, \delta \in \mathbb{R}$. -/
theorem tsallisQDeltaEntropy_uniform [Fintype X] [Nonempty X] (q δ : ℝ) :
    tsallisQDeltaEntropy q δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      ((qLog q (Fintype.card X : ℝ≥0∞)).toReal) ^ δ := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hq : q = 1
  · subst hq
    rw [tsallisQDeltaEntropy_one_left, tsallisDeltaEntropy_uniform, qLog_one,
      ← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos hcard, EReal.toReal_coe]
  · rw [tsallisQDeltaEntropy_uniform_of_ne_one hq, ← ENNReal.ofReal_natCast,
      qLog_ofReal_of_pos hq hcard, EReal.toReal_coe]

private lemma qLog_inv_nonneg_of_pos_le_one {q p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : q ≠ 1) :
    0 ≤ ((1 / p) ^ (1 - q) - 1) / (1 - q) := by
  have hge : 1 ≤ 1 / p := one_le_div hp0 |>.mpr hp1
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hge (sub_pos.mpr hlt).le))
      (sub_pos.mpr hlt).le
  · refine div_nonneg_of_nonpos (sub_nonpos.mpr ?_) (sub_neg.mpr hgt).le
    exact Real.rpow_le_one_of_one_le_of_nonpos hge (sub_neg.mpr hgt).le

/-- Nonnegativity of `tsallisQDeltaEntropy` for every $q, \delta \in \mathbb{R}$ on probability
distributions. -/
theorem tsallisQDeltaEntropy_nonneg [Fintype X] (q δ : ℝ)
    {ν : X → ℝ} (hν : IsProbDist ν) : 0 ≤ tsallisQDeltaEntropy q δ ν := by
  by_cases hq : q = 1
  · subst hq; rw [tsallisQDeltaEntropy_one_left]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · exact mul_nonneg hxpos.le (Real.rpow_nonneg (Real.log_nonneg (one_le_div hxpos |>.mpr
        (hν.le_one x))) _)
  · rw [tsallisQDeltaEntropy_of_ne_one hq]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · exact mul_nonneg hxpos.le
        (Real.rpow_nonneg (qLog_inv_nonneg_of_pos_le_one hxpos (hν.le_one x) hq) _)

/-- Shannon limit $S_{q,\delta}(\nu) \to S_\delta(\nu)$ as $q \to 1$ for every probability
distribution $\nu$ and $\delta > 0$. -/
theorem tendsto_tsallisQDeltaEntropy_one_left [Fintype X] {δ : ℝ} (hδ : 0 < δ)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun q : ℝ ↦ tsallisQDeltaEntropy q δ ν) (𝓝 1) (𝓝 (tsallisDeltaEntropy δ ν)) := by
  have hwithin : ContinuousWithinAt (fun q : ℝ ↦ tsallisQDeltaEntropy q δ ν) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, tsallisQDeltaEntropy_one_left]
    have heq : (fun q : ℝ ↦ tsallisQDeltaEntropy q δ ν) =ᶠ[𝓝[≠] 1]
        fun q : ℝ ↦ ∑ x : X, ν x * (((1 / ν x) ^ (1 - q) - 1) / (1 - q)) ^ δ := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact tsallisQDeltaEntropy_of_ne_one hq δ ν
    refine Filter.Tendsto.congr' heq.symm ?_
    rw [tsallisDeltaEntropy_def]
    refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp only [← hx0, zero_mul]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.mul ?_
      have ha : 0 < 1 / ν x := one_div_pos.mpr hxpos
      have hderiv : HasDerivAt (fun t : ℝ ↦ (1 / ν x) ^ t) (Real.log (1 / ν x)) 0 := by
        simpa [Real.rpow_zero] using (Real.hasStrictDerivAt_const_rpow ha 0).hasDerivAt
      have hslope : Tendsto (fun h : ℝ ↦ ((1 / ν x) ^ h - 1) / h) (𝓝[≠] 0)
          (𝓝 (Real.log (1 / ν x))) := by
        simpa [Real.rpow_zero, div_eq_inv_mul] using hderiv.tendsto_slope_zero
      have hsub : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[≠] 1) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : Continuous (fun q : ℝ ↦ 1 - q) := continuous_const.sub continuous_id
          simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
        · filter_upwards [self_mem_nhdsWithin] with q hq; exact sub_ne_zero.mpr (Ne.symm hq)
      exact (hslope.comp hsub).rpow_const (Or.inr hδ.le)
  simpa [ContinuousAt, tsallisQDeltaEntropy_one_left] using
    continuousWithinAt_compl_self.mp hwithin

/-- `tsallisQDeltaEntropy · δ ν` is continuous at $q = 1$ for every probability distribution
$\nu$ and $\delta > 0$. -/
theorem continuousAt_tsallisQDeltaEntropy_one_left [Fintype X] {δ : ℝ} (hδ : 0 < δ)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    ContinuousAt (fun q : ℝ ↦ tsallisQDeltaEntropy q δ ν) 1 := by
  rw [ContinuousAt, tsallisQDeltaEntropy_one_left]
  exact tendsto_tsallisQDeltaEntropy_one_left hδ hν

/-- Jensen bound $S_\delta(\nu) \le H(\nu)^\delta$ for $0 \le \delta \le 1$. -/
theorem tsallisDeltaEntropy_le_rpow_finiteShannonEntropy [Fintype X] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisDeltaEntropy δ ν ≤ (finiteShannonEntropy ν) ^ δ := by
  let p : X → ℝ := fun x ↦ if 0 < ν x then Real.log (1 / ν x) else 0
  have hp_mem : ∀ x ∈ (Finset.univ : Finset X), p x ∈ Set.Ici (0 : ℝ) := fun x _ ↦ by
    dsimp only [p]
    split_ifs with hx
    · exact Real.log_nonneg (one_le_div hx |>.mpr (hν.le_one x))
    · exact le_rfl
  have hsum1 : ∑ x : X, ν x * p x = finiteShannonEntropy ν := by
    rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [p, ← hx0]
    · simp [p, hxpos, one_div, Real.log_inv]
  have hsumδ : ∑ x : X, ν x * (p x) ^ δ = tsallisDeltaEntropy δ ν := by
    rw [tsallisDeltaEntropy_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [p, ← hx0]
    · simp [p, hxpos]
  have hj := (Real.concaveOn_rpow hδ0 hδ1).le_map_sum
    (t := Finset.univ) (w := ν) (p := p) (fun x _ ↦ hν.nonneg x) hν.sum_eq_one hp_mem
  simpa only [smul_eq_mul, hsum1, hsumδ] using hj

/-- Uniform maximality of $S_\delta$ for $0 < \delta \le 1$:
$S_\delta(\nu) \le S_\delta(u_X)$. -/
theorem tsallisDeltaEntropy_le_uniform [Fintype X] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisDeltaEntropy δ ν ≤ tsallisDeltaEntropy δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have _ : Nonempty X := hν.nonempty
  rw [tsallisDeltaEntropy_uniform]
  exact (tsallisDeltaEntropy_le_rpow_finiteShannonEntropy hδ0.le hδ1 hν).trans
    (Real.rpow_le_rpow (finiteShannonEntropy_nonneg hν)
      (finiteShannonEntropy_le_log_card hν) hδ0.le)

/-- Uniform maximality of $S_\delta$ in closed form $S_\delta(\nu) \le (\log |X|)^\delta$ for
$0 < \delta \le 1$. -/
theorem tsallisDeltaEntropy_le_log_rpow [Fintype X] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisDeltaEntropy δ ν ≤ (Real.log (Fintype.card X)) ^ δ := by
  have _ : Nonempty X := hν.nonempty
  simpa only [tsallisDeltaEntropy_uniform] using tsallisDeltaEntropy_le_uniform hδ0 hδ1 hν

/-- Uniform rigidity for $S_\delta$ across the entire regime $0 < \delta \le 1$: equality holds
if and only if $\nu$ is uniform. -/
theorem tsallisDeltaEntropy_eq_uniform_iff [Fintype X] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisDeltaEntropy δ ν = tsallisDeltaEntropy δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  rw [tsallisDeltaEntropy_uniform]
  constructor
  · intro heq
    have h1 := tsallisDeltaEntropy_le_rpow_finiteShannonEntropy hδ0.le hδ1 hν
    have h2 : (finiteShannonEntropy ν) ^ δ ≤ (Real.log (Fintype.card X)) ^ δ :=
      Real.rpow_le_rpow (finiteShannonEntropy_nonneg hν)
        (finiteShannonEntropy_le_log_card hν) hδ0.le
    have hpow_eq : (finiteShannonEntropy ν) ^ δ = (Real.log (Fintype.card X)) ^ δ :=
      le_antisymm h2 (heq ▸ h1)
    have hsh_eq : finiteShannonEntropy ν = Real.log (Fintype.card X) := by
      by_contra hne
      have hlt : finiteShannonEntropy ν < Real.log (Fintype.card X) :=
        lt_of_le_of_ne (finiteShannonEntropy_le_log_card hν) hne
      exact (Real.rpow_lt_rpow (finiteShannonEntropy_nonneg hν) hlt hδ0).ne hpow_eq
    exact (finiteShannonEntropy_eq_log_card_iff hν).mp hsh_eq
  · intro hunif
    rw [show ν = (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) from funext hunif,
      tsallisDeltaEntropy_uniform]

/-- Closed-form uniform rigidity $S_\delta(\nu) = (\log |X|)^\delta \iff \nu = u_X$ for
$0 < \delta \le 1$. -/
theorem tsallisDeltaEntropy_eq_log_rpow_iff [Fintype X] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisDeltaEntropy δ ν = (Real.log (Fintype.card X)) ^ δ ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  simpa only [tsallisDeltaEntropy_uniform] using tsallisDeltaEntropy_eq_uniform_iff hδ0 hδ1 hν

/-- Jensen bound $S_{q,\delta}(\nu) \le H_q(\nu)^\delta$ for $q > 0$ and $0 \le \delta \le 1$. -/
theorem tsallisQDeltaEntropy_le_rpow_tsallisEntropy [Fintype X] {q δ : ℝ} (hq : 0 < q)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisQDeltaEntropy q δ ν ≤ (tsallisEntropy q ν) ^ δ := by
  by_cases hq1 : q = 1
  · subst hq1
    simpa only [tsallisQDeltaEntropy_one_left, tsallisEntropy_one] using
      tsallisDeltaEntropy_le_rpow_finiteShannonEntropy hδ0 hδ1 hν
  · let p : X → ℝ := fun x ↦ if 0 < ν x then ((1 / ν x) ^ (1 - q) - 1) / (1 - q) else 0
    have hp_mem : ∀ x ∈ (Finset.univ : Finset X), p x ∈ Set.Ici (0 : ℝ) := fun x _ ↦ by
      dsimp only [p]
      split_ifs with hx
      · exact qLog_inv_nonneg_of_pos_le_one hx (hν.le_one x) hq1
      · exact le_rfl
    have hsum1 : ∑ x : X, ν x * p x = tsallisEntropy q ν := by
      rw [← tsallisQDeltaEntropy_one_right_of_pos hq hν, tsallisQDeltaEntropy_of_ne_one hq1]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
      · simp [p, ← hx0]
      · simp [p, hxpos]
    have hsumδ : ∑ x : X, ν x * (p x) ^ δ = tsallisQDeltaEntropy q δ ν := by
      rw [tsallisQDeltaEntropy_of_ne_one hq1]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
      · simp [p, ← hx0]
      · simp [p, hxpos]
    have hj := (Real.concaveOn_rpow hδ0 hδ1).le_map_sum
      (t := Finset.univ) (w := ν) (p := p) (fun x _ ↦ hν.nonneg x) hν.sum_eq_one hp_mem
    simpa only [smul_eq_mul, hsum1, hsumδ] using hj

private lemma card_support_pos_sub_one_le [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    let supp := Finset.univ.filter (fun x : X ↦ 0 < ν x)
    (supp.card : ℝ) - 1 ≤ (Fintype.card X : ℝ) - 1 ∧
      0 ≤ (supp.card : ℝ) - 1 := by
  intro supp
  have hle : supp.card ≤ Fintype.card X := Finset.card_le_univ supp
  have hne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ x : X, ν x = 0 := fun x ↦ by
      have hx : x ∉ supp := hemp ▸ Finset.notMem_empty x
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact le_antisymm hx (hν.nonneg x)
    have hsum : ∑ x : X, ν x = 0 := Finset.sum_eq_zero fun x _ ↦ hall x
    linarith [hν.sum_eq_one]
  exact ⟨sub_le_sub_right (by exact_mod_cast hle) 1,
    sub_nonneg.mpr (by exact_mod_cast hne.card_pos)⟩

private lemma sum_inv_sub_one_eq_card_supp_sub_one [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    let supp := Finset.univ.filter (fun x : X ↦ 0 < ν x)
    ∑ x : X, ν x * (if 0 < ν x then 1 / ν x - 1 else 0) = (supp.card : ℝ) - 1 := by
  intro supp
  have hterm : ∑ x : X, ν x * (if 0 < ν x then 1 / ν x - 1 else 0) = ∑ x ∈ supp, (1 - ν x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < ν x)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < ν x),
        ν x * (if 0 < ν x then 1 / ν x - 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        simp [le_antisymm hx (hν.nonneg x)]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [hx, ↓reduceIte, mul_sub, one_div, mul_inv_cancel₀ hx.ne', mul_one]
  have hsupp_sum : ∑ x ∈ supp, ν x = 1 := by
    rw [← hν.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < ν x)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < ν x), ν x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact le_antisymm hx (hν.nonneg x)
    rw [hzero, add_zero]
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsupp_sum]

private lemma sum_inv_sub_one_rpow_eq_tsallisQDelta [Fintype X] (δ : ℝ) {ν : X → ℝ}
    (hν : IsProbDist ν) :
    ∑ x : X, ν x * (if 0 < ν x then 1 / ν x - 1 else 0) ^ δ = tsallisQDeltaEntropy 0 δ ν := by
  rw [tsallisQDeltaEntropy_of_ne_one zero_ne_one]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · simp [hxpos]

/-- Uniform maximality of $S_{q,\delta}$ across all $q \ge 0$ and $0 < \delta \le 1$:
$S_{q,\delta}(\nu) \le S_{q,\delta}(u_X)$. -/
theorem tsallisQDeltaEntropy_le_uniform [Fintype X] {q δ : ℝ} (hq : 0 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisQDeltaEntropy q δ ν ≤ tsallisQDeltaEntropy q δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have _ : Nonempty X := hν.nonempty
  rcases hq.eq_or_lt with rfl | hqpos
  · rw [tsallisQDeltaEntropy_uniform_of_ne_one zero_ne_one]
    simp only [sub_zero, Real.rpow_one, div_one]
    let p : X → ℝ := fun x ↦ if 0 < ν x then 1 / ν x - 1 else 0
    have hp_mem : ∀ x ∈ (Finset.univ : Finset X), p x ∈ Set.Ici (0 : ℝ) := fun x _ ↦ by
      dsimp only [p]
      split_ifs with hx
      · exact sub_nonneg.mpr (one_le_div hx |>.mpr (hν.le_one x))
      · exact le_rfl
    have hj := (Real.concaveOn_rpow hδ0.le hδ1).le_map_sum
      (t := Finset.univ) (w := ν) (p := p) (fun x _ ↦ hν.nonneg x) hν.sum_eq_one hp_mem
    dsimp only [p] at hj
    simp only [smul_eq_mul] at hj
    rw [sum_inv_sub_one_eq_card_supp_sub_one hν,
      sum_inv_sub_one_rpow_eq_tsallisQDelta δ hν] at hj
    obtain ⟨hsupp_le, hsupp_nonneg⟩ := card_support_pos_sub_one_le hν
    exact hj.trans (Real.rpow_le_rpow hsupp_nonneg hsupp_le hδ0.le)
  · rcases lt_trichotomy q 1 with hlt | rfl | hgt
    · rw [tsallisQDeltaEntropy_uniform_of_ne_one hlt.ne]
      exact (tsallisQDeltaEntropy_le_rpow_tsallisEntropy hqpos hδ0.le hδ1 hν).trans
        (Real.rpow_le_rpow (tsallisEntropy_nonneg hqpos hν)
          (tsallisEntropy_le_uniform_of_lt_one hqpos hlt hν) hδ0.le)
    · simpa only [tsallisQDeltaEntropy_one_left] using tsallisDeltaEntropy_le_uniform hδ0 hδ1 hν
    · rw [tsallisQDeltaEntropy_uniform_of_ne_one hgt.ne']
      have hcard_le : tsallisEntropy q ν ≤ ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) := by
        have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have hne' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hgt.ne')
        refine (tsallisEntropy_le_uniform_of_one_lt hgt hν).trans_eq ?_
        field_simp [hne, hne']; ring
      exact (tsallisQDeltaEntropy_le_rpow_tsallisEntropy hqpos hδ0.le hδ1 hν).trans
        (Real.rpow_le_rpow (tsallisEntropy_nonneg hqpos hν) hcard_le hδ0.le)

/-- Sharp uniform rigidity for $S_{q,\delta}$ on $(q, \delta) \in ([0, \infty) \times (0, 1])
\setminus \{(0, 1)\}$: equality $S_{q,\delta}(\nu) = S_{q,\delta}(u_X)$ holds if and only if
$\nu$ is uniform. -/
theorem tsallisQDeltaEntropy_eq_uniform_iff [Fintype X] {q δ : ℝ} (hq : 0 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hqδ : 0 < q ∨ δ < 1) {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisQDeltaEntropy q δ ν = tsallisQDeltaEntropy q δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  constructor
  · intro heq
    rcases hq.eq_or_lt with rfl | hqpos
    · have hδlt : δ < 1 := hqδ.resolve_left (lt_irrefl 0)
      rw [tsallisQDeltaEntropy_uniform_of_ne_one zero_ne_one] at heq
      simp only [sub_zero, Real.rpow_one, div_one] at heq
      let p : X → ℝ := fun x ↦ if 0 < ν x then 1 / ν x - 1 else 0
      have hp_mem : ∀ x ∈ (Finset.univ : Finset X), p x ∈ Set.Ici (0 : ℝ) := fun x _ ↦ by
        dsimp only [p]
        split_ifs with hx
        · exact sub_nonneg.mpr (one_le_div hx |>.mpr (hν.le_one x))
        · exact le_rfl
      let supp := Finset.univ.filter (fun x : X ↦ 0 < ν x)
      have hsum1 : ∑ x : X, ν x * p x = (supp.card : ℝ) - 1 :=
        sum_inv_sub_one_eq_card_supp_sub_one hν
      have hsumδ : ∑ x : X, ν x * (p x) ^ δ = tsallisQDeltaEntropy 0 δ ν :=
        sum_inv_sub_one_rpow_eq_tsallisQDelta δ hν
      have hj := (Real.concaveOn_rpow hδ0.le hδ1).le_map_sum
        (t := Finset.univ) (w := ν) (p := p) (fun x _ ↦ hν.nonneg x) hν.sum_eq_one hp_mem
      simp only [smul_eq_mul, hsum1, hsumδ] at hj
      obtain ⟨hsupp_le, hsupp_nonneg⟩ := card_support_pos_sub_one_le hν
      have hpow_le : ((supp.card : ℝ) - 1) ^ δ ≤ ((Fintype.card X : ℝ) - 1) ^ δ :=
        Real.rpow_le_rpow hsupp_nonneg hsupp_le hδ0.le
      have hpow_eq : ((supp.card : ℝ) - 1) ^ δ = ((Fintype.card X : ℝ) - 1) ^ δ :=
        le_antisymm hpow_le (heq ▸ hj)
      have hsupp_eq : (supp.card : ℝ) - 1 = (Fintype.card X : ℝ) - 1 := by
        by_contra hne
        exact (Real.rpow_lt_rpow hsupp_nonneg (lt_of_le_of_ne hsupp_le hne) hδ0).ne hpow_eq
      have hcard_eq : supp.card = (Finset.univ : Finset X).card := by
        have h1 : (supp.card : ℝ) = (Fintype.card X : ℝ) := by linarith
        simpa [Finset.card_univ] using (by exact_mod_cast h1 : supp.card = Fintype.card X)
      have hsupp_univ : supp = Finset.univ := Finset.eq_univ_of_card supp hcard_eq
      have hpos : ∀ x : X, 0 < ν x := fun x ↦ by
        have hx : x ∈ supp := hsupp_univ.symm ▸ Finset.mem_univ x
        exact (Finset.mem_filter.mp hx).2
      have hjen_eq : (∑ x : X, ν x • p x) ^ δ = ∑ x : X, ν x • (p x) ^ δ := by
        simp only [smul_eq_mul, hsum1, hsumδ, heq, hsupp_eq]
      have hconst := ((Real.strictConcaveOn_rpow hδ0 hδlt).map_sum_eq_iff
        (t := Finset.univ) (w := ν) (p := p) (fun x _ ↦ hpos x) hν.sum_eq_one hp_mem).mp hjen_eq
      intro x
      have hx_eq := hconst x (Finset.mem_univ x)
      simp only [smul_eq_mul, hsum1, hsupp_eq] at hx_eq
      dsimp only [p] at hx_eq
      simp only [hpos x, ↓reduceIte, one_div] at hx_eq
      have hinv : (ν x)⁻¹ = (Fintype.card X : ℝ) := by linarith
      rw [← inv_inv (ν x), hinv]
    · rcases lt_trichotomy q 1 with hlt | rfl | hgt
      · rw [tsallisQDeltaEntropy_uniform_of_ne_one hlt.ne] at heq
        have h1 := tsallisQDeltaEntropy_le_rpow_tsallisEntropy hqpos hδ0.le hδ1 hν
        have h2 : (tsallisEntropy q ν) ^ δ ≤
            (((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q)) ^ δ :=
          Real.rpow_le_rpow (tsallisEntropy_nonneg hqpos hν)
            (tsallisEntropy_le_uniform_of_lt_one hqpos hlt hν) hδ0.le
        have hpow_eq : (tsallisEntropy q ν) ^ δ =
            (((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q)) ^ δ :=
          le_antisymm h2 (heq ▸ h1)
        have hts_eq : tsallisEntropy q ν = ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) := by
          by_contra hne
          have hlt' := lt_of_le_of_ne (tsallisEntropy_le_uniform_of_lt_one hqpos hlt hν) hne
          exact (Real.rpow_lt_rpow (tsallisEntropy_nonneg hqpos hν) hlt' hδ0).ne hpow_eq
        exact (tsallisEntropy_eq_uniform_of_lt_one_iff hqpos hlt hν).mp hts_eq
      · rw [tsallisQDeltaEntropy_one_left] at heq
        exact (tsallisDeltaEntropy_eq_uniform_iff hδ0 hδ1 hν).mp (by simpa using heq)
      · rw [tsallisQDeltaEntropy_uniform_of_ne_one hgt.ne'] at heq
        have h1 := tsallisQDeltaEntropy_le_rpow_tsallisEntropy hqpos hδ0.le hδ1 hν
        have hcard_le : tsallisEntropy q ν ≤ ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) := by
          refine (tsallisEntropy_le_uniform_of_one_lt hgt hν).trans_eq ?_
          have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
          have hne' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hgt.ne')
          field_simp [hne, hne']; ring
        have h2 : (tsallisEntropy q ν) ^ δ ≤
            (((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q)) ^ δ :=
          Real.rpow_le_rpow (tsallisEntropy_nonneg hqpos hν) hcard_le hδ0.le
        have hpow_eq : (tsallisEntropy q ν) ^ δ =
            (((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q)) ^ δ :=
          le_antisymm h2 (heq ▸ h1)
        have hts_eq : tsallisEntropy q ν = (1 - (Fintype.card X : ℝ) ^ (1 - q)) / (q - 1) := by
          have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
          have hne' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hgt.ne')
          rw [show (1 - (Fintype.card X : ℝ) ^ (1 - q)) / (q - 1) =
              ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) by
            field_simp [hne, hne']; ring]
          by_contra hne2
          exact (Real.rpow_lt_rpow (tsallisEntropy_nonneg hqpos hν)
            (lt_of_le_of_ne hcard_le hne2) hδ0).ne hpow_eq
        exact (tsallisEntropy_eq_uniform_of_one_lt_iff hgt hν).mp hts_eq
  · intro hunif
    rw [show ν = (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) from funext hunif]

/-- Exact characterization of the boundary case $(q, \delta) = (0, 1)$: $S_{0,1}(\nu) =
|\mathrm{supp}(\nu)| - 1$, so $S_{0,1}(\nu) = S_{0,1}(u_X)$ if and only if $\nu$ has full
support ($\forall x, 0 < \nu(x)$). -/
theorem tsallisQDeltaEntropy_zero_one_eq_uniform_iff [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisQDeltaEntropy 0 1 ν = tsallisQDeltaEntropy 0 1 (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, 0 < ν x := by
  have _ : Nonempty X := hν.nonempty
  rw [tsallisQDeltaEntropy_uniform_of_ne_one zero_ne_one,
    ← sum_inv_sub_one_rpow_eq_tsallisQDelta 1 hν]
  simp only [Real.rpow_one, sub_zero, div_one, sum_inv_sub_one_eq_card_supp_sub_one hν]
  let supp := Finset.univ.filter (fun x : X ↦ 0 < ν x)
  constructor
  · intro heq x
    have hcard : supp.card = (Finset.univ : Finset X).card := by
      have h1 : (supp.card : ℝ) = (Fintype.card X : ℝ) := by linarith
      simpa [Finset.card_univ] using (by exact_mod_cast h1 : supp.card = Fintype.card X)
    have hsupp_univ : supp = Finset.univ := Finset.eq_univ_of_card supp hcard
    have hx : x ∈ supp := hsupp_univ.symm ▸ Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  · intro hpos
    have hsupp : supp = Finset.univ := Finset.filter_true_of_mem fun x _ ↦ hpos x
    simp [supp, hsupp, Finset.card_univ]

/-! #### Concrete `Fin 2` witnesses and failure of concavity/maximality beyond $\delta = 1$ -/

/-- For $\delta = 1/2 \in (0, 1]$, `![1 / 4, 3 / 4]` has strictly smaller $S_{1/2}$ than uniform. -/
theorem tsallisDeltaEntropy_half_nonuniform_fin_two_lt :
    tsallisDeltaEntropy (1 / 2) ![(1 / 4 : ℝ), 3 / 4] <
      tsallisDeltaEntropy (1 / 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hν : IsProbDist ![(1 / 4 : ℝ), 3 / 4] :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif]
  refine lt_of_le_of_ne (tsallisDeltaEntropy_le_uniform (by norm_num) (by norm_num) hν) ?_
  intro heq
  have h := (tsallisDeltaEntropy_eq_uniform_iff (by norm_num) (by norm_num) hν).mp heq 0
  norm_num at h

/-- Exact `Fin 2` counterexample at $\delta = 2 > 1$: `![1 / 4, 3 / 4]` strictly exceeds uniform
$S_2$ ($(\log 2)^2$). -/
theorem tsallisDeltaEntropy_two_nonuniform_fin_two_gt :
    tsallisDeltaEntropy 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) <
      tsallisDeltaEntropy 2 ![(1 / 4 : ℝ), 3 / 4] := by
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif, tsallisDeltaEntropy_uniform, Fintype.card_fin, Nat.cast_two, tsallisDeltaEntropy_def,
    Fin.sum_univ_two]
  norm_num
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h1 : (1 / 4 : ℝ) * (Real.log 4) ^ 2 = (Real.log 2) ^ 2 := by
    rw [h4]; ring
  have hpos : 0 < (3 / 4 : ℝ) * (Real.log (4 / 3)) ^ 2 :=
    mul_pos (by norm_num) (pow_pos (Real.log_pos (by norm_num)) 2)
  linarith

/-- For every $\delta \ge 2$, `![1 / 4, 3 / 4]` on `Fin 2` strictly exceeds the uniform $S_\delta$
entropy $(\log 2)^\delta$. -/
theorem tsallisDeltaEntropy_nonuniform_fin_two_gt_of_two_le {δ : ℝ} (hδ : 2 ≤ δ) :
    tsallisDeltaEntropy δ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) <
      tsallisDeltaEntropy δ ![(1 / 4 : ℝ), 3 / 4] := by
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif, tsallisDeltaEntropy_uniform, Fintype.card_fin, Nat.cast_two, tsallisDeltaEntropy_def,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div, inv_inv]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm1 : (Real.log 2) ^ δ ≤ (1 / 4 : ℝ) * (Real.log 4) ^ δ := by
    rw [h4, Real.mul_rpow (by norm_num) hlog2, ← mul_assoc]
    have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ δ := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ
    have hcoef : 1 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ δ := by linarith
    exact le_mul_of_one_le_left (Real.rpow_nonneg hlog2 δ) hcoef
  have hterm2 : 0 < (3 / 4 : ℝ) * (Real.log ((3 / 4 : ℝ)⁻¹)) ^ δ := by
    rw [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _)
  linarith

/-- Existence of a `Fin 2` probability distribution strictly exceeding uniform $S_\delta$ for every
$\delta \ge 2$. -/
theorem exists_tsallisDeltaEntropy_gt_uniform_fin_two {δ : ℝ} (hδ : 2 ≤ δ) :
    ∃ ν : Fin 2 → ℝ, IsProbDist ν ∧
      tsallisDeltaEntropy δ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) < tsallisDeltaEntropy δ ν := by
  refine ⟨![(1 / 4 : ℝ), 3 / 4], isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩, tsallisDeltaEntropy_nonuniform_fin_two_gt_of_two_le hδ⟩

/-- For every $\delta > 1$, the single-letter kernel $p \mapsto p (\log(1/p))^\delta$ fails
concavity on $[0, 1]$, showing that $\delta = 1$ is the exact concavity boundary. -/
theorem not_concaveOn_tsallisDeltaTerm_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun p : ℝ ↦ p * (Real.log (1 / p)) ^ δ) := by
  intro hconc
  let g : ℝ → ℝ := fun p ↦ p * (Real.log (1 / p)) ^ δ
  have hr_lim : Tendsto (fun u : ℝ ↦ ((1 - u / 2) / (1 - u)) * (1 / (2 - u)) ^ δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (((1 - 0 / 2) / (1 - 0)) * (1 / (2 - 0)) ^ δ)) := by
    refine ((continuousAt_const.sub (continuousAt_id.div_const 2)).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)).continuousWithinAt.mul ?_
    refine ContinuousWithinAt.rpow_const ?_ (Or.inl (by norm_num))
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (by norm_num)).continuousWithinAt
  have hlim_lt : ((1 - (0 : ℝ) / 2) / (1 - 0)) * (1 / (2 - 0)) ^ δ < 1 / 2 := by
    norm_num
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hδ
  have hev : ∀ᶠ u : ℝ in 𝓝[>] 0,
      u ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        ((1 - u / 2) / (1 - u)) * (1 / (2 - u)) ^ δ < 1 / 2 :=
    Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      (hr_lim (Iio_mem_nhds hlim_lt))
  obtain ⟨u, ⟨hu0, hu12⟩, hratio⟩ := hev.exists
  have hp_mem : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hineq := hconc.2 hp_mem h1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change (1 / 2 : ℝ) * g (1 - u) + (1 / 2 : ℝ) * g 1 ≤ g ((1 / 2 : ℝ) * (1 - u) + (1 / 2 : ℝ) * 1)
    at hineq
  have hg1 : g 1 = 0 := by simp [g, Real.zero_rpow (by linarith : δ ≠ 0)]
  have hmid : (1 / 2 : ℝ) * (1 - u) + (1 / 2 : ℝ) * 1 = 1 - u / 2 := by ring
  rw [hg1, mul_zero, add_zero, hmid] at hineq
  have hlog_lb : u ≤ Real.log (1 / (1 - u)) := by
    have hpos : 0 < 1 - u := by linarith
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [one_div, Real.log_inv]
    linarith
  have hlog_ub : Real.log (1 / (1 - u / 2)) ≤ u / (2 - u) := by
    have hpos : 0 < 1 / (1 - u / 2) := one_div_pos.mpr (by linarith)
    have hle := Real.log_le_sub_one_of_pos hpos
    have hid : 1 / (1 - u / 2) - 1 = u / (2 - u) := by
      have h1 : 1 - u / 2 ≠ 0 := by linarith
      have h2 : 2 - u ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    linarith
  have hg_lb : (1 / 2 : ℝ) * (1 - u) * u ^ δ ≤ (1 / 2 : ℝ) * g (1 - u) := by
    rw [show (1 / 2 : ℝ) * (1 - u) * u ^ δ = (1 / 2 : ℝ) * ((1 - u) * u ^ δ) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hlog_lb (by linarith)) (by linarith)
  have hg_ub : g (1 - u / 2) ≤ (1 - u / 2) * (u / (2 - u)) ^ δ := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow (Real.log_nonneg (one_le_div (by linarith) |>.mpr (by linarith)))
      hlog_ub (by linarith)
  have hchain : (1 / 2 : ℝ) * (1 - u) * u ^ δ ≤ (1 - u / 2) * (u / (2 - u)) ^ δ :=
    (hg_lb.trans hineq).trans hg_ub
  have hdiv : u / (2 - u) = u * (1 / (2 - u)) := by ring
  rw [hdiv, Real.mul_rpow hu0.le (one_div_nonneg.mpr (by linarith))] at hchain
  have huδ : 0 < u ^ δ := Real.rpow_pos_of_pos hu0 δ
  have h1u : 0 < 1 - u := by linarith
  have h1 : (1 / 2 : ℝ) * (1 - u) * u ^ δ ≤ ((1 - u / 2) * (1 / (2 - u)) ^ δ) * u ^ δ := by
    linarith [show (1 - u / 2) * (u ^ δ * (1 / (2 - u)) ^ δ) =
      (1 - u / 2) * (1 / (2 - u)) ^ δ * u ^ δ by ring]
  have h2 : (1 / 2 : ℝ) * (1 - u) ≤ (1 - u / 2) * (1 / (2 - u)) ^ δ :=
    le_of_mul_le_mul_right h1 huδ
  have hmul : (1 / 2 : ℝ) ≤ ((1 - u / 2) / (1 - u)) * (1 / (2 - u)) ^ δ := by
    calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) * (1 - u)) / (1 - u) := by
          rw [mul_div_cancel_right₀ _ h1u.ne']
      _ ≤ ((1 - u / 2) * (1 / (2 - u)) ^ δ) / (1 - u) := div_le_div_of_nonneg_right h2 h1u.le
      _ = ((1 - u / 2) / (1 - u)) * (1 / (2 - u)) ^ δ := by ring
  linarith

/-- At the boundary $(q, \delta) = (0, 1)$, `![1 / 4, 3 / 4]` strictly differs from uniform yet
attains the exact same $S_{0,1}$ value $1$. -/
theorem tsallisQDeltaEntropy_zero_one_nonuniform_fin_two_eq :
    tsallisQDeltaEntropy 0 1 ![(1 / 4 : ℝ), 3 / 4] =
      tsallisQDeltaEntropy 0 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hν : IsProbDist ![(1 / 4 : ℝ), 3 / 4] :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif]
  exact (tsallisQDeltaEntropy_zero_one_eq_uniform_iff hν).mpr fun i ↦ by fin_cases i <;> norm_num

/-- At $(q, \delta) = (2, 1/2)$, `![1 / 4, 3 / 4]` has strictly smaller $S_{2,1/2}$ than uniform.
-/
theorem tsallisQDeltaEntropy_two_half_nonuniform_fin_two_lt :
    tsallisQDeltaEntropy 2 (1 / 2) ![(1 / 4 : ℝ), 3 / 4] <
      tsallisQDeltaEntropy 2 (1 / 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hν : IsProbDist ![(1 / 4 : ℝ), 3 / 4] :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif]
  refine lt_of_le_of_ne
    (tsallisQDeltaEntropy_le_uniform (by norm_num) (by norm_num) (by norm_num) hν) ?_
  intro heq
  have h := (tsallisQDeltaEntropy_eq_uniform_iff (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) hν).mp heq 0
  norm_num at h

/-- At $(q, \delta) = (0, 1/2)$, `![1 / 4, 3 / 4]` has strictly smaller $S_{0,1/2}$ than uniform.
-/
theorem tsallisQDeltaEntropy_zero_half_nonuniform_fin_two_lt :
    tsallisQDeltaEntropy 0 (1 / 2) ![(1 / 4 : ℝ), 3 / 4] <
      tsallisQDeltaEntropy 0 (1 / 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hν : IsProbDist ![(1 / 4 : ℝ), 3 / 4] :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif]
  refine lt_of_le_of_ne (tsallisQDeltaEntropy_le_uniform le_rfl (by norm_num) (by norm_num) hν) ?_
  intro heq
  have h := (tsallisQDeltaEntropy_eq_uniform_iff le_rfl (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) hν).mp heq 0
  norm_num at h

end DeltaAndQDelta

end InformationTheory

end
