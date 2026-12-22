/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Stopped Complex Martingale Subgaussian Concentration

This module develops discrete-time stopped predictable-variance subgaussian concentration for
complex martingale difference sequences on filtered probability spaces, together with conditional
symmetric-sign (`±1`) and conditional uniform unit-circle predicates and non-vacuity / sharpness
benchmarks. All results are proved under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.IsCondSymmetricSign`: conditional symmetric-sign (`±1`) predicate on a
  sub-$\sigma$-algebra.
* `ProbabilityTheory.IsCondUniformUnitCircle`: conditional uniform unit-circle predicate on a
  sub-$\sigma$-algebra.

## Main results

* `ProbabilityTheory.measureReal_norm_sum_Icc_gt_and_sum_norm_sq_le`: stopped complex martingale
  subgaussian concentration with tail bound `2 * Real.exp (-t ^ 2 / (10 * v))`.
* `ProbabilityTheory.IsCondSymmetricSign.ae_norm_le_one`,
  `ProbabilityTheory.IsCondSymmetricSign.condExp_eq_zero`: unit-norm bound and zero conditional
  expectation for conditional symmetric signs.
* `ProbabilityTheory.IsCondUniformUnitCircle.ae_norm_le_one`,
  `ProbabilityTheory.IsCondUniformUnitCircle.condExp_eq_zero`: unit-norm bound and zero
  conditional expectation for conditional uniform unit-circle variables.
* `ProbabilityTheory.measureReal_norm_sum_Icc_gt_of_condSign_or_unitCircle`: specialization to
  conditional symmetric signs and uniform unit-circle increments.
* `ProbabilityTheory.exists_condSymmetricSign_stopped_subgaussian_witness`,
  `ProbabilityTheory.exists_condUniformUnitCircle_stopped_subgaussian_witness`,
  `ProbabilityTheory.exists_uncentered_violating_stopped_subgaussian`: non-vacuity and
  conditional-centering sharpness benchmarks.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]

private lemma exp_sinh_slope_le {b R lam : ℝ} (hb0 : 0 < b) (hbR : b ≤ R) (hlam : 0 ≤ lam) :
    |(Real.exp (lam * b) - Real.exp (lam * (-b))) / (2 * b)| ≤ lam * Real.exp (lam * R) := by
  have hge : Real.exp (lam * (-b)) ≤ Real.exp (lam * b) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : 1 - 2 * (lam * b) ≤ Real.exp (-(2 * (lam * b))) := by
    linarith [Real.add_one_le_exp (-(2 * (lam * b)))]
  have hprod : Real.exp (lam * b) * Real.exp (-(2 * (lam * b))) = Real.exp (lam * (-b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * b)).le
  rw [mul_sub, mul_one, hprod] at hmul
  have h2 : (2 * b * lam) * Real.exp (lam * b) ≤ (2 * b * lam) * Real.exp (lam * R) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbR hlam))
      (by positivity)
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hge) (by positivity))]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma condExp_exp_mul_le_of_abs_le_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {Y B : Ω → ℝ} {R lam : ℝ} (hY : StronglyMeasurable Y) (hB : StronglyMeasurable[m] B)
    (hB_nn : ∀ ω, 0 ≤ B ω) (hB_bdd : ∀ ω, B ω ≤ R)
    (hY_bdd : ∀ ω, |Y ω| ≤ B ω) (hmean : μ[Y | m] =ᵐ[μ] 0) (hlam : 0 ≤ lam) :
    μ[fun ω ↦ Real.exp (lam * Y ω) | m] ≤ᵐ[μ] fun ω ↦ Real.exp ((lam ^ 2 / 2) * B ω ^ 2) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable R
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (hY_bdd ω).trans (hB_bdd ω))
  have hexpY_int : Integrable (fun ω ↦ Real.exp (lam * Y ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
      (hY.const_mul lam)).aestronglyMeasurable (Real.exp (lam * R)) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((hY_bdd ω).trans (hB_bdd ω))) hlam))
  let c₀ : Ω → ℝ := fun ω ↦ Real.cosh (lam * B ω)
  let c₁ : Ω → ℝ := fun ω ↦
    if 0 < B ω then (Real.exp (lam * B ω) - Real.exp (lam * (-B ω))) / (2 * B ω) else 0
  have hc0_meas : StronglyMeasurable[m] c₀ :=
    Real.continuous_cosh.comp_stronglyMeasurable (hB.const_mul lam)
  have hc1_meas : StronglyMeasurable[m] c₁ :=
    (((Real.continuous_exp.comp_stronglyMeasurable (hB.const_mul lam)).sub
      (Real.continuous_exp.comp_stronglyMeasurable (hB.neg.const_mul lam))).div
      (hB.const_mul 2)).piecewise (measurableSet_lt measurable_const hB.measurable)
      stronglyMeasurable_const
  have hc0_int : Integrable c₀ μ :=
    Integrable.of_bound (hc0_meas.mono hm).aestronglyMeasurable (Real.exp ((lam * R) ^ 2 / 2))
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
        refine (Real.cosh_le_exp_half_sq (lam * B ω)).trans (Real.exp_le_exp.mpr ?_)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hlam (hB_nn ω))
          (mul_le_mul_of_nonneg_left (hB_bdd ω) hlam) 2) zero_le_two)
  have hc1Y_int : Integrable (fun ω ↦ c₁ ω * Y ω) μ :=
    hY_int.bdd_mul (hc1_meas.mono hm).aestronglyMeasurable (.of_forall fun ω ↦ by
      dsimp only [c₁]; rw [Real.norm_eq_abs]; split_ifs with hpos
      · exact exp_sinh_slope_le hpos (hB_bdd ω) hlam
      · rw [abs_zero]; exact mul_nonneg hlam (Real.exp_pos _).le)
  have hpt : ∀ ω, Real.exp (lam * Y ω) ≤ c₀ ω + c₁ ω * Y ω := fun ω ↦ by
    rcases (hB_nn ω).eq_or_lt with hB0 | hB_pos
    · have hY0 : Y ω = 0 := abs_nonpos_iff.mp (hB0 ▸ hY_bdd ω)
      simp [c₀, c₁, ← hB0, hY0]
    · refine (Real.exp_mul_le_add_mul (by linarith : -B ω < B ω)
        (abs_le.mp (hY_bdd ω)) lam).trans_eq ?_
      have hne : B ω ≠ 0 := hB_pos.ne'
      simp only [c₀, c₁, hB_pos, ↓reduceIte, Real.cosh_eq]; field_simp [hne]; ring
  have hmono : μ[fun ω ↦ Real.exp (lam * Y ω) | m] ≤ᵐ[μ] μ[c₀ + fun ω ↦ c₁ ω * Y ω | m] :=
    condExp_mono hexpY_int (hc0_int.add hc1Y_int) (.of_forall hpt)
  filter_upwards [hmono, condExp_add hc0_int hc1Y_int m,
    condExp_mul_of_stronglyMeasurable_left hc1_meas hc1Y_int hY_int, hmean] with ω h1 h2 h3 h4
  have hrhs : μ[c₀ + fun ω' ↦ c₁ ω' * Y ω' | m] ω = c₀ ω := by
    rw [h2, Pi.add_apply, condExp_of_stronglyMeasurable hm hc0_meas hc0_int,
      show μ[fun ω' ↦ c₁ ω' * Y ω' | m] ω = c₁ ω * μ[Y | m] ω from h3,
      show μ[Y | m] ω = 0 from h4, mul_zero, add_zero]
  exact (h1.trans_eq hrhs).trans
    ((Real.cosh_le_exp_half_sq (lam * B ω)).trans_eq (by congr 1; ring))

private lemma measureReal_sum_gt_le_exp_of_predictable_bdd {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {Y B : ℕ → Ω → ℝ} {N : ℕ} {v u : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hY_meas : ∀ j < N, StronglyMeasurable[𝒢 (j + 1)] (Y j))
    (hB_meas : ∀ j < N, StronglyMeasurable[𝒢 j] (B j))
    (hB_nn : ∀ j < N, ∀ ω, 0 ≤ B j ω) (hB_bdd : ∀ j < N, ∀ ω, B j ω ≤ √v)
    (hY_bdd : ∀ j < N, ∀ ω, |Y j ω| ≤ B j ω) (hmean : ∀ j < N, μ[Y j | 𝒢 j] =ᵐ[μ] 0)
    (hsum_B : ∀ ω, ∑ j ∈ Finset.range N, B j ω ^ 2 ≤ v) :
    μ.real {ω | u < ∑ j ∈ Finset.range N, Y j ω} ≤ Real.exp (-u ^ 2 / (2 * v)) := by
  let lam : ℝ := u / v
  have hlam_pos : 0 < lam := div_pos hu hv
  have hlam : 0 ≤ lam := hlam_pos.le
  let P : ℕ → Ω → ℝ := fun n ω ↦
    ∏ j ∈ Finset.range n, Real.exp (lam * Y j ω - (lam ^ 2 / 2) * B j ω ^ 2)
  have hP_pos : ∀ n ω, 0 < P n ω := fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hP_sm : ∀ n ≤ N, StronglyMeasurable[𝒢 n] (P n) := by
    intro n hn; induction n with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hn
      rw [show P (k + 1) = P k * fun ω ↦ Real.exp (lam * Y k ω - (lam ^ 2 / 2) * B k ω ^ 2) by
        ext ω; simp [P, Finset.prod_range_succ]]
      exact ((ih hkN.le).mono (𝒢.mono (Nat.le_succ k))).mul
        (Real.continuous_exp.comp_stronglyMeasurable (((hY_meas k hkN).const_mul lam).sub
          ((((hB_meas k hkN).mono (𝒢.mono (Nat.le_succ k))).pow 2).const_mul (lam ^ 2 / 2))))
  have hP_bdd : ∀ n ≤ N, ∀ ω, P n ω ≤ Real.exp (n * (lam * √v)) := by
    intro n hn ω; induction n with
    | zero => simp [P]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hn
      have hterm : Real.exp (lam * Y k ω - (lam ^ 2 / 2) * B k ω ^ 2) ≤ Real.exp (lam * √v) :=
        Real.exp_le_exp.mpr (by
          linarith [mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans ((hY_bdd k hkN ω).trans (hB_bdd k hkN ω))) hlam,
            show 0 ≤ (lam ^ 2 / 2) * B k ω ^ 2 by positivity])
      simp only [P, Finset.prod_range_succ] at ih ⊢
      exact (mul_le_mul (ih hkN.le) hterm (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; push_cast; ring)
  have hP_int : ∀ n ≤ N, Integrable (P n) μ := fun n hn ↦
    Integrable.of_bound ((hP_sm n hn).mono (𝒢.le n)).aestronglyMeasurable
      (Real.exp (n * (lam * √v))) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hP_pos n ω).le]; exact hP_bdd n hn ω)
  have hP_le_one : ∀ n ≤ N, ∫ ω, P n ω ∂μ ≤ 1 := by
    intro n hn; induction n with
    | zero => simp [P]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hn
      let W : Ω → ℝ := fun ω ↦ P k ω * Real.exp (-(lam ^ 2 / 2) * B k ω ^ 2)
      let E : Ω → ℝ := fun ω ↦ Real.exp (lam * Y k ω)
      have hW_sm : StronglyMeasurable[𝒢 k] W := (hP_sm k hkN.le).mul
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hB_meas k hkN).pow 2).const_mul (-(lam ^ 2 / 2))))
      have hYk_sm : StronglyMeasurable (Y k) := (hY_meas k hkN).mono (𝒢.le (k + 1))
      have hE_int : Integrable E μ := Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable (hYk_sm.const_mul lam)).aestronglyMeasurable
        (Real.exp (lam * √v)) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans ((hY_bdd k hkN ω).trans (hB_bdd k hkN ω))) hlam))
      have hWE_eq : W * E = P (k + 1) := by
        ext ω; simp only [Pi.mul_apply, W, E, P, Finset.prod_range_succ, mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hpull := condExp_mul_of_stronglyMeasurable_left hW_sm
        (hWE_eq.symm ▸ hP_int (k + 1) hn) hE_int
      have hce := condExp_exp_mul_le_of_abs_le_measurable (𝒢.le k) hYk_sm (hB_meas k hkN)
        (hB_nn k hkN) (hB_bdd k hkN) (hY_bdd k hkN) (hmean k hkN) hlam
      rw [← hWE_eq, ← integral_condExp (𝒢.le k), integral_congr_ae hpull]
      refine (integral_mono_ae ((integrable_condExp (m := 𝒢 k) (f := W * E)).congr hpull)
        (hP_int k hkN.le) ?_).trans (ih hkN.le)
      filter_upwards [hce] with ω hceω
      refine (mul_le_mul_of_nonneg_left hceω
        (mul_nonneg (hP_pos k ω).le (Real.exp_pos _).le)).trans_eq ?_
      simp only [mul_assoc, ← Real.exp_add]
      rw [show -(lam ^ 2 / 2) * B k ω ^ 2 + (lam ^ 2 / 2) * B k ω ^ 2 = 0 by ring,
        Real.exp_zero, mul_one]
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, Y j ω
  have hS_sm : StronglyMeasurable S := Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    (hY_meas j (Finset.mem_range.mp hj)).mono (𝒢.le (j + 1))
  have hpt_S : ∀ ω, Real.exp (lam * S ω - (lam ^ 2 / 2) * v) ≤ P N ω := fun ω ↦ by
    have hPN : P N ω = Real.exp (lam * S ω - (lam ^ 2 / 2) * ∑ j ∈ Finset.range N, B j ω ^ 2) :=
      by simp only [P, S, ← Real.exp_sum, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hPN]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left (hsum_B ω) (by positivity : 0 ≤ lam ^ 2 / 2)])
  have hexpS_int : Integrable (fun ω ↦ Real.exp (lam * S ω - (lam ^ 2 / 2) * v)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
      ((hS_sm.const_mul lam).sub stronglyMeasurable_const)).aestronglyMeasurable
      (Real.exp (N * (lam * √v))) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact (hpt_S ω).trans (hP_bdd N le_rfl ω))
  let A : Set Ω := {ω | u < S ω}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hS_sm.measurable
  have hchain := (integral_mono
      ((integrable_const (Real.exp (lam * u - (lam ^ 2 / 2) * v))).indicator hA_meas) hexpS_int
      fun ω ↦ by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          exact Real.exp_le_exp.mpr
            (by linarith [mul_lt_mul_of_pos_left (mem_ofPred_eq.mp hω) hlam_pos])
        · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le).trans
    ((integral_mono hexpS_int (hP_int N le_rfl) hpt_S).trans (hP_le_one N le_rfl))
  rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul,
    show lam * u - (lam ^ 2 / 2) * v = u ^ 2 / (2 * v) by
      dsimp only [lam]; field_simp [hv.ne']; ring] at hchain
  simpa only [one_div, ← Real.exp_neg, neg_div] using (le_div_iff₀ (Real.exp_pos _)).mpr hchain

private def stoppedVar {Ω : Type*} (a : ℕ → Ω → ℂ) (v : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | j + 1, ω =>
      if stoppedVar a v j ω + ‖a (j + 1) ω‖ ^ 2 ≤ v then
        stoppedVar a v j ω + ‖a (j + 1) ω‖ ^ 2
      else stoppedVar a v j ω

private lemma stoppedVar_nonneg_and_le {Ω : Type*} (a : ℕ → Ω → ℂ) {v : ℝ} (hv : 0 ≤ v)
    (j : ℕ) (ω : Ω) : 0 ≤ stoppedVar a v j ω ∧ stoppedVar a v j ω ≤ v := by
  induction j with
  | zero => exact ⟨le_rfl, hv⟩
  | succ k ih =>
    simp only [stoppedVar]; split_ifs with hle
    · exact ⟨add_nonneg ih.1 (sq_nonneg _), hle⟩
    · exact ih

private lemma stoppedVar_eq_sum_of_sum_le {Ω : Type*} (a : ℕ → Ω → ℂ) {v : ℝ} {N : ℕ} {ω : Ω}
    (hV : ∑ j ∈ Finset.range N, ‖a (j + 1) ω‖ ^ 2 ≤ v) :
    ∀ m ≤ N, stoppedVar a v m ω = ∑ j ∈ Finset.range m, ‖a (j + 1) ω‖ ^ 2 := by
  intro m hm; induction m with
  | zero => simp [stoppedVar]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hm
    have hsub : stoppedVar a v k ω + ‖a (k + 1) ω‖ ^ 2 ≤ v := by
      rw [ih hkN.le, ← Finset.sum_range_succ]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
        fun _ _ _ ↦ sq_nonneg _).trans hV
    rw [Finset.sum_range_succ, ← ih hkN.le]; simp [stoppedVar, hsub]

private lemma stronglyMeasurable_stoppedVar {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝒢 : Filtration ℕ mΩ} {a : ℕ → Ω → ℂ} (v : ℝ) {N : ℕ}
    (ha : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 (k - 1)] (a k)) :
    ∀ j ≤ N, StronglyMeasurable[𝒢 j] (stoppedVar a v j) := by
  intro j hj; induction j with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hj
    have hak : StronglyMeasurable[𝒢 k] (a (k + 1)) := by
      simpa only [Nat.add_sub_cancel] using
        ha (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, hj⟩)
    have hsum := (ih hkN.le).add (hak.norm.pow 2)
    exact (hsum.piecewise (measurableSet_le hsum.measurable measurable_const)
      (ih hkN.le)).mono (𝒢.mono (Nat.le_succ k))

private lemma measureReal_norm_sum_range_gt_le_four_mul_exp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℂ} {B : ℕ → Ω → ℝ} {N : ℕ} {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hd_sm : ∀ j < N, StronglyMeasurable[𝒢 (j + 1)] (d j))
    (hB_sm : ∀ j < N, StronglyMeasurable[𝒢 j] (B j))
    (hB_nn : ∀ j < N, ∀ ω, 0 ≤ B j ω) (hB_bdd : ∀ j < N, ∀ ω, B j ω ≤ √v)
    (hd_norm : ∀ j < N, ∀ ω, ‖d j ω‖ ≤ B j ω) (hd_mean : ∀ j < N, μ[d j | 𝒢 j] =ᵐ[μ] 0)
    (hsum_B : ∀ ω, ∑ j ∈ Finset.range N, B j ω ^ 2 ≤ v) :
    μ.real {ω | t < ‖∑ j ∈ Finset.range N, d j ω‖} ≤ 4 * Real.exp (-t ^ 2 / (4 * v)) := by
  let u : ℝ := t / √2
  let E : (ℂ →L[ℝ] ℝ) → Set Ω := fun L ↦ {ω | u < ∑ j ∈ Finset.range N, L (d j ω)}
  have hcoord : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, |L z| ≤ ‖z‖) →
      μ.real (E L) ≤ Real.exp (-t ^ 2 / (4 * v)) := by
    intro L hL
    have hLY_mean : ∀ j < N, μ[fun ω ↦ L (d j ω) | 𝒢 j] =ᵐ[μ] 0 := fun j hj ↦ by
      have hd_int : Integrable (d j) μ := Integrable.of_bound
        ((hd_sm j hj).mono (𝒢.le (j + 1))).aestronglyMeasurable √v
        (.of_forall fun ω ↦ (hd_norm j hj ω).trans (hB_bdd j hj ω))
      filter_upwards [(L.comp_condExp_comm hd_int (m := 𝒢 j)).symm, hd_mean j hj] with ω hc hm0
      have hm0' : μ[d j | 𝒢 j] ω = 0 := hm0
      change (μ[L ∘ d j | 𝒢 j]) ω = 0
      rw [hc, Function.comp_apply, hm0', map_zero]
    refine (measureReal_sum_gt_le_exp_of_predictable_bdd hv
      (div_pos ht (Real.sqrt_pos.mpr zero_lt_two))
      (fun j hj ↦ L.continuous.comp_stronglyMeasurable (hd_sm j hj)) hB_sm hB_nn hB_bdd
      (fun j hj ω ↦ (hL (d j ω)).trans (hd_norm j hj ω)) hLY_mean hsum_B).trans_eq ?_
    congr 1; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  let Sd : Ω → ℂ := fun ω ↦ ∑ j ∈ Finset.range N, d j ω
  have hsub : {ω | t < ‖Sd ω‖} ⊆
      (E Complex.reCLM ∪ E (-Complex.reCLM)) ∪ (E Complex.imCLM ∪ E (-Complex.imCLM)) := by
    intro ω hω
    have hsq : t ^ 2 < (Sd ω).re ^ 2 + (Sd ω).im ^ 2 := by
      have h1 : t ^ 2 < ‖Sd ω‖ ^ 2 := pow_lt_pow_left₀ hω ht.le two_ne_zero
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
    have hor : u < |(Sd ω).re| ∨ u < |(Sd ω).im| := by
      by_contra! hle
      have hre_sq : (Sd ω).re ^ 2 ≤ u ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle.1 2
      have him_sq : (Sd ω).im ^ 2 ≤ u ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle.2 2
      have hu_sq : u ^ 2 = t ^ 2 / 2 := by dsimp only [u]; rw [div_pow, Real.sq_sqrt zero_le_two]
      linarith
    have hre_s : (Sd ω).re = ∑ j ∈ Finset.range N, (d j ω).re := by simp [Sd, Complex.re_sum]
    have him_s : (Sd ω).im = ∑ j ∈ Finset.range N, (d j ω).im := by simp [Sd, Complex.im_sum]
    rcases hor with hre | him
    · rcases lt_abs.mp hre with hpos | hneg
      · exact Or.inl (Or.inl (by simpa [E, ← hre_s] using hpos))
      · exact Or.inl (Or.inr (by simpa [E, Finset.sum_neg_distrib, ← hre_s] using hneg))
    · rcases lt_abs.mp him with hpos | hneg
      · exact Or.inr (Or.inl (by simpa [E, ← him_s] using hpos))
      · exact Or.inr (Or.inr (by simpa [E, Finset.sum_neg_distrib, ← him_s] using hneg))
  have hpair : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) →
      μ.real (E L) + μ.real (E (-L)) ≤ 2 * Real.exp (-t ^ 2 / (4 * v)) := fun L hL ↦ by
    linarith [hcoord L hL, hcoord (-L) fun z ↦ by simpa using hL z]
  have hre_b := hpair Complex.reCLM fun z ↦ by simpa using Complex.abs_re_le_norm z
  have him_b := hpair Complex.imCLM fun z ↦ by simpa using Complex.abs_im_le_norm z
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans hre_b)
      ((measureReal_union_le _ _).trans him_b) |>.trans_eq (by ring)))

/-- **Stopped complex martingale subgaussian concentration.** Let `𝒢` be a discrete filtration on a
probability space `(Ω, μ)`. Suppose for each `k ∈ Finset.Icc 1 N`, `ξ k : Ω → ℂ` is
`𝒢 k`-strongly measurable with `‖ξ k ω‖ ≤ 1` `μ`-a.e. and `μ[ξ k | 𝒢 (k - 1)] =ᵐ[μ] 0`, and
`a k : Ω → ℂ` is `𝒢 (k - 1)`-strongly measurable. Then for all `t > 0` and `v > 0`,
`μ.real {ω | t < ‖∑ k ∈ Finset.Icc 1 N, ξ k ω * a k ω‖ ∧ ∑ k ∈ Finset.Icc 1 N, ‖a k ω‖ ^ 2 ≤ v}`
`≤ 2 * Real.exp (-t ^ 2 / (10 * v))`. -/
theorem measureReal_norm_sum_Icc_gt_and_sum_norm_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {ξ a : ℕ → Ω → ℂ} {N : ℕ} {t v : ℝ}
    (hξ_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 k] (ξ k))
    (hξ_bdd : ∀ k ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ 1)
    (hξ_mean : ∀ k ∈ Finset.Icc 1 N, μ[ξ k | 𝒢 (k - 1)] =ᵐ[μ] 0)
    (ha_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 (k - 1)] (a k))
    (ht : 0 < t) (hv : 0 < v) :
    μ.real {ω | t < ‖∑ k ∈ Finset.Icc 1 N, ξ k ω * a k ω‖ ∧
        ∑ k ∈ Finset.Icc 1 N, ‖a k ω‖ ^ 2 ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (10 * v)) := by
  by_cases hcase : t ^ 2 / (10 * v) ≤ Real.log 2
  · -- Step 1: Trivial regime where `t^2 / (10 v) ≤ log 2`
    have hexp : (2 : ℝ)⁻¹ ≤ Real.exp (-t ^ 2 / (10 * v)) := by
      rw [neg_div, show (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two]]
      exact Real.exp_le_exp.mpr (by linarith)
    exact measureReal_le_one.trans (by linarith)
  · -- Step 2: Stopped predictable variance `Q`, truncation `ξ'`, and stopped increments `d`
    have hgt : Real.log 2 < t ^ 2 / (10 * v) := not_le.mp hcase
    let Q : ℕ → Ω → ℝ := stoppedVar a v
    let η : ℕ → Ω → ℝ := fun j ω ↦ if Q j ω + ‖a (j + 1) ω‖ ^ 2 ≤ v then 1 else 0
    let B : ℕ → Ω → ℝ := fun j ω ↦ η j ω * ‖a (j + 1) ω‖
    let ξ' : ℕ → Ω → ℂ := fun j ω ↦ if ‖ξ (j + 1) ω‖ ≤ 1 then ξ (j + 1) ω else 0
    let d : ℕ → Ω → ℂ := fun j ω ↦ ((η j ω : ℂ) * a (j + 1) ω) * ξ' j ω
    have hmem_of_lt : ∀ {j}, j < N → j + 1 ∈ Finset.Icc 1 N := fun hj ↦
      Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt hj⟩
    have haj_sm : ∀ j < N, StronglyMeasurable[𝒢 j] (a (j + 1)) := fun j hj ↦ by
      simpa only [Nat.add_sub_cancel] using ha_meas (j + 1) (hmem_of_lt hj)
    have hQ_rec : ∀ j ω, Q (j + 1) ω = Q j ω + B j ω ^ 2 := fun j ω ↦ by
      simp only [Q, B, η, stoppedVar]; split_ifs <;> ring
    have hB_nn : ∀ j < N, ∀ ω, 0 ≤ B j ω := fun _ _ _ ↦ by
      simp only [B, η]; split_ifs <;> positivity
    have hB_bdd : ∀ j < N, ∀ ω, B j ω ≤ √v := fun j _ ω ↦ Real.le_sqrt_of_sq_le (by
      linarith [hQ_rec j ω, (stoppedVar_nonneg_and_le a hv.le j ω).1,
        (stoppedVar_nonneg_and_le a hv.le (j + 1) ω).2])
    have hsum_B : ∀ ω, ∑ j ∈ Finset.range N, B j ω ^ 2 ≤ v := fun ω ↦ by
      have htel : ∑ j ∈ Finset.range N, B j ω ^ 2 = Q N ω - Q 0 ω := by
        rw [Finset.sum_congr rfl fun j _ ↦ show B j ω ^ 2 = Q (j + 1) ω - Q j ω by
          linarith [hQ_rec j ω], Finset.sum_range_sub (fun j ↦ Q j ω) N]
      linarith [(stoppedVar_nonneg_and_le a hv.le N ω).2, show Q 0 ω = 0 from rfl]
    have hη_sm : ∀ j < N, StronglyMeasurable[𝒢 j] (η j) := fun j hj ↦ by
      have hsum := (stronglyMeasurable_stoppedVar v ha_meas j hj.le).add
        ((haj_sm j hj).norm.pow 2)
      exact stronglyMeasurable_const.piecewise
        (measurableSet_le hsum.measurable measurable_const) stronglyMeasurable_const
    have hξ'_sm : ∀ j < N, StronglyMeasurable[𝒢 (j + 1)] (ξ' j) := fun j hj ↦ by
      have hξj := hξ_meas (j + 1) (hmem_of_lt hj)
      exact hξj.piecewise (measurableSet_le hξj.norm.measurable measurable_const)
        stronglyMeasurable_const
    have hξ'_ae : ∀ j < N, ξ' j =ᵐ[μ] ξ (j + 1) := fun j hj ↦ by
      filter_upwards [hξ_bdd (j + 1) (hmem_of_lt hj)] with ω hω; simp [ξ', hω]
    have hξ'_norm : ∀ j ω, ‖ξ' j ω‖ ≤ 1 := fun j ω ↦ by
      dsimp only [ξ']; split_ifs with hω
      · exact hω
      · simp
    have hd_sm : ∀ j < N, StronglyMeasurable[𝒢 (j + 1)] (d j) := fun j hj ↦
      (((Complex.continuous_ofReal.comp_stronglyMeasurable (hη_sm j hj)).mul (haj_sm j hj)).mono
        (𝒢.mono (Nat.le_succ j))).mul (hξ'_sm j hj)
    have hd_norm : ∀ j < N, ∀ ω, ‖d j ω‖ ≤ B j ω := fun j _ ω ↦ by
      simp only [d, B, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ η j ω by simp only [η]; split_ifs <;> positivity)]
      exact mul_le_of_le_one_right (mul_nonneg (by simp only [η]; split_ifs <;> positivity)
        (norm_nonneg _)) (hξ'_norm j ω)
    have hd_mean : ∀ j < N, μ[d j | 𝒢 j] =ᵐ[μ] 0 := fun j hj ↦ by
      let g : Ω → ℂ := fun ω ↦ (η j ω : ℂ) * a (j + 1) ω
      have hg_sm : StronglyMeasurable[𝒢 j] g :=
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hη_sm j hj)).mul (haj_sm j hj)
      have hξ'_int : Integrable (ξ' j) μ := Integrable.of_bound
        ((hξ'_sm j hj).mono (𝒢.le (j + 1))).aestronglyMeasurable 1 (.of_forall (hξ'_norm j))
      have hd_int : Integrable (d j) μ := Integrable.of_bound
        ((hd_sm j hj).mono (𝒢.le (j + 1))).aestronglyMeasurable √v
        (.of_forall fun ω ↦ (hd_norm j hj ω).trans (hB_bdd j hj ω))
      have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        hg_sm.aestronglyMeasurable hd_int hξ'_int
      have hξ'_mean : μ[ξ' j | 𝒢 j] =ᵐ[μ] 0 := (condExp_congr_ae (hξ'_ae j hj)).trans
        (by simpa only [Nat.add_sub_cancel] using hξ_mean (j + 1) (hmem_of_lt hj))
      filter_upwards [hpull, hξ'_mean] with ω hp hmω
      change μ[d j | 𝒢 j] ω = 0
      rw [show μ[d j | 𝒢 j] ω = g ω * μ[ξ' j | 𝒢 j] ω from hp, show μ[ξ' j | 𝒢 j] ω = 0 from hmω,
        mul_zero]
    -- Step 3: Apply four-coordinate subgaussian bound and compare events
    have h4 := measureReal_norm_sum_range_gt_le_four_mul_exp ht hv hd_sm
      (fun j hj ↦ (hη_sm j hj).mul (haj_sm j hj).norm) hB_nn hB_bdd hd_norm hd_mean hsum_B
    have hall_ξ : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range N, ξ' j ω = ξ (j + 1) ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦ hξ'_ae j (Finset.mem_range.mp hj)
    have hEv_le : μ.real {ω | t < ‖∑ k ∈ Finset.Icc 1 N, ξ k ω * a k ω‖ ∧
        ∑ k ∈ Finset.Icc 1 N, ‖a k ω‖ ^ 2 ≤ v} ≤
        μ.real {ω | t < ‖∑ j ∈ Finset.range N, d j ω‖} := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
      filter_upwards [hall_ξ] with ω hω ⟨ht_ω, hv_ω⟩
      rw [sum_Icc_one_eq_sum_range] at ht_ω hv_ω
      have hsum_eq : ∑ j ∈ Finset.range N, ξ (j + 1) ω * a (j + 1) ω =
          ∑ j ∈ Finset.range N, d j ω := Finset.sum_congr rfl fun j hj ↦ by
        have hjN : j < N := Finset.mem_range.mp hj
        have hle_j : Q j ω + ‖a (j + 1) ω‖ ^ 2 ≤ v := by
          dsimp only [Q]
          rw [stoppedVar_eq_sum_of_sum_le a hv_ω j hjN.le, ← Finset.sum_range_succ]
          exact (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt hjN)) fun _ _ _ ↦ sq_nonneg _).trans hv_ω
        simp [d, η, hle_j, hω j hj, mul_comm]
      simpa only [mem_ofPred_eq, ← hsum_eq] using ht_ω
    -- Step 4: Tighten `4 * exp (-t^2 / (4 v))` to `2 * exp (-t^2 / (10 v))`
    have hconst : 4 * Real.exp (-t ^ 2 / (4 * v)) ≤ 2 * Real.exp (-t ^ 2 / (10 * v)) := by
      rw [show (4 : ℝ) * Real.exp (-t ^ 2 / (4 * v)) =
          2 * Real.exp (Real.log 2 + (-t ^ 2 / (4 * v))) by
        rw [Real.exp_add, Real.exp_log zero_lt_two]; ring]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hrel : -t ^ 2 / (4 * v) = -(5 / 2) * (t ^ 2 / (10 * v)) := by field_simp [hv.ne']; ring
      rw [hrel, neg_div]; linarith [hgt, hlog_pos]
    exact (hEv_le.trans h4).trans hconst

/-! ### Conditional symmetric signs and conditional uniform unit-circle variables -/

private lemma one_ne_neg_one_complex : (1 : ℂ) ≠ -1 := by
  intro h; have := congrArg Complex.re h; norm_num at this

/-- `IsCondSymmetricSign m Z μ` asserts that `Z : Ω → ℂ` takes values in `{1, -1}` `μ`-almost
everywhere and assigns equal measure to `{Z = 1}` and `{Z = -1}` on every `m`-measurable event. -/
structure IsCondSymmetricSign {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (Z : Ω → ℂ) (μ : Measure Ω) : Prop where
  /-- `Z` is supported on `{1, -1}` `μ`-almost everywhere. -/
  ae_eq_one_or_neg_one : ∀ᵐ ω ∂μ, Z ω = 1 ∨ Z ω = -1
  /-- Conditional symmetry on every `m`-measurable event. -/
  measure_inter_eq : ∀ s, MeasurableSet[m] s →
    μ (s ∩ {ω | Z ω = 1}) = μ (s ∩ {ω | Z ω = -1})

/-- Unfolding characterization of `IsCondSymmetricSign`. -/
lemma isCondSymmetricSign_def {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (Z : Ω → ℂ) (μ : Measure Ω) :
    IsCondSymmetricSign m Z μ ↔
      (∀ᵐ ω ∂μ, Z ω = 1 ∨ Z ω = -1) ∧
        ∀ s, MeasurableSet[m] s → μ (s ∩ {ω | Z ω = 1}) = μ (s ∩ {ω | Z ω = -1}) :=
  ⟨fun h ↦ ⟨h.ae_eq_one_or_neg_one, h.measure_inter_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Simp characterization of `IsCondSymmetricSign`. -/
@[simp, grind =]
lemma isCondSymmetricSign_iff {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {Z : Ω → ℂ} {μ : Measure Ω} :
    IsCondSymmetricSign m Z μ ↔
      (∀ᵐ ω ∂μ, Z ω = 1 ∨ Z ω = -1) ∧
        ∀ s, MeasurableSet[m] s → μ (s ∩ {ω | Z ω = 1}) = μ (s ∩ {ω | Z ω = -1}) :=
  isCondSymmetricSign_def m Z μ

/-- Every conditional symmetric sign satisfies `‖Z ω‖ ≤ 1` `μ`-almost everywhere. -/
theorem IsCondSymmetricSign.ae_norm_le_one {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {Z : Ω → ℂ} {μ : Measure Ω} (h : IsCondSymmetricSign m Z μ) : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1 :=
  h.ae_eq_one_or_neg_one.mono fun _ hω ↦ by rcases hω with h1 | h1 <;> simp [h1]

/-- On a finite measure space, a measurable conditional symmetric sign given `m ≤ mΩ` has
conditional expectation `μ[Z | m] =ᵐ[μ] 0`. -/
theorem IsCondSymmetricSign.condExp_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Z : Ω → ℂ}
    (hZ : Measurable Z) (h : IsCondSymmetricSign m Z μ) :
    μ[Z | m] =ᵐ[μ] 0 := by
  have hZ_int : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable 1 h.ae_norm_le_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  let A₁ : Set Ω := {ω | Z ω = 1}
  let A₂ : Set Ω := {ω | Z ω = -1}
  have hA₁ : MeasurableSet A₁ := measurableSet_eq_fun hZ measurable_const
  have hA₂ : MeasurableSet A₂ := measurableSet_eq_fun hZ measurable_const
  have hae_ind : Z =ᵐ[μ] fun ω ↦
      A₁.indicator (fun _ ↦ (1 : ℂ)) ω + A₂.indicator (fun _ ↦ (-1 : ℂ)) ω := by
    filter_upwards [h.ae_eq_one_or_neg_one] with ω hω
    rcases hω with h1 | h1 <;>
      simp [A₁, A₂, h1, one_ne_neg_one_complex, one_ne_neg_one_complex.symm]
  rw [integral_zero, eq_comm, setIntegral_congr_ae (hm s hs) (hae_ind.mono fun _ hω _ ↦ hω),
    integral_add ((integrable_const (1 : ℂ)).indicator hA₁).integrableOn
      ((integrable_const (-1 : ℂ)).indicator hA₂).integrableOn,
    setIntegral_indicator hA₁, setIntegral_indicator hA₂, setIntegral_const, setIntegral_const,
    measureReal_def, measureReal_def, h.measure_inter_eq s hs, smul_neg, add_neg_cancel]

/-- `IsCondUniformUnitCircle m Z μ` asserts that `Z : Ω → ℂ` lies on the unit circle `‖Z ω‖ = 1`
`μ`-almost everywhere and its conditional distribution on every `m`-measurable event is invariant
under multiplication by every unit-modulus complex number `u` (`‖u‖ = 1`). -/
structure IsCondUniformUnitCircle {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (Z : Ω → ℂ) (μ : Measure Ω) : Prop where
  /-- `Z` takes values on the complex unit circle `μ`-almost everywhere. -/
  ae_norm_eq_one : ∀ᵐ ω ∂μ, ‖Z ω‖ = 1
  /-- Conditional rotational invariance on every `m`-measurable event. -/
  measure_inter_preimage_mul_eq : ∀ u : ℂ, ‖u‖ = 1 → ∀ s, MeasurableSet[m] s →
    ∀ B : Set ℂ, MeasurableSet B →
      μ (s ∩ (fun ω ↦ u * Z ω) ⁻¹' B) = μ (s ∩ Z ⁻¹' B)

/-- Unfolding characterization of `IsCondUniformUnitCircle`. -/
lemma isCondUniformUnitCircle_def {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (Z : Ω → ℂ) (μ : Measure Ω) :
    IsCondUniformUnitCircle m Z μ ↔
      (∀ᵐ ω ∂μ, ‖Z ω‖ = 1) ∧
        ∀ u : ℂ, ‖u‖ = 1 → ∀ s, MeasurableSet[m] s →
          ∀ B : Set ℂ, MeasurableSet B →
            μ (s ∩ (fun ω ↦ u * Z ω) ⁻¹' B) = μ (s ∩ Z ⁻¹' B) :=
  ⟨fun h ↦ ⟨h.ae_norm_eq_one, h.measure_inter_preimage_mul_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Simp characterization of `IsCondUniformUnitCircle`. -/
@[simp, grind =]
lemma isCondUniformUnitCircle_iff {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {Z : Ω → ℂ} {μ : Measure Ω} :
    IsCondUniformUnitCircle m Z μ ↔
      (∀ᵐ ω ∂μ, ‖Z ω‖ = 1) ∧
        ∀ u : ℂ, ‖u‖ = 1 → ∀ s, MeasurableSet[m] s →
          ∀ B : Set ℂ, MeasurableSet B →
            μ (s ∩ (fun ω ↦ u * Z ω) ⁻¹' B) = μ (s ∩ Z ⁻¹' B) :=
  isCondUniformUnitCircle_def m Z μ

/-- Every conditional uniform unit-circle variable satisfies `‖Z ω‖ ≤ 1` `μ`-almost everywhere. -/
theorem IsCondUniformUnitCircle.ae_norm_le_one {Ω : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {Z : Ω → ℂ} {μ : Measure Ω} (h : IsCondUniformUnitCircle m Z μ) :
    ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1 :=
  h.ae_norm_eq_one.mono fun _ hω ↦ hω.le

/-- On a finite measure space, a measurable conditional uniform unit-circle variable given
`m ≤ mΩ` has conditional expectation `μ[Z | m] =ᵐ[μ] 0` (by antipodal invariance at `u = -1`). -/
theorem IsCondUniformUnitCircle.condExp_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Z : Ω → ℂ}
    (hZ : Measurable Z) (h : IsCondUniformUnitCircle m Z μ) :
    μ[Z | m] =ᵐ[μ] 0 := by
  have hZ_int : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable 1 h.ae_norm_le_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  let ν : Measure Ω := μ.restrict s
  have hmap_eq : ν.map (fun ω ↦ (-1 : ℂ) * Z ω) = ν.map Z := by
    ext B hB
    rw [Measure.map_apply (hZ.const_mul (-1)) hB, Measure.map_apply hZ hB,
      Measure.restrict_apply (hZ.const_mul (-1) hB), Measure.restrict_apply (hZ hB),
      Set.inter_comm _ s, Set.inter_comm (Z ⁻¹' B) s]
    exact h.measure_inter_preimage_mul_eq (-1) (by simp) s hs B hB
  have hint_neg : ∫ ω, (-1 : ℂ) * Z ω ∂ν = ∫ ω, Z ω ∂ν :=
    (integral_map (μ := ν) (hZ.const_mul (-1)).aemeasurable
      (f := fun z : ℂ ↦ z) aestronglyMeasurable_id).symm.trans (by
      rw [hmap_eq]
      exact integral_map (μ := ν) hZ.aemeasurable (f := fun z : ℂ ↦ z) aestronglyMeasurable_id)
  simp only [neg_one_mul, integral_neg] at hint_neg
  have hre := congrArg Complex.re hint_neg
  have him := congrArg Complex.im hint_neg
  simp only [Complex.neg_re, Complex.neg_im] at hre him
  rw [integral_zero, eq_comm]
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith

/-- **Stopped subgaussian concentration for conditional symmetric signs and uniform unit-circle
increments.** Specialization of `measureReal_norm_sum_Icc_gt_and_sum_norm_sq_le` when each `ξ k`
(`k ∈ Finset.Icc 1 N`) is conditionally either a symmetric sign (`IsCondSymmetricSign`) or uniform
on the unit circle (`IsCondUniformUnitCircle`) given `𝒢 (k - 1)`. -/
theorem measureReal_norm_sum_Icc_gt_of_condSign_or_unitCircle {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {ξ a : ℕ → Ω → ℂ} {N : ℕ} {t v : ℝ}
    (hξ_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 k] (ξ k))
    (hξ_law : ∀ k ∈ Finset.Icc 1 N,
      IsCondSymmetricSign (𝒢 (k - 1)) (ξ k) μ ∨ IsCondUniformUnitCircle (𝒢 (k - 1)) (ξ k) μ)
    (ha_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 (k - 1)] (a k))
    (ht : 0 < t) (hv : 0 < v) :
    μ.real {ω | t < ‖∑ k ∈ Finset.Icc 1 N, ξ k ω * a k ω‖ ∧
        ∑ k ∈ Finset.Icc 1 N, ‖a k ω‖ ^ 2 ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (10 * v)) := by
  refine measureReal_norm_sum_Icc_gt_and_sum_norm_sq_le hξ_meas
    (fun k hk ↦ by
      rcases hξ_law k hk with hs | hu <;> [exact hs.ae_norm_le_one; exact hu.ae_norm_le_one])
    (fun k hk ↦ by
      have hmeas : Measurable (ξ k) := ((hξ_meas k hk).mono (𝒢.le k)).measurable
      rcases hξ_law k hk with hs | hu
      · exact hs.condExp_eq_zero (𝒢.le (k - 1)) hmeas
      · exact hu.condExp_eq_zero (𝒢.le (k - 1)) hmeas)
    ha_meas ht hv

/-! ### Concrete non-vacuity and sharpness benchmarks -/

private def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp only [fairCoin, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private abbrev twoStepFiltration (Ω : Type*) [mΩ : MeasurableSpace Ω] : Filtration ℕ mΩ where
  seq | 0 => ⊥ | _ + 1 => mΩ
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ =>
      cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le' | 0 => bot_le | _ + 1 => le_rfl

private abbrev boolStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  twoStepFiltration Bool

private def boolSignSeq : ℕ → Bool → ℂ
  | 1, b => if b then 1 else -1
  | _, _ => 0

private lemma isCondSymmetricSign_boolSignSeq :
    IsCondSymmetricSign (boolStepFiltration 0) (boolSignSeq 1) fairCoin := by
  refine ⟨.of_forall fun b ↦ by cases b <;> simp [boolSignSeq], fun s hs ↦ ?_⟩
  change MeasurableSet[⊥] s at hs
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
  · simp
  · have h1 : ({b : Bool | boolSignSeq 1 b = 1} : Set Bool) = {true} := by
      ext b; cases b <;> simp [boolSignSeq, one_ne_neg_one_complex.symm]
    have h2 : ({b : Bool | boolSignSeq 1 b = -1} : Set Bool) = {false} := by
      ext b; cases b <;> simp [boolSignSeq, one_ne_neg_one_complex]
    rw [Set.univ_inter, Set.univ_inter, h1, h2]; simp [fairCoin]

private lemma stronglyMeasurable_bool {E : Type*} [AddZeroClass E] [TopologicalSpace E]
    [ContinuousAdd E] (f : Bool → E) : StronglyMeasurable f := by
  have heq : f = ({true} : Set Bool).indicator (fun _ ↦ f true) +
      ({false} : Set Bool).indicator (fun _ ↦ f false) := by
    ext b; cases b <;> simp
  rw [heq]
  exact (stronglyMeasurable_const.indicator (.singleton true)).add
    (stronglyMeasurable_const.indicator (.singleton false))

/-- **Non-vacuity benchmark (conditional symmetric sign & stopped subgaussian concentration).**
On `(Bool, fairCoin)` with the two-step filtration, the fair Rademacher sign `ξ 1 b = ±1`
satisfies `IsCondSymmetricSign`, is genuinely non-constant (`ξ 1 true ≠ ξ 1 false`), attains
strictly positive crossing probability `fairCoin.real E = 1 > 0` at `t = 1 / 2`, `v = 1`, and
satisfies `measureReal_norm_sum_Icc_gt_of_condSign_or_unitCircle`. -/
theorem exists_condSymmetricSign_stopped_subgaussian_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ξ a : ℕ → Bool → ℂ),
      IsCondSymmetricSign (𝒢 0) (ξ 1) μ ∧
      ξ 1 true ≠ ξ 1 false ∧
      0 < μ.real {b | (1 / 2 : ℝ) < ‖∑ k ∈ Finset.Icc 1 1, ξ k b * a k b‖ ∧
        ∑ k ∈ Finset.Icc 1 1, ‖a k b‖ ^ 2 ≤ 1} ∧
      μ.real {b | (1 / 2 : ℝ) < ‖∑ k ∈ Finset.Icc 1 1, ξ k b * a k b‖ ∧
        ∑ k ∈ Finset.Icc 1 1, ‖a k b‖ ^ 2 ≤ 1} ≤
        2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / (10 * 1)) := by
  let a : ℕ → Bool → ℂ := fun _ _ ↦ Complex.I
  have hξ_sm :
      ∀ k ∈ Finset.Icc 1 1, StronglyMeasurable[boolStepFiltration k] (boolSignSeq k) := by
    intro k hk; obtain rfl : k = 1 := by rw [Finset.mem_Icc] at hk; omega
    exact stronglyMeasurable_bool (boolSignSeq 1)
  have hset : ({b : Bool | (1 / 2 : ℝ) < ‖∑ k ∈ Finset.Icc 1 1, boolSignSeq k b * a k b‖ ∧
      ∑ k ∈ Finset.Icc 1 1, ‖a k b‖ ^ 2 ≤ 1} : Set Bool) = Set.univ := by
    ext b; cases b <;> simp [boolSignSeq, a] <;> norm_num
  refine ⟨fairCoin, inferInstance, boolStepFiltration, boolSignSeq, a,
    isCondSymmetricSign_boolSignSeq, one_ne_neg_one_complex, by rw [hset, probReal_univ]; norm_num,
    measureReal_norm_sum_Icc_gt_of_condSign_or_unitCircle hξ_sm
      (fun k hk ↦ by
        obtain rfl : k = 1 := by rw [Finset.mem_Icc] at hk; omega
        exact Or.inl isCondSymmetricSign_boolSignSeq)
      (fun _ _ ↦ stronglyMeasurable_const) (by norm_num) zero_lt_one⟩

/-- **Non-vacuity benchmark (conditional uniform unit-circle increment).** On `(ℂ, Borel ℂ)`, the
pushforward of normalized Haar measure on `Circle` yields a probability measure `μ`, filtration
`𝒢`, and complex increment `ξ 1 z = z` satisfying `IsCondUniformUnitCircle (𝒢 0) (ξ 1) μ`,
`ξ 1 1 ≠ ξ 1 (-1)`, strictly positive crossing probability `0 < μ.real E`, and the stopped
subgaussian concentration bound. -/
theorem exists_condUniformUnitCircle_stopped_subgaussian_witness :
    ∃ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace ℂ))
      (ξ a : ℕ → ℂ → ℂ),
      IsCondUniformUnitCircle (𝒢 0) (ξ 1) μ ∧
      ξ 1 1 ≠ ξ 1 (-1) ∧
      0 < μ.real {z | (1 / 2 : ℝ) < ‖∑ k ∈ Finset.Icc 1 1, ξ k z * a k z‖ ∧
        ∑ k ∈ Finset.Icc 1 1, ‖a k z‖ ^ 2 ≤ 1} ∧
      μ.real {z | (1 / 2 : ℝ) < ‖∑ k ∈ Finset.Icc 1 1, ξ k z * a k z‖ ∧
        ∑ k ∈ Finset.Icc 1 1, ‖a k z‖ ^ 2 ≤ 1} ≤
        2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / (10 * 1)) := by
  let ιC : Circle → ℂ := fun u ↦ (u : ℂ)
  have hι_meas : Measurable ιC := Circle.measurable_coe
  let μ : Measure ℂ := (TauCeti.haarProb Circle).map ιC
  have hμ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hι_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace ℂ) := twoStepFiltration ℂ
  let ξ : ℕ → ℂ → ℂ := fun n z ↦ if n = 1 then z else 0
  let a : ℕ → ℂ → ℂ := fun _ _ ↦ 1
  have hae_norm : ∀ᵐ z ∂μ, ‖ξ 1 z‖ = 1 := by
    rw [Filter.eventually_iff, mem_ae_iff]
    change μ {z : ℂ | ‖z‖ = 1}ᶜ = 0
    rw [Measure.map_apply hι_meas (measurableSet_eq_fun continuous_norm.measurable
      measurable_const).compl, show ιC ⁻¹' {z : ℂ | ‖z‖ = 1}ᶜ = ∅ by ext u; simp [ιC],
      measure_empty]
  have hunit : IsCondUniformUnitCircle (𝒢 0) (ξ 1) μ := by
    refine ⟨hae_norm, fun u hu s hs B hB ↦ ?_⟩
    change MeasurableSet[⊥] s at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp only [Set.univ_inter, ξ, ↓reduceIte]
      let uC : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
      rw [Set.preimage_id', Measure.map_apply hι_meas (measurable_const_mul u hB),
        Measure.map_apply hι_meas hB, show ιC ⁻¹' ((fun z ↦ u * z) ⁻¹' B) =
          (fun x : Circle ↦ uC * x) ⁻¹' (ιC ⁻¹' B) by
          ext x; change u * (x : ℂ) ∈ B ↔ ((uC * x : Circle) : ℂ) ∈ B; rw [Circle.coe_mul],
        ← Measure.map_apply (measurable_const_mul uC) (hι_meas hB), map_mul_left_eq_self]
  have hξ_sm : ∀ k ∈ Finset.Icc 1 1, StronglyMeasurable[𝒢 k] (ξ k) := by
    intro k hk; obtain rfl : k = 1 := by rw [Finset.mem_Icc] at hk; omega
    exact continuous_id.stronglyMeasurable
  let Ev : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < ‖∑ k ∈ Finset.Icc 1 1, ξ k z * a k z‖ ∧
    ∑ k ∈ Finset.Icc 1 1, ‖a k z‖ ^ 2 ≤ 1}
  have hcompl0 : μ Evᶜ = 0 := ae_iff.mp (hae_norm.mono fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa [ξ] using hz
    simp [Ev, ξ, a, hz1]; norm_num)
  have hμ1 : μ Ev = 1 := le_antisymm prob_le_one (by
    calc (1 : ℝ≥0∞) = μ (Ev ∪ Evᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ Ev + μ Evᶜ := measure_union_le _ _
      _ = μ Ev := by rw [hcompl0, add_zero])
  refine ⟨μ, hμ, 𝒢, ξ, a, hunit, one_ne_neg_one_complex,
    by change 0 < μ.real Ev; rw [measureReal_def, hμ1, ENNReal.toReal_one]; exact zero_lt_one,
    measureReal_norm_sum_Icc_gt_of_condSign_or_unitCircle hξ_sm
      (fun k hk ↦ by
        obtain rfl : k = 1 := by rw [Finset.mem_Icc] at hk; omega
        exact Or.inr hunit)
      (fun _ _ ↦ stronglyMeasurable_const) (by norm_num) zero_lt_one⟩

/-- **Hypothesis-sharpness benchmark (necessity of conditional mean zero).** Dropping the
conditional centering hypothesis `μ[ξ k | 𝒢 (k - 1)] =ᵐ[μ] 0` allows bounded adapted increments
`‖ξ k ω‖ ≤ 1` (`ξ k = 1`, `a k = 1`, `N = 10`, `t = 9`, `v = 10`) to violate the subgaussian tail
bound `2 * Real.exp (-t ^ 2 / (10 * v))`. -/
theorem exists_uncentered_violating_stopped_subgaussian :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ξ a : ℕ → Bool → ℂ),
      (∀ k ∈ Finset.Icc 1 10, StronglyMeasurable[𝒢 k] (ξ k)) ∧
      (∀ k ∈ Finset.Icc 1 10, ∀ b, ‖ξ k b‖ ≤ 1) ∧
      (∀ k ∈ Finset.Icc 1 10, StronglyMeasurable[𝒢 (k - 1)] (a k)) ∧
      2 * Real.exp (-(9 : ℝ) ^ 2 / (10 * 10)) <
        μ.real {b | (9 : ℝ) < ‖∑ k ∈ Finset.Icc 1 10, ξ k b * a k b‖ ∧
          ∑ k ∈ Finset.Icc 1 10, ‖a k b‖ ^ 2 ≤ 10} := by
  let ξ : ℕ → Bool → ℂ := fun _ _ ↦ 1
  let a : ℕ → Bool → ℂ := fun _ _ ↦ 1
  have hset : ({b : Bool | (9 : ℝ) < ‖∑ k ∈ Finset.Icc 1 10, ξ k b * a k b‖ ∧
      ∑ k ∈ Finset.Icc 1 10, ‖a k b‖ ^ 2 ≤ 10} : Set Bool) = Set.univ := by
    ext b; simp [ξ, a]; norm_num
  refine ⟨fairCoin, inferInstance, boolStepFiltration, ξ, a,
    fun _ _ ↦ stronglyMeasurable_const, fun _ _ _ ↦ by simp [ξ],
    fun _ _ ↦ stronglyMeasurable_const, ?_⟩
  rw [hset, probReal_univ]
  have h16 : (16 : ℝ) < Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg zero_le_one 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpow : (27 / 10 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [show Real.exp 1 ^ 3 = Real.exp 3 by rw [← Real.exp_natCast_mul]; norm_num] at hpow
    linarith [show (16 : ℝ) < (27 / 10 : ℝ) ^ 3 by norm_num]
  have hlog2 : Real.log 2 < (81 / 100 : ℝ) := by
    have h4 : 4 * Real.log 2 < 3 := by
      rw [show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 4) by rw [Real.log_pow]; norm_num]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by norm_num; exact h16)
    linarith
  have hexp_lt : Real.exp (-(9 : ℝ) ^ 2 / (10 * 10)) < (2 : ℝ)⁻¹ := by
    rw [show (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log zero_lt_two]]
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith

end ProbabilityTheory
