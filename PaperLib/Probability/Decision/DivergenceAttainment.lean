/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceOptimality

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Primal Attainment and Characterizing Equations for $f$-Divergence Induced Risk Measures

This module establishes the Dommel--Pichler primal infimum attainment and primal--dual
characterizing-equation optimality theorems for `ProbabilityTheory.fDivRisk` on arbitrary
probability spaces $(\Omega, P)$:

* `ProbabilityTheory.exists_isMin_fDivRiskObj_of_prob_essSup_lt`: exact attainment `(tStar, μStar)`
  with `0 < tStar` of the primal variational infimum defining `fDivRisk P φ δ X` whenever
  $\delta > 0$, $\phi$ is finite on $(0, \infty)$, $X \le M$ $P$-a.e. with
  $M = \mathrm{ess\,sup}_P X$, and $P(X \ge M) < 1 - \bar{\alpha}(\phi, \delta)$.
* `ProbabilityTheory.mem_subdifferential_divConjugate_of_hasDerivAt`: subgradient membership in
  $\partial\psi(y_0)$ from real differentiability of `(divConjugate φ ·).toReal` at $y_0$.
* `ProbabilityTheory.fDivRisk_eq_dual_of_characterizingEq` and
  `ProbabilityTheory.fDivRisk_eq_primal_formula_of_characterizingEq`: primal--dual optimality and
  closed-form evaluation from the Dommel--Pichler characterizing equations.

## Main declarations

* `ProbabilityTheory.exists_isMin_fDivRiskObj_of_prob_essSup_lt`
* `ProbabilityTheory.mem_subdifferential_divConjugate_of_hasDerivAt`
* `ProbabilityTheory.fDivRisk_eq_dual_of_characterizingEq`
* `ProbabilityTheory.fDivRisk_eq_primal_formula_of_characterizingEq`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Primal infimum attainment at strictly positive scale -/

section PrimalAttainment

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_divPerspective (φ : ℝ → EReal) (t : ℝ) {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (fun ω ↦ divPerspective φ t (g ω)) :=
  (lowerSemicontinuous_divPerspective φ).measurable.comp (measurable_const.prodMk hg)

private lemma divPerspective_le_liminf (φ : ℝ → EReal) {tStar yStar : ℝ} {t y : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 tStar)) (hy : Tendsto y atTop (𝓝 yStar)) :
    divPerspective φ tStar yStar ≤ liminf (fun k ↦ divPerspective φ (t k) (y k)) atTop := by
  by_contra! hlt
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
  have hpt : Tendsto (fun k ↦ (t k, y k)) atTop (𝓝 (tStar, yStar)) := ht.prodMk_nhds hy
  have hev : ∀ᶠ k in atTop, c < divPerspective φ (t k) (y k) :=
    hpt.eventually (lowerSemicontinuous_divPerspective φ (tStar, yStar) c hc₂)
  exact not_le_of_gt hc₁ (le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.le))

private lemma ae_le_of_lintegral_divPerspective_zero_ne_top {P : Measure Ω} {φ₀ : ℝ → EReal}
    (hbot₀ : ∀ z, φ₀ z ≠ ⊥) (hfin₀_pos : ∀ z > 0, φ₀ z ≠ ⊤)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) {mStar : ℝ}
    (hl_top : ∫⁻ ω, divPerspective φ₀ 0 (X₀ ω - mStar) ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, X₀ ω ≤ mStar := by
  have hmeas0 : AEMeasurable (fun ω ↦ divPerspective φ₀ 0 (X₀ ω - mStar)) P :=
    (measurable_divPerspective φ₀ 0 (hX₀_meas.sub measurable_const)).aemeasurable
  filter_upwards [ae_lt_top' hmeas0 hl_top] with ω hω
  by_contra! hm_lt
  have hdiff_pos : 0 < X₀ ω - mStar := sub_pos.mpr hm_lt
  let D : ℝ := (divPerspective φ₀ 0 (X₀ ω - mStar)).toReal
  obtain ⟨N, hN⟩ := exists_nat_gt (D / (X₀ ω - mStar))
  have hN_gt : D < (N : ℝ) * (X₀ ω - mStar) := by
    have h1' := mul_lt_mul_of_pos_right hN hdiff_pos
    rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at h1'
  have hne : ¬ (φ₀ ((N : ℝ) + 1) = ⊤ ∨ φ₀ ((N : ℝ) + 1) = ⊥) :=
    fun h ↦ h.elim (hfin₀_pos _ (by positivity)) (hbot₀ _)
  have hle_dp : ENNReal.ofReal ((N : ℝ) * (X₀ ω - mStar)) ≤
      divPerspective φ₀ 0 (X₀ ω - mStar) := by
    rw [divPerspective_apply]
    refine le_iSup_of_le ((N : ℝ) + 1) ?_
    simp only [hne, ↓reduceIte, zero_mul, sub_zero, add_sub_cancel_right]
    exact le_rfl
  have hD_eq : divPerspective φ₀ 0 (X₀ ω - mStar) = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal hω.ne).symm
  rw [hD_eq, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_dp
  exact not_le_of_gt hN_gt hle_dp

private lemma mStar_le_of_lintegral_divPerspective_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {φ₀ : ℝ → EReal} (hbot₀ : ∀ z, φ₀ z ≠ ⊥) (hfin₀_pos : ∀ z > 0, φ₀ z ≠ ⊤)
    {X₀ : Ω → ℝ} (hX₀_int : Integrable X₀ P) {mStar r : ℝ}
    (hle_mStar : ∀ᵐ ω ∂P, X₀ ω ≤ mStar)
    (hfat0 : ∫⁻ ω, divPerspective φ₀ 0 (X₀ ω - mStar) ∂P ≤ ENNReal.ofReal (r - ∫ ω, X₀ ω ∂P))
    (hint_le_r : ∫ ω, X₀ ω ∂P ≤ r) : mStar ≤ r := by
  have hr_sub_nn : 0 ≤ r - ∫ ω, X₀ ω ∂P := sub_nonneg.mpr hint_le_r
  have hstep (n : ℕ) :
      (1 - 1 / ((n : ℝ) + 2)) * (mStar - ∫ ω, X₀ ω ∂P) ≤ r - ∫ ω, X₀ ω ∂P := by
    let c : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hn1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
      div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hc_nn : 0 ≤ c := sub_nonneg.mpr hn1
    have hint_c : Integrable (fun ω ↦ c * (mStar - X₀ ω)) P :=
      ((integrable_const mStar).sub hX₀_int).const_mul c
    have hae_nn : ∀ᵐ ω ∂P, 0 ≤ c * (mStar - X₀ ω) :=
      hle_mStar.mono fun ω hω ↦ mul_nonneg hc_nn (sub_nonneg.mpr hω)
    have hlin_eq : ENNReal.ofReal (c * (mStar - ∫ ω, X₀ ω ∂P)) =
        ∫⁻ ω, ENNReal.ofReal (c * (mStar - X₀ ω)) ∂P := by
      have hint_val : c * (mStar - ∫ ω, X₀ ω ∂P) = ∫ ω, c * (mStar - X₀ ω) ∂P := by
        rw [integral_const_mul, integral_sub (integrable_const mStar) hX₀_int,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hint_val]
      exact ofReal_integral_eq_lintegral_ofReal hint_c hae_nn
    have hle_dp : ∀ ω, ENNReal.ofReal (c * (mStar - X₀ ω)) ≤
        divPerspective φ₀ 0 (X₀ ω - mStar) := fun ω ↦ by
      have hne : ¬ (φ₀ (1 / ((n : ℝ) + 2)) = ⊤ ∨ φ₀ (1 / ((n : ℝ) + 2)) = ⊥) :=
        fun h ↦ h.elim (hfin₀_pos _ (by positivity)) (hbot₀ _)
      rw [divPerspective_apply]
      refine le_iSup_of_le (1 / ((n : ℝ) + 2)) ?_
      simp only [hne, ↓reduceIte, zero_mul, sub_zero]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      dsimp only [c]; ring
    have hcomb : ENNReal.ofReal (c * (mStar - ∫ ω, X₀ ω ∂P)) ≤ ENNReal.ofReal (r - ∫ ω, X₀ ω ∂P) :=
      hlin_eq.symm ▸ (lintegral_mono hle_dp).trans hfat0
    exact (ENNReal.ofReal_le_ofReal_iff hr_sub_nn).mp hcomb
  have h1' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hc_lim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * (mStar - ∫ ω, X₀ ω ∂P))
      atTop (𝓝 (mStar - ∫ ω, X₀ ω ∂P)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * (mStar - ∫ ω, X₀ ω ∂P))
        atTop (𝓝 ((1 - 0) * (mStar - ∫ ω, X₀ ω ∂P))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1').mul_const _
    simpa only [sub_zero, one_mul] using hlim
  have hm_sub := le_of_tendsto hc_lim (Eventually.of_forall hstep)
  linarith [hm_sub]

private lemma primal_tStar_pos_of_fatou {P : Measure Ω} [IsProbabilityMeasure P] {φ₀ : ℝ → EReal}
    (hbot₀ : ∀ z, φ₀ z ≠ ⊥) (hfin₀_pos : ∀ z > 0, φ₀ z ≠ ⊤) {X₀ : Ω → ℝ}
    (hX₀_meas : Measurable X₀) (hX₀_int : Integrable X₀ P) {M r : ℝ} (hr_lt_M : r < M)
    (hM₀_supp : ∀ ε > 0, 0 < P {ω | M - ε < X₀ ω}) {tStar mStar : ℝ} (ht_nn : 0 ≤ tStar)
    (hle_zero : tStar = 0 →
      ∫⁻ ω, divPerspective φ₀ 0 (X₀ ω - mStar) ∂P ≤ ENNReal.ofReal (r - ∫ ω, X₀ ω ∂P))
    (hint_le_r : ∫ ω, X₀ ω ∂P ≤ r) : 0 < tStar := by
  refine lt_of_le_of_ne ht_nn fun hzero ↦ ?_
  have hfat0 := hle_zero hzero.symm
  have hl_top : ∫⁻ ω, divPerspective φ₀ 0 (X₀ ω - mStar) ∂P ≠ ⊤ :=
    (hfat0.trans_lt ENNReal.ofReal_lt_top).ne
  have hle_mStar := ae_le_of_lintegral_divPerspective_zero_ne_top hbot₀ hfin₀_pos hX₀_meas hl_top
  have hM_le_mStar : M ≤ mStar := by
    by_contra! hm_lt
    have hs_null : P {ω | M - (M - mStar) / 2 < X₀ ω} = 0 :=
      measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
        (ae_iff.mp hle_mStar)
    exact (hM₀_supp ((M - mStar) / 2) (by linarith)).ne' hs_null
  have hmStar_le_r := mStar_le_of_lintegral_divPerspective_zero hbot₀ hfin₀_pos hX₀_int
    hle_mStar hfat0 hint_le_r
  linarith [hr_lt_M, hM_le_mStar, hmStar_le_r]

private lemma divPerspective_mul_eq_obj_lintegral {P : Measure Ω} {φ₀ : ℝ → EReal}
    (hbot₀ : ∀ z, φ₀ z ≠ ⊥) {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) {t μ : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ₀ (X₀ ω / t - μ) ∂P =
      ∫⁻ ω, divPerspective φ₀ t (X₀ ω - t * μ) ∂P := by
  have hm : AEMeasurable (fun ω ↦ divConjugateExcess φ₀ (X₀ ω / t - μ)) P :=
    (measurable_divConjugateExcess φ₀).comp_aemeasurable
      (((hX₀_meas.aemeasurable).div_const t).sub_const μ)
  rw [← lintegral_const_mul'' _ hm]
  refine lintegral_congr fun ω ↦ ?_
  have hid : X₀ ω / t - μ = (X₀ ω - t * μ) / t := by field_simp [ht.ne']
  rw [hid, ← divPerspective_eq_mul_divConjugateExcess hbot₀ ht]

private lemma lintegral_divPerspective_le_of_obj_lt {P : Measure Ω} {φ₀ : ℝ → EReal}
    (hbot₀ : ∀ z, φ₀ z ≠ ⊥) {δ : ℝ} {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : Integrable X₀ P) {t μ eps : ℝ} (ht : 0 < t)
    (hk_lt : fDivRiskObj P φ₀ δ X₀ t μ < ((eps : ℝ) : EReal)) :
    ∫⁻ ω, divPerspective φ₀ t (X₀ ω - t * μ) ∂P ≤
      ENNReal.ofReal (eps - ∫ ω, X₀ ω ∂P - t * δ) := by
  rw [fDivRiskObj_of_integrable φ₀ δ hX₀_int] at hk_lt
  have hpe : ((ENNReal.ofReal t * ∫⁻ ω, divConjugateExcess φ₀ (X₀ ω / t - μ) ∂P : ℝ≥0∞) : EReal) =
      ((∫⁻ ω, divPerspective φ₀ t (X₀ ω - t * μ) ∂P : ℝ≥0∞) : EReal) :=
    congrArg (fun x : ℝ≥0∞ ↦ (x : EReal)) (divPerspective_mul_eq_obj_lintegral hbot₀ hX₀_meas ht)
  rw [hpe] at hk_lt
  by_cases hL : ∫⁻ ω, divPerspective φ₀ t (X₀ ω - t * μ) ∂P = ⊤
  · rw [hL, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hk_lt
    exact absurd hk_lt (not_lt_of_ge le_top)
  · rw [← EReal.coe_ennreal_toReal hL, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hk_lt
    rw [← ENNReal.ofReal_toReal hL]
    exact ENNReal.ofReal_le_ofReal (by linarith [hk_lt])

private lemma abs_lt_prob_ge_half {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_int : Integrable X₀ P) :
    (1 / 2 : ℝ) ≤ P.real {ω | |X₀ ω| < 2 * (∫ ω, |X₀ ω| ∂P + 1)} := by
  let R : ℝ := 2 * (∫ ω, |X₀ ω| ∂P + 1)
  have hnn_abs : 0 ≤ ∫ ω, |X₀ ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg (X₀ ω)
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω ↦ abs_nonneg (X₀ ω)) hX₀_int.abs R
  have hle_half : P.real {ω | R ≤ |X₀ ω|} ≤ 1 / 2 :=
    le_of_mul_le_mul_left (hmk.trans (by dsimp only [R]; linarith)) hR_pos
  have hmeas_ge : MeasurableSet {ω | R ≤ |X₀ ω|} :=
    measurableSet_le measurable_const hX₀_meas.norm
  have hsum : P.real {ω | |X₀ ω| < R} + P.real {ω | R ≤ |X₀ ω|} = 1 := by
    have hunion : {ω | |X₀ ω| < R} ∪ {ω | R ≤ |X₀ ω|} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_or_ge _ _
    have hdisj : Disjoint {ω | |X₀ ω| < R} {ω | R ≤ |X₀ ω|} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ not_le.mpr (Set.mem_ofPred_eq.mp h1) h2
    rw [← measureReal_union hdisj hmeas_ge, hunion, probReal_univ]
  linarith [hle_half, hsum]

private lemma const_le_two_mul_of_divPerspective_set {P : Measure Ω} [IsProbabilityMeasure P]
    {φ₀ : ℝ → EReal} {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) {R B t m C : ℝ}
    (hB_pos : 0 < B) (hmarkov : (1 / 2 : ℝ) ≤ P.real {ω | |X₀ ω| < R})
    (hlint : ∫⁻ ω, divPerspective φ₀ t (X₀ ω - m) ∂P ≤ ENNReal.ofReal B)
    (hC_pt : ∀ ω ∈ {ω | |X₀ ω| < R}, ENNReal.ofReal C ≤ divPerspective φ₀ t (X₀ ω - m)) :
    C ≤ 2 * B := by
  have hset : ENNReal.ofReal C * ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal C * ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal C * P {ω | |X₀ ω| < R} := by
          gcongr; rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hmarkov
      _ = ∫⁻ _ in {ω | |X₀ ω| < R}, ENNReal.ofReal C ∂P := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in {ω | |X₀ ω| < R}, divPerspective φ₀ t (X₀ ω - m) ∂P :=
          setLIntegral_mono' (measurableSet_lt hX₀_meas.norm measurable_const) hC_pt
      _ ≤ ∫⁻ ω, divPerspective φ₀ t (X₀ ω - m) ∂P := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal B := hlint
  rw [← ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_le_ofReal_iff hB_pos.le] at hset
  linarith [hset]

private lemma divPerspective_mk_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {φ₀ : ℝ → EReal} (hbot₀ : ∀ z, φ₀ z ≠ ⊥) (hnn₀ : ∀ z, 0 ≤ φ₀ z)
    (hfin₀_pos : ∀ z > 0, φ₀ z ≠ ⊤) {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    {R B M_t t m : ℝ} (hB_pos : 0 < B) (ht_nn : 0 ≤ t) (ht_le : t ≤ M_t)
    (hmarkov : (1 / 2 : ℝ) ≤ P.real {ω | |X₀ ω| < R})
    (hlint : ∫⁻ ω, divPerspective φ₀ t (X₀ ω - m) ∂P ≤ ENNReal.ofReal B) :
    -(2 * B + R + M_t * (φ₀ 2).toReal) ≤ m ∧
      m ≤ (2 * B + (1 / 2 : ℝ) * R + M_t * (φ₀ (1 / 2)).toReal) * 2 := by
  have _ := ht_nn
  refine ⟨?_, ?_⟩
  · have hC := const_le_two_mul_of_divPerspective_set hX₀_meas hB_pos hmarkov hlint
        (C := -m - R - M_t * (φ₀ 2).toReal) fun ω hω ↦ by
      have hne : ¬ (φ₀ 2 = ⊤ ∨ φ₀ 2 = ⊥) :=
        fun h ↦ h.elim (hfin₀_pos _ (by norm_num)) (hbot₀ _)
      rw [divPerspective_apply]
      refine le_iSup_of_le (2 : ℝ) ?_
      simp only [hne, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      have htm := mul_le_mul_of_nonneg_right ht_le (EReal.toReal_nonneg (hnn₀ 2))
      have hxm := (abs_lt.mp (Set.mem_ofPred_eq.mp hω)).1.le
      linarith [htm, hxm]
    linarith [hC]
  · have hC := const_le_two_mul_of_divPerspective_set hX₀_meas hB_pos hmarkov hlint
        (C := (1 / 2 : ℝ) * m - (1 / 2 : ℝ) * R - M_t * (φ₀ (1 / 2)).toReal) fun ω hω ↦ by
      have hne : ¬ (φ₀ (1 / 2) = ⊤ ∨ φ₀ (1 / 2) = ⊥) :=
        fun h ↦ h.elim (hfin₀_pos _ (by norm_num)) (hbot₀ _)
      rw [divPerspective_apply]
      refine le_iSup_of_le (1 / 2 : ℝ) ?_
      simp only [hne, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      have htm := mul_le_mul_of_nonneg_right ht_le (EReal.toReal_nonneg (hnn₀ (1 / 2)))
      have hxm := (abs_lt.mp (Set.mem_ofPred_eq.mp hω)).2.le
      linarith [htm, hxm]
    linarith [hC]

private lemma primal_seq_limit_data {P : Measure Ω} [IsProbabilityMeasure P] {φ₀ : ℝ → EReal}
    (hbot₀ : ∀ z, φ₀ z ≠ ⊥) (hnn₀ : ∀ z, 0 ≤ φ₀ z) (hfin₀_pos : ∀ z > 0, φ₀ z ≠ ⊤)
    {δ r : ℝ} (hδ : 0 < δ) {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_int : Integrable X₀ P)
    (hint_le_r : ∫ ω, X₀ ω ∂P ≤ r) (hrisk₀ : fDivRisk P φ₀ δ X₀ = (r : EReal)) :
    ∃ tStar mStar : ℝ, 0 ≤ tStar ∧
      ∫ ω, X₀ ω ∂P + tStar * δ ≤ r ∧
      ∫⁻ ω, divPerspective φ₀ tStar (X₀ ω - mStar) ∂P ≤
        ENNReal.ofReal (r - ∫ ω, X₀ ω ∂P - tStar * δ) := by
  have hex_seq : ∀ k : ℕ, ∃ (t : {t : ℝ // 0 < t}) (μ : ℝ),
      fDivRiskObj P φ₀ δ X₀ t.val μ < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
    have hlt : fDivRisk P φ₀ δ X₀ < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      rw [hrisk₀, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    rw [fDivRisk_def] at hlt
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
    obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp ht
    exact ⟨t, μ, hμ⟩
  choose tk₀ μk hk_lt using hex_seq
  let tk : ℕ → ℝ := fun k ↦ (tk₀ k).val
  let mk : ℕ → ℝ := fun k ↦ tk k * μk k
  have htk_pos : ∀ k, 0 < tk k := fun k ↦ (tk₀ k).property
  let B_real : ℝ := r + 1 - ∫ ω, X₀ ω ∂P
  have hB_pos : 0 < B_real := by dsimp only [B_real]; linarith [hint_le_r]
  let M_t : ℝ := B_real / δ
  have htk_le : ∀ k, tk k ≤ M_t := fun k ↦ by
    have hk := hk_lt k
    rw [fDivRiskObj_of_integrable φ₀ δ hX₀_int] at hk
    have hle := EReal.coe_lt_coe_iff.mp
      ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_lt hk)
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp only [M_t, B_real]; rw [le_div_iff₀ hδ]; linarith [hle, hinv]
  have hlint_le (k : ℕ) :
      ∫⁻ ω, divPerspective φ₀ (tk k) (X₀ ω - mk k) ∂P ≤ ENNReal.ofReal B_real := by
    have hk := lintegral_divPerspective_le_of_obj_lt hbot₀ hX₀_meas hX₀_int (htk_pos k) (hk_lt k)
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hm := mul_nonneg (htk_pos k).le hδ.le
    refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [B_real]; linarith [hinv, hm]
  let R : ℝ := 2 * (∫ ω, |X₀ ω| ∂P + 1)
  have hmarkov : (1 / 2 : ℝ) ≤ P.real {ω | |X₀ ω| < R} :=
    abs_lt_prob_ge_half hX₀_meas hX₀_int
  have hmk_bd (k : ℕ) := divPerspective_mk_bounds hbot₀ hnn₀ hfin₀_pos hX₀_meas hB_pos
    (htk_pos k).le (htk_le k) hmarkov (hlint_le k)
  let m_hi : ℝ := (2 * B_real + (1 / 2 : ℝ) * R + M_t * (φ₀ (1 / 2)).toReal) * 2
  let m_lo : ℝ := -(2 * B_real + R + M_t * (φ₀ 2).toReal)
  have hK : IsCompact (Set.Icc (0 : ℝ) M_t ×ˢ Set.Icc m_lo m_hi) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨tStar, mStar⟩, htStar_mem, ns, hns_mono, htns⟩ := hK.tendsto_subseq
    (x := fun k ↦ (tk k, mk k)) fun k ↦ ⟨⟨(htk_pos k).le, htk_le k⟩, hmk_bd k⟩
  have ht_lim : Tendsto (fun k ↦ tk (ns k)) atTop (𝓝 tStar) :=
    continuous_fst.continuousAt.tendsto.comp htns
  have hm_lim : Tendsto (fun k ↦ mk (ns k)) atTop (𝓝 mStar) :=
    continuous_snd.continuousAt.tendsto.comp htns
  have hmeas_persp (k : ℕ) :
      AEMeasurable (fun ω ↦ divPerspective φ₀ (tk (ns k)) (X₀ ω - mk (ns k))) P :=
    (measurable_divPerspective φ₀ (tk (ns k)) (hX₀_meas.sub measurable_const)).aemeasurable
  have hbound_k (k : ℕ) :
      ∫⁻ ω, divPerspective φ₀ (tk (ns k)) (X₀ ω - mk (ns k)) ∂P ≤
        ENNReal.ofReal (r + 1 / ((ns k : ℝ) + 1) - ∫ ω, X₀ ω ∂P - tk (ns k) * δ) :=
    lintegral_divPerspective_le_of_obj_lt hbot₀ hX₀_meas hX₀_int (htk_pos (ns k)) (hk_lt (ns k))
  have hlim_rhs : Tendsto
      (fun k ↦ ENNReal.ofReal (r + 1 / ((ns k : ℝ) + 1) - ∫ ω, X₀ ω ∂P - tk (ns k) * δ))
      atTop (𝓝 (ENNReal.ofReal (r - ∫ ω, X₀ ω ∂P - tStar * δ))) := by
    have hns_lim : Tendsto (fun k : ℕ ↦ 1 / ((ns k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop
    have hlin : Tendsto (fun k ↦ r + 1 / ((ns k : ℝ) + 1) - ∫ ω, X₀ ω ∂P - tk (ns k) * δ)
        atTop (𝓝 (r - ∫ ω, X₀ ω ∂P - tStar * δ)) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds.add hns_lim).sub tendsto_const_nhds).sub (ht_lim.mul_const δ)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlin
  have hfatou : ∫⁻ ω, divPerspective φ₀ tStar (X₀ ω - mStar) ∂P ≤
      ENNReal.ofReal (r - ∫ ω, X₀ ω ∂P - tStar * δ) :=
    calc ∫⁻ ω, divPerspective φ₀ tStar (X₀ ω - mStar) ∂P
        ≤ ∫⁻ ω, liminf (fun k ↦ divPerspective φ₀ (tk (ns k)) (X₀ ω - mk (ns k))) atTop ∂P :=
          lintegral_mono fun ω ↦ divPerspective_le_liminf φ₀ ht_lim (tendsto_const_nhds.sub hm_lim)
      _ ≤ liminf (fun k ↦ ∫⁻ ω, divPerspective φ₀ (tk (ns k)) (X₀ ω - mk (ns k)) ∂P) atTop :=
          lintegral_liminf_le' hmeas_persp
      _ ≤ liminf (fun k ↦ ENNReal.ofReal
            (r + 1 / ((ns k : ℝ) + 1) - ∫ ω, X₀ ω ∂P - tk (ns k) * δ)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound_k)
            (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal (r - ∫ ω, X₀ ω ∂P - tStar * δ) := hlim_rhs.liminf_eq
  have hineq_r : ∫ ω, X₀ ω ∂P + tStar * δ ≤ r := by
    have h_all : ∀ k : ℕ, ∫ ω, X₀ ω ∂P + tk (ns k) * δ ≤ r + 1 / ((ns k : ℝ) + 1) := fun k ↦ by
      have hk := hk_lt (ns k)
      rw [fDivRiskObj_of_integrable φ₀ δ hX₀_int] at hk
      exact (EReal.coe_lt_coe_iff.mp ((le_add_of_nonneg_right
        (EReal.coe_ennreal_nonneg _)).trans_lt hk)).le
    have h1' := (tendsto_const_nhds (x := ∫ ω, X₀ ω ∂P)).add (ht_lim.mul_const δ)
    have hns_lim : Tendsto (fun k : ℕ ↦ 1 / ((ns k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop
    have h2' : Tendsto (fun k : ℕ ↦ r + 1 / ((ns k : ℝ) + 1)) atTop (𝓝 r) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := r)).add hns_lim
    exact le_of_tendsto_of_tendsto h1' h2' (Eventually.of_forall h_all)
  exact ⟨tStar, mStar, htStar_mem.1.1, hineq_r, hfatou⟩

private lemma primal_attainment_normalized {P : Measure Ω} [IsProbabilityMeasure P]
    {φ₀ : ℝ → EReal} (hbot₀ : ∀ z, φ₀ z ≠ ⊥) (hnn₀ : ∀ z, 0 ≤ φ₀ z)
    (hfin₀_pos : ∀ z > 0, φ₀ z ≠ ⊤) {δ r M : ℝ} (hδ : 0 < δ) (hr_lt_M : r < M)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_int : Integrable X₀ P)
    (hint_le_r : ∫ ω, X₀ ω ∂P ≤ r) (hM₀_supp : ∀ ε > 0, 0 < P {ω | M - ε < X₀ ω})
    (hrisk₀ : fDivRisk P φ₀ δ X₀ = (r : EReal)) :
    ∃ tStar μ₀ : ℝ, 0 < tStar ∧ fDivRiskObj P φ₀ δ X₀ tStar μ₀ ≤ (r : EReal) := by
  obtain ⟨tStar, mStar, ht_nn, hineq_r, hfatou⟩ := primal_seq_limit_data hbot₀ hnn₀ hfin₀_pos
    hδ hX₀_meas hX₀_int hint_le_r hrisk₀
  have htStar_pos : 0 < tStar :=
    primal_tStar_pos_of_fatou hbot₀ hfin₀_pos hX₀_meas hX₀_int hr_lt_M hM₀_supp ht_nn
      (fun hzero ↦ by simpa only [hzero, zero_mul, sub_zero] using hfatou) hint_le_r
  let μ₀ : ℝ := mStar / tStar
  refine ⟨tStar, μ₀, htStar_pos, ?_⟩
  rw [fDivRiskObj_of_integrable φ₀ δ hX₀_int]
  have hpersp_star :
      ENNReal.ofReal tStar * ∫⁻ ω, divConjugateExcess φ₀ (X₀ ω / tStar - μ₀) ∂P =
        ∫⁻ ω, divPerspective φ₀ tStar (X₀ ω - mStar) ∂P := by
    have hm_eq : tStar * μ₀ = mStar := by dsimp only [μ₀]; field_simp [htStar_pos.ne']
    simpa only [hm_eq] using
      divPerspective_mul_eq_obj_lintegral hbot₀ hX₀_meas (μ := μ₀) htStar_pos
  rw [hpersp_star]
  have hadd := add_le_add (le_refl ((∫ ω, X₀ ω ∂P + tStar * δ : ℝ) : EReal))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfatou)
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith [hineq_r]), ← EReal.coe_add] at hadd
  exact hadd.trans (EReal.coe_le_coe_iff.mpr (by linarith [hineq_r]))

/-- **Primal infimum attainment**: under `0 < δ`, `φ` finite on `(0, ∞)`, `X ≤ M` `P`-a.e. with
`M` the essential supremum (`∀ ε > 0, 0 < P {ω | M - ε < X ω}`), and
`P.real {ω | M ≤ X ω} < 1 - maxDualThreshold φ δ`, the variational infimum defining
`fDivRisk P φ δ X` is attained at a strictly positive scale `tStar > 0` and threshold `μStar`. -/
theorem exists_isMin_fDivRiskObj_of_prob_essSup_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (hfin_pos : ∀ z > 0, φ z ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) {X : Ω → ℝ} (hX : Integrable X P) {M : ℝ}
    (hM_ub : ∀ᵐ ω ∂P, X ω ≤ M)
    (hM_supp : ∀ ε > 0, 0 < P {ω | M - ε < X ω})
    (hpM : P.real {ω | M ≤ X ω} < 1 - maxDualThreshold φ δ) :
    ∃ tStar μStar : ℝ, 0 < tStar ∧
      IsMinOn (fun p : ℝ × ℝ ↦ fDivRiskObj P φ δ X p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
        (tStar, μStar) ∧
      fDivRisk P φ δ X = fDivRiskObj P φ δ X tStar μStar := by
  have hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤ := ⟨1 / 2, by norm_num, hfin_pos _ (by norm_num)⟩
  have hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤ := ⟨2, by norm_num, hfin_pos _ (by norm_num)⟩
  have hrisk_lt : fDivRisk P φ δ X < (M : EReal) :=
    fDivRisk_lt_essSup_of_prob_lt hconv hlsc hbot hneg h1 hz₁ hz₂ hδ hX hM_ub hpM
  have hint_le : ((∫ ω, X ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ X :=
    integral_le_fDivRisk P φ hδ.le hX
  have hrisk_top : fDivRisk P φ δ X ≠ ⊤ := (hrisk_lt.trans (EReal.coe_lt_top M)).ne
  have hrisk_bot : fDivRisk P φ δ X ≠ ⊥ := fDivRisk_ne_bot P φ hδ.le X
  let r : ℝ := (fDivRisk P φ δ X).toReal
  have hr_eq : fDivRisk P φ δ X = (r : EReal) := (EReal.coe_toReal hrisk_top hrisk_bot).symm
  have hr_lt_M : r < M := EReal.coe_lt_coe_iff.mp (hr_eq ▸ hrisk_lt)
  have hint_le_r : ∫ ω, X ω ∂P ≤ r := EReal.coe_le_coe_iff.mp (hr_eq ▸ hint_le)
  let X₀ : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hX₀_meas : Measurable X₀ := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX_eq : X =ᵐ[P] X₀ := hX.aestronglyMeasurable.ae_eq_mk
  have hX₀_int : Integrable X₀ P := hX.congr hX_eq
  have hint₀_eq : ∫ ω, X₀ ω ∂P = ∫ ω, X ω ∂P := integral_congr_ae hX_eq.symm
  have hM₀_supp : ∀ ε > 0, 0 < P {ω | M - ε < X₀ ω} := fun ε hε ↦ by
    have heq : {ω | M - ε < X ω} =ᵐ[P] {ω | M - ε < X₀ ω} :=
      hX_eq.mono fun ω hω ↦ by simp [hω]
    have hpos := hM_supp ε hε
    rwa [measure_congr heq] at hpos
  obtain ⟨a, ha⟩ := exists_subgrad_one_of_interior hconv hbot h1 hz₁ hz₂
  let φ₀ : ℝ → EReal := fun z ↦ φ z + (((-a) * (z - 1) : ℝ) : EReal)
  have hbot₀ : ∀ z, φ₀ z ≠ ⊥ := fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hbot z, EReal.coe_ne_bot _⟩
  have hnn₀ : ∀ z, 0 ≤ φ₀ z := fun z ↦ by
    induction hfz : φ z with
    | bot => exact absurd hfz (hbot z)
    | top => dsimp only [φ₀]; rw [hfz]; exact (EReal.top_add_coe _).symm ▸ le_top
    | coe v =>
      have hle := ha z
      rw [hfz, EReal.coe_le_coe_iff] at hle
      dsimp only [φ₀]; rw [hfz, ← EReal.coe_add, EReal.coe_nonneg]; linarith
  have hfin₀_pos : ∀ z > 0, φ₀ z ≠ ⊤ := fun z hz ↦
    EReal.add_ne_top (hfin_pos z hz) (EReal.coe_ne_top _)
  have hrisk₀ : fDivRisk P φ₀ δ X₀ = (r : EReal) := by
    rw [← fDivRisk_congr_ae φ₀ δ hX_eq, fDivRisk_add_linear_eq P φ (-a) δ X, hr_eq]
  obtain ⟨tStar, μ₀, htStar_pos, hobj₀_le⟩ := primal_attainment_normalized hbot₀ hnn₀ hfin₀_pos
    hδ hr_lt_M hX₀_meas hX₀_int (hint₀_eq.symm ▸ hint_le_r) hM₀_supp hrisk₀
  let μStar : ℝ := μ₀ - a
  have hlint_eq : ∫⁻ ω, divConjugateExcess φ (X ω / tStar - μStar) ∂P =
      ∫⁻ ω, divConjugateExcess φ₀ (X₀ ω / tStar - μ₀) ∂P := by
    refine lintegral_congr_ae (hX_eq.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω]
    dsimp only [φ₀, μStar]
    rw [divConjugateExcess_def, divConjugateExcess_def, divConjugate_add_linear]
    have heq : (divConjugate φ ((X₀ ω / tStar - μ₀) - (-a)) + ((-a : ℝ) : EReal)) -
        ((X₀ ω / tStar - μ₀ : ℝ) : EReal) =
        divConjugate φ (X₀ ω / tStar - (μ₀ - a)) - ((X₀ ω / tStar - (μ₀ - a) : ℝ) : EReal) := by
      have harg : (X₀ ω / tStar - μ₀) - (-a) = X₀ ω / tStar - (μ₀ - a) := by ring
      rw [harg]
      induction divConjugate φ (X₀ ω / tStar - (μ₀ - a)) with
      | bot => simp
      | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_sub_coe]
      | coe v => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring
    rw [heq]
  have hobj_eq : fDivRiskObj P φ δ X tStar μStar = fDivRiskObj P φ₀ δ X₀ tStar μ₀ := by
    rw [fDivRiskObj_of_integrable φ δ hX, fDivRiskObj_of_integrable φ₀ δ hX₀_int, hint₀_eq,
      hlint_eq]
  have hrisk_eq : fDivRisk P φ δ X = fDivRiskObj P φ δ X tStar μStar :=
    le_antisymm (fDivRisk_le_obj P φ δ X htStar_pos μStar) (hobj_eq.symm ▸ hr_eq ▸ hobj₀_le)
  refine ⟨tStar, μStar, htStar_pos, ?_, hrisk_eq⟩
  intro ⟨t, μ⟩ ⟨ht_pos, _⟩
  change fDivRiskObj P φ δ X tStar μStar ≤ fDivRiskObj P φ δ X t μ
  rw [← hrisk_eq]
  exact fDivRisk_le_obj P φ δ X ht_pos μ

end PrimalAttainment

/-! ### Subgradient identification and characterizing equations -/

section CharacterizingEquations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Derivative-to-subgradient identification**: if `φ 1 = 0`, `divConjugate φ y₀ ≠ ⊤`, and
`y ↦ (divConjugate φ y).toReal` has derivative `d` at `y₀`, then `d` belongs to the
subdifferential of `divConjugate φ` at `y₀`. -/
theorem mem_subdifferential_divConjugate_of_hasDerivAt {φ : ℝ → EReal} (h1 : φ 1 = 0)
    {y₀ d : ℝ} (hfin : divConjugate φ y₀ ≠ ⊤)
    (hderiv : HasDerivAt (fun y ↦ (divConjugate φ y).toReal) d y₀) :
    d ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (divConjugate φ) y₀ :=
  TauCeti.mem_subdifferential_of_hasFDerivAt (B := LinearMap.mul ℝ ℝ)
    (convex_epigraph_divConjugate φ)
    (fun y ↦ divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y) hfin hderiv.hasFDerivAt
    (fun v ↦ by simp [smul_eq_mul])

/-- **Dual and primal optimality from the characterizing equations**: if `tStar > 0`, `μStar`,
`ZStar` satisfy `HasDerivAt (fun y ↦ (divConjugate φ y).toReal) (ZStar ω) (X ω / tStar - μStar)`
with `divConjugate φ (X ω / tStar - μStar) ≠ ⊤` `P`-a.e., `∫ ZStar dP = 1`, and
`∫ (φ (ZStar ω)).toReal dP = δ`, then `ZStar` attains the dual supremum and `(tStar, μStar)`
attains the primal infimum `fDivRisk P φ δ X`. -/
theorem fDivRisk_eq_dual_of_characterizingEq {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} {X ZStar : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable ZStar P) (hXZ : Integrable (fun ω ↦ X ω * ZStar ω) P)
    (hZ_one : ∫ ω, ZStar ω ∂P = 1) (hφZ_top : ∀ᵐ ω ∂P, φ (ZStar ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ (ZStar ω)).toReal) P)
    (hφZ_eq : ∫ ω, (φ (ZStar ω)).toReal ∂P = δ)
    {tStar : ℝ} (htStar : 0 < tStar) (μStar : ℝ)
    (hψ_top : ∀ᵐ ω ∂P, divConjugate φ (X ω / tStar - μStar) ≠ ⊤)
    (hψ_deriv : ∀ᵐ ω ∂P,
      HasDerivAt (fun y ↦ (divConjugate φ y).toReal) (ZStar ω) (X ω / tStar - μStar)) :
    fDivRisk P φ δ X = ((∫ ω, X ω * ZStar ω ∂P : ℝ) : EReal) ∧
      fDivRisk P φ δ X = fDivRiskObj P φ δ X tStar μStar := by
  have hsub : ∀ᵐ ω ∂P, ZStar ω ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (divConjugate φ) (X ω / tStar - μStar) := by
    filter_upwards [hψ_top, hψ_deriv] with ω hfin hderiv
    exact mem_subdifferential_divConjugate_of_hasDerivAt h1 hfin hderiv
  exact fDivRisk_eq_dual_of_mem_subdifferential hconv hlsc hbot h1 hX hZ hXZ hZ_one hφZ_top
    hφZ_int hφZ_eq htStar μStar hsub

/-- **Primal value formula from the characterizing equations**: under the characterizing
equations, `fDivRisk P φ δ X` evaluates to the closed-form real expectation
`tStar * (δ + μStar + ∫ ω, (divConjugate φ (X ω / tStar - μStar)).toReal ∂P)`. -/
theorem fDivRisk_eq_primal_formula_of_characterizingEq {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} {X ZStar : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable ZStar P) (hXZ : Integrable (fun ω ↦ X ω * ZStar ω) P)
    (hZ_one : ∫ ω, ZStar ω ∂P = 1) (hφZ_top : ∀ᵐ ω ∂P, φ (ZStar ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ (ZStar ω)).toReal) P)
    (hφZ_eq : ∫ ω, (φ (ZStar ω)).toReal ∂P = δ)
    {tStar : ℝ} (htStar : 0 < tStar) (μStar : ℝ)
    (hψ_top : ∀ᵐ ω ∂P, divConjugate φ (X ω / tStar - μStar) ≠ ⊤)
    (hψ_deriv : ∀ᵐ ω ∂P,
      HasDerivAt (fun y ↦ (divConjugate φ y).toReal) (ZStar ω) (X ω / tStar - μStar)) :
    fDivRisk P φ δ X =
      ((tStar * (δ + μStar + ∫ ω, (divConjugate φ (X ω / tStar - μStar)).toReal ∂P) : ℝ) :
        EReal) := by
  have hdual := fDivRisk_eq_dual_of_characterizingEq hconv hlsc hbot h1 hX hZ hXZ hZ_one hφZ_top
    hφZ_int hφZ_eq htStar μStar hψ_top hψ_deriv
  have hsub : ∀ᵐ ω ∂P, ZStar ω ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (divConjugate φ) (X ω / tStar - μStar) := by
    filter_upwards [hψ_top, hψ_deriv] with ω hfin hderiv
    exact mem_subdifferential_divConjugate_of_hasDerivAt h1 hfin hderiv
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, (LinearMap.mul ℝ ℝ) x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by
      have hmul : ℓ x = x * ℓ 1 := by simpa only [smul_eq_mul, mul_one] using ℓ.map_smul x (1 : ℝ)
      exact hmul.symm⟩
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hconv hlsc hbot
  have hψ_toReal : ∀ᵐ ω ∂P, (divConjugate φ (X ω / tStar - μStar)).toReal =
      tStar⁻¹ * (X ω * ZStar ω) - μStar * ZStar ω - (φ (ZStar ω)).toReal := by
    filter_upwards [hsub, hφZ_top, hψ_top] with ω hω_sub hω_φ hω_ψ
    have heq := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (B := LinearMap.mul ℝ ℝ) (f := divConjugate φ)).mp hω_sub
    have hflip : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (divConjugate φ) (ZStar ω) =
        φ (ZStar ω) := by
      have hmul_flip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ :=
        LinearMap.ext₂ fun _ _ ↦ mul_comm _ _
      rw [← hmul_flip]
      exact congrFun (by simpa only [divConjugate_def] using hbiconj) (ZStar ω)
    rw [hflip, add_comm] at heq
    have hbot_ψ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) (X ω / tStar - μStar)
    rw [← EReal.coe_toReal hω_φ (hbot (ZStar ω)), ← EReal.coe_toReal hω_ψ hbot_ψ,
      ← EReal.coe_add] at heq
    have hm : (φ (ZStar ω)).toReal + (divConjugate φ (X ω / tStar - μStar)).toReal =
        (X ω / tStar - μStar) * ZStar ω := by
      simpa only [LinearMap.mul_apply', EReal.coe_eq_coe_iff] using heq
    have hmul' : (X ω / tStar - μStar) * ZStar ω =
        tStar⁻¹ * (X ω * ZStar ω) - μStar * ZStar ω := by
      field_simp [htStar.ne']
    linarith
  have hi_12 : Integrable (fun ω ↦ tStar⁻¹ * (X ω * ZStar ω) - μStar * ZStar ω) P :=
    (hXZ.const_mul tStar⁻¹).sub (hZ.const_mul μStar)
  have hψ_int : Integrable (fun ω ↦ (divConjugate φ (X ω / tStar - μStar)).toReal) P :=
    (hi_12.sub hφZ_int).congr (hψ_toReal.mono fun _ h ↦ h.symm)
  exact hdual.2.trans (fDivRiskObj_eq_mul_add_integral h1 δ hX htStar μStar hψ_top hψ_int)

end CharacterizingEquations

end ProbabilityTheory
