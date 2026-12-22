/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Robust.TrimmedMean.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.Robust.TrimmedMean.QuantileBounds
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Quantile

/-!
# Univariate Trimmed Mean: High-Probability Concentration and Breakdown

This module establishes non-asymptotic high-probability concentration inequalities for the
sample-splitting Lugosi–Mendelson trimmed mean under strong adversarial contamination and random
Huber contamination, together with a breakdown-point counterexample demonstrating the necessity
of the contamination-level guard.

## Main declarations

* `ProbabilityTheory.measureReal_not_mem_trimSCGoodSet_le`,
  `ProbabilityTheory.measureReal_abs_trimmedMeanSC_sub_gt_le`: high-probability good-set
  membership and sub-Gaussian concentration under strong contamination.
* `ProbabilityTheory.measureReal_not_mem_trimHuberGoodSet_le`,
  `ProbabilityTheory.measureReal_abs_trimmedMeanHuber_sub_gt_le`: high-probability good-set
  membership and sub-Gaussian concentration under random Huber contamination.
* `ProbabilityTheory.exists_counterexample_trimmedMean_breakdown`: breakdown-point
  counterexample for the unguarded Huber-contamination trimmed mean bound.

## References

* Sreejeet Maity, Aritra Mitra, *Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal
  Rates*, arXiv:2509.08933 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private quantile and union-bound helpers -/

section Helpers

private lemma identDistrib_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {Y X₀ : Ω → α} (h : IdentDistrib Y X₀ P P)
    {s : Set α} (hs : MeasurableSet s) :
    P.real {ω | Y ω ∈ s} = P.real {ω | X₀ ω ∈ s} := by
  simp only [measureReal_def]
  rw [show {ω | Y ω ∈ s} = Y ⁻¹' s from rfl, show {ω | X₀ ω ∈ s} = X₀ ⁻¹' s from rfl,
    h.measure_mem_eq hs]

private lemma measureReal_lt_quantile_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu0 : 0 < u) : P.real {ω | X₀ ω < (P.map X₀).quantile u} ≤ u := by
  have : IsProbabilityMeasure (P.map X₀) :=
    ⟨by rw [Measure.map_apply hX₀ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h := Measure.measureReal_Iio_quantile_le (P.map X₀) hu0
  rwa [measureReal_def, Measure.map_apply hX₀ measurableSet_Iio] at h

private lemma le_measureReal_le_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu1 : u < 1) : u ≤ P.real {ω | X₀ ω ≤ (P.map X₀).quantile u} := by
  have h := Measure.le_cdf_quantile (P.map X₀) hu1
  rwa [cdf_eq_real, measureReal_def, Measure.map_apply hX₀ measurableSet_Iic] at h

private lemma one_sub_le_measureReal_quantile_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu0 : 0 < u) : 1 - u ≤ P.real {ω | (P.map X₀).quantile u ≤ X₀ ω} := by
  have hc : {ω | (P.map X₀).quantile u ≤ X₀ ω} = {ω | X₀ ω < (P.map X₀).quantile u}ᶜ := by
    ext ω; simp
  have hs : MeasurableSet {ω | X₀ ω < (P.map X₀).quantile u} := hX₀ measurableSet_Iio
  have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
  rw [hc, measureReal_compl (μ := P) hs, hP1]
  linarith [measureReal_lt_quantile_le (P := P) hX₀ hu0]

private lemma measureReal_quantile_lt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu1 : u < 1) : P.real {ω | (P.map X₀).quantile u < X₀ ω} ≤ 1 - u := by
  have hc : {ω | (P.map X₀).quantile u < X₀ ω} = {ω | X₀ ω ≤ (P.map X₀).quantile u}ᶜ := by
    ext ω; simp
  have hs : MeasurableSet {ω | X₀ ω ≤ (P.map X₀).quantile u} := hX₀ measurableSet_Iic
  have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
  rw [hc, measureReal_compl (μ := P) hs, hP1]
  linarith [le_measureReal_le_quantile (P := P) hX₀ hu1]

private lemma exp_neg_mul_le_div_16 {c x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h : 2 * Real.log (4 / δ) ≤ c * x) : Real.exp (-(c * x)) ≤ δ / 16 := by
  have hlog16 : Real.log (16 / δ) ≤ 2 * Real.log (4 / δ) := by
    have h16_le : (16 : ℝ) / δ ≤ (4 / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
      nlinarith [mul_nonneg hδ0.le (sub_nonneg.mpr hδ1)]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) h16_le
  calc Real.exp (-(c * x))
      ≤ Real.exp (-Real.log (16 / δ)) := Real.exp_le_exp.mpr (neg_le_neg (hlog16.trans h))
    _ = (Real.exp (Real.log (16 / δ)))⁻¹ := Real.exp_neg _
    _ = δ / 16 := by rw [Real.exp_log (by positivity), inv_div]

private lemma card_filter_not_lt_eq {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ f i).card =
      n - (Finset.univ.filter fun i : Fin n ↦ f i < a).card := by
  have hc : (Finset.univ.filter fun i : Fin n ↦ a ≤ f i) =
      Finset.univ.filter fun i : Fin n ↦ ¬ (f i < a) := by ext i; simp [not_lt]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ f i < a)
  rw [Finset.card_univ, Fintype.card_fin] at hsum; rw [hc]; omega

private lemma two_le_of_log_div_le {M : ℕ} (hM : 0 < M) {c δ : ℝ} (hc : 1 ≤ c)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : c * Real.log (4 / δ) / M ≤ 1 / 4) : 2 ≤ M := by
  by_contra hlt; have hM1 : M = 1 := by omega
  have hM_real : (M : ℝ) = 1 := by exact_mod_cast hM1
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg]
    have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hneg)
  have hexp4 : Real.exp 1 < 4 := by
    have hlt_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 :=
      mul_lt_mul hexp_half hexp_half.le (Real.exp_pos _) (by norm_num)
    calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      _ < 2 * 2 := hlt_sq
      _ = 4 := by norm_num
  have hlog1 : 1 < Real.log (4 / δ) := by
    have h4δ : (4 : ℝ) < 4 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) hexp4
      _ < Real.log (4 / δ) := Real.log_lt_log (by norm_num) h4δ
  rw [hM_real, div_one] at h; nlinarith

end Helpers

/-! ### High-probability concentration under strong and Huber contamination -/

section Concentration

private lemma measure_mem_and_not_mem_le_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V P)
    {G₁ : Set α} {G₂ : Set (α × β)} (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    {c : ℝ≥0∞} (hcond : ∀ y ∈ G₁, P {ω | (y, V ω) ∉ G₂} ≤ c) :
    P {ω | U ω ∈ G₁ ∧ (U ω, V ω) ∉ G₂} ≤ c := by
  let E : Set (α × β) := {p | p.1 ∈ G₁ ∧ p ∉ G₂}
  have hE_meas : MeasurableSet E := (hG₁.preimage measurable_fst).inter hG₂.compl
  have hev_eq : {ω | U ω ∈ G₁ ∧ (U ω, V ω) ∉ G₂} = (fun ω ↦ (U ω, V ω)) ⁻¹' E := rfl
  rw [hev_eq, ← Measure.map_apply (hU.prodMk hV) hE_meas,
    hind.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, Measure.prod_apply hE_meas]
  have hint_le : ∫⁻ y, (P.map V) (Prod.mk y ⁻¹' E) ∂(P.map U) ≤ ∫⁻ _y, c ∂(P.map U) := by
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ G₁
    · have hpre : Prod.mk y ⁻¹' E = {z | (y, z) ∉ G₂} := by ext z; simp [E, hy]
      have hmeas_z : MeasurableSet {z | (y, z) ∉ G₂} :=
        hG₂.compl.preimage measurable_prodMk_left
      rw [hpre, Measure.map_apply hV hmeas_z]; exact hcond y hy
    · have hpre : Prod.mk y ⁻¹' E = ∅ := by ext z; simp [E, hy]
      rw [hpre, measure_empty]; exact bot_le
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hU MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  simpa [lintegral_const, measure_univ] using hint_le

private lemma measure_orderStatistic_quartet_bad_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K₁ m k : ℕ} (hM : 0 < M) (hM_le_3K₁ : M ≤ 3 * K₁)
    {η δ ζ : ℝ} (hη : 0 ≤ η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h12η : 12 * η ≤ ζ) (h128 : 128 * Real.log (4 / δ) / M ≤ ζ) (hζ0 : 0 < ζ) (hζ : ζ ≤ 1 / 4)
    (hm_eq : m = Nat.floor (ζ * K₁)) (hk_eq : k = Nat.floor (η * M)) (hkm : k ≤ m)
    {iaL iaU ibL ibU : Fin K₁} (hiaL : iaL.val = m - k) (hiaU : iaU.val = m + k)
    (hibL : ibL.val = K₁ - 1 - m - k) (hibU : ibU.val = K₁ - 1 - m + k)
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {Y : Fin K₁ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y P)
    (hidentY : ∀ i, IdentDistrib (Y i) X₀ P P)
    {Y_vec : Ω → Fin K₁ → ℝ} (hY_vec_eq : Y_vec = fun ω i ↦ Y i ω) :
    let q₁ := (P.map X₀).quantile (ζ / 4)
    let q₂ := (P.map X₀).quantile (2 * ζ)
    let q₃ := (P.map X₀).quantile (1 - 2 * ζ)
    let q₄ := (P.map X₀).quantile (1 - ζ / 4)
    P {ω | ¬ (q₁ ≤ TauCeti.orderStatistic iaL (Y_vec ω) ∧
        TauCeti.orderStatistic iaU (Y_vec ω) ≤ q₂ ∧
        q₃ ≤ TauCeti.orderStatistic ibL (Y_vec ω) ∧
        TauCeti.orderStatistic ibU (Y_vec ω) ≤ q₄)} ≤ ENNReal.ofReal (δ / 4) := by
  intro q₁ q₂ q₃ q₄
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hiaU_lt : iaU.val < K₁ := iaU.isLt
  have hK₁_M : (M : ℝ) / 3 ≤ K₁ := by
    have : (M : ℝ) ≤ 3 * K₁ := by exact_mod_cast hM_le_3K₁
    linarith
  have hK₁ζ : 128 / 3 * Real.log (4 / δ) ≤ K₁ * ζ := by
    calc 128 / 3 * Real.log (4 / δ) = ((M : ℝ) / 3) * (128 * Real.log (4 / δ) / M) := by
          have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; field_simp
      _ ≤ K₁ * ζ := mul_le_mul hK₁_M h128 (by positivity) (Nat.cast_nonneg K₁)
  have hk_ub : (k : ℝ) ≤ (1 / 4 : ℝ) * (K₁ * ζ) := by
    have hM_le : (M : ℝ) ≤ 3 * (K₁ : ℝ) := by exact_mod_cast hM_le_3K₁
    calc (k : ℝ) ≤ η * M := hk_eq ▸ Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg M))
      _ ≤ η * (3 * K₁) := mul_le_mul_of_nonneg_left hM_le hη
      _ = (1 / 4 : ℝ) * (K₁ * (12 * η)) := by ring
      _ ≤ (1 / 4 : ℝ) * (K₁ * ζ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h12η (Nat.cast_nonneg K₁)) (by norm_num)
  have hm_gt : (K₁ : ℝ) * ζ - 1 < (m : ℝ) := by
    rw [hm_eq, mul_comm (K₁ : ℝ) ζ]; exact Nat.sub_one_lt_floor (ζ * K₁)
  have hm_le : (m : ℝ) ≤ (K₁ : ℝ) * ζ := by
    rw [hm_eq, mul_comm (K₁ : ℝ) ζ]; exact Nat.floor_le (mul_nonneg hζ0.le (Nat.cast_nonneg K₁))
  have hexp_14 : Real.exp (-((1 / 4 : ℝ) * K₁ * ζ) ^ 2 /
      (2 * ((K₁ : ℝ) * (ζ / 4) + ((1 / 4 : ℝ) * K₁ * ζ) / 3))) ≤ δ / 16 := by
    have hrat : ((1 / 4 : ℝ) * K₁ * ζ) ^ 2 /
        (2 * ((K₁ : ℝ) * (ζ / 4) + ((1 / 4 : ℝ) * K₁ * ζ) / 3)) = (3 / 32 : ℝ) * (K₁ * ζ) := by
      field_simp; ring
    rw [neg_div, hrat]; exact exp_neg_mul_le_div_16 hδ0 hδ1.le (by linarith)
  have hexp_34 : Real.exp (-(3 / 104 : ℝ) * ((K₁ : ℝ) * (2 * ζ))) ≤ δ / 16 := by
    have hrat : (3 / 104 : ℝ) * ((K₁ : ℝ) * (2 * ζ)) = (3 / 52 : ℝ) * (K₁ * ζ) := by ring
    rw [neg_mul, hrat]; exact exp_neg_mul_le_div_16 hδ0 hδ1.le (by linarith)
  let aL : (Fin K₁ → ℝ) → ℝ := TauCeti.orderStatistic iaL
  let aU : (Fin K₁ → ℝ) → ℝ := TauCeti.orderStatistic iaU
  let bL : (Fin K₁ → ℝ) → ℝ := TauCeti.orderStatistic ibL
  let bU : (Fin K₁ → ℝ) → ℝ := TauCeti.orderStatistic ibU
  have hE1 : P.real {ω | aL (Y_vec ω) < q₁} ≤ δ / 16 := by
    have hpY : ∀ i, P.real {ω | Y i ω ∈ Iio q₁} ≤ ζ / 4 := fun i ↦ by
      rw [identDistrib_measureReal_preimage (hidentY i) measurableSet_Iio]
      exact measureReal_lt_quantile_le hX₀ (by positivity)
    have hbern := measureReal_sum_indicator_ge_le hindepY hY_meas (fun _ ↦ measurableSet_Iio)
      hpY (by positivity : 0 ≤ (1 / 4 : ℝ) * K₁ * ζ)
    have hev : {ω | aL (Y_vec ω) < q₁} ⊆
        {ω | (K₁ : ℝ) * (ζ / 4) + (1 / 4 : ℝ) * K₁ * ζ ≤
          ∑ i : Fin K₁, if Y i ω ∈ Iio q₁ then (1 : ℝ) else 0} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, aL, TauCeti.orderStatistic_lt_iff, hiaL] at hω ⊢
      have hω' : m - k < (Finset.univ.filter fun i : Fin K₁ ↦ Y i ω < q₁).card := by
        simpa [hY_vec_eq] using hω
      have hcard_ge : ((m - k + 1 : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun i : Fin K₁ ↦ Y i ω < q₁).card : ℝ) := by exact_mod_cast hω'
      have hsub_ge : (m : ℝ) - k ≤ ((m - k : ℕ) : ℝ) := (Nat.cast_sub hkm).ge
      rw [show (∑ i : Fin K₁, if Y i ω < q₁ then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i : Fin K₁ ↦ Y i ω < q₁).card : ℝ) by simp [Finset.sum_boole]]
      push_cast at hcard_ge; linarith
    exact (measureReal_mono hev (measure_ne_top P _)).trans (hbern.trans hexp_14)
  have hE2 : P.real {ω | q₂ < aU (Y_vec ω)} ≤ δ / 16 := by
    have hpY : ∀ i, 2 * ζ ≤ P.real {ω | Y i ω ∈ Iic q₂} := fun i ↦ by
      rw [identDistrib_measureReal_preimage (hidentY i) measurableSet_Iic]
      exact le_measureReal_le_quantile hX₀ (by linarith)
    have hbern := measureReal_sum_indicator_le_three_quarters_le hindepY hY_meas
      (fun _ ↦ measurableSet_Iic) (by positivity : 0 ≤ 2 * ζ) hpY
    have hev : {ω | q₂ < aU (Y_vec ω)} ⊆
        {ω | ∑ i : Fin K₁, (if Y i ω ∈ Iic q₂ then (1 : ℝ) else 0) ≤
          (3 / 4 : ℝ) * (K₁ : ℝ) * (2 * ζ)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hω ⊢
      have hnot : ¬ (aU (Y_vec ω) ≤ q₂) := not_le.mpr hω
      rw [TauCeti.orderStatistic_le_iff, hiaU, not_lt] at hnot
      have hnot' : (Finset.univ.filter fun i : Fin K₁ ↦ Y i ω ≤ q₂).card ≤ m + k := by
        simpa [hY_vec_eq] using hnot
      have hcard_le : ((Finset.univ.filter fun i : Fin K₁ ↦ Y i ω ≤ q₂).card : ℝ) ≤
          ((m + k : ℕ) : ℝ) := by exact_mod_cast hnot'
      rw [Nat.cast_add] at hcard_le
      rw [show (∑ i : Fin K₁, if Y i ω ≤ q₂ then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i : Fin K₁ ↦ Y i ω ≤ q₂).card : ℝ) by simp [Finset.sum_boole]]
      linarith
    exact (measureReal_mono hev (measure_ne_top P _)).trans (hbern.trans hexp_34)
  have hE3 : P.real {ω | bL (Y_vec ω) < q₃} ≤ δ / 16 := by
    have hpY : ∀ i, 2 * ζ ≤ P.real {ω | Y i ω ∈ Ici q₃} := fun i ↦ by
      rw [identDistrib_measureReal_preimage (hidentY i) measurableSet_Ici]
      change 2 * ζ ≤ P.real {ω | q₃ ≤ X₀ ω}
      exact (by linarith : 2 * ζ ≤ 1 - (1 - 2 * ζ)).trans
        (one_sub_le_measureReal_quantile_le hX₀ (by linarith : 0 < 1 - 2 * ζ))
    have hbern := measureReal_sum_indicator_le_three_quarters_le hindepY hY_meas
      (fun _ ↦ measurableSet_Ici) (by positivity : 0 ≤ 2 * ζ) hpY
    have hev : {ω | bL (Y_vec ω) < q₃} ⊆
        {ω | ∑ i : Fin K₁, (if Y i ω ∈ Ici q₃ then (1 : ℝ) else 0) ≤
          (3 / 4 : ℝ) * (K₁ : ℝ) * (2 * ζ)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, bL, TauCeti.orderStatistic_lt_iff, hibL] at hω ⊢
      have hpart := card_filter_not_lt_eq (fun i : Fin K₁ ↦ Y i ω) q₃
      have hlt : K₁ - 1 - m - k < (Finset.univ.filter fun i : Fin K₁ ↦ Y i ω < q₃).card := by
        simpa [hY_vec_eq] using hω
      have hcard_real : ((Finset.univ.filter fun i : Fin K₁ ↦ q₃ ≤ Y i ω).card : ℝ) ≤ m + k := by
        exact_mod_cast (by omega : (Finset.univ.filter fun i : Fin K₁ ↦ q₃ ≤ Y i ω).card ≤ m + k)
      rw [show (∑ i : Fin K₁, if q₃ ≤ Y i ω then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i : Fin K₁ ↦ q₃ ≤ Y i ω).card : ℝ) by simp [Finset.sum_boole]]
      linarith
    exact (measureReal_mono hev (measure_ne_top P _)).trans (hbern.trans hexp_34)
  have hE4 : P.real {ω | q₄ < bU (Y_vec ω)} ≤ δ / 16 := by
    have hpY : ∀ i, P.real {ω | Y i ω ∈ Ioi q₄} ≤ ζ / 4 := fun i ↦ by
      rw [identDistrib_measureReal_preimage (hidentY i) measurableSet_Ioi]
      change P.real {ω | q₄ < X₀ ω} ≤ ζ / 4
      exact (measureReal_quantile_lt_le hX₀ (by linarith : 1 - ζ / 4 < 1)).trans (by linarith)
    have hbern := measureReal_sum_indicator_ge_le hindepY hY_meas (fun _ ↦ measurableSet_Ioi)
      hpY (by positivity : 0 ≤ (1 / 4 : ℝ) * K₁ * ζ)
    have hev : {ω | q₄ < bU (Y_vec ω)} ⊆
        {ω | (K₁ : ℝ) * (ζ / 4) + (1 / 4 : ℝ) * K₁ * ζ ≤
          ∑ i : Fin K₁, if Y i ω ∈ Ioi q₄ then (1 : ℝ) else 0} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hω ⊢
      have hnot : ¬ (bU (Y_vec ω) ≤ q₄) := not_le.mpr hω
      rw [TauCeti.orderStatistic_le_iff, hibU, not_lt] at hnot
      have hcard_le : (Finset.univ.filter fun i : Fin K₁ ↦ Y i ω ≤ q₄).card ≤ K₁ - 1 - m + k := by
        simpa [hY_vec_eq] using hnot
      have hpart := card_filter_not_lt_eq (fun i : Fin K₁ ↦ -Y i ω) (-q₄)
      have hfc1 : (Finset.univ.filter fun i : Fin K₁ ↦ -q₄ ≤ -Y i ω) =
          Finset.univ.filter fun i : Fin K₁ ↦ Y i ω ≤ q₄ := by ext i; simp
      have hfc2 : (Finset.univ.filter fun i : Fin K₁ ↦ -Y i ω < -q₄) =
          Finset.univ.filter fun i : Fin K₁ ↦ q₄ < Y i ω := by ext i; simp
      rw [hfc1, hfc2] at hpart
      have hcard_real : (m : ℝ) + 1 ≤
          ((Finset.univ.filter fun i : Fin K₁ ↦ q₄ < Y i ω).card : ℝ) + k := by
        exact_mod_cast
          (by omega : m + 1 ≤ (Finset.univ.filter fun i : Fin K₁ ↦ q₄ < Y i ω).card + k)
      rw [show (∑ i : Fin K₁, if q₄ < Y i ω then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i : Fin K₁ ↦ q₄ < Y i ω).card : ℝ) by simp [Finset.sum_boole]]
      linarith
    exact (measureReal_mono hev (measure_ne_top P _)).trans (hbern.trans hexp_14)
  have hsub : {ω | ¬ (q₁ ≤ aL (Y_vec ω) ∧ aU (Y_vec ω) ≤ q₂ ∧ q₃ ≤ bL (Y_vec ω) ∧
        bU (Y_vec ω) ≤ q₄)} ⊆
      ({ω | aL (Y_vec ω) < q₁} ∪ {ω | q₂ < aU (Y_vec ω)}) ∪
      ({ω | bL (Y_vec ω) < q₃} ∪ {ω | q₄ < bU (Y_vec ω)}) := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, not_and, not_le, Set.mem_union] at hω ⊢
    by_cases h1 : aL (Y_vec ω) < q₁
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : q₂ < aU (Y_vec ω)
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : bL (Y_vec ω) < q₃
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (hω (not_lt.mp h1) (not_lt.mp h2) (not_lt.mp h3)))
  have hreal : P.real {ω | ¬ (q₁ ≤ aL (Y_vec ω) ∧ aU (Y_vec ω) ≤ q₂ ∧ q₃ ≤ bL (Y_vec ω) ∧
      bU (Y_vec ω) ≤ q₄)} ≤ δ / 4 := by
    calc P.real {ω | ¬ (q₁ ≤ aL (Y_vec ω) ∧ aU (Y_vec ω) ≤ q₂ ∧ q₃ ≤ bL (Y_vec ω) ∧
          bU (Y_vec ω) ≤ q₄)}
        ≤ P.real (({ω | aL (Y_vec ω) < q₁} ∪ {ω | q₂ < aU (Y_vec ω)}) ∪
            ({ω | bL (Y_vec ω) < q₃} ∪ {ω | q₄ < bU (Y_vec ω)})) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real ({ω | aL (Y_vec ω) < q₁} ∪ {ω | q₂ < aU (Y_vec ω)}) +
            P.real ({ω | bL (Y_vec ω) < q₃} ∪ {ω | q₄ < bU (Y_vec ω)}) :=
          measureReal_union_le _ _
      _ ≤ (P.real {ω | aL (Y_vec ω) < q₁} + P.real {ω | q₂ < aU (Y_vec ω)}) +
            (P.real {ω | bL (Y_vec ω) < q₃} + P.real {ω | q₄ < bU (Y_vec ω)}) :=
          add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
      _ ≤ (δ / 16 + δ / 16) + (δ / 16 + δ / 16) := by linarith
      _ = δ / 4 := by ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; exact ENNReal.ofReal_le_ofReal hreal

private lemma measure_not_mem_trimSCGoodSet_le_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 0 < M) {η δ μ σ : ℝ}
    (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hζ : 12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4)
    {X : Fin M → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hM⟩) P P)
    (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2) :
    P {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M η δ μ σ} ≤ ENNReal.ofReal δ := by
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hM2 : 2 ≤ M := two_le_of_log_div_le hM (c := 128) (by norm_num) hδ0 hδ1 (by linarith)
  set K₁ := M / 2; set K₂ := M - M / 2
  have hK₁ : 0 < K₁ := Nat.div_pos hM2 (by norm_num); have hK₂ : 0 < K₂ := by omega
  set ζ := 12 * η + 128 * Real.log (4 / δ) / M
  have h12η : 12 * η ≤ ζ := by
    have h0 : 0 ≤ 128 * Real.log (4 / δ) / M := by positivity
    dsimp [ζ]; linarith
  have hζ0 : 0 < ζ := by have : (0 : ℝ) < M := Nat.cast_pos.mpr hM; positivity
  obtain ⟨hkm, hmk_lt, _, hmk_top⟩ := trimLowerIdx_margin_bounds hM2 hη h12η hζ
  set m := (trimLowerIdx K₁ hK₁ ζ).val; set k := Nat.floor (η * M)
  have hmin1 : min (m + k) (K₁ - 1) = m + k := min_eq_left hmk_lt
  have hmin2 : min (K₁ - 1 - m + k) (K₁ - 1) = K₁ - 1 - m + k := min_eq_left hmk_top
  set X₀ := X ⟨0, hM⟩
  have hX₀ : Measurable X₀ := hX ⟨0, hM⟩; have hL2₀ : MemLp X₀ 2 P := hL2 ⟨0, hM⟩
  have hmean₀ : ∫ ω, X₀ ω ∂P = μ := hmean ⟨0, hM⟩
  have hvar₀ : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2 := hvar ⟨0, hM⟩
  set ν := P.map X₀
  set q₁ := ν.quantile (ζ / 4); set q₂ := ν.quantile (2 * ζ)
  set q₃ := ν.quantile (1 - 2 * ζ); set q₄ := ν.quantile (1 - ζ / 4)
  have hq₁_lb : μ - (5 / 2 : ℝ) * σ / Real.sqrt ζ ≤ q₁ :=
    quantile_lower_outer_ge hX₀ hL2₀ hσ hvar₀ hζ0 hζ
  have hq₂_ub : q₂ ≤ μ + 2 * Real.sqrt 2 * σ * Real.sqrt ζ :=
    quantile_lower_inner_le hX₀ hL2₀ hσ hmean₀ hvar₀ hζ0 hζ
  have hq₃_lb : μ - 2 * Real.sqrt 2 * σ * Real.sqrt ζ ≤ q₃ :=
    quantile_upper_inner_ge hX₀ hL2₀ hσ hmean₀ hvar₀ hζ0 hζ
  have hq₄_ub : q₄ ≤ μ + (5 / 2 : ℝ) * σ / Real.sqrt ζ :=
    quantile_upper_outer_le hX₀ hL2₀ hσ hvar₀ hζ0 hζ
  let fY : Fin K₁ → Fin M := fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self M 2)⟩
  have hfZ_lt : ∀ j : Fin K₂, K₁ + j.val < M := fun j ↦ by have := j.isLt; omega
  let fZ : Fin K₂ → Fin M := fun j ↦ ⟨K₁ + j.val, hfZ_lt j⟩
  let Y : Fin K₁ → Ω → ℝ := fun i ↦ X (fY i)
  let Z : Fin K₂ → Ω → ℝ := fun j ↦ X (fZ j)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hX (fY i)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hX (fZ j)
  have hindepY : iIndepFun Y P :=
    hindep.precomp (g := fY)
      (fun _ _ h ↦ Fin.ext (by have h1 := congrArg Fin.val h; dsimp [fY] at h1; omega))
  have hindepZ : iIndepFun Z P :=
    hindep.precomp (g := fZ)
      (fun _ _ h ↦ Fin.ext (by have h1 := congrArg Fin.val h; dsimp [fZ] at h1; omega))
  have hidentY : ∀ i, IdentDistrib (Y i) X₀ P P := fun i ↦ hident (fY i)
  have hidentZ : ∀ j, IdentDistrib (Z j) X₀ P P := fun j ↦ hident (fZ j)
  let Y_vec : Ω → Fin K₁ → ℝ := fun ω ↦ firstHalfSample (fun i ↦ X i ω)
  let Z_vec : Ω → Fin K₂ → ℝ := fun ω ↦ secondHalfSample (fun i ↦ X i ω)
  have hY_vec_eq : Y_vec = fun ω i ↦ Y i ω := by
    ext ω i; simp [Y_vec, Y, fY]
  have hZ_vec_eq : Z_vec = fun ω j ↦ Z j ω := by
    ext ω j; simp [Z_vec, Z, fZ]; rfl
  have hY_vec : Measurable Y_vec := by
    rw [hY_vec_eq]; exact measurable_pi_iff.2 fun i ↦ hY_meas i
  have hZ_vec : Measurable Z_vec := by
    rw [hZ_vec_eq]; exact measurable_pi_iff.2 fun j ↦ hZ_meas j
  have hYZ : IndepFun Y_vec Z_vec P := by
    let S₁ : Set (Fin M) := {i | i.val < K₁}; let S₂ : Set (Fin M) := {i | K₁ ≤ i.val}
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_left.2 fun i (hi₁ : i.val < K₁) (hi₂ : K₁ ≤ i.val) ↦ not_lt.2 hi₂ hi₁
    have hU : Measurable[TauCeti.Probability.blockSigma X S₁] Y_vec := by
      rw [hY_vec_eq]
      exact (@measurable_pi_iff Ω (Fin K₁) (fun _ ↦ ℝ)
        (TauCeti.Probability.blockSigma X S₁) _ (fun ω i ↦ Y i ω)).2 fun i ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := S₁) (i := fY i) i.isLt
    have hV : Measurable[TauCeti.Probability.blockSigma X S₂] Z_vec := by
      rw [hZ_vec_eq]
      exact (@measurable_pi_iff Ω (Fin K₂) (fun _ ↦ ℝ)
        (TauCeti.Probability.blockSigma X S₂) _ (fun ω j ↦ Z j ω)).2 fun j ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := S₂) (i := fZ j)
          (Nat.le_add_right K₁ j.val)
    exact TauCeti.Probability.indepFun_of_measurable_blockSigma
      (hindep.precomp Subtype.val_injective) (fun i _ ↦ hX i) hdisj hU hV
  let aL : (Fin K₁ → ℝ) → ℝ := fun y ↦ TauCeti.orderStatistic ⟨m - k, by omega⟩ y
  let aU : (Fin K₁ → ℝ) → ℝ :=
    fun y ↦ TauCeti.orderStatistic ⟨min (m + k) (K₁ - 1), by omega⟩ y
  let bL : (Fin K₁ → ℝ) → ℝ := fun y ↦ TauCeti.orderStatistic ⟨K₁ - 1 - m - k, by omega⟩ y
  let bU : (Fin K₁ → ℝ) → ℝ :=
    fun y ↦ TauCeti.orderStatistic ⟨min (K₁ - 1 - m + k) (K₁ - 1), by omega⟩ y
  let G₁ : Set (Fin K₁ → ℝ) := {y | q₁ ≤ aL y ∧ aU y ≤ q₂ ∧ q₃ ≤ bL y ∧ bU y ≤ q₄}
  have hG₁_meas : MeasurableSet G₁ := by
    have haL : Measurable aL := TauCeti.measurable_orderStatistic _
    have haU : Measurable aU := TauCeti.measurable_orderStatistic _
    have hbL : Measurable bL := TauCeti.measurable_orderStatistic _
    have hbU : Measurable bU := TauCeti.measurable_orderStatistic _
    have hG₁_eq : G₁ = {y | q₁ ≤ aL y} ∩ ({y | aU y ≤ q₂} ∩ ({y | q₃ ≤ bL y} ∩ {y | bU y ≤ q₄})) :=
      rfl
    rw [hG₁_eq]
    exact (measurableSet_le measurable_const haL).inter
      ((measurableSet_le haU measurable_const).inter
        ((measurableSet_le measurable_const hbL).inter (measurableSet_le hbU measurable_const)))
  have hY_bad : P {ω | Y_vec ω ∉ G₁} ≤ ENNReal.ofReal (δ / 4) :=
    measure_orderStatistic_quartet_bad_le hM (by omega) hη hδ0 hδ1 h12η
      (by dsimp [ζ]; linarith) hζ0 hζ
      (trimLowerIdx_val_eq_floor hK₁ hζ0.le (hζ.trans_lt (by norm_num))) rfl hkm
      rfl hmin1 rfl hmin2 hX₀ hY_meas hindepY hidentY hY_vec_eq
  let avg : ℝ → ℝ → (Fin K₂ → ℝ) → ℝ :=
    fun a b w ↦ ((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (w j)
  let G₂ : Set ((Fin K₁ → ℝ) × (Fin K₂ → ℝ)) :=
    {p | |avg (aL p.1) (bL p.1) p.2 - μ| ≤ (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ ∧
         |avg (aU p.1) (bU p.1) p.2 - μ| ≤ (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ}
  have hG₂_meas : MeasurableSet G₂ := by
    have haL : Measurable (fun p : (Fin K₁ → ℝ) × (Fin K₂ → ℝ) ↦ aL p.1) :=
      (TauCeti.measurable_orderStatistic _).comp measurable_fst
    have haU : Measurable (fun p : (Fin K₁ → ℝ) × (Fin K₂ → ℝ) ↦ aU p.1) :=
      (TauCeti.measurable_orderStatistic _).comp measurable_fst
    have hbL : Measurable (fun p : (Fin K₁ → ℝ) × (Fin K₂ → ℝ) ↦ bL p.1) :=
      (TauCeti.measurable_orderStatistic _).comp measurable_fst
    have hbU : Measurable (fun p : (Fin K₁ → ℝ) × (Fin K₂ → ℝ) ↦ bU p.1) :=
      (TauCeti.measurable_orderStatistic _).comp measurable_fst
    have havgL :
        Measurable (fun p : (Fin K₁ → ℝ) × (Fin K₂ → ℝ) ↦ avg (aL p.1) (bL p.1) p.2) :=
      Measurable.const_mul (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.clipInterval haL hbL ((measurable_pi_apply j).comp measurable_snd)) _
    have havgU :
        Measurable (fun p : (Fin K₁ → ℝ) × (Fin K₂ → ℝ) ↦ avg (aU p.1) (bU p.1) p.2) :=
      Measurable.const_mul (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.clipInterval haU hbU ((measurable_pi_apply j).comp measurable_snd)) _
    exact (measurableSet_le (continuous_abs.measurable.comp (havgL.sub_const μ))
      measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (havgU.sub_const μ)) measurable_const)
  have hM_le_2K₂ : (M : ℝ) ≤ 2 * (K₂ : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * K₂)
  have hPq₂_lt : P.real {ω | X₀ ω < q₂} ≤ 2 * ζ :=
    measureReal_lt_quantile_le hX₀ (by positivity : 0 < 2 * ζ)
  have hPq₃_gt : P.real {ω | q₃ < X₀ ω} ≤ 2 * ζ := by
    linarith [measureReal_quantile_lt_le (P := P) hX₀ (by linarith : 1 - 2 * ζ < 1)]
  have h_arm : ∀ a b, a ≤ b → q₁ ≤ a → a ≤ q₂ → q₃ ≤ b → b ≤ q₄ →
      P.real {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
        |avg a b (Z_vec ω) - μ|} ≤ δ / 8 := fun a b hab h1 h2 h3 h4 ↦ by
    have hres := measureReal_abs_avg_clipInterval_sub_gt_le hK₂ hM hM_le_2K₂ hX₀ hL2₀
      hindepZ hZ_meas hidentZ hσ hδ0 hδ1 (by linarith) hζ hmean₀ hvar₀
      hab h1 h2 h3 h4 hq₁_lb hq₂_ub hq₃_lb hq₄_ub hPq₂_lt hPq₃_gt
    simpa [avg, hZ_vec_eq] using hres
  have hcond_fiber : ∀ y ∈ G₁, P {ω | (y, Z_vec ω) ∉ G₂} ≤ ENNReal.ofReal (δ / 4) := by
    rintro y ⟨hq₁aL, haUq₂, hq₃bL, hbUq₄⟩
    have haL_le_aU : aL y ≤ aU y := by
      dsimp only [aL, aU]; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort y (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    have haU_le_bL : aU y ≤ bL y := by
      dsimp only [aU, bL]; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort y (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    have hbL_le_bU : bL y ≤ bU y := by
      dsimp only [bL, bU]; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort y (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    have hL_prob := h_arm (aL y) (bL y) (haL_le_aU.trans haU_le_bL) hq₁aL
      (haL_le_aU.trans haUq₂) hq₃bL (hbL_le_bU.trans hbUq₄)
    have hU_prob := h_arm (aU y) (bU y) (haU_le_bL.trans hbL_le_bU) (hq₁aL.trans haL_le_aU)
      haUq₂ (hq₃bL.trans hbL_le_bU) hbUq₄
    have hsub : {ω | (y, Z_vec ω) ∉ G₂} ⊆
        {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ < |avg (aL y) (bL y) (Z_vec ω) - μ|} ∪
        {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
          |avg (aU y) (bU y) (Z_vec ω) - μ|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, G₂, not_and, not_le, Set.mem_union] at hω ⊢
      by_cases h1 : (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
          |avg (aL y) (bL y) (Z_vec ω) - μ|
      · exact Or.inl h1
      · exact Or.inr (hω (not_lt.mp h1))
    have hreal : P.real {ω | (y, Z_vec ω) ∉ G₂} ≤ δ / 4 := by
      calc P.real {ω | (y, Z_vec ω) ∉ G₂}
          ≤ P.real ({ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
                |avg (aL y) (bL y) (Z_vec ω) - μ|} ∪
              {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
                |avg (aU y) (bU y) (Z_vec ω) - μ|}) :=
            measureReal_mono hsub (measure_ne_top P _)
        _ ≤ P.real {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
                |avg (aL y) (bL y) (Z_vec ω) - μ|} +
              P.real {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
                |avg (aU y) (bU y) (Z_vec ω) - μ|} :=
            measureReal_union_le _ _
        _ ≤ δ / 8 + δ / 8 := add_le_add hL_prob hU_prob
        _ = δ / 4 := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; exact ENNReal.ofReal_le_ofReal hreal
  have hYZ_bad : P {ω | Y_vec ω ∈ G₁ ∧ (Y_vec ω, Z_vec ω) ∉ G₂} ≤ ENNReal.ofReal (δ / 4) :=
    measure_mem_and_not_mem_le_of_indepFun hY_vec hZ_vec hYZ hG₁_meas hG₂_meas hcond_fiber
  have hgood_sub : {ω | Y_vec ω ∈ G₁ ∧ (Y_vec ω, Z_vec ω) ∈ G₂} ⊆
      {ω | (fun i ↦ X i ω) ∈ trimSCGoodSet M η δ μ σ} := by
    rintro ω ⟨⟨hq₁aL, haUq₂, hq₃bL, hbUq₄⟩, hG₂L, hG₂U⟩
    rw [Set.mem_ofPred_eq, mem_trimSCGoodSet_iff]
    have hsum5 : (5 / 2 : ℝ) * σ / Real.sqrt ζ + (5 / 2 : ℝ) * σ / Real.sqrt ζ =
        5 * σ / Real.sqrt ζ := by ring
    have hwidth : bU (Y_vec ω) - aL (Y_vec ω) ≤ 5 * σ / Real.sqrt ζ := by linarith
    exact ⟨hM2, hη, hσ, hδ0, hδ1, hζ, hwidth, hG₂L, hG₂U⟩
  have htotal_sub : {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M η δ μ σ} ⊆
      {ω | Y_vec ω ∉ G₁} ∪ {ω | Y_vec ω ∈ G₁ ∧ (Y_vec ω, Z_vec ω) ∉ G₂} := fun ω hω ↦ by
    by_cases hy : Y_vec ω ∈ G₁
    · exact Or.inr ⟨hy, fun hG₂ ↦ hω (hgood_sub ⟨hy, hG₂⟩)⟩
    · exact Or.inl hy
  calc P {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M η δ μ σ}
      ≤ P ({ω | Y_vec ω ∉ G₁} ∪ {ω | Y_vec ω ∈ G₁ ∧ (Y_vec ω, Z_vec ω) ∉ G₂}) :=
        measure_mono htotal_sub
    _ ≤ P {ω | Y_vec ω ∉ G₁} + P {ω | Y_vec ω ∈ G₁ ∧ (Y_vec ω, Z_vec ω) ∉ G₂} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := add_le_add hY_bad hYZ_bad
    _ = ENNReal.ofReal (δ / 4 + δ / 4) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)

/-- High-probability good-set membership under strong contamination. -/
theorem measureReal_not_mem_trimSCGoodSet_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 0 < M) {η δ μ σ : ℝ}
    (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hζ : 12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4)
    {X : Fin M → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hM⟩) P P)
    (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2) :
    P.real {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M η δ μ σ} ≤ δ := by
  let X' : Fin M → Ω → ℝ := fun i ↦ (hL2 i).aestronglyMeasurable.mk (X i)
  have hX'meas : ∀ i, Measurable (X' i) :=
    fun i ↦ (hL2 i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hXae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hL2 i).aestronglyMeasurable.ae_eq_mk
  have hindep' : iIndepFun X' P := hindep.congr hXae
  have hident' : ∀ i, IdentDistrib (X' i) (X' ⟨0, hM⟩) P P := fun i ↦
    ((IdentDistrib.of_ae_eq (hL2 i).aestronglyMeasurable.aemeasurable (hXae i)).symm.trans
      (hident i)).trans
      (IdentDistrib.of_ae_eq (hL2 ⟨0, hM⟩).aestronglyMeasurable.aemeasurable (hXae ⟨0, hM⟩))
  have hL2' : ∀ i, MemLp (X' i) 2 P := fun i ↦ (hL2 i).ae_eq (hXae i)
  have hmean' : ∀ i, ∫ ω, X' i ω ∂P = μ := fun i ↦
    (integral_congr_ae (hXae i)).symm.trans (hmean i)
  have hvar' : ∀ i, ∫ ω, (X' i ω - μ) ^ 2 ∂P ≤ σ ^ 2 := fun i ↦ by
    have hsq : (fun ω ↦ (X i ω - μ) ^ 2) =ᵐ[P] (fun ω ↦ (X' i ω - μ) ^ 2) := by
      filter_upwards [hXae i] with ω hω; simp [hω]
    rw [← integral_congr_ae hsq]; exact hvar i
  have hmeas_le := measure_not_mem_trimSCGoodSet_le_of_measurable hM hη hσ hδ0 hδ1 hζ
    hX'meas hindep' hident' hL2' hmean' hvar'
  have hcongr : P {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M η δ μ σ} =
      P {ω | (fun i ↦ X' i ω) ∉ trimSCGoodSet M η δ μ σ} := by
    refine measure_congr ?_
    filter_upwards [ae_all_iff.mpr hXae] with ω hω; simp [funext hω]
  rw [measureReal_def, hcongr]
  exact ENNReal.toReal_le_of_le_ofReal hδ0.le hmeas_le

/-- Non-asymptotic sub-Gaussian concentration of `ProbabilityTheory.trimmedMeanSC` under strong
adversarial contamination. -/
theorem measureReal_abs_trimmedMeanSC_sub_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 0 < M) {η δ μ σ : ℝ}
    (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hζ : 12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4)
    {X : Fin M → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hM⟩) P P)
    (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    {XTilde : Fin M → Ω → ℝ}
    (hdiff : ∀ ω, ((Finset.univ.filter fun i ↦ XTilde i ω ≠ X i ω).card : ℝ) ≤ η * M) :
    P.real {ω | trimmedMeanSCConst * σ * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) <
      |trimmedMeanSC (12 * η + 128 * Real.log (4 / δ) / M)
        (fun i ↦ XTilde i ω) - μ|} ≤ δ := by
  have hsub : {ω | trimmedMeanSCConst * σ * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) <
      |trimmedMeanSC (12 * η + 128 * Real.log (4 / δ) / M) (fun i ↦ XTilde i ω) - μ|} ⊆
      {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M η δ μ σ} := fun ω hω hx ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    exact hω.not_ge (abs_trimmedMeanSC_sub_le_of_mem_trimSCGoodSet hx (hdiff ω))
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_not_mem_trimSCGoodSet_le hM hη hσ hδ0 hδ1 hζ hindep hident hL2 hmean hvar)

/-- High-probability good-set membership under random Huber contamination. -/
theorem measureReal_not_mem_trimHuberGoodSet_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 0 < M) {ε δ μ σ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ) / M ≤ 1 / 4)
    {X : Fin M → Ω → ℝ} (hindepX : iIndepFun X P)
    (hidentX : ∀ i, IdentDistrib (X i) (X ⟨0, hM⟩) P P)
    (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    {B : Fin M → Ω → Bool} (hindepB : iIndepFun B P)
    (hBmeas : ∀ i, Measurable (B i))
    (hBprob : ∀ i, P.real {ω | B i ω = true} = ε) :
    P.real {ω | (fun i ↦ X i ω, fun i ↦ B i ω) ∉ trimHuberGoodSet M ε δ μ σ} ≤ δ := by
  have hlog4_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hlog48 : Real.log (4 / δ) ≤ Real.log (8 / δ) :=
    Real.log_le_log (div_pos (by norm_num) hδ0) (by gcongr; norm_num)
  set εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
  have hεbar0 : 0 ≤ εbar := by positivity
  have h48 : (4 : ℝ) / (δ / 2) = 8 / δ := by ring
  have hζ_le : 12 * εbar + 128 * Real.log (4 / (δ / 2)) / M ≤ 1 / 4 := by
    rw [h48]
    have hdiv : Real.log (4 / δ) / (M : ℝ) ≤ Real.log (8 / δ) / M :=
      div_le_div_of_nonneg_right hlog48 (Nat.cast_nonneg M)
    have h1 : 12 * εbar + 128 * Real.log (8 / δ) / (M : ℝ) =
        18 * ε + 192 * (Real.log (4 / δ) / M) + 128 * (Real.log (8 / δ) / M) := by
      dsimp [εbar]; ring
    have h2 : 18 * ε + 320 * Real.log (8 / δ) / (M : ℝ) =
        18 * ε + 320 * (Real.log (8 / δ) / M) := by ring
    linarith
  have hSC := measureReal_not_mem_trimSCGoodSet_le hM hεbar0 hσ (by linarith : 0 < δ / 2)
    (by linarith : δ / 2 < 1) hζ_le hindepX hidentX hL2 hmean hvar
  set t := (1 / 2 : ℝ) * ε * M + 16 * Real.log (4 / δ)
  have ht0 : 0 ≤ t := by positivity
  have hbern := measureReal_sum_indicator_ge_le hindepB hBmeas
    (fun _ ↦ measurableSet_singleton true) (fun i ↦ (hBprob i).le) ht0
  have hev_B : {ω | εbar * M < ((Finset.univ.filter fun i ↦ B i ω = true).card : ℝ)} ⊆
      {ω | (M : ℝ) * ε + t ≤ ∑ i : Fin M, if B i ω ∈ ({true} : Set Bool) then (1 : ℝ) else 0} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hω ⊢
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      rw [show (∑ i : Fin M, if B i ω = true then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i ↦ B i ω = true).card : ℝ) by simp [Finset.sum_boole]]
      have hεbarM : εbar * M = (M : ℝ) * ε + t := by dsimp [εbar, t]; field_simp; ring
      linarith
  have hexp_B : Real.exp (-t ^ 2 / (2 * ((M : ℝ) * ε + t / 3))) ≤ δ / 2 := by
    have hden_pos : 0 < 2 * ((M : ℝ) * ε + t / 3) := by positivity
    have hden_ub : 2 * ((M : ℝ) * ε + t / 3) ≤ (14 / 3 : ℝ) * t := by
      have hMε : (M : ℝ) * ε ≤ 2 * t := by dsimp [t]; linarith
      linarith
    have ht_pos : 0 < t := by positivity
    have hdiv14 : (3 / 14 : ℝ) * t = t ^ 2 / ((14 / 3 : ℝ) * t) := by field_simp
    have hexp_ge : Real.log (4 / δ) ≤ t ^ 2 / (2 * ((M : ℝ) * ε + t / 3)) := by
      calc Real.log (4 / δ) ≤ (3 / 14 : ℝ) * (16 * Real.log (4 / δ)) := by linarith
        _ ≤ (3 / 14 : ℝ) * t := by
            have : 16 * Real.log (4 / δ) ≤ t := by
              dsimp [t]; linarith [mul_nonneg hε (Nat.cast_nonneg M)]
            linarith
        _ = t ^ 2 / ((14 / 3 : ℝ) * t) := hdiv14
        _ ≤ t ^ 2 / (2 * ((M : ℝ) * ε + t / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_ub
    calc Real.exp (-t ^ 2 / (2 * ((M : ℝ) * ε + t / 3)))
        ≤ Real.exp (-Real.log (4 / δ)) := by
            rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ ≤ δ / 2 := by linarith
  have hB_bad : P.real {ω | εbar * M < ((Finset.univ.filter fun i ↦ B i ω = true).card : ℝ)} ≤
      δ / 2 := (measureReal_mono hev_B (measure_ne_top P _)).trans (hbern.trans hexp_B)
  have hsub : {ω | (fun i ↦ X i ω, fun i ↦ B i ω) ∉ trimHuberGoodSet M ε δ μ σ} ⊆
      {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M εbar (δ / 2) μ σ} ∪
      {ω | εbar * M < ((Finset.univ.filter fun i ↦ B i ω = true).card : ℝ)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_trimHuberGoodSet_iff, not_and, not_le, Set.mem_union] at hω ⊢
    by_cases hx : (fun i ↦ X i ω) ∈ trimSCGoodSet M εbar (δ / 2) μ σ
    · exact Or.inr (hω hε hx)
    · exact Or.inl hx
  calc P.real {ω | (fun i ↦ X i ω, fun i ↦ B i ω) ∉ trimHuberGoodSet M ε δ μ σ}
      ≤ P.real ({ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M εbar (δ / 2) μ σ} ∪
          {ω | εbar * M < ((Finset.univ.filter fun i ↦ B i ω = true).card : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | (fun i ↦ X i ω) ∉ trimSCGoodSet M εbar (δ / 2) μ σ} +
          P.real {ω | εbar * M < ((Finset.univ.filter fun i ↦ B i ω = true).card : ℝ)} :=
        measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hSC hB_bad
    _ = δ := by ring

/-- Non-asymptotic sub-Gaussian concentration of `ProbabilityTheory.trimmedMeanHuber` under Huber
contamination. -/
theorem measureReal_abs_trimmedMeanHuber_sub_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 0 < M) {ε δ μ σ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ) / M ≤ 1 / 4)
    {X : Fin M → Ω → ℝ} (hindepX : iIndepFun X P)
    (hidentX : ∀ i, IdentDistrib (X i) (X ⟨0, hM⟩) P P)
    (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    {B : Fin M → Ω → Bool} (hindepB : iIndepFun B P)
    (hBmeas : ∀ i, Measurable (B i))
    (hBprob : ∀ i, P.real {ω | B i ω = true} = ε)
    (Z : Fin M → Ω → ℝ) :
    P.real {ω | trimmedMeanHuberConst * σ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
      |trimmedMeanHuber ε δ (fun i ↦ if B i ω then Z i ω else X i ω) - μ|} ≤ δ := by
  have hsub : {ω | trimmedMeanHuberConst * σ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
      |trimmedMeanHuber ε δ (fun i ↦ if B i ω then Z i ω else X i ω) - μ|} ⊆
      {ω | (fun i ↦ X i ω, fun i ↦ B i ω) ∉ trimHuberGoodSet M ε δ μ σ} :=
    fun ω hω hxb ↦ by
      simp only [Set.mem_ofPred_eq] at hω
      exact hω.not_ge (abs_trimmedMeanHuber_sub_le_of_mem_trimHuberGoodSet hxb (fun i ↦ Z i ω))
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_not_mem_trimHuberGoodSet_le hM hε hσ hδ0 hδ1 hguard hindepX hidentX hL2 hmean hvar
      hindepB hBmeas hBprob)

end Concentration

/-! ### Breakdown-point counterexample -/

section Witnesses

private lemma integral_two_dirac {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal a • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal b • Measure.dirac (1 : ℝ)) = a * f 0 + b * f 1 := by
  have h1 : Integrable f (ENNReal.ofReal a • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal b • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    smul_eq_mul, smul_eq_mul]

/-- Breakdown-point counterexample for the unguarded Huber-contamination trimmed mean bound. -/
theorem exists_counterexample_trimmedMean_breakdown {C : ℝ} (hC : 1 ≤ C) :
    ∃ (ε : ℝ) (_ : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
      (δ : ℝ) (_ : δ ∈ Set.Ioo (0 : ℝ) 1)
      (M : ℕ) (_ : 2 ≤ M) (_ : 8 * Real.exp (-(M : ℝ) / 2) ≤ δ)
      (P₁ P₂ Q₁ Q₂ : Measure ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      let μ₁ := ∫ x, x ∂P₁; let σ₁ := Real.sqrt (∫ x, (x - μ₁) ^ 2 ∂P₁)
      let μ₂ := ∫ x, x ∂P₂; let σ₂ := Real.sqrt (∫ x, (x - μ₂) ^ 2 ∂P₂)
      σ₁ = 0 ∧ 0 < σ₂ ∧
      ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε • Q₁ =
        ENNReal.ofReal (1 - ε) • P₂ + ENNReal.ofReal ε • Q₂ ∧
      4 * C * σ₂ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) < |μ₁ - μ₂| ∧
      δ < 1 / 2 ∧
      ∀ θ : (Fin M → ℝ) → ℝ, Measurable θ →
        1 / 2 ≤ (Measure.pi fun _ : Fin M ↦
          (ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε • Q₁)).real
            {w | C * σ₁ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) < |θ w - μ₁|} ∨
        1 / 2 ≤ (Measure.pi fun _ : Fin M ↦
          (ENNReal.ofReal (1 - ε) • P₂ + ENNReal.ofReal ε • Q₂)).real
            {w | C * σ₂ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) < |θ w - μ₂|} := by
  let ε : ℝ := 1 / 2 - 1 / (512 * C ^ 2); let δ : ℝ := 1 / 4; let M : ℕ := 20
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hinv_pos : 0 < 1 / (512 * C ^ 2) := by positivity
  have hinv_le : 1 / (512 * C ^ 2) ≤ 1 / 512 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 / 2 := by dsimp [ε]; linarith
  have hε_gt : 1 / 4 < ε := by dsimp [ε]; linarith
  have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hM_exp : 8 * Real.exp (-(M : ℝ) / 2) ≤ δ := by
    have h1024 : (1024 : ℝ) ≤ Real.exp 10 := by
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2_exp 10
        _ = Real.exp 10 := by simp [← Real.exp_natCast_mul]
    have hexp_neg : Real.exp (-(M : ℝ) / 2) ≤ 1 / 1024 := by
      rw [show -(M : ℝ) / 2 = -10 by norm_num [M], Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1024
    linarith
  let p : ℝ := ε / (1 - ε)
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h12ε : 1 - 2 * ε = 1 / (256 * C ^ 2) := by dsimp [ε]; ring
  have h12ε_pos : 0 < 1 - 2 * ε := by rw [h12ε]; positivity
  have hp0 : 0 < p := div_pos hε0 h1ε_pos
  have hp1 : p < 1 := by rw [div_lt_one h1ε_pos]; linarith
  have h1p : 1 - p = (1 - 2 * ε) / (1 - ε) := by dsimp [p]; field_simp; ring
  let P₁ : Measure ℝ := Measure.dirac 0
  let P₂ : Measure ℝ :=
    ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
  let Q₁ : Measure ℝ := Measure.dirac 1; let Q₂ : Measure ℝ := Measure.dirac 0
  have hP₂_prob : IsProbabilityMeasure P₂ := by
    refine ⟨?_⟩
    simp only [P₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0.le]; simp
  have hmix : ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε • Q₁ =
      ENNReal.ofReal (1 - ε) • P₂ + ENNReal.ofReal ε • Q₂ := by
    ext s hs
    simp only [P₁, P₂, Q₁, Q₂, add_apply, smul_apply, smul_eq_mul]
    have hc0 : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (1 - p) + ENNReal.ofReal ε =
        ENNReal.ofReal (1 - ε) := by
      rw [← ENNReal.ofReal_mul h1ε_pos.le, ← ENNReal.ofReal_add (by positivity) hε0.le]
      congr 1; rw [h1p]; field_simp; ring
    have hc1 : ENNReal.ofReal (1 - ε) * ENNReal.ofReal p = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul h1ε_pos.le]; congr 1; dsimp [p]; field_simp
    calc ENNReal.ofReal (1 - ε) * Measure.dirac 0 s + ENNReal.ofReal ε * Measure.dirac 1 s
        = (ENNReal.ofReal (1 - ε) * ENNReal.ofReal (1 - p) + ENNReal.ofReal ε) * Measure.dirac 0 s +
          (ENNReal.ofReal (1 - ε) * ENNReal.ofReal p) * Measure.dirac 1 s := by rw [hc0, hc1]
      _ = ENNReal.ofReal (1 - ε) *
            (ENNReal.ofReal (1 - p) * Measure.dirac 0 s + ENNReal.ofReal p * Measure.dirac 1 s) +
          ENNReal.ofReal ε * Measure.dirac 0 s := by ring
  have hμ₁ : ∫ x, x ∂P₁ = 0 := integral_dirac id 0
  have hσ₁ : Real.sqrt (∫ x, (x - ∫ y, y ∂P₁) ^ 2 ∂P₁) = 0 := by rw [hμ₁]; simp [P₁]
  have hμ₂ : ∫ x, x ∂P₂ = p := by
    change ∫ x, (fun y : ℝ ↦ y) x ∂(ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac 1) = p
    rw [integral_two_dirac (by linarith) hp0.le (fun y : ℝ ↦ y)]; ring
  have hvar₂ : ∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂ = ε * (1 - 2 * ε) / (1 - ε) ^ 2 := by
    rw [hμ₂]
    change ∫ x, (fun y : ℝ ↦ (y - p) ^ 2) x ∂(ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac 1) = _
    rw [integral_two_dirac (by linarith) hp0.le (fun y : ℝ ↦ (y - p) ^ 2), h1p]
    dsimp [p]; field_simp; ring
  have hσ₂_eq :
      Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) = Real.sqrt (ε * (1 - 2 * ε)) / (1 - ε) := by
    rw [hvar₂, Real.sqrt_div (by positivity), Real.sqrt_sq h1ε_pos.le]
  have hσ₂_pos : 0 < Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) := by
    rw [hσ₂_eq]; exact div_pos (Real.sqrt_pos.mpr (mul_pos hε0 h12ε_pos)) h1ε_pos
  have hgap : 4 * C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) *
      (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) < |∫ x, x ∂P₁ - ∫ x, x ∂P₂| := by
    rw [hσ₂_eq, hμ₁, hμ₂, zero_sub, abs_neg, abs_of_pos hp0]
    have hlog32 : Real.log (8 / δ) ≤ 5 := by
      rw [show (8 : ℝ) / δ = 32 by norm_num [δ], ← Real.log_exp 5]
      refine Real.log_le_log (by positivity) ?_
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2_exp 5
        _ = Real.exp 5 := by simp [← Real.exp_natCast_mul]
    have hsqrt_log : Real.sqrt (Real.log (8 / δ) / M) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num [M]; linarith
    have hsqrt_ε : Real.sqrt ε < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hsum_lt2 : Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M) < 2 := by linarith
    have hsqrt_prod : Real.sqrt (ε * (1 - 2 * ε)) = Real.sqrt ε / (16 * C) := by
      rw [Real.sqrt_mul hε0.le, h12ε,
        show (1 : ℝ) / (256 * C ^ 2) = (1 / (16 * C)) ^ 2 by ring,
        Real.sqrt_sq (by positivity), mul_one_div]
    rw [hsqrt_prod, div_div]
    have h8_lt : 4 * C * (Real.sqrt ε / (16 * C * (1 - ε))) *
        (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
        4 * C * (Real.sqrt ε / (16 * C * (1 - ε))) * 2 := by
      have hpos : 0 < 4 * C * (Real.sqrt ε / (16 * C * (1 - ε))) := by positivity
      exact mul_lt_mul_of_pos_left hsum_lt2 hpos
    have h4_eq : 4 * C * (Real.sqrt ε / (16 * C * (1 - ε))) * 2 =
        (1 / 2 : ℝ) * Real.sqrt ε / (1 - ε) := by field_simp; ring
    have hhalf_lt : (1 / 2 : ℝ) * Real.sqrt ε < ε := by
      have h12 : (1 / 2 : ℝ) < Real.sqrt ε :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact hε_gt)
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
      nlinarith [Real.sqrt_pos.mpr hε0]
    have hdiv_lt : (1 / 2 : ℝ) * Real.sqrt ε / (1 - ε) < p := by
      dsimp [p]; exact div_lt_div_of_pos_right hhalf_lt h1ε_pos
    linarith
  refine ⟨ε, ⟨hε0, hε1⟩, δ, ⟨by norm_num, by norm_num⟩, M, by decide, hM_exp,
    P₁, P₂, Q₁, Q₂, inferInstance, hP₂_prob, inferInstance, inferInstance,
    hσ₁, hσ₂_pos, hmix, hgap, by norm_num [δ], ?_⟩
  intro θ _
  set R : Measure ℝ := ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε • Q₁
  have hR_prob : IsProbabilityMeasure R := by
    refine ⟨?_⟩
    simp only [R, P₁, Q₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1ε_pos.le hε0.le]; simp
  let RM : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ R
  have hRM_prob : IsProbabilityMeasure RM := inferInstance
  rw [← hmix]
  set μ₁ := ∫ x, x ∂P₁; set σ₁ := Real.sqrt (∫ x, (x - μ₁) ^ 2 ∂P₁)
  set μ₂ := ∫ x, x ∂P₂; set σ₂ := Real.sqrt (∫ x, (x - μ₂) ^ 2 ∂P₂)
  set r₁ := C * σ₁ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M))
  set r₂ := C * σ₂ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M))
  have hr₁0 : r₁ = 0 := by
    change C * σ₁ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) = 0
    rw [hσ₁]; simp
  have hsub_univ : Set.univ ⊆
      {w : Fin M → ℝ | r₁ < |θ w - μ₁|} ∪ {w : Fin M → ℝ | r₂ < |θ w - μ₂|} := by
    intro w _; simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot; push Not at hnot
    have htri : |μ₁ - μ₂| ≤ |θ w - μ₁| + |θ w - μ₂| := by
      calc |μ₁ - μ₂| = |(θ w - μ₂) - (θ w - μ₁)| := by ring_nf
        _ ≤ |θ w - μ₂| + |θ w - μ₁| := abs_sub _ _
        _ = |θ w - μ₁| + |θ w - μ₂| := add_comm _ _
    have hsum_le : |θ w - μ₁| + |θ w - μ₂| ≤ r₂ := by linarith [hnot.1, hnot.2, hr₁0]
    have hr₂_le : r₂ ≤ 4 * C * σ₂ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) := by
      have hnn : 0 ≤ C * σ₂ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) := by positivity
      dsimp [r₂]; linarith
    linarith [hgap]
  have hunion : 1 ≤ RM.real {w | r₁ < |θ w - μ₁|} + RM.real {w | r₂ < |θ w - μ₂|} := by
    calc (1 : ℝ) = RM.real Set.univ := (probReal_univ (μ := RM)).symm
      _ ≤ RM.real ({w | r₁ < |θ w - μ₁|} ∪ {w | r₂ < |θ w - μ₂|}) :=
            measureReal_mono hsub_univ (measure_ne_top RM _)
      _ ≤ RM.real {w | r₁ < |θ w - μ₁|} + RM.real {w | r₂ < |θ w - μ₂|} :=
            measureReal_union_le _ _
  rcases le_or_gt (1 / 2 : ℝ) (RM.real {w | r₁ < |θ w - μ₁|}) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

end Witnesses

end ProbabilityTheory
