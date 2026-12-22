module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.SubOne
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.LevyConvergence
import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Generalized Central Limit Theorem at $\alpha = 1$ and Pareto Non-Vacuity Witnesses

This module proves weak convergence and convergence in distribution at shape $\alpha = 1$ for
i.i.d. partial sums centered by `truncatedMean` or `min x n`, together with concrete non-vacuity
witnesses `paretoMeasure 1 α` for $\alpha \in (0, 1)$ and `paretoMeasure 1 1` at $\alpha = 1$.

## Main declarations

* `ProbabilityTheory.tendsto_probabilityMeasure_stable_one_of_right_tail`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_of_right_tail`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_of_right_tail_min`: $\alpha = 1$
  generalized central limit theorems with truncated-mean and `min`-mean centering.
* `ProbabilityTheory.tendsto_rpow_mul_paretoMeasure_Ici`,
  `ProbabilityTheory.tendsto_rpow_mul_paretoMeasure_Iic_neg`,
  `ProbabilityTheory.ae_nonneg_id_paretoMeasure`,
  `ProbabilityTheory.truncatedMean_paretoMeasure_one`,
  `ProbabilityTheory.integral_min_paretoMeasure_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_stable_paretoMeasure_of_lt_one`,
  `ProbabilityTheory.tendstoInDistribution_stable_paretoMeasure_of_lt_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_stable_one_paretoMeasure`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_paretoMeasure_min`,
  `ProbabilityTheory.tendstoInDistribution_stable_one_paretoMeasure_log`: non-vacuity witnesses on
  `paretoMeasure 1 α` ($\alpha \in (0, 1]$).

## References

* Mindaugas Bloznelis, Joona Karjalainen, Lasse Leskelä, *Normal and stable approximation to
  subgraph counts in superpositions of Bernoulli random graphs*, arXiv:2107.02683 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open SmallShape

section AlphaOne

private lemma setIntegral_Ioc_id_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m B : ℝ} (hm : 0 ≤ m) (hB : m ≤ B) :
    ∫ x in Ioc m B, x ∂μ =
      m * μ.real (Ioi m) - B * μ.real (Ioi B) + ∫ y in Ioo m B, μ.real (Ioi y) := by
  have hmem_int : IntegrableOn (fun x : ℝ ↦ x) (Ioc m B) μ :=
    IntegrableOn.of_bound (measure_lt_top μ _) (by fun_prop) (max |m| |B|)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1, hx.2, le_abs_self m, neg_abs_le m, le_abs_self B,
          le_max_left |m| |B|, le_max_right |m| |B|])
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ m) (Ioc m B) μ := integrableOn_const
  let f : ℝ → ℝ → ℝ := fun x y ↦ if y < x then 1 else 0
  have _ : IsFiniteMeasure (μ.restrict (Ioc m B)) := inferInstance
  have _ : IsFiniteMeasure (volume.restrict (Ioo m B)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((μ.restrict (Ioc m B)).prod (volume.restrict (Ioo m B))) :=
    aestronglyMeasurable_const.piecewise
      (measurableSet_lt measurable_snd measurable_fst).nullMeasurableSet aestronglyMeasurable_const
  have hf_int : Integrable (Function.uncurry f)
      ((μ.restrict (Ioc m B)).prod (volume.restrict (Ioo m B))) :=
    Integrable.of_bound hf_meas 1 (ae_of_all _ fun p ↦ by
      dsimp only [Function.uncurry, f, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hinner_x : ∀ x ∈ Ioc m B, ∫ y in Ioo m B, f x y = x - m := fun x hx ↦ by
    have hIoo_eq : Ioo m B ∩ Iio x = Ioo m x := by
      ext y; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_le hx.2⟩, h.2⟩⟩
    rw [show (fun y ↦ f x y) = (Iio x).indicator (fun _ ↦ (1 : ℝ)) by
        ext y; simp [f, Set.indicator],
      setIntegral_indicator measurableSet_Iio, hIoo_eq, setIntegral_const,
      Real.volume_real_Ioo_of_le hx.1.le, smul_eq_mul, mul_one]
  have hinner_y : ∀ y ∈ Ioo m B, ∫ x in Ioc m B, f x y ∂μ = μ.real (Ioi y) - μ.real (Ioi B) :=
    fun y hy ↦ by
      have hIoc_eq : Ioc m B ∩ Ioi y = Ioc y B := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hy.1.trans h.1, h.2⟩, h.1⟩⟩
      have hIoi_y : Ioi y = Ioc y B ∪ Ioi B := (Ioc_union_Ioi_eq_Ioi hy.2.le).symm
      have hdisj : Disjoint (Ioc y B) (Ioi B) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
      rw [show (fun x ↦ f x y) = (Ioi y).indicator (fun _ ↦ (1 : ℝ)) by
          ext x; simp [f, Set.indicator],
        setIntegral_indicator measurableSet_Ioi, hIoc_eq, setIntegral_const, smul_eq_mul, mul_one]
      have hunion := measureReal_union (μ := μ) hdisj measurableSet_Ioi
      rw [← hIoi_y] at hunion; linarith
  have hswap : ∫ x in Ioc m B, (x - m) ∂μ = ∫ y in Ioo m B, (μ.real (Ioi y) - μ.real (Ioi B)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioc hinner_x, integral_integral_swap hf_int]
    exact setIntegral_congr_fun measurableSet_Ioo hinner_y
  have hIoi_m : Ioi m = Ioc m B ∪ Ioi B := (Ioc_union_Ioi_eq_Ioi hB).symm
  have hdisj_m : Disjoint (Ioc m B) (Ioi B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
  have hm_eq : μ.real (Ioc m B) = μ.real (Ioi m) - μ.real (Ioi B) := by
    have hunion := measureReal_union (μ := μ) hdisj_m measurableSet_Ioi
    rw [← hIoi_m] at hunion; linarith
  have hsub_lhs : ∫ x in Ioc m B, (x - m) ∂μ = (∫ x in Ioc m B, x ∂μ) - m * μ.real (Ioc m B) := by
    rw [integral_sub hmem_int hconst_int, setIntegral_const, smul_eq_mul, mul_comm]
  have hsub_rhs : ∫ y in Ioo m B, (μ.real (Ioi y) - μ.real (Ioi B)) =
      (∫ y in Ioo m B, μ.real (Ioi y)) - (B - m) * μ.real (Ioi B) := by
    have hint1 : IntegrableOn (fun y ↦ μ.real (Ioi y)) (Ioo m B) :=
      (integrableOn_tail_mul (f := fun _ ↦ (1 : ℝ)) measurable_const 1
        (fun _ ↦ by norm_num) m B 1 (μ := μ)).congr_fun
        (fun _ _ ↦ by dsimp only; rw [one_mul, div_one]) measurableSet_Ioo
    rw [integral_sub hint1 (integrableOn_const (hs := measure_Ioo_lt_top.ne)), setIntegral_const,
      Real.volume_real_Ioo_of_le hB, smul_eq_mul]
  rw [hsub_lhs, hsub_rhs, hm_eq] at hswap
  linarith [hm]

private lemma truncatedMean_sub_truncatedMean_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m B : ℝ} (hm : 0 ≤ m) (hB : m ≤ B) :
    truncatedMean μ B - truncatedMean μ m =
      (∫ x in Ioc m B, x ∂μ) - ∫ x in Ioc m B, x ∂(μ.map (fun y ↦ -y)) := by
  have _ := isProbabilityMeasure_map_neg μ
  have h_eq_set : {x : ℝ | |x| ≤ B} = {x : ℝ | |x| ≤ m} ∪ (Ioc m B ∪ Ico (-B) (-m)) := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
    constructor
    · intro hx; by_cases hxm : |x| ≤ m
      · exact Or.inl hxm
      · push Not at hxm; refine Or.inr ?_
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hxm hx; exact Or.inl ⟨hxm, hx⟩
        · rw [abs_of_neg hx0] at hxm hx; exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (h | h | h)
      · exact h.trans hB
      · rw [abs_of_nonneg (hm.trans h.1.le)]; exact h.2
      · rw [abs_of_neg (lt_of_lt_of_le h.2 (neg_nonpos.mpr hm))]; linarith [h.1]
  have hdisj1 : Disjoint {x : ℝ | |x| ≤ m} (Ioc m B ∪ Ico (-B) (-m)) := by
    rw [Set.disjoint_left]; rintro x (hx : |x| ≤ m) (h | h)
    · linarith [le_abs_self x, h.1]
    · linarith [neg_le_abs x, h.2]
  have hdisj2 : Disjoint (Ioc m B) (Ico (-B) (-m)) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.1, h2.2, hm]
  have hint_bnd : ∀ (R : ℝ), IntegrableOn (fun x : ℝ ↦ x) {x : ℝ | |x| ≤ R} μ := fun R ↦
    IntegrableOn.of_bound (measure_lt_top μ _) (by fun_prop) (max R 0)
      (ae_restrict_of_forall_mem (measurableSet_le continuous_abs.measurable measurable_const)
        fun x (hx : |x| ≤ R) ↦ (Real.norm_eq_abs x).symm ▸ hx.trans (le_max_left R 0))
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ x) (Ioc m B) μ :=
    (hint_bnd B).mono_set fun x h ↦ by
      dsimp only [mem_ofPred_eq]; rw [abs_of_nonneg (hm.trans h.1.le)]; exact h.2
  have hint_Ico : IntegrableOn (fun x : ℝ ↦ x) (Ico (-B) (-m)) μ :=
    (hint_bnd B).mono_set fun x h ↦ by
      dsimp only [mem_ofPred_eq]
      rw [abs_of_neg (lt_of_lt_of_le h.2 (neg_nonpos.mpr hm))]; linarith [h.1]
  have hneg_Ico : ∫ x in Ico (-B) (-m), x ∂μ = -∫ x in Ioc m B, x ∂(μ.map (fun y ↦ -y)) := by
    have hmap := setIntegral_map_equiv (MeasurableEquiv.neg ℝ) (id : ℝ → ℝ) (Ioc m B) (μ := μ)
    change ∫ x in Ioc m B, x ∂(μ.map (fun y ↦ -y)) =
      ∫ x in (fun y : ℝ ↦ -y) ⁻¹' Ioc m B, -x ∂μ at hmap
    rw [show (fun y : ℝ ↦ -y) ⁻¹' Ioc m B = Ico (-B) (-m) by
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> rintro ⟨a, b⟩ <;>
        constructor <;> linarith, integral_neg] at hmap
    linarith
  rw [truncatedMean_def, truncatedMean_def, h_eq_set,
    setIntegral_union hdisj1 (measurableSet_Ioc.union measurableSet_Ico) (hint_bnd m)
      (hint_Ioc.union hint_Ico),
    setIntegral_union hdisj2 measurableSet_Ico hint_Ioc hint_Ico, hneg_Ico]
  ring

private lemma exists_abs_truncatedMean_le_add_mul_log {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c₁ c₂ : ℝ}
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c₁))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 c₂)) :
    ∃ M₀ ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ R : ℝ, |truncatedMean μ R| ≤ M₀ + K * max 0 (Real.log R) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hR_open := tendsto_rpow_mul_Ioi_of_Ici (α := 1) (by simpa only [Real.rpow_one] using hRight)
  have hL_open : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * μ.real (Iio (-y))) atTop (𝓝 c₂) :=
    (tendsto_rpow_mul_Ioi_of_Ici (α := 1) (by
      simpa only [Real.rpow_one] using hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])).congr
      fun y ↦ by rw [map_neg_real_Ioi]
  obtain ⟨K₁, hK₁, hbdR⟩ := exists_rpow_mul_le_of_tendsto (S := Ioi) one_pos hR_open
  obtain ⟨K₂, hK₂, hbdL⟩ := exists_rpow_mul_le_of_tendsto (S := fun y ↦ Iio (-y)) one_pos hL_open
  simp only [Real.rpow_one] at hbdR hbdL
  refine ⟨1 + (K₁ + K₂), by positivity, K₁ + K₂, by positivity, fun R ↦ ?_⟩
  have hunit : ∀ r : ℝ, r ≤ 1 → |truncatedMean μ r| ≤ 1 := fun r hr ↦ by
    by_cases hr0 : r < 0
    · have hempty : {x : ℝ | |x| ≤ r} = ∅ := by
        ext x; exact ⟨fun (h : |x| ≤ r) ↦ by linarith [abs_nonneg x], False.elim⟩
      simp [truncatedMean_def, hempty]
    · have hS : MeasurableSet {x : ℝ | |x| ≤ r} :=
        measurableSet_le continuous_abs.measurable measurable_const
      have hint : IntegrableOn (fun x : ℝ ↦ x) {x : ℝ | |x| ≤ r} μ :=
        IntegrableOn.of_bound (measure_lt_top μ _) (by fun_prop) 1
          (ae_restrict_of_forall_mem hS fun x (hx : |x| ≤ r) ↦
            (Real.norm_eq_abs x).symm ▸ hx.trans hr)
      rw [truncatedMean_def]
      calc |∫ x in {x : ℝ | |x| ≤ r}, x ∂μ| ≤ ∫ x in {x : ℝ | |x| ≤ r}, (1 : ℝ) ∂μ :=
            (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint.norm
              integrableOn_const hS fun x (hx : |x| ≤ r) ↦
                (Real.norm_eq_abs x).symm ▸ hx.trans hr)
        _ = μ.real {x : ℝ | |x| ≤ r} := by simp [measureReal_def]
        _ ≤ 1 := by rw [← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)
  by_cases hR1 : R ≤ 1
  · exact (hunit R hR1).trans (by
      have : 0 ≤ (K₁ + K₂) * max 0 (Real.log R) := mul_nonneg (by positivity) (le_max_left _ _)
      linarith)
  · push Not at hR1
    have hbd_tail : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ}, 0 < K →
        (∀ y > 0, y * ν.real (Ioi y) ≤ K) →
        |∫ x in Ioc (1 : ℝ) R, x ∂ν| ≤ K + K * Real.log R := fun ν _ K hK hbd ↦ by
      rw [setIntegral_Ioc_id_eq zero_le_one hR1.le]
      have hnn : 0 ≤ 1 * ν.real (Ioi 1) - R * ν.real (Ioi R) +
          ∫ y in Ioo (1 : ℝ) R, ν.real (Ioi y) := by
        rw [← setIntegral_Ioc_id_eq zero_le_one hR1.le]
        exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦ zero_le_one.trans hx.1.le
      rw [abs_of_nonneg hnn]
      have h1 : 1 * ν.real (Ioi 1) ≤ K := hbd 1 one_pos
      have h2 : 0 ≤ R * ν.real (Ioi R) := mul_nonneg (zero_le_one.trans hR1.le) measureReal_nonneg
      have hint_K : IntegrableOn (fun y : ℝ ↦ K / y) (Ioo 1 R) :=
        ((continuousOn_const.div continuousOn_id fun y (hy : y ∈ Icc 1 R) ↦
          (zero_lt_one.trans_le hy.1).ne' : ContinuousOn _ (Icc 1 R)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hint_ν : IntegrableOn (fun y : ℝ ↦ ν.real (Ioi y)) (Ioo 1 R) :=
        (integrableOn_tail_mul (f := fun _ ↦ (1 : ℝ)) measurable_const 1
          (fun _ ↦ by norm_num) 1 R 1 (μ := ν)).congr_fun
          (fun _ _ ↦ by dsimp only; rw [one_mul, div_one]) measurableSet_Ioo
      have h3 : ∫ y in Ioo (1 : ℝ) R, ν.real (Ioi y) ≤ K * Real.log R := by
        calc ∫ y in Ioo (1 : ℝ) R, ν.real (Ioi y) ≤ ∫ y in Ioo (1 : ℝ) R, K / y :=
              setIntegral_mono_on hint_ν hint_K measurableSet_Ioo fun y hy ↦ by
                rw [le_div_iff₀' (zero_lt_one.trans hy.1)]
                exact hbd y (zero_lt_one.trans hy.1)
          _ = K * ∫ y in (1 : ℝ)..R, y⁻¹ := by
              rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR1.le,
                ← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun y _ ↦ by rw [div_eq_mul_inv]
          _ = K * Real.log R := by
              rw [integral_inv_of_pos zero_lt_one (zero_lt_one.trans hR1), div_one]
      linarith
    have hpos_bd := hbd_tail μ hK₁ hbdR
    have hneg_bd := hbd_tail (μ.map (fun x ↦ -x)) hK₂ fun y hy ↦ by
      rw [map_neg_real_Ioi]; exact hbdL y hy
    have hdiff := truncatedMean_sub_truncatedMean_eq (μ := μ) zero_le_one hR1.le
    rw [max_eq_right (Real.log_nonneg hR1.le)]
    calc |truncatedMean μ R| = |truncatedMean μ 1 + (∫ x in Ioc 1 R, x ∂μ -
            ∫ x in Ioc 1 R, x ∂(μ.map (fun y ↦ -y)))| := by rw [← hdiff]; ring_nf
      _ ≤ |truncatedMean μ 1| + |∫ x in Ioc 1 R, x ∂μ| +
            |∫ x in Ioc 1 R, x ∂(μ.map (fun y ↦ -y))| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _)) |>.trans_eq (by ring)
      _ ≤ 1 + (K₁ + K₁ * Real.log R) + (K₂ + K₂ * Real.log R) :=
          add_le_add (add_le_add (hunit 1 le_rfl) hpos_bd) hneg_bd
      _ = 1 + (K₁ + K₂) + (K₁ + K₂) * Real.log R := by ring

private lemma tendsto_truncatedMean_div_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ] {c₁ c₂ : ℝ}
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c₁))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 c₂)) :
    Tendsto (fun m : ℝ ↦ truncatedMean μ m / m) atTop (𝓝 0) := by
  obtain ⟨M₀, _, K, _, hbd⟩ := exists_abs_truncatedMean_le_add_mul_log hRight hLeft
  have hlog : Tendsto (fun m : ℝ ↦ Real.log m / m) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  have hdom : Tendsto (fun m : ℝ ↦ M₀ / m + K * (Real.log m / m)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, id_eq] using
      (tendsto_const_nhds.div_atTop tendsto_id).add (hlog.const_mul K)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  calc |truncatedMean μ m| ≤ M₀ + K * max 0 (Real.log m) := hbd m
    _ = M₀ + K * Real.log m := by rw [max_eq_right (Real.log_nonneg hm)]
    _ = (M₀ / m + K * (Real.log m / m)) * m := by field_simp [hm0.ne']

private lemma tendsto_truncatedMean_sq_div_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c₁ c₂ : ℝ}
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c₁))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 c₂)) :
    Tendsto (fun m : ℝ ↦ truncatedMean μ m ^ 2 / m) atTop (𝓝 0) := by
  obtain ⟨M₀, _, K, _, hbd⟩ := exists_abs_truncatedMean_le_add_mul_log hRight hLeft
  have hlog_half : Tendsto (fun m : ℝ ↦ Real.log m / m ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hlog_sq : Tendsto (fun m : ℝ ↦ Real.log m ^ 2 / m) atTop (𝓝 0) := by
    have hsq := hlog_half.pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [div_pow, ← Real.rpow_natCast (m ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hm.le]
    norm_num
  have hdom : Tendsto (fun m : ℝ ↦ 2 * M₀ ^ 2 / m + 2 * K ^ 2 * (Real.log m ^ 2 / m)) atTop
      (𝓝 0) := by
    simpa only [mul_zero, add_zero, id_eq] using
      (tendsto_const_nhds.div_atTop tendsto_id).add (hlog_sq.const_mul (2 * K ^ 2))
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hm0, div_le_iff₀ hm0]
  have h1 : |truncatedMean μ m| ≤ M₀ + K * Real.log m := by
    simpa only [max_eq_right (Real.log_nonneg hm)] using hbd m
  have hsq_le : truncatedMean μ m ^ 2 ≤ (M₀ + K * Real.log m) ^ 2 := by
    rw [← sq_abs (truncatedMean μ m)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc truncatedMean μ m ^ 2 ≤ 2 * M₀ ^ 2 + 2 * (K * Real.log m) ^ 2 := by
        nlinarith [sq_nonneg (M₀ - K * Real.log m)]
    _ = (2 * M₀ ^ 2 / m + 2 * K ^ 2 * (Real.log m ^ 2 / m)) * m := by
        field_simp [hm0.ne']

private lemma tendsto_truncatedMean_div_sub_truncatedMean {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {c : ℝ}
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0)) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun m : ℝ ↦ truncatedMean μ (m / |t|) - truncatedMean μ m) atTop
      (𝓝 (-c * Real.log |t|)) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hR_open := tendsto_rpow_mul_Ioi_of_Ici (α := 1) (by simpa only [Real.rpow_one] using hRight)
  have hL_open : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * μ.real (Iio (-y))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_Ioi_of_Ici (α := 1) (by
      simpa only [Real.rpow_one] using hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])).congr
      fun y ↦ by rw [map_neg_real_Ioi]
  simp only [Real.rpow_one] at hR_open
  obtain ⟨K₁, _, hbdR⟩ := exists_rpow_mul_le_of_tendsto (S := Ioi) one_pos
    (by simpa only [Real.rpow_one] using hR_open)
  obtain ⟨K₂, _, hbdL⟩ := exists_rpow_mul_le_of_tendsto (S := fun y ↦ Iio (-y)) one_pos hL_open
  simp only [Real.rpow_one] at hbdR hbdL
  have hlt1 : ∀ θ : ℝ, 0 < θ → θ < 1 →
      Tendsto (fun m : ℝ ↦ truncatedMean μ (m / θ) - truncatedMean μ m) atTop
        (𝓝 (-c * Real.log θ)) := by
    intro θ hθ0 hθ1
    have hθ_inv : 1 < θ⁻¹ := one_lt_inv₀ hθ0 |>.mpr hθ1
    have htail_diff : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] {L K : ℝ},
        Tendsto (fun y : ℝ ↦ y * ν.real (Ioi y)) atTop (𝓝 L) →
        (∀ y > 0, y * ν.real (Ioi y) ≤ K) →
        Tendsto (fun m : ℝ ↦ ∫ x in Ioc m (m / θ), x ∂ν) atTop (𝓝 (-L * Real.log θ)) := by
      intro ν _ L K hν hbd
      have hB : Tendsto (fun m : ℝ ↦ m * ν.real (Ioi m) - (m / θ) * ν.real (Ioi (m / θ)))
          atTop (𝓝 0) := by
        simpa only [sub_self, Function.comp_apply, id_eq] using
          hν.sub (hν.comp (tendsto_id.atTop_div_const hθ0))
      have hint_lim : Tendsto (fun m : ℝ ↦ ∫ y in Ioo m (m / θ), ν.real (Ioi y)) atTop
          (𝓝 (-L * Real.log θ)) := by
        have hval : ∫ s in Ioo (1 : ℝ) θ⁻¹, L * s⁻¹ = -L * Real.log θ := by
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hθ_inv.le,
            integral_inv_of_pos one_pos (zero_lt_one.trans hθ_inv), div_one, Real.log_inv]
          ring
        have hdom : Tendsto (fun m : ℝ ↦
              ∫ s in Ioo (1 : ℝ) θ⁻¹, (m * s) * ν.real (Ioi (m * s)) * s⁻¹)
            atTop (𝓝 (∫ s in Ioo (1 : ℝ) θ⁻¹, L * s⁻¹)) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
            exact (((Antitone.measurable fun _ _ hxy ↦
              measureReal_mono (μ := ν) (Ioi_subset_Ioi hxy)).comp
              ((measurable_const (a := m)).mul measurable_id)).mul
              ((measurable_const (a := m)).mul measurable_id) |>.mul
              measurable_id.inv).aestronglyMeasurable.congr (ae_of_all _ fun s ↦ by
                simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, id_eq]; ring)
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m (hm : 0 < m)
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs1 : 1 < s := hs.1
            have hms : 0 < m * s := mul_pos hm (zero_lt_one.trans hs1)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hms.le measureReal_nonneg),
              abs_of_pos (inv_pos.mpr (zero_lt_one.trans hs1))]
            calc (m * s) * ν.real (Ioi (m * s)) * s⁻¹ ≤ K * 1 :=
                  mul_le_mul (hbd _ hms) ((inv_le_one_iff₀).mpr (Or.inr hs1.le))
                    (by positivity) (le_trans (by positivity) (hbd _ hms))
              _ = K := mul_one K
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs0 : 0 < s := zero_lt_one.trans hs.1
            exact ((hν.comp (tendsto_id.const_mul_atTop hs0)).mul_const s⁻¹).congr fun m ↦ by
              simp only [Function.comp_apply, id_eq, mul_comm s m]
        rw [hval] at hdom
        refine hdom.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m (hm : 0 < m)
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (le_mul_of_one_le_right hm.le hθ_inv.le |>.trans_eq
            (by rw [div_eq_mul_inv])),
          ← intervalIntegral.integral_of_le hθ_inv.le]
        have hcomp := intervalIntegral.integral_comp_mul_left (a := (1 : ℝ)) (b := θ⁻¹)
          (fun y ↦ ν.real (Ioi y)) hm.ne'
        rw [mul_one, mul_comm m θ⁻¹, ← div_eq_inv_mul, smul_eq_mul] at hcomp
        have h_eq : ∫ s in (1 : ℝ)..θ⁻¹, m * s * ν.real (Ioi (m * s)) * s⁻¹ =
            m * ∫ s in (1 : ℝ)..θ⁻¹, ν.real (Ioi (m * s)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hs0 : s ≠ 0 := by rw [uIcc_of_le hθ_inv.le] at hs; linarith [hs.1]
          field_simp [hs0]
        rw [h_eq, hcomp, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
      have htot := hB.add hint_lim
      rw [zero_add] at htot
      refine htot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m (hm : 0 < m)
      have hmB : m ≤ m / θ := (le_div_iff₀ hθ0).mpr (mul_le_of_le_one_right hm.le hθ1.le)
      exact (setIntegral_Ioc_id_eq hm.le hmB).symm
    have hpos_part := htail_diff μ hR_open hbdR
    have hneg_part := htail_diff (μ.map (fun x ↦ -x))
      (hL_open.congr fun y ↦ by rw [Real.rpow_one, map_neg_real_Ioi])
      (fun y hy ↦ by rw [map_neg_real_Ioi]; exact hbdL y hy)
    have hsub := hpos_part.sub hneg_part
    rw [neg_zero, zero_mul, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m (hm : 0 < m)
    have hmB : m ≤ m / θ := (le_div_iff₀ hθ0).mpr (mul_le_of_le_one_right hm.le hθ1.le)
    exact (truncatedMean_sub_truncatedMean_eq hm.le hmB).symm
  rcases lt_trichotomy |t| 1 with ht1 | ht1 | ht1
  · exact hlt1 |t| (abs_pos.mpr ht) ht1
  · simp [ht1]
  · have ht0 : 0 < |t| := abs_pos.mpr ht
    have hθ := hlt1 |t|⁻¹ (inv_pos.mpr ht0) (inv_lt_one_of_one_lt₀ ht1)
    have hcomp := (hθ.comp (tendsto_id.atTop_div_const ht0)).neg
    simp only [Real.log_inv, mul_neg, neg_neg] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
    simp only [Function.comp_apply, id_eq, div_div, mul_inv_cancel₀ ht0.ne', div_one]
    ring

private lemma tendsto_charFun_sub_one_sub_I_mul_truncatedMean_div_nhdsGT_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦
        (charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ u⁻¹ : ℂ)) / (u : ℂ))
      (𝓝[>] 0)
      (𝓝 (-((stableAttrScale 1 c : ℝ) : ℂ) +
        ((c * (1 - Real.eulerMascheroniConstant) : ℝ) : ℂ) * Complex.I)) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hR_open := tendsto_rpow_mul_Ioi_of_Ici (α := 1) (by simpa only [Real.rpow_one] using hRight)
  have hL_open : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * μ.real (Iio (-y))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_Ioi_of_Ici (α := 1) (by
      simpa only [Real.rpow_one] using hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])).congr
      fun y ↦ by rw [map_neg_real_Ioi]
  obtain ⟨K₁, _, hbdR⟩ := exists_rpow_mul_le_of_tendsto (S := Ioi) one_pos hR_open
  obtain ⟨K₂, _, hbdL⟩ := exists_rpow_mul_le_of_tendsto (S := fun y ↦ Iio (-y)) one_pos hL_open
  have hre : Tendsto (fun u : ℝ ↦
      ((charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ u⁻¹ : ℂ)) / (u : ℂ)).re)
      (𝓝[>] 0) (𝓝 (-((stableAttrScale 1 c : ℝ)))) := by
    have hre1 : Tendsto (fun u : ℝ ↦ ((charFun μ u - 1) / ((u ^ (1 : ℝ) : ℝ) : ℂ)).re)
        (𝓝[>] 0) (𝓝 (-((stableAttrScale 1 c : ℝ)))) := by
      refine tendsto_charFun_re_sub_one_div_rpow_nhdsGT_zero ⟨one_pos, le_rfl⟩
        (by simpa only [Real.rpow_one] using hRight)
        (by simpa only [Real.rpow_one] using hLeft) ?_
      have hval : -(c * (Real.pi / 2)) = -(stableAttrScale 1 c : ℝ) := by
        rw [stableAttrScale_one_coe_of_pos hc]; ring
      rw [← hval]
      refine (TauCeti.Contour.tendsto_integral_sin_div_atTop.const_mul c).neg.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      congr 1; congr 1
      rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by
        rw [Real.rpow_neg_one, div_eq_inv_mul]
    refine hre1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [Real.rpow_one, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : Tendsto (fun u : ℝ ↦
      ((charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ u⁻¹ : ℂ)) / (u : ℂ)).im)
      (𝓝[>] 0) (𝓝 (c * (1 - Real.eulerMascheroniConstant))) := by
    let g_im : ℝ → ℝ := fun u ↦
      ((charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ u⁻¹ : ℂ)) / (u : ℂ)).im
    let f_im : ℝ → ℝ → ℝ := fun R u ↦
      ((∫ w in Ioo (0 : ℝ) 1, (Real.cos w - 1) * (μ.real (Ioi (w / u)) - μ.real (Iio (-(w / u))))) +
        (μ.real (Ioi (1 / u)) - μ.real (Iio (-(1 / u)))) +
        ∫ w in Ioo (1 : ℝ) R, Real.cos w * (μ.real (Ioi (w / u)) - μ.real (Iio (-(w / u))))) / u
    let L_im : ℝ → ℝ := fun R ↦ c * (1 - Real.eulerMascheroniConstant + Real.cosineIntegral R)
    have hf_lim : ∀ R ≥ 1, Tendsto (f_im R) (𝓝[>] 0) (𝓝 (L_im R)) := fun R hR ↦ by
      have h1 := tendsto_integral_Ioo_scaled_tail_mul (α := 1) (a := 0) (b := 1)
        one_pos le_rfl zero_le_one hR_open hL_open hbdR hbdL
        (κ := fun w ↦ Real.cos w - 1) (Real.continuous_cos.sub continuous_const)
        (integrableOn_const (C := K₁ + K₂) (hs := measure_Ioo_lt_top.ne))
        (fun w hw ↦ by
          rw [Real.rpow_neg hw.1.le, Real.rpow_one, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hw.1.le)]
          have hcos1 : |Real.cos w - 1| ≤ w := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one w))]
            have hle : 1 - Real.cos w ≤ w ^ 2 / 2 := by
              linarith [Real.one_sub_sq_div_two_le_cos (x := w)]
            nlinarith [hw.1, hw.2]
          exact mul_le_of_le_one_right (by positivity)
            ((inv_mul_eq_div w _).trans_le ((div_le_one hw.1).mpr hcos1)))
        (σ := -1) (by norm_num)
      have h1_val : ∫ w in Ioo (0 : ℝ) 1, w ^ (-1 : ℝ) * (Real.cos w - 1) =
          -Real.modifiedCosineIntegral 1 := by
        rw [Real.modifiedCosineIntegral_eq_integral, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by
          rw [Real.rpow_neg_one]; ring
      rw [h1_val] at h1
      have h2 : Tendsto (fun u : ℝ ↦ (μ.real (Ioi (1 / u)) - μ.real (Iio (-(1 / u)))) / u)
          (𝓝[>] 0) (𝓝 c) := by
        have hcomp := (hR_open.sub hL_open).comp tendsto_inv_nhdsGT_zero
        rw [sub_zero] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        simp only [Function.comp_apply, Real.rpow_one, one_div]; field_simp [hu.ne']
      have h3 := tendsto_integral_Ioo_scaled_tail_mul (α := 1) (a := 1) (b := R)
        one_pos zero_le_one hR hR_open hL_open hbdR hbdL Real.continuous_cos
        (integrableOn_const (C := K₁ + K₂) (hs := measure_Ioo_lt_top.ne))
        (fun w hw ↦ by
          rw [Real.rpow_neg (zero_le_one.trans hw.1.le), Real.rpow_one, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw.1.le))]
          have hle1 : w⁻¹ * |Real.cos w| ≤ 1 := by
            rw [inv_mul_eq_div, div_le_one (zero_lt_one.trans hw.1)]
            exact (Real.abs_cos_le_one w).trans hw.1.le
          exact mul_le_of_le_one_right (by positivity) hle1)
        (σ := -1) (by norm_num)
      have h3_val : ∫ w in Ioo (1 : ℝ) R, w ^ (-1 : ℝ) * Real.cos w =
          Real.cosineIntegral R - Real.cosineIntegral 1 := by
        rw [Real.cosineIntegral_sub_cosineIntegral zero_lt_one (zero_lt_one.trans_le hR),
          intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by
          rw [Real.rpow_neg_one, div_eq_inv_mul]
      rw [h3_val] at h3
      have hsum := (h1.add h2).add h3
      have hL_eq : c * -Real.modifiedCosineIntegral 1 + c +
          c * (Real.cosineIntegral R - Real.cosineIntegral 1) = L_im R := by
        have hci1 : Real.cosineIntegral 1 =
            Real.eulerMascheroniConstant - Real.modifiedCosineIntegral 1 := by
          rw [Real.cosineIntegral_of_pos zero_lt_one, Real.log_one, add_zero]
        dsimp only [L_im]; rw [hci1]; ring
      rw [hL_eq] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      simp only [Real.rpow_one, neg_one_mul, ← sub_eq_add_neg]; ring
    have herr : ∀ R ≥ 1, ∀ u > 0, |g_im u - f_im R u| ≤ 2 * (K₁ + K₂) * R⁻¹ := by
      intro R hR u hu
      have hR0 : 0 < R := zero_lt_one.trans_le hR
      have hM₁ : 0 < 1 / u := div_pos one_pos hu
      have hM_R : 0 < R / u := div_pos hR0 hu
      have hS_bd : MeasurableSet {x : ℝ | |x| ≤ u⁻¹} :=
        measurableSet_le continuous_abs.measurable measurable_const
      let tr : ℝ → ℝ := fun x ↦ if |x| ≤ u⁻¹ then x else 0
      let trPos : ℝ → ℝ := fun x ↦ if x ≤ 1 / u then x else 0
      let g_tr : ℝ → ℝ := fun x ↦ Real.sin (u * x) - u * trPos x
      let g_cut : ℝ → ℝ := fun x ↦ Real.sin (u * min x (R / u)) - u * min x (1 / u) +
        u * (min x (1 / u) - trPos x)
      have htr_meas : Measurable tr := measurable_id.ite hS_bd measurable_const
      have htrPos_meas : Measurable trPos :=
        measurable_id.ite (measurableSet_le measurable_id measurable_const) measurable_const
      have htr_int : Integrable tr μ := Integrable.of_bound htr_meas.aestronglyMeasurable u⁻¹
        (ae_of_all _ fun x ↦ by
          dsimp only [tr, Real.norm_eq_abs]; split_ifs with hx
          · exact hx
          · simp [hu.le])
      have hsin_int : Integrable (fun x : ℝ ↦ Real.sin (u * x)) μ :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (u * x))
      have hfull_int : Integrable (fun x : ℝ ↦ Real.sin (u * x) - u * tr x) μ :=
        hsin_int.sub (htr_int.const_mul u)
      have hg_tr_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
          IntegrableOn g_tr (Ici 0) ν := fun ν _ ↦
        IntegrableOn.of_bound (measure_lt_top ν _)
          ((continuous_sin.comp (continuous_const.mul continuous_id)).measurable.sub
            (measurable_const.mul htrPos_meas)).aestronglyMeasurable 2
          (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 0 ≤ x) ↦ by
            dsimp only [g_tr, trPos]
            have h1 : |Real.sin (u * x)| ≤ 1 := Real.abs_sin_le_one _
            have h2 : |u * (if x ≤ 1 / u then x else 0)| ≤ 1 := by
              rw [abs_mul, abs_of_pos hu]; split_ifs with h
              · rw [abs_of_nonneg hx]; exact (mul_le_mul_of_nonneg_left h hu.le).trans_eq
                  (by field_simp [hu.ne'])
              · simp
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [neg_le_of_abs_le h1, le_of_abs_le h1,
              neg_le_of_abs_le h2, le_of_abs_le h2])
      have hg_cut_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
          IntegrableOn g_cut (Ici 0) ν := fun ν _ ↦
        IntegrableOn.of_bound (measure_lt_top ν _)
          ((((continuous_sin.comp (continuous_const.mul (continuous_id.min continuous_const))).sub
            (continuous_const.mul (continuous_id.min continuous_const))).measurable.add
            (measurable_const.mul ((continuous_id.min continuous_const).measurable.sub
              htrPos_meas))).aestronglyMeasurable) 2
          (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 0 ≤ x) ↦ by
            have heq : g_cut x = Real.sin (u * min x (R / u)) - u * trPos x := by
              dsimp only [g_cut]; ring
            rw [heq, Real.norm_eq_abs, abs_le]
            have h1 : |Real.sin (u * min x (R / u))| ≤ 1 := Real.abs_sin_le_one _
            have h2 : |u * trPos x| ≤ 1 := by
              dsimp only [trPos]; rw [abs_mul, abs_of_pos hu]; split_ifs with h
              · rw [abs_of_nonneg hx]; exact (mul_le_mul_of_nonneg_left h hu.le).trans_eq
                  (by field_simp [hu.ne'])
              · simp
            constructor <;> linarith [neg_le_of_abs_le h1, le_of_abs_le h1,
              neg_le_of_abs_le h2, le_of_abs_le h2])
      have hpos_trunc : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
          ∫ x in Ici (0 : ℝ), g_cut x ∂ν =
          (∫ w in Ioo (0 : ℝ) 1, (Real.cos w - 1) * ν.real (Ioi (w / u))) +
            ν.real (Ioi (1 / u)) +
            ∫ w in Ioo (1 : ℝ) R, Real.cos w * ν.real (Ioi (w / u)) := by
        intro ν _
        have h1_int : IntegrableOn (fun x : ℝ ↦ Real.sin (u * min x (R / u))) (Ici 0) ν :=
          (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
            simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)).integrableOn
        have h2_int : IntegrableOn (fun x : ℝ ↦ u * min x (1 / u)) (Ici 0) ν :=
          IntegrableOn.of_bound (measure_lt_top ν _) (by fun_prop) 1
            (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 0 ≤ x) ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu, abs_of_nonneg (le_min hx hM₁.le)]
              exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hu.le).trans_eq
                (by field_simp [hu.ne']))
        have h3_int : IntegrableOn (fun x : ℝ ↦ u * (min x (1 / u) - trPos x)) (Ici 0) ν :=
          IntegrableOn.of_bound (measure_lt_top ν _)
            (measurable_const.mul ((continuous_id.min continuous_const).measurable.sub
              htrPos_meas)).aestronglyMeasurable 1
            (ae_restrict_of_forall_mem measurableSet_Ici fun x _ ↦ by
              dsimp only [trPos]
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu]; split_ifs with hx1
              · rw [min_eq_left hx1, sub_self, abs_zero, mul_zero]; exact zero_le_one
              · rw [min_eq_right (not_le.mp hx1).le, sub_zero, abs_of_pos hM₁,
                  mul_one_div_cancel hu.ne'])
        have h12_int : IntegrableOn (fun x : ℝ ↦
            Real.sin (u * min x (R / u)) - u * min x (1 / u)) (Ici 0) ν := h1_int.sub h2_int
        have hg_cut_eq : ∫ x in Ici (0 : ℝ), g_cut x ∂ν =
            (∫ x in Ici (0 : ℝ), Real.sin (u * min x (R / u)) ∂ν -
              ∫ x in Ici (0 : ℝ), u * min x (1 / u) ∂ν) +
            ∫ x in Ici (0 : ℝ), u * (min x (1 / u) - trPos x) ∂ν := by
          change ∫ x in Ici (0 : ℝ), ((Real.sin (u * min x (R / u)) - u * min x (1 / u)) +
            u * (min x (1 / u) - trPos x)) ∂ν = _
          rw [integral_add h12_int h3_int, integral_sub h1_int h2_int]
        rw [hg_cut_eq]
        have hfub_cos := setIntegral_Ici_min_eq_Ioo (μ := ν) (g := fun y ↦ u * Real.cos (u * y))
          (h := fun a ↦ Real.sin (u * a)) (C := u) hM_R (by fun_prop) (fun y ↦ by
            rw [abs_mul, abs_of_pos hu]
            exact mul_le_of_le_one_right hu.le (Real.abs_cos_le_one _))
          (fun a _ ↦ by
            have hd : ∀ y ∈ uIcc (0 : ℝ) a,
                HasDerivAt (fun t : ℝ ↦ Real.sin (u * t)) (u * Real.cos (u * y)) y := fun y _ ↦ by
              convert ((hasDerivAt_id' y).const_mul u).sin using 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul
              (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 a)]
            simp)
        have hfub_one := setIntegral_Ici_min_eq_Ioo (μ := ν) (g := fun _ ↦ u) (h := fun a ↦ u * a)
          (C := u) hM₁ (by fun_prop) (fun _ ↦ by rw [abs_of_pos hu]) (fun a _ ↦ by simp [mul_comm])
        rw [hfub_cos, hfub_one]
        have hsc1 := integral_Ioo_scale_eq (κ := Real.cos) (τ := fun y ↦ ν.real (Ioi y)) hR0 hu
        have hsc2 : ∫ y in Ioo (0 : ℝ) (1 / u), u * ν.real (Ioi y) =
            ∫ w in Ioo (0 : ℝ) 1, ν.real (Ioi (w / u)) := by
          simpa only [mul_one, one_mul] using
            integral_Ioo_scale_eq (κ := fun _ ↦ (1 : ℝ)) (τ := fun y ↦ ν.real (Ioi y)) one_pos hu
        have h3_eq : ∫ x in Ici (0 : ℝ), u * (min x (1 / u) - trPos x) ∂ν =
            ν.real (Ioi (1 / u)) := by
          have hfn : EqOn (fun x : ℝ ↦ u * (min x (1 / u) - trPos x))
              ((Ioi (1 / u)).indicator (fun _ ↦ (1 : ℝ))) (Ici 0) := fun x _ ↦ by
            dsimp only [trPos]; split_ifs with hx1
            · rw [min_eq_left hx1, sub_self, mul_zero, Set.indicator_of_notMem (not_lt.mpr hx1)]
            · push Not at hx1
              rw [min_eq_right hx1.le, sub_zero, Set.indicator_of_mem hx1]
              field_simp [hu.ne']
          rw [setIntegral_congr_fun measurableSet_Ici hfn, setIntegral_indicator measurableSet_Ioi,
            show Ici (0 : ℝ) ∩ Ioi (1 / u) = Ioi (1 / u) from
              inter_eq_right.mpr fun z hz ↦ hM₁.le.trans hz.le,
            setIntegral_const, smul_eq_mul, mul_one]
        have hint_cos_0R : IntegrableOn (fun w ↦ Real.cos w * ν.real (Ioi (w / u))) (Ioo 0 R) :=
          integrableOn_tail_mul continuous_cos.measurable 1 Real.abs_cos_le_one 0 R u
        have hint_one_01 : IntegrableOn (fun w ↦ ν.real (Ioi (w / u))) (Ioo 0 1) :=
          (integrableOn_tail_mul (f := fun _ ↦ (1 : ℝ)) measurable_const 1
            (fun _ ↦ by norm_num) 0 1 u (μ := ν)).congr_fun
            (fun _ _ ↦ by dsimp only; rw [one_mul]) measurableSet_Ioo
        have hsplit_0R : ∫ w in Ioo (0 : ℝ) R, Real.cos w * ν.real (Ioi (w / u)) =
            (∫ w in Ioo (0 : ℝ) 1, Real.cos w * ν.real (Ioi (w / u))) +
              ∫ w in Ioo (1 : ℝ) R, Real.cos w * ν.real (Ioi (w / u)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0.le,
            ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hR]
          exact (intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
              (hint_cos_0R.mono_set (Ioo_subset_Ioo_right hR)))
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mpr
              (hint_cos_0R.mono_set (Ioo_subset_Ioo_left zero_le_one)))).symm
        rw [hsc1, hsc2, h3_eq, hsplit_0R,
          show ((∫ w in Ioo (0 : ℝ) 1, Real.cos w * ν.real (Ioi (w / u))) +
              (∫ w in Ioo (1 : ℝ) R, Real.cos w * ν.real (Ioi (w / u))) -
              (∫ w in Ioo (0 : ℝ) 1, ν.real (Ioi (w / u)))) + ν.real (Ioi (1 / u)) =
            (((∫ w in Ioo (0 : ℝ) 1, Real.cos w * ν.real (Ioi (w / u))) -
              ∫ w in Ioo (0 : ℝ) 1, ν.real (Ioi (w / u))) + ν.real (Ioi (1 / u))) +
              ∫ w in Ioo (1 : ℝ) R, Real.cos w * ν.real (Ioi (w / u)) by ring,
          ← integral_sub (hint_cos_0R.mono_set (Ioo_subset_Ioo_right hR)) hint_one_01]
        congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
      have hgim : g_im u = (∫ x : ℝ, (Real.sin (u * x) - u * tr x) ∂μ) / u := by
        dsimp only [g_im]
        have htr_eq : truncatedMean μ u⁻¹ = ∫ x : ℝ, tr x ∂μ := by
          rw [truncatedMean_def, ← integral_indicator hS_bd]; rfl
        rw [Complex.div_ofReal_im, Complex.sub_im, Complex.sub_im, Complex.one_im, sub_zero,
          show (Complex.I * (u : ℂ) * (truncatedMean μ u⁻¹ : ℂ)).im = u * truncatedMean μ u⁻¹ by
            simp [Complex.mul_im],
          charFun_im_eq, htr_eq, ← integral_const_mul,
          ← integral_sub hsin_int (htr_int.const_mul u)]
      have hsplit_full := integral_split_neg_refl hfull_int (by simp [tr])
      have hpt_pos : ∫ x in Ici (0 : ℝ), (Real.sin (u * x) - u * tr x) ∂μ =
          ∫ x in Ici (0 : ℝ), g_tr x ∂μ :=
        setIntegral_congr_fun measurableSet_Ici fun x (hx : 0 ≤ x) ↦ by
          simp only [g_tr, trPos, tr, abs_of_nonneg hx, one_div]
      have hpt_neg : ∫ x in Ici (0 : ℝ), (Real.sin (u * (-x)) - u * tr (-x)) ∂(μ.map (fun y ↦ -y)) =
          -∫ x in Ici (0 : ℝ), g_tr x ∂(μ.map (fun y ↦ -y)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ici fun x (hx : 0 ≤ x) ↦ ?_
        simp only [g_tr, trPos, tr, abs_neg, abs_of_nonneg hx, mul_neg, Real.sin_neg, one_div]
        split_ifs <;> ring
      have hdiff_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] :
          |∫ x in Ici (0 : ℝ), (g_tr x - g_cut x) ∂ν| ≤ 2 * ν.real (Ioi (R / u)) :=
        abs_setIntegral_Ici_sub_le_two_mul_tail hM_R.le (hg_tr_int ν) (hg_cut_int ν)
          (fun x _ hx ↦ by dsimp only [g_tr, g_cut]; rw [min_eq_left hx]; ring)
          (fun x hx ↦ by
            rw [show g_tr x - g_cut x = Real.sin (u * x) - Real.sin (u * min x (R / u)) by
              dsimp only [g_tr, g_cut]; ring, min_eq_right hx.le, abs_le]
            constructor <;> linarith [Real.neg_one_le_sin (u * x), Real.sin_le_one (u * x),
              Real.neg_one_le_sin (u * (R / u)), Real.sin_le_one (u * (R / u))])
      have hf_eq_split : f_im R u =
          ((∫ x in Ici (0 : ℝ), g_cut x ∂μ) -
            ∫ x in Ici (0 : ℝ), g_cut x ∂(μ.map (fun y ↦ -y))) / u := by
        rw [hpos_trunc μ, hpos_trunc (μ.map (fun y ↦ -y))]
        have hint_a1 := integrableOn_tail_mul (f := fun w ↦ Real.cos w - 1)
          (continuous_cos.sub continuous_const).measurable 2
          (fun w ↦ by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos w,
            Real.cos_le_one w]) 0 1 u (μ := μ)
        have hint_a2 := integrableOn_tail_mul (f := fun w ↦ Real.cos w - 1)
          (continuous_cos.sub continuous_const).measurable 2
          (fun w ↦ by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos w,
            Real.cos_le_one w]) 0 1 u (μ := μ.map (fun y ↦ -y))
        have hint_b1 := integrableOn_tail_mul continuous_cos.measurable 1 Real.abs_cos_le_one 1 R u
          (μ := μ)
        have hint_b2 := integrableOn_tail_mul continuous_cos.measurable 1 Real.abs_cos_le_one 1 R u
          (μ := μ.map (fun y ↦ -y))
        have hsub_a : ∫ w in Ioo (0 : ℝ) 1, (Real.cos w - 1) *
            (μ.real (Ioi (w / u)) - μ.real (Iio (-(w / u)))) =
            (∫ w in Ioo (0 : ℝ) 1, (Real.cos w - 1) * μ.real (Ioi (w / u))) -
              ∫ w in Ioo (0 : ℝ) 1, (Real.cos w - 1) * (μ.map (fun y ↦ -y)).real (Ioi (w / u)) := by
          rw [← integral_sub hint_a1 hint_a2]
          exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by rw [map_neg_real_Ioi]; ring
        have hsub_b : ∫ w in Ioo (1 : ℝ) R, Real.cos w *
            (μ.real (Ioi (w / u)) - μ.real (Iio (-(w / u)))) =
            (∫ w in Ioo (1 : ℝ) R, Real.cos w * μ.real (Ioi (w / u))) -
              ∫ w in Ioo (1 : ℝ) R, Real.cos w * (μ.map (fun y ↦ -y)).real (Ioi (w / u)) := by
          rw [← integral_sub hint_b1 hint_b2]
          exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by rw [map_neg_real_Ioi]; ring
        dsimp only [f_im]; rw [hsub_a, hsub_b, map_neg_real_Ioi]; ring
      rw [hgim, hsplit_full, hpt_pos, hpt_neg, hf_eq_split, div_sub_div_same, abs_div,
        abs_of_pos hu, div_le_iff₀ hu]
      have hdiff_eq : (∫ x in Ici (0 : ℝ), g_tr x ∂μ +
          -∫ x in Ici (0 : ℝ), g_tr x ∂(μ.map (fun y ↦ -y))) -
          ((∫ x in Ici (0 : ℝ), g_cut x ∂μ) -
            ∫ x in Ici (0 : ℝ), g_cut x ∂(μ.map (fun y ↦ -y))) =
          (∫ x in Ici (0 : ℝ), (g_tr x - g_cut x) ∂μ) -
            ∫ x in Ici (0 : ℝ), (g_tr x - g_cut x) ∂(μ.map (fun y ↦ -y)) := by
        rw [integral_sub (hg_tr_int μ) (hg_cut_int μ),
          integral_sub (hg_tr_int (μ.map (fun y ↦ -y))) (hg_cut_int (μ.map (fun y ↦ -y)))]; ring
      rw [hdiff_eq]
      have hbd1 := hdiff_tail μ
      have hbd2 := hdiff_tail (μ.map (fun y ↦ -y))
      rw [map_neg_real_Ioi] at hbd2
      have hR_tail1 : (R / u) * μ.real (Ioi (R / u)) ≤ K₁ := by
        simpa only [Real.rpow_one] using hbdR (R / u) hM_R
      have hR_tail2 : (R / u) * μ.real (Iio (-(R / u))) ≤ K₂ := by
        simpa only [Real.rpow_one] using hbdL (R / u) hM_R
      calc |∫ x in Ici (0 : ℝ), (g_tr x - g_cut x) ∂μ -
              ∫ x in Ici (0 : ℝ), (g_tr x - g_cut x) ∂(μ.map (fun y ↦ -y))|
          ≤ 2 * μ.real (Ioi (R / u)) + 2 * μ.real (Iio (-(R / u))) :=
            (abs_sub _ _).trans (add_le_add hbd1 hbd2)
        _ = 2 * R⁻¹ * ((R / u) * μ.real (Ioi (R / u)) + (R / u) * μ.real (Iio (-(R / u)))) * u := by
            field_simp [hR0.ne', hu.ne']
        _ ≤ 2 * R⁻¹ * (K₁ + K₂) * u := by gcongr
        _ = 2 * (K₁ + K₂) * R⁻¹ * u := by ring
    have hL_lim : Tendsto L_im atTop (𝓝 (c * (1 - Real.eulerMascheroniConstant))) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds.sub tendsto_const_nhds).add
          Real.tendsto_cosineIntegral_atTop).const_mul c
    exact tendsto_of_cutoff_approx hf_lim herr
      (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * (K₁ + K₂))) hL_lim
  have hcomb : Tendsto (fun u : ℝ ↦
      (((charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ u⁻¹ : ℂ)) / (u : ℂ)).re : ℂ) +
        (((charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ u⁻¹ : ℂ)) / (u : ℂ)).im : ℂ) *
          Complex.I)
      (𝓝[>] 0)
      (𝓝 (-((stableAttrScale 1 c : ℝ) : ℂ) +
        ((c * (1 - Real.eulerMascheroniConstant) : ℝ) : ℂ) * Complex.I)) := by
    have hlim := ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
    simpa only [Complex.ofReal_neg, Function.comp_apply] using hlim
  exact hcomb.congr fun u ↦ Complex.re_add_im _

private lemma tendsto_charFun_sub_one_sub_I_mul_truncatedMean_div_of_right_tail {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦
        (charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ |u|⁻¹ : ℂ)) / ((|u| : ℝ) : ℂ) +
          ((stableAttrScale 1 c : ℝ) : ℂ) -
          Complex.I * ((Real.sign u * (c * (1 - Real.eulerMascheroniConstant)) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  have hpos : Tendsto (fun u : ℝ ↦
      (charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ |u|⁻¹ : ℂ)) / ((|u| : ℝ) : ℂ) +
        ((stableAttrScale 1 c : ℝ) : ℂ) -
        Complex.I * ((Real.sign u * (c * (1 - Real.eulerMascheroniConstant)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_charFun_sub_one_sub_I_mul_truncatedMean_div_nhdsGT_zero hc hRight
      hLeft).sub_const (-((stableAttrScale 1 c : ℝ) : ℂ) +
        ((c * (1 - Real.eulerMascheroniConstant) : ℝ) : ℂ) * Complex.I)
    rw [sub_self] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [abs_of_pos hu, Real.sign_of_pos hu, one_mul]; ring
  have hneg : Tendsto (fun u : ℝ ↦
      (charFun μ u - 1 - Complex.I * (u : ℂ) * (truncatedMean μ |u|⁻¹ : ℂ)) / ((|u| : ℝ) : ℂ) +
        ((stableAttrScale 1 c : ℝ) : ℂ) -
        Complex.I * ((Real.sign u * (c * (1 - Real.eulerMascheroniConstant)) : ℝ) : ℂ))
      (𝓝[<] 0) (𝓝 0) := by
    have hneg_map : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact neg_pos.mpr hu)
    have hconj := (Complex.continuous_conj.tendsto 0).comp (hpos.comp hneg_map)
    rw [map_zero] at hconj
    refine hconj.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
    simp only [Function.comp_apply, map_sub, map_add, map_div₀, map_one, map_mul,
      Complex.conj_ofReal, Complex.conj_I, abs_neg, Real.sign_of_pos (neg_pos.mpr hu),
      Real.sign_of_neg hu]
    rw [show starRingEnd ℂ (charFun μ (-u)) = charFun μ u by
      rw [charFun_neg, starRingEnd_self_apply]]
    push_cast; ring
  rw [← nhdsLT_sup_nhdsGT]; exact tendsto_sup.mpr ⟨hneg, hpos⟩

private lemma tendsto_charFun_iid_sum_one_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 < c) (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map (fun ω ↦
        ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))) t)
      atTop (𝓝 (charFun (stableAttrOneMeasure 1 c
        (c * (1 - Real.eulerMascheroniConstant))) t)) := by
  have hcf_eq : ∀ n : ℕ, charFun (P.map (fun ω ↦
      ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))) t =
      (Complex.exp (-(((n : ℝ)⁻¹ * truncatedMean μ n * t : ℝ) : ℂ) * Complex.I) *
        charFun μ ((n : ℝ)⁻¹ * t)) ^ n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, inv_zero, zero_mul, sub_zero, pow_zero]
      rw [Measure.map_const, measure_univ, one_smul, charFun_dirac]; simp
    · rw [charFun_iid_affine_sum hIndep hLaw ((n : ℝ)⁻¹) ((n : ℝ) * truncatedMean μ n) t n,
        mul_pow, ← Complex.exp_natCast_mul]
      congr 1; congr 1
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      push_cast; field_simp [hnR]
  simp_rw [hcf_eq]
  rw [charFun_stableAttrOneMeasure (by simp : |(1 : ℝ)| ≤ 1)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have ht0 : 0 < |t| := abs_pos.mpr ht
    have hu_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const t) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) ht
    let e : ℕ → ℂ := fun n ↦
      Complex.exp (-(((n : ℝ)⁻¹ * truncatedMean μ n * t : ℝ) : ℂ) * Complex.I)
    let m : ℕ → ℝ := fun n ↦ truncatedMean μ n
    let M : ℕ → ℝ := fun n ↦ truncatedMean μ ((n : ℝ) / |t|)
    have hm_div : Tendsto (fun n : ℕ ↦ m n / n) atTop (𝓝 0) :=
      (tendsto_truncatedMean_div_atTop hRight hLeft).comp tendsto_natCast_atTop_atTop
    have hm_sq_div : Tendsto (fun n : ℕ ↦ m n ^ 2 / n) atTop (𝓝 0) :=
      (tendsto_truncatedMean_sq_div_atTop hRight hLeft).comp tendsto_natCast_atTop_atTop
    have hM_sub : Tendsto (fun n : ℕ ↦ M n - m n) atTop (𝓝 (-c * Real.log |t|)) :=
      (tendsto_truncatedMean_div_sub_truncatedMean hRight hLeft ht).comp tendsto_natCast_atTop_atTop
    have hum : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * m n * t)) atTop (𝓝 0) := by
      have h0 := hm_div.const_mul t
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by dsimp only [m]; ring
    have he_lim : Tendsto e atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (-(((n : ℝ)⁻¹ * m n * t : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
        simpa only [Complex.ofReal_zero, neg_zero, zero_mul, Function.comp_apply] using
          ((Complex.continuous_ofReal.tendsto 0).comp hum).neg.mul_const Complex.I
      change Tendsto (fun n : ℕ ↦ Complex.exp (-(((n : ℝ)⁻¹ * m n * t : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 1)
      simpa only [Complex.exp_zero, Function.comp_def] using
        (Complex.continuous_exp.tendsto 0).comp h0
    have hcf_exp : Tendsto (fun n : ℕ ↦
        (n : ℂ) * (charFun μ ((n : ℝ)⁻¹ * t) - 1 -
          Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ))) atTop
        (𝓝 (-(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
          ((c * (1 - Real.eulerMascheroniConstant) * t : ℝ) : ℂ) * Complex.I)) := by
      have hbase := ((tendsto_charFun_sub_one_sub_I_mul_truncatedMean_div_of_right_tail hc hRight
        hLeft).comp hu_zero).const_mul ((|t| : ℝ) : ℂ)
      have hconst := hbase.sub_const (((|t| : ℝ) : ℂ) * (((stableAttrScale 1 c : ℝ) : ℂ) -
        Complex.I * ((Real.sign t * (c * (1 - Real.eulerMascheroniConstant)) : ℝ) : ℂ)))
      rw [mul_zero, zero_sub] at hconst
      have hlim_eq : -(((|t| : ℝ) : ℂ) * (((stableAttrScale 1 c : ℝ) : ℂ) -
          Complex.I * ((Real.sign t * (c * (1 - Real.eulerMascheroniConstant)) : ℝ) : ℂ))) =
          -(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
            ((c * (1 - Real.eulerMascheroniConstant) * t : ℝ) : ℂ) * Complex.I := by
        have hst : |t| * Real.sign t = t := by
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
          · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        · ring
        · linear_combination c * (1 - Real.eulerMascheroniConstant) * hst
      rw [hlim_eq] at hconst
      refine hconst.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
      have habs : |(n : ℝ)⁻¹ * t| = (n : ℝ)⁻¹ * |t| := by rw [abs_mul, abs_of_pos hinv]
      have hsign : Real.sign ((n : ℝ)⁻¹ * t) = Real.sign t := by
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hinv hlt), Real.sign_of_neg hlt]
        · rw [Real.sign_of_pos (mul_pos hinv hgt), Real.sign_of_pos hgt]
      simp only [Function.comp_apply, habs, hsign]
      have hM_eq : ((n : ℝ)⁻¹ * |t|)⁻¹ = (n : ℝ) / |t| := by
        rw [mul_inv, inv_inv, div_eq_mul_inv]
      rw [hM_eq]
      have htC : ((|t| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hnC : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      dsimp only [M]; push_cast; field_simp [htC, hnC]; ring
    have h1 := he_lim.mul hcf_exp
    rw [one_mul] at h1
    have hrem_exp : Tendsto (fun n : ℕ ↦ (n : ℂ) * ((e n - 1 +
        Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (m n : ℂ)) *
        (1 + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ)))) atTop (𝓝 0) := by
      have hM_div : Tendsto (fun n : ℕ ↦ M n / n) atTop (𝓝 0) := by
        have hsum : Tendsto (fun n : ℕ ↦ m n / n + (M n - m n) / n) atTop (𝓝 0) := by
          simpa only [add_zero, zero_div] using
            hm_div.add (hM_sub.div_atTop tendsto_natCast_atTop_atTop)
        exact hsum.congr fun n ↦ by ring
      have hbd_prod : Tendsto (fun n : ℕ ↦ (t ^ 2 * (m n ^ 2 / n)) *
          (1 + |t| * |M n / n|)) atTop (𝓝 0) := by
        have hnorm_M : Tendsto (fun n : ℕ ↦ 1 + |t| * |M n / n|) atTop (𝓝 1) := by
          simpa only [abs_zero, mul_zero, add_zero] using
            tendsto_const_nhds.add ((hM_div.abs).const_mul |t|)
        simpa only [mul_zero, zero_mul] using (hm_sq_div.const_mul (t ^ 2)).mul hnorm_M
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_prod)
      filter_upwards [eventually_ge_atTop 1,
        hum.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn hball
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      let x : ℂ := -(((n : ℝ)⁻¹ * m n * t : ℝ) : ℂ) * Complex.I
      have hx_norm : ‖x‖ ≤ 1 := by
        dsimp only [x]
        rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact (by simpa [Real.dist_eq] using hball : |(n : ℝ)⁻¹ * m n * t| < 1).le
      have hexp := Complex.norm_exp_sub_one_sub_id_le hx_norm
      have hx_eq : e n - 1 + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (m n : ℂ) =
          Complex.exp x - 1 - x := by
        dsimp only [e, x]; push_cast; ring
      have h1M : ‖(1 : ℂ) + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ)‖ ≤
          1 + |t| * |M n / n| := by
        refine (norm_add_le _ _).trans (add_le_add norm_one.le ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hn0)]
        exact le_of_eq (by
          rw [div_eq_mul_inv, mul_comm (M n) _, abs_mul, abs_of_pos (inv_pos.mpr hn0)]; ring)
      rw [norm_mul, norm_mul, hx_eq]
      calc ‖(n : ℂ)‖ * (‖Complex.exp x - 1 - x‖ *
            ‖1 + Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) * (M n : ℂ)‖)
          ≤ (n : ℝ) * (‖x‖ ^ 2 * (1 + |t| * |M n / n|)) := by
            rw [Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hexp h1M (norm_nonneg _) (sq_nonneg _))
              (Nat.cast_nonneg n)
        _ = (t ^ 2 * (m n ^ 2 / n)) * (1 + |t| * |M n / n|) := by
            dsimp only [x]
            rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              sq_abs]
            field_simp [hn0.ne']
    have hprod_term : Tendsto (fun n : ℕ ↦ (n : ℂ) * ((((n : ℝ)⁻¹ * t : ℝ) : ℂ) ^ 2 *
        ((m n : ℂ) * (M n : ℂ)))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ t ^ 2 * (m n ^ 2 / n) +
          t ^ 2 * (m n / n) * (M n - m n)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul, add_zero] using
          (hm_sq_div.const_mul (t ^ 2)).add ((hm_div.const_mul (t ^ 2)).mul hM_sub)
      have hC := (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine hC.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply]; push_cast; field_simp [hn0.ne']; ring
    have hdrift : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Complex.I * (((n : ℝ)⁻¹ * t : ℝ) : ℂ) *
        ((M n : ℂ) - (m n : ℂ)))) atTop (𝓝 ((-((c * t * Real.log |t| : ℝ) : ℂ)) * Complex.I)) := by
      have hC := ((Complex.continuous_ofReal.tendsto _).comp
        (hM_sub.const_mul t)).mul_const Complex.I
      have hval : ((t * (-c * Real.log |t|) : ℝ) : ℂ) * Complex.I =
          (-((c * t * Real.log |t| : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hval] at hC
      refine hC.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_apply]; push_cast; field_simp [hnC]
    refine tendsto_pow_exp_of_tendsto_mul_sub_one ?_
    have htot := ((h1.add hrem_exp).add hprod_term).add hdrift
    rw [add_zero, add_zero, show (-(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
        ((c * (1 - Real.eulerMascheroniConstant) * t : ℝ) : ℂ) * Complex.I) +
        (-((c * t * Real.log |t| : ℝ) : ℂ)) * Complex.I =
      -(((stableAttrScale 1 c : ℝ) * |t| : ℝ) : ℂ) +
        ((c * (1 - Real.eulerMascheroniConstant) * t -
          2 / Real.pi * 1 * (stableAttrScale 1 c : ℝ) * t * Real.log |t| : ℝ) : ℂ) * Complex.I by
      rw [stableAttrScale_one_coe_of_pos hc]; push_cast; field_simp [Real.pi_ne_zero]; ring] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [e, m, M]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- **Generalized Central Limit Theorem at $\alpha = 1$ (`ProbabilityMeasure` form, right Pareto
tail)**: for i.i.d. random variables with $y\,\mu([y, \infty)) \to c > 0$ and
$y\,\mu((-\infty, -y]) \to 0$, $n^{-1}(\sum_{k < n} X_k - n\,\mathrm{truncatedMean}(\mu, n))$
converges weakly to `stableAttrOneMeasure 1 c (c * (1 - γ))`. -/
theorem tendsto_probabilityMeasure_stable_one_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c) (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦
          ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n)),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub
            aemeasurable_const))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant)),
        isProbabilityMeasure_stableAttrOneMeasure (by simp) _ _⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    tendsto_charFun_iid_sum_one_of_right_tail hc hIndep hLaw hRight hLeft t

/-- **Generalized Central Limit Theorem at $\alpha = 1$ (`TendstoInDistribution` form, right
Pareto tail)**: convergence in distribution of
$n^{-1}(\sum_{k < n} X_k - n\,\mathrm{truncatedMean}(\mu, n))$ to
`stableAttrOneMeasure 1 c (c * (1 - γ))`. -/
theorem tendstoInDistribution_stable_one_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : 0 < c) (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0))
    (hZ : HasLaw Z (stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))
      atTop Z (fun _ ↦ P) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_const.mul
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub aemeasurable_const))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact tendsto_charFun_iid_sum_one_of_right_tail hc hIndep hLaw hRight hLeft t

private lemma integral_min_eq_truncatedMean_add_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : 0 ≤ᵐ[μ] id) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x : ℝ, min x R ∂μ = truncatedMean μ R + R * μ.real (Ioi R) := by
  have hmin_int : Integrable (fun x : ℝ ↦ min x R) μ := by
    refine Integrable.of_bound (by fun_prop) R ?_
    filter_upwards [hnn] with x (hx : 0 ≤ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hR)]
    exact min_le_right x R
  have hS : MeasurableSet {x : ℝ | |x| ≤ R} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [← integral_add_compl hS hmin_int, truncatedMean_def]
  congr 1
  · refine setIntegral_congr_ae hS ?_
    filter_upwards [hnn] with x (hx : 0 ≤ x) (hxR : |x| ≤ R)
    rw [abs_of_nonneg hx] at hxR; exact min_eq_left hxR
  · have hcompl_eq : {x : ℝ | |x| ≤ R}ᶜ ∩ {x : ℝ | 0 ≤ x} = Ioi R ∩ {x : ℝ | 0 ≤ x} := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_Ioi, not_le]
      constructor
      · rintro ⟨hxR, hx⟩; rw [abs_of_nonneg hx] at hxR; exact ⟨hxR, hx⟩
      · rintro ⟨hxR, hx⟩; rw [abs_of_nonneg hx]; exact ⟨hxR, hx⟩
    have hcongr1 : ∫ x in {x : ℝ | |x| ≤ R}ᶜ, min x R ∂μ = ∫ x in Ioi R, min x R ∂μ := by
      rw [← integral_indicator hS.compl, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      filter_upwards [hnn] with x (hx : 0 ≤ x)
      by_cases h1 : x ∈ {x : ℝ | |x| ≤ R}ᶜ
      · have h2 : x ∈ Ioi R := (hcompl_eq ▸ Set.mem_inter h1 hx).1
        simp [Set.indicator, h1, h2]
      · have h2 : x ∉ Ioi R := fun hm ↦ h1 (hcompl_eq.symm ▸ Set.mem_inter hm hx).1
        simp [Set.indicator, h1, h2]
    rw [hcongr1]
    have hcongr2 : ∫ x in Ioi R, min x R ∂μ = ∫ _ in Ioi R, R ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ min_eq_right hx.le
    rw [hcongr2, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Nonnegative $\alpha = 1$ Generalized Central Limit Theorem (`min x n` centering)**:
when $0 \le X_k$ almost surely and $y\,\mu([y, \infty)) \to c > 0$, replacing
$\mathrm{truncatedMean}(\mu, n)$ by $\int \min(x, n)\,\mathrm{d}\mu(x) =
\mathrm{truncatedMean}(\mu, n) + n\,\mu((n, \infty))$ shifts the $S_1$ location by $-c$, giving
weak convergence in distribution to `stableAttrOneMeasure 1 c (-c * γ)`. -/
theorem tendstoInDistribution_stable_one_of_right_tail_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : 0 < c) (hnn : 0 ≤ᵐ[μ] id)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y * μ.real (Ici y)) atTop (𝓝 c))
    (hZ : HasLaw Z (stableAttrOneMeasure 1 c (-c * Real.eulerMascheroniConstant)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ x : ℝ, min x n ∂μ))
      atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_stableAttrOneMeasure (by simp : |(1 : ℝ)| ≤ 1) c
    (c * (1 - Real.eulerMascheroniConstant))
  have hLeft : Tendsto (fun y : ℝ ↦ y * μ.real (Iic (-y))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y (hy : 0 < y)
    have hzero : μ (Iic (-y)) = 0 := measure_mono_null (fun x (hx : x ≤ -y) ↦ by
      change ¬ (0 ≤ x); linarith) (ae_iff.mp hnn)
    simp [Measure.real, hzero]
  have hW : TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))) :=
    tendstoInDistribution_stable_one_of_right_tail hc hIndep hLaw hRight hLeft HasLaw.id
  let D : ℕ → Ω → ℝ := fun n _ ↦ if n = 0 then 0 else -(n : ℝ) * μ.real (Ioi n)
  have hD_lim : Tendsto (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else -(n : ℝ) * μ.real (Ioi n))
      atTop (𝓝 (-c)) := by
    have hR_open := (tendsto_rpow_mul_Ioi_of_Ici (α := 1)
      (by simpa only [Real.rpow_one] using hRight)).comp tendsto_natCast_atTop_atTop
    have hneg := hR_open.neg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Real.rpow_one, show n ≠ 0 by omega, ↓reduceIte]
    ring
  have hD_meas : TendstoInMeasure P D atTop (fun _ ↦ -c) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ hD_lim)
  have hadd := hW.add_of_tendstoInMeasure_const hD_meas (fun _ ↦ aemeasurable_const)
  have hshift_law : HasLaw (fun x : ℝ ↦ x + (-c))
      (stableAttrOneMeasure 1 c (-c * Real.eulerMascheroniConstant))
      (stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [stableAttrOneMeasure_def, stableAttrOneMeasure_def,
      show (fun x : ℝ ↦ x + (-c)) = fun x ↦ -c + 1 * x by ext x; ring,
      TauCeti.Probability.stableMeasure_map_affine (Or.inl one_ne_zero)]
    simp only [Real.sign_one, nnNorm_one, one_mul, stableAttrOneLoc_def]
    congr 1; ring
  have htarget_eq : (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * ∫ x : ℝ, min x n ∂μ)) =
      fun n ↦ (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * truncatedMean μ n)) n + D n := by
    ext n ω
    rcases eq_or_ne n 0 with rfl | hn
    · simp [D]
    · simp only [Pi.add_apply, D, hn, ↓reduceIte]
      rw [integral_min_eq_truncatedMean_add_tail hnn (Nat.cast_nonneg n)]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hnR]; ring
  rw [htarget_eq]
  refine ⟨hadd.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap_eq : ((stableAttrOneMeasure 1 c (c * (1 - Real.eulerMascheroniConstant))).map
      (fun x ↦ x + (-c))).toProbabilityMeasure = (P'.map Z).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hshift_law.map_eq.trans hZ.map_eq.symm)
  exact hmap_eq ▸ hadd.tendsto

end AlphaOne

/-! ### Non-Vacuity Witnesses: $\mathrm{Pareto}(1, \alpha)$ for $\alpha \in (0, 1]$ -/

section ParetoWitness

/-- For every $\alpha > 0$, the unit-scale Pareto law `paretoMeasure 1 α` has exact power-law
right tail $y^\alpha\,\mathrm{paretoMeasure}(1, \alpha)([y, \infty)) = 1$ for $y \ge 1$, hence
limit $1$ as $y \to \infty$. -/
theorem tendsto_rpow_mul_paretoMeasure_Ici {α : ℝ} (hα : 0 < α) :
    Tendsto (fun y : ℝ ↦ y ^ α * (paretoMeasure 1 α).real (Ici y))
      atTop (𝓝 1) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hae : (Ici y : Set ℝ) =ᵐ[paretoMeasure 1 α] Ioi y := by
    have hne : ∀ᵐ x ∂paretoMeasure 1 α, x ≠ y := by
      rw [ae_iff]
      simp [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton _)]
    filter_upwards [hne] with x hx; simp [le_iff_lt_or_eq, hx.symm]
  rw [measureReal_congr hae, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα y,
    ite_eq_right (not_lt.mpr hy), one_div, Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le,
    sub_sub_cancel, ← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]

/-- For every $\alpha > 0$, `paretoMeasure 1 α` vanishes on $(-\infty, -y]$ for $y > -1$ and hence
has zero left Pareto tail. -/
theorem tendsto_rpow_mul_paretoMeasure_Iic_neg {α : ℝ} (_hα : 0 < α) :
    Tendsto (fun y : ℝ ↦ y ^ α * (paretoMeasure 1 α).real (Iic (-y)))
      atTop (𝓝 0) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
  have hzero : paretoMeasure 1 α (Iic (-y)) = 0 :=
    measure_mono_null (fun x (hx : x ≤ -y) ↦ show ¬ ((1 : ℝ) ≤ x) by linarith)
      (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α))
  simp [Measure.real, hzero]

/-- For every $\alpha > 0$, the identity is `paretoMeasure 1 α`-a.e. nonnegative. -/
theorem ae_nonneg_id_paretoMeasure (α : ℝ) :
    (0 : ℝ → ℝ) ≤ᵐ[paretoMeasure 1 α] id :=
  (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun _ hx ↦ zero_le_one.trans hx

/-- Explicit truncated mean of `paretoMeasure 1 1`: for $1 \le R$,
$\mathrm{truncatedMean}(\mathrm{Pareto}(1, 1), R) = \log R$. -/
theorem truncatedMean_paretoMeasure_one {R : ℝ} (hR : 1 ≤ R) :
    truncatedMean (paretoMeasure 1 1) R = Real.log R := by
  have hS : MeasurableSet {x : ℝ | |x| ≤ R} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [truncatedMean_def, ← integral_indicator hS,
    TauCeti.Probability.integral_paretoMeasure_eq zero_le_one zero_le_one]
  have hae : (fun x : ℝ ↦
      paretoPDFReal 1 1 x • ({x : ℝ | |x| ≤ R}.indicator (fun x ↦ x) x)) =ᵐ[volume]
      ((Ioc 1 R).indicator (fun x : ℝ ↦ x⁻¹)) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hxne
    rw [smul_eq_mul]
    by_cases hx1 : 1 < x
    · have hpdf : paretoPDFReal 1 1 x = x ^ (-2 : ℝ) := by
        rw [paretoPDFReal]; split_ifs with h
        · norm_num
        · exact absurd hx1.le h
      by_cases hxR : x ≤ R
      · have habs : |x| ≤ R := by rwa [abs_of_pos (zero_lt_one.trans hx1)]
        rw [Set.indicator_of_mem habs, Set.indicator_of_mem (mem_Ioc.mpr ⟨hx1, hxR⟩), hpdf,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (zero_lt_one.trans hx1).le,
          Real.rpow_natCast]
        field_simp [(zero_lt_one.trans hx1).ne']
      · have habs : ¬ |x| ≤ R := by rw [abs_of_pos (zero_lt_one.trans hx1)]; exact hxR
        rw [Set.indicator_of_notMem habs,
          Set.indicator_of_notMem (fun (h : x ∈ Ioc 1 R) ↦ hxR h.2), mul_zero]
    · push Not at hx1
      have hlt : x < 1 := lt_of_le_of_ne hx1 hxne
      rw [show paretoPDFReal 1 1 x = 0 from by simp [paretoPDFReal, hlt], zero_mul,
        Set.indicator_of_notMem (fun (h : x ∈ Ioc 1 R) ↦ not_le.mpr h.1 hx1)]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hR,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR), div_one]

/-- Explicit truncated expectation of `min x R` under `paretoMeasure 1 1`: for $1 \le R$,
$\int \min(x, R)\,\mathrm{d}\mathrm{Pareto}(1, 1)(x) = \log R + 1$. -/
theorem integral_min_paretoMeasure_one {R : ℝ} (hR : 1 ≤ R) :
    ∫ x : ℝ, min x R ∂(paretoMeasure 1 1) = Real.log R + 1 := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one one_pos
  rw [integral_min_eq_truncatedMean_add_tail (ae_nonneg_id_paretoMeasure 1) (zero_le_one.trans hR),
    truncatedMean_paretoMeasure_one hR, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one one_pos R,
    ite_eq_right (not_lt.mpr hR), one_div, Real.rpow_one, sub_sub_cancel]
  field_simp [(zero_lt_one.trans_le hR).ne']

/-- **Non-vacuity witness for $\alpha \in (0, 1)$ (`ProbabilityMeasure` form)**: i.i.d.
$\mathrm{Pareto}(1, \alpha)$ random variables (with non-integrable identity) converge weakly under
scaling $n^{-1/\alpha}$ without centering to `stableAttrMeasure α 1 1`. -/
theorem tendsto_probabilityMeasure_stable_paretoMeasure_of_lt_one {α : ℝ} (hα : α ∈ Ioo 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 α) P) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrMeasure α 1 1,
        isProbabilityMeasure_stableAttrMeasure_of_lt_one hα (by simp) 1⟩) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα.1
  exact tendsto_probabilityMeasure_stable_of_right_tail_of_lt_one hα zero_lt_one hIndep hLaw
    (tendsto_rpow_mul_paretoMeasure_Ici hα.1) (tendsto_rpow_mul_paretoMeasure_Iic_neg hα.1)

/-- **Non-vacuity witness for $\alpha \in (0, 1)$ (`TendstoInDistribution` form)**: i.i.d.
$\mathrm{Pareto}(1, \alpha)$ partial sums scaled by $n^{-1/\alpha}$ converge in distribution
without centering to `stableAttrMeasure α 1 1` (while `¬ Integrable id (paretoMeasure 1 α)`). -/
theorem tendstoInDistribution_stable_paretoMeasure_of_lt_one {α : ℝ} (hα : α ∈ Ioo 0 1)
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 α) P)
    (hZ : HasLaw Z (stableAttrMeasure α 1 1) P') :
    ¬ Integrable id (paretoMeasure 1 α) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)
        atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα.1
  refine ⟨TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one hα.1 hα.2.le,
    tendstoInDistribution_stable_of_right_tail_of_lt_one hα zero_lt_one hIndep hLaw
      (tendsto_rpow_mul_paretoMeasure_Ici hα.1) (tendsto_rpow_mul_paretoMeasure_Iic_neg hα.1) hZ⟩

/-- **Non-vacuity witness for $\alpha = 1$ (`ProbabilityMeasure` form)**: i.i.d.
$\mathrm{Pareto}(1, 1)$ partial sums centered by $n\,\mathrm{truncatedMean}$ converge weakly to
`stableAttrOneMeasure 1 1 (1 - γ)`. -/
theorem tendsto_probabilityMeasure_stable_one_paretoMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 1) P) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω -
            (n : ℝ) * truncatedMean (paretoMeasure 1 1) n)),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable).sub
            aemeasurable_const))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrOneMeasure 1 1 (1 - Real.eulerMascheroniConstant),
        isProbabilityMeasure_stableAttrOneMeasure (by simp) _ _⟩) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one one_pos
  simpa only [one_mul] using tendsto_probabilityMeasure_stable_one_of_right_tail one_pos hIndep hLaw
    (by simpa only [Real.rpow_one] using tendsto_rpow_mul_paretoMeasure_Ici one_pos)
    (by simpa only [Real.rpow_one] using tendsto_rpow_mul_paretoMeasure_Iic_neg one_pos)

/-- **Non-vacuity witness for $\alpha = 1$ (`min x n`-centering)**: for i.i.d.
$\mathrm{Pareto}(1, 1)$ random variables, $n^{-1}(\sum_{k < n} X_k - n \int \min(x, n))$
converges in distribution to `stableAttrOneMeasure 1 1 (-γ)`. -/
theorem tendstoInDistribution_stable_one_paretoMeasure_min {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 1) P)
    (hZ : HasLaw Z (stableAttrOneMeasure 1 1 (-Real.eulerMascheroniConstant)) P') :
    ¬ Integrable id (paretoMeasure 1 1) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω -
            (n : ℝ) * ∫ x : ℝ, min x n ∂(paretoMeasure 1 1)))
        atTop Z (fun _ ↦ P) P' := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one one_pos
  refine ⟨TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one one_pos le_rfl, ?_⟩
  simpa only [neg_one_mul] using tendstoInDistribution_stable_one_of_right_tail_min one_pos
    (ae_nonneg_id_paretoMeasure 1) hIndep hLaw
    (by simpa only [Real.rpow_one] using tendsto_rpow_mul_paretoMeasure_Ici one_pos)
    (by simpa only [neg_one_mul] using hZ)

/-- **Explicit logarithmic centering for $\mathrm{Pareto}(1, 1)$**:
$n^{-1}\sum_{k < n} X_k - (\log n + 1)$ converges in distribution to
`stableAttrOneMeasure 1 1 (-γ)`. -/
theorem tendstoInDistribution_stable_one_paretoMeasure_log {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (paretoMeasure 1 1) P)
    (hZ : HasLaw Z (stableAttrOneMeasure 1 1 (-Real.eulerMascheroniConstant)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * (Real.log n + 1)))
      atTop Z (fun _ ↦ P) P' := by
  have hmin := (tendstoInDistribution_stable_one_paretoMeasure_min hIndep hLaw hZ).2
  refine ⟨fun _ ↦ aemeasurable_const.mul ((Finset.aemeasurable_fun_sum _ fun k _ ↦
    (hLaw k).aemeasurable).sub aemeasurable_const), hZ.aemeasurable, ?_⟩
  refine hmin.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  ext : 1
  simp only [integral_min_paretoMeasure_one (Nat.one_le_cast.mpr hn)]

end ParetoWitness

end ProbabilityTheory

