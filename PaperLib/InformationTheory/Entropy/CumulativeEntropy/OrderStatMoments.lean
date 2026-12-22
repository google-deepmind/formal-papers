module

public import PaperLib.InformationTheory.Entropy.Extropy.OrderStatistics
public import PaperLib.Statistics.Survival.MonotoneHazard
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Quantile

/-!
# Order-Statistic Moment Bounds via Quantiles and Aging

This module develops quantile representations, integrability, symmetry relations, and classical
moment inequalities for extreme order statistics of i.i.d. real random variables:

- Measure domination (`orderStatMeasure_le_smul`, `maxOrderStatMeasure_le_smul`,
  `minOrderStatMeasure_le_smul`) and resulting `Lᵖ`/integrability transfer
  (`memLp_pow_maxOrderStatMeasure`, `memLp_pow_minOrderStatMeasure`,
  `integrable_id_maxOrderStatMeasure`, `integrable_sq_maxOrderStatMeasure`,
  `integrable_id_minOrderStatMeasure`, `integrable_sq_minOrderStatMeasure`);
- Beta-quantile law presentations and quantile integral representations
  (`integral_maxOrderStatMeasure_eq_integral_quantile`,
  `integral_minOrderStatMeasure_eq_integral_quantile`, centered variants);
- Hartley--David--Gumbel (1954) extreme-expectation bounds
  (`integral_maxOrderStatMeasure_le_hdg`, `sub_integral_minOrderStatMeasure_le_hdg`);
- Arnold--Balakrishnan (1989) range bounds
  (`integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le`,
  `integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le_sqrt_two_mul`);
- Symmetric David--Nagaraja (2003) and Arnold--Balakrishnan (1989) bounds
  (`davidNagarajaCoeff`, `half_davidNagarajaCoeff_eq`,
  `integral_maxOrderStatMeasure_sub_eq_sub_minOrderStatMeasure`,
  `integral_maxOrderStatMeasure_le_arnoldBalakrishnan_symm`,
  `integral_maxOrderStatMeasure_le_davidNagaraja_symm`,
  `integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le_symm`);
- Rychlik (2001) NWU/DFR sample-minimum bounds
  (`integral_minOrderStatMeasure_le_div_of_isNWU`,
  `sq_integral_id_le_half_integral_sq_of_isNWU`,
  `integral_minOrderStatMeasure_le_rychlik_of_isNWU`,
  `integral_minOrderStatMeasure_le_rychlik_of_isDFR`).

## Main declarations

- `PaperLib.InformationTheory.memLp_pow_maxOrderStatMeasure`,
  `PaperLib.InformationTheory.memLp_pow_minOrderStatMeasure`
- `PaperLib.InformationTheory.integral_maxOrderStatMeasure_eq_integral_quantile`,
  `PaperLib.InformationTheory.integral_minOrderStatMeasure_eq_integral_quantile`
- `PaperLib.InformationTheory.integral_maxOrderStatMeasure_le_hdg`,
  `PaperLib.InformationTheory.sub_integral_minOrderStatMeasure_le_hdg`
- `PaperLib.InformationTheory.integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le`,
  `PaperLib.InformationTheory.integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le_sqrt_two_mul`
- `PaperLib.InformationTheory.davidNagarajaCoeff`,
  `PaperLib.InformationTheory.half_davidNagarajaCoeff_eq`,
  `PaperLib.InformationTheory.integral_maxOrderStatMeasure_le_arnoldBalakrishnan_symm`,
  `PaperLib.InformationTheory.integral_maxOrderStatMeasure_le_davidNagaraja_symm`
- `PaperLib.InformationTheory.integral_minOrderStatMeasure_le_rychlik_of_isNWU`,
  `PaperLib.InformationTheory.integral_minOrderStatMeasure_le_rychlik_of_isDFR`

## References

* Narayanaswamy Balakrishnan, Francesco Buono, Maria Longobardi, *On cumulative entropies in
  terms of moments of order statistics*, arXiv:2009.02029 (2020) (source licensed under CC0
  1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Nat

namespace PaperLib.InformationTheory

/-! ### Measure Domination, `Lᵖ` Transfer, and Affine / Reflection Laws -/

section MeasureTransfer

/-- Any `k`-th order-statistic law of `n` i.i.d. draws from `μ` is dominated by `n • μ`. -/
theorem orderStatMeasure_le_smul {n : ℕ} (k : Fin n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    orderStatMeasure n k μ ≤ (n : ℝ≥0∞) • μ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [orderStatMeasure_def, Measure.map_apply (TauCeti.measurable_orderStatistic k) hs,
    smul_apply, smul_eq_mul]
  have hsub : TauCeti.orderStatistic k ⁻¹' s ⊆
      ⋃ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' s := by
    intro x hx
    rw [Set.mem_preimage, TauCeti.orderStatistic_def] at hx
    exact Set.mem_iUnion.mpr ⟨Tuple.sort x k, hx⟩
  calc
    (Measure.pi fun _ : Fin n ↦ μ) (TauCeti.orderStatistic k ⁻¹' s)
        ≤ (Measure.pi fun _ : Fin n ↦ μ) (⋃ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' s) :=
          measure_mono hsub
    _ ≤ ∑ i : Fin n, (Measure.pi fun _ : Fin n ↦ μ) ((fun x : Fin n → ℝ ↦ x i) ⁻¹' s) :=
          measure_iUnion_fintype_le _ _
    _ = ∑ _ : Fin n, μ s := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
            hs.nullMeasurableSet
    _ = (n : ℝ≥0∞) * μ s := by simp

/-- The sample-maximum law of `n` i.i.d. draws from `μ` is dominated by `n • μ`. -/
theorem maxOrderStatMeasure_le_smul (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    maxOrderStatMeasure n μ ≤ (n : ℝ≥0∞) • μ := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [maxOrderStatMeasure_eq_orderStatMeasure (Nat.one_le_iff_ne_zero.mpr hn)]
    exact orderStatMeasure_le_smul _ μ

/-- The sample-minimum law of `n` i.i.d. draws from `μ` is dominated by `n • μ`. -/
theorem minOrderStatMeasure_le_smul (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    minOrderStatMeasure n μ ≤ (n : ℝ≥0∞) • μ := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [minOrderStatMeasure_eq_orderStatMeasure (Nat.one_le_iff_ne_zero.mpr hn)]
    exact orderStatMeasure_le_smul _ μ

/-- General `L^q` membership transfer for `k`-th order statistics. -/
theorem memLp_orderStatMeasure {n : ℕ} (k : Fin n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ≥0∞} (hq : MemLp id q μ) :
    MemLp id q (orderStatMeasure n k μ) :=
  (hq.smul_measure (ENNReal.natCast_ne_top n)).mono_measure (orderStatMeasure_le_smul k μ)

/-- `Lᵖ` membership transfer (`p : ℕ`) for the sample maximum `maxOrderStatMeasure n μ`. -/
theorem memLp_pow_maxOrderStatMeasure {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (p : ℕ)
    (hp : MemLp id (p : ℝ≥0∞) μ) :
    MemLp id (p : ℝ≥0∞) (maxOrderStatMeasure n μ) :=
  (hp.smul_measure (ENNReal.natCast_ne_top n)).mono_measure (maxOrderStatMeasure_le_smul n μ)

/-- `Lᵖ` membership transfer (`p : ℕ`) for the sample minimum `minOrderStatMeasure n μ`. -/
theorem memLp_pow_minOrderStatMeasure {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (p : ℕ)
    (hp : MemLp id (p : ℝ≥0∞) μ) :
    MemLp id (p : ℝ≥0∞) (minOrderStatMeasure n μ) :=
  (hp.smul_measure (ENNReal.natCast_ne_top n)).mono_measure (minOrderStatMeasure_le_smul n μ)

/-- First-moment integrability transfer for `maxOrderStatMeasure n μ`. -/
theorem integrable_id_maxOrderStatMeasure (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Integrable id (maxOrderStatMeasure n μ) :=
  (hint.smul_measure (ENNReal.natCast_ne_top n)).mono_measure (maxOrderStatMeasure_le_smul n μ)

/-- First-moment integrability transfer for `minOrderStatMeasure n μ`. -/
theorem integrable_id_minOrderStatMeasure (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Integrable id (minOrderStatMeasure n μ) :=
  (hint.smul_measure (ENNReal.natCast_ne_top n)).mono_measure (minOrderStatMeasure_le_smul n μ)

/-- Second-moment integrability transfer for `maxOrderStatMeasure n μ`. -/
theorem integrable_sq_maxOrderStatMeasure (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (maxOrderStatMeasure n μ) := by
  have h2m : MemLp id (2 : ℝ≥0∞) (maxOrderStatMeasure n μ) := by
    simpa using memLp_pow_maxOrderStatMeasure (n := n) 2 (by simpa using h2)
  simpa [Real.norm_eq_abs, sq_abs] using h2m.integrable_sq

/-- Second-moment integrability transfer for `minOrderStatMeasure n μ`. -/
theorem integrable_sq_minOrderStatMeasure (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (minOrderStatMeasure n μ) := by
  have h2m : MemLp id (2 : ℝ≥0∞) (minOrderStatMeasure n μ) := by
    simpa using memLp_pow_minOrderStatMeasure (n := n) 2 (by simpa using h2)
  simpa [Real.norm_eq_abs, sq_abs] using h2m.integrable_sq

/-- If `f` is monotone, order statistics commute with pushing `μ` forward along `f`. -/
theorem orderStatMeasure_map_of_monotone {n : ℕ} (k : Fin n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : Monotone f) :
    orderStatMeasure n k (μ.map f) = (orderStatMeasure n k μ).map f := by
  have hfm : Measurable f := hf.measurable
  rw [orderStatMeasure_def, orderStatMeasure_def,
    ← Measure.pi_map_pi fun _ : Fin n ↦ hfm.aemeasurable,
    Measure.map_map (TauCeti.measurable_orderStatistic k) (by fun_prop),
    Measure.map_map hfm (TauCeti.measurable_orderStatistic k)]
  congr 1
  funext x
  exact TauCeti.orderStatistic_comp_of_monotone f hf k x

/-- If `f` is monotone, the sample-maximum law commutes with pushing `μ` forward along `f`. -/
theorem maxOrderStatMeasure_map_of_monotone (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Monotone f) :
    maxOrderStatMeasure n (μ.map f) = (maxOrderStatMeasure n μ).map f := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [maxOrderStatMeasure_eq_orderStatMeasure hn1,
      maxOrderStatMeasure_eq_orderStatMeasure hn1, orderStatMeasure_map_of_monotone _ μ hf]

/-- If `f` is monotone, the sample-minimum law commutes with pushing `μ` forward along `f`. -/
theorem minOrderStatMeasure_map_of_monotone (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Monotone f) :
    minOrderStatMeasure n (μ.map f) = (minOrderStatMeasure n μ).map f := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [minOrderStatMeasure_eq_orderStatMeasure hn1,
      minOrderStatMeasure_eq_orderStatMeasure hn1, orderStatMeasure_map_of_monotone _ μ hf]

/-- For `1 ≤ n` and `c : ℝ`, reflecting `μ` across `c / 2` swaps `maxOrderStatMeasure` and
`minOrderStatMeasure`. -/
theorem maxOrderStatMeasure_map_sub_left {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (c : ℝ) :
    maxOrderStatMeasure n (μ.map (fun x ↦ c - x)) =
      (minOrderStatMeasure n μ).map (fun x ↦ c - x) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hsub_meas : Measurable (fun x : ℝ ↦ c - x) := measurable_const.sub measurable_id
  have hpi : (Measure.pi fun _ : Fin (m + 1) ↦ μ.map (fun x ↦ c - x)) =
      (Measure.pi fun _ : Fin (m + 1) ↦ μ).map (fun (x : Fin (m + 1) → ℝ) i ↦ c - x i) :=
    (Measure.pi_map_pi fun _ ↦ hsub_meas.aemeasurable).symm
  rw [maxOrderStatMeasure_eq_orderStatMeasure hn, minOrderStatMeasure_eq_orderStatMeasure hn,
    orderStatMeasure_def, orderStatMeasure_def, hpi,
    Measure.map_map (TauCeti.measurable_orderStatistic _) (by fun_prop),
    Measure.map_map hsub_meas (TauCeti.measurable_orderStatistic _)]
  congr 1
  funext x
  have hlast : (⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) one_pos⟩ : Fin (m + 1)) =
      Fin.last m := Fin.ext (by simp)
  have hzero : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
  rw [Function.comp_apply, Function.comp_apply, hlast, hzero,
    TauCeti.orderStatistic_last, TauCeti.orderStatistic_zero]
  refine eq_of_forall_ge_iff fun t ↦ ?_
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, sub_le_iff_le_add]
  constructor
  · intro h
    have hinf : c - t ≤ Finset.univ.inf' Finset.univ_nonempty x := by
      rw [Finset.le_inf'_iff]
      intro i _
      linarith [h i]
    linarith
  · intro h i
    have hxi : Finset.univ.inf' Finset.univ_nonempty x ≤ x i :=
      Finset.inf'_le _ (Finset.mem_univ i)
    linarith

/-- For `1 ≤ n` and `c : ℝ`, reflecting `μ` across `c / 2` swaps `minOrderStatMeasure` and
`maxOrderStatMeasure`. -/
theorem minOrderStatMeasure_map_sub_left {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (c : ℝ) :
    minOrderStatMeasure n (μ.map (fun x ↦ c - x)) =
      (maxOrderStatMeasure n μ).map (fun x ↦ c - x) := by
  have h_inv : (μ.map (fun x ↦ c - x)).map (fun x ↦ c - x) = μ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp
  have h := maxOrderStatMeasure_map_sub_left hn (μ.map (fun x ↦ c - x)) c
  rw [h_inv] at h
  have h_inv2 : ((minOrderStatMeasure n (μ.map (fun x ↦ c - x))).map (fun x ↦ c - x)).map
      (fun x ↦ c - x) = minOrderStatMeasure n (μ.map (fun x ↦ c - x)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp
  rw [← h_inv2, ← h]

/-- If `μ` is carried on `[0, ∞)`, so is `minOrderStatMeasure n μ`. -/
theorem minOrderStatMeasure_Iio_zero (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    minOrderStatMeasure n μ (Set.Iio 0) = 0 := by
  have hle := minOrderStatMeasure_le_smul n μ (Set.Iio 0)
  rw [smul_apply, smul_eq_mul, h0, mul_zero] at hle
  exact le_antisymm hle bot_le

/-- Survival function of `minOrderStatMeasure n μ` for `1 ≤ n`: `S_{1:n}(t) = S(t)^n`. -/
theorem survivalFun_minOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun (minOrderStatMeasure n μ) t = survivalFun μ t ^ n := by
  rw [survivalFun_def, cdf_minOrderStatMeasure hn, survivalFun_def]
  ring

end MeasureTransfer

/-! ### Beta-Quantile Presentations and Quantile Integral Formulas -/

section QuantileRepresentation

/-- For `1 ≤ n`, `maxOrderStatMeasure n μ` is the pushforward of `Beta(n, 1)` under `μ.quantile`. -/
theorem maxOrderStatMeasure_eq_map_betaMeasure_quantile {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    maxOrderStatMeasure n μ = (betaMeasure (n : ℝ) 1).map μ.quantile := by
  rw [maxOrderStatMeasure_eq_orderStatMeasure hn, orderStatMeasure_def,
    TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  have h1 : (((⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ : Fin n) : ℕ) : ℝ) +
      1 = (n : ℝ) := by
    simp only
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  have h2 : (n : ℝ) -
      (((⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ : Fin n) : ℕ) : ℝ) = 1 := by
    simp only
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [h1, h2]

/-- For `1 ≤ n`, `minOrderStatMeasure n μ` is the pushforward of `Beta(1, n)` under `μ.quantile`. -/
theorem minOrderStatMeasure_eq_map_betaMeasure_quantile {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    minOrderStatMeasure n μ = (betaMeasure 1 (n : ℝ)).map μ.quantile := by
  rw [minOrderStatMeasure_eq_orderStatMeasure hn, orderStatMeasure_def,
    TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  simp

private lemma rpow_nat_sub_one_mul_one_sub_rpow_zero {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    u ^ ((n : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1) = u ^ (n - 1) := by
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [sub_self, Real.rpow_zero, mul_one, hsub, Real.rpow_natCast]

private lemma rpow_zero_mul_one_sub_rpow_nat_sub_one {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    u ^ ((1 : ℝ) - 1) * (1 - u) ^ ((n : ℝ) - 1) = (1 - u) ^ (n - 1) := by
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [sub_self, Real.rpow_zero, one_mul, hsub, Real.rpow_natCast]

private lemma integrableOn_pow_mul_quantile {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (n - 1) * μ.quantile u) (Set.Ioo 0 1) := by
  have hq : IntegrableOn μ.quantile (Set.Ioo 0 1) := (μ.integrableOn_quantile_iff).mpr hint
  refine hq.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1.le hu.2.le)

private lemma integrableOn_one_sub_pow_mul_quantile {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (n - 1) * μ.quantile u) (Set.Ioo 0 1) := by
  have hq : IntegrableOn μ.quantile (Set.Ioo 0 1) := (μ.integrableOn_quantile_iff).mpr hint
  refine hq.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have h1u0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  have h1u1 : 1 - u ≤ 1 := sub_le_self 1 hu.1.le
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (pow_nonneg h1u0 _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h1u0 h1u1)

private lemma setIntegral_Ioo_pow_eq {k : ℕ} :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ k = 1 / ((k : ℝ) + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma setIntegral_Ioo_one_sub_pow_eq {k : ℕ} :
    ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ k = 1 / ((k : ℝ) + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) 1, sub_zero, sub_self,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

/-- Centered quantile formula for `maxOrderStatMeasure n μ` around any constant `c : ℝ`. -/
theorem integral_maxOrderStatMeasure_sub_const_eq {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (c : ℝ) :
    ∫ x, x ∂maxOrderStatMeasure n μ - c =
      (n : ℝ) * ∫ u in Set.Ioo 0 1, u ^ (n - 1) * (μ.quantile u - c) := by
  have _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
    isProbabilityMeasure_maxOrderStatMeasure hn μ
  have hint_max : Integrable id (maxOrderStatMeasure n μ) :=
    integrable_id_maxOrderStatMeasure n hint
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_sub_lhs : ∫ x, (x - c) ∂maxOrderStatMeasure n μ =
      ∫ x, x ∂maxOrderStatMeasure n μ - c := by
    rw [integral_sub (f := fun x : ℝ ↦ x) hint_max (integrable_const c), integral_const,
      probReal_univ, one_smul]
  rw [← h_sub_lhs, maxOrderStatMeasure_eq_map_betaMeasure_quantile hn,
    integral_map (f := fun x : ℝ ↦ x - c) μ.measurable_quantile.aemeasurable
      (by fun_prop),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hn_pos one_pos,
    ProbabilityTheory.beta_one_right hn_pos.le, one_div_one_div, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [smul_eq_mul, rpow_nat_sub_one_mul_one_sub_rpow_zero hn u]

/-- Centered quantile formula for `minOrderStatMeasure n μ` around any constant `c : ℝ`. -/
theorem integral_minOrderStatMeasure_sub_const_eq {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (c : ℝ) :
    ∫ x, x ∂minOrderStatMeasure n μ - c =
      (n : ℝ) * ∫ u in Set.Ioo 0 1, (1 - u) ^ (n - 1) * (μ.quantile u - c) := by
  have _ : IsProbabilityMeasure (minOrderStatMeasure n μ) :=
    isProbabilityMeasure_minOrderStatMeasure hn μ
  have hint_min : Integrable id (minOrderStatMeasure n μ) :=
    integrable_id_minOrderStatMeasure n hint
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_sub_lhs : ∫ x, (x - c) ∂minOrderStatMeasure n μ =
      ∫ x, x ∂minOrderStatMeasure n μ - c := by
    rw [integral_sub (f := fun x : ℝ ↦ x) hint_min (integrable_const c), integral_const,
      probReal_univ, one_smul]
  rw [← h_sub_lhs, minOrderStatMeasure_eq_map_betaMeasure_quantile hn,
    integral_map (f := fun x : ℝ ↦ x - c) μ.measurable_quantile.aemeasurable
      (by fun_prop),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul one_pos hn_pos,
    ProbabilityTheory.beta_one_left hn_pos.le, one_div_one_div, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [smul_eq_mul, rpow_zero_mul_one_sub_rpow_nat_sub_one hn u]

/-- **Quantile representation of the sample-maximum expectation.** For `1 ≤ n` and an integrable
probability law `μ`,
`∫ x, x ∂maxOrderStatMeasure n μ = n * ∫ u in Ioo 0 1, u ^ (n - 1) * Q_μ(u)`. -/
theorem integral_maxOrderStatMeasure_eq_integral_quantile {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    ∫ x, x ∂maxOrderStatMeasure n μ =
      (n : ℝ) * ∫ u in Set.Ioo 0 1, u ^ (n - 1) * μ.quantile u := by
  set m : ℝ := ∫ x, x ∂μ
  have hsub := integral_maxOrderStatMeasure_sub_const_eq hn μ hint m
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (n - 1) * μ.quantile u) (Set.Ioo 0 1) :=
    integrableOn_pow_mul_quantile μ hint
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (n - 1) * m) (Set.Ioo 0 1) :=
    ((continuous_id.pow (n - 1)).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have h_eq : (fun u : ℝ ↦ u ^ (n - 1) * (μ.quantile u - m)) =
      fun u ↦ u ^ (n - 1) * μ.quantile u - u ^ (n - 1) * m := by
    funext u; ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (n - 1) = 1 / (n : ℝ) := by
    rw [setIntegral_Ioo_pow_eq, Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [h_eq, integral_sub h1 h2, integral_mul_const, hpow, mul_sub] at hsub
  have hcancel : (n : ℝ) * (1 / (n : ℝ) * m) = m := by field_simp [hn0]
  linarith

/-- **Quantile representation of the sample-minimum expectation.** For `1 ≤ n` and an integrable
probability law `μ`,
`∫ x, x ∂minOrderStatMeasure n μ = n * ∫ u in Ioo 0 1, (1 - u) ^ (n - 1) * Q_μ(u)`. -/
theorem integral_minOrderStatMeasure_eq_integral_quantile {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    ∫ x, x ∂minOrderStatMeasure n μ =
      (n : ℝ) * ∫ u in Set.Ioo 0 1, (1 - u) ^ (n - 1) * μ.quantile u := by
  set m : ℝ := ∫ x, x ∂μ
  have hsub := integral_minOrderStatMeasure_sub_const_eq hn μ hint m
  have h1 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (n - 1) * μ.quantile u) (Set.Ioo 0 1) :=
    integrableOn_one_sub_pow_mul_quantile μ hint
  have h2 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (n - 1) * m) (Set.Ioo 0 1) :=
    (((continuous_const.sub continuous_id).pow (n - 1)).mul
      continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_eq : (fun u : ℝ ↦ (1 - u) ^ (n - 1) * (μ.quantile u - m)) =
      fun u ↦ (1 - u) ^ (n - 1) * μ.quantile u - (1 - u) ^ (n - 1) * m := by
    funext u; ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ (n - 1) = 1 / (n : ℝ) := by
    rw [setIntegral_Ioo_one_sub_pow_eq, Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [h_eq, integral_sub h1 h2, integral_mul_const, hpow, mul_sub] at hsub
  have hcancel : (n : ℝ) * (1 / (n : ℝ) * m) = m := by field_simp [hn0]
  linarith

/-- Mean-centered Cauchy--Schwarz kernel identity for `maxOrderStatMeasure n μ`. -/
theorem integral_sub_mean_eq_maxOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    ∫ u in Set.Ioo 0 1, ((n : ℝ) * u ^ (n - 1) - 1) * (μ.quantile u - ∫ x, x ∂μ) =
      ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂μ := by
  set m : ℝ := ∫ x, x ∂μ
  have hq : IntegrableOn μ.quantile (Set.Ioo 0 1) := (μ.integrableOn_quantile_iff).mpr hint
  have hm : IntegrableOn (fun _ : ℝ ↦ m) (Set.Ioo 0 1) :=
    integrableOn_const (hs := by simp)
  have hqm : IntegrableOn (fun u : ℝ ↦ μ.quantile u - m) (Set.Ioo 0 1) := hq.sub hm
  have hc : IntegrableOn (fun u : ℝ ↦ u ^ (n - 1) * m) (Set.Ioo 0 1) :=
    ((continuous_id.pow (n - 1)).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have h1 : IntegrableOn (fun u : ℝ ↦ (n : ℝ) * (u ^ (n - 1) * (μ.quantile u - m)))
      (Set.Ioo 0 1) := by
    have h_sub_eq : (fun u : ℝ ↦ (n : ℝ) * (u ^ (n - 1) * (μ.quantile u - m))) =
        fun u ↦ (n : ℝ) * (u ^ (n - 1) * μ.quantile u - u ^ (n - 1) * m) := by
      funext u; ring
    rw [h_sub_eq]
    exact ((integrableOn_pow_mul_quantile μ hint).sub hc).const_mul (n : ℝ)
  have h_eq : (fun u : ℝ ↦ ((n : ℝ) * u ^ (n - 1) - 1) * (μ.quantile u - m)) =
      fun u ↦ (n : ℝ) * (u ^ (n - 1) * (μ.quantile u - m)) - (μ.quantile u - m) := by
    funext u; ring
  have hzero : ∫ u in Set.Ioo (0 : ℝ) 1, (μ.quantile u - m) = 0 := by
    rw [integral_sub hq hm, μ.setIntegral_quantile_eq_integral]
    simp [m]
  rw [h_eq, integral_sub h1 hqm, integral_const_mul, hzero, sub_zero,
    ← integral_maxOrderStatMeasure_sub_const_eq hn μ hint m]

/-- Mean-centered Cauchy--Schwarz kernel identity for `minOrderStatMeasure n μ`. -/
theorem integral_sub_mean_eq_minOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    ∫ u in Set.Ioo 0 1, (1 - (n : ℝ) * (1 - u) ^ (n - 1)) * (μ.quantile u - ∫ x, x ∂μ) =
      ∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure n μ := by
  set m : ℝ := ∫ x, x ∂μ
  have hq : IntegrableOn μ.quantile (Set.Ioo 0 1) := (μ.integrableOn_quantile_iff).mpr hint
  have hm : IntegrableOn (fun _ : ℝ ↦ m) (Set.Ioo 0 1) :=
    integrableOn_const (hs := by simp)
  have hqm : IntegrableOn (fun u : ℝ ↦ μ.quantile u - m) (Set.Ioo 0 1) := hq.sub hm
  have hc : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (n - 1) * m) (Set.Ioo 0 1) :=
    (((continuous_const.sub continuous_id).pow (n - 1)).mul
      continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h1 : IntegrableOn (fun u : ℝ ↦ (n : ℝ) * ((1 - u) ^ (n - 1) * (μ.quantile u - m)))
      (Set.Ioo 0 1) := by
    have h_sub_eq : (fun u : ℝ ↦ (n : ℝ) * ((1 - u) ^ (n - 1) * (μ.quantile u - m))) =
        fun u ↦ (n : ℝ) * ((1 - u) ^ (n - 1) * μ.quantile u - (1 - u) ^ (n - 1) * m) := by
      funext u; ring
    rw [h_sub_eq]
    exact ((integrableOn_one_sub_pow_mul_quantile μ hint).sub hc).const_mul (n : ℝ)
  have h_eq : (fun u : ℝ ↦ (1 - (n : ℝ) * (1 - u) ^ (n - 1)) * (μ.quantile u - m)) =
      fun u ↦ (μ.quantile u - m) - (n : ℝ) * ((1 - u) ^ (n - 1) * (μ.quantile u - m)) := by
    funext u; ring
  have hzero : ∫ u in Set.Ioo (0 : ℝ) 1, (μ.quantile u - m) = 0 := by
    rw [integral_sub hq hm, μ.setIntegral_quantile_eq_integral]
    simp [m]
  rw [h_eq, integral_sub hqm h1, integral_const_mul, hzero, zero_sub,
    ← integral_minOrderStatMeasure_sub_const_eq hn μ hint m]
  ring

end QuantileRepresentation

/-! ### Hartley--David--Gumbel (1954) and Arnold--Balakrishnan (1989) General Bounds -/

section GeneralBounds

private lemma memLp_quantile_sub_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) :
    MemLp (fun u : ℝ ↦ μ.quantile u - ∫ x, x ∂μ) 2 (volume.restrict (Set.Ioo 0 1)) := by
  have hsub : MemLp (fun x : ℝ ↦ x - ∫ y, y ∂μ) 2 μ := h2.sub (memLp_const _)
  exact hsub.comp_measurePreserving (μ.measurePreserving_quantile)

private lemma setIntegral_Ioo_quantile_sub_mean_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∫ u in Set.Ioo 0 1, (μ.quantile u - ∫ x, x ∂μ) ^ 2 = Var[id; μ] := by
  have hmeas : Measurable (fun x : ℝ ↦ (x - ∫ y, y ∂μ) ^ 2) := by fun_prop
  calc
    ∫ u in Set.Ioo 0 1, (μ.quantile u - ∫ x, x ∂μ) ^ 2
        = ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂((volume.restrict (Set.Ioo 0 1)).map μ.quantile) :=
          (integral_map (f := fun x : ℝ ↦ (x - ∫ y, y ∂μ) ^ 2)
            μ.measurable_quantile.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ := by rw [μ.map_quantile_volume_Ioo]
    _ = Var[id; μ] := (ProbabilityTheory.variance_eq_integral aemeasurable_id).symm

private lemma memLp_continuous_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo 0 1)) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [isFiniteMeasure_iff]; simp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact hC u (Set.Ioo_subset_Icc_self hu)

private lemma setIntegral_Ioo_hdg_kernel_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in Set.Ioo (0 : ℝ) 1, ((n : ℝ) * u ^ (n - 1) - 1) ^ 2 =
      ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ) - 1) := by
  have hi1 : IntegrableOn (fun u : ℝ ↦ (n : ℝ) ^ 2 * u ^ (2 * n - 2)) (Set.Ioo 0 1) :=
    (continuous_const.mul (continuous_id.pow _)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun u : ℝ ↦ 2 * (n : ℝ) * u ^ (n - 1)) (Set.Ioo 0 1) :=
    (continuous_const.mul (continuous_id.pow _)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hi3 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 1) :=
    integrableOn_const (hs := by simp)
  have h1 : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * n - 2) = 1 / (2 * (n : ℝ) - 1) := by
    rw [setIntegral_Ioo_pow_eq, Nat.cast_sub (by omega : 2 ≤ 2 * n)]
    push_cast
    ring
  have h2 : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (n - 1) = 1 / (n : ℝ) := by
    rw [setIntegral_Ioo_pow_eq, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h_congr : ∫ u in Set.Ioo (0 : ℝ) 1, ((n : ℝ) * u ^ (n - 1) - 1) ^ 2 =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((n : ℝ) ^ 2 * u ^ (2 * n - 2) - 2 * (n : ℝ) * u ^ (n - 1) + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hpow : u ^ (n - 1) * u ^ (n - 1) = u ^ (2 * n - 2) := by
      rw [← pow_add]; congr 1; omega
    calc
      ((n : ℝ) * u ^ (n - 1) - 1) ^ 2
          = (n : ℝ) ^ 2 * (u ^ (n - 1) * u ^ (n - 1)) - 2 * (n : ℝ) * u ^ (n - 1) + 1 := by ring
      _ = (n : ℝ) ^ 2 * u ^ (2 * n - 2) - 2 * (n : ℝ) * u ^ (n - 1) + 1 := by rw [hpow]
  have h_add : ∫ u in Set.Ioo (0 : ℝ) 1,
        ((n : ℝ) ^ 2 * u ^ (2 * n - 2) - 2 * (n : ℝ) * u ^ (n - 1) + 1) =
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ((n : ℝ) ^ 2 * u ^ (2 * n - 2) - 2 * (n : ℝ) * u ^ (n - 1))) +
        ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) :=
    integral_add (hi1.sub hi2) hi3
  have h_sub : ∫ u in Set.Ioo (0 : ℝ) 1,
        ((n : ℝ) ^ 2 * u ^ (2 * n - 2) - 2 * (n : ℝ) * u ^ (n - 1)) =
      (∫ u in Set.Ioo (0 : ℝ) 1, (n : ℝ) ^ 2 * u ^ (2 * n - 2)) -
        ∫ u in Set.Ioo (0 : ℝ) 1, 2 * (n : ℝ) * u ^ (n - 1) :=
    integral_sub hi1 hi2
  rw [h_congr, h_add, h_sub, integral_const_mul, integral_const_mul, h1, h2, setIntegral_const]
  simp only [Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]
  rw [mul_one_div, mul_one_div, mul_div_cancel_right₀ _ hn0, eq_div_iff h2n0, add_mul, sub_mul,
    div_mul_cancel₀ _ h2n0]
  ring

private lemma setIntegral_Ioo_hdg_min_kernel_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (1 - (n : ℝ) * (1 - u) ^ (n - 1)) ^ 2 =
      ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ) - 1) := by
  have h_eq : (fun u : ℝ ↦ (1 - (n : ℝ) * (1 - u) ^ (n - 1)) ^ 2) =
      fun u ↦ ((n : ℝ) * (1 - u) ^ (n - 1) - 1) ^ 2 := by
    funext u; ring
  rw [h_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ ((n : ℝ) * u ^ (n - 1) - 1) ^ 2) 1,
    sub_zero, sub_self, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, setIntegral_Ioo_hdg_kernel_sq hn]

/-- **Hartley--David--Gumbel (1954) upper bound on the sample maximum expectation.**
For `1 ≤ n` and any probability law `μ` with finite second moment (`MemLp id 2 μ`),
`∫ x, x ∂maxOrderStatMeasure n μ ≤ √Var[id; μ] * (n - 1) / √(2n - 1) + ∫ x, x ∂μ`. -/
theorem integral_maxOrderStatMeasure_le_hdg {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    ∫ x, x ∂maxOrderStatMeasure n μ ≤
      Real.sqrt (Var[id; μ]) * ((n : ℝ) - 1) / Real.sqrt (2 * n - 1) + ∫ x, x ∂μ := by
  have hint : Integrable id μ := h2.integrable one_le_two
  have hf : MemLp (fun u : ℝ ↦ (n : ℝ) * u ^ (n - 1) - 1) 2 (volume.restrict (Set.Ioo 0 1)) :=
    memLp_continuous_on_Ioo (by fun_prop)
  have hg := memLp_quantile_sub_mean h2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
  rw [integral_sub_mean_eq_maxOrderStatMeasure hn μ hint, setIntegral_Ioo_hdg_kernel_sq hn,
    setIntegral_Ioo_quantile_sub_mean_sq] at hcs
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h_sqrt := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) h2n.le),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn1] at h_sqrt
  have h_rhs : ((n : ℝ) - 1) / Real.sqrt (2 * (n : ℝ) - 1) * Real.sqrt (Var[id; μ]) =
      Real.sqrt (Var[id; μ]) * ((n : ℝ) - 1) / Real.sqrt (2 * n - 1) := by ring
  linarith

/-- **Hartley--David--Gumbel (1954) lower bound on the sample minimum expectation.**
For `1 ≤ n` and any probability law `μ` with finite second moment (`MemLp id 2 μ`),
`∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure n μ ≤ √Var[id; μ] * (n - 1) / √(2n - 1)`. -/
theorem sub_integral_minOrderStatMeasure_le_hdg {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    ∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure n μ ≤
      Real.sqrt (Var[id; μ]) * ((n : ℝ) - 1) / Real.sqrt (2 * n - 1) := by
  have hint : Integrable id μ := h2.integrable one_le_two
  have hf : MemLp (fun u : ℝ ↦ 1 - (n : ℝ) * (1 - u) ^ (n - 1)) 2
      (volume.restrict (Set.Ioo 0 1)) :=
    memLp_continuous_on_Ioo (by fun_prop)
  have hg := memLp_quantile_sub_mean h2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
  rw [integral_sub_mean_eq_minOrderStatMeasure hn μ hint, setIntegral_Ioo_hdg_min_kernel_sq hn,
    setIntegral_Ioo_quantile_sub_mean_sq] at hcs
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h_sqrt := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) h2n.le),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn1] at h_sqrt
  have h_rhs : ((n : ℝ) - 1) / Real.sqrt (2 * (n : ℝ) - 1) * Real.sqrt (Var[id; μ]) =
      Real.sqrt (Var[id; μ]) * ((n : ℝ) - 1) / Real.sqrt (2 * n - 1) := by ring
  linarith

private lemma setIntegral_Ioo_range_kernel_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (u ^ (n - 1) - (1 - u) ^ (n - 1)) ^ 2 =
      2 * (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by
  have hi1 : IntegrableOn (fun u : ℝ ↦ u ^ (2 * n - 2)) (Set.Ioo 0 1) :=
    (continuous_id.pow _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun u : ℝ ↦ 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1))) (Set.Ioo 0 1) :=
    (continuous_const.mul ((continuous_id.pow _).mul
      ((continuous_const.sub continuous_id).pow _))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hi3 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (2 * n - 2)) (Set.Ioo 0 1) :=
    ((continuous_const.sub continuous_id).pow _).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have h1 : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * n - 2) = 1 / (2 * (n : ℝ) - 1) := by
    rw [setIntegral_Ioo_pow_eq, Nat.cast_sub (by omega : 2 ≤ 2 * n)]
    push_cast
    ring
  have h3 : ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ (2 * n - 2) = 1 / (2 * (n : ℝ) - 1) := by
    rw [setIntegral_Ioo_one_sub_pow_eq, Nat.cast_sub (by omega : 2 ≤ 2 * n)]
    push_cast
    ring
  have hn_pos : (0 : ℝ) < n := by positivity
  have hbeta : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (n - 1) * (1 - u) ^ (n - 1) =
      ProbabilityTheory.beta n n := by
    have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (n - 1) * (1 - u) ^ (n - 1) =
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ ((n : ℝ) - 1) * (1 - u) ^ ((n : ℝ) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hsub, Real.rpow_natCast, Real.rpow_natCast]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow hn_pos hn_pos]
  have h_congr : ∫ u in Set.Ioo (0 : ℝ) 1, (u ^ (n - 1) - (1 - u) ^ (n - 1)) ^ 2 =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (u ^ (2 * n - 2) - 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1)) + (1 - u) ^ (2 * n - 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have h1' : u ^ (n - 1) * u ^ (n - 1) = u ^ (2 * n - 2) := by
      rw [← pow_add]; congr 1; omega
    have h2' : (1 - u) ^ (n - 1) * (1 - u) ^ (n - 1) = (1 - u) ^ (2 * n - 2) := by
      rw [← pow_add]; congr 1; omega
    calc
      (u ^ (n - 1) - (1 - u) ^ (n - 1)) ^ 2
          = u ^ (n - 1) * u ^ (n - 1) - 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1)) +
              (1 - u) ^ (n - 1) * (1 - u) ^ (n - 1) := by ring
      _ = u ^ (2 * n - 2) - 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1)) +
            (1 - u) ^ (2 * n - 2) := by rw [h1', h2']
  have h_add : ∫ u in Set.Ioo (0 : ℝ) 1,
        (u ^ (2 * n - 2) - 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1)) + (1 - u) ^ (2 * n - 2)) =
      (∫ u in Set.Ioo (0 : ℝ) 1,
        (u ^ (2 * n - 2) - 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1)))) +
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ (2 * n - 2) :=
    integral_add (hi1.sub hi2) hi3
  have h_sub : ∫ u in Set.Ioo (0 : ℝ) 1,
        (u ^ (2 * n - 2) - 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1))) =
      (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * n - 2)) -
        ∫ u in Set.Ioo (0 : ℝ) 1, 2 * (u ^ (n - 1) * (1 - u) ^ (n - 1)) :=
    integral_sub hi1 hi2
  rw [h_congr, h_add, h_sub, integral_const_mul, h1, h3, hbeta]
  ring

private lemma one_div_two_mul_sub_one_sub_beta_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n := by
  have hnn : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (u ^ (n - 1) - (1 - u) ^ (n - 1)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun u _ ↦ sq_nonneg _
  rw [setIntegral_Ioo_range_kernel_sq hn] at hnn
  linarith

/-- **Arnold--Balakrishnan (1989) range bound.** For `1 ≤ n` and any probability law `μ` with
finite second moment,
`∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂minOrderStatMeasure n μ ≤
  √Var[id; μ] * n * √(2 * (1 / (2n - 1) - B(n, n)))`. -/
theorem integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂minOrderStatMeasure n μ ≤
      Real.sqrt (Var[id; μ]) * n *
        Real.sqrt (2 * (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n)) := by
  have hint : Integrable id μ := h2.integrable one_le_two
  have hdiff : ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂minOrderStatMeasure n μ =
      (n : ℝ) * ∫ u in Set.Ioo 0 1, (u ^ (n - 1) - (1 - u) ^ (n - 1)) *
        (μ.quantile u - ∫ x, x ∂μ) := by
    have h1 := integral_sub_mean_eq_maxOrderStatMeasure hn μ hint
    have h2' := integral_sub_mean_eq_minOrderStatMeasure hn μ hint
    have hi1 : IntegrableOn (fun u : ℝ ↦ ((n : ℝ) * u ^ (n - 1) - 1) *
        (μ.quantile u - ∫ x, x ∂μ)) (Set.Ioo 0 1) :=
      ((memLp_continuous_on_Ioo (f := fun u : ℝ ↦ (n : ℝ) * u ^ (n - 1) - 1) (by fun_prop)
        ).integrable_mul (memLp_quantile_sub_mean h2))
    have hi2 : IntegrableOn (fun u : ℝ ↦ (1 - (n : ℝ) * (1 - u) ^ (n - 1)) *
        (μ.quantile u - ∫ x, x ∂μ)) (Set.Ioo 0 1) :=
      ((memLp_continuous_on_Ioo (f := fun u : ℝ ↦ 1 - (n : ℝ) * (1 - u) ^ (n - 1))
        (by fun_prop)).integrable_mul (memLp_quantile_sub_mean h2))
    have hadd := integral_add hi1 hi2
    rw [h1, h2'] at hadd
    have hfun : (fun u : ℝ ↦ ((n : ℝ) * u ^ (n - 1) - 1) * (μ.quantile u - ∫ x, x ∂μ) +
        (1 - (n : ℝ) * (1 - u) ^ (n - 1)) * (μ.quantile u - ∫ x, x ∂μ)) =
        fun u ↦ (n : ℝ) * ((u ^ (n - 1) - (1 - u) ^ (n - 1)) *
          (μ.quantile u - ∫ x, x ∂μ)) := by
      funext u; ring
    rw [hfun, integral_const_mul] at hadd
    linarith
  have hf : MemLp (fun u : ℝ ↦ u ^ (n - 1) - (1 - u) ^ (n - 1)) 2
      (volume.restrict (Set.Ioo 0 1)) :=
    memLp_continuous_on_Ioo (by fun_prop)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf
    (memLp_quantile_sub_mean h2)
  rw [setIntegral_Ioo_range_kernel_sq hn, setIntegral_Ioo_quantile_sub_mean_sq] at hcs
  have h_sqrt := Real.le_sqrt_of_sq_le hcs
  have hpos : 0 ≤ 2 * (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) :=
    mul_nonneg (by norm_num) (one_div_two_mul_sub_one_sub_beta_nonneg hn)
  rw [Real.sqrt_mul hpos] at h_sqrt
  have hmul := mul_le_mul_of_nonneg_left h_sqrt (Nat.cast_nonneg n)
  rw [← hdiff] at hmul
  refine hmul.trans_eq ?_
  ring

/-- **Simplified Arnold--Balakrishnan range bound** `√(2n) * √Var[id; μ]`. -/
theorem integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le_sqrt_two_mul {n : ℕ}
    (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂minOrderStatMeasure n μ ≤
      Real.sqrt (Var[id; μ]) * Real.sqrt (2 * n) := by
  refine (integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le hn μ h2).trans ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hbeta : 0 < ProbabilityTheory.beta n n := ProbabilityTheory.beta_pos hn_pos hn_pos
  have hle1 : (n : ℝ) ^ 2 * (2 * (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n)) ≤
      2 * (n : ℝ) := by
    have hsub : 1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n ≤ 1 / (2 * (n : ℝ) - 1) :=
      sub_le_self _ hbeta.le
    have hbound : (n : ℝ) ^ 2 * (2 * (1 / (2 * (n : ℝ) - 1))) ≤ 2 * (n : ℝ) := by
      rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ h2n]
      nlinarith
    calc
      (n : ℝ) ^ 2 * (2 * (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n))
          ≤ (n : ℝ) ^ 2 * (2 * (1 / (2 * (n : ℝ) - 1))) := by gcongr
      _ ≤ 2 * (n : ℝ) := hbound
  have hsqrt : (n : ℝ) * Real.sqrt (2 * (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n)) ≤
      Real.sqrt (2 * (n : ℝ)) := by
    nth_rewrite 1 [← Real.sqrt_sq hn_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hle1
  have hmul := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (Var[id; μ]))
  simpa [mul_assoc] using hmul

end GeneralBounds

/-! ### Symmetric David--Nagaraja (2003) and Arnold--Balakrishnan (1989) Bounds -/

section SymmetricBounds

/-- The David--Nagaraja (2003) constant `c(n) = √(2 * (1 - choose (2n - 2) (n - 1)⁻¹) / (2n - 1))`
for `1 ≤ n` (totalized to `0` at `n = 0`). -/
@[expose]
noncomputable def davidNagarajaCoeff (n : ℕ) : ℝ :=
  if 1 ≤ n then
    Real.sqrt (2 * (1 - ((Nat.choose (2 * n - 2) (n - 1) : ℝ)⁻¹)) / (2 * (n : ℝ) - 1))
  else 0

/-- Definitional unfolding of `davidNagarajaCoeff`. -/
theorem davidNagarajaCoeff_def (n : ℕ) :
    davidNagarajaCoeff n =
      if 1 ≤ n then
        Real.sqrt (2 * (1 - ((Nat.choose (2 * n - 2) (n - 1) : ℝ)⁻¹)) / (2 * (n : ℝ) - 1))
      else 0 := rfl

/-- For `1 ≤ n`, `davidNagarajaCoeff n` evaluates to the closed-form square-root formula. -/
theorem davidNagarajaCoeff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    davidNagarajaCoeff n =
      Real.sqrt (2 * (1 - ((Nat.choose (2 * n - 2) (n - 1) : ℝ)⁻¹)) / (2 * (n : ℝ) - 1)) := by
  simp [davidNagarajaCoeff_def, hn]

/-- At `n = 0`, the totalized `davidNagarajaCoeff 0` vanishes. -/
@[simp, grind =]
theorem davidNagarajaCoeff_zero : davidNagarajaCoeff 0 = 0 := by
  simp [davidNagarajaCoeff_def]

/-- At `n = 1`, `davidNagarajaCoeff 1 = 0`. -/
@[simp, grind =]
theorem davidNagarajaCoeff_one : davidNagarajaCoeff 1 = 0 := by
  simp [davidNagarajaCoeff_def]

/-- `davidNagarajaCoeff n` is always nonnegative. -/
theorem davidNagarajaCoeff_nonneg (n : ℕ) : 0 ≤ davidNagarajaCoeff n := by
  rw [davidNagarajaCoeff_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Exact integer-argument Beta identity:
`beta n n = 1 / ((2n - 1) * Nat.choose (2n - 2) (n - 1))` for all `1 ≤ n`. -/
theorem beta_nat_self_eq {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.beta n n =
      1 / ((2 * (n : ℝ) - 1) * (Nat.choose (2 * n - 2) (n - 1) : ℝ)) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  have hk1 : (k + 1 : ℕ) - 1 = k := by omega
  have hk2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have hcast_n : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcast_2n : ((k : ℝ) + 1) + ((k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have hchoose : (Nat.choose (2 * k) k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) =
      (Nat.factorial (2 * k) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hnat
    have hcast : ((Nat.choose (2 * k) k * Nat.factorial k * Nat.factorial k : ℕ) : ℝ) =
        (Nat.factorial (2 * k) : ℝ) := congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  have hfac_succ : (Nat.factorial (2 * k + 1) : ℝ) =
      (2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h2k1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hkfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2kfac_ne : (Nat.factorial (2 * k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have hchoose_pos : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
  have hchoose_ne : (Nat.choose (2 * k) k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  rw [hk1, hk2, ProbabilityTheory.beta, hcast_n, Real.Gamma_nat_eq_factorial k, hcast_2n,
    Real.Gamma_nat_eq_factorial (2 * k + 1), hfac_succ, ← hchoose]
  have hcast_2n1 : 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 := by ring
  rw [hcast_2n1]
  field_simp [h2k1_ne, hkfac_ne, h2kfac_ne, hchoose_ne]

/-- Exact relation between `davidNagarajaCoeff n / 2` and `1 / (2n - 1) - beta n n`. -/
theorem half_davidNagarajaCoeff_eq {n : ℕ} (hn : 1 ≤ n) :
    davidNagarajaCoeff n / 2 =
      Real.sqrt ((1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hchoose_pos : 0 < Nat.choose (2 * n - 2) (n - 1) := Nat.choose_pos (by omega)
  have hchoose_ne : (Nat.choose (2 * n - 2) (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have h_in_nn : 0 ≤ 2 * (1 - ((Nat.choose (2 * n - 2) (n - 1) : ℝ)⁻¹)) / (2 * (n : ℝ) - 1) := by
    have hc1 : (1 : ℝ) ≤ Nat.choose (2 * n - 2) (n - 1) := by exact_mod_cast hchoose_pos
    have hinv : ((Nat.choose (2 * n - 2) (n - 1) : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hc1
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hinv)) h2n_pos.le
  rw [davidNagarajaCoeff_of_one_le hn, beta_nat_self_eq hn]
  have hfour : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  conv_lhs => arg 2; rw [hfour]
  rw [← Real.sqrt_div h_in_nn]
  congr 1
  field_simp [h2n, hchoose_ne]
  ring

/-- Equivalent `(1 / √2) * √(1 / (2n - 1) - beta n n)` form of `half_davidNagarajaCoeff_eq`. -/
theorem half_davidNagarajaCoeff_eq_inv_sqrt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    davidNagarajaCoeff n / 2 =
      (1 / Real.sqrt 2) * Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by
  rw [half_davidNagarajaCoeff_eq hn, Real.sqrt_div (one_div_two_mul_sub_one_sub_beta_nonneg hn),
    div_eq_mul_inv, one_div, mul_comm, one_div]

/-- A negation-invariant shift `(μ.map (fun x ↦ x - m)).IsNegInvariant` identifies `∫ x, x ∂μ`
with `m`. -/
theorem integral_id_eq_of_isNegInvariant_map_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
    (hsym : (μ.map (fun x ↦ x - m)).IsNegInvariant) (hint : Integrable id μ) :
    ∫ x, x ∂μ = m := by
  have h_meas : Measurable (fun x : ℝ ↦ x - m) := measurable_id.sub_const m
  have h_odd : @MeasureTheory.Measure.IsNegInvariant ℝ _ _ (μ.map (fun x ↦ x - m)) := hsym
  have h_zero : ∫ y : ℝ, y ∂(μ.map (fun x ↦ x - m)) = 0 :=
    @MeasureTheory.integral_eq_zero_of_odd ℝ ℝ _ _ _ _ _ _ h_odd id (ae_of_all _ fun _ ↦ rfl)
  rw [integral_map (f := fun y : ℝ ↦ y) h_meas.aemeasurable aestronglyMeasurable_id,
    integral_sub (f := fun x : ℝ ↦ x) hint (integrable_const m), integral_const,
    probReal_univ, one_smul] at h_zero
  linarith

private lemma map_two_mul_sub_eq_self {μ : Measure ℝ} {m : ℝ}
    (hsym : (μ.map (fun x ↦ x - m)).IsNegInvariant) :
    μ.map (fun x ↦ 2 * m - x) = μ := by
  have h1 : (μ.map (fun x ↦ x - m)).map (fun y ↦ -y) = μ.map (fun x ↦ x - m) :=
    hsym.neg_eq_self
  have h2 := congrArg (fun ν : Measure ℝ ↦ ν.map (fun y ↦ y + m)) h1
  have h_lhs_map : ((μ.map (fun x ↦ x - m)).map (fun y ↦ -y)).map (fun y ↦ y + m) =
      μ.map (fun x ↦ 2 * m - x) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ring
  have h_rhs_map : (μ.map (fun x ↦ x - m)).map (fun y ↦ y + m) = μ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : (fun y : ℝ ↦ y + m) ∘ (fun x : ℝ ↦ x - m) = id := by
      funext x
      simp only [Function.comp_apply, id_eq]
      ring
    rw [hid, Measure.map_id]
  rw [h_lhs_map, h_rhs_map] at h2
  exact h2

/-- **Order-statistic symmetry about `m`.** If `(μ.map (fun x ↦ x - m)).IsNegInvariant`, then
`∫ x, x ∂maxOrderStatMeasure n μ - m = m - ∫ x, x ∂minOrderStatMeasure n μ`. -/
theorem integral_maxOrderStatMeasure_sub_eq_sub_minOrderStatMeasure {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℝ}
    (hsym : (μ.map (fun x ↦ x - m)).IsNegInvariant) (hint : Integrable id μ) :
    ∫ x, x ∂maxOrderStatMeasure n μ - m = m - ∫ x, x ∂minOrderStatMeasure n μ := by
  have h_refl : maxOrderStatMeasure n μ = (minOrderStatMeasure n μ).map (fun x ↦ 2 * m - x) := by
    calc
      maxOrderStatMeasure n μ
          = maxOrderStatMeasure n (μ.map (fun x ↦ 2 * m - x)) := by
            rw [map_two_mul_sub_eq_self hsym]
      _ = (minOrderStatMeasure n μ).map (fun x ↦ 2 * m - x) :=
            maxOrderStatMeasure_map_sub_left hn μ (2 * m)
  have hint_min : Integrable id (minOrderStatMeasure n μ) :=
    integrable_id_minOrderStatMeasure n hint
  have _ : IsProbabilityMeasure (minOrderStatMeasure n μ) :=
    isProbabilityMeasure_minOrderStatMeasure hn μ
  rw [h_refl, integral_map (f := fun x : ℝ ↦ x) (by fun_prop) aestronglyMeasurable_id,
    integral_sub (f := fun _ : ℝ ↦ 2 * m) (g := fun x : ℝ ↦ x) (integrable_const (2 * m))
      hint_min,
    integral_const, probReal_univ, one_smul]
  ring

/-- **Symmetric Arnold--Balakrishnan (1989) upper bound on the sample maximum.** -/
theorem integral_maxOrderStatMeasure_le_arnoldBalakrishnan_symm {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {m : ℝ}
    (hsym : (μ.map (fun x ↦ x - m)).IsNegInvariant) :
    ∫ x, x ∂maxOrderStatMeasure n μ ≤
      Real.sqrt (Var[id; μ]) * ((n : ℝ) / Real.sqrt 2) *
        Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) + m := by
  have hint : Integrable id μ := h2.integrable one_le_two
  have hsym_eq := integral_maxOrderStatMeasure_sub_eq_sub_minOrderStatMeasure hn μ hsym hint
  have hrange := integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le hn μ h2
  have _hpos : 0 ≤ 1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n :=
    one_div_two_mul_sub_one_sub_beta_nonneg hn
  have hsqrt2 : Real.sqrt (2 * (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n)) =
      Real.sqrt 2 * Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) :=
    Real.sqrt_mul (by norm_num) _
  have h2eq : 2 * (∫ x, x ∂maxOrderStatMeasure n μ - m) =
      ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂minOrderStatMeasure n μ := by linarith
  have h_two : 2 * (∫ x, x ∂maxOrderStatMeasure n μ - m) ≤
      Real.sqrt (Var[id; μ]) * (n : ℝ) * Real.sqrt 2 *
        Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by
    rw [h2eq]
    refine hrange.trans_eq ?_
    rw [hsqrt2]
    ring
  have hdiv2 : (Real.sqrt 2) / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff two_ne_zero (Real.sqrt_ne_zero'.mpr two_pos), one_mul,
      Real.mul_self_sqrt (by norm_num)]
  have h_le : ∫ x, x ∂maxOrderStatMeasure n μ - m ≤
      Real.sqrt (Var[id; μ]) * ((n : ℝ) / Real.sqrt 2) *
        Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by
    have h := div_le_div_of_nonneg_right h_two (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_div_cancel_left₀ _ two_ne_zero] at h
    refine h.trans_eq ?_
    calc
      Real.sqrt (Var[id; μ]) * (n : ℝ) * Real.sqrt 2 *
          Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) / 2
          = Real.sqrt (Var[id; μ]) * (n : ℝ) * (Real.sqrt 2 / 2) *
              Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by ring
      _ = Real.sqrt (Var[id; μ]) * ((n : ℝ) / Real.sqrt 2) *
            Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by
            rw [hdiv2]; ring
  linarith

/-- **Symmetric David--Nagaraja (2003) upper bound on the sample maximum.** -/
theorem integral_maxOrderStatMeasure_le_davidNagaraja_symm {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {m : ℝ}
    (hsym : (μ.map (fun x ↦ x - m)).IsNegInvariant) :
    ∫ x, x ∂maxOrderStatMeasure n μ ≤
      (1 / 2 : ℝ) * Real.sqrt (Var[id; μ]) * n * davidNagarajaCoeff n + m := by
  refine (integral_maxOrderStatMeasure_le_arnoldBalakrishnan_symm hn μ h2 hsym).trans_eq ?_
  have hc := half_davidNagarajaCoeff_eq_inv_sqrt_two_mul hn
  calc
    Real.sqrt (Var[id; μ]) * ((n : ℝ) / Real.sqrt 2) *
        Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) + m
        = Real.sqrt (Var[id; μ]) * (n : ℝ) * ((1 / Real.sqrt 2) *
            Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n)) + m := by ring
    _ = Real.sqrt (Var[id; μ]) * (n : ℝ) * (davidNagarajaCoeff n / 2) + m := by rw [← hc]
    _ = (1 / 2 : ℝ) * Real.sqrt (Var[id; μ]) * n * davidNagarajaCoeff n + m := by ring

/-- **Symmetric Arnold--Balakrishnan range bound.** -/
theorem integral_maxOrderStatMeasure_sub_minOrderStatMeasure_le_symm {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {m : ℝ}
    (hsym : (μ.map (fun x ↦ x - m)).IsNegInvariant) :
    ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂minOrderStatMeasure n μ ≤
      Real.sqrt (Var[id; μ]) * n * Real.sqrt 2 *
        Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by
  have hint : Integrable id μ := h2.integrable one_le_two
  have hsym_eq := integral_maxOrderStatMeasure_sub_eq_sub_minOrderStatMeasure hn μ hsym hint
  have h_ab := integral_maxOrderStatMeasure_le_arnoldBalakrishnan_symm hn μ h2 hsym
  have h2eq : ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂minOrderStatMeasure n μ =
      2 * (∫ x, x ∂maxOrderStatMeasure n μ - m) := by linarith
  have h2div : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos), Real.mul_self_sqrt (by norm_num)]
  rw [h2eq]
  have hmul : 2 * (∫ x, x ∂maxOrderStatMeasure n μ - m) ≤
      2 * (Real.sqrt (Var[id; μ]) * ((n : ℝ) / Real.sqrt 2) *
        Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n)) := by linarith
  refine hmul.trans_eq ?_
  calc
    2 * (Real.sqrt (Var[id; μ]) * ((n : ℝ) / Real.sqrt 2) *
        Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n))
        = Real.sqrt (Var[id; μ]) * (n : ℝ) * (2 / Real.sqrt 2) *
            Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by ring
    _ = Real.sqrt (Var[id; μ]) * (n : ℝ) * Real.sqrt 2 *
          Real.sqrt (1 / (2 * (n : ℝ) - 1) - ProbabilityTheory.beta n n) := by rw [h2div]

end SymmetricBounds

/-! ### Rychlik (2001) NWU and DFR Minimum Bounds -/

section RychlikBounds

private lemma survivalFun_pow_le_survivalFun_mul_of_isNWU {μ : Measure ℝ} [IsNWU μ]
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    survivalFun μ t ^ n ≤ survivalFun μ ((n : ℝ) * t) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k _hk ih =>
    have hk_nn : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht
    have hmul : survivalFun μ t ^ k * survivalFun μ t ≤
        survivalFun μ ((k : ℝ) * t) * survivalFun μ t :=
      mul_le_mul_of_nonneg_right ih (survivalFun_nonneg μ t)
    have hnwu := survivalFun_mul_le_add μ hk_nn ht
    rw [pow_succ, show ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t by push_cast; ring]
    exact hmul.trans hnwu

/-- **First-moment NWU minimum bound.** For a nonnegative `IsNWU` probability law `μ` and `1 ≤ n`,
`∫ x, x ∂minOrderStatMeasure n μ ≤ (∫ x, x ∂μ) / n`. -/
theorem integral_minOrderStatMeasure_le_div_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) [IsNWU μ] {n : ℕ} (hn : 1 ≤ n) (hint : Integrable id μ) :
    ∫ x, x ∂minOrderStatMeasure n μ ≤ (∫ x, x ∂μ) / n := by
  have _ : IsProbabilityMeasure (minOrderStatMeasure n μ) :=
    isProbabilityMeasure_minOrderStatMeasure hn μ
  have hint_min : Integrable id (minOrderStatMeasure n μ) :=
    integrable_id_minOrderStatMeasure n hint
  have hmin0 : minOrderStatMeasure n μ (Set.Iio 0) = 0 :=
    minOrderStatMeasure_Iio_zero n h0
  rw [← integral_survivalFun_Ioi_zero_eq_integral hmin0 hint_min,
    ← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_min_int : IntegrableOn (fun t : ℝ ↦ survivalFun μ t ^ n) (Set.Ioi 0) := by
    have h := integrableOn_survivalFun_Ioi_zero hint_min
    refine h.congr_fun (fun t _ ↦ survivalFun_minOrderStatMeasure hn μ t) measurableSet_Ioi
  have h_scaled_eq : ∫ t in Set.Ioi (0 : ℝ), survivalFun μ ((n : ℝ) * t) =
      (∫ u in Set.Ioi (0 : ℝ), survivalFun μ u) / n := by
    rw [integral_comp_mul_left_Ioi (survivalFun μ) 0 hn_pos, mul_zero, smul_eq_mul,
      div_eq_inv_mul]
  have h_scaled_int : IntegrableOn (fun t : ℝ ↦ survivalFun μ ((n : ℝ) * t)) (Set.Ioi 0) := by
    have h_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (survivalFun μ)) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_survivalFun_Ioi_zero hint)
    have h_comp := (integrable_comp_mul_left_iff
      ((Set.Ioi (0 : ℝ)).indicator (survivalFun μ)) hn_pos.ne').mpr h_ind
    have h_eq : (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (survivalFun μ) ((n : ℝ) * t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ survivalFun μ ((n : ℝ) * t)) := by
      funext t
      by_cases ht : 0 < t
      · have hnt : 0 < (n : ℝ) * t := mul_pos hn_pos ht
        simp [ht, hnt]
      · have hnt : ¬ 0 < (n : ℝ) * t := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hn_pos.le
          (not_lt.mp ht))
        simp [ht, hnt]
    rw [h_eq, integrable_indicator_iff measurableSet_Ioi] at h_comp
    exact h_comp
  have hmono : ∫ t in Set.Ioi (0 : ℝ), survivalFun μ t ^ n ≤
      ∫ t in Set.Ioi (0 : ℝ), survivalFun μ ((n : ℝ) * t) :=
    setIntegral_mono_on h_min_int h_scaled_int measurableSet_Ioi fun t (ht : 0 < t) ↦
      survivalFun_pow_le_survivalFun_mul_of_isNWU hn ht.le
  simp_rw [survivalFun_minOrderStatMeasure hn μ]
  exact hmono.trans_eq h_scaled_eq

private lemma lintegral_Ioi_mul_survivalFun_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * survivalFun μ u) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2 / 2) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2 < p.1 then ENNReal.ofReal p.2 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (ENNReal.measurable_ofReal.comp measurable_snd) measurable_const
  have h_ae_nonneg : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    convert h0 using 2
    ext x
    simp
  have h_swap : ∫⁻ x, (∫⁻ u, F (x, u) ∂ν) ∂μ = ∫⁻ u, (∫⁻ x, F (x, u) ∂μ) ∂ν := by
    rw [← lintegral_prod F hF_meas.aemeasurable, lintegral_prod_symm F hF_meas.aemeasurable]
  have h_lhs : ∫⁻ x, (∫⁻ u, F (x, u) ∂ν) ∂μ = ∫⁻ x, ENNReal.ofReal (x ^ 2 / 2) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae_nonneg] with x hx
    have h_ind : (fun u : ℝ ↦ F (x, u)) = (Set.Iio x).indicator (fun u ↦ ENNReal.ofReal u) := by
      funext u
      simp [F, Set.indicator_apply]
    have h_inter : Set.Iio x ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) x := by
      ext u
      simp [and_comm]
    have h_int_id : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioo 0 x) :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have h_val : ∫ u in Set.Ioo (0 : ℝ) x, u = x ^ 2 / 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx, integral_id,
        zero_pow two_ne_zero, sub_zero]
    rw [h_ind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      h_inter, ← ofReal_integral_eq_lintegral_ofReal h_int_id
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ hu.1.le), h_val]
  have h_rhs : ∫⁻ u, (∫⁻ x, F (x, u) ∂μ) ∂ν =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * survivalFun μ u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have h_ind : (fun x : ℝ ↦ F (x, u)) = (Set.Ioi u).indicator (fun _ ↦ ENNReal.ofReal u) := by
      funext x
      simp [F, Set.indicator_apply]
    rw [h_ind, lintegral_indicator_const measurableSet_Ioi,
      ← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi u)), ← measureReal_def,
      ← survivalFun_eq_measureReal_Ioi, ← ENNReal.ofReal_mul hu.le]
  rw [← h_lhs, h_swap, h_rhs]

private lemma sq_setLIntegral_ofReal_survivalFun_le_of_isNWU {μ : Measure ℝ} [IsNWU μ] :
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ s)) ^ 2 ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * survivalFun μ u) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 < p.2 then ENNReal.ofReal (survivalFun μ p.2) else 0
  have hG_meas : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (ENNReal.measurable_ofReal.comp ((measurable_survivalFun μ).comp measurable_snd))
      measurable_const
  have hS_meas : Measurable fun s : ℝ ↦ ENNReal.ofReal (survivalFun μ s) :=
    ENNReal.measurable_ofReal.comp (measurable_survivalFun μ)
  have h_sq : (∫⁻ s, ENNReal.ofReal (survivalFun μ s) ∂ν) ^ 2 =
      ∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ s * survivalFun μ t) ∂ν) ∂ν := by
    rw [pow_two]
    calc
      (∫⁻ s, ENNReal.ofReal (survivalFun μ s) ∂ν) *
          (∫⁻ t, ENNReal.ofReal (survivalFun μ t) ∂ν)
          = ∫⁻ s, (ENNReal.ofReal (survivalFun μ s) *
              ∫⁻ t, ENNReal.ofReal (survivalFun μ t) ∂ν) ∂ν :=
            (lintegral_mul_const _ hS_meas).symm
      _ = ∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ s) *
              ENNReal.ofReal (survivalFun μ t) ∂ν) ∂ν := by
            refine lintegral_congr fun s ↦ ?_
            exact (lintegral_const_mul _ hS_meas).symm
      _ = ∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ s * survivalFun μ t) ∂ν) ∂ν := by
            refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
            rw [ENNReal.ofReal_mul (survivalFun_nonneg μ s)]
  have h_nwu : (∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ s * survivalFun μ t) ∂ν) ∂ν) ≤
      ∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ (s + t)) ∂ν) ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact ENNReal.ofReal_le_ofReal (survivalFun_mul_le_add μ hs.le ht.le)
  have h_shift : (∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ (s + t)) ∂ν) ∂ν) =
      ∫⁻ s, (∫⁻ u, G (s, u) ∂ν) ∂ν := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have h_trans : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ (s + t)) =
        ∫⁻ u in Set.Ioi s, ENNReal.ofReal (survivalFun μ u) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self
          (fun v ↦ (Set.Ioi (0 : ℝ)).indicator
            (fun v ↦ ENNReal.ofReal (survivalFun μ (s + v))) v) (-s)]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioi s
      · have hu0 : -s + u ∈ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, add_neg_cancel_left]
      · have hu0 : -s + u ∉ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hu ⊢; linarith
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu0]
    have h_sub : Set.Ioi s ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hs.le
    have h_ind : (fun u : ℝ ↦ G (s, u)) =
        (Set.Ioi s).indicator (fun u ↦ ENNReal.ofReal (survivalFun μ u)) := by
      funext u
      simp [G, Set.indicator_apply]
    rw [h_trans, h_ind, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr h_sub]
  have h_swap : ∫⁻ s, (∫⁻ u, G (s, u) ∂ν) ∂ν = ∫⁻ u, (∫⁻ s, G (s, u) ∂ν) ∂ν := by
    rw [← lintegral_prod G hG_meas.aemeasurable, lintegral_prod_symm G hG_meas.aemeasurable]
  have h_eval : ∫⁻ u, (∫⁻ s, G (s, u) ∂ν) ∂ν =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * survivalFun μ u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have h_ind : (fun s : ℝ ↦ G (s, u)) =
        (Set.Iio u).indicator (fun _ ↦ ENNReal.ofReal (survivalFun μ u)) := by
      funext s
      simp [G, Set.indicator_apply]
    have h_inter : Set.Iio u ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) u := by
      ext s
      simp [and_comm]
    rw [h_ind, lintegral_indicator_const measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio, h_inter, Real.volume_Ioo, sub_zero,
      mul_comm (ENNReal.ofReal (survivalFun μ u)), ← ENNReal.ofReal_mul hu.le]
  calc
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ s)) ^ 2
        = ∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ s * survivalFun μ t) ∂ν) ∂ν := h_sq
    _ ≤ ∫⁻ s, (∫⁻ t, ENNReal.ofReal (survivalFun μ (s + t)) ∂ν) ∂ν := h_nwu
    _ = ∫⁻ s, (∫⁻ u, G (s, u) ∂ν) ∂ν := h_shift
    _ = ∫⁻ u, (∫⁻ s, G (s, u) ∂ν) ∂ν := h_swap
    _ = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * survivalFun μ u) := h_eval

/-- **NWU second-moment bound on the squared mean.** For a nonnegative `IsNWU` probability law
`μ` with finite second moment (`MemLp id 2 μ`), `(∫ x, x ∂μ) ^ 2 ≤ (1 / 2) * ∫ x, x ^ 2 ∂μ`. -/
theorem sq_integral_id_le_half_integral_sq_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) [IsNWU μ] (h2 : MemLp id 2 μ) :
    (∫ x, x ∂μ) ^ 2 ≤ (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ := by
  have hint : Integrable id μ := h2.integrable one_le_two
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using h2.integrable_sq
  have h_half_int : Integrable (fun x : ℝ ↦ x ^ 2 / 2) μ := hsq.div_const 2
  have h_ae_nn : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ 2 / 2 :=
    ae_of_all _ fun x ↦ div_nonneg (sq_nonneg x) (by norm_num)
  have h_lhs : ENNReal.ofReal ((∫ x, x ∂μ) ^ 2) =
      (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ s)) ^ 2 := by
    rw [pow_two, ENNReal.ofReal_mul' (by
        rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
        exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ survivalFun_nonneg μ t),
      ← pow_two, ← integral_survivalFun_Ioi_zero_eq_integral h0 hint,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_survivalFun_Ioi_zero hint)
        (ae_of_all _ fun t ↦ survivalFun_nonneg μ t)]
  have h_rhs : ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2 / 2) ∂μ := by
    have h_eq : (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ = ∫ x, x ^ 2 / 2 ∂μ := by
      rw [integral_div]
      ring
    rw [h_eq, ofReal_integral_eq_lintegral_ofReal h_half_int h_ae_nn]
  have h_le_enn : ENNReal.ofReal ((∫ x, x ∂μ) ^ 2) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
    rw [h_lhs, h_rhs, ← lintegral_Ioi_mul_survivalFun_eq h0]
    exact sq_setLIntegral_ofReal_survivalFun_le_of_isNWU
  have h_rhs_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ :=
    mul_nonneg (by norm_num) (integral_nonneg fun x ↦ sq_nonneg x)
  exact (ENNReal.ofReal_le_ofReal_iff h_rhs_nn).mp h_le_enn

/-- **Rychlik (2001) NWU minimum bound.** For a nonnegative `IsNWU` probability law `μ` with
finite second moment and `1 ≤ n`,
`∫ x, x ∂minOrderStatMeasure n μ ≤ √(∫ x, x ^ 2 ∂μ) / (√2 * n)`. -/
theorem integral_minOrderStatMeasure_le_rychlik_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) [IsNWU μ] {n : ℕ} (hn : 1 ≤ n) (h2 : MemLp id 2 μ) :
    ∫ x, x ∂minOrderStatMeasure n μ ≤ Real.sqrt (∫ x, x ^ 2 ∂μ) / (Real.sqrt 2 * n) := by
  have hint : Integrable id μ := h2.integrable one_le_two
  have h1 := integral_minOrderStatMeasure_le_div_of_isNWU h0 hn hint
  have h2_sq := sq_integral_id_le_half_integral_sq_of_isNWU h0 h2
  have h_sqrt := Real.le_sqrt_of_sq_le h2_sq
  have h_sq_eq : Real.sqrt ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) =
      Real.sqrt (∫ x, x ^ 2 ∂μ) / Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num), one_div, Real.sqrt_inv, inv_mul_eq_div]
  rw [h_sq_eq] at h_sqrt
  have hn_pos : (0 : ℝ) < n := by positivity
  refine h1.trans ?_
  calc
    (∫ x, x ∂μ) / (n : ℝ) ≤ (Real.sqrt (∫ x, x ^ 2 ∂μ) / Real.sqrt 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right h_sqrt hn_pos.le
    _ = Real.sqrt (∫ x, x ^ 2 ∂μ) / (Real.sqrt 2 * n) := by rw [div_div]

/-- **Rychlik (2001) DFR minimum bound.** For a nonnegative `IsDFR` probability law `μ` with
finite second moment and `1 ≤ n`,
`∫ x, x ∂minOrderStatMeasure n μ ≤ √(∫ x, x ^ 2 ∂μ) / (√2 * n)`. -/
theorem integral_minOrderStatMeasure_le_rychlik_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) [IsDFR μ] {n : ℕ} (hn : 1 ≤ n) (h2 : MemLp id 2 μ) :
    ∫ x, x ∂minOrderStatMeasure n μ ≤ Real.sqrt (∫ x, x ^ 2 ∂μ) / (Real.sqrt 2 * n) := by
  let _ : IsNWU μ := isNWU_of_isDFR
  exact integral_minOrderStatMeasure_le_rychlik_of_isNWU h0 hn h2

end RychlikBounds

end PaperLib.InformationTheory
