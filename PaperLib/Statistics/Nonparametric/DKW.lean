/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Non-i.i.d. Dvoretzky–Kiefer–Wolfowitz Concentration and Window-Uniform Empirical CDF Bounds

Finite-sample uniform concentration inequalities for the empirical cumulative distribution function
of independent, non-identically distributed real random variables around their average marginal
distribution function.

Starting from the average marginal law `ProbabilityTheory.avgLaw`, pointwise sub-Gaussian
Hoeffding bounds on measurable sets and rays, and a sharp one-sided quantile-grid bracketing
inequality (`ProbabilityTheory.kolmogorovSmirnovDist_le_inv_add_sup_oneSided_quantile`), we obtain
explicit non-i.i.d. Dvoretzky–Kiefer–Wolfowitz grid concentration and simultaneous window-uniform
concentration (`ProbabilityTheory.measureReal_exists_ksSup_gt_le`) across all contiguous
subintervals of a finite horizon, together with non-vacuity and sharpness witnesses.

## Main definitions

* `ProbabilityTheory.avgLaw`: uniform average of a finite family of measures
  `(|κ| : ℝ≥0∞)⁻¹ • ∑ i, P i` (reducing to `0` when `κ` is empty).

## Main results

All declarations live in `namespace ProbabilityTheory`:

* **Average marginal law**: `avgLaw_def`, `avgLaw_of_isEmpty`, `avgLaw_const`, `avgLaw_comp_equiv`,
  `avgLaw_dirac`, `avgLaw_apply`, `avgLaw_real_apply`, `isProbabilityMeasure_avgLaw`,
  `cdf_avgLaw`, `empiricalMeasureOfFintype_real_apply`,
  `measurable_kolmogorovSmirnovDist_emp_avgLaw`.
* **Pointwise sub-Gaussian Hoeffding bounds**: `empMeasure_ray_sub_avgLaw_eq`,
  `hasSubgaussianMGF_empMeasure_sub_avgLaw_set`, `measureReal_empMeasure_sub_avgLaw_ge_le`,
  `measureReal_avgLaw_sub_empMeasure_ge_le`, `measureReal_abs_empMeasure_ray_sub_le`.
* **One-sided quantile-grid bracketing and grid concentration**:
  `kolmogorovSmirnovDist_le_inv_add_sup_oneSided_quantile`,
  `measureReal_kolmogorovSmirnovDist_emp_avgLaw_le_le_grid`,
  `measureReal_kolmogorovSmirnovDist_emp_avgLaw_gt_le_grid`.
* **Simultaneous window-uniform concentration**: `measureReal_kolmogorovSmirnovDist_dirac_gt_le`,
  `measureReal_exists_ksSup_gt_le`, `measureReal_forall_ksSup_le_ge`.
* **Witnesses**: `exists_nontrivial_nonIID_dkw_witness`,
  `exists_not_iIndepFun_ksSup_gt_fail_witness`.

## References

* A. Dvoretzky, J. Kiefer, and J. Wolfowitz, *Asymptotic minimax character of the sample
  distribution function and of the classical multinomial estimator*, Ann. Math. Statist. **27**
  (1956), no. 3, 642–669, `doi:10.1214/aoms/1177728174`.
* P. Massart, *The tight constant in the Dvoretzky–Kiefer–Wolfowitz inequality*, Ann. Probab. **18**
  (1990), no. 3, 1269–1283, `doi:10.1214/aop/1176990746`.
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, SIAM,
  2009, `ISBN 978-0-89871-684-9`, `doi:10.1137/1.9780898719017`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, *Learning When to Restart: Nonstationary
  Newsvendor from Uncensored to Censored Demand*, arXiv:2509.18709 (2025) (source licensed under
  CC BY 4.0).

## Tags

nonparametric statistics, Dvoretzky-Kiefer-Wolfowitz inequality, empirical measure, Hoeffding
inequality, quantile grid, non-i.i.d. concentration
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Average Marginal Law and Non-i.i.d. KS Discrepancy -/

section AvgLaw
variable {κ κ' α : Type*} [Fintype κ] [Fintype κ'] [MeasurableSpace α]

/-- Uniform average of a finite family of measures `P : κ → Measure α`:
`(|κ| : ℝ≥0∞)⁻¹ • ∑ i, P i` (reducing to `0` when `κ` is empty). -/
@[expose] def avgLaw (P : κ → Measure α) : Measure α :=
  ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : κ, P i

/-- Unfolding identity for `ProbabilityTheory.avgLaw`. -/
lemma avgLaw_def (P : κ → Measure α) :
    avgLaw P = ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : κ, P i := rfl

/-- When `κ` is empty, `ProbabilityTheory.avgLaw P` is the zero measure. -/
@[simp] theorem avgLaw_of_isEmpty [IsEmpty κ] (P : κ → Measure α) : avgLaw P = 0 := by
  simp only [avgLaw_def, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]

/-- Averaging a constant family over a nonempty finite index type returns that measure. -/
@[simp] theorem avgLaw_const [Nonempty κ] (Q : Measure α) : avgLaw (fun _ : κ ↦ Q) = Q := by
  rw [avgLaw_def, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞ (Fintype.card κ) Q, smul_smul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_smul]

/-- Reindexing along an equivalence leaves `ProbabilityTheory.avgLaw` unchanged. -/
@[simp, grind =]
theorem avgLaw_comp_equiv (e : κ' ≃ κ) (P : κ → Measure α) : avgLaw (P ∘ e) = avgLaw P := by
  rw [avgLaw_def, avgLaw_def, Fintype.card_congr e]; exact congrArg _ (e.sum_comp P)

/-- The empirical measure of `x : κ → α` equals the average law of `i ↦ Measure.dirac (x i)`. -/
theorem avgLaw_dirac [Nonempty κ] (x : κ → α) :
    avgLaw (fun i ↦ Measure.dirac (x i)) =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [avgLaw_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.smul_sum]

/-- Set evaluation of `ProbabilityTheory.avgLaw P` in `ℝ≥0∞`. -/
theorem avgLaw_apply (P : κ → Measure α) (s : Set α) :
    avgLaw P s = ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : κ, P i s := by
  rw [avgLaw_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Real-valued set evaluation of `ProbabilityTheory.avgLaw P` for finite component measures. -/
theorem avgLaw_real_apply (P : κ → Measure α) [∀ i, IsFiniteMeasure (P i)] (s : Set α) :
    (avgLaw P).real s = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, (P i).real s := by
  rw [measureReal_def, avgLaw_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (P i) s)]; rfl

/-- The average of a nonempty finite family of probability measures is a probability measure. -/
instance isProbabilityMeasure_avgLaw [Nonempty κ] (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] : IsProbabilityMeasure (avgLaw P) := by
  refine ⟨?_⟩
  rw [avgLaw_apply]; simp_rw [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- The CDF of `ProbabilityTheory.avgLaw P` is the mean of the component CDFs. -/
@[simp]
theorem cdf_avgLaw [Nonempty κ] (P : κ → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (t : ℝ) :
    cdf (avgLaw P) t = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, cdf (P i) t := by
  rw [cdf_eq_real, avgLaw_real_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (cdf_eq_real (P i) t).symm)

/-- Real-valued empirical frequency of a measurable set under `empiricalMeasureOfFintype`. -/
theorem empiricalMeasureOfFintype_real_apply [Nonempty κ] {x : κ → α} {s : Set α}
    (hs : MeasurableSet s) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real s =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, s.indicator (1 : α → ℝ) (x i) := by
  rw [measureReal_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ by
      by_cases hxi : x i ∈ s
      · simp only [Set.indicator_of_mem hxi, Pi.one_apply, ne_eq, ENNReal.one_ne_top,
          not_false_eq_true]
      · simp only [Set.indicator_of_notMem hxi, ne_eq, ENNReal.zero_ne_top, not_false_eq_true])]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    by_cases hxi : x i ∈ s
    · rw [Set.indicator_of_mem hxi, Pi.one_apply, ENNReal.toReal_one,
        Set.indicator_of_mem hxi, Pi.one_apply]
    · rw [Set.indicator_of_notMem hxi, ENNReal.toReal_zero, Set.indicator_of_notMem hxi])

/-- For measurable `(X i)_{i ∈ κ}` and any target Borel measure `Q`,
`ω ↦ kolmogorovSmirnovDist (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q` is Borel
measurable. -/
theorem measurable_kolmogorovSmirnovDist_emp_avgLaw {Ω : Type*} [MeasurableSpace Ω]
    [Nonempty κ] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (Q : Measure ℝ) :
    Measurable (fun ω ↦ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q) :=
  (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp (measurable_pi_iff.mpr hX)

end AvgLaw

/-! ### 2. Pointwise Non-i.i.d. Hoeffding Concentration on Measurable Sets and Rays -/

section PointwiseHoeffding

variable {Ω α κ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ]

/-- Exact algebraic identity rewriting the empirical-minus-average-law discrepancy on a measurable
set `B` as the normalized sum of centered indicators. -/
theorem empMeasure_ray_sub_avgLaw_eq (X : κ → Ω → α) {B : Set α} (hB : MeasurableSet B) (ω : Ω) :
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure α).real B -
        (avgLaw (fun i ↦ μ.map (X i))).real B =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ i : κ, (B.indicator (1 : α → ℝ) (X i ω) - (μ.map (X i)).real B) := by
  have hprob : ∀ i : κ, IsFiniteMeasure (μ.map (X i)) := fun i ↦ Measure.isFiniteMeasure_map μ _
  rw [empiricalMeasureOfFintype_real_apply hB, avgLaw_real_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]

/-- Sub-Gaussian MGF bound with variance proxy `(4 |κ|)⁻¹` for centered empirical frequency. -/
theorem hasSubgaussianMGF_empMeasure_sub_avgLaw_set {X : κ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) {B : Set α} (hB : MeasurableSet B) :
    HasSubgaussianMGF
      (fun ω ↦ (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure α).real B -
        (avgLaw (fun i ↦ μ.map (X i))).real B)
      ((4 * (Fintype.card κ : ℝ≥0))⁻¹) μ := by
  -- Step 1: Center each indicator `[0, 1]`-valued summand and deduce parameter `1 / 4`
  -- sub-Gaussianity.
  let g : α → ℝ := B.indicator (1 : α → ℝ)
  have hg : Measurable g := measurable_const.indicator hB
  let Y : κ → Ω → ℝ := fun i ω ↦ g (X i ω) - (μ.map (X i)).real B
  have hindY : iIndepFun Y μ := (hindep.comp (fun _ ↦ g) (fun _ ↦ hg)).comp
    (fun i z ↦ z - (μ.map (X i)).real B) (fun _ ↦ measurable_id.sub_const _)
  have h14 : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    ext; simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]; norm_num
  have hsub : ∀ i ∈ (Finset.univ : Finset κ), HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) μ :=
    fun i _ ↦ by
      have hint_eq : μ[g ∘ X i] = (μ.map (X i)).real B := by
        have hpre : (g ∘ X i) = (X i ⁻¹' B).indicator (1 : Ω → ℝ) := by
          ext ω
          by_cases hω : X i ω ∈ B
          · dsimp only [Function.comp_apply, g]
            rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.mpr hω),
              Pi.one_apply, Pi.one_apply]
          · dsimp only [Function.comp_apply, g]
            rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hω)]
        rw [hpre, integral_indicator_one (hX i hB), ← map_measureReal_apply (hX i) hB]
      have hmem : ∀ᵐ ω ∂μ, (g ∘ X i) ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun ω ↦ by
        by_cases hω : X i ω ∈ B
        · dsimp only [Function.comp_apply, g]
          rw [Set.indicator_of_mem hω, Pi.one_apply]
          exact ⟨zero_le_one, le_rfl⟩
        · dsimp only [Function.comp_apply, g]
          rw [Set.indicator_of_notMem hω]
          exact ⟨le_rfl, zero_le_one⟩
      have hsg := h14 ▸ hasSubgaussianMGF_of_mem_Icc (hg.comp (hX i)).aemeasurable hmem
      have hY_eq : Y i = fun ω ↦ (g ∘ X i) ω - μ[g ∘ X i] := by
        ext ω
        change g (X i ω) - (μ.map (X i)).real B = g (X i ω) - ∫ x, (g ∘ X i) x ∂μ
        rw [hint_eq]
      exact hY_eq ▸ hsg
  -- Step 2: Sum independent terms, scale by `|κ|⁻¹`, and identify the variance parameter.
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun hindY hsub).const_mul
    ((Fintype.card κ : ℕ) : ℝ)⁻¹
  have hc_eq : ⟨(((Fintype.card κ : ℕ) : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ *
      (∑ _ : κ, (1 / 4 : ℝ≥0)) = (4 * (Fintype.card κ : ℝ≥0))⁻¹ := by
    apply NNReal.eq
    change (((Fintype.card κ : ℕ) : ℝ)⁻¹) ^ 2 * (((∑ _ : κ, (1 / 4 : ℝ≥0)) : ℝ≥0) : ℝ) =
      (((4 * (Fintype.card κ : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
    push_cast; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  rw [hc_eq] at hscaled
  exact hscaled.congr (ae_of_all μ fun ω ↦ (empMeasure_ray_sub_avgLaw_eq X hB ω).symm)

private lemma neg_sq_div_two_mul_inv_four_card (t : ℝ) :
    -t ^ 2 / (2 * (((4 * (Fintype.card κ : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) =
      -2 * (Fintype.card κ : ℝ) * t ^ 2 := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast; field_simp; ring

/-- One-sided upper Hoeffding tail bound for the empirical measure of a measurable set. -/
theorem measureReal_empMeasure_sub_avgLaw_ge_le {X : κ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) {B : Set α} (hB : MeasurableSet B)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure α).real B -
          (avgLaw (fun i ↦ μ.map (X i))).real B} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  have htail := (hasSubgaussianMGF_empMeasure_sub_avgLaw_set hX hindep hB).measure_ge_le ht
  rwa [neg_sq_div_two_mul_inv_four_card] at htail

/-- One-sided lower Hoeffding tail bound for the empirical measure of a measurable set. -/
theorem measureReal_avgLaw_sub_empMeasure_ge_le {X : κ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) {B : Set α} (hB : MeasurableSet B)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (avgLaw (fun i ↦ μ.map (X i))).real B -
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure α).real B} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  have htail := (hasSubgaussianMGF_empMeasure_sub_avgLaw_set hX hindep hB).neg.measure_ge_le ht
  rw [neg_sq_div_two_mul_inv_four_card] at htail
  simpa only [Pi.neg_apply, neg_sub] using htail

/-- Two-sided Hoeffding tail bound on any measurable set (including closed and open rays). -/
theorem measureReal_abs_empMeasure_ray_sub_le {X : κ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) {B : Set α} (hB : MeasurableSet B)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤
        |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure α).real B -
          (avgLaw (fun i ↦ μ.map (X i))).real B|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  let Z : Ω → ℝ := fun ω ↦
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure α).real B -
      (avgLaw (fun i ↦ μ.map (X i))).real B
  have hsub : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} := fun ω hω ↦ by
    rcases le_abs.mp (Set.mem_ofPred_eq ▸ hω) with h | h; exacts [Or.inl h, Or.inr h]
  have h1 := measureReal_empMeasure_sub_avgLaw_ge_le hX hindep hB ht
  have h2 := measureReal_avgLaw_sub_empMeasure_ge_le hX hindep hB ht
  have hneg : {ω | t ≤ -Z ω} =
      {ω | t ≤ (avgLaw (fun i ↦ μ.map (X i))).real B -
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure α).real B} := by
    ext ω; simp only [Z, Set.mem_ofPred_eq, neg_sub]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by rw [hneg]; linarith))

end PointwiseHoeffding

/-! ### 3. One-Sided Quantile-Grid Bracketing and Non-i.i.d. DKW Grid Concentration -/

section QuantileGridDKW

/-- Sharp one-sided deterministic quantile-grid bracketing inequality for Kolmogorov–Smirnov
distance: for Borel probability measures `P, Q` on `ℝ` and any `m ≥ 2`, `D_KS(P, Q)` is bounded by
`m⁻¹` plus the nonnegative maximum of the `2 (m - 1)` one-sided discrepancies
`P((-∞, q_k)) - Q((-∞, q_k))` and `Q((-∞, q_k]) - P((-∞, q_k])` at `q_k = Q.quantile (k / m)`. -/
theorem kolmogorovSmirnovDist_le_inv_add_sup_oneSided_quantile (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m : ℕ} (hm : 2 ≤ m) :
    kolmogorovSmirnovDist P Q ≤
      1 / (m : ℝ) +
        (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun k ↦
          max 0 (max
            (P.real (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ)))) -
              Q.real (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ)))))
            (Q.real (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ)))) -
              P.real (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ)))))) := by
  -- Step 1: Set up the interior quantile grid `q k = Q.quantile (k / m)` (`1 ≤ k < m`).
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hne : (Finset.Ico 1 m).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  set f : ℕ → ℝ := fun k ↦ max 0 (max
    (P.real (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ)))) -
      Q.real (Set.Iio (Q.quantile ((k : ℝ) / (m : ℝ)))))
    (Q.real (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ)))) -
      P.real (Set.Iic (Q.quantile ((k : ℝ) / (m : ℝ))))))
  set Δ : ℝ := (Finset.Ico 1 m).sup' hne f
  set q : ℕ → ℝ := fun k ↦ Q.quantile ((k : ℝ) / (m : ℝ))
  have hΔ_nn : 0 ≤ Δ :=
    (le_max_left _ _).trans (Finset.le_sup' f (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hq_mem : ∀ k, 1 ≤ k → k < m → (k : ℝ) / (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun k hk1 hkm ↦
    ⟨div_pos (by exact_mod_cast (by omega : 0 < k)) hm_pos,
      (div_lt_one hm_pos).mpr (by exact_mod_cast hkm)⟩
  have hq_Iio : ∀ k, 1 ≤ k → k < m → Q.real (Set.Iio (q k)) ≤ (k : ℝ) / (m : ℝ) :=
    fun k hk1 hkm ↦ Q.measureReal_Iio_quantile_le (hq_mem k hk1 hkm).1
  have hq_Iic : ∀ k, 1 ≤ k → k < m → (k : ℝ) / (m : ℝ) ≤ Q.real (Set.Iic (q k)) := fun k hk1 hkm ↦
    (cdf_eq_real Q (q k)) ▸ Q.le_cdf_quantile (hq_mem k hk1 hkm).2
  have hf_Iio : ∀ k, 1 ≤ k → k < m → P.real (Set.Iio (q k)) - Q.real (Set.Iio (q k)) ≤ Δ :=
    fun k hk1 hkm ↦ (le_max_left _ _).trans
      ((le_max_right 0 _).trans (Finset.le_sup' f (Finset.mem_Ico.mpr ⟨hk1, hkm⟩)))
  have hf_Iic : ∀ k, 1 ≤ k → k < m → Q.real (Set.Iic (q k)) - P.real (Set.Iic (q k)) ≤ Δ :=
    fun k hk1 hkm ↦ (le_max_right _ _).trans
      ((le_max_right 0 _).trans (Finset.le_sup' f (Finset.mem_Ico.mpr ⟨hk1, hkm⟩)))
  -- Step 2: Partition `t : ℝ` into `(-∞, q 1)`, `[q (m - 1), ∞)`, and `[q k, q (k + 1))`.
  rw [kolmogorovSmirnovDist_le_iff]; intro t; rw [cdf_eq_real P, cdf_eq_real Q]
  rcases lt_or_ge t (q 1) with ht1 | ht1
  · have hP_le := measureReal_mono (μ := P) (Set.Iic_subset_Iio.mpr ht1)
    have hq1_le : Q.real (Set.Iio (q 1)) ≤ 1 / (m : ℝ) := by
      simpa only [Nat.cast_one] using hq_Iio 1 le_rfl (by omega)
    have hQ_le := (measureReal_mono (μ := Q) (Set.Iic_subset_Iio.mpr ht1)).trans hq1_le
    have hP_nn : 0 ≤ P.real (Set.Iic t) := measureReal_nonneg
    have hQ_nn : 0 ≤ Q.real (Set.Iic t) := measureReal_nonneg
    have hup := hf_Iio 1 le_rfl (by omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rcases le_or_gt (q (m - 1)) t with htm | htm
    · have hm1_ge : 1 ≤ m - 1 := by omega
      have hm1_lt : m - 1 < m := by omega
      have hP_ge := measureReal_mono (μ := P) (Set.Iic_subset_Iic.mpr htm)
      have hQ_ge := hq_Iic (m - 1) hm1_ge hm1_lt
      have hQ_t := hQ_ge.trans (measureReal_mono (μ := Q) (Set.Iic_subset_Iic.mpr htm))
      have hP_le1 : P.real (Set.Iic t) ≤ 1 := measureReal_le_one
      have hQ_le1 : Q.real (Set.Iic t) ≤ 1 := measureReal_le_one
      have h1_sub : 1 - ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp; ring
      have hdn := hf_Iic (m - 1) hm1_ge hm1_lt
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · set S := (Finset.Ico 1 m).filter fun j ↦ q j ≤ t
      have hS_ne : S.Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ht1⟩⟩
      let k := S.max' hS_ne
      have hk_mem := Finset.max'_mem S hS_ne
      rw [Finset.mem_filter, Finset.mem_Ico] at hk_mem
      have hk1 : 1 ≤ k := hk_mem.1.1
      have hkm : k < m := hk_mem.1.2
      have hkm1 : k < m - 1 := by
        by_contra hge; exact not_le_of_gt htm ((by omega : k = m - 1) ▸ hk_mem.2)
      have hkp1_lt : k + 1 < m := Nat.add_lt_of_lt_sub hkm1
      have htk1 : t < q (k + 1) := by
        by_contra hle; push Not at hle
        exact absurd (Finset.le_max' S (k + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hkp1_lt⟩, hle⟩)) (by omega)
      have hP1 := measureReal_mono (μ := P) (Set.Iic_subset_Iic.mpr hk_mem.2)
      have hP2 := measureReal_mono (μ := P) (Set.Iic_subset_Iio.mpr htk1)
      have hQ1 := hq_Iic k hk1 hkm
      have hQ2 := hq_Iio (k + 1) (by omega) hkp1_lt
      have hQt1 := measureReal_mono (μ := Q) (Set.Iic_subset_Iic.mpr hk_mem.2)
      have hQt2 := measureReal_mono (μ := Q) (Set.Iic_subset_Iio.mpr htk1)
      have hstep : ((k + 1 : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        push_cast; field_simp; ring
      have hup := hf_Iio (k + 1) (by omega) hkp1_lt
      have hdn := hf_Iic k hk1 hkm
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Non-i.i.d. quantile-grid DKW tail inequality (non-strict threshold). -/
theorem measureReal_kolmogorovSmirnovDist_emp_avgLaw_le_le_grid
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 1 / (m : ℝ) ≤ ε) :
    μ.real {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (avgLaw (fun i ↦ μ.map (X i)))} ≤
      2 * ((m : ℝ) - 1) * Real.exp (-2 * (Fintype.card κ : ℝ) * (ε - 1 / (m : ℝ)) ^ 2) := by
  let P : κ → Measure ℝ := fun i ↦ μ.map (X i)
  have hP_prob : ∀ i, IsProbabilityMeasure (P i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  let Q : Measure ℝ := avgLaw P
  rcases eq_or_lt_of_le hε with rfl | hε_lt
  · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    calc μ.real {ω | 1 / (m : ℝ) ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q}
        ≤ 1 := measureReal_le_one
      _ ≤ 2 * ((m : ℝ) - 1) := by linarith
      _ = 2 * ((m : ℝ) - 1) *
            Real.exp (-2 * (Fintype.card κ : ℝ) * (1 / (m : ℝ) - 1 / (m : ℝ)) ^ 2) := by
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            Real.exp_zero, mul_one]
  · let η : ℝ := ε - 1 / (m : ℝ)
    have hη : 0 ≤ η := sub_nonneg.mpr hε
    let q : ℕ → ℝ := fun k ↦ Q.quantile ((k : ℝ) / (m : ℝ))
    let A_up : ℕ → Set Ω := fun k ↦ {ω | η ≤
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).real
          (Set.Iio (q k)) - Q.real (Set.Iio (q k))}
    let A_dn : ℕ → Set Ω := fun k ↦ {ω | η ≤ Q.real (Set.Iic (q k)) -
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).real
          (Set.Iic (q k))}
    have hcover : {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ⊆
        ⋃ k ∈ Finset.Ico 1 m, (A_up k ∪ A_dn k) := fun ω hω ↦ by
      have hgrid := kolmogorovSmirnovDist_le_inv_add_sup_oneSided_quantile
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q hm
      have hsup_ge : η ≤ (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun k ↦
          max 0 (max
            ((TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).real
                (Set.Iio (q k)) - Q.real (Set.Iio (q k)))
            (Q.real (Set.Iic (q k)) -
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).real
                (Set.Iic (q k)))) := by
        dsimp only [η]; linarith [Set.mem_ofPred_eq ▸ hω]
      obtain ⟨k, hk_mem, hk_ge⟩ :=
        (Finset.le_sup'_iff (Finset.nonempty_Ico.mpr (by omega))).mp hsup_ge
      rcases le_max_iff.mp hk_ge with hk0 | hk_max
      · exact absurd hk0 (not_le_of_gt (sub_pos.mpr hε_lt))
      · exact Set.mem_iUnion₂.mpr ⟨k, hk_mem, le_max_iff.mp hk_max⟩
    have hterm : ∀ k ∈ Finset.Ico 1 m,
        μ.real (A_up k ∪ A_dn k) ≤ 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) :=
      fun k _ ↦ by
        have h1 := measureReal_empMeasure_sub_avgLaw_ge_le hX hindep
          (measurableSet_Iio (a := q k)) hη
        have h2 := measureReal_avgLaw_sub_empMeasure_ge_le hX hindep
          (measurableSet_Iic (a := q k)) hη
        exact (measureReal_union_le _ _).trans (by linarith)
    have hcard : ((Finset.Ico 1 m).card : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    calc
      μ.real {ω | ε ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q}
        ≤ μ.real (⋃ k ∈ Finset.Ico 1 m, (A_up k ∪ A_dn k)) :=
          measureReal_mono hcover (measure_ne_top μ _)
      _ ≤ ∑ k ∈ Finset.Ico 1 m, μ.real (A_up k ∪ A_dn k) :=
          measureReal_biUnion_finset_le (μ := μ) (Finset.Ico 1 m) fun k ↦ A_up k ∪ A_dn k
      _ ≤ ∑ _ ∈ Finset.Ico 1 m, (2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = 2 * ((m : ℝ) - 1) * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-- Non-i.i.d. quantile-grid DKW tail inequality (strict threshold):
`ℙ(ε < D_KS(Phat_X, avgLaw P)) ≤ 2 (m - 1) exp(-2 |κ| (ε - m⁻¹)²)`. -/
theorem measureReal_kolmogorovSmirnovDist_emp_avgLaw_gt_le_grid
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 1 / (m : ℝ) ≤ ε) :
    μ.real {ω | ε < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (avgLaw (fun i ↦ μ.map (X i)))} ≤
      2 * ((m : ℝ) - 1) * Real.exp (-2 * (Fintype.card κ : ℝ) * (ε - 1 / (m : ℝ)) ^ 2) :=
  (measureReal_mono (fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq ▸ hω))).trans
    (measureReal_kolmogorovSmirnovDist_emp_avgLaw_le_le_grid hX hindep hm hε)

end QuantileGridDKW

/-! ### 4. Window-Uniform Non-i.i.d. Concentration -/

section WindowUniformDKW

private lemma kolmogorovSmirnovDist_dirac_le_max (x : ℝ) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    kolmogorovSmirnovDist (Measure.dirac x) Q ≤ max (Q.real (Set.Iio x)) (Q.real (Set.Ioi x)) := by
  rw [kolmogorovSmirnovDist_le_iff]; intro t
  rw [cdf_eq_real (Measure.dirac x), cdf_eq_real Q]
  rcases lt_or_ge t x with htx | hxt
  · have hdir : (Measure.dirac x).real (Set.Iic t) = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp only [Set.indicator_of_notMem, Set.mem_Iic, not_le.mpr htx, not_false_eq_true,
        ENNReal.toReal_zero]
    rw [hdir, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.Iic_subset_Iio.mpr htx)).trans (le_max_left _ _)
  · have hdir : (Measure.dirac x).real (Set.Iic t) = 1 := by
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp only [Set.indicator_of_mem, Set.mem_Iic, hxt, Pi.one_apply, ENNReal.toReal_one]
    have hQ1 := measureReal_mono (μ := Q) (Set.Iic_subset_Iic.mpr hxt)
    have hIoi : Q.real (Set.Ioi x) = 1 - Q.real (Set.Iic x) := by
      simpa only [cdf_eq_real] using Q.measureReal_Ioi_eq_one_sub_cdf x
    rw [hdir, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
    exact (by linarith : 1 - Q.real (Set.Iic t) ≤ Q.real (Set.Ioi x)).trans (le_max_right _ _)

private lemma measureReal_Iio_gt_le (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : Q.real {x : ℝ | ε < Q.real (Set.Iio x)} ≤ 1 - ε := by
  let A : Set ℝ := {x : ℝ | ε < Q.real (Set.Iio x)}
  rcases A.eq_empty_or_nonempty with hA | hAne
  · rw [show {x : ℝ | ε < Q.real (Set.Iio x)} = ∅ from hA, measureReal_empty]; linarith
  · have hbdd : BddBelow A := by
      obtain ⟨M, hM⟩ := eventually_atBot.mp ((tendsto_cdf_atBot Q).eventually (gt_mem_nhds hε0))
      refine ⟨M, fun x hx ↦ ?_⟩; by_contra hlt; push Not at hlt
      have h1 : Q.real (Set.Iio x) ≤ cdf Q x :=
        (cdf_eq_real Q x) ▸ measureReal_mono Set.Iio_subset_Iic_self
      exact absurd (h1.trans_lt (hM x hlt.le)) (not_lt.mpr (Set.mem_ofPred_eq ▸ hx).le)
    let a := sInf A
    by_cases ha : a ∈ A
    · have hsub : A ⊆ (Set.Iio a)ᶜ := fun x hx ↦ by
        simpa only [Set.mem_compl_iff, Set.mem_Iio, not_lt] using csInf_le hbdd hx
      have hcompl := probReal_compl_eq_one_sub (μ := Q) (s := Set.Iio a) measurableSet_Iio
      have ha' : ε < Q.real (Set.Iio a) := ha
      exact (measureReal_mono hsub).trans (by linarith)
    · have hsub : A ⊆ (Set.Iic a)ᶜ := fun x hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
        exact lt_of_le_of_ne (csInf_le hbdd hx) (fun heq ↦ ha (heq ▸ hx))
      have hge_Ioi : ∀ x ∈ Set.Ioi a, ε ≤ cdf Q x := fun x hx ↦ by
        obtain ⟨y, hyA, hyx⟩ := exists_lt_of_csInf_lt hAne hx
        have hy' : ε < Q.real (Set.Iio y) := hyA
        have hyx' := measureReal_mono (μ := Q)
          (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hyx.le))
        rw [cdf_eq_real]; linarith
      have hle_a : ε ≤ Q.real (Set.Iic a) := (cdf_eq_real Q a) ▸ ge_of_tendsto
        (((cdf Q).right_continuous a).tendsto.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self))
        (eventually_nhdsWithin_of_forall hge_Ioi)
      have hcompl := probReal_compl_eq_one_sub (μ := Q) (s := Set.Iic a) measurableSet_Iic
      exact (measureReal_mono hsub).trans (by linarith)

private lemma measureReal_Ioi_gt_le (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : Q.real {x : ℝ | ε < Q.real (Set.Ioi x)} ≤ 1 - ε := by
  let B : Set ℝ := {x : ℝ | ε < Q.real (Set.Ioi x)}
  have hB_eq : B = {x : ℝ | cdf Q x < 1 - ε} := by
    ext x
    have hIoi : Q.real (Set.Ioi x) = 1 - cdf Q x := by
      simpa only [cdf_eq_real] using Q.measureReal_Ioi_eq_one_sub_cdf x
    simp only [B, Set.mem_ofPred_eq, hIoi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rcases B.eq_empty_or_nonempty with hB | hBne
  · rw [show {x : ℝ | ε < Q.real (Set.Ioi x)} = ∅ from hB, measureReal_empty]; linarith
  · have hbdd : BddAbove B := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_cdf_atTop Q).eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
      refine ⟨M, fun x hx ↦ ?_⟩; by_contra hgt; push Not at hgt; rw [hB_eq] at hx
      exact absurd (hM x hgt.le) (not_lt.mpr (Set.mem_ofPred_eq ▸ hx).le)
    let b := sSup B
    by_cases hb : b ∈ B
    · rw [hB_eq] at hb; have hb' : cdf Q b < 1 - ε := hb
      exact (measureReal_mono fun x hx ↦ le_csSup hbdd hx).trans ((cdf_eq_real Q b) ▸ hb'.le)
    · have hlt_Iio : ∀ y < b, cdf Q y ≤ 1 - ε := fun y hy ↦ by
        obtain ⟨x, hxB, hyx⟩ := exists_lt_of_lt_csSup hBne hy; rw [hB_eq] at hxB
        exact (monotone_cdf Q hyx.le).trans (Set.mem_ofPred_eq ▸ hxB).le
      exact (measureReal_mono fun x hx ↦ lt_of_le_of_ne (le_csSup hbdd hx) (fun heq ↦ by
        subst heq; exact hb hx)).trans ((Q.measureReal_Iio_le_iff_forall_cdf_le).mpr hlt_Iio)

/-- Single-sample Dirac Kolmogorov–Smirnov deviation tail bound: for any measurable `Y : Ω → ℝ`
and `ε > 0`, `ℙ(ε < D_KS(δ_Y, μ ∘ Y⁻¹)) ≤ 2 max 0 (1 - ε)`. -/
theorem measureReal_kolmogorovSmirnovDist_dirac_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {ε : ℝ}
    (hε0 : 0 < ε) :
    μ.real {ω | ε < kolmogorovSmirnovDist (Measure.dirac (Y ω)) (μ.map Y)} ≤
      2 * max 0 (1 - ε) := by
  let Q : Measure ℝ := μ.map Y
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hemp : {ω | ε < kolmogorovSmirnovDist (Measure.dirac (Y ω)) Q} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (kolmogorovSmirnovDist_le_one _ _).trans hε1
    change μ.real {ω | ε < kolmogorovSmirnovDist (Measure.dirac (Y ω)) Q} ≤ 2 * max 0 (1 - ε)
    rw [hemp, measureReal_empty]; positivity
  · let S1 : Set ℝ := {x : ℝ | ε < Q.real (Set.Iio x)}
    let S2 : Set ℝ := {x : ℝ | ε < Q.real (Set.Ioi x)}
    have hmono1 : Monotone (fun x : ℝ ↦ Q.real (Set.Iio x)) :=
      fun _ _ hab ↦ measureReal_mono (Set.Iio_subset_Iio hab)
    have hanti2 : Antitone (fun x : ℝ ↦ Q.real (Set.Ioi x)) :=
      fun _ _ hab ↦ measureReal_mono (Set.Ioi_subset_Ioi hab)
    have hS1_meas : MeasurableSet S1 := measurableSet_lt measurable_const hmono1.measurable
    have hS2_meas : MeasurableSet S2 := measurableSet_lt measurable_const hanti2.measurable
    have hsub : {ω | ε < kolmogorovSmirnovDist (Measure.dirac (Y ω)) Q} ⊆ Y ⁻¹' (S1 ∪ S2) :=
      fun ω hω ↦ lt_max_iff.mp (lt_of_lt_of_le (by exact hω)
        (kolmogorovSmirnovDist_dirac_le_max (Y ω) Q))
    have h1 := measureReal_Iio_gt_le Q hε0 hε1.le
    have h2 := measureReal_Ioi_gt_le Q hε0 hε1.le
    calc μ.real {ω | ε < kolmogorovSmirnovDist (Measure.dirac (Y ω)) Q}
        ≤ μ.real (Y ⁻¹' (S1 ∪ S2)) := measureReal_mono hsub
      _ = Q.real (S1 ∪ S2) := by rw [← map_measureReal_apply hY (hS1_meas.union hS2_meas)]
      _ ≤ Q.real S1 + Q.real S2 := measureReal_union_le S1 S2
      _ ≤ 2 * (1 - ε) := by linarith
      _ = 2 * max 0 (1 - ε) := by rw [max_eq_right (sub_nonneg.mpr hε1.le)]

private lemma empMeasure_fin_one_eq_dirac (x : Fin 1 → ℝ) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) = Measure.dirac (x 0) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  simp only [Nat.cast_one, inv_one, one_smul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]

private abbrev winBad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℕ) (δ : ℝ)
    (D : ℕ → Ω → ℝ) (s t : ℕ) : Set Ω :=
  {ω | Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)) <
    kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun k : Fin (t - s + 1) ↦ D (s + k.val) ω) : Measure ℝ)
      (avgLaw (fun k : Fin (t - s + 1) ↦ μ.map (D (s + k.val))))}

private lemma windowIndex_injective {T s t : ℕ} (hs : s ≤ t) (ht : t < T) :
    Function.Injective (fun j : Fin (t - s + 1) ↦ (⟨s + j.val, by omega⟩ : Fin T)) := by
  intro a b hab
  have hval : s + a.val = s + b.val := congrArg Fin.val hab
  exact Fin.ext (by omega)

private lemma log_two_pow_lt_two_mul_sq {T k : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hpow : (2 : ℝ) ^ k * δ < 2 * (T : ℝ) ^ 2) :
    (k : ℝ) * Real.log 2 < Real.log (2 * (T : ℝ) ^ 2 / δ) := by
  have hlt := Real.log_lt_log (by positivity) ((lt_div_iff₀ hδ0).mpr hpow)
  rwa [Real.log_pow] at hlt

private lemma notMem_winBad_of_le_log {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {δ : ℝ} {D : ℕ → Ω → ℝ} {s t : ℕ}
    (hL : ((t - s + 1 : ℕ) : ℝ) ≤ Real.log (2 * (T : ℝ) ^ 2 / δ)) (ω : Ω) :
    ω ∉ winBad μ T δ D s t := by
  have hge1 : 1 ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div (by positivity)).mpr hL)
  exact not_lt.mpr ((kolmogorovSmirnovDist_le_one _ _).trans hge1)

private lemma two_mul_sq_mul_exp_neg_lt {T k : ℕ} {δ : ℝ} (hT_pos : (0 : ℝ) < T) (hδ0 : 0 < δ)
    (hL : Real.log (2 * (T : ℝ) ^ 2 / δ) < k) :
    2 * (T : ℝ) ^ 2 * Real.exp (-(k : ℝ)) < δ := by
  have hexp_lt : 2 * (T : ℝ) ^ 2 / δ < Real.exp k :=
    (Real.exp_log (by positivity : 0 < 2 * (T : ℝ) ^ 2 / δ)) ▸ Real.exp_lt_exp.mpr hL
  rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos k)]
  linarith [(div_lt_iff₀ hδ0).mp hexp_lt]

private lemma winBad_tail_small_T {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T s t : ℕ} (hs : s ≤ t) (ht : t < T) {δ : ℝ}
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) {c k : ℝ} (hc_pos : 0 < c)
    (hc_ge : 0.1 ≤ c)
    (hc_le : c ^ 2 * ((t - s + 1 : ℕ) : ℝ) ≤ Real.log (2 * (T : ℝ) ^ 2 / δ))
    (hk_le : k ≤ 2 * ((t - s + 1 : ℕ) : ℝ) * (c - 0.1) ^ 2) :
    μ.real (winBad μ T δ D s t) ≤ 18 * Real.exp (-k) := by
  let n : ℕ := t - s + 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε_ge : c ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / n) :=
    Real.sqrt_sq hc_pos.le ▸ Real.sqrt_le_sqrt ((le_div_iff₀ hn_pos).mpr hc_le)
  have hgrid := measureReal_kolmogorovSmirnovDist_emp_avgLaw_gt_le_grid
    (fun j : Fin n ↦ hD (s + j.val) (by omega)) (hindep.precomp (windowIndex_injective hs ht))
    (m := 10) (by omega)
    (show (1 / (10 : ℕ) : ℝ) ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / n) by
      have : (1 / (10 : ℕ) : ℝ) = 0.1 := by norm_num
      linarith)
  simp only [Fintype.card_fin] at hgrid
  have hsq : (c - 0.1) ^ 2 ≤ (Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / n) - 1 / (10 : ℕ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine hgrid.trans ?_; rw [show (2 * (((10 : ℕ) : ℝ) - 1) : ℝ) = 18 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

private lemma winBad_tail_ge_six {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 6 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    {s t : ℕ} (hst : s ≤ t) (ht : t < T) :
    μ.real (winBad μ T δ D s t) ≤ δ / (T : ℝ) ^ 2 := by
  -- Step 1: Rule out the trivial empty event when window length `n ≤ L = log(2 T² / δ)`.
  let n : ℕ := t - s + 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let L : ℝ := Real.log (2 * (T : ℝ) ^ 2 / δ)
  let ε : ℝ := Real.sqrt (L / n)
  have h2T_gt : (2 : ℝ) ^ 6 < 2 * (T : ℝ) ^ 2 / δ := by
    have hTR : (6 : ℝ) ≤ T := by exact_mod_cast hT
    exact (by nlinarith : (2 : ℝ) ^ 6 < 2 * (T : ℝ) ^ 2).trans_le
      ((le_div_iff₀ hδ0).mpr (by nlinarith))
  have hL_gt4 : (4.14 : ℝ) < L := by
    have h64 := Real.log_lt_log (by positivity) h2T_gt
    rw [Real.log_pow, Nat.cast_ofNat] at h64; linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  by_cases hLn : (n : ℝ) ≤ L
  · rw [show winBad μ T δ D s t = ∅ from by
      ext ω; exact ⟨fun h ↦ notMem_winBad_of_le_log hLn ω h, False.elim⟩, measureReal_empty]
    positivity
  · -- Step 2: Apply the one-sided quantile-grid bound at `m = ⌈12 / ε⌉`.
    push Not at hLn
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hL_pos hn_pos)
    let m : ℕ := Nat.ceil (12 / ε)
    have hm12 : (12 : ℝ) / ε ≤ m := Nat.le_ceil _
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (div_pos (by norm_num) hε_pos) hm12
    have hm2 : 2 ≤ m := by
      by_contra hlt; push Not at hlt
      have hε_lt1 : ε < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (div_nonneg hL_pos.le hn_pos.le)
        ((div_lt_one hn_pos).mpr hLn)
      have h12 : 12 < (m : ℝ) := ((lt_div_iff₀ hε_pos).mpr (by linarith)).trans_le hm12
      linarith [show (m : ℝ) ≤ 1 by exact_mod_cast (by omega : m ≤ 1)]
    have hm1_lt : (m : ℝ) - 1 < 12 / ε :=
      by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 / ε)]
    have hm_inv : 1 / (m : ℝ) ≤ ε / 12 :=
      (div_le_div_iff₀ hm_pos (by norm_num)).mpr (by linarith [(div_le_iff₀ hε_pos).mp hm12])
    have hgrid := measureReal_kolmogorovSmirnovDist_emp_avgLaw_gt_le_grid (m := m) (ε := ε)
      (fun j : Fin n ↦ hD (s + j.val) (by omega)) (hindep.precomp (windowIndex_injective hst ht))
      hm2 (hm_inv.trans (by linarith))
    simp only [Fintype.card_fin] at hgrid
    -- Step 3: Balance grid prefactor `(m - 1) ≤ exp(2L/3)` against tail exponent `(5/3) L`.
    have hexp_L : Real.exp L = 2 * (T : ℝ) ^ 2 / δ := Real.exp_log (by positivity)
    have hsq_bound : (5 / 3 : ℝ) * L ≤ 2 * (n : ℝ) * (ε - 1 / (m : ℝ)) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (11 / 12 : ℝ) * ε)
        (by linarith : (11 / 12 : ℝ) * ε ≤ ε - 1 / (m : ℝ)) 2
      have hcalc : 2 * (n : ℝ) * ((11 / 12 : ℝ) * ε) ^ 2 = (121 / 72 : ℝ) * L := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hL_pos.le hn_pos.le)]; field_simp [hn_pos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (n : ℝ))]
    have hm1_le : (m : ℝ) - 1 ≤ Real.exp ((2 / 3 : ℝ) * L) := by
      have h1 : (m : ℝ) - 1 < 12 * Real.sqrt (T / L) := by
        have hε_inv : 1 / ε = Real.sqrt (n / L) := by
          dsimp only [ε]; rw [Real.sqrt_div hL_pos.le, one_div_div, Real.sqrt_div hn_pos.le]
        have hsqrt_le := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : n ≤ T) : (n : ℝ) ≤ T) hL_pos.le)
        calc (m : ℝ) - 1 < 12 / ε := hm1_lt
          _ = 12 * Real.sqrt (n / L) := by rw [div_eq_mul_one_div, hε_inv]
          _ ≤ 12 * Real.sqrt (T / L) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      have hpow6 : (12 * Real.sqrt (T / L)) ^ 6 = 12 ^ 6 * (T : ℝ) ^ 3 / L ^ 3 := by
        rw [mul_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul,
          Real.sq_sqrt (div_nonneg hT_pos.le hL_pos.le), div_pow]; ring
      have h12_6 : (12 : ℝ) ^ 6 ≤ 16 * (T : ℝ) ^ 5 * L ^ 3 := by
        have hT5 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hT : (6 : ℝ) ≤ T) 5
        have hL3 := pow_le_pow_left₀ (by norm_num) hL_gt4.le 3
        nlinarith [pow_nonneg hT_pos.le 5, pow_nonneg hL_pos.le 3]
      have hsq6 : (12 * Real.sqrt (T / L)) ^ 6 ≤ ((2 * (T : ℝ) ^ 2 / δ) ^ 2) ^ 2 := by
        rw [hpow6, div_le_iff₀ (pow_pos hL_pos 3)]
        have h4 := pow_le_pow_left₀ (by positivity)
          ((le_div_iff₀ hδ0).mpr (by nlinarith) : 2 * (T : ℝ) ^ 2 ≤ 2 * (T : ℝ) ^ 2 / δ) 4
        have h16T8 : 16 * (T : ℝ) ^ 8 ≤ ((2 * (T : ℝ) ^ 2 / δ) ^ 2) ^ 2 := by
          linarith [show (2 * (T : ℝ) ^ 2) ^ 4 = 16 * (T : ℝ) ^ 8 by ring,
            show ((2 * (T : ℝ) ^ 2 / δ) ^ 2) ^ 2 = (2 * (T : ℝ) ^ 2 / δ) ^ 4 by ring]
        calc 12 ^ 6 * (T : ℝ) ^ 3 ≤ 16 * (T : ℝ) ^ 5 * L ^ 3 * (T : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right h12_6 (pow_nonneg hT_pos.le 3)
          _ = 16 * (T : ℝ) ^ 8 * L ^ 3 := by ring
          _ ≤ ((2 * (T : ℝ) ^ 2 / δ) ^ 2) ^ 2 * L ^ 3 :=
              mul_le_mul_of_nonneg_right h16T8 (pow_nonneg hL_pos.le 3)
      have h3_le := le_of_pow_le_pow_left₀ (by norm_num) (by positivity)
        (by rw [← pow_mul]; exact hsq6 : ((12 * Real.sqrt (T / L)) ^ 3) ^ 2 ≤
          ((2 * (T : ℝ) ^ 2 / δ) ^ 2) ^ 2)
      have hrhs : (Real.exp ((2 / 3 : ℝ) * L)) ^ 3 = (2 * (T : ℝ) ^ 2 / δ) ^ 2 := by
        rw [← Real.exp_natCast_mul, show (3 : ℕ) * ((2 / 3 : ℝ) * L) =
          (2 : ℕ) * L by norm_num; ring,
          Real.exp_natCast_mul, hexp_L]
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le (hrhs ▸ (pow_le_pow_left₀
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)) h1.le 3).trans h3_le)
    have hexp_final : ((m : ℝ) - 1) * Real.exp (-2 * (n : ℝ) * (ε - 1 / (m : ℝ)) ^ 2) ≤
        Real.exp (-L) := by
      have hid : Real.exp ((2 / 3 : ℝ) * L) * Real.exp (-(5 / 3 : ℝ) * L) = Real.exp (-L) := by
        rw [← Real.exp_add]; congr 1; ring
      exact (mul_le_mul hm1_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        (Real.exp_pos _).le).trans_eq hid
    have h2exp : 2 * Real.exp (-L) = δ / (T : ℝ) ^ 2 := by rw [Real.exp_neg, hexp_L]; field_simp
    refine hgrid.trans ?_; rw [mul_assoc, ← h2exp]
    exact mul_le_mul_of_nonneg_left hexp_final zero_le_two

private lemma small_T_empty_of_log_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {δ : ℝ} (hδ0 : 0 < δ) {D : ℕ → Ω → ℝ}
    (hL : (T : ℝ) ≤ Real.log (2 * (T : ℝ) ^ 2 / δ)) :
    μ.real {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t} ≤ δ := by
  have hemp : {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun s t hst ht ↦ notMem_winBad_of_le_log ((show ((t - s + 1 : ℕ) : ℝ) ≤ (T : ℝ) by
      exact_mod_cast (by omega : t - s + 1 ≤ T)).trans hL) ω
  rw [hemp, measureReal_empty]; exact hδ0.le

private lemma small_T_single_window {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hL_lo : ((T - 1 : ℕ) : ℝ) ≤ Real.log (2 * (T : ℝ) ^ 2 / δ))
    (hL_hi : Real.log (2 * (T : ℝ) ^ 2 / δ) < T)
    (hc_le : (0.85 : ℝ) ^ 2 * (T : ℝ) ≤ Real.log (2 * (T : ℝ) ^ 2 / δ))
    (hk_le : (T : ℝ) ≤ 2 * (T : ℝ) * (0.85 - 0.1 : ℝ) ^ 2)
    (h18 : (18 : ℝ) ≤ 2 * (T : ℝ) ^ 2) :
    μ.real {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t} ≤ δ := by
  have hcov : {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t} ⊆ winBad μ T δ D 0 (T - 1) := by
    rintro ω ⟨s, t, hst, ht, hω⟩
    by_cases htop : s = 0 ∧ t = T - 1
    · rwa [htop.1, htop.2] at hω
    · exact absurd hω (notMem_winBad_of_le_log ((show ((t - s + 1 : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) by
        exact_mod_cast (by omega : t - s + 1 ≤ T - 1)).trans hL_lo) ω)
  have hstep := winBad_tail_small_T (T := T) (s := 0) (t := T - 1) (δ := δ) (by omega) (by omega)
    hD hindep (c := 0.85) (k := T) (by norm_num) (by norm_num)
    (by simpa only [Nat.sub_zero, Nat.sub_add_cancel (by omega : 1 ≤ T)] using hc_le)
    (by simpa only [Nat.sub_zero, Nat.sub_add_cancel (by omega : 1 ≤ T)] using hk_le)
  exact (measureReal_mono hcov).trans (hstep.trans ((mul_le_mul_of_nonneg_right h18
    (Real.exp_pos _).le).trans (two_mul_sq_mul_exp_neg_lt
      (by exact_mod_cast (by omega : 0 < T) : (0 : ℝ) < T) hδ0 hL_hi).le))

private lemma exists_ksSup_gt_le_small_T {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT1 : 1 ≤ T) (hT5 : T ≤ 5) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) :
    μ.real {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t} ≤ δ := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  interval_cases T
  · -- Case `T = 1`: direct reduction to the single-sample Dirac deviation bound.
    let L := Real.log (2 * ((1 : ℕ) : ℝ) ^ 2 / δ)
    have hL_gt : Real.log 2 < L := by
      have h := log_two_pow_lt_two_mul_sq (T := 1) (k := 1) hδ0 (by norm_num; linarith)
      rw [Nat.cast_one, one_mul, one_pow, mul_one] at h
      simpa only [L, Nat.cast_one, one_pow, mul_one] using h
    have hcov : {ω | ∃ s t, s ≤ t ∧ t < 1 ∧ ω ∈ winBad μ 1 δ D s t} ⊆
        {ω | Real.sqrt L < kolmogorovSmirnovDist (Measure.dirac (D 0 ω)) (μ.map (D 0))} := by
      rintro ω ⟨s, t, hst, ht, hω⟩; obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := ⟨by omega, by omega⟩
      have hemp : (TauCeti.Probability.empiricalMeasureOfFintype
          (fun k : Fin (0 - 0 + 1) ↦ D (0 + k.val) ω) : Measure ℝ) = Measure.dirac (D 0 ω) :=
        empMeasure_fin_one_eq_dirac _
      have havg : avgLaw (fun k : Fin (0 - 0 + 1) ↦ μ.map (D (0 + k.val))) = μ.map (D 0) :=
        (congrArg avgLaw (funext fun k ↦ by
          simp only [zero_add, Fin.eq_zero k, Fin.val_zero])).trans
          (avgLaw_const _)
      dsimp only [winBad, Set.mem_ofPred_eq] at hω ⊢
      rw [hemp, havg] at hω
      simpa only [L, Nat.sub_self, zero_add, Nat.cast_one, div_one] using hω
    refine (measureReal_mono hcov).trans ((measureReal_kolmogorovSmirnovDist_dirac_gt_le
      (μ := μ) (hD 0 (by omega)) (Real.sqrt_pos.mpr (by linarith))).trans ?_)
    rcases le_or_gt 1 (Real.sqrt L) with hL1 | hL1
    · rw [max_eq_left (sub_nonpos.mpr hL1), mul_zero]; exact hδ0.le
    · rw [max_eq_right (sub_nonneg.mpr hL1.le)]
      have hL_lt1 : L < 1 := by
        have hsq := pow_lt_pow_left₀ hL1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt (by linarith)] at hsq; norm_num at hsq; exact hsq
      have h2e : 2 / Real.exp 1 < δ := by
        have hlt :=
          two_mul_sq_mul_exp_neg_lt (T := 1) (k := 1) (by norm_num) hδ0 (by
            simpa only [L, Nat.cast_one, one_pow, mul_one] using hL_lt1)
        simpa only [Nat.cast_one, one_pow, mul_one, Real.exp_neg, div_eq_mul_inv] using hlt
      have h23 : (2 / 3 : ℝ) < δ :=
        (div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1) hexp1_lt3).trans h2e
      have hsqrt_gt : (0.8 : ℝ) < Real.sqrt L :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.8)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      linarith
  · -- Case `T = 2`: `L ≥ 2`, so every window event is empty.
    have h8 := log_two_pow_lt_two_mul_sq (T := 2) (k := 3) hδ0 (by norm_num; linarith)
    exact small_T_empty_of_log_ge hδ0 (by push_cast at h8 ⊢; linarith)
  · -- Case `T = 3`: either `L ≥ 3` (empty) or only the full window `[0, 2]` contributes.
    have h16 := log_two_pow_lt_two_mul_sq (T := 3) (k := 4) hδ0 (by norm_num; nlinarith)
    by_cases hL3 : ((3 : ℕ) : ℝ) ≤ Real.log (2 * ((3 : ℕ) : ℝ) ^ 2 / δ)
    · exact small_T_empty_of_log_ge hδ0 hL3
    · exact small_T_single_window (by omega) hδ0 hD hindep
        (by push_cast at h16 ⊢; linarith) (not_le.mp hL3)
        (by push_cast at h16 ⊢; linarith) (by norm_num) (by norm_num)
  · -- Case `T = 4`: either `L ≥ 4` (empty) or only the full window `[0, 3]` contributes.
    have h32 := log_two_pow_lt_two_mul_sq (T := 4) (k := 5) hδ0 (by norm_num; nlinarith)
    by_cases hL4 : ((4 : ℕ) : ℝ) ≤ Real.log (2 * ((4 : ℕ) : ℝ) ^ 2 / δ)
    · exact small_T_empty_of_log_ge hδ0 hL4
    · exact small_T_single_window (by omega) hδ0 hD hindep
        (by push_cast at h32 ⊢; linarith) (not_le.mp hL4)
        (by push_cast at h32 ⊢; linarith) (by norm_num) (by norm_num)
  · -- Case `T = 5`: either `L ≥ 5`, `4 ≤ L < 5`, or only `[0, 3]`, `[1, 4]`, `[0, 4]` remain.
    have h32 := log_two_pow_lt_two_mul_sq (T := 5) (k := 5) hδ0 (by norm_num; nlinarith)
    by_cases hL5 : ((5 : ℕ) : ℝ) ≤ Real.log (2 * ((5 : ℕ) : ℝ) ^ 2 / δ)
    · exact small_T_empty_of_log_ge hδ0 hL5
    · by_cases hL4 : (4 : ℝ) ≤ Real.log (2 * ((5 : ℕ) : ℝ) ^ 2 / δ)
      · exact small_T_single_window (by omega) hδ0 hD hindep
          (by push_cast at h32 ⊢; linarith) (not_le.mp hL5)
          (by push_cast at h32 ⊢; linarith) (by norm_num) (by norm_num)
      · push Not at hL4
        push_cast at h32
        have hcov : {ω | ∃ s t, s ≤ t ∧ t < 5 ∧ ω ∈ winBad μ 5 δ D s t} ⊆
            winBad μ 5 δ D 0 3 ∪ winBad μ 5 δ D 1 4 ∪ winBad μ 5 δ D 0 4 := by
          rintro ω ⟨s, t, hst, ht, hω⟩
          by_cases h45 : (s = 0 ∧ t = 3) ∨ (s = 1 ∧ t = 4) ∨ (s = 0 ∧ t = 4)
          · rcases h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Set.mem_union_left _ (Set.mem_union_left _ hω)
            · exact Set.mem_union_left _ (Set.mem_union_right _ hω)
            · exact Set.mem_union_right _ hω
          · exact absurd hω (notMem_winBad_of_le_log ((show ((t - s + 1 : ℕ) : ℝ) ≤ 3 by
              exact_mod_cast (by omega : t - s + 1 ≤ 3)).trans (by linarith)) ω)
        have htail : ∀ s t, s ≤ t → t < 5 → ∀ c : ℝ, 0 < c → 0.1 ≤ c →
            c ^ 2 * ((t - s + 1 : ℕ) : ℝ) ≤ Real.log (2 * (5 : ℝ) ^ 2 / δ) →
            (5 : ℝ) ≤ 2 * ((t - s + 1 : ℕ) : ℝ) * (c - 0.1) ^ 2 →
            μ.real (winBad μ 5 δ D s t) ≤ 18 * Real.exp (-5) :=
          fun _ _ hst ht _ hc0 hc1 h1 h2 ↦ winBad_tail_small_T hst ht hD hindep hc0 hc1 h1 h2
        have h03 := htail 0 3 (by omega) (by omega) 0.9 (by norm_num) (by norm_num)
          (by norm_num; linarith) (by norm_num)
        have h14 := htail 1 4 (by omega) (by omega) 0.9 (by norm_num) (by norm_num)
          (by norm_num; linarith) (by norm_num)
        have h04 := htail 0 4 (by omega) (by omega) 0.82 (by norm_num) (by norm_num)
          (by norm_num; linarith) (by norm_num)
        have h54 : 54 * Real.exp (-5) ≤ 2 * (5 : ℝ) ^ 2 * Real.exp (-((4 : ℕ) : ℝ)) := by
          have h1 : Real.exp (-5 : ℝ) = Real.exp (-4) * (Real.exp 1)⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 :=
            (inv_eq_one_div (Real.exp 1)).symm ▸ one_div_le_one_div_of_le (by norm_num) hexp1.le
          norm_num at h1 ⊢; nlinarith [Real.exp_pos (-4 : ℝ), h1]
        have hunion : μ.real (winBad μ 5 δ D 0 3 ∪ winBad μ 5 δ D 1 4 ∪ winBad μ 5 δ D 0 4) ≤
            54 * Real.exp (-5) := calc
          μ.real (winBad μ 5 δ D 0 3 ∪ winBad μ 5 δ D 1 4 ∪ winBad μ 5 δ D 0 4)
            ≤ μ.real (winBad μ 5 δ D 0 3 ∪ winBad μ 5 δ D 1 4) + μ.real (winBad μ 5 δ D 0 4) :=
              measureReal_union_le _ _
          _ ≤ μ.real (winBad μ 5 δ D 0 3) + μ.real (winBad μ 5 δ D 1 4) +
                μ.real (winBad μ 5 δ D 0 4) := add_le_add (measureReal_union_le _ _) le_rfl
          _ ≤ 54 * Real.exp (-5) := by linarith
        exact (measureReal_mono hcov).trans
          (hunion.trans (h54.trans (two_mul_sq_mul_exp_neg_lt (T := 5) (k := 4)
            (by norm_num) hδ0 hL4).le))

/-- Window-uniform non-i.i.d. DKW concentration inequality: for any horizon `T ≥ 1`,
`δ ∈ (0, 1)`, and independent measurable real-valued random variables `D 0, ..., D (T - 1)` on
`(Ω, μ)`, the empirical CDF on every contiguous window `[s, t]` concentrates around the average
marginal law with simultaneous failure probability at most `δ`. -/
theorem measureReal_exists_ksSup_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) :
    μ.real {ω | ∃ s t, s ≤ t ∧ t < T ∧
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)) <
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun k : Fin (t - s + 1) ↦ D (s + k.val) ω) : Measure ℝ)
          (avgLaw (fun k : Fin (t - s + 1) ↦ μ.map (D (s + k.val))))} ≤ δ := by
  by_cases hT5 : T ≤ 5
  · exact exists_ksSup_gt_le_small_T hT hT5 hδ0 hδ1 hD hindep
  · push Not at hT5
    let pairs : Finset (Fin T × Fin T) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
    have hcov : {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t} ⊆
        ⋃ p ∈ pairs, winBad μ T δ D p.1.val p.2.val := fun ω ⟨s, t, hst, ht, hω⟩ ↦
      Set.mem_iUnion₂.mpr ⟨(⟨s, by omega⟩, ⟨t, ht⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩,
        hω⟩
    have hterm : ∀ p ∈ pairs, μ.real (winBad μ T δ D p.1.val p.2.val) ≤ δ / (T : ℝ) ^ 2 :=
      fun p hp ↦ winBad_tail_ge_six (by omega) hδ0 hδ1 hD hindep
        (Finset.mem_filter.mp hp).2 p.2.isLt
    have hcard : (pairs.card : ℝ) ≤ (T : ℝ) ^ 2 := by
      have hle := Finset.card_le_card
        (Finset.filter_subset (fun p : Fin T × Fin T ↦ p.1 ≤ p.2) Finset.univ)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hle; exact_mod_cast hle
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    calc μ.real {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t}
        ≤ μ.real (⋃ p ∈ pairs, winBad μ T δ D p.1.val p.2.val) :=
          measureReal_mono hcov (measure_ne_top μ _)
      _ ≤ ∑ p ∈ pairs, μ.real (winBad μ T δ D p.1.val p.2.val) :=
          measureReal_biUnion_finset_le pairs (fun p ↦ winBad μ T δ D p.1.val p.2.val)
      _ ≤ ∑ _ ∈ pairs, (δ / (T : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (pairs.card : ℝ) * (δ / (T : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) ^ 2 * (δ / (T : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hδ0.le (sq_nonneg _))
      _ = δ := mul_div_cancel₀ δ (pow_ne_zero 2 hT_pos.ne')

/-- Complement good-event formulation of `ProbabilityTheory.measureReal_exists_ksSup_gt_le`. -/
theorem measureReal_forall_ksSup_le_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) :
    1 - δ ≤ μ.real {ω | ∀ s t, s ≤ t → t < T →
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun k : Fin (t - s + 1) ↦ D (s + k.val) ω) : Measure ℝ)
        (avgLaw (fun k : Fin (t - s + 1) ↦ μ.map (D (s + k.val)))) ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ))} := by
  let G : Set Ω := {ω | ∀ s t, s ≤ t → t < T → ω ∉ winBad μ T δ D s t}
  have hG_eq : G = ⋂ p ∈ Finset.univ.filter (fun p : Fin T × Fin T ↦ p.1 ≤ p.2),
      (winBad μ T δ D p.1.val p.2.val)ᶜ := by
    ext ω; simp only [G, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_compl_iff]
    exact ⟨fun h p hp ↦ h p.1.val p.2.val hp p.2.isLt,
      fun h s t hst ht ↦ h (⟨s, by omega⟩, ⟨t, ht⟩) hst⟩
  have hG_meas : MeasurableSet G := by
    rw [hG_eq]; exact MeasurableSet.biInter (Finset.countable_toSet _) fun p _ ↦
      (measurableSet_lt measurable_const (measurable_kolmogorovSmirnovDist_emp_avgLaw
        (X := fun k : Fin (p.2.val - p.1.val + 1) ↦ D (p.1.val + k.val))
        (fun k ↦ hD (p.1.val + k.val) (by omega)) _)).compl
  have hcompl : Gᶜ = {ω | ∃ s t, s ≤ t ∧ t < T ∧ ω ∈ winBad μ T δ D s t} := by
    ext ω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, exists_prop]
  have hbad : μ.real Gᶜ ≤ δ := hcompl ▸ measureReal_exists_ksSup_gt_le hT hδ0 hδ1 hD hindep
  rw [probReal_compl_eq_one_sub hG_meas] at hbad
  exact (by linarith : 1 - δ ≤ μ.real G).trans_eq
    (congrArg μ.real (Set.ext fun ω ↦ by
      simp only [G, winBad, Set.mem_ofPred_eq, not_lt]))

end WindowUniformDKW

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isProbabilityMeasure_twoPoint (a b : ℝ) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩

/-- Active non-i.i.d. witness: independent heterogeneous two-point laws
`½ δ_i + ½ δ_{i+1}` (`0 ≤ i < 6`, `μ.map (D 0) ≠ μ.map (D 1)`) satisfy
`measureReal_exists_ksSup_gt_le` at `δ = 1 / 2`. -/
theorem exists_nontrivial_nonIID_dkw_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (D : ℕ → Ω → ℝ),
      (∀ t < 6, Measurable (D t)) ∧
      iIndepFun (fun i : Fin 6 ↦ D i.val) μ ∧
      μ.map (D 0) ≠ μ.map (D 1) ∧
      (μ.real {ω | ∃ s t, s ≤ t ∧ t < 6 ∧
        Real.sqrt (Real.log (2 * (6 : ℝ) ^ 2 / (1 / 2)) / ((t - s + 1 : ℕ) : ℝ)) <
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype
              (fun k : Fin (t - s + 1) ↦ D (s + k.val) ω) : Measure ℝ)
            (avgLaw (fun k : Fin (t - s + 1) ↦ μ.map (D (s + k.val))))} ≤ 1 / 2) := by
  let P : Fin 6 → Measure ℝ := fun i ↦
    (1 / 2 : ℝ≥0∞) • Measure.dirac (i : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac ((i : ℝ) + 1)
  have hP_prob : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ isProbabilityMeasure_twoPoint _ _
  let μ : Measure (Fin 6 → ℝ) := Measure.pi P
  let D : ℕ → (Fin 6 → ℝ) → ℝ := fun t ω ↦ if h : t < 6 then ω ⟨t, h⟩ else 0
  have hD : ∀ t < 6, Measurable (D t) := fun t ht ↦ by
    have heq : D t = fun ω ↦ ω ⟨t, ht⟩ := funext fun ω ↦ by
      dsimp only [D]; exact dite_eq_left ht
    rw [heq]; exact measurable_pi_apply (⟨t, ht⟩ : Fin 6)
  have hind : iIndepFun (fun i : Fin 6 ↦ D i.val) μ := by
    rw [show (fun i : Fin 6 ↦ D i.val) = fun i ω ↦ ω i from funext fun i ↦ funext fun ω ↦ by
      dsimp only [D]; exact dite_eq_left i.isLt]
    exact iIndepFun_pi (μ := P) (fun _ ↦ aemeasurable_id)
  have hmap : ∀ i : Fin 6, μ.map (D i.val) = P i := fun i ↦ by
    rw [show D i.val = fun ω ↦ ω i from funext fun ω ↦ by dsimp only [D]; exact dite_eq_left i.isLt]
    exact (measurePreserving_eval P i).map_eq
  have hne : μ.map (D 0) ≠ μ.map (D 1) := by
    rw [hmap ⟨0, by omega⟩, hmap ⟨1, by omega⟩]; intro heq
    have h0 := congrArg (fun ν : Measure ℝ ↦ ν {0}) heq
    dsimp only [P] at h0
    rw [add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton 0),
      Measure.dirac_apply' _ (MeasurableSet.singleton 0),
      Measure.dirac_apply' _ (MeasurableSet.singleton 0),
      Measure.dirac_apply' _ (MeasurableSet.singleton 0)] at h0
    simp only [CharP.cast_eq_zero, Nat.cast_one, smul_eq_mul] at h0
    have h00 : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
    have h01 : (0 : ℝ) + 1 ∉ ({0} : Set ℝ) := by norm_num
    have h10 : (1 : ℝ) ∉ ({0} : Set ℝ) := by norm_num
    have h11 : (1 : ℝ) + 1 ∉ ({0} : Set ℝ) := by norm_num
    rw [Set.indicator_of_mem h00, Set.indicator_of_notMem h01,
      Set.indicator_of_notMem h10, Set.indicator_of_notMem h11] at h0
    norm_num at h0
  exact ⟨Fin 6 → ℝ, inferInstance, μ, inferInstance, D, hD, hind, hne,
    measureReal_exists_ksSup_gt_le (by omega) (by norm_num) (by norm_num) hD hind⟩

/-- Sharpness witness for the independence hypothesis in `measureReal_exists_ksSup_gt_le`:
for perfectly correlated fair Bernoulli observations `D t ω = ω` across `T = 100` steps at
`δ = 1 / 2`, the bad-event probability equals `1 > 1 / 2`. -/
theorem exists_not_iIndepFun_ksSup_gt_fail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (D : ℕ → Ω → ℝ),
      (∀ t < 100, Measurable (D t)) ∧
      (1 / 2 : ℝ) < μ.real {ω | ∃ s t, s ≤ t ∧ t < 100 ∧
        Real.sqrt (Real.log (2 * (100 : ℝ) ^ 2 / (1 / 2)) / ((t - s + 1 : ℕ) : ℝ)) <
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype
              (fun k : Fin (t - s + 1) ↦ D (s + k.val) ω) : Measure ℝ)
            (avgLaw (fun k : Fin (t - s + 1) ↦ μ.map (D (s + k.val))))} := by
  let μ0 : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ0 := isProbabilityMeasure_twoPoint 0 1
  let D : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  have hD : ∀ t < 100, Measurable (D t) := fun _ _ ↦ measurable_id
  have hm0 : cdf μ0 0 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    norm_num [ENNReal.toReal_add]
  have hks_ge : ∀ b ∈ ({0, 1} : Set ℝ), 1 / 2 ≤ kolmogorovSmirnovDist (Measure.dirac b) μ0 := by
    intro b hb; have h0 := abs_cdf_sub_le_kolmogorovSmirnovDist (Measure.dirac b) μ0 0
    have hdir : ∀ x : ℝ, cdf (Measure.dirac x) 0 = if x ≤ 0 then 1 else 0 := fun x ↦ by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      split_ifs with hx <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_Iic,
        hx, not_false_eq_true, Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_zero]
    rcases by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hb with rfl | rfl <;>
      rw [hdir, hm0] at h0 <;> norm_num at h0 <;> exact h0
  have hsqrt_lt : Real.sqrt (Real.log (2 * (100 : ℝ) ^ 2 / (1 / 2)) / ((99 - 0 + 1 : ℕ) : ℝ)) <
      1 / 2 := by
    have hpow : (40000 : ℝ) < Real.exp 25 := by
      have h := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (one_ne_zero)] :
        (2 : ℝ) < Real.exp 1) (by norm_num) (by norm_num : 25 ≠ 0)
      rw [← Real.exp_natCast_mul, mul_one,
        Nat.cast_ofNat] at h; linarith [show (40000 : ℝ) < 2 ^ 25 by
        norm_num]
    have hlog_lt := Real.log_exp 25 ▸ Real.log_lt_log (by norm_num) hpow
    rw [show 2 * (100 : ℝ) ^ 2 / (1 / 2) = 40000 by norm_num,
      show ((99 - 0 + 1 : ℕ) : ℝ) = 100 by norm_num,
      show (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
      ((div_lt_iff₀ (by norm_num)).mpr (by linarith))
  have h01_sub : ({0, 1} : Set ℝ) ⊆
      {ω | ∃ s t, s ≤ t ∧ t < 100 ∧ ω ∈ winBad μ0 100 (1 / 2) D s t} :=
    fun ω hω ↦ ⟨0, 99, by omega, by omega, by
      have hemp : (TauCeti.Probability.empiricalMeasureOfFintype
          (fun k : Fin (99 - 0 + 1) ↦ D (0 + k.val) ω) : Measure ℝ) = Measure.dirac ω :=
        (avgLaw_dirac _).symm.trans (avgLaw_const (Measure.dirac ω))
      have havg : avgLaw (fun k : Fin (99 - 0 + 1) ↦ μ0.map (D (0 + k.val))) = μ0 :=
        (congrArg avgLaw (funext fun _ ↦ Measure.map_id)).trans (avgLaw_const μ0)
      dsimp only [winBad, Set.mem_ofPred_eq]; rw [hemp, havg]
      exact hsqrt_lt.trans_le (hks_ge ω hω)⟩
  have h01_real : μ0.real ({0, 1} : Set ℝ) = 1 := by
    have hc : μ0 ({0, 1} : Set ℝ)ᶜ = 0 := by
      rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (by measurability),
        Measure.dirac_apply' _ (by measurability)]
      have h0 : (0 : ℝ) ∉ ({0, 1} : Set ℝ)ᶜ := by simp only [Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_or, not_true_eq_false, not_false_eq_true]
      have h1 : (1 : ℝ) ∉ ({0, 1} : Set ℝ)ᶜ := by simp only [Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, or_true, not_true_eq_false, not_false_eq_true]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]; simp only [smul_eq_mul,
        mul_zero, add_zero]
    have hsub := probReal_compl_eq_one_sub (μ := μ0)
      (by measurability : MeasurableSet ({0, 1} : Set ℝ))
    rw [measureReal_def, hc] at hsub; simp only [ENNReal.toReal_zero] at hsub; linarith
  refine ⟨ℝ, inferInstance, μ0, hprob, D, hD, ?_⟩
  have hle := measureReal_mono (μ := μ0) h01_sub; rw [h01_real] at hle
  exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le hle

end Witnesses

end ProbabilityTheory
