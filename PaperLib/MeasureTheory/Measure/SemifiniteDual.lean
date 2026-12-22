/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.Semifinite
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Semifinite Essential-Supremum and $L^p$–$L^{p'}$ Dual Realization

Extremal dual witness realization on measurable subsets of arbitrary and semifinite measure spaces
across the full exponent range `1 ≤ p ≤ ∞`, together with pointwise gluing of measurable functions
supported on pairwise disjoint measurable sets.

## Main definitions

* `MeasureTheory.gluePartition`: pointwise gluing `∑' k : ℕ, g k x` of a countable family
  of functions supported on pairwise disjoint sets.

## Main results

* `MeasureTheory.IsSemifinite.exists_measurableSet_subset_lt_eLpNorm_top`: for a semifinite
  measure `μ` and `t < ‖m‖_{L^∞(S, μ)}`, existence of a measurable subset `E ⊆ S` with
  `0 < μ E < ∞` on which `t < ‖m x‖ₑ` everywhere.
* `MeasureTheory.exists_dual_witness_on_measurableSet`: for `1 ≤ p ≤ ∞` (with `μ` semifinite
  when `p = 1`) and `r ≤ ‖m‖_{L^{p'}(S, μ)} < ∞` (strict when `p = 1` and the norm is
  positive), existence of a measurable function `φ` supported on `S` with `‖φ‖_{L^p(S, μ)} ≤ 1`
  and `∫ x in S, m x * φ x ∂μ = r`.
* `MeasureTheory.exists_dual_witness_gt_on_measurableSet`: when `μ` is semifinite and
  `‖m‖_{L^{p'}(S, μ)} = ∞`, realization of arbitrarily large integrals `∫ x in S, m x * φ x ∂μ = r`
  with `‖φ‖_{L^p(S, μ)} ≤ 1`.
* `MeasureTheory.gluePartition_def`, `MeasureTheory.gluePartition_eq_on`,
  `MeasureTheory.measurable_gluePartition`: defining formula, evaluation, and measurability of
  `gluePartition` on pairwise disjoint measurable families.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications* (1999), John Wiley &
  Sons, Ch. 6, ISBN 0-471-31716-0, Zbl 0924.28001.
* [D. H. Fremlin, *Measure Theory, Vol. 2: Broad Foundations*][fremlin_vol2] (2010), Torres
  Fremlin, Colchester, Ch. 24, ISBN 0-9538129-2-8.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 4, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill, Ch. 6,
  ISBN 0-07-100276-6.
* Ludovick Bouthat, Pierre-Olivier Parisé, *Weighted Hardy Inequalities for Nested Averages*,
  arXiv:2606.24044 (2026) (source licensed under CC BY 4.0).

## Tags

semifinite measure, essential supremum, Lp duality, dual witness, measurable partition
-/

public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal NNReal Topology

private noncomputable def unitPhase {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 𝕜 :=
  if z = 0 then 0 else starRingEnd 𝕜 z / (‖z‖ : 𝕜)

private lemma measurable_unitPhase {𝕜 : Type*} [RCLike 𝕜] :
    Measurable (unitPhase (𝕜 := 𝕜)) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (RCLike.continuous_conj.measurable.div
      (RCLike.continuous_ofReal.comp continuous_norm).measurable)

private lemma mul_unitPhase {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * unitPhase z = ((‖z‖ : ℝ) : 𝕜) := by
  by_cases hz : z = 0
  · simp [unitPhase, hz]
  · simp only [unitPhase, hz, ↓reduceIte]
    have hnorm : (‖z‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [mul_div_assoc', RCLike.mul_conj, sq, mul_div_cancel_right₀ _ hnorm]

private lemma norm_unitPhase_le {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : ‖unitPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [unitPhase, hz]
  · simp [unitPhase, hz]

/-- **Semifinite essential-supremum witness**: if `μ` is semifinite and `t < ‖m‖_{L^∞(S, μ)}`,
there exists a measurable subset `E ⊆ S` with `0 < μ E < ∞` on which `t < ‖m x‖ₑ` everywhere. -/
theorem IsSemifinite.exists_measurableSet_subset_lt_eLpNorm_top
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsSemifinite μ] {S : Set X} (hS : MeasurableSet S) {m : X → E}
    (hm : AEStronglyMeasurable m (μ.restrict S)) {t : ℝ≥0∞}
    (ht : t < eLpNorm m ∞ (μ.restrict S)) :
    ∃ E₀ : Set X, MeasurableSet E₀ ∧ E₀ ⊆ S ∧ 0 < μ E₀ ∧ μ E₀ < ∞ ∧
      ∀ x ∈ E₀, t < ‖m x‖ₑ := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
  let m' := hm.mk m
  have hm'_meas : Measurable fun x ↦ ‖m' x‖ₑ :=
    hm.stronglyMeasurable_mk.eNorm
  let A : Set X := (S \ N) ∩ {x | t < ‖m' x‖ₑ}
  have hA_meas : MeasurableSet A :=
    (hS.diff hNm).inter (measurableSet_lt measurable_const hm'_meas)
  have hAS : A ⊆ S := inter_subset_left.trans sdiff_subset
  have hA_pos : 0 < μ A := by
    refine pos_iff_ne_zero.mpr fun hA0 ↦ ht.not_ge ?_
    rw [eLpNorm_congr_ae hm.ae_eq_mk,
      eLpNorm_exponent_top hm.stronglyMeasurable_mk.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    rw [ae_restrict_iff' hS, ae_iff]
    have hN0' : μ (N ∩ S) = 0 := by rwa [← Measure.restrict_apply' hS]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hN0' hA0)
    simp only [mem_ofPred_eq, not_imp, not_le] at hx
    by_cases hxN : x ∈ N
    · exact Or.inl ⟨hxN, hx.1⟩
    · exact Or.inr ⟨⟨hx.1, hxN⟩, hx.2⟩
  obtain ⟨E₀, hE₀m, hE₀A, hE₀_pos, hE₀_top⟩ := IsSemifinite.exists_pos_lt_top hA_meas hA_pos
  refine ⟨E₀, hE₀m, hE₀A.trans hAS, hE₀_pos, hE₀_top, fun x hx ↦ ?_⟩
  obtain ⟨⟨_, hxN⟩, _⟩ := hE₀A hx
  have hmx : m x = m' x := not_ne_iff.mp fun hne ↦ hxN (hsub hne)
  rwa [hmx]

private theorem exists_dual_witness_one_on_measurableSet
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X} [IsSemifinite μ]
    {S : Set X} (hS : MeasurableSet S) {m : X → 𝕜}
    (hm : AEStronglyMeasurable m (μ.restrict S)) {r : ℝ≥0} (hr0 : r ≠ 0)
    (hr_lt : (r : ℝ≥0∞) < eLpNorm m ∞ (μ.restrict S)) :
    ∃ φ : X → 𝕜, Measurable φ ∧ (∀ x ∉ S, φ x = 0) ∧
      eLpNorm φ 1 (μ.restrict S) ≤ 1 ∧
      IntegrableOn (fun x ↦ m x * φ x) S μ ∧
      ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hre_pos : (0 : ℝ≥0∞) < r := by exact_mod_cast hr_pos
  let m' := hm.mk m
  have hm'_meas : Measurable m' := hm.stronglyMeasurable_mk.measurable
  obtain ⟨E, hEm, hES, hE0, hEtop, hmE⟩ :=
    IsSemifinite.exists_measurableSet_subset_lt_eLpNorm_top hS hm hr_lt
  set cE : ℝ := (μ E).toReal
  have hcE_pos : 0 < cE := ENNReal.toReal_pos hE0.ne' hEtop.ne
  have hcE_ofReal : ENNReal.ofReal cE = μ E := ENNReal.ofReal_toReal hEtop.ne
  let φ : X → 𝕜 :=
    E.indicator fun x ↦ (((r : ℝ) / (cE * ‖m' x‖) : ℝ) : 𝕜) * unitPhase (m' x)
  have hφ_meas : Measurable φ :=
    ((RCLike.continuous_ofReal.measurable.comp
      (measurable_const.div (measurable_const.mul hm'_meas.norm))).mul
      (measurable_unitPhase.comp hm'_meas)).indicator hEm
  have hφ_supp : ∀ x ∉ S, φ x = 0 := fun x hx ↦ indicator_of_notMem (fun h ↦ hx (hES h)) _
  have hae_E : ∀ᵐ x ∂μ, x ∈ E → (r : ℝ≥0∞) < ‖m' x‖ₑ ∧ m x = m' x := by
    rw [← ae_restrict_iff' hEm]
    have hae1 : m =ᵐ[μ.restrict E] m' :=
      ae_restrict_of_ae_restrict_of_subset hES hm.ae_eq_mk
    filter_upwards [hae1, ae_restrict_mem hEm] with x hmx hxE
    exact ⟨by rw [← hmx]; exact hmE x hxE, hmx⟩
  have hφ_norm : eLpNorm φ 1 (μ.restrict S) ≤ 1 := by
    have hsub : ∀ᵐ x ∂μ.restrict S, ‖φ x‖ₑ ≤ E.indicator (fun _ ↦ (μ E)⁻¹) x := by
      rw [ae_restrict_iff' hS]
      filter_upwards [hae_E] with x hxE _
      by_cases hmem : x ∈ E
      · have hmr : (r : ℝ) < ‖m' x‖ := by
          have h1 := (hxE hmem).1
          by_contra! hle
          exact h1.not_ge (by simpa [← eNorm_norm] using ENNReal.ofReal_le_ofReal hle)
        have hm'_pos : 0 < ‖m' x‖ := hr_pos.trans hmr
        have hle_real : (r : ℝ) / (cE * ‖m' x‖) * ‖unitPhase (m' x)‖ ≤ cE⁻¹ := by
          calc (r : ℝ) / (cE * ‖m' x‖) * ‖unitPhase (m' x)‖
              ≤ (r : ℝ) / (cE * ‖m' x‖) * 1 :=
                mul_le_mul_of_nonneg_left (norm_unitPhase_le _)
                  (div_nonneg hr_pos.le (mul_nonneg hcE_pos.le (norm_nonneg _)))
            _ ≤ ‖m' x‖ / (cE * ‖m' x‖) := by
                rw [mul_one]
                exact div_le_div_of_nonneg_right hmr.le (mul_nonneg hcE_pos.le (norm_nonneg _))
            _ = ‖m' x‖ / (‖m' x‖ * cE) := by ring
            _ = cE⁻¹ := div_mul_cancel_left₀ hm'_pos.ne' cE
        simp only [φ, indicator_of_mem hmem]
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
          ← hcE_ofReal, ← ENNReal.ofReal_inv_of_pos hcE_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖(((r : ℝ) / (cE * ‖m' x‖) : ℝ) : 𝕜) * unitPhase (m' x)‖
            = ((r : ℝ) / (cE * ‖m' x‖)) * ‖unitPhase (m' x)‖ := by
                rw [norm_mul, RCLike.norm_ofReal,
                  abs_of_nonneg (div_nonneg hr_pos.le (mul_nonneg hcE_pos.le (norm_nonneg _)))]
          _ ≤ cE⁻¹ := hle_real
      · simp [φ, indicator_of_notMem hmem]
    rw [eLpNorm_one_eq_lintegral_eNorm hφ_meas.aestronglyMeasurable]
    refine (lintegral_mono_ae hsub).trans_eq ?_
    rw [lintegral_indicator hEm, Measure.restrict_restrict hEm, inter_eq_left.mpr hES,
      setLIntegral_const, ENNReal.inv_mul_cancel hE0.ne' hEtop.ne]
  have hprod_ae : (fun x ↦ m x * φ x) =ᵐ[μ.restrict S]
      E.indicator (fun _ ↦ (((r : ℝ) / cE : ℝ) : 𝕜)) := by
    rw [EventuallyEq, ae_restrict_iff' hS]
    filter_upwards [hae_E] with x hx _
    by_cases hmem : x ∈ E
    · obtain ⟨hmr_e, hmx⟩ := hx hmem
      have hm'_pos : 0 < ‖m' x‖ :=
        norm_pos_iff.mpr (eNorm_ne_zero.mp (hre_pos.trans hmr_e).ne')
      simp only [φ, indicator_of_mem hmem, hmx]
      calc m' x * ((((r : ℝ) / (cE * ‖m' x‖) : ℝ) : 𝕜) * unitPhase (m' x))
          = (m' x * unitPhase (m' x)) * (((r : ℝ) / (cE * ‖m' x‖) : ℝ) : 𝕜) := by ring
        _ = ((‖m' x‖ : ℝ) : 𝕜) * (((r : ℝ) / (cE * ‖m' x‖) : ℝ) : 𝕜) := by
            rw [mul_unitPhase]
        _ = ((‖m' x‖ * ((r : ℝ) / (cE * ‖m' x‖)) : ℝ) : 𝕜) := by
            rw [← RCLike.ofReal_mul]
        _ = (((r : ℝ) / cE : ℝ) : 𝕜) := by
            congr 1
            calc ‖m' x‖ * ((r : ℝ) / (cE * ‖m' x‖))
                = (‖m' x‖ * (r : ℝ)) / (‖m' x‖ * cE) := by ring
              _ = (r : ℝ) / cE := mul_div_mul_left _ _ hm'_pos.ne'
    · simp [φ, indicator_of_notMem hmem]
  have hint : IntegrableOn (fun x ↦ m x * φ x) S μ := by
    rw [IntegrableOn, integrable_congr hprod_ae, integrable_indicator_iff hEm,
      IntegrableOn, Measure.restrict_restrict hEm, inter_eq_left.mpr hES]
    exact integrableOn_const hEtop.ne eNorm_ne_top
  have hint_eq : ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
    rw [integral_congr_ae hprod_ae, integral_indicator hEm, Measure.restrict_restrict hEm,
      inter_eq_left.mpr hES, setIntegral_const, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul]
    rw [show μ.real E = cE from rfl, mul_div_cancel₀ _ hcE_pos.ne']
  exact ⟨φ, hφ_meas, hφ_supp, hφ_norm, hint, hint_eq⟩

private theorem exists_dual_witness_top_on_measurableSet
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {m : X → 𝕜} (hm : AEStronglyMeasurable m (μ.restrict S))
    (hw_lt : eLpNorm m 1 (μ.restrict S) < ∞) {r : ℝ≥0} (hr0 : r ≠ 0)
    (hr : (r : ℝ≥0∞) ≤ eLpNorm m 1 (μ.restrict S)) :
    ∃ φ : X → 𝕜, Measurable φ ∧ (∀ x ∉ S, φ x = 0) ∧
      eLpNorm φ ∞ (μ.restrict S) ≤ 1 ∧
      IntegrableOn (fun x ↦ m x * φ x) S μ ∧
      ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hre_pos : (0 : ℝ≥0∞) < r := by exact_mod_cast hr_pos
  let m' := hm.mk m
  have hm'_meas : Measurable m' := hm.stronglyMeasurable_mk.measurable
  set w : ℝ≥0∞ := eLpNorm m 1 (μ.restrict S)
  have hw0_e : 0 < w := hre_pos.trans_le hr
  set w_real : ℝ := w.toReal
  have hw0 : 0 < w_real := ENNReal.toReal_pos hw0_e.ne' hw_lt.ne
  have hw_ofReal : ENNReal.ofReal w_real = w := ENNReal.ofReal_toReal hw_lt.ne
  have hr_le_w : (r : ℝ) ≤ w_real := by
    have : ENNReal.ofReal (r : ℝ) ≤ ENNReal.ofReal w_real := by simpa [hw_ofReal] using hr
    exact (ENNReal.ofReal_le_ofReal_iff hw0.le).mp this
  set c : ℝ := (r : ℝ) / w_real
  have hc_pos : 0 < c := div_pos hr_pos hw0
  have hc_le : c ≤ 1 := (div_le_one hw0).mpr hr_le_w
  let φ : X → 𝕜 := S.indicator fun x ↦ (c : 𝕜) * unitPhase (m' x)
  have hφ_meas : Measurable φ :=
    (measurable_const.mul (measurable_unitPhase.comp hm'_meas)).indicator hS
  have hφ_supp : ∀ x ∉ S, φ x = 0 := fun x hx ↦ indicator_of_notMem hx _
  have hφ_norm : eLpNorm φ ∞ (μ.restrict S) ≤ 1 := by
    rw [eLpNorm_exponent_top hφ_meas.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp only [φ, indicator_of_mem hx]
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hc_pos]
      exact (mul_le_of_le_one_right hc_pos.le (norm_unitPhase_le _)).trans hc_le
    · simp [φ, indicator_of_notMem hx]
  have hprod_ae : (fun x ↦ m x * φ x) =ᵐ[μ.restrict S]
      fun x ↦ ((c * ‖m' x‖ : ℝ) : 𝕜) := by
    filter_upwards [hm.ae_eq_mk, ae_restrict_mem hS] with x hmx hxS
    simp only [φ, indicator_of_mem hxS, hmx]
    calc m' x * ((c : 𝕜) * unitPhase (m' x))
        = (m' x * unitPhase (m' x)) * (c : 𝕜) := by ring
      _ = ((‖m' x‖ : ℝ) : 𝕜) * (c : 𝕜) := by rw [mul_unitPhase]
      _ = ((c * ‖m' x‖ : ℝ) : 𝕜) := by rw [← RCLike.ofReal_mul, mul_comm]
  have hm'_int : IntegrableOn (fun x ↦ ‖m' x‖) S μ := by
    refine ⟨hm'_meas.norm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ a in S, ‖‖m' a‖‖ₑ ∂μ
        = ∫⁻ a in S, ‖m' a‖ₑ ∂μ := by simp_rw [eNorm_norm]
      _ = eLpNorm m 1 (μ.restrict S) := by
          rw [← eLpNorm_one_eq_lintegral_eNorm hm'_meas.aestronglyMeasurable,
            ← eLpNorm_congr_ae hm.ae_eq_mk]
      _ < ∞ := hw_lt
  have hint : IntegrableOn (fun x ↦ m x * φ x) S μ := by
    rw [IntegrableOn, integrable_congr hprod_ae]
    exact (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integrable_comp (hm'_int.const_mul c)
  have hint_eq : ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
    rw [integral_congr_ae hprod_ae]
    change ∫ x in S, (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) (c * ‖m' x‖) ∂μ = ((r : ℝ) : 𝕜)
    rw [ContinuousLinearMap.integral_comp_comm (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜)
        (hm'_int.const_mul c),
      integral_const_mul]
    have hint_w : ∫ x in S, ‖m' x‖ ∂μ = w_real := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
        hm'_meas.norm.aestronglyMeasurable]
      have hlin : ∫⁻ a in S, ENNReal.ofReal ‖m' a‖ ∂μ = w := by
        simp_rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
        rw [← eLpNorm_one_eq_lintegral_eNorm hm'_meas.aestronglyMeasurable,
          ← eLpNorm_congr_ae hm.ae_eq_mk]
      rw [hlin]
    rw [hint_w, RCLike.ofRealCLM_apply, div_mul_cancel₀ _ hw0.ne']
  exact ⟨φ, hφ_meas, hφ_supp, hφ_norm, hint, hint_eq⟩

private lemma lintegral_dual_density_eq_one
    {X 𝕜 : Type*} [MeasurableSpace X] [NormedAddCommGroup 𝕜] {μ : Measure X} {S : Set X}
    {m' : X → 𝕜} {w : ℝ≥0∞} (hw0_e : 0 < w) (hw_lt : w < ∞)
    {q : ℝ} (hw_int : ∫⁻ x in S, ‖m' x‖ₑ ^ q ∂μ = w ^ q) :
    w ^ (-q) * ∫⁻ x in S, ‖m' x‖ₑ ^ q ∂μ = 1 := by
  rw [hw_int, ← ENNReal.rpow_add _ _ hw0_e.ne' hw_lt.ne, neg_add_cancel, ENNReal.rpow_zero]

private theorem exists_dual_witness_of_one_lt_lt_top
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {m : X → 𝕜} (hm : AEStronglyMeasurable m (μ.restrict S))
    (hw_lt : eLpNorm m (ENNReal.conjExponent p) (μ.restrict S) < ∞) {r : ℝ≥0} (hr0 : r ≠ 0)
    (hr : (r : ℝ≥0∞) ≤ eLpNorm m (ENNReal.conjExponent p) (μ.restrict S)) :
    ∃ φ : X → 𝕜, Measurable φ ∧ (∀ x ∉ S, φ x = 0) ∧
      eLpNorm φ p (μ.restrict S) ≤ 1 ∧
      IntegrableOn (fun x ↦ m x * φ x) S μ ∧
      ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hre_pos : (0 : ℝ≥0∞) < r := by exact_mod_cast hr_pos
  let m' := hm.mk m
  have hm'_meas : Measurable m' := hm.stronglyMeasurable_mk.measurable
  set p' := ENNReal.conjExponent p
  have hc : p.HolderConjugate p' := .conjExponent hp1.le
  have hp'_top : p' ≠ ∞ := fun h ↦
    hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hcr : p.toReal.HolderConjugate p'.toReal := hc.toReal hpr
  have hp'0 : 0 < p'.toReal := hcr.symm.pos
  set w : ℝ≥0∞ := eLpNorm m p' (μ.restrict S)
  have hw0_e : 0 < w := hre_pos.trans_le hr
  set w_real : ℝ := w.toReal
  have hw0 : 0 < w_real := ENNReal.toReal_pos hw0_e.ne' hw_lt.ne
  have hw_ofReal : ENNReal.ofReal w_real = w := ENNReal.ofReal_toReal hw_lt.ne
  have hr_le_w : (r : ℝ) ≤ w_real := by
    have : ENNReal.ofReal (r : ℝ) ≤ ENNReal.ofReal w_real := by simpa [hw_ofReal] using hr
    exact (ENNReal.ofReal_le_ofReal_iff hw0.le).mp this
  set c : ℝ := (r : ℝ) / w_real
  have hc_pos : 0 < c := div_pos hr_pos hw0
  have hc_le : c ≤ 1 := (div_le_one hw0).mpr hr_le_w
  let φ : X → 𝕜 := S.indicator fun x ↦
    ((c * (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1)) : ℝ) : 𝕜) * unitPhase (m' x)
  have hφ_meas : Measurable φ :=
    ((RCLike.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_const.mul (hm'_meas.norm.pow_const _)))).mul
      (measurable_unitPhase.comp hm'_meas)).indicator hS
  have hφ_supp : ∀ x ∉ S, φ x = 0 := fun x hx ↦ indicator_of_notMem hx _
  have hw_int : ∫⁻ x in S, ‖m' x‖ₑ ^ p'.toReal ∂μ = w ^ p'.toReal := by
    have h1 : w = eLpNorm m' p' (μ.restrict S) := eLpNorm_congr_ae hm.ae_eq_mk
    rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal hc.symm.ne_zero hp'_top
      hm.stronglyMeasurable_mk.aestronglyMeasurable,
      one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp'0.ne', ENNReal.rpow_one]
  have hdensity_eq : ∀ x, ENNReal.ofReal (w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal) =
      w ^ (-p'.toReal) * ‖m' x‖ₑ ^ p'.toReal := fun x ↦ by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hw0.le _), ← ENNReal.ofReal_rpow_of_pos hw0,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'0.le, hw_ofReal,
      ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  have hdensity_int : ∫⁻ x in S, w ^ (-p'.toReal) * ‖m' x‖ₑ ^ p'.toReal ∂μ = 1 := by
    rw [lintegral_const_mul'' _ (hm'_meas.eNorm.pow_const _).aemeasurable]
    exact lintegral_dual_density_eq_one hw0_e hw_lt hw_int
  have hφ_norm : eLpNorm φ p (μ.restrict S) ≤ 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hp_top
      hφ_meas.aestronglyMeasurable, one_div, ENNReal.rpow_inv_le_iff hpr0, ENNReal.one_rpow]
    have hpoint : ∀ x ∈ S, ‖φ x‖ₑ ^ p.toReal ≤ w ^ (-p'.toReal) * ‖m' x‖ₑ ^ p'.toReal := by
      intro x hx
      have hnonneg : 0 ≤ w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1) :=
        mul_nonneg (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hnorm_le : ‖φ x‖ ≤ w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1) := by
        simp only [φ, indicator_of_mem hx, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (mul_nonneg hc_pos.le hnonneg)]
        calc c * (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1)) * ‖unitPhase (m' x)‖
            ≤ 1 * (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1)) * 1 := by
              gcongr
              exact norm_unitPhase_le _
          _ = w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1) := by ring
      have hrpow_le : ‖φ x‖ ^ p.toReal ≤ w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal := by
        calc ‖φ x‖ ^ p.toReal
            ≤ (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1)) ^ p.toReal :=
              Real.rpow_le_rpow (norm_nonneg _) hnorm_le hpr0.le
          _ = (w_real ^ (1 - p'.toReal)) ^ p.toReal *
                (‖m' x‖ ^ (p'.toReal - 1)) ^ p.toReal :=
              Real.mul_rpow (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg (norm_nonneg _) _)
          _ = w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal := by
              rw [← Real.rpow_mul hw0.le, ← Real.rpow_mul (norm_nonneg _)]
              congr 2
              · have := hcr.inv_add_inv_eq_one
                field_simp [hpr0.ne', hp'0.ne'] at this ⊢
                linarith
              · have := hcr.inv_add_inv_eq_one
                field_simp [hpr0.ne', hp'0.ne'] at this ⊢
                linarith
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr0.le]
      exact (ENNReal.ofReal_le_ofReal hrpow_le).trans_eq (hdensity_eq x)
    exact (setLIntegral_mono_ae' hS (ae_of_all _ hpoint)).trans_eq hdensity_int
  have hprod_ae : (fun x ↦ m x * φ x) =ᵐ[μ.restrict S]
      fun x ↦ (((r : ℝ) * (w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal) : ℝ) : 𝕜) := by
    filter_upwards [hm.ae_eq_mk, ae_restrict_mem hS] with x hmx hxS
    simp only [φ, indicator_of_mem hxS, hmx]
    calc m' x * (((c * (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1)) : ℝ) : 𝕜) *
            unitPhase (m' x))
        = (m' x * unitPhase (m' x)) *
            ((c * (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1)) : ℝ) : 𝕜) := by ring
      _ = ((‖m' x‖ * (c * (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1))) : ℝ) : 𝕜) := by
          rw [mul_unitPhase, ← RCLike.ofReal_mul]
      _ = (((r : ℝ) * (w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal) : ℝ) : 𝕜) := by
          congr 1
          have hm_pow : ‖m' x‖ * ‖m' x‖ ^ (p'.toReal - 1) = ‖m' x‖ ^ p'.toReal := by
            rcases eq_or_ne ‖m' x‖ 0 with h0 | h0
            · simp [h0, Real.zero_rpow hp'0.ne']
            · nth_rw 1 [← Real.rpow_one ‖m' x‖]
              rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) h0.symm), add_sub_cancel]
          have hw_pow : c * w_real ^ (1 - p'.toReal) = (r : ℝ) * w_real ^ (-p'.toReal) := by
            simp only [c, div_eq_mul_inv]
            rw [mul_assoc, ← Real.rpow_neg_one w_real, ← Real.rpow_add hw0]
            ring_nf
          calc ‖m' x‖ * (c * (w_real ^ (1 - p'.toReal) * ‖m' x‖ ^ (p'.toReal - 1)))
              = (c * w_real ^ (1 - p'.toReal)) * (‖m' x‖ * ‖m' x‖ ^ (p'.toReal - 1)) := by ring
            _ = (r : ℝ) * (w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal) := by
                rw [hm_pow, hw_pow, mul_assoc]
  have hm_mem : MemLp m p' (μ.restrict S) :=
    (memLp_iff_eLpNorm_of_ne_zero hc.symm.ne_zero).mpr hw_lt
  have hφ_mem : MemLp φ p (μ.restrict S) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp1).ne').mpr
      (hφ_norm.trans_lt ENNReal.one_lt_top)
  have hint : IntegrableOn (fun x ↦ m x * φ x) S μ :=
    hm_mem.integrable_mul hφ_mem
  have hint_eq : ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
    have hpow_int : IntegrableOn (fun x ↦ w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal) S μ := by
      refine ⟨(measurable_const.mul (hm'_meas.norm.pow_const _)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ x in S, ‖w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal‖ₑ ∂μ
          = ∫⁻ x in S, w ^ (-p'.toReal) * ‖m' x‖ₑ ^ p'.toReal ∂μ := by
              refine setLIntegral_congr_fun hS fun x _ ↦ ?_
              rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hw0.le _)
                (Real.rpow_nonneg (norm_nonneg _) _)), hdensity_eq x]
        _ = 1 := hdensity_int
        _ < ∞ := ENNReal.one_lt_top
    rw [integral_congr_ae hprod_ae]
    change ∫ x in S, (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜)
      ((r : ℝ) * (w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal)) ∂μ = ((r : ℝ) : 𝕜)
    rw [ContinuousLinearMap.integral_comp_comm (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜)
        (hpow_int.const_mul (r : ℝ)),
      integral_const_mul]
    have hint1 : ∫ x in S, w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal ∂μ = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦
          mul_nonneg (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg (norm_nonneg _) _))
        (measurable_const.mul (hm'_meas.norm.pow_const _)).aestronglyMeasurable]
      have hlin :
          ∫⁻ x in S, ENNReal.ofReal (w_real ^ (-p'.toReal) * ‖m' x‖ ^ p'.toReal) ∂μ = 1 :=
        (setLIntegral_congr_fun hS fun x _ ↦ hdensity_eq x).trans hdensity_int
      simp [hlin]
    rw [hint1, mul_one, RCLike.ofRealCLM_apply]
  exact ⟨φ, hφ_meas, hφ_supp, hφ_norm, hint, hint_eq⟩

/-- **$L^p$–$L^{p'}$ extremal dual realization on measurable sets** for `1 ≤ p ≤ ∞` (requiring
`[IsSemifinite μ]` and strict inequality `r < w` when `p = 1` and `w > 0`). -/
theorem exists_dual_witness_on_measurableSet
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {p : ℝ≥0∞} (hp : 1 ≤ p) (hsemif : p = 1 → IsSemifinite μ)
    {m : X → 𝕜} (hm : AEStronglyMeasurable m (μ.restrict S))
    (hw_fin : p ≠ 1 → eLpNorm m (ENNReal.conjExponent p) (μ.restrict S) < ∞)
    {r : ℝ≥0} (hr : (r : ℝ≥0∞) ≤ eLpNorm m (ENNReal.conjExponent p) (μ.restrict S))
    (hr1 : p = 1 → 0 < eLpNorm m ∞ (μ.restrict S) →
      (r : ℝ≥0∞) < eLpNorm m ∞ (μ.restrict S)) :
    ∃ φ : X → 𝕜, Measurable φ ∧ (∀ x ∉ S, φ x = 0) ∧
      eLpNorm φ p (μ.restrict S) ≤ 1 ∧
      IntegrableOn (fun x ↦ m x * φ x) S μ ∧
      ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, measurable_const, fun _ _ ↦ rfl, by simp, by simp, by simp⟩
  have hre_pos : (0 : ℝ≥0∞) < r := by
    exact_mod_cast NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have : IsSemifinite μ := hsemif rfl
    have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
    rw [hconj] at hr
    exact exists_dual_witness_one_on_measurableSet hS hm hr0
      (hr1 rfl (lt_of_lt_of_le hre_pos hr))
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hconj : ENNReal.conjExponent ∞ = 1 := by simp [ENNReal.conjExponent]
    have hw_lt : eLpNorm m 1 (μ.restrict S) < ∞ := by simpa [hconj] using hw_fin ENNReal.top_ne_one
    rw [hconj] at hr
    exact exists_dual_witness_top_on_measurableSet hS hm hw_lt hr0 hr
  exact exists_dual_witness_of_one_lt_lt_top hS hp1 hp_top hm (hw_fin hp1.ne') hr0 hr

/-- **Semifinite divergence witness when `‖m‖_{L^{p'}(S, μ)} = ∞`**: for every `r : ℝ≥0`, there
exists a measurable function `φ` supported on `S` with `‖φ‖_{L^p(S, μ)} ≤ 1` and
`∫ x in S, m x * φ x ∂μ = r`. -/
theorem exists_dual_witness_gt_on_measurableSet
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X} [IsSemifinite μ]
    {S : Set X} (hS : MeasurableSet S) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {m : X → 𝕜} (hm : AEStronglyMeasurable m (μ.restrict S))
    (hw_top : eLpNorm m (ENNReal.conjExponent p) (μ.restrict S) = ∞) (r : ℝ≥0) :
    ∃ φ : X → 𝕜, Measurable φ ∧ (∀ x ∉ S, φ x = 0) ∧
      eLpNorm φ p (μ.restrict S) ≤ 1 ∧
      IntegrableOn (fun x ↦ m x * φ x) S μ ∧
      ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
  let m' := hm.mk m
  have hm'_meas : Measurable m' := hm.stronglyMeasurable_mk.measurable
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
    rw [hconj] at hw_top
    exact exists_dual_witness_on_measurableSet hS le_rfl (fun _ ↦ inferInstance) hm
      (fun h ↦ absurd rfl h) (by rw [hconj, hw_top]; exact le_top)
      (fun _ _ ↦ by rw [hw_top]; exact ENNReal.coe_lt_top)
  · set p' := ENNReal.conjExponent p
    have hc : p.HolderConjugate p' := .conjExponent hp1.le
    have hp'0_e : p' ≠ 0 := hc.symm.ne_zero
    have hp'_top : p' ≠ ∞ := fun h ↦
      hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
    have hp'1 : 1 ≤ p' := hc.symm.one_le
    set q := p'.toReal
    have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp'_top hp'1
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hint_top : ∫⁻ x in S, ‖m' x‖ₑ ^ q ∂μ = ∞ := by
      rw [eLpNorm_congr_ae hm.ae_eq_mk,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0_e hp'_top
          hm.stronglyMeasurable_mk.aestronglyMeasurable] at hw_top
      by_contra hlt
      exact (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le hlt).ne hw_top
    let A : ℕ → Set X := fun N ↦
      S ∩ {x | (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ ‖m' x‖ₑ ∧ ‖m' x‖ₑ ≤ ((N + 1 : ℕ) : ℝ≥0∞)}
    have hAm (N : ℕ) : MeasurableSet (A N) :=
      hS.inter ((measurableSet_le measurable_const hm'_meas.eNorm).inter
        (measurableSet_le hm'_meas.eNorm measurable_const))
    have hAS (N : ℕ) : A N ⊆ S := inter_subset_left
    have hA_mono : Monotone A := by
      intro M N hMN x ⟨hxS, hlo, hhi⟩
      refine ⟨hxS, le_trans ?_ hlo, hhi.trans ?_⟩
      · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.succ_le_succ hMN)
      · exact_mod_cast Nat.succ_le_succ hMN
    have h_witness_from_sub {E : Set X} (hEm : MeasurableSet E) (hES : E ⊆ S)
        (hwE_lt : eLpNorm m p' (μ.restrict E) < ∞)
        (hr_le : (r : ℝ≥0∞) ≤ eLpNorm m p' (μ.restrict E)) :
        ∃ φ : X → 𝕜, Measurable φ ∧ (∀ x ∉ S, φ x = 0) ∧
          eLpNorm φ p (μ.restrict S) ≤ 1 ∧
          IntegrableOn (fun x ↦ m x * φ x) S μ ∧
          ∫ x in S, m x * φ x ∂μ = ((r : ℝ) : 𝕜) := by
      obtain ⟨φ, hφm, hφ_supp, hφ_norm, hφ_int, hφ_eq⟩ := exists_dual_witness_on_measurableSet
        hEm hp (fun h ↦ absurd h hp1.ne') (hm.mono_measure (Measure.restrict_mono hES le_rfl))
        (fun _ ↦ hwE_lt) hr_le (fun h ↦ absurd h hp1.ne')
      have hφ_ind : φ = E.indicator φ := by
        ext x
        by_cases hx : x ∈ E
        · simp [hx]
        · simp [hx, hφ_supp x hx]
      have hprod_ind : (fun x ↦ m x * φ x) = E.indicator (fun x ↦ m x * φ x) := by
        ext x
        by_cases hx : x ∈ E
        · simp [hx]
        · simp [hx, hφ_supp x hx]
      refine ⟨φ, hφm, fun x hx ↦ hφ_supp x fun h ↦ hx (hES h), ?_, ?_, ?_⟩
      · conv_lhs => rw [hφ_ind]
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hEm.nullMeasurableSet,
          Measure.restrict_restrict hEm, inter_eq_left.mpr hES]
        exact hφ_norm
      · rw [IntegrableOn, hprod_ind, integrable_indicator_iff hEm,
          IntegrableOn, Measure.restrict_restrict hEm, inter_eq_left.mpr hES]
        exact hφ_int
      · rw [hprod_ind, integral_indicator hEm, Measure.restrict_restrict hEm,
          inter_eq_left.mpr hES]
        exact hφ_eq
    have hE_lt_of_sub {E : Set X} {N : ℕ} (hEm : MeasurableSet E) (hEAN : E ⊆ A N)
        (hEtop : μ E < ∞) : eLpNorm m p' (μ.restrict E) < ∞ := by
      have hES : E ⊆ S := hEAN.trans (hAS N)
      rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hES hm.ae_eq_mk),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0_e hp'_top
          hm.stronglyMeasurable_mk.aestronglyMeasurable.restrict]
      have hle : ∫⁻ x in E, ‖m' x‖ₑ ^ q ∂μ ≤ ((N + 1 : ℕ) : ℝ≥0∞) ^ q * μ E := by
        calc ∫⁻ x in E, ‖m' x‖ₑ ^ q ∂μ
            ≤ ∫⁻ _ in E, ((N + 1 : ℕ) : ℝ≥0∞) ^ q ∂μ :=
              setLIntegral_mono_ae' hEm (ae_of_all _ fun x hx ↦
                ENNReal.rpow_le_rpow (hEAN hx).2.2 hq0.le)
          _ = ((N + 1 : ℕ) : ℝ≥0∞) ^ q * μ E :=
              setLIntegral_const E (((N + 1 : ℕ) : ℝ≥0∞) ^ q)
      have hfin_q : ∫⁻ x in E, ‖m' x‖ₑ ^ p'.toReal ∂μ < ∞ :=
        hle.trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.natCast_ne_top _)) hEtop)
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le hfin_q.ne
    -- Step 1: If some truncation layer `A N` has infinite measure, carve out a finite-measure
    -- subset `E ⊆ A N` of large enough mass using semifiniteness.
    by_cases hinf : ∃ N, μ (A N) = ∞
    · obtain ⟨N, hAN⟩ := hinf
      set M : ℝ≥0∞ := ((r : ℝ≥0∞) + 1) ^ q * ((N + 1 : ℕ) : ℝ≥0∞) ^ q
      have hM : M < ∞ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
          ENNReal.one_ne_top⟩))
        (ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.natCast_ne_top _))
      obtain ⟨E, hEm, hEAN, hME, hEtop⟩ := IsSemifinite.exists_lt_measure_lt_top (hAm N) hAN hM
      have hr_le : (r : ℝ≥0∞) ≤ eLpNorm m p' (μ.restrict E) := by
        have hES : E ⊆ S := hEAN.trans (hAS N)
        rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hES hm.ae_eq_mk),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0_e hp'_top
            hm.stronglyMeasurable_mk.aestronglyMeasurable.restrict]
        have hpow_le : ((r : ℝ≥0∞) + 1) ^ q ≤ ∫⁻ x in E, ‖m' x‖ₑ ^ q ∂μ := by
          have hNpos : (((N + 1 : ℕ) : ℝ≥0∞) ^ q) ≠ 0 :=
            (ENNReal.rpow_pos (Nat.cast_pos.mpr (Nat.succ_pos N))
              (ENNReal.natCast_ne_top _)).ne'
          have hNtop : (((N + 1 : ℕ) : ℝ≥0∞) ^ q) ≠ ∞ :=
            (ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.natCast_ne_top _)).ne
          calc ((r : ℝ≥0∞) + 1) ^ q
              = ((((N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ q * (((N + 1 : ℕ) : ℝ≥0∞) ^ q)) *
                  ((r : ℝ≥0∞) + 1) ^ q := by
                  rw [ENNReal.inv_rpow, ENNReal.inv_mul_cancel hNpos hNtop, one_mul]
            _ = (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ q * M := by ring
            _ ≤ (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ q * μ E := mul_le_mul_right hME.le _
            _ = ∫⁻ _ in E, (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ q ∂μ :=
                (setLIntegral_const E ((((N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ q)).symm
            _ ≤ ∫⁻ x in E, ‖m' x‖ₑ ^ q ∂μ := setLIntegral_mono_ae' hEm
                  (ae_of_all _ fun x hx ↦ ENNReal.rpow_le_rpow (hEAN hx).2.1 hq0.le)
        refine le_trans (le_self_add (a := (r : ℝ≥0∞)) (b := (1 : ℝ≥0∞))) ?_
        calc (r : ℝ≥0∞) + 1
            = (((r : ℝ≥0∞) + 1) ^ q) ^ (1 / q) := by
                rw [one_div, ← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one]
          _ ≤ (∫⁻ x in E, ‖m' x‖ₑ ^ q ∂μ) ^ (1 / q) :=
              ENNReal.rpow_le_rpow hpow_le (one_div_pos.mpr hq0).le
      exact h_witness_from_sub hEm (hEAN.trans (hAS N)) (hE_lt_of_sub hEm hEAN hEtop) hr_le
    -- Step 2: Otherwise every layer `A N` has finite measure, so monotone convergence gives
    -- `sup_N ‖m‖_{L^{p'}(A N, μ)} = ∞` and we pick a layer with norm at least `r`.
    · push Not at hinf
      have hsup_eq : ⨆ N : ℕ, ∫⁻ x in A N, ‖m' x‖ₑ ^ q ∂μ = ∫⁻ x in S, ‖m' x‖ₑ ^ q ∂μ := by
        have hind_eq (N : ℕ) : ∫⁻ x in A N, ‖m' x‖ₑ ^ q ∂μ =
            ∫⁻ x in S, (A N).indicator (fun y ↦ ‖m' y‖ₑ ^ q) x ∂μ := by
          rw [lintegral_indicator (hAm N), Measure.restrict_restrict (hAm N),
            inter_eq_left.mpr (hAS N)]
        simp_rw [hind_eq]
        rw [← lintegral_iSup (fun N ↦ (hm'_meas.eNorm.pow_const q).indicator (hAm N))
          (fun _ _ h _ ↦ indicator_le_indicator_of_subset (hA_mono h) (fun _ ↦ bot_le) _)]
        refine setLIntegral_congr_fun hS fun x hxS ↦ ?_
        rcases eq_or_ne ‖m' x‖ₑ 0 with hx0 | hx0
        · simp [hx0, ENNReal.zero_rpow_of_pos hq0]
        · obtain ⟨N₁, hN₁⟩ := ENNReal.exists_nat_gt (eNorm_ne_top (x := m' x))
          obtain ⟨N₂, hN₂⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hx0)
          set N := max N₁ N₂
          have hxA : x ∈ A N := ⟨hxS,
            ENNReal.inv_le_iff_inv_le.mpr (hN₂.le.trans (Nat.cast_le.mpr
              ((le_max_right _ _).trans (Nat.le_succ _)))),
            hN₁.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _)))⟩
          exact le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ _)
            (le_iSup_of_le N (by simp [hxA]))
      rw [hint_top] at hsup_eq
      have hsup_norm : ⨆ N : ℕ, eLpNorm m p' (μ.restrict (A N)) = ∞ := by
        have hN_eq (N : ℕ) : eLpNorm m p' (μ.restrict (A N)) =
            (∫⁻ x in A N, ‖m' x‖ₑ ^ q ∂μ) ^ (1 / q) := by
          rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (hAS N) hm.ae_eq_mk),
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0_e hp'_top
              hm.stronglyMeasurable_mk.aestronglyMeasurable.restrict]
        simp_rw [hN_eq, ← ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq0), hsup_eq]
        exact ENNReal.top_rpow_of_pos (one_div_pos.mpr hq0)
      obtain ⟨N, hrN⟩ := lt_iSup_iff.mp (hsup_norm ▸ ENNReal.coe_lt_top (r := r))
      exact h_witness_from_sub (hAm N) (hAS N)
        (hE_lt_of_sub (hAm N) Subset.rfl (hinf N).lt_top) hrN.le

/-- Pointwise gluing of a countable family of measurable functions `g : ℕ → X → E` supported on
pairwise disjoint measurable sets `X_set : ℕ → Set X`. -/
@[expose] noncomputable def gluePartition {X E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    (g : ℕ → X → E) (x : X) : E :=
  ∑' k : ℕ, g k x

/-- Defining formula for `MeasureTheory.gluePartition`. -/
theorem gluePartition_def {X E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    (g : ℕ → X → E) (x : X) :
    gluePartition g x = ∑' k : ℕ, g k x :=
  rfl

/-- On each block `X_set k` of a pairwise disjoint family, `gluePartition g` agrees pointwise with
`g k` whenever every `g j` vanishes outside `X_set j`. -/
theorem gluePartition_eq_on {X E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    {X_set : ℕ → Set X} (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    {g : ℕ → X → E} (hsupp : ∀ k, ∀ x ∉ X_set k, g k x = 0) {k : ℕ} {x : X}
    (hx : x ∈ X_set k) :
    gluePartition g x = g k x := by
  rw [gluePartition_def]
  exact tsum_eq_single k fun j hj ↦ hsupp j x ((hXd hj).notMem_of_mem_right hx)

private lemma gluePartition_eq_zero_of_forall_notMem {X E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] {X_set : ℕ → Set X} {g : ℕ → X → E}
    (hsupp : ∀ k, ∀ y ∉ X_set k, g k y = 0) {x : X} (hx : ∀ k, x ∉ X_set k) :
    gluePartition g x = 0 := by
  simp only [gluePartition_def, fun k ↦ hsupp k x (hx k), tsum_zero]

/-- Global measurability of `gluePartition g` for measurable functions `g k` supported on pairwise
disjoint sets `X_set k` with values in a second-countable Borel normed additive group. -/
theorem measurable_gluePartition {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X_set : ℕ → Set X} (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    {g : ℕ → X → E} (hgm : ∀ k, Measurable (g k))
    (hsupp : ∀ k, ∀ x ∉ X_set k, g k x = 0) :
    Measurable (gluePartition g) := by
  refine measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hgm k)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : ∃ k, x ∈ X_set k
  · obtain ⟨k, hxk⟩ := hx
    rw [gluePartition_eq_on hXd hsupp hxk]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    exact (Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hN) fun j _ hj ↦
      hsupp j x ((hXd hj).notMem_of_mem_right hxk)).symm
  · push Not at hx
    rw [gluePartition_eq_zero_of_forall_notMem hsupp hx]
    simp_rw [fun k ↦ hsupp k x (hx k), Finset.sum_const_zero]
    exact tendsto_const_nhds

end MeasureTheory
