module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Blow-Up Density, Hausdorff Perimeter Representation, and the De Giorgi–Gauss–Green Formula

This module proves the blow-up integral limit, pointwise unit perimeter density, exact Hausdorff
measure representation of `TauCeti.variationMeasure`, local finiteness of
`μHE[n - 1].restrict (TauCeti.reducedBoundary volume ⊤ s)`, and the De Giorgi–Gauss–Green
divergence formula across all finite dimensions `n ≥ 0`.

## Main declarations

- `TauCeti.tendsto_blowup_integral_variationMeasure`: blow-up convergence of rescaled
  variation-measure test integrals to hyperplane Hausdorff integrals (`2 ≤ Module.finrank ℝ E`).
- `TauCeti.tendsto_variationMeasure_closedBall_div_volume`: pointwise unit perimeter density at
  every point of `TauCeti.reducedBoundary volume Ω s` (`1 ≤ Module.finrank ℝ E`).
- `TauCeti.map_variationMeasure_eq_restrict_reducedBoundary`: exact identification of the
  pushforward of `TauCeti.variationMeasure` with `μHE[n - 1]` restricted to
  `TauCeti.reducedBoundary volume Ω s` in all finite dimensions `n ≥ 0`.
- `HasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary` (in
  `PaperLib.Geometry.MeasureTheory`): exact Hausdorff perimeter identity
  `perimeter volume Ω s = μHE[n - 1] (reducedBoundary volume Ω s)`.
- `TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top`,
  `TauCeti.isLocallyFiniteMeasure_restrict_reducedBoundary`: compact finiteness and local
  finiteness of `μHE[n - 1]` restricted to the reduced boundary.
- `HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal` (in
  `PaperLib.Geometry.MeasureTheory`): the De Giorgi–Gauss–Green divergence formula for `C¹`
  compactly supported vector fields on `Ω`.

-:
 (items 2–3):
  `TauCeti.tendsto_blowup_integral_variationMeasure`,
  `TauCeti.tendsto_variationMeasure_closedBall_div_volume`,
  `TauCeti.map_variationMeasure_eq_restrict_reducedBoundary`,
  `HasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary`
  (in `PaperLib.Geometry.MeasureTheory`),
  `TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top`,
  `TauCeti.isLocallyFiniteMeasure_restrict_reducedBoundary`,
  `HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal`
  (in `PaperLib.Geometry.MeasureTheory`).
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions symmDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

private lemma tendsto_blowup_inner_outerNormal_variationMeasure {Ω : Opens E} {s : Set E} {x : E}
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun r : ℝ ↦ (r / r ^ finrank ℝ E) *
      ∫ y : Ω, ⟪postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (outerNormal volume Ω s x)) ψ
          (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫
        ∂variationMeasure volume Ω (s.indicator 1)) (𝓝[>] 0)
      (𝓝 (∫ w in {w : E | ⟪w, outerNormal volume Ω s x⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1])) := by
  obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  set ν := outerNormal volume Ω s x
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx
  let φ : 𝓓((⊤ : Opens E), E) := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ ν) ψ
  set H := {w : E | ⟪w, ν⟫ < 0}
  have hHm : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hflux_lim : Tendsto (fun r : ℝ ↦
      ∫ w, divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w) (𝓝[>] 0)
      (𝓝 (∫ w in {w : E | ⟪w, ν⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1])) := by
    have hH_eq : ∫ w in {w : E | ⟪w, ν⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1] =
        ∫ w, divergenceCLM φ w * H.indicator 1 w := by
      have heq1 : (∫ w, divergenceCLM φ w * H.indicator 1 w) = ∫ w in H, divergenceCLM φ w := by
        rw [← integral_indicator hHm]
        exact integral_congr_ae (Eventually.of_forall fun w ↦ by by_cases hw : w ∈ H <;> simp [hw])
      rw [heq1]; simp_rw [divergenceCLM_apply]
      rw [setIntegral_setOf_inner_lt_trace_fderiv hν1 0 (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport]
      exact setIntegral_congr_fun (measurableSet_eq_fun (by fun_prop) measurable_const) fun _ _ ↦ by
        simp [φ, real_inner_smul_left, hν1]
    rw [hH_eq]
    obtain ⟨B, hB⟩ := (divergenceCLM φ).hasCompactSupport.exists_bound_of_continuous
      (divergenceCLM φ).continuous
    set B' := max B 0
    set K := tsupport (divergenceCLM φ)
    have hKc : IsCompact K := (divergenceCLM φ).hasCompactSupport.isCompact
    have hΔ := tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hn hx hKc
    have hΔ_real : Tendsto
        (fun r : ℝ ↦ B' * (volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆ H) ∩ K)).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΔ)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hΔ_real.eventually (Iio_mem_nhds hε),
      eventually_forall_tsupport_add_smul_mem (reducedBoundary_subset hx) φ,
      self_mem_nhdsWithin] with r hrε hΩ (hr : 0 < r)
    obtain ⟨χ, _, hdiv⟩ := TestFunction.exists_eq_comp φ hr.ne' hΩ
    have hint_r : Integrable (fun w ↦ divergenceCLM φ w *
        ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w) := by
      have hk : Integrable (fun z ↦ divergenceCLM χ z * s.indicator 1 z) := by
        simpa only [smul_eq_mul] using TestFunction.integrable_smul (divergenceCLM χ) hu
      have hpt (w : E) : divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w =
          r * (divergenceCLM χ (x + r • w) * s.indicator 1 (x + r • w)) := by
        simp only [hdiv, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
        by_cases hw : x + r • w ∈ s <;> simp [hw, hr.ne']
      simp_rw [hpt]; exact ((hk.comp_add_left x).comp_smul hr.ne').const_mul r
    have hint_H : Integrable (fun w ↦ divergenceCLM φ w * H.indicator 1 w) := by
      refine (((divergenceCLM φ).continuous.integrable_of_hasCompactSupport
        (divergenceCLM φ).hasCompactSupport).indicator hHm).congr (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ H <;> simp [hw]
    rw [dist_eq_norm, ← integral_sub hint_r hint_H]
    set D_r := (((fun w ↦ x + r • w) ⁻¹' s) ∆ H) ∩ K
    have hD_fin : volume D_r ≠ ∞ :=
      ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono inter_subset_right)
    have hle_lint : ‖∫ w, divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w -
        divergenceCLM φ w * H.indicator 1 w‖ₑ ≤ ENNReal.ofReal B' * volume D_r := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_mono (g := D_r.indicator (fun _ ↦ ENNReal.ofReal B')) fun w ↦ ?_).trans
          (lintegral_indicator_const_le D_r _))
      by_cases hwK : w ∈ K
      · by_cases hwΔ : w ∈ ((fun w ↦ x + r • w) ⁻¹' s) ∆ H
        · rw [indicator_of_mem (show w ∈ D_r from ⟨hwΔ, hwK⟩), ← mul_sub, eNorm_mul]
          have h1 : ‖((fun w ↦ x + r • w) ⁻¹' s).indicator (1 : E → ℝ) w -
              H.indicator 1 w‖ₑ ≤ 1 := by rcases hwΔ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          calc ‖divergenceCLM φ w‖ₑ * _ ≤ ENNReal.ofReal B' * 1 := by
                gcongr; rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal ((hB w).trans (le_max_left _ _))
            _ = ENNReal.ofReal B' := mul_one _
        · have heq : ((fun w ↦ x + r • w) ⁻¹' s).indicator (1 : E → ℝ) w = H.indicator 1 w := by
            by_cases h1 : w ∈ (fun w ↦ x + r • w) ⁻¹' s
            · rw [indicator_of_mem h1, indicator_of_mem (of_not_not fun h2 ↦ hwΔ (Or.inl ⟨h1, h2⟩))]
            · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 ↦ hwΔ (Or.inr ⟨h2, h1⟩)]
          simp [heq]
      · simp [image_eq_zero_of_notMem_tsupport hwK]
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hD_fin, ← ENNReal.ofReal_mul (le_max_right _ _),
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg)] at hle_lint
    exact hle_lint.trans_lt hrε
  refine hflux_lim.congr' ?_
  filter_upwards [eventually_forall_tsupport_add_smul_mem (reducedBoundary_subset hx) φ,
    self_mem_nhdsWithin] with r hΩ (hr : 0 < r)
  obtain ⟨χ, hχ, hdiv⟩ := TestFunction.exists_eq_comp φ hr.ne' hΩ
  have hpt (w : E) : divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w =
      r * (divergenceCLM χ (x + r • w) * s.indicator 1 (x + r • w)) := by
    simp only [hdiv, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    by_cases hw : x + r • w ∈ s <;> simp [hw, hr.ne']
  have hGG : ∫ z, divergenceCLM χ z * s.indicator 1 z =
      ∫ y : Ω, ⟪χ y, outerNormal volume Ω s y⟫ ∂variationMeasure volume Ω (s.indicator 1) := by
    simpa only [divergenceCLM_apply] using
      integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin
        (χ.contDiff.of_le (by simp)) χ.hasCompactSupport χ.tsupport_subset
  simp_rw [hpt]
  rw [integral_const_mul, (volume : Measure E).integral_comp_smul
    (fun z ↦ divergenceCLM χ (x + z) * s.indicator 1 (x + z)),
    integral_add_left_eq_self (fun z ↦ divergenceCLM χ z * s.indicator 1 z) x,
    hGG, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, div_eq_mul_inv]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hχ y])

/-- **Blow-up convergence of rescaled perimeter integrals.** When `2 ≤ Module.finrank ℝ E` and
`x ∈ TauCeti.reducedBoundary volume Ω s`, for every compactly supported smooth function
`ψ : 𝓓((⊤ : Opens E), ℝ)`, the `(n - 1)`-dimensionally rescaled variation-measure integrals of
`y ↦ ψ (r⁻¹ • (y - x))` converge as `r → 0⁺` to the hyperplane Hausdorff integral of `ψ` over
`{w : E | ⟪w, outerNormal volume Ω s x⟫ = 0}`. -/
theorem tendsto_blowup_integral_variationMeasure {Ω : Opens E} {s : Set E} {x : E}
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun r : ℝ ↦ (r / r ^ finrank ℝ E) *
      ∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂variationMeasure volume Ω (s.indicator 1)) (𝓝[>] 0)
      (𝓝 (∫ w in {w : E | ⟪w, outerNormal volume Ω s x⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1])) := by
  set lam := variationMeasure volume Ω (s.indicator 1)
  set ν := outerNormal volume Ω s x
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx
  let φ : 𝓓((⊤ : Opens E), E) := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ ν) ψ
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set M' := max M 0; set R' := max R 1
  have hR' : 0 < R' := lt_max_of_lt_right one_pos
  have hdiff_zero : Tendsto (fun r : ℝ ↦ (r / r ^ finrank ℝ E) *
      ((∫ y : Ω, ⟪φ (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫ ∂lam) -
       (∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam))) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    set n := finrank ℝ E; set ω := (volume : Measure E).real (ball 0 1)
    set A := 4 * M' * n * ω * R' ^ (n - 1); set η := ε / (A + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    have hRr : Tendsto (fun r : ℝ ↦ R' * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id).tendsto' 0 0
        (mul_zero R')).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos hR' hr⟩
    filter_upwards [hRr.eventually ((eventually_setIntegral_norm_outerNormal_sub_le hx hη).and
        (eventually_variationMeasure_closedBall_le hx (t := 2) (by norm_num))),
      eventually_forall_tsupport_add_smul_mem (reducedBoundary_subset hx) φ,
      self_mem_nhdsWithin] with r ⟨⟨hSfin, h1⟩, h2⟩ hΩ (hr : 0 < r)
    set S := ((↑) : Ω → E) ⁻¹' closedBall x (R' * r)
    obtain ⟨χ, hχ, _⟩ := TestFunction.exists_eq_comp φ hr.ne' hΩ
    have hint1 : Integrable (fun y : Ω ↦ ⟪φ (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫) lam :=
      (integrable_inner_polarDensity (μ := volume) (u := s.indicator 1)
        χ.continuous χ.hasCompactSupport χ.tsupport_subset).neg.congr
        (ae_outerNormal_eq.mono fun y hy ↦ by simp [hχ, hy, inner_neg_right])
    have hψ_off (y : Ω) (hy : y ∉ S) : ψ (r⁻¹ • ((y : E) - x)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
      have hle : ‖r⁻¹ • ((y : E) - x)‖ ≤ R' :=
        (mem_closedBall_zero_iff.mp (hR hmem)).trans (le_max_left R 1)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr] at hle
      rw [mem_preimage, mem_closedBall, dist_eq_norm]; linarith
    have hint2 : Integrable (fun y : Ω ↦ ψ (r⁻¹ • ((y : E) - x))) lam :=
      (integrableOn_iff_integrable_of_support_subset
        (fun y hy ↦ of_not_not fun hyS ↦ hy (hψ_off y hyS))).mp
        (Measure.integrableOn_of_bounded hSfin
          (ψ.continuous.comp (continuous_const.smul
            (continuous_subtypeVal.sub continuous_const))).aestronglyMeasurable (M := M')
          (Eventually.of_forall fun _ ↦ (hM _).trans (le_max_left _ _)))
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < r / r ^ n),
      ← integral_sub hint1 hint2]
    have hpt (y : Ω) : ⟪φ (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫ -
        ψ (r⁻¹ • ((y : E) - x)) =
        S.indicator (fun z : Ω ↦ ψ (r⁻¹ • ((z : E) - x)) *
          ⟪ν, outerNormal volume Ω s z - ν⟫) y := by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy,
          show φ (r⁻¹ • ((y : E) - x)) = ψ (r⁻¹ • ((y : E) - x)) • ν from rfl,
          real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hν1, one_pow,
          mul_sub, mul_one, real_inner_comm]
      · rw [indicator_of_notMem hy,
          show φ (r⁻¹ • ((y : E) - x)) = ψ (r⁻¹ • ((y : E) - x)) • ν from rfl,
          hψ_off y hy, zero_smul, inner_zero_left, sub_self]
    simp_rw [hpt]
    rw [integral_indicator (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet]
    have hnorm_int : |∫ z in S, ψ (r⁻¹ • ((z : E) - x)) * ⟪ν, outerNormal volume Ω s z - ν⟫ ∂lam| ≤
        M' * ∫ z in S, ‖outerNormal volume Ω s z - ν‖ ∂lam := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le
        (((integrableOn_outerNormal hSfin).sub (integrableOn_const hSfin)).norm.const_mul M')
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |ψ (r⁻¹ • ((z : E) - x))| * |⟪ν, outerNormal volume Ω s z - ν⟫|
          ≤ M' * (‖ν‖ * ‖outerNormal volume Ω s z - ν‖) := by
            gcongr
            · exact (hM _).trans (le_max_left _ _)
            · exact abs_real_inner_le_norm _ _
        _ = M' * ‖outerNormal volume Ω s z - ν‖ := by rw [hν1, one_mul]
    have hlamS : lam.real S ≤ 2 * (n * (R' * r) ^ (n - 1) * ω) := by
      have h := ENNReal.toReal_mono (by finiteness) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    have hrn : r / r ^ n * (R' * r) ^ (n - 1) = R' ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
      conv_lhs => rw [hn1, Nat.add_sub_cancel, pow_succ, mul_pow]
      field_simp
    calc (r / r ^ n) * |∫ z in S, ψ (r⁻¹ • ((z : E) - x)) * ⟪ν, outerNormal volume Ω s z - ν⟫ ∂lam|
        ≤ (r / r ^ n) * (M' * (2 * η * (2 * (n * (R' * r) ^ (n - 1) * ω)))) := by
          gcongr
          exact hnorm_int.trans (mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hlamS (by positivity))) (le_max_right _ _))
      _ = A * η := by
          calc (r / r ^ n) * (M' * (2 * η * (2 * (n * (R' * r) ^ (n - 1) * ω))))
              = 4 * M' * n * ω * η * (r / r ^ n * (R' * r) ^ (n - 1)) := by ring
            _ = A * η := by rw [hrn]; ring
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hsub := (tendsto_blowup_inner_outerNormal_variationMeasure hn hx ψ).sub hdiff_zero
  rw [sub_zero] at hsub; exact hsub.congr fun _ ↦ by ring

/-- **Pointwise unit perimeter density on the reduced boundary.** Whenever `1 ≤ Module.finrank ℝ E`,
at every point `x ∈ TauCeti.reducedBoundary volume Ω s`,
`|Dχ_s|(Ω ∩ closedBall x r) / (ω_{n - 1} r ^ (n - 1)) → 1` as `r → 0⁺`. -/
theorem tendsto_variationMeasure_closedBall_div_volume (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦ variationMeasure volume Ω (s.indicator 1)
        (((↑) : Ω → E) ⁻¹' closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0) (𝓝 1) := by
  rcases eq_or_lt_of_le h1 with h_eq1 | hn2
  · rw [show finrank ℝ E - 1 = 0 by omega]
    refine (tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one h_eq1.symm hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0,
      Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
      show closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = {0} by
        ext y; simp [Subsingleton.elim y 0, hr.le],
      Measure.count_singleton, div_one]
  · exact tendsto_variationMeasure_closedBall_div_volume_closedBall hn2 hx

/-- **De Giorgi's Hausdorff measure representation.** In *every* finite dimension `n ≥ 0` (without
assuming `HasLocallyFinitePerimeterOn`), pushing `TauCeti.variationMeasure volume Ω (s.indicator 1)`
forward along `(↑) : Ω → E` equals `μHE[Module.finrank ℝ E - 1]` restricted to
`TauCeti.reducedBoundary volume Ω s`. -/
theorem map_variationMeasure_eq_restrict_reducedBoundary (Ω : Opens E) (s : Set E) :
    Measure.map ((↑) : Ω → E) (variationMeasure volume Ω (s.indicator 1)) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s) := by
  rcases lt_trichotomy (finrank ℝ E) 1 with h0 | h1 | hn2
  · have hz : finrank ℝ E = 0 := by omega
    rw [variationMeasure_eq_zero_of_finrank_eq_zero hz,
      reducedBoundary_eq_empty_of_finrank_eq_zero hz, Measure.map_zero, Measure.restrict_empty]
  · exact map_variationMeasure_eq_restrict_of_finrank_eq_one h1 Ω s
  · ext A hA
    rw [Measure.map_apply measurable_subtypeVal hA, ← restrict_reducedBoundary_apply hn2 hA]

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-- **Exact Hausdorff perimeter formula.** If `s` has locally finite perimeter in `Ω` with respect
to Lebesgue measure, then `TauCeti.perimeter volume Ω s` equals the `(n - 1)`-dimensional Euclidean
Hausdorff measure of `TauCeti.reducedBoundary volume Ω s`. -/
theorem HasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    perimeter volume Ω s = μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s) := by
  rw [perimeter_def,
    ← variationMeasure_univ hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top)]
  have hmap := congrArg (fun ν : Measure E ↦ ν Set.univ)
    (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
  simpa only [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] using hmap

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

/-- Every compact subset `K ⊆ Ω` meets `TauCeti.reducedBoundary volume Ω s` in a set of finite
`(n - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_reducedBoundary_inter_lt_top {Ω : Opens E} (s : Set E)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩ K) < ∞ := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure volume Ω (s.indicator 1)
  have hmap := congrArg (fun ν : Measure E ↦ ν K)
    (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
  rw [Measure.map_apply measurable_subtypeVal hK.isClosed.measurableSet,
    Measure.restrict_apply hK.isClosed.measurableSet, inter_comm] at hmap
  rw [← hmap]
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    (by rwa [Subtype.range_coe])).measure_lt_top (μ := lam)

/-- The restriction of `μHE[Module.finrank ℝ E - 1]` to `TauCeti.reducedBoundary volume ⊤ s` is a
locally finite Borel measure on `E`. -/
theorem isLocallyFiniteMeasure_restrict_reducedBoundary (s : Set E) :
    IsLocallyFiniteMeasure (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)) := by
  refine ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩⟩
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
  exact euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s (isCompact_closedBall x 1)
    (subset_univ _)

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-- **De Giorgi–Gauss–Green formula.** For every set `s ⊆ E` of locally finite perimeter in `Ω` and
every `C¹` vector field `φ : E → E` compactly supported in `Ω`,
`∫ x in s, tr (Dφ x) = ∫ y in ∂*(s; Ω), ⟪φ y, ν_s y⟫ dμHE[n - 1]`. -/
theorem HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) {φ : E → E}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ y in reducedBoundary volume Ω s,
        ⟪φ y, outerNormal volume Ω s y⟫ ∂μHE[finrank ℝ E - 1] := by
  set divφ : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)
  have hdiv_off (x : E) (hx : x ∉ (Ω : Set E)) : divφ x = 0 := by
    have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp h)
    simp [divφ, h0.fderiv_eq]
  have hlhs : ∫ x in s, divφ x = ∫ x, divφ x * s.indicator 1 x := by
    have h1 : ∫ x in s, divφ x = ∫ x in (Ω : Set E), divφ x ∂(volume.restrict s) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_off).symm
    rw [h1, Measure.restrict_restrict Ω.isOpen.measurableSet, inter_comm,
      ← integral_indicator₀ hs.nullMeasurableSet_inter]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ (Ω : Set E)
    · by_cases hxs : x ∈ s <;> simp [hxΩ, hxs]
    · simp [hxΩ, hdiv_off x hxΩ]
  rw [hlhs, integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hs.locallyIntegrableOn (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) hφ hc hsupp]
  rw [← map_variationMeasure_eq_restrict_reducedBoundary Ω s]
  have hf_meas : AEStronglyMeasurable (fun y : E ↦ ⟪φ y, outerNormal volume Ω s y⟫)
      (Measure.map ((↑) : Ω → E) (variationMeasure volume Ω (s.indicator 1))) :=
    (continuous_inner.measurable.comp
      (hφ.continuous.measurable.prodMk measurable_outerNormal)).aestronglyMeasurable
  rw [integral_map continuous_subtypeVal.aemeasurable hf_meas]

end PaperLib.Geometry.MeasureTheory
