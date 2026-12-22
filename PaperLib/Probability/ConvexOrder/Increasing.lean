module

public import PaperLib.Probability.Cdf.SurvivalInverse
public import PaperLib.Probability.ConvexOrder.Coupling
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Statistics.Survival.Defs

import PaperLib.Probability.ExtremeValue.MeanResidualLife
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Increasing Convex Stochastic Order, Survival Quantiles, and Tail Conditioning

One-dimensional increasing convex (stop-loss) stochastic order `IsIncreasingConvexOrder` on
`Measure ℝ`, upper survival quantiles, Hardy–Littlewood–Pólya tail-integral duality, call-price
uniqueness, conditional left/right tail measures, and one-step submartingale couplings.

## Main declarations

* `survivalQuantile`, `survivalQuantile_eq_genInvSurvival`, `map_survivalQuantile_volume_Ioo`,
  `callPriceMeasure_eq_setIntegral_survivalFun`, `callPriceMeasure_eq_setIntegral_survivalQuantile`:
  upper survival quantile, inverse-transform sampling, and stop-loss integral representations.
* `setIntegral_survivalQuantile_Ioo_le`, `setIntegral_survivalQuantile_Ioo_eq`,
  `MeasureTheory.Measure.eq_of_callPriceMeasure_eq`: Hardy–Littlewood–Pólya quantile tail duality
  and uniqueness of probability laws from call-option prices.
* `condLeftMeasure`, `condRightMeasure`, `survivalFun_condRightMeasure`,
  `survivalFun_condRightMeasure_survivalQuantile_inv`, `survivalQuantile_condRightMeasure_inv`,
  `survivalQuantile_condLeftMeasure_inv`: conditional tail measures and exact tail rescaling.
* `IsIncreasingConvexOrder`, `tfae_isIncreasingConvexOrder_real`,
  `isIncreasingConvexOrder_and_integral_eq_iff_convexOrder`: increasing convex stochastic order,
  five-way real characterization, and equal-mean reduction to `ConvexOrder`.
* `IsSubmartingaleCoupling`, `IsSubmartingaleCoupling.isIncreasingConvexOrder_map`,
  `IsIncreasingConvexOrder.integral_rpow_le`, `IsIncreasingConvexOrder.variance_le_of_integral_eq`:
  submartingale coupling dominance and moment/variance inequalities.

## References

* Joshua Habiger, Pratyaydipta Rudra, *Minimally Discrete and Minimally Randomized p-Values*,
  arXiv:2602.18656 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Upper survival quantile and stop-loss tail-integral bridge -/

section SurvivalQuantile

/-- Upper survival quantile `S_μ^←(u) = μ.quantile (1 - u)` of a real measure `μ` at exceedance
level `u : ℝ`. -/
noncomputable def survivalQuantile (μ : Measure ℝ) (u : ℝ) : ℝ := μ.quantile (1 - u)

lemma survivalQuantile_def (μ : Measure ℝ) :
    survivalQuantile μ = fun u ↦ μ.quantile (1 - u) := by rfl

@[simp, grind =]
lemma survivalQuantile_apply (μ : Measure ℝ) (u : ℝ) :
    survivalQuantile μ u = μ.quantile (1 - u) := by rfl

/-- `survivalQuantile μ u` agrees with `genInvSurvival (survivalFun μ) u`. -/
theorem survivalQuantile_eq_genInvSurvival (μ : Measure ℝ) (u : ℝ) :
    survivalQuantile μ u = genInvSurvival (survivalFun μ) u := by
  have hS : survivalFun μ = fun s ↦ 1 - cdf μ s := funext fun s ↦ survivalFun_def μ s
  rw [survivalQuantile_apply, hS, genInvSurvival_one_sub_cdf]

/-- `survivalQuantile μ` is antitone on `Set.Ioo 0 1`. -/
theorem antitoneOn_survivalQuantile (μ : Measure ℝ) :
    AntitoneOn (survivalQuantile μ) (Set.Ioo 0 1) := fun _ hu₁ _ hu₂ hle ↦
  μ.monotoneOn_quantile ⟨sub_pos.mpr hu₂.2, sub_lt_self 1 hu₂.1⟩
    ⟨sub_pos.mpr hu₁.2, sub_lt_self 1 hu₁.1⟩ (sub_le_sub_left hle 1)

/-- `survivalQuantile μ` is Borel measurable for every real measure `μ`. -/
@[fun_prop]
theorem measurable_survivalQuantile (μ : Measure ℝ) : Measurable (survivalQuantile μ) :=
  (Measure.measurable_quantile μ).comp (measurable_const.sub measurable_id)

/-- Galois equivalence on `(0, 1)`: `survivalQuantile μ u ≤ x ↔ survivalFun μ x ≤ u`. -/
theorem survivalQuantile_le_iff {μ : Measure ℝ} {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    survivalQuantile μ u ≤ x ↔ survivalFun μ x ≤ u := by
  rw [survivalQuantile_apply, Measure.quantile_le_iff μ (sub_pos.mpr hu1) (sub_lt_self 1 hu0),
    survivalFun_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict Galois equivalence on `(0, 1)`: `x < survivalQuantile μ u ↔ u < survivalFun μ x`. -/
theorem lt_survivalQuantile_iff {μ : Measure ℝ} {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    x < survivalQuantile μ u ↔ u < survivalFun μ x := by
  simpa only [not_le] using (survivalQuantile_le_iff (μ := μ) (x := x) hu0 hu1).not

/-- For a law with continuous CDF, `survivalFun μ (survivalQuantile μ u) = u` for `u ∈ (0, 1)`. -/
theorem survivalFun_survivalQuantile {μ : Measure ℝ} (hcont : Continuous (cdf μ)) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) : survivalFun μ (survivalQuantile μ u) = u := by
  rw [survivalFun_def, survivalQuantile_apply,
    Measure.cdf_quantile μ hcont (sub_pos.mpr hu1) (sub_lt_self 1 hu0), sub_sub_cancel]

private lemma measurePreserving_one_sub_Ioo :
    MeasurePreserving (fun u : ℝ ↦ 1 - u) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs,
    show (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Ioo 0 1 = (fun u : ℝ ↦ 1 - u) ⁻¹' (s ∩ Set.Ioo 0 1) by
      rw [Set.preimage_inter, hpre],
    ← Measure.map_apply hmeas (hs.inter measurableSet_Ioo),
    (volume.measurePreserving_sub_left 1).map_eq]

/-- Inverse-transform sampling via `survivalQuantile` as a measure-preserving map from the uniform
law on `Ioo 0 1` to `μ`. -/
theorem measurePreserving_survivalQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (survivalQuantile μ) (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ :=
  (μ.measurePreserving_quantile).comp measurePreserving_one_sub_Ioo

/-- Inverse-transform sampling: pushforward of `volume.restrict (Ioo 0 1)` along
`survivalQuantile μ` equals `μ`. -/
theorem map_survivalQuantile_volume_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (survivalQuantile μ) = μ :=
  (measurePreserving_survivalQuantile μ).map_eq

/-- `survivalQuantile μ` is integrable on `Ioo 0 1` iff `id` is `μ`-integrable. -/
theorem integrableOn_survivalQuantile_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IntegrableOn (survivalQuantile μ) (Set.Ioo (0 : ℝ) 1) ↔ Integrable id μ :=
  (measurePreserving_survivalQuantile μ).integrable_comp aestronglyMeasurable_id

/-- The integral of `survivalQuantile μ` over `Ioo 0 1` equals the mean `∫ x, x ∂μ`. -/
theorem setIntegral_survivalQuantile_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ u in Set.Ioo (0 : ℝ) 1, survivalQuantile μ u = ∫ x, x ∂μ := by
  rw [← integral_map (f := fun x ↦ x) (measurable_survivalQuantile μ).aemeasurable
    aestronglyMeasurable_id, map_survivalQuantile_volume_Ioo]

/-- Stop-loss tail-integral representation: for a Borel probability measure `μ` on `ℝ` with
integrable identity and strike `x`, `callPriceMeasure μ x = ∫ t in Ioi x, survivalFun μ t`. -/
theorem callPriceMeasure_eq_setIntegral_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    callPriceMeasure μ x = ∫ t in Set.Ioi x, survivalFun μ t := by
  rw [callPriceMeasure_apply,
    integral_survivalFun_Ioi_eq_setIntegral_sub_of_max (hμ.sup (integrable_zero _ _ _)) x,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioi x
  · rw [Set.indicator_of_mem hy, callPayoff_of_ge (mem_Ioi.mp hy).le]
  · rw [Set.indicator_of_notMem hy, callPayoff_of_le (not_lt.mp hy)]

/-- Quantile representation of `callPriceMeasure`:
`callPriceMeasure μ x = ∫ u in Ioo 0 1, callPayoff x (survivalQuantile μ u)`. -/
theorem callPriceMeasure_eq_setIntegral_survivalQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    callPriceMeasure μ x = ∫ u in Set.Ioo (0 : ℝ) 1, callPayoff x (survivalQuantile μ u) := by
  conv_lhs => rw [callPriceMeasure_apply, ← map_survivalQuantile_volume_Ioo μ]
  exact integral_map (measurable_survivalQuantile μ).aemeasurable
    (lipschitzWith_one_callPayoff_right x).continuous.aestronglyMeasurable

private lemma callPriceMeasure_eq_setIntegral_survivalQuantile_sub {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hge : ∀ u ∈ Set.Ioo 0 p, x ≤ survivalQuantile μ u)
    (hle : ∀ u ∈ Set.Ico p 1, survivalQuantile μ u ≤ x) :
    callPriceMeasure μ x = (∫ u in Set.Ioo 0 p, survivalQuantile μ u) - p * x := by
  have hcall_int : IntegrableOn (fun u ↦ callPayoff x (survivalQuantile μ u)) (Set.Ioo 0 1) :=
    (measurePreserving_survivalQuantile μ).integrable_comp_of_integrable
      (integrable_callPayoff_of_integrable_id hμ x)
  have hsub₁ : Set.Ioo (0 : ℝ) p ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hp1.le
  have hsub₂ : Set.Ico p 1 ⊆ Set.Ioo 0 1 := fun _ hu ↦ ⟨hp0.trans_le hu.1, hu.2⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) p) (Set.Ico p 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
  rw [callPriceMeasure_eq_setIntegral_survivalQuantile μ x,
    (Set.Ioo_union_Ico_eq_Ioo hp0 hp1.le).symm,
    setIntegral_union hdisj measurableSet_Ico (hcall_int.mono_set hsub₁) (hcall_int.mono_set hsub₂),
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ callPayoff_of_le (hle u hu)), add_zero,
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ callPayoff_of_ge (hge u hu)),
    integral_sub (((integrableOn_survivalQuantile_iff μ).mpr hμ).mono_set hsub₁)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp0.le, sub_zero]

/-- **Hardy–Littlewood–Pólya quantile tail duality (upper bound)**: for `0 < p < 1` and `x : ℝ`,
`∫ u in Ioo 0 p, survivalQuantile μ u ≤ p * x + callPriceMeasure μ x`. -/
theorem setIntegral_survivalQuantile_Ioo_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    ∫ u in Set.Ioo 0 p, survivalQuantile μ u ≤ p * x + callPriceMeasure μ x := by
  have hq_int := (integrableOn_survivalQuantile_iff μ).mpr hμ
  have hcall_int : IntegrableOn (fun u ↦ callPayoff x (survivalQuantile μ u)) (Set.Ioo 0 1) :=
    (measurePreserving_survivalQuantile μ).integrable_comp_of_integrable
      (integrable_callPayoff_of_integrable_id hμ x)
  have hsub : Set.Ioo (0 : ℝ) p ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hp1.le
  have hle₁ : ∫ u in Set.Ioo 0 p, (survivalQuantile μ u - x) ≤
      ∫ u in Set.Ioo 0 p, callPayoff x (survivalQuantile μ u) :=
    setIntegral_mono_on
      ((hq_int.mono_set hsub).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
      (hcall_int.mono_set hsub) measurableSet_Ioo fun _ _ ↦ sub_le_callPayoff x _
  have hle₂ : ∫ u in Set.Ioo 0 p, callPayoff x (survivalQuantile μ u) ≤ callPriceMeasure μ x := by
    rw [callPriceMeasure_eq_setIntegral_survivalQuantile μ x]
    exact setIntegral_mono_set hcall_int (ae_of_all _ fun _ ↦ callPayoff_nonneg x _)
      (Eventually.of_forall hsub)
  rw [integral_sub (hq_int.mono_set hsub) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp0.le, sub_zero] at hle₁
  linarith

/-- **Hardy–Littlewood–Pólya quantile tail duality (attainment)**: equality holds at
`x = survivalQuantile μ p`. -/
theorem setIntegral_survivalQuantile_Ioo_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ u in Set.Ioo 0 p, survivalQuantile μ u =
      p * survivalQuantile μ p + callPriceMeasure μ (survivalQuantile μ p) := by
  have hcall := callPriceMeasure_eq_setIntegral_survivalQuantile_sub hμ hp0 hp1
    (fun _ hu ↦ antitoneOn_survivalQuantile μ ⟨hu.1, hu.2.trans hp1⟩ ⟨hp0, hp1⟩ hu.2.le)
    (fun _ hu ↦ antitoneOn_survivalQuantile μ ⟨hp0, hp1⟩ ⟨hp0.trans_le hu.1, hu.2⟩ hu.1)
  linarith

/-- Right-hand difference quotient of `callPriceMeasure μ` recovers `survivalFun μ x` as
`h → 0⁺`. -/
theorem tendsto_callPriceMeasure_sub_div_nhdsGT {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ (callPriceMeasure μ x - callPriceMeasure μ (x + h)) / h)
      (𝓝[>] 0) (𝓝 (survivalFun μ x)) := by
  have hsplit {h : ℝ} (hh : 0 < h) : callPriceMeasure μ x - callPriceMeasure μ (x + h) =
      ∫ t in Set.Ioc x (x + h), survivalFun μ t := by
    rw [callPriceMeasure_eq_setIntegral_survivalFun hμ x,
      callPriceMeasure_eq_setIntegral_survivalFun hμ (x + h),
      ← Set.Ioc_union_Ioi_eq_Ioi (by linarith : x ≤ x + h),
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ x (x + h)) (integrableOn_survivalFun_Ioi hμ (x + h)),
      add_sub_cancel_right]
  have hconst {h : ℝ} (hh : 0 < h) (c : ℝ) : ∫ _ in Set.Ioc x (x + h), c = c * h := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
      add_sub_cancel_left, mul_comm]
  have h0 : Tendsto (fun h : ℝ ↦ x + h) (𝓝 0) (𝓝 (x + 0)) := tendsto_const_nhds.add tendsto_id
  have hadd : Tendsto (fun h : ℝ ↦ x + h) (𝓝[>] 0) (𝓝[≥] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [add_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ (hh : 0 < _) ↦ by simp [hh.le])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((rightContinuous_survivalFun μ x).tendsto.comp hadd) tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hsplit hh, le_div_iff₀ hh, ← hconst hh]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_survivalFun_Ioc μ x (x + h)) measurableSet_Ioc fun _ ht ↦
      antitone_survivalFun μ ht.2
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hsplit hh, div_le_iff₀ hh, ← hconst hh]
    exact setIntegral_mono_on (integrableOn_survivalFun_Ioc μ x (x + h))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun _ ht ↦
      antitone_survivalFun μ ht.1.le

/-- Uniqueness of a Borel probability measure on `ℝ` with integrable identity from its
call-option price transform `callPriceMeasure`. -/
theorem _root_.MeasureTheory.Measure.eq_of_callPriceMeasure_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hcall : ∀ x : ℝ, callPriceMeasure μ x = callPriceMeasure ν x) : μ = ν :=
  (survivalFun_eq_iff μ ν).mp fun x ↦ tendsto_nhds_unique
    (tendsto_callPriceMeasure_sub_div_nhdsGT hμ x)
    (by simpa only [← hcall] using tendsto_callPriceMeasure_sub_div_nhdsGT hν x)

end SurvivalQuantile

/-! ### Conditional left/right tail measures and scaled survival -/

section ConditionalTailMeasures

/-- Left tail conditional measure `μ[|(-∞, v]]` of `μ` below threshold `v : ℝ`. -/
noncomputable def condLeftMeasure (μ : Measure ℝ) (v : ℝ) : Measure ℝ := cond μ (Set.Iic v)

lemma condLeftMeasure_def (μ : Measure ℝ) (v : ℝ) :
    condLeftMeasure μ v = cond μ (Set.Iic v) := by rfl

@[simp, grind =]
lemma condLeftMeasure_apply (μ : Measure ℝ) (v : ℝ) (s : Set ℝ) :
    condLeftMeasure μ v s = (μ (Set.Iic v))⁻¹ * μ (Set.Iic v ∩ s) :=
  cond_apply measurableSet_Iic μ s

/-- Right tail conditional measure `μ[|(v, ∞)]` of `μ` above threshold `v : ℝ`. -/
noncomputable def condRightMeasure (μ : Measure ℝ) (v : ℝ) : Measure ℝ := cond μ (Set.Ioi v)

lemma condRightMeasure_def (μ : Measure ℝ) (v : ℝ) :
    condRightMeasure μ v = cond μ (Set.Ioi v) := by rfl

@[simp, grind =]
lemma condRightMeasure_apply (μ : Measure ℝ) (v : ℝ) (s : Set ℝ) :
    condRightMeasure μ v s = (μ (Set.Ioi v))⁻¹ * μ (Set.Ioi v ∩ s) :=
  cond_apply measurableSet_Ioi μ s

/-- When `0 < cdf μ v`, `condLeftMeasure μ v` is a Borel probability measure. -/
theorem isProbabilityMeasure_condLeftMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : 0 < cdf μ v) : IsProbabilityMeasure (condLeftMeasure μ v) :=
  cond_isProbabilityMeasure fun h0 ↦
    hv.ne' (by rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero])

/-- When `0 < survivalFun μ v`, `condRightMeasure μ v` is a Borel probability measure. -/
theorem isProbabilityMeasure_condRightMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : 0 < survivalFun μ v) : IsProbabilityMeasure (condRightMeasure μ v) :=
  cond_isProbabilityMeasure fun h0 ↦
    hv.ne' (by rw [survivalFun_eq_measureReal_Ioi, measureReal_def, h0, ENNReal.toReal_zero])

/-- Cumulative distribution function of `condLeftMeasure μ v` when `0 < cdf μ v`. -/
theorem cdf_condLeftMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < cdf μ v)
    (t : ℝ) : cdf (condLeftMeasure μ v) t = if t ≤ v then cdf μ t / cdf μ v else 1 := by
  have : IsProbabilityMeasure (condLeftMeasure μ v) := isProbabilityMeasure_condLeftMeasure hv
  rw [cdf_eq_real, measureReal_def, condLeftMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, ← cdf_eq_real, Set.Iic_inter_Iic]
  split_ifs with htv
  · rw [min_eq_right htv, ← cdf_eq_real, div_eq_inv_mul]
  · rw [min_eq_left (not_le.mp htv).le, ← cdf_eq_real, inv_mul_cancel₀ hv.ne']

/-- Cumulative distribution function of `condRightMeasure μ v` when `0 < survivalFun μ v`. -/
theorem cdf_condRightMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : 0 < survivalFun μ v) (t : ℝ) :
    cdf (condRightMeasure μ v) t =
      if t ≤ v then 0 else (cdf μ t - cdf μ v) / survivalFun μ v := by
  have : IsProbabilityMeasure (condRightMeasure μ v) := isProbabilityMeasure_condRightMeasure hv
  rw [cdf_eq_real, measureReal_def, condRightMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi]
  split_ifs with htv
  · rw [show Set.Ioi v ∩ Set.Iic t = ∅ from Set.eq_empty_of_forall_notMem fun _ hx ↦ by
      simp only [mem_inter_iff, mem_Ioi, mem_Iic] at hx; linarith, measureReal_empty, mul_zero]
  · exact (μ.measureReal_Ioc_eq_cdf_sub (not_le.mp htv).le ▸ (div_eq_inv_mul _ _).symm)

/-- Total-probability mixture decomposition of `cdf μ` into `condLeftMeasure μ v` and
`condRightMeasure μ v` whenever `0 < cdf μ v < 1`. -/
theorem cdf_mul_cdf_condLeftMeasure_add_survivalFun_mul_cdf_condRightMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {v : ℝ} (hpos : 0 < cdf μ v) (hlt : cdf μ v < 1) (t : ℝ) :
    cdf μ v * cdf (condLeftMeasure μ v) t + survivalFun μ v * cdf (condRightMeasure μ v) t =
      cdf μ t := by
  have hS : 0 < survivalFun μ v := survivalFun_pos_iff_cdf_lt_one.mpr hlt
  rw [cdf_condLeftMeasure hpos t, cdf_condRightMeasure hS t]
  split_ifs
  · rw [mul_div_cancel₀ _ hpos.ne', mul_zero, add_zero]
  · rw [mul_one, mul_div_cancel₀ _ hS.ne', add_sub_cancel]

/-- Survival function of `condRightMeasure μ v` when `0 < survivalFun μ v`. -/
theorem survivalFun_condRightMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : 0 < survivalFun μ v) (t : ℝ) :
    survivalFun (condRightMeasure μ v) t =
      if t ≤ v then 1 else survivalFun μ t / survivalFun μ v := by
  rw [survivalFun_def, cdf_condRightMeasure hv t]
  split_ifs
  · rw [sub_zero]
  · have hne : 1 - cdf μ v ≠ 0 := by rw [← survivalFun_def]; exact hv.ne'
    rw [survivalFun_def, survivalFun_def]; field_simp [hne]; ring

/-- Survival function of `condLeftMeasure μ v` when `0 < cdf μ v`. -/
theorem survivalFun_condLeftMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : 0 < cdf μ v) (t : ℝ) :
    survivalFun (condLeftMeasure μ v) t =
      if t ≤ v then (survivalFun μ t - survivalFun μ v) / cdf μ v else 0 := by
  rw [survivalFun_def, cdf_condLeftMeasure hv t]
  split_ifs
  · rw [survivalFun_def, survivalFun_def]; field_simp [hv.ne']; ring
  · rw [sub_self]

/-- Rescaled survival function of `condRightMeasure μ v` when `survivalFun μ v = p > 0`:
`survivalFun (condRightMeasure μ v) t = min 1 (survivalFun μ t / p)`. -/
theorem survivalFun_condRightMeasure_of_survivalFun_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v p : ℝ} (hp : 0 < p) (hv : survivalFun μ v = p) (t : ℝ) :
    survivalFun (condRightMeasure μ v) t = min 1 (survivalFun μ t / p) := by
  rw [survivalFun_condRightMeasure (hv.symm ▸ hp) t, hv]
  split_ifs with htv
  · exact (min_eq_left ((one_le_div hp).mpr (hv ▸ antitone_survivalFun μ htv))).symm
  · exact (min_eq_right ((div_le_one hp).mpr (hv ▸ antitone_survivalFun μ (not_le.mp htv).le))).symm

private lemma inv_nat_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < 1 / (n : ℝ) ∧ (1 : ℝ) / (n : ℝ) < 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n))⟩

/-- For a continuous probability law `μ` and `n ≥ 2`, the survival function of the conditional
right tail above `survivalQuantile μ (1 / n)` is `min 1 (n * survivalFun μ t)`. -/
theorem survivalFun_condRightMeasure_survivalQuantile_inv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    survivalFun (condRightMeasure μ (survivalQuantile μ (1 / (n : ℝ)))) t =
      min 1 ((n : ℝ) * survivalFun μ t) := by
  obtain ⟨hp0, hp1⟩ := inv_nat_mem_Ioo hn
  rw [survivalFun_condRightMeasure_of_survivalFun_eq hp0
    (survivalFun_survivalQuantile hcont hp0 hp1) t, one_div, div_inv_eq_mul, mul_comm]

private lemma one_sub_le_cdf_iff (μ : Measure ℝ) (u x : ℝ) :
    1 - u ≤ cdf μ x ↔ survivalFun μ x ≤ u := by
  rw [survivalFun_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- General right-tail quantile rescaling: when `0 < p` and `survivalFun μ v = p`,
`survivalQuantile (condRightMeasure μ v) u = survivalQuantile μ (p * u)` for `u < 1`. -/
theorem survivalQuantile_condRightMeasure_of_survivalFun_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v p u : ℝ} (hp0 : 0 < p) (hv : survivalFun μ v = p) (hu1 : u < 1) :
    survivalQuantile (condRightMeasure μ v) u = survivalQuantile μ (p * u) := by
  rw [survivalQuantile_apply, survivalQuantile_apply]
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  rw [one_sub_le_cdf_iff, one_sub_le_cdf_iff,
    survivalFun_condRightMeasure_of_survivalFun_eq hp0 hv x, min_le_iff,
    or_iff_right (not_le.mpr hu1), div_le_iff₀ hp0, mul_comm]

/-- General left-tail quantile rescaling: when `p < 1` and `survivalFun μ v = p`,
`survivalQuantile (condLeftMeasure μ v) u = survivalQuantile μ (p + (1 - p) * u)` for `0 < u`. -/
theorem survivalQuantile_condLeftMeasure_of_survivalFun_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v p u : ℝ} (hp1 : p < 1) (hv : survivalFun μ v = p) (hu0 : 0 < u) :
    survivalQuantile (condLeftMeasure μ v) u = survivalQuantile μ (p + (1 - p) * u) := by
  have hcdf_v : cdf μ v = 1 - p := by rw [survivalFun_def] at hv; linarith
  have hcdf_pos : 0 < cdf μ v := by rw [hcdf_v]; linarith
  rw [survivalQuantile_apply, survivalQuantile_apply]
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  rw [one_sub_le_cdf_iff, one_sub_le_cdf_iff, survivalFun_condLeftMeasure hcdf_pos x, hv, hcdf_v]
  split_ifs with hxv
  · rw [div_le_iff₀ (sub_pos.mpr hp1), sub_le_iff_le_add', mul_comm]
  · have hSx : survivalFun μ x ≤ p := hv ▸ antitone_survivalFun μ (not_le.mp hxv).le
    exact iff_of_true hu0.le (by linarith [mul_pos (sub_pos.mpr hp1) hu0])

/-- Right-tail quantile rescaling at level `1 / n` (`n ≥ 2`) for continuous laws. -/
theorem survivalQuantile_condRightMeasure_inv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    survivalQuantile (condRightMeasure μ (survivalQuantile μ (1 / (n : ℝ)))) u =
      survivalQuantile μ (u / (n : ℝ)) := by
  obtain ⟨hp0, hp1⟩ := inv_nat_mem_Ioo hn
  rw [survivalQuantile_condRightMeasure_of_survivalFun_eq hp0
    (survivalFun_survivalQuantile hcont hp0 hp1) hu.2, one_div_mul_eq_div]

/-- Left-tail quantile rescaling at level `1 / n` (`n ≥ 2`) for continuous laws. -/
theorem survivalQuantile_condLeftMeasure_inv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    survivalQuantile (condLeftMeasure μ (survivalQuantile μ (1 / (n : ℝ)))) u =
      survivalQuantile μ (1 / (n : ℝ) + (1 - 1 / (n : ℝ)) * u) := by
  obtain ⟨hp0, hp1⟩ := inv_nat_mem_Ioo hn
  exact survivalQuantile_condLeftMeasure_of_survivalFun_eq hp1
    (survivalFun_survivalQuantile hcont hp0 hp1) hu.1

end ConditionalTailMeasures

/-! ### Increasing convex stochastic order, five-way equivalence, and submartingale couplings -/

section IncreasingConvexOrder

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **increasing convex stochastic order**
(`IsIncreasingConvexOrder μ ν`, also called the stop-loss order) if both have finite first moments
and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every monotone convex function `f : ℝ → ℝ` integrable
under both `μ` and `ν`. -/
def IsIncreasingConvexOrder (μ ν : Measure ℝ) : Prop :=
  HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
    ∀ f : ℝ → ℝ, Monotone f → ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

lemma isIncreasingConvexOrder_def (μ ν : Measure ℝ) :
    IsIncreasingConvexOrder μ ν =
      (HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, Monotone f → ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by rfl

@[simp, grind =]
lemma isIncreasingConvexOrder_iff {μ ν : Measure ℝ} :
    IsIncreasingConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, Monotone f → ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by rfl

lemma IsIncreasingConvexOrder.hasFiniteFirstMoment_left {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) : HasFiniteFirstMoment μ := h.1

lemma IsIncreasingConvexOrder.hasFiniteFirstMoment_right {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) : HasFiniteFirstMoment ν := h.2.1

lemma IsIncreasingConvexOrder.integral_le {μ ν : Measure ℝ} (h : IsIncreasingConvexOrder μ ν)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := h.2.2 f hf_mono hf_conv hfμ hfν

/-- Reflexivity of `ProbabilityTheory.IsIncreasingConvexOrder`. -/
lemma IsIncreasingConvexOrder.refl {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) :
    IsIncreasingConvexOrder μ μ := ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

private lemma monotone_of_affine_le_monotone {f : ℝ → ℝ} (hf_mono : Monotone f)
    {L : ℝ →L[ℝ] ℝ} {u : ℝ} (hle : ∀ x : ℝ, L x + u ≤ f x) :
    Monotone (fun x : ℝ ↦ u + L x) := by
  have hL_eq (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  have hL_nn : 0 ≤ L 1 := by
    by_contra hlt; push Not at hlt
    let t : ℝ := min 0 ((f 0 - u + 1) / L 1)
    linarith [hle t, hf_mono (min_le_left 0 ((f 0 - u + 1) / L 1)), hL_eq t,
      (le_div_iff_of_neg hlt).mp (min_le_right 0 ((f 0 - u + 1) / L 1))]
  exact fun x y hxy ↦ by
    dsimp only; rw [hL_eq x, hL_eq y]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hxy hL_nn) u

private lemma integral_le_of_forall_lipschitz_monotone_convexOn {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hlip_le : ∀ (K : ℝ≥0) (g : ℝ → ℝ), Monotone g → ConvexOn ℝ Set.univ g → LipschitzWith K g →
      ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  have hfc : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
  obtain ⟨L, U, hle, hsup⟩ := hf_conv.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let g : ℕ → ℝ → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_mono (N : ℕ) : Monotone (g N) := fun _ y hxy ↦
    (Finset.sup'_le_iff _ _).mpr fun i hi ↦
      (monotone_of_affine_le_monotone hf_mono (hle i) hxy).trans
        (Finset.le_sup' (fun j ↦ U j + L j y) hi)
  have hg_lip (N : ℕ) : LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    lipschitzWith_finset_sup'_affine _ _ U L
  have hg_le (N : ℕ) (x : ℝ) : g N x ≤ f x :=
    (Finset.sup'_le_iff _ _).mpr fun i _ ↦ by have hix : L i x + U i ≤ f x := hle i x; linarith
  have hg_bound (N : ℕ) (x : ℝ) : ‖g N x‖ ≤ ‖g 0 x‖ + ‖f x‖ := by
    have h0 : g 0 x ≤ g N x :=
      Finset.sup'_mono _ (Finset.range_mono (Nat.le_add_left 1 N)) Finset.nonempty_range_add_one
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (g 0 x), abs_nonneg (f x)],
      by linarith [le_abs_self (f x), abs_nonneg (g 0 x), hg_le N x]⟩
  have hg_tendsto (x : ℝ) : Tendsto (fun N ↦ g N x) atTop (𝓝 (f x)) :=
    tendsto_atTop_isLUB (fun _ _ hMN ↦ Finset.sup'_mono _
        (Finset.range_mono (Nat.add_le_add_right hMN 1)) Finset.nonempty_range_add_one)
      ⟨by rintro _ ⟨N, rfl⟩; exact hg_le N x, fun _ hc ↦ by
        rw [← (by simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using
          congrFun hsup x : (⨆ i, U i + L i x) = f x)]
        exact ciSup_le fun i ↦ (Finset.le_sup' (fun j ↦ U j + L j x)
          (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hc (Set.mem_range_self i))⟩
  have h_tend {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ)
      (hfξ : Integrable f ξ) : Tendsto (fun N ↦ ∫ x, g N x ∂ξ) atTop (𝓝 (∫ x, f x ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g 0 x‖ + ‖f x‖)
      (fun N ↦ (hg_lip N).continuous.aestronglyMeasurable)
      ((integrable_finset_sup'_affine hξ _ _ U L).norm.add hfξ.norm)
      (fun N ↦ ae_of_all ξ (hg_bound N)) (ae_of_all ξ hg_tendsto)
  exact le_of_tendsto_of_tendsto (h_tend hμ hfμ) (h_tend hν hfν) (Eventually.of_forall fun N ↦
    hlip_le _ (g N) (hg_mono N) (convexOn_finset_sup'_affine _ _ U L) (hg_lip N))

/-- Transitivity of `ProbabilityTheory.IsIncreasingConvexOrder`. -/
theorem IsIncreasingConvexOrder.trans {μ ν η : Measure ℝ}
    (h₁ : IsIncreasingConvexOrder μ ν) (h₂ : IsIncreasingConvexOrder ν η) :
    IsIncreasingConvexOrder μ η := by
  have := h₁.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := h₁.hasFiniteFirstMoment_right.isProbabilityMeasure
  have := h₂.hasFiniteFirstMoment_right.isProbabilityMeasure
  refine ⟨h₁.hasFiniteFirstMoment_left, h₂.hasFiniteFirstMoment_right,
    fun _ hf_mono hf_conv hfμ hfη ↦ integral_le_of_forall_lipschitz_monotone_convexOn
      h₁.hasFiniteFirstMoment_left.integrable_id h₂.hasFiniteFirstMoment_right.integrable_id
      (fun _ _ hg_mono hg_conv hlip ↦ ?_) hf_mono hf_conv hfμ hfη⟩
  exact (h₁.integral_le hg_mono hg_conv
    (integrable_of_lipschitzWith_of_integrable_id h₁.hasFiniteFirstMoment_left.integrable_id hlip)
    (integrable_of_lipschitzWith_of_integrable_id h₁.hasFiniteFirstMoment_right.integrable_id hlip)
    ).trans (h₂.integral_le hg_mono hg_conv
    (integrable_of_lipschitzWith_of_integrable_id h₁.hasFiniteFirstMoment_right.integrable_id hlip)
    (integrable_of_lipschitzWith_of_integrable_id h₂.hasFiniteFirstMoment_right.integrable_id hlip))

private lemma integral_id_le_of_setIntegral_survivalQuantile_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u in Set.Ioo 0 p, survivalQuantile μ u ≤ ∫ u in Set.Ioo 0 p, survivalQuantile ν u) :
    ∫ y, y ∂μ ≤ ∫ y, y ∂ν := by
  rw [← setIntegral_survivalQuantile_eq_integral μ, ← setIntegral_survivalQuantile_eq_integral ν]
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem (n : ℕ) : r n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨by dsimp [r]; linarith [(div_lt_one hpos).mpr (by linarith : (1 : ℝ) < n + 2)],
      by dsimp [r]; linarith [div_pos zero_lt_one hpos]⟩
  have htend {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      Tendsto (fun n ↦ ∫ u in Set.Ioo 0 (r n), survivalQuantile ξ u) atTop
        (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, survivalQuantile ξ u)) := by
    have heq (n : ℕ) : ∫ u in Set.Ioo 0 (r n), survivalQuantile ξ u =
        ∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioo 0 (r n)).indicator (survivalQuantile ξ) u := by
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (hr_mem n).2.le)]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖survivalQuantile ξ u‖)
      (fun _ ↦ (measurable_survivalQuantile ξ).aestronglyMeasurable.indicator measurableSet_Ioo)
      ((integrableOn_survivalQuantile_iff ξ).mpr hξ).norm
      (fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - u))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : 1 / ((n : ℝ) + 2) < 1 - u := by
      rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' (sub_pos.mpr hu.2)]
      linarith [(Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]
    exact (Set.indicator_of_mem (mem_Ioo.mpr ⟨hu.1, by dsimp [r]; linarith⟩) _).symm
  exact le_of_tendsto_of_tendsto (htend hμ) (htend hν)
    (Eventually.of_forall fun n ↦ hq _ (hr_mem n))

private lemma integral_callHingeApprox_le_of_monotone {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hmean : ∫ y, y ∂μ ≤ ∫ y, y ∂ν)
    (hcall : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x₀ δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∫ y, callHingeApprox f x₀ δ N y ∂μ ≤ ∫ y, callHingeApprox f x₀ δ N y ∂ν := by
  have hint_line {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      Integrable (secantLine f x₀ δ 0) ξ := by
    rw [secantLine_def]
    exact (integrable_const _).add (((hξ : Integrable (fun y : ℝ ↦ y) ξ).sub
      (integrable_const _)).const_mul _)
  have hint_sum {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      Integrable (fun y ↦ ∑ k ∈ Finset.range N,
        (secantSlope f x₀ δ (k + 1) - secantSlope f x₀ δ k) *
          callPayoff (secantNode x₀ δ (k + 1)) y) ξ :=
    integrable_finsetSum _ fun _ _ ↦ (integrable_callPayoff_of_integrable_id hξ _).const_mul _
  simp only [callHingeApprox_apply]
  rw [integral_add (hint_line hμ) (hint_sum hμ), integral_add (hint_line hν) (hint_sum hν)]
  have hs0_nn : 0 ≤ secantSlope f x₀ δ 0 := by
    rw [secantSlope_apply]
    exact div_nonneg (sub_nonneg.mpr
      (hf_mono (by simp only [secantNode_apply]; push_cast; linarith))) hδ.le
  have hline_eval {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      ∫ y, secantLine f x₀ δ 0 y ∂ξ =
        f (secantNode x₀ δ 0) + secantSlope f x₀ δ 0 * ((∫ y, y ∂ξ) - secantNode x₀ δ 0) := by
    have hξ' : Integrable (fun y : ℝ ↦ y) ξ := hξ
    simp only [secantLine_apply]
    rw [integral_add (f := fun _ ↦ f (secantNode x₀ δ 0))
        (g := fun y ↦ secantSlope f x₀ δ 0 * (y - secantNode x₀ δ 0))
        (integrable_const _) ((hξ'.sub (integrable_const _)).const_mul _),
      integral_const_mul, integral_sub (f := fun y ↦ y) (g := fun _ ↦ secantNode x₀ δ 0)
        hξ' (integrable_const _), integral_const, integral_const, probReal_univ, one_smul, one_smul]
  have hslope_mono (k : ℕ) : 0 ≤ secantSlope f x₀ δ (k + 1) - secantSlope f x₀ δ k := by
    have hx0 : secantNode x₀ δ k < secantNode x₀ δ (k + 1) := by
      simp only [secantNode_apply]; push_cast; linarith
    have hx1 : secantNode x₀ δ (k + 1) < secantNode x₀ δ (k + 2) := by
      simp only [secantNode_apply]; push_cast; linarith
    have hsec := hf_conv.secant_mono (a := secantNode x₀ δ (k + 1)) (x := secantNode x₀ δ k)
      (y := secantNode x₀ δ (k + 2)) trivial trivial trivial hx0.ne hx1.ne' (hx0.le.trans hx1.le)
    rw [show secantNode x₀ δ k - secantNode x₀ δ (k + 1) = -δ by
        simp only [secantNode_apply]; push_cast; ring,
      show secantNode x₀ δ (k + 2) - secantNode x₀ δ (k + 1) = δ by
        simp only [secantNode_apply]; push_cast; ring, div_neg, ← neg_div, neg_sub] at hsec
    rw [secantSlope_apply, secantSlope_apply]; exact sub_nonneg.mpr hsec
  rw [integral_finsetSum _ (fun _ _ ↦ (integrable_callPayoff_of_integrable_id hμ _).const_mul _),
    integral_finsetSum _ (fun _ _ ↦ (integrable_callPayoff_of_integrable_id hν _).const_mul _)]
  refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
  · rw [hline_eval hμ, hline_eval hν]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hmean _) hs0_nn) _
  · rw [integral_const_mul, integral_const_mul, ← callPriceMeasure_apply, ← callPriceMeasure_apply]
    exact mul_le_mul_of_nonneg_left (hcall _) (hslope_mono k)

private lemma integral_le_of_callPriceMeasure_le_of_lipschitz {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hcall : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x)
    {K : ℝ≥0} {f : ℝ → ℝ} (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hlip : LipschitzWith K f) : ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  have hmean : ∫ y, y ∂μ ≤ ∫ y, y ∂ν :=
    integral_id_le_of_setIntegral_survivalQuantile_le hμ hν fun p hp ↦ by
      linarith [setIntegral_survivalQuantile_Ioo_le hμ hp.1 hp.2 (survivalQuantile ν p),
        setIntegral_survivalQuantile_Ioo_eq hν hp.1 hp.2, hcall (survivalQuantile ν p)]
  let g : ℕ → ℝ → ℝ := fun n y ↦
    callHingeApprox f (-(n + 1 : ℝ)) (1 / (n + 1 : ℝ)) (2 * (n + 1) ^ 2) y -
      callHingeApprox f (-(n + 1 : ℝ)) (1 / (n + 1 : ℝ)) (2 * (n + 1) ^ 2) 0
  have hδ (n : ℕ) : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have hlip_n (n : ℕ) :=
    lipschitzWith_callHingeApprox (x₀ := -(n + 1 : ℝ)) hf_conv hlip (hδ n) (2 * (n + 1) ^ 2)
  have hg_lip (n : ℕ) : LipschitzWith K (g n) := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa only [g, Real.dist_eq, sub_sub_sub_cancel_right] using (hlip_n n).dist_le_mul y₁ y₂
  have htend {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      Tendsto (fun n ↦ ∫ y, g n y ∂ξ) atTop (𝓝 (∫ y, (f y - f 0) ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ (K : ℝ) * ‖y‖)
      (fun n ↦ (hg_lip n).continuous.aestronglyMeasurable) (hξ.norm.const_mul _)
      (fun n ↦ ae_of_all _ fun y ↦ by
        simpa [Real.dist_eq, show g n 0 = 0 from sub_self _] using (hg_lip n).dist_le_mul y 0)
      (ae_of_all _ fun y ↦
        (tendsto_callHingeApprox hf_conv hlip y).sub (tendsto_callHingeApprox hf_conv hlip 0))
  have hlim_le := le_of_tendsto_of_tendsto (htend hμ) (htend hν) (Eventually.of_forall fun n ↦ by
    dsimp only [g]
    rw [integral_sub (integrable_of_lipschitzWith_of_integrable_id hμ (hlip_n n))
        (integrable_const _),
      integral_sub (integrable_of_lipschitzWith_of_integrable_id hν (hlip_n n))
        (integrable_const _),
      integral_const, integral_const, probReal_univ, probReal_univ]
    exact sub_le_sub_right (integral_callHingeApprox_le_of_monotone (x₀ := -(n + 1 : ℝ))
      hμ hν hmean hcall hf_mono hf_conv (hδ n) (2 * (n + 1) ^ 2)) _)
  rw [integral_sub (integrable_of_lipschitzWith_of_integrable_id hμ hlip) (integrable_const _),
    integral_sub (integrable_of_lipschitzWith_of_integrable_id hν hlip) (integrable_const _),
    integral_const, integral_const, probReal_univ, probReal_univ] at hlim_le
  linarith

private lemma callPriceMeasure_le_of_setIntegral_survivalQuantile_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u in Set.Ioo 0 p, survivalQuantile μ u ≤ ∫ u in Set.Ioo 0 p, survivalQuantile ν u)
    (x : ℝ) : callPriceMeasure μ x ≤ callPriceMeasure ν x := by
  set p := survivalFun μ x
  rcases (survivalFun_nonneg μ x).eq_or_lt with hp_zero | hp_pos
  · rw [callPriceMeasure_eq_setIntegral_survivalFun hμ x,
      setIntegral_eq_zero_of_forall_eq_zero fun t (ht : x < t) ↦
        le_antisymm ((antitone_survivalFun μ ht.le).trans hp_zero.symm.le) (survivalFun_nonneg μ t)]
    exact callPriceMeasure_nonneg ν x
  · rcases (survivalFun_le_one μ x).eq_or_lt with hp_one | hp_lt
    · have hμ_call : callPriceMeasure μ x = (∫ y, y ∂μ) - x := by
        rw [callPriceMeasure_eq_setIntegral_survivalQuantile μ x,
          ← setIntegral_survivalQuantile_eq_integral μ,
          setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦
            callPayoff_of_ge ((lt_survivalQuantile_iff hu.1 hu.2).mpr
              (show _ < survivalFun μ x by
                rw [show survivalFun μ x = 1 from hp_one]; exact hu.2)).le,
          integral_sub ((integrableOn_survivalQuantile_iff μ).mpr hμ)
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_mul]
      calc callPriceMeasure μ x = (∫ y, y ∂μ) - x := hμ_call
        _ ≤ (∫ y, y ∂ν) - x :=
          sub_le_sub_right (integral_id_le_of_setIntegral_survivalQuantile_le hμ hν hq) x
        _ ≤ callPayoff x (∫ y, y ∂ν) := sub_le_callPayoff x _
        _ ≤ callPriceMeasure ν x := callPayoff_integral_le_callPriceMeasure hν x
    · have hμ_call := callPriceMeasure_eq_setIntegral_survivalQuantile_sub hμ hp_pos hp_lt
        (fun _ hu ↦ ((lt_survivalQuantile_iff hu.1 (hu.2.trans hp_lt)).mpr hu.2).le)
        (fun _ hu ↦ (survivalQuantile_le_iff (hp_pos.trans_le hu.1) hu.2).mpr hu.1)
      linarith [hq p ⟨hp_pos, hp_lt⟩, setIntegral_survivalQuantile_Ioo_le hν hp_pos hp_lt x]

/-- **Five-way characterization of increasing convex stochastic order on `ℝ`**: for Borel
probability measures `μ` and `ν` on `ℝ` with integrable identities, `IsIncreasingConvexOrder μ ν`,
Lipschitz monotone convex expectation dominance, call-price dominance, integrated survival-tail
dominance, and upper-quantile integral dominance on `(0, 1)` are equivalent. -/
theorem tfae_isIncreasingConvexOrder_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    List.TFAE [
      IsIncreasingConvexOrder μ ν,
      ∀ (K : ℝ≥0) (f : ℝ → ℝ), Monotone f → ConvexOn ℝ Set.univ f → LipschitzWith K f →
        ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν,
      ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x,
      ∀ x : ℝ, ∫ t in Set.Ioi x, survivalFun μ t ≤ ∫ t in Set.Ioi x, survivalFun ν t,
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∫ u in Set.Ioo 0 p, survivalQuantile μ u ≤ ∫ u in Set.Ioo 0 p, survivalQuantile ν u] := by
  tfae_have 1 → 2 := fun h _ _ hf_mono hf_conv hlip ↦ h.integral_le hf_mono hf_conv
    (integrable_of_lipschitzWith_of_integrable_id hμ hlip)
    (integrable_of_lipschitzWith_of_integrable_id hν hlip)
  tfae_have 2 → 3 := fun h x ↦ by
    rw [callPriceMeasure_apply, callPriceMeasure_apply]
    exact h 1 (callPayoff x) (fun _ _ hle ↦ by
        simp only [callPayoff_apply]; exact max_le_max_right 0 (sub_le_sub_right hle x))
      (convexOn_callPayoff_right x) (lipschitzWith_one_callPayoff_right x)
  tfae_have 3 → 4 := fun h x ↦ by
    rw [← callPriceMeasure_eq_setIntegral_survivalFun hμ x,
      ← callPriceMeasure_eq_setIntegral_survivalFun hν x]; exact h x
  tfae_have 4 → 3 := fun h x ↦ by
    rw [callPriceMeasure_eq_setIntegral_survivalFun hμ x,
      callPriceMeasure_eq_setIntegral_survivalFun hν x]; exact h x
  tfae_have 3 → 5 := fun h p hp ↦ by
    linarith [setIntegral_survivalQuantile_Ioo_le hμ hp.1 hp.2 (survivalQuantile ν p),
      setIntegral_survivalQuantile_Ioo_eq hν hp.1 hp.2, h (survivalQuantile ν p)]
  tfae_have 5 → 3 := fun h x ↦ callPriceMeasure_le_of_setIntegral_survivalQuantile_le hμ hν h x
  tfae_have 3 → 2 := fun h _ _ hf_mono hf_conv hlip ↦
    integral_le_of_callPriceMeasure_le_of_lipschitz hμ hν h hf_mono hf_conv hlip
  tfae_have 2 → 1 := fun h ↦
    ⟨hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ⟩,
      hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν⟩,
      fun _ hf_mono hf_conv hfμ hfν ↦
        integral_le_of_forall_lipschitz_monotone_convexOn hμ hν h hf_mono hf_conv hfμ hfν⟩
  tfae_finish

/-! ### Implication bridges, submartingale couplings, moments, and variance -/

/-- First-order stochastic dominance between measures with finite first moments implies increasing
convex stochastic order. -/
theorem IsStochasticallyDominated.isIncreasingConvexOrder {μ ν : Measure ℝ}
    (h : IsStochasticallyDominated μ ν) (hμ : HasFiniteFirstMoment μ)
    (hν : HasFiniteFirstMoment ν) : IsIncreasingConvexOrder μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact ⟨hμ, hν, fun _ hf_mono _ hfμ hfν ↦
    h.integral_le_of_monotone hf_mono hf_mono.measurable hfμ hfν⟩

/-- Convex stochastic order on `ℝ` implies increasing convex stochastic order. -/
theorem ConvexOrder.isIncreasingConvexOrder {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    IsIncreasingConvexOrder μ ν :=
  ⟨h.hasFiniteFirstMoment_left, h.hasFiniteFirstMoment_right, fun _ _ hf_conv hfμ hfν ↦
    h.integral_le hf_conv (continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)) hfμ hfν⟩

/-- Increasing convex stochastic order together with equal means is equivalent to `ConvexOrder` on
`ℝ`. -/
theorem isIncreasingConvexOrder_and_integral_eq_iff_convexOrder {μ ν : Measure ℝ} :
    (IsIncreasingConvexOrder μ ν ∧ ∫ x, x ∂μ = ∫ y, y ∂ν) ↔ ConvexOrder μ ν := by
  refine ⟨fun ⟨h_icx, hmean⟩ ↦ ?_, fun h ↦ ⟨h.isIncreasingConvexOrder, h.integral_id_eq⟩⟩
  have := h_icx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := h_icx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ := h_icx.hasFiniteFirstMoment_left.integrable_id
  have hν := h_icx.hasFiniteFirstMoment_right.integrable_id
  exact convexOrder_iff_isCallConvexOrder.mpr (isCallConvexOrder_iff.mpr
    ⟨hμ, hν, hmean, ((tfae_isIncreasingConvexOrder_real hμ hν).out 1 3).mp h_icx⟩)

/-- Random variables `X, Y : Ω → ℝ` form a **one-step submartingale coupling** under `P` if `P` is
a finite measure, `X` is measurable, both `X` and `Y` are `P`-integrable, and
`X ≤ᵐ[P] P[Y | MeasurableSpace.comap X _]`. -/
def IsSubmartingaleCoupling {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (X Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
    X ≤ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance]

lemma isSubmartingaleCoupling_def {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (X Y : Ω → ℝ) (P : Measure Ω) :
    IsSubmartingaleCoupling X Y P =
      (IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
        X ≤ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance]) := by rfl

@[simp, grind =]
lemma isSubmartingaleCoupling_iff {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} :
    IsSubmartingaleCoupling X Y P ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
        X ≤ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance] := by rfl

lemma IsSubmartingaleCoupling.isFiniteMeasure {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSubmartingaleCoupling X Y P) : IsFiniteMeasure P := h.1

lemma IsSubmartingaleCoupling.measurable_left {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSubmartingaleCoupling X Y P) : Measurable X := h.2.1

lemma IsSubmartingaleCoupling.integrable_left {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSubmartingaleCoupling X Y P) : Integrable X P := h.2.2.1

lemma IsSubmartingaleCoupling.integrable_right {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSubmartingaleCoupling X Y P) : Integrable Y P := h.2.2.2.1

lemma IsSubmartingaleCoupling.le_ae_condExp {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSubmartingaleCoupling X Y P) :
    X ≤ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance] := h.2.2.2.2

/-- Every real random-variable martingale coupling is a submartingale coupling. -/
theorem IsMartingaleCoupling.isSubmartingaleCoupling {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsMartingaleCoupling X Y P) :
    IsSubmartingaleCoupling X Y P :=
  ⟨h.isFiniteMeasure, h.measurable_left, h.integrable_left, h.integrable_right,
    h.condExp_ae_eq.symm.le⟩

/-- Under a submartingale coupling `(X, Y)`, `∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P`. -/
theorem IsSubmartingaleCoupling.integral_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSubmartingaleCoupling X Y P) :
    ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  exact (integral_mono_ae h.integrable_left integrable_condExp h.le_ae_condExp).trans_eq
    (integral_condExp h.measurable_left.comap_le)

/-- Every one-step submartingale coupling `(X, Y)` on a probability space `(Ω, P)` induces
`IsIncreasingConvexOrder (P.map X) (P.map Y)`. -/
theorem IsSubmartingaleCoupling.isIncreasingConvexOrder_map {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (h : IsSubmartingaleCoupling X Y P) :
    IsIncreasingConvexOrder (P.map X) (P.map Y) := by
  have hX_ae : AEMeasurable X P := h.measurable_left.aemeasurable
  have hY_ae : AEMeasurable Y P := h.integrable_right.aemeasurable
  refine ⟨hasFiniteFirstMoment_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hX_ae).mpr inferInstance,
        (integrable_map_measure aestronglyMeasurable_id hX_ae).mpr h.integrable_left⟩,
    hasFiniteFirstMoment_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hY_ae).mpr inferInstance,
        (integrable_map_measure aestronglyMeasurable_id hY_ae).mpr h.integrable_right⟩,
    fun f hf_mono hf_conv hfX hfY ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
  have hfX' := (integrable_map_measure hfc.aestronglyMeasurable hX_ae).mp hfX
  have hfY' := (integrable_map_measure hfc.aestronglyMeasurable hY_ae).mp hfY
  rw [integral_map hX_ae hfc.aestronglyMeasurable, integral_map hY_ae hfc.aestronglyMeasurable]
  have h_ae : (f ∘ X) ≤ᵐ[P] P[f ∘ Y | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h.le_ae_condExp, hf_conv.map_condExp_le_univ h.measurable_left.comap_le
      hfc.lowerSemicontinuous h.integrable_right hfY'] with _ h1 h2
    exact (hf_mono h1).trans h2
  exact (integral_mono_ae hfX' integrable_condExp h_ae).trans_eq
    (integral_condExp h.measurable_left.comap_le)

/-- Increasing convex order implies ordering of expectations `∫ x, x ∂μ ≤ ∫ y, y ∂ν`. -/
theorem IsIncreasingConvexOrder.integral_id_le {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) : ∫ x, x ∂μ ≤ ∫ y, y ∂ν :=
  h.integral_le monotone_id (convexOn_id convex_univ)
    h.hasFiniteFirstMoment_left.integrable_id h.hasFiniteFirstMoment_right.integrable_id

/-- Positive-part `rpow` moment monotonicity for `1 ≤ p` under `IsIncreasingConvexOrder`. -/
theorem IsIncreasingConvexOrder.integral_max_zero_rpow_le {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) {p : ℝ} (hp : 1 ≤ p)
    (hμp : Integrable (fun x : ℝ ↦ (max x 0) ^ p) μ)
    (hνp : Integrable (fun y : ℝ ↦ (max y 0) ^ p) ν) :
    ∫ x, (max x 0) ^ p ∂μ ≤ ∫ y, (max y 0) ^ p ∂ν := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine h.integral_le (fun _ _ hxy ↦
      Real.rpow_le_rpow (le_max_right _ 0) (max_le_max_right 0 hxy) hp0)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩ hμp hνp
  have hmax_conv : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
    simpa only [smul_eq_mul, Pi.sup_apply, id_eq] using
      ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).2
        (mem_univ x) (mem_univ y) ha hb hab
  simpa only [smul_eq_mul] using (Real.rpow_le_rpow (le_max_right _ 0) hmax_conv hp0).trans
    ((convexOn_rpow hp).2 (le_max_right x 0) (le_max_right y 0) ha hb hab)

/-- Moment monotonicity on `[0, ∞)`: if `μ` and `ν` are supported on `[0, ∞)` and stand in
`IsIncreasingConvexOrder μ ν`, then `∫ x, x ^ p ∂μ ≤ ∫ y, y ^ p ∂ν` for every `p ≥ 1` with
integrable `p`-th moments. -/
theorem IsIncreasingConvexOrder.integral_rpow_le {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {p : ℝ} (hp : 1 ≤ p) (hμp : Integrable (fun x : ℝ ↦ x ^ p) μ)
    (hνp : Integrable (fun y : ℝ ↦ y ^ p) ν) : ∫ x, x ^ p ∂μ ≤ ∫ y, y ^ p ∂ν := by
  have hae {ξ : Measure ℝ} (hξ0 : ξ (Set.Iio 0) = 0) :
      (fun x : ℝ ↦ x ^ p) =ᵐ[ξ] fun x ↦ (max x 0) ^ p :=
    (by rw [ae_iff]; convert hξ0 using 2; ext x; simp : ∀ᵐ x ∂ξ, 0 ≤ x).mono
      fun _ hx ↦ by dsimp only; rw [max_eq_left hx]
  rw [integral_congr_ae (hae hμ0), integral_congr_ae (hae hν0)]
  exact h.integral_max_zero_rpow_le hp (hμp.congr (hae hμ0)) (hνp.congr (hae hν0))

/-- Equal-mean variance comparison: if `IsIncreasingConvexOrder μ ν` holds with equal means and
finite second moments (`MemLp id 2 μ`, `MemLp id 2 ν`), then `Var[id; μ] ≤ Var[id; ν]`. -/
theorem IsIncreasingConvexOrder.variance_le_of_integral_eq {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) (hmean : ∫ x, x ∂μ = ∫ y, y ∂ν)
    (hμ2 : MemLp (id : ℝ → ℝ) 2 μ) (hν2 : MemLp (id : ℝ → ℝ) 2 ν) :
    Var[id; μ] ≤ Var[id; ν] := by
  have := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hcx := isIncreasingConvexOrder_and_integral_eq_iff_convexOrder.mp ⟨h, hmean⟩
  set m : ℝ := ∫ x, x ∂μ
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x - m) ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hb1 : b = 1 - a := by linarith
      subst hb1; simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  rw [variance_eq_integral aemeasurable_id, variance_eq_integral aemeasurable_id]
  change ∫ x, (x - m) ^ 2 ∂μ ≤ ∫ y, (y - ∫ z, z ∂ν) ^ 2 ∂ν
  rw [← hmean]
  exact hcx.integral_le hconv (by fun_prop)
    (hμ2.sub (memLp_const m)).integrable_sq (hν2.sub (memLp_const m)).integrable_sq

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Ordered Dirac masses `a ≤ b` satisfy `IsIncreasingConvexOrder`. -/
theorem isIncreasingConvexOrder_dirac_of_le {a b : ℝ} (hab : a ≤ b) :
    IsIncreasingConvexOrder (Measure.dirac a) (Measure.dirac b) :=
  (isStochasticallyDominated_dirac_of_le hab).isIncreasingConvexOrder
    (hasFiniteFirstMoment_dirac a) (hasFiniteFirstMoment_dirac b)

/-- Reverse-ordered Dirac masses `b < a` fail `IsIncreasingConvexOrder`. -/
theorem not_isIncreasingConvexOrder_dirac_of_lt {a b : ℝ} (hab : b < a) :
    ¬ IsIncreasingConvexOrder (Measure.dirac a) (Measure.dirac b) := fun h ↦ by
  have hle := h.integral_id_le; simp only [integral_dirac] at hle; linarith

/-- Strict non-vacuity witness for `ProbabilityTheory.IsIncreasingConvexOrder`. -/
theorem exists_ne_isIncreasingConvexOrder :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≠ ν ∧ IsIncreasingConvexOrder μ ν :=
  ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance,
    fun h ↦ by have hv := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) h; simp at hv,
    isIncreasingConvexOrder_dirac_of_le zero_le_one⟩

/-- Non-tautology witness for `ProbabilityTheory.IsIncreasingConvexOrder`. -/
theorem exists_not_isIncreasingConvexOrder :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsIncreasingConvexOrder μ ν :=
  ⟨Measure.dirac 1, Measure.dirac 0, inferInstance, inferInstance,
    not_isIncreasingConvexOrder_dirac_of_lt zero_lt_one⟩

/-- Constant random variables `a ≤ b` form a submartingale coupling under any finite measure. -/
theorem isSubmartingaleCoupling_const_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {a b : ℝ} (hab : a ≤ b) :
    IsSubmartingaleCoupling (fun _ : Ω ↦ a) (fun _ : Ω ↦ b) P := by
  refine ⟨inferInstance, measurable_const, integrable_const a, integrable_const b, ?_⟩
  rw [condExp_const measurable_const.comap_le b]; exact ae_of_all P fun _ ↦ hab

/-- Non-tautology witness for `ProbabilityTheory.IsSubmartingaleCoupling`. -/
theorem not_isSubmartingaleCoupling_const_one_zero :
    ¬ IsSubmartingaleCoupling (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (Measure.dirac 0) :=
  fun h ↦ by have hle := h.integral_le; simp only [integral_dirac] at hle; linarith

/-- Strict non-vacuity witness for `ProbabilityTheory.IsSubmartingaleCoupling`. -/
theorem exists_ne_isSubmartingaleCoupling :
    ∃ (X Y : ℝ → ℝ) (P : Measure ℝ),
      IsProbabilityMeasure P ∧ X ≠ Y ∧ IsSubmartingaleCoupling X Y P :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, Measure.dirac 0, inferInstance, fun h ↦ zero_ne_one (congrFun h 0),
    isSubmartingaleCoupling_const_of_le (Measure.dirac 0) zero_le_one⟩

/-- Existential non-tautology witness for `ProbabilityTheory.IsSubmartingaleCoupling`. -/
theorem exists_not_isSubmartingaleCoupling :
    ∃ (X Y : ℝ → ℝ) (P : Measure ℝ), IsProbabilityMeasure P ∧ ¬ IsSubmartingaleCoupling X Y P :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, Measure.dirac 0, inferInstance, not_isSubmartingaleCoupling_const_one_zero⟩

end IncreasingConvexOrder

end ProbabilityTheory
