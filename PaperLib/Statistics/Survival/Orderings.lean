module

public import PaperLib.Statistics.Survival.MonotoneHazard
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Mean Residual Life Aging, Stochastic Orders, and Survival-Functional Bridges

Mean residual life aging classes (`IsIMRL`, `IsDMRL`), stochastic orders (`StochOrderLe`,
`MrlOrderLe`, `HazardRateLe`, `DispersiveLe`), Shaked--Shanthikumar dispersive-order bridges from
hazard-rate ordering under decreasing failure rate, mean residual life inversion and uniqueness,
and Tonelli quantile--MRL and dispersive-order comparison theorems for survival functionals.

## Main declarations

- `ProbabilityTheory.IsIMRL`, `ProbabilityTheory.IsDMRL`: increasing and decreasing mean residual
  life aging classes on `Measure ℝ`, with `isDMRL_of_isIFR`, `isIMRL_of_isDFR`, exponential,
  uniform, and two-exponential mixture separation witnesses.
- `ProbabilityTheory.StochOrderLe`, `ProbabilityTheory.MrlOrderLe`,
  `ProbabilityTheory.HazardRateLe`, `ProbabilityTheory.DispersiveLe`: usual stochastic, mean
  residual life, hazard-rate, and dispersive orders on `Measure ℝ`, with hierarchy implications
  (`stochOrderLe_of_hazardRateLe`, `mrlOrderLe_of_hazardRateLe`).
- `ProbabilityTheory.dispersiveLe_of_hazardRateLe_of_isDFR_left`,
  `ProbabilityTheory.dispersiveLe_of_hazardRateLe_of_isDFR_right`: Shaked--Shanthikumar Theorem
  3.B.20 bridges from hazard-rate ordering and DFR aging to dispersive ordering.
- `ProbabilityTheory.hasDerivAt_integral_survivalFun_Ioi`,
  `ProbabilityTheory.survivalFun_eq_div_mul_exp_neg_integral_inv_meanResidualLife`,
  `ProbabilityTheory.eq_of_meanResidualLife_eq`,
  `ProbabilityTheory.eq_expMeasure_of_meanResidualLife_const`: MRL derivative, inversion, and
  uniqueness theorems.
- `ProbabilityTheory.lintegral_tsallis_survivalFun_eq_quantile_mrl`,
  `ProbabilityTheory.integral_tsallis_survivalFun_eq_quantile_mrl`,
  `ProbabilityTheory.integral_tsallis_survivalFun_eq_quantile_one_sub_mrl`,
  `ProbabilityTheory.lintegral_comp_survivalFun_le_of_dispersiveLe`,
  `ProbabilityTheory.integral_comp_survivalFun_le_of_dispersiveLe`: Tonelli quantile--MRL
  identities for cumulative residual Tsallis functionals and dispersive-order comparison for
  concave survival functionals.

## References

* Krzysztof J. Szajowski, Małgorzata Średnicka, *Operation comfort vs. the importance of system
  components*, arXiv:2101.08205 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Private integration helpers -/

section PrivateHelpers

private theorem setLIntegral_Ioi_shift_ord (g : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ u in Set.Ioi t, g u = ∫⁻ v in Set.Ioi (0 : ℝ), g (t + v) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self
      (fun v ↦ (Set.Ioi (0 : ℝ)).indicator (fun v ↦ g (t + v)) v) (-t)]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Set.Ioi t
  · have hu0 : -t + u ∈ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, add_neg_cancel_left]
  · have hu0 : -t + u ∉ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hu ⊢; linarith
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu0]

private theorem setIntegral_survivalFun_Ioi_shift_ord (μ : Measure ℝ) (t : ℝ) :
    ∫ u in Set.Ioi t, survivalFun μ u = ∫ v in Set.Ioi (0 : ℝ), survivalFun μ (t + v) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self
      (fun v ↦ (Set.Ioi (0 : ℝ)).indicator (fun v ↦ survivalFun μ (t + v)) v) (-t)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioi t
  · have hu0 : -t + u ∈ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, add_neg_cancel_left]
  · have hu0 : -t + u ∉ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hu ⊢; linarith
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu0]

private theorem integrableOn_survivalFun_add_Ioi_zero_ord {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (t : ℝ) :
    IntegrableOn (fun v ↦ survivalFun μ (t + v)) (Set.Ioi 0) := by
  have hmeas : Measurable fun v : ℝ ↦ survivalFun μ (t + v) :=
    (measurable_survivalFun μ).comp (measurable_const.add measurable_id)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all _ fun v ↦ survivalFun_nonneg μ (t + v)),
    ← setLIntegral_Ioi_shift_ord (fun u ↦ ENNReal.ofReal (survivalFun μ u)) t]
  exact (lintegral_ofReal_ne_top_iff_integrable (measurable_survivalFun μ).aestronglyMeasurable
    (ae_of_all _ fun u ↦ survivalFun_nonneg μ u)).mpr (integrableOn_survivalFun_Ioi hint t)

private theorem meanResidualLife_eq_integral_div_shift (μ : Measure ℝ) (t : ℝ) :
    meanResidualLife μ t = ∫ v in Set.Ioi (0 : ℝ), survivalFun μ (t + v) / survivalFun μ t := by
  rw [meanResidualLife_def, setIntegral_survivalFun_Ioi_shift_ord, integral_div]

private theorem intervalIntegrable_survivalFun (μ : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (survivalFun μ) volume a b :=
  ⟨integrableOn_survivalFun_Ioc μ a b, integrableOn_survivalFun_Ioc μ b a⟩

private theorem integrable_id_expMeasure_ord {r : ℝ} (hr : 0 < r) :
    Integrable id (expMeasure r) :=
  (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ pow_one x)

private theorem survivalFun_uniformMeasure {a b : ℝ} (hab : a < b) (x : ℝ) :
    survivalFun (TauCeti.Probability.uniformMeasure a b) x =
      if x ≤ a then 1 else if b ≤ x then 0 else (b - x) / (b - a) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hab]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring

private theorem meanResidualLife_uniformMeasure {a b t : ℝ} (hab : a < b) (ht : t < b) :
    meanResidualLife (TauCeti.Probability.uniformMeasure a b) t =
      if t ≤ a then (a + b) / 2 - t else (b - t) / 2 := by
  let μ := TauCeti.Probability.uniformMeasure a b
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint : Integrable id μ :=
    TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  have hS := survivalFun_uniformMeasure hab
  have hzero : ∫ u in Set.Ioi b, survivalFun μ u = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      rw [hS, ite_eq_right (not_le.mpr (hab.trans hu)), ite_eq_left (mem_Ioi.mp hu).le]
  have hsplit : ∫ u in Set.Ioi t, survivalFun μ u = ∫ u in t..b, survivalFun μ u := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ t b) (integrableOn_survivalFun_Ioi hint b),
      hzero, add_zero, intervalIntegral.integral_of_le ht.le]
  have hlin : ∀ c, a ≤ c → c ≤ b →
      ∫ u in c..b, survivalFun μ u = (b - c) ^ 2 / (2 * (b - a)) := fun c hca hcb ↦ by
    have hcongr : ∫ u in c..b, survivalFun μ u = ∫ u in c..b, (b - u) / (b - a) := by
      rw [intervalIntegral.integral_of_le hcb, intervalIntegral.integral_of_le hcb]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hua : ¬ u ≤ a := not_le.mpr (hca.trans_lt hu.1)
      by_cases hub : b ≤ u
      · rw [le_antisymm hu.2 hub, hS, ite_eq_right (not_le.mpr hab), ite_eq_left le_rfl]; simp
      · rw [hS, ite_eq_right hua, ite_eq_right hub]
    have hsub : IntervalIntegrable (fun x : ℝ ↦ x) volume c b :=
      continuous_id.intervalIntegrable c b
    rw [hcongr, intervalIntegral.integral_div, intervalIntegral.integral_sub
      intervalIntegrable_const hsub, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]; field_simp; ring
  rw [meanResidualLife_def, hsplit]
  by_cases hta : t ≤ a
  · rw [ite_eq_left hta, hS, ite_eq_left hta, div_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_survivalFun μ t a) (intervalIntegrable_survivalFun μ a b),
      hlin a le_rfl hab.le, intervalIntegral.integral_of_le hta]
    have hconst : ∫ u in Set.Ioc t a, survivalFun μ u = a - t := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hS, ite_eq_left hu.2]]
      simp [Real.volume_real_Ioc_of_le hta]
    rw [hconst]; field_simp; ring
  · rw [ite_eq_right hta, hS, ite_eq_right hta, ite_eq_right (not_le.mpr ht),
      hlin t (not_le.mp hta).le ht.le]
    field_simp

end PrivateHelpers

/-! ### Mean residual life aging classes `IsIMRL` and `IsDMRL` -/

section MrlAgingClasses

/-- Increasing mean residual life (IMRL) aging class: $m_\mu$ is monotone nondecreasing on
$\{t \ge 0 : S_\mu(t) > 0\}$. -/
class IsIMRL (μ : Measure ℝ) : Prop where
  /-- Monotonicity of `meanResidualLife μ` on `{t | 0 ≤ t ∧ 0 < survivalFun μ t}`. -/
  monotoneOn_meanResidualLife :
    MonotoneOn (meanResidualLife μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}

/-- Decreasing mean residual life (DMRL) aging class: $m_\mu$ is antitone nonincreasing on
$\{t \ge 0 : S_\mu(t) > 0\}$. -/
class IsDMRL (μ : Measure ℝ) : Prop where
  /-- Antitonicity of `meanResidualLife μ` on `{t | 0 ≤ t ∧ 0 < survivalFun μ t}`. -/
  antitoneOn_meanResidualLife :
    AntitoneOn (meanResidualLife μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}

/-- Characterization of `IsIMRL μ` by monotonicity of `meanResidualLife μ` on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}`. -/
@[simp, grind =]
theorem isIMRL_iff {μ : Measure ℝ} :
    IsIMRL μ ↔ MonotoneOn (meanResidualLife μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
  ⟨fun h ↦ h.monotoneOn_meanResidualLife, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsDMRL μ` by antitonicity of `meanResidualLife μ` on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}`. -/
@[simp, grind =]
theorem isDMRL_iff {μ : Measure ℝ} :
    IsDMRL μ ↔ AntitoneOn (meanResidualLife μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
  ⟨fun h ↦ h.antitoneOn_meanResidualLife, fun h ↦ ⟨h⟩⟩

/-- Pointwise monotonicity of `meanResidualLife` under `[IsIMRL μ]`. -/
theorem meanResidualLife_le_of_isIMRL (μ : Measure ℝ) [IsIMRL μ] {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht_pos : 0 < survivalFun μ t) :
    meanResidualLife μ s ≤ meanResidualLife μ t :=
  IsIMRL.monotoneOn_meanResidualLife
    ⟨hs, ht_pos.trans_le (antitone_survivalFun μ hst)⟩ ⟨hs.trans hst, ht_pos⟩ hst

/-- Pointwise antitonicity of `meanResidualLife` under `[IsDMRL μ]`. -/
theorem meanResidualLife_le_of_isDMRL (μ : Measure ℝ) [IsDMRL μ] {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht_pos : 0 < survivalFun μ t) :
    meanResidualLife μ t ≤ meanResidualLife μ s :=
  IsDMRL.antitoneOn_meanResidualLife
    ⟨hs, ht_pos.trans_le (antitone_survivalFun μ hst)⟩ ⟨hs.trans hst, ht_pos⟩ hst

/-- Every integrable `IsIFR` probability measure is `IsDMRL`. -/
theorem isDMRL_of_isIFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsIFR μ]
    (hint : Integrable id μ) : IsDMRL μ := by
  rw [isDMRL_iff]; intro s hs t ht hst
  rw [meanResidualLife_eq_integral_div_shift μ t, meanResidualLife_eq_integral_div_shift μ s]
  exact setIntegral_mono_on ((integrableOn_survivalFun_add_Ioi_zero_ord hint t).div_const _)
    ((integrableOn_survivalFun_add_Ioi_zero_ord hint s).div_const _) measurableSet_Ioi
    fun v (hv : 0 < v) ↦ (isIFR_iff_antitoneOn_div.mp ‹IsIFR μ›) hv.le hs ht hst

/-- Every integrable `IsDFR` probability measure with `0 < survivalFun μ 0` is `IsIMRL`. -/
theorem isIMRL_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsDFR μ]
    (hint : Integrable id μ) (h0 : 0 < survivalFun μ 0) : IsIMRL μ := by
  rw [isIMRL_iff]; intro s hs t ht hst
  rw [meanResidualLife_eq_integral_div_shift μ s, meanResidualLife_eq_integral_div_shift μ t]
  exact setIntegral_mono_on ((integrableOn_survivalFun_add_Ioi_zero_ord hint s).div_const _)
    ((integrableOn_survivalFun_add_Ioi_zero_ord hint t).div_const _) measurableSet_Ioi
    fun v (hv : 0 < v) ↦ ((isDFR_iff_monotoneOn_div h0).mp ‹IsDFR μ›).2 hv.le hs.1 ht.1 hst

/-- Every positive-rate exponential law is IMRL (constant-MRL boundary `IsIMRL ∧ IsDMRL`). -/
theorem isIMRL_expMeasure {r : ℝ} (hr : 0 < r) : IsIMRL (expMeasure r) :=
  isIMRL_iff.mpr fun _ hs _ ht _ ↦ by
    rw [meanResidualLife_expMeasure hr hs.1, meanResidualLife_expMeasure hr ht.1]

/-- Every positive-rate exponential law is DMRL (constant-MRL boundary `IsIMRL ∧ IsDMRL`). -/
theorem isDMRL_expMeasure {r : ℝ} (hr : 0 < r) : IsDMRL (expMeasure r) :=
  isDMRL_iff.mpr fun _ hs _ ht _ ↦ by
    rw [meanResidualLife_expMeasure hr hs.1, meanResidualLife_expMeasure hr ht.1]

/-- Any uniform law on `(a, b]` with `a < b` is DMRL. -/
theorem isDMRL_uniformMeasure_Ioc {a b : ℝ} (hab : a < b) :
    IsDMRL (TauCeti.Probability.uniformMeasure a b) := by
  rw [isDMRL_iff]; intro s hs t ht hst
  have hlt_b : ∀ {x : ℝ}, 0 < survivalFun (TauCeti.Probability.uniformMeasure a b) x → x < b :=
    fun {x} hx ↦ by
      by_contra hbx
      refine hx.ne' ?_
      rw [survivalFun_uniformMeasure hab,
        ite_eq_right (not_le.mpr (hab.trans_le (not_lt.mp hbx))), ite_eq_left (not_lt.mp hbx)]
  rw [meanResidualLife_uniformMeasure hab (hlt_b ht.2),
    meanResidualLife_uniformMeasure hab (hlt_b hs.2)]
  by_cases hsa : s ≤ a
  · by_cases hta : t ≤ a
    · rw [ite_eq_left hta, ite_eq_left hsa]; linarith
    · rw [ite_eq_right hta, ite_eq_left hsa]; linarith
  · rw [ite_eq_right (fun h ↦ hsa (hst.trans h)), ite_eq_right hsa]; linarith

/-- Any uniform law on `(0, a]` with `0 < a` is DMRL. -/
theorem isDMRL_uniformMeasure {a : ℝ} (ha : 0 < a) :
    IsDMRL (TauCeti.Probability.uniformMeasure 0 a) :=
  isDMRL_uniformMeasure_Ioc ha

/-- No uniform law on `(0, a]` with `0 < a` is IMRL. -/
theorem not_isIMRL_uniformMeasure {a : ℝ} (ha : 0 < a) :
    ¬ IsIMRL (TauCeti.Probability.uniformMeasure 0 a) := fun h ↦ by
  have hS : 0 < survivalFun (TauCeti.Probability.uniformMeasure 0 a) (a / 2) := by
    rw [survivalFun_uniformMeasure ha, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact div_pos (by linarith) (by linarith)
  have hle := meanResidualLife_le_of_isIMRL _ (s := 0) (t := a / 2) le_rfl (by linarith) hS
  rw [meanResidualLife_uniformMeasure ha ha, meanResidualLife_uniformMeasure ha (by linarith),
    ite_eq_left le_rfl, ite_eq_right (by linarith)] at hle
  linarith

/-- The equal-weight two-exponential mixture `twoExpMixture` is IMRL. -/
instance isIMRL_twoExpMixture : IsIMRL twoExpMixture := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  have hint : Integrable id twoExpMixture := by
    rw [twoExpMixture_def]
    exact ((integrable_id_expMeasure_ord one_pos).smul_measure (by simp)).add_measure
      ((integrable_id_expMeasure_ord two_pos).smul_measure (by simp))
  exact isIMRL_of_isDFR hint (by rw [survivalFun_twoExpMixture_of_nonneg le_rfl]; norm_num)

/-- The equal-weight two-exponential mixture `twoExpMixture` is *not* DMRL. -/
theorem not_isDMRL_twoExpMixture : ¬ IsDMRL twoExpMixture := fun h ↦ by
  have hint_exp : ∀ {r t : ℝ}, 0 < r → 0 ≤ t →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-r * u)) (Set.Ioi t) ∧
        ∫ u in Set.Ioi t, Real.exp (-r * u) = Real.exp (-r * t) / r := fun {r t} hr ht ↦ by
    let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have hcongr : Set.EqOn (survivalFun (expMeasure r)) (fun u ↦ Real.exp (-r * u)) (Set.Ioi t) :=
      fun u hu ↦ survivalFun_expMeasure_of_nonneg hr (ht.trans (mem_Ioi.mp hu).le)
    refine ⟨(integrableOn_survivalFun_Ioi (integrable_id_expMeasure_ord hr) t).congr_fun
      hcongr measurableSet_Ioi, ?_⟩
    have hm := meanResidualLife_expMeasure hr ht
    rw [meanResidualLife_def, survivalFun_expMeasure_of_nonneg hr ht,
      setIntegral_congr_fun measurableSet_Ioi hcongr] at hm
    have hmul := congrArg (· * Real.exp (-r * t)) hm
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
    linarith [mul_comm r⁻¹ (Real.exp (-r * t)), div_eq_mul_inv (Real.exp (-r * t)) r]
  have hmrl : ∀ t ≥ 0, meanResidualLife twoExpMixture t =
      (Real.exp (-t) + Real.exp (-2 * t) / 2) / (Real.exp (-t) + Real.exp (-2 * t)) := fun t ht ↦ by
    rw [meanResidualLife_def, survivalFun_twoExpMixture_of_nonneg ht,
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
        survivalFun_twoExpMixture_of_nonneg (ht.trans (mem_Ioi.mp hu).le)]
    have ⟨hi1, he1⟩ := hint_exp one_pos ht
    have ⟨hi2, he2⟩ := hint_exp two_pos ht
    simp only [neg_one_mul, div_one] at hi1 he1
    rw [integral_div, integral_add hi1 hi2, he1, he2]; field_simp
  have hle := meanResidualLife_le_of_isDMRL twoExpMixture (s := 0) (t := 1) le_rfl zero_le_one
    (by rw [survivalFun_twoExpMixture_of_nonneg zero_le_one]; positivity)
  rw [hmrl 0 le_rfl, hmrl 1 zero_le_one] at hle
  simp only [neg_zero, mul_zero, Real.exp_zero, mul_one] at hle
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [show Real.exp (-2) = Real.exp (-1) ^ 2 by rw [← Real.exp_natCast_mul]; congr 1; ring] at hle
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1 + 1)] at hle
  nlinarith

/-- Strict separation witness: a probability measure on `[0, ∞)` that is DMRL and not IMRL. -/
theorem exists_isDMRL_and_not_isIMRL :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsDMRL μ ∧ ¬ IsIMRL μ := by
  refine ⟨TauCeti.Probability.uniformMeasure 0 1,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one, ?_,
    isDMRL_uniformMeasure zero_lt_one, not_isIMRL_uniformMeasure zero_lt_one⟩
  rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]; simp

/-- Strict separation witness: a probability measure on `[0, ∞)` that is IMRL and not DMRL. -/
theorem exists_isIMRL_and_not_isDMRL :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsIMRL μ ∧ ¬ IsDMRL μ :=
  ⟨twoExpMixture, inferInstance, twoExpMixture_Iio_zero, inferInstance, not_isDMRL_twoExpMixture⟩

end MrlAgingClasses

/-! ### Stochastic, mean residual life, hazard-rate, and dispersive orders -/

section StochasticOrders

/-- Usual first-order stochastic dominance: $S_\mu(t) \le S_\nu(t)$ for all $t \in \mathbb{R}$. -/
def StochOrderLe (μ ν : Measure ℝ) : Prop :=
  ∀ t : ℝ, survivalFun μ t ≤ survivalFun ν t

/-- Definitional expansion of `StochOrderLe`. -/
theorem stochOrderLe_def {μ ν : Measure ℝ} :
    StochOrderLe μ ν ↔ ∀ t : ℝ, survivalFun μ t ≤ survivalFun ν t := Iff.rfl

/-- Characterization of `StochOrderLe μ ν` by pointwise survival dominance. -/
@[simp, grind =]
theorem stochOrderLe_iff {μ ν : Measure ℝ} :
    StochOrderLe μ ν ↔ ∀ t : ℝ, survivalFun μ t ≤ survivalFun ν t := Iff.rfl

/-- `StochOrderLe` is reflexive. -/
theorem stochOrderLe_refl (μ : Measure ℝ) : StochOrderLe μ μ := fun _ ↦ le_rfl

/-- `StochOrderLe` is transitive. -/
theorem stochOrderLe_trans {μ ν ρ : Measure ℝ} (h₁ : StochOrderLe μ ν) (h₂ : StochOrderLe ν ρ) :
    StochOrderLe μ ρ := fun t ↦ (h₁ t).trans (h₂ t)

/-- `StochOrderLe μ ν` is equivalent to reversed pointwise CDF inequality `cdf ν ≤ cdf μ`. -/
theorem stochOrderLe_iff_cdf_le {μ ν : Measure ℝ} :
    StochOrderLe μ ν ↔ ∀ t : ℝ, cdf ν t ≤ cdf μ t :=
  forall_congr' fun t ↦ by rw [survivalFun_def, survivalFun_def, sub_le_sub_iff_left]

/-- Strassen coupling characterization of `StochOrderLe` for real probability measures. -/
theorem stochOrderLe_iff_exists_isCoupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    StochOrderLe μ ν ↔ ∃ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.1 ≤ z.2 :=
  (exists_isCoupling_ae_fst_le_snd_iff_survivalFun_le μ ν).symm

/-- Quantile characterization of `StochOrderLe`: interior quantiles are ordered pointwise. -/
theorem stochOrderLe_iff_quantile_le {μ ν : Measure ℝ} :
    StochOrderLe μ ν ↔ ∀ u : ℝ, 0 < u → u < 1 → μ.quantile u ≤ ν.quantile u := by
  rw [stochOrderLe_iff_cdf_le, Measure.cdf_le_iff_quantile_le]

/-- Mean residual life order: at every $t \ge 0$ with $S_\mu(t) > 0$, one has $S_\nu(t) > 0$ and
$m_\mu(t) \le m_\nu(t)$. -/
def MrlOrderLe (μ ν : Measure ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → 0 < survivalFun μ t →
    0 < survivalFun ν t ∧ meanResidualLife μ t ≤ meanResidualLife ν t

/-- Definitional expansion of `MrlOrderLe`. -/
theorem mrlOrderLe_def {μ ν : Measure ℝ} :
    MrlOrderLe μ ν ↔ ∀ t : ℝ, 0 ≤ t → 0 < survivalFun μ t →
      0 < survivalFun ν t ∧ meanResidualLife μ t ≤ meanResidualLife ν t := Iff.rfl

/-- Characterization of `MrlOrderLe μ ν`. -/
@[simp, grind =]
theorem mrlOrderLe_iff {μ ν : Measure ℝ} :
    MrlOrderLe μ ν ↔ ∀ t : ℝ, 0 ≤ t → 0 < survivalFun μ t →
      0 < survivalFun ν t ∧ meanResidualLife μ t ≤ meanResidualLife ν t := Iff.rfl

/-- `MrlOrderLe` is reflexive. -/
theorem mrlOrderLe_refl (μ : Measure ℝ) : MrlOrderLe μ μ := fun _ _ ht ↦ ⟨ht, le_rfl⟩

/-- `MrlOrderLe` is transitive. -/
theorem mrlOrderLe_trans {μ ν ρ : Measure ℝ} (h₁ : MrlOrderLe μ ν) (h₂ : MrlOrderLe ν ρ) :
    MrlOrderLe μ ρ := fun t ht hμ ↦
  let ⟨hν, hle₁⟩ := h₁ t ht hμ
  let ⟨hρ, hle₂⟩ := h₂ t ht hν
  ⟨hρ, hle₁.trans hle₂⟩

/-- Division-free hazard-rate order on `[0, ∞)`: $S_\mu(t) S_\nu(s) \le S_\mu(s) S_\nu(t)$ for
all $0 \le s \le t$. -/
def HazardRateLe (μ ν : Measure ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → survivalFun μ t * survivalFun ν s ≤ survivalFun μ s * survivalFun ν t

/-- Definitional expansion of `HazardRateLe`. -/
theorem hazardRateLe_def {μ ν : Measure ℝ} :
    HazardRateLe μ ν ↔ ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      survivalFun μ t * survivalFun ν s ≤ survivalFun μ s * survivalFun ν t := Iff.rfl

/-- Characterization of `HazardRateLe μ ν`. -/
@[simp, grind =]
theorem hazardRateLe_iff {μ ν : Measure ℝ} :
    HazardRateLe μ ν ↔ ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      survivalFun μ t * survivalFun ν s ≤ survivalFun μ s * survivalFun ν t := Iff.rfl

/-- `HazardRateLe` is reflexive. -/
theorem hazardRateLe_refl (μ : Measure ℝ) : HazardRateLe μ μ := fun _ _ _ _ ↦ by rw [mul_comm]

/-- `HazardRateLe` is transitive whenever `0 < survivalFun ν t` on the support of `μ` on `[0, ∞)`.
-/
theorem hazardRateLe_trans {μ ν ρ : Measure ℝ} (h₁ : HazardRateLe μ ν) (h₂ : HazardRateLe ν ρ)
    (hν : ∀ t ≥ 0, 0 < survivalFun μ t → 0 < survivalFun ν t) : HazardRateLe μ ρ := by
  intro s t hs hst
  rcases (survivalFun_nonneg μ t).eq_or_lt with hμt0 | hμt_pos
  · rw [← hμt0, zero_mul]; exact mul_nonneg (survivalFun_nonneg μ s) (survivalFun_nonneg ρ t)
  · have hνt : 0 < survivalFun ν t := hν t (hs.trans hst) hμt_pos
    have hνs : 0 < survivalFun ν s := hνt.trans_le (antitone_survivalFun ν hst)
    refine le_of_mul_le_mul_right ?_ (mul_pos hνs hνt)
    calc (survivalFun μ t * survivalFun ρ s) * (survivalFun ν s * survivalFun ν t)
        = (survivalFun μ t * survivalFun ν s) * (survivalFun ν t * survivalFun ρ s) := by ring
      _ ≤ (survivalFun μ s * survivalFun ν t) * (survivalFun ν s * survivalFun ρ t) :=
          mul_le_mul (h₁ hs hst) (h₂ hs hst)
            (mul_nonneg (survivalFun_nonneg ν t) (survivalFun_nonneg ρ s))
            (mul_nonneg (survivalFun_nonneg μ s) (survivalFun_nonneg ν t))
      _ = (survivalFun μ s * survivalFun ρ t) * (survivalFun ν s * survivalFun ν t) := by ring

/-- Survival-ratio characterization of `HazardRateLe` when `0 < survivalFun ν 0`. -/
theorem hazardRateLe_iff_monotoneOn_div {μ ν : Measure ℝ} (hν0 : 0 < survivalFun ν 0) :
    HazardRateLe μ ν ↔
      (∀ t ≥ 0, 0 < survivalFun μ t → 0 < survivalFun ν t) ∧
        MonotoneOn (fun t ↦ survivalFun ν t / survivalFun μ t)
          {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := by
  constructor
  · intro h
    refine ⟨fun t ht hμt ↦ pos_of_mul_pos_right ((mul_pos hμt hν0).trans_le (h le_rfl ht))
      (survivalFun_nonneg μ 0), fun s hs t ht hst ↦
      (div_le_div_iff₀ hs.2 ht.2).mpr (by simpa [mul_comm] using h hs.1 hst)⟩
  · rintro ⟨_, hmono⟩ s t hs hst
    rcases (survivalFun_nonneg μ t).eq_or_lt with hμt0 | hμt_pos
    · rw [← hμt0, zero_mul]; exact mul_nonneg (survivalFun_nonneg μ s) (survivalFun_nonneg ν t)
    · have hμs : 0 < survivalFun μ s := hμt_pos.trans_le (antitone_survivalFun μ hst)
      linarith [(div_le_div_iff₀ hμs hμt_pos).mp (hmono ⟨hs, hμs⟩ ⟨hs.trans hst, hμt_pos⟩ hst)]

/-- Hazard-rate ordering implies usual stochastic dominance for laws on `[0, ∞)` with unit
initial survival. -/
theorem stochOrderLe_of_hazardRateLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hSμ0 : survivalFun μ 0 = 1) (hSν0 : survivalFun ν 0 = 1) (h : HazardRateLe μ ν) :
    StochOrderLe μ ν := fun t ↦ by
  rcases le_or_gt 0 t with ht | ht
  · have h0 := h (s := 0) (t := t) le_rfl ht; rwa [hSμ0, hSν0, mul_one, one_mul] at h0
  · rw [survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hμ0),
      survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hν0)]

/-- Hazard-rate ordering implies mean residual life ordering under finite first moments and
`0 < survivalFun ν 0`. -/
theorem mrlOrderLe_of_hazardRateLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hν0 : 0 < survivalFun ν 0) (h : HazardRateLe μ ν) : MrlOrderLe μ ν := fun t ht hμt ↦ by
  have hνt : 0 < survivalFun ν t := ((hazardRateLe_iff_monotoneOn_div hν0).mp h).1 t ht hμt
  refine ⟨hνt, ?_⟩
  rw [meanResidualLife_eq_integral_div_shift μ t, meanResidualLife_eq_integral_div_shift ν t]
  exact setIntegral_mono_on ((integrableOn_survivalFun_add_Ioi_zero_ord hμ t).div_const _)
    ((integrableOn_survivalFun_add_Ioi_zero_ord hν t).div_const _) measurableSet_Ioi
    fun v (hv : 0 < v) ↦ (div_le_div_iff₀ hμt hνt).mpr
      (by simpa [mul_comm] using h ht (le_add_of_nonneg_right hv.le))

/-- Dispersive order on `Measure ℝ`: for all `0 < p < q < 1`,
`μ.quantile q - μ.quantile p ≤ ν.quantile q - ν.quantile p`. -/
def DispersiveLe (μ ν : Measure ℝ) : Prop :=
  ∀ ⦃p q : ℝ⦄, 0 < p → p < q → q < 1 → μ.quantile q - μ.quantile p ≤ ν.quantile q - ν.quantile p

/-- Definitional expansion of `DispersiveLe`. -/
theorem dispersiveLe_def {μ ν : Measure ℝ} :
    DispersiveLe μ ν ↔ ∀ ⦃p q : ℝ⦄, 0 < p → p < q → q < 1 →
      μ.quantile q - μ.quantile p ≤ ν.quantile q - ν.quantile p := Iff.rfl

/-- Characterization of `DispersiveLe μ ν`. -/
@[simp, grind =]
theorem dispersiveLe_iff {μ ν : Measure ℝ} :
    DispersiveLe μ ν ↔ ∀ ⦃p q : ℝ⦄, 0 < p → p < q → q < 1 →
      μ.quantile q - μ.quantile p ≤ ν.quantile q - ν.quantile p := Iff.rfl

/-- `DispersiveLe μ ν` is equivalent to monotonicity of `u ↦ ν.quantile u - μ.quantile u` on
`(0, 1)`. -/
theorem dispersiveLe_iff_monotoneOn_sub {μ ν : Measure ℝ} :
    DispersiveLe μ ν ↔ MonotoneOn (fun u ↦ ν.quantile u - μ.quantile u) (Set.Ioo 0 1) := by
  constructor
  · intro h p hp q hq hpq
    rcases hpq.eq_or_lt with rfl | hlt
    · exact le_rfl
    · linarith [h hp.1 hlt hq.2]
  · intro h p q hp hpq hq
    linarith [h ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq.le]

/-- `DispersiveLe` is reflexive. -/
theorem dispersiveLe_refl (μ : Measure ℝ) : DispersiveLe μ μ := fun _ _ _ _ _ ↦ le_rfl

/-- `DispersiveLe` is transitive. -/
theorem dispersiveLe_trans {μ ν ρ : Measure ℝ} (h₁ : DispersiveLe μ ν) (h₂ : DispersiveLe ν ρ) :
    DispersiveLe μ ρ := fun _ _ hp hpq hq ↦ (h₁ hp hpq hq).trans (h₂ hp hpq hq)

private theorem cdf_map_add_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (c x : ℝ) :
    cdf (μ.map (c + ·)) x = cdf μ (x - c) := by
  have hm : Measurable (fun y : ℝ ↦ c + y) := measurable_const.add measurable_id
  let _ : IsProbabilityMeasure (μ.map (c + ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic]
  congr 2; ext y; simp [le_sub_iff_add_le']

private theorem quantile_map_add_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) : (μ.map (c + ·)).quantile u = c + μ.quantile u := by
  refine le_antisymm ?_ (le_of_forall_lt fun y hy ↦ ?_)
  · rw [Measure.quantile_le_iff _ hu0 hu1, cdf_map_add_left, add_sub_cancel_left]
    exact Measure.le_cdf_quantile μ hu1
  · rw [Measure.lt_quantile_iff _ hu0 hu1, cdf_map_add_left]
    exact (Measure.lt_quantile_iff μ hu0 hu1).mp (by linarith)

/-- Dispersive ordering is invariant under left translation of either measure. -/
theorem dispersiveLe_map_add_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a b : ℝ) :
    DispersiveLe (μ.map (a + ·)) (ν.map (b + ·)) ↔ DispersiveLe μ ν := by
  refine forall_congr' fun p ↦ forall_congr' fun q ↦
    imp_congr_right fun hp ↦ imp_congr_right fun hpq ↦ imp_congr_right fun hq ↦ ?_
  rw [quantile_map_add_left μ a hp (hpq.trans hq), quantile_map_add_left μ a (hp.trans hpq) hq,
    quantile_map_add_left ν b hp (hpq.trans hq), quantile_map_add_left ν b (hp.trans hpq) hq]
  constructor <;> intro h <;> linarith

/-- Explicit characterization of dispersive ordering on positive-rate exponential laws:
`DispersiveLe (expMeasure λ₁) (expMeasure λ₂) ↔ λ₂ ≤ λ₁`. -/
theorem dispersiveLe_expMeasure_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    DispersiveLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁ := by
  have hrew : ∀ p q r : ℝ,
      -Real.log (1 - q) / r - -Real.log (1 - p) / r =
        (Real.log (1 - p) - Real.log (1 - q)) / r := fun _ _ _ ↦ by ring
  constructor
  · intro h
    have hle := h (p := 1 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [TauCeti.Probability.quantile_expMeasure hr₁ (by norm_num),
      TauCeti.Probability.quantile_expMeasure hr₁ (by norm_num),
      TauCeti.Probability.quantile_expMeasure hr₂ (by norm_num),
      TauCeti.Probability.quantile_expMeasure hr₂ (by norm_num),
      hrew _ _ r₁, hrew _ _ r₂, div_le_div_iff₀ hr₁ hr₂] at hle
    exact le_of_mul_le_mul_left hle
      (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  · intro hr p q hp hpq hq
    rw [TauCeti.Probability.quantile_expMeasure hr₁ ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_expMeasure hr₁ ⟨hp, hpq.trans hq⟩,
      TauCeti.Probability.quantile_expMeasure hr₂ ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_expMeasure hr₂ ⟨hp, hpq.trans hq⟩,
      hrew p q r₁, hrew p q r₂, div_le_div_iff₀ hr₁ hr₂]
    exact mul_le_mul_of_nonneg_left hr
      (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith)))

/-- Explicit characterization of `StochOrderLe` on positive-rate exponential laws:
`StochOrderLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁`. -/
theorem stochOrderLe_expMeasure_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    StochOrderLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁ := by
  constructor
  · intro h; have h1 := h 1
    rw [survivalFun_expMeasure_of_nonneg hr₁ zero_le_one,
      survivalFun_expMeasure_of_nonneg hr₂ zero_le_one, Real.exp_le_exp] at h1
    linarith
  · intro hr t
    rcases le_or_gt 0 t with ht | ht
    · rw [survivalFun_expMeasure_of_nonneg hr₁ ht, survivalFun_expMeasure_of_nonneg hr₂ ht,
        Real.exp_le_exp]; nlinarith
    · rw [survivalFun_expMeasure_of_neg hr₁ ht, survivalFun_expMeasure_of_neg hr₂ ht]

/-- Explicit characterization of `HazardRateLe` on positive-rate exponential laws:
`HazardRateLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁`. -/
theorem hazardRateLe_expMeasure_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    HazardRateLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁ := by
  constructor
  · intro h; have h1 := h (s := 0) (t := 1) le_rfl zero_le_one
    rw [survivalFun_expMeasure_of_nonneg hr₁ zero_le_one,
      survivalFun_expMeasure_of_nonneg hr₁ le_rfl,
      survivalFun_expMeasure_of_nonneg hr₂ zero_le_one,
      survivalFun_expMeasure_of_nonneg hr₂ le_rfl] at h1
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul, Real.exp_le_exp] at h1; linarith
  · intro hr s t hs hst
    rw [survivalFun_expMeasure_of_nonneg hr₁ (hs.trans hst),
      survivalFun_expMeasure_of_nonneg hr₁ hs,
      survivalFun_expMeasure_of_nonneg hr₂ (hs.trans hst),
      survivalFun_expMeasure_of_nonneg hr₂ hs, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith

/-- Explicit characterization of `MrlOrderLe` on positive-rate exponential laws:
`MrlOrderLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁`. -/
theorem mrlOrderLe_expMeasure_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    MrlOrderLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁ := by
  constructor
  · intro h
    have h0 := (h 0 le_rfl (survivalFun_expMeasure_pos hr₁ 0)).2
    rw [meanResidualLife_expMeasure hr₁ le_rfl, meanResidualLife_expMeasure hr₂ le_rfl] at h0
    exact (inv_le_inv₀ hr₁ hr₂).mp h0
  · intro hr t ht _
    refine ⟨survivalFun_expMeasure_pos hr₂ t, ?_⟩
    rw [meanResidualLife_expMeasure hr₁ ht, meanResidualLife_expMeasure hr₂ ht]
    exact (inv_le_inv₀ hr₁ hr₂).mpr hr

end StochasticOrders

/-! ### Shaked--Shanthikumar Theorem 3.B.20: hazard-rate + DFR implies dispersive order -/

section DispersiveBridge

/-- Every `IsDFR` measure with `0 < survivalFun μ 0` has strictly decreasing survival on
`[0, ∞)`. -/
theorem strictAntiOn_survivalFun_of_isDFR {μ : Measure ℝ} [IsDFR μ]
    (h0 : 0 < survivalFun μ 0) : StrictAntiOn (survivalFun μ) (Set.Ici 0) := by
  intro s hs t _ hst
  have hpos := survivalFun_pos_of_isDFR h0
  refine (antitone_survivalFun μ hst.le).lt_of_ne fun heq ↦ ?_
  have hδ : 0 < t - s := sub_pos.mpr hst
  have hstep : ∀ n : ℕ, survivalFun μ (s + (n : ℝ) * (t - s)) = survivalFun μ s := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul := survivalFun_mul_le_add_mul μ hs
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ.le)) hδ.le
      rw [show s + (t - s) = t by ring,
        show s + (n : ℝ) * (t - s) + (t - s) = s + ((n + 1 : ℕ) : ℝ) * (t - s) by push_cast; ring,
        ih, heq] at hmul
      exact le_antisymm (antitone_survivalFun μ (le_add_of_nonneg_right (by positivity)))
        (le_of_mul_le_mul_right hmul (hpos s))
  have htend : Tendsto (fun n : ℕ ↦ survivalFun μ (s + (n : ℝ) * (t - s))) atTop (𝓝 0) :=
    (tendsto_survivalFun_atTop μ).comp
      (tendsto_atTop_add_const_left atTop s
        (Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop))
  have hconst : Tendsto (fun n : ℕ ↦ survivalFun μ (s + (n : ℝ) * (t - s))) atTop
      (𝓝 (survivalFun μ s)) := by simp_rw [hstep]; exact tendsto_const_nhds
  exact (hpos s).ne' (tendsto_nhds_unique hconst htend)

private theorem quantile_nonneg_of_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ μ.quantile u := by
  have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  rw [survivalFun_def] at hS0
  exact ((Measure.lt_quantile_iff μ hu0 hu1).mpr (by linarith)).le

private theorem survivalFun_quantile_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    survivalFun μ (μ.quantile u) = 1 - u := by
  rw [survivalFun_def, Measure.cdf_quantile_of_noAtoms μ hu0 hu1]

private theorem quantile_sub_le_of_cdf_le_on_Ioo {μ ν : Measure ℝ}
    (hstep : ∀ ⦃p r : ℝ⦄, 0 < p → p < r → r < 1 →
      cdf ν (ν.quantile p + (μ.quantile r - μ.quantile p)) ≤ r) :
    DispersiveLe μ ν := fun p q hp hpq hq ↦ by
  refine le_of_tendsto
    ((Measure.continuousWithinAt_Iio_quantile μ hq).sub tendsto_const_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hpq] with r hr
  have hlt := (hstep hp hr.1 (hr.2.trans hq)).trans_lt hr.2
  change μ.quantile r - μ.quantile p ≤ ν.quantile q - ν.quantile p
  linarith [(Measure.lt_quantile_iff ν (hp.trans hpq) hq).mpr hlt]

/-- **Shaked--Shanthikumar Theorem 3.B.20 (left DFR form):** for atomless probability laws on
`[0, ∞)`, `HazardRateLe μ ν` and `IsDFR μ` imply `DispersiveLe μ ν`. -/
theorem dispersiveLe_of_hazardRateLe_of_isDFR_left {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hhr : HazardRateLe μ ν) [IsDFR μ] : DispersiveLe μ ν := by
  have hSμ0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero hμ0
  have hst := stochOrderLe_of_hazardRateLe hμ0 hν0 hSμ0
    (survivalFun_zero_eq_one_of_measure_Iio_eq_zero hν0) hhr
  refine quantile_sub_le_of_cdf_le_on_Ioo fun p r hp hpr hr ↦ ?_
  have hqp := stochOrderLe_iff_quantile_le.mp hst p hp (hpr.trans hr)
  have hδ : 0 ≤ μ.quantile r - μ.quantile p := sub_nonneg.mpr
    (Measure.monotoneOn_quantile μ ⟨hp, hpr.trans hr⟩ ⟨hp.trans hpr, hr⟩ hpr.le)
  have hdfr := survivalFun_mul_le_add_mul μ (quantile_nonneg_of_Iio_zero hμ0 hp (hpr.trans hr))
    hqp hδ
  rw [add_sub_cancel] at hdfr
  have hhr' := hhr (quantile_nonneg_of_Iio_zero hν0 hp (hpr.trans hr)) (le_add_of_nonneg_right hδ)
  have hSμp := survivalFun_quantile_of_noAtoms (μ := μ) hp (hpr.trans hr)
  have hSμr := survivalFun_quantile_of_noAtoms (μ := μ) (hp.trans hpr) hr
  have hSνp := survivalFun_quantile_of_noAtoms (μ := ν) hp (hpr.trans hr)
  have h1p : 0 < 1 - p := by linarith
  have hSν_ge : 1 - r ≤ survivalFun ν (ν.quantile p + (μ.quantile r - μ.quantile p)) := by
    refine le_of_mul_le_mul_right ?_
      (mul_pos h1p (survivalFun_pos_of_isDFR (by linarith) (ν.quantile p)))
    calc (1 - r) * ((1 - p) * survivalFun μ (ν.quantile p))
        = (survivalFun μ (μ.quantile r) * survivalFun μ (ν.quantile p)) *
            survivalFun ν (ν.quantile p) := by rw [hSμr, hSνp]; ring
      _ ≤ (survivalFun μ (ν.quantile p + (μ.quantile r - μ.quantile p)) *
            survivalFun μ (μ.quantile p)) * survivalFun ν (ν.quantile p) :=
          mul_le_mul_of_nonneg_right hdfr (survivalFun_nonneg ν _)
      _ = (survivalFun μ (ν.quantile p + (μ.quantile r - μ.quantile p)) *
            survivalFun ν (ν.quantile p)) * (1 - p) := by rw [hSμp]; ring
      _ ≤ (survivalFun μ (ν.quantile p) *
            survivalFun ν (ν.quantile p + (μ.quantile r - μ.quantile p))) * (1 - p) :=
          mul_le_mul_of_nonneg_right hhr' h1p.le
      _ = survivalFun ν (ν.quantile p + (μ.quantile r - μ.quantile p)) *
            ((1 - p) * survivalFun μ (ν.quantile p)) := by ring
  rw [survivalFun_def] at hSν_ge; linarith

/-- **Shaked--Shanthikumar Theorem 3.B.20 (right DFR form):** for atomless probability laws on
`[0, ∞)`, `HazardRateLe μ ν` and `IsDFR ν` imply `DispersiveLe μ ν`. -/
theorem dispersiveLe_of_hazardRateLe_of_isDFR_right {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hhr : HazardRateLe μ ν) [IsDFR ν] : DispersiveLe μ ν := by
  have hSν0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero hν0
  have hst := stochOrderLe_of_hazardRateLe hμ0 hν0
    (survivalFun_zero_eq_one_of_measure_Iio_eq_zero hμ0) hSν0 hhr
  refine quantile_sub_le_of_cdf_le_on_Ioo fun p r hp hpr hr ↦ ?_
  have hqp := stochOrderLe_iff_quantile_le.mp hst p hp (hpr.trans hr)
  have hμp0 := quantile_nonneg_of_Iio_zero hμ0 hp (hpr.trans hr)
  have hμ_le := Measure.monotoneOn_quantile μ ⟨hp, hpr.trans hr⟩ ⟨hp.trans hpr, hr⟩ hpr.le
  have hδ : 0 ≤ μ.quantile r - μ.quantile p := sub_nonneg.mpr hμ_le
  have hhr' := hhr hμp0 hμ_le
  have hdfr := survivalFun_mul_le_add_mul ν hμp0 hqp hδ
  rw [add_sub_cancel] at hdfr
  have hSμp := survivalFun_quantile_of_noAtoms (μ := μ) hp (hpr.trans hr)
  have hSμr := survivalFun_quantile_of_noAtoms (μ := μ) (hp.trans hpr) hr
  have hSνp := survivalFun_quantile_of_noAtoms (μ := ν) hp (hpr.trans hr)
  have h1p : 0 < 1 - p := by linarith
  have hSν_ge : 1 - r ≤ survivalFun ν (ν.quantile p + (μ.quantile r - μ.quantile p)) := by
    refine le_of_mul_le_mul_right ?_
      (mul_pos h1p (survivalFun_pos_of_isDFR (by linarith) (μ.quantile p)))
    calc (1 - r) * ((1 - p) * survivalFun ν (μ.quantile p))
        = (survivalFun μ (μ.quantile r) * survivalFun ν (μ.quantile p)) *
            survivalFun ν (ν.quantile p) := by rw [hSμr, hSνp]; ring
      _ ≤ (survivalFun μ (μ.quantile p) * survivalFun ν (μ.quantile r)) *
            survivalFun ν (ν.quantile p) :=
          mul_le_mul_of_nonneg_right hhr' (survivalFun_nonneg ν _)
      _ = (survivalFun ν (μ.quantile r) * survivalFun ν (ν.quantile p)) * (1 - p) := by
          rw [hSμp]; ring
      _ ≤ (survivalFun ν (ν.quantile p + (μ.quantile r - μ.quantile p)) *
            survivalFun ν (μ.quantile p)) * (1 - p) :=
          mul_le_mul_of_nonneg_right hdfr h1p.le
      _ = survivalFun ν (ν.quantile p + (μ.quantile r - μ.quantile p)) *
            ((1 - p) * survivalFun ν (μ.quantile p)) := by ring
  rw [survivalFun_def] at hSν_ge; linarith

end DispersiveBridge

/-! ### Mean residual life derivative, inversion formula, and uniqueness -/

section MrlInversion

/-- For an integrable atomless probability measure `μ`, the tail survival integral
`t ↦ ∫ u in Ioi t, survivalFun μ u` has derivative `-survivalFun μ t` at every `t : ℝ`. -/
theorem hasDerivAt_integral_survivalFun_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ u in Set.Ioi s, survivalFun μ u) (-survivalFun μ t) t := by
  have hcont := continuous_survivalFun_of_noAtoms μ
  have hrel : ∀ s : ℝ, (∫ u in Set.Ioi s, survivalFun μ u) =
      (∫ u in Set.Ioi t, survivalFun μ u) - ∫ u in t..s, survivalFun μ u := fun s ↦ by
    rcases le_total t s with hts | hst
    · have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ t s) (integrableOn_survivalFun_Ioi hint s)
      rw [Set.Ioc_union_Ioi_eq_Ioi hts, ← intervalIntegral.integral_of_le hts] at hadd; linarith
    · have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ s t) (integrableOn_survivalFun_Ioi hint t)
      rw [Set.Ioc_union_Ioi_eq_Ioi hst, ← intervalIntegral.integral_of_le hst,
        intervalIntegral.integral_symm t s] at hadd; linarith
  have hd_sub := (hasDerivAt_const t (∫ u in Set.Ioi t, survivalFun μ u)).sub
    (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_survivalFun μ t t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt)
  rw [zero_sub] at hd_sub
  exact hd_sub.congr_of_eventuallyEq (Eventually.of_forall hrel)

/-- Exact mean residual life inversion formula: for an integrable atomless probability law `μ`
carried on `[0, ∞)` and any `x ≥ 0` with `∀ t ∈ [0, x], 0 < meanResidualLife μ t`,
$S_\mu(x) = \frac{m_\mu(0)}{m_\mu(x)} \exp\!\bigl(-\int_0^x m_\mu(t)^{-1}\,\mathrm{d}t\bigr)$. -/
theorem survivalFun_eq_div_mul_exp_neg_integral_inv_meanResidualLife {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {x : ℝ} (hx : 0 ≤ x)
    (hm : ∀ t ∈ Set.Icc 0 x, 0 < meanResidualLife μ t) :
    survivalFun μ x =
      (meanResidualLife μ 0 / meanResidualLife μ x) *
        Real.exp (-∫ t in (0 : ℝ)..x, (meanResidualLife μ t)⁻¹) := by
  set I : ℝ → ℝ := fun s ↦ ∫ u in Set.Ioi s, survivalFun μ u
  have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hS_pos : ∀ t ∈ Set.Icc 0 x, 0 < survivalFun μ t := fun t ht ↦
    (survivalFun_nonneg μ t).lt_of_ne' fun h ↦
      (hm t ht).ne' (meanResidualLife_of_survivalFun_eq_zero h)
  have hI_pos : ∀ t ∈ Set.Icc 0 x, 0 < I t := fun t ht ↦ by
    change 0 < ∫ u in Set.Ioi t, survivalFun μ u
    rw [← survivalFun_mul_meanResidualLife_eq (hS_pos t ht)]
    exact mul_pos (hS_pos t ht) (hm t ht)
  have hratio : ∀ t ∈ Set.Icc 0 x, -survivalFun μ t / I t = -(meanResidualLife μ t)⁻¹ :=
    fun t ht ↦ by
      have hS := (hS_pos t ht).ne'; have hmt := (hm t ht).ne'
      change -survivalFun μ t / (∫ u in Set.Ioi t, survivalFun μ u) = -(meanResidualLife μ t)⁻¹
      rw [← survivalFun_mul_meanResidualLife_eq (hS_pos t ht)]; field_simp
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (-survivalFun μ t) t :=
    fun t ↦ hasDerivAt_integral_survivalFun_Ioi hint t
  have hlog_deriv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun s ↦ Real.log (I s)) (-(meanResidualLife μ t)⁻¹) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht
    simpa only [hratio t ht] using (hI_deriv t).log (hI_pos t ht).ne'
  have hcont_I : Continuous I := continuous_iff_continuousAt.mpr fun t ↦ (hI_deriv t).continuousAt
  have hint_inv : IntervalIntegrable (fun t ↦ -(meanResidualLife μ t)⁻¹) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    exact (((continuous_survivalFun_of_noAtoms μ).continuousOn.neg).div hcont_I.continuousOn
      fun t ht ↦ (hI_pos t ht).ne').congr fun t ht ↦ (hratio t ht).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_inv
  rw [intervalIntegral.integral_neg] at hftc
  have hexp : Real.exp (-∫ t in (0 : ℝ)..x, (meanResidualLife μ t)⁻¹) = I x / I 0 := by
    rw [hftc, Real.exp_sub, Real.exp_log (hI_pos x ⟨hx, le_rfl⟩),
      Real.exp_log (hI_pos 0 ⟨le_rfl, hx⟩)]
  have hI0 : I 0 = meanResidualLife μ 0 := by
    have := survivalFun_mul_meanResidualLife_eq (hS_pos 0 ⟨le_rfl, hx⟩)
    rw [hS0, one_mul] at this; exact this.symm
  have hIx : I x = survivalFun μ x * meanResidualLife μ x :=
    (survivalFun_mul_meanResidualLife_eq (hS_pos x ⟨hx, le_rfl⟩)).symm
  have hm0 := (hm 0 ⟨le_rfl, hx⟩).ne'; have hmx := (hm x ⟨hx, le_rfl⟩).ne'
  rw [hexp, hI0, hIx]; field_simp

private theorem survivalFun_pos_iff_meanResidualLife_pos {η : Measure ℝ}
    [IsProbabilityMeasure η] [NullSingletonClass η] (hη : Integrable id η) (s : ℝ) :
    0 < survivalFun η s ↔ 0 < meanResidualLife η s := by
  constructor
  · intro hSs
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
      ((continuous_survivalFun_of_noAtoms η).continuousAt (x := s))
      (survivalFun η s / 2) (half_pos hSs)
    have hge : ∀ u ∈ Set.Ioc s (s + δ / 2), survivalFun η s / 2 ≤ survivalFun η u := fun u hu ↦ by
      have := hδ_lt (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2])
      rw [Real.dist_eq, abs_lt] at this; linarith
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_survivalFun_Ioc η s (s + δ / 2)) measurableSet_Ioc hge
    have hsub : Set.Ioc s (s + δ / 2) ⊆ Set.Ioi s := fun _ hu ↦ hu.1
    have h2 := setIntegral_mono_set (integrableOn_survivalFun_Ioi hη s)
      (ae_of_all _ fun u ↦ survivalFun_nonneg η u) (Eventually.of_forall hsub)
    have hc : (∫ _ in Set.Ioc s (s + δ / 2), survivalFun η s / 2) =
        (δ / 2) * (survivalFun η s / 2) := by
      simp [Real.volume_real_Ioc_of_le (by linarith : s ≤ s + δ / 2)]
    rw [meanResidualLife_def]
    have hpos : 0 < (δ / 2) * (survivalFun η s / 2) := by positivity
    exact div_pos (by linarith) hSs
  · intro hms
    exact (survivalFun_nonneg η s).lt_of_ne' fun h ↦
      hms.ne' (meanResidualLife_of_survivalFun_eq_zero h)

/-- Uniqueness of probability laws on `[0, ∞)` determined by mean residual life: two integrable
atomless probability laws on `[0, ∞)` with identical mean residual life on `[0, ∞)` are equal. -/
theorem eq_of_meanResidualLife_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hμint : Integrable id μ) (hνint : Integrable id ν)
    (hm : ∀ t ≥ 0, meanResidualLife μ t = meanResidualLife ν t) : μ = ν := by
  refine (survivalFun_eq_iff μ ν).mp fun t ↦ ?_
  rcases lt_or_ge t 0 with ht | ht
  · rw [survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hμ0),
      survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hν0)]
  · by_cases hμt : 0 < survivalFun μ t
    · have hpos_μ : ∀ s ∈ Set.Icc 0 t, 0 < meanResidualLife μ s := fun s hs ↦
        (survivalFun_pos_iff_meanResidualLife_pos hμint s).mp
          (hμt.trans_le (antitone_survivalFun μ hs.2))
      have hpos_ν : ∀ s ∈ Set.Icc 0 t, 0 < meanResidualLife ν s := fun s hs ↦ by
        rw [← hm s hs.1]; exact hpos_μ s hs
      rw [survivalFun_eq_div_mul_exp_neg_integral_inv_meanResidualLife hμ0 hμint ht hpos_μ,
        survivalFun_eq_div_mul_exp_neg_integral_inv_meanResidualLife hν0 hνint ht hpos_ν,
        hm 0 le_rfl, hm t ht, intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_of_le ht,
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hm s hs.1.le]]
    · have hμ0t : survivalFun μ t = 0 := le_antisymm (not_lt.mp hμt) (survivalFun_nonneg μ t)
      have hmν0 : meanResidualLife ν t = 0 := by
        rw [← hm t ht, meanResidualLife_of_survivalFun_eq_zero hμ0t]
      have hν0t : survivalFun ν t = 0 := le_antisymm
        (not_lt.mp fun hp ↦ (survivalFun_pos_iff_meanResidualLife_pos hνint t).mp hp |>.ne' hmν0)
        (survivalFun_nonneg ν t)
      rw [hμ0t, hν0t]

/-- Constant mean residual life characterization of exponential distributions: an integrable
atomless probability law on `[0, ∞)` with `meanResidualLife μ t = c > 0` for all `t ≥ 0` equals
`expMeasure c⁻¹`. -/
theorem eq_expMeasure_of_meanResidualLife_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {c : ℝ}
    (hc : 0 < c) (hm : ∀ t ≥ 0, meanResidualLife μ t = c) : μ = expMeasure c⁻¹ := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  let _ : IsProbabilityMeasure (expMeasure c⁻¹) := isProbabilityMeasure_expMeasure hci
  have hexp0 : expMeasure c⁻¹ (Set.Iio 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_expMeasure c⁻¹).mono fun _ hx hlt ↦ hx.not_gt hlt)
  exact eq_of_meanResidualLife_eq h0 hexp0 hint (integrable_id_expMeasure_ord hci) fun t ht ↦ by
    rw [hm t ht, meanResidualLife_expMeasure hci ht, inv_inv]

end MrlInversion

/-! ### Tonelli quantile--MRL identities and dispersive-order survival-functional comparison -/

section FunctionalBridges

private theorem tsallis_nonneg {β s : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (s - s ^ β) / (β - 1) := by
  rcases lt_or_gt_of_ne hβ1 with hlt | hgt
  · refine div_nonneg_of_nonpos (sub_nonpos.mpr ?_) (sub_nonpos.mpr hlt.le)
    rcases hs0.eq_or_lt with rfl | hpos
    · simp [Real.zero_rpow hβ.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hs1 hlt.le
  · refine div_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr hgt.le)
    rcases hs0.eq_or_lt with rfl | hpos
    · simp [Real.zero_rpow hβ.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hs1 hgt.le

private theorem lintegral_rpow_sub_two_Ioo {β s : ℝ} (hβ1 : β ≠ 1) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫⁻ u in Set.Ioo (0 : ℝ) (1 - s), ENNReal.ofReal ((1 - u) ^ (β - 2)) =
      ENNReal.ofReal ((1 - s ^ (β - 1)) / (β - 1)) := by
  have hsub :
      (∫⁻ u in Set.Ioo (0 : ℝ) (1 - s), ENNReal.ofReal ((1 - u) ^ (β - 2))) =
      ∫⁻ v in Set.Ioo s 1, ENNReal.ofReal (v ^ (β - 2)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self
        (fun v ↦ (Set.Ioo s 1).indicator (fun v ↦ ENNReal.ofReal (v ^ (β - 2))) v) (1 : ℝ)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) (1 - s)
    · have h1u : 1 - u ∈ Set.Ioo s 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem h1u]
    · have h1u : 1 - u ∉ Set.Ioo s 1 := fun hv ↦ hu ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem h1u]
  rw [hsub]
  have hcont : ContinuousOn (fun v : ℝ ↦ v ^ (β - 2)) (Set.Icc s 1) :=
    ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl (hs0.trans_le hv.1).ne'
  have hint : IntegrableOn (fun v : ℝ ↦ v ^ (β - 2)) (Set.Ioo s 1) :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo s 1)] fun v : ℝ ↦ v ^ (β - 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ Real.rpow_nonneg (hs0.trans hv.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hs1,
    integral_rpow (Or.inr ⟨by intro h; exact hβ1 (by linarith),
      by rw [Set.uIcc_of_le hs1]; intro h0; linarith [h0.1]⟩),
    show β - 2 + 1 = β - 1 by ring, Real.one_rpow]

/-- **Nonnegative (`ℝ≥0∞`) Tonelli quantile--MRL identity** for cumulative residual Tsallis
functionals: for an integrable atomless probability measure `μ` on `[0, ∞)` and any `β > 0, β ≠ 1`,
$$\int_{(0, \infty)} \frac{S_\mu(t) - S_\mu(t)^\beta}{\beta - 1}\,\mathrm{d}t
  = \int_{(0, 1)} (1 - u)^{\beta - 1}\, m_\mu(Q_\mu(u))\,\mathrm{d}u$$
in `ℝ≥0∞`. In particular, finiteness/integrability of either side is equivalent to that of the
other. -/
theorem lintegral_tsallis_survivalFun_eq_quantile_mrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((survivalFun μ t - (survivalFun μ t) ^ β) / (β - 1)) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - u) ^ (β - 1) * meanResidualLife μ (μ.quantile u)) := by
  have hmeas_S := measurable_survivalFun μ
  let K : ℝ → ℝ → ℝ≥0∞ := fun u t ↦
    if μ.quantile u < t then ENNReal.ofReal ((1 - u) ^ (β - 2) * survivalFun μ t) else 0
  have hmeas_K : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_lt ((Measure.measurable_quantile μ).comp measurable_fst)
      measurable_snd) ((((measurable_const.sub measurable_fst).pow_const (β - 2)).mul
      (hmeas_S.comp measurable_snd)).ennreal_ofReal) measurable_const
  have htonelli := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) (f := K) hmeas_K.aemeasurable
  have hlhs : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioi (0 : ℝ), K u t) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - u) ^ (β - 1) * meanResidualLife μ (μ.quantile u)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hind : (fun t : ℝ ↦ K u t) = (Set.Ioi (μ.quantile u)).indicator
        (fun t ↦ ENNReal.ofReal ((1 - u) ^ (β - 2)) * ENNReal.ofReal (survivalFun μ t)) := by
      ext t; dsimp only [K]; by_cases ht : μ.quantile u < t
      · rw [ite_eq_left ht, Set.indicator_of_mem ht, ENNReal.ofReal_mul (Real.rpow_nonneg h1u.le _)]
      · rw [ite_eq_right ht, Set.indicator_of_notMem ht]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (quantile_nonneg_of_Iio_zero h0 hu.1 hu.2)),
      lintegral_const_mul _ hmeas_S.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_survivalFun_Ioi hint _)
        (ae_of_all _ fun t ↦ survivalFun_nonneg μ t),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h1u.le _)]
    congr 1
    rw [meanResidualLife_def, survivalFun_quantile_of_noAtoms hu.1 hu.2, mul_div_assoc',
      mul_div_right_comm, show (1 - u) ^ (β - 1) / (1 - u) = (1 - u) ^ (β - 2) by
        rw [show β - 2 = (β - 1) - 1 by ring]; exact (Real.rpow_sub_one h1u.ne' (β - 1)).symm]
  have hrhs : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioo (0 : ℝ) 1, K u t) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((survivalFun μ t - (survivalFun μ t) ^ β) / (β - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rcases (survivalFun_nonneg μ t).eq_or_lt with hSt0 | hSt_pos
    · have hK0 : ∫⁻ u in Set.Ioo (0 : ℝ) 1, K u t = ∫⁻ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
          dsimp only [K]; rw [← hSt0, mul_zero, ENNReal.ofReal_zero, ite_self]
      rw [hK0, lintegral_zero, ← hSt0, Real.zero_rpow hβ.ne', sub_self, zero_div,
        ENNReal.ofReal_zero]
    · have hset_ae : (fun u : ℝ ↦ K u t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          (Set.Ioo (0 : ℝ) (cdf μ t)).indicator
            (fun u ↦ ENNReal.ofReal ((1 - u) ^ (β - 2)) * ENNReal.ofReal (survivalFun μ t)) := by
        refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
        filter_upwards [(Set.countable_singleton (cdf μ t)).ae_notMem volume] with u hune hu
        have h1u : 0 < 1 - u := sub_pos.mpr hu.2
        dsimp only [K]
        by_cases hlt : u < cdf μ t
        · have hq_lt : μ.quantile u < t :=
            ((Measure.quantile_le_iff μ hu.1 hu.2).mpr hlt.le).lt_of_ne fun heq ↦ by
              have hcdf := Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
              rw [heq] at hcdf; exact hlt.ne hcdf.symm
          have hmem : u ∈ Set.Ioo (0 : ℝ) (cdf μ t) := ⟨hu.1, hlt⟩
          rw [ite_eq_left hq_lt, Set.indicator_of_mem hmem,
            ENNReal.ofReal_mul (Real.rpow_nonneg h1u.le _)]
        · have hq_ge : ¬ μ.quantile u < t := not_lt.mpr ((Measure.lt_quantile_iff μ hu.1 hu.2).mpr
            (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hune))).le
          have hnmem : u ∉ Set.Ioo (0 : ℝ) (cdf μ t) := fun hmem ↦ hlt hmem.2
          rw [ite_eq_right hq_ge, Set.indicator_of_notMem hnmem]
      have hmeas_pow : Measurable fun a : ℝ ↦ ENNReal.ofReal ((1 - a) ^ (β - 2)) :=
        ((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal
      have hfac : (1 - (survivalFun μ t) ^ (β - 1)) / (β - 1) * survivalFun μ t =
          (survivalFun μ t - (survivalFun μ t) ^ β) / (β - 1) := by
        rw [div_mul_eq_mul_div, sub_mul, one_mul, ← Real.rpow_add_one hSt_pos.ne', sub_add_cancel]
      rw [lintegral_congr_ae hset_ae, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right
          (survivalFun_pos_iff_cdf_lt_one.mp hSt_pos).le),
        lintegral_mul_const _ hmeas_pow,
        show cdf μ t = 1 - survivalFun μ t by rw [survivalFun_def]; ring,
        lintegral_rpow_sub_two_Ioo hβ1 hSt_pos (survivalFun_le_one μ t),
        ← ENNReal.ofReal_mul (nonneg_of_mul_nonneg_left
          (hfac.symm ▸ tsallis_nonneg hβ hβ1 hSt_pos.le (survivalFun_le_one μ t)) hSt_pos), hfac]
  rw [← hrhs, ← htonelli, hlhs]

/-- **Bochner Tonelli quantile--MRL identity** for cumulative residual Tsallis functionals:
$$\int_{(0, \infty)} \frac{S_\mu(t) - S_\mu(t)^\beta}{\beta - 1}\,\mathrm{d}t
  = \int_{(0, 1)} (1 - u)^{\beta - 1}\, m_\mu(Q_\mu(u))\,\mathrm{d}u$$
for every integrable atomless probability measure `μ` on `[0, ∞)` and `β > 0, β ≠ 1` (holding
unconditionally in `ℝ` since nonnegativity makes both Bochner integrals equal `0` whenever both
`ℝ≥0∞` integrals are `⊤`). -/
theorem integral_tsallis_survivalFun_eq_quantile_mrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    ∫ t in Set.Ioi (0 : ℝ), (survivalFun μ t - (survivalFun μ t) ^ β) / (β - 1) =
      ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ (β - 1) * meanResidualLife μ (μ.quantile u) := by
  have hmeas_S := measurable_survivalFun μ
  have hmeas_L : Measurable fun t : ℝ ↦ (survivalFun μ t - (survivalFun μ t) ^ β) / (β - 1) :=
    (hmeas_S.sub (hmeas_S.pow_const β)).div_const _
  have hmeas_m : Measurable (meanResidualLife μ) := by
    rw [show meanResidualLife μ = fun t ↦ (∫ u in Set.Ioi t, survivalFun μ u) / survivalFun μ t
      from funext (meanResidualLife_def μ)]
    exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_integral_survivalFun_Ioi hint t).continuousAt).measurable.div hmeas_S
  have hmeas_R : Measurable fun u : ℝ ↦ (1 - u) ^ (β - 1) * meanResidualLife μ (μ.quantile u) :=
    ((measurable_const.sub measurable_id).pow_const _).mul
      (hmeas_m.comp (Measure.measurable_quantile μ))
  have hnn_L : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ (survivalFun μ t - (survivalFun μ t) ^ β) / (β - 1) :=
    ae_of_all _ fun t ↦ tsallis_nonneg hβ hβ1 (survivalFun_nonneg μ t) (survivalFun_le_one μ t)
  have hnn_R : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u : ℝ ↦ (1 - u) ^ (β - 1) * meanResidualLife μ (μ.quantile u) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) (by
        rw [meanResidualLife_def]
        exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ survivalFun_nonneg μ _)
          (survivalFun_nonneg μ _))
  rw [integral_eq_lintegral_of_nonneg_ae hnn_L hmeas_L.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn_R hmeas_R.aestronglyMeasurable,
    lintegral_tsallis_survivalFun_eq_quantile_mrl h0 hint hβ hβ1]

/-- Complementary-variable form of `integral_tsallis_survivalFun_eq_quantile_mrl`:
$$\int_{(0, \infty)} \frac{S_\mu(t) - S_\mu(t)^\beta}{\beta - 1}\,\mathrm{d}t
  = \int_{(0, 1)} u^{\beta - 1}\, m_\mu(Q_\mu(1 - u))\,\mathrm{d}u.$$ -/
theorem integral_tsallis_survivalFun_eq_quantile_one_sub_mrl {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    ∫ t in Set.Ioi (0 : ℝ), (survivalFun μ t - (survivalFun μ t) ^ β) / (β - 1) =
      ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (β - 1) * meanResidualLife μ (μ.quantile (1 - u)) := by
  rw [integral_tsallis_survivalFun_eq_quantile_mrl h0 hint hβ hβ1,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_sub_left_eq_self
      (fun v ↦ (Set.Ioo (0 : ℝ) 1).indicator
        (fun v ↦ v ^ (β - 1) * meanResidualLife μ (μ.quantile (1 - v))) v) volume (1 : ℝ)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem h1u, sub_sub_cancel]
  · have h1u : 1 - u ∉ Set.Ioo (0 : ℝ) 1 := fun hv ↦ hu ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem h1u]

private theorem tendsto_quantile_nhdsGT_upperQuantile (μ : Measure ℝ) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : Tendsto μ.quantile (𝓝[>] p) (𝓝 (μ.upperQuantile p)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hp1] with r hr
    exact ha.trans_le (Measure.upperQuantile_le_quantile μ hp hr.1 hr.2)
  · filter_upwards [Ioo_mem_nhdsGT hp1,
      (Measure.continuousWithinAt_Ioi_upperQuantile μ hp).eventually (eventually_lt_nhds hb)]
      with r hr hrb
    exact (Measure.quantile_le_upperQuantile μ (hp.trans hr.1) hr.2).trans_lt hrb

private theorem upperQuantile_sub_le_of_dispersiveLe {μ ν : Measure ℝ} (hdisp : DispersiveLe μ ν)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    μ.quantile q - μ.upperQuantile p ≤ ν.quantile q - ν.upperQuantile p := by
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (tendsto_quantile_nhdsGT_upperQuantile μ hp (hpq.trans hq)))
    (tendsto_const_nhds.sub (tendsto_quantile_nhdsGT_upperQuantile ν hp (hpq.trans hq))) ?_
  filter_upwards [Ioo_mem_nhdsGT hpq] with r hr
  exact hdisp (hp.trans hr.1) hr.2 hq

private theorem volume_Ioi_inter_cdf_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1) :
    volume {t : ℝ | 0 < t ∧ p < cdf μ t ∧ cdf μ t < q} =
      ENNReal.ofReal (μ.quantile q - μ.upperQuantile p) := by
  have hup_nonneg : 0 ≤ μ.upperQuantile p :=
    (quantile_nonneg_of_Iio_zero h0 hp (hpq.trans hq)).trans
      (Measure.quantile_le_upperQuantile μ hp (hpq.trans hq))
  have hsub1 : Set.Ioo (μ.upperQuantile p) (μ.quantile q) ⊆
      {t : ℝ | 0 < t ∧ p < cdf μ t ∧ cdf μ t < q} := fun _ ht ↦
    ⟨hup_nonneg.trans_lt ht.1, Measure.lt_cdf_of_upperQuantile_lt μ (hpq.trans hq) ht.1,
      (Measure.lt_quantile_iff μ (hp.trans hpq) hq).mp ht.2⟩
  have hsub2 : {t : ℝ | 0 < t ∧ p < cdf μ t ∧ cdf μ t < q} ⊆
      Set.Icc (μ.upperQuantile p) (μ.quantile q) := fun _ ht ↦
    ⟨Measure.upperQuantile_le_of_lt_cdf μ hp ht.2.1,
      ((Measure.lt_quantile_iff μ (hp.trans hpq) hq).mpr ht.2.2).le⟩
  exact le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))

private theorem superlevel_eq_Ioo_of_concave {g : ℝ → ℝ} (hcont : ContinuousOn g (Set.Icc 0 1))
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) {y : ℝ} (hy : 0 < y)
    (hne : {s ∈ Set.Icc (0 : ℝ) 1 | y < g s}.Nonempty) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ {s ∈ Set.Icc (0 : ℝ) 1 | y < g s} = Set.Ioo a b := by
  set U : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | y < g s}
  have hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨hs.1.1.lt_of_ne fun h ↦ by have hlt : y < g 0 := h ▸ hs.2; rw [hg0] at hlt; linarith,
      hs.1.2.lt_of_ne fun h ↦ by have hlt : y < g 1 := h ▸ hs.2; rw [hg1] at hlt; linarith⟩
  have hU_conv : Convex ℝ U := fun s hs t ht a b ha hb hab ↦ by
    refine ⟨convex_Icc 0 1 hs.1 ht.1 ha hb hab, ?_⟩
    have hlt : y < a * g s + b * g t := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using ht.2
      · nlinarith [mul_lt_mul_of_pos_left hs.2 ha_pos, mul_le_mul_of_nonneg_left ht.2.le hb]
    exact hlt.trans_le (hconc.2 hs.1 ht.1 ha hb hab)
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    have hsIoo := hU_sub hs
    filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2,
      (hcont.continuousAt (Icc_mem_nhds hsIoo.1 hsIoo.2)).eventually (eventually_gt_nhds hs.2)]
      with _ ht hgt
    exact ⟨Set.Ioo_subset_Icc_self ht, hgt⟩
  have hU_bddB : BddBelow U := ⟨0, fun _ h ↦ h.1.1⟩
  have hU_bddA : BddAbove U := ⟨1, fun _ h ↦ h.1.2⟩
  set a : ℝ := sInf U; set b : ℝ := sSup U
  have hU_eq : U = Set.Ioo a b := by
    ext s; constructor
    · intro hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open s hs
      have h1 : s - ε / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      have h2 : s + ε / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      exact ⟨(csInf_le hU_bddB h1).trans_lt (by linarith),
        (by linarith : s < s + ε / 2).trans_le (le_csSup hU_bddA h2)⟩
    · rintro ⟨has, hsb⟩
      obtain ⟨u, huU, hus⟩ := exists_lt_of_csInf_lt hne has
      obtain ⟨v, hvU, hsv⟩ := exists_lt_of_lt_csSup hne hsb
      exact hU_conv.ordConnected.out huU hvU ⟨hus.le, hsv.le⟩
  have ha0 : 0 ≤ a := le_csInf hne fun _ hs ↦ hs.1.1
  have hb1 : b ≤ 1 := csSup_le hne fun _ hs ↦ hs.1.2
  obtain ⟨s₀, hs₀⟩ := hne
  have hab : a < b := by rw [hU_eq] at hs₀; exact hs₀.1.trans hs₀.2
  have ha_pos : 0 < a := by
    by_contra ha_le; have ha_eq : a = 0 := le_antisymm (not_lt.mp ha_le) ha0
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp
      (hcont 0 (Set.left_mem_Icc.mpr zero_le_one)) (y / 2) (half_pos hy)
    have hxU : min (b / 2) (δ / 2) ∈ U := by
      rw [hU_eq, ha_eq]; exact ⟨lt_min (half_pos (by linarith)) (half_pos hδ),
        (min_le_left _ _).trans_lt (half_lt_self (by linarith))⟩
    have hgx := hδ_lt hxU.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos (by linarith)) (half_pos hδ))]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq, hg0, sub_zero, abs_lt] at hgx; linarith [hxU.2]
  have hb_lt1 : b < 1 := by
    by_contra hb_ge; have hb_eq : b = 1 := le_antisymm hb1 (not_lt.mp hb_ge)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp
      (hcont 1 (Set.right_mem_Icc.mpr zero_le_one)) (y / 2) (half_pos hy)
    have hxU : max ((a + 1) / 2) (1 - δ / 2) ∈ U := by
      rw [hU_eq, hb_eq]; exact ⟨(by linarith : a < (a + 1) / 2).trans_le (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    have hgx := hδ_lt hxU.1 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_lt (by linarith) (by linarith)))]
      linarith [le_max_right ((a + 1) / 2) (1 - δ / 2)])
    rw [Real.dist_eq, hg1, sub_zero, abs_lt] at hgx; linarith [hxU.2]
  exact ⟨a, b, ha_pos, hab, hb_lt1, hU_eq⟩

private theorem nonneg_of_concaveOn_Icc_zero_one {g : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ g s := by
  have hcomb := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr hs.2) hs.1 (by ring)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, hg0, hg1, add_zero] using hcomb

/-- **Dispersive-order comparison for concave survival functionals (`ℝ≥0∞` form):**
for any atomless probability laws `μ, ν` on `[0, ∞)` with `DispersiveLe μ ν`, and any continuous
concave function `g : ℝ → ℝ` on `[0, 1]` with `g 0 = 0` and `g 1 = 0`,
$$\int_{(0, \infty)} g(S_\mu(t))\,\mathrm{d}t \le \int_{(0, \infty)} g(S_\nu(t))\,\mathrm{d}t$$
in `ℝ≥0∞`, with zero density or differentiability assumptions. -/
theorem lintegral_comp_survivalFun_le_of_dispersiveLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0) (hdisp : DispersiveLe μ ν)
    {g : ℝ → ℝ} (hcont : ContinuousOn g (Set.Icc 0 1)) (hconc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (survivalFun μ t)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (survivalFun ν t)) := by
  have hmeas_g : ∀ (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η],
      AEMeasurable (fun t ↦ g (survivalFun η t)) (volume.restrict (Set.Ioi 0)) := fun η _ _ ↦
    (hcont.comp_continuous (continuous_survivalFun_of_noAtoms η)
      fun t ↦ ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩).measurable.aemeasurable
  have hnn_g : ∀ (η : Measure ℝ), 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t ↦ g (survivalFun η t) := fun η ↦
    ae_of_all _ fun t ↦ nonneg_of_concaveOn_Icc_zero_one hconc hg0 hg1
      ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict (Set.Ioi (0 : ℝ))) (hnn_g μ) (hmeas_g μ),
    lintegral_eq_lintegral_meas_lt (volume.restrict (Set.Ioi (0 : ℝ))) (hnn_g ν) (hmeas_g ν)]
  have hanti_ν : Antitone fun y : ℝ ↦
      volume.restrict (Set.Ioi (0 : ℝ)) {t : ℝ | y < g (survivalFun ν t)} :=
    fun _ _ h ↦ measure_mono fun _ ht ↦ h.trans_lt ht
  refine setLIntegral_mono_ae hanti_ν.measurable.aemeasurable
    (ae_of_all _ fun y (hy : 0 < y) ↦ ?_)
  by_cases hne : {s ∈ Set.Icc (0 : ℝ) 1 | y < g s}.Nonempty
  · obtain ⟨a, b, ha, hab, hb, hU_eq⟩ := superlevel_eq_Ioo_of_concave hcont hconc hg0 hg1 hy hne
    have hvol : ∀ (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η],
        η (Set.Iio 0) = 0 →
        volume.restrict (Set.Ioi (0 : ℝ)) {t : ℝ | y < g (survivalFun η t)} =
          ENNReal.ofReal (η.quantile (1 - a) - η.upperQuantile (1 - b)) := fun η _ _ hη0 ↦ by
      rw [Measure.restrict_apply' measurableSet_Ioi]
      have hset : {t : ℝ | y < g (survivalFun η t)} ∩ Set.Ioi (0 : ℝ) =
          {t : ℝ | 0 < t ∧ (1 - b) < cdf η t ∧ cdf η t < (1 - a)} := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi]; constructor
        · rintro ⟨hyg, ht0⟩
          have hmem : survivalFun η t ∈ Set.Ioo a b :=
            hU_eq ▸ ⟨⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩, hyg⟩
          rw [survivalFun_def] at hmem; exact ⟨ht0, by linarith [hmem.2], by linarith [hmem.1]⟩
        · rintro ⟨ht0, h1, h2⟩
          have hmem : survivalFun η t ∈ {s ∈ Set.Icc (0 : ℝ) 1 | y < g s} := by
            rw [hU_eq, survivalFun_def]; exact ⟨by linarith, by linarith⟩
          exact ⟨hmem.2, ht0⟩
      rw [hset]; exact volume_Ioi_inter_cdf_Ioo hη0 (by linarith) (by linarith) (by linarith)
    rw [hvol μ hμ0, hvol ν hν0]
    exact ENNReal.ofReal_le_ofReal
      (upperQuantile_sub_le_of_dispersiveLe hdisp (by linarith) (by linarith) (by linarith))
  · have hemp : ∀ η : Measure ℝ, {t : ℝ | y < g (survivalFun η t)} = ∅ := fun η ↦
      eq_empty_of_forall_notMem fun t ht ↦ hne ⟨survivalFun η t,
        ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩, ht⟩
    rw [hemp μ, hemp ν, measure_empty]

/-- **Dispersive-order comparison for concave survival functionals (Bochner form):**
for any atomless probability laws `μ, ν` on `[0, ∞)` with `DispersiveLe μ ν`, any continuous
concave `g : ℝ → ℝ` on `[0, 1]` with `g 0 = g 1 = 0`, and
`IntegrableOn (fun t ↦ g (survivalFun ν t)) (Set.Ioi 0)`,
$$\int_{(0, \infty)} g(S_\mu(t))\,\mathrm{d}t \le \int_{(0, \infty)} g(S_\nu(t))\,\mathrm{d}t.$$ -/
theorem integral_comp_survivalFun_le_of_dispersiveLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0) (hdisp : DispersiveLe μ ν)
    {g : ℝ → ℝ} (hcont : ContinuousOn g (Set.Icc 0 1)) (hconc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hν_int : IntegrableOn (fun t ↦ g (survivalFun ν t)) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), g (survivalFun μ t) ≤
      ∫ t in Set.Ioi (0 : ℝ), g (survivalFun ν t) := by
  have hmeas : ∀ (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η],
      AEStronglyMeasurable (fun t ↦ g (survivalFun η t)) (volume.restrict (Set.Ioi 0)) :=
    fun η _ _ ↦ (hcont.comp_continuous (continuous_survivalFun_of_noAtoms η)
      fun t ↦ ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩).measurable.aestronglyMeasurable
  have hnn : ∀ (η : Measure ℝ), 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t ↦ g (survivalFun η t) := fun η ↦
    ae_of_all _ fun t ↦ nonneg_of_concaveOn_Icc_zero_one hconc hg0 hg1
      ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩
  have hν_ne_top : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (survivalFun ν t))) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hmeas ν) (hnn ν)).mpr hν_int
  rw [integral_eq_lintegral_of_nonneg_ae (hnn μ) (hmeas μ),
    integral_eq_lintegral_of_nonneg_ae (hnn ν) (hmeas ν)]
  exact ENNReal.toReal_mono hν_ne_top
    (lintegral_comp_survivalFun_le_of_dispersiveLe hμ0 hν0 hdisp hcont hconc hg0 hg1)

end FunctionalBridges

end ProbabilityTheory
