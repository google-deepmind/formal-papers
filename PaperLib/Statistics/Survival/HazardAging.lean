module

public import PaperLib.Probability.ExtremeValue.MeanResidualLife
public import PaperLib.Statistics.Survival.MonotoneHazard
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Gompertz.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gompertz.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# Right-Hand Hazard Rates, Failure Rate Averages, Relative Aging, and Aging Intensity

Pointwise right-hand hazard rates `hazardRate`, interval hazard averages `intervalArithMean`,
arithmetic failure rate averages `arithMeanHazard`, classical arithmetic aging intensity
`agingIntensity`, the Birnbaum--Esary--Marshall (1966) aging classes `IsIFRA` and `IsDFRA`, and the
Sengupta--Deshpande (1994) relative aging preorder `AgingFasterLe` for real Borel measures on `ℝ`.

## Main declarations

- `ProbabilityTheory.hazardRate`: pointwise right-hand derivative of `cumHazardFun`, with a.e.
  two-sided derivative agreement, measurability, nonnegativity, interval FTC, excess-life shift,
  independent-minima additivity, and closed forms (`expMeasure`, `weibullMeasure`,
  `gompertzMeasure`, `uniformMeasure`, `paretoMeasure`, `gammaMeasure 2`).
- `ProbabilityTheory.intervalArithMean`, `ProbabilityTheory.arithMeanHazard`,
  `ProbabilityTheory.agingIntensity`: interval hazard mean, failure rate average, and aging
  intensity, with Nanda--Bhattacharjee--Alam Weibull/exponential characterizations.
- `ProbabilityTheory.IsIFRA`, `ProbabilityTheory.IsDFRA`: failure rate average aging classes,
  ray-slope and aging-intensity criteria, `IFR → IFRA → NBU` and `DFR → DFRA → NWU` hierarchy,
  finite minima closure, and Weibull witnesses.
- `ProbabilityTheory.AgingFasterLe`: relative aging preorder and Weibull shape ordering.

## References

* Subarna Bhattacharjee, Ananda Sen, Sabana Anwar, Aninda Kumar Nanda, *Geometric and Harmonic
  Aging Intensity function and a Reliability Perspective*, arXiv:2407.00712 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise right-hand hazard rate -/

section HazardRate
/-- Pointwise right-hand hazard rate `derivWithin (cumHazardFun μ) (Set.Ici t) t` of `μ`. -/
noncomputable def hazardRate (μ : Measure ℝ) (t : ℝ) : ℝ :=
  derivWithin (cumHazardFun μ) (Set.Ici t) t

/-- Definitional expansion of `hazardRate`. -/
theorem hazardRate_def (μ : Measure ℝ) (t : ℝ) :
    hazardRate μ t = derivWithin (cumHazardFun μ) (Set.Ici t) t := by rfl

private theorem cumHazardFun_zero_measure_eq (t : ℝ) : cumHazardFun (0 : Measure ℝ) t = 0 := by
  rw [cumHazardFun_def, survivalFun_zero]; split_ifs <;> simp

/-- The right-hand hazard rate of the zero measure vanishes everywhere on `ℝ`. -/
@[simp, grind =] theorem hazardRate_zero_measure (t : ℝ) : hazardRate 0 t = 0 := by
  rw [hazardRate_def, funext cumHazardFun_zero_measure_eq]
  exact (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).derivWithin (uniqueDiffWithinAt_Ici t)

/-- The right-hand hazard rate of a Dirac point mass vanishes everywhere on `ℝ`. -/
@[simp] theorem hazardRate_dirac (a t : ℝ) : hazardRate (Measure.dirac a) t = 0 := by
  rw [hazardRate_def, funext (cumHazardFun_dirac a)]
  exact (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Where survival vanishes, `survivalFun μ` vanishes on `[t, ∞)` and `hazardRate μ t = 0`. -/
theorem hazardRate_of_survivalFun_eq_zero {μ : Measure ℝ} {t : ℝ} (ht : survivalFun μ t = 0) :
    hazardRate μ t = 0 := by
  have heq : Set.EqOn (cumHazardFun μ) (fun _ ↦ 0) (Set.Ici t) := fun u hu ↦
    cumHazardFun_of_survivalFun_eq_zero <|
      le_antisymm ((antitone_survivalFun μ hu).trans ht.le) (survivalFun_nonneg μ u)
  rw [hazardRate_def, derivWithin_congr heq (cumHazardFun_of_survivalFun_eq_zero ht)]
  exact (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Right-derivative chain rule for `cumHazardFun` at `t` when `0 < survivalFun μ t`. -/
theorem hasDerivWithinAt_cumHazardFun_Ici {μ : Measure ℝ} {t d : ℝ}
    (hd : HasDerivWithinAt (cdf μ) d (Set.Ici t) t) (ht : 0 < survivalFun μ t) :
    HasDerivWithinAt (cumHazardFun μ) (d / survivalFun μ t) (Set.Ici t) t := by
  have h := (hasDerivWithinAt_const t (Set.Ici t) (1 : ℝ)).sub hd
  rw [zero_sub] at h
  have hS := h.congr (fun u _ ↦ survivalFun_def μ u) (survivalFun_def μ t)
  exact ((hS.log ht.ne').fun_neg.congr_deriv (by rw [neg_div, neg_neg])).congr
    (fun u _ ↦ cumHazardFun_def μ u) (cumHazardFun_def μ t)

/-- Right-hand hazard formula `d / survivalFun μ t` from `HasDerivWithinAt (cdf μ) d (Ici t) t`. -/
theorem hazardRate_eq_div_of_hasDerivWithinAt {μ : Measure ℝ} {t d : ℝ}
    (hd : HasDerivWithinAt (cdf μ) d (Set.Ici t) t) (ht : 0 < survivalFun μ t) :
    hazardRate μ t = d / survivalFun μ t :=
  (hasDerivWithinAt_cumHazardFun_Ici hd ht).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Hazard formula `d / survivalFun μ t` from two-sided `HasDerivAt (cdf μ) d t`. -/
theorem hazardRate_eq_div_of_hasDerivAt {μ : Measure ℝ} {t d : ℝ}
    (hd : HasDerivAt (cdf μ) d t) (ht : 0 < survivalFun μ t) :
    hazardRate μ t = d / survivalFun μ t :=
  hazardRate_eq_div_of_hasDerivWithinAt hd.hasDerivWithinAt ht

/-- At differentiability points of `cumHazardFun μ`, `hazardRate μ t = deriv (cumHazardFun μ) t`. -/
theorem hazardRate_eq_deriv_cumHazardFun {μ : Measure ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ (cumHazardFun μ) t) : hazardRate μ t = deriv (cumHazardFun μ) t :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)

private theorem subsingleton_frontier_pos_survivalFun (μ : Measure ℝ) :
    Set.Subsingleton (frontier {u : ℝ | 0 < survivalFun μ u}) := by
  set P : Set ℝ := {u : ℝ | 0 < survivalFun μ u}
  have hlt : ∀ ⦃x y : ℝ⦄, x ∈ frontier P → y ∈ frontier P → ¬ x < y := fun x y hx hy hxy ↦ by
    obtain ⟨z, hzx, hzP⟩ := mem_closure_iff.mp hy.1 (Set.Ioi x) isOpen_Ioi hxy
    exact hx.2 (mem_interior.mpr ⟨Set.Iio z,
      fun w hw ↦ hzP.trans_le (antitone_survivalFun μ (mem_Iio.mp hw).le), isOpen_Iio, hzx⟩)
  exact fun x hx y hy ↦ (lt_trichotomy x y).elim (fun h ↦ (hlt hx hy h).elim)
    (fun h ↦ h.elim id fun h' ↦ (hlt hy hx h').elim)

private theorem ae_differentiableAt_cumHazardFun (μ : Measure ℝ) :
    ∀ᵐ t ∂volume, DifferentiableAt ℝ (cumHazardFun μ) t := by
  set P : Set ℝ := {u : ℝ | 0 < survivalFun μ u}
  have hfront := (subsingleton_frontier_pos_survivalFun μ).countable.measure_zero volume
  filter_upwards [(monotone_cdf μ).ae_differentiableAt, compl_mem_ae_iff.mpr hfront] with t hcdf ht
  by_cases hSt : 0 < survivalFun μ t
  · exact (hasDerivAt_cumHazardFun hcdf.hasDerivAt hSt).differentiableAt
  · have ht_not_cl : t ∉ closure P := fun h ↦ ht ⟨h, fun hi ↦ hSt (interior_subset hi)⟩
    have hev : cumHazardFun μ =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ht_not_cl] with u hu
      exact cumHazardFun_of_survivalFun_eq_zero
        (le_antisymm (not_lt.mp fun h ↦ hu (subset_closure h)) (survivalFun_nonneg μ u))
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).differentiableAt

/-- For any Borel measure `μ` on `ℝ`, `hazardRate μ =ᵐ[volume] deriv (cumHazardFun μ)`. -/
theorem ae_hazardRate_eq_deriv_cumHazardFun (μ : Measure ℝ) :
    hazardRate μ =ᵐ[volume] deriv (cumHazardFun μ) :=
  (ae_differentiableAt_cumHazardFun μ).mono fun _ ht ↦ hazardRate_eq_deriv_cumHazardFun ht

/-- For any Borel measure `μ` on `ℝ`, `hazardRate μ` is Lebesgue a.e. strongly measurable. -/
theorem aestronglyMeasurable_hazardRate (μ : Measure ℝ) :
    AEStronglyMeasurable (hazardRate μ) volume := by
  have hmeas_Λ : Measurable (cumHazardFun μ) := by
    rw [funext (cumHazardFun_def μ)]; exact (measurable_survivalFun μ).log.neg
  let g : ℕ → ℝ → ℝ := fun n t ↦
    ((n : ℝ) + 1) * (cumHazardFun μ (t + ((n : ℝ) + 1)⁻¹) - cumHazardFun μ t)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) volume := fun n ↦
    (measurable_const.mul
      ((hmeas_Λ.comp (measurable_id.add measurable_const)).sub hmeas_Λ)).aestronglyMeasurable
  have hlim : ∀ᵐ t ∂volume, Tendsto (fun n ↦ g n t) atTop (𝓝 (deriv (cumHazardFun μ) t)) := by
    filter_upwards [ae_differentiableAt_cumHazardFun μ] with t ht
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity))
    exact (ht.hasDerivAt.tendsto_slope_zero_right.comp hinv).congr'
      (Eventually.of_forall fun n ↦ by simp [g, smul_eq_mul])
  exact (aestronglyMeasurable_of_tendsto_ae atTop hg_meas hlim).congr
    (ae_hazardRate_eq_deriv_cumHazardFun μ).symm

/-- Unconditional nonnegativity `0 ≤ hazardRate μ t` for every `μ : Measure ℝ` and `t : ℝ`. -/
theorem hazardRate_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ hazardRate μ t := by
  rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
  · rw [hazardRate_of_survivalFun_eq_zero ht0.symm]
  · obtain ⟨δ, hδ, hIcc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (rightContinuous_survivalFun μ t (Ioi_mem_nhds ht_pos))
    have hmono : MonotoneOn (cumHazardFun μ) (Set.Ici t ∩ Set.Iio δ) :=
      (monotoneOn_cumHazardFun μ).mono fun u ⟨hu1, hu2⟩ ↦ hIcc ⟨hu1, (mem_Iio.mp hu2).le⟩
    have heq : derivWithin (cumHazardFun μ) (Set.Ici t ∩ Set.Iio δ) t =
        derivWithin (cumHazardFun μ) (Set.Ici t) t := by
      by_cases hd : DifferentiableWithinAt ℝ (cumHazardFun μ) (Set.Ici t) t
      · exact (hd.hasDerivWithinAt.mono inter_subset_left).derivWithin
          ((uniqueDiffWithinAt_Ici t).inter (Iio_mem_nhds hδ))
      · have hd' : ¬ DifferentiableWithinAt ℝ (cumHazardFun μ) (Set.Ici t ∩ Set.Iio δ) t :=
          fun h ↦ hd ⟨_, (hasDerivWithinAt_inter (Iio_mem_nhds hδ)).mp h.hasDerivWithinAt⟩
        rw [derivWithin_zero_of_not_differentiableWithinAt hd,
          derivWithin_zero_of_not_differentiableWithinAt hd']
    rw [hazardRate_def, ← heq]; exact hmono.derivWithin_nonneg

private theorem absolutelyContinuousOnInterval_cumHazardFun {μ : Measure ℝ} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a b)
    (hS : ∀ u ∈ Set.uIcc a b, 0 < survivalFun μ u) :
    AbsolutelyContinuousOnInterval (cumHazardFun μ) a b := by
  have hS_ac : AbsolutelyContinuousOnInterval (survivalFun μ) a b := by
    rw [funext (survivalFun_def μ)]
    exact (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub hac
  rw [funext (cumHazardFun_def μ)]; exact (hS_ac.log fun u hu ↦ (hS u hu).ne').neg

/-- Interval integrability of `hazardRate μ` where `cdf μ` is AC and survival stays positive. -/
theorem intervalIntegrable_hazardRate {μ : Measure ℝ} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a b)
    (hS : ∀ u ∈ Set.uIcc a b, 0 < survivalFun μ u) : IntervalIntegrable (hazardRate μ) volume a b :=
  (absolutelyContinuousOnInterval_cumHazardFun hac hS).intervalIntegrable_deriv.congr_ae
    (ae_restrict_of_ae (ae_hazardRate_eq_deriv_cumHazardFun μ).symm)

/-- Fundamental theorem of calculus for `hazardRate` on `uIcc a b`. -/
theorem integral_hazardRate_eq_sub_cumHazardFun {μ : Measure ℝ} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a b)
    (hS : ∀ u ∈ Set.uIcc a b, 0 < survivalFun μ u) :
    ∫ u in a..b, hazardRate μ u = cumHazardFun μ b - cumHazardFun μ a := by
  rw [intervalIntegral.integral_congr_ae
    ((ae_hazardRate_eq_deriv_cumHazardFun μ).mono fun _ h _ ↦ h)]
  exact (absolutelyContinuousOnInterval_cumHazardFun hac hS).integral_deriv_eq_sub

/-- Integral representation `cumHazardFun μ t = ∫ u in 0..t, hazardRate μ u` when `S_μ(0) = 1`. -/
theorem cumHazardFun_eq_integral_hazardRate {μ : Measure ℝ} {t : ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ u ∈ Set.uIcc 0 t, 0 < survivalFun μ u) :
    cumHazardFun μ t = ∫ u in (0 : ℝ)..t, hazardRate μ u := by
  rw [integral_hazardRate_eq_sub_cumHazardFun hac hS, cumHazardFun_of_survivalFun_eq_one h0,
    sub_zero]

/-- Constant right-hand hazard rate `r` of `expMeasure r` on `[0, ∞)` for `0 < r`. -/
theorem hazardRate_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    hazardRate (expMeasure r) t = r := by
  have hd : HasDerivWithinAt (fun u : ℝ ↦ r * u) r (Set.Ici t) t := by
    simpa using ((hasDerivAt_id t).const_mul r).hasDerivWithinAt
  exact (hd.congr (fun u hu ↦ cumHazardFun_expMeasure_of_nonneg hr (ht.trans hu))
    (cumHazardFun_expMeasure_of_nonneg hr ht)).derivWithin (uniqueDiffWithinAt_Ici t)

private theorem survivalFun_weibullMeasure_of_nonneg {k s t : ℝ}
    (hk : 0 < k) (hs : 0 < s) (ht : 0 ≤ t) :
    survivalFun (TauCeti.Probability.weibullMeasure k s) t = Real.exp (-(t / s) ^ k) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_weibullMeasure_eq hk hs]
  rcases ht.eq_or_lt with rfl | ht' <;> simp [*, Real.zero_rpow hk.ne', not_le.mpr]

private theorem survivalFun_weibullMeasure_pos {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (t : ℝ) :
    0 < survivalFun (TauCeti.Probability.weibullMeasure k s) t :=
  survivalFun_pos_iff_cdf_lt_one.mpr (TauCeti.Probability.cdf_weibullMeasure_lt_one hk hs t)

private theorem cumHazardFun_weibullMeasure_of_nonneg {k s t : ℝ}
    (hk : 0 < k) (hs : 0 < s) (ht : 0 ≤ t) :
    cumHazardFun (TauCeti.Probability.weibullMeasure k s) t = (t / s) ^ k := by
  rw [cumHazardFun_def, survivalFun_weibullMeasure_of_nonneg hk hs ht, Real.log_exp, neg_neg]

/-- Right-hand hazard rate `(k / s) * (t / s) ^ (k - 1)` of `weibullMeasure k s` on `(0, ∞)`. -/
theorem hazardRate_weibullMeasure {k s t : ℝ} (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    hazardRate (TauCeti.Probability.weibullMeasure k s) t = k / s * (t / s) ^ (k - 1) := by
  have hd := TauCeti.Probability.hasDerivAt_neg_log_one_sub_cdf_weibullMeasure hk hs ht
  rw [show (fun u ↦ -Real.log (1 - cdf (TauCeti.Probability.weibullMeasure k s) u)) =
    cumHazardFun (TauCeti.Probability.weibullMeasure k s) by
      ext u; rw [cumHazardFun_def, survivalFun_def]] at hd
  exact (hazardRate_eq_deriv_cumHazardFun hd.differentiableAt).trans hd.deriv

/-- Right-hand hazard rate `η * b * exp (b * t)` of `gompertzMeasure η b` on `[0, ∞)`. -/
theorem hazardRate_gompertzMeasure {η b t : ℝ} (hη : 0 < η) (hb : 0 < b) (ht : 0 ≤ t) :
    hazardRate (TauCeti.Probability.gompertzMeasure η b) t = η * b * Real.exp (b * t) := by
  have hfun : ∀ u ∈ Set.Ici t, cumHazardFun (TauCeti.Probability.gompertzMeasure η b) u =
      η * (Real.exp (b * u) - 1) := fun u hu ↦ by
    rw [cumHazardFun_def, survivalFun_def]
    exact TauCeti.Probability.neg_log_one_sub_cdf_gompertzMeasure hη hb (ht.trans hu)
  have h1 : HasDerivAt (fun u : ℝ ↦ η * (Real.exp (b * u) - 1)) (η * (Real.exp (b * t) * b)) t := by
    simpa using (((hasDerivAt_id t).const_mul b).exp.sub_const 1).const_mul η
  exact ((h1.congr_deriv (by ring)).hasDerivWithinAt.congr hfun
    (hfun t (le_rfl : t ∈ Set.Ici t))).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Right-hand hazard rate `1 / (b - t)` of `uniformMeasure a b` on `[a, b)` for `a < b`. -/
theorem hazardRate_uniformMeasure {a b t : ℝ} (hab : a < b) (hat : a ≤ t) (htb : t < b) :
    hazardRate (TauCeti.Probability.uniformMeasure a b) t = 1 / (b - t) := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hbt : 0 < b - t := sub_pos.mpr htb
  have hev : cumHazardFun (TauCeti.Probability.uniformMeasure a b) =ᶠ[𝓝[≥] t]
      fun u ↦ -Real.log ((b - u) / (b - a)) := by
    filter_upwards [Ico_mem_nhdsGE htb] with u ⟨htu, hub⟩
    rw [cumHazardFun_def, survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hab]
    by_cases hua : u ≤ a
    · have : u = a := le_antisymm hua (hat.trans htu); subst this; simp [div_self hba.ne']
    · rw [ite_eq_right hua, ite_eq_right (not_le.mpr hub)]; congr 2; field_simp [hba.ne']; ring
  have hinner : HasDerivAt (fun u : ℝ ↦ (b - u) / (b - a)) (-1 / (b - a)) t := by
    simpa [neg_div] using ((hasDerivAt_id t).const_sub b).div_const (b - a)
  have hd : HasDerivAt (fun u : ℝ ↦ -Real.log ((b - u) / (b - a))) (1 / (b - t)) t :=
    (hinner.log (div_pos hbt hba).ne').neg.congr_deriv (by field_simp [hba.ne', hbt.ne'])
  exact (hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev
    (le_rfl : t ∈ Set.Ici t)).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Right-hand hazard rate `a / t` of `paretoMeasure k a` on `[k, ∞)` for `0 < k` and `0 < a`. -/
theorem hazardRate_paretoMeasure {k a t : ℝ} (hk : 0 < k) (ha : 0 < a) (hkt : k ≤ t) :
    hazardRate (paretoMeasure k a) t = a / t := by
  have ht : 0 < t := hk.trans_le hkt
  have hfun : ∀ u ∈ Set.Ici t,
      cumHazardFun (paretoMeasure k a) u = a * Real.log u - a * Real.log k := fun u hu ↦ by
    have hku : k ≤ u := hkt.trans hu; have hu0 : 0 < u := hk.trans_le hku
    rw [cumHazardFun_def, survivalFun_def, TauCeti.Probability.cdf_paretoMeasure_eq hk ha,
      ite_eq_right (not_lt.mpr hku), sub_sub_cancel, Real.log_rpow (div_pos hk hu0),
      Real.log_div hk.ne' hu0.ne']; ring
  have hd : HasDerivAt (fun u : ℝ ↦ a * Real.log u - a * Real.log k) (a / t) t := by
    simpa [div_eq_mul_inv] using
      ((Real.hasDerivAt_log ht.ne').const_mul a).sub_const (a * Real.log k)
  exact (hd.hasDerivWithinAt.congr hfun (hfun t (le_rfl : t ∈ Set.Ici t))).derivWithin
    (uniqueDiffWithinAt_Ici t)

/-- Right-hand hazard rate `lam ^ 2 * t / (1 + lam * t)` of `gammaMeasure 2 lam` on `[0, ∞)`. -/
theorem hazardRate_gammaMeasure_two {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    hazardRate (gammaMeasure 2 lam) t = lam ^ 2 * t / (1 + lam * t) := by
  have hfun : ∀ u ∈ Set.Ici t,
      cumHazardFun (gammaMeasure 2 lam) u = lam * u - Real.log (1 + lam * u) := fun u hu ↦ by
    have hlu : 0 ≤ lam * u := mul_nonneg hlam.le (ht.trans hu)
    have hpos : 0 < 1 + lam * u := by positivity
    rw [cumHazardFun_def, survivalFun_def, TauCeti.Probability.cdf_gammaMeasure_eq two_pos hlam,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      TauCeti.regularizedGamma_natCast (by decide) hlu, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      sub_sub_cancel]
    rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]; ring
  have hpos_t : 0 < 1 + lam * t := by positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ lam * u) lam t := by simpa using (hasDerivAt_id t).const_mul lam
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 + lam * u) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
  have hd := (h1.sub (h2.log hpos_t.ne')).congr_deriv
    (by field_simp [hpos_t.ne']; ring : _ = lam ^ 2 * t / (1 + lam * t))
  exact (hd.hasDerivWithinAt.congr hfun (hfun t (le_rfl : t ∈ Set.Ici t))).derivWithin
    (uniqueDiffWithinAt_Ici t)

private theorem derivWithin_Ici_comp_add_left_sub (g : ℝ → ℝ) (x t c : ℝ) :
    derivWithin (fun u ↦ g (x + u) - c) (Set.Ici t) t =
      derivWithin g (Set.Ici (x + t)) (x + t) := by
  let f₁ : ℝ → ℝ := fun u ↦ g (x + u) - c
  change derivWithin f₁ (Set.Ici t) t = derivWithin g (Set.Ici (x + t)) (x + t)
  by_cases hd : DifferentiableWithinAt ℝ g (Set.Ici (x + t)) (x + t)
  · have hin : HasDerivWithinAt (fun u : ℝ ↦ x + u) 1 (Set.Ici t) t := by
      simpa using ((hasDerivAt_id t).const_add x).hasDerivWithinAt
    have hcomp : HasDerivWithinAt f₁ (derivWithin g (Set.Ici (x + t)) (x + t)) (Set.Ici t) t := by
      simpa [f₁] using (hd.hasDerivWithinAt.scomp t hin
        fun u hu ↦ by simp only [mem_Ici] at hu ⊢; linarith).sub_const c
    exact hcomp.derivWithin (uniqueDiffWithinAt_Ici t)
  · have hd' : ¬ DifferentiableWithinAt ℝ f₁ (Set.Ici t) t := fun h ↦ hd <| by
      have hin : HasDerivWithinAt (fun w : ℝ ↦ w - x) 1 (Set.Ici (x + t)) (x + t) := by
        simpa using ((hasDerivAt_id (x + t)).sub_const x).hasDerivWithinAt
      have hcomp := (h.hasDerivWithinAt.scomp_of_eq (x + t) hin
        (fun w hw ↦ by simp only [mem_Ici] at hw ⊢; linarith) (by ring)).add_const c
      exact (hcomp.congr (fun w _ ↦ by dsimp [f₁, Function.comp]; ring_nf)
        (by dsimp [f₁, Function.comp]; ring_nf) :
        HasDerivWithinAt g _ (Set.Ici (x + t)) (x + t)).differentiableWithinAt
    rw [derivWithin_zero_of_not_differentiableWithinAt hd,
      derivWithin_zero_of_not_differentiableWithinAt hd']

/-- Bryson--Siddiqui excess-life shift for `hazardRate` of `thresholdExcessMeasure μ x`. -/
theorem hazardRate_thresholdExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {x t : ℝ}
    (ht : 0 ≤ t) (hS : 0 < survivalFun μ (x + t)) :
    hazardRate (thresholdExcessMeasure μ x) t = hazardRate μ (x + t) := by
  have hSx : 0 < survivalFun μ x := hS.trans_le (antitone_survivalFun μ (le_add_of_nonneg_right ht))
  obtain ⟨δ, hδ, hIcc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (rightContinuous_survivalFun μ (x + t) (Ioi_mem_nhds hS))
  have hev : cumHazardFun (thresholdExcessMeasure μ x) =ᶠ[𝓝[≥] t]
      fun u ↦ cumHazardFun μ (x + u) - cumHazardFun μ x := by
    filter_upwards [Icc_mem_nhdsGE (by linarith : t < δ - x)] with u ⟨htu, hub⟩
    rw [cumHazardFun_def,
      survivalFun_thresholdExcessMeasure (survivalFun_pos_iff_cdf_lt_one.mp hSx) (ht.trans htu),
      Real.log_div (hIcc ⟨by linarith, by linarith⟩ : 0 < survivalFun μ (x + u)).ne' hSx.ne',
      cumHazardFun_def, cumHazardFun_def]; ring
  rw [hazardRate_def, hev.derivWithin_eq_of_mem (le_rfl : t ∈ Set.Ici t),
    derivWithin_Ici_comp_add_left_sub, ← hazardRate_def]

/-- Pointwise right-hand hazard additivity for nonempty finite independent minima. -/
theorem hazardRate_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) {t : ℝ}
    (hd : ∀ i, DifferentiableWithinAt ℝ (cumHazardFun (μ i)) (Set.Ici t) t)
    (hS : ∀ i, 0 < survivalFun (μ i) t) :
    hazardRate (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) t =
      ∑ i, hazardRate (μ i) t := by
  have hev : (∀ᶠ u in 𝓝[≥] t, ∀ i, 0 < survivalFun (μ i) u) :=
    eventually_all.mpr fun i ↦ rightContinuous_survivalFun (μ i) t (Ioi_mem_nhds (hS i))
  exact ((HasDerivWithinAt.fun_sum fun i _ ↦ (hd i).hasDerivWithinAt).congr_of_eventuallyEq
    (hev.mono fun u hu ↦ cumHazardFun_min_indep hindep hlaw hu)
    (cumHazardFun_min_indep hindep hlaw hS)).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Almost-everywhere right-hand hazard additivity for nonempty finite independent minima. -/
theorem ae_hazardRate_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) {a b : ℝ}
    (hS : ∀ u ∈ Set.uIcc a b, ∀ i, 0 < survivalFun (μ i) u) :
    ∀ᵐ u ∂volume, u ∈ Set.uIcc a b →
      hazardRate (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) u =
        ∑ i, hazardRate (μ i) u := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_differentiableAt_cumHazardFun (μ i)] with u hd hu
  exact hazardRate_min_indep hindep hlaw (fun i ↦ (hd i).differentiableWithinAt) (hS u hu)
end HazardRate

/-! ### 2. Interval arithmetic mean, failure rate average, and classical aging intensity -/

section AgingIntensity
/-- Interval arithmetic mean of `h` over `[s, s + t]`, equal to `h s` at `t = 0`. -/
noncomputable def intervalArithMean (h : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if t = 0 then h s else (∫ u in s..(s + t), h u) / t

/-- Definitional expansion of `intervalArithMean`. -/
theorem intervalArithMean_def (h : ℝ → ℝ) (t s : ℝ) :
    intervalArithMean h t s = if t = 0 then h s else (∫ u in s..(s + t), h u) / t := by rfl

/-- At horizon `t = 0`, `intervalArithMean h 0 s` evaluates to `h s`. -/
@[simp, grind =] theorem intervalArithMean_zero (h : ℝ → ℝ) (s : ℝ) :
    intervalArithMean h 0 s = h s := by simp [intervalArithMean_def]

/-- Away from `t = 0`, `intervalArithMean h t s = (∫ u in s..(s + t), h u) / t`. -/
theorem intervalArithMean_of_ne_zero (h : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    intervalArithMean h t s = (∫ u in s..(s + t), h u) / t := by
  rw [intervalArithMean_def, ite_eq_right ht]

/-- Arithmetic failure rate average `intervalArithMean (hazardRate μ) t 0`. -/
noncomputable def arithMeanHazard (μ : Measure ℝ) (t : ℝ) : ℝ :=
  intervalArithMean (hazardRate μ) t 0

/-- Definitional expansion of `arithMeanHazard`. -/
theorem arithMeanHazard_def (μ : Measure ℝ) (t : ℝ) :
    arithMeanHazard μ t = intervalArithMean (hazardRate μ) t 0 := by rfl

/-- At `t = 0`, `arithMeanHazard μ 0 = hazardRate μ 0`. -/
@[simp, grind =] theorem arithMeanHazard_zero (μ : Measure ℝ) :
    arithMeanHazard μ 0 = hazardRate μ 0 := by simp [arithMeanHazard_def]

/-- For `t ≠ 0`, `arithMeanHazard μ t = (∫ u in 0..t, hazardRate μ u) / t`. -/
theorem arithMeanHazard_of_ne_zero (μ : Measure ℝ) {t : ℝ} (ht : t ≠ 0) :
    arithMeanHazard μ t = (∫ u in (0 : ℝ)..t, hazardRate μ u) / t := by
  rw [arithMeanHazard_def, intervalArithMean_of_ne_zero _ ht, zero_add]

/-- Ratio formula `arithMeanHazard μ t = cumHazardFun μ t / t` when `t ≠ 0` and `S_μ(0) = 1`. -/
theorem arithMeanHazard_eq_cumHazardFun_div {μ : Measure ℝ} {t : ℝ} (ht : t ≠ 0)
    (h0 : survivalFun μ 0 = 1) (hac : AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ u ∈ Set.uIcc 0 t, 0 < survivalFun μ u) :
    arithMeanHazard μ t = cumHazardFun μ t / t := by
  rw [arithMeanHazard_of_ne_zero μ ht, ← cumHazardFun_eq_integral_hazardRate h0 hac hS]

/-- Bryson--Siddiqui excess-life failure-rate-average shift for `thresholdExcessMeasure μ x`. -/
theorem arithMeanHazard_thresholdExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x t : ℝ} (ht : 0 ≤ t) (hS : 0 < survivalFun μ (x + t)) :
    arithMeanHazard (thresholdExcessMeasure μ x) t = intervalArithMean (hazardRate μ) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hazardRate_thresholdExcessMeasure le_rfl (by simpa using hS)]
  · rw [arithMeanHazard_of_ne_zero _ ht_pos.ne', intervalArithMean_of_ne_zero _ ht_pos.ne']
    congr 1
    rw [intervalIntegral.integral_congr fun u hu ↦ hazardRate_thresholdExcessMeasure
      ((Set.uIcc_of_le ht_pos.le ▸ hu).1) (hS.trans_le (antitone_survivalFun μ
        (by linarith [(Set.uIcc_of_le ht_pos.le ▸ hu).2]))),
      intervalIntegral.integral_comp_add_left (hazardRate μ) x, add_zero]

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, g i u) volume a b ∧
      (∫ u in a..b, ∑ i ∈ s, g i u) = ∑ i ∈ s, ∫ u in a..b, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s' hj ih =>
    obtain ⟨hsum, heq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hgj := hg j (Finset.mem_insert_self j s'); simp_rw [Finset.sum_insert hj]
    exact ⟨hgj.add hsum, by rw [intervalIntegral.integral_add hgj hsum, heq]⟩

/-- Finite-minimum additivity of `arithMeanHazard` for `t ≠ 0` under marginal AC and positivity. -/
theorem arithMeanHazard_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) {t : ℝ} (ht : t ≠ 0)
    (hac : ∀ i, AbsolutelyContinuousOnInterval (cdf (μ i)) 0 t)
    (hS : ∀ u ∈ Set.uIcc 0 t, ∀ i, 0 < survivalFun (μ i) u) :
    arithMeanHazard (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) t =
      ∑ i, arithMeanHazard (μ i) t := by
  simp_rw [arithMeanHazard_of_ne_zero _ ht, ← Finset.sum_div]; congr 1
  rw [intervalIntegral.integral_congr_ae
    ((ae_hazardRate_min_indep hindep hlaw hS).mono fun u hu hmem ↦ hu (uIoc_subset_uIcc hmem)),
    (intervalIntegral_finset_sum Finset.univ fun i _ ↦
      intervalIntegrable_hazardRate (hac i) fun u hu ↦ hS u hu i).2]

/-- Classical arithmetic aging intensity `hazardRate μ t / arithMeanHazard μ t`. -/
noncomputable def agingIntensity (μ : Measure ℝ) (t : ℝ) : ℝ := hazardRate μ t / arithMeanHazard μ t

/-- Definitional expansion of `agingIntensity`. -/
theorem agingIntensity_def (μ : Measure ℝ) (t : ℝ) :
    agingIntensity μ t = hazardRate μ t / arithMeanHazard μ t := by rfl

/-- Constant unit aging intensity `agingIntensity (expMeasure r) t = 1` on `[0, ∞)` (`0 < r`). -/
theorem agingIntensity_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    agingIntensity (expMeasure r) t = 1 := by
  rw [agingIntensity_def, hazardRate_expMeasure hr ht]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [arithMeanHazard_zero, hazardRate_expMeasure hr le_rfl, div_self hr.ne']
  · have hint : ∫ u in (0 : ℝ)..t, hazardRate (expMeasure r) u = r * t := by
      rw [intervalIntegral.integral_congr fun u hu ↦
        hazardRate_expMeasure hr ((Set.uIcc_of_le ht_pos.le ▸ hu).1)]; simp [mul_comm]
    rw [arithMeanHazard_of_ne_zero _ ht_pos.ne', hint, mul_div_cancel_right₀ _ ht_pos.ne',
      div_self hr.ne']

private theorem absolutelyContinuousOnInterval_cdf_weibullMeasure {k s : ℝ}
    (hk : 0 < k) (hs : 0 < s) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (cdf (TauCeti.Probability.weibullMeasure k s)) a b := by
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk hs
  exact TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
    (by rw [TauCeti.Probability.weibullMeasure_def,
      funext (TauCeti.Probability.weibullPDF_eq_ofReal k s)])
    (TauCeti.Probability.measurable_weibullPDFReal k s).aemeasurable
    (ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg k s)) a b

/-- Constant aging intensity `agingIntensity (weibullMeasure k s) t = k` on `(0, ∞)`. -/
theorem agingIntensity_weibullMeasure {k s t : ℝ} (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    agingIntensity (TauCeti.Probability.weibullMeasure k s) t = k := by
  have hts : 0 < t / s := div_pos ht hs
  have hS0 : survivalFun (TauCeti.Probability.weibullMeasure k s) 0 = 1 := by
    rw [survivalFun_weibullMeasure_of_nonneg hk hs le_rfl]; simp [Real.zero_rpow hk.ne']
  have hpow : (t / s) ^ k = (t / s) ^ (k - 1) * (t / s) := by
    rw [Real.rpow_sub_one hts.ne', div_mul_cancel₀ _ hts.ne']
  rw [agingIntensity_def, hazardRate_weibullMeasure hk hs ht,
    arithMeanHazard_eq_cumHazardFun_div ht.ne' hS0
      (absolutelyContinuousOnInterval_cdf_weibullMeasure hk hs 0 t)
      (fun u _ ↦ survivalFun_weibullMeasure_pos hk hs u),
    cumHazardFun_weibullMeasure_of_nonneg hk hs ht.le, hpow]
  field_simp [hs.ne', ht.ne', (Real.rpow_pos_of_pos hts (k - 1)).ne']

/-- **Nanda--Bhattacharjee--Alam (2007) Weibull characterization via aging intensity:** for `μ` on
`(0, ∞)` (`μ (Iic 0) = 0`) with `cdf μ` AC on `[0, t]`, differentiable on `(0, ∞)`, and `S_μ > 0`,
`agingIntensity μ = k` (`0 < k`) on `(0, ∞)` holds iff `μ = weibullMeasure k s` (`s > 0`). -/
theorem agingIntensity_eq_const_iff_weibullMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℝ} (hk : 0 < k) (h0 : μ (Set.Iic 0) = 0)
    (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hdiff : DifferentiableOn ℝ (cdf μ) (Set.Ioi 0)) :
    (∀ t > 0, agingIntensity μ t = k) ↔ ∃ s > 0, μ = TauCeti.Probability.weibullMeasure k s := by
  refine ⟨fun hL ↦ ?_, fun ⟨s, hs, hμ⟩ t ht ↦ hμ ▸ agingIntensity_weibullMeasure hk hs ht⟩
  have hS0 : survivalFun μ 0 = 1 := survivalFun_eq_one_of_measure_Iic_eq_zero h0
  have hS_uIcc : ∀ t > 0, ∀ u ∈ Set.uIcc 0 t, 0 < survivalFun μ u := fun t ht u hu ↦ by
    rw [Set.uIcc_of_le ht.le] at hu; exact (hS t ht).trans_le (antitone_survivalFun μ hu.2)
  have hΛ_pos : ∀ t > 0, 0 < cumHazardFun μ t := fun t ht ↦
    (cumHazardFun_nonneg μ t).lt_of_ne' fun hzero ↦ hk.ne <| by
      have hk0 := hL t ht
      rwa [agingIntensity_def, arithMeanHazard_eq_cumHazardFun_div ht.ne' hS0 (hac t ht)
        (hS_uIcc t ht), hzero, zero_div, div_zero] at hk0
  have hode : ∀ t > 0, hazardRate μ t = k * cumHazardFun μ t / t := fun t ht ↦ by
    have hk_eq := hL t ht
    rw [agingIntensity_def, arithMeanHazard_eq_cumHazardFun_div ht.ne' hS0 (hac t ht)
      (hS_uIcc t ht)] at hk_eq
    linarith [(div_eq_iff (div_pos (hΛ_pos t ht) ht).ne').mp hk_eq,
      mul_div_assoc k (cumHazardFun μ t) t]
  let g : ℝ → ℝ := fun t ↦ Real.log (cumHazardFun μ t) - k * Real.log t
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 t := fun t ht ↦ by
    have hcdf_t : DifferentiableAt ℝ (cdf μ) t := (hdiff t ht).differentiableAt (Ioi_mem_nhds ht)
    have hΛ_d := hasDerivAt_cumHazardFun hcdf_t.hasDerivAt (hS t ht)
    rw [← hazardRate_eq_div_of_hasDerivAt hcdf_t.hasDerivAt (hS t ht)] at hΛ_d
    refine ((hΛ_d.log (hΛ_pos t ht).ne').sub
      ((Real.hasDerivAt_log (mem_Ioi.mp ht).ne').const_mul k)).congr_deriv ?_
    rw [hode t ht]; field_simp [(hΛ_pos t ht).ne', (mem_Ioi.mp ht).ne']; ring
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hg_deriv t ht).deriv)
  set A : ℝ := cumHazardFun μ 1; have hA_pos : 0 < A := hΛ_pos 1 one_pos
  have hc1 : c = Real.log A := by
    have h1 := hc 1 one_pos; simp only [g, Real.log_one, mul_zero, sub_zero] at h1; exact h1.symm
  set s : ℝ := A ^ (-1 / k); have hs_pos : 0 < s := Real.rpow_pos_of_pos hA_pos _
  have hsA : A = (s ^ k)⁻¹ := by
    dsimp only [s]; rw [← Real.rpow_neg hs_pos.le, ← Real.rpow_mul hA_pos.le,
      show (-1 / k) * (-k) = 1 by field_simp [hk.ne'], Real.rpow_one]
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk hs_pos
  refine ⟨s, hs_pos, Measure.eq_of_cdf _ _ ?_⟩; ext t
  by_cases ht0 : t ≤ 0
  · have h00 : cdf μ 0 = 0 := by simp [cdf_eq_real, measureReal_def, h0]
    rw [le_antisymm ((monotone_cdf μ ht0).trans h00.le) (cdf_nonneg μ t),
      TauCeti.Probability.cdf_weibullMeasure_eq hk hs_pos, ite_eq_left ht0]
  · have ht_pos : 0 < t := not_le.mp ht0; have hgt := (hc t ht_pos).trans hc1
    have hlog_eq : Real.log (cumHazardFun μ t) = Real.log ((t / s) ^ k) := by
      have hrhs : Real.log ((t / s) ^ k) = k * Real.log t + Real.log A := by
        rw [Real.div_rpow ht_pos.le hs_pos.le, div_eq_mul_inv, ← hsA,
          Real.log_mul (Real.rpow_pos_of_pos ht_pos k).ne' hA_pos.ne', Real.log_rpow ht_pos]
      dsimp only [g] at hgt; linarith
    have hΛ_eq := congrArg Real.exp hlog_eq
    rw [Real.exp_log (hΛ_pos t ht_pos),
      Real.exp_log (Real.rpow_pos_of_pos (div_pos ht_pos hs_pos) k)] at hΛ_eq
    have hS_eq := survivalFun_eq_exp_neg_cumHazardFun (hS t ht_pos)
    rw [hΛ_eq, survivalFun_def] at hS_eq
    rw [TauCeti.Probability.cdf_weibullMeasure_eq hk hs_pos, ite_eq_right ht0]; linarith

/-- Exponential characterization via unit aging intensity (`k = 1` specialization). -/
theorem agingIntensity_eq_one_iff_expMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hdiff : DifferentiableOn ℝ (cdf μ) (Set.Ioi 0)) :
    (∀ t > 0, agingIntensity μ t = 1) ↔ ∃ r > 0, μ = expMeasure r := by
  rw [agingIntensity_eq_const_iff_weibullMeasure one_pos h0 hac hS hdiff]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s⁻¹, inv_pos.mpr hs,
      h.trans (TauCeti.Probability.weibullMeasure_one_eq_expMeasure s)⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r⁻¹, inv_pos.mpr hr, by
      rw [h, TauCeti.Probability.weibullMeasure_one_eq_expMeasure, inv_inv]⟩⟩
end AgingIntensity

/-! ### 3. Classical `IsIFRA` and `IsDFRA` aging classes (Birnbaum--Esary--Marshall 1966) -/

section IFRADFRA
/-- Increasing failure rate average (IFRA) class: $S_\mu(t)^\alpha \le S_\mu(\alpha t)$ for
$0 < \alpha \le 1$ and $t \ge 0$. -/
class IsIFRA (μ : Measure ℝ) : Prop where
  /-- Star-shaped survival-power inequality on `[0, ∞)`. -/
  survivalFun_rpow_le :
    ∀ ⦃α t : ℝ⦄, 0 < α → α ≤ 1 → 0 ≤ t → survivalFun μ t ^ α ≤ survivalFun μ (α * t)

/-- Decreasing failure rate average (DFRA) class: $S_\mu(\alpha t) \le S_\mu(t)^\alpha$ for
$0 < \alpha \le 1$ and $t \ge 0$. -/
class IsDFRA (μ : Measure ℝ) : Prop where
  /-- Reverse star-shaped survival-power inequality on `[0, ∞)`. -/
  survivalFun_le_rpow :
    ∀ ⦃α t : ℝ⦄, 0 < α → α ≤ 1 → 0 ≤ t → survivalFun μ (α * t) ≤ survivalFun μ t ^ α

/-- Characterization of `IsIFRA μ` on `[0, ∞)`. -/
@[simp, grind =] theorem isIFRA_iff {μ : Measure ℝ} :
    IsIFRA μ ↔ ∀ ⦃α t : ℝ⦄, 0 < α → α ≤ 1 → 0 ≤ t →
      survivalFun μ t ^ α ≤ survivalFun μ (α * t) :=
  ⟨fun h ↦ h.survivalFun_rpow_le, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsDFRA μ` on `[0, ∞)`. -/
@[simp, grind =] theorem isDFRA_iff {μ : Measure ℝ} :
    IsDFRA μ ↔ ∀ ⦃α t : ℝ⦄, 0 < α → α ≤ 1 → 0 ≤ t →
      survivalFun μ (α * t) ≤ survivalFun μ t ^ α :=
  ⟨fun h ↦ h.survivalFun_le_rpow, fun h ↦ ⟨h⟩⟩

private theorem cumHazardFun_le_mul_iff {μ : Measure ℝ} {α t : ℝ}
    (hSt : 0 < survivalFun μ t) (hSαt : 0 < survivalFun μ (α * t)) :
    cumHazardFun μ (α * t) ≤ α * cumHazardFun μ t ↔
      survivalFun μ t ^ α ≤ survivalFun μ (α * t) := by
  rw [survivalFun_eq_exp_neg_cumHazardFun hSt, survivalFun_eq_exp_neg_cumHazardFun hSαt,
    ← Real.exp_mul, Real.exp_le_exp]; constructor <;> intro h <;> linarith

private theorem mul_cumHazardFun_le_iff {μ : Measure ℝ} {α t : ℝ}
    (hSt : 0 < survivalFun μ t) (hSαt : 0 < survivalFun μ (α * t)) :
    α * cumHazardFun μ t ≤ cumHazardFun μ (α * t) ↔
      survivalFun μ (α * t) ≤ survivalFun μ t ^ α := by
  rw [survivalFun_eq_exp_neg_cumHazardFun hSt, survivalFun_eq_exp_neg_cumHazardFun hSαt,
    ← Real.exp_mul, Real.exp_le_exp]; constructor <;> intro h <;> linarith

/-- Every `IsIFRA` measure is unconditionally `IsNBU`. -/
theorem isNBU_of_isIFRA {μ : Measure ℝ} [IsIFRA μ] : IsNBU μ := by
  rw [isNBU_iff_cumHazardFun]; intro s t hs ht hst
  have hS0_pos : 0 < survivalFun μ 0 := hst.trans_le (antitone_survivalFun μ (add_nonneg hs ht))
  have hΛ0 : cumHazardFun μ 0 = 0 := by
    have hhalf := (cumHazardFun_le_mul_iff hS0_pos (by simpa using hS0_pos)).mpr
      (IsIFRA.survivalFun_rpow_le (α := 1 / 2) (t := 0) (by norm_num) (by norm_num) le_rfl)
    rw [mul_zero] at hhalf; linarith [cumHazardFun_nonneg μ 0]
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [hΛ0]
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp [hΛ0]
    · have hp : 0 < s + t := add_pos hs_pos ht_pos
      have h1 := (cumHazardFun_le_mul_iff hst (by
        rw [div_mul_cancel₀ _ hp.ne']
        exact hst.trans_le (antitone_survivalFun μ (le_add_of_nonneg_right ht)))).mpr
        (IsIFRA.survivalFun_rpow_le (div_pos hs_pos hp) ((div_le_one hp).mpr (by linarith)) hp.le)
      have h2 := (cumHazardFun_le_mul_iff hst (by
        rw [div_mul_cancel₀ _ hp.ne']
        exact hst.trans_le (antitone_survivalFun μ (le_add_of_nonneg_left hs)))).mpr
        (IsIFRA.survivalFun_rpow_le (div_pos ht_pos hp) ((div_le_one hp).mpr (by linarith)) hp.le)
      rw [div_mul_cancel₀ _ hp.ne'] at h1 h2
      linarith [show s / (s + t) * cumHazardFun μ (s + t) +
          t / (s + t) * cumHazardFun μ (s + t) = cumHazardFun μ (s + t) by field_simp [hp.ne']]

/-- Every `IsDFRA` measure is unconditionally `IsNWU`. -/
theorem isNWU_of_isDFRA {μ : Measure ℝ} [IsDFRA μ] : IsNWU μ := by
  rw [isNWU_iff_cumHazardFun]; intro s t hs ht hs_pos ht_pos
  rcases hs.eq_or_lt with rfl | hs_pos'
  · exact ⟨by simpa using ht_pos, by simp [cumHazardFun_nonneg μ 0]⟩
  · rcases ht.eq_or_lt with rfl | ht_pos'
    · exact ⟨by simpa using hs_pos, by simp [cumHazardFun_nonneg μ 0]⟩
    · have hp : 0 < s + t := add_pos hs_pos' ht_pos'
      have hst_pos : 0 < survivalFun μ (s + t) := by
        by_contra h0
        have hle := IsDFRA.survivalFun_le_rpow (μ := μ) (div_pos hs_pos' hp)
          ((div_le_one hp).mpr (by linarith)) hp.le
        rw [div_mul_cancel₀ _ hp.ne', le_antisymm (not_lt.mp h0) (survivalFun_nonneg μ (s + t)),
          Real.zero_rpow (div_pos hs_pos' hp).ne'] at hle
        exact hs_pos.not_ge hle
      have h1 := (mul_cumHazardFun_le_iff hst_pos (by rwa [div_mul_cancel₀ _ hp.ne'])).mpr
        (IsDFRA.survivalFun_le_rpow (div_pos hs_pos' hp) ((div_le_one hp).mpr (by linarith)) hp.le)
      have h2 := (mul_cumHazardFun_le_iff hst_pos (by rwa [div_mul_cancel₀ _ hp.ne'])).mpr
        (IsDFRA.survivalFun_le_rpow (div_pos ht_pos' hp) ((div_le_one hp).mpr (by linarith)) hp.le)
      rw [div_mul_cancel₀ _ hp.ne'] at h1 h2
      exact ⟨hst_pos, by linarith [show s / (s + t) * cumHazardFun μ (s + t) +
        t / (s + t) * cumHazardFun μ (s + t) = cumHazardFun μ (s + t) by field_simp [hp.ne']]⟩

/-- Any `IsDFRA` measure with `0 < survivalFun μ 0` has strictly positive survival everywhere. -/
theorem survivalFun_pos_of_isDFRA {μ : Measure ℝ} [IsDFRA μ] (h0 : 0 < survivalFun μ 0) (t : ℝ) :
    0 < survivalFun μ t := by
  let _ : IsNWU μ := isNWU_of_isDFRA; exact survivalFun_pos_of_isNWU h0 t

/-- Every `IsIFR` measure with unit initial survival `survivalFun μ 0 = 1` is `IsIFRA`. -/
theorem isIFRA_of_isIFR {μ : Measure ℝ} [IsIFR μ] (h0 : survivalFun μ 0 = 1) : IsIFRA μ := by
  have hconv := isIFR_iff_convexOn_cumHazardFun.mp ‹IsIFR μ›
  rw [isIFRA_iff]; intro α t hα hα1 ht
  rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
  · rw [← ht0, Real.zero_rpow hα.ne']; exact survivalFun_nonneg μ (α * t)
  · have hle := hconv.2 ⟨le_rfl, by linarith⟩ ⟨ht, ht_pos⟩
      (sub_nonneg.mpr hα1) hα.le (sub_add_cancel 1 α)
    simp only [smul_eq_mul, mul_zero, zero_add, cumHazardFun_of_survivalFun_eq_one h0] at hle
    exact (cumHazardFun_le_mul_iff ht_pos
      (ht_pos.trans_le (antitone_survivalFun μ (mul_le_of_le_one_left ht hα1)))).mp hle

/-- Every `IsDFR` measure is unconditionally `IsDFRA`. -/
theorem isDFRA_of_isDFR {μ : Measure ℝ} [IsDFR μ] : IsDFRA μ := by
  rw [isDFRA_iff]; intro α t hα hα1 ht
  rcases (survivalFun_nonneg μ 0).eq_or_lt with h0 | h0_pos
  · rw [le_antisymm ((antitone_survivalFun μ (mul_nonneg hα.le ht)).trans h0.symm.le)
      (survivalFun_nonneg μ (α * t))]
    exact Real.rpow_nonneg (survivalFun_nonneg μ t) α
  · obtain ⟨hpos, hconc⟩ := (isDFR_iff_concaveOn_cumHazardFun h0_pos).mp ‹IsDFR μ›
    have hge := hconc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
      (sub_nonneg.mpr hα1) hα.le (sub_add_cancel 1 α)
    simp only [smul_eq_mul, mul_zero, zero_add] at hge
    exact (mul_cumHazardFun_le_iff (hpos t ht) (hpos (α * t) (mul_nonneg hα.le ht))).mp
      (by linarith [mul_nonneg (sub_nonneg.mpr hα1) (cumHazardFun_nonneg μ 0)])

/-- Cumulative-hazard ray-slope characterization of `IsIFRA`. -/
theorem isIFRA_iff_monotoneOn_cumHazardFun_div {μ : Measure ℝ} :
    IsIFRA μ ↔ MonotoneOn (fun t ↦ cumHazardFun μ t / t) {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} := by
  rw [isIFRA_iff]; constructor
  · intro h s hs t ht hst; dsimp only; rw [div_le_div_iff₀ hs.1 ht.1]
    have hle := (cumHazardFun_le_mul_iff ht.2 (by rw [div_mul_cancel₀ _ ht.1.ne']; exact hs.2)).mpr
      (h (div_pos hs.1 ht.1) ((div_le_one ht.1).mpr hst) ht.1.le)
    rw [div_mul_cancel₀ _ ht.1.ne'] at hle
    have hmul := mul_le_mul_of_nonneg_right hle ht.1.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht.1.ne'] at hmul; linarith
  · intro hmono α t hα hα1 ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [mul_zero]
      rcases (survivalFun_nonneg μ 0).eq_or_lt with h0 | h0_pos
      · rw [← h0, Real.zero_rpow hα.ne']
      · obtain ⟨δ, hδ, hIcc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
          (rightContinuous_survivalFun μ 0 (Ioi_mem_nhds h0_pos))
        have hδ_pos : 0 < survivalFun μ δ := hIcc ⟨hδ.le, le_rfl⟩
        have hrc_Λ : Tendsto (cumHazardFun μ) (𝓝[>] 0) (𝓝 (cumHazardFun μ 0)) := by
          have hc : ContinuousWithinAt (cumHazardFun μ) (Set.Ici 0) 0 := by
            rw [funext (cumHazardFun_def μ)]
            exact ((rightContinuous_survivalFun μ 0).log h0_pos.ne').neg
          exact hc.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hrhs : Tendsto (fun u : ℝ ↦ u * (cumHazardFun μ δ / δ)) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds).mul_const (cumHazardFun μ δ / δ)
        have hbound : ∀ᶠ u in 𝓝[>] (0 : ℝ), cumHazardFun μ u ≤ u * (cumHazardFun μ δ / δ) := by
          filter_upwards [Ioo_mem_nhdsGT hδ] with u ⟨hu0, huδ⟩
          exact (div_le_iff₀' hu0).mp
            (hmono ⟨hu0, hδ_pos.trans_le (antitone_survivalFun μ huδ.le)⟩ ⟨hδ, hδ_pos⟩ huδ.le)
        have hΛ0 : cumHazardFun μ 0 = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto hrc_Λ hrhs hbound) (cumHazardFun_nonneg μ 0)
        have hS0 := survivalFun_eq_exp_neg_cumHazardFun h0_pos
        rw [hΛ0, neg_zero, Real.exp_zero] at hS0; simp [hS0]
    · rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | hSt
      · rw [← ht0, Real.zero_rpow hα.ne']; exact survivalFun_nonneg μ (α * t)
      · have hαt0 : 0 < α * t := mul_pos hα ht_pos
        have hαt_le : α * t ≤ t := mul_le_of_le_one_left ht_pos.le hα1
        have hSαt : 0 < survivalFun μ (α * t) := hSt.trans_le (antitone_survivalFun μ hαt_le)
        have hdiv : cumHazardFun μ (α * t) / (α * t) ≤ cumHazardFun μ t / t :=
          hmono ⟨hαt0, hSαt⟩ ⟨ht_pos, hSt⟩ hαt_le
        refine (cumHazardFun_le_mul_iff hSt hSαt).mp ?_
        have := (div_le_iff₀ hαt0).mp hdiv
        linarith [show cumHazardFun μ t / t * (α * t) = α * cumHazardFun μ t by
          field_simp [ht_pos.ne']]

/-- Cumulative-hazard ray-slope characterization of `IsDFRA` under `0 < survivalFun μ 0`. -/
theorem isDFRA_iff_antitoneOn_cumHazardFun_div {μ : Measure ℝ} (h0 : 0 < survivalFun μ 0) :
    IsDFRA μ ↔ (∀ t ≥ 0, 0 < survivalFun μ t) ∧
      AntitoneOn (fun t ↦ cumHazardFun μ t / t) (Set.Ioi 0) := by
  constructor
  · intro h
    have hpos : ∀ t ≥ 0, 0 < survivalFun μ t := fun t _ ↦ survivalFun_pos_of_isDFRA h0 t
    refine ⟨hpos, fun s hs t ht hst ↦ ?_⟩; dsimp only; rw [div_le_div_iff₀ ht hs]
    have hle := (mul_cumHazardFun_le_iff (hpos t (mem_Ioi.mp ht).le)
      (by rw [div_mul_cancel₀ _ (mem_Ioi.mp ht).ne']; exact hpos s (mem_Ioi.mp hs).le)).mpr
      (IsDFRA.survivalFun_le_rpow (div_pos hs ht) ((div_le_one ht).mpr hst) (mem_Ioi.mp ht).le)
    rw [div_mul_cancel₀ _ (mem_Ioi.mp ht).ne'] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (mem_Ioi.mp ht).le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (mem_Ioi.mp ht).ne'] at hmul; linarith
  · rintro ⟨hpos, hanti⟩
    rw [isDFRA_iff]; intro α t hα hα1 ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [mul_zero]; simpa using Real.rpow_le_rpow_of_exponent_ge h0 (survivalFun_le_one μ 0) hα1
    · have hαt0 : 0 < α * t := mul_pos hα ht_pos
      have hdiv : cumHazardFun μ t / t ≤ cumHazardFun μ (α * t) / (α * t) :=
        hanti hαt0 ht_pos (mul_le_of_le_one_left ht_pos.le hα1)
      refine (mul_cumHazardFun_le_iff (hpos t ht_pos.le) (hpos (α * t) hαt0.le)).mp ?_
      have := (le_div_iff₀ hαt0).mp hdiv
      linarith [show cumHazardFun μ t / t * (α * t) = α * cumHazardFun μ t by
        field_simp [ht_pos.ne']]

private theorem monotoneOn_and_antitoneOn_cumHazardFun_div_iff {μ : Measure ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t ≥ 0, 0 < survivalFun μ t) (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) :
    (MonotoneOn (fun t ↦ cumHazardFun μ t / t) (Set.Ioi 0) ↔ ∀ t > 0, 1 ≤ agingIntensity μ t) ∧
      (AntitoneOn (fun t ↦ cumHazardFun μ t / t) (Set.Ioi 0) ↔
        ∀ t > 0, agingIntensity μ t ≤ 1) := by
  have hS_uIcc : ∀ x > 0, ∀ u ∈ Set.uIcc 0 x, 0 < survivalFun μ u := fun x hx u hu ↦ by
    rw [Set.uIcc_of_le hx.le] at hu; exact hS u hu.1
  have hd : ∀ t > 0, 0 < cumHazardFun μ t ∧ HasDerivAt (fun u ↦ cumHazardFun μ u / u)
      ((hazardRate μ t * t - cumHazardFun μ t) / t ^ 2) t := fun t ht ↦ by
    have hcont_sub : ContinuousOn (hazardRate μ) (Set.Icc (t / 2) t) :=
      hh_cont.mono fun u hu ↦ mem_Ioi.mpr (by linarith [hu.1])
    have hΛ_pos : 0 < cumHazardFun μ t := by
      rw [cumHazardFun_eq_integral_hazardRate h0 (hac t ht) (hS_uIcc t ht),
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_hazardRate (hac (t / 2) (half_pos ht))
            (hS_uIcc (t / 2) (half_pos ht)))
          (hcont_sub.intervalIntegrable_of_Icc (half_lt_self ht).le)]
      have h1 : 0 ≤ ∫ u in (0 : ℝ)..(t / 2), hazardRate μ u :=
        intervalIntegral.integral_nonneg (half_pos ht).le fun u _ ↦ hazardRate_nonneg μ u
      linarith [intervalIntegral.integral_pos (half_lt_self ht) hcont_sub
        (fun u _ ↦ hazardRate_nonneg μ u) ⟨t, ⟨(half_lt_self ht).le, le_rfl⟩, hh_pos t ht⟩]
    have hprim : HasDerivAt (fun x ↦ cumHazardFun μ (t / 2) + ∫ u in (t / 2)..x, hazardRate μ u)
        (hazardRate μ t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hcont_sub.intervalIntegrable_of_Icc (half_lt_self ht).le)
        (hh_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
        ((hh_cont t ht).continuousAt (Ioi_mem_nhds ht))).const_add (cumHazardFun μ (t / 2))
    have hΛ_d : HasDerivAt (cumHazardFun μ) (hazardRate μ t) t := by
      refine hprim.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (half_lt_self ht) (lt_two_mul_self ht)] with x ⟨hx1, hx2⟩
      have hsub : Set.uIcc (t / 2) x ⊆ Set.uIcc 0 (2 * t) := fun u hu ↦ by
        rw [Set.uIcc_of_le hx1.le] at hu; rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * t)]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [integral_hazardRate_eq_sub_cumHazardFun ((hac (2 * t) (by linarith)).mono hsub)
        (fun u hu ↦ hS_uIcc (2 * t) (by linarith) u (hsub hu)), add_sub_cancel]
    exact ⟨hΛ_pos, by simpa using hΛ_d.fun_div (hasDerivAt_id' t) ht.ne'⟩
  have hcont_q : ContinuousOn (fun u ↦ cumHazardFun μ u / u) (Set.Ioi 0) :=
    fun t ht ↦ (hd t ht).2.differentiableAt.continuousAt.continuousWithinAt
  have hdiff_q : DifferentiableOn ℝ (fun u ↦ cumHazardFun μ u / u) (interior (Set.Ioi 0)) :=
    fun t ht ↦ by rw [interior_Ioi] at ht; exact (hd t ht).2.differentiableAt.differentiableWithinAt
  have hs1 : ∀ t > 0, 1 ≤ agingIntensity μ t ↔
      0 ≤ (hazardRate μ t * t - cumHazardFun μ t) / t ^ 2 := fun t ht ↦ by
    rw [agingIntensity_def, arithMeanHazard_eq_cumHazardFun_div ht.ne' h0 (hac t ht) (hS_uIcc t ht),
      one_le_div (div_pos (hd t ht).1 ht), div_le_iff₀ ht, div_nonneg_iff]
    exact ⟨fun h ↦ Or.inl ⟨by linarith, sq_nonneg t⟩, fun h ↦ h.elim (fun h1 ↦ by linarith [h1.1])
      (fun h2 ↦ absurd h2.2 (not_le.mpr (sq_pos_of_pos ht)))⟩
  have hs2 : ∀ t > 0, agingIntensity μ t ≤ 1 ↔
      (hazardRate μ t * t - cumHazardFun μ t) / t ^ 2 ≤ 0 := fun t ht ↦ by
    rw [agingIntensity_def, arithMeanHazard_eq_cumHazardFun_div ht.ne' h0 (hac t ht) (hS_uIcc t ht),
      div_le_one (div_pos (hd t ht).1 ht), le_div_iff₀ ht, div_nonpos_iff]
    exact ⟨fun h ↦ Or.inr ⟨by linarith, sq_nonneg t⟩,
      fun h ↦ h.elim (fun h1 ↦ absurd h1.2 (not_le.mpr (sq_pos_of_pos ht)))
        (fun h2 ↦ by linarith [h2.1])⟩
  refine ⟨⟨fun hm t ht ↦ ?_, fun hg ↦ monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont_q hdiff_q
      fun t ht ↦ by rw [interior_Ioi] at ht; rw [(hd t ht).2.deriv, ← hs1 t ht]; exact hg t ht⟩,
    ⟨fun ha t ht ↦ ?_, fun hl ↦ antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont_q hdiff_q
      fun t ht ↦ by rw [interior_Ioi] at ht; rw [(hd t ht).2.deriv, ← hs2 t ht]; exact hl t ht⟩⟩
  · rw [hs1 t ht, ← (hd t ht).2.deriv, ← derivWithin_of_isOpen isOpen_Ioi ht]
    exact hm.derivWithin_nonneg
  · rw [hs2 t ht, ← (hd t ht).2.deriv, ← derivWithin_of_isOpen isOpen_Ioi ht]
    exact ha.derivWithin_nonpos

/-- Aging-intensity characterization `IsIFRA μ ↔ ∀ t > 0, 1 ≤ agingIntensity μ t`. -/
theorem isIFRA_iff_one_le_agingIntensity {μ : Measure ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t ≥ 0, 0 < survivalFun μ t) (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) :
    IsIFRA μ ↔ ∀ t > 0, 1 ≤ agingIntensity μ t := by
  have hdom : {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} = Set.Ioi 0 := by
    ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS t (mem_Ioi.mp h).le⟩⟩
  rw [isIFRA_iff_monotoneOn_cumHazardFun_div, hdom]
  exact (monotoneOn_and_antitoneOn_cumHazardFun_div_iff h0 hac hS hh_pos hh_cont).1

/-- Aging-intensity characterization `IsDFRA μ ↔ ∀ t > 0, agingIntensity μ t ≤ 1`. -/
theorem isDFRA_iff_agingIntensity_le_one {μ : Measure ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t ≥ 0, 0 < survivalFun μ t) (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) :
    IsDFRA μ ↔ ∀ t > 0, agingIntensity μ t ≤ 1 := by
  rw [isDFRA_iff_antitoneOn_cumHazardFun_div (hS 0 le_rfl),
    (monotoneOn_and_antitoneOn_cumHazardFun_div_iff h0 hac hS hh_pos hh_cont).2]
  exact ⟨And.right, fun h ↦ ⟨hS, h⟩⟩

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (α : ℝ) : (∏ i ∈ s, g i) ^ α = ∏ i ∈ s, g i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert j s' hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      Real.mul_rpow (hg j (Finset.mem_insert_self j s'))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Closure of `IsIFRA` under nonempty finite independent minima. -/
theorem isIFRA_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsIFRA (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) :
    IsIFRA (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  rw [isIFRA_iff]; intro α t hα hα1 ht
  rw [survivalFun_min_indep hindep hlaw t, survivalFun_min_indep hindep hlaw (α * t),
    finset_prod_rpow Finset.univ _ (fun i _ ↦ survivalFun_nonneg (μ i) t) α]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (survivalFun_nonneg (μ i) t) α)
    (fun i _ ↦ IsIFRA.survivalFun_rpow_le hα hα1 ht)

/-- Closure of `IsDFRA` under nonempty finite independent minima. -/
theorem isDFRA_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsDFRA (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) :
    IsDFRA (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  rw [isDFRA_iff]; intro α t hα hα1 ht
  rw [survivalFun_min_indep hindep hlaw (α * t), survivalFun_min_indep hindep hlaw t,
    finset_prod_rpow Finset.univ _ (fun i _ ↦ survivalFun_nonneg (μ i) t) α]
  exact Finset.prod_le_prod₀ (fun i _ ↦ survivalFun_nonneg (μ i) (α * t))
    (fun i _ ↦ IsDFRA.survivalFun_le_rpow hα hα1 ht)

/-- Every positive-rate exponential law is IFRA. -/
theorem isIFRA_expMeasure {r : ℝ} (hr : 0 < r) : IsIFRA (expMeasure r) := by
  let _ : IsIFR (expMeasure r) := isIFR_expMeasure hr
  exact isIFRA_of_isIFR (by rw [survivalFun_expMeasure_of_nonneg hr le_rfl]; simp)

/-- Every positive-rate exponential law is DFRA. -/
theorem isDFRA_expMeasure {r : ℝ} (hr : 0 < r) : IsDFRA (expMeasure r) := by
  let _ : IsDFR (expMeasure r) := isDFR_expMeasure hr; exact isDFRA_of_isDFR

private theorem weibull_aging_criteria {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    (IsIFRA (TauCeti.Probability.weibullMeasure k s) ↔ 1 ≤ k) ∧
      (IsDFRA (TauCeti.Probability.weibullMeasure k s) ↔ k ≤ 1) := by
  have hS0 : survivalFun (TauCeti.Probability.weibullMeasure k s) 0 = 1 := by
    rw [survivalFun_weibullMeasure_of_nonneg hk hs le_rfl]; simp [Real.zero_rpow hk.ne']
  have hh_pos : ∀ t > 0, 0 < hazardRate (TauCeti.Probability.weibullMeasure k s) t := fun t ht ↦ by
    rw [hazardRate_weibullMeasure hk hs ht]; positivity
  have hh_cont : ContinuousOn (hazardRate (TauCeti.Probability.weibullMeasure k s)) (Set.Ioi 0) :=
    ContinuousOn.congr (by
      exact continuousOn_const.mul ((continuousOn_id.div_const s).rpow_const
        fun t (ht : 0 < t) ↦ Or.inl (div_pos ht hs).ne'))
      fun t ht ↦ hazardRate_weibullMeasure hk hs ht
  rw [isIFRA_iff_one_le_agingIntensity hS0 (fun t _ ↦
      absolutelyContinuousOnInterval_cdf_weibullMeasure hk hs 0 t)
      (fun t _ ↦ survivalFun_weibullMeasure_pos hk hs t) hh_pos hh_cont,
    isDFRA_iff_agingIntensity_le_one hS0 (fun t _ ↦
      absolutelyContinuousOnInterval_cdf_weibullMeasure hk hs 0 t)
      (fun t _ ↦ survivalFun_weibullMeasure_pos hk hs t) hh_pos hh_cont]
  exact ⟨⟨fun h ↦ by simpa [agingIntensity_weibullMeasure hk hs one_pos] using h 1 one_pos,
      fun h t ht ↦ by rwa [agingIntensity_weibullMeasure hk hs ht]⟩,
    ⟨fun h ↦ by simpa [agingIntensity_weibullMeasure hk hs one_pos] using h 1 one_pos,
      fun h t ht ↦ by rwa [agingIntensity_weibullMeasure hk hs ht]⟩⟩

/-- A Weibull law `weibullMeasure k s` with `1 ≤ k` and `0 < s` is IFRA. -/
theorem isIFRA_weibullMeasure {k s : ℝ} (hk : 1 ≤ k) (hs : 0 < s) :
    IsIFRA (TauCeti.Probability.weibullMeasure k s) :=
  (weibull_aging_criteria (zero_lt_one.trans_le hk) hs).1.mpr hk

/-- A Weibull law `weibullMeasure k s` with `0 < k ≤ 1` and `0 < s` is DFRA. -/
theorem isDFRA_weibullMeasure {k s : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (hs : 0 < s) :
    IsDFRA (TauCeti.Probability.weibullMeasure k s) := (weibull_aging_criteria hk0 hs).2.mpr hk1

/-- Weibull `weibullMeasure k s` with `0 < k < 1` and `0 < s` is strictly not IFRA. -/
theorem not_isIFRA_weibullMeasure {k s : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hs : 0 < s) :
    ¬ IsIFRA (TauCeti.Probability.weibullMeasure k s) :=
  fun h ↦ hk1.not_ge ((weibull_aging_criteria hk0 hs).1.mp h)

/-- Weibull `weibullMeasure k s` with `1 < k` and `0 < s` is strictly not DFRA. -/
theorem not_isDFRA_weibullMeasure {k s : ℝ} (hk1 : 1 < k) (hs : 0 < s) :
    ¬ IsDFRA (TauCeti.Probability.weibullMeasure k s) :=
  fun h ↦ hk1.not_ge ((weibull_aging_criteria (zero_lt_one.trans hk1) hs).2.mp h)

/-- Strict separation witness: a probability measure on `[0, ∞)` that is IFRA and not DFRA. -/
theorem exists_isIFRA_and_not_isDFRA :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsIFRA μ ∧ ¬ IsDFRA μ :=
  ⟨TauCeti.Probability.weibullMeasure 2 1,
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos one_pos,
    measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero 2 1),
    isIFRA_weibullMeasure (by norm_num) one_pos, not_isDFRA_weibullMeasure (by norm_num) one_pos⟩

/-- Strict separation witness: a probability measure on `[0, ∞)` that is DFRA and not IFRA. -/
theorem exists_isDFRA_and_not_isIFRA :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsDFRA μ ∧ ¬ IsIFRA μ :=
  ⟨TauCeti.Probability.weibullMeasure (1 / 2) 1,
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos,
    measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero (1 / 2) 1),
    isDFRA_weibullMeasure (by norm_num) (by norm_num) one_pos,
    not_isIFRA_weibullMeasure (by norm_num) (by norm_num) one_pos⟩
end IFRADFRA

/-! ### 4. Relative aging (`AgingFasterLe`, Sengupta--Deshpande 1994) -/

section RelativeAging
/-- Relative aging preorder $\mu \le_c \nu$ (Sengupta and Deshpande 1994): `μ` ages faster than
`ν` when `t ↦ hazardRate μ t / hazardRate ν t` is monotone nondecreasing on `(0, ∞)`. -/
def AgingFasterLe (μ ν : Measure ℝ) : Prop :=
  MonotoneOn (fun t ↦ hazardRate μ t / hazardRate ν t) (Set.Ioi 0)

/-- Definitional expansion of `AgingFasterLe`. -/
theorem agingFasterLe_def {μ ν : Measure ℝ} :
    AgingFasterLe μ ν ↔ MonotoneOn (fun t ↦ hazardRate μ t / hazardRate ν t) (Set.Ioi 0) := by rfl

/-- Characterization of `AgingFasterLe μ ν` on `(0, ∞)`. -/
@[simp, grind =] theorem agingFasterLe_iff {μ ν : Measure ℝ} :
    AgingFasterLe μ ν ↔ MonotoneOn (fun t ↦ hazardRate μ t / hazardRate ν t) (Set.Ioi 0) := by rfl

/-- `AgingFasterLe` is reflexive when `0 < hazardRate μ` on `(0, ∞)`. -/
theorem agingFasterLe_refl {μ : Measure ℝ} (hh : ∀ t > 0, 0 < hazardRate μ t) :
    AgingFasterLe μ μ := fun s hs t ht _ ↦ by
  dsimp only; rw [div_self (hh s hs).ne', div_self (hh t ht).ne']

/-- `AgingFasterLe` is transitive when `0 < hazardRate ν` on `(0, ∞)`. -/
theorem agingFasterLe_trans {μ ν ρ : Measure ℝ} (h₁ : AgingFasterLe μ ν)
    (h₂ : AgingFasterLe ν ρ) (hν : ∀ t > 0, 0 < hazardRate ν t) :
    AgingFasterLe μ ρ := fun s hs t ht hst ↦ by
  have h12 : hazardRate μ s / hazardRate ν s ≤ hazardRate μ t / hazardRate ν t := h₁ hs ht hst
  have h23 : hazardRate ν s / hazardRate ρ s ≤ hazardRate ν t / hazardRate ρ t := h₂ hs ht hst
  dsimp only
  rw [← div_mul_div_cancel₀ (a := hazardRate μ s) (c := hazardRate ρ s) (hν s hs).ne',
    ← div_mul_div_cancel₀ (a := hazardRate μ t) (c := hazardRate ρ t) (hν t ht).ne']
  exact mul_le_mul h12 h23 (div_nonneg (hazardRate_nonneg ν s) (hazardRate_nonneg ρ s))
    (div_nonneg (hazardRate_nonneg μ t) (hazardRate_nonneg ν t))

/-- Logarithmic hazard-ratio characterization of `AgingFasterLe` under positive hazard rates. -/
theorem agingFasterLe_iff_monotoneOn_log_div {μ ν : Measure ℝ}
    (hμ : ∀ t > 0, 0 < hazardRate μ t) (hν : ∀ t > 0, 0 < hazardRate ν t) :
    AgingFasterLe μ ν ↔
      MonotoneOn (fun t ↦ Real.log (hazardRate μ t / hazardRate ν t)) (Set.Ioi 0) := by
  rw [agingFasterLe_iff]
  exact ⟨fun h s hs t ht hst ↦ (Real.log_le_log_iff (div_pos (hμ s hs) (hν s hs))
      (div_pos (hμ t ht) (hν t ht))).mpr (h hs ht hst),
    fun h s hs t ht hst ↦ (Real.log_le_log_iff (div_pos (hμ s hs) (hν s hs))
      (div_pos (hμ t ht) (hν t ht))).mp (h hs ht hst)⟩

/-- Scale-free Weibull relative-aging characterization `AgingFasterLe ↔ k₂ ≤ k₁`. -/
theorem agingFasterLe_weibullMeasure_iff {k₁ s₁ k₂ s₂ : ℝ}
    (hk₁ : 0 < k₁) (hs₁ : 0 < s₁) (hk₂ : 0 < k₂) (hs₂ : 0 < s₂) :
    AgingFasterLe (TauCeti.Probability.weibullMeasure k₁ s₁)
      (TauCeti.Probability.weibullMeasure k₂ s₂) ↔ k₂ ≤ k₁ := by
  set C : ℝ := (k₁ / s₁ ^ k₁) / (k₂ / s₂ ^ k₂)
  have hC_pos : 0 < C := div_pos (div_pos hk₁ (Real.rpow_pos_of_pos hs₁ k₁))
    (div_pos hk₂ (Real.rpow_pos_of_pos hs₂ k₂))
  have hratio : ∀ t > 0, hazardRate (TauCeti.Probability.weibullMeasure k₁ s₁) t /
      hazardRate (TauCeti.Probability.weibullMeasure k₂ s₂) t = C * t ^ (k₁ - k₂) := fun t ht ↦ by
    rw [hazardRate_weibullMeasure hk₁ hs₁ ht, hazardRate_weibullMeasure hk₂ hs₂ ht,
      Real.div_rpow ht.le hs₁.le, Real.div_rpow ht.le hs₂.le,
      Real.rpow_sub_one hs₁.ne', Real.rpow_sub_one hs₂.ne']
    have hpow : t ^ (k₁ - 1) / t ^ (k₂ - 1) = t ^ (k₁ - k₂) := by
      rw [← Real.rpow_sub ht]; congr 1; ring
    dsimp only [C]; rw [← hpow]
    field_simp [hs₁.ne', hs₂.ne', hk₂.ne', (Real.rpow_pos_of_pos hs₁ k₁).ne',
      (Real.rpow_pos_of_pos hs₂ k₂).ne', (Real.rpow_pos_of_pos ht (k₂ - 1)).ne']
  rw [agingFasterLe_iff]; constructor
  · intro hmono
    have h12 : hazardRate (TauCeti.Probability.weibullMeasure k₁ s₁) 1 /
        hazardRate (TauCeti.Probability.weibullMeasure k₂ s₂) 1 ≤
        hazardRate (TauCeti.Probability.weibullMeasure k₁ s₁) 2 /
          hazardRate (TauCeti.Probability.weibullMeasure k₂ s₂) 2 :=
      hmono (one_pos : (1 : ℝ) ∈ Set.Ioi 0) (two_pos : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num)
    rw [hratio 1 one_pos, hratio 2 two_pos, Real.one_rpow, mul_one] at h12
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k₁ - k₂) := le_of_mul_le_mul_left (by linarith) hC_pos
    by_contra hlt; push Not at hlt
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by linarith : k₁ - k₂ < 0)]
  · intro hkle s hs t ht hst
    dsimp only; rw [hratio s hs, hratio t ht]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mem_Ioi.mp hs).le hst (sub_nonneg.mpr hkle)) hC_pos.le
end RelativeAging

end ProbabilityTheory
