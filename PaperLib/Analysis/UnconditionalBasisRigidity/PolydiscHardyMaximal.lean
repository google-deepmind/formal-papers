module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
public import PaperLib.Analysis.HarmonicAnalysis.Extrapolation
public import PaperLib.Analysis.MetricMeasure.MaximalFunction

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyBell
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Circle Geometry, Fefferman–Stein Maximal Bounds, and Radial Maximal Inequality

This module collects harmonic-analysis primitives on `AddCircle (1 : ℝ)` equipped with its
probability Haar measure `unitCircleMeasure`:

1. **Circle ball measure and tail integral (`CircleGeometry`)**:
   `unitCircleMeasure_eq_volume`, `unitCircleMeasure_ball_eq`, `unitCircleMeasure_ball_le`,
   `integral_inv_norm_sq_outside_ball_le`.
2. **Circle doubling, Fefferman–Stein, and kernel maximal bounds (`CircleMaximal`)**:
   `isDoublingMeasureWith_unitCircleMeasure`, `feffermanStein_circle`,
   `lintegral_rpow_uncenteredMaximal_circle_le`,
   `lintegral_cauchyKernel_mul_le_eight_mul_uncenteredMaximal`,
   `lintegral_poissonKernel_mul_le_sixteen_mul_uncenteredMaximal`.
3. **Radial maximal inequality (`RadialMaximal`)**:
   `norm_rpow_le_poissonIntegral_of_differentiableOn_ball`, `radialMaximalE`,
   `lintegral_radialMaximalE_rpow_le`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore

namespace PolydiscHardyMaximal

/-! ### Section 1: Circle Ball Measure and Tail Integral -/

section CircleGeometry

/-- The probability Haar measure `unitCircleMeasure` coincides with `volume` on
`AddCircle (1 : ℝ)`. -/
theorem unitCircleMeasure_eq_volume :
    unitCircleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
  rw [unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- Exact Haar measure of an open ball `Metric.ball c r` on `AddCircle (1 : ℝ)`. -/
theorem unitCircleMeasure_ball_eq (c : AddCircle (1 : ℝ)) (r : ℝ) :
    unitCircleMeasure (Metric.ball c r) = ENNReal.ofReal (min (2 * r) 1) := by
  have htrans : unitCircleMeasure (Metric.ball c r) =
      unitCircleMeasure (Metric.ball (0 : AddCircle (1 : ℝ)) r) := by
    have hpre0 : Metric.ball c r = (fun θ : AddCircle (1 : ℝ) ↦ θ - c) ⁻¹'
        Metric.ball (0 : AddCircle (1 : ℝ)) r := by
      ext θ; simp [Metric.mem_ball, dist_eq_norm]
    rw [hpre0, unitCircleMeasure_def]
    simpa [sub_eq_add_neg] using
      MeasureTheory.measure_preimage_add_right (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
        (-c) (Metric.ball (0 : AddCircle (1 : ℝ)) r)
  rw [htrans, unitCircleMeasure_eq_volume]
  have hind : (volume : Measure (AddCircle (1 : ℝ))) (Metric.ball (0 : AddCircle (1 : ℝ)) r) =
      ∫⁻ θ : AddCircle (1 : ℝ),
        (Metric.ball (0 : AddCircle (1 : ℝ)) r).indicator 1 θ := by
    rw [lintegral_indicator_one isOpen_ball.measurableSet]
  rw [hind, ← AddCircle.lintegral_preimage (T := (1 : ℝ)) (-1 / 2)]
  have htop : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [htop]
  have hsub_eq : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      (Metric.ball (0 : AddCircle (1 : ℝ)) r).indicator (1 : AddCircle (1 : ℝ) → ℝ≥0∞)
        (t : AddCircle (1 : ℝ)) =
      (Set.Ioo (-r) r).indicator (1 : ℝ → ℝ≥0∞) t := by
    intro t ht
    have habs : |t| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hnorm : ‖(t : AddCircle (1 : ℝ))‖ = |t| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs
    have hiff : (t : AddCircle (1 : ℝ)) ∈ Metric.ball (0 : AddCircle (1 : ℝ)) r ↔
        t ∈ Set.Ioo (-r) r := by
      rw [Metric.mem_ball, dist_zero_right, hnorm, abs_lt, Set.mem_Ioo]
    by_cases h : t ∈ Set.Ioo (-r) r
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  rw [setLIntegral_congr_fun measurableSet_Ioc hsub_eq,
    lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  rcases le_or_gt r (1 / 2) with hr_le | hr_gt
  · have hinter : Set.Ioo (-r) r ∩ Set.Ioc (-1 / 2 : ℝ) (1 / 2) = Set.Ioo (-r) r := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      constructor
      · exact fun h ↦ h.1
      · intro h; exact ⟨h, by linarith, by linarith⟩
    rw [hinter, Real.volume_Ioo, min_eq_left (by linarith)]
    congr 1; ring
  · have hinter : Set.Ioo (-r) r ∩ Set.Ioc (-1 / 2 : ℝ) (1 / 2) =
        Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      constructor
      · exact fun h ↦ h.2
      · intro h; exact ⟨⟨by linarith, by linarith⟩, h⟩
    rw [hinter, Real.volume_Ioc, min_eq_right (by linarith)]
    congr 1; ring

theorem unitCircleMeasure_ball_le (c : AddCircle (1 : ℝ)) {r : ℝ} (_hr : 0 ≤ r) :
    unitCircleMeasure (Metric.ball c r) ≤ ENNReal.ofReal (2 * r) := by
  rw [unitCircleMeasure_ball_eq]
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- Elementary tail integral bound on `AddCircle (1 : ℝ)`:
`∫_{‖θ - c‖ ≥ r} ‖θ - c‖⁻² dθ ≤ 2 / r` for every `c : AddCircle (1 : ℝ)` and `r > 0`. -/
theorem integral_inv_norm_sq_outside_ball_le (c : AddCircle (1 : ℝ)) {r : ℝ} (hr : 0 < r) :
    ∫ θ in {θ : AddCircle (1 : ℝ) | r ≤ ‖θ - c‖},
        (1 / ‖θ - c‖ ^ 2) ∂unitCircleMeasure ≤ 2 / r := by
  have hm_set : MeasurableSet {θ : AddCircle (1 : ℝ) | r ≤ ‖θ - c‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm |>.measurableSet
  rw [← integral_indicator hm_set]
  have hshift :
      (∫ θ : AddCircle (1 : ℝ),
        ({θ : AddCircle (1 : ℝ) | r ≤ ‖θ - c‖}).indicator
          (fun θ ↦ 1 / ‖θ - c‖ ^ 2) θ ∂unitCircleMeasure) =
      ∫ ψ : AddCircle (1 : ℝ),
        ({ψ : AddCircle (1 : ℝ) | r ≤ ‖ψ‖}).indicator
          (fun ψ ↦ 1 / ‖ψ‖ ^ 2) ψ ∂unitCircleMeasure := by
    have hcomp : ∀ θ : AddCircle (1 : ℝ),
        ({θ : AddCircle (1 : ℝ) | r ≤ ‖θ - c‖}).indicator
          (fun θ ↦ 1 / ‖θ - c‖ ^ 2) θ =
        ({ψ : AddCircle (1 : ℝ) | r ≤ ‖ψ‖}).indicator
          (fun ψ ↦ 1 / ‖ψ‖ ^ 2) (θ + -c) := fun θ ↦ by
      simp [sub_eq_add_neg, Set.indicator]
    simp_rw [hcomp]
    rw [unitCircleMeasure_def]
    exact MeasureTheory.integral_add_right_eq_self (μ := @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
      (fun ψ : AddCircle (1 : ℝ) ↦
        ({ψ : AddCircle (1 : ℝ) | r ≤ ‖ψ‖}).indicator (fun ψ ↦ 1 / ‖ψ‖ ^ 2) ψ) (-c)
  rw [hshift, unitCircleMeasure_eq_volume,
    ← AddCircle.integral_preimage (T := (1 : ℝ)) (-1 / 2)]
  have htop : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [htop]
  have hfun : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      ({ψ : AddCircle (1 : ℝ) | r ≤ ‖ψ‖}).indicator (fun ψ ↦ 1 / ‖ψ‖ ^ 2)
        (t : AddCircle (1 : ℝ)) =
      ({t : ℝ | r ≤ |t|}).indicator (fun t : ℝ ↦ 1 / t ^ 2) t := by
    intro t ht
    have habs : |t| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hnorm : ‖(t : AddCircle (1 : ℝ))‖ = |t| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs
    by_cases h : r ≤ |t|
    · have h' : (t : AddCircle (1 : ℝ)) ∈ {ψ : AddCircle (1 : ℝ) | r ≤ ‖ψ‖} := by
        simpa [hnorm] using h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h, hnorm, sq_abs]
    · have h' : (t : AddCircle (1 : ℝ)) ∉ {ψ : AddCircle (1 : ℝ) | r ≤ ‖ψ‖} := by
        simpa [hnorm] using h
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun]
  rcases le_or_gt (1 / 2 : ℝ) r with hr_big | hr_small
  · have hzero : ({t : ℝ | r ≤ |t|}).indicator (fun t : ℝ ↦ 1 / t ^ 2) =ᵐ[
        volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))] (fun _ : ℝ ↦ (0 : ℝ)) := by
      have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))),
          t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hsing : ({(1 / 2 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
          rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
        filter_upwards [hsing] with t ht hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
      filter_upwards [hne] with t ht
      have hlt : |t| < r :=
        lt_of_lt_of_le (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩) hr_big
      exact Set.indicator_of_notMem (not_le.mpr hlt) _
    rw [integral_congr_ae hzero, integral_zero]
    positivity
  · have hsplit_ae :
        ({t : ℝ | r ≤ |t|}).indicator (fun t : ℝ ↦ 1 / t ^ 2) =ᵐ[
          volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))]
        (fun t : ℝ ↦
          (Set.Ioc (-1 / 2 : ℝ) (-r)).indicator (fun t : ℝ ↦ 1 / t ^ 2) t +
          (Set.Ioc r (1 / 2 : ℝ)).indicator (fun t : ℝ ↦ 1 / t ^ 2) t) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      have hne_r : ({r} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
      filter_upwards [hne_r] with t htr ht
      rcases le_or_gt t (-r) with h1 | h2
      · have hm1 : t ∈ {t : ℝ | r ≤ |t|} := by
          change r ≤ |t|; rw [abs_of_neg (by linarith)]; linarith
        have hm2 : t ∈ Set.Ioc (-1 / 2 : ℝ) (-r) := ⟨ht.1, h1⟩
        have hm3 : t ∉ Set.Ioc r (1 / 2 : ℝ) := fun h ↦ by linarith [h.1]
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_notMem hm3,
          add_zero]
      · rcases lt_or_gt_of_ne htr with h3 | h4
        · have hm1 : t ∉ {t : ℝ | r ≤ |t|} := by
            change ¬(r ≤ |t|); rw [not_le, abs_lt]; exact ⟨h2, h3⟩
          have hm2 : t ∉ Set.Ioc (-1 / 2 : ℝ) (-r) := fun h ↦ by linarith [h.2]
          have hm3 : t ∉ Set.Ioc r (1 / 2 : ℝ) := fun h ↦ by linarith [h.1]
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2,
            Set.indicator_of_notMem hm3, add_zero]
        · have hm1 : t ∈ {t : ℝ | r ≤ |t|} := by
            change r ≤ |t|; rw [abs_of_pos (by linarith)]; exact h4.le
          have hm2 : t ∉ Set.Ioc (-1 / 2 : ℝ) (-r) := fun h ↦ by linarith [h.2]
          have hm3 : t ∈ Set.Ioc r (1 / 2 : ℝ) := ⟨h4, ht.2⟩
          rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_mem hm3,
            zero_add]
    have hcont_pos : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Icc r (1 / 2)) :=
      continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
    have hcont_neg : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Icc (-1 / 2) (-r)) :=
      continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [ht.2])
    have hint1 : IntegrableOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Ioc (-1 / 2 : ℝ) (-r)) volume :=
      (hcont_neg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Ioc r (1 / 2 : ℝ)) volume :=
      (hcont_pos.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint1' : Integrable ((Set.Ioc (-1 / 2 : ℝ) (-r)).indicator (fun t : ℝ ↦ 1 / t ^ 2))
        (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
      (hint1.integrable_indicator measurableSet_Ioc).restrict
    have hint2' : Integrable ((Set.Ioc r (1 / 2 : ℝ)).indicator (fun t : ℝ ↦ 1 / t ^ 2))
        (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
      (hint2.integrable_indicator measurableSet_Ioc).restrict
    rw [integral_congr_ae hsplit_ae, integral_add hint1' hint2']
    have hsub1 : Set.Ioc (-1 / 2 : ℝ) (-r) ⊆ Set.Ioc (-1 / 2 : ℝ) (1 / 2) :=
      Set.Ioc_subset_Ioc_right (by linarith)
    have hsub2 : Set.Ioc r (1 / 2 : ℝ) ⊆ Set.Ioc (-1 / 2 : ℝ) (1 / 2) :=
      Set.Ioc_subset_Ioc_left (by linarith)
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub1, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub2]
    have hderiv : ∀ t : ℝ, t ≠ 0 →
        HasDerivAt (fun x : ℝ ↦ -(x⁻¹)) (1 / t ^ 2) t := fun t ht ↦ by
      have h := (hasDerivAt_inv ht).neg
      convert h using 1
      ring
    have hval1 : ∫ t in Set.Ioc (-1 / 2 : ℝ) (-r), (1 / t ^ 2) = 1 / r - 2 := by
      rw [← intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ -r),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ -(x⁻¹))
          (fun t ht ↦ hderiv t (by rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.2]))
          (hcont_neg.intervalIntegrable_of_Icc (by linarith))]
      field_simp [hr.ne']
    have hval2 : ∫ t in Set.Ioc r (1 / 2 : ℝ), (1 / t ^ 2) = 1 / r - 2 := by
      rw [← intervalIntegral.integral_of_le (by linarith : r ≤ (1 / 2 : ℝ)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ -(x⁻¹))
          (fun t ht ↦ hderiv t (by rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1]))
          (hcont_pos.intervalIntegrable_of_Icc (by linarith))]
      field_simp [hr.ne']; ring
    rw [hval1, hval2]
    have : 1 / r - 2 + (1 / r - 2) = 2 / r - 4 := by ring
    linarith

end CircleGeometry

/-! ### Section 2: Circle Doubling, Fefferman–Stein, and Kernel Maximal Bounds -/

section CircleMaximal

/-- Every positive-radius open ball on `AddCircle (1 : ℝ)` has positive finite Haar measure. -/
theorem unitCircleMeasure_ball_pos_lt_top (c : AddCircle (1 : ℝ)) {r : ℝ} (hr : 0 < r) :
    0 < unitCircleMeasure (Metric.ball c r) ∧ unitCircleMeasure (Metric.ball c r) < ∞ := by
  rw [unitCircleMeasure_ball_eq]
  exact ⟨ENNReal.ofReal_pos.mpr (lt_min (by linarith) zero_lt_one), ENNReal.ofReal_lt_top⟩

/-- Upper bound for closed-ball Haar measure on `AddCircle (1 : ℝ)`. -/
theorem unitCircleMeasure_closedBall_le (c : AddCircle (1 : ℝ)) {r : ℝ} (_hr : 0 ≤ r) :
    unitCircleMeasure (Metric.closedBall c r) ≤ ENNReal.ofReal (min (2 * r) 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (min (2 * (r + (n + 1 : ℝ)⁻¹)) 1))
      atTop (𝓝 (ENNReal.ofReal (min (2 * r) 1))) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hadd : Tendsto (fun n : ℕ ↦ 2 * (r + (n + 1 : ℝ)⁻¹)) atTop (𝓝 (2 * (r + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
    rw [add_zero] at hadd
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hadd.min tendsto_const_nhds)
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have hsub : Metric.closedBall c r ⊆ Metric.ball c (r + (n + 1 : ℝ)⁻¹) :=
    Metric.closedBall_subset_ball (by linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity])
  exact (measure_mono hsub).trans_eq (unitCircleMeasure_ball_eq c _)

/-- `unitCircleMeasure` on `AddCircle (1 : ℝ)` is globally doubling with constant `2`. -/
theorem isDoublingMeasureWith_unitCircleMeasure :
    IsDoublingMeasureWith 2 unitCircleMeasure := by
  rw [isDoublingMeasureWith_iff]
  intro θ r hr
  have hmin : min (2 * (2 * r)) 1 ≤ 2 * min (2 * r) 1 := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact le_min (by linarith [min_le_left (2 * (2 * r)) 1])
      (by linarith [min_le_right (2 * (2 * r)) 1])
  calc
    unitCircleMeasure (Metric.closedBall θ (2 * r))
        ≤ ENNReal.ofReal (min (2 * (2 * r)) 1) :=
          unitCircleMeasure_closedBall_le θ (by positivity)
    _ ≤ ENNReal.ofReal (2 * min (2 * r) 1) := ENNReal.ofReal_le_ofReal hmin
    _ = (2 : ℝ≥0) * ENNReal.ofReal (min (2 * r) 1) := by
          rw [ENNReal.ofReal_mul zero_le_two]; norm_num
    _ = (2 : ℝ≥0) * unitCircleMeasure (Metric.ball θ r) := by
          rw [unitCircleMeasure_ball_eq]
    _ ≤ (2 : ℝ≥0) * unitCircleMeasure (Metric.closedBall θ r) :=
          mul_le_mul_right (measure_mono Metric.ball_subset_closedBall) _

/-- Full-range Fefferman–Stein vector-valued maximal inequality on `AddCircle (1 : ℝ)`. -/
theorem feffermanStein_circle {ι F : Type*} [Countable ι] [ENorm F] {p r : ℝ}
    (hp : 1 < p) (hr : 1 < r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : ι → AddCircle (1 : ℝ) → F),
      (∀ i, AEMeasurable (fun θ ↦ ‖f i θ‖ₑ) unitCircleMeasure) →
        ∫⁻ θ, (∑' i, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f i) θ ^ r) ^ (p / r)
            ∂unitCircleMeasure ≤
          (C : ℝ≥0∞) ^ p *
            ∫⁻ θ, (∑' i, ‖f i θ‖ₑ ^ r) ^ (p / r) ∂unitCircleMeasure :=
  MeasureTheory.exists_lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le
    isDoublingMeasureWith_unitCircleMeasure unitCircleMeasure_ball_pos_lt_top hp hr

/-- Scalar strong-type `(p, p)` (`1 < p`) inequality for `uncenteredMaximalFunction` on
`AddCircle (1 : ℝ)`. -/
theorem lintegral_rpow_uncenteredMaximal_circle_le {g : AddCircle (1 : ℝ) → ℝ≥0∞}
    (hg : AEMeasurable g unitCircleMeasure) {p : ℝ} (hp : 1 < p) :
    ∫⁻ θ, TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ ^ p ∂unitCircleMeasure ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (2 : ℝ≥0∞) ^ 6 *
        ∫⁻ θ, g θ ^ p ∂unitCircleMeasure := by
  simpa using
    isDoublingMeasureWith_unitCircleMeasure.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
      hg hp

/-- Ball integral dominated by ball measure times `uncenteredMaximalFunction` at any point inside
the ball. -/
theorem setLIntegral_le_measure_mul_uncenteredMaximal (g : AddCircle (1 : ℝ) → ℝ≥0∞)
    {c x : AddCircle (1 : ℝ)} {r : ℝ} (hx : x ∈ Metric.ball c r) :
    ∫⁻ y in Metric.ball c r, g y ∂unitCircleMeasure ≤
      unitCircleMeasure (Metric.ball c r) *
        TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx)
  have ⟨hpos, hlt⟩ := unitCircleMeasure_ball_pos_lt_top c hr
  have havg : ⨍⁻ y in Metric.ball c r, g y ∂unitCircleMeasure ≤
      TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
    simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction unitCircleMeasure g hx
  rw [setLAverage_eq] at havg
  calc
    ∫⁻ y in Metric.ball c r, g y ∂unitCircleMeasure
        = unitCircleMeasure (Metric.ball c r) *
            ((∫⁻ y in Metric.ball c r, g y ∂unitCircleMeasure) /
              unitCircleMeasure (Metric.ball c r)) := by
          rw [mul_comm, ENNReal.div_mul_cancel hpos.ne' hlt.ne]
    _ ≤ unitCircleMeasure (Metric.ball c r) *
          TauCeti.uncenteredMaximalFunction unitCircleMeasure g x :=
          mul_le_mul_right havg _

/-- Dyadic-annulus domination for the Cauchy kernel `δ / (δ^2 + ‖c - ψ‖^2)` at any point `x`
with `dist x c ≤ δ`: works both for centered (`c = x`) Poisson convolution and off-center
(`c = wavCenter e`, `x ∈ wavInterval e`) wavelet convolution. -/
theorem lintegral_cauchyKernel_mul_le_eight_mul_uncenteredMaximal
    (g : AddCircle (1 : ℝ) → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) {c x : AddCircle (1 : ℝ)}
    (hdist : dist x c ≤ δ) :
    ∫⁻ ψ, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure ≤
      8 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
  let B0 : Set (AddCircle (1 : ℝ)) := Metric.ball c (2 * δ)
  let A : ℕ → Set (AddCircle (1 : ℝ)) := fun k ↦
    Metric.ball c (2 ^ (k + 2) * δ) \ Metric.ball c (2 ^ (k + 1) * δ)
  have hcover : (Set.univ : Set (AddCircle (1 : ℝ))) ⊆ B0 ∪ ⋃ k : ℕ, A k := by
    intro ψ _
    by_cases h0 : dist ψ c < 2 * δ
    · exact Or.inl h0
    · right
      have hex : ∃ n : ℕ, dist ψ c < (2 : ℝ) ^ (n + 1) * δ := by
        obtain ⟨n, hn⟩ := exists_nat_gt (dist ψ c / δ)
        refine ⟨n, ?_⟩
        have h2 : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
          have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
          linarith
        have hlt : dist ψ c / δ < (2 : ℝ) ^ (n + 1) := hn.trans h2
        exact (div_lt_iff₀ hδ).mp hlt
      classical
      set n := Nat.find hex
      have hn_lt : dist ψ c < (2 : ℝ) ^ (n + 1) * δ := Nat.find_spec hex
      have hn_ne : n ≠ 0 := by
        intro hzero
        rw [hzero, zero_add, pow_one] at hn_lt
        exact h0 hn_lt
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      rw [hk] at hn_lt
      have hk_ge : ¬(dist ψ c < (2 : ℝ) ^ (k + 1) * δ) :=
        Nat.find_min hex (show k < n by omega)
      exact Set.mem_iUnion.mpr ⟨k, hn_lt, hk_ge⟩
  have hB0 : ∫⁻ ψ in B0, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure ≤
      4 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
    have hpt : ∀ ψ, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ≤
        ENNReal.ofReal (1 / δ) * g ψ := fun ψ ↦ by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      calc
        δ / (δ ^ 2 + ‖c - ψ‖ ^ 2) ≤ δ / δ ^ 2 :=
          div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos hδ) (by linarith [sq_nonneg ‖c - ψ‖])
        _ = 1 / δ := by field_simp [hδ.ne']
    have hxB0 : x ∈ B0 := Metric.mem_ball.mpr (by linarith)
    calc
      ∫⁻ ψ in B0, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure
          ≤ ∫⁻ ψ in B0, ENNReal.ofReal (1 / δ) * g ψ ∂unitCircleMeasure :=
            lintegral_mono hpt
      _ = ENNReal.ofReal (1 / δ) * ∫⁻ ψ in B0, g ψ ∂unitCircleMeasure :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / δ) *
            (unitCircleMeasure B0 *
              TauCeti.uncenteredMaximalFunction unitCircleMeasure g x) :=
            mul_le_mul_right (setLIntegral_le_measure_mul_uncenteredMaximal g hxB0) _
      _ ≤ ENNReal.ofReal (1 / δ) *
            (ENNReal.ofReal (2 * (2 * δ)) *
              TauCeti.uncenteredMaximalFunction unitCircleMeasure g x) :=
            mul_le_mul_right
              (mul_le_mul_left (unitCircleMeasure_ball_le c (by positivity)) _) _
      _ = 4 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have hmul : (1 / δ) * (2 * (2 * δ)) = 4 := by field_simp [hδ.ne']; ring
            rw [hmul, ENNReal.ofReal_ofNat]
  have hAk : ∀ k : ℕ,
      ∫⁻ ψ in A k, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure ≤
        (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k *
          TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
    intro k
    have hpt : ∀ ψ ∈ A k, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ≤
        ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ k * δ)) * g ψ := fun ψ hψ ↦ by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hge : (2 : ℝ) ^ (k + 1) * δ ≤ ‖c - ψ‖ := by
        have hnot : ¬dist ψ c < (2 : ℝ) ^ (k + 1) * δ := hψ.2
        rw [dist_comm, dist_eq_norm, not_lt] at hnot
        exact hnot
      have hsq : 4 * (4 : ℝ) ^ k * δ ^ 2 ≤ ‖c - ψ‖ ^ 2 := by
        have hpow : ((2 : ℝ) ^ (k + 1) * δ) ^ 2 = 4 * (4 : ℝ) ^ k * δ ^ 2 := by
          rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 + 2 * k by ring, pow_add, pow_mul]
          norm_num
        rw [← hpow]
        exact pow_le_pow_left₀ (by positivity) hge 2
      calc
        δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)
            ≤ δ / (4 * (4 : ℝ) ^ k * δ ^ 2) :=
              div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith [sq_nonneg δ])
        _ = 1 / (4 * (4 : ℝ) ^ k * δ) := by field_simp [hδ.ne']
    have hxAk : x ∈ Metric.ball c (2 ^ (k + 2) * δ) := by
      rw [Metric.mem_ball]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 k)
      nlinarith
    calc
      ∫⁻ ψ in A k, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure
          ≤ ∫⁻ ψ in A k, ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ k * δ)) * g ψ ∂unitCircleMeasure :=
            setLIntegral_mono' (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) hpt
      _ ≤ ∫⁻ ψ in Metric.ball c (2 ^ (k + 2) * δ),
            ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ k * δ)) * g ψ ∂unitCircleMeasure :=
            lintegral_mono_set Set.sdiff_subset
      _ = ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ k * δ)) *
            ∫⁻ ψ in Metric.ball c (2 ^ (k + 2) * δ), g ψ ∂unitCircleMeasure :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ k * δ)) *
            (unitCircleMeasure (Metric.ball c (2 ^ (k + 2) * δ)) *
              TauCeti.uncenteredMaximalFunction unitCircleMeasure g x) :=
            mul_le_mul_right (setLIntegral_le_measure_mul_uncenteredMaximal g hxAk) _
      _ ≤ ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ k * δ)) *
            (ENNReal.ofReal (2 * (2 ^ (k + 2) * δ)) *
              TauCeti.uncenteredMaximalFunction unitCircleMeasure g x) :=
            mul_le_mul_right
              (mul_le_mul_left (unitCircleMeasure_ball_le c (by positivity)) _) _
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k *
            TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have hmul : (1 / (4 * (4 : ℝ) ^ k * δ)) * (2 * ((2 : ℝ) ^ (k + 2) * δ)) =
                2 * (2⁻¹ : ℝ) ^ k := by
              have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
              have h2k : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
                rw [pow_add]; ring
              rw [h4k, h2k, inv_pow]
              field_simp [hδ.ne']
            rw [hmul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
              ENNReal.ofReal_ofNat]
  have htsum : ∑' k : ℕ, (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k = 4 := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
      exact ENNReal.sub_eq_of_eq_add (by simp) this.symm
    rw [hsub, inv_inv]
    norm_num
  calc
    ∫⁻ ψ, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure
        = ∫⁻ ψ in Set.univ, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ
            ∂unitCircleMeasure := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ ψ in B0 ∪ ⋃ k : ℕ, A k,
          ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure :=
          lintegral_mono_set hcover
    _ ≤ (∫⁻ ψ in B0, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure) +
          ∫⁻ ψ in ⋃ k : ℕ, A k,
            ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure :=
          lintegral_union_le _ _ _
    _ ≤ (∫⁻ ψ in B0, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure) +
          ∑' k : ℕ, ∫⁻ ψ in A k,
            ENNReal.ofReal (δ / (δ ^ 2 + ‖c - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ 4 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g x +
          ∑' k : ℕ, (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k *
            TauCeti.uncenteredMaximalFunction unitCircleMeasure g x :=
          add_le_add hB0 (tsum_le_tsum hAk)
    _ = (4 + ∑' k : ℕ, (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k) *
          TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
          rw [ENNReal.tsum_mul_right, add_mul]
    _ = 8 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g x := by
          rw [htsum]; norm_num

/-- Exact squared-chord identity `‖1 - r * e^{2πiψ}‖^2 = (1 - r)^2 + r * ‖e^{2πiψ} - 1‖^2`. -/
theorem norm_one_sub_mul_circleChar_sq (r : ℝ) (ψ : AddCircle (1 : ℝ)) :
    ‖(1 : ℂ) - (r : ℂ) * circleChar ψ‖ ^ 2 =
      (1 - r) ^ 2 + r * ‖circleChar ψ - 1‖ ^ 2 := by
  have h1 : ‖(1 : ℂ) - (r : ℂ) * circleChar ψ‖ ^ 2 =
      1 - 2 * r * (circleChar ψ).re + r ^ 2 := by
    have hns := Complex.normSq_sub (1 : ℂ) ((r : ℂ) * circleChar ψ)
    simp only [Complex.normSq_eq_norm_sq, norm_one, one_pow, one_mul, map_mul,
      Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.conj_re, Complex.norm_real,
      norm_circleChar, mul_one, Real.norm_eq_abs, sq_abs] at hns
    linarith
  have h2 : ‖circleChar ψ - 1‖ ^ 2 = 2 - 2 * (circleChar ψ).re := by
    have hns := Complex.normSq_sub (circleChar ψ) (1 : ℂ)
    simp only [Complex.normSq_eq_norm_sq, norm_circleChar, one_pow, map_one,
      mul_one] at hns
    linarith
  rw [h1, h2]; ring

/-- Pointwise Poisson maximal inequality on `AddCircle (1 : ℝ)` with explicit constant `16`. -/
theorem lintegral_poissonKernel_mul_le_sixteen_mul_uncenteredMaximal
    (g : AddCircle (1 : ℝ) → ℝ≥0∞) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) :
    ∫⁻ ψ, ENNReal.ofReal (poissonKernel r (θ - ψ)) * g ψ ∂unitCircleMeasure ≤
      16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ := by
  rcases le_or_gt (1 / 2 : ℝ) r with hr_ge | hr_lt
  · set δ : ℝ := 1 - r
    have hδ : 0 < δ := sub_pos.mpr hr1
    have hpt : ∀ ψ : AddCircle (1 : ℝ),
        poissonKernel r (θ - ψ) ≤ 2 * (δ / (δ ^ 2 + ‖θ - ψ‖ ^ 2)) := fun ψ ↦ by
      rw [poissonKernel_def]
      have hden : δ ^ 2 + ‖θ - ψ‖ ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)‖ ^ 2 := by
        rw [norm_one_sub_mul_circleChar_sq]
        have hch := PolydiscHardyWavelet.four_mul_norm_le_norm_circleChar_sub_one (θ - ψ)
        have hsq : 16 * ‖θ - ψ‖ ^ 2 ≤ ‖circleChar (θ - ψ) - 1‖ ^ 2 := by
          have : (4 * ‖θ - ψ‖) ^ 2 ≤ ‖circleChar (θ - ψ) - 1‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hch 2
          linarith
        have hrmul : 8 * ‖θ - ψ‖ ^ 2 ≤ r * ‖circleChar (θ - ψ) - 1‖ ^ 2 := by
          nlinarith [sq_nonneg ‖θ - ψ‖]
        linarith [sq_nonneg ‖θ - ψ‖]
      have hnum : 1 - r ^ 2 ≤ 2 * δ := by
        have : 1 - r ^ 2 = δ * (1 + r) := by dsimp [δ]; ring
        rw [this]; nlinarith
      calc
        (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)‖ ^ 2
            ≤ (2 * δ) / (δ ^ 2 + ‖θ - ψ‖ ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * (δ / (δ ^ 2 + ‖θ - ψ‖ ^ 2)) := by ring
    calc
      ∫⁻ ψ, ENNReal.ofReal (poissonKernel r (θ - ψ)) * g ψ ∂unitCircleMeasure
          ≤ ∫⁻ ψ, 2 * (ENNReal.ofReal (δ / (δ ^ 2 + ‖θ - ψ‖ ^ 2)) * g ψ)
              ∂unitCircleMeasure := by
            refine lintegral_mono fun ψ ↦ ?_
            rw [← mul_assoc]
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
            exact ENNReal.ofReal_le_ofReal (hpt ψ)
      _ = 2 * ∫⁻ ψ, ENNReal.ofReal (δ / (δ ^ 2 + ‖θ - ψ‖ ^ 2)) * g ψ ∂unitCircleMeasure :=
            lintegral_const_mul' 2 _ (by simp)
      _ ≤ 2 * (8 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ) :=
            mul_le_mul_right
              (lintegral_cauchyKernel_mul_le_eight_mul_uncenteredMaximal g hδ
                (by rw [dist_self]; exact hδ.le)) _
      _ = 16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ := by
            rw [← mul_assoc]; norm_num
  · have hP3 : ∀ ψ : AddCircle (1 : ℝ), poissonKernel r (θ - ψ) ≤ 3 := fun ψ ↦ by
      have hle := poissonKernel_le hr0 hr1 (θ - ψ)
      have hfrac : (1 + r) / (1 - r) ≤ 3 := by
        rw [div_le_iff₀ (sub_pos.mpr hr1)]; linarith
      exact hle.trans hfrac
    have huniv : Metric.ball θ 1 = Set.univ := by
      ext ψ
      simp only [Metric.mem_ball, Set.mem_univ, iff_true, dist_eq_norm]
      induction (ψ - θ) using QuotientAddGroup.induction_on with
      | H x =>
        have hnorm : ‖(x : AddCircle (1 : ℝ))‖ = |x - round x| := by
          simpa using AddCircle.norm_eq' (p := (1 : ℝ)) zero_lt_one (x := x)
        rw [hnorm]
        linarith [abs_sub_round x]
    have hμ1 : unitCircleMeasure (Metric.ball θ 1) = 1 := by
      rw [unitCircleMeasure_ball_eq]; norm_num
    calc
      ∫⁻ ψ, ENNReal.ofReal (poissonKernel r (θ - ψ)) * g ψ ∂unitCircleMeasure
          ≤ ∫⁻ ψ, 3 * g ψ ∂unitCircleMeasure := by
            refine lintegral_mono fun ψ ↦ mul_le_mul_left ?_ _
            simpa using ENNReal.ofReal_le_ofReal (hP3 ψ)
      _ = 3 * ∫⁻ ψ in Metric.ball θ 1, g ψ ∂unitCircleMeasure := by
            rw [huniv, Measure.restrict_univ, lintegral_const_mul' 3 _ (by simp)]
      _ ≤ 3 * (unitCircleMeasure (Metric.ball θ 1) *
            TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ) :=
            mul_le_mul_right
              (setLIntegral_le_measure_mul_uncenteredMaximal g (Metric.mem_ball_self zero_lt_one)) _
      _ = 3 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ := by rw [hμ1, one_mul]
      _ ≤ 16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ :=
            mul_le_mul_left (by norm_num) _

end CircleMaximal

/-! ### Section 3: Radial Maximal Function on the Unit Disc -/

section RadialMaximal

/-- Extension of the Hilbert-space-valued subharmonic Poisson majorant to maps `G : ℂ → H` that are
holomorphic on `Metric.ball 0 1` and continuous on `Metric.closedBall 0 1`. -/
theorem norm_rpow_le_poissonIntegral_of_differentiableOn_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {G : ℂ → H}
    (hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1))
    (hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    {q : ℝ} (hq : 0 < q) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    ‖G ((r : ℂ) * circleChar φ)‖ ^ q ≤
      ∫ ψ, poissonKernel r (φ - ψ) * ‖G (circleChar ψ)‖ ^ q ∂unitCircleMeasure := by
  let ρ : ℕ → ℝ := fun n ↦ 1 - (1 - r) / (2 * (n + 2 : ℝ))
  have hρ_gt : ∀ n : ℕ, r < ρ n := fun n ↦ by
    dsimp [ρ]
    have h1 : (1 - r) / (2 * (n + 2 : ℝ)) < 1 - r := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sub_pos.mpr hr1]
    linarith
  have hρ_lt : ∀ n : ℕ, ρ n < 1 := fun n ↦ by
    dsimp [ρ]
    have : (0 : ℝ) < (1 - r) / (2 * (n + 2 : ℝ)) := div_pos (sub_pos.mpr hr1) (by positivity)
    linarith
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ lt_of_le_of_lt hr0 (hρ_gt n)
  have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - r) / (2 * (n + 2 : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have := hinv.const_mul ((1 - r) / 2)
      rw [mul_zero] at this
      exact this.congr fun n ↦ by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    simpa using tendsto_const_nhds.sub h1
  have hstep : ∀ n : ℕ,
      ‖G ((r : ℂ) * circleChar φ)‖ ^ q ≤
        ∫ ψ, poissonKernel (r / ρ n) (φ - ψ) * ‖G ((ρ n : ℂ) * circleChar ψ)‖ ^ q
          ∂unitCircleMeasure := fun n ↦ by
    let Gn : ℂ → H := fun z ↦ G ((ρ n : ℂ) * z)
    have hGn : DifferentiableOn ℂ Gn (Metric.ball (0 : ℂ) (ρ n)⁻¹) :=
      hG_diff.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
        exact (mul_lt_mul_of_pos_left hz (hρ_pos n)).trans_eq (mul_inv_cancel₀ (hρ_pos n).ne')
    have hsub := norm_rpow_le_poissonIntegral_of_differentiableOn
      ((one_lt_inv₀ (hρ_pos n)).mpr (hρ_lt n)) hGn hq
      (div_nonneg hr0 (hρ_pos n).le) ((div_lt_one (hρ_pos n)).mpr (hρ_gt n)) φ
    have hval : Gn (((r / ρ n : ℝ) : ℂ) * circleChar φ) = G ((r : ℂ) * circleChar φ) := by
      dsimp only [Gn]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ r (hρ_pos n).ne']
    simpa only [Gn, hval] using hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG_cont
  have hB_lim : Tendsto
      (fun n : ℕ ↦ ∫ ψ, poissonKernel (r / ρ n) (φ - ψ) * ‖G ((ρ n : ℂ) * circleChar ψ)‖ ^ q
        ∂unitCircleMeasure)
      atTop
      (𝓝 (∫ ψ, poissonKernel r (φ - ψ) * ‖G (circleChar ψ)‖ ^ q ∂unitCircleMeasure)) := by
    set B : ℝ := (4 / (1 - r)) * (max M 0) ^ q
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
    · intro n
      have hcG : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ G ((ρ n : ℂ) * circleChar ψ)) :=
        hG_cont.comp_continuous (continuous_const.mul continuous_circleChar) fun ψ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ_pos n).le, norm_circleChar, mul_one]
          exact (hρ_lt n).le
      exact (((continuous_poissonKernel (div_nonneg hr0 (hρ_pos n).le)
          ((div_lt_one (hρ_pos n)).mpr (hρ_gt n))).comp
            (continuous_const.sub continuous_id)).mul
          (hcG.norm.rpow_const fun _ ↦ Or.inr hq.le)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun ψ ↦ ?_
      have hrn0 : 0 ≤ r / ρ n := div_nonneg hr0 (hρ_pos n).le
      have hrn1 : r / ρ n < 1 := (div_lt_one (hρ_pos n)).mpr (hρ_gt n)
      have hgap : (1 - r) / 2 ≤ 1 - r / ρ n := by
        have hρ_ge : (1 + r) / 2 ≤ ρ n := by
          dsimp [ρ]
          have : (1 - r) / (2 * (n + 2 : ℝ)) ≤ (1 - r) / 2 :=
            div_le_div_of_nonneg_left (sub_pos.mpr hr1).le zero_lt_two (by linarith)
          linarith
        have h1 : (1 - r) / 2 ≤ ρ n - r := by linarith
        have h2 : ρ n - r ≤ (ρ n - r) / ρ n :=
          (le_div_iff₀ (hρ_pos n)).mpr (by nlinarith [hρ_lt n, hρ_gt n])
        have h3 : (ρ n - r) / ρ n = 1 - r / ρ n := by field_simp [(hρ_pos n).ne']
        linarith
      have hP_le : poissonKernel (r / ρ n) (φ - ψ) ≤ 4 / (1 - r) := by
        have h1 := poissonKernel_le hrn0 hrn1 (φ - ψ)
        calc
          poissonKernel (r / ρ n) (φ - ψ) ≤ (1 + r / ρ n) / (1 - r / ρ n) := h1
          _ ≤ 2 / ((1 - r) / 2) := div_le_div₀ zero_le_two (by linarith) (by linarith) hgap
          _ = 4 / (1 - r) := by rw [div_div_eq_mul_div]; ring
      have hmem : (ρ n : ℂ) * circleChar ψ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hρ_pos n).le, norm_circleChar, mul_one]
        exact (hρ_lt n).le
      rw [Real.norm_of_nonneg (mul_nonneg (poissonKernel_nonneg hrn0 hrn1 _) (by positivity))]
      exact mul_le_mul hP_le
        (Real.rpow_le_rpow (norm_nonneg _) ((hM _ hmem).trans (le_max_left _ _)) hq.le)
        (by positivity) (by positivity)
    · refine Eventually.of_forall fun ψ ↦ ?_
      have hdiv_tend : Tendsto (fun n : ℕ ↦ r / ρ n) atTop (𝓝 r) := by
        simpa [Pi.div_def] using (tendsto_const_nhds (x := r)).div hρ_tend one_ne_zero
      have hP_tend : Tendsto (fun n : ℕ ↦ poissonKernel (r / ρ n) (φ - ψ)) atTop
          (𝓝 (poissonKernel r (φ - ψ))) := by
        have hcontP : ContinuousAt (fun s : ℝ ↦
            (1 - s ^ 2) / ‖(1 : ℂ) - (s : ℂ) * circleChar (φ - ψ)‖ ^ 2) r := by
          refine ContinuousAt.div (continuousAt_const.sub (continuousAt_id.pow 2))
            (((continuousAt_const.sub
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).norm).pow 2) ?_
          have hne : (1 : ℂ) - (r : ℂ) * circleChar (φ - ψ) ≠ 0 := by
            intro h0
            have h1 : ‖(r : ℂ) * circleChar (φ - ψ)‖ = 1 := by
              rw [← sub_eq_zero.mp h0, norm_one]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar,
              mul_one] at h1
            linarith
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
        simp_rw [poissonKernel_def]
        exact hcontP.tendsto.comp hdiv_tend
      have hG_tend : Tendsto (fun n : ℕ ↦ ‖G ((ρ n : ℂ) * circleChar ψ)‖ ^ q) atTop
          (𝓝 (‖G (circleChar ψ)‖ ^ q)) := by
        have harg : Tendsto (fun n : ℕ ↦ (ρ n : ℂ) * circleChar ψ) atTop
            (𝓝[Metric.closedBall (0 : ℂ) 1] (circleChar ψ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun n ↦ by
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hρ_pos n).le, norm_circleChar, mul_one]
              exact (hρ_lt n).le)
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ_tend).mul_const
            (circleChar ψ)
        exact ((hG_cont (circleChar ψ) (by simp)).tendsto.comp harg).norm.rpow_const
          (Or.inr hq.le)
      exact hP_tend.mul hG_tend
  exact ge_of_tendsto hB_lim (Eventually.of_forall hstep)

/-- Extended-nonnegative radial maximal function `N*(F)(θ) = sup_{0 ≤ r < 1} ‖F(r e^{2πiθ})‖ₑ`. -/
noncomputable def radialMaximalE {H : Type*} [NormedAddCommGroup H] (F : ℂ → H)
    (θ : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1), ‖F ((r : ℂ) * circleChar θ)‖ₑ

theorem enorm_apply_le_radialMaximalE {H : Type*} [NormedAddCommGroup H] (F : ℂ → H)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    ‖F ((r : ℂ) * circleChar θ)‖ₑ ≤ radialMaximalE F θ :=
  le_iSup_of_le r (le_iSup_of_le hr0 (le_iSup_of_le hr1 le_rfl))

/-- Pointwise domination of `radialMaximalE F θ ^ q` by `16 * M_u (‖F‖ₑ^q) θ` for all `q > 0`. -/
theorem radialMaximalE_rpow_le_sixteen_mul_uncenteredMaximal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℂ → H}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    {q : ℝ} (hq : 0 < q) (θ : AddCircle (1 : ℝ)) :
    radialMaximalE F θ ^ q ≤
      16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
        (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ := by
  set B : ℝ≥0∞ := 16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
    (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ
  have hle_inv : radialMaximalE F θ ≤ B ^ q⁻¹ := by
    refine iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ ?_
    have hrpow_le : ‖F ((r : ℂ) * circleChar θ)‖ₑ ^ q ≤ B := by
      have hsub := norm_rpow_le_poissonIntegral_of_differentiableOn_ball hF_diff hF_cont
        hq hr0 hr1 θ
      have hcF : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ ‖F (circleChar ψ)‖ ^ q) :=
        ((hF_cont.comp_continuous continuous_circleChar fun _ ↦ by simp).norm).rpow_const
          fun _ ↦ Or.inr hq.le
      have hint : Integrable (fun ψ ↦ poissonKernel r (θ - ψ) * ‖F (circleChar ψ)‖ ^ q)
          unitCircleMeasure :=
        (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).mul
          hcF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc
        ‖F ((r : ℂ) * circleChar θ)‖ₑ ^ q
            = ENNReal.ofReal (‖F ((r : ℂ) * circleChar θ)‖ ^ q) := by
              rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
        _ ≤ ENNReal.ofReal (∫ ψ, poissonKernel r (θ - ψ) * ‖F (circleChar ψ)‖ ^ q
              ∂unitCircleMeasure) := ENNReal.ofReal_le_ofReal hsub
        _ = ∫⁻ ψ, ENNReal.ofReal (poissonKernel r (θ - ψ) * ‖F (circleChar ψ)‖ ^ q)
              ∂unitCircleMeasure :=
              ofReal_integral_eq_lintegral_ofReal hint
                (Eventually.of_forall fun ψ ↦
                  mul_nonneg (poissonKernel_nonneg hr0 hr1 _) (by positivity))
        _ = ∫⁻ ψ, ENNReal.ofReal (poissonKernel r (θ - ψ)) * (‖F (circleChar ψ)‖ₑ ^ q)
              ∂unitCircleMeasure := by
              congr 1; funext ψ
              rw [ENNReal.ofReal_mul (poissonKernel_nonneg hr0 hr1 _),
                ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
        _ ≤ B := lintegral_poissonKernel_mul_le_sixteen_mul_uncenteredMaximal _ hr0 hr1 θ
    calc
      ‖F ((r : ℂ) * circleChar θ)‖ₑ
          = (‖F ((r : ℂ) * circleChar θ)‖ₑ ^ q) ^ q⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
      _ ≤ B ^ q⁻¹ := ENNReal.rpow_le_rpow hrpow_le (inv_nonneg.mpr hq.le)
  calc
    radialMaximalE F θ ^ q ≤ (B ^ q⁻¹) ^ q := ENNReal.rpow_le_rpow hle_inv hq.le
    _ = B := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

/-- **Hardy–Littlewood radial maximal inequality** in `L^s` for all `s > 0` and all complex Hilbert
spaces `H`, with universal constant `131072`. -/
theorem lintegral_radialMaximalE_rpow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℂ → H}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ θ, radialMaximalE F θ ^ s ∂unitCircleMeasure ≤
      131072 * ∫⁻ θ, ‖F (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure := by
  set q : ℝ := s / 2
  have hq : 0 < q := half_pos hs
  have hg_meas : AEMeasurable (fun ψ : AddCircle (1 : ℝ) ↦ ‖F (circleChar ψ)‖ₑ ^ q)
      unitCircleMeasure :=
    (((hF_cont.comp_continuous continuous_circleChar fun _ ↦ by simp).eNorm).measurable.pow_const
      q).aemeasurable
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      radialMaximalE F θ ^ s ≤
        256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) := fun θ ↦ by
    have hs2 : s = q * 2 := by dsimp [q]; ring
    rw [hs2, ENNReal.rpow_mul]
    calc
      (radialMaximalE F θ ^ q) ^ (2 : ℝ)
          ≤ (16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (radialMaximalE_rpow_le_sixteen_mul_uncenteredMaximal hF_diff hF_cont hq θ)
              zero_le_two
      _ = 256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
            congr 1; norm_num
  have hM2 := lintegral_rpow_uncenteredMaximal_circle_le hg_meas one_lt_two
  have hrhs_eq : (fun ψ : AddCircle (1 : ℝ) ↦ (‖F (circleChar ψ)‖ₑ ^ q) ^ (2 : ℝ)) =
      fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ s := by
    funext ψ
    rw [← ENNReal.rpow_mul, show q * 2 = s by dsimp [q]; ring]
  rw [hrhs_eq] at hM2
  calc
    ∫⁻ θ, radialMaximalE F θ ^ s ∂unitCircleMeasure
        ≤ ∫⁻ θ, 256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) ∂unitCircleMeasure :=
          lintegral_mono hpt
    _ = 256 * ∫⁻ θ, TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ψ ↦ ‖F (circleChar ψ)‖ₑ ^ q) θ ^ (2 : ℝ) ∂unitCircleMeasure :=
          lintegral_const_mul' 256 _ (by simp)
    _ ≤ 256 * (ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ θ, ‖F (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure) :=
          mul_le_mul_right hM2 _
    _ = 131072 * ∫⁻ θ, ‖F (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure := by
          rw [← mul_assoc]
          congr 1
          have h8 : (2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1) = 8 := by norm_num
          rw [h8, ENNReal.ofReal_ofNat]
          norm_num

end RadialMaximal

end PolydiscHardyMaximal
