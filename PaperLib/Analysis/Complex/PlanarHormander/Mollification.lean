module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.Complex.SubharmonicApproximation.Order
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Subharmonic Regularity, Local Integrability, and Radial Mollification

Establishes upper semicontinuity, measurability, radial circle-average monotonicity, local
integrability, and smooth radial subharmonic upper approximation (`Complex.planarRadialKernel` and
`Complex.planarRadialMollify`) for real-valued subharmonic functions `u : ℂ → ℝ`, all proved in
Lean with standard axioms.

## Main declarations

* `Complex.IsPlurisubharmonicOn.upperSemicontinuous_of_coe`,
  `Complex.IsPlurisubharmonicOn.measurable_of_coe`,
  `Complex.IsPlurisubharmonicOn.circleIntegrable_of_coe`,
  `Complex.IsPlurisubharmonicOn.le_circleAverage_of_coe`,
  `Complex.IsPlurisubharmonicOn.locallyIntegrable_of_coe`:
  regularity, circle-average inequality, and local integrability of real-valued planar
  subharmonic functions.
* `Complex.planarRadialKernel`, `Complex.planarRadialMollify`:
  explicit radial smooth mollifiers and smooth subharmonic upper approximations.
* `Complex.IsPlurisubharmonicOn.le_planarRadialMollify`,
  `Complex.IsPlurisubharmonicOn.isPlurisubharmonicOn_planarRadialMollify`,
  `Complex.IsPlurisubharmonicOn.tendsto_planarRadialMollify`:
  monotone decreasing approximation of real-valued planar subharmonic functions by smooth
  subharmonic functions.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Real Topology

namespace Complex

section PlanarSubharmonicMollify

/-- A real-valued function `u : ℂ → ℝ` whose coercion to `EReal` is plurisubharmonic on `Set.univ`
is upper semicontinuous on `ℂ`. -/
theorem IsPlurisubharmonicOn.upperSemicontinuous_of_coe {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) : UpperSemicontinuous u := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  have hpre : u ⁻¹' Ici c = (fun z ↦ (u z : EReal)) ⁻¹' Ici (c : EReal) := by
    ext z; simp [EReal.coe_le_coe_iff]
  rw [hpre]
  exact upperSemicontinuous_iff_isClosed_preimage.1
    (upperSemicontinuousOn_univ_iff.1 hu.upperSemicontinuousOn) (c : EReal)

/-- A real-valued planar subharmonic function is Borel measurable on `ℂ`. -/
theorem IsPlurisubharmonicOn.measurable_of_coe {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) : Measurable u :=
  hu.upperSemicontinuous_of_coe.measurable

private lemma exists_upper_bound_on_compact {u : ℂ → ℝ} (hu : UpperSemicontinuous u)
    {K : Set ℂ} (hK : IsCompact K) : ∃ M : ℝ, ∀ z ∈ K, u z ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨z₀, _, hz₀⟩ := (hu.upperSemicontinuousOn K).exists_isMaxOn hne hK
    exact ⟨u z₀, fun z hz ↦ isMaxOn_iff.1 hz₀ z hz⟩

private lemma circleDeficit_lintegral_le_of_pos {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) (z : ℂ) {r : ℝ} (_hr : 0 < r)
    {M : ℝ} (hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (circleMap z r θ) ≤ M) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z r θ))) ≤
      ENNReal.ofReal (M - u z) := by
  have hdef := hu.deficit_lintegral_le (mem_univ z) (v := (r : ℂ)) (subset_univ _) (M := M)
    fun θ hθ ↦ by
      have hpt : z + circleMap 0 1 θ • (r : ℂ) = circleMap z r θ := by
        simp [circleMap]; ring
      rw [hpt]
      exact EReal.coe_le_coe_iff.2 (hM θ hθ)
  have h1 : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ((M : EReal) - (u (z + circleMap 0 1 θ • (r : ℂ)) : EReal)).toENNReal =
        ENNReal.ofReal (M - u (circleMap z r θ)) := fun θ _ ↦ by
    have hpt : z + circleMap 0 1 θ • (r : ℂ) = circleMap z r θ := by
      simp [circleMap]; ring
    rw [hpt, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  rw [setLIntegral_congr_fun measurableSet_Ioc h1, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    at hdef
  exact hdef

private lemma circleIntegrable_of_coe_pos {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable u z r := by
  obtain ⟨M, hM⟩ := exists_upper_bound_on_compact hu.upperSemicontinuous_of_coe
    (isCompact_sphere z r)
  have hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (circleMap z r θ) ≤ M := fun θ _ ↦
    hM _ (circleMap_mem_sphere z hr.le θ)
  have hdef := circleDeficit_lintegral_le_of_pos hu z hr hM_θ
  have hmeas : Measurable fun θ : ℝ ↦ M - u (circleMap z r θ) :=
    measurable_const.sub (hu.measurable_of_coe.comp (measurable_circleMap z r))
  have hlt : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖M - u (circleMap z r θ)‖ₑ) < ⊤ := by
    have hsub : ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖M - u (circleMap z r θ)‖ₑ =
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z r θ)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ by
        rw [Real.eNorm_eq_ofReal (sub_nonneg.2 (hM_θ θ hθ))]
    rw [hsub]
    have hmul : ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z r θ)) ≤
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u z) := by
      have hne0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
      calc ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z r θ))
          = ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z r θ))) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u z) :=
            mul_le_mul_of_nonneg_left hdef zero_le
    exact hmul.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hint_diff : IntervalIntegrable (fun θ ↦ M - u (circleMap z r θ)) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2
      ⟨hmeas.aestronglyMeasurable, hlt⟩
  have hsub := intervalIntegrable_const (c := M).sub hint_diff
  exact ⟨hsub.1.congr_fun (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc,
    hsub.2.congr_fun (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc⟩

/-- Every real-valued planar subharmonic function is circle-integrable on every circle. -/
theorem IsPlurisubharmonicOn.circleIntegrable_of_coe {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) (z : ℂ) (r : ℝ) :
    CircleIntegrable u z r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hpos := circleIntegrable_of_coe_pos hu z (neg_pos.2 hr)
    have hper : Function.Periodic (fun θ ↦ u (circleMap z (-r) θ)) (2 * Real.pi) :=
      (periodic_circleMap z (-r)).comp u
    have hpi : IntervalIntegrable (fun θ ↦ u (circleMap z (-r) θ)) volume
        Real.pi (Real.pi + 2 * Real.pi) :=
      (hper.intervalIntegrable_iff (t₁ := Real.pi) (t₂ := 0)).2
        (by simpa [CircleIntegrable, zero_add] using hpos)
    have hcomp := hpi.comp_add_right Real.pi
    have h_eq : (fun θ : ℝ ↦ u (circleMap z (-r) (θ + Real.pi))) =
        fun θ : ℝ ↦ u (circleMap z r θ) := by
      ext θ
      rw [circleMap_neg_radius, add_assoc, ← two_mul, periodic_circleMap z r θ]
    rw [sub_self, add_sub_cancel_left] at hcomp
    rw [CircleIntegrable, ← h_eq]
    simpa [zero_add] using hcomp
  · simp [CircleIntegrable, circleMap_zero_radius]
  · exact circleIntegrable_of_coe_pos hu z hr

/-- Every real-valued planar subharmonic function satisfies `u z ≤ Real.circleAverage u z r`
for every `z : ℂ` and `r : ℝ`. -/
theorem IsPlurisubharmonicOn.le_circleAverage_of_coe {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) (z : ℂ) (r : ℝ) :
    u z ≤ Real.circleAverage u z r := by
  wlog hr : 0 ≤ r
  · have hle := this hu z (-r) (neg_nonneg.2 (not_le.1 hr).le)
    rwa [Real.circleAverage_neg_radius] at hle
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · obtain ⟨M, hM⟩ := exists_upper_bound_on_compact hu.upperSemicontinuous_of_coe
      (isCompact_closedBall z r)
    have hMz : u z ≤ M := hM z (mem_closedBall_self hr_pos.le)
    have hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (circleMap z r θ) ≤ M := fun θ _ ↦
      hM _ (sphere_subset_closedBall (circleMap_mem_sphere z hr_pos.le θ))
    have hdef := circleDeficit_lintegral_le_of_pos hu z hr_pos hM_θ
    have hint : IntegrableOn (fun θ ↦ M - u (circleMap z r θ)) (Ioc 0 (2 * Real.pi)) :=
      (intervalIntegrable_const.sub (hu.circleIntegrable_of_coe z r)).1
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
        fun θ ↦ M - u (circleMap z r θ) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ sub_nonneg.2 (hM_θ θ hθ)
    have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z r θ))) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - u (circleMap z r θ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le)] at hdef
    have hreal := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hMz)).1 hdef
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hu.circleIntegrable_of_coe z r),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, ← smul_eq_mul (2 * Real.pi)⁻¹,
      ← Real.circleAverage_def] at hreal
    linarith

private lemma lintegral_Ioo_neg_pi_pi_eq_Ioc {f : ℝ → ℝ≥0∞}
    (hf : Function.Periodic f (2 * Real.pi)) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi, f θ) = ∫⁻ θ in Ioc 0 (2 * Real.pi), f θ := by
  have h1 : (∫⁻ θ in Ioo (-Real.pi) Real.pi, f θ) = ∫⁻ θ in Ioc (-Real.pi) Real.pi, f θ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h2 : (∫⁻ θ in Ioc (-Real.pi) Real.pi, f θ) =
      ∫⁻ θ in Ioc (-Real.pi) (-Real.pi + 2 * Real.pi), f θ := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hadd : IsAddFundamentalDomain (AddSubgroup.zmultiples (2 * Real.pi))
      (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) volume :=
    isAddFundamentalDomain_Ioc Real.two_pi_pos (-Real.pi)
  have hadd0 : IsAddFundamentalDomain (AddSubgroup.zmultiples (2 * Real.pi))
      (Ioc 0 (0 + 2 * Real.pi)) volume :=
    isAddFundamentalDomain_Ioc Real.two_pi_pos 0
  have hper : ∀ (c : AddSubgroup.zmultiples (2 * Real.pi)) (x : ℝ), f (c +ᵥ x) = f x := by
    rintro ⟨c, n, rfl⟩ x
    change f (n • (2 * Real.pi) + x) = f x
    rw [add_comm]
    simpa [zsmul_eq_mul] using hf.int_mul n x
  rw [h1, h2]
  have heq := hadd.setLIntegral_eq hadd0 (f := f) hper
  simpa using heq

private lemma continuous_complex_polarCoord_symm :
    Continuous Complex.polarCoord.symm := by
  have h_eq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
    funext Complex.polarCoord_symm_apply
  rw [h_eq]
  fun_prop

/-- Every real-valued planar subharmonic function is locally integrable on `ℂ` with respect to
Lebesgue measure. -/
theorem IsPlurisubharmonicOn.locallyIntegrable_of_coe {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) : LocallyIntegrable u volume := by
  intro z₀
  refine ⟨ball z₀ 1, ball_mem_nhds z₀ one_pos, ?_⟩
  obtain ⟨M, hM⟩ := exists_upper_bound_on_compact hu.upperSemicontinuous_of_coe
    (isCompact_closedBall z₀ 1)
  have hM_ball : ∀ w ∈ ball z₀ 1, u w ≤ M := fun w hw ↦ hM w (ball_subset_closedBall hw)
  have hmeas : AEStronglyMeasurable (fun w ↦ M - u w) (volume.restrict (ball z₀ 1)) :=
    (measurable_const.sub hu.measurable_of_coe).aestronglyMeasurable
  have hlt : (∫⁻ w in ball z₀ 1, ‖M - u w‖ₑ) < ⊤ := by
    have h1 : (∫⁻ w in ball z₀ 1, ‖M - u w‖ₑ) =
        ∫⁻ w in ball z₀ 1, ENNReal.ofReal (M - u w) :=
      setLIntegral_congr_fun measurableSet_ball fun w hw ↦
        Real.eNorm_eq_ofReal (sub_nonneg.2 (hM_ball w hw))
    have htrans : (∫⁻ w in ball z₀ 1, ENNReal.ofReal (M - u w)) =
        ∫⁻ y in ball (0 : ℂ) 1, ENNReal.ofReal (M - u (z₀ + y)) := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_add_left_eq_self (fun y ↦ (ball z₀ 1).indicator
          (fun w ↦ ENNReal.ofReal (M - u w)) y) z₀]
      congr 1; ext y
      by_cases hy : y ∈ ball (0 : ℂ) 1
      · have hy' : z₀ + y ∈ ball z₀ 1 := by simpa [mem_ball, dist_eq_norm] using hy
        simp [hy, hy']
      · have hy' : z₀ + y ∉ ball z₀ 1 := by simpa [mem_ball, dist_eq_norm] using hy
        simp [hy, hy']
    have hlin_pc : (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
          (ball (0 : ℂ) 1).indicator (fun y ↦ ENNReal.ofReal (M - u (z₀ + y)))
            (Complex.polarCoord.symm p)) =
        ∫⁻ y in ball (0 : ℂ) 1, ENNReal.ofReal (M - u (z₀ + y)) := by
      have h_eq := Complex.lintegral_comp_polarCoord_symm
        ((ball (0 : ℂ) 1).indicator (fun y ↦ ENNReal.ofReal (M - u (z₀ + y))))
      rw [lintegral_indicator measurableSet_ball] at h_eq
      exact h_eq
    have hprod_eq : (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
          (ball (0 : ℂ) 1).indicator (fun y ↦ ENNReal.ofReal (M - u (z₀ + y)))
            (Complex.polarCoord.symm p)) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (M - u (z₀ + Complex.polarCoord.symm (r, θ))) := by
      have hset : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
      have h_integrand_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
          (ball (0 : ℂ) 1).indicator (fun y ↦ ENNReal.ofReal (M - u (z₀ + y)))
            (Complex.polarCoord.symm p)) :=
        (ENNReal.continuous_ofReal.measurable.comp measurable_fst).smul
          (((ENNReal.continuous_ofReal.measurable.comp (measurable_const.sub
            (hu.measurable_of_coe.comp (measurable_const.add measurable_id)))).indicator
              measurableSet_ball).comp continuous_complex_polarCoord_symm.measurable)
      have h_vol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [hset, h_vol_prod, ← Measure.prod_restrict,
        lintegral_prod _ h_integrand_meas.aemeasurable]
      have houter : ∀ r ∈ Ioi (0 : ℝ),
          (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r •
            (ball (0 : ℂ) 1).indicator (fun y ↦ ENNReal.ofReal (M - u (z₀ + y)))
              (Complex.polarCoord.symm (r, θ))) =
          (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (M - u (z₀ + Complex.polarCoord.symm (r, θ)))) r := by
        intro r hr
        by_cases hr1 : r < 1
        · have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr1⟩
          have h_congr : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r •
              (ball (0 : ℂ) 1).indicator (fun y ↦ ENNReal.ofReal (M - u (z₀ + y)))
                (Complex.polarCoord.symm (r, θ))) =
              ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal r *
                  ENNReal.ofReal (M - u (z₀ + Complex.polarCoord.symm (r, θ))) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
            have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hr1
            rw [indicator_of_mem hmem, smul_eq_mul]
          rw [h_congr, indicator_of_mem hr_mem, lintegral_const_mul _ (by
            exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.sub
              (hu.measurable_of_coe.comp (measurable_const.add
                (continuous_complex_polarCoord_symm.measurable.comp
                  (measurable_const.prodMk measurable_id))))))]
        · have hr_nmem : r ∉ Ioo (0 : ℝ) 1 := fun h ↦ hr1 h.2
          rw [indicator_of_notMem hr_nmem]
          refine setLIntegral_eq_zero measurableSet_Ioo fun θ _ ↦ ?_
          have hnot : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hr1
          rw [indicator_of_notMem hnot, smul_zero]; rfl
      rw [setLIntegral_congr_fun measurableSet_Ioi houter, ← lintegral_indicator measurableSet_Ioi,
        Set.indicator_indicator, Set.inter_eq_right.2 Ioo_subset_Ioi_self,
        lintegral_indicator measurableSet_Ioo]
    have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
        (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (M - u (z₀ + Complex.polarCoord.symm (r, θ)))) ≤
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u z₀) := fun r hr ↦ by
      have heq_cm : ∀ θ : ℝ, z₀ + Complex.polarCoord.symm (r, θ) = circleMap z₀ r θ := fun θ ↦ by
        simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]
      simp_rw [heq_cm]
      have hper : Function.Periodic (fun θ ↦ ENNReal.ofReal (M - u (circleMap z₀ r θ)))
          (2 * Real.pi) := (periodic_circleMap z₀ r).comp fun w ↦ ENNReal.ofReal (M - u w)
      rw [lintegral_Ioo_neg_pi_pi_eq_Ioc hper]
      have hdef := circleDeficit_lintegral_le_of_pos hu z₀ hr.1 fun θ _ ↦
        hM _ (closedBall_subset_closedBall hr.2.le
          (sphere_subset_closedBall (circleMap_mem_sphere z₀ hr.1.le θ)))
      have hne0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
      calc ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z₀ r θ))
          = ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap z₀ r θ))) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u z₀) :=
            mul_le_mul_of_nonneg_left hdef zero_le
    have hlt_outer : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (M - u (z₀ + Complex.polarCoord.symm (r, θ)))) < ⊤ :=
      calc ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (M - u (z₀ + Complex.polarCoord.symm (r, θ)))
          ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal 1 *
              (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u z₀)) := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hr.2.le) (hinner r hr)
        _ = (ENNReal.ofReal 1 * (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u z₀))) *
              volume (Ioo (0 : ℝ) 1) := setLIntegral_const _ _
        _ < ⊤ := by
            rw [Real.volume_Ioo, sub_zero]
            exact ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
              ENNReal.ofReal_lt_top
    rwa [h1, htrans, ← hlin_pc, hprod_eq]
  have hint_diff : IntegrableOn (fun w ↦ M - u w) (ball z₀ 1) volume := ⟨hmeas, hlt⟩
  have hint_M : IntegrableOn (fun _ : ℂ ↦ M) (ball z₀ 1) volume :=
    integrableOn_const (by simp [Complex.volume_ball])
  exact (hint_M.sub hint_diff).congr_fun (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring)
    measurableSet_ball

/-- Raw unnormalized smooth radial cutoff profile `Real.smoothTransition (2 - 2 * ‖z‖)`. -/
private noncomputable def planarRadialRaw (z : ℂ) : ℝ :=
  Real.smoothTransition (2 - 2 * ‖z‖)

private lemma planarRadialRaw_nonneg (z : ℂ) : 0 ≤ planarRadialRaw z :=
  Real.smoothTransition.nonneg _

private lemma planarRadialRaw_le_one (z : ℂ) : planarRadialRaw z ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma planarRadialRaw_eq_one_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    planarRadialRaw z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma planarRadialRaw_eq_zero_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    planarRadialRaw z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma contDiff_planarRadialRaw : ContDiff ℝ ∞ planarRadialRaw := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact planarRadialRaw_eq_one_of_norm_le (mem_ball_zero_iff.1 hw).le
  · exact Real.smoothTransition.contDiffAt.comp z
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm ℝ hz)))

private lemma support_planarRadialRaw : Function.support planarRadialRaw = ball (0 : ℂ) 1 := by
  ext z
  rw [Function.mem_support, ne_eq, planarRadialRaw, Real.smoothTransition.zero_iff_nonpos,
    mem_ball_zero_iff]
  constructor <;> intro h <;> linarith

private lemma tsupport_planarRadialRaw : tsupport planarRadialRaw = closedBall (0 : ℂ) 1 := by
  rw [tsupport, support_planarRadialRaw, closure_ball 0 one_ne_zero]

private lemma hasCompactSupport_planarRadialRaw : HasCompactSupport planarRadialRaw := by
  rw [HasCompactSupport, tsupport_planarRadialRaw]
  exact isCompact_closedBall 0 1

/-- Total Lebesgue integral `∫ z : ℂ, planarRadialRaw z` normalizing `planarRadialKernel`. -/
private noncomputable def planarRadialMass : ℝ := ∫ z : ℂ, planarRadialRaw z

private lemma planarRadialMass_pos : 0 < planarRadialMass := by
  have hint : Integrable planarRadialRaw volume :=
    contDiff_planarRadialRaw.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_planarRadialRaw
  exact integral_pos_of_integrable_nonneg_ne_zero contDiff_planarRadialRaw.continuous hint
    planarRadialRaw_nonneg (x := (0 : ℂ)) (by
      rw [planarRadialRaw_eq_one_of_norm_le (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 2)]; norm_num)

/-- Explicit normalized radial `C^∞` mollifier kernel on `ℂ` supported in `closedBall 0 δ`. -/
noncomputable def planarRadialKernel (δ : ℝ) (z : ℂ) : ℝ :=
  planarRadialMass⁻¹ * (δ ^ 2)⁻¹ * planarRadialRaw (δ⁻¹ • z)

private lemma planarRadialKernel_def (δ : ℝ) (z : ℂ) :
    planarRadialKernel δ z = planarRadialMass⁻¹ * (δ ^ 2)⁻¹ * planarRadialRaw (δ⁻¹ • z) := rfl

/-- Evenness of `Complex.planarRadialKernel` under negation. -/
@[simp]
theorem planarRadialKernel_neg (δ : ℝ) (z : ℂ) :
    planarRadialKernel δ (-z) = planarRadialKernel δ z := by
  simp only [planarRadialKernel_def, planarRadialRaw, smul_neg, norm_neg]

/-- Nonnegativity of `Complex.planarRadialKernel`. -/
theorem planarRadialKernel_nonneg (δ : ℝ) (z : ℂ) : 0 ≤ planarRadialKernel δ z := by
  refine mul_nonneg (mul_nonneg (inv_nonneg.2 planarRadialMass_pos.le) (by positivity))
    (planarRadialRaw_nonneg _)

/-- Smoothness (`C^∞`) of `Complex.planarRadialKernel δ`. -/
theorem contDiff_planarRadialKernel (δ : ℝ) : ContDiff ℝ ∞ (planarRadialKernel δ) :=
  contDiff_const.mul (contDiff_planarRadialRaw.comp (contDiff_id.const_smul δ⁻¹))

/-- Support inclusion of `Complex.planarRadialKernel δ` for `0 < δ`. -/
theorem support_planarRadialKernel_eq {δ : ℝ} (hδ : 0 < δ) :
    Function.support (planarRadialKernel δ) = ball (0 : ℂ) δ := by
  ext z
  have hfac : planarRadialMass⁻¹ * (δ ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero planarRadialMass_pos.ne') (inv_ne_zero (pow_ne_zero 2 hδ.ne'))
  rw [Function.mem_support, planarRadialKernel_def, mul_ne_zero_iff, and_iff_right hfac,
    ← Function.mem_support, support_planarRadialRaw, mem_ball_zero_iff, mem_ball_zero_iff,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), inv_mul_lt_iff₀ hδ, mul_one]

/-- Topological support of `Complex.planarRadialKernel δ` for `0 < δ`. -/
theorem tsupport_planarRadialKernel_eq {δ : ℝ} (hδ : 0 < δ) :
    tsupport (planarRadialKernel δ) = closedBall (0 : ℂ) δ := by
  rw [tsupport, support_planarRadialKernel_eq hδ, closure_ball 0 hδ.ne']

/-- Compact support of `Complex.planarRadialKernel δ`. -/
theorem hasCompactSupport_planarRadialKernel {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (planarRadialKernel δ) := by
  rw [HasCompactSupport, tsupport_planarRadialKernel_eq hδ]
  exact isCompact_closedBall 0 δ

/-- Radial symmetry of `Complex.planarRadialKernel δ` on circles centered at `0`. -/
theorem planarRadialKernel_circleMap {δ r : ℝ} (_hr : 0 ≤ r) (θ : ℝ) :
    planarRadialKernel δ (circleMap 0 r θ) = planarRadialKernel δ (r : ℂ) := by
  have hnorm : ‖δ⁻¹ • circleMap 0 r θ‖ = ‖δ⁻¹ • (r : ℂ)‖ := by
    simp [circleMap_zero, Complex.norm_real]
  simp only [planarRadialKernel_def, planarRadialRaw]
  rw [hnorm]

/-- Normalization `∫ z, planarRadialKernel δ z = 1` for `0 < δ`. -/
theorem integral_planarRadialKernel {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : ℂ, planarRadialKernel δ z = 1 := by
  have hcomp : ∫ z : ℂ, planarRadialRaw (δ⁻¹ • z) = δ ^ 2 * planarRadialMass := by
    have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) planarRadialRaw
      δ⁻¹ (hR := inv_nonneg.2 hδ.le)
    simp only [Complex.finrank_real_complex] at hsm
    rw [hsm, smul_eq_mul, inv_pow, inv_inv, mul_comm]
    exact mul_comm _ _
  simp only [planarRadialKernel_def, integral_const_mul]
  rw [hcomp]
  field_simp [planarRadialMass_pos.ne', hδ.ne']

/-- Scaling of the `L¹` gradient norm `∫ z, ‖fderiv ℝ (planarRadialKernel δ) z‖` for `0 < δ`. -/
theorem integral_norm_fderiv_planarRadialKernel {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : ℂ, ‖fderiv ℝ (planarRadialKernel δ) z‖ =
      δ⁻¹ * ∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖ := by
  have h1 : ∀ z : ℂ, planarRadialKernel δ z = (δ ^ 2)⁻¹ * planarRadialKernel 1 (δ⁻¹ • z) :=
    fun z ↦ by simp [planarRadialKernel_def]; ring
  have hfd : ∀ z : ℂ, fderiv ℝ (planarRadialKernel δ) z =
      ((δ ^ 2)⁻¹ * δ⁻¹) • fderiv ℝ (planarRadialKernel 1) (δ⁻¹ • z) := fun z ↦ by
    have hcomp : HasFDerivAt (fun x : ℂ ↦ (δ ^ 2)⁻¹ * planarRadialKernel 1 (δ⁻¹ • x))
        ((δ ^ 2)⁻¹ • ((fderiv ℝ (planarRadialKernel 1) (δ⁻¹ • z)).comp
          (δ⁻¹ • ContinuousLinearMap.id ℝ ℂ))) z :=
      (((contDiff_planarRadialKernel 1).differentiable (by simp) _).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul δ⁻¹)).const_mul (δ ^ 2)⁻¹
    rw [show planarRadialKernel δ = fun x : ℂ ↦ (δ ^ 2)⁻¹ * planarRadialKernel 1 (δ⁻¹ • x) from
      funext h1, hcomp.fderiv]
    ext v; simp [smul_smul, mul_assoc]
  have hint : ∀ z : ℂ, ‖fderiv ℝ (planarRadialKernel δ) z‖ =
      (δ ^ 2)⁻¹ * δ⁻¹ * ‖fderiv ℝ (planarRadialKernel 1) (δ⁻¹ • z)‖ := fun z ↦ by
    rw [hfd z, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp_rw [hint, integral_const_mul]
  have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun w : ℂ ↦ ‖fderiv ℝ (planarRadialKernel 1) w‖) δ⁻¹ (hR := inv_nonneg.2 hδ.le)
  simp only [Complex.finrank_real_complex, inv_pow, inv_inv, smul_eq_mul] at hsm
  rw [hsm, ← mul_assoc]
  have hmul : (δ ^ 2)⁻¹ * δ⁻¹ * δ ^ 2 = δ⁻¹ := by
    field_simp [hδ.ne']
  rw [hmul]

/-- Explicit radial `C^∞` mollification `u_δ = planarRadialKernel δ ⋆ u` of `u : ℂ → ℝ`. -/
noncomputable def planarRadialMollify (u : ℂ → ℝ) (δ : ℝ) : ℂ → ℝ :=
  (planarRadialKernel δ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

/-- Defining convolution formula for `Complex.planarRadialMollify`. -/
theorem planarRadialMollify_def (u : ℂ → ℝ) (δ : ℝ) (z : ℂ) :
    planarRadialMollify u δ z = ∫ y : ℂ, planarRadialKernel δ y * u (z - y) := by
  simp [planarRadialMollify, MeasureTheory.convolution_def]

/-- Smoothness (`C^∞`) of `Complex.planarRadialMollify u δ` for any locally integrable `u` and
`0 < δ`. -/
theorem contDiff_planarRadialMollify {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (planarRadialMollify u δ) :=
  (hasCompactSupport_planarRadialKernel hδ).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_planarRadialKernel δ) hu

private lemma integrable_planarRadialKernel_mul_sub_v2 {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Integrable (fun y : ℂ ↦ planarRadialKernel δ y * u (z - y)) volume :=
  (hasCompactSupport_planarRadialKernel hδ).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_planarRadialKernel δ).continuous hu z

/-- Upper bound on `Complex.planarRadialMollify u δ z` from any upper bound on `closedBall z δ`. -/
theorem planarRadialMollify_le_of_forall_closedBall_le {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} {M : ℝ} (hM : ∀ w ∈ closedBall z δ, u w ≤ M) :
    planarRadialMollify u δ z ≤ M := by
  rw [planarRadialMollify_def]
  have hint1 := integrable_planarRadialKernel_mul_sub_v2 hu hδ z
  have hint2 : Integrable (fun y : ℂ ↦ planarRadialKernel δ y * M) volume :=
    ((contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_planarRadialKernel hδ)).mul_const M
  have hle : ∫ y : ℂ, planarRadialKernel δ y * u (z - y) ≤
      ∫ y : ℂ, planarRadialKernel δ y * M := by
    refine integral_mono hint1 hint2 fun y ↦ ?_
    by_cases hy : y ∈ closedBall (0 : ℂ) δ
    · have hmem : z - y ∈ closedBall z δ := by
        simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 hy
      exact mul_le_mul_of_nonneg_left (hM (z - y) hmem) (planarRadialKernel_nonneg δ y)
    · have hnot : y ∉ tsupport (planarRadialKernel δ) := by
        rwa [tsupport_planarRadialKernel_eq hδ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  refine hle.trans_eq ?_
  rw [integral_mul_const, integral_planarRadialKernel hδ, one_mul]

/-- A real-valued planar subharmonic function is bounded below by its radial mollification:
`u z ≤ Complex.planarRadialMollify u δ z` for all `0 < δ` and `z : ℂ`. -/
theorem IsPlurisubharmonicOn.le_planarRadialMollify {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    u z ≤ planarRadialMollify u δ z := by
  have hu_loc := hu.locallyIntegrable_of_coe
  obtain ⟨M, hM⟩ := exists_upper_bound_on_compact hu.upperSemicontinuous_of_coe
    (isCompact_closedBall z δ)
  have hbound : ∀ y ∈ closedBall (0 : ℂ) δ, u (z - y) ≤ M := fun y hy ↦
    hM (z - y) (by simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 hy)
  have hdiff_int : Integrable (fun y : ℂ ↦ planarRadialKernel δ y * (M - u (z - y))) volume := by
    have hint1 : Integrable (fun y : ℂ ↦ planarRadialKernel δ y * M) volume :=
      ((contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_planarRadialKernel hδ)).mul_const M
    have hsub := hint1.sub (integrable_planarRadialKernel_mul_sub_v2 hu_loc hδ z)
    exact hsub.congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have hpc : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • (planarRadialKernel δ (Complex.polarCoord.symm p) *
        (M - u (z - Complex.polarCoord.symm p)))) Complex.polarCoord.target volume := by
    let F : ℂ → ℝ := fun y ↦ planarRadialKernel δ y * (M - u (z - y))
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        p.1 • F (Complex.polarCoord.symm p)) (volume.restrict Complex.polarCoord.target) := by
      refine continuous_fst.aestronglyMeasurable.smul ?_
      exact (((contDiff_planarRadialKernel δ).continuous.measurable.comp
        continuous_complex_polarCoord_symm.measurable).mul (measurable_const.sub
        (hu.measurable_of_coe.comp (measurable_const.sub
          continuous_complex_polarCoord_symm.measurable)))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    let G : ℂ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Max.max 0 (F y))
    have hlin : (∫⁻ p in _root_.polarCoord.target,
        ‖p.1 • F (Complex.polarCoord.symm p)‖ₑ) =
        ∫⁻ p in _root_.polarCoord.target,
          ENNReal.ofReal p.1 • G (Complex.polarCoord.symm p) := by
      refine setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet fun p hp ↦ ?_
      have hp1 : 0 < p.1 := hp.1
      have hF_nn : 0 ≤ F (Complex.polarCoord.symm p) := by
        have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
        by_cases hpδ : p.1 ≤ δ
        · exact mul_nonneg (planarRadialKernel_nonneg _ _)
            (sub_nonneg.2 (hbound _ (by rwa [mem_closedBall_zero_iff, hnorm_p])))
        · have hnot : Complex.polarCoord.symm p ∉ tsupport (planarRadialKernel δ) := by
            rw [tsupport_planarRadialKernel_eq hδ, mem_closedBall_zero_iff, hnorm_p]; exact hpδ
          have h0 : planarRadialKernel δ (Complex.polarCoord.symm p) = 0 :=
            image_eq_zero_of_notMem_tsupport hnot
          dsimp only [F]
          rw [h0, zero_mul]
      dsimp only [G]
      rw [smul_eq_mul, smul_eq_mul, Real.eNorm_eq_ofReal (mul_nonneg hp1.le hF_nn),
        ENNReal.ofReal_mul hp1.le, max_eq_right hF_nn]
    change (∫⁻ p in _root_.polarCoord.target, ‖p.1 • F (Complex.polarCoord.symm p)‖ₑ) < ⊤
    rw [hlin, Complex.lintegral_comp_polarCoord_symm G]
    have hint_max : Integrable (fun y ↦ Max.max 0 (F y)) volume :=
      (integrable_zero ℂ ℝ volume).sup hdiff_int
    have hlin_max : (∫⁻ y, G y) = ∫⁻ y, ‖Max.max 0 (F y)‖ₑ := by
      congr 1; ext y; exact (Real.eNorm_eq_ofReal (le_max_left 0 _)).symm
    rw [hlin_max]
    exact hint_max.2
  have hint_sub : (∫ y : ℂ, planarRadialKernel δ y * (M - u (z - y))) =
      M - planarRadialMollify u δ z := by
    have h1 : Integrable (fun y : ℂ ↦ planarRadialKernel δ y * M) volume :=
      ((contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_planarRadialKernel hδ)).mul_const M
    have h2 := integrable_planarRadialKernel_mul_sub_v2 hu_loc hδ z
    simp_rw [mul_sub, integral_sub h1 h2, integral_mul_const, integral_planarRadialKernel hδ,
      one_mul, planarRadialMollify_def]
  suffices hle : M - planarRadialMollify u δ z ≤ M - u z by linarith
  have hpc_eq := Complex.integral_comp_polarCoord_symm
    (fun y : ℂ ↦ planarRadialKernel δ y * (M - u (z - y)))
  rw [hint_sub] at hpc_eq
  rw [← hpc_eq, _root_.polarCoord_target]
  have htarget : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have h_vol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hpc_prod : Integrable (fun p : ℝ × ℝ ↦
      p.1 • (planarRadialKernel δ (Complex.polarCoord.symm p) *
        (M - u (z - Complex.polarCoord.symm p))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [IntegrableOn, htarget, h_vol_prod, ← Measure.prod_restrict] at hpc
    exact hpc
  have hfub := integral_prod (fun p : ℝ × ℝ ↦
      p.1 • (planarRadialKernel δ (Complex.polarCoord.symm p) *
        (M - u (z - Complex.polarCoord.symm p)))) hpc_prod
  rw [Measure.prod_restrict, ← h_vol_prod] at hfub
  rw [hfub]
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in Ioo (-Real.pi) Real.pi, r • (planarRadialKernel δ (Complex.polarCoord.symm (r, θ)) *
        (M - u (z - Complex.polarCoord.symm (r, θ))))) ≤
      (2 * Real.pi * r * planarRadialKernel δ (r : ℂ)) * (M - u z) := fun r hr ↦ by
    have hcm : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := fun θ ↦ by
      simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]
    have hker : ∀ θ : ℝ, planarRadialKernel δ (Complex.polarCoord.symm (r, θ)) =
        planarRadialKernel δ (r : ℂ) := fun θ ↦ by
      rw [hcm θ, planarRadialKernel_circleMap hr.le θ]
    have hsub_cm : ∀ θ : ℝ, z - Complex.polarCoord.symm (r, θ) =
        circleMap z r (θ + Real.pi) := fun θ ↦ by
      rw [hcm θ]
      simp [circleMap, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    simp_rw [smul_eq_mul, hker, hsub_cm]
    rw [integral_const_mul, integral_const_mul]
    have hper_int : (∫ θ in Ioo (-Real.pi) Real.pi, M - u (circleMap z r (θ + Real.pi))) =
        2 * Real.pi * (M - Real.circleAverage u z r) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
      have heq_int : (∫ θ in Ioc (-Real.pi) Real.pi, M - u (circleMap z r (θ + Real.pi))) =
          ∫ θ in (-Real.pi)..Real.pi, M - u (circleMap z r (θ + Real.pi)) :=
        (intervalIntegral.integral_of_le (by linarith [Real.pi_pos])).symm
      rw [heq_int]
      have hshift2 : (∫ θ in (-Real.pi)..Real.pi, M - u (circleMap z r (θ + Real.pi))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), M - u (circleMap z r θ) := by
        rw [intervalIntegral.integral_comp_add_right (fun θ ↦ M - u (circleMap z r θ)) Real.pi]
        simp only [neg_add_cancel]
        rw [show Real.pi + Real.pi = 2 * Real.pi by ring]
      rw [hshift2, intervalIntegral.integral_sub intervalIntegrable_const
        (hu.circleIntegrable_of_coe z r), intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, Real.circleAverage_def, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    rw [hper_int]
    have hle_avg : M - Real.circleAverage u z r ≤ M - u z :=
      sub_le_sub_left (hu.le_circleAverage_of_coe z r) M
    have hfac_nn : 0 ≤ r * planarRadialKernel δ (r : ℂ) :=
      mul_nonneg hr.le (planarRadialKernel_nonneg _ _)
    calc r * (planarRadialKernel δ (r : ℂ) * (2 * Real.pi * (M - Real.circleAverage u z r)))
        = (r * planarRadialKernel δ (r : ℂ)) * (2 * Real.pi * (M - Real.circleAverage u z r)) := by
          ring
      _ ≤ (r * planarRadialKernel δ (r : ℂ)) * (2 * Real.pi * (M - u z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_avg Real.two_pi_pos.le) hfac_nn
      _ = (2 * Real.pi * r * planarRadialKernel δ (r : ℂ)) * (M - u z) := by ring
  have hker_int : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • planarRadialKernel δ (Complex.polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        p.1 • planarRadialKernel δ (Complex.polarCoord.symm p))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) :=
      (continuous_fst.smul ((contDiff_planarRadialKernel δ).continuous.comp
        continuous_complex_polarCoord_symm)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    let K_enn : ℂ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (planarRadialKernel δ y)
    have hlin : (∫⁻ p in _root_.polarCoord.target,
        ‖p.1 • planarRadialKernel δ (Complex.polarCoord.symm p)‖ₑ) =
        ∫⁻ p in _root_.polarCoord.target,
          ENNReal.ofReal p.1 • K_enn (Complex.polarCoord.symm p) :=
      setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet fun p hp ↦ by
        dsimp only [K_enn]
        rw [smul_eq_mul, Real.eNorm_eq_ofReal (mul_nonneg hp.1.le (planarRadialKernel_nonneg _ _)),
          ENNReal.ofReal_mul hp.1.le, smul_eq_mul]
    rw [← _root_.polarCoord_target]
    dsimp only [HasFiniteIntegral]
    rw [hlin, Complex.lintegral_comp_polarCoord_symm K_enn]
    have hint_k : Integrable (planarRadialKernel δ) volume :=
      (contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_planarRadialKernel hδ)
    have hfin : (∫⁻ y : ℂ, ‖planarRadialKernel δ y‖ₑ) < ⊤ := hint_k.2
    simpa [K_enn, Real.eNorm_eq_ofReal (planarRadialKernel_nonneg δ _)] using hfin
  have hker_prod : Integrable (fun p : ℝ × ℝ ↦
      p.1 • planarRadialKernel δ (Complex.polarCoord.symm p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [IntegrableOn, h_vol_prod, ← Measure.prod_restrict] at hker_int
    exact hker_int
  have h_ker_polar : (∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * planarRadialKernel δ (r : ℂ)) = 1 := by
    have hpc_k := Complex.integral_comp_polarCoord_symm (planarRadialKernel δ)
    rw [integral_planarRadialKernel hδ, _root_.polarCoord_target] at hpc_k
    have hfub_k := integral_prod (fun p : ℝ × ℝ ↦
        p.1 • planarRadialKernel δ (Complex.polarCoord.symm p)) hker_prod
    rw [Measure.prod_restrict, ← h_vol_prod, hpc_k] at hfub_k
    have hinner_k : ∀ r ∈ Ioi (0 : ℝ),
        (∫ θ in Ioo (-Real.pi) Real.pi, r • planarRadialKernel δ (Complex.polarCoord.symm (r, θ))) =
        2 * Real.pi * r * planarRadialKernel δ (r : ℂ) := fun r hr ↦ by
      have hcm : ∀ θ : ℝ, planarRadialKernel δ (Complex.polarCoord.symm (r, θ)) =
          planarRadialKernel δ (r : ℂ) := fun θ ↦ by
        rw [show Complex.polarCoord.symm (r, θ) = circleMap 0 r θ by
          simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I],
          planarRadialKernel_circleMap hr.le θ]
      simp_rw [smul_eq_mul, hcm, setIntegral_const, Measure.real_def, Real.volume_Ioo,
        show Real.pi - -Real.pi = 2 * Real.pi by ring]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_k] at hfub_k
    exact hfub_k.symm
  have hint_outer_lhs : IntegrableOn (fun r : ℝ ↦
      ∫ θ in Ioo (-Real.pi) Real.pi, r • (planarRadialKernel δ (Complex.polarCoord.symm (r, θ)) *
        (M - u (z - Complex.polarCoord.symm (r, θ))))) (Ioi (0 : ℝ)) volume :=
    hpc_prod.integral_prod_left
  have hint_outer_rhs : IntegrableOn (fun r : ℝ ↦
      (2 * Real.pi * r * planarRadialKernel δ (r : ℂ)) * (M - u z)) (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ 2 * Real.pi * r * planarRadialKernel δ (r : ℂ))
        (Ioi (0 : ℝ)) volume := by
      have hleft : IntegrableOn (fun r : ℝ ↦
          ∫ θ in Ioo (-Real.pi) Real.pi, r • planarRadialKernel δ (Complex.polarCoord.symm (r, θ)))
          (Ioi (0 : ℝ)) volume := hker_prod.integral_prod_left
      refine hleft.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hcm : ∀ θ : ℝ, planarRadialKernel δ (Complex.polarCoord.symm (r, θ)) =
          planarRadialKernel δ (r : ℂ) := fun θ ↦ by
        rw [show Complex.polarCoord.symm (r, θ) = circleMap 0 r θ by
          simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I],
          planarRadialKernel_circleMap hr.le θ]
      simp_rw [smul_eq_mul, hcm, setIntegral_const, Measure.real_def, Real.volume_Ioo,
        show Real.pi - -Real.pi = 2 * Real.pi by ring]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le]
      ring
    exact h1.mul_const (M - u z)
  have hmono := setIntegral_mono_on hint_outer_lhs hint_outer_rhs measurableSet_Ioi hpt
  rw [integral_mul_const, h_ker_polar, one_mul] at hmono
  exact hmono

/-- Plurisubharmonicity of `Complex.planarRadialMollify u δ` on `Set.univ` for any real-valued
planar subharmonic `u : ℂ → ℝ` and `0 < δ`. -/
theorem IsPlurisubharmonicOn.isPlurisubharmonicOn_planarRadialMollify {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) {δ : ℝ} (hδ : 0 < δ) :
    IsPlurisubharmonicOn (fun z ↦ (planarRadialMollify u δ z : EReal)) Set.univ := by
  have hu_loc := hu.locallyIntegrable_of_coe
  have hsm := contDiff_planarRadialMollify hu_loc hδ
  refine (isPlurisubharmonicOn_coe_univ_iff hsm.continuous).2 fun z r hr ↦ ?_
  rw [Real.circleAverage_def, smul_eq_mul]
  simp_rw [planarRadialMollify_def]
  obtain ⟨M, hM⟩ := exists_upper_bound_on_compact hu.upperSemicontinuous_of_coe
    (isCompact_closedBall z (δ + r))
  have hM_mem : ∀ y ∈ closedBall (0 : ℂ) δ, ∀ θ : ℝ,
      z + circleMap 0 r θ - y ∈ closedBall z (δ + r) := fun y hy θ ↦ by
    rw [mem_closedBall, dist_eq_norm,
      show z + circleMap 0 r θ - y - z = circleMap 0 r θ - y by ring]
    calc ‖circleMap 0 r θ - y‖ ≤ ‖circleMap 0 r θ‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ r + δ := add_le_add (by simp [abs_of_pos hr]) (mem_closedBall_zero_iff.1 hy)
      _ = δ + r := add_comm r δ
  let S : Set (ℝ × ℂ) := Ioc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) δ
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_closedBall
  let G : ℝ × ℂ → ℝ := fun p ↦ planarRadialKernel δ p.2 * (M - u (z + circleMap 0 r p.1 - p.2))
  have h_vol_prod2 : (volume : Measure (ℝ × ℂ)) = volume.prod volume := rfl
  have hG_int : IntegrableOn G S (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable G ((volume.prod volume).restrict S) :=
      (((contDiff_planarRadialKernel δ).continuous.measurable.comp measurable_snd).mul
        (measurable_const.sub (hu.measurable_of_coe.comp ((measurable_const.add
          (measurable_circleMap 0 r |>.comp measurable_fst)).sub measurable_snd)))
        ).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    have hlin : (∫⁻ p in S, ‖G p‖ₑ) = ∫⁻ p in S, ENNReal.ofReal (G p) :=
      setLIntegral_congr_fun hS_meas fun p hp ↦ Real.eNorm_eq_ofReal
        (mul_nonneg (planarRadialKernel_nonneg _ _) (sub_nonneg.2 (hM _ (hM_mem p.2 hp.2 p.1))))
    change (∫⁻ p in S, ‖G p‖ₑ) < ⊤
    rw [hlin]
    dsimp only [S]
    rw [h_vol_prod2, ← Measure.prod_restrict, lintegral_prod_symm _ (by
      exact (ENNReal.continuous_ofReal.measurable.comp
        (((contDiff_planarRadialKernel δ).continuous.measurable.comp measurable_snd).mul
          (measurable_const.sub (hu.measurable_of_coe.comp ((measurable_const.add
            ((measurable_circleMap 0 r).comp measurable_fst)).sub
              measurable_snd))))).aemeasurable)]
    have hinner : ∀ y ∈ closedBall (0 : ℂ) δ,
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (planarRadialKernel δ y * (M - u (z + circleMap 0 r θ - y)))) ≤
        ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (planarRadialKernel δ y * (M - u (z - y))) := fun y hy ↦ by
      have h1 : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (planarRadialKernel δ y * (M - u (z + circleMap 0 r θ - y))) =
          ENNReal.ofReal (planarRadialKernel δ y) *
            ENNReal.ofReal (M - u (circleMap (z - y) r θ)) :=
        fun θ _ ↦ by
          have hcm : z + circleMap 0 r θ - y = circleMap (z - y) r θ := by
            simp [circleMap]; ring
          rw [hcm, ENNReal.ofReal_mul (planarRadialKernel_nonneg _ _)]
      have hm_th : Measurable fun θ : ℝ ↦ ENNReal.ofReal (M - u (circleMap (z - y) r θ)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.sub (hu.measurable_of_coe.comp (measurable_circleMap (z - y) r)))
      rw [setLIntegral_congr_fun measurableSet_Ioc h1, lintegral_const_mul _ hm_th]
      have hdef := circleDeficit_lintegral_le_of_pos hu (z - y) hr fun θ _ ↦ by
        have hcm : circleMap (z - y) r θ = z + circleMap 0 r θ - y := by simp [circleMap]; ring
        rw [hcm]
        exact hM _ (hM_mem y hy θ)
      have hmul : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (M - u (circleMap (z - y) r θ))) ≤
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u (z - y)) := by
        have hne0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
        calc ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap (z - y) r θ))
            = ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
                ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                  ENNReal.ofReal (M - u (circleMap (z - y) r θ))) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
          _ ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u (z - y)) :=
              mul_le_mul_of_nonneg_left hdef zero_le
      calc ENNReal.ofReal (planarRadialKernel δ y) *
            ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - u (circleMap (z - y) r θ))
          ≤ ENNReal.ofReal (planarRadialKernel δ y) *
              (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M - u (z - y))) :=
            mul_le_mul_of_nonneg_left hmul zero_le
        _ = ENNReal.ofReal (2 * Real.pi) *
              ENNReal.ofReal (planarRadialKernel δ y * (M - u (z - y))) := by
            rw [ENNReal.ofReal_mul (planarRadialKernel_nonneg _ _)]; ring
    calc ∫⁻ y in closedBall (0 : ℂ) δ,
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G (θ, y))
        ≤ ∫⁻ y in closedBall (0 : ℂ) δ,
            ENNReal.ofReal (2 * Real.pi) *
              ENNReal.ofReal (planarRadialKernel δ y * (M - u (z - y))) :=
          setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ hinner)
      _ = ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ y in closedBall (0 : ℂ) δ,
              ENNReal.ofReal (planarRadialKernel δ y * (M - u (z - y))) :=
          lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
            ((contDiff_planarRadialKernel δ).continuous.measurable.mul
              (measurable_const.sub
                (hu.measurable_of_coe.comp (measurable_const.sub measurable_id)))))
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          have hint_m : IntegrableOn (fun y : ℂ ↦ planarRadialKernel δ y * (M - u (z - y)))
              (closedBall (0 : ℂ) δ) volume := by
            have h1 : Integrable (fun y : ℂ ↦ planarRadialKernel δ y * M) volume :=
              ((contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
                (hasCompactSupport_planarRadialKernel hδ)).mul_const M
            have h2 : Integrable (fun y : ℂ ↦ planarRadialKernel δ y * u (z - y)) volume :=
              integrable_planarRadialKernel_mul_sub_v2 hu_loc hδ z
            exact ((h1.sub h2).congr (ae_of_all _ fun _ ↦ by
              dsimp only [Pi.sub_apply]; ring)).integrableOn
          have hlin2 : (∫⁻ y in closedBall (0 : ℂ) δ,
              ENNReal.ofReal (planarRadialKernel δ y * (M - u (z - y)))) =
              ∫⁻ y in closedBall (0 : ℂ) δ, ‖planarRadialKernel δ y * (M - u (z - y))‖ₑ :=
            setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦
              (Real.eNorm_eq_ofReal (mul_nonneg (planarRadialKernel_nonneg _ _)
                (sub_nonneg.2 (hM _ (by
                  simpa [mem_closedBall, dist_eq_norm] using
                    (mem_closedBall_zero_iff.1 hy).trans (by linarith : δ ≤ δ + r)))))).symm
          rw [hlin2]
          exact hint_m.2
  let H : ℝ × ℂ → ℝ := fun p ↦ planarRadialKernel δ p.2 * u (z + circleMap 0 r p.1 - p.2)
  have hH_int : IntegrableOn H S (volume.prod volume) := by
    have hker : IntegrableOn (fun p : ℝ × ℂ ↦ planarRadialKernel δ p.2 * M)
        S (volume.prod volume) := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        integrableOn_const (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top)
      have h2 : IntegrableOn (fun y : ℂ ↦ planarRadialKernel δ y * M) (closedBall (0 : ℂ) δ)
          volume :=
        ((contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_planarRadialKernel hδ)).mul_const M |>.integrableOn
      have hprod : IntegrableOn (fun p : ℝ × ℂ ↦ (1 : ℝ) * (planarRadialKernel δ p.2 * M))
          S (volume.prod volume) := by
        dsimp only [S]
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact h1.mul_prod h2
      exact hprod.congr_fun (fun p _ ↦ by simp) hS_meas
    exact (hker.sub hG_int).congr_fun (fun p _ ↦ by dsimp only [H, G, Pi.sub_apply]; ring) hS_meas
  have hfub := integral_prod_symm H (by
    dsimp only [S] at hH_int
    rw [IntegrableOn, ← Measure.prod_restrict] at hH_int
    exact hH_int)
  rw [Measure.prod_restrict] at hfub
  have hLHS : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ y : ℂ, planarRadialKernel δ y * u (z + circleMap 0 r θ - y) =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ∫ y in closedBall (0 : ℂ) δ, H (θ, y) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have hnot : y ∉ tsupport (planarRadialKernel δ) := by
      rwa [tsupport_planarRadialKernel_eq hδ]
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hRHS : ∫ y : ℂ, planarRadialKernel δ y * u (z - y) =
      ∫ y in closedBall (0 : ℂ) δ, planarRadialKernel δ y * u (z - y) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have hnot : y ∉ tsupport (planarRadialKernel δ) := by
      rwa [tsupport_planarRadialKernel_eq hδ]
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hfub2 := integral_prod H (by
    dsimp only [S] at hH_int
    rw [IntegrableOn, ← Measure.prod_restrict] at hH_int
    exact hH_int)
  rw [Measure.prod_restrict] at hfub2
  rw [hLHS, hRHS, ← hfub2, hfub]
  have hpt : ∀ y ∈ closedBall (0 : ℂ) δ,
      planarRadialKernel δ y * u (z - y) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), H (θ, y) := fun y _ ↦ by
    have hcm : ∀ θ : ℝ, H (θ, y) = planarRadialKernel δ y * u (circleMap (z - y) r θ) :=
      fun θ ↦ by
        dsimp only [H]
        congr 2
        simp [circleMap]; ring
    simp_rw [hcm, integral_const_mul]
    rw [← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc, ← intervalIntegral.integral_of_le
      Real.two_pi_pos.le, ← smul_eq_mul (2 * Real.pi)⁻¹, ← Real.circleAverage_def]
    exact mul_le_mul_of_nonneg_left (hu.le_circleAverage_of_coe (z - y) r)
      (planarRadialKernel_nonneg _ _)
  have hint_r : IntegrableOn (fun y : ℂ ↦ planarRadialKernel δ y * u (z - y))
      (closedBall (0 : ℂ) δ) volume :=
    (integrable_planarRadialKernel_mul_sub_v2 hu_loc hδ z).integrableOn
  have hH_prod : Integrable H ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod
      (volume.restrict (closedBall (0 : ℂ) δ))) := by
    dsimp only [S] at hH_int
    rw [IntegrableOn, ← Measure.prod_restrict] at hH_int
    exact hH_int
  have hint_l : IntegrableOn (fun y : ℂ ↦
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), H (θ, y))
      (closedBall (0 : ℂ) δ) volume :=
    hH_prod.integral_prod_right.const_mul _
  exact (setIntegral_mono_on hint_r hint_l measurableSet_closedBall hpt).trans_eq
    (integral_const_mul _ _)

/-- Pointwise convergence `Complex.planarRadialMollify u (1 / ((n : ℝ) + 1)) z → u z` for any
real-valued planar subharmonic function `u : ℂ → ℝ`. -/
theorem IsPlurisubharmonicOn.tendsto_planarRadialMollify {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ planarRadialMollify u (1 / ((n : ℝ) + 1)) z) atTop (𝓝 (u z)) := by
  have hu_loc := hu.locallyIntegrable_of_coe
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.1
    (hu.upperSemicontinuous_of_coe z (u z + ε / 2) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (r⁻¹)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := one_div_pos.2 hnpos
  have hδ_lt_r : δ < r := by
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    have h1 : r⁻¹ < (n : ℝ) + 1 := hN.trans_le (by linarith)
    simpa [δ, one_div] using (inv_lt_comm₀ hr_pos hnpos).1 h1
  have h_low : u z ≤ planarRadialMollify u δ z := hu.le_planarRadialMollify hδ_pos z
  have h_up : planarRadialMollify u δ z ≤ u z + ε / 2 :=
    planarRadialMollify_le_of_forall_closedBall_le hu_loc hδ_pos fun w hw ↦
      (hr_sub w (closedBall_subset_ball hδ_lt_r hw)).le
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · linarith

end PlanarSubharmonicMollify

end Complex
