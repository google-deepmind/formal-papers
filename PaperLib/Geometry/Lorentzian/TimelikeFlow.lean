/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Chronology
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Complete Past-Pointing Unit-Speed Timelike Flow

Constructs the global smooth past-pointing unit-speed timelike flow `Manifold.timelikeFlow`
associated with a smooth complete Riemannian metric on a time-oriented Lorentzian manifold, and
establishes its group law, smoothness, Riemannian unit-speed arc-length, non-convergence at
`±∞`, and strict monotonicity against any time function under standard Lean axioms.

## Main declarations

* `Manifold.timelikeFlow`, `Manifold.timelikeFlow_def`, `Manifold.timelikeFlow_zero`: the
  past-pointing `g_R`-unit timelike flow starting at `x` (`t = 0`).
* `Manifold.contMDiff_timelikeFlow_uncurry`, `Manifold.continuous_timelikeFlow_uncurry`,
  `Manifold.contMDiff_timelikeFlow_left`, `Manifold.contMDiff_timelikeFlow_right`: global joint
  and marginal smoothness and continuity on `ℝ × X` when `WithMetric g_R` is complete.
* `Manifold.timelikeFlow_add`: additive one-parameter group law on `ℝ`.
* `Manifold.isFutureTimelikeCurve_timelikeFlow_neg`, `Manifold.chronoLt_timelikeFlow_of_lt`,
  `Manifold.chronoLtIn_timelikeFlow_of_mapsTo`: future-timelike time-reversal and chronological
  reachability along trajectories.
* `Manifold.lipschitzOnWith_timelikeFlow_Ici`, `Manifold.pathELength_timelikeFlow`,
  `Manifold.not_exists_tendsto_timelikeFlow_atTop`,
  `Manifold.not_exists_tendsto_timelikeFlow_neg_atTop`,
  `Manifold.strictAnti_timeFunction_comp_timelikeFlow`: `1`-Lipschitzness, exact arc-length,
  non-convergence at `±∞`, and strict decrease of time functions.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

section TimelikeFlowDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

private abbrev pastUnitTimeField (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    TangentSpace I x :=
  (-(Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹) • τ_or.timeField x

/-- The **past-pointing `g_R`-unit timelike flow** `timelikeFlow τ_or g_R t x` evaluates at time `t`
the maximal integral curve starting at `x` of the smooth `g_R`-unit past-pointing timelike vector
field `-‖τ_or‖_{g_R}⁻¹ • τ_or`. -/
def timelikeFlow (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (t : ℝ) (x : X) : X :=
  maximalIntegralCurve (pastUnitTimeField τ_or g_R) x t

theorem timelikeFlow_def (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (t : ℝ) (x : X) :
    timelikeFlow τ_or g_R t x =
      maximalIntegralCurve
        (fun y ↦ (-(Real.sqrt (g_R.inner y (τ_or.timeField y) (τ_or.timeField y)))⁻¹) •
          τ_or.timeField y) x t := by
  rfl

@[simp]
theorem timelikeFlow_zero (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    timelikeFlow τ_or g_R 0 x = x := by
  rw [timelikeFlow_def]; exact maximalIntegralCurve_zero

private theorem contMDiff_pastUnitTimeField (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) :
    ContMDiff I I.tangent ∞
      (fun x : X ↦ TotalSpace.mk' E x (pastUnitTimeField τ_or g_R x)) := by
  have hsq : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : X ↦ g_R.inner x (τ_or.timeField x) (τ_or.timeField x)) := by
    have hpair := g_R.contMDiff.clm_bundle_apply₂ τ_or.contMDiff τ_or.contMDiff
    exact fun x ↦ (contMDiffAt_totalSpace_iff.mp (hpair x)).2
  have hpos : ∀ x : X, 0 < g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := fun x ↦
    g_R.pos x _ (τ_or.apply_ne_zero x)
  have hnorm : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : X ↦ Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))) := fun x ↦
    (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hsq x)
  exact (hnorm.inv₀ fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne').neg.smul_section τ_or.contMDiff

private theorem pastUnitTimeField_inner_self (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    g_R.inner x (pastUnitTimeField τ_or g_R x) (pastUnitTimeField τ_or g_R x) = 1 := by
  have hpos : 0 < g_R.inner x (τ_or.timeField x) (τ_or.timeField x) :=
    g_R.pos x _ (τ_or.apply_ne_zero x)
  simp only [pastUnitTimeField, map_smul, smul_apply, smul_eq_mul, mul_neg, neg_mul, neg_neg]
  calc (Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ *
        ((Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x))
      = (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := by
            rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private theorem isFutureTimelikeVector_neg_pastUnitTimeField (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    IsFutureTimelikeVector τ_or x (-pastUnitTimeField τ_or g_R x) := by
  rw [pastUnitTimeField, ← neg_smul, neg_neg]
  exact (τ_or.isFutureTimelikeVector_self x).smul
    (inv_pos.mpr (Real.sqrt_pos.mpr (g_R.pos x _ (τ_or.apply_ne_zero x))))

end TimelikeFlowDefs

section TimelikeFlowComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

local instance instT2SpaceWithMetricTimelikeFlow
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} :
    T2Space (WithMetric g_R) := (WithMetric.homeomorph g_R).symm.t2Space

local instance instPreconnectedSpaceWithMetricTimelikeFlow
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} :
    PreconnectedSpace (WithMetric g_R) :=
  PreconnectedSpace.mk <| by
    rw [← (WithMetric.homeomorph g_R).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g_R).symm.continuous.continuousOn

local instance instT3SpaceWithMetricTimelikeFlow
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} :
    T3Space (WithMetric g_R) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g_R) :=
    (WithMetric.homeomorph g_R).locallyCompactSpace_iff.mpr this
  infer_instance

omit [I.Boundaryless] [T2Space X] [PreconnectedSpace X] in
private theorem norm_curveVelocity_withMetric_pastUnitTimeField (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ (pastUnitTimeField τ_or g_R) s) {t : ℝ} (ht : t ∈ s) :
    ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ = 1 := by
  have hhas_γ := (hγ t ht).hasMFDerivAt (hs.mem_nhds ht)
  have hhas_w := (WithMetric.hasMFDerivAt_toWithMetric (γ t) (g := g_R)).comp t hhas_γ
  have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t =
      pastUnitTimeField τ_or g_R (γ t) := by
    rw [← curveVelocityWithin_univ]
    refine curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_ uniqueDiffWithinAt_univ
    exact hhas_w.hasMFDerivWithinAt.congr_mfderiv <| ContinuousLinearMap.ext fun _ ↦ rfl
  have hsq : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
    change g_R.inner (γ t) (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t)
      (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t) = 1
    rw [hvel_w]; exact pastUnitTimeField_inner_self τ_or g_R (γ t)
  nlinarith [norm_nonneg (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t)]

private theorem maximalIntegralCurveInterval_pastUnitTimeField_eq_univ (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (q : X) :
    maximalIntegralCurveInterval (pastUnitTimeField τ_or g_R) q = univ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have _ : ProperSpace (WithMetric g_R) := properSpace_of_completeSpace I
  let V := pastUnitTimeField τ_or g_R
  have hV := contMDiff_pastUnitTimeField τ_or g_R
  have hV₁ : ContMDiff I I.tangent 1 (fun x : X ↦ TotalSpace.mk' E x (V x)) := hV.of_le (by simp)
  let J := maximalIntegralCurveInterval V q
  let γ := maximalIntegralCurve V q
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hV₁.contMDiffAt
  have hγ_int : IsMIntegralCurveOn γ V J := isMIntegralCurveOn_maximalIntegralCurve hV₁
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J := by
    rw [contMDiffOn_infty]; intro n
    let _ : IsManifold I (n + 1 : ℕ) X := IsManifold.of_le (n := ∞) (by simp)
    exact (contMDiffOn_succ_of_isMIntegralCurveOn n hγ_int
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      fun _ _ ↦ (hV.of_le (by simp)).contMDiffAt).of_le (by exact_mod_cast Nat.le_succ n)
  have hlip_interval : ∀ {s : Set ℝ}, s.OrdConnected → s ⊆ J →
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) s := fun hs hsub ↦
    IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le hs
      (fun t ht ↦ ((WithMetric.contMDiff_toWithMetric (k := ∞) (γ t)).comp t
        (hγ_sm.contMDiffAt (isOpen_maximalIntegralCurveInterval.mem_nhds (hsub ht)))).of_le
          (by simp))
      fun t ht ↦ by
        rw [norm_curveVelocity_withMetric_pastUnitTimeField τ_or g_R
          isOpen_maximalIntegralCurveInterval hγ_int (hsub ht)]; norm_num
  have hnot_up : ¬ BddAbove J := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, hb0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    have hK : IsCompact (WithMetric.ofWithMetric ''
        closedBall (WithMetric.toWithMetric g_R q) (sSup J)) :=
      (isCompact_closedBall _ _).image WithMetric.continuous_ofWithMetric
    obtain ⟨t, ht_oo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
      (eventually_notMem_nhdsLT_maximalIntegralCurve hV₁ hlub hK)).exists
    obtain ⟨s, hsJ, hts, -⟩ := hlub.exists_between ht_oo.2
    have hdist := (hlip_interval ordConnected_Icc fun r hr ↦
        ordConnected_maximalIntegralCurveInterval.out h0J hsJ ⟨hr.1, hr.2.trans hts.le⟩)
      (left_mem_Icc.mpr ht_oo.1.le) (right_mem_Icc.mpr ht_oo.1.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show γ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg ht_oo.1.le, ENNReal.ofReal_le_ofReal_iff ht_oo.1.le,
      dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (γ t), hdist.trans ht_oo.2.le, rfl⟩
  have hnot_low : ¬ BddBelow J := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, ha0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    have hK : IsCompact (WithMetric.ofWithMetric ''
        closedBall (WithMetric.toWithMetric g_R q) (-sInf J)) :=
      (isCompact_closedBall _ _).image WithMetric.continuous_ofWithMetric
    obtain ⟨t, ht_oo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha0)
      (eventually_notMem_nhdsGT_maximalIntegralCurve hV₁ hglb hK)).exists
    obtain ⟨s, hsJ, -, hst⟩ := hglb.exists_between ht_oo.1
    have hdist := (hlip_interval ordConnected_Icc fun r hr ↦
        ordConnected_maximalIntegralCurveInterval.out hsJ h0J ⟨hst.le.trans hr.1, hr.2⟩)
      (right_mem_Icc.mpr ht_oo.2.le) (left_mem_Icc.mpr ht_oo.2.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show γ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_of_pos (neg_pos.mpr ht_oo.2),
      ENNReal.ofReal_le_ofReal_iff (neg_pos.mpr ht_oo.2).le, dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (γ t), hdist.trans (neg_le_neg ht_oo.1.le), rfl⟩
  exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hnot_up hnot_low

private theorem isMIntegralCurve_timelikeFlow (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    IsMIntegralCurve (fun t ↦ timelikeFlow τ_or g_R t x) (pastUnitTimeField τ_or g_R) := by
  have hmc := TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ
    ((contMDiff_pastUnitTimeField τ_or g_R).of_le (by simp))
    (maximalIntegralCurveInterval_pastUnitTimeField_eq_univ τ_or g_R hcomp x)
  intro t
  have hdef : (fun s ↦ timelikeFlow τ_or g_R s x) =
      maximalIntegralCurve (pastUnitTimeField τ_or g_R) x :=
    funext fun s ↦ timelikeFlow_def τ_or g_R s x
  rw [hdef]; exact hmc t

/-- Joint smoothness of `timelikeFlow` on `ℝ × X` when `WithMetric g_R` is complete. -/
theorem contMDiff_timelikeFlow_uncurry (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × X ↦ timelikeFlow τ_or g_R p.1 p.2) := by
  have hdom : TauCeti.maximalIntegralCurveFlowDomain (pastUnitTimeField τ_or g_R) = univ :=
    TauCeti.maximalIntegralCurveFlowDomain_eq_univ
      (maximalIntegralCurveInterval_pastUnitTimeField_eq_univ τ_or g_R hcomp)
  have hon := TauCeti.contMDiffOn_maximalIntegralCurve (n := (⊤ : ℕ∞)) (by simp)
    ((contMDiff_pastUnitTimeField τ_or g_R).of_le (by simp))
  rw [hdom, contMDiffOn_univ] at hon
  have hdef : (fun p : ℝ × X ↦ timelikeFlow τ_or g_R p.1 p.2) =
      (fun q : X × ℝ ↦ maximalIntegralCurve (pastUnitTimeField τ_or g_R) q.1 q.2) ∘
        fun p : ℝ × X ↦ (p.2, p.1) :=
    funext fun p ↦ timelikeFlow_def τ_or g_R p.1 p.2
  rw [hdef]
  exact hon.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- Joint continuity of `timelikeFlow` on `ℝ × X` when `WithMetric g_R` is complete. -/
theorem continuous_timelikeFlow_uncurry (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) :
    Continuous (fun p : ℝ × X ↦ timelikeFlow τ_or g_R p.1 p.2) :=
  (contMDiff_timelikeFlow_uncurry τ_or g_R hcomp).continuous

/-- Smoothness of `t ↦ timelikeFlow τ_or g_R t x` when `WithMetric g_R` is complete. -/
theorem contMDiff_timelikeFlow_left (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ timelikeFlow τ_or g_R t x) :=
  (contMDiff_timelikeFlow_uncurry τ_or g_R hcomp).comp (contMDiff_id.prodMk contMDiff_const)

/-- Smoothness of `x ↦ timelikeFlow τ_or g_R t x` when `WithMetric g_R` is complete. -/
theorem contMDiff_timelikeFlow_right (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (t : ℝ) :
    ContMDiff I I ∞ (fun x : X ↦ timelikeFlow τ_or g_R t x) :=
  (contMDiff_timelikeFlow_uncurry τ_or g_R hcomp).comp (contMDiff_const.prodMk contMDiff_id)

/-- Additive one-parameter group law for `timelikeFlow` when `WithMetric g_R` is complete. -/
theorem timelikeFlow_add (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (s t : ℝ) (x : X) :
    timelikeFlow τ_or g_R (s + t) x = timelikeFlow τ_or g_R s (timelikeFlow τ_or g_R t x) := by
  have hJ := maximalIntegralCurveInterval_pastUnitTimeField_eq_univ τ_or g_R hcomp x
  rw [add_comm s t, timelikeFlow_def, timelikeFlow_def, timelikeFlow_def]
  exact TauCeti.maximalIntegralCurve_add
    ((contMDiff_pastUnitTimeField τ_or g_R).of_le (by simp))
    (hJ ▸ mem_univ t) (hJ ▸ mem_univ (t + s))

/-- Reversing time in `timelikeFlow` yields a globally smooth future-pointing timelike curve. -/
theorem isFutureTimelikeCurve_timelikeFlow_neg (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    IsFutureTimelikeCurve τ_or (fun t ↦ timelikeFlow τ_or g_R (-t) x) := by
  rw [isFutureTimelikeCurve_iff]
  refine ⟨(contMDiff_timelikeFlow_left τ_or g_R hcomp x).comp contDiff_neg.contMDiff, fun t ↦ ?_⟩
  have hint := isMIntegralCurve_timelikeFlow τ_or g_R hcomp x (-t)
  have hvel_flow : curveVelocity I (fun s ↦ timelikeFlow τ_or g_R s x) (-t) =
      pastUnitTimeField τ_or g_R (timelikeFlow τ_or g_R (-t) x) := by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_eq_of_hasMFDerivWithinAt hint.hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  have hvel : curveVelocity I (fun s ↦ timelikeFlow τ_or g_R (-s) x) t =
      -pastUnitTimeField τ_or g_R (timelikeFlow τ_or g_R (-t) x) := by
    have hc := curveVelocity_comp (hasDerivAt_neg t) hint.mdifferentiableAt
    change curveVelocity I (fun s ↦ timelikeFlow τ_or g_R (-s) x) t =
      (-1 : ℝ) • curveVelocity I (fun s ↦ timelikeFlow τ_or g_R s x) (-t) at hc
    rw [hc, neg_one_smul, hvel_flow]
  rw [hvel]; exact isFutureTimelikeVector_neg_pastUnitTimeField τ_or g_R _

/-- For `s < t`, `timelikeFlow` at time `t` chronologically precedes `timelikeFlow` at time `s`. -/
theorem chronoLt_timelikeFlow_of_lt (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) {s t : ℝ} (hst : s < t) (x : X) :
    Lorentzian.ChronoLt τ_or (timelikeFlow τ_or g_R t x) (timelikeFlow τ_or g_R s x) :=
  (Lorentzian.chronoLt_iff _ _ _).mpr ⟨fun r ↦ timelikeFlow τ_or g_R (-r) x, -t, -s,
    Lorentzian.IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn
      (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp x) (neg_lt_neg hst),
    by simp, by simp⟩

/-- Local version of `chronoLt_timelikeFlow_of_lt` inside `U` when `[s, t]` maps into `U`. -/
theorem chronoLtIn_timelikeFlow_of_mapsTo (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) {U : Set X} {s t : ℝ} (hst : s < t) {x : X}
    (hmaps : MapsTo (fun r ↦ timelikeFlow τ_or g_R r x) (Icc s t) U) :
    ChronoLtIn τ_or U (timelikeFlow τ_or g_R t x) (timelikeFlow τ_or g_R s x) :=
  (chronoLtIn_iff _ _ _ _).mpr ⟨fun r ↦ timelikeFlow τ_or g_R (-r) x, -t, -s,
    (isFutureTimelikeCurveOnIn_iff _ _ _ _ _).mpr
      ⟨Lorentzian.IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn
        (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp x) (neg_lt_neg hst),
        fun r hr ↦ hmaps ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩,
    by simp, by simp⟩

/-- Each trajectory `t ↦ timelikeFlow τ_or g_R t x` is `1`-Lipschitz into `WithMetric g_R` on
`Ici 0`. -/
theorem lipschitzOnWith_timelikeFlow_Ici (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
    LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ fun t ↦ timelikeFlow τ_or g_R t x)
      (Ici 0) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hsm := contMDiff_timelikeFlow_left τ_or g_R hcomp x
  have hint := (isMIntegralCurve_timelikeFlow τ_or g_R hcomp x).isMIntegralCurveOn univ
  exact IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Ici
    (fun t _ ↦ ((WithMetric.contMDiff_toWithMetric (k := ∞) _).comp t hsm.contMDiffAt).of_le
      (by simp))
    fun t _ ↦ by
      rw [norm_curveVelocity_withMetric_pastUnitTimeField τ_or g_R isOpen_univ hint (mem_univ t)]
      norm_num

/-- Each trajectory `t ↦ timelikeFlow τ_or g_R t x` has `g_R`-arc-length `ENNReal.ofReal (t - s)`
on `[s, t]`. -/
theorem pathELength_timelikeFlow (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) (s t : ℝ) :
    pathELength I
        (WithMetric.toWithMetric g_R ∘ fun r ↦ timelikeFlow τ_or g_R r x) s t =
      ENNReal.ofReal (t - s) := by
  have hint := (isMIntegralCurve_timelikeFlow τ_or g_R hcomp x).isMIntegralCurveOn univ
  exact pathELength_eq_of_norm_curveVelocity_eq_one fun r _ ↦
    norm_curveVelocity_withMetric_pastUnitTimeField τ_or g_R isOpen_univ hint (mem_univ r)

private theorem not_fixed_timelikeFlow (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) {p : X} (hfix : ∀ s : ℝ, timelikeFlow τ_or g_R s p = p) :
    False := by
  have hlen := pathELength_timelikeFlow τ_or g_R hcomp p 0 1
  have hconst : (WithMetric.toWithMetric g_R ∘ fun r ↦ timelikeFlow τ_or g_R r p) =
      fun _ : ℝ ↦ WithMetric.toWithMetric g_R p := funext fun r ↦ congrArg _ (hfix r)
  have hzero : pathELength I (fun _ : ℝ ↦ WithMetric.toWithMetric g_R p) 0 1 = 0 := by
    rw [pathELength_eq_of_norm_curveVelocity_eq (C := 0) fun _ _ ↦ by
      rw [curveVelocity_const, norm_zero]]
    simp
  rw [hconst, hzero] at hlen; norm_num at hlen

/-- No trajectory `t ↦ timelikeFlow τ_or g_R t x` converges in `X` as `t → +∞`. -/
theorem not_exists_tendsto_timelikeFlow_atTop (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    ¬ ∃ p : X, Tendsto (fun t ↦ timelikeFlow τ_or g_R t x) atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  refine not_fixed_timelikeFlow τ_or g_R hcomp fun s ↦ tendsto_nhds_unique
    ((contMDiff_timelikeFlow_right τ_or g_R hcomp s).continuous.continuousAt.tendsto.comp hp) ?_
  dsimp only [Function.comp_def]
  have heq : (fun t : ℝ ↦ timelikeFlow τ_or g_R s (timelikeFlow τ_or g_R t x)) =
      fun t : ℝ ↦ timelikeFlow τ_or g_R (t + s) x :=
    funext fun t ↦ by rw [← timelikeFlow_add τ_or g_R hcomp s t x, add_comm]
  rw [heq]; exact hp.comp (tendsto_atTop_add_const_right atTop s tendsto_id)

/-- No reversed trajectory `t ↦ timelikeFlow τ_or g_R (-t) x` converges in `X` as `t → +∞`. -/
theorem not_exists_tendsto_timelikeFlow_neg_atTop (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    ¬ ∃ p : X, Tendsto (fun t ↦ timelikeFlow τ_or g_R (-t) x) atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  refine not_fixed_timelikeFlow τ_or g_R hcomp fun s ↦ tendsto_nhds_unique
    ((contMDiff_timelikeFlow_right τ_or g_R hcomp s).continuous.continuousAt.tendsto.comp hp) ?_
  dsimp only [Function.comp_def]
  have heq : (fun t : ℝ ↦ timelikeFlow τ_or g_R s (timelikeFlow τ_or g_R (-t) x)) =
      fun t : ℝ ↦ timelikeFlow τ_or g_R (-(t + (-s))) x :=
    funext fun t ↦ by rw [← timelikeFlow_add τ_or g_R hcomp s (-t) x]; ring_nf
  rw [heq]; exact hp.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)

/-- Every time function strictly decreases along `t ↦ timelikeFlow τ_or g_R t x`. -/
theorem strictAnti_timeFunction_comp_timelikeFlow (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (x : X) :
    StrictAnti (fun t ↦ τ (timelikeFlow τ_or g_R t x)) :=
  fun _ _ hst ↦ IsTimeFunction.lt_of_chronoLt hτ (chronoLt_timelikeFlow_of_lt τ_or g_R hcomp hst x)

end TimelikeFlowComplete

end Manifold

end
