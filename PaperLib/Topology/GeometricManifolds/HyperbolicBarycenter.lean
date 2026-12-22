/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.GeometricManifolds.HyperbolicBoundary
public import PaperLib.Topology.GeometricManifolds.VisualMeasure
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Hyperbolic Barycenter and the Besson–Courtois–Gallot Natural Map

This module constructs the Douady–Earle / Besson–Courtois–Gallot (BCG) barycenter of any atomless
probability measure `μ` on the visual sphere `HypSphere m` (`1 ≤ m`) as the unique global minimizer
of the Busemann potential `y ↦ ∫ θ, busemann y θ ∂μ`, and establishes `C¹` regularity together with
the exact implicit differential equation of the induced natural map `baryMap φ : HypSpace m →
HypSpace m` associated to any boundary homeomorphism `φ : HypSphere m ≃ₜ HypSphere m`.

Main results:
- `barycenter μ`: unique global minimizer of `busemannPotential μ`, characterized equivalently by
  `baryGrad μ y.ofWithMetric = 0` and equivariant under `LorentzGroup m`.
- `baryMap φ`: natural map `x ↦ barycenter (Measure.map φ (visualMeasure x))`, equivariant under
  intertwining `LorentzGroup m` actions.
- `contMDiff_baryMap`: `baryMap φ` is `C¹` (`ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) 1`).
- `exists_bcg_differential`: at every `x₀ : HypSpace m`, `mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
  (baryMap φ) x₀` is Riemannian-isometrically conjugate to a linear map `D : ℝ^{m+1} →L[ℝ] ℝ^{m+1}`
  satisfying the exact BCG equation `(id - baryCovOp ψ) (D v) = m • baryCrossOp ψ v` for a
  conjugate boundary homeomorphism `ψ : HypSphere m ≃ₜ HypSphere m`.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.Mostow

open LorentzGroup TauCeti.Probability

/-! ### Part 1: Busemann Gradient, Busemann Potential, and First Derivative -/

/-- Euclidean coordinate gradient of `y ↦ busemann (toWithMetric y) θ`. -/
def buseGrad {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) (θ : HypSphere m) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (hypTime y - ⟪y, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹ •
    ((hypTime y)⁻¹ • y - (θ : EuclideanSpace ℝ (Fin (m + 1))))

@[simp]
theorem buseGrad_zero {m : ℕ} (θ : HypSphere m) :
    buseGrad (0 : EuclideanSpace ℝ (Fin (m + 1))) θ = -(θ : EuclideanSpace ℝ (Fin (m + 1))) := by
  simp [buseGrad]

theorem hypTime_sub_inner_coord_pos {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1)))
    (θ : HypSphere m) :
    0 < hypTime y - ⟪y, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := by
  simpa using hypTime_sub_inner_pos (WithMetric.toWithMetric (hypMetric m) y) θ

theorem continuous_buseGrad {m : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × HypSphere m ↦ buseGrad p.1 p.2) := by
  have hht : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × HypSphere m ↦ hypTime p.1) :=
    (contDiff_hypTime (m := m)).continuous.comp continuous_fst
  have hden : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × HypSphere m ↦
      hypTime p.1 - ⟪p.1, (p.2 : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) :=
    hht.sub (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd))
  have hinv1 : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × HypSphere m ↦
      (hypTime p.1 - ⟪p.1, (p.2 : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹) :=
    hden.inv₀ fun p ↦ (hypTime_sub_inner_coord_pos p.1 p.2).ne'
  have hinv2 : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × HypSphere m ↦
      (hypTime p.1)⁻¹) :=
    hht.inv₀ fun p ↦ (hypTime_pos p.1).ne'
  exact hinv1.smul ((hinv2.smul continuous_fst).sub (continuous_subtypeVal.comp continuous_snd))

theorem norm_buseGrad_le {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) (θ : HypSphere m) :
    ‖buseGrad y θ‖ ≤ 2 * (hypTime y + ‖y‖) := by
  have hpos : 0 < hypTime y - ⟪y, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ :=
    hypTime_sub_inner_coord_pos y θ
  have hcs : ⟪y, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ≤ ‖y‖ := by
    simpa [hypSphere_norm] using real_inner_le_norm y (θ : EuclideanSpace ℝ (Fin (m + 1)))
  have hdiff_pos : 0 < hypTime y - ‖y‖ := sub_pos.mpr (norm_lt_hypTime y)
  have hprod : (hypTime y - ‖y‖) * (hypTime y + ‖y‖) = 1 := by nlinarith [hypTime_sq y]
  have hinv_le : (hypTime y - ⟪y, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹ ≤
      hypTime y + ‖y‖ := by
    have h1 := inv_anti₀ hdiff_pos (by linarith : hypTime y - ‖y‖ ≤
      hypTime y - ⟪y, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
    have h2 : (hypTime y - ‖y‖)⁻¹ = hypTime y + ‖y‖ :=
      inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left hprod)
    linarith
  have hvec : ‖(hypTime y)⁻¹ • y - (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 2 := by
    calc ‖(hypTime y)⁻¹ • y - (θ : EuclideanSpace ℝ (Fin (m + 1)))‖
        ≤ ‖(hypTime y)⁻¹ • y‖ + ‖(θ : EuclideanSpace ℝ (Fin (m + 1)))‖ := norm_sub_le _ _
      _ = (hypTime y)⁻¹ * ‖y‖ + 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hypTime_pos y)),
            hypSphere_norm]
      _ ≤ 1 + 1 := by
          have hle : (hypTime y)⁻¹ * ‖y‖ ≤ 1 := by
            rw [inv_mul_le_iff₀ (hypTime_pos y), mul_one]
            exact (norm_lt_hypTime y).le
          linarith
      _ = 2 := by norm_num
  rw [buseGrad, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  nlinarith [inv_pos.mpr hpos,
    norm_nonneg ((hypTime y)⁻¹ • y - (θ : EuclideanSpace ℝ (Fin (m + 1))))]

theorem hasFDerivAt_hypTime {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (hypTime (m := m)) ((hypTime y)⁻¹ • innerSL ℝ y) y := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ 1 + ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ y) y := by
    have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ⟪z, z⟫_ℝ)
        (innerSL ℝ y + innerSL ℝ y) y := by
      refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [fderivInnerCLM_apply, real_inner_comm v y]
    have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ y) y := by
      refine (hinner.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
        (real_inner_self_eq_norm_sq z).symm)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [two_smul]
    exact ((hasFDerivAt_const (1 : ℝ) y).add hnorm).congr_fderiv (by simp)
  have hsqrt := hsq.sqrt (by positivity : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0)
  refine (hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ hypTime_def z)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hypTime_def]
  have hpos : Real.sqrt (1 + ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpos]

theorem hasFDerivAt_busemann_coord {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1)))
    (θ : HypSphere m) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        busemann (WithMetric.toWithMetric (hypMetric m) z) θ)
      (innerSL ℝ (buseGrad y θ)) y := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        hypTime z - ⟪z, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
      ((hypTime y)⁻¹ • innerSL ℝ y - innerSL ℝ (θ : EuclideanSpace ℝ (Fin (m + 1)))) y := by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ⟪z, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
        (innerSL ℝ (θ : EuclideanSpace ℝ (Fin (m + 1)))) y :=
      ((innerSL ℝ (θ : EuclideanSpace ℝ (Fin (m + 1)))).hasFDerivAt (x := y)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ real_inner_comm _ _)
    exact (hasFDerivAt_hypTime y).sub hlin
  have hlog := hsub.log (hypTime_sub_inner_coord_pos y θ).ne'
  refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    rw [← Real.log_exp (busemann _ _), exp_busemann])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [buseGrad, smul_eq_mul]

/-- The Busemann potential `B_μ(y) = ∫ θ, busemann y θ ∂μ`. -/
def busemannPotential {m : ℕ} (μ : Measure (HypSphere m)) (y : HypSpace m) : ℝ :=
  ∫ θ, busemann y θ ∂μ

theorem busemannPotential_hypOrigin {m : ℕ} (μ : Measure (HypSphere m)) :
    busemannPotential μ (hypOrigin m) = 0 := by
  simp [busemannPotential]

theorem busemannPotential_map_lorentzGroup {m : ℕ} (A : LorentzGroup m)
    (μ : Measure (HypSphere m)) [IsFiniteMeasure μ] (y : HypSpace m) :
    busemannPotential (Measure.map (lorentzSphereHomeo A) μ) (A • y) =
      busemannPotential μ y - ∫ θ, Real.log (lorentzFactor A θ) ∂μ := by
  unfold busemannPotential
  rw [integral_map (lorentzSphereHomeo A).continuous.measurable.aemeasurable
    (continuous_busemann_snd (A • y)).aestronglyMeasurable]
  have hfn : (fun θ : HypSphere m ↦ busemann (A • y) (lorentzSphereHomeo A θ)) =
      fun θ ↦ busemann y θ - Real.log (lorentzFactor A θ) := funext fun θ ↦ by
    rw [lorentzSphereHomeo_apply]
    exact busemann_smul A y θ
  rw [hfn, integral_sub]
  · exact (continuous_busemann_snd y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((continuous_lorentzFactor A).log fun θ ↦
      (lorentzFactor_pos A θ).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem continuous_busemannPotential {m : ℕ} (μ : Measure (HypSphere m)) [IsFiniteMeasure μ] :
    Continuous (busemannPotential μ) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hlip : ∀ z : HypSpace m,
      |busemannPotential μ z - busemannPotential μ y| ≤ μ.real univ * hypDist z y := by
    intro z
    have hiz : Integrable (fun θ ↦ busemann z θ) μ :=
      (continuous_busemann_snd z).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiy : Integrable (fun θ ↦ busemann y θ) μ :=
      (continuous_busemann_snd y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |busemannPotential μ z - busemannPotential μ y|
        = ‖∫ θ, (busemann z θ - busemann y θ) ∂μ‖ := by
            rw [Real.norm_eq_abs, busemannPotential, busemannPotential, ← integral_sub hiz hiy]
      _ ≤ ∫ θ, ‖busemann z θ - busemann y θ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ : HypSphere m, hypDist z y ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun θ ↦ by
                dsimp only
                rw [Real.norm_eq_abs, abs_sub_comm]
                exact abs_busemann_sub_le_hypDist θ z y)
      _ = μ.real univ * hypDist z y := by simp [smul_eq_mul]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_dist : ContinuousAt (fun z : HypSpace m ↦ hypDist z y) y :=
    (continuous_hypDist.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hlim : Tendsto (fun z : HypSpace m ↦ μ.real univ * hypDist z y) (𝓝 y) (𝓝 0) := by
    simpa [hypDist_self] using hcont_dist.tendsto.const_mul (μ.real univ)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with z hz
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hlip z) hz

/-- Euclidean coordinate gradient of `busemannPotential μ`. -/
def baryGrad {m : ℕ} (μ : Measure (HypSphere m)) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  ∫ θ, buseGrad y θ ∂μ

theorem hasFDerivAt_busemannPotential {m : ℕ} (μ : Measure (HypSphere m)) [IsFiniteMeasure μ]
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        busemannPotential μ (WithMetric.toWithMetric (hypMetric m) z))
      (innerSL ℝ (baryGrad μ y)) y := by
  let F : EuclideanSpace ℝ (Fin (m + 1)) → HypSphere m → ℝ :=
    fun z θ ↦ busemann (WithMetric.toWithMetric (hypMetric m) z) θ
  let F' : EuclideanSpace ℝ (Fin (m + 1)) → HypSphere m →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    fun z θ ↦ innerSL ℝ (buseGrad z θ)
  let B : ℝ := 2 * (2 * (‖y‖ + 1) + 1)
  have hF'_cont : ∀ z, Continuous (F' z) := fun z ↦
    (innerSL ℝ).continuous.comp (continuous_buseGrad.comp (continuous_const.prodMk continuous_id))
  have hle_op : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w
  have h_bound : ∀ᵐ θ ∂μ, ∀ z ∈ ball y 1, ‖F' z θ‖ ≤ B := by
    refine Eventually.of_forall fun θ z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖y‖ + 1 := by
      have hd : ‖z - y‖ < 1 := by simpa [dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
      linarith
    have hht : hypTime z ≤ ‖z‖ + 1 := by
      have hsq : hypTime z ^ 2 ≤ (‖z‖ + 1) ^ 2 := by rw [hypTime_sq]; nlinarith [norm_nonneg z]
      nlinarith [hypTime_pos z, norm_nonneg z]
    have h1 : ‖F' z θ‖ ≤ ‖buseGrad z θ‖ := by
      calc ‖innerSL ℝ (buseGrad z θ)‖
          ≤ ‖(innerSL ℝ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
              EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)‖ * ‖buseGrad z θ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖buseGrad z θ‖ := by gcongr
        _ = ‖buseGrad z θ‖ := one_mul _
    linarith [norm_buseGrad_le z θ]
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y zero_lt_one)
    (Eventually.of_forall fun z ↦ (continuous_busemann_snd _).aestronglyMeasurable)
    ((continuous_busemann_snd _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hF'_cont y).aestronglyMeasurable h_bound (integrable_const B)
    (Eventually.of_forall fun θ z _ ↦ hasFDerivAt_busemann_coord z θ)
  have hint_bg : Integrable (fun θ ↦ buseGrad y θ) μ :=
    (continuous_buseGrad.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm : ∫ θ, F' y θ ∂μ = innerSL ℝ (baryGrad μ y) := by
    simpa [F', baryGrad] using (innerSL ℝ).integral_comp_comm hint_bg
  simpa only [busemannPotential, F, hcomm] using hmain

/-! ### Part 2: Strict Geodesic Convexity, Coercivity, and Hyperbolic Barycenter -/

private theorem ofWithMetric_hypRay {m : ℕ} (v : HypSphere m) (t : ℝ) :
    (hypRay v t).ofWithMetric = Real.sinh t • (v : EuclideanSpace ℝ (Fin (m + 1))) := by
  simpa [hypLift_snd] using congrArg Prod.snd (hypLift_hypRay v t)

private theorem exists_hypRay_eq_of_ne_origin {m : ℕ} {y : HypSpace m} (hy : y ≠ hypOrigin m) :
    ∃ u : HypSphere m, y = hypRay u (hypDist (hypOrigin m) y) := by
  have hne : y.ofWithMetric ≠ 0 :=
    fun h0 ↦ hy (WithMetric.ext (h0.trans (ofWithMetric_hypOrigin m).symm))
  have hpos : 0 < ‖y.ofWithMetric‖ := norm_pos_iff.mpr hne
  let u : HypSphere m := ⟨‖y.ofWithMetric‖⁻¹ • y.ofWithMetric, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']⟩
  refine ⟨u, WithMetric.ext ?_⟩
  rw [ofWithMetric_hypRay, sinh_hypDist_hypOrigin y]
  change y.ofWithMetric = ‖y.ofWithMetric‖ • (‖y.ofWithMetric‖⁻¹ • y.ofWithMetric)
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

theorem busemann_hypRay {m : ℕ} (v θ : HypSphere m) (t : ℝ) :
    busemann (hypRay v t) θ =
      Real.log (Real.cosh t -
        ⟪(v : EuclideanSpace ℝ (Fin (m + 1))), (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ *
          Real.sinh t) := by
  rw [← Real.log_exp (busemann _ _), exp_busemann, hypTime_hypRay, ofWithMetric_hypRay,
    inner_smul_left, mul_comm]
  simp

private theorem hasDerivAt_deriv_busemann_hypRay {m : ℕ} (v θ : HypSphere m) :
    let a : ℝ := ⟪(v : EuclideanSpace ℝ (Fin (m + 1))), (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ
    (∀ t, 0 < Real.cosh t - a * Real.sinh t) ∧
    (∀ t, HasDerivAt (fun s ↦ busemann (hypRay v s) θ)
      ((Real.sinh t - a * Real.cosh t) / (Real.cosh t - a * Real.sinh t)) t) ∧
    (∀ t, HasDerivAt (deriv (fun s ↦ busemann (hypRay v s) θ))
      ((1 - a ^ 2) / (Real.cosh t - a * Real.sinh t) ^ 2) t) := by
  intro a
  let h : ℝ → ℝ := fun t ↦ Real.cosh t - a * Real.sinh t
  let h' : ℝ → ℝ := fun t ↦ Real.sinh t - a * Real.cosh t
  have hh_pos : ∀ t, 0 < h t := fun t ↦ by
    have := hypTime_sub_inner_pos (hypRay v t) θ
    rw [hypTime_hypRay, ofWithMetric_hypRay, inner_smul_left, mul_comm] at this
    simpa [h, a] using this
  have hh_d : ∀ t, HasDerivAt h (h' t) t := fun t ↦
    ((Real.hasDerivAt_cosh t).sub ((Real.hasDerivAt_sinh t).const_mul a)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hh'_d : ∀ t, HasDerivAt h' (h t) t := fun t ↦
    ((Real.hasDerivAt_sinh t).sub ((Real.hasDerivAt_cosh t).const_mul a)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hf_eq : (fun s ↦ busemann (hypRay v s) θ) = fun s ↦ Real.log (h s) :=
    funext fun s ↦ busemann_hypRay v θ s
  have hf_d : ∀ t, HasDerivAt (fun s ↦ busemann (hypRay v s) θ) (h' t / h t) t := fun t ↦ by
    rw [hf_eq]; exact (hh_d t).log (hh_pos t).ne'
  have hderiv_eq : deriv (fun s ↦ busemann (hypRay v s) θ) = fun t ↦ h' t / h t :=
    funext fun t ↦ (hf_d t).deriv
  refine ⟨hh_pos, hf_d, fun t ↦ ?_⟩
  rw [hderiv_eq]
  refine ((hh'_d t).div (hh_d t) (hh_pos t).ne').congr_deriv ?_
  have hid : h t * h t - h' t * h' t = 1 - a ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq t
    simp only [h, h']; nlinarith
  rw [hid]

private theorem busemann_hypRay_convexOn {m : ℕ} (v θ : HypSphere m) :
    ConvexOn ℝ univ (fun t ↦ busemann (hypRay v t) θ) := by
  set a : ℝ := ⟪(v : EuclideanSpace ℝ (Fin (m + 1))), (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ
  have ha_abs : |a| ≤ 1 := by
    simpa [a, hypSphere_norm] using
      abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin (m + 1)))
        (θ : EuclideanSpace ℝ (Fin (m + 1)))
  have ha_sq : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
  obtain ⟨_, hf_d, hf''_d⟩ := hasDerivAt_deriv_busemann_hypRay v θ
  refine convexOn_univ_of_deriv2_nonneg (fun t ↦ (hf_d t).differentiableAt)
    (fun t ↦ (hf''_d t).differentiableAt) fun t ↦ ?_
  change 0 ≤ deriv (deriv (fun s ↦ busemann (hypRay v s) θ)) t
  rw [(hf''_d t).deriv]
  exact div_nonneg (sub_nonneg.mpr ha_sq) (sq_nonneg _)

private theorem busemann_hypRay_strictConvexOn {m : ℕ} (v θ : HypSphere m)
    (hne1 : (θ : EuclideanSpace ℝ (Fin (m + 1))) ≠ (v : EuclideanSpace ℝ (Fin (m + 1))))
    (hne2 : (θ : EuclideanSpace ℝ (Fin (m + 1))) ≠ -(v : EuclideanSpace ℝ (Fin (m + 1)))) :
    StrictConvexOn ℝ univ (fun t ↦ busemann (hypRay v t) θ) := by
  set a : ℝ := ⟪(v : EuclideanSpace ℝ (Fin (m + 1))), (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ
  have ha_lt : a ^ 2 < 1 := by
    have ha_le : |a| ≤ 1 := by
      simpa [a, hypSphere_norm] using
        abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin (m + 1)))
          (θ : EuclideanSpace ℝ (Fin (m + 1)))
    have ha_ne1 : a ≠ 1 := fun h1 ↦ hne1 <| sub_eq_zero.mp <| norm_eq_zero.mp <|
      sq_eq_zero_iff.mp <| by
        rw [norm_sub_sq_real, hypSphere_norm, hypSphere_norm, real_inner_comm]; linarith
    have ha_nem1 : a ≠ -1 := fun h1 ↦ hne2 <| eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <|
      sq_eq_zero_iff.mp <| by
        rw [norm_add_sq_real, hypSphere_norm, hypSphere_norm, real_inner_comm]; linarith
    have hlt1 : a < 1 := lt_of_le_of_ne (le_trans (le_abs_self a) ha_le) ha_ne1
    have hgt1 : -1 < a := lt_of_le_of_ne (by linarith [neg_abs_le a]) ha_nem1.symm
    nlinarith
  obtain ⟨hh_pos, hf_d, hf''_d⟩ := hasDerivAt_deriv_busemann_hypRay v θ
  refine strictConvexOn_of_deriv2_pos' convex_univ
    (continuous_iff_continuousAt.mpr fun t ↦ (hf_d t).continuousAt).continuousOn fun t _ ↦ ?_
  change 0 < deriv (deriv (fun s ↦ busemann (hypRay v s) θ)) t
  rw [(hf''_d t).deriv]
  exact div_pos (sub_pos.mpr ha_lt) (sq_pos_of_pos (hh_pos t))

/-- Strict geodesic convexity of `busemannPotential μ` along every unit-speed geodesic
`t ↦ A • hypRay v t`, for any atomless probability measure `μ`. -/
theorem strictConvexOn_busemannPotential_geodesic {m : ℕ} (μ : Measure (HypSphere m))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (A : LorentzGroup m) (v : HypSphere m) :
    StrictConvexOn ℝ univ (fun t ↦ busemannPotential μ (A • hypRay v t)) := by
  let ν : Measure (HypSphere m) := Measure.map (lorentzSphereHomeo A⁻¹) μ
  let _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (lorentzSphereHomeo A⁻¹).continuous.measurable .univ]; simp⟩
  let _ : NullSingletonClass ν := Measure.nullSingletonClass_map_of_injective
    (lorentzSphereHomeo A⁻¹).continuous.measurable.aemeasurable (lorentzSphereHomeo A⁻¹).injective
  have hshift : ∀ t, busemannPotential μ (A • hypRay v t) =
      busemannPotential ν (hypRay v t) - ∫ θ, Real.log (lorentzFactor A θ) ∂ν := by
    intro t
    have hmap : Measure.map (lorentzSphereHomeo A) ν = μ := by
      rw [Measure.map_map (lorentzSphereHomeo A).continuous.measurable
        (lorentzSphereHomeo A⁻¹).continuous.measurable]
      have hcomp : (lorentzSphereHomeo A : HypSphere m → HypSphere m) ∘
          (lorentzSphereHomeo A⁻¹) = id := funext fun θ ↦ by simp [lorentzSphereHomeo_apply]
      rw [hcomp, Measure.map_id]
    simpa [hmap] using busemannPotential_map_lorentzGroup A ν (hypRay v t)
  have hbase : StrictConvexOn ℝ univ (fun t ↦ busemannPotential ν (hypRay v t)) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ hne p q hp hq hpq ↦ ?_⟩
    let Δ : HypSphere m → ℝ := fun θ ↦
      p * busemann (hypRay v t₁) θ + q * busemann (hypRay v t₂) θ -
        busemann (hypRay v (p * t₁ + q * t₂)) θ
    have hΔ_nonneg : 0 ≤ Δ := fun θ ↦ by
      have hc := (busemann_hypRay_convexOn v θ).2 (mem_univ t₁) (mem_univ t₂) hp.le hq.le hpq
      exact sub_nonneg.mpr (by simpa only [smul_eq_mul] using hc)
    have hΔ_int : Integrable Δ ν :=
      (((continuous_const.mul (continuous_busemann_snd _)).add
        (continuous_const.mul (continuous_busemann_snd _))).sub
        (continuous_busemann_snd _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let negv : HypSphere m := ⟨-(v : EuclideanSpace ℝ (Fin (m + 1))), by simp⟩
    have hsub : ({v, negv} : Set (HypSphere m))ᶜ ⊆ Function.support Δ := by
      intro θ hθ
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hθ
      have hsc := (busemann_hypRay_strictConvexOn v θ (fun h ↦ hθ.1 (Subtype.ext h))
        (fun h ↦ hθ.2 (Subtype.ext h))).2 (mem_univ t₁) (mem_univ t₂) hne hp hq hpq
      simp only [smul_eq_mul] at hsc
      exact ne_of_gt (sub_pos.mpr hsc)
    have hpair_zero : ν ({v, negv} : Set (HypSphere m)) = 0 := by
      rw [show ({v, negv} : Set (HypSphere m)) = {v} ∪ {negv} from rfl]
      exact le_antisymm ((measure_union_le _ _).trans (by simp)) bot_le
    have hsupp_pos : ν (Function.support Δ) ≠ 0 := by
      have hcompl : ν ({v, negv} : Set (HypSphere m))ᶜ = 1 := by
        rw [measure_compl (by measurability) (measure_ne_top ν _), measure_univ, hpair_zero,
          tsub_zero]
      intro h0
      exact one_ne_zero (le_antisymm
        (calc (1 : ℝ≥0∞) = ν ({v, negv} : Set (HypSphere m))ᶜ := hcompl.symm
          _ ≤ ν (Function.support Δ) := measure_mono hsub
          _ = 0 := h0) bot_le)
    have hint_pos : 0 < ∫ θ, Δ θ ∂ν :=
      (integral_pos_iff_support_of_nonneg hΔ_nonneg hΔ_int).mpr (pos_iff_ne_zero.mpr hsupp_pos)
    have hi : ∀ s : ℝ, Integrable (fun θ ↦ busemann (hypRay v s) θ) ν := fun s ↦
      (continuous_busemann_snd _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : ∫ θ, Δ θ ∂ν =
        p * busemannPotential ν (hypRay v t₁) + q * busemannPotential ν (hypRay v t₂) -
          busemannPotential ν (hypRay v (p * t₁ + q * t₂)) := by
      simp only [Δ, busemannPotential]
      have h12 : Integrable
          (fun θ ↦ p * busemann (hypRay v t₁) θ + q * busemann (hypRay v t₂) θ) ν :=
        ((hi t₁).const_mul p).add ((hi t₂).const_mul q)
      rw [integral_sub h12 (hi _), integral_add ((hi t₁).const_mul p) ((hi t₂).const_mul q),
        integral_const_mul, integral_const_mul]
    simp only [smul_eq_mul]
    linarith
  refine ⟨convex_univ, fun t₁ _ t₂ _ hne p q hp hq hpq ↦ ?_⟩
  have h1 := hbase.2 (mem_univ t₁) (mem_univ t₂) hne hp hq hpq
  simp only [smul_eq_mul, hshift] at h1 ⊢
  set c := ∫ θ, Real.log (lorentzFactor A θ) ∂ν
  have hpc : p * c + q * c = c := by rw [← add_mul, hpq, one_mul]
  linarith

/-- Uniform small-ball mass bound for any atomless probability measure on `HypSphere m`. -/
private theorem exists_uniform_small_ball_measure_le {m : ℕ} (μ : Measure (HypSphere m))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u : HypSphere m, μ (ball u δ) ≤ 1 / 4 := by
  have hloc : ∀ u : HypSphere m, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ μ (ball u (2 * r)) ≤ 1 / 4 := by
    intro u
    let s : ℕ → Set (HypSphere m) := fun n ↦ ball u (1 / (n + 1 : ℝ))
    have hanti : Antitone s := fun i j hij ↦ ball_subset_ball <| one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    have hinter : ⋂ n : ℕ, s n = {u} := by
      ext x
      simp only [mem_iInter, mem_singleton_iff, s, mem_ball]
      constructor
      · intro hx
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
        exact not_lt_of_ge hn.le (hx n)
      · rintro rfl n; simp only [dist_self]; positivity
    have htend : Tendsto (fun n ↦ μ (s n)) atTop (𝓝 (μ {u})) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_ball.nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
    rw [measure_singleton] at htend
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 4))).exists
    refine ⟨1 / (2 * (N + 1 : ℝ)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    · have h2 : 2 * (1 / (2 * (N + 1 : ℝ))) = 1 / (N + 1 : ℝ) := by field_simp
      rw [h2]; exact hN.le
  choose r hr_pos hr_le hr_meas using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun u ↦ ball u (r u))
    (fun _ ↦ isOpen_ball) (fun u _ ↦ mem_iUnion.mpr ⟨u, mem_ball_self (hr_pos u)⟩)
  have ht_nonempty : t.Nonempty := by
    let e0 : HypSphere m := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨u, hu, _⟩ := by simpa only [mem_iUnion] using ht (mem_univ e0)
    exact ⟨u, hu⟩
  let δ : ℝ := t.inf' ht_nonempty r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_nonempty).mpr fun u _ ↦ hr_pos u
  have hδ_le : ∀ u ∈ t, δ ≤ r u := fun u hu ↦ Finset.inf'_le r hu
  obtain ⟨u₀, hu₀⟩ := ht_nonempty
  refine ⟨δ, hδ_pos, (hδ_le u₀ hu₀).trans (hr_le u₀), fun u ↦ ?_⟩
  obtain ⟨w, hw, huw⟩ := by simpa only [mem_iUnion] using ht (mem_univ u)
  refine (measure_mono fun x hx ↦ ?_).trans (hr_meas w)
  simp only [mem_ball] at hx huw ⊢
  linarith [dist_triangle x u w, hδ_le w hw]

/-- Global coercivity of `busemannPotential μ` for any atomless probability measure `μ`. -/
theorem busemannPotential_coercive {m : ℕ} (μ : Measure (HypSphere m))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ C : ℝ, ∀ y : HypSpace m,
      (1 / 2 : ℝ) * hypDist (hypOrigin m) y + C ≤ busemannPotential μ y := by
  obtain ⟨δ, hδ_pos, hδ_le, hball⟩ := exists_uniform_small_ball_measure_le μ
  refine ⟨Real.log (δ ^ 2 / 4), fun y ↦ ?_⟩
  have hlog_neg : Real.log (δ ^ 2 / 4) ≤ 0 := Real.log_nonpos (by positivity) (by nlinarith)
  by_cases hy0 : y = hypOrigin m
  · subst hy0; simp [busemannPotential_hypOrigin, hlog_neg]
  · set r : ℝ := hypDist (hypOrigin m) y
    have hr_pos : 0 < r := lt_of_le_of_ne (hypDist_nonneg _ _) (Ne.symm fun h ↦
      hy0 (hypDist_eq_zero.mp h).symm)
    obtain ⟨u, hy_eq⟩ := exists_hypRay_eq_of_ne_origin hy0
    set S : Set (HypSphere m) := ball u δ
    have hS_meas : MeasurableSet S := measurableSet_ball
    have hp_le : μ.real S ≤ 1 / 4 := by
      rw [Measure.real, show (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0∞)).toReal by norm_num]
      exact ENNReal.toReal_mono (by norm_num) (hball u)
    have hSc_eq : μ.real Sᶜ = 1 - μ.real S := by
      rw [Measure.real, measure_compl hS_meas (measure_ne_top μ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]; rfl
    have hint : Integrable (fun θ ↦ busemann y θ) μ :=
      (continuous_busemann_snd y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : busemannPotential μ y =
        (∫ θ in S, busemann y θ ∂μ) + ∫ θ in Sᶜ, busemann y θ ∂μ := by
      rw [busemannPotential, ← integral_add_compl hS_meas hint]
    have hlow_S : (-r) * μ.real S ≤ ∫ θ in S, busemann y θ ∂μ := by
      rw [← show ∫ _θ in S, (-r) ∂μ = (-r) * μ.real S by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint.integrableOn
        hS_meas fun θ _ ↦ ?_
      have habs := abs_busemann_sub_le_hypDist θ (hypOrigin m) y
      rw [busemann_hypOrigin, sub_zero] at habs
      linarith [neg_abs_le (busemann y θ)]
    have hlow_Sc : (r + Real.log (δ ^ 2 / 4)) * μ.real Sᶜ ≤ ∫ θ in Sᶜ, busemann y θ ∂μ := by
      rw [← show ∫ _θ in Sᶜ, (r + Real.log (δ ^ 2 / 4)) ∂μ =
          (r + Real.log (δ ^ 2 / 4)) * μ.real Sᶜ by rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint.integrableOn
        hS_meas.compl fun θ hθ ↦ ?_
      have hdist : δ ≤ ‖(θ : EuclideanSpace ℝ (Fin (m + 1))) -
          (u : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        rw [← dist_eq_norm, ← Subtype.dist_eq]
        exact le_of_not_gt (by simpa [S, mem_compl_iff, mem_ball] using hθ)
      set a := ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ
      have ha_le : a ≤ 1 - δ ^ 2 / 2 := by
        have hsq : δ ^ 2 ≤ ‖(θ : EuclideanSpace ℝ (Fin (m + 1))) -
            (u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by nlinarith
        rw [norm_sub_sq_real, hypSphere_norm, hypSphere_norm, real_inner_comm] at hsq
        linarith
      have ha_ge : -1 ≤ a := by
        have h := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin (m + 1)))
          (θ : EuclideanSpace ℝ (Fin (m + 1)))
        rw [hypSphere_norm, hypSphere_norm, mul_one] at h
        linarith [neg_abs_le a]
      have harg : (δ ^ 2 / 4) * Real.exp r ≤ Real.cosh r - a * Real.sinh r := by
        rw [Real.cosh_eq, Real.sinh_eq]
        have he1 : 0 ≤ (1 + a) * Real.exp (-r) / 2 := by
          have : 0 ≤ 1 + a := by linarith
          positivity
        have he2 : (δ ^ 2 / 4) * Real.exp r ≤ (1 - a) * Real.exp r / 2 := by
          nlinarith [Real.exp_pos r]
        linarith
      rw [hy_eq, busemann_hypRay]
      have hlog_le := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by positivity) (Real.exp_pos r).ne', Real.log_exp] at hlog_le
      linarith
    have hp_nonneg : 0 ≤ μ.real S := measureReal_nonneg
    rw [hsplit]
    nlinarith [hlow_S, hlow_Sc, hSc_eq, hp_le, hp_nonneg, hlog_neg, hr_pos]

private theorem exists_geodesic_joining {m : ℕ} {y₁ y₂ : HypSpace m} (hne : y₁ ≠ y₂) :
    ∃ (A : LorentzGroup m) (v : HypSphere m) (r : ℝ),
      0 < r ∧ A • hypRay v 0 = y₁ ∧ A • hypRay v r = y₂ := by
  obtain ⟨A, hA⟩ := exists_smul_hypOrigin_eq y₁
  set z : HypSpace m := A⁻¹ • y₂
  have hz_ne : z ≠ hypOrigin m := fun h0 ↦ hne <| by
    calc y₁ = A • hypOrigin m := hA.symm
      _ = A • z := by rw [h0]
      _ = y₂ := smul_inv_smul A y₂
  obtain ⟨v, hz_eq⟩ := exists_hypRay_eq_of_ne_origin hz_ne
  have hr_pos : 0 < hypDist (hypOrigin m) z := lt_of_le_of_ne (hypDist_nonneg _ _) (Ne.symm fun h ↦
    hz_ne (hypDist_eq_zero.mp h).symm)
  exact ⟨A, v, hypDist (hypOrigin m) z, hr_pos, by simpa [hypRay_zero] using hA,
    by rw [← hz_eq]; exact smul_inv_smul A y₂⟩

/-- Every atomless probability measure `μ` on `HypSphere m` admits a unique global minimizer of
`busemannPotential μ`. -/
theorem existsUnique_barycenter {m : ℕ} (μ : Measure (HypSphere m))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃! y₀ : HypSpace m, IsMinOn (busemannPotential μ) univ y₀ := by
  obtain ⟨C, hC⟩ := busemannPotential_coercive μ
  let R : ℝ := max 1 (2 * (1 - C))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : Set (HypSpace m) := WithMetric.toWithMetric (hypMetric m) ''
    closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (Real.sinh R)
  have h0K : hypOrigin m ∈ K := ⟨0, mem_closedBall_self (Real.sinh_nonneg_iff.mpr hR_pos.le),
    WithMetric.ext (by simp [ofWithMetric_hypOrigin])⟩
  obtain ⟨y₀, _, hy₀_min⟩ := ((isCompact_closedBall _ _).image
    WithMetric.continuous_toWithMetric).exists_isMinOn ⟨hypOrigin m, h0K⟩
      (continuous_busemannPotential μ).continuousOn
  have hy₀_global : IsMinOn (busemannPotential μ) univ y₀ := fun y _ ↦ by
    by_cases hyK : y ∈ K
    · exact hy₀_min hyK
    · have hnorm_gt : Real.sinh R < ‖y.ofWithMetric‖ := lt_of_not_ge fun hle ↦
        hyK ⟨y.ofWithMetric, by simpa [mem_closedBall, dist_zero_right] using hle,
          WithMetric.toWithMetric_ofWithMetric (hypMetric m) y⟩
      have hdist_gt : R < hypDist (hypOrigin m) y :=
        Real.sinh_strictMono.lt_iff_lt.mp (by rwa [sinh_hypDist_hypOrigin y])
      have hle0 : busemannPotential μ y₀ ≤ 0 := by
        simpa [busemannPotential_hypOrigin] using hy₀_min h0K
      change busemannPotential μ y₀ ≤ busemannPotential μ y
      linarith [hC y, le_max_right (1 : ℝ) (2 * (1 - C))]
  refine ⟨y₀, hy₀_global, fun y₁ hy₁_global ↦ ?_⟩
  by_contra hne
  obtain ⟨A, v, r, hr_pos, h0, hr⟩ := exists_geodesic_joining hne
  have hlt := (strictConvexOn_busemannPotential_geodesic μ A v).2 (mem_univ (0 : ℝ)) (mem_univ r)
    hr_pos.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, h0, hr] at hlt
  set mid := A • hypRay v (1 / 2 * 0 + 1 / 2 * r)
  have h1 : busemannPotential μ y₁ ≤ busemannPotential μ mid := hy₁_global (mem_univ mid)
  have h2 : busemannPotential μ y₀ ≤ busemannPotential μ mid := hy₀_global (mem_univ mid)
  linarith

/-- The hyperbolic barycenter of an atomless probability measure `μ` on `HypSphere m` (the unique
global minimizer of `busemannPotential μ`). -/
def barycenter {m : ℕ} (μ : Measure (HypSphere m)) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : HypSpace m :=
  Classical.choose (existsUnique_barycenter μ)

theorem barycenter_isMin {m : ℕ} (μ : Measure (HypSphere m)) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : IsMinOn (busemannPotential μ) univ (barycenter μ) :=
  (Classical.choose_spec (existsUnique_barycenter μ)).1

theorem eq_barycenter_of_isMin {m : ℕ} (μ : Measure (HypSphere m)) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {y : HypSpace m} (hy : IsMinOn (busemannPotential μ) univ y) :
    y = barycenter μ :=
  (Classical.choose_spec (existsUnique_barycenter μ)).2 y hy

private theorem isProbabilityMeasure_map_homeo {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace α] [TopologicalSpace β] [BorelSpace α] [BorelSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (e : α ≃ₜ β) :
    IsProbabilityMeasure (Measure.map e μ) :=
  ⟨by rw [Measure.map_apply e.continuous.measurable .univ]; simp⟩

private theorem barycenter_congr {m : ℕ} {μ₁ μ₂ : Measure (HypSphere m)}
    [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁]
    [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂] (h : μ₁ = μ₂) :
    barycenter μ₁ = barycenter μ₂ := by subst h; rfl

/-- `LorentzGroup m`-equivariance of `barycenter`. -/
theorem barycenter_map_lorentzGroup {m : ℕ} (A : LorentzGroup m)
    (μ : Measure (HypSphere m)) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsProbabilityMeasure (Measure.map (lorentzSphereHomeo A) μ)]
    [NullSingletonClass (Measure.map (lorentzSphereHomeo A) μ)] :
    barycenter (Measure.map (lorentzSphereHomeo A) μ) = A • barycenter μ := by
  symm
  refine eq_barycenter_of_isMin _ fun z _ ↦ ?_
  change busemannPotential (Measure.map (lorentzSphereHomeo A) μ) (A • barycenter μ) ≤ _
  rw [← smul_inv_smul A z, busemannPotential_map_lorentzGroup A μ (barycenter μ),
    busemannPotential_map_lorentzGroup A μ (A⁻¹ • z)]
  exact sub_le_sub_right (barycenter_isMin μ (mem_univ (A⁻¹ • z))) _

/-- A point `y` is the hyperbolic barycenter of `μ` iff `baryGrad μ y.ofWithMetric = 0`. -/
theorem barycenter_eq_iff_baryGrad_eq_zero {m : ℕ} (μ : Measure (HypSphere m))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (y : HypSpace m) :
    y = barycenter μ ↔ baryGrad μ y.ofWithMetric = 0 := by
  constructor
  · rintro rfl
    have hmin : IsLocalMin (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        busemannPotential μ (WithMetric.toWithMetric (hypMetric m) z))
        (barycenter μ).ofWithMetric :=
      Eventually.of_forall fun z ↦ by
        simpa [WithMetric.toWithMetric_ofWithMetric] using
          barycenter_isMin μ (mem_univ (WithMetric.toWithMetric (hypMetric m) z))
    have h0 := congrArg (fun L ↦ L (baryGrad μ (barycenter μ).ofWithMetric))
      (hmin.hasFDerivAt_eq_zero (hasFDerivAt_busemannPotential μ (barycenter μ).ofWithMetric))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [real_inner_self_eq_norm_sq] using h0))
  · intro hgrad
    by_contra hne
    obtain ⟨A, v, r, hr_pos, h0, hr⟩ := exists_geodesic_joining hne
    let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun t ↦ (A • hypRay v t).ofWithMetric
    have hγ_smooth : ContDiff ℝ (∞ : ℕ∞ω) γ := by
      have hmap : γ = (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))).comp
          A.toContinuousLinearEquiv.toContinuousLinearMap ∘
          (fun t : ℝ ↦ (Real.cosh t, Real.sinh t • (v : EuclideanSpace ℝ (Fin (m + 1))))) :=
        funext fun t ↦ by
          rw [show γ t = (A (hypLift (hypRay v t).ofWithMetric)).2 from
            ofWithMetric_smul A (hypRay v t), hypLift_hypRay]
          simp [LorentzGroup.coe_toContinuousLinearEquiv]
      rw [hmap]
      exact ((ContinuousLinearMap.snd ℝ ℝ _).comp
        A.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
        (Real.contDiff_cosh.prodMk (Real.contDiff_sinh.smul contDiff_const))
    let g : ℝ → ℝ := fun t ↦ busemannPotential μ (A • hypRay v t)
    have hg_eq : g = (fun z ↦ busemannPotential μ (WithMetric.toWithMetric (hypMetric m) z)) ∘ γ :=
      funext fun t ↦ by simp [g, γ, WithMetric.toWithMetric_ofWithMetric]
    have hderiv0 : HasDerivAt g 0 0 := by
      have hγ0 : γ 0 = y.ofWithMetric := by dsimp only [γ]; rw [h0]
      have hf : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
            busemannPotential μ (WithMetric.toWithMetric (hypMetric m) z)) 0 (γ 0) :=
        (hasFDerivAt_busemannPotential μ (γ 0)).congr_fderiv (by rw [hγ0, hgrad, map_zero])
      simpa [hg_eq] using hf.comp_hasDerivAt 0 (hγ_smooth.differentiable (by simp) 0).hasDerivAt
    have hsc := strictConvexOn_busemannPotential_geodesic μ A v
    have hhalf_lt : g (r / 2) < g 0 := by
      have hg_le : g r ≤ g 0 := by
        dsimp only [g]; rw [h0, hr]; exact barycenter_isMin μ (mem_univ y)
      have hlt := hsc.2 (mem_univ (0 : ℝ)) (mem_univ r) hr_pos.ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have heq : (1 / 2 : ℝ) * 0 + 1 / 2 * r = r / 2 := by ring
      simp only [smul_eq_mul, heq] at hlt
      linarith
    have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        s⁻¹ • (g (0 + s) - g 0) ≤ (g (r / 2) - g 0) / (r / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr_pos)] with s hs
      have hα_pos : 0 < s / (r / 2) := div_pos hs.1 (half_pos hr_pos)
      have hα_lt : s / (r / 2) < 1 := (div_lt_one (half_pos hr_pos)).mpr hs.2
      have hc := hsc.convexOn.2 (mem_univ (0 : ℝ)) (mem_univ (r / 2))
        (sub_nonneg.mpr hα_lt.le) hα_pos.le (by ring)
      have hpt : (1 - s / (r / 2)) * 0 + s / (r / 2) * (r / 2) = s := by
        field_simp [(half_pos hr_pos).ne']; ring
      simp only [smul_eq_mul, hpt] at hc
      rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hs.1]
      have hrew : s * ((g (r / 2) - g 0) / (r / 2)) = s / (r / 2) * (g (r / 2) - g 0) := by ring
      linarith
    have h0_le := le_of_tendsto hderiv0.tendsto_slope_zero_right hslope_le
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hhalf_lt) (half_pos hr_pos)]

theorem barycenter_uniformSphereMeasure {m : ℕ}
    [NullSingletonClass (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))))] :
    barycenter (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) = hypOrigin m := by
  symm
  rw [barycenter_eq_iff_baryGrad_eq_zero]
  simp only [baryGrad, ofWithMetric_hypOrigin, buseGrad_zero, integral_neg,
    integral_coe_uniformSphereMeasure, neg_zero]

/-! ### Part 3: The BCG Natural Map, `C¹` Regularity, and Exact Differential Equation -/

/-- The Besson–Courtois–Gallot natural map `HypSpace m → HypSpace m` associated to a boundary
homeomorphism `φ : HypSphere m ≃ₜ HypSphere m` for `1 ≤ m`. -/
def baryMap {m : ℕ} (hm : 1 ≤ m) (φ : HypSphere m ≃ₜ HypSphere m) (x : HypSpace m) :
    HypSpace m :=
  let _ := nullSingletonClass_visualMeasure hm x
  let _ := isProbabilityMeasure_map_homeo (visualMeasure x) φ
  let _ := Measure.nullSingletonClass_map_of_injective (μ := visualMeasure x)
    φ.continuous.measurable.aemeasurable φ.injective
  barycenter (Measure.map φ (visualMeasure x))

/-- General Lorentz intertwining identity for `baryMap`. -/
theorem baryMap_intertwine {m : ℕ} (hm : 1 ≤ m) (φ ψ : HypSphere m ≃ₜ HypSphere m)
    (A B : LorentzGroup m) (hφψ : ∀ θ : HypSphere m, φ (A • θ) = B • ψ θ) (x : HypSpace m) :
    baryMap hm φ (A • x) = B • baryMap hm ψ x := by
  let _ := nullSingletonClass_visualMeasure hm x
  let _ := isProbabilityMeasure_map_homeo (visualMeasure x) ψ
  let _ := Measure.nullSingletonClass_map_of_injective (μ := visualMeasure x)
    ψ.continuous.measurable.aemeasurable ψ.injective
  let _ := nullSingletonClass_visualMeasure hm (A • x)
  let _ := isProbabilityMeasure_map_homeo (visualMeasure (A • x)) φ
  let _ := Measure.nullSingletonClass_map_of_injective (μ := visualMeasure (A • x))
    φ.continuous.measurable.aemeasurable φ.injective
  let _ := isProbabilityMeasure_map_homeo (Measure.map ψ (visualMeasure x)) (lorentzSphereHomeo B)
  let _ := Measure.nullSingletonClass_map_of_injective (μ := Measure.map ψ (visualMeasure x))
    (lorentzSphereHomeo B).continuous.measurable.aemeasurable (lorentzSphereHomeo B).injective
  rw [baryMap, baryMap, ← barycenter_map_lorentzGroup B (Measure.map ψ (visualMeasure x))]
  refine barycenter_congr ?_
  rw [← visualMeasure_map_lorentzGroup A x,
    Measure.map_map φ.continuous.measurable (continuous_lorentzAction_sphere A).measurable,
    Measure.map_map (lorentzSphereHomeo B).continuous.measurable ψ.continuous.measurable]
  exact congrArg (Measure.map · (visualMeasure x)) (funext fun θ ↦ by
    simp only [Function.comp_apply, lorentzSphereHomeo_apply]; exact hφψ θ)

/-- Lorentz equivariance of `baryMap`: if `φ` intertwines `A` and `B` on `HypSphere m`, then
`baryMap hm φ` intertwines `A` and `B` on `HypSpace m`. -/
theorem baryMap_equivariant {m : ℕ} (hm : 1 ≤ m) (φ : HypSphere m ≃ₜ HypSphere m)
    (A B : LorentzGroup m) (hφ : ∀ θ : HypSphere m, φ (A • θ) = B • φ θ) (x : HypSpace m) :
    baryMap hm φ (A • x) = B • baryMap hm φ x :=
  baryMap_intertwine hm φ φ A B hφ x

/-- Conjugation of `baryMap hm φ` around an arbitrary point `x₀` to a boundary homeomorphism `ψ`
fixing `hypOrigin m`. -/
private theorem baryMap_conjugate_origin {m : ℕ} (hm : 1 ≤ m) (φ : HypSphere m ≃ₜ HypSphere m)
    (x₀ : HypSpace m) (A B : LorentzGroup m) (hA : A • hypOrigin m = x₀)
    (hB : B • hypOrigin m = baryMap hm φ x₀) :
    let ψ : HypSphere m ≃ₜ HypSphere m :=
      (lorentzSphereHomeo A).trans (φ.trans (lorentzSphereHomeo B⁻¹))
    (∀ x : HypSpace m, baryMap hm φ x = B • baryMap hm ψ (A⁻¹ • x)) ∧
      baryMap hm ψ (hypOrigin m) = hypOrigin m := by
  intro ψ
  have hφψ : ∀ θ : HypSphere m, φ (A • θ) = B • ψ θ := fun θ ↦ by
    simp [ψ, lorentzSphereHomeo_apply]
  have hconj : ∀ x : HypSpace m, baryMap hm φ x = B • baryMap hm ψ (A⁻¹ • x) := fun x ↦ by
    simpa [smul_inv_smul] using baryMap_intertwine hm φ ψ A B hφψ (A⁻¹ • x)
  refine ⟨hconj, ?_⟩
  have h1 := hconj x₀
  rw [← hA, inv_smul_smul, hA, ← hB] at h1
  simpa using (congrArg (B⁻¹ • ·) h1).symm

private theorem integrable_inner_smul_sphere {m : ℕ}
    {f g : HypSphere m → EuclideanSpace ℝ (Fin (m + 1))}
    (hf : Continuous f) (hg : Continuous g) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    Integrable (fun θ : HypSphere m ↦ ⟪f θ, v⟫_ℝ • g θ)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) :=
  (by fun_prop : Continuous _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The BCG covariance operator `K_ψ(v) = ∫ θ, ⟪ψ θ, v⟫ • ψ θ ∂σ`. -/
def baryCovOp {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∫ θ, ⟪(ψ θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ •
        (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))))
      map_add' := fun u v ↦ by
        have hψ : Continuous (fun θ : HypSphere m ↦ (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))) :=
          continuous_subtypeVal.comp ψ.continuous
        simp_rw [inner_add_right, add_smul]
        exact integral_add (integrable_inner_smul_sphere hψ hψ u)
          (integrable_inner_smul_sphere hψ hψ v)
      map_smul' := fun c u ↦ by simp_rw [inner_smul_right, mul_smul]; exact integral_smul c _ }

theorem baryCovOp_apply {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    baryCovOp ψ v = ∫ θ, ⟪(ψ θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ •
      (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) := by rfl

theorem inner_baryCovOp {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, baryCovOp ψ v⟫_ℝ =
      ∫ θ, ⟪u, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ *
        ⟪(ψ θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hψ : Continuous (fun θ : HypSphere m ↦ (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))) :=
    continuous_subtypeVal.comp ψ.continuous
  simpa [baryCovOp_apply, inner_smul_right, mul_comm] using
    ((innerSL ℝ u).integral_comp_comm (integrable_inner_smul_sphere hψ hψ v)).symm

/-- The BCG cross-covariance operator `L_ψ(v) = ∫ θ, ⟪θ, v⟫ • ψ θ ∂σ`. -/
def baryCrossOp {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∫ θ, ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ •
        (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))))
      map_add' := fun u v ↦ by
        have hψ : Continuous (fun θ : HypSphere m ↦ (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))) :=
          continuous_subtypeVal.comp ψ.continuous
        simp_rw [inner_add_right, add_smul]
        exact integral_add (integrable_inner_smul_sphere continuous_subtypeVal hψ u)
          (integrable_inner_smul_sphere continuous_subtypeVal hψ v)
      map_smul' := fun c u ↦ by simp_rw [inner_smul_right, mul_smul]; exact integral_smul c _ }

theorem baryCrossOp_apply {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    baryCrossOp ψ v = ∫ θ, ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ •
      (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) := by rfl

theorem inner_baryCrossOp {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, baryCrossOp ψ v⟫_ℝ =
      ∫ θ, ⟪u, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ *
        ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hψ : Continuous (fun θ : HypSphere m ↦ (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))) :=
    continuous_subtypeVal.comp ψ.continuous
  simpa [baryCrossOp_apply, inner_smul_right, mul_comm] using
    ((innerSL ℝ u).integral_comp_comm
      (integrable_inner_smul_sphere continuous_subtypeVal hψ v)).symm

/-- Strict positive definiteness of `I - K_ψ` for `1 ≤ m`. -/
theorem inner_sub_baryCovOp_pos {m : ℕ} (hm : 1 ≤ m) (ψ : HypSphere m ≃ₜ HypSphere m)
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
    0 < ⟪v, v - baryCovOp ψ v⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := uniformSphereMeasure E
  let _ : NullSingletonClass σ :=
    nullSingletonClass_uniformSphereMeasure (E := E) (by simp [E]; omega)
  have hinner : ⟪v, v - baryCovOp ψ v⟫_ℝ = ∫ θ, (‖v‖ ^ 2 - ⟪(ψ θ : E), v⟫_ℝ ^ 2) ∂σ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_baryCovOp]
    have hint : Integrable (fun θ : HypSphere m ↦ ⟪(ψ θ : E), v⟫_ℝ ^ 2) σ :=
      (((continuous_subtypeVal.comp ψ.continuous).inner continuous_const).pow
        2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const _) hint]
    simp only [integral_const, probReal_univ, one_smul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by dsimp only; rw [real_inner_comm v, sq])
  rw [hinner]
  let f : HypSphere m → ℝ := fun θ ↦ ‖v‖ ^ 2 - ⟪(ψ θ : E), v⟫_ℝ ^ 2
  have hf_nonneg : 0 ≤ f := fun θ ↦ by
    have hcs : |⟪(ψ θ : E), v⟫_ℝ| ≤ ‖v‖ := by
      simpa [hypSphere_norm] using abs_real_inner_le_norm (ψ θ : E) v
    exact sub_nonneg.mpr (by nlinarith [sq_abs ⟪(ψ θ : E), v⟫_ℝ, abs_nonneg ⟪(ψ θ : E), v⟫_ℝ])
  have hf_int : Integrable f σ :=
    (continuous_const.sub (((continuous_subtypeVal.comp ψ.continuous).inner
      continuous_const).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg hf_nonneg hf_int]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnv : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let u1 : HypSphere m := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr hnv⟩
  let u2 : HypSphere m := ⟨-(‖v‖⁻¹ • v), by rw [mem_sphere_zero_iff_norm, norm_neg, hnv]⟩
  have hsub : ({ψ.symm u1, ψ.symm u2} : Set (HypSphere m))ᶜ ⊆ Function.support f := by
    intro θ hθ
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hθ
    have hlt : ⟪(ψ θ : E), v⟫_ℝ ^ 2 < ‖v‖ ^ 2 := by
      by_contra hge
      have heq : ⟪(ψ θ : E), v⟫_ℝ ^ 2 = ‖v‖ ^ 2 :=
        le_antisymm (sub_nonneg.mp (hf_nonneg θ)) (not_lt.mp hge)
      set w : E := (ψ θ : E)
      have hw1 : ‖w‖ = 1 := hypSphere_norm (ψ θ)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
      · have h0 : ‖w - ‖v‖⁻¹ • v‖ ^ 2 = 0 := by
          have h1 := norm_sub_sq_real w (‖v‖⁻¹ • v)
          have hin : ⟪w, ‖v‖⁻¹ • v⟫_ℝ = 1 := by
            rw [inner_smul_right, hpos, inv_mul_cancel₀ hv_pos.ne']
          rw [hw1, hnv, hin] at h1; linarith
        have hψu : ψ θ = u1 := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
        exact hθ.1 (ψ.symm_apply_eq.mpr hψu.symm).symm
      · have h0 : ‖w + ‖v‖⁻¹ • v‖ ^ 2 = 0 := by
          have h1 := norm_add_sq_real w (‖v‖⁻¹ • v)
          have hin : ⟪w, ‖v‖⁻¹ • v⟫_ℝ = -1 := by
            rw [inner_smul_right, hneg, mul_neg, inv_mul_cancel₀ hv_pos.ne']
          rw [hw1, hnv, hin] at h1; linarith
        have hψu : ψ θ = u2 :=
          Subtype.ext (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
        exact hθ.2 (ψ.symm_apply_eq.mpr hψu.symm).symm
    exact ne_of_gt (sub_pos.mpr hlt)
  have hpair_zero : σ ({ψ.symm u1, ψ.symm u2} : Set (HypSphere m)) = 0 := by
    rw [show ({ψ.symm u1, ψ.symm u2} : Set (HypSphere m)) = {ψ.symm u1} ∪ {ψ.symm u2} from rfl]
    exact le_antisymm ((measure_union_le _ _).trans (by simp)) bot_le
  have hcompl : σ ({ψ.symm u1, ψ.symm u2} : Set (HypSphere m))ᶜ = 1 := by
    rw [measure_compl (by measurability) (measure_ne_top _ _), measure_univ, hpair_zero, tsub_zero]
  exact pos_iff_ne_zero.mpr fun h0 ↦ one_ne_zero (le_antisymm
    (calc (1 : ℝ≥0∞) = σ ({ψ.symm u1, ψ.symm u2} : Set (HypSphere m))ᶜ := hcompl.symm
      _ ≤ σ (Function.support f) := measure_mono hsub
      _ = 0 := h0) bot_le)

/-- `I - K_ψ` as a continuous linear equivalence on `ℝ^{m+1}` when `1 ≤ m`. -/
def baryHessEquiv {m : ℕ} (hm : 1 ≤ m) (ψ : HypSphere m ≃ₜ HypSphere m) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := by
  let T : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) - baryCovOp ψ).toLinearMap
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := inner_sub_baryCovOp_pos hm ψ hne
    rw [show v - baryCovOp ψ v = 0 from hv, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  exact (LinearEquiv.ofBijective T
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

@[simp]
theorem baryHessEquiv_apply {m : ℕ} (hm : 1 ≤ m) (ψ : HypSphere m ≃ₜ HypSphere m)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    baryHessEquiv hm ψ v = v - baryCovOp ψ v := by rfl

private def baryImplicitFun {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (q : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  ∫ θ, Real.exp (-((m : ℝ) * busemann (WithMetric.toWithMetric (hypMetric m) q.1) θ)) •
    buseGrad q.2 (ψ θ) ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))))

private theorem baryImplicitFun_eq_baryGrad {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    baryImplicitFun ψ (x, y) =
      baryGrad (Measure.map ψ (visualMeasure (WithMetric.toWithMetric (hypMetric m) x))) y := by
  have hcont : Continuous (fun θ : HypSphere m ↦ buseGrad y θ) :=
    continuous_buseGrad.comp (continuous_const.prodMk continuous_id)
  rw [baryGrad, integral_map ψ.continuous.measurable.aemeasurable hcont.aestronglyMeasurable,
    integral_visualMeasure, baryImplicitFun]

private def baryRawIntegrand (m : ℕ)
    (p : (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
      (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  ((hypTime p.1.1 - ⟪p.1.1, p.2.1⟫_ℝ) ^ m)⁻¹ •
    ((hypTime p.1.2 - ⟪p.1.2, p.2.2⟫_ℝ)⁻¹ • ((hypTime p.1.2)⁻¹ • p.1.2 - p.2.2))

private theorem baryRawIntegrand_eq {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (q : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) (θ : HypSphere m) :
    baryRawIntegrand m (q, ((θ : EuclideanSpace ℝ (Fin (m + 1))),
      (ψ θ : EuclideanSpace ℝ (Fin (m + 1))))) =
      Real.exp (-((m : ℝ) * busemann (WithMetric.toWithMetric (hypMetric m) q.1) θ)) •
        buseGrad q.2 (ψ θ) := by
  simp only [baryRawIntegrand, buseGrad]
  congr 1
  rw [Real.exp_neg, Real.exp_natCast_mul, exp_busemann]

private def baryRawDomain (m : ℕ) :
    Set ((EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
      (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) :=
  {p | 0 < hypTime p.1.1 - ⟪p.1.1, p.2.1⟫_ℝ ∧ 0 < hypTime p.1.2 - ⟪p.1.2, p.2.2⟫_ℝ}

private theorem baryRawIntegrand_contDiffOn (m : ℕ) :
    IsOpen (baryRawDomain m) ∧ ContDiffOn ℝ (2 : ℕ∞ω) (baryRawIntegrand m) (baryRawDomain m) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hht1 : ContDiff ℝ (∞ : ℕ∞ω) (fun p : (E × E) × (E × E) ↦ hypTime p.1.1) :=
    contDiff_hypTime.comp (contDiff_fst.comp contDiff_fst)
  have hht2 : ContDiff ℝ (∞ : ℕ∞ω) (fun p : (E × E) × (E × E) ↦ hypTime p.1.2) :=
    contDiff_hypTime.comp (contDiff_snd.comp contDiff_fst)
  have hd1 : ContDiff ℝ (∞ : ℕ∞ω)
      (fun p : (E × E) × (E × E) ↦ hypTime p.1.1 - ⟪p.1.1, p.2.1⟫_ℝ) :=
    hht1.sub ((contDiff_fst.comp contDiff_fst).inner ℝ (contDiff_fst.comp contDiff_snd))
  have hd2 : ContDiff ℝ (∞ : ℕ∞ω)
      (fun p : (E × E) × (E × E) ↦ hypTime p.1.2 - ⟪p.1.2, p.2.2⟫_ℝ) :=
    hht2.sub ((contDiff_snd.comp contDiff_fst).inner ℝ (contDiff_snd.comp contDiff_snd))
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  refine ⟨(isOpen_lt continuous_const hd1.continuous).inter
      (isOpen_lt continuous_const hd2.continuous), ?_⟩
  have h1 : ContDiffOn ℝ (2 : ℕ∞ω)
      (fun p : (E × E) × (E × E) ↦ ((hypTime p.1.1 - ⟪p.1.1, p.2.1⟫_ℝ) ^ m)⁻¹)
      (baryRawDomain m) :=
    ((hd1.pow m).contDiffOn.of_le h2le).inv fun p hp ↦ pow_ne_zero m hp.1.ne'
  have h2 : ContDiffOn ℝ (2 : ℕ∞ω)
      (fun p : (E × E) × (E × E) ↦ (hypTime p.1.2 - ⟪p.1.2, p.2.2⟫_ℝ)⁻¹) (baryRawDomain m) :=
    (hd2.contDiffOn.of_le h2le).inv fun p hp ↦ hp.2.ne'
  have h3 : ContDiffOn ℝ (2 : ℕ∞ω)
      (fun p : (E × E) × (E × E) ↦ (hypTime p.1.2)⁻¹ • p.1.2 - p.2.2) (baryRawDomain m) :=
    (((hht2.contDiffOn.of_le h2le).inv fun p _ ↦ (hypTime_pos p.1.2).ne').smul
      ((contDiff_snd.comp contDiff_fst : ContDiff ℝ (2 : ℕ∞ω) _).contDiffOn)).sub
      ((contDiff_snd.comp contDiff_snd : ContDiff ℝ (2 : ℕ∞ω) _).contDiffOn)
  exact h1.smul (h2.smul h3)

private theorem baryRaw_fderiv_zero {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) (θ : HypSphere m)
    (L : (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)))
    (hL : HasFDerivAt (fun q ↦ baryRawIntegrand m (q, ((θ : EuclideanSpace ℝ (Fin (m + 1))),
      (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))))) L (0, 0))
    (w : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    L w = -((m : ℝ) * ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w.1⟫_ℝ) •
      (ψ θ : EuclideanSpace ℝ (Fin (m + 1))) +
        (w.2 - ⟪(ψ θ : EuclideanSpace ℝ (Fin (m + 1))), w.2⟫_ℝ •
          (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have horg : WithMetric.toWithMetric (hypMetric m) (0 : E) = hypOrigin m :=
    WithMetric.ext (by simp [ofWithMetric_hypOrigin])
  have hexp : HasFDerivAt
      (fun x : E ↦ Real.exp (-((m : ℝ) * busemann (WithMetric.toWithMetric (hypMetric m) x) θ)))
      ((m : ℝ) • innerSL ℝ (θ : E)) 0 := by
    have hbus : HasFDerivAt (fun x : E ↦ busemann (WithMetric.toWithMetric (hypMetric m) x) θ)
        (-innerSL ℝ (θ : E)) 0 := by
      simpa [buseGrad_zero] using hasFDerivAt_busemann_coord (0 : E) θ
    have hlin : HasFDerivAt
        (fun x : E ↦ -((m : ℝ) * busemann (WithMetric.toWithMetric (hypMetric m) x) θ))
        ((m : ℝ) • innerSL ℝ (θ : E)) 0 :=
      (((hbus.const_mul (m : ℝ)).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by simp [smul_neg])
    simpa [horg, busemann_hypOrigin] using hlin.exp
  have hbg : HasFDerivAt (fun y : E ↦ buseGrad y (ψ θ))
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ (ψ θ : E)).smulRight (ψ θ : E)) 0 := by
    have hht0 : HasFDerivAt (hypTime (m := m)) (0 : E →L[ℝ] ℝ) (0 : E) := by
      simpa using hasFDerivAt_hypTime (0 : E)
    have hlin : HasFDerivAt (fun y : E ↦ ⟪y, (ψ θ : E)⟫_ℝ) (innerSL ℝ (ψ θ : E)) 0 :=
      ((innerSL ℝ (ψ θ : E)).hasFDerivAt (x := (0 : E))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ real_inner_comm _ _)
    have hsub : HasFDerivAt (fun y : E ↦ hypTime y - ⟪y, (ψ θ : E)⟫_ℝ)
        ((0 : E →L[ℝ] ℝ) - innerSL ℝ (ψ θ : E)) (0 : E) := hht0.sub hlin
    have hinv1 : HasFDerivAt (fun y : E ↦ (hypTime y - ⟪y, (ψ θ : E)⟫_ℝ)⁻¹)
        (innerSL ℝ (ψ θ : E)) 0 :=
      ((hasDerivAt_inv one_ne_zero).comp_hasFDerivAt_of_eq (0 : E) hsub (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hvec : HasFDerivAt (fun y : E ↦ (hypTime y)⁻¹ • y - (ψ θ : E))
        (ContinuousLinearMap.id ℝ E) 0 := by
      have hinv2 : HasFDerivAt (fun y : E ↦ (hypTime y)⁻¹) (0 : E →L[ℝ] ℝ) (0 : E) :=
        ((hasDerivAt_inv one_ne_zero).comp_hasFDerivAt_of_eq (0 : E) hht0 (by simp)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      exact ((hinv2.smul (hasFDerivAt_id (0 : E))).sub (hasFDerivAt_const (ψ θ : E) 0)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    exact (hinv1.smul hvec).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp [sub_eq_add_neg, smul_neg])
  have hpt_g := ((hexp.comp (0, 0) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt).smul
    (hbg.comp (0, 0) (ContinuousLinearMap.snd ℝ E E).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ baryRawIntegrand_eq ψ q θ)
  have happ := congrArg (fun M : (E × E) →L[ℝ] E ↦ M w) (hL.unique hpt_g)
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.id_apply, sub_apply, innerSL_apply_apply, horg, busemann_hypOrigin,
    mul_zero, neg_zero, Real.exp_zero, one_smul, buseGrad_zero, smul_neg, smul_eq_mul] at happ
  exact happ.trans (by rw [← neg_smul]; exact add_comm _ _)

private def baryRawSlice {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (q : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) (θ : HypSphere m) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  baryRawIntegrand m (q, ((θ : EuclideanSpace ℝ (Fin (m + 1))),
    (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))))

private def baryRawFDeriv {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (q : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) (θ : HypSphere m) :
    (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
  (fderiv ℝ (baryRawIntegrand m) (q, ((θ : EuclideanSpace ℝ (Fin (m + 1))),
    (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))))).comp (ContinuousLinearMap.inl ℝ _ _)

private theorem baryRawFDeriv_props {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) :
    Continuous (fun p : (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        HypSphere m ↦ baryRawFDeriv ψ p.1 p.2) ∧
      (∀ q (θ : HypSphere m), HasFDerivAt (fun z ↦ baryRawSlice ψ z θ) (baryRawFDeriv ψ q θ) q) ∧
      (∃ M : ℝ, ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) 1, ∀ θ : HypSphere m, ‖baryRawFDeriv ψ q θ‖ ≤ M) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨hΩ_open, hraw_smooth⟩ := baryRawIntegrand_contDiffOn m
  let embed : (E × E) × HypSphere m → (E × E) × (E × E) :=
    fun p ↦ (p.1, ((p.2 : E), (ψ p.2 : E)))
  have hembed_cont : Continuous embed :=
    continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).prodMk
      ((continuous_subtypeVal.comp ψ.continuous).comp continuous_snd))
  have hembed_mem : ∀ p : (E × E) × HypSphere m, embed p ∈ baryRawDomain m := fun p ↦
    ⟨hypTime_sub_inner_coord_pos p.1.1 p.2, hypTime_sub_inner_coord_pos p.1.2 (ψ p.2)⟩
  have hcont : Continuous (fun p : (E × E) × HypSphere m ↦ baryRawFDeriv ψ p.1 p.2) := by
    have h1 : Continuous (fun p : (E × E) × HypSphere m ↦
        fderiv ℝ (baryRawIntegrand m) (embed p)) :=
      (hraw_smooth.fderiv_of_isOpen hΩ_open
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn.comp_continuous hembed_cont hembed_mem
    let post : (((E × E) × (E × E)) →L[ℝ] E) →L[ℝ] ((E × E) →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ (E × E) ((E × E) × (E × E)) E).flip
        (ContinuousLinearMap.inl ℝ (E × E) (E × E))
    exact post.continuous.comp h1
  refine ⟨hcont, fun q θ ↦ ?_, ?_⟩
  · have hraw_d : HasFDerivAt (baryRawIntegrand m)
        (fderiv ℝ (baryRawIntegrand m) (embed (q, θ))) (embed (q, θ)) :=
      (hraw_smooth.differentiableOn (by norm_num)).differentiableAt
        (hΩ_open.mem_nhds (hembed_mem (q, θ))) |>.hasFDerivAt
    have hslice : HasFDerivAt (fun z : E × E ↦ embed (z, θ))
        (ContinuousLinearMap.inl ℝ (E × E) (E × E)) q := by
      simpa [embed, ContinuousLinearMap.inl] using
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const ((θ : E), (ψ θ : E)) q)
    exact hraw_d.comp q hslice
  · have hK_ne : (closedBall (0 : E × E) 1 ×ˢ (univ : Set (HypSphere m))).Nonempty :=
      ⟨((0, 0), ⟨EuclideanSpace.single 0 1, by simp⟩), mem_closedBall_self zero_le_one, mem_univ _⟩
    obtain ⟨pM, _, hpM⟩ := ((isCompact_closedBall (0 : E × E) 1).prod isCompact_univ).exists_isMaxOn
      hK_ne hcont.norm.continuousOn
    refine ⟨‖baryRawFDeriv ψ pM.1 pM.2‖, fun q hq θ ↦ ?_⟩
    exact hpM (a := (q, θ)) ⟨ball_subset_closedBall hq, mem_univ θ⟩

private theorem baryImplicitFun_hasFDerivAt_ball {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    {q : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))} (hq : q ∈ ball 0 1) :
    HasFDerivAt (baryImplicitFun ψ)
      (∫ θ, baryRawFDeriv ψ q θ ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))))) q := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨_, hraw_smooth⟩ := baryRawIntegrand_contDiffOn m
  obtain ⟨hg'_cont, hg_slice, M, hM_le⟩ := baryRawFDeriv_props ψ
  have hg_cont : ∀ q' : E × E, Continuous (baryRawSlice ψ q') := fun q' ↦
    hraw_smooth.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_subtypeVal.prodMk
        (continuous_subtypeVal.comp ψ.continuous)))
      fun θ ↦ ⟨hypTime_sub_inner_coord_pos q'.1 θ, hypTime_sub_inner_coord_pos q'.2 (ψ θ)⟩
  have hΦ_eq : baryImplicitFun ψ = fun q' ↦ ∫ θ, baryRawSlice ψ q' θ ∂(uniformSphereMeasure E) :=
    funext fun q' ↦ integral_congr_ae (Eventually.of_forall fun θ ↦
      (baryRawIntegrand_eq ψ q' θ).symm)
  rw [hΦ_eq]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hq)
    (Eventually.of_forall fun q' ↦ (hg_cont q').aestronglyMeasurable)
    ((hg_cont q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun θ q' hq' ↦ hM_le q' hq' θ)
    (integrable_const M) (Eventually.of_forall fun θ q' _ ↦ hg_slice q' θ)

private theorem baryImplicitFun_contDiffAt_zero {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) :
    ContDiffAt ℝ (1 : ℕ∞ω) (baryImplicitFun ψ) (0, 0) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨hg'_cont, _, M, hM_le⟩ := baryRawFDeriv_props ψ
  have hderiv_cont : ContinuousOn (fderiv ℝ (baryImplicitFun ψ)) (ball (0 : E × E) 1) :=
    (continuousOn_of_dominated (F := baryRawFDeriv ψ) (bound := fun _ ↦ M)
      (fun q _ ↦ (hg'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun q hq ↦ Eventually.of_forall fun θ ↦ hM_le q hq θ) (integrable_const M)
      (Eventually.of_forall fun θ ↦
        (hg'_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)).congr
      fun q hq ↦ (baryImplicitFun_hasFDerivAt_ball ψ hq).fderiv
  have hcd_on : ContDiffOn ℝ (1 : ℕ∞ω) (baryImplicitFun ψ) (ball (0 : E × E) 1) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun q hq ↦
        (baryImplicitFun_hasFDerivAt_ball ψ hq).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr hderiv_cont⟩
  exact hcd_on.contDiffAt (ball_mem_nhds (0, 0) zero_lt_one)

/-- Combined `C¹` regularity and exact derivative at `(0, 0)` of `baryImplicitFun ψ`. -/
private theorem baryImplicitFun_contDiffAt_and_fderiv {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) :
    ContDiffAt ℝ (1 : ℕ∞ω) (baryImplicitFun ψ) (0, 0) ∧
      HasFDerivAt (baryImplicitFun ψ)
        ((-((m : ℝ) • baryCrossOp ψ)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m + 1)))
              (EuclideanSpace ℝ (Fin (m + 1)))) +
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) - baryCovOp ψ).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m + 1)))
              (EuclideanSpace ℝ (Fin (m + 1)))))
        (0, 0) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := uniformSphereMeasure E
  obtain ⟨hg'_cont, hg_slice, _⟩ := baryRawFDeriv_props ψ
  have h0_mem : ((0 : E), (0 : E)) ∈ ball (0 : E × E) 1 := mem_ball_self zero_lt_one
  refine ⟨baryImplicitFun_contDiffAt_zero ψ,
    (baryImplicitFun_hasFDerivAt_ball ψ (q := ((0 : E), (0 : E))) h0_mem).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)⟩
  have hint_g' : Integrable (fun θ ↦ baryRawFDeriv ψ (0, 0) θ) σ :=
    (hg'_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heval : (∫ θ, baryRawFDeriv ψ (0, 0) θ ∂σ) w = ∫ θ, baryRawFDeriv ψ (0, 0) θ w ∂σ := by
    let ev : ((E × E) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E w
    simpa [ev] using (ev.integral_comp_comm hint_g').symm
  rw [heval]
  simp_rw [fun θ ↦ baryRaw_fderiv_zero ψ θ (baryRawFDeriv ψ (0, 0) θ) (hg_slice (0, 0) θ) w]
  have hint1 : Integrable (fun θ : HypSphere m ↦ -((m : ℝ) * ⟪(θ : E), w.1⟫_ℝ) • (ψ θ : E)) σ :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint3 : Integrable (fun θ : HypSphere m ↦ ⟪(ψ θ : E), w.2⟫_ℝ • (ψ θ : E)) σ :=
    integrable_inner_smul_sphere (continuous_subtypeVal.comp ψ.continuous)
      (continuous_subtypeVal.comp ψ.continuous) w.2
  have hint2 : Integrable (fun θ : HypSphere m ↦ w.2 - ⟪(ψ θ : E), w.2⟫_ℝ • (ψ θ : E)) σ :=
    (integrable_const w.2).sub hint3
  rw [integral_add hint1 hint2, integral_sub (integrable_const w.2) hint3]
  simp only [integral_const, probReal_univ, one_smul, neg_smul, integral_neg, mul_smul,
    integral_smul]
  simp [baryCrossOp_apply, baryCovOp_apply, σ, E]

/-- `C¹` regularity and exact BCG differential equation for `baryMap hm ψ` at `hypOrigin m`,
assuming `baryMap hm ψ (hypOrigin m) = hypOrigin m`. -/
theorem baryMap_origin_contDiffAt_and_fderiv {m : ℕ} (hm : 1 ≤ m)
    (ψ : HypSphere m ≃ₜ HypSphere m) (h0 : baryMap hm ψ (hypOrigin m) = hypOrigin m) :
    ContDiffAt ℝ (1 : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (baryMap hm ψ (WithMetric.toWithMetric (hypMetric m) x)).ofWithMetric) 0 ∧
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (baryMap hm ψ (WithMetric.toWithMetric (hypMetric m) x)).ofWithMetric)
        ((baryHessEquiv hm ψ).symm.toContinuousLinearMap.comp ((m : ℝ) • baryCrossOp ψ)) 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ψ : E × E → E × E := fun q ↦ (q.1, baryImplicitFun ψ q)
  obtain ⟨hΦ_cd, hΦ_deriv⟩ := baryImplicitFun_contDiffAt_and_fderiv ψ
  have hΨ_cd : ContDiffAt ℝ (1 : ℕ∞ω) Ψ (0, 0) := contDiffAt_fst.prodMk hΦ_cd
  let H : E ≃L[ℝ] E := baryHessEquiv hm ψ
  let L : E →L[ℝ] E := (m : ℝ) • baryCrossOp ψ
  let DΨ : (E × E) ≃L[ℝ] (E × E) :=
    { toFun := fun q ↦ (q.1, -L q.1 + H q.2)
      invFun := fun q ↦ (q.1, H.symm (q.2 + L q.1))
      map_add' := fun p q ↦ Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add, map_add]; abel)
      map_smul' := fun c p ↦ Prod.ext rfl (by simp [map_smul])
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
      continuous_toFun := continuous_fst.prodMk
        (((L.continuous.comp continuous_fst).neg).add (H.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (H.symm.continuous.comp (continuous_snd.add (L.continuous.comp continuous_fst))) }
  have hΨ_deriv : HasFDerivAt Ψ (DΨ : (E × E) →L[ℝ] (E × E)) (0, 0) := by
    refine (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt (x := (0, 0))).prodMk
      hΦ_deriv).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ Prod.ext (by simp [DΨ]) ?_
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      neg_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe]
    change -((m : ℝ) • baryCrossOp ψ dx) + (dy - baryCovOp ψ dy) =
      -((m : ℝ) • baryCrossOp ψ dx) + baryHessEquiv hm ψ dy
    rw [baryHessEquiv_apply]
  have hΨ_0 : Ψ (0, 0) = (0, 0) := by
    refine Prod.ext rfl ?_
    have horg : WithMetric.toWithMetric (hypMetric m) (0 : E) = hypOrigin m :=
      WithMetric.ext (by simp [ofWithMetric_hypOrigin])
    simp only [Ψ]
    rw [baryImplicitFun_eq_baryGrad, horg]
    let _ := nullSingletonClass_visualMeasure hm (hypOrigin m)
    let _ := isProbabilityMeasure_map_homeo (visualMeasure (hypOrigin m)) ψ
    let _ := Measure.nullSingletonClass_map_of_injective (μ := visualMeasure (hypOrigin m))
      ψ.continuous.measurable.aemeasurable ψ.injective
    simpa [ofWithMetric_hypOrigin] using (barycenter_eq_iff_baryGrad_eq_zero
      (Measure.map ψ (visualMeasure (hypOrigin m))) (hypOrigin m)).mp h0.symm
  let locInv : E × E → E × E := hΨ_cd.localInverse hΨ_deriv one_ne_zero
  have hlocInv_cd : ContDiffAt ℝ (1 : ℕ∞ω) locInv (0, 0) := by
    have h := hΨ_cd.to_localInverse hΨ_deriv one_ne_zero; rwa [hΨ_0] at h
  have hlocInv_strict : HasStrictFDerivAt locInv (DΨ.symm : (E × E) →L[ℝ] (E × E)) (0, 0) := by
    have h := (hΨ_cd.hasStrictFDerivAt hΨ_deriv one_ne_zero).to_localInverse; rwa [hΨ_0] at h
  have hright : ∀ᶠ p in 𝓝 ((0 : E), (0 : E)), Ψ (locInv p) = p := by
    have h := (hΨ_cd.hasStrictFDerivAt hΨ_deriv one_ne_zero).eventually_right_inverse
    rwa [hΨ_0] at h
  have hslice_ev : ∀ᶠ x in 𝓝 (0 : E),
      (baryMap hm ψ (WithMetric.toWithMetric (hypMetric m) x)).ofWithMetric =
        (locInv (x, 0)).2 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hright] with x hx
    have h1 : (locInv (x, 0)).1 = x := congrArg Prod.fst hx
    have h2 : baryImplicitFun ψ (locInv (x, 0)) = 0 := congrArg Prod.snd hx
    have hpair : locInv (x, 0) = (x, (locInv (x, 0)).2) := Prod.ext h1 rfl
    rw [hpair, baryImplicitFun_eq_baryGrad] at h2
    let xH : HypSpace m := WithMetric.toWithMetric (hypMetric m) x
    let _ := nullSingletonClass_visualMeasure hm xH
    let _ := isProbabilityMeasure_map_homeo (visualMeasure xH) ψ
    let _ := Measure.nullSingletonClass_map_of_injective (μ := visualMeasure xH)
      ψ.continuous.measurable.aemeasurable ψ.injective
    have heq := (barycenter_eq_iff_baryGrad_eq_zero (Measure.map ψ (visualMeasure xH))
      (WithMetric.toWithMetric (hypMetric m) (locInv (x, 0)).2)).mpr (by simpa using h2)
    simpa [baryMap, xH] using congrArg WithMetric.ofWithMetric heq.symm
  have hpair_cd : ContDiffAt ℝ (1 : ℕ∞ω) (fun x : E ↦ (x, (0 : E))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hinj_cd : ContDiffAt ℝ (1 : ℕ∞ω) (fun x : E ↦ (locInv (x, 0)).2) 0 :=
    contDiffAt_snd.comp (0 : E)
      (ContDiffAt.comp (g := locInv) (f := fun x : E ↦ (x, (0 : E))) (0 : E) hlocInv_cd hpair_cd)
  have hinj_deriv : HasFDerivAt (fun x : E ↦ (locInv (x, 0)).2)
      (H.symm.toContinuousLinearMap.comp L) 0 := by
    have hpair_d : HasFDerivAt (fun x : E ↦ (x, (0 : E)))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) (0 : E) :=
      (hasFDerivAt_id (0 : E)).prodMk (hasFDerivAt_const (0 : E) (0 : E))
    have hcomp := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp (0 : E)
      (HasFDerivAt.comp (g := locInv) (f := fun x : E ↦ (x, (0 : E))) (0 : E)
        hlocInv_strict.hasFDerivAt hpair_d)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change H.symm ((0 : E) + L v) = H.symm (L v)
    rw [zero_add]
  exact ⟨hinj_cd.congr_of_eventuallyEq hslice_ev, hinj_deriv.congr_of_eventuallyEq hslice_ev⟩

private theorem contDiff_lorentzCoord {m : ℕ} (A : LorentzGroup m) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (A • WithMetric.toWithMetric (hypMetric m) x).ofWithMetric) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (A • WithMetric.toWithMetric (hypMetric m) x).ofWithMetric) =
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))).comp
        A.toContinuousLinearEquiv.toContinuousLinearMap ∘ (fun x ↦ (hypTime x, x)) :=
    funext fun x ↦ by
      rw [ofWithMetric_smul]
      have hL : hypLift x = (hypTime x, x) := Prod.ext (hypLift_fst x) (hypLift_snd x)
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe, LorentzGroup.coe_toContinuousLinearEquiv, hL]
  rw [heq]
  exact ((ContinuousLinearMap.snd ℝ ℝ _).comp
    A.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (contDiff_hypTime.prodMk contDiff_id)

/-- Global `C¹` regularity of the BCG natural map `baryMap hm φ : HypSpace m → HypSpace m`. -/
theorem contMDiff_baryMap {m : ℕ} (hm : 1 ≤ m) (φ : HypSphere m ≃ₜ HypSphere m) :
    ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) (1 : ℕ∞ω) (baryMap hm φ) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Fφ : E → E := fun x ↦ (baryMap hm φ (WithMetric.toWithMetric (hypMetric m) x)).ofWithMetric
  have h1le : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have hFφ_cd : ContDiff ℝ (1 : ℕ∞ω) Fφ := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    obtain ⟨A, hA⟩ := exists_smul_hypOrigin_eq (WithMetric.toWithMetric (hypMetric m) x₀)
    obtain ⟨B, hB⟩ :=
      exists_smul_hypOrigin_eq (baryMap hm φ (WithMetric.toWithMetric (hypMetric m) x₀))
    let ψ : HypSphere m ≃ₜ HypSphere m :=
      (lorentzSphereHomeo A).trans (φ.trans (lorentzSphereHomeo B⁻¹))
    obtain ⟨hconj, hψ0⟩ :=
      baryMap_conjugate_origin hm φ (WithMetric.toWithMetric (hypMetric m) x₀) A B hA hB
    let fB : E → E := fun z ↦ (B • WithMetric.toWithMetric (hypMetric m) z).ofWithMetric
    let Fψ : E → E := fun z ↦ (baryMap hm ψ (WithMetric.toWithMetric (hypMetric m) z)).ofWithMetric
    let fA : E → E := fun z ↦ (A⁻¹ • WithMetric.toWithMetric (hypMetric m) z).ofWithMetric
    have hFψ_cd : ContDiffAt ℝ (1 : ℕ∞ω) Fψ 0 :=
      (baryMap_origin_contDiffAt_and_fderiv hm ψ hψ0).1
    have hFφ_eq : Fφ = fB ∘ (Fψ ∘ fA) := funext fun z ↦ by
      simp only [Fφ, fB, Fψ, fA, Function.comp_apply, WithMetric.toWithMetric_ofWithMetric]
      exact congrArg WithMetric.ofWithMetric (hconj (WithMetric.toWithMetric (hypMetric m) z))
    have hAx₀ : fA x₀ = 0 := by
      simp only [fA]; rw [← hA, inv_smul_smul, ofWithMetric_hypOrigin]
    have hFψ0 : Fψ 0 = 0 := by
      simp only [Fψ]
      have horg : WithMetric.toWithMetric (hypMetric m) (0 : E) = hypOrigin m :=
        WithMetric.ext (by simp [ofWithMetric_hypOrigin])
      rw [horg, hψ0, ofWithMetric_hypOrigin]
    rw [hFφ_eq]
    have hB_cd : ContDiffAt ℝ (1 : ℕ∞ω) fB (Fψ 0) := by
      rw [hFψ0]; exact ((contDiff_lorentzCoord B).of_le h1le).contDiffAt
    have hA_cd : ContDiffAt ℝ (1 : ℕ∞ω) fA x₀ :=
      ((contDiff_lorentzCoord A⁻¹).of_le h1le).contDiffAt
    have hcomp1 : ContDiffAt ℝ (1 : ℕ∞ω) (fB ∘ Fψ) (fA x₀) := by
      rw [hAx₀]; exact hB_cd.comp 0 hFψ_cd
    exact hcomp1.comp x₀ hA_cd
  have hcomp : baryMap hm φ =
      WithMetric.toWithMetric (hypMetric m) ∘ Fφ ∘ WithMetric.ofWithMetric :=
    funext fun x ↦ (WithMetric.toWithMetric_ofWithMetric (hypMetric m) _).symm
  rw [hcomp]
  have hto : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) (1 : ℕ∞ω)
      (WithMetric.toWithMetric (hypMetric m)) :=
    WithMetric.contMDiff_toWithMetric (I := 𝓡 (m + 1)) (g := hypMetric m)
  have hof : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) (1 : ℕ∞ω)
      (WithMetric.ofWithMetric (g := hypMetric m)) :=
    WithMetric.contMDiff_ofWithMetric (I := 𝓡 (m + 1)) (g := hypMetric m)
  exact (hto.comp hFφ_cd.contMDiff).comp hof

/-- Exact BCG differential structure at every point `x₀ : HypSpace m`: there exist a boundary
homeomorphism `ψ : HypSphere m ≃ₜ HypSphere m`, Riemannian linear isometries `e₁` and `e₂`
identifying `TangentSpace (𝓡 (m + 1)) x₀` and `TangentSpace (𝓡 (m + 1)) (baryMap hm φ x₀)` with
Euclidean `ℝ^{m+1}`, and a linear map `D : ℝ^{m+1} →L[ℝ] ℝ^{m+1}` conjugating
`mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (baryMap hm φ) x₀` and satisfying the BCG equation
`(id - baryCovOp ψ) (D v) = m • baryCrossOp ψ v`. -/
theorem exists_bcg_differential {m : ℕ} (hm : 1 ≤ m) (φ : HypSphere m ≃ₜ HypSphere m)
    (x₀ : HypSpace m) :
    ∃ (ψ : HypSphere m ≃ₜ HypSphere m)
      (e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x₀)
      (e₂ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (baryMap hm φ x₀))
      (D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))),
      (∀ v : EuclideanSpace ℝ (Fin (m + 1)),
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (baryMap hm φ) x₀ (e₁ v) = e₂ (D v)) ∧
      (∀ v : EuclideanSpace ℝ (Fin (m + 1)),
        D v - baryCovOp ψ (D v) = (m : ℝ) • baryCrossOp ψ v) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨A, hA⟩ := exists_smul_hypOrigin_eq x₀
  obtain ⟨B, hB⟩ := exists_smul_hypOrigin_eq (baryMap hm φ x₀)
  let ψ : HypSphere m ≃ₜ HypSphere m :=
    (lorentzSphereHomeo A).trans (φ.trans (lorentzSphereHomeo B⁻¹))
  obtain ⟨hconj, hψ0⟩ := baryMap_conjugate_origin hm φ x₀ A B hA hB
  let D : E →L[ℝ] E :=
    (baryHessEquiv hm ψ).symm.toContinuousLinearMap.comp ((m : ℝ) • baryCrossOp ψ)
  have hFψ_deriv : HasFDerivAt
      (fun z : E ↦ (baryMap hm ψ (WithMetric.toWithMetric (hypMetric m) z)).ofWithMetric) D 0 :=
    (baryMap_origin_contDiffAt_and_fderiv hm ψ hψ0).2
  let e0 : E ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (hypOrigin m) :=
    LinearIsometryEquiv.ofBounds
      (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm.toLinearEquiv
      (fun v ↦ by
        change ‖(tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm v‖ ≤ ‖v‖
        rw [hypSpace_norm_hypOrigin]; simp)
      (fun v ↦ by
        change ‖tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v‖ ≤ ‖v‖
        rw [hypSpace_norm_hypOrigin])
  let castIso : ∀ {p q : HypSpace m}, p = q →
      TangentSpace (𝓡 (m + 1)) p ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) q := fun h ↦ by
    subst h; exact LinearIsometryEquiv.refl ℝ _
  let mkIso : ∀ G : LorentzGroup m,
      E ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (G.toIsom (hypOrigin m)) := fun G ↦ by
    let dG : TangentSpace (𝓡 (m + 1)) (hypOrigin m) →ₗ[ℝ]
        TangentSpace (𝓡 (m + 1)) (G.toIsom (hypOrigin m)) :=
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) G.toIsom (hypOrigin m)).toLinearMap
    have hnorm : ∀ v : TangentSpace (𝓡 (m + 1)) (hypOrigin m), ‖dG v‖ = ‖v‖ := fun v ↦ by
      have hsq := G.toIsom.inner_mfderiv' (hypOrigin m) v v
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
      have h1 := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1
    have hinj : Function.Injective dG := fun u v huv ↦ by
      have hn := hnorm (u - v)
      rw [map_sub, huv, sub_self, norm_zero] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
    have hsurj : Function.Surjective dG :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    let eqG := LinearEquiv.ofBijective dG ⟨hinj, hsurj⟩
    exact e0.trans (LinearIsometryEquiv.ofBounds eqG (fun v ↦ (hnorm v).le) fun w ↦ by
      obtain ⟨v, rfl⟩ := hsurj w
      have h1 : ‖eqG.symm (eqG v)‖ = ‖v‖ := by rw [eqG.symm_apply_apply]
      exact h1.trans_le (hnorm v).ge)
  have hA' : A.toIsom (hypOrigin m) = x₀ := by simpa [LorentzGroup.toIsom_apply] using hA
  have hB' : B.toIsom (hypOrigin m) = baryMap hm φ x₀ := by
    simpa [LorentzGroup.toIsom_apply] using hB
  refine ⟨ψ, (mkIso A).trans (castIso hA'), (mkIso B).trans (castIso hB'), D, ?_, fun v ↦ ?_⟩
  · intro v
    have hφ_eq : baryMap hm φ ∘ A.toIsom = B.toIsom ∘ baryMap hm ψ := funext fun y ↦ by
      simp only [Function.comp_apply, LorentzGroup.toIsom_apply]
      rw [hconj (A • y), inv_smul_smul]
    have hmd_φ := (contMDiff_baryMap hm φ).mdifferentiable one_ne_zero (A.toIsom (hypOrigin m))
    have hmd_ψ := (contMDiff_baryMap hm ψ).mdifferentiable one_ne_zero (hypOrigin m)
    have hmd_A : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) A.toIsom (hypOrigin m) :=
      A.toIsom.contMDiff_toFun.mdifferentiable (by simp) (hypOrigin m)
    have hmd_B : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) B.toIsom
        (baryMap hm ψ (hypOrigin m)) :=
      B.toIsom.contMDiff_toFun.mdifferentiable (by simp) (baryMap hm ψ (hypOrigin m))
    have hmf_ψ : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (baryMap hm ψ) (hypOrigin m) (e0 v) =
        e0 (D v) := by
      let Fψ : E → E :=
        fun z ↦ (baryMap hm ψ (WithMetric.toWithMetric (hypMetric m) z)).ofWithMetric
      have hFψ_d : HasFDerivAt Fψ D (hypOrigin m).ofWithMetric := by
        simpa [Fψ, ofWithMetric_hypOrigin] using hFψ_deriv
      have hcomp : baryMap hm ψ = WithMetric.toWithMetric (hypMetric m) ∘ Fψ ∘
          WithMetric.ofWithMetric :=
        funext fun z ↦ (WithMetric.toWithMetric_ofWithMetric (hypMetric m) _).symm
      rw [hcomp, mfderiv_comp_apply (hypOrigin m)
          (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
          (hFψ_d.differentiableAt.mdifferentiableAt.comp (hypOrigin m)
            (WithMetric.hasMFDerivAt_ofWithMetric (hypOrigin m)).mdifferentiableAt),
        mfderiv_comp_apply (hypOrigin m) hFψ_d.differentiableAt.mdifferentiableAt
          (WithMetric.hasMFDerivAt_ofWithMetric (hypOrigin m)).mdifferentiableAt,
        WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
        mfderiv_eq_fderiv, hFψ_d.fderiv]
      rfl
    have hchain_gen : ∀ {f : HypSpace m → HypSpace m} (_hf : f = B.toIsom ∘ baryMap hm ψ)
        (hp : B.toIsom (hypOrigin m) = f (hypOrigin m)),
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f (hypOrigin m) (e0 v) =
          castIso hp (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B.toIsom (hypOrigin m) (e0 (D v))) := by
      rintro f rfl hp
      rw [mfderiv_comp_apply (hypOrigin m) hmd_B hmd_ψ, hmf_ψ]
      have hstep : ∀ (q : HypSpace m) (_ : q = hypOrigin m)
          (hp' : B.toIsom (hypOrigin m) = B.toIsom q),
          mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B.toIsom q (e0 (D v)) =
            castIso hp' (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B.toIsom (hypOrigin m) (e0 (D v))) := by
        rintro _ rfl hp'; rfl
      exact hstep _ hψ0 hp
    subst hA'
    change mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (baryMap hm φ) (A.toIsom (hypOrigin m))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) A.toIsom (hypOrigin m) (e0 v)) = _
    rw [← mfderiv_comp_apply (hypOrigin m) hmd_φ hmd_A]
    exact hchain_gen hφ_eq hB'
  · have h := (baryHessEquiv hm ψ).apply_symm_apply ((m : ℝ) • baryCrossOp ψ v)
    rwa [baryHessEquiv_apply] at h
end TauCeti.Mostow
end
