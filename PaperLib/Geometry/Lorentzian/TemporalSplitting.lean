/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.WickMetric

import PaperLib.Geometry.Lorentzian.ProductSpacetime
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.RegularValue.Level.CylindricalGraph
import TauCeti.Geometry.Manifold.RegularValue.Level.Graph
import TauCeti.Geometry.Manifold.RegularValue.Level.Open
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Orthogonal Flow of Cauchy Temporal Functions and Smooth Spacetime Splitting

Given a smooth Cauchy temporal function `T : Y → ℝ` on a connected Hausdorff second-countable
smooth `(n + 1)`-dimensional Lorentzian manifold `(Y, g, τ)`, this module proves that the
lapse-normalized past-gradient vector field `V(y) = -temporalLapse(g, T, y) • lorentzGrad(g, T, y)`
is complete, translates `T` at unit speed (`T(Φ_t(y)) = T(y) + t`), and induces a global smooth
spacetime splitting `h : M × ℝ ≃ₘ^∞ Y` over the smooth `n`-dimensional zero-level Cauchy
hypersurface `M = T⁻¹({0})`.

## Main declarations

* `Lorentzian.IsSmoothCauchyTemporalFunction`, `Lorentzian.isSmoothCauchyTemporalFunction_def`,
  `Lorentzian.isSmoothCauchyTemporalFunction_iff`: smooth temporal functions diverging to `±∞`
  along every inextendible piecewise-smooth future-pointing causal curve.
* `Lorentzian.IsSmoothCauchyTemporalFunction.lt_of_isFutureCausalCurveOn`,
  `Lorentzian.IsSmoothCauchyTemporalFunction.isCauchySurface_preimage`: strict causal monotonicity
  and Cauchy-surface property of every level set `T ⁻¹' {t}`.
* `Lorentzian.hasSmoothSpacetimeSplitting_of_isSmoothCauchyTemporalFunction`: orthogonal global
  flow splitting `M × ℝ ≃ₘ^∞ Y` from any smooth Cauchy temporal function.
* `Lorentzian.minkowski_snd_isSmoothCauchyTemporalFunction`: non-vacuity witness on `2`-dimensional
  Minkowski space.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

namespace Lorentzian

universe u

section GeneralModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A smooth scalar function `T : X → ℝ` on a time-oriented Lorentzian manifold `(X, g, τ)` is a
**smooth Cauchy temporal function** if `T` is a smooth temporal function (`-∇_g T` is everywhere
future-pointing timelike) and `T ∘ γ` diverges to `±∞` at `±∞` along every inextendible
piecewise-smooth future-pointing causal curve `γ`. -/
def IsSmoothCauchyTemporalFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (T : X → ℝ) : Prop :=
  IsTemporalFunction τ T ∧
    ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      Tendsto (T ∘ γ) atTop atTop ∧ Tendsto (T ∘ γ) atBot atBot

/-- Unfolding lemma for `Lorentzian.IsSmoothCauchyTemporalFunction`. -/
theorem isSmoothCauchyTemporalFunction_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (T : X → ℝ) :
    IsSmoothCauchyTemporalFunction τ T ↔
      IsTemporalFunction τ T ∧
        ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
          Tendsto (T ∘ γ) atTop atTop ∧ Tendsto (T ∘ γ) atBot atBot :=
  Iff.rfl

@[simp, grind =]
theorem isSmoothCauchyTemporalFunction_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (T : X → ℝ) :
    IsSmoothCauchyTemporalFunction τ T ↔
      IsTemporalFunction τ T ∧
        ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
          Tendsto (T ∘ γ) atTop atTop ∧ Tendsto (T ∘ γ) atBot atBot :=
  Iff.rfl

/-- Along any piecewise-smooth future-pointing causal curve `γ` on `[a, b]`, a smooth Cauchy
temporal function strictly increases (`T (γ a) < T (γ b)`). -/
theorem IsSmoothCauchyTemporalFunction.lt_of_isFutureCausalCurveOn {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {T : X → ℝ} (hT : IsSmoothCauchyTemporalFunction τ T)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsFutureCausalCurveOn τ γ a b) :
    T (γ a) < T (γ b) := by
  refine hγ.induction_on (P := fun u v ↦ T (γ u) < T (γ v)) ?_
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  intro u v huv hsm hvel
  have hcomp_sm : ContDiffOn ℝ ∞ (T ∘ γ) (Icc u v) :=
    contMDiffOn_iff_contDiffOn.mp (hT.1.contMDiff.comp_contMDiffOn hsm)
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc u v) hcomp_sm.continuousOn fun s hs ↦ by
    rw [interior_Icc] at hs
    have hmem : Icc u v ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s := hsm.contMDiffAt hmem
    have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := hγ_at.mdifferentiableAt (by simp)
    have hvel_eq : curveVelocity I γ s = curveVelocityWithin I γ (Icc u v) s :=
      (curveVelocityWithin_of_mem_nhds hmem).symm
    have hhas_γ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ s)) := by
      have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ s) = mfderiv 𝓘(ℝ, ℝ) I γ s :=
        ContinuousLinearMap.ext_ring <| by
          change (1 : ℝ) • curveVelocity I γ s = mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
          rw [one_smul, curveVelocity_apply]
      rw [heq]
      exact hmd_γ.hasMFDerivAt
    have hd : HasDerivAt (T ∘ γ) (mvfderiv I T (γ s) (curveVelocity I γ s)) s :=
      TauCeti.Manifold.hasDerivAt_comp_curve (hT.1.contMDiff.mdifferentiable (by simp) (γ s))
        hhas_γ
    rw [hd.deriv, hvel_eq]
    exact hT.1.mvfderiv_pos_of_isFutureCausalVector hg (hvel s (Ioo_subset_Icc_self hs))
  exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv

/-- Every level set `T ⁻¹' {t}` of a smooth Cauchy temporal function is a Cauchy surface. -/
theorem IsSmoothCauchyTemporalFunction.isCauchySurface_preimage {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {T : X → ℝ} (hT : IsSmoothCauchyTemporalFunction τ T) (t : ℝ) :
    IsCauchySurface τ (T ⁻¹' {t}) := by
  rw [isCauchySurface_iff]
  intro γ hγ
  have hstrict : StrictMono (T ∘ γ) := fun a b hab ↦
    hT.lt_of_isFutureCausalCurveOn hg (((isInextendibleFutureCausalCurve_iff τ γ).mp hγ).1 a b hab)
  have hcont : Continuous (T ∘ γ) := hT.1.contMDiff.continuous.comp <|
    continuous_iff_continuousAt.mpr fun s ↦
      ((((isInextendibleFutureCausalCurve_iff τ γ).mp hγ).1 (s - 1) (s + 1)
        (by linarith)).continuousOn).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨htop, hbot⟩ := hT.2 γ hγ
  obtain ⟨a, ha⟩ := tendsto_atBot_atBot.mp hbot t
  obtain ⟨b, hb⟩ := tendsto_atTop_atTop.mp htop t
  have hab : a ≤ b := not_lt.mp fun hgt ↦ by linarith [hstrict hgt, ha a le_rfl, hb b le_rfl]
  obtain ⟨s₀, -, hs₀⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha a le_rfl, hb b le_rfl⟩
  exact ⟨s₀, hs₀, fun s hs ↦ hstrict.injective ((mem_singleton_iff.mp hs).trans hs₀.symm)⟩

end GeneralModel

/-! ### Orthogonal Flow and Global Spacetime Splitting -/

section OrthogonalFlowSplitting

private def normalizedTemporalField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (T : X → ℝ) (y : X) :
    TangentSpace I y :=
  temporalLapse g T y • (-lorentzGrad g T y)

private theorem contMDiff_normalizedTemporalField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {T : X → ℝ}
    (hT : IsTemporalFunction τ T) :
    ContMDiff I I.tangent ∞ (fun y : X ↦ TotalSpace.mk' E y (normalizedTemporalField g T y)) := by
  have hneg : ContMDiff I I.tangent ∞ (fun y : X ↦ TotalSpace.mk' E y (-lorentzGrad g T y)) :=
    ((contMDiff_const (c := (-1 : ℝ))).smul_section (contMDiff_lorentzGrad g hT.contMDiff)).congr
      fun y ↦ TotalSpace.ext rfl (heq_of_eq (neg_one_smul ℝ (lorentzGrad g T y)).symm)
  exact (contMDiff_temporalLapse hT).smul_section hneg

private theorem isFutureTimelikeVector_normalizedTemporalField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {T : X → ℝ}
    (hT : IsTemporalFunction τ T) (y : X) :
    IsFutureTimelikeVector τ y (normalizedTemporalField g T y) :=
  (((isTemporalFunction_iff τ T).mp hT).2 y).smul (temporalLapse_pos hT y)

private theorem mvfderiv_normalizedTemporalField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {T : X → ℝ}
    (hT : IsTemporalFunction τ T) (y : X) :
    mvfderiv I T y (normalizedTemporalField g T y) = 1 := by
  have hne : g y (lorentzGrad g T y) (lorentzGrad g T y) ≠ 0 := (hT.grad_timelike y).ne
  rw [← apply_lorentzGrad_apply g T y, normalizedTemporalField, map_smul, map_neg, smul_eq_mul,
    temporalLapse_def]
  field_simp [hne]

/-- Auxiliary `g_R`-unit rescaling of `normalizedTemporalField` used to establish completeness. -/
private def riemannianUnitTemporalField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun y : X ↦ TangentSpace I y))
    (T : X → ℝ) (y : X) : TangentSpace I y :=
  (Real.sqrt (g_R.inner y (normalizedTemporalField g T y)
    (normalizedTemporalField g T y)))⁻¹ • normalizedTemporalField g T y

private theorem contMDiff_riemannianUnitTemporalField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun y : X ↦ TangentSpace I y))
    {T : X → ℝ} (hT : IsTemporalFunction τ T) :
    ContMDiff I I.tangent ∞
      (fun y : X ↦ TotalSpace.mk' E y (riemannianUnitTemporalField g g_R T y)) := by
  have hV := contMDiff_normalizedTemporalField hT
  have hsq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : X ↦
      g_R.inner y (normalizedTemporalField g T y) (normalizedTemporalField g T y)) := by
    have hpair := g_R.contMDiff.clm_bundle_apply₂ hV hV
    exact fun y ↦ (contMDiffAt_totalSpace_iff.mp (hpair y)).2
  have hpos : ∀ y : X,
      0 < g_R.inner y (normalizedTemporalField g T y) (normalizedTemporalField g T y) := fun y ↦
    g_R.pos y _ (isFutureTimelikeVector_normalizedTemporalField hT y).isFutureCausalVector.ne_zero
  have hnorm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : X ↦
      Real.sqrt (g_R.inner y (normalizedTemporalField g T y) (normalizedTemporalField g T y))) :=
    fun y ↦ (Real.contDiffAt_sqrt (hpos y).ne').contMDiffAt.comp y (hsq y)
  exact (hnorm.inv₀ fun y ↦ (Real.sqrt_pos.mpr (hpos y)).ne').smul_section hV

private theorem riemannianUnitTemporalField_inner_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun y : X ↦ TangentSpace I y))
    {T : X → ℝ} (hT : IsTemporalFunction τ T) (y : X) :
    g_R.inner y (riemannianUnitTemporalField g g_R T y)
      (riemannianUnitTemporalField g g_R T y) = 1 := by
  set V := normalizedTemporalField g T y
  have hpos : 0 < g_R.inner y V V :=
    g_R.pos y V (isFutureTimelikeVector_normalizedTemporalField hT y).isFutureCausalVector.ne_zero
  simp only [riemannianUnitTemporalField, map_smul, smul_apply, smul_eq_mul]
  change (Real.sqrt (g_R.inner y V V))⁻¹ * ((Real.sqrt (g_R.inner y V V))⁻¹ * g_R.inner y V V) = 1
  calc (Real.sqrt (g_R.inner y V V))⁻¹ * ((Real.sqrt (g_R.inner y V V))⁻¹ * g_R.inner y V V)
      = ((Real.sqrt (g_R.inner y V V)) ^ 2)⁻¹ * g_R.inner y V V := by ring
    _ = (g_R.inner y V V)⁻¹ * g_R.inner y V V := by rw [Real.sq_sqrt hpos.le]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private theorem isCompleteVectorField_normalizedTemporalField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {T : X → ℝ} (hT : IsSmoothCauchyTemporalFunction τ T) :
    TauCeti.IsCompleteVectorField (normalizedTemporalField g T) := by
  obtain ⟨g_R, hprop, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have _ : ProperSpace (WithMetric g_R) := hprop
  have _ : CompleteSpace (WithMetric g_R) := hcomp
  let V := normalizedTemporalField g T
  let W := riemannianUnitTemporalField g g_R T
  let sV : X → ℝ := fun y ↦ Real.sqrt (g_R.inner y (V y) (V y))
  have hsV_pos : ∀ y : X, 0 < sV y := fun y ↦ Real.sqrt_pos.mpr (g_R.pos y _
    (isFutureTimelikeVector_normalizedTemporalField hT.1 y).isFutureCausalVector.ne_zero)
  have hsV_cont : Continuous sV := by
    have hV := contMDiff_normalizedTemporalField hT.1
    have hsq_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : X ↦ g_R.inner y (V y) (V y)) := fun y ↦
      (contMDiffAt_totalSpace_iff.mp ((g_R.contMDiff.clm_bundle_apply₂ hV hV) y)).2
    exact Real.continuous_sqrt.comp hsq_sm.continuous
  have hW_sm : ContMDiff I I.tangent ∞ (fun y : X ↦ TotalSpace.mk' E y (W y)) :=
    contMDiff_riemannianUnitTemporalField g_R hT.1
  have hW₁ : ContMDiff I I.tangent 1 (fun y : X ↦ TotalSpace.mk' E y (W y)) :=
    hW_sm.of_le (by simp)
  refine TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun q ↦ ?_
  let J := maximalIntegralCurveInterval W q
  let σ := maximalIntegralCurve W q
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hW₁.contMDiffAt
  have hσ_int : IsMIntegralCurveOn σ W J := isMIntegralCurveOn_maximalIntegralCurve hW₁
  have hσ_smJ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ σ J := by
    rw [contMDiffOn_infty]
    intro m
    let _ : IsManifold I (m + 1 : ℕ) X := IsManifold.of_le (n := ∞) (by simp)
    exact (contMDiffOn_succ_of_isMIntegralCurveOn m hσ_int
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      fun _ _ ↦ (hW_sm.of_le (by simp)).contMDiffAt).of_le (by exact_mod_cast Nat.le_succ m)
  have hnorm_W : ∀ {t : ℝ}, t ∈ J →
      ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ σ) t‖ = 1 := fun {t} ht ↦ by
    have hhas_σ : HasMFDerivAt 𝓘(ℝ, ℝ) I σ t ((1 : ℝ →L[ℝ] ℝ).smulRight (W (σ t))) :=
      (hσ_int t ht).hasMFDerivAt (isOpen_maximalIntegralCurveInterval.mem_nhds ht)
    have hhas_w := (WithMetric.hasMFDerivAt_toWithMetric (σ t) (g := g_R)).comp t hhas_σ
    have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ σ) t = W (σ t) := by
      rw [← curveVelocityWithin_univ]
      refine curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_ uniqueDiffWithinAt_univ
      exact hhas_w.hasMFDerivWithinAt.congr_mfderiv <| ContinuousLinearMap.ext fun z ↦ rfl
    have hsq : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ σ) t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_apply]
      change g_R.inner (σ t) (curveVelocity I (WithMetric.toWithMetric g_R ∘ σ) t)
        (curveVelocity I (WithMetric.toWithMetric g_R ∘ σ) t) = 1
      rw [hvel_w]
      exact riemannianUnitTemporalField_inner_self g_R hT.1 (σ t)
    nlinarith [norm_nonneg (curveVelocity I (WithMetric.toWithMetric g_R ∘ σ) t)]
  have hlip_J : ∀ {s : Set ℝ}, s.OrdConnected → s ⊆ J →
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ σ) s := fun hs hsub ↦
    IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le hs
      (fun t ht ↦ ((WithMetric.contMDiff_toWithMetric (k := ∞) (σ t)).comp t
        (hσ_smJ.contMDiffAt (isOpen_maximalIntegralCurveInterval.mem_nhds (hsub ht)))).of_le
          (by simp))
      (fun t ht ↦ by rw [hnorm_W (hsub ht)]; norm_num)
  have hnot_up : ¬ BddAbove J := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, hb0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    let b := sSup J
    let K : Set X := WithMetric.ofWithMetric '' closedBall (WithMetric.toWithMetric g_R q) b
    have hK : IsCompact K := (isCompact_closedBall (WithMetric.toWithMetric g_R q) b).image
      WithMetric.continuous_ofWithMetric
    obtain ⟨t, ht_oo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
      (eventually_notMem_nhdsLT_maximalIntegralCurve hW₁ hlub hK)).exists
    obtain ⟨s, hsJ, hts, -⟩ := hlub.exists_between ht_oo.2
    have hIcc_sub : Icc 0 t ⊆ J := fun r hr ↦
      ordConnected_maximalIntegralCurveInterval.out h0J hsJ ⟨hr.1, hr.2.trans hts.le⟩
    have hdist := hlip_J ordConnected_Icc hIcc_sub
      (left_mem_Icc.mpr ht_oo.1.le) (right_mem_Icc.mpr ht_oo.1.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show σ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg ht_oo.1.le, ENNReal.ofReal_le_ofReal_iff ht_oo.1.le,
      dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (σ t), hdist.trans ht_oo.2.le, rfl⟩
  have hnot_low : ¬ BddBelow J := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, ha0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    let a := sInf J
    let K : Set X := WithMetric.ofWithMetric '' closedBall (WithMetric.toWithMetric g_R q) (-a)
    have hK : IsCompact K := (isCompact_closedBall (WithMetric.toWithMetric g_R q) (-a)).image
      WithMetric.continuous_ofWithMetric
    obtain ⟨t, ht_oo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha0)
      (eventually_notMem_nhdsGT_maximalIntegralCurve hW₁ hglb hK)).exists
    obtain ⟨s, hsJ, -, hst⟩ := hglb.exists_between ht_oo.1
    have hIcc_sub : Icc t 0 ⊆ J := fun r hr ↦
      ordConnected_maximalIntegralCurveInterval.out hsJ h0J ⟨hst.le.trans hr.1, hr.2⟩
    have hdist := hlip_J ordConnected_Icc hIcc_sub
      (right_mem_Icc.mpr ht_oo.2.le) (left_mem_Icc.mpr ht_oo.2.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show σ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_of_pos (neg_pos.mpr ht_oo.2),
      ENNReal.ofReal_le_ofReal_iff (neg_pos.mpr ht_oo.2).le, dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (σ t), hdist.trans (neg_le_neg ht_oo.1.le), rfl⟩
  have hJ_univ : J = univ :=
    maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hnot_up hnot_low
  have hσ_global : IsMIntegralCurve σ W :=
    TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ hW₁ hJ_univ
  have hσ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := contMDiff_of_isMIntegralCurve hσ_global hW_sm
  have hderiv_Tσ : ∀ u : ℝ, HasDerivAt (T ∘ σ) (sV (σ u))⁻¹ u := fun u ↦ by
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (hT.1.contMDiff.mdifferentiable (by simp) (σ u)) (hσ_global u)
    have hmv : mvfderiv I T (σ u) (W (σ u)) = (sV (σ u))⁻¹ := by
      change mvfderiv I T (σ u) ((sV (σ u))⁻¹ • V (σ u)) = (sV (σ u))⁻¹
      rw [map_smul, smul_eq_mul, mvfderiv_normalizedTemporalField hT.1, mul_one]
    rwa [hmv] at hd
  have hσ_inext : IsInextendibleFutureCausalCurve τ σ := by
    rw [isInextendibleFutureCausalCurve_iff]
    refine ⟨fun a b hab ↦ IsFutureCausalCurveOn.of_contMDiffOn hab hσ_sm.contMDiffOn fun u hu ↦ ?_,
      fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have hvel : curveVelocityWithin I σ (Icc a b) u = W (σ u) := by
        rw [curveVelocityWithin_subset (subset_univ (Icc a b)) (uniqueDiffOn_Icc hab u hu)
          (hσ_sm.mdifferentiable (by simp) u).mdifferentiableWithinAt]
        exact curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ_global u).hasMFDerivWithinAt
          uniqueDiffWithinAt_univ
      rw [hvel]
      exact ((isFutureTimelikeVector_normalizedTemporalField hT.1 (σ u)).smul
        (inv_pos.mpr (hsV_pos (σ u)))).isFutureCausalVector
    · have hc_pos : 0 < (sV p)⁻¹ / 2 := half_pos (inv_pos.mpr (hsV_pos p))
      have h_inv_cont : Continuous (fun y : X ↦ (sV y)⁻¹) :=
        hsV_cont.inv₀ fun y ↦ (hsV_pos y).ne'
      obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (hp.eventually (h_inv_cont.continuousAt.eventually
        (Ioi_mem_nhds (half_lt_self (inv_pos.mpr (hsV_pos p))))))
      have hgrow : ∀ k : ℕ, T (σ U₀) + (k : ℝ) * ((sV p)⁻¹ / 2) ≤ T (σ (U₀ + k)) := fun k ↦ by
        let g_fn : ℝ → ℝ := fun u ↦ (T ∘ σ) u - u * ((sV p)⁻¹ / 2)
        have hdg : ∀ u : ℝ, HasDerivAt g_fn ((sV (σ u))⁻¹ - (sV p)⁻¹ / 2) u := fun u ↦
          (hderiv_Tσ u).sub ((hasDerivAt_id u).mul_const ((sV p)⁻¹ / 2) |>.congr_deriv (one_mul _))
        have hg_cont : Continuous g_fn :=
          (hT.1.contMDiff.continuous.comp hσ_sm.continuous).sub (continuous_id.mul continuous_const)
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc U₀ (U₀ + k)) hg_cont.continuousOn
          (fun u _ ↦ (hdg u).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            rw [interior_Icc] at hu; rw [(hdg u).deriv]; linarith [hU₀ u hu.1.le])
          (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
        dsimp only [g_fn, Function.comp_apply] at hmono
        linarith
      have htend_T : Tendsto (fun k : ℕ ↦ T (σ (U₀ + k))) atTop (𝓝 (T p)) :=
        (hT.1.contMDiff.continuous.tendsto p).comp
          (hp.comp (tendsto_atTop_add_const_left atTop U₀ tendsto_natCast_atTop_atTop))
      have htop : Tendsto (fun k : ℕ ↦ T (σ U₀) + (k : ℝ) * ((sV p)⁻¹ / 2)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (T (σ U₀))
          (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos)
      exact not_tendsto_atTop_of_tendsto_nhds htend_T (tendsto_atTop_mono hgrow htop)
    · have hc_pos : 0 < (sV p)⁻¹ / 2 := half_pos (inv_pos.mpr (hsV_pos p))
      have h_inv_cont : Continuous (fun y : X ↦ (sV y)⁻¹) :=
        hsV_cont.inv₀ fun y ↦ (hsV_pos y).ne'
      obtain ⟨U₀, hU₀⟩ := eventually_atBot.mp (hp.eventually (h_inv_cont.continuousAt.eventually
        (Ioi_mem_nhds (half_lt_self (inv_pos.mpr (hsV_pos p))))))
      have hdrop : ∀ k : ℕ, T (σ (U₀ - k)) ≤ T (σ U₀) - (k : ℝ) * ((sV p)⁻¹ / 2) := fun k ↦ by
        let g_fn : ℝ → ℝ := fun u ↦ (T ∘ σ) u - u * ((sV p)⁻¹ / 2)
        have hdg : ∀ u : ℝ, HasDerivAt g_fn ((sV (σ u))⁻¹ - (sV p)⁻¹ / 2) u := fun u ↦
          (hderiv_Tσ u).sub ((hasDerivAt_id u).mul_const ((sV p)⁻¹ / 2) |>.congr_deriv (one_mul _))
        have hg_cont : Continuous g_fn :=
          (hT.1.contMDiff.continuous.comp hσ_sm.continuous).sub (continuous_id.mul continuous_const)
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (U₀ - k) U₀) hg_cont.continuousOn
          (fun u _ ↦ (hdg u).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            rw [interior_Icc] at hu; rw [(hdg u).deriv]; linarith [hU₀ u hu.2.le])
          (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
        dsimp only [g_fn, Function.comp_apply] at hmono
        linarith
      have htend_T : Tendsto (fun k : ℕ ↦ T (σ (U₀ - k))) atTop (𝓝 (T p)) :=
        (hT.1.contMDiff.continuous.tendsto p).comp (hp.comp
          ((Filter.tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop (-U₀)
            tendsto_natCast_atTop_atTop)).congr fun k ↦ by simp only [Function.comp_apply]; ring))
      have hbot : Tendsto (fun k : ℕ ↦ T (σ U₀) - (k : ℝ) * ((sV p)⁻¹ / 2)) atTop atBot := by
        have h1 := Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos)
        exact (tendsto_atBot_add_const_left atTop (T (σ U₀)) h1).congr fun k ↦ by
          simp only [Function.comp_apply]; ring
      exact not_tendsto_atBot_of_tendsto_nhds htend_T (tendsto_atBot_mono hdrop hbot)
  obtain ⟨htop, hbot⟩ := hT.2 σ hσ_inext
  let f : ℝ → ℝ := fun u ↦ T (σ u) - T q
  have hf_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f :=
    (hT.1.contMDiff.comp hσ_sm).sub contMDiff_const
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (sV (σ u))⁻¹ u := fun u ↦
    (hderiv_Tσ u).sub_const (T q)
  have hf_strict : StrictMono f := strictMono_of_deriv_pos fun u ↦ by
    rw [(hf_deriv u).deriv]; exact inv_pos.mpr (hsV_pos (σ u))
  have hf_bij : Function.Bijective f := ⟨hf_strict.injective, fun y ↦ by
    obtain ⟨a, ha⟩ := tendsto_atBot_atBot.mp hbot (y + T q)
    obtain ⟨b, hb⟩ := tendsto_atTop_atTop.mp htop (y + T q)
    have hab : a ≤ b := not_lt.mp fun hgt ↦ by
      have := hf_strict hgt
      dsimp only [f, Function.comp_def] at this ha hb
      linarith [ha a le_rfl, hb b le_rfl]
    have hy_mem : y ∈ Icc (f a) (f b) :=
      ⟨by dsimp only [f]; linarith [ha a le_rfl], by dsimp only [f]; linarith [hb b le_rfl]⟩
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc hab hf_sm.continuous.continuousOn hy_mem
    exact ⟨u, hu⟩⟩
  have hf_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := fun u ↦ by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) hf_sm.contMDiffOn
      isOpen_univ (mem_univ u) BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
    have hmfd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f u =
        ContinuousLinearMap.toSpanSingleton ℝ (sV (σ u))⁻¹ :=
      (hasMFDerivAt_iff_hasFDerivAt.mpr (hf_deriv u).hasFDerivAt).mfderiv
    rw [injective_iff_map_eq_zero]
    intro c hc
    let c' : ℝ := c
    have hc' : c' * (sV (σ u))⁻¹ = 0 := by
      have h2 : (ContinuousLinearMap.toSpanSingleton ℝ (sV (σ u))⁻¹) c' = (0 : ℝ) :=
        (congrArg (fun L ↦ L c) hmfd.symm).trans hc
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h2
    exact (mul_eq_zero.mp hc').resolve_right (inv_ne_zero (hsV_pos (σ u)).ne')
  let Φ_f : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := hf_loc.diffeomorphOfBijective hf_bij
  have hΦ_coe : (Φ_f : ℝ → ℝ) = f := hf_loc.coe_diffeomorphOfBijective hf_bij
  have hΦ0 : Φ_f 0 = 0 := by
    rw [congrFun hΦ_coe 0]
    change T (σ 0) - T q = 0
    rw [show σ 0 = q from maximalIntegralCurve_zero, sub_self]
  have hΦ_symm0 : Φ_f.symm 0 = 0 := by
    have h := Φ_f.symm_apply_apply 0
    rwa [hΦ0] at h
  refine ⟨σ ∘ Φ_f.symm, by
      change σ (Φ_f.symm 0) = q
      rw [hΦ_symm0]
      exact maximalIntegralCurve_zero,
    fun t ↦ ?_⟩
  set u := Φ_f.symm t
  have hinv_deriv : HasDerivAt Φ_f.symm (sV (σ u)) t := by
    have hcd : DifferentiableAt ℝ Φ_f.symm t :=
      (contMDiff_iff_contDiff.mp Φ_f.symm.contMDiff).differentiable (by simp) t
    have hcomp : HasDerivAt (f ∘ Φ_f.symm) ((sV (σ u))⁻¹ * deriv Φ_f.symm t) t :=
      (hf_deriv (Φ_f.symm t)).comp t hcd.hasDerivAt
    have hid : HasDerivAt (f ∘ Φ_f.symm) 1 t :=
      (hasDerivAt_id t).congr_of_eventuallyEq <| Eventually.of_forall fun r ↦ by
        simp only [Function.comp_apply, id_eq, ← hΦ_coe, Φ_f.apply_symm_apply]
    have hmul : (sV (σ u))⁻¹ * deriv Φ_f.symm t = 1 := hcomp.unique hid
    have hd_eq : deriv Φ_f.symm t = sV (σ u) := by
      calc deriv Φ_f.symm t = sV (σ u) * ((sV (σ u))⁻¹ * deriv Φ_f.symm t) := by
            field_simp [(hsV_pos (σ u)).ne']
        _ = sV (σ u) := by rw [hmul, mul_one]
    rw [← hd_eq]
    exact hcd.hasDerivAt
  have hinv_mfd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Φ_f.symm t
      (ContinuousLinearMap.toSpanSingleton ℝ (sV (σ u))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hinv_deriv.hasFDerivAt
  have hcomp_m := (hσ_global u).comp t hinv_mfd
  refine hcomp_m.congr_mfderiv <| ContinuousLinearMap.ext_ring <| by
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (W (σ u)))
      ((ContinuousLinearMap.toSpanSingleton ℝ (sV (σ u))) (1 : ℝ)) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (σ u))) (1 : ℝ)
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_apply_eq_self, one_smul]
    change sV (σ u) • ((sV (σ u))⁻¹ • V (σ u)) = V (σ u)
    rw [smul_smul, mul_inv_cancel₀ (hsV_pos (σ u)).ne', one_smul]

/-- Wrapper copy of the zero-level slice `{y : Y // T y = 0}` carrying the `EuclideanSpace`
smooth manifold structure transported from `TauCeti.regularLevelChartedSpace`. -/
private structure ZeroSlice {Y : Type u} (T : Y → ℝ) : Type u where
  val : Y
  prop : T val = 0

/-- **Orthogonal global flow splitting from a smooth Cauchy temporal function.**
Every connected Hausdorff second-countable smooth `(n + 1)`-manifold `Y` equipped with a
Lorentzian metric `g` of signature `(n, 1)`, a time orientation `τ`, and a smooth Cauchy temporal
function `T : Y → ℝ` admits a smooth spacetime splitting `h : M × ℝ ≃ₘ^∞ Y`. -/
theorem hasSmoothSpacetimeSplitting_of_isSmoothCauchyTemporalFunction {n : ℕ}
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y] [IsManifold (𝓡 (n + 1)) ∞ Y]
    {g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {T : Y → ℝ} (hT : IsSmoothCauchyTemporalFunction τ T) :
    HasSmoothSpacetimeSplitting n g τ := by
  let V := normalizedTemporalField g T
  have hV_sm : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (fun y : Y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) y (V y)) :=
    contMDiff_normalizedTemporalField hT.1
  have hV₁ : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent 1
      (fun y : Y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) y (V y)) :=
    hV_sm.of_le (by simp)
  have hV_comp : TauCeti.IsCompleteVectorField V :=
    isCompleteVectorField_normalizedTemporalField hT
  let Φ : Flow ℝ Y := TauCeti.globalFlow V hV₁ hV_comp
  have hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun p : ℝ × Y ↦ Φ p.1 p.2) :=
    TauCeti.contMDiff_globalFlow_uncurry hV_comp (n := (⊤ : ℕ∞)) le_top hV_sm
  have hT_flow : ∀ (t : ℝ) (y : Y), T (Φ t y) = T y + t := fun t y ↦ by
    have hderiv : ∀ s : ℝ, HasDerivAt ((T ∘ fun r : ℝ ↦ Φ r y) - id) 0 s := fun s ↦ by
      have hd : HasDerivAt (T ∘ fun r : ℝ ↦ Φ r y) (mvfderiv (𝓡 (n + 1)) T (Φ s y) (V (Φ s y))) s :=
        TauCeti.Manifold.hasDerivAt_comp_curve
          (hT.1.contMDiff.mdifferentiable (by simp) (Φ s y))
          (TauCeti.isMIntegralCurve_globalFlow hV₁ hV_comp y s)
      rw [mvfderiv_normalizedTemporalField hT.1 (Φ s y)] at hd
      have hsub := hd.sub (hasDerivAt_id s)
      rwa [sub_self] at hsub
    have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hderiv s).deriv) (mem_univ t) (mem_univ 0)
    simp only [Pi.sub_apply, Function.comp_apply, id_eq, Flow.map_zero_apply, sub_zero] at hconst
    linarith
  have hreg0 : TauCeti.IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ, ℝ) T 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro y _
    rw [TauCeti.isRegularPoint_iff_mvfderiv_ne_zero]
    intro h0
    have h1 := mvfderiv_normalizedTemporalField hT.1 y
    rw [h0, zero_apply] at h1
    exact zero_ne_one h1
  have hdim_sub : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - finrank ℝ ℝ = n := by
    rw [finrank_euclideanSpace_fin, finrank_self]; omega
  let M₀ := {y : Y // T y = 0}
  have scM₀ : SecondCountableTopology M₀ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let cM₀ : ChartedSpace (Fin n → ℝ) M₀ :=
    TauCeti.regularLevelChartedSpace (fun x _ ↦ hT.1.contMDiff.contMDiffAt.of_le (by simp))
      hreg0 hdim_sub
  have sM₀ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M₀ :=
    TauCeti.isManifold_regularLevel (m := ∞) (by simp)
      (fun x _ ↦ hT.1.contMDiff.contMDiffAt) hreg0 hdim_sub
  have hcoe_emb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) (𝓡 (n + 1)) ∞
      (Subtype.val : M₀ → Y) :=
    TauCeti.isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp)
      (fun x _ ↦ hT.1.contMDiff.contMDiffAt) hreg0 hdim_sub
  have hcoe_imm := TauCeti.isImmersionOfComplement_coe_regularLevel (m := ∞) (by simp)
    (fun x _ ↦ hT.1.contMDiff.contMDiffAt) hreg0 hdim_sub
  let eLin : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  let eLinDiff : (Fin n → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    eLin.toDiffeomorph
  let M : Type u := ZeroSlice T
  let equivM : M ≃ M₀ :=
    { toFun := fun z ↦ ⟨z.val, z.prop⟩
      invFun := fun z ↦ ⟨z.val, z.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let topM : TopologicalSpace M := TopologicalSpace.induced equivM inferInstance
  have hemb_M : Topology.IsInducing equivM := ⟨rfl⟩
  let homeoM : M ≃ₜ M₀ := equivM.toHomeomorphOfIsInducing hemb_M
  have t2M : T2Space M := homeoM.isEmbedding.t2Space
  have scM : SecondCountableTopology M := homeoM.isEmbedding.secondCountableTopology
  let cM_fin : ChartedSpace (Fin n → ℝ) M := homeoM.pullbackChartedSpace
  have sM_fin : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M := homeoM.pullback_isManifold 𝓘(ℝ, Fin n → ℝ) ∞
  let cM : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    eLinDiff.toHomeomorph.chartedSpaceComp M
  have sM : IsManifold (𝓡 n) ∞ M := eLinDiff.isManifold_chartedSpaceComp M
  let diffM : M ≃ₘ^∞⟮𝓡 n, 𝓘(ℝ, Fin n → ℝ)⟯ M₀ :=
    homeoM.toDiffeomorphOfChartAt eLin.symm (fun p ↦ Eventually.of_forall fun q ↦ by
      change chartAt (Fin n → ℝ) (homeoM p) (homeoM q) =
        eLin.symm ((@chartAt (EuclideanSpace ℝ (Fin n)) _ M topM cM p) q)
      rw [Homeomorph.chartAt_chartedSpaceComp]
      change chartAt (Fin n → ℝ) (homeoM p) (homeoM q) =
        eLin.symm (eLin ((@chartAt (Fin n → ℝ) _ M topM cM_fin p) q))
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl) ∞
  let ι : M → Y := fun x ↦ x.val
  have hι_eq : ι = (Subtype.val : M₀ → Y) ∘ diffM := funext fun x ↦ by
    simp only [ι, Function.comp_apply, diffM, Homeomorph.coe_toDiffeomorphOfChartAt]
    rfl
  have hι_sm : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ ι := by
    rw [hι_eq]
    exact hcoe_emb.contMDiff.comp diffM.contMDiff
  have hι_inj_mf : ∀ x : M, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) ι x) := fun x ↦ by
    have hinj_comp : Function.Injective
        (mfderiv (𝓡 n) (𝓡 (n + 1)) ((Subtype.val : M₀ → Y) ∘ diffM) x) := by
      rw [mfderiv_comp x (hcoe_emb.contMDiff.mdifferentiable (by simp) (diffM x))
        (diffM.contMDiff.mdifferentiable (by simp) x), ContinuousLinearMap.coe_comp]
      exact ((hcoe_imm (diffM x)).mfderiv_injective (by simp)).comp
        (diffM.isInvertible_mfderiv (x := x) (by simp)).injective
    rwa [← hι_eq] at hinj_comp
  let h_fun : M × ℝ → Y := fun p ↦ Φ p.2 (ι p.1)
  have hh_sm : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ h_fun :=
    hΦ_sm.comp (contMDiff_snd.prodMk (hι_sm.comp contMDiff_fst))
  have hh_T : ∀ p : M × ℝ, T (h_fun p) = p.2 := fun p ↦ by
    change T (Φ p.2 p.1.val) = p.2
    rw [hT_flow, p.1.prop, zero_add]
  have hh_bij : Function.Bijective h_fun := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun y ↦ ?_⟩
    · have ht : p₁.2 = p₂.2 := by rw [← hh_T p₁, ← hh_T p₂, hp]
      have hval : p₁.1.val = p₂.1.val := by
        have h1 : Φ (-p₁.2) (Φ p₁.2 p₁.1.val) = Φ (-p₁.2) (Φ p₂.2 p₂.1.val) :=
          congrArg (Φ (-p₁.2)) hp
        rw [ht] at h1
        simpa only [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] using h1
      rcases p₁ with ⟨⟨v₁, hp₁⟩, t₁⟩
      rcases p₂ with ⟨⟨v₂, hp₂⟩, t₂⟩
      dsimp only at ht hval
      subst ht; subst hval; rfl
    · refine ⟨(⟨Φ (-T y) y, by rw [hT_flow]; ring⟩, T y), ?_⟩
      change Φ (T y) (Φ (-T y) y) = y
      rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hslice_sm : ∀ t : ℝ, ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (fun x : M ↦ h_fun (x, t)) := fun t ↦
    hh_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hslice_ker : ∀ (t : ℝ) (x : M) (u : TangentSpace (𝓡 n) x),
      mvfderiv (𝓡 (n + 1)) T (h_fun (x, t))
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (fun x' : M ↦ h_fun (x', t)) x u) = 0 := fun t x u ↦ by
    have hconst : T ∘ (fun x' : M ↦ h_fun (x', t)) = fun _ ↦ t := funext fun x' ↦ hh_T (x', t)
    have hcomp := mfderiv_comp_apply (I := 𝓡 n) (I' := 𝓡 (n + 1)) (I'' := 𝓘(ℝ, ℝ)) x
      (hT.1.contMDiff.mdifferentiable (by simp) (h_fun (x, t)))
      ((hslice_sm t).mdifferentiable (by simp) x) u
    change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) T (h_fun (x, t))
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (fun x' : M ↦ h_fun (x', t)) x u) = 0
    rw [← hcomp, hconst, mfderiv_const, zero_apply]
    rfl
  have hslice_inj : ∀ (t : ℝ) (x : M),
      Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (fun x' : M ↦ h_fun (x', t)) x) := fun t x ↦ by
    let Φ_t := TauCeti.globalFlowDiffeomorph hV_comp (n := (⊤ : ℕ∞)) le_top hV_sm t
    have hfun : (fun x' : M ↦ h_fun (x', t)) = Φ_t ∘ ι :=
      funext fun x' ↦ (TauCeti.globalFlowDiffeomorph_apply hV_comp le_top hV_sm t (ι x')).symm
    have hinj_comp : Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (Φ_t ∘ ι) x) := by
      rw [mfderiv_comp x (Φ_t.contMDiff.mdifferentiable (by simp) (ι x))
        (hι_sm.mdifferentiable (by simp) x), ContinuousLinearMap.coe_comp]
      exact (Φ_t.isInvertible_mfderiv (x := ι x) (by simp)).injective.comp (hι_inj_mf x)
    rwa [← hfun] at hinj_comp
  have hvert_vel : ∀ (x : M) (t : ℝ),
      curveVelocity (𝓡 (n + 1)) (fun s : ℝ ↦ h_fun (x, s)) t = V (h_fun (x, t)) := fun x t ↦ by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (TauCeti.isMIntegralCurve_globalFlow hV₁ hV_comp (ι x) t).hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  have hh_loc : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ h_fun := fun ⟨x, t⟩ ↦ by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) hh_sm.contMDiffOn
      isOpen_univ (mem_univ (x, t)) BoundarylessManifold.isInteriorPoint (by simp) ?_ ?_
    · rw [injective_iff_map_eq_zero]
      intro w hw
      let u : TangentSpace (𝓡 n) x := (tangentSpaceProdEquiv (x, t) w).1
      let c : ℝ := (tangentSpaceProdEquiv (x, t) w).2
      let one_t : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
      have hw_split : w =
          (tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
            (u, (0 : TangentSpace 𝓘(ℝ, ℝ) t)) +
          c • (tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
            ((0 : TangentSpace (𝓡 n) x), one_t) := by
        apply (tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (x, t)).injective
        rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext (by simp [u]) (by change c = 0 + c • (1 : ℝ); simp)
      have h_u' : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) h_fun (x, t)
          ((tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
            (u, (0 : TangentSpace 𝓘(ℝ, ℝ) t))) =
          mfderiv (𝓡 n) (𝓡 (n + 1)) (fun x' : M ↦ h_fun (x', t)) x u := by
        have hpair : HasMFDerivAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (fun x' : M ↦ (x', t)) x
            ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)).prod
              (0 : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t)) :=
          (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const t x)
        have hcomp := (hh_sm.mdifferentiable (by simp) (x, t)).hasMFDerivAt.comp x hpair
        have heq_arg : ((tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
            (u, (0 : TangentSpace 𝓘(ℝ, ℝ) t))) =
            ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)).prod
              (0 : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t)) u := by
          rw [tangentSpaceProdEquiv_symm_apply]; rfl
        have hcomp_eq : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) h_fun (x, t)
            (((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)).prod
              (0 : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t)) u) =
            mfderiv (𝓡 n) (𝓡 (n + 1)) (h_fun ∘ fun x' : M ↦ (x', t)) x u :=
          (congrArg (fun L ↦ L u) hcomp.mfderiv).symm
        rw [heq_arg, hcomp_eq]
        rfl
      have h_t' : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) h_fun (x, t)
          ((tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
            ((0 : TangentSpace (𝓡 n) x), one_t)) =
          V (h_fun (x, t)) := by
        have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (fun s : ℝ ↦ (x, s)) t
            ((0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 n) x).prod
              (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t))) :=
          (hasMFDerivAt_const x t).prodMk (hasMFDerivAt_id t)
        have hcomp := (hh_sm.mdifferentiable (by simp) (x, t)).hasMFDerivAt.comp t hpair
        have heq_arg : ((tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
            ((0 : TangentSpace (𝓡 n) x), one_t)) =
            ((0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 n) x).prod
              (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t))) one_t := by
          rw [tangentSpaceProdEquiv_symm_apply]; rfl
        have hcomp_eq : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) h_fun (x, t)
            (((0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 n) x).prod
              (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t))) one_t) =
            mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (h_fun ∘ fun s : ℝ ↦ (x, s)) t one_t :=
          (congrArg (fun L ↦ L one_t) hcomp.mfderiv).symm
        rw [heq_arg, hcomp_eq, ← hvert_vel x t, curveVelocity_apply]
        rfl
      rw [hw_split, map_add, map_smul, h_u', h_t'] at hw
      have hmv := congrArg (mvfderiv (𝓡 (n + 1)) T (h_fun (x, t))) hw
      rw [map_add, map_smul, map_zero, hslice_ker t x u, mvfderiv_normalizedTemporalField hT.1,
        smul_eq_mul, mul_one, zero_add] at hmv
      have hc0 : c = 0 := hmv
      rw [hc0, zero_smul, add_zero] at hw
      have hu0 : u = 0 := (hslice_inj t x).eq_iff.mp (by rwa [map_zero])
      rw [hw_split, hc0, hu0, zero_smul, add_zero, Prod.mk_zero_zero, map_zero]
    · simp only [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_self]
  let h : (M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ Y := hh_loc.diffeomorphOfBijective hh_bij
  have hh_coe : (h : M × ℝ → Y) = h_fun := hh_loc.coe_diffeomorphOfBijective hh_bij
  refine (hasSmoothSpacetimeSplitting_iff n g τ).mpr ⟨M, topM, t2M, scM, cM, sM, h, ?_⟩
  rw [isSmoothSpacetimeSplitting_iff]
  refine ⟨fun t ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · have hslice_h : (fun x : M ↦ h (x, t)) = (fun x : M ↦ h_fun (x, t)) :=
      funext fun x ↦ congrFun hh_coe (x, t)
    have hemb_slice : Topology.IsEmbedding (fun x : M ↦ h_fun (x, t)) := by
      rw [← hslice_h]
      exact h.toHomeomorph.isEmbedding.comp
        ((show Function.LeftInverse (Prod.fst : M × ℝ → M) (fun x ↦ (x, t)) from fun _ ↦ rfl)
          |>.isEmbedding continuous_fst (continuous_id.prodMk continuous_const))
    rw [hslice_h, isSpacelikeEmbedding_iff]
    refine ⟨hslice_sm t, hemb_slice, fun x u hu ↦ ?_⟩
    have hw_ne : mfderiv (𝓡 n) (𝓡 (n + 1)) (fun x' : M ↦ h_fun (x', t)) x u ≠ 0 :=
      fun h0 ↦ hu ((hslice_inj t x) (h0.trans (map_zero _).symm))
    refine hg.pos_of_ortho_timelike (hT.1.grad_timelike (h_fun (x, t))) ?_ hw_ne
    rw [apply_lorentzGrad_apply]
    exact hslice_ker t x u
  · have hrange : range (fun x : M ↦ h (x, t)) = T ⁻¹' {t} := by
      ext y
      simp only [mem_range, mem_preimage, mem_singleton_iff, hh_coe]
      refine ⟨?_, fun hy ↦ ⟨⟨Φ (-t) y, by rw [hT_flow, hy, add_neg_cancel]⟩, ?_⟩⟩
      · rintro ⟨x, rfl⟩
        exact hh_T (x, t)
      · change Φ t (Φ (-t) y) = y
        rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
    rw [hrange]
    exact hT.isCauchySurface_preimage hg t
  · have hvert_h : (fun t : ℝ ↦ h (x, t)) = (fun t : ℝ ↦ h_fun (x, t)) :=
      funext fun t ↦ congrFun hh_coe (x, t)
    rw [hvert_h, isFutureTimelikeCurve_iff]
    refine ⟨hh_sm.comp (contMDiff_const.prodMk contMDiff_id), fun t ↦ ?_⟩
    rw [hvert_vel x t]
    exact isFutureTimelikeVector_normalizedTemporalField hT.1 (h_fun (x, t))

end OrthogonalFlowSplitting

/-! ### Non-Vacuity Witness on Minkowski Space -/

/-- The time coordinate `Prod.snd : ℝ × ℝ → ℝ` on `2`-dimensional Minkowski space
`(ℝ × ℝ, dx² - dt², ∂_t)` is a smooth Cauchy temporal function. -/
theorem minkowski_snd_isSmoothCauchyTemporalFunction :
    IsSmoothCauchyTemporalFunction minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ) := by
  obtain ⟨hsteep, -, -⟩ := minkowski_snd_steepTemporal_and_wickMetric
  refine ⟨hsteep.isTemporalFunction, fun γ hγ ↦ ?_⟩
  rw [isInextendibleFutureCausalCurve_iff] at hγ
  obtain ⟨hfc, htop_not, hbot_not⟩ := hγ
  have hstrict : StrictMono (Prod.snd ∘ γ) := fun a b hab ↦ by
    refine (hfc a b hab).induction_on (P := fun u v ↦ (γ u).2 < (γ v).2) ?_
      (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    intro u v huv hsm hvel
    have hdiff : DifferentiableOn ℝ (fun s ↦ (γ s).2) (Icc u v) :=
      (contMDiffOn_iff_contDiffOn.mp hsm).snd.differentiableOn (by simp)
    refine strictMonoOn_of_deriv_pos (convex_Icc u v) hdiff.continuousOn (fun s hs ↦ ?_)
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    rw [interior_Icc] at hs
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Icc u v) s :=
      hsm.mdifferentiableOn (by simp) s (Ioo_subset_Icc_self hs)
    have h := ((isFutureCausalVector_iff _ _ _).mp (hvel s (Ioo_subset_Icc_self hs))).2
    rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
      curveVelocityWithin_eq_derivWithin] at h
    have hhd2 : HasDerivWithinAt (fun r ↦ (γ r).2) (derivWithin γ (Icc u v) s).2 (Icc u v) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        hmd.differentiableWithinAt.hasDerivWithinAt
    rw [hhd2.derivWithin (uniqueDiffOn_Icc huv s (Ioo_subset_Icc_self hs))]
    linarith
  have hlip1 : ∀ a b : ℝ, a ≤ b → |(γ b).1 - (γ a).1| ≤ (γ b).2 - (γ a).2 := fun a b hab ↦ by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · refine (hfc a b hlt).induction_on
        (P := fun u v ↦ |(γ v).1 - (γ u).1| ≤ (γ v).2 - (γ u).2) ?_
        (fun u v w _ _ ih₁ ih₂ ↦
          (abs_sub_le (γ w).1 (γ v).1 (γ u).1).trans (by linarith))
      intro u v huv hsm hvel
      have hcd : ContDiffOn ℝ ∞ γ (Icc u v) := contMDiffOn_iff_contDiffOn.mp hsm
      have hd1 : ∀ s ∈ Ioo u v, HasDerivAt (fun r ↦ (γ r).1)
          (derivWithin γ (Icc u v) s).1 s := fun s hs ↦ by
        have hd := ((hcd.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
          (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
        have hdf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
        rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
      have hd2 : ∀ s ∈ Ioo u v, HasDerivAt (fun r ↦ (γ r).2)
          (derivWithin γ (Icc u v) s).2 s := fun s hs ↦ by
        have hd := ((hcd.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
          (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
        have hds := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
        rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
      have hbound : ∀ s ∈ Ioo u v,
          |(derivWithin γ (Icc u v) s).1| ≤ (derivWithin γ (Icc u v) s).2 := fun s hs ↦ by
        obtain ⟨h1, h2⟩ := (isFutureCausalVector_iff _ _ _).mp (hvel s (Ioo_subset_Icc_self hs))
        rw [minkowskiMetric2_apply, curveVelocityWithin_eq_derivWithin] at h1
        rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
          curveVelocityWithin_eq_derivWithin] at h2
        have hpos2 : 0 < (derivWithin γ (Icc u v) s).2 := by linarith
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hpos2.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc u v)
          (hcd.snd.add hcd.fst).continuousOn (by
            intro s hs; rw [interior_Icc] at hs
            exact ((hd2 s hs).add (hd1 s hs)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            have hsum : HasDerivAt (fun x ↦ (γ x).2 + (γ x).1)
                ((derivWithin γ (Icc u v) s).2 + (derivWithin γ (Icc u v) s).1) s :=
              (hd2 s hs).add (hd1 s hs)
            rw [hsum.deriv]
            linarith [(abs_le.mp (hbound s hs)).1])
          (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le
        dsimp only [Pi.add_apply] at hmono
        linarith
      · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc u v)
          (hcd.snd.sub hcd.fst).continuousOn (by
            intro s hs; rw [interior_Icc] at hs
            exact ((hd2 s hs).sub (hd1 s hs)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            have hdiff' : HasDerivAt (fun x ↦ (γ x).2 - (γ x).1)
                ((derivWithin γ (Icc u v) s).2 - (derivWithin γ (Icc u v) s).1) s :=
              (hd2 s hs).sub (hd1 s hs)
            rw [hdiff'.deriv]
            linarith [(abs_le.mp (hbound s hs)).2])
          (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le
        dsimp only [Pi.sub_apply] at hmono
        linarith
  let u_fn : ℝ → ℝ := fun s ↦ (γ s).2 + (γ s).1
  have hu_mono : Monotone u_fn := fun a b hab ↦ by
    dsimp only [u_fn]
    linarith [(abs_le.mp (hlip1 a b hab)).1]
  refine ⟨?_, ?_⟩
  · rcases tendsto_atTop_of_monotone hstrict.monotone with htop | ⟨L, htend2⟩
    · exact htop
    · exfalso
      have htend2' : Tendsto (fun s ↦ (γ s).2) atTop (𝓝 L) := htend2
      rcases tendsto_atTop_of_monotone hu_mono with hu_top | ⟨Lu, hu_tend⟩
      · have hub : Tendsto (fun s ↦ 2 * (γ s).2 + ((γ 0).1 - (γ 0).2)) atTop
            (𝓝 (2 * L + ((γ 0).1 - (γ 0).2))) :=
          (htend2'.const_mul 2).add_const ((γ 0).1 - (γ 0).2)
        have hle : u_fn ≤ᶠ[atTop] fun s ↦ 2 * (γ s).2 + ((γ 0).1 - (γ 0).2) := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          dsimp only [u_fn]
          linarith [(abs_le.mp (hlip1 0 s hs)).2]
        exact not_tendsto_atTop_of_tendsto_nhds hub (tendsto_atTop_mono' atTop hle hu_top)
      · have hx_tend : Tendsto (fun s ↦ (γ s).1) atTop (𝓝 (Lu - L)) :=
          (hu_tend.sub htend2').congr fun s ↦ by dsimp only [u_fn]; ring
        exact htop_not ⟨(Lu - L, L),
          (Filter.Tendsto.prodMk_nhds hx_tend htend2').congr fun s ↦ Prod.mk.eta⟩
  · rcases tendsto_atBot_of_monotone hstrict.monotone with hbot | ⟨L, htend2⟩
    · exact hbot
    · exfalso
      have htend2' : Tendsto (fun s ↦ (γ s).2) atBot (𝓝 L) := htend2
      rcases tendsto_atBot_of_monotone hu_mono with hu_bot | ⟨Lu, hu_tend⟩
      · have hlb : Tendsto (fun s ↦ 2 * (γ s).2 + ((γ 0).1 - (γ 0).2)) atBot
            (𝓝 (2 * L + ((γ 0).1 - (γ 0).2))) :=
          (htend2'.const_mul 2).add_const ((γ 0).1 - (γ 0).2)
        have hge : (fun s ↦ 2 * (γ s).2 + ((γ 0).1 - (γ 0).2)) ≤ᶠ[atBot] u_fn := by
          filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
          dsimp only [u_fn]
          linarith [(abs_le.mp (hlip1 s 0 hs)).2]
        exact not_tendsto_atBot_of_tendsto_nhds hlb (tendsto_atBot_mono' atBot hge hu_bot)
      · have hx_tend : Tendsto (fun s ↦ (γ s).1) atBot (𝓝 (Lu - L)) :=
          (hu_tend.sub htend2').congr fun s ↦ by dsimp only [u_fn]; ring
        exact hbot_not ⟨(Lu - L, L),
          (Filter.Tendsto.prodMk_nhds hx_tend htend2').congr fun s ↦ Prod.mk.eta⟩

end Lorentzian

end
