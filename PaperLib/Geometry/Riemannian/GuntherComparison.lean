/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.JacobianComparison
public import PaperLib.Geometry.Riemannian.SpaceForm

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Günther's Volume Comparison Theorem

Proves **Günther's comparison theorem** under standard Lean axioms for boundaryless smooth
Riemannian manifolds `(M, g)` of dimension `n ≥ 1` satisfying an upper sectional curvature bound
`sec ≤ K`:

1. **Non-conjugacy and Rauch differential comparison**: along a unit-speed geodesic
   `γ(t) = exp_p(t • v)` with radial sectional curvatures `sec(·, γ'(t)) ≤ K` on `(0, r)` (and
   `r < π / √K` when `K > 0`), normal Jacobi fields with `J(0) = 0` satisfy monotone growth of
   `‖J(t)‖ / s_K(t)`, yielding non-conjugacy (`ENNReal.ofReal r < firstConjugateTime I M p v`),
   complete conjugate-radius bounds, and Rauch comparison for `mfderiv (riemannianExp I M p)`.
2. **Mean curvature and radial area density lower bounds**:
   `(n - 1) * modelCotangent K r ≤ geodesicSphereMeanCurvature I M p v r`, monotonicity of
   `t ↦ radialAreaDensity I M p v t / s_K(t)^(n - 1)`, and
   `(modelSine K r) ^ (n - 1) ≤ radialAreaDensity I M p v r`.
3. **Geodesic ball volume comparison and exponential space-form lower bound**:
   `modelBallVolume n K R ≤ Vol_g(B(p, R))` for `0 ≤ R` and `ENNReal.ofReal R ≤ injectivityRadiusAt
   I M p` (and for `ENNReal.ofReal R ≤ injectivityRadius I M`), together with the universal
   space-form lower estimate `(ω_d / d) · r^d · exp(-d √|K| r) ≤ modelBallVolume d K r` for all
   `1 ≤ d`, `K : ℝ`, and `0 ≤ r`.

(Domain-authentic Euclidean witnesses and injectivity-radius / curvature sharpness counterexamples
reside in `PaperLib.Geometry.Riemannian.GuntherWitnesses`.)

## Main declarations (in `Manifold`)

* `monotoneOn_norm_sq_div_modelSine_sq_of_sectionalCurvature_le`,
  `not_isConjugateOn_of_sectionalCurvature_le`,
  `lt_firstConjugateTime_of_sectionalCurvature_le`,
  `pi_div_sqrt_le_conjugateRadius_of_sectionalCurvature_le`,
  `conjugateRadius_eq_top_of_sectionalCurvature_le_zero`: non-conjugacy under `sec ≤ K`.
* `modelSine_mul_norm_le_norm_mfderiv_riemannianExp_smul_of_sectionalCurvature_le`,
  `norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_le_zero`: Rauch lower bounds.
* `modelCotangent_mul_le_geodesicSphereMeanCurvature_of_sectionalCurvature_le`,
  `monotoneOn_radialAreaDensity_div_modelSine_pow_of_sectionalCurvature_le`,
  `modelSine_pow_le_radialAreaDensity_of_sectionalCurvature_le`: mean curvature and Jacobian
  lower bounds.
* `ofReal_modelBallVolume_le_riemannianVolume_ball`,
  `modelBallVolume_le_riemannianVolume_ball`,
  `modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadius`: Günther ball volume
  comparison up to `injectivityRadiusAt` and `injectivityRadius`.
* `unitSphereVolume_div_eq_volume_ball`, `mul_pow_exp_le_modelBallVolume`,
  `volume_ball_mul_pow_exp_le_riemannianVolume_ball`: explicit exponential lower bounds.

## References

* Krisanu Sarkar, *Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks
  on Manifolds*, arXiv:2507.02999 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace Manifold

/-! ### Private Helpers -/

section Helpers

private def tCastIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {q₁ q₂ : M} (hq : q₁ = q₂) : TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

private theorem tCastIso_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tCastIso (I := I) hq u = u := by subst hq; rfl

private theorem modelCosine_eq_curvatureCosine (K r : ℝ) :
    modelCosine K r = curvatureCosine K r :=
  (hasDerivAt_modelSine K r).unique ((hasDerivAt_curvatureSine K r).congr_of_eventuallyEq
    (Eventually.of_forall (modelSine_eq_curvatureSine K)))

private theorem modelCotangent_eq_curvatureCotangent (K r : ℝ) :
    modelCotangent K r = curvatureCotangent K r := by
  change modelCosine K r / modelSine K r = curvatureCotangent K r
  rw [curvatureCotangent_def, modelCosine_eq_curvatureCosine, modelSine_eq_curvatureSine]

private theorem modelSine_nonneg_of_le {K r : ℝ} (hr0 : 0 ≤ r)
    (hbound : 0 < K → r ≤ Real.pi / Real.sqrt K) : 0 ≤ modelSine K r := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp
  · by_cases hK : 0 < K
    · rcases (hbound hK).eq_or_lt with rfl | hlt
      · simp [modelSine_of_pos hK, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK).ne']
      · exact (modelSine_pos hr_pos (fun _ ↦ hlt)).le
    · exact (modelSine_pos hr_pos (fun h ↦ absurd h hK)).le

private def expDerivLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

private def fDerivLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F → M) (x : F) :
    F →ₗ[ℝ] TangentSpace I (f x) :=
  (mfderiv 𝓘(ℝ, F) I f x).toLinearMap

private theorem continuousOn_normDet_mfderiv_riemannianExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      LinearMap.normDet (expDerivLM (I := I) p (tangentEquivEuclidean (I := I) p x)))
      (tangentEquivEuclidean (I := I) p ⁻¹' expDomain I M p) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : F ≃ₗᵢ[ℝ] TangentSpace I p := tangentEquivEuclidean (I := I) p
  let bF := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let D : Set F := e ⁻¹' expDomain I M p
  have hD_open : IsOpen D := (isOpen_expDomain p).preimage e.continuous
  let f : F → M := riemannianExp I M p ∘ e
  have hf_sm : ContMDiffOn 𝓘(ℝ, F) I ∞ f D :=
    (contMDiffOn_riemannianExp p).comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
      fun _ hx ↦ hx
  have hnorm_eq : ∀ x ∈ D, LinearMap.normDet (expDerivLM (I := I) p (e x)) =
      Real.sqrt (Matrix.gram ℝ fun i ↦ fDerivLM (I := I) f x (bF i)).det := fun x hx ↦ by
    have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e x) :=
      ((contMDiffOn_riemannianExp p).contMDiffAt
        ((isOpen_expDomain p).mem_nhds hx)).mdifferentiableAt (by simp)
    have hme : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) e x =
        e.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]; exact e.toContinuousLinearEquiv.hasFDerivAt.fderiv
    have hcomp : fDerivLM (I := I) f x =
        (expDerivLM (I := I) p (e x)).comp e.toLinearIsometry.toLinearMap := by
      ext u
      exact congrArg (fun T : F →L[ℝ] TangentSpace I (riemannianExp I M p (e x)) ↦ T u)
        ((mfderiv_comp x hexp_d (mdifferentiableAt_iff_differentiableAt.mpr
          e.toContinuousLinearEquiv.differentiableAt)).trans (by rw [hme]))
    have hnd : LinearMap.normDet (fDerivLM (I := I) f x) =
        LinearMap.normDet (expDerivLM (I := I) p (e x)) := by
      rw [hcomp, LinearMap.normDet_comp_of_finrank_eq _ _
        (by rw [finrank_euclideanSpace_fin, TauCeti.finrank_tangentSpace (I := I) p]),
        e.toLinearIsometry.normDet_eq_one, mul_one]
    have hsq := LinearMap.normDet_sq_eq_det_gram (fDerivLM (I := I) f x) bF
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [← hnd, ← Real.sqrt_sq (LinearMap.normDet_nonneg _), hsq]
  refine (Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn ?_)).congr hnorm_eq
  exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
    change ContinuousOn (fun z : F ↦ ⟪mfderiv 𝓘(ℝ, F) I f z (bF i),
      mfderiv 𝓘(ℝ, F) I f z (bF j)⟫_ℝ) D
    exact (hf_sm.contDiffOn_inner_mfderiv (m := 0) (by simp) hD_open (bF i) (bF j)).continuousOn

end Helpers

/-! ### 1. Jacobi Ratio Monotonicity, Non-Conjugacy, and Rauch Comparison -/

section JacobiAndRauch

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem isGeodesicCurveOn_expRay {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) :
    IsGeodesicCurveOn I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) :=
  ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
    (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr)
    (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom))

private theorem curveVelocityWithin_expRay {p : M} {v : TangentSpace I p} {r' r : ℝ}
    (hr' : 0 < r') (hdom : r' • v ∈ expDomain I M p) (hr : r ∈ Icc 0 r') :
    curveVelocityWithin I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r') r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v := by
  have hsub : Icc 0 r' ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hmem : r • v ∈ expDomain I M p := mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub hr)
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun x : ℝ ↦ x • v) r
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasDerivAt_id r).smul_const v).congr_deriv (one_smul ℝ v)).hasFDerivAt
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) :=
    ((contMDiffOn_riemannianExp p).contMDiffAt
      ((isOpen_expDomain p).mem_nhds hmem)).mdifferentiableAt (by simp)
  have hcomp := hexp_d.hasMFDerivAt.comp r hray
  rw [curveVelocityWithin_apply]
  change (mfderivWithin 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ fun x : ℝ ↦ x • v) (Icc 0 r') r)
    (1 : TangentSpace 𝓘(ℝ, ℝ) r) = _
  rw [hcomp.hasMFDerivWithinAt.mfderivWithin (uniqueDiffOn_Icc hr' r hr).uniqueMDiffWithinAt]
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
    ((1 : ℝ) • (v : TangentSpace I p)) = _
  rw [one_smul]

private theorem curveVelocity_eq_within_expRay {p : M} {v : TangentSpace I p} {r t : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) (ht : t ∈ Icc 0 r) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t =
      curveVelocityWithin I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) t := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have ht_dom : t • v ∈ expDomain I M p := mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ht)
  rw [curveVelocity_riemannianExp_smul ht_dom, curveVelocityWithin_expRay hr hdom ht]

private theorem curvatureTensor_le_of_radial_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ}
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K)
    {t : ℝ} (ht : t ∈ Ioo 0 r)
    {u : TangentSpace I (riemannianExp I M p (t • v))}
    (hperp : ⟪u, curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) t⟫_ℝ = 0) :
    ⟪(leviCivitaConnection I M).curvatureTensor (riemannianExp I M p (t • v)) u
      (curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) t)
      (curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) t), u⟫_ℝ ≤
      K * ‖u‖ ^ 2 := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let γ' := curveVelocityWithin I γ (Icc 0 r) t
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have ht_cc : t ∈ Icc 0 r := Ioo_subset_Icc_self ht
  have ht_dom : t • v ∈ expDomain I M p :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ht_cc)
  have hγ'_eq : γ' = curveVelocity I γ t := (curveVelocity_eq_within_expRay hr hdom ht_cc).symm
  have hnorm_sq_γ' : ‖γ'‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hγ'_eq, curveVelocity_riemannianExp_smul ht_dom]
    exact inner_mfderiv_riemannianExp_unit_radial ht_dom hv
  have hgram : (Matrix.gram ℝ ![u, γ']).det = ‖u‖ ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hnorm_sq_γ', mul_one, hperp, zero_pow two_ne_zero, sub_zero]
  rw [← hgram, mul_comm K]
  have hbound := ((leviCivitaConnection I M).forall_sectionalCurvature_le_fixed_iff
    (isMetricCompatible_leviCivitaConnection I) (γ t) (curveVelocity I γ t) K).mp
    (hK t ht) u
  rwa [← hγ'_eq, mul_comm] at hbound

/-- **Jacobi norm-to-model-sine ratio monotonicity under `sec ≤ K`**:
for any normal Jacobi field `J` along `γ(t) = exp_p(t • v)` (`‖v‖ = 1`) on `[0, r]` with
`J(0) = 0`, `⟨DJ(0), γ'(0)⟩ = 0`, radial sectional curvature `≤ K` on `(0, r)`, and `r < π / √K`
when `K > 0`, the ratio `t ↦ ‖J(t)‖² / s_K(t)²` is nondecreasing on `(0, r]`. -/
theorem monotoneOn_norm_sq_div_modelSine_sq_of_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0)
    (hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0,
      curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0) :
    MonotoneOn (fun t ↦ ‖J t‖ ^ 2 / (modelSine K t) ^ 2) (Ioc 0 r) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hperp : ∀ t ∈ Icc 0 r, ⟪J t, curveVelocityWithin I γ (Icc 0 r) t⟫_ℝ = 0 :=
    (hJ.forall_inner_curveVelocityWithin_eq_zero_iff isPreconnected_Icc
      (left_mem_Icc.mpr hr.le)).mpr ⟨by simp [hJ0], hDJ0_perp⟩
  have hs_pos : ∀ t ∈ Ioc 0 r, 0 < modelSine K t := fun t ht ↦
    modelSine_pos ht.1 fun hKpos ↦ ht.2.trans_lt (hk hKpos)
  have hderiv : ∀ t ∈ Ioc 0 r,
      HasDerivWithinAt (fun s ↦ ‖J s‖ ^ 2 / (modelSine K s) ^ 2)
        ((2 * ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t, J t⟫_ℝ *
            (modelSine K t) ^ 2 -
          ‖J t‖ ^ 2 * (2 * modelSine K t * modelCosine K t)) / ((modelSine K t) ^ 2) ^ 2)
        (Ioc 0 r) t := fun t ht ↦ by
    have hnorm := (hJ.hasDerivWithinAt_norm_sq ⟨ht.1.le, ht.2⟩).mono Ioc_subset_Icc_self
    have hsin : HasDerivWithinAt (fun s ↦ (modelSine K s) ^ 2)
        (2 * modelSine K t * modelCosine K t) (Ioc 0 r) t := by
      refine (((hasDerivAt_modelSine K t).pow 2).congr_deriv ?_).hasDerivWithinAt
      simp
    exact hnorm.div hsin (pow_ne_zero 2 (hs_pos t ht).ne')
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 r)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have ht_oc : t ∈ Ioc 0 r := interior_subset ht
  have hcot_le := hJ.curvatureCotangent_mul_norm_sq_le_inner_alongCurveWithin_self ht_oc.1.le
    (Icc_subset_Icc le_rfl ht_oc.2) hJ0 (fun hKpos ↦ by
      rw [sub_zero]; exact ht_oc.2.trans_lt (hk hKpos))
    fun s hs ↦ curvatureTensor_le_of_radial_sectionalCurvature_le hv hr hdom hK
      ⟨hs.1, hs.2.trans_le ht_oc.2⟩ (hperp s ⟨hs.1.le, hs.2.le.trans ht_oc.2⟩)
  rw [sub_zero, ← modelCotangent_eq_curvatureCotangent] at hcot_le
  change (modelCosine K t / modelSine K t) * ‖J t‖ ^ 2 ≤ _ at hcot_le
  have hst : 0 < modelSine K t := hs_pos t ht_oc
  have hmul := mul_le_mul_of_nonneg_left hcot_le hst.le
  rw [← mul_assoc, mul_div_cancel₀ _ hst.ne'] at hmul
  have hnum : 0 ≤ 2 * ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t, J t⟫_ℝ *
      (modelSine K t) ^ 2 - ‖J t‖ ^ 2 * (2 * modelSine K t * modelCosine K t) := by
    have heq : 2 * ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t, J t⟫_ℝ *
        (modelSine K t) ^ 2 - ‖J t‖ ^ 2 * (2 * modelSine K t * modelCosine K t) =
        2 * modelSine K t *
          (modelSine K t * ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) t, J t⟫_ℝ -
            modelCosine K t * ‖J t‖ ^ 2) := by ring
    rw [heq]
    exact mul_nonneg (mul_nonneg zero_le_two hst.le) (sub_nonneg.mpr hmul)
  exact div_nonneg hnum (sq_nonneg _)

/-- **Initial limit of `‖J(t)‖² / s_K(t)²`**: for any Jacobi field `J` along
`γ(t) = exp_p(t • v)` on `[0, r]` (`r > 0`, `r • v ∈ expDomain I M p`) with `J(0) = 0`, the ratio
`‖J(t)‖² / s_K(t)²` tends to `‖DJ(0)‖²` as `t → 0⁺`. -/
theorem tendsto_norm_sq_div_modelSine_sq_zero
    {p : M} {v : TangentSpace I p} {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) (K : ℝ)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0) :
    Tendsto (fun t ↦ ‖J t‖ ^ 2 / (modelSine K t) ^ 2) (𝓝[>] 0)
      (𝓝 (‖alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ^ 2)) := by
  let w : TangentSpace I p := alongCurveWithin (leviCivitaConnection I M)
    (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hJ_eq : ∀ t ∈ Icc 0 r, J t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) :=
    fun t ht ↦ hJ.eq_mfderiv_riemannianExp isPreconnected_Icc hsub (left_mem_Icc.mpr hr.le)
      hJ0 rfl ht
  have hcont_inner : ContinuousOn (fun z : TangentSpace I p ↦
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w⟫_ℝ) (expDomain I M p) :=
    (contMDiffOn_riemannianExp p).contDiffOn_inner_mfderiv (m := 0) (by simp)
      (isOpen_expDomain p) w w |>.continuousOn
  have hnorm_t : Tendsto (fun t : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2)
      (𝓝[>] 0) (𝓝 (‖w‖ ^ 2)) := by
    have h0 : ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w⟫_ℝ = ‖w‖ ^ 2 := by
      rw [zero_smul, mfderiv_riemannianExp_apply_zero, riemannianExp_zero,
        real_inner_self_eq_norm_sq]
    have hcont0 : ContinuousAt (fun t : ℝ ↦
        ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w,
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w⟫_ℝ) 0 :=
      (hcont_inner.continuousAt ((isOpen_expDomain p).mem_nhds (by
        rw [zero_smul]; exact zero_mem_expDomain p))).comp
        (continuous_id.smul continuous_const).continuousAt
    have heq : (fun t : ℝ ↦
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2) =
        fun t : ℝ ↦ ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w,
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w⟫_ℝ :=
      funext fun t ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq, ← h0]
    exact hcont0.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_t : Tendsto (fun t : ℝ ↦ (modelSine K t / t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_modelSine_div_zero K).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow 2
  have hdiv : Tendsto (fun t : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2 /
        (modelSine K t / t) ^ 2) (𝓝[>] 0) (𝓝 (‖w‖ ^ 2 / 1)) :=
    hnorm_t.div hsin_t one_ne_zero
  have h0eq : riemannianExp I M p ((0 : ℝ) • v) = p := by rw [zero_smul, riemannianExp_zero]
  have hnorm_w : ‖alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← (tCastIso (I := I) h0eq).norm_map, tCastIso_apply]
  rw [div_one, ← hnorm_w] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (t • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
  have hJt : J t = L (t • w) := hJ_eq t (Ioo_subset_Icc_self ht)
  change ‖L w‖ ^ 2 / (modelSine K t / t) ^ 2 = ‖J t‖ ^ 2 / (modelSine K t) ^ 2
  rw [hJt, L.map_smul, norm_smul, Real.norm_of_nonneg ht.1.le,
    mul_pow, div_pow, div_div_eq_mul_div, mul_comm]

/-- **Rauch norm lower bound for normal Jacobi fields (`sec ≤ K`)**:
for any normal Jacobi field `J` along `γ(t) = exp_p(t • v)` (`‖v‖ = 1`) on `[0, r]` with
`J(0) = 0`, `⟨DJ(0), γ'(0)⟩ = 0`, radial sectional curvature `≤ K` on `(0, r)`, and `r < π / √K`
when `K > 0`, `modelSine K t * ‖DJ(0)‖ ≤ ‖J(t)‖` holds for all `t ∈ [0, r]`. -/
theorem modelSine_mul_norm_alongCurveWithin_zero_le_norm_of_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K)
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))}
    (hJ : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r))
    (hJ0 : J 0 = 0)
    (hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0,
      curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 r) :
    modelSine K t * ‖alongCurveWithin (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ≤ ‖J t‖ := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hJ0]
  have hmono := monotoneOn_norm_sq_div_modelSine_sq_of_sectionalCurvature_le
    hv hr hdom hk hK hJ hJ0 hDJ0_perp
  have hlim := tendsto_norm_sq_div_modelSine_sq_zero hr hdom K hJ hJ0
  have hle : ‖alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 r) 0‖ ^ 2 ≤
      ‖J t‖ ^ 2 / (modelSine K t) ^ 2 :=
    le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) fun s hs ↦
      hmono ⟨hs.1, hs.2.le.trans ht.2⟩ ⟨ht_pos, ht.2⟩ hs.2.le)
  have hs_pos : 0 < modelSine K t := modelSine_pos ht_pos fun hKpos ↦ ht.2.trans_lt (hk hKpos)
  rw [le_div_iff₀ (pow_pos hs_pos 2), ← mul_pow, mul_comm] at hle
  exact (sq_le_sq₀ (mul_nonneg hs_pos.le (norm_nonneg _)) (norm_nonneg _)).mp hle

/-- **No conjugate points under `sec ≤ K`**: along `γ(s) = exp_p(s • v)` (`‖v‖ = 1`) with
radial sectional curvature `≤ K` on `(0, r)` and `r < π / √K` when `K > 0`, no `b ∈ (0, r]` is
conjugate to `0`. -/
theorem not_isConjugateOn_of_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ}
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K)
    {b : ℝ} (hb : b ∈ Ioc 0 r) :
    ¬ IsConjugateOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 b) 0 b := by
  intro hconj
  obtain ⟨_, _, _, J, hJ, hJ0, hJb, t, ht, hJt⟩ := isConjugateOn_iff.mp hconj
  have hsub : Icc 0 b ⊆ geodesicInterval I M p v :=
    (Icc_subset_Icc le_rfl hb.2).trans (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom))
  have hb_dom : b • v ∈ expDomain I M p :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub (right_mem_Icc.mpr hb.1.le))
  have hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 b) 0,
    curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 b) 0⟫_ℝ = 0 := by
    have haff := hJ.inner_curveVelocityWithin_eq isPreconnected_Icc (left_mem_Icc.mpr hb.1.le)
      (right_mem_Icc.mpr hb.1.le)
    rw [hJ0, hJb, inner_zero_left, inner_zero_left, zero_add, sub_zero] at haff
    exact (mul_eq_zero.mp haff.symm).resolve_left hb.1.ne'
  have hle := modelSine_mul_norm_alongCurveWithin_zero_le_norm_of_sectionalCurvature_le
    hv hb.1 hb_dom (fun hKpos ↦ hb.2.trans_lt (hk hKpos))
    (fun s hs ↦ hK s ⟨hs.1, hs.2.trans_le hb.2⟩) hJ hJ0 hDJ0_perp (right_mem_Icc.mpr hb.1.le)
  rw [hJb, norm_zero] at hle
  have hs_pos : 0 < modelSine K b := modelSine_pos hb.1 fun hKpos ↦ hb.2.trans_lt (hk hKpos)
  have hDJ0_zero : alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v)) J (Icc 0 b) 0 = 0 :=
    norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hs_pos) (norm_nonneg _))
  exact hJt (hJ.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero isPreconnected_Icc
    (left_mem_Icc.mpr hb.1.le) hJ0 hDJ0_zero ht)

/-- **Injectivity of `d(exp_p)_(r • v)` under `sec ≤ K`**: along `γ(s) = exp_p(s • v)` (`‖v‖ = 1`)
with radial sectional curvature `≤ K` on `(0, r)` and `r < π / √K` when `K > 0`, `d(exp_p)_(r • v)`
is injective. -/
theorem injective_mfderiv_riemannianExp_of_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)) := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  exact (isConjugateOn_iff_not_injective_mfderiv_riemannianExp
    (isGeodesicCurveOn_expRay hr hdom) isPreconnected_Icc hsub
    (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.ne').not_left.mp
    (not_isConjugateOn_of_sectionalCurvature_le hv hdom hk hK ⟨hr, le_rfl⟩)

/-- **First conjugate time lower bound under `sec ≤ K`**: if radial sectional curvature along
`γ(t) = exp_p(t • v)` (`‖v‖ = 1`) is `≤ K` on `(0, r)` with `r • v ∈ expDomain I M p` and
`r < π / √K` when `K > 0`, then `ENNReal.ofReal r < firstConjugateTime I M p v`. -/
theorem lt_firstConjugateTime_of_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K) :
    ENNReal.ofReal r < firstConjugateTime I M p v := by
  have hle : ENNReal.ofReal r ≤ firstConjugateTime I M p v := by
    rw [firstConjugateTime_def]
    refine le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    by_contra! htr
    exact not_isConjugateOn_of_sectionalCurvature_le hv hdom hk hK ⟨ht_pos, htr.le⟩ hconj
  exact lt_firstConjugateTime_of_le_of_injective_mfderiv hr hdom hle
    (injective_mfderiv_riemannianExp_of_sectionalCurvature_le hv hr hdom hk hK)

/-- **Rauch comparison theorem for `d(exp_p)_{t • v}(t • w)`**: for `w ⊥ v` (`‖v‖ = 1`),
`r • v ∈ expDomain I M p`, radial sectional curvature `≤ K` on `(0, r)`, and `r < π / √K` when
`K > 0`, `modelSine K t * ‖w‖ ≤ ‖d(exp_p)_{t • v}(t • w)‖` for all `t ∈ [0, r]`. -/
theorem modelSine_mul_norm_le_norm_mfderiv_riemannianExp_smul_of_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K)
    {w : TangentSpace I p} (hw : ⟪w, v⟫_ℝ = 0) {t : ℝ} (ht : t ∈ Icc 0 r) :
    modelSine K t * ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)‖ := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let J : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w)
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hJ_geo := isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (I := I) p v w
  have hJ : IsJacobiFieldOn I γ J (Icc 0 r) := hJ_geo.mono (uniqueDiffOn_Icc hr) hsub
  have hJ0 : J 0 = 0 := by
    let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul T (0 : ℝ) (w : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  have hDJ0 : alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) 0 = w := by
    rw [hJ_geo.alongCurveWithin_subset (uniqueDiffOn_Icc hr 0 (left_mem_Icc.mpr hr.le)) hsub
      (left_mem_Icc.mpr hr.le)]
    exact alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v w
  have hvel0 : (curveVelocityWithin I γ (Icc 0 r) 0 : TangentSpace I p) = v := by
    rw [curveVelocityWithin_expRay hr hdom (left_mem_Icc.mpr hr.le), zero_smul]
    exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hγ0 : γ 0 = p := by simp [γ]
  have hDJ0_perp : ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) 0,
      curveVelocityWithin I γ (Icc 0 r) 0⟫_ℝ = 0 := by
    rw [← (tCastIso (I := I) hγ0).inner_map_map, tCastIso_apply, tCastIso_apply, hDJ0, hvel0, hw]
  have hmain := modelSine_mul_norm_alongCurveWithin_zero_le_norm_of_sectionalCurvature_le
    hv hr hdom hk hK hJ hJ0 hDJ0_perp ht
  rwa [show ‖alongCurveWithin (leviCivitaConnection I M) γ J (Icc 0 r) 0‖ = ‖w‖ from by
    rw [← (tCastIso (I := I) hγ0).norm_map, tCastIso_apply, hDJ0]] at hmain

/-- **Rauch differential comparison for orthogonal vectors**: under the same assumptions, for
`w ⊥ v` and `t ∈ (0, r]`, `(modelSine K t / t) * ‖w‖ ≤ ‖d(exp_p)_{t • v}(w)‖`. -/
theorem modelSine_div_mul_norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_le
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K)
    {w : TangentSpace I p} (hw : ⟪w, v⟫_ℝ = 0) {t : ℝ} (ht : t ∈ Ioc 0 r) :
    (modelSine K t / t) * ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ := by
  have h1 := modelSine_mul_norm_le_norm_mfderiv_riemannianExp_smul_of_sectionalCurvature_le
    hv hr hdom hk hK hw ⟨ht.1.le, ht.2⟩
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (t • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
  change (modelSine K t / t) * ‖w‖ ≤ ‖L w‖
  have hL : ‖L (t • w)‖ = t * ‖L w‖ := by
    rw [L.map_smul, norm_smul, Real.norm_of_nonneg ht.1.le]
  change modelSine K t * ‖w‖ ≤ ‖L (t • w)‖ at h1
  rw [hL] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ ht.1, mul_comm ‖L w‖ t]
  exact h1

/-- **Global expansion of `d(exp_p)_z` under `sec ≤ K ≤ 0`**: if `z ∈ expDomain I M p` and radial
sectional curvatures along `t ↦ exp_p(t • (‖z‖⁻¹ • z))` are bounded above by `K ≤ 0`, then
`‖w‖ ≤ ‖d(exp_p)_z(w)‖` for every `w ∈ T_p M`. -/
theorem norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_le_zero
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {K : ℝ} (hK_nonpos : K ≤ 0)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K)
    (w : TangentSpace I p) :
    ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w‖ := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
  let p_rad := (ℝ ∙ v).starProjection w
  let w_perp := w - p_rad
  have hperp : ⟪w_perp, v⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self v)
  have hw_orth : ⟪p_rad, w_perp⟫_ℝ = 0 := by
    dsimp only [p_rad]
    rw [Submodule.starProjection_singleton, real_inner_smul_left,
      show ⟪v, w_perp⟫_ℝ = 0 from (real_inner_comm _ _).trans hperp, mul_zero]
  have hLw_orth : ⟪L p_rad, L w_perp⟫_ℝ = 0 := by
    dsimp only [p_rad]
    rw [Submodule.starProjection_singleton, L.map_smul, real_inner_smul_left]
    have hga := inner_mfderiv_riemannianExp_radial_angular (p := p) (v := v) (w := w_perp)
      (r := r) hdom (real_inner_comm w_perp v ▸ hperp)
    change ⟪L v, L (r • w_perp)⟫_ℝ = 0 at hga
    rw [L.map_smul, real_inner_smul_right] at hga
    rw [(mul_eq_zero.mp hga).resolve_left hr.ne', mul_zero]
  have hrad_norm : ‖L p_rad‖ = ‖p_rad‖ := by
    dsimp only [p_rad]
    rw [Submodule.starProjection_singleton, L.map_smul, norm_smul, norm_smul,
      show ‖L v‖ = 1 from by
        nlinarith [norm_nonneg (L v),
          show ‖L v‖ ^ 2 = 1 from by
            rw [← real_inner_self_eq_norm_sq]
            exact inner_mfderiv_riemannianExp_unit_radial hdom hv],
      hv]
  have hr_le_sin : r ≤ modelSine K r := by
    by_cases hK0 : K = 0
    · simp [hK0]
    · have hKn : K < 0 := lt_of_le_of_ne hK_nonpos hK0
      have hs : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hKn)
      have hmono_sinh : Monotone (fun x : ℝ ↦ Real.sinh x - x) :=
        monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) fun x ↦ by
          have hd : HasDerivAt (fun y : ℝ ↦ Real.sinh y - y) (Real.cosh x - 1) x :=
            (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
          rw [hd.deriv]
          linarith [Real.one_le_cosh x]
      have hle_sinh : Real.sqrt (-K) * r ≤ Real.sinh (Real.sqrt (-K) * r) := by
        have := hmono_sinh (mul_nonneg hs.le hr.le)
        simpa using this
      rw [modelSine_of_neg hKn, le_div_iff₀ hs, mul_comm]
      exact hle_sinh
  have hperp_le : ‖w_perp‖ ≤ ‖L w_perp‖ := by
    have h1 := modelSine_div_mul_norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_le
      hv hr hdom (fun h ↦ absurd h hK_nonpos.not_gt) hK hperp ⟨hr, le_rfl⟩
    have hratio : 1 ≤ modelSine K r / r := (one_le_div hr).mpr hr_le_sin
    exact (le_mul_of_one_le_left (norm_nonneg _) hratio).trans h1
  have hsq_w : ‖w‖ ^ 2 = ‖p_rad‖ ^ 2 + ‖w_perp‖ ^ 2 := by
    rw [show w = p_rad + w_perp from (add_sub_cancel p_rad w).symm]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hw_orth
  have hsq_Lw : ‖L w‖ ^ 2 = ‖L p_rad‖ ^ 2 + ‖L w_perp‖ ^ 2 := by
    rw [show w = p_rad + w_perp from (add_sub_cancel p_rad w).symm, L.map_add]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hLw_orth
  have hsq_le : ‖w‖ ^ 2 ≤ ‖L w‖ ^ 2 := by
    rw [hsq_w, hsq_Lw, hrad_norm]
    gcongr
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

end JacobiAndRauch

section CompleteConjugateRadius

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Conjugate radius lower bound under `sec ≤ K`**: on a complete boundaryless smooth
Riemannian manifold with `sec ≤ K`, `ENNReal.ofReal (π / √K) ≤ conjugateRadius I M`. -/
theorem pi_div_sqrt_le_conjugateRadius_of_sectionalCurvature_le
    {K : ℝ}
    (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ K) :
    ENNReal.ofReal (Real.pi / Real.sqrt K) ≤ conjugateRadius I M := by
  rw [conjugateRadius_def]
  refine le_iInf₂ fun p v ↦ le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  by_contra! ht_lt
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  exact not_isConjugateOn_of_sectionalCurvature_le (p := p) (v := v.val) hv
    (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _) (fun _ ↦ ht_lt)
    (fun s _ u hli ↦ hK _ u _ hli) ⟨ht_pos, le_rfl⟩ hconj

/-- **Hadamard–Cartan non-conjugacy under `sec ≤ 0`**: on a complete boundaryless smooth
Riemannian manifold with `sec ≤ K ≤ 0`, `conjugateRadius I M = ⊤`. -/
theorem conjugateRadius_eq_top_of_sectionalCurvature_le_zero
    {K : ℝ} (hK_nonpos : K ≤ 0)
    (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ K) :
    conjugateRadius I M = ⊤ := by
  rw [conjugateRadius_def, iInf₂_eq_top]
  intro p v
  rw [firstConjugateTime_def, iInf₂_eq_top]
  intro t ⟨ht_pos, hconj⟩
  exfalso
  exact not_isConjugateOn_of_sectionalCurvature_le (p := p) (v := v.val)
    (mem_sphere_zero_iff_norm.mp v.property)
    (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _)
    (fun h ↦ absurd h hK_nonpos.not_gt) (fun s _ u hli ↦ hK _ u _ hli) ⟨ht_pos, le_rfl⟩ hconj

end CompleteConjugateRadius

/-! ### 2. Geodesic Sphere Mean Curvature and Radial Area Density Lower Bounds -/

section MeanCurvatureAndDensity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Günther geodesic-sphere mean curvature lower bound (`sec ≤ K`)**:
if radial sectional curvature along `γ(t) = exp_p(t • v)` (`‖v‖ = 1`) is `≤ K` on `(0, r)` with
`r • v ∈ expDomain I M p` and `r < π / √K` when `K > 0`, then in dimension `n ≥ 1`,
`(n - 1) * modelCotangent K r ≤ geodesicSphereMeanCurvature I M p v r`. -/
theorem modelCotangent_mul_le_geodesicSphereMeanCurvature_of_sectionalCurvature_le
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K) :
    ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent K r ≤
      geodesicSphereMeanCurvature I M p v r := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) := isGeodesicCurveOn_expRay hr hdom
  have hlt : ENNReal.ofReal r < firstConjugateTime I M p v :=
    lt_firstConjugateTime_of_sectionalCurvature_le hv hr hdom hk hK
  let m := Module.finrank ℝ E - 1
  have hγ0 : γ 0 = p := by simp [γ]
  let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Icc 0 r) 0
  have hv₀_eq : tCastIso (I := I) hγ0 v₀ = v := by
    rw [tCastIso_apply]
    change (curveVelocityWithin I γ (Icc 0 r) 0 : TangentSpace I p) = v
    rw [curveVelocityWithin_expRay hr hdom (left_mem_Icc.mpr hr.le), zero_smul]
    exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [← (tCastIso (I := I) hγ0).norm_map, hv₀_eq, hv]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 := finrank_span_singleton hv₀_ne
    have h3 := TauCeti.finrank_tangentSpace (I := I) (γ 0)
    omega
  let bOrth : OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ {v₀})ᗮ :=
    (stdOrthonormalBasis ℝ (Submodule.span ℝ {v₀})ᗮ).reindex (finCongr hfin_orth)
  let E_r : Fin m → TangentSpace I (γ r) := fun i ↦
    geodesicParallelSection hγ hr.le (bOrth i).val r
  have hE_orth : Orthonormal ℝ E_r := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsq : ‖E_r i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪geodesicParallelSection hγ hr.le (bOrth i).val r,
          geodesicParallelSection hγ hr.le (bOrth i).val r⟫_ℝ = 1
        rw [inner_geodesicParallelSection hγ hr.le (bOrth i).val (bOrth i).val
          (right_mem_Icc.mpr hr.le), real_inner_self_eq_norm_sq,
          show ‖(bOrth i : TangentSpace I (γ 0))‖ = 1 from bOrth.orthonormal.1 i, one_pow]
      nlinarith [norm_nonneg (E_r i)]
    · change ⟪geodesicParallelSection hγ hr.le (bOrth i).val r,
        geodesicParallelSection hγ hr.le (bOrth j).val r⟫_ℝ = 0
      rw [inner_geodesicParallelSection hγ hr.le (bOrth i).val (bOrth j).val
        (right_mem_Icc.mpr hr.le)]
      exact bOrth.orthonormal.2 hij
  have hE_perp : ∀ i, ⟪E_r i, curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0 := fun i ↦ by
    have hvr := geodesicParallelSection_curveVelocityWithin hγ hr.le (right_mem_Icc.mpr hr.le)
    change ⟪geodesicParallelSection hγ hr.le (bOrth i).val r,
      curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0
    rw [← hvr, inner_geodesicParallelSection hγ hr.le (bOrth i).val v₀ (right_mem_Icc.mpr hr.le),
      real_inner_comm]
    exact (bOrth i).property v₀ (Submodule.mem_span_singleton_self v₀)
  choose Y hY_jac hY0 hYr _ using fun i : Fin m ↦
    exists_isJacobiFieldOn_of_lt_firstConjugateTime hr hdom hlt (E_r i)
  have hH := geodesicSphereMeanCurvature_eq_sum_geodesicIndexForm hv hr hdom hlt hdim
    (Fintype.card_fin m) E_r hE_orth hE_perp Y hY_jac hY0 hYr
  rw [hH]
  have hterm : ∀ i : Fin m, modelCotangent K r ≤ geodesicIndexForm I γ (Y i) (Y i) 0 r := fun i ↦ by
    have hYi_perp_r : ⟪Y i r, curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0 := by
      rw [hYr i]; exact hE_perp i
    have hDYi0_perp : ⟪alongCurveWithin (leviCivitaConnection I M) γ (Y i) (Icc 0 r) 0,
        curveVelocityWithin I γ (Icc 0 r) 0⟫_ℝ = 0 := by
      have haff := (hY_jac i).inner_curveVelocityWithin_eq isPreconnected_Icc
        (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
      rw [hY0 i, hYi_perp_r, inner_zero_left, zero_add, sub_zero] at haff
      exact (mul_eq_zero.mp haff.symm).resolve_left hr.ne'
    have hperp_all : ∀ t ∈ Icc 0 r, ⟪Y i t, curveVelocityWithin I γ (Icc 0 r) t⟫_ℝ = 0 :=
      ((hY_jac i).forall_inner_curveVelocityWithin_eq_zero_iff isPreconnected_Icc
        (left_mem_Icc.mpr hr.le)).mpr ⟨by simp [hY0 i], hDYi0_perp⟩
    have hcot := (hY_jac i).curvatureCotangent_mul_norm_sq_le_inner_alongCurveWithin_self
      hr.le subset_rfl (hY0 i) (fun hKpos ↦ by rw [sub_zero]; exact hk hKpos)
      fun t ht ↦ curvatureTensor_le_of_radial_sectionalCurvature_le hv hr hdom hK ht
        (hperp_all t (Ioo_subset_Icc_self ht))
    have hnorm_Yir : ‖Y i r‖ = 1 := by rw [hYr i]; exact hE_orth.1 i
    rw [sub_zero, hnorm_Yir, one_pow, mul_one, ← modelCotangent_eq_curvatureCotangent] at hcot
    have hind := (hY_jac i).geodesicIndexForm_eq_sub hr.le
      ((hY_jac i).contMDiffOn.of_le (by norm_num))
    rw [hY0 i, inner_zero_right, sub_zero] at hind
    exact hind ▸ hcot
  calc ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent K r
      = ∑ _i : Fin m, modelCotangent K r := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          show (m : ℝ) = (Module.finrank ℝ E : ℝ) - 1 by
            dsimp [m]; rw [Nat.cast_sub hdim, Nat.cast_one]]
    _ ≤ ∑ i : Fin m, geodesicIndexForm I γ (Y i) (Y i) 0 r :=
        Finset.sum_le_sum fun i _ ↦ hterm i

/-- **Günther monotonicity of `𝒜_p(v, t) / s_K(t)^(n - 1)` under `sec ≤ K`**:
the ratio `t ↦ radialAreaDensity I M p v t / (modelSine K t) ^ (n - 1)` is nondecreasing on
`(0, r]` whenever radial sectional curvature along `γ(t) = exp_p(t • v)` (`‖v‖ = 1`) is `≤ K`
on `(0, r)` with `r • v ∈ expDomain I M p` and `r < π / √K` when `K > 0`. -/
theorem monotoneOn_radialAreaDensity_div_modelSine_pow_of_sectionalCurvature_le
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K) :
    MonotoneOn (fun t ↦ radialAreaDensity I M p v t / (modelSine K t) ^ (Module.finrank ℝ E - 1))
      (Ioc 0 r) := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hlt_r : ENNReal.ofReal r < firstConjugateTime I M p v :=
    lt_firstConjugateTime_of_sectionalCurvature_le hv hr hdom hk hK
  let f : ℝ → ℝ := fun t ↦ radialAreaDensity I M p v t / (modelSine K t) ^ (Module.finrank ℝ E - 1)
  let lf : ℝ → ℝ := fun t ↦ Real.log (f t)
  have hpos : ∀ t ∈ Ioc 0 r, 0 < modelSine K t ∧ 0 < radialAreaDensity I M p v t := fun t ht ↦ by
    have ht_dom : t • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩)
    have ht_lt : ENNReal.ofReal t < firstConjugateTime I M p v :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt_r
    exact ⟨modelSine_pos ht.1 fun hKpos ↦ ht.2.trans_lt (hk hKpos),
      radialAreaDensity_pos_of_lt_firstConjugateTime ht.1 ht_dom ht_lt⟩
  have hderiv : ∀ t ∈ Ioc 0 r, HasDerivAt lf
      (geodesicSphereMeanCurvature I M p v t -
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent K t) t := fun t ht ↦ by
    have ht_dom : t • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩)
    have ht_lt : ENNReal.ofReal t < firstConjugateTime I M p v :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt_r
    have hlogA := hasDerivAt_log_radialAreaDensity hv ht.1 ht_dom ht_lt hdim
    have hlogS : HasDerivAt (fun s ↦ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (modelSine K s))
        (((Module.finrank ℝ E : ℝ) - 1) * modelCotangent K t) t := by
      convert ((hasDerivAt_modelSine K t).log (hpos t ht).1.ne').const_mul
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) using 1
      rw [Nat.cast_sub hdim, Nat.cast_one]
      rfl
    have hev : lf =ᶠ[𝓝 t] fun s ↦ Real.log (radialAreaDensity I M p v s) -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (modelSine K s) := by
      have hev_sin : ∀ᶠ s in 𝓝 t, 0 < modelSine K s :=
        (continuous_modelSine K).continuousAt.eventually (Ioi_mem_nhds (hpos t ht).1)
      have hev_rad : ∀ᶠ s in 𝓝 t, 0 < radialAreaDensity I M p v s := by
        let e := tangentEquivEuclidean (I := I) p
        have hcont_nd : ContinuousAt (fun s : ℝ ↦
            LinearMap.normDet (expDerivLM (I := I) p (e (s • e.symm v)))) t :=
          ((continuousOn_normDet_mfderiv_riemannianExp p).continuousAt
            (((isOpen_expDomain p).preimage e.continuous).mem_nhds
              (by rw [mem_preimage, map_smul, e.apply_symm_apply]; exact ht_dom))).comp
            (continuous_id.smul continuous_const).continuousAt
        have hcont_rad : ContinuousAt (fun s : ℝ ↦ radialAreaDensity I M p v s) t :=
          ((continuous_pow (Module.finrank ℝ E - 1)).continuousAt.mul hcont_nd).congr
            (Eventually.of_forall fun s ↦ by
              change s ^ (Module.finrank ℝ E - 1) * LinearMap.normDet
                (expDerivLM (I := I) p (e (s • e.symm v))) = radialAreaDensity I M p v s
              rw [radialAreaDensity_def, map_smul, e.apply_symm_apply]; rfl)
        exact hcont_rad.eventually (Ioi_mem_nhds (hpos t ht).2)
      filter_upwards [hev_sin, hev_rad] with s hs_sin hs_rad
      simp only [lf, f]
      rw [Real.log_div hs_rad.ne' (pow_ne_zero _ hs_sin.ne'), Real.log_pow]
    exact (hlogA.sub hlogS).congr_of_eventuallyEq hev
  have hlf_mono : MonotoneOn lf (Ioc 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 r)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_oc : t ∈ Ioc 0 r := interior_subset ht
        rw [(hderiv t ht_oc).deriv]
        have ht_dom : t • v ∈ expDomain I M p :=
          mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht_oc.1.le, ht_oc.2⟩)
        exact sub_nonneg.mpr
          (modelCotangent_mul_le_geodesicSphereMeanCurvature_of_sectionalCurvature_le
            hdim hv ht_oc.1 ht_dom (fun hKpos ↦ ht_oc.2.trans_lt (hk hKpos))
            fun s hs ↦ hK s ⟨hs.1, hs.2.trans_le ht_oc.2⟩)
  intro a ha b hb hab
  change f a ≤ f b
  have ha_pos : 0 < f a := div_pos (hpos a ha).2 (pow_pos (hpos a ha).1 _)
  have hb_pos : 0 < f b := div_pos (hpos b hb).2 (pow_pos (hpos b hb).1 _)
  rw [← Real.exp_log ha_pos, ← Real.exp_log hb_pos]
  exact Real.exp_le_exp.mpr (hlf_mono ha hb hab)

/-- **Günther radial area density lower bound (`sec ≤ K`)**:
under the radial sectional curvature bound `sec ≤ K` along `γ(t) = exp_p(t • v)` (`‖v‖ = 1`) on
`(0, r)` with `r • v ∈ expDomain I M p` and `r < π / √K` when `K > 0`,
`(modelSine K r) ^ (n - 1) ≤ radialAreaDensity I M p v r` in every dimension `n ≥ 1`. -/
theorem modelSine_pow_le_radialAreaDensity_of_sectionalCurvature_le
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {K : ℝ} (hk : 0 < K → r < Real.pi / Real.sqrt K)
    (hK : ∀ t ∈ Ioo 0 r, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) ≤ K) :
    (modelSine K r) ^ (Module.finrank ℝ E - 1) ≤ radialAreaDensity I M p v r := by
  have hs_pos : 0 < modelSine K r := modelSine_pos hr hk
  have hmono := monotoneOn_radialAreaDensity_div_modelSine_pow_of_sectionalCurvature_le
    hdim hv hr hdom hk hK
  have hlim := tendsto_radialAreaDensity_div_modelSine_pow_zero p v K
  have h1 : 1 ≤ radialAreaDensity I M p v r / (modelSine K r) ^ (Module.finrank ℝ E - 1) :=
    le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun t ht ↦
      hmono ⟨ht.1, ht.2.le⟩ ⟨hr, le_rfl⟩ ht.2.le)
  exact (one_le_div (pow_pos hs_pos _)).mp h1

end MeanCurvatureAndDensity

/-! ### 3. Geodesic Ball Volume Comparison and Space-Form Exponential Estimate -/

section VolumeComparison

private theorem mul_exp_neg_le_sinh (u : ℝ) :
    u * Real.exp (-u) ≤ Real.sinh u := by
  have hexp : 2 * u + 1 ≤ Real.exp (2 * u) := Real.add_one_le_exp (2 * u)
  have h1 : 2 * u * Real.exp (-u) ≤ (Real.exp (2 * u) - 1) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos (-u)).le
  have h2 : (Real.exp (2 * u) - 1) * Real.exp (-u) = Real.exp u - Real.exp (-u) := by
    rw [sub_mul, ← Real.exp_add, one_mul, show 2 * u + -u = u by ring]
  rw [Real.sinh_eq]
  linarith

private theorem mul_exp_neg_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    u * Real.exp (-u) ≤ Real.sin u := by
  let φ : ℝ → ℝ := fun t ↦ Real.sin t * Real.exp t - t
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((Real.cos t + Real.sin t) * Real.exp t - 1) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_exp t)).sub (hasDerivAt_id t)
    exact h1.congr_deriv (by ring)
  have hmono : MonotoneOn φ (Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_cc : t ∈ Icc 0 (Real.pi / 2) := interior_subset ht
        rw [(hderiv t).deriv]
        have hsin : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht_cc.1 (ht_cc.2.trans (by linarith [Real.pi_pos]))
        have hcos : 0 ≤ Real.cos t :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht_cc.1], ht_cc.2⟩
        have hsq1 : 1 ^ 2 ≤ (Real.cos t + Real.sin t) ^ 2 := by
          rw [one_pow, add_sq]
          linarith [Real.cos_sq_add_sin_sq t, mul_nonneg hcos hsin]
        have hsum1 : 1 ≤ Real.cos t + Real.sin t :=
          (sq_le_sq₀ zero_le_one (add_nonneg hcos hsin)).mp hsq1
        have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht_cc.1
        nlinarith
  have hφ : 0 ≤ φ u := by
    have h0 : φ 0 = 0 := by simp [φ]
    rw [← h0]
    exact hmono (left_mem_Icc.mpr (by positivity)) ⟨hu0, hupi⟩ hu0
  have hmul : 0 ≤ φ u * Real.exp (-u) := mul_nonneg hφ (Real.exp_pos (-u)).le
  dsimp only [φ] at hmul
  rw [sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  linarith

private theorem mul_exp_neg_antitoneOn :
    AntitoneOn (fun t : ℝ ↦ t * Real.exp (-t)) (Ici 1) := by
  let ψ : ℝ → ℝ := fun t ↦ t * Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt ψ ((1 - t) * Real.exp (-t)) t := fun t ↦ by
    have h1 := (hasDerivAt_id' t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    exact h1.congr_deriv (by simp only [Function.comp_apply]; ring)
  exact antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht1 : (1 : ℝ) ≤ t := interior_subset ht
      rw [(hderiv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos (-t)).le

/-- The Euclidean unit-ball volume `vol(B¹(ℝ^d))` equals `unitSphereVolume d / d` for `d ≥ 1`. -/
theorem unitSphereVolume_div_eq_volume_ball {d : ℕ} (hd : 1 ≤ d) :
    unitSphereVolume d / (d : ℝ) =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := modelBallVolume_zero_curvature hd zero_le_one
  rw [modelBallVolume_def, modelBallRadius_of_nonpos le_rfl zero_le_one] at h1
  have hint : ∫ r in (0 : ℝ)..1, (modelSine 0 r) ^ (d - 1) = (d : ℝ)⁻¹ := by
    simp_rw [modelSine_zero_left]
    rw [integral_pow, Nat.sub_add_cancel hd, one_pow, zero_pow (by omega), sub_zero,
      show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast Nat.sub_add_cancel hd,
      one_div]
  rw [hint] at h1
  simpa [div_eq_mul_inv] using h1

private theorem toSphere_univ_eq_ofReal_unitSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (unitSphereVolume n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.toSphere_apply_univ,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, finrank_euclideanSpace_fin,
    ← unitSphereVolume_div_eq_volume_ball hn, mul_div_cancel₀ _ hn0]

/-- **Universal exponential lower bound for space-form ball volumes**:
for all `1 ≤ d`, `K : ℝ`, and `0 ≤ r`,
`(unitSphereVolume d / d) * r ^ d * exp (-d √|K| r) ≤ modelBallVolume d K r`. -/
theorem mul_pow_exp_le_modelBallVolume {d : ℕ} (hd : 1 ≤ d) (K : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (unitSphereVolume d / (d : ℝ)) * r ^ d * Real.exp (-(d : ℝ) * Real.sqrt |K| * r) ≤
      modelBallVolume d K r := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rcases hr.eq_or_lt with rfl | hr_pos
  · have h0 : modelBallRadius K 0 = 0 := by
      rw [modelBallRadius_def]
      split_ifs with hK
      · simp [min_eq_left (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg K))]
      · exact max_self 0
    rw [zero_pow (by omega), modelBallVolume_def, h0]
    simp
  have hsmall : ∀ {r' : ℝ}, 0 < r' → (0 < K → r' ≤ Real.pi / (2 * Real.sqrt K)) →
      (unitSphereVolume d / (d : ℝ)) * r' ^ d * Real.exp (-(d : ℝ) * Real.sqrt |K| * r') ≤
        modelBallVolume d K r' := by
    intro r' hr'_pos hk_half
    have hrad : modelBallRadius K r' = r' := by
      by_cases hK : 0 < K
      · rw [modelBallRadius_of_pos hK hr'_pos.le, min_eq_left]
        refine (hk_half hK).trans ?_
        have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
        exact div_le_div_of_nonneg_left Real.pi_pos.le hs (by linarith)
      · exact modelBallRadius_of_nonpos (not_lt.mp hK) hr'_pos.le
    have hpoint : ∀ t ∈ Icc 0 r',
        t * Real.exp (-Real.sqrt |K| * r') ≤ modelSine K t := fun t ht ↦ by
      have hexp_mono : Real.exp (-Real.sqrt |K| * r') ≤ Real.exp (-Real.sqrt |K| * t) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg |K|, ht.2])
      have hmul_mono : t * Real.exp (-Real.sqrt |K| * r') ≤ t * Real.exp (-Real.sqrt |K| * t) :=
        mul_le_mul_of_nonneg_left hexp_mono ht.1
      refine hmul_mono.trans ?_
      by_cases hK_pos : 0 < K
      · have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
        rw [abs_of_pos hK_pos, modelSine_of_pos hK_pos, le_div_iff₀ hs]
        have hu_le : Real.sqrt K * t ≤ Real.pi / 2 := by
          have htr := mul_le_mul_of_nonneg_left (ht.2.trans (hk_half hK_pos)) hs.le
          have heq : Real.sqrt K * (Real.pi / (2 * Real.sqrt K)) = Real.pi / 2 := by
            field_simp [hs.ne']
          linarith
        have hsin := mul_exp_neg_le_sin (mul_nonneg hs.le ht.1) hu_le
        calc t * Real.exp (-Real.sqrt K * t) * Real.sqrt K
            = (Real.sqrt K * t) * Real.exp (-(Real.sqrt K * t)) := by rw [neg_mul]; ring
          _ ≤ Real.sin (Real.sqrt K * t) := hsin
      · by_cases hK_neg : K < 0
        · have hs : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK_neg)
          rw [abs_of_neg hK_neg, modelSine_of_neg hK_neg, le_div_iff₀ hs]
          have hsinh := mul_exp_neg_le_sinh (Real.sqrt (-K) * t)
          calc t * Real.exp (-Real.sqrt (-K) * t) * Real.sqrt (-K)
              = (Real.sqrt (-K) * t) * Real.exp (-(Real.sqrt (-K) * t)) := by rw [neg_mul]; ring
            _ ≤ Real.sinh (Real.sqrt (-K) * t) := hsinh
        · have hK0 : K = 0 := le_antisymm (not_lt.mp hK_pos) (not_lt.mp hK_neg)
          simp [hK0]
    have hint_pow : ∫ t in (0 : ℝ)..r',
        (t * Real.exp (-Real.sqrt |K| * r')) ^ (d - 1) ≤
        ∫ t in (0 : ℝ)..r', (modelSine K t) ^ (d - 1) := by
      refine intervalIntegral.integral_mono_on hr'_pos.le
        (((continuous_id.mul continuous_const).pow _).intervalIntegrable 0 r')
        (((continuous_modelSine K).pow _).intervalIntegrable 0 r') fun t ht ↦ ?_
      exact pow_le_pow_left₀ (mul_nonneg ht.1 (Real.exp_pos _).le) (hpoint t ht) _
    have hint_eval : ∫ t in (0 : ℝ)..r', (t * Real.exp (-Real.sqrt |K| * r')) ^ (d - 1) =
        (r' ^ d / (d : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ) * Real.sqrt |K| * r') := by
      have hfn : (fun t : ℝ ↦ (t * Real.exp (-Real.sqrt |K| * r')) ^ (d - 1)) =
          fun t : ℝ ↦ (Real.exp (-Real.sqrt |K| * r')) ^ (d - 1) * t ^ (d - 1) := by
        ext t; rw [mul_pow, mul_comm]
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hd,
        zero_pow (by omega), sub_zero,
        show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast Nat.sub_add_cancel hd,
        ← Real.exp_natCast_mul, mul_comm]
      congr 2
      ring
    have hexp_le : Real.exp (-(d : ℝ) * Real.sqrt |K| * r') ≤
        Real.exp (-((d - 1 : ℕ) : ℝ) * Real.sqrt |K| * r') := by
      refine Real.exp_le_exp.mpr ?_
      rw [Nat.cast_sub hd, Nat.cast_one]
      nlinarith [Real.sqrt_nonneg |K|, hr'_pos]
    calc (unitSphereVolume d / (d : ℝ)) * r' ^ d * Real.exp (-(d : ℝ) * Real.sqrt |K| * r')
        ≤ (unitSphereVolume d / (d : ℝ)) * r' ^ d *
            Real.exp (-((d - 1 : ℕ) : ℝ) * Real.sqrt |K| * r') := by
          gcongr
          exact mul_nonneg
            (div_nonneg (unitSphereVolume_nonneg d) hd_pos.le) (pow_nonneg hr'_pos.le d)
      _ = unitSphereVolume d * ((r' ^ d / (d : ℝ)) *
            Real.exp (-((d - 1 : ℕ) : ℝ) * Real.sqrt |K| * r')) := by ring
      _ = unitSphereVolume d * ∫ t in (0 : ℝ)..r',
            (t * Real.exp (-Real.sqrt |K| * r')) ^ (d - 1) := by rw [hint_eval]
      _ ≤ unitSphereVolume d * ∫ t in (0 : ℝ)..r', (modelSine K t) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hint_pow (unitSphereVolume_nonneg d)
      _ = modelBallVolume d K r' := by rw [modelBallVolume_def, hrad]
  by_cases hk_half : 0 < K → r ≤ Real.pi / (2 * Real.sqrt K)
  · exact hsmall hr_pos hk_half
  · push Not at hk_half
    obtain ⟨hK_pos, hr_gt⟩ := hk_half
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
    let r₀ : ℝ := Real.pi / (2 * Real.sqrt K)
    have hr₀_pos : 0 < r₀ := by positivity
    have h1_le_u0 : 1 ≤ Real.sqrt K * r₀ := by
      have heq : Real.sqrt K * r₀ = Real.pi / 2 := by dsimp [r₀]; field_simp [hs.ne']
      linarith [Real.two_le_pi]
    have hu0_le : Real.sqrt K * r₀ ≤ Real.sqrt K * r :=
      mul_le_mul_of_nonneg_left hr_gt.le hs.le
    have hanti := mul_exp_neg_antitoneOn h1_le_u0 (h1_le_u0.trans hu0_le) hu0_le
    have hr_exp_le : r * Real.exp (-Real.sqrt K * r) ≤ r₀ * Real.exp (-Real.sqrt K * r₀) := by
      have h1 : Real.sqrt K * (r * Real.exp (-Real.sqrt K * r)) ≤
          Real.sqrt K * (r₀ * Real.exp (-Real.sqrt K * r₀)) := by
        simpa [mul_assoc, neg_mul] using hanti
      exact le_of_mul_le_mul_left h1 hs
    have hpow_le : r ^ d * Real.exp (-(d : ℝ) * Real.sqrt |K| * r) ≤
        r₀ ^ d * Real.exp (-(d : ℝ) * Real.sqrt |K| * r₀) := by
      have hpow' : (r * Real.exp (-Real.sqrt K * r)) ^ d ≤
          (r₀ * Real.exp (-Real.sqrt K * r₀)) ^ d :=
        pow_le_pow_left₀ (mul_nonneg hr_pos.le (Real.exp_pos _).le) hr_exp_le d
      rw [abs_of_pos hK_pos]
      rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        show (d : ℝ) * (-Real.sqrt K * r) = -(d : ℝ) * Real.sqrt K * r by ring,
        show (d : ℝ) * (-Real.sqrt K * r₀) = -(d : ℝ) * Real.sqrt K * r₀ by ring] at hpow'
      exact hpow'
    have hbase := hsmall hr₀_pos (fun _ ↦ le_rfl)
    calc (unitSphereVolume d / (d : ℝ)) * r ^ d * Real.exp (-(d : ℝ) * Real.sqrt |K| * r)
        ≤ (unitSphereVolume d / (d : ℝ)) * r₀ ^ d * Real.exp (-(d : ℝ) * Real.sqrt |K| * r₀) := by
          rw [mul_assoc _ (r ^ d), mul_assoc _ (r₀ ^ d)]
          exact mul_le_mul_of_nonneg_left hpow_le (div_nonneg (unitSphereVolume_nonneg d) hd_pos.le)
      _ ≤ modelBallVolume d K r₀ := hbase
      _ ≤ modelBallVolume d K r := modelBallVolume_mono_right hr₀_pos.le hr_gt.le

section CompleteBallVolume

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Günther geodesic ball volume comparison (`ℝ≥0∞` form)**: on a complete boundaryless smooth
Riemannian manifold of dimension `n ≥ 1` with `sec ≤ K`, for every `p : M` and
`0 ≤ R ≤ injectivityRadiusAt I M p`,
`ENNReal.ofReal (modelBallVolume n K R) ≤ TauCeti.riemannianVolume I M (Metric.ball p R)`. -/
theorem ofReal_modelBallVolume_le_riemannianVolume_ball (hdim : 1 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ K)
    (p : M) {R : ℝ} (hR : 0 ≤ R) (hinj : ENNReal.ofReal R ≤ injectivityRadiusAt I M p) :
    ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) K R) ≤
      TauCeti.riemannianVolume I M (Metric.ball p R) := by
  let e := tangentEquivEuclidean (I := I) p
  have hrad_nn : 0 ≤ modelBallRadius K R := by
    by_cases hKpos : 0 < K
    · rw [modelBallRadius_of_pos hKpos hR]
      exact le_min hR (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg K))
    · rw [modelBallRadius_of_nonpos (not_lt.mp hKpos) hR]
      exact hR
  have hrad_le : modelBallRadius K R ≤ R := by
    by_cases hKpos : 0 < K
    · rw [modelBallRadius_of_pos hKpos hR]
      exact min_le_left _ _
    · rw [modelBallRadius_of_nonpos (not_lt.mp hKpos) hR]
  rw [riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) hdim p R,
    modelBallVolume_def, ENNReal.ofReal_mul (unitSphereVolume_pos hdim).le,
    mul_comm, ← toSphere_univ_eq_ofReal_unitSphereVolume hdim, ← lintegral_const]
  refine lintegral_mono fun v ↦ ?_
  have hv : ‖e v.val‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.property]
  have hs_int : IntegrableOn (fun r : ℝ ↦ (modelSine K r) ^ (Module.finrank ℝ E - 1))
      (Ioc 0 (modelBallRadius K R)) volume :=
    (((continuous_modelSine K).pow (Module.finrank ℝ E - 1)).continuousOn.intervalIntegrable_of_Icc
      hrad_nn).1
  rw [intervalIntegral.integral_of_le hrad_nn, ofReal_integral_eq_lintegral_ofReal hs_int
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      pow_nonneg (modelSine_nonneg_of_le_modelBallRadius hr.1.le hr.2) _),
    ← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun r ↦ ?_
  by_cases hrm : r ∈ Ioo 0 (modelBallRadius K R)
  · have hr_pos : 0 < r := hrm.1
    have hrR : r < R := hrm.2.trans_le hrad_le
    have hcut : ENNReal.ofReal r < cutTime I M p (e v.val) :=
      ((ENNReal.ofReal_lt_ofReal_iff (hr_pos.trans hrR)).mpr hrR).trans_le
        (hinj.trans (injectivityRadiusAt_le_cutTime p hv))
    have hk : 0 < K → r < Real.pi / Real.sqrt K := fun hKpos ↦ by
      refine hrm.2.trans_le ?_
      rw [modelBallRadius_of_pos hKpos hR]
      exact min_le_right _ _
    have hden := modelSine_pow_le_radialAreaDensity_of_sectionalCurvature_le (I := I) (M := M)
      hdim hv hr_pos (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _) hk
      (fun t _ u hli ↦ hK _ u _ hli)
    rw [indicator_of_mem hrm, indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr_pos, hrR⟩),
      ite_eq_left hcut]
    exact ENNReal.ofReal_le_ofReal hden
  · rw [indicator_of_notMem hrm]
    exact bot_le

/-- **Günther geodesic ball volume comparison**: on a complete boundaryless smooth Riemannian
manifold of dimension `n ≥ 1` with `sec ≤ K`, for every `p : M` and
`0 ≤ R ≤ injectivityRadiusAt I M p`,
`modelBallVolume n K R ≤ (TauCeti.riemannianVolume I M).real (Metric.ball p R)`. -/
theorem modelBallVolume_le_riemannianVolume_ball (hdim : 1 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ K)
    (p : M) {R : ℝ} (hR : 0 ≤ R) (hinj : ENNReal.ofReal R ≤ injectivityRadiusAt I M p) :
    modelBallVolume (Module.finrank ℝ E) K R ≤
      (TauCeti.riemannianVolume I M).real (Metric.ball p R) := by
  have _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  exact (ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne).mp
    (ofReal_modelBallVolume_le_riemannianVolume_ball hdim hK p hR hinj)

/-- **Global injectivity-radius Günther comparison**: for `0 ≤ R ≤ injectivityRadius I M`,
`modelBallVolume n K R ≤ (TauCeti.riemannianVolume I M).real (Metric.ball p R)`. -/
theorem modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadius
    (hdim : 1 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ K)
    (p : M) {R : ℝ} (hR : 0 ≤ R) (hinj : ENNReal.ofReal R ≤ injectivityRadius I M) :
    modelBallVolume (Module.finrank ℝ E) K R ≤
      (TauCeti.riemannianVolume I M).real (Metric.ball p R) :=
  modelBallVolume_le_riemannianVolume_ball hdim hK p hR
    (hinj.trans (injectivityRadius_le_injectivityRadiusAt p))

/-- **Explicit exponential geodesic-ball volume lower bound**: under `sec ≤ K`, for every
`p : M` and `0 ≤ R ≤ injectivityRadiusAt I M p`,
`vol(B¹(ℝ^n)) * R^n * exp(-n √|K| R) ≤ Vol_g(B(p, R))`. -/
theorem volume_ball_mul_pow_exp_le_riemannianVolume_ball (hdim : 1 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ K)
    (p : M) {R : ℝ} (hR : 0 ≤ R) (hinj : ENNReal.ofReal R ≤ injectivityRadiusAt I M p) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)).toReal *
        R ^ Module.finrank ℝ E *
        Real.exp (-(Module.finrank ℝ E : ℝ) * Real.sqrt |K| * R) ≤
      (TauCeti.riemannianVolume I M).real (Metric.ball p R) := by
  rw [← unitSphereVolume_div_eq_volume_ball hdim]
  exact (mul_pow_exp_le_modelBallVolume hdim K hR).trans
    (modelBallVolume_le_riemannianVolume_ball hdim hK p hR hinj)

end CompleteBallVolume

end VolumeComparison

end Manifold

