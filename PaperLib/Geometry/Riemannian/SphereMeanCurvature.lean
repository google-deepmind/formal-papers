/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Rpow
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Jets

/-!
# Geodesic Sphere Mean Curvature

Develops the mean curvature of geodesic spheres along radial geodesics strictly before the first
conjugate time, proving positivity of the radial area density, the logarithmic derivative formula,
the index-form trace identity, the one-dimensional specialization, and joint continuity on the
non-conjugate tangent-bundle domain.

## Main declarations

* `TauCeti.Manifold.geodesicSphereMeanCurvature`,
  `TauCeti.Manifold.geodesicSphereMeanCurvature_def`: mean curvature of the geodesic sphere of
  radius `r` centered at `p` at `exp_p(r • v)`, defined as the radial logarithmic derivative of
  `radialAreaDensity`.
* `TauCeti.Manifold.modelSine_eq_curvatureSine`: identification of `modelSine` and `curvatureSine`.
* `TauCeti.Manifold.radialAreaDensity_eq_one_of_finrank_eq_one`,
  `TauCeti.Manifold.geodesicSphereMeanCurvature_eq_zero_of_finrank_eq_one`: one-dimensional
  specialization (`radialAreaDensity = 1`, `geodesicSphereMeanCurvature = 0`).
* `TauCeti.Manifold.radialAreaDensity_pos_of_lt_firstConjugateTime`: strict positivity of
  `radialAreaDensity` before the first conjugate time.
* `TauCeti.Manifold.hasDerivAt_log_radialAreaDensity_and_eq_sum_geodesicIndexForm`,
  `TauCeti.Manifold.hasDerivAt_log_radialAreaDensity`,
  `TauCeti.Manifold.geodesicSphereMeanCurvature_eq_sum_geodesicIndexForm`: differentiability of
  `t ↦ log (radialAreaDensity I M p v t)` and the index-form trace identity before the first
  conjugate time.
* `TauCeti.Manifold.continuousOn_geodesicSphereMeanCurvature`: joint continuity of
  `geodesicSphereMeanCurvature` on the non-conjugate unit tangent-bundle domain.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Matrix.Norms.Operator NNReal
  RealInnerProductSpace TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

section CastHelper

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def tCastIso {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

private theorem tCastIso_apply {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tCastIso (I := I) hq u = u := by subst hq; rfl

end CastHelper

section GeodesicSphereMeanCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The mean curvature of the geodesic sphere of radius `r` centered at `p` at the point
`exp_p(r • v)` in unit radial direction `v`, defined as the radial logarithmic derivative
`d/dt|_{t=r} log(radialAreaDensity I M p v t)`. -/
def geodesicSphereMeanCurvature (p : M) (v : TangentSpace I p) (r : ℝ) : ℝ :=
  deriv (fun t ↦ Real.log (radialAreaDensity I M p v t)) r

/-- Definitional formula for `geodesicSphereMeanCurvature`. -/
theorem geodesicSphereMeanCurvature_def (p : M) (v : TangentSpace I p) (r : ℝ) :
    geodesicSphereMeanCurvature I M p v r =
      deriv (fun t ↦ Real.log (radialAreaDensity I M p v t)) r :=
  rfl

private def expDerivLM (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

/-- `modelSine` and `curvatureSine` coincide for all curvature parameters and radii. -/
theorem modelSine_eq_curvatureSine (K r : ℝ) : modelSine K r = curvatureSine K r := by
  rcases lt_trichotomy 0 K with hK | rfl | hK
  · rw [modelSine_of_pos hK, curvatureSine_of_pos hK]
  · rw [modelSine_zero_left, curvatureSine_zero_left]
  · rw [modelSine_of_neg hK, curvatureSine_of_neg hK]

variable [I.Boundaryless]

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

/-- In dimension `1`, the radial area density along any unit-speed geodesic equals `1` on
`expDomain`. -/
theorem radialAreaDensity_eq_one_of_finrank_eq_one (hdim : Module.finrank ℝ E = 1)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hdom : r • v ∈ expDomain I M p) :
    radialAreaDensity I M p v r = 1 := by
  rw [radialAreaDensity_def, hdim, Nat.sub_self, pow_zero, one_mul]
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    expDerivLM (I := I) p (r • v)
  have hfin : Module.finrank ℝ (TangentSpace I p) = 1 := by
    rw [TauCeti.finrank_tangentSpace (I := I) p, hdim]
  have horth : Orthonormal ℝ (fun _ : Fin 1 ↦ v) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, real_inner_self_eq_norm_sq, hv, one_pow]; simp
  let bRaw := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
    (by rw [Fintype.card_fin, hfin])
  let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace I p) :=
    bRaw.toOrthonormalBasis (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth)
  have hb0 : b 0 = v := by
    rw [show b 0 = bRaw 0 from congrFun (Basis.coe_toOrthonormalBasis _ _) 0]
    simp [bRaw]
  have hsq : T.normDet ^ 2 = 1 := by
    have h1 := LinearMap.normDet_sq_eq_det_gram T b
    simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.det_fin_one, Matrix.gram_apply, hb0] at h1
    rw [h1]
    exact inner_mfderiv_riemannianExp_unit_radial hdom hv
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg T) zero_le_one).mp (by simpa using hsq)

/-- In dimension `1`, the geodesic sphere mean curvature vanishes on `expDomain`. -/
theorem geodesicSphereMeanCurvature_eq_zero_of_finrank_eq_one (hdim : Module.finrank ℝ E = 1)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hdom : r • v ∈ expDomain I M p) :
    geodesicSphereMeanCurvature I M p v r = 0 := by
  rw [geodesicSphereMeanCurvature_def]
  have hev : (fun t ↦ Real.log (radialAreaDensity I M p v t)) =ᶠ[𝓝 r] (fun _ ↦ (0 : ℝ)) := by
    have hopen : IsOpen {t : ℝ | t • v ∈ expDomain I M p} :=
      (isOpen_expDomain p).preimage (continuous_id.smul continuous_const)
    filter_upwards [hopen.mem_nhds hdom] with t ht
    rw [radialAreaDensity_eq_one_of_finrank_eq_one hdim hv ht, Real.log_one]
  rw [hev.deriv_eq, deriv_const]

/-- Along a geodesic before the first conjugate time, the radial area density is strictly
positive. -/
theorem radialAreaDensity_pos_of_lt_firstConjugateTime {p : M} {v : TangentSpace I p}
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v) :
    0 < radialAreaDensity I M p v r := by
  rw [radialAreaDensity_def]
  have hinj := injective_mfderiv_riemannianExp_of_lt_firstConjugateTime hr hdom hlt
  have hnd : 0 < (expDerivLM (I := I) p (r • v)).normDet := by
    have hne : (expDerivLM (I := I) p (r • v)).normDet ≠ 0 := by
      have htfae := LinearMap.normDet_ne_zero_tfae (expDerivLM (I := I) p (r • v))
      exact (htfae.out 1 5).mpr hinj
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) hne.symm
  exact mul_pos (pow_pos hr _) hnd

/-- In an adapted parallel orthonormal frame `(E_none, E_some i)` along `γ(s) = exp_p(s • v)`,
the radial area density equals `|det A(r)|` without assuming completeness of `M`. -/
private theorem radialAreaDensity_eq_abs_det_adapted {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r' r : ℝ} (hr0 : 0 < r) (hrr' : r ≤ r')
    (hdom' : r' • v ∈ expDomain I M p)
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bp : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I p)) (hbp_none : bp none = v)
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • bp (some j)))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp none = 0) :
    radialAreaDensity I M p v r =
      |(Matrix.of fun i j : Fin m ↦
        (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp (some i)).det| := by
  subst hγ_def
  have hr'_nn : 0 ≤ r' := hr0.le.trans hrr'
  have hrI : r ∈ Icc 0 r' := ⟨hr0.le, hrr'⟩
  have hsub : Icc 0 r' ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom')
  have hdom : r • v ∈ expDomain I M p := mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub hrI)
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    expDerivLM (I := I) p (r • v)
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m ↦
    (frameCoord hγ hr'_nn bFull (J j) r).ofLp (some i)
  have hTJ : ∀ l : Fin m, T (bp (some l)) = r⁻¹ • J l r := fun l ↦ by
    rw [hJ_def l r]
    change T (bp (some l)) = r⁻¹ • T (r • bp (some l))
    rw [map_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  have hrv : ⟪T (bp none), T (bp none)⟫_ℝ = 1 := by
    rw [hbp_none]; exact inner_mfderiv_riemannianExp_unit_radial hdom hv
  have hgauss : ∀ j : Fin m, ⟪T (bp none), T (bp (some j))⟫_ℝ = 0 := fun j ↦ by
    rw [hbp_none, hTJ j, real_inner_smul_right, hJ_def j r]
    have h0 : ⟪bp none, bp (some j)⟫_ℝ = 0 := bp.orthonormal.2 (Option.some_ne_none j).symm
    rw [hbp_none] at h0
    have ha : ⟪T v, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
        (r • bp (some j))⟫_ℝ = 0 :=
      inner_mfderiv_riemannianExp_radial_angular hdom h0
    rw [ha, mul_zero]
  let G : Matrix (Option (Fin m)) (Option (Fin m)) ℝ :=
    Matrix.of fun k l ↦ match k, l with
      | none, none => (1 : ℝ) | none, some _ => 0 | some _, none => 0
      | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j
  have hG : Matrix.gram ℝ (fun k ↦ T (bp k)) = G := by
    ext k l; simp only [Matrix.gram_apply, G, Matrix.of_apply]
    cases k with
    | none => cases l with | none => exact hrv | some j => exact hgauss j
    | some i => cases l with
      | none => rw [real_inner_comm]; exact hgauss i
      | some j =>
        rw [hTJ i, hTJ j, real_inner_smul_left, real_inner_smul_right,
          ← inner_frameCoord hγ hr'_nn bFull (J i) (J j) hrI,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
        simp only [hJ_orth i, hJ_orth j, star_trivial, mul_zero, zero_add, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hblock_det : G.det = (r⁻¹ ^ 2) ^ m * A.det ^ 2 := by
    let eOpt : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
    rw [← Matrix.det_reindex_self eOpt.symm G, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eOpt,
      finSuccEquiv_zero, finSuccEquiv_succ, Fin.val_zero, pow_zero, one_mul, G,
      Matrix.of_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
    have hsubm : ((Matrix.of fun k l ↦ match k, l with
        | none, none => (1 : ℝ) | none, some _ => 0 | some _, none => 0
        | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j).submatrix
        (finSuccEquiv m) (finSuccEquiv m)).submatrix Fin.succ Fin.succ =
        (r⁻¹ ^ 2) • (Aᵀ * A) := by
      ext i j; simp [sq, mul_assoc]
    rw [hsubm, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsq_T : T.normDet ^ 2 = (Matrix.gram ℝ fun k ↦ T (bp k)).det := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using LinearMap.normDet_sq_eq_det_gram T bp
  have hsq : (radialAreaDensity I M p v r) ^ 2 = (|A.det|) ^ 2 := by
    rw [radialAreaDensity_def, ← hm, mul_pow]
    change (r ^ m) ^ 2 * T.normDet ^ 2 = |A.det| ^ 2
    rw [hsq_T, hG, hblock_det, sq_abs, ← mul_assoc, ← pow_mul, mul_comm m 2, pow_mul, ← mul_pow,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), one_pow, one_mul]
  exact (sq_eq_sq₀ (radialAreaDensity_nonneg p v hr0.le) (abs_nonneg _)).mp hsq

/-- Construct an adapted orthonormal basis `bFull : Option (Fin m) → T_{γ 0} M` with
`bFull none = γ'(0)` along a unit-speed geodesic `γ(s) = exp_p(s • v)`. -/
private theorem exists_adapted_frame {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r' : ℝ} (hr' : 0 < r') (hdom' : r' • v ∈ expDomain I M p)
    (hdim : 1 ≤ Module.finrank ℝ E)
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r')) :
    ∃ (bp : OrthonormalBasis (Option (Fin (Module.finrank ℝ E - 1))) ℝ (TangentSpace I p))
      (bFull : OrthonormalBasis (Option (Fin (Module.finrank ℝ E - 1))) ℝ (TangentSpace I (γ 0))),
      bp none = v ∧
      bFull none = curveVelocityWithin I γ (Icc 0 r') 0 ∧
      ∀ k, tCastIso (by simp [hγ_def]) (bFull k) = bp k := by
  subst hγ_def
  let m := Module.finrank ℝ E - 1
  have hγ0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  let e0 : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) ≃ₗᵢ[ℝ] TangentSpace I p :=
    tCastIso hγ0
  let v₀ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) :=
    curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r') 0
  have hv₀_eq : e0 v₀ = v := by
    have hv0' := curveVelocityWithin_expRay hr' hdom' (left_mem_Icc.mpr hr'.le)
    rw [tCastIso_apply hγ0 v₀]
    dsimp only [v₀]
    rw [hv0', zero_smul]
    exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hv₀_norm : ‖v₀‖ = 1 := by rw [← e0.norm_map, hv₀_eq, hv]
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 :=
      finrank_span_singleton (fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm)
    have h3 := TauCeti.finrank_tangentSpace (I := I) (riemannianExp I M p ((0 : ℝ) • v))
    omega
  let bOrth : OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ {v₀})ᗮ :=
    (stdOrthonormalBasis ℝ (Submodule.span ℝ {v₀})ᗮ).reindex (finCongr hfin_orth)
  let e_vec : Option (Fin m) → TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) :=
    Option.elim' v₀ (fun i ↦ (bOrth i).val)
  have horth_e : Orthonormal ℝ e_vec := ⟨fun k ↦ by
    cases k with | none => exact hv₀_norm | some i => exact bOrth.orthonormal.1 i,
    fun k l hkl ↦ by
      cases k with
      | none => cases l with
        | none => exact absurd rfl hkl
        | some j => exact (bOrth j).property v₀ (Submodule.mem_span_singleton_self v₀)
      | some i => cases l with
        | none =>
          rw [real_inner_comm]
          exact (bOrth i).property v₀ (Submodule.mem_span_singleton_self v₀)
        | some j => exact bOrth.orthonormal.2 (fun h ↦ hkl (congrArg some h))⟩
  let bFull_raw := basisOfLinearIndependentOfCardEqFinrank horth_e.linearIndependent (by
    rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I)]; omega)
  let bFull : OrthonormalBasis (Option (Fin m)) ℝ
      (TangentSpace I (riemannianExp I M p ((0 : ℝ) • v))) :=
    bFull_raw.toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth_e)
  have hbFull_eq : ∀ k, bFull k = e_vec k := fun k ↦ by
    rw [show bFull k = bFull_raw k from congrFun (Basis.coe_toOrthonormalBasis _ _) k]
    simp [bFull_raw]
  let bp : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I p) := bFull.map e0
  refine ⟨bp, bFull, ?_, ?_, fun k ↦ by simp [bp, e0]⟩
  · simp [bp, hbFull_eq, e_vec, hv₀_eq]
  · simp [hbFull_eq, e_vec, v₀]

/-- **Differentiability of `log (radialAreaDensity)` and index-form trace identity.**
Along a unit-speed geodesic `γ(t) = riemannianExp I M p (t • v)` strictly before the first
conjugate time (`0 < r`, `r • v ∈ expDomain I M p`,
`ENNReal.ofReal r < firstConjugateTime I M p v`),
the function `t ↦ Real.log (radialAreaDensity I M p v t)` is differentiable at `r` with derivative
`geodesicSphereMeanCurvature I M p v r`, which equals `∑ i, geodesicIndexForm I γ (Y i) (Y i) 0 r`
for the unique Jacobi fields `Y i` with `Y i 0 = 0` and `Y i r = E_i(r)` for any orthonormal basis
`E_i` of `(ℝ ∙ γ'(r))ᗮ`. -/
theorem hasDerivAt_log_radialAreaDensity_and_eq_sum_geodesicIndexForm
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (hdim : 1 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (E_r : ι → TangentSpace I (riemannianExp I M p (r • v)))
    (hEr_orth : Orthonormal ℝ E_r)
    (hEr_perp : ∀ i, ⟪E_r i, curveVelocityWithin I
      (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) r⟫_ℝ = 0)
    (Y : ι → ∀ s, TangentSpace I (riemannianExp I M p (s • v)))
    (hY : ∀ i, IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Icc 0 r))
    (hY0 : ∀ i, Y i 0 = 0) (hYr : ∀ i, Y i r = E_r i) :
    HasDerivAt (fun t ↦ Real.log (radialAreaDensity I M p v t))
      (geodesicSphereMeanCurvature I M p v r) r ∧
    geodesicSphereMeanCurvature I M p v r =
      ∑ i : ι, geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Y i) 0 r := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hsub_r : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hγ_r : IsGeodesicCurveOn I γ (Icc 0 r) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr) hsub_r
  -- Extend slightly past `r` inside the open set `expDomain` so `r ∈ Ioo 0 r'`.
  have hopen_t : IsOpen {t : ℝ | t • v ∈ expDomain I M p} :=
    (isOpen_expDomain p).preimage (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_t r hdom
  let r' : ℝ := r + δ / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr' : 0 < r' := hr.trans hrr'
  have hdom' : r' • v ∈ expDomain I M p :=
    hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, show r' - r = δ / 2 by ring,
      abs_of_pos (half_pos hδ_pos)]; linarith)
  have hsub' : Icc 0 r' ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom')
  have hγ' : IsGeodesicCurveOn I γ (Icc 0 r') :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr') hsub'
  let m : ℕ := Module.finrank ℝ E - 1
  obtain ⟨bp, bFull, hbp_none, hbFull_none, hbFull_cast⟩ :=
    exists_adapted_frame hv hr' hdom' hdim (rfl : γ = _) hγ'
  let w : Fin m → TangentSpace I p := fun j ↦ bp (some j)
  let J : Fin m → ∀ s, TangentSpace I (γ s) := fun j s ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w j)
  have hJ_geo : ∀ j, IsJacobiFieldOn I γ (J j) (geodesicInterval I M p v) := fun j ↦
    isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar p v (w j)
  have hJ' : ∀ j, IsJacobiFieldOn I γ (J j) (Icc 0 r') := fun j ↦
    (hJ_geo j).mono (uniqueDiffOn_Icc hr') hsub'
  have hJ_orth : ∀ j, ∀ s ∈ Icc 0 r',
      (frameCoord hγ' hr'.le bFull (J j) s).ofLp none = 0 := fun j s hs ↦ by
    simp only [frameCoord_apply, hbFull_none]
    rw [geodesicParallelSection_curveVelocityWithin hγ' hr'.le hs,
      curveVelocityWithin_expRay hr' hdom' hs]
    have h0 : ⟪v, w j⟫_ℝ = 0 := by
      rw [← hbp_none]; exact bp.orthonormal.2 (Option.some_ne_none j).symm
    exact inner_mfderiv_riemannianExp_radial_angular
      (mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub' hs)) h0
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦
    Matrix.of fun i j ↦ (frameCoord hγ' hr'.le bFull (J j) s).ofLp (some i)
  let B : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦
    Matrix.of fun i j ↦ (frameCoord hγ' hr'.le bFull
      (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r')) s).ofLp (some i)
  have hAd : HasDerivAt A (B r) r := by
    have hwi : HasDerivWithinAt A (B r) (Icc 0 r') r := by
      refine hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivWithinAt r
        (hasDerivWithinAt_frameCoord hr' hγ' bFull ((hJ' j).contMDiffOn.of_le (by norm_num))
          ⟨hr.le, hrr'.le⟩)
    exact hwi.hasDerivAt (Icc_mem_nhds hr hrr')
  have harea_near : (fun s ↦ radialAreaDensity I M p v s) =ᶠ[𝓝 r] fun s ↦ |(A s).det| := by
    filter_upwards [Ioo_mem_nhds hr hrr'] with s hs
    exact radialAreaDensity_eq_abs_det_adapted rfl hv hs.1 hs.2.le hdom' rfl hγ' bp hbp_none bFull
      J (fun _ _ ↦ rfl) (fun j ↦ hJ_orth j s (Ioo_subset_Icc_self hs))
  have hdet_ne : (A r).det ≠ 0 := by
    have hpos := radialAreaDensity_pos_of_lt_firstConjugateTime hr hdom hlt
    have heq : radialAreaDensity I M p v r = |(A r).det| := harea_near.self_of_nhds
    rw [heq] at hpos
    exact abs_pos.mp hpos
  have hderiv_abs : HasDerivAt (fun s ↦ |(A s).det|)
      ((B r * (A r)⁻¹).trace * |(A r).det|) r := by
    simpa only [Real.rpow_one, one_mul] using
      Matrix.hasDerivAt_abs_det_rpow (r := (1 : ℝ)) hAd hdet_ne
  have hderiv_log_A : HasDerivAt (fun s ↦ Real.log |(A s).det|) (B r * (A r)⁻¹).trace r := by
    have h := (Real.hasDerivAt_log (abs_pos.mpr hdet_ne).ne').comp r hderiv_abs
    refine h.congr_deriv ?_
    field_simp [(abs_pos.mpr hdet_ne).ne']
  have hderiv_log : HasDerivAt (fun t ↦ Real.log (radialAreaDensity I M p v t))
      (B r * (A r)⁻¹).trace r :=
    hderiv_log_A.congr_of_eventuallyEq (harea_near.mono fun s hs ↦ congrArg Real.log hs)
  have hH_eq_tr : geodesicSphereMeanCurvature I M p v r = (B r * (A r)⁻¹).trace := by
    rw [geodesicSphereMeanCurvature_def, hderiv_log.deriv]
  refine ⟨hH_eq_tr.symm ▸ hderiv_log, ?_⟩
  rw [hH_eq_tr]
  -- Now relate `(B r * (A r)⁻¹).trace` to `∑ i : ι, geodesicIndexForm I γ (Y i) (Y i) 0 r`.
  -- Express each `E_r i` in the parallel orthonormal frame `P k := bFull_parallel (some k)` at `r`.
  have hr_mem : r ∈ Icc 0 r' := ⟨hr.le, hrr'.le⟩
  let P : Fin m → TangentSpace I (γ r) := fun k ↦
    geodesicParallelSection hγ' hr'.le (bFull (some k)) r
  have hP_orth : Orthonormal ℝ P := by
    let b_r := bFull.map (geodesicParallelEquiv hγ' hr'.le hr_mem)
    exact ⟨fun k ↦ b_r.orthonormal.1 (some k),
      fun k l hkl ↦ b_r.orthonormal.2 (fun h ↦ hkl (Option.some.inj h))⟩
  have hEr_none : ∀ i : ι, ⟪E_r i, geodesicParallelSection hγ' hr'.le (bFull none) r⟫_ℝ = 0 :=
    fun i ↦ by
      rw [hbFull_none, geodesicParallelSection_curveVelocityWithin hγ' hr'.le hr_mem,
        curveVelocityWithin_expRay hr' hdom' hr_mem,
        ← curveVelocityWithin_expRay hr hdom (right_mem_Icc.mpr hr.le)]
      exact hEr_perp i
  let eι : ι ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j ↦ ⟪P k, E_r (eι.symm j)⟫_ℝ
  have hQTQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply]
    let b_r := bFull.map (geodesicParallelEquiv hγ' hr'.le hr_mem)
    have hinner := b_r.sum_inner_mul_inner (E_r (eι.symm j₁)) (E_r (eι.symm j₂))
    rw [Fintype.sum_option] at hinner
    have hnone : ⟪E_r (eι.symm j₁), b_r none⟫_ℝ = 0 := hEr_none (eι.symm j₁)
    rw [hnone, zero_mul, zero_add] at hinner
    have hsum : ∑ k : Fin m, ⟪P k, E_r (eι.symm j₁)⟫_ℝ * ⟪P k, E_r (eι.symm j₂)⟫_ℝ =
        ⟪E_r (eι.symm j₁), E_r (eι.symm j₂)⟫_ℝ := by
      rw [← hinner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, P]
      rw [real_inner_comm (E_r (eι.symm j₁))]
    rw [hsum]
    by_cases h : j₁ = j₂
    · subst h; rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, hEr_orth.1, one_pow]
    · rw [Matrix.one_apply_ne h]; exact hEr_orth.2 (fun heq ↦ h (eι.symm.injective heq))
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  -- For each `i : ι`, express `Y i` as `∑ l : Fin m, c i l • J l` on `[0, r]` where
  -- `c i = (A r)⁻¹ *ᵥ (col (eι i) of Q)`.
  have hY_idx : ∀ i : ι,
      geodesicIndexForm I γ (Y i) (Y i) 0 r =
        ((Qᵀ * (B r * (A r)⁻¹) * Q) (eι i) (eι i)) := fun i ↦ by
    let u : Fin m → ℝ := fun k ↦ Q k (eι i)
    let c : Fin m → ℝ := (A r)⁻¹ *ᵥ u
    let Z : ∀ s, TangentSpace I (γ s) := fun s ↦ ∑ l : Fin m, c l • J l s
    have hJ_r : ∀ l, IsJacobiFieldOn I γ (J l) (Icc 0 r) := fun l ↦
      (hJ_geo l).mono (uniqueDiffOn_Icc hr) hsub_r
    have hZ_jac : IsJacobiFieldOn I γ Z (Icc 0 r) := by
      have hsum : ∀ (S : Finset (Fin m)),
          IsJacobiFieldOn I γ (fun s ↦ ∑ l ∈ S, c l • J l s) (Icc 0 r) := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          simpa using isJacobiFieldOn_zero hγ_r
        | cons a S ha ih =>
          simpa only [Finset.sum_cons] using ((hJ_r a).const_smul (c a)).add ih
      exact hsum Finset.univ
    have hZ0 : Z 0 = 0 := Finset.sum_eq_zero fun l _ ↦ by
      have hJl0 : J l 0 = 0 := by
        let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
        exact (map_smul T (0 : ℝ) (w l : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
          (zero_smul ℝ _)
      rw [hJl0, smul_zero]
    have hZr : Z r = E_r i := by
      let b_r := bFull.map (geodesicParallelEquiv hγ' hr'.le hr_mem)
      apply b_r.repr.injective
      ext k
      simp only [OrthonormalBasis.repr_apply_apply]
      cases k with
      | none =>
        have h1 : ⟪b_r none, Z r⟫_ℝ = 0 := by
          simp only [Z, inner_sum, real_inner_smul_right]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have ho := hJ_orth l r hr_mem
          simp only [frameCoord_apply] at ho
          change c l * ⟪geodesicParallelSection hγ' hr'.le (bFull none) r, J l r⟫_ℝ = 0
          rw [ho, mul_zero]
        rw [h1, real_inner_comm]; exact (hEr_none i).symm
      | some k =>
        have h1 : ⟪b_r (some k), Z r⟫_ℝ = (A r *ᵥ c) k := by
          simp only [Z, inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, A,
            Matrix.of_apply, frameCoord_apply, b_r, OrthonormalBasis.map_apply,
            geodesicParallelEquiv_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [real_inner_comm, mul_comm]
        rw [h1, show A r *ᵥ c = u by
          simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
            (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]]
        simp only [u, Q, Matrix.of_apply, Equiv.symm_apply_apply, b_r,
          OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, P]
    have hYZ : EqOn (Y i) Z (Icc 0 r) :=
      eqOn_of_isJacobiFieldOn_eq_endpoints hr.le hr.ne
        (not_isConjugateOn_of_lt_firstConjugateTime hr hlt) (hY i) hZ_jac
        ((hY0 i).trans hZ0.symm) ((hYr i).trans hZr.symm)
    have hidx_eq : geodesicIndexForm I γ (Y i) (Y i) 0 r =
        geodesicIndexForm I γ Z Z 0 r := by
      rw [geodesicIndexForm_def, geodesicIndexForm_def, uIcc_of_le hr.le]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hr.le] at ht
      have hD_eq : alongCurveWithin (leviCivitaConnection I M) γ (Y i) (Icc 0 r) t =
          alongCurveWithin (leviCivitaConnection I M) γ Z (Icc 0 r) t :=
        alongCurveWithin_congr (leviCivitaConnection I M) γ (Y i)
          (mem_of_superset self_mem_nhdsWithin fun s hs ↦ hYZ hs) (hYZ ht)
      rw [hD_eq, hYZ ht]
    rw [hidx_eq, hZ_jac.geodesicIndexForm_eq_sub hr.le (hZ_jac.contMDiffOn.of_le (by norm_num)),
      hZ0, inner_zero_right, sub_zero]
    -- Compute `⟪D_t Z(r), Z(r)⟫` in the parallel frame `b_r`.
    have hDZ_sum : alongCurveWithin (leviCivitaConnection I M) γ Z (Icc 0 r) r =
        ∑ l : Fin m, c l • alongCurveWithin (leviCivitaConnection I M) γ (J l) (Icc 0 r') r := by
      have hdiff_J : ∀ l : Fin m,
          DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (J l) (γ r)) (Icc 0 r) r := fun l ↦
        differentiableWithinAt_sectionCoord γ (J l)
          (((hJ_r l).contMDiffOn.of_le (by norm_num) r
            (right_mem_Icc.mpr hr.le)).mdifferentiableWithinAt one_ne_zero)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      have hsumD : ∀ (S : Finset (Fin m)),
          alongCurveWithin (leviCivitaConnection I M) γ
            (fun s ↦ ∑ l ∈ S, c l • J l s) (Icc 0 r) r =
          ∑ l ∈ S, c l • alongCurveWithin (leviCivitaConnection I M) γ (J l) (Icc 0 r) r := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          simp [alongCurveWithin_zero]
        | cons a S ha ih =>
          have hda : DifferentiableWithinAt ℝ
              (sectionCoord ℝ (F := E) γ (fun s ↦ c a • J a s) (γ r)) (Icc 0 r) r := by
            have : sectionCoord ℝ (F := E) γ (fun s ↦ c a • J a s) (γ r) =
                fun s ↦ c a • sectionCoord ℝ (F := E) γ (J a) (γ r) s := by
              ext s; simp [sectionCoord_apply, map_smul]
            rw [this]; exact (hdiff_J a).const_smul (c a)
          have hsum_d : DifferentiableWithinAt ℝ
              (sectionCoord ℝ (F := E) γ (fun s ↦ ∑ l ∈ S, c l • J l s) (γ r)) (Icc 0 r) r := by
            have : sectionCoord ℝ (F := E) γ (fun s ↦ ∑ l ∈ S, c l • J l s) (γ r) =
                fun s ↦ ∑ l ∈ S, c l • sectionCoord ℝ (F := E) γ (J l) (γ r) s := by
              ext s; simp [sectionCoord_apply, map_sum, map_smul]
            rw [this]
            exact DifferentiableWithinAt.fun_sum fun l _ ↦ (hdiff_J l).const_smul (c l)
          have hcongr := alongCurveWithin_congr (s := Icc 0 r) (t := r) (leviCivitaConnection I M) γ
            (fun s ↦ ∑ l ∈ Finset.cons a S ha, c l • J l s)
            (mem_of_superset self_mem_nhdsWithin fun _ _ ↦ Finset.sum_cons ha)
            (Finset.sum_cons ha)
          rw [hcongr, alongCurveWithin_add _ γ _ _ (Icc 0 r) hda hsum_d,
            alongCurveWithin_const_smul, ih, Finset.sum_cons]
      rw [hsumD Finset.univ]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg (c l • ·) ?_
      exact (hJ' l).alongCurveWithin_subset (uniqueDiffOn_Icc hr r (right_mem_Icc.mpr hr.le))
        (Icc_subset_Icc le_rfl hrr'.le) (right_mem_Icc.mpr hr.le)
    rw [hDZ_sum, hZr]
    let b_r := bFull.map (geodesicParallelEquiv hγ' hr'.le hr_mem)
    rw [← b_r.sum_inner_mul_inner, Fintype.sum_option]
    rw [show ⟪b_r none, E_r i⟫_ℝ = 0 by rw [real_inner_comm]; exact hEr_none i,
      mul_zero, zero_add]
    have hinner_k : ∀ k : Fin m,
        ⟪∑ l : Fin m, c l • alongCurveWithin (leviCivitaConnection I M) γ (J l) (Icc 0 r') r,
          b_r (some k)⟫_ℝ = (B r *ᵥ c) k := fun k ↦ by
      simp only [sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
        frameCoord_apply, b_r, OrthonormalBasis.map_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change c l * ⟪alongCurveWithin (leviCivitaConnection I M) γ (J l) (Icc 0 r') r,
        geodesicParallelSection hγ' hr'.le (bFull (some k)) r⟫_ℝ =
        ⟪geodesicParallelSection hγ' hr'.le (bFull (some k)) r,
          alongCurveWithin (leviCivitaConnection I M) γ (J l) (Icc 0 r') r⟫_ℝ * c l
      rw [real_inner_comm, mul_comm]
    have hlhs : ∑ k : Fin m,
        ⟪∑ l : Fin m, c l • alongCurveWithin (leviCivitaConnection I M) γ (J l) (Icc 0 r') r,
          b_r (some k)⟫_ℝ * ⟪b_r (some k), E_r i⟫_ℝ =
        ∑ k : Fin m, u k * (B r *ᵥ c) k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinner_k k, mul_comm]
      simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, u, Q,
        Matrix.of_apply, Equiv.symm_apply_apply, P]
    rw [hlhs]
    -- Expand `(Qᵀ * M * Q) (eι i) (eι i) = u ⬝ᵥ (M *ᵥ u)` for `M := B r * (A r)⁻¹`.
    let M := B r * (A r)⁻¹
    have hMc : B r *ᵥ c = M *ᵥ u := by simp only [c, M, Matrix.mulVec_mulVec]
    rw [hMc]
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul, u, Q, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun x _ ↦ by ring
  -- Sum over `i : ι` and use `trace(Qᵀ M Q) = trace(M Q Qᵀ) = trace(M)`.
  rw [show ∑ i : ι, geodesicIndexForm I γ (Y i) (Y i) 0 r =
      ∑ j : Fin m, (Qᵀ * (B r * (A r)⁻¹) * Q) j j by
    rw [← eι.sum_comp (fun j ↦ (Qᵀ * (B r * (A r)⁻¹) * Q) j j)]
    exact Finset.sum_congr rfl fun i _ ↦ hY_idx i]
  change (B r * (A r)⁻¹).trace = (Qᵀ * (B r * (A r)⁻¹) * Q).trace
  rw [Matrix.mul_assoc Qᵀ, Matrix.trace_mul_comm Qᵀ, Matrix.mul_assoc (B r * (A r)⁻¹), hQQT,
    Matrix.mul_one]

/-- Differentiability of `t ↦ Real.log (radialAreaDensity I M p v t)` before the first conjugate
time. -/
theorem hasDerivAt_log_radialAreaDensity {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v) (hdim : 1 ≤ Module.finrank ℝ E) :
    HasDerivAt (fun t ↦ Real.log (radialAreaDensity I M p v t))
      (geodesicSphereMeanCurvature I M p v r) r := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr) hsub
  obtain ⟨_, bFull, _, hbFull_none, _⟩ := exists_adapted_frame hv hr hdom hdim rfl hγ
  let E_r : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ r) := fun i ↦
    geodesicParallelSection hγ hr.le (bFull (some i)) r
  have hEr_orth : Orthonormal ℝ E_r := by
    let b_r := bFull.map (geodesicParallelEquiv hγ hr.le (right_mem_Icc.mpr hr.le))
    exact ⟨fun i ↦ b_r.orthonormal.1 (some i),
      fun i j hij ↦ b_r.orthonormal.2 (fun h ↦ hij (Option.some.inj h))⟩
  have hEr_perp : ∀ i, ⟪E_r i, curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0 := fun i ↦ by
    let b_r := bFull.map (geodesicParallelEquiv hγ hr.le (right_mem_Icc.mpr hr.le))
    have hvel : curveVelocityWithin I γ (Icc 0 r) r = b_r none := by
      simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hbFull_none]
      exact (geodesicParallelSection_curveVelocityWithin hγ hr.le (right_mem_Icc.mpr hr.le)).symm
    rw [hvel]; exact b_r.orthonormal.2 (Option.some_ne_none i)
  have hY_ex : ∀ i, ∃ Y : ∀ s, TangentSpace I (γ s),
      IsJacobiFieldOn I γ Y (Icc 0 r) ∧ Y 0 = 0 ∧ Y r = E_r i := fun i ↦
    let ⟨Y, h1, h2, h3, _⟩ := exists_isJacobiFieldOn_of_lt_firstConjugateTime hr hdom hlt (E_r i)
    ⟨Y, h1, h2, h3⟩
  choose Y hY hY0 hYr using hY_ex
  exact (hasDerivAt_log_radialAreaDensity_and_eq_sum_geodesicIndexForm hv hr hdom hlt hdim
    (Fintype.card_fin _) E_r hEr_orth hEr_perp Y hY hY0 hYr).1

/-- Index-form trace identity for the geodesic sphere mean curvature. -/
theorem geodesicSphereMeanCurvature_eq_sum_geodesicIndexForm
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (hdim : 1 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (E_r : ι → TangentSpace I (riemannianExp I M p (r • v)))
    (hEr_orth : Orthonormal ℝ E_r)
    (hEr_perp : ∀ i, ⟪E_r i, curveVelocityWithin I
      (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) r⟫_ℝ = 0)
    (Y : ι → ∀ s, TangentSpace I (riemannianExp I M p (s • v)))
    (hY : ∀ i, IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Icc 0 r))
    (hY0 : ∀ i, Y i 0 = 0) (hYr : ∀ i, Y i r = E_r i) :
    geodesicSphereMeanCurvature I M p v r =
      ∑ i : ι, geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Y i) 0 r :=
  (hasDerivAt_log_radialAreaDensity_and_eq_sum_geodesicIndexForm hv hr hdom hlt hdim hcard
    E_r hEr_orth hEr_perp Y hY hY0 hYr).2

/-- **Joint continuity of geodesic sphere mean curvature.** On the set of triples `(z, r)` where
`z = (p, v) ∈ TM` is a unit tangent vector, `0 < r`, `r • v ∈ expDomain I M p`, and
`ENNReal.ofReal r < firstConjugateTime I M p v`, the mean curvature
`(z, r) ↦ geodesicSphereMeanCurvature I M z.proj z.snd r` is continuous. -/
theorem continuousOn_geodesicSphereMeanCurvature :
    ContinuousOn (fun x : TangentBundle I M × ℝ ↦
      geodesicSphereMeanCurvature I M x.1.proj x.1.snd x.2)
      {x : TangentBundle I M × ℝ |
        0 < x.2 ∧ ‖x.1.snd‖ = 1 ∧ x.2 • x.1.snd ∈ expDomain I M x.1.proj ∧
        ENNReal.ofReal x.2 < firstConjugateTime I M x.1.proj x.1.snd} := by
  intro ⟨z₀, r₀⟩ ⟨hr₀, hv₀, hdom₀, hlt₀⟩
  apply ContinuousAt.continuousWithinAt
  -- Work in the tangent-bundle extended chart around `(p₀, 0)` (product of chart at `p₀` and `E`).
  let p₀ : M := z₀.proj
  let ψ : E × E → TangentBundle I M :=
    (extChartAt I.tangent (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).symm
  let U : Set (E × E) :=
    (extChartAt I.tangent (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).target ∩
      ψ ⁻¹' {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj}
  have hU_open : IsOpen U := by
    have h1 : IsOpen (extChartAt I.tangent (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).target :=
      isOpen_extChartAt_target _
    have h2 : ContinuousOn ψ
        (extChartAt I.tangent (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).target :=
      (contMDiffOn_extChartAt_symm
        (I := I.tangent) (n := ∞) (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).continuousOn
    exact h2.isOpen_inter_preimage h1 isOpen_setOfPred_mem_expDomain
  let F : E × E → M := fun y ↦ riemannianExp I M (ψ y).proj (ψ y).snd
  have hF_sm : ContMDiffOn 𝓘(ℝ, E × E) I ∞ F U :=
    contMDiffOn_riemannianExp_tangentBundle.comp
      ((contMDiffOn_extChartAt_symm
        (I := I.tangent) (n := ∞) (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).mono
        inter_subset_left) (fun _ hy ↦ hy.2)
  let bE : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let Gexp : E × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y ↦ Matrix.of fun i j ↦
      inner ℝ (mfderiv 𝓘(ℝ, E × E) I F y (0, bE i)) (mfderiv 𝓘(ℝ, E × E) I F y (0, bE j))
  have hGexp_sm : ContDiffOn ℝ ∞ Gexp U := by
    let ofMat : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →L[ℝ]
        Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ofMat.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    rw [contDiffOn_pi]
    intro j
    exact hF_sm.contDiffOn_inner_mfderiv (m := ∞) (by simp) hU_open (0, bE i) (0, bE j)
  let D : E × E → ℝ := fun y ↦ (Gexp y).det
  have hD_sm : ContDiffOn ℝ ∞ D U :=
    (Matrix.contDiff_det (𝕜 := ℝ)).comp_contDiffOn hGexp_sm
  -- Relate `radialAreaDensity` at `(p, v, t)` (for `p` near `p₀`) to `D (x, t • w)`.
  let x₀ : E := extChartAt I p₀ p₀
  let w₀ : E := (trivializationAt E (TangentSpace I) p₀ z₀).2
  have hψ_eq : ∀ (x w : E), x ∈ (extChartAt I p₀).target →
      (extChartAt I p₀).symm x ∈ (trivializationAt E (TangentSpace I) p₀).baseSet →
      ψ (x, w) = TotalSpace.mk' E ((extChartAt I p₀).symm x)
        ((trivializationAt E (TangentSpace I) p₀).symm ((extChartAt I p₀).symm x) w) := by
    intro x w _ hxb
    change ((extChartAt (I.prod 𝓘(ℝ, E))
      (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).symm (x, w)) = _
    rw [FiberBundle.extChartAt]
    simp only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.trans_apply,
      PartialEquiv.prod_symm, PartialEquiv.refl_symm]
    exact ((trivializationAt E (TangentSpace I) p₀).mk_symm hxb w).symm
  have hD_pos_at : ∀ (z : TangentBundle I M) (t : ℝ),
      z.proj ∈ (chartAt H p₀).source → t • z.snd ∈ expDomain I M z.proj →
      let x := extChartAt I p₀ z.proj
      let w := (trivializationAt E (TangentSpace I) p₀ z).2
      (x, t • w) ∈ U ∧
      (radialAreaDensity I M z.proj z.snd t) ^ 2 =
        (t ^ (Module.finrank ℝ E - 1)) ^ 2 * D (x, t • w) /
          (Matrix.gram ℝ fun i ↦ (trivializationAt E (TangentSpace I) p₀).symm z.proj (bE i)).det :=
    fun z t hzp hdom_z ↦ by
      intro x w
      have hx_t : x ∈ (extChartAt I p₀).target :=
        (extChartAt I p₀).map_source (by rwa [extChartAt_source])
      have hxz : (extChartAt I p₀).symm x = z.proj :=
        (extChartAt I p₀).left_inv (by rwa [extChartAt_source])
      have hbase : z.proj ∈ (trivializationAt E (TangentSpace I) p₀).baseSet := hzp
      have hsymm_w : (trivializationAt E (TangentSpace I) p₀).symm z.proj w = z.snd := by
        have h := (trivializationAt E (TangentSpace I) p₀).symm_apply_apply_mk hbase z.snd
        simpa [w] using h
      let L : E ≃L[ℝ] TangentSpace I z.proj :=
        ((trivializationAt E (TangentSpace I) p₀).continuousLinearEquivAt ℝ z.proj hbase).symm
      have hL_apply : ∀ u : E, L u =
          (trivializationAt E (TangentSpace I) p₀).symm z.proj u := fun u ↦ by
        simp only [L, Trivialization.continuousLinearEquivAt_symm_apply]
      have hψ_tw : ψ (x, t • w) = TotalSpace.mk' E z.proj (t • z.snd) := by
        rw [hψ_eq x (t • w) hx_t (by rw [hxz]; exact hbase), hxz, ← hL_apply (t • w), map_smul,
          hL_apply w, hsymm_w]
      have hmemU : (x, t • w) ∈ U := by
        refine ⟨?_, ?_⟩
        · change (x, t • w) ∈ (extChartAt (I.prod 𝓘(ℝ, E))
            (TotalSpace.mk' E p₀ (0 : TangentSpace I p₀))).target
          rw [FiberBundle.extChartAt_target]
          have hxb : (extChartAt I p₀).symm x ∈
              (trivializationAt E (TangentSpace I) p₀).baseSet := by
            rw [hxz]; exact hbase
          exact ⟨⟨hx_t, hxb⟩, mem_univ _⟩
        · change (ψ (x, t • w)).snd ∈ expDomain I M (ψ (x, t • w)).proj
          rw [hψ_tw]; exact hdom_z
      refine ⟨hmemU, ?_⟩
      -- Identify `Gexp (x, t • w)` with the Gram matrix of
      -- `expDerivLM z.proj (t • z.snd) ∘ L` on `bE`.
      let T : TangentSpace I z.proj →ₗ[ℝ]
          TangentSpace I (riemannianExp I M z.proj (t • z.snd)) :=
        expDerivLM (I := I) z.proj (t • z.snd)
      let bT : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I z.proj) :=
        bE.map L.toLinearEquiv
      have hG_eq : Gexp (x, t • w) = Matrix.gram ℝ (fun i ↦ T (bT i)) := by
        let ι : E → E × E := fun v ↦ (x, v)
        have hι : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) ι (t • w)
            (ContinuousLinearMap.inr ℝ E E) :=
          hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_const x (t • w)).prodMk (hasFDerivAt_id _))
        have hF_d : MDifferentiableAt 𝓘(ℝ, E × E) I F (x, t • w) :=
          (hF_sm.contMDiffAt (hU_open.mem_nhds hmemU)).mdifferentiableAt (by simp)
        have hcomp1 := (hF_d.hasMFDerivAt.comp (t • w) hι).mfderiv
        have hFι : F ∘ ι = riemannianExp I M z.proj ∘ L := funext fun v ↦ by
          simp only [F, ι, Function.comp_apply]
          rw [hψ_eq x v hx_t (by rw [hxz]; exact hbase), hxz, hL_apply]
        have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I z.proj) I
            (riemannianExp I M z.proj) (L (t • w)) := by
          rw [map_smul, hL_apply, hsymm_w]
          exact ((contMDiffOn_riemannianExp z.proj).contMDiffAt
            ((isOpen_expDomain z.proj).mem_nhds hdom_z)).mdifferentiableAt (by simp)
        have hcomp2 := (hexp_d.hasMFDerivAt.comp (t • w)
          (hasMFDerivAt_iff_hasFDerivAt.mpr L.hasFDerivAt)).mfderiv
        have hslice : ∀ u : E,
            mfderiv 𝓘(ℝ, E × E) I F (x, t • w) (0, u) =
              mfderiv 𝓘(ℝ, E) I (F ∘ ι) (t • w) u := fun u ↦
          (DFunLike.congr_fun hcomp1 u).symm
        ext i j
        simp only [Gexp, Matrix.of_apply, Matrix.gram_apply, hslice (bE i), hslice (bE j)]
        have hcongr_g := congrArg (fun g : E → M ↦
          ⟪mfderiv 𝓘(ℝ, E) I g (t • w) (bE i), mfderiv 𝓘(ℝ, E) I g (t • w) (bE j)⟫_ℝ) hFι
        refine hcongr_g.trans ?_
        rw [hcomp2]
        have hLtw : L (t • w) = t • z.snd := by rw [map_smul, hL_apply, hsymm_w]
        exact congrArg (fun v₀ : TangentSpace I z.proj ↦
          ⟪mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) v₀ (L (bE i)),
            mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) v₀ (L (bE j))⟫_ℝ)
          hLtw
      -- Use an orthonormal basis `bO` of `T_{z.proj} M` to relate `det(Gram(T ∘ bT))` to
      -- `T.normDet ^ 2 * det(Gram(bT))`.
      let bO := (stdOrthonormalBasis ℝ (TangentSpace I z.proj)).reindex
        (finCongr (TauCeti.finrank_tangentSpace (I := I) z.proj))
      let M_ch : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
        Matrix.of fun k i ↦ ⟪bO k, bT i⟫_ℝ
      have hbT_exp : ∀ i, bT i = ∑ k, M_ch k i • bO k := fun i ↦ by
        rw [← bO.sum_repr (bT i)]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp [M_ch, OrthonormalBasis.repr_apply_apply]
      have hgram_bT : Matrix.gram ℝ (fun i ↦ bT i) = M_chᵀ * M_ch := by
        ext i j
        simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, M_ch,
          Matrix.of_apply]
        rw [← bO.sum_inner_mul_inner (bT i) (bT j)]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (bT i)]
      have hgram_TbT : Matrix.gram ℝ (fun i ↦ T (bT i)) =
          M_chᵀ * Matrix.gram ℝ (fun k ↦ T (bO k)) * M_ch := by
        ext i j
        simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, M_ch,
          Matrix.of_apply]
        conv_lhs => rw [hbT_exp i, hbT_exp j]
        simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
          real_inner_smul_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          simp only [M_ch, Matrix.of_apply]; ring
      have hdet_bT_pos : 0 < (Matrix.gram ℝ (fun i ↦ bT i)).det := by
        rw [hgram_bT, Matrix.det_mul, Matrix.det_transpose, ← sq]
        refine sq_pos_of_ne_zero fun hM0 ↦ ?_
        have h0 : (Matrix.gram ℝ (fun i ↦ bT i)).det = 0 := by
          rw [hgram_bT, Matrix.det_mul, Matrix.det_transpose, hM0, mul_zero]
        exact (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr bT.linearIndependent) h0
      have hD_eq : D (x, t • w) = T.normDet ^ 2 * (Matrix.gram ℝ (fun i ↦ bT i)).det := by
        have hsq_T : T.normDet ^ 2 = (Matrix.gram ℝ (fun k ↦ T (bO k))).det := by
          simpa only [RCLike.ofReal_real_eq_id, id_eq] using LinearMap.normDet_sq_eq_det_gram T bO
        simp only [D, hG_eq, hgram_TbT, hgram_bT, Matrix.det_mul, Matrix.det_transpose, hsq_T]
        ring
      have hbT_gram_eq : Matrix.gram ℝ (fun i ↦ bT i) =
          Matrix.gram ℝ (fun i ↦ (trivializationAt E (TangentSpace I) p₀).symm z.proj (bE i)) := by
        ext i j; simp only [Matrix.gram_apply, bT, Basis.map_apply,
          ContinuousLinearEquiv.coe_toLinearEquiv, hL_apply]
      rw [radialAreaDensity_def, mul_pow, hD_eq, ← hbT_gram_eq]
      change (t ^ (Module.finrank ℝ E - 1)) ^ 2 * T.normDet ^ 2 =
        (t ^ (Module.finrank ℝ E - 1)) ^ 2 *
          (T.normDet ^ 2 * (Matrix.gram ℝ fun i ↦ bT i).det) /
          (Matrix.gram ℝ fun i ↦ bT i).det
      rw [← mul_assoc, mul_div_cancel_right₀ _ hdet_bT_pos.ne']
  -- At `(z₀, r₀)`, `D (x₀, r₀ • w₀) > 0`.
  have hmemU₀ : (x₀, r₀ • w₀) ∈ U :=
    (hD_pos_at z₀ r₀ (mem_chart_source H p₀) hdom₀).1
  have hD₀_pos : 0 < D (x₀, r₀ • w₀) := by
    have hrad_pos := radialAreaDensity_pos_of_lt_firstConjugateTime hr₀ hdom₀ hlt₀
    have hsq := (hD_pos_at z₀ r₀ (mem_chart_source H p₀) hdom₀).2
    have hb_pos : 0 < (Matrix.gram ℝ fun i ↦
        (trivializationAt E (TangentSpace I) p₀).symm p₀ (bE i)).det := by
      have hli : LinearIndependent ℝ (fun i ↦
          (trivializationAt E (TangentSpace I) p₀).symm p₀ (bE i)) := by
        let L0 := ((trivializationAt E (TangentSpace I) p₀).continuousLinearEquivAt ℝ p₀
          (mem_chart_source H p₀)).symm
        have h : (fun i ↦ (trivializationAt E (TangentSpace I) p₀).symm p₀ (bE i)) =
            L0 ∘ bE := funext fun i ↦ by
          simp only [Function.comp_apply, L0]
          exact (congrFun ((trivializationAt E (TangentSpace I)
            p₀).continuousLinearEquivAt_symm_apply
            ℝ p₀ (mem_chart_source H p₀)) (bE i)).symm
        rw [h]; exact (bE.map L0.toLinearEquiv).linearIndependent
      have hne := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
      have hnn : 0 ≤ (Matrix.gram ℝ fun i ↦
          (trivializationAt E (TangentSpace I) p₀).symm p₀ (bE i)).det :=
        Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
      exact lt_of_le_of_ne hnn hne.symm
    have hnum_pos : 0 < (r₀ ^ (Module.finrank ℝ E - 1)) ^ 2 * D (x₀, r₀ • w₀) := by
      have h1 : 0 < (radialAreaDensity I M p₀ z₀.snd r₀) ^ 2 := sq_pos_of_pos hrad_pos
      rw [hsq] at h1
      exact (div_pos_iff_of_pos_right hb_pos).mp h1
    exact pos_of_mul_pos_right hnum_pos (sq_nonneg _)
  -- Build the continuous explicit formula for `geodesicSphereMeanCurvature` near `(z₀, r₀)`.
  let g_formula : TangentBundle I M × ℝ → ℝ := fun q ↦
    let x := extChartAt I p₀ q.1.proj
    let w := (trivializationAt E (TangentSpace I) p₀ q.1).2
    ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / q.2 +
      (1 / 2) * (fderiv ℝ D (x, q.2 • w) (0, w)) / D (x, q.2 • w)
  let mapXW : TangentBundle I M × ℝ → E × E := fun q ↦
    (extChartAt I p₀ q.1.proj, q.2 • (trivializationAt E (TangentSpace I) p₀ q.1).2)
  have htriv_open : IsOpen ((trivializationAt E (TangentSpace I) p₀).source) :=
    (trivializationAt E (TangentSpace I) p₀).open_source
  have hz₀_src : z₀ ∈ (trivializationAt E (TangentSpace I) p₀).source :=
    (trivializationAt E (TangentSpace I) p₀).mem_source.mpr (mem_chart_source H p₀)
  have hcont_x : ContinuousAt (fun q : TangentBundle I M × ℝ ↦ extChartAt I p₀ q.1.proj)
      (z₀, r₀) :=
    ((continuousOn_extChartAt (I := I) p₀).continuousAt
      ((isOpen_extChartAt_source (I := I) p₀).mem_nhds
        (mem_extChartAt_source (I := I) p₀))).comp
      ((FiberBundle.continuous_proj E _).comp continuous_fst).continuousAt
  have htriv_c : ContinuousAt (trivializationAt E (TangentSpace I) p₀) z₀ :=
    (trivializationAt E (TangentSpace I) p₀).continuousOn.continuousAt
      (htriv_open.mem_nhds hz₀_src)
  have htriv_fst : ContinuousAt
      (fun q : TangentBundle I M × ℝ ↦ trivializationAt E (TangentSpace I) p₀ q.1) (z₀, r₀) :=
    htriv_c.comp continuous_fst.continuousAt
  have hcont_w : ContinuousAt
      (fun q : TangentBundle I M × ℝ ↦ (trivializationAt E (TangentSpace I) p₀ q.1).2)
      (z₀, r₀) :=
    continuous_snd.continuousAt.comp htriv_fst
  have hcont_mapXW : ContinuousAt mapXW (z₀, r₀) :=
    hcont_x.prodMk (continuous_snd.continuousAt.smul hcont_w)
  have hD_cont : ContinuousAt D (mapXW (z₀, r₀)) :=
    (hD_sm.continuousOn).continuousAt (hU_open.mem_nhds hmemU₀)
  have hcont_g : ContinuousAt g_formula (z₀, r₀) := by
    have hfderiv_cont : ContinuousAt (fderiv ℝ D) (mapXW (z₀, r₀)) :=
      (hD_sm.continuousOn_fderiv_of_isOpen hU_open (by simp)).continuousAt
        (hU_open.mem_nhds hmemU₀)
    have hterm1 : ContinuousAt (fun q : TangentBundle I M × ℝ ↦
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / q.2) (z₀, r₀) :=
      continuousAt_const.div continuous_snd.continuousAt hr₀.ne'
    have hterm2 : ContinuousAt (fun q : TangentBundle I M × ℝ ↦
        (1 / 2) * (fderiv ℝ D (mapXW q) (0, (trivializationAt E (TangentSpace I) p₀ q.1).2)) /
          D (mapXW q)) (z₀, r₀) := by
      have heval : ContinuousAt (fun q : TangentBundle I M × ℝ ↦
          fderiv ℝ D (mapXW q) (0, (trivializationAt E (TangentSpace I) p₀ q.1).2)) (z₀, r₀) :=
        (isBoundedBilinearMap_apply.continuous.continuousAt).comp
          ((hfderiv_cont.comp hcont_mapXW).prodMk (continuousAt_const.prodMk hcont_w))
      exact (continuousAt_const.mul heval).div (hD_cont.comp hcont_mapXW) hD₀_pos.ne'
    exact hterm1.add hterm2
  -- Show `geodesicSphereMeanCurvature = g_formula` on an open neighborhood of `(z₀, r₀)`.
  refine hcont_g.congr ?_
  have hnhds1 : ∀ᶠ q : TangentBundle I M × ℝ in 𝓝 (z₀, r₀), 0 < q.2 :=
    continuous_snd.continuousAt.eventually (Ioi_mem_nhds hr₀)
  have hnhds2 : ∀ᶠ q : TangentBundle I M × ℝ in 𝓝 (z₀, r₀),
      q.1.proj ∈ (chartAt H p₀).source :=
    ((FiberBundle.continuous_proj E _).comp continuous_fst).continuousAt.eventually
      ((chartAt H p₀).open_source.mem_nhds (mem_chart_source H p₀))
  have hnhds3 : ∀ᶠ q : TangentBundle I M × ℝ in 𝓝 (z₀, r₀),
      q.2 • q.1.snd ∈ expDomain I M q.1.proj := by
    have hsm : Continuous (fun q : TangentBundle I M × ℝ ↦
        TotalSpace.mk' E q.1.proj (q.2 • q.1.snd)) :=
      ((contMDiff_snd (I := I.tangent) (J := 𝓘(ℝ, ℝ)) (n := 0)).smul_totalSpace
        (contMDiff_fst (I := I.tangent) (J := 𝓘(ℝ, ℝ)) (n := 0))).continuous
    exact hsm.continuousAt.eventually
      ((isOpen_setOfPred_mem_expDomain (I := I) (M := M)).mem_nhds hdom₀)
  have hnhds4 : ∀ᶠ q : TangentBundle I M × ℝ in 𝓝 (z₀, r₀), 0 < D (mapXW q) :=
    (hD_cont.comp hcont_mapXW).eventually (Ioi_mem_nhds hD₀_pos)
  filter_upwards [hnhds1, hnhds2, hnhds3, hnhds4] with ⟨z, r⟩ hr hzp hdom hDr_pos
  -- Differentiate `t ↦ Real.log (radialAreaDensity I M z.proj z.snd t)` at `r`.
  let x := extChartAt I p₀ z.proj
  let w := (trivializationAt E (TangentSpace I) p₀ z).2
  let cB := (Matrix.gram ℝ fun i ↦
    (trivializationAt E (TangentSpace I) p₀).symm z.proj (bE i)).det
  have hcB_pos : 0 < cB := by
    let L := ((trivializationAt E (TangentSpace I) p₀).continuousLinearEquivAt ℝ z.proj hzp).symm
    have h : (fun i ↦ (trivializationAt E (TangentSpace I) p₀).symm z.proj (bE i)) = L ∘ bE :=
      funext fun i ↦ by
        simp only [Function.comp_apply, L]
        exact (congrFun ((trivializationAt E (TangentSpace I) p₀).continuousLinearEquivAt_symm_apply
          ℝ z.proj hzp) (bE i)).symm
    have hli : LinearIndependent ℝ (fun i ↦
        (trivializationAt E (TangentSpace I) p₀).symm z.proj (bE i)) := by
      rw [h]; exact (bE.map L.toLinearEquiv).linearIndependent
    have hne := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
    exact lt_of_le_of_ne (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)) hne.symm
  have hopen_t : IsOpen {t : ℝ | 0 < t ∧ t • z.snd ∈ expDomain I M z.proj ∧ 0 < D (x, t • w)} := by
    have h1 : IsOpen {t : ℝ | 0 < t} := isOpen_Ioi
    have h2 : IsOpen {t : ℝ | t • z.snd ∈ expDomain I M z.proj} :=
      (isOpen_expDomain z.proj).preimage (continuous_id.smul continuous_const)
    have h3 : ContinuousOn (fun t : ℝ ↦ D (x, t • w))
        {t : ℝ | t • z.snd ∈ expDomain I M z.proj} :=
      hD_sm.continuousOn.comp (continuous_const.prodMk (continuous_id.smul continuous_const)
        |>.continuousOn) fun t ht ↦ (hD_pos_at z t hzp ht).1
    exact h1.inter (h3.isOpen_inter_preimage h2 isOpen_Ioi)
  have hr_mem : r ∈ {t : ℝ | 0 < t ∧ t • z.snd ∈ expDomain I M z.proj ∧ 0 < D (x, t • w)} :=
    ⟨hr, hdom, hDr_pos⟩
  have hev_log : (fun t ↦ Real.log (radialAreaDensity I M z.proj z.snd t)) =ᶠ[𝓝 r]
      fun t ↦ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log t +
        (1 / 2) * Real.log (D (x, t • w)) - (1 / 2) * Real.log cB := by
    filter_upwards [hopen_t.mem_nhds hr_mem] with t ⟨ht, hdom_t, hDt_pos⟩
    have hsq := (hD_pos_at z t hzp hdom_t).2
    have hrad_nn : 0 ≤ radialAreaDensity I M z.proj z.snd t := radialAreaDensity_nonneg _ _ ht.le
    have hrad_pos : 0 < radialAreaDensity I M z.proj z.snd t := by
      have hpos_sq : 0 < (radialAreaDensity I M z.proj z.snd t) ^ 2 := by
        rw [hsq]; positivity
      exact lt_of_le_of_ne hrad_nn fun h0 ↦ by
        rw [← h0, sq, mul_zero] at hpos_sq; exact lt_irrefl 0 hpos_sq
    have h2log : 2 * Real.log (radialAreaDensity I M z.proj z.snd t) =
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log t +
        Real.log (D (x, t • w)) - Real.log cB := by
      have h1 : Real.log ((radialAreaDensity I M z.proj z.snd t) ^ 2) =
          2 * Real.log (radialAreaDensity I M z.proj z.snd t) := by
        rw [Real.log_pow]; norm_num
      rw [← h1, hsq, Real.log_div (by positivity) hcB_pos.ne',
        Real.log_mul (by positivity) hDt_pos.ne', Real.log_pow, Real.log_pow]
      ring
    linarith
  have hD_diff : HasFDerivAt D (fderiv ℝ D (x, r • w)) (x, r • w) :=
    ((hD_sm.contDiffAt (hU_open.mem_nhds (hD_pos_at z r hzp hdom).1)).differentiableAt
      (by simp)).hasFDerivAt
  have hray_d : HasDerivAt (fun t : ℝ ↦ (x, t • w)) (0, w) r :=
    (hasDerivAt_const r x).prodMk (((hasDerivAt_id r).smul_const w).congr_deriv (one_smul ℝ w))
  have hDr_d : HasDerivAt (fun t : ℝ ↦ D (x, t • w)) (fderiv ℝ D (x, r • w) (0, w)) r := by
    exact hD_diff.comp_hasDerivAt r hray_d
  have hlogD_d : HasDerivAt (fun t : ℝ ↦ Real.log (D (x, t • w)))
      (fderiv ℝ D (x, r • w) (0, w) / D (x, r • w)) r :=
    hDr_d.log hDr_pos.ne'
  have hfull_d : HasDerivAt
      (fun t ↦ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log t +
        (1 / 2) * Real.log (D (x, t • w)) - (1 / 2) * Real.log cB)
      (g_formula (z, r)) r := by
    have h1 := ((Real.hasDerivAt_log hr.ne').const_mul ((Module.finrank ℝ E - 1 : ℕ) : ℝ)).add
      (hlogD_d.const_mul (1 / 2 : ℝ)) |>.sub_const ((1 / 2 : ℝ) * Real.log cB)
    refine h1.congr_deriv ?_
    simp only [g_formula, x, w]
    ring
  rw [geodesicSphereMeanCurvature_def, hev_log.deriv_eq, hfull_d.deriv]

end GeodesicSphereMeanCurvature

end TauCeti.Manifold

end
