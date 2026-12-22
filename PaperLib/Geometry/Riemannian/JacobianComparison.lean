/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereMeanCurvature

/-!
# Curvature-Free Geodesic Sphere Mean Curvature and Jacobian Comparison

Develops the Heintze--Karcher / Kwong curvature-free comparison inequalities for geodesic sphere
mean curvature and radial area density along radial geodesics strictly before the first conjugate
time, together with their small-radius asymptotics and equality characterizations, valid in all
dimensions `n ≥ 1` without assuming completeness or a pointwise Ricci curvature lower bound.

## Main declarations

* `TauCeti.Manifold.geodesicSphereMeanCurvature_le`: curvature-free upper bound for
  `geodesicSphereMeanCurvature I M p v r` in terms of `modelCotangent k r` and the weighted radial
  Ricci excess integral.
* `TauCeti.Manifold.isJacobiFieldOn_modelSine_smul_of_geodesicSphereMeanCurvature_eq`: equality in
  `geodesicSphereMeanCurvature_le` forces every orthogonal parallel transport field scaled by
  `modelSine k` to be a Jacobi field along the radial geodesic.
* `TauCeti.Manifold.tendsto_radialAreaDensity_div_modelSine_pow_zero`: small-radius asymptotics
  `radialAreaDensity I M p v t / (modelSine K t) ^ (n - 1) → 1` as `t → 0⁺`.
* `TauCeti.Manifold.radialAreaDensity_le_exp_integral`: curvature-free upper bound for
  `radialAreaDensity I M p v r` via the iterated weighted radial Ricci excess integral.
* `TauCeti.Manifold.geodesicSphereMeanCurvature_eq_of_radialAreaDensity_eq_exp_integral`: equality
  in `radialAreaDensity_le_exp_integral` at radius `r` forces mean-curvature equality on `(0, r]`.

## References

* Kwok-Kun Kwong, *Effect of the average scalar curvature on Riemannian manifolds*,
  arXiv:2209.00237 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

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

section CurvatureFreeComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def expDerivLM (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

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

private theorem curveVelocity_eq_within_expRay {p : M} {v : TangentSpace I p} {r t : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) (ht : t ∈ Icc 0 r) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t =
      curveVelocityWithin I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) t := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have ht_dom : t • v ∈ expDomain I M p := mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ht)
  rw [curveVelocity_riemannianExp_smul ht_dom, curveVelocityWithin_expRay hr hdom ht]

private theorem isGeodesicCurveOn_expRay {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) :
    IsGeodesicCurveOn I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) :=
  ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
    (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr)
    (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom))

private theorem contDiff_modelSine (k : ℝ) : ContDiff ℝ ∞ (modelSine k) := by
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · rw [show modelSine k = fun t : ℝ ↦ Real.sin (Real.sqrt k * t) / Real.sqrt k from
      funext (modelSine_of_pos hk)]
    fun_prop
  · rw [show modelSine 0 = fun t : ℝ ↦ t from funext modelSine_zero_left]
    fun_prop
  · rw [show modelSine k = fun t : ℝ ↦ Real.sinh (Real.sqrt (-k) * t) / Real.sqrt (-k) from
      funext (modelSine_of_neg hk)]
    fun_prop

private theorem modelSine_indexForm_eq {γ : ℝ → M} {r : ℝ} (hr : 0 < r)
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r)) (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (u : TangentSpace I (γ 0)) (hu : ‖u‖ = 1) :
    let E_u : ∀ t, TangentSpace I (γ t) := fun t ↦ geodesicParallelSection hγ hr.le u t
    let X : ∀ t, TangentSpace I (γ t) := fun t ↦ (modelSine k t / modelSine k r) • E_u t
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (Icc 0 r) ∧
      X 0 = 0 ∧ X r = E_u r ∧
      geodesicIndexForm I γ X X 0 r = modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          (⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_u t)
              (curveVelocityWithin I γ (Icc 0 r) t)
              (curveVelocityWithin I γ (Icc 0 r) t), E_u t⟫_ℝ - k) := by
  intro E_u X
  have hs_pos : 0 < modelSine k r := modelSine_pos hr hk
  let φ : ℝ → ℝ := fun t ↦ modelSine k t / modelSine k r
  let φ' : ℝ → ℝ := fun t ↦ modelCosine k t / modelSine k r
  have hφ_d : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ (hasDerivAt_modelSine k t).div_const _
  have hφ'_d : ∀ t, HasDerivAt φ' (-k * φ t) t := fun t ↦
    ((hasDerivAt_modelCosine k t).div_const (modelSine k r)).congr_deriv
      (by dsimp [φ]; ring)
  have hE_sm := contMDiffOn_geodesicParallelSection hγ hr.le u
  have hX_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (X t))
      (Icc 0 r) :=
    (((contDiff_modelSine k).div_const (modelSine k r)).of_le (by simp)).contMDiff.contMDiffOn
      |>.smul_totalSpace (hE_sm.of_le (by simp))
  have hX0 : X 0 = 0 := by simp [X, modelSine_zero]
  have hXr : X r = E_u r := by simp [X, div_self hs_pos.ne']
  have hE_coord : ∀ t ∈ Icc 0 r,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ E_u (γ t)) (Icc 0 r) t := fun t ht ↦
    differentiableWithinAt_sectionCoord γ E_u
      ((hE_sm t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDX : ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ X (Icc 0 r) t = φ' t • E_u t := fun t ht ↦ by
    rw [alongCurveWithin_smul (leviCivitaConnection I M) γ E_u φ (Icc 0 r)
      (hφ_d t).differentiableAt.differentiableWithinAt (hE_coord t ht),
      (hφ_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr t ht),
      alongCurveWithin_geodesicParallelSection hγ hr.le u ht, smul_zero, add_zero]
  have hD2X : ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ
        (alongCurveWithin (leviCivitaConnection I M) γ X (Icc 0 r)) (Icc 0 r) t =
        (-k * φ t) • E_u t := fun t ht ↦ by
    have hcongr := alongCurveWithin_congr (s := Icc 0 r) (t := t) (leviCivitaConnection I M) γ
      (alongCurveWithin (leviCivitaConnection I M) γ X (Icc 0 r))
      (mem_of_superset self_mem_nhdsWithin fun s hs ↦ hDX s hs) (hDX t ht)
    rw [hcongr, alongCurveWithin_smul (leviCivitaConnection I M) γ E_u φ' (Icc 0 r)
      (hφ'_d t).differentiableAt.differentiableWithinAt (hE_coord t ht),
      (hφ'_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr t ht),
      alongCurveWithin_geodesicParallelSection hγ hr.le u ht, smul_zero, add_zero]
  refine ⟨hX_sm, hX0, hXr, ?_⟩
  rw [geodesicIndexForm_eq_sub_integral_jacobi hr.le hX_sm (hX_sm.of_le (by norm_num)),
    hX0, inner_zero_right, sub_zero, hXr, hDX r (right_mem_Icc.mpr hr.le),
    real_inner_smul_left, real_inner_self_eq_norm_sq,
    (norm_geodesicParallelSection hγ hr.le u (right_mem_Icc.mpr hr.le)).trans hu,
    one_pow, mul_one]
  change modelCotangent k r - _ = _
  congr 1
  rw [intervalIntegral.integral_congr]
  intro t ht_u
  have ht : t ∈ Icc 0 r := uIcc_of_le hr.le ▸ ht_u
  dsimp only
  rw [hD2X t ht]
  dsimp only [X]
  have hE_norm : ⟪E_u t, E_u t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (norm_geodesicParallelSection hγ hr.le u ht).trans hu, one_pow]
  simp only [map_smul, LinearMap.smul_apply, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, hE_norm]
  ring

private theorem geodesicSphereMeanCurvature_eq_sub_sum_gap
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (bFull : OrthonormalBasis (Option (Fin (Module.finrank ℝ E - 1))) ℝ
      (TangentSpace I (riemannianExp I M p ((0 : ℝ) • v))))
    (hbFull_none : bFull none = curveVelocityWithin I
      (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0) :
    ∃ Y : Fin (Module.finrank ℝ E - 1) → ∀ s,
        TangentSpace I (riemannianExp I M p (s • v)),
      (∀ i, IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Icc 0 r)) ∧
      (∀ i, Y i 0 = 0) ∧
      (∀ i, Y i r = geodesicParallelSection
        (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) r) ∧
      (∀ i, geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Y i) 0 r ≤
        geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v))
          (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le
              (bFull (some i)) t)
          (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le
              (bFull (some i)) t) 0 r) ∧
      ((∀ i, geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Y i) 0 r =
        geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v))
          (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le
              (bFull (some i)) t)
          (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le
              (bFull (some i)) t) 0 r) →
        ∀ i, EqOn (fun t ↦ (modelSine k t / modelSine k r) •
          geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) t)
          (Y i) (Icc 0 r)) ∧
      (((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
        (∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k)) -
        geodesicSphereMeanCurvature I M p v r =
        ∑ i : Fin (Module.finrank ℝ E - 1),
          (geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v))
            (fun t ↦ (modelSine k t / modelSine k r) •
              geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le
                (bFull (some i)) t)
            (fun t ↦ (modelSine k t / modelSine k r) •
              geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le
                (bFull (some i)) t) 0 r -
          geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Y i) 0 r)) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) := isGeodesicCurveOn_expRay hr hdom
  let m := Module.finrank ℝ E - 1
  let E_par : Fin m → ∀ t, TangentSpace I (γ t) := fun i t ↦
    geodesicParallelSection hγ hr.le (bFull (some i)) t
  let X : Fin m → ∀ t, TangentSpace I (γ t) := fun i t ↦
    (modelSine k t / modelSine k r) • E_par i t
  have hEr_orth : Orthonormal ℝ (fun i ↦ E_par i r) := by
    let b_r := bFull.map (geodesicParallelEquiv hγ hr.le (right_mem_Icc.mpr hr.le))
    exact ⟨fun i ↦ b_r.orthonormal.1 (some i),
      fun i j hij ↦ b_r.orthonormal.2 (fun h ↦ hij (Option.some.inj h))⟩
  have hEr_perp : ∀ i, ⟪E_par i r, curveVelocityWithin I γ (Icc 0 r) r⟫_ℝ = 0 := fun i ↦ by
    let b_r := bFull.map (geodesicParallelEquiv hγ hr.le (right_mem_Icc.mpr hr.le))
    have hvel : curveVelocityWithin I γ (Icc 0 r) r = b_r none := by
      simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hbFull_none]
      exact (geodesicParallelSection_curveVelocityWithin hγ hr.le (right_mem_Icc.mpr hr.le)).symm
    rw [hvel]; exact b_r.orthonormal.2 (Option.some_ne_none i)
  have hY_ex : ∀ i : Fin m, ∃ Yi : ∀ s, TangentSpace I (γ s),
      IsJacobiFieldOn I γ Yi (Icc 0 r) ∧ Yi 0 = 0 ∧ Yi r = E_par i r := fun i ↦
    let ⟨Yi, h1, h2, h3, _⟩ :=
      exists_isJacobiFieldOn_of_lt_firstConjugateTime hr hdom hlt (E_par i r)
    ⟨Yi, h1, h2, h3⟩
  choose Y hY hY0 hYr using hY_ex
  have hH_eq : geodesicSphereMeanCurvature I M p v r =
      ∑ i : Fin m, geodesicIndexForm I γ (Y i) (Y i) 0 r :=
    geodesicSphereMeanCurvature_eq_sum_geodesicIndexForm hv hr hdom hlt hdim (Fintype.card_fin m)
      (fun i ↦ E_par i r) hEr_orth hEr_perp Y hY hY0 hYr
  have hX_res : ∀ i : Fin m,
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (X i t)) (Icc 0 r) ∧
      X i 0 = 0 ∧ X i r = E_par i r ∧
      geodesicIndexForm I γ (X i) (X i) 0 r = modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          (⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
              (curveVelocityWithin I γ (Icc 0 r) t)
              (curveVelocityWithin I γ (Icc 0 r) t), E_par i t⟫_ℝ - k) := fun i ↦
    modelSine_indexForm_eq hr hγ k hk (bFull (some i)) (bFull.orthonormal.1 (some i))
  have hidx_le : ∀ i : Fin m,
      geodesicIndexForm I γ (Y i) (Y i) 0 r ≤ geodesicIndexForm I γ (X i) (X i) 0 r ∧
      (geodesicIndexForm I γ (Y i) (Y i) 0 r = geodesicIndexForm I γ (X i) (X i) 0 r ↔
        EqOn (X i) (Y i) (Icc 0 r)) := fun i ↦
    geodesicIndexForm_jacobi_le_and_eq_iff hr hdom hlt ((hX_res i).1.of_le (by norm_num))
      (hX_res i).2.1 (hY i) (hY0 i) ((hYr i).trans (hX_res i).2.2.1.symm)
  refine ⟨Y, hY, hY0, hYr, fun i ↦ (hidx_le i).1, fun heq i ↦ (hidx_le i).2.mp (heq i), ?_⟩
  -- Express `∑ i, I(X_i, X_i)` using `ricciTensor` along `γ`.
  have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc 0 r) t)) (Icc 0 r) :=
    hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦
      (curveVelocityLiftWithin_apply γ (Icc 0 r) t).symm
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hint : ∀ i : Fin m, IntervalIntegrable (fun t ↦ (modelSine k t / modelSine k r) ^ 2 *
      (⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
          (curveVelocityWithin I γ (Icc 0 r) t)
          (curveVelocityWithin I γ (Icc 0 r) t), E_par i t⟫_ℝ - k)) volume 0 r := fun i ↦ by
    have hsec := contMDiffOn_geodesicParallelSection hγ hr.le (bFull (some i))
    have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      hsec hvel_sm hvel_sm
    have hcurv_cont : ContinuousOn (fun t ↦
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E_par i t)
            (curveVelocityWithin I γ (Icc 0 r) t)
            (curveVelocityWithin I γ (Icc 0 r) t), E_par i t⟫_ℝ) (Icc 0 r) :=
      ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
        hR.continuousOn hsec.continuousOn
    have hsin_cont : ContinuousOn (fun t : ℝ ↦ (modelSine k t / modelSine k r) ^ 2) (Icc 0 r) :=
      (((contDiff_modelSine k).continuous.div_const _).pow 2).continuousOn
    exact (hsin_cont.mul (hcurv_cont.sub continuousOn_const)).intervalIntegrable_of_Icc hr.le
  have hsumX : ∑ i : Fin m, geodesicIndexForm I γ (X i) (X i) 0 r =
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (γ t)
              (curveVelocity I γ t) (curveVelocity I γ t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k) := by
    simp_rw [fun i ↦ (hX_res i).2.2.2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
    have hcast : (m : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
      dsimp only [m]; rw [Nat.cast_sub hdim, Nat.cast_one]
    rw [hcast]
    congr 1
    rw [intervalIntegral.integral_congr]
    intro t ht_u
    have ht : t ∈ Icc 0 r := uIcc_of_le hr.le ▸ ht_u
    dsimp only
    let b_t := bFull.map (geodesicParallelEquiv hγ hr.le ht)
    have hbt_none : b_t none = curveVelocityWithin I γ (Icc 0 r) t := by
      simp only [b_t, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hbFull_none]
      exact geodesicParallelSection_curveVelocityWithin hγ hr.le ht
    have hric := (leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) b_t
      (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)
    rw [Fintype.sum_option, hbt_none, (leviCivitaConnection I M).curvatureTensor_self,
      LinearMap.zero_apply, inner_zero_right, zero_add] at hric
    rw [curveVelocity_eq_within_expRay hr hdom ht, hric]
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hcast]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [b_t, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, E_par]
    exact real_inner_comm _ _
  dsimp only [γ, E_par, X, m] at hsumX hH_eq
  rw [← hsumX, hH_eq, ← Finset.sum_sub_distrib]

/-- **Curvature-free geodesic sphere mean curvature comparison.**
Along a unit-speed radial geodesic `γ(t) = exp_p(t • v)` strictly before the first conjugate
time (`0 < r`, `r • v ∈ expDomain I M p`, `ENNReal.ofReal r < firstConjugateTime I M p v`),
with `s_k > 0` on `(0, r]` (`0 < k → r < π / √k`),
`H(p, v, r) ≤ (n - 1) cot_k(r) - ∫_0^r (s_k(t) / s_k(r))² (Ric(γ'(t), γ'(t)) - (n - 1) k) dt`.
Valid for all dimensions `n ≥ 1` without assuming completeness of `M` or a pointwise Ricci lower
bound. -/
theorem geodesicSphereMeanCurvature_le (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k) :
    geodesicSphereMeanCurvature I M p v r ≤
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k) := by
  obtain ⟨_, bFull, _, hbFull_none, _⟩ :=
    exists_adapted_frame hv hr hdom hdim rfl (isGeodesicCurveOn_expRay hr hdom)
  obtain ⟨Y, _, _, _, hle, _, hgap⟩ :=
    geodesicSphereMeanCurvature_eq_sub_sum_gap hdim hv hr hdom hlt k hk bFull hbFull_none
  have hnn : 0 ≤ ∑ i : Fin (Module.finrank ℝ E - 1),
      (geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v))
        (fun t ↦ (modelSine k t / modelSine k r) •
          geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) t)
        (fun t ↦ (modelSine k t / modelSine k r) •
          geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) t) 0 r -
        geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) (Y i) (Y i) 0 r) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)
  exact sub_nonneg.mp (hnn.trans_eq hgap.symm)

/-- **Mean-curvature equality forces spherical-model Jacobi fields.** If equality holds in
`geodesicSphereMeanCurvature_le` at radius `r`, then for every tangent vector `u` at `γ 0`
orthogonal to `γ'(0)`, `t ↦ modelSine k t • geodesicParallelSection hγ hr.le u t` is a Jacobi
field along `γ` on `[0, r]`. -/
theorem isJacobiFieldOn_modelSine_smul_of_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : geodesicSphereMeanCurvature I M p v r =
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k))
    (hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r))
    {u : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v))}
    (hu_perp : ⟪u, curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0) :
    IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v))
      (fun t ↦ modelSine k t • geodesicParallelSection hγ hr.le u t) (Icc 0 r) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  by_cases hu0 : u = 0
  · subst hu0
    exact (isJacobiFieldOn_zero hγ).congr fun t ht ↦ by
      simp [geodesicParallelSection_zero hγ hr.le ht]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₀ : TangentSpace I (γ 0) := ‖u‖⁻¹ • u
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Icc 0 r) 0
    have hγ0 : γ 0 = p := by simp [γ]
    have hv₀_norm : ‖v₀‖ = 1 := by
      have hv0_eq : tCastIso (I := I) hγ0 v₀ = v := by
        rw [tCastIso_apply]; dsimp only [v₀, γ]
        rw [curveVelocityWithin_expRay hr hdom (left_mem_Icc.mpr hr.le), zero_smul]
        exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
      rw [← (tCastIso (I := I) hγ0).norm_map, hv0_eq, hv]
    have huv₀ : ⟪u₀, v₀⟫_ℝ = 0 := by
      dsimp only [u₀, v₀]; rw [real_inner_smul_left, hu_perp, mul_zero]
    let m := Module.finrank ℝ E - 1
    have horth2 : Orthonormal ℝ ![v₀, u₀] := orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hv₀_norm, hu₀_norm, huv₀, real_inner_comm u₀ v₀]
    have h2le : 2 ≤ Module.finrank ℝ (TangentSpace I (γ 0)) := by
      have hle := horth2.linearIndependent.fintype_card_le_finrank
      simpa using hle
    have hm_pos : 0 < m := by
      have hfin := TauCeti.finrank_tangentSpace (I := I) (γ 0)
      omega
    let i0 : Fin m := ⟨0, hm_pos⟩
    let sIdx : Set (Option (Fin m)) := {none, some i0}
    let f0 : Option (Fin m) → TangentSpace I (γ 0) := fun q ↦
      match q with | none => v₀ | some _ => u₀
    have hf0 : Orthonormal ℝ (sIdx.domRestrict f0) :=
      ⟨fun ⟨a, ha⟩ ↦ by
        rcases ha with rfl | rfl
        · exact hv₀_norm
        · exact hu₀_norm,
       fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact (real_inner_comm u₀ v₀).trans huv₀
        · exact huv₀
        · exact absurd rfl hab⟩
    have hcard_opt : Module.finrank ℝ (TangentSpace I (γ 0)) = Fintype.card (Option (Fin m)) := by
      rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I)]; omega
    obtain ⟨bFull, hbFull_eq⟩ := hf0.exists_orthonormalBasis_extension_of_card_eq hcard_opt
    have hbFull_none : bFull none = v₀ := hbFull_eq none (Or.inl rfl)
    have hbFull_i0 : bFull (some i0) = u₀ := hbFull_eq (some i0) (Or.inr rfl)
    obtain ⟨Y, hY, _, _, hle, heq_imp, hgap⟩ :=
      geodesicSphereMeanCurvature_eq_sub_sum_gap hdim hv hr hdom hlt k hk bFull hbFull_none
    have hsum0 : ∑ i : Fin m,
        (geodesicIndexForm I γ (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) t)
          (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) t)
            0 r -
          geodesicIndexForm I γ (Y i) (Y i) 0 r) = 0 :=
      hgap.symm.trans (sub_eq_zero.mpr heq.symm)
    have heach0 : ∀ i : Fin m, geodesicIndexForm I γ (Y i) (Y i) 0 r =
        geodesicIndexForm I γ (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) t)
          (fun t ↦ (modelSine k t / modelSine k r) •
            geodesicParallelSection (isGeodesicCurveOn_expRay hr hdom) hr.le (bFull (some i)) t)
          0 r := fun i ↦ by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp
        hsum0 i (Finset.mem_univ i)
      linarith
    have hEq_i0 := heq_imp heach0 i0
    have hX_jac : IsJacobiFieldOn I γ (fun t ↦ (modelSine k t / modelSine k r) •
        geodesicParallelSection hγ hr.le u₀ t) (Icc 0 r) :=
      (hY i0).congr fun t ht ↦ by
        have ht_eq := hEq_i0 ht
        rw [hbFull_i0] at ht_eq
        exact ht_eq
    have hs_r : modelSine k r ≠ 0 := (modelSine_pos hr hk).ne'
    have hscale := (hX_jac.const_smul (modelSine k r)).const_smul ‖u‖
    refine hscale.congr fun t ht ↦ ?_
    dsimp only [u₀]
    rw [geodesicParallelSection_smul hγ hr.le _ _ ht]
    simp only [smul_smul]
    congr 1; field_simp

private theorem continuousOn_normDet_expDerivLM (p : M) :
    ContinuousOn (fun w : TangentSpace I p ↦ (expDerivLM (I := I) p w).normDet)
      (expDomain I M p) := by
  let b0 := stdOrthonormalBasis ℝ (TangentSpace I p)
  let G : TangentSpace I p → Matrix (Fin (Module.finrank ℝ (TangentSpace I p)))
      (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ := fun w ↦ Matrix.of fun i j ↦
    ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (b0 i),
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (b0 j)⟫_ℝ
  let ofMat : (Fin (Module.finrank ℝ (TangentSpace I p)) →
      Fin (Module.finrank ℝ (TangentSpace I p)) → ℝ) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ (TangentSpace I p)))
        (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hG_cont : ContinuousOn G (expDomain I M p) :=
    ofMat.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((contMDiffOn_riemannianExp p).contDiffOn_inner_mfderiv (m := ∞) (by simp)
        (isOpen_expDomain p) (b0 i) (b0 j)).continuousOn)
  have hfun : (fun w ↦ (expDerivLM (I := I) p w).normDet) =
      fun w ↦ Real.sqrt (G w).det := funext fun w ↦ by
    have hsq := LinearMap.normDet_sq_eq_det_gram (expDerivLM (I := I) p w) b0
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [← Real.sqrt_sq (LinearMap.normDet_nonneg _), hsq]; rfl
  rw [hfun]
  exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hG_cont)

/-- **Small-radius asymptotics of radial area density (without completeness).** As `t → 0⁺`,
`radialAreaDensity I M p v t / (modelSine K t) ^ (n - 1) → 1`. -/
theorem tendsto_radialAreaDensity_div_modelSine_pow_zero
    (p : M) (v : TangentSpace I p) (K : ℝ) :
    Tendsto (fun t : ℝ ↦
      radialAreaDensity I M p v t / (modelSine K t) ^ (Module.finrank ℝ E - 1)) (𝓝[>] 0) (𝓝 1) := by
  let b0 := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hnd_at0 : ContinuousAt (fun w ↦ (expDerivLM (I := I) p w).normDet) 0 :=
    (continuousOn_normDet_expDerivLM p).continuousAt
      ((isOpen_expDomain p).mem_nhds (zero_mem_expDomain p))
  have hnd0 : (expDerivLM (I := I) p 0).normDet = 1 := by
    have h0 : riemannianExp I M p 0 = p := by simp
    have hmap : ∀ k, tCastIso (I := I) h0 (expDerivLM (I := I) p 0 (b0 k)) = b0 k := fun k ↦ by
      rw [tCastIso_apply]; exact mfderiv_riemannianExp_apply_zero p (b0 k)
    have hsq := LinearMap.normDet_sq_eq_det_gram (expDerivLM (I := I) p 0) b0
    have hgram : Matrix.gram ℝ (fun i ↦ expDerivLM (I := I) p 0 (b0 i)) = 1 := by
      ext i j
      simp only [Matrix.gram_apply]
      rw [← (tCastIso (I := I) h0).inner_map_map, hmap i, hmap j]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, b0.orthonormal.1, one_pow]
      · rw [Matrix.one_apply_ne hij]; exact b0.orthonormal.2 hij
    simp only [RCLike.ofReal_real_eq_id, id_eq, hgram, Matrix.det_one] at hsq
    exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hnum : Tendsto (fun t : ℝ ↦ (expDerivLM (I := I) p (t • v)).normDet) (𝓝[>] 0) (𝓝 1) := by
    have hsm : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 (0 : TangentSpace I p)) := by
      have h0 : ContinuousAt (fun t : ℝ ↦ t • v) 0 :=
        continuous_id.continuousAt.smul continuousAt_const
      simpa only [zero_smul] using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hnd_t : Tendsto (fun w ↦ (expDerivLM (I := I) p w).normDet)
        (𝓝 (0 : TangentSpace I p)) (𝓝 1) :=
      hnd0 ▸ hnd_at0.tendsto
    exact hnd_t.comp hsm
  have hden : Tendsto (fun t : ℝ ↦ (modelSine K t / t) ^ (Module.finrank ℝ E - 1))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_modelSine_div_zero K).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow (Module.finrank ℝ E - 1)
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
  simp only [Pi.div_apply, radialAreaDensity_def, div_pow, div_div_eq_mul_div]
  dsimp only [expDerivLM]
  rw [mul_comm (t ^ _)]
  rfl

private theorem curvatureFree_antitone_setup (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k) :
    let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
    let g : ℝ → ℝ := fun τ ↦ ∫ t in (0 : ℝ)..τ, (modelSine k t / modelSine k τ) ^ 2 *
      ((leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) -
        ((Module.finrank ℝ E : ℝ) - 1) * k)
    let q : ℝ → ℝ := fun τ ↦
      Real.log (radialAreaDensity I M p v τ / (modelSine k τ) ^ (Module.finrank ℝ E - 1)) +
        ∫ s in (0 : ℝ)..τ, g s
    ContinuousOn g (Icc 0 r) ∧ IntervalIntegrable g volume 0 r ∧
      AntitoneOn q (Ioc 0 r) ∧ Tendsto q (𝓝[>] 0) (𝓝 0) ∧
      (∀ τ ∈ Ioo 0 r, HasDerivAt q
        (geodesicSphereMeanCurvature I M p v τ -
          (((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k τ - g τ)) τ) := by
  intro γ g q
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) := isGeodesicCurveOn_expRay hr hdom
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  obtain ⟨_, bFull, _, hbFull_none, _⟩ := exists_adapted_frame hv hr hdom hdim rfl hγ
  let ric : ℝ → ℝ := fun t ↦
    (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) -
      ((Module.finrank ℝ E : ℝ) - 1) * k
  have hric_cont : ContinuousOn ric (Icc 0 r) := by
    have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc 0 r) t)) (Icc 0 r) :=
      hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦
        (curveVelocityLiftWithin_apply γ (Icc 0 r) t).symm
    let sumCurv : ℝ → ℝ := fun t ↦ ∑ i : Fin (Module.finrank ℝ E - 1),
      ⟪geodesicParallelSection hγ hr.le (bFull (some i)) t,
        (leviCivitaConnection I M).curvatureTensor (γ t)
          (geodesicParallelSection hγ hr.le (bFull (some i)) t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)⟫_ℝ
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      (F := E) (V := fun x : M ↦ TangentSpace I x)
    have hsum_cont : ContinuousOn sumCurv (Icc 0 r) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ by
        have hsec := contMDiffOn_geodesicParallelSection hγ hr.le (bFull (some i))
        have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
          hsec hvel_sm hvel_sm
        exact ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
          hsec.continuousOn hR.continuousOn
    refine (hsum_cont.sub (continuousOn_const (c := ((Module.finrank ℝ E : ℝ) - 1) * k))).congr
      fun t ht ↦ ?_
    let b_t := bFull.map (geodesicParallelEquiv hγ hr.le ht)
    have hbt_none : b_t none = curveVelocityWithin I γ (Icc 0 r) t := by
      simp only [b_t, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hbFull_none]
      exact geodesicParallelSection_curveVelocityWithin hγ hr.le ht
    have hric_eq := (leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) b_t
      (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)
    rw [Fintype.sum_option, hbt_none, (leviCivitaConnection I M).curvatureTensor_self,
      LinearMap.zero_apply, inner_zero_right, zero_add] at hric_eq
    dsimp only [ric, sumCurv]; rw [curveVelocity_eq_within_expRay hr hdom ht, hric_eq]; rfl
  let F0 : ℝ → ℝ := fun τ ↦ ∫ t in (0 : ℝ)..τ, (modelSine k t) ^ 2 * ric t
  have hF0_cont : ContinuousOn F0 (Icc 0 r) := by
    have hF0_int : ContinuousOn (fun t ↦ (modelSine k t) ^ 2 * ric t) (Icc 0 r) :=
      (((contDiff_modelSine k).continuous.pow 2).continuousOn).mul hric_cont
    rw [← uIcc_of_le hr.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (uIcc_of_le hr.le ▸ hF0_int.integrableOn_Icc)
  have hs_pos_Ioc : ∀ τ ∈ Ioc 0 r, 0 < modelSine k τ := fun τ hτ ↦
    modelSine_pos hτ.1 fun hk_pos ↦ hτ.2.trans_lt (hk hk_pos)
  have hg_cont_Ioc : ContinuousOn g (Ioc 0 r) := by
    refine ((hF0_cont.mono Ioc_subset_Icc_self).div
      (((contDiff_modelSine k).continuous.pow 2).continuousOn.mono Ioc_subset_Icc_self)
      fun τ hτ ↦ pow_ne_zero 2 (hs_pos_Ioc τ hτ).ne').congr fun τ _ ↦ ?_
    dsimp only [g, F0, Pi.div_apply, Pi.pow_apply]
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [div_pow]; ring
  have hg_tend0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hric_cont.norm
    have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, left_mem_Icc.mpr hr.le, rfl⟩)
    have hsin_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        (1 / 2 : ℝ) ≤ modelSine k τ / τ ∧ modelSine k τ / τ ≤ (3 / 2 : ℝ) :=
      ((tendsto_modelSine_div_zero k).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).eventually
        (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hsin_ev
    have h_in_ball : ∀ {x : ℝ}, x ∈ Ioo 0 (min r δ) →
        (1 / 2 : ℝ) ≤ modelSine k x / x ∧ modelSine k x / x ≤ (3 / 2 : ℝ) := fun hx ↦
      hδ_sub ⟨by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le]
        exact hx.2.trans_le (min_le_right _ _), hx.1⟩
    have hg_bound : ∀ τ ∈ Ioo 0 (min r δ), ‖g τ‖ ≤ 9 * C * τ := fun τ hτ ↦ by
      have hτ_le_r : τ ≤ r := hτ.2.le.trans (min_le_left _ _)
      dsimp only [g]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 9 * C)
        fun t ht ↦ ?_).trans ?_
      · rw [uIoc_of_le hτ.1.le] at ht
        have ht_s := h_in_ball ⟨ht.1, ht.2.trans_lt hτ.2⟩
        have hτ_s := h_in_ball hτ
        have hsτ : 0 < modelSine k τ := hs_pos_Ioc τ ⟨hτ.1, hτ_le_r⟩
        have hst : 0 < modelSine k t := hs_pos_Ioc t ⟨ht.1, ht.2.trans hτ_le_r⟩
        have hratio : modelSine k t / modelSine k τ ≤ 3 := by
          have h1 : modelSine k t ≤ (3 / 2 : ℝ) * t := (div_le_iff₀ ht.1).mp ht_s.2
          have h2 : (1 / 2 : ℝ) * τ ≤ modelSine k τ := (le_div_iff₀ hτ.1).mp hτ_s.1
          rw [div_le_iff₀ hsτ]; nlinarith [ht.2]
        have hsq_le : (modelSine k t / modelSine k τ) ^ 2 ≤ 9 := by
          have hnn : 0 ≤ modelSine k t / modelSine k τ := div_nonneg hst.le hsτ.le; nlinarith
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hsq_le (hC ⟨t, ⟨ht.1.le, ht.2.trans hτ_le_r⟩, rfl⟩)
          (norm_nonneg _) (by norm_num)
      · rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le), sub_zero, mul_comm (9 * C) τ]
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    refine ⟨min (min r δ) (ε / (9 * C + 1)),
      lt_min (lt_min hr hδ_pos) (div_pos hε (by positivity)), fun {τ} hτ hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ] at hdist
    rw [Real.dist_eq, sub_zero]
    calc ‖g τ‖ ≤ 9 * C * τ := hg_bound τ ⟨hτ, hdist.trans_le (min_le_left _ _)⟩
      _ ≤ (9 * C + 1) * τ := by nlinarith [show (0 : ℝ) < τ from hτ]
      _ < (9 * C + 1) * (ε / (9 * C + 1)) :=
        mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hg_cont : ContinuousOn g (Icc 0 r) := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · rw [← insert_left_Ioc hr.le, continuousWithinAt_insert_self]
      rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
      exact hg_tend0.mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)
    · have hmem : Ioc 0 r ∈ 𝓝[Icc 0 r] τ :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 r) (isOpen_Ioi.mem_nhds hτ_pos))
          fun x hx ↦ ⟨hx.2, hx.1.2⟩
      exact (hg_cont_Ioc τ ⟨hτ_pos, hτ.2⟩).mono_of_mem_nhdsWithin hmem
  have hg_int : IntervalIntegrable g volume 0 r := hg_cont.intervalIntegrable_of_Icc hr.le
  have hG_cont : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (Icc 0 r) := by
    rw [← uIcc_of_le hr.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (uIcc_of_le hr.le ▸ hg_cont.integrableOn_Icc)
  have hlog_d : ∀ τ ∈ Ioo 0 r,
      HasDerivAt (fun s ↦ Real.log (radialAreaDensity I M p v s /
          (modelSine k s) ^ (Module.finrank ℝ E - 1)))
        (geodesicSphereMeanCurvature I M p v τ -
          ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k τ) τ := fun τ hτ ↦ by
    have hτ_dom : τ • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub (Ioo_subset_Icc_self hτ))
    have hτ_lt : ENNReal.ofReal τ < firstConjugateTime I M p v :=
      ((ENNReal.ofReal_le_ofReal hτ.2.le).trans_lt hlt)
    have hs_pos := hs_pos_Ioc τ ⟨hτ.1, hτ.2.le⟩
    have h1 := hasDerivAt_log_radialAreaDensity hv hτ.1 hτ_dom hτ_lt hdim
    have h2 : HasDerivAt (fun s ↦ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (modelSine k s))
        (((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k τ) τ := by
      rw [Nat.cast_sub hdim, Nat.cast_one]
      exact (((hasDerivAt_modelSine k τ).log hs_pos.ne').const_mul _).congr_deriv
        (congrArg _ (show modelCosine k τ / modelSine k τ = modelCotangent k τ from rfl))
    have hev : (fun s ↦ Real.log (radialAreaDensity I M p v s /
          (modelSine k s) ^ (Module.finrank ℝ E - 1))) =ᶠ[𝓝 τ]
        fun s ↦ Real.log (radialAreaDensity I M p v s) -
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (modelSine k s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
      have hs_dom : s • v ∈ expDomain I M p :=
        mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub (Ioo_subset_Icc_self hs))
      have hs_lt : ENNReal.ofReal s < firstConjugateTime I M p v :=
        ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hlt)
      have hrad_s := radialAreaDensity_pos_of_lt_firstConjugateTime hs.1 hs_dom hs_lt
      have hs_sin := hs_pos_Ioc s ⟨hs.1, hs.2.le⟩
      rw [Real.log_div hrad_s.ne' (pow_pos hs_sin _).ne', Real.log_pow]
    exact (h1.sub h2).congr_of_eventuallyEq hev
  have hG_d : ∀ τ ∈ Ioo 0 r, HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g τ) τ := fun τ hτ ↦ by
    have ha : (0 : ℝ) ∈ uIcc 0 r := left_mem_uIcc
    exact intervalIntegral.integral_hasDerivAt_right (hg_int.mono_set (uIcc_subset_uIcc ha
      (by rw [uIcc_of_le hr.le]; exact Ioo_subset_Icc_self hτ)))
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
      ((hg_cont τ (Ioo_subset_Icc_self hτ)).continuousAt (Icc_mem_nhds hτ.1 hτ.2))
  have hq_d : ∀ τ ∈ Ioo 0 r, HasDerivAt q
      (geodesicSphereMeanCurvature I M p v τ -
        (((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k τ - g τ)) τ := fun τ hτ ↦
    ((hlog_d τ hτ).add (hG_d τ hτ)).congr_deriv (by ring)
  have hrad_cont : ContinuousOn (fun τ ↦ radialAreaDensity I M p v τ) (Icc 0 r) := by
    have hsmul_cont : ContinuousOn (fun τ : ℝ ↦ τ • v) (Icc 0 r) :=
      (continuous_id.smul continuous_const).continuousOn
    have hnd_c : ContinuousOn (fun τ : ℝ ↦ (expDerivLM (I := I) p (τ • v)).normDet) (Icc 0 r) :=
      (continuousOn_normDet_expDerivLM p).comp hsmul_cont fun τ hτ ↦
        mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub hτ)
    exact ((continuousOn_pow _).mul hnd_c).congr fun τ _ ↦ rfl
  have hq_cont : ContinuousOn q (Ioc 0 r) := by
    let φ : ℝ → ℝ := fun τ ↦
      radialAreaDensity I M p v τ / (modelSine k τ) ^ (Module.finrank ℝ E - 1)
    have hdiv_cont : ContinuousOn φ (Ioc 0 r) :=
      (hrad_cont.mono Ioc_subset_Icc_self).div
        (((contDiff_modelSine k).continuous.pow _).continuousOn.mono Ioc_subset_Icc_self)
        fun τ hτ ↦ (pow_pos (hs_pos_Ioc τ hτ) _).ne'
    have hlog_cont : ContinuousOn (fun τ ↦ Real.log (φ τ)) (Ioc 0 r) := fun τ hτ ↦ by
      have hτ_dom : τ • v ∈ expDomain I M p :=
        mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨hτ.1.le, hτ.2⟩)
      have hτ_lt : ENNReal.ofReal τ < firstConjugateTime I M p v :=
        ((ENNReal.ofReal_le_ofReal hτ.2).trans_lt hlt)
      have hpos : 0 < φ τ :=
        div_pos (radialAreaDensity_pos_of_lt_firstConjugateTime hτ.1 hτ_dom hτ_lt)
          (pow_pos (hs_pos_Ioc τ hτ) _)
      exact (Real.continuousAt_log hpos.ne').comp_continuousWithinAt (hdiv_cont τ hτ)
    exact hlog_cont.add (hG_cont.mono Ioc_subset_Icc_self)
  have hq_anti : AntitoneOn q (Ioc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 r) hq_cont
    · rw [interior_Ioc]
      exact fun τ hτ ↦ (hq_d τ hτ).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro τ hτ
      have hτ_dom : τ • v ∈ expDomain I M p :=
        mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub (Ioo_subset_Icc_self hτ))
      have hτ_lt : ENNReal.ofReal τ < firstConjugateTime I M p v :=
        ((ENNReal.ofReal_le_ofReal hτ.2.le).trans_lt hlt)
      have hle := geodesicSphereMeanCurvature_le hdim hv hτ.1 hτ_dom hτ_lt k
        fun hk_pos ↦ hτ.2.trans (hk hk_pos)
      rw [(hq_d τ hτ).deriv]
      dsimp only [g, γ]
      linarith
  have hq_tend0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun τ ↦ Real.log (radialAreaDensity I M p v τ /
        (modelSine k τ) ^ (Module.finrank ℝ E - 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp
          (tendsto_radialAreaDensity_div_modelSine_pow_zero p v k)
    have ht2 : Tendsto (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (𝓝[Icc 0 r] 0) (𝓝 0) := by
        simpa using (hG_cont 0 (left_mem_Icc.mpr hr.le)).tendsto
      exact h0.mono_left (nhdsWithin_le_of_mem
        (mem_nhdsWithin.mpr ⟨Iio r, isOpen_Iio, hr, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩))
    simpa using ht1.add ht2
  exact ⟨hg_cont, hg_int, hq_anti, hq_tend0, hq_d⟩

/-- **Curvature-free radial area density comparison.**
Along a unit-speed radial geodesic `γ(t) = exp_p(t • v)` strictly before the first conjugate
time (`0 < r`, `r • v ∈ expDomain I M p`, `ENNReal.ofReal r < firstConjugateTime I M p v`),
with `s_k > 0` on `(0, r]` (`0 < k → r < π / √k`),
`F(p, v, r) ≤ exp(- ∫_0^r ∫_0^τ (s_k(t)/s_k(τ))² (Ric(γ'(t), γ'(t)) - (n-1)k) dt dτ) s_k(r)^{n-1}`.
Valid for all dimensions `n ≥ 1` without assuming completeness of `M` or a pointwise Ricci lower
bound. -/
theorem radialAreaDensity_le_exp_integral (hdim : 1 ≤ Module.finrank ℝ E)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k) :
    radialAreaDensity I M p v r ≤
      Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        (modelSine k t / modelSine k τ) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k)) *
        (modelSine k r) ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨_, _, hq_anti, hq_tend0, _⟩ :=
    curvatureFree_antitone_setup hdim hv hr hdom hlt k hk
  have hqr_le :
      Real.log (radialAreaDensity I M p v r / (modelSine k r) ^ (Module.finrank ℝ E - 1)) +
      ∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        (modelSine k t / modelSine k τ) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k) ≤ 0 :=
    ge_of_tendsto hq_tend0 (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun τ hτ ↦
      hq_anti ⟨hτ.1, hτ.2.le⟩ ⟨hr, le_rfl⟩ hτ.2.le)
  have hs_pow_pos : 0 < (modelSine k r) ^ (Module.finrank ℝ E - 1) :=
    pow_pos (modelSine_pos hr hk) _
  have hrad_pos := radialAreaDensity_pos_of_lt_firstConjugateTime hr hdom hlt
  have hlog_le : Real.log (radialAreaDensity I M p v r /
      (modelSine k r) ^ (Module.finrank ℝ E - 1)) ≤
      -∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        (modelSine k t / modelSine k τ) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k) := by linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (div_pos hrad_pos hs_pow_pos)] at hexp_le
  exact (div_le_iff₀ hs_pow_pos).mp hexp_le

/-- **Area-density equality forces mean-curvature equality on `(0, r]`.** If equality holds in
`radialAreaDensity_le_exp_integral` at radius `r`, then equality holds in
`geodesicSphereMeanCurvature_le` for all `τ ∈ Ioc 0 r`. -/
theorem geodesicSphereMeanCurvature_eq_of_radialAreaDensity_eq_exp_integral
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : radialAreaDensity I M p v r =
      Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        (modelSine k t / modelSine k τ) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k)) *
        (modelSine k r) ^ (Module.finrank ℝ E - 1)) :
    ∀ τ ∈ Ioc 0 r,
      geodesicSphereMeanCurvature I M p v τ =
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k τ -
          ∫ t in (0 : ℝ)..τ, (modelSine k t / modelSine k τ) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k) := by
  obtain ⟨hg_cont, _, hq_anti, hq_tend0, hq_d⟩ :=
    curvatureFree_antitone_setup hdim hv hr hdom hlt k hk
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  let g : ℝ → ℝ := fun τ ↦ ∫ t in (0 : ℝ)..τ, (modelSine k t / modelSine k τ) ^ 2 *
    ((leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) -
      ((Module.finrank ℝ E : ℝ) - 1) * k)
  let q : ℝ → ℝ := fun τ ↦
    Real.log (radialAreaDensity I M p v τ / (modelSine k τ) ^ (Module.finrank ℝ E - 1)) +
      ∫ s in (0 : ℝ)..τ, g s
  have hqr_zero : q r = 0 := by
    have hs_pow_pos : 0 < (modelSine k r) ^ (Module.finrank ℝ E - 1) :=
      pow_pos (modelSine_pos hr hk) _
    dsimp only [q, g, γ]
    rw [heq, mul_div_cancel_right₀ _ hs_pow_pos.ne', Real.log_exp]
    ring
  have hq_zero : ∀ τ ∈ Ioc 0 r, q τ = 0 := fun τ hτ ↦ by
    have h1 : q r ≤ q τ := hq_anti hτ ⟨hr, le_rfl⟩ hτ.2
    have h2 : q τ ≤ 0 :=
      ge_of_tendsto hq_tend0 (Filter.mem_of_superset (Ioo_mem_nhdsGT hτ.1) fun ε hε ↦
        hq_anti ⟨hε.1, hε.2.le.trans hτ.2⟩ hτ hε.2.le)
    linarith
  have hIoo_eq : ∀ τ ∈ Ioo 0 r,
      geodesicSphereMeanCurvature I M p v τ =
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k τ - g τ := fun τ hτ ↦ by
    have hconst : q =ᶠ[𝓝 τ] (fun _ ↦ (0 : ℝ)) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) fun s hs ↦ hq_zero s (Ioo_subset_Ioc_self hs)
    have hd0 : deriv q τ = 0 := by rw [hconst.deriv_eq, deriv_const]
    rw [(hq_d τ hτ).deriv] at hd0
    linarith
  intro τ hτ
  rcases hτ.2.lt_or_eq with hτ_lt | hτ_eq
  · exact hIoo_eq τ ⟨hτ.1, hτ_lt⟩
  · -- At `τ = r`, take the limit along `Ioo 0 r` by continuity of both sides on `Ioc 0 r`.
    rw [hτ_eq]
    have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
      ordConnected_geodesicInterval.out zero_mem_geodesicInterval
        (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
    have hH_cont : ContinuousOn (fun t : ℝ ↦ geodesicSphereMeanCurvature I M p v t) (Ioc 0 r) := by
      let φ : ℝ → TangentBundle I M × ℝ := fun t ↦ (TotalSpace.mk' E p v, t)
      have hφ_cont : ContinuousOn φ (Ioc 0 r) :=
        ((continuous_const (y := (TotalSpace.mk' E p v : TangentBundle I M))).prodMk
          continuous_id).continuousOn
      have hcomp := (continuousOn_geodesicSphereMeanCurvature (I := I) (M := M)).comp hφ_cont
        fun t ht ↦ ⟨ht.1, hv, mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩),
          (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt⟩
      exact hcomp.congr fun _ _ ↦ rfl
    have hrhs_cont : ContinuousOn (fun t : ℝ ↦
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k t - g t) (Ioc 0 r) := by
      have hcot_cont : ContinuousOn (modelCotangent k) (Ioc 0 r) := fun t ht ↦
        ((hasDerivAt_modelCosine k t).continuousAt.div
          (hasDerivAt_modelSine k t).continuousAt
          (modelSine_pos ht.1 fun hk_pos ↦ ht.2.trans_lt (hk hk_pos)).ne').continuousWithinAt
      exact (continuousOn_const.mul hcot_cont).sub (hg_cont.mono Ioc_subset_Icc_self)
    have ht1 : Tendsto (fun t ↦ geodesicSphereMeanCurvature I M p v t) (𝓝[Ioo 0 r] r)
        (𝓝 (geodesicSphereMeanCurvature I M p v r)) :=
      (hH_cont r ⟨hr, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono r Ioo_subset_Ioc_self)
    have ht2 : Tendsto (fun t ↦ ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k t - g t)
        (𝓝[Ioo 0 r] r)
        (𝓝 (((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r - g r)) :=
      (hrhs_cont r ⟨hr, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono r Ioo_subset_Ioc_self)
    have : (𝓝[Ioo 0 r] r).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hr.ne]
      exact right_mem_Icc.mpr hr.le
    exact tendsto_nhds_unique_of_eventuallyEq ht1 ht2
      (Filter.mem_of_superset self_mem_nhdsWithin hIoo_eq)

end CurvatureFreeComparison

end TauCeti.Manifold

end
