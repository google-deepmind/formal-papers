/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Conjugate Radius, Injectivity Radius, and the Riemannian Index Lemma

Provides the foundational conjugate-point, injectivity-radius, and variational index-lemma
infrastructure for Riemannian comparison geometry.

## Main declarations

- `TauCeti.Manifold.firstConjugateTime`, `TauCeti.Manifold.conjugateRadius`,
  `TauCeti.Manifold.injectivityRadiusAt`, `TauCeti.Manifold.injectivityRadius`: first conjugate
  time along radial geodesics, conjugate radius, and pointwise/global injectivity radii.
- `TauCeti.Manifold.cutTime_le_firstConjugateTime`,
  `TauCeti.Manifold.ofReal_le_conjugateRadius_iff_injective_mfderiv`,
  `TauCeti.Manifold.injectivityRadius_le_conjugateRadius`,
  `TauCeti.Manifold.isNormalDomain_ball_of_lt_injectivityRadiusAt`,
  `TauCeti.Manifold.injectivityRadius_pos_of_compactSpace`: comparisons between cut time,
  conjugate radius, and injectivity radius, normal-ball containment, and compactness positivity.
- `TauCeti.Manifold.exists_isJacobiFieldOn_of_lt_firstConjugateTime`,
  `TauCeti.Manifold.geodesicIndexForm_jacobi_le_and_eq_iff`,
  `TauCeti.Manifold.geodesicIndexForm_jacobi_le`,
  `TauCeti.Manifold.geodesicIndexForm_jacobi_eq_iff`,
  `TauCeti.Manifold.geodesicIndexForm_nonneg_of_le_firstConjugateTime`,
  `TauCeti.Manifold.isJacobiFieldOn_of_geodesicIndexForm_eq_zero_of_le_firstConjugateTime`:
  the Riemannian Index Lemma and endpoint-zero nonnegativity and Jacobi rigidity up to the first
  conjugate time via parallel-frame Wronskian coordinates.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Conjugate time, conjugate radius, and injectivity radius -/

section ConjugateAndInjectivity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The first conjugate time along the radial geodesic `t ↦ riemannianExp I M p (t • v)` from
`p` in direction `v`. -/
def firstConjugateTime (p : M) (v : TangentSpace I p) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 < t ∧ IsConjugateOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 t) 0 t),
    ENNReal.ofReal t

/-- Definitional formula for `firstConjugateTime`. -/
theorem firstConjugateTime_def (p : M) (v : TangentSpace I p) :
    firstConjugateTime I M p v =
      ⨅ (t : ℝ) (_ : 0 < t ∧ IsConjugateOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 t) 0 t),
        ENNReal.ofReal t :=
  rfl

/-- Before `firstConjugateTime I M p v`, no positive time `t` is conjugate to `0` along the radial
geodesic `s ↦ exp_p(s • v)`. -/
theorem not_isConjugateOn_of_lt_firstConjugateTime {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : 0 < t) (hlt : ENNReal.ofReal t < firstConjugateTime I M p v) :
    ¬ IsConjugateOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 t) 0 t := by
  intro hconj
  exact hlt.not_ge (iInf₂_le t ⟨ht, hconj⟩)

section BoundarylessConjugate

variable [I.Boundaryless]

/-- Along the constant radial geodesic in the zero direction, no positive time is conjugate to
`0`. -/
@[simp]
theorem firstConjugateTime_zero (p : M) : firstConjugateTime I M p 0 = ⊤ := by
  rw [firstConjugateTime_def, iInf₂_eq_top]
  intro t ⟨ht, hconj⟩
  have hsub : Icc 0 t ⊆ geodesicInterval I M p 0 :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (by simp))
  have hγ : IsGeodesicCurveOn I
      (fun s ↦ riemannianExp I M p (s • (0 : TangentSpace I p))) (Icc 0 t) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := 0)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p 0 s)).mono (uniqueDiffOn_Icc ht) hsub
  exact False.elim <| (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc
    hsub (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.ne').mp hconj
    (by rw [smul_zero, mfderiv_riemannianExp_zero]; exact LinearEquiv.injective _)

/-- For `0 < r` before `firstConjugateTime I M p v` with `r • v ∈ expDomain I M p`, the
differential `d(exp_p)_(r • v)` is injective. -/
theorem injective_mfderiv_riemannianExp_of_lt_firstConjugateTime {p : M} {v : TangentSpace I p}
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)) := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr) hsub
  have hnot := not_isConjugateOn_of_lt_firstConjugateTime hr hlt
  rwa [isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc hsub
    (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.ne', not_not] at hnot

/-- When `d(exp_p)_w` is injective at `w ∈ expDomain I M p`, `exp_p` is a local diffeomorphism
at `w`. -/
theorem isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv {p : M} {w : TangentSpace I p}
    (hw : w ∈ expDomain I M p)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) w := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  let _ : FiniteDimensional ℝ (TangentSpace I (riemannianExp I M p w)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let e := (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap
    |>.linearEquivOfInjective hinj (by simp [TauCeti.finrank_tangentSpace])
  exact isLocalDiffeomorphAt_of_mfderiv_eq (contMDiffOn_riemannianExp p) (isOpen_expDomain p) hw
    BoundarylessManifold.isInteriorPoint (by simp) (e := e.toContinuousLinearEquiv)
    (by ext; simp [e])

/-- If `0 < r`, `r • v ∈ expDomain I M p`, and `d(exp_p)_(r • v)` is injective while
`ENNReal.ofReal r ≤ firstConjugateTime I M p v`, then in fact
`ENNReal.ofReal r < firstConjugateTime I M p v`. -/
theorem lt_firstConjugateTime_of_le_of_injective_mfderiv {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hle : ENNReal.ofReal r ≤ firstConjugateTime I M p v)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v))) :
    ENNReal.ofReal r < firstConjugateTime I M p v := by
  have hloc := isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv hdom hinj
  have hnhds : {w : TangentSpace I p |
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) w} ∩
      expDomain I M p ∈ 𝓝 (r • v) :=
    Filter.inter_mem hloc.eventually ((isOpen_expDomain p).mem_nhds hdom)
  have ht_nhds : {t : ℝ | t • v ∈ {w |
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) w} ∩
      expDomain I M p} ∈ 𝓝 r :=
    ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds hnhds)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  set r' : ℝ := r + δ / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrr')).mpr hrr') ?_
  refine le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  have htr' : t < r' := (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrr')).mp hlt
  have htr : r ≤ t := by
    by_contra ht_lt_r
    push Not at ht_lt_r
    exact not_isConjugateOn_of_lt_firstConjugateTime ht_pos
      (((ENNReal.ofReal_lt_ofReal_iff hr).mpr ht_lt_r).trans_le hle) hconj
  have ht_ball : t ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htr)]
    dsimp [r'] at htr'
    linarith
  have ht_mem := hδ_sub ht_ball
  have hsub : Icc 0 t ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr ht_mem.2)
  have hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 t) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc ht_pos) hsub
  have hinj_t : Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)) :=
    (ht_mem.1.isInvertible_mfderiv (by simp)).injective
  exact (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc hsub
    (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.ne').mp hconj hinj_t

/-- In dimension `1`, no positive time along a nonvanishing radial geodesic is conjugate to `0`. -/
theorem firstConjugateTime_eq_top_of_finrank_eq_one (hdim : Module.finrank ℝ E = 1) (p : M)
    {v : TangentSpace I p} (hv : v ≠ 0) : firstConjugateTime I M p v = ⊤ := by
  rw [firstConjugateTime_def, iInf₂_eq_top]
  intro t ⟨ht, hconj⟩
  rcases isConjugateOn_iff.mp hconj with ⟨_, _, _, V, hV, _, _, _, _, _⟩
  have hγ := hV.isGeodesicCurveOn
  have h0 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.le
  have ht_mem : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  have hvel : curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 t) 0 = v := by
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc ht 0 h0)
      ((contMDiffAt_riemannianExp_smul_zero p v).mdifferentiableAt (by simp)
        |>.mdifferentiableWithinAt),
      curveVelocityWithin_univ]
    exact curveVelocity_riemannianExp_smul_zero p v
  have hpos := (conjugateMultiplicity_pos_iff hγ isPreconnected_Icc h0 ht_mem ht.ne).mpr hconj
  have hle := conjugateMultiplicity_le hγ isPreconnected_Icc h0 ht_mem ht.ne (by rwa [hvel])
  rw [hdim, Nat.sub_self] at hle
  omega

end BoundarylessConjugate

variable (I M) in
/-- The conjugate radius of `M`, i.e., the infimum of `firstConjugateTime I M p v` over all base
points `p` and unit tangent vectors `v`. -/
def conjugateRadius : ℝ≥0∞ :=
  ⨅ (p : M) (v : Metric.sphere (0 : TangentSpace I p) 1), firstConjugateTime I M p v.val

/-- Definitional formula for `conjugateRadius`. -/
theorem conjugateRadius_def :
    conjugateRadius I M =
      ⨅ (p : M) (v : Metric.sphere (0 : TangentSpace I p) 1), firstConjugateTime I M p v.val :=
  rfl

/-- The conjugate radius of an empty manifold is `⊤`. -/
@[simp]
theorem conjugateRadius_of_isEmpty [IsEmpty M] : conjugateRadius I M = ⊤ := by
  simp [conjugateRadius_def]

/-- The conjugate radius is at most `firstConjugateTime` in every unit direction. -/
theorem conjugateRadius_le_firstConjugateTime (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    conjugateRadius I M ≤ firstConjugateTime I M p v :=
  iInf_le_of_le p (iInf_le (fun w : Metric.sphere (0 : TangentSpace I p) 1 ↦
    firstConjugateTime I M p w.val) ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩)

/-- Every `1`-dimensional boundaryless smooth Riemannian manifold has infinite conjugate radius. -/
theorem conjugateRadius_eq_top_of_finrank_eq_one [I.Boundaryless]
    (hdim : Module.finrank ℝ E = 1) : conjugateRadius I M = ⊤ := by
  rw [conjugateRadius_def, iInf₂_eq_top]
  exact fun p v ↦ firstConjugateTime_eq_top_of_finrank_eq_one hdim p (fun h ↦ by
    simpa [h] using mem_sphere_zero_iff_norm.mp v.property)

end ConjugateAndInjectivity

section CompleteConjugateAndInjectivity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section CompleteBoundaryless

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- On a complete boundaryless smooth Riemannian manifold, the cut time along a unit-speed
geodesic never exceeds the first conjugate time. -/
theorem cutTime_le_firstConjugateTime (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    cutTime I M p v ≤ firstConjugateTime I M p v := by
  refine le_iInf₂ fun t ⟨ht, hconj⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨t', htt', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime ht.le hlt
  have hinj := injective_mfderiv_riemannianExp_of_lt_minimizing hv ht htt' hmin
  have hgeo_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I) p,
      preimage_univ]
  have hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 t) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc ht) (hgeo_univ ▸ subset_univ _)
  exact (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc
    (hgeo_univ ▸ subset_univ _) (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.ne').mp
    hconj hinj

/-- On a complete boundaryless smooth Riemannian manifold, `ENNReal.ofReal r ≤ conjugateRadius I M`
if and only if `d(exp_p)_w` is injective on `Metric.ball 0 r` for every `p : M`. -/
theorem ofReal_le_conjugateRadius_iff_injective_mfderiv (r : ℝ) :
    ENNReal.ofReal r ≤ conjugateRadius I M ↔
      ∀ (p : M) (w : TangentSpace I p), ‖w‖ < r →
        Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w) := by
  constructor
  · intro hle p w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [mfderiv_riemannianExp_zero]
      exact LinearEquiv.injective _
    · have ht_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let v : TangentSpace I p := ‖w‖⁻¹ • w
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
      have hw_eq : ‖w‖ • v = w := by simp [v, smul_smul, mul_inv_cancel₀ ht_pos.ne']
      have hlt : ENNReal.ofReal ‖w‖ < firstConjugateTime I M p v :=
        ((ENNReal.ofReal_lt_ofReal_iff (ht_pos.trans hw)).mpr hw).trans_le
          (hle.trans (conjugateRadius_le_firstConjugateTime p hv))
      rw [← hw_eq]
      exact injective_mfderiv_riemannianExp_of_lt_firstConjugateTime ht_pos
        (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _) hlt
  · intro hinj
    refine le_iInf₂ fun p v ↦ le_iInf₂ fun t ⟨ht, hconj⟩ ↦ ?_
    have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hgeo_univ : geodesicInterval I M p v.val = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I) p,
        preimage_univ]
    have hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • v.val)) (Icc 0 t) :=
      ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v :=
          v.val)).isGeodesicCurveOn.congr
        (fun s _ ↦ riemannianExp_smul p v.val s)).mono (uniqueDiffOn_Icc ht)
        (hgeo_univ ▸ subset_univ _)
    have hnot_inj := (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc
      (hgeo_univ ▸ subset_univ _) (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
      ht.ne').mp hconj
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra htr
    push Not at htr
    have hnorm : ‖t • v.val‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one]; exact htr
    exact hnot_inj (hinj p (t • v.val) hnorm)

end CompleteBoundaryless

variable (I M) in
/-- The injectivity radius of `M` at `p`, i.e., the infimum of `cutTime I M p v` over unit
tangent vectors `v ∈ S_p M`. -/
def injectivityRadiusAt (p : M) : ℝ≥0∞ :=
  ⨅ v : Metric.sphere (0 : TangentSpace I p) 1, cutTime I M p v.val

/-- Definitional formula for `injectivityRadiusAt`. -/
theorem injectivityRadiusAt_def (p : M) :
    injectivityRadiusAt I M p =
      ⨅ v : Metric.sphere (0 : TangentSpace I p) 1, cutTime I M p v.val :=
  rfl

/-- The injectivity radius at `p` is at most the cut time in any unit direction. -/
theorem injectivityRadiusAt_le_cutTime (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    injectivityRadiusAt I M p ≤ cutTime I M p v :=
  iInf_le _ (⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ : Metric.sphere (0 : TangentSpace I p) 1)

variable (I M) in
/-- The global injectivity radius of `M`, i.e., the infimum of `injectivityRadiusAt I M p` over
all `p : M`. -/
def injectivityRadius : ℝ≥0∞ :=
  ⨅ p : M, injectivityRadiusAt I M p

/-- Definitional formula for `injectivityRadius`. -/
theorem injectivityRadius_def :
    injectivityRadius I M = ⨅ p : M, injectivityRadiusAt I M p :=
  rfl

/-- The global injectivity radius of an empty manifold is `⊤`. -/
@[simp]
theorem injectivityRadius_of_isEmpty [IsEmpty M] : injectivityRadius I M = ⊤ := by
  simp [injectivityRadius_def]

/-- The global injectivity radius is at most `injectivityRadiusAt I M p`. -/
theorem injectivityRadius_le_injectivityRadiusAt (p : M) :
    injectivityRadius I M ≤ injectivityRadiusAt I M p :=
  iInf_le _ p

/-- The global injectivity radius is at most `cutTime I M p v` for any unit tangent vector `v`. -/
theorem injectivityRadius_le_cutTime (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    injectivityRadius I M ≤ cutTime I M p v :=
  (injectivityRadius_le_injectivityRadiusAt p).trans (injectivityRadiusAt_le_cutTime p hv)

section CompleteBoundarylessInjectivity

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- The injectivity radius at `p` never exceeds `firstConjugateTime I M p v` for unit `v`. -/
theorem injectivityRadiusAt_le_firstConjugateTime (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    injectivityRadiusAt I M p ≤ firstConjugateTime I M p v :=
  (injectivityRadiusAt_le_cutTime p hv).trans (cutTime_le_firstConjugateTime p hv)

/-- The global injectivity radius never exceeds the conjugate radius. -/
theorem injectivityRadius_le_conjugateRadius :
    injectivityRadius I M ≤ conjugateRadius I M :=
  le_iInf₂ fun p v ↦
    (injectivityRadius_le_injectivityRadiusAt p).trans
      (injectivityRadiusAt_le_firstConjugateTime p (mem_sphere_zero_iff_norm.mp v.property))

/-- Any tangent ball `Metric.ball 0 r` with `0 < r < injectivityRadiusAt I M p` is a normal domain
at `p`. -/
theorem isNormalDomain_ball_of_lt_injectivityRadiusAt {p : M} {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p) :
    IsNormalDomain I M p (Metric.ball 0 r) := by
  have hsub_cut : Metric.ball 0 r ⊆ cutDomain I M p := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact zero_mem_cutDomain p
    · right
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hw)).trans
        (hlt.trans_le (injectivityRadiusAt_le_cutTime p hu))
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball 0 r).starConvex (Metric.mem_ball_self hr), hexp_univ.symm ▸ subset_univ _,
    (injOn_riemannianExp_cutDomain p).mono hsub_cut, fun ⟨w, hw⟩ ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · exact isLocalDiffeomorphAt_riemannianExp_zero p
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let v : TangentSpace I p := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hlt_cut : ENNReal.ofReal ‖w‖ < cutTime I M p v :=
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hw)).trans
        (hlt.trans_le (injectivityRadiusAt_le_cutTime p hv))
    obtain ⟨t', hwt', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime hw_pos.le hlt_cut
    have hinj := injective_mfderiv_riemannianExp_of_lt_minimizing hv hw_pos hwt' hmin
    rw [show ‖w‖ • v = w by simp [v, smul_smul, mul_inv_cancel₀ hw_pos.ne']] at hinj
    exact isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
      (hexp_univ ▸ mem_univ _) hinj

omit [CompleteSpace M] in
/-- On a compact boundaryless smooth Riemannian manifold, the injectivity radius is strictly
positive. -/
theorem injectivityRadius_pos_of_compactSpace [CompactSpace M] :
    0 < injectivityRadius I M := by
  obtain ⟨r, hr, U, -, hU_univ, hnorm⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) (le_iInf fun p ↦ le_iInf fun v ↦ ?_)
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hU := hnorm p (hU_univ (mem_univ p))
  refine le_of_forall_lt fun c hc ↦ ?_
  have hne : c ≠ ⊤ := ne_top_of_lt hc
  have hct : c.toReal < r := by
    simpa [ENNReal.ofReal_toReal hne] using
      (ENNReal.ofReal_lt_ofReal_iff hr).mp (by rwa [ENNReal.ofReal_toReal hne])
  set t : ℝ := c.toReal / 2 + r / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [ENNReal.toReal_nonneg (a := c)]
  have htr : t < r := by dsimp [t]; linarith
  have hct' : c < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by dsimp [t]; linarith)
  have hmem : t • v.val ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, hv, mul_one]
    exact htr
  have hedist := hU.edist_riemannianExp_eq_of_mem_ball Subset.rfl hmem
  have hdist : dist p (riemannianExp I M p (t • v.val)) = t := by
    rw [dist_edist, hedist, toReal_eNorm, norm_smul, Real.norm_of_nonneg ht_pos.le, hv, mul_one]
  exact hct'.trans_le (le_cutTime_of_dist_eq ht_pos.le hdist)

end CompleteBoundarylessInjectivity

end CompleteConjugateAndInjectivity

/-! ### 2. The Riemannian Index Lemma -/

section IndexLemma

open scoped Matrix.Norms.Operator

private def matTransposeCLM {ι : Type*} [Fintype ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
     map_smul' := fun c M ↦ Matrix.transpose_smul c M } :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap

private theorem matrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    M = ∑ i : ι, ∑ j : ι, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.single, Matrix.sum_apply, ite_and]

private theorem hasDerivWithinAt_matrix {ι : Type*} [Finite ι]
    {A B : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (B t i j) s t) :
    HasDerivWithinAt A (B t) s t := by
  classical
  let _ := Fintype.ofFinite ι
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem hasDerivAt_matrix {ι : Type*} [Finite ι]
    {A B : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun r ↦ A r i j) (B t i j) t) : HasDerivAt A (B t) t := by
  classical
  let _ := Fintype.ofFinite ι
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem continuousOn_matrix {ι : Type*} [Finite ι]
    {A : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun r ↦ A r i j) s) : ContinuousOn A s :=
  let _ := Fintype.ofFinite ι
  (LinearMap.continuous_of_finiteDimensional (f := ({
    toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (ι → ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ))).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j)

private theorem matrix_inv_eq_ringInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : M⁻¹ = Ring.inverse M := by
  by_cases h : IsUnit M.det
  · obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr h
    rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv (by exact_mod_cast u.mul_inv)
  · rw [Ring.inverse_non_unit _ (mt (Matrix.isUnit_iff_isUnit_det M).mp h)]
    exact Matrix.nonsing_inv_apply_not_isUnit M h

private theorem continuousOn_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {s : Set ℝ} (hAc : ContinuousOn A s)
    (hdet : ∀ t ∈ s, (A t).det ≠ 0) :
    ContinuousOn (fun t ↦ (A t)⁻¹) s := fun t ht ↦ by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr (hdet t ht))
  have hinv_cont : ContinuousAt (Inv.inv : Matrix ι ι ℝ → _) (A t) := by
    simp_rw [show (Inv.inv : Matrix ι ι ℝ → _) = Ring.inverse from funext matrix_inv_eq_ringInverse]
    exact hu ▸ NormedRing.inverse_continuousAt u
  exact hinv_cont.comp_continuousWithinAt (hAc t ht)

private def matEntryCLM {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem continuousOn_mulVec {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {M : α → Matrix ι ι ℝ} {v : α → (ι → ℝ)} {s : Set α}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ M t *ᵥ v t) s := by
  classical
  exact continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((matEntryCLM i j).continuous.comp_continuousOn hM).mul ((continuousOn_pi.mp hv) j)

private theorem continuousOn_dotProduct {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {u v : α → (ι → ℝ)} {s : Set α} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ dotProduct (u t) (v t)) s :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuousOn_pi.mp hu) i).mul ((continuousOn_pi.mp hv) i)

/-- Pure matrix-ODE Picard/Wronskian identity for the index lemma. -/
private theorem matrix_wronskian_index_le_and_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) {A B R : ℝ → Matrix ι ι ℝ} {x x' : ℝ → (ι → ℝ)}
    (hA0 : A 0 = 0) (hB0 : B 0 = 1)
    (hAd : ∀ t ∈ Icc 0 r, HasDerivWithinAt A (B t) (Icc 0 r) t)
    (hBd : ∀ t ∈ Ioo 0 r, HasDerivAt B (-(R t * A t)) t)
    (hBc : ContinuousOn B (Icc 0 r)) (hRc : ContinuousOn R (Icc 0 r))
    (hW : ∀ t ∈ Icc 0 r, (A t)ᵀ * B t = (B t)ᵀ * A t)
    (hdet : ∀ t ∈ Ioc 0 r, (A t).det ≠ 0) (hx0 : x 0 = 0)
    (hxd : ∀ t ∈ Icc 0 r, HasDerivWithinAt x (x' t) (Icc 0 r) t)
    (hx'c : ContinuousOn x' (Icc 0 r)) :
    dotProduct (B r *ᵥ ((A r)⁻¹ *ᵥ x r)) (x r) ≤
      ∫ t in (0 : ℝ)..r, (dotProduct (x' t) (x' t) - dotProduct (R t *ᵥ x t) (x t)) ∧
    (dotProduct (B r *ᵥ ((A r)⁻¹ *ᵥ x r)) (x r) =
      ∫ t in (0 : ℝ)..r, (dotProduct (x' t) (x' t) - dotProduct (R t *ᵥ x t) (x t)) ↔
      ∀ t ∈ Icc 0 r, x t = A t *ᵥ ((A r)⁻¹ *ᵥ x r)) := by
  have hAc : ContinuousOn A (Icc 0 r) := fun t ht ↦ (hAd t ht).continuousWithinAt
  have hxc : ContinuousOn x (Icc 0 r) := fun t ht ↦ (hxd t ht).continuousWithinAt
  let c : ℝ → (ι → ℝ) := fun t ↦ (A t)⁻¹ *ᵥ x t
  let c' : ℝ → (ι → ℝ) := fun t ↦ (A t)⁻¹ *ᵥ (x' t - B t *ᵥ c t)
  have hc_mul : ∀ t ∈ Ioc 0 r, A t *ᵥ c t = x t := fun t ht ↦ by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht)),
      Matrix.one_mulVec]
  have hc'_mul : ∀ t ∈ Ioc 0 r, A t *ᵥ c' t = x' t - B t *ᵥ c t := fun t ht ↦ by
    dsimp only [c']
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht)),
      Matrix.one_mulVec]
  have hAinv_d : ∀ t ∈ Ioo 0 r,
      HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * B t * (A t)⁻¹) t := fun t ht ↦ by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (A t)).mpr
      (isUnit_iff_ne_zero.mpr (hdet t (Ioo_subset_Ioc_self ht)))
    have hAt := (hAd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simp_rw [matrix_inv_eq_ringInverse]
    refine ((hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt t hAt).congr_deriv ?_
    change -((↑u⁻¹ : Matrix ι ι ℝ) * B t * (↑u⁻¹ : Matrix ι ι ℝ)) =
      -(Ring.inverse (A t)) * B t * Ring.inverse (A t)
    rw [← hu, Ring.inverse_unit, neg_mul, neg_mul]
  have hcd : ∀ t ∈ Ioo 0 r, HasDerivAt c (c' t) t := fun t ht ↦ by
    have hxt := (hxd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    simp only [c, Matrix.mulVec, dotProduct]
    refine (HasDerivAt.fun_sum fun j _ ↦
      ((matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hAinv_d t ht)).mul
        ((hasDerivAt_pi.mp hxt) j)).congr_deriv ?_
    change (∑ j, ((-(A t)⁻¹ * B t * (A t)⁻¹) i j * x t j + (A t)⁻¹ i j * x' t j)) =
      ((A t)⁻¹ *ᵥ (x' t - B t *ᵥ c t)) i
    have h1 : (∑ j, (-(A t)⁻¹ * B t * (A t)⁻¹) i j * x t j) = -((A t)⁻¹ *ᵥ (B t *ᵥ c t)) i :=
      congrFun (show (-(A t)⁻¹ * B t * (A t)⁻¹) *ᵥ x t = -((A t)⁻¹ *ᵥ (B t *ᵥ c t)) by
        dsimp only [c]; rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]) i
    rw [Finset.sum_add_distrib, h1, Matrix.mulVec_sub]
    change -((A t)⁻¹ *ᵥ (B t *ᵥ c t)) i + ((A t)⁻¹ *ᵥ x' t) i =
      ((A t)⁻¹ *ᵥ x' t) i - ((A t)⁻¹ *ᵥ (B t *ᵥ c t)) i; ring
  have hc_cont : ∀ ε ∈ Ioo 0 r, ContinuousOn c (Icc ε r) := fun ε hε ↦
    continuousOn_mulVec
      (continuousOn_matrix_inv (hAc.mono (Icc_subset_Icc hε.1.le le_rfl))
        fun t ht ↦ hdet t ⟨hε.1.trans_le ht.1, ht.2⟩)
      (hxc.mono (Icc_subset_Icc hε.1.le le_rfl))
  have hAc'_cont : ∀ ε ∈ Ioo 0 r, ContinuousOn (fun t ↦ A t *ᵥ c' t) (Icc ε r) := fun ε hε ↦
    ((hx'c.mono (Icc_subset_Icc hε.1.le le_rfl)).sub
      (continuousOn_mulVec (hBc.mono (Icc_subset_Icc hε.1.le le_rfl)) (hc_cont ε hε))).congr
      fun t ht ↦ hc'_mul t ⟨hε.1.trans_le ht.1, ht.2⟩
  let f : ℝ → ℝ := fun t ↦ dotProduct (B t *ᵥ c t) (x t)
  let qX : ℝ → ℝ := fun t ↦ dotProduct (x' t) (x' t) - dotProduct (R t *ᵥ x t) (x t)
  let qAc' : ℝ → ℝ := fun t ↦ dotProduct (A t *ᵥ c' t) (A t *ᵥ c' t)
  have hf_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt f (qX t - qAc' t) t := fun t ht ↦ by
    have hxt := (hxd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hBc_d : HasDerivAt (fun s ↦ B s *ᵥ c s) ((-(R t * A t)) *ᵥ c t + B t *ᵥ c' t) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine (HasDerivAt.fun_sum fun j _ ↦
        ((matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hBd t ht)).mul
          ((hasDerivAt_pi.mp (hcd t ht)) j)).congr_deriv ?_
      change (∑ j, ((-(R t * A t)) i j * c t j + B t i j * c' t j)) =
        ((-(R t * A t)) *ᵥ c t + B t *ᵥ c' t) i
      simp only [Finset.sum_add_distrib, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hf_d : HasDerivAt f
        (dotProduct ((-(R t * A t)) *ᵥ c t + B t *ᵥ c' t) (x t) +
          dotProduct (B t *ᵥ c t) (x' t)) t :=
      (HasDerivAt.fun_sum fun i _ ↦
        ((hasDerivAt_pi.mp hBc_d) i).mul ((hasDerivAt_pi.mp hxt) i)).congr_deriv (by
          simp [dotProduct, Finset.sum_add_distrib])
    refine hf_d.congr_deriv ?_
    have hAc_t : A t *ᵥ c t = x t := hc_mul t (Ioo_subset_Ioc_self ht)
    have hAc'_t : A t *ᵥ c' t = x' t - B t *ᵥ c t := hc'_mul t (Ioo_subset_Ioc_self ht)
    have hW_dot : dotProduct (B t *ᵥ c' t) (x t) = dotProduct (B t *ᵥ c t) (A t *ᵥ c' t) := by
      rw [← hAc_t]
      calc dotProduct (B t *ᵥ c' t) (A t *ᵥ c t)
          = dotProduct (((A t)ᵀ * B t) *ᵥ c' t) (c t) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
        _ = dotProduct (((B t)ᵀ * A t) *ᵥ c' t) (c t) := by rw [hW t (Ioo_subset_Icc_self ht)]
        _ = dotProduct (B t *ᵥ c t) (A t *ᵥ c' t) := by
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
              dotProduct_comm]
    have hRAc : (-(R t * A t)) *ᵥ c t = -(R t *ᵥ x t) := by
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hAc_t]
    have hx'_eq : x' t = B t *ᵥ c t + A t *ᵥ c' t := by rw [hAc'_t]; abel
    have hquad : dotProduct (x' t) (x' t) = dotProduct (B t *ᵥ c t) (B t *ᵥ c t) +
        2 * dotProduct (B t *ᵥ c t) (A t *ᵥ c' t) + dotProduct (A t *ᵥ c' t) (A t *ᵥ c' t) := by
      conv_lhs => rw [hx'_eq]
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (A t *ᵥ c' t)]; ring
    have hcross : dotProduct (B t *ᵥ c t) (x' t) =
        dotProduct (B t *ᵥ c t) (B t *ᵥ c t) + dotProduct (B t *ᵥ c t) (A t *ᵥ c' t) := by
      conv_lhs => rw [hx'_eq]; rw [dotProduct_add]
    dsimp only [qX, qAc']; rw [hRAc, add_dotProduct, neg_dotProduct, hW_dot, hquad, hcross]; ring
  have hf_cont : ∀ ε ∈ Ioo 0 r, ContinuousOn f (Icc ε r) := fun ε hε ↦
    continuousOn_dotProduct
      (continuousOn_mulVec (hBc.mono (Icc_subset_Icc hε.1.le le_rfl)) (hc_cont ε hε))
      (hxc.mono (Icc_subset_Icc hε.1.le le_rfl))
  have hf_lim0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hA_tend : Tendsto (fun t : ℝ ↦ t⁻¹ • A t) (𝓝[>] 0) (𝓝 1) := by
      have hpi : Tendsto (fun t : ℝ ↦ (t⁻¹ • A t : ι → ι → ℝ)) (𝓝[>] 0) (𝓝 (B 0 : ι → ι → ℝ)) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
          have hij : HasDerivWithinAt (fun t ↦ A t i j) (B 0 i j) (Icc 0 r) 0 :=
            (matEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt 0 (hAd 0 (left_mem_Icc.mpr hr.le))
          rw [hasDerivWithinAt_iff_tendsto_slope] at hij
          refine (hij.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hr)
            fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))).congr'
            (Filter.mem_of_superset self_mem_nhdsWithin fun t _ ↦ by
              simp [slope, vsub_eq_sub, hA0, smul_eq_mul])
      rw [hB0] at hpi
      exact (LinearMap.continuous_of_finiteDimensional (f := ({
        toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
          (ι → ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ))).tendsto _ |>.comp hpi
    have hx_tend : Tendsto (fun t : ℝ ↦ t⁻¹ • x t) (𝓝[>] 0) (𝓝 (x' 0)) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        have hi := (hasDerivWithinAt_pi.mp (hxd 0 (left_mem_Icc.mpr hr.le))) i
        rw [hasDerivWithinAt_iff_tendsto_slope] at hi
        refine (hi.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hr)
          fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))).congr'
          (Filter.mem_of_superset self_mem_nhdsWithin fun t _ ↦ by
            simp [slope, vsub_eq_sub, hx0, smul_eq_mul])
    have hAinv_tend : Tendsto (fun t : ℝ ↦ (t⁻¹ • A t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hinv1 : ContinuousAt (Inv.inv : Matrix ι ι ℝ → _) (1 : Matrix ι ι ℝ) := by
        simp_rw [show (Inv.inv : Matrix ι ι ℝ → _) = Ring.inverse from
          funext matrix_inv_eq_ringInverse]
        exact NormedRing.inverse_continuousAt (1 : (Matrix ι ι ℝ)ˣ)
      simpa only [Function.comp_def, inv_one] using hinv1.tendsto.comp hA_tend
    have hc_tend : Tendsto c (𝓝[>] 0) (𝓝 (x' 0)) := by
      have hmul : Tendsto (fun t : ℝ ↦ (t⁻¹ • A t)⁻¹ *ᵥ (t⁻¹ • x t)) (𝓝[>] 0)
          (𝓝 ((1 : Matrix ι ι ℝ) *ᵥ x' 0)) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_finsetSum Finset.univ fun j _ ↦
          ((matEntryCLM i j).continuous.tendsto _ |>.comp hAinv_tend).mul
            ((tendsto_pi_nhds.mp hx_tend) j)
      rw [Matrix.one_mulVec] at hmul
      refine hmul.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun t ht ↦ ?_)
      have h1 : (t⁻¹ • A t)⁻¹ = t • (A t)⁻¹ := Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t (Ioo_subset_Ioc_self ht)))])
      change (t⁻¹ • A t)⁻¹ *ᵥ (t⁻¹ • x t) = (A t)⁻¹ *ᵥ x t
      rw [h1, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]
    have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 (B 0)) :=
      (hBc 0 (left_mem_Icc.mpr hr.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Icc_self))
    have hx_tend0 : Tendsto x (𝓝[>] 0) (𝓝 0) :=
      hx0 ▸ (hxc 0 (left_mem_Icc.mpr hr.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Icc_self))
    have hf_lim : Tendsto f (𝓝[>] 0) (𝓝 (dotProduct (B 0 *ᵥ x' 0) 0)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        (tendsto_finsetSum Finset.univ fun j _ ↦
          ((matEntryCLM i j).continuous.tendsto _ |>.comp hB_tend).mul
            ((tendsto_pi_nhds.mp hc_tend) j)).mul ((tendsto_pi_nhds.mp hx_tend0) i)
    simpa [dotProduct_zero] using hf_lim
  have hqX_cont : ContinuousOn qX (Icc 0 r) :=
    (continuousOn_dotProduct hx'c hx'c).sub
      (continuousOn_dotProduct (continuousOn_mulVec hRc hxc) hxc)
  have hqAc'_cont : ∀ ε ∈ Ioo 0 r, ContinuousOn qAc' (Icc ε r) := fun ε hε ↦
    continuousOn_dotProduct (hAc'_cont ε hε) (hAc'_cont ε hε)
  have hqAc'_nn : ∀ t, 0 ≤ qAc' t := fun t ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hI_eps : ∀ ε ∈ Ioo 0 r, f r - f ε = (∫ t in ε..r, qX t) - ∫ t in ε..r, qAc' t :=
    fun ε hε ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le (hf_cont ε hε)
        (fun t ht ↦ hf_deriv t ⟨hε.1.trans ht.1, ht.2⟩)
        (((hqX_cont.mono (Icc_subset_Icc hε.1.le le_rfl)).sub
          (hqAc'_cont ε hε)).intervalIntegrable_of_Icc hε.2.le)
      rw [intervalIntegral.integral_sub
        ((hqX_cont.mono (Icc_subset_Icc hε.1.le le_rfl)).intervalIntegrable_of_Icc hε.2.le)
        ((hqAc'_cont ε hε).intervalIntegrable_of_Icc hε.2.le)] at hftc
      exact hftc.symm
  have hIX_tend : Tendsto (fun ε ↦ ∫ t in ε..r, qX t) (𝓝[>] 0) (𝓝 (∫ t in 0..r, qX t)) := by
    have hcont : ContinuousOn (fun ε ↦ ∫ t in ε..r, qX t) (Icc 0 r) :=
      (continuousOn_const.sub (uIcc_of_le hr.le ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hr.le ▸ hqX_cont.integrableOn_Icc))).congr fun ε hε ↦ by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hqX_cont.mono (Icc_subset_Icc le_rfl hε.2)).intervalIntegrable_of_Icc hε.1)
          ((hqX_cont.mono (Icc_subset_Icc hε.1 le_rfl)).intervalIntegrable_of_Icc hε.2)
        change (∫ t in ε..r, qX t) = (∫ t in (0 : ℝ)..r, qX t) - ∫ t in (0 : ℝ)..ε, qX t
        linarith
    exact (hcont 0 (left_mem_Icc.mpr hr.le)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Icc_self))
  have hlim_le : Tendsto (fun ε ↦ f r - f ε) (𝓝[>] 0) (𝓝 (f r)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hf_lim0
  refine ⟨le_of_tendsto_of_tendsto hlim_le hIX_tend (Filter.mem_of_superset (Ioo_mem_nhdsGT hr)
    fun ε hε ↦ by
      change f r - f ε ≤ ∫ t in ε..r, qX t; rw [hI_eps ε hε]
      have hnn : 0 ≤ ∫ t in ε..r, qAc' t :=
        intervalIntegral.integral_nonneg hε.2.le fun t _ ↦ hqAc'_nn t
      linarith),
    ⟨fun heq ↦ ?_, fun hx_eq ↦ ?_⟩⟩
  · have hqAc_lim0 : Tendsto (fun ε ↦ ∫ t in ε..r, qAc' t) (𝓝[>] 0) (𝓝 0) := by
      have hsub : Tendsto (fun ε ↦ (∫ t in ε..r, qX t) - (f r - f ε)) (𝓝[>] 0)
          (𝓝 ((∫ t in 0..r, qX t) - (f r - 0))) :=
        hIX_tend.sub ((tendsto_const_nhds (x := f r)).sub hf_lim0)
      rw [show (∫ t in (0 : ℝ)..r, qX t) - (f r - 0) = 0 by rw [sub_zero, ← heq, sub_self]] at hsub
      exact hsub.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun ε hε ↦ by
        change (∫ t in ε..r, qX t) - (f r - f ε) = ∫ t in ε..r, qAc' t; rw [hI_eps ε hε]; ring)
    have hc'_zero : ∀ ε ∈ Ioo 0 r, ∀ t ∈ Icc ε r, c' t = 0 := fun ε hε ↦ by
      have h_le_lim : ∫ t in ε..r, qAc' t ≤ 0 :=
        ge_of_tendsto hqAc_lim0 (Filter.mem_of_superset (Ioo_mem_nhdsGT hε.1) fun δ hδ ↦ by
          change (∫ t in ε..r, qAc' t) ≤ ∫ t in δ..r, qAc' t
          have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (((hqAc'_cont δ ⟨hδ.1, hδ.2.trans hε.2⟩).mono
              (Icc_subset_Icc le_rfl hε.2.le)).intervalIntegrable_of_Icc hδ.2.le)
            ((hqAc'_cont ε hε).intervalIntegrable_of_Icc hε.2.le)
          have hnn : 0 ≤ ∫ t in δ..ε, qAc' t :=
            intervalIntegral.integral_nonneg hδ.2.le fun t _ ↦ hqAc'_nn t
          linarith)
      have hzero_on : EqOn qAc' 0 (Icc ε r) := Set.EqOn.of_subset_closure
        (Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self <|
          (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hε.2.le
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ hqAc'_nn s)
            ((hqAc'_cont ε hε).intervalIntegrable_of_Icc hε.2.le)).mp
            (le_antisymm h_le_lim (intervalIntegral.integral_nonneg hε.2.le fun t _ ↦ hqAc'_nn t)))
          isOpen_Ioo ((hqAc'_cont ε hε).mono Ioo_subset_Icc_self) continuousOn_const)
        (hqAc'_cont ε hε) continuousOn_const Ioo_subset_Icc_self (closure_Ioo hε.2.ne).symm.subset
      intro t ht
      have hAc'_0 : A t *ᵥ c' t = 0 := funext fun i ↦ mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp (hzero_on ht) i
          (Finset.mem_univ i)
      rw [← Matrix.one_mulVec (c' t), ← Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (hdet t ⟨hε.1.trans_le ht.1, ht.2⟩)), ← Matrix.mulVec_mulVec,
        hAc'_0, Matrix.mulVec_zero]
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hx0, hA0, Matrix.zero_mulVec]
    · have hc_eq : c t = c r := by
        rcases ht.2.eq_or_lt with rfl | ht_lt
        · rfl
        · have hε : t / 2 ∈ Ioo 0 r := ⟨half_pos ht_pos, by linarith⟩
          exact (constant_of_has_deriv_right_zero
            ((hc_cont (t / 2) hε).mono (Icc_subset_Icc (by linarith) le_rfl))
            (fun s hs ↦ by
              have hcd_s := hcd s ⟨ht_pos.trans_le hs.1, hs.2⟩
              rw [hc'_zero (t / 2) hε s ⟨by linarith [hs.1], hs.2.le⟩] at hcd_s
              exact hcd_s.hasDerivWithinAt)
            r (right_mem_Icc.mpr ht.2)).symm
      rw [← hc_mul t ⟨ht_pos, ht.2⟩, hc_eq]
  · have hqAc'_0 : ∀ t ∈ Ioo 0 r, qAc' t = 0 := fun t ht ↦ by
      have hcd_0 : HasDerivAt c 0 t := (hasDerivAt_const t (c r)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
          change c s = c r; dsimp only [c]
          rw [hx_eq s (Ioo_subset_Icc_self hs), Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet s (Ioo_subset_Ioc_self hs))),
            Matrix.one_mulVec])
      simp [qAc', (hcd t ht).unique hcd_0]
    refine tendsto_nhds_unique hlim_le (hIX_tend.congr' <|
      Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun ε hε ↦ by
        change (∫ t in ε..r, qX t) = f r - f ε; rw [hI_eps ε hε]
        have hzero : ∫ t in ε..r, qAc' t = 0 := by
          rw [intervalIntegral.integral_of_le hε.2.le, ← restrict_Ioo_eq_restrict_Ioc]
          exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hqAc'_0 t ⟨hε.1.trans ht.1, ht.2⟩
        rw [hzero, sub_zero])

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def tangentCastIso {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem tangentCastIso_apply {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tangentCastIso (I := I) hq u = u := by
  subst hq; rfl

omit [I.Boundaryless] in
/-- Two Jacobi fields along a geodesic `γ` on `[a, b]` (`a ≠ b`) without conjugate endpoints
that agree at both `a` and `b` coincide on `[a, b]`. -/
theorem eqOn_of_isJacobiFieldOn_eq_endpoints {γ : ℝ → M} {Y₁ Y₂ : ∀ t, TangentSpace I (γ t)}
    {a b : ℝ} (hab : a ≤ b) (hne : a ≠ b) (hnot : ¬ IsConjugateOn I γ (Icc a b) a b)
    (hY₁ : IsJacobiFieldOn I γ Y₁ (Icc a b)) (hY₂ : IsJacobiFieldOn I γ Y₂ (Icc a b))
    (ha : Y₁ a = Y₂ a) (hb : Y₁ b = Y₂ b) :
    EqOn Y₁ Y₂ (Icc a b) := by
  intro t ht
  by_contra hne_t
  have hdiff : IsJacobiFieldOn I γ (fun s ↦ Y₁ s - Y₂ s) (Icc a b) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using hY₁.add (hY₂.const_smul (-1))
  exact hnot (isConjugateOn_iff.mpr ⟨left_mem_Icc.mpr hab, right_mem_Icc.mpr hab, hne,
    fun s ↦ Y₁ s - Y₂ s, hdiff, sub_eq_zero.mpr ha, sub_eq_zero.mpr hb, t, ht,
    sub_ne_zero.mpr hne_t⟩)

/-- Before `firstConjugateTime I M p v`, for any `0 < r` with `r • v ∈ expDomain I M p` and any
target tangent vector `w : TangentSpace I (riemannianExp I M p (r • v))`, there is a unique
Jacobi field along `t ↦ exp_p(t • v)` on `[0, r]` satisfying `Y 0 = 0` and `Y r = w`. -/
theorem exists_isJacobiFieldOn_of_lt_firstConjugateTime {p : M} {v : TangentSpace I p}
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (w : TangentSpace I (riemannianExp I M p (r • v))) :
    ∃ Y : ∀ t, TangentSpace I (riemannianExp I M p (t • v)),
      IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) Y (Icc 0 r) ∧
      Y 0 = 0 ∧ Y r = w ∧
      ∀ Y' : ∀ t, TangentSpace I (riemannianExp I M p (t • v)),
        IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) Y' (Icc 0 r) →
        Y' 0 = 0 → Y' r = w → EqOn Y' Y (Icc 0 r) := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hinj := injective_mfderiv_riemannianExp_of_lt_firstConjugateTime hr hdom hlt
  let L : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)).toLinearMap).comp
      (r • LinearMap.id)
  have hL_inj : Function.Injective L := hinj.comp fun _ _ hu ↦
    smul_right_injective (TangentSpace I p) hr.ne' hu
  have hdim_eq : Module.finrank ℝ (TangentSpace I p) =
      Module.finrank ℝ (TangentSpace I (riemannianExp I M p (r • v))) := by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hL_inj w
  let Y : ∀ t, TangentSpace I (riemannianExp I M p (t • v)) := fun t ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) ((t : ℝ) • u)
  have hY : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) Y (Icc 0 r) :=
    (isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar p v u).mono
      (uniqueDiffOn_Icc hr) hsub
  have hY0 : Y 0 = 0 := by
    let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul T (0 : ℝ) (u : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  refine ⟨Y, hY, hY0, hu, fun Y' hY' hY'0 hY'r ↦
    eqOn_of_isJacobiFieldOn_eq_endpoints hr.le hr.ne
      (not_isConjugateOn_of_lt_firstConjugateTime hr hlt) hY' hY (hY'0.trans hY0.symm)
      (hY'r.trans hu.symm)⟩

private theorem geodesicIndexForm_frame_eq {ι : Type*} [Fintype ι] {γ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (b0 : OrthonormalBasis ι ℝ (TangentSpace I (γ a))) (V : ∀ t, TangentSpace I (γ t)) :
    geodesicIndexForm I γ V V a b =
      ∫ t in a..b,
        (dotProduct
            (fun i ↦ (frameCoord hγ hab.le b0
              (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b)) t).ofLp i)
            (fun i ↦ (frameCoord hγ hab.le b0
              (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b)) t).ofLp i) -
          dotProduct
            ((frameCurvMat hγ hab.le b0 t) *ᵥ
              (fun i ↦ (frameCoord hγ hab.le b0 V t).ofLp i))
            (fun i ↦ (frameCoord hγ hab.le b0 V t).ofLp i)) := by
  rw [geodesicIndexForm_def, uIcc_of_le hab.le]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab.le] at ht
  have h1 : inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) t)
      (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) t) =
      dotProduct
        (fun i ↦ (frameCoord hγ hab.le b0
          (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b)) t).ofLp i)
        (fun i ↦ (frameCoord hγ hab.le b0
          (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b)) t).ofLp i) := by
    rw [← inner_frameCoord hγ hab.le b0 _ _ ht, EuclideanSpace.inner_eq_star_dotProduct]; rfl
  have h2 : inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
        (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t)) (V t) =
      dotProduct
        ((frameCurvMat hγ hab.le b0 t) *ᵥ (fun i ↦ (frameCoord hγ hab.le b0 V t).ofLp i))
        (fun i ↦ (frameCoord hγ hab.le b0 V t).ofLp i) := by
    conv_lhs => rw [← sum_frameCoord hγ hab.le b0 V ht]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, inner_sum,
      sum_inner, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
      frameCurvMat_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hT := congrFun (congrFun (frameCurvMat_transpose hγ hab.le b0 (t := t)) i) j
    simp only [Matrix.transpose_apply, frameCurvMat_apply] at hT
    simp only [frameCoord_apply]; rw [hT]; ring
  rw [h1, h2]

omit [I.Boundaryless] [T2Space M] in
private theorem contMDiffOn_zero_alongCurveWithin_lc {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t) (alongCurveWithin (leviCivitaConnection I M) γ V s t)) s := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (0 + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact CovariantDerivative.contMDiffOn_alongCurveWithin (n := 0) (leviCivitaConnection I M) γ V
    (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)) hs hV

/-- **The Riemannian Index Lemma (inequality and equality rigidity).** Along a radial geodesic
`γ(t) = riemannianExp I M p (t • v)` on `[0, r]` strictly before the first conjugate time
(`0 < r`, `r • v ∈ expDomain I M p`, `ENNReal.ofReal r < firstConjugateTime I M p v`), if `X` is a
`C¹` vector field along `γ` on `[0, r]` with `X 0 = 0`, and `Y` is the unique Jacobi field along
`γ` on `[0, r]` with `Y 0 = 0` and `Y r = X r`, then
`geodesicIndexForm I γ Y Y 0 r ≤ geodesicIndexForm I γ X X 0 r`, with equality if and only if
`X` agrees with `Y` on `[0, r]`. -/
theorem geodesicIndexForm_jacobi_le_and_eq_iff {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    {X Y : ∀ t, TangentSpace I (riemannianExp I M p (t • v))}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (riemannianExp I M p (t • v)) (X t)) (Icc 0 r))
    (hX0 : X 0 = 0)
    (hY : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) Y (Icc 0 r))
    (hY0 : Y 0 = 0) (hYr : Y r = X r) :
    geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) Y Y 0 r ≤
      geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) X X 0 r ∧
    (geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) Y Y 0 r =
      geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) X X 0 r ↔
      EqOn X Y (Icc 0 r)) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) := hY.isGeodesicCurveOn
  have hγ0 : γ 0 = p := by simp [γ]
  let b0 := stdOrthonormalBasis ℝ (TangentSpace I (γ 0))
  let ι := Fin (Module.finrank ℝ (TangentSpace I (γ 0)))
  let e0 : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I p := tangentCastIso hγ0
  let w : ι → TangentSpace I p := fun j ↦ e0 (b0 j)
  let J : ι → ∀ t, TangentSpace I (γ t) := fun j t ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w j)
  have hJ_geo : ∀ j, IsJacobiFieldOn I γ (J j) (geodesicInterval I M p v) := fun j ↦
    isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar p v (w j)
  have hJ : ∀ j, IsJacobiFieldOn I γ (J j) (Icc 0 r) := fun j ↦
    (hJ_geo j).mono (uniqueDiffOn_Icc hr) hsub
  have hJ0 : ∀ j, J j 0 = 0 := fun j ↦ by
    let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul T (0 : ℝ) (w j : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  let A : ℝ → Matrix ι ι ℝ := fun t ↦
    Matrix.of fun i j ↦ (frameCoord hγ hr.le b0 (J j) t).ofLp i
  let B : ℝ → Matrix ι ι ℝ := fun t ↦
    Matrix.of fun i j ↦ (frameCoord hγ hr.le b0
      (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r)) t).ofLp i
  let R : ℝ → Matrix ι ι ℝ := fun t ↦ frameCurvMat hγ hr.le b0 t
  have hA0 : A 0 = 0 := by ext i j; simp [A, frameCoord_apply, hJ0 j]
  have hB0 : B 0 = 1 := by
    ext i j
    simp only [B, Matrix.of_apply, frameCoord_apply, geodesicParallelSection_apply_left]
    have hDJ0 : alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r) 0 = b0 j := by
      have h1 : alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r) 0 = w j := by
        rw [(hJ_geo j).alongCurveWithin_subset
          (uniqueDiffOn_Icc hr 0 (left_mem_Icc.mpr hr.le)) hsub (left_mem_Icc.mpr hr.le)]
        exact alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v (w j)
      exact h1.trans (tangentCastIso_apply hγ0 (b0 j))
    rw [hDJ0]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, b0.orthonormal.1 i, one_pow]
    · rw [Matrix.one_apply_ne hij]; exact b0.orthonormal.2 hij
  have hAd : ∀ t ∈ Icc 0 r, HasDerivWithinAt A (B t) (Icc 0 r) t := fun t ht ↦
    hasDerivWithinAt_matrix fun i j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_frameCoord hr hγ b0 ((hJ j).contMDiffOn.of_le (by norm_num)) ht)
  have hBd : ∀ t ∈ Ioo 0 r, HasDerivAt B (-(R t * A t)) t := fun t ht ↦
    hasDerivAt_matrix (A := B) (B := fun s ↦ -(R s * A s)) fun i j ↦ by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_frameCoord_jacobi hr (hJ j) b0 ht)
      refine hproj.congr_deriv ?_
      change -(euclideanMatCLM (frameCurvMat hγ hr.le b0 t)
        (frameCoord hγ hr.le b0 (J j) t)).ofLp i = (-(R t * A t)) i j
      rw [euclideanMatCLM_apply]
      simp only [Matrix.neg_apply, Matrix.mul_apply, R, A, Matrix.of_apply]; rfl
  have hAc : ContinuousOn A (Icc 0 r) := fun t ht ↦ (hAd t ht).continuousWithinAt
  have hBc : ContinuousOn B (Icc 0 r) := continuousOn_matrix fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (continuousOn_frameCoord hγ hr.le b0 (hJ j).contMDiffOn_alongCurveWithin)
  have hRc : ContinuousOn R (Icc 0 r) := continuousOn_frameCurvMat hγ hr.le b0
  have hW : ∀ t ∈ Icc 0 r, (A t)ᵀ * B t = (B t)ᵀ * A t := by
    let W : ℝ → Matrix ι ι ℝ := fun s ↦ (A s)ᵀ * B s - (B s)ᵀ * A s
    have hdiff : ∀ t ∈ Ioo 0 r, HasDerivAt W 0 t := fun t ht ↦ by
      have hAt := (hAd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      refine (((matTransposeCLM.hasFDerivAt.comp_hasDerivAt t hAt).mul (hBd t ht)).sub
        ((matTransposeCLM.hasFDerivAt.comp_hasDerivAt t (hBd t ht)).mul hAt)).congr_deriv ?_
      have hRT : (R t)ᵀ = R t := frameCurvMat_transpose hγ hr.le b0 (t := t)
      change (B t)ᵀ * B t + (A t)ᵀ * (-(R t * A t)) -
        ((-(R t * A t))ᵀ * A t + (B t)ᵀ * B t) = 0
      rw [Matrix.transpose_neg, Matrix.transpose_mul, hRT, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]; abel
    have hW_cont : ContinuousOn W (Icc 0 r) :=
      ((matTransposeCLM.continuous.comp_continuousOn hAc).mul hBc).sub
        ((matTransposeCLM.continuous.comp_continuousOn hBc).mul hAc)
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [hA0]
    · have htend0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
        simpa [W, hA0] using (hW_cont 0 (left_mem_Icc.mpr hr.le)).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Icc_self))
      have htendt : Tendsto W (𝓝[>] 0) (𝓝 (W t)) :=
        (tendsto_const_nhds (x := W t)).congr' <|
          Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) fun ε hε ↦
            constant_of_has_deriv_right_zero (hW_cont.mono (Icc_subset_Icc hε.1.le ht.2))
              (fun s hs ↦ (hdiff s ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
              t (right_mem_Icc.mpr hε.2.le)
      exact sub_eq_zero.mp (tendsto_nhds_unique htendt htend0)
  have hdet_ne : ∀ t ∈ Ioc 0 r, (A t).det ≠ 0 := fun t ht hdet0 ↦ by
    obtain ⟨d, hd_ne, hAd0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsumJ : ∑ j : ι, d j • J j t = 0 := by
      rw [← sum_frameCoord hγ hr.le b0 (fun s ↦ ∑ j : ι, d j • J j s) (Ioc_subset_Icc_self ht)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (frameCoord hγ hr.le b0 (fun s ↦ ∑ j : ι, d j • J j s) t).ofLp i = 0 := by
        simp only [frameCoord_apply, inner_sum, real_inner_smul_right]
        simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, frameCoord_apply, mul_comm, A] using
          congrFun hAd0 i
      rw [hi, zero_smul]
    have hinj_t := injective_mfderiv_riemannianExp_of_lt_firstConjugateTime ht.1
      (mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub (Ioc_subset_Icc_self ht)))
      ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt)
    let w' : ι → TangentSpace 𝓘(ℝ, TangentSpace I p) (t • v) := w
    have hlin : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
        (∑ j : ι, (d j * t) • w' j) = 0 := by
      rw [map_sum]; convert hsumJ using 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul, map_smul]; rfl
    have hker := (injective_iff_map_eq_zero _).mp hinj_t _ hlin
    have hlin_w : LinearIndependent ℝ w :=
      b0.orthonormal.linearIndependent.map' e0.toLinearMap (LinearMap.ker_eq_bot.mpr e0.injective)
    exact hd_ne (funext fun j ↦ (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin_w
      (fun j ↦ d j * t) hker j)).resolve_right ht.1.ne')
  let x : ℝ → (ι → ℝ) := fun t i ↦ (frameCoord hγ hr.le b0 X t).ofLp i
  let x' : ℝ → (ι → ℝ) := fun t i ↦
    (frameCoord hγ hr.le b0 (alongCurveWithin (leviCivitaConnection I M) γ X (Icc 0 r)) t).ofLp i
  have hx0 : x 0 = 0 := by ext i; simp [x, frameCoord_apply, hX0]
  have hxd : ∀ t ∈ Icc 0 r, HasDerivWithinAt x (x' t) (Icc 0 r) t := fun t ht ↦
    hasDerivWithinAt_pi.mpr fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_frameCoord hr hγ b0 hX ht)
  have hx'c : ContinuousOn x' (Icc 0 r) := continuousOn_pi.mpr fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (continuousOn_frameCoord hγ hr.le b0
        (contMDiffOn_zero_alongCurveWithin_lc (uniqueDiffOn_Icc hr) hX))
  let cr : ι → ℝ := (A r)⁻¹ *ᵥ x r
  let u : TangentSpace I p := ∑ j : ι, cr j • w j
  let Y' : ∀ t, TangentSpace I (γ t) := fun t ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • u)
  have hY'_sum : ∀ t, Y' t = ∑ j : ι, cr j • J j t := fun t ↦ by
    dsimp only [Y', J, u]
    let T : TangentSpace I p →L[ℝ] TangentSpace I (γ t) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
    have hsmul : t • (∑ j : ι, cr j • w j) = ∑ j : ι, cr j • (t • w j) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_comm t (cr j) (w j)
    change T (t • ∑ j : ι, cr j • w j) = ∑ j : ι, cr j • T (t • w j)
    rw [hsmul, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul T (cr j) (t • w j)
  have hY'_coord : ∀ t (i : ι), (frameCoord hγ hr.le b0 Y' t).ofLp i = (A t *ᵥ cr) i := fun t i ↦ by
    rw [frameCoord_apply, hY'_sum t, inner_sum]
    simp only [real_inner_smul_right, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      frameCoord_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hY' : IsJacobiFieldOn I γ Y' (Icc 0 r) :=
    (isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar p v u).mono
      (uniqueDiffOn_Icc hr) hsub
  have hY'0 : Y' 0 = 0 := by rw [hY'_sum 0]; simp [hJ0]
  have hY'r : Y' r = X r := by
    rw [← sum_frameCoord hγ hr.le b0 Y' (right_mem_Icc.mpr hr.le),
      ← sum_frameCoord hγ hr.le b0 X (right_mem_Icc.mpr hr.le)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : A r *ᵥ cr = x r := by
      dsimp only [cr]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_ne r (right_mem_Ioc.mpr hr))),
        Matrix.one_mulVec]
    rw [hY'_coord r i, congrFun hmul i]
  have hYY' : EqOn Y' Y (Icc 0 r) := eqOn_of_isJacobiFieldOn_eq_endpoints hr.le hr.ne
    (not_isConjugateOn_of_lt_firstConjugateTime hr hlt) hY' hY (hY'0.trans hY0.symm)
    (hY'r.trans hYr.symm)
  have hIY_eq : geodesicIndexForm I γ Y Y 0 r = dotProduct (B r *ᵥ cr) (x r) := by
    have hDY'r : alongCurveWithin (leviCivitaConnection I M) γ Y (Icc 0 r) r =
        ∑ j : ι, cr j • alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r) r := by
      have h1 := alongCurveWithin_congr (leviCivitaConnection I M) γ Y
        (mem_of_superset self_mem_nhdsWithin fun t ht ↦ (hYY' ht).symm.trans (hY'_sum t))
        ((hYY' (right_mem_Icc.mpr hr.le)).symm.trans (hY'_sum r))
      rw [h1, alongCurveWithin_sum _ γ Finset.univ (fun j t ↦ cr j • J j t) fun j _ ↦ by
        rw [show sectionCoord ℝ (F := E) γ (fun t ↦ cr j • J j t) (γ r) =
            fun t ↦ cr j • sectionCoord ℝ (F := E) γ (J j) (γ r) t by
          ext t; simp [sectionCoord_apply, map_smul]]
        exact (differentiableWithinAt_sectionCoord γ (J j)
          (((hJ j).contMDiffOn.of_le (by norm_num) r
            (right_mem_Icc.mpr hr.le)).mdifferentiableWithinAt one_ne_zero)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).const_smul (cr j)]
      exact Finset.sum_congr rfl fun j _ ↦ alongCurveWithin_const_smul _ γ (J j) (cr j) (Icc 0 r) r
    rw [hY.geodesicIndexForm_eq_sub hr.le (hY.contMDiffOn.of_le (by norm_num)),
      hY0, inner_zero_right, sub_zero,
      ← inner_frameCoord hγ hr.le b0 _ _ (right_mem_Icc.mpr hr.le),
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hD : (frameCoord hγ hr.le b0
        (alongCurveWithin (leviCivitaConnection I M) γ Y (Icc 0 r)) r).ofLp i = (B r *ᵥ cr) i := by
      rw [frameCoord_apply, hDY'r, inner_sum]
      simp only [real_inner_smul_right, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
        frameCoord_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hD, frameCoord_apply, hYr]
    exact mul_comm _ _
  have hmain :=
    matrix_wronskian_index_le_and_eq_iff hr hA0 hB0 hAd hBd hBc hRc hW hdet_ne hx0 hxd hx'c
  have hIX_eq : geodesicIndexForm I γ X X 0 r =
      ∫ t in (0 : ℝ)..r, (dotProduct (x' t) (x' t) - dotProduct (R t *ᵥ x t) (x t)) :=
    geodesicIndexForm_frame_eq hr hγ b0 X
  refine ⟨by rw [hIY_eq, hIX_eq]; exact hmain.1, ?_⟩
  rw [hIY_eq, hIX_eq, hmain.2]
  constructor
  · intro hx_eq t ht
    rw [← hYY' ht, ← sum_frameCoord hγ hr.le b0 X ht, ← sum_frameCoord hγ hr.le b0 Y' ht]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hY'_coord t i, ← congrFun (hx_eq t ht) i]
  · intro hXY t ht
    ext i
    rw [← hY'_coord t i, frameCoord_apply, hYY' ht, ← hXY ht]
    rfl

/-- **The Riemannian Index Lemma (inequality).** Standalone form of
`geodesicIndexForm_jacobi_le_and_eq_iff`. -/
theorem geodesicIndexForm_jacobi_le {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    {X Y : ∀ t, TangentSpace I (riemannianExp I M p (t • v))}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (riemannianExp I M p (t • v)) (X t)) (Icc 0 r))
    (hX0 : X 0 = 0)
    (hY : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) Y (Icc 0 r))
    (hY0 : Y 0 = 0) (hYr : Y r = X r) :
    geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) Y Y 0 r ≤
      geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) X X 0 r :=
  (geodesicIndexForm_jacobi_le_and_eq_iff hr hdom hlt hX hX0 hY hY0 hYr).1

/-- **The Riemannian Index Lemma (equality characterization).** Standalone form of
`geodesicIndexForm_jacobi_le_and_eq_iff`. -/
theorem geodesicIndexForm_jacobi_eq_iff {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    {X Y : ∀ t, TangentSpace I (riemannianExp I M p (t • v))}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (riemannianExp I M p (t • v)) (X t)) (Icc 0 r))
    (hX0 : X 0 = 0)
    (hY : IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) Y (Icc 0 r))
    (hY0 : Y 0 = 0) (hYr : Y r = X r) :
    geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) Y Y 0 r =
      geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) X X 0 r ↔
      EqOn X Y (Icc 0 r) :=
  (geodesicIndexForm_jacobi_le_and_eq_iff hr hdom hlt hX hX0 hY hY0 hYr).2

/-- **Nonnegativity of the index form up to and including the first conjugate point.** If `0 < r`,
`r • v ∈ expDomain I M p`, and `ENNReal.ofReal r ≤ firstConjugateTime I M p v`, then every `C¹`
vector field `X` along `γ(t) = exp_p(t • v)` on `[0, r]` with `X 0 = 0` and `X r = 0` has
`0 ≤ geodesicIndexForm I γ X X 0 r`. -/
theorem geodesicIndexForm_nonneg_of_le_firstConjugateTime {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hle : ENNReal.ofReal r ≤ firstConjugateTime I M p v)
    {X : ∀ t, TangentSpace I (riemannianExp I M p (t • v))}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (riemannianExp I M p (t • v)) (X t)) (Icc 0 r))
    (hX0 : X 0 = 0) (hXr : X r = 0) :
    0 ≤ geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) X X 0 r := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr) hsub
  let b0 := stdOrthonormalBasis ℝ (TangentSpace I (γ 0))
  let ι := Fin (Module.finrank ℝ (TangentSpace I (γ 0)))
  let x : ℝ → (ι → ℝ) := fun t i ↦ (frameCoord hγ hr.le b0 X t).ofLp i
  let x' : ℝ → (ι → ℝ) := fun t i ↦
    (frameCoord hγ hr.le b0 (alongCurveWithin (leviCivitaConnection I M) γ X (Icc 0 r)) t).ofLp i
  let R : ℝ → Matrix ι ι ℝ := fun t ↦ frameCurvMat hγ hr.le b0 t
  have hxd : ∀ t ∈ Icc 0 r, HasDerivWithinAt x (x' t) (Icc 0 r) t := fun t ht ↦
    hasDerivWithinAt_pi.mpr fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_frameCoord hr hγ b0 hX ht)
  have hxc : ContinuousOn x (Icc 0 r) := fun t ht ↦ (hxd t ht).continuousWithinAt
  have hx'c : ContinuousOn x' (Icc 0 r) := continuousOn_pi.mpr fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (continuousOn_frameCoord hγ hr.le b0
        (contMDiffOn_zero_alongCurveWithin_lc (uniqueDiffOn_Icc hr) hX))
  have hRc : ContinuousOn R (Icc 0 r) := continuousOn_frameCurvMat hγ hr.le b0
  have hq : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤
      s⁻¹ * (∫ u in (0 : ℝ)..r, dotProduct (x' u) (x' u)) -
        s * (∫ u in (0 : ℝ)..r, dotProduct (R (s * u) *ᵥ x u) (x u)) := fun s hs ↦ by
    have hsr_pos : 0 < s * r := mul_pos hs.1 hr
    have hsr_le : s * r < r := mul_lt_of_lt_one_left hr hs.2
    have hγs : IsGeodesicCurveOn I γ (Icc 0 (s * r)) :=
      hγ.mono (uniqueDiffOn_Icc hsr_pos) (Icc_subset_Icc le_rfl hsr_le.le)
    have hpar_eq : ∀ (u : TangentSpace I (γ 0)) (t : ℝ), t ∈ Icc 0 (s * r) →
        geodesicParallelSection hγs hsr_pos.le u t = geodesicParallelSection hγ hr.le u t :=
      fun u t ht ↦ (eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγs hsr_pos.le
        (fun τ hτ ↦ differentiableWithinAt_sectionCoord γ _
          ((((contMDiffOn_geodesicParallelSection hγ hr.le u).of_le (by norm_num)).mono
            (Icc_subset_Icc le_rfl hsr_le.le) τ hτ).mdifferentiableWithinAt one_ne_zero)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
        (fun τ hτ ↦ by
          have hτr : τ ∈ Icc 0 r := ⟨hτ.1, hτ.2.trans hsr_le.le⟩
          rw [alongCurveWithin_subset _ γ _ (Icc_subset_Icc le_rfl hsr_le.le)
            (uniqueDiffOn_Icc hsr_pos τ hτ)
            (differentiableWithinAt_sectionCoord γ _
              (((contMDiffOn_geodesicParallelSection hγ hr.le u).of_le (by norm_num) τ
                hτr).mdifferentiableWithinAt one_ne_zero)
              (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
            (by simpa [writtenInExtChartAt, extChartAt_model_space_eq_id] using
              (hγ.mdifferentiableOn τ hτr).differentiableWithinAt_writtenInExtChartAt)]
          exact alongCurveWithin_geodesicParallelSection hγ hr.le u hτr)
        (geodesicParallelSection_apply_left hγ hr.le u) ht).symm
    let X_s : ∀ t, TangentSpace I (γ t) := fun t ↦
      ∑ i : ι, x (t / s) i • geodesicParallelSection hγ hr.le (b0 i) t
    have hcoord_Xs : ∀ t ∈ Icc 0 (s * r), ∀ i : ι,
        (frameCoord hγs hsr_pos.le b0 X_s t).ofLp i = x (t / s) i := fun t ht i ↦ by
      simp only [X_s, frameCoord_apply, inner_sum, real_inner_smul_right, hpar_eq (b0 i) t ht]
      have hort : ∀ j : ι, inner ℝ (geodesicParallelSection hγ hr.le (b0 i) t)
          (geodesicParallelSection hγ hr.le (b0 j) t) = if i = j then 1 else 0 := fun j ↦ by
        rw [inner_geodesicParallelSection hγ hr.le (b0 i) (b0 j) ⟨ht.1, ht.2.trans hsr_le.le⟩]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b0.orthonormal.1 i, one_pow]
        · rw [ite_eq_right hij]; exact b0.orthonormal.2 hij
      simp_rw [hort, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hzero_inf : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (0 : TangentSpace I (γ t))) (Icc 0 (s * r)) :=
      ((contMDiffOn_geodesicParallelSection hγ hr.le 0).mono
        (Icc_subset_Icc le_rfl hsr_le.le)).congr fun t ht ↦ TotalSpace.ext rfl <| heq_of_eq <| by
          have hsq := inner_geodesicParallelSection hγ hr.le 0 0 ⟨ht.1, ht.2.trans hsr_le.le⟩
          simp only [real_inner_self_eq_norm_sq, norm_zero, zero_pow two_ne_zero] at hsq
          exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
    have hXs_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (X_s t)) (Icc 0 (s * r)) := by
      have hcoeff : ∀ i : ι, ContDiffOn ℝ 1 (fun t ↦ x (t / s) i) (Icc 0 (s * r)) := fun i ↦ by
        have hxd1 : ContDiffOn ℝ 1 (fun u ↦ x u i) (Icc 0 r) := by
          rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hr)]
          refine ⟨fun u hu ↦ ((hasDerivWithinAt_pi.mp (hxd u hu)) i).differentiableWithinAt,
            ((continuousOn_pi.mp hx'c) i).congr fun u hu ↦
              ((hasDerivWithinAt_pi.mp (hxd u hu)) i).derivWithin (uniqueDiffOn_Icc hr u hu)⟩
        exact hxd1.comp (contDiff_id.div_const s).contDiffOn fun t ht ↦
          ⟨div_nonneg ht.1 hs.1.le, (div_le_iff₀ hs.1).mpr (by linarith [ht.2])⟩
      have hterm : ∀ i : ι, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
          (fun t ↦ TotalSpace.mk' E (γ t) (x (t / s) i • geodesicParallelSection hγ hr.le (b0 i) t))
          (Icc 0 (s * r)) := fun i ↦
        (hcoeff i).contMDiffOn.smul_totalSpace
          (((contMDiffOn_geodesicParallelSection hγ hr.le (b0 i)).of_le (by norm_num)).mono
            (Icc_subset_Icc le_rfl hsr_le.le))
      dsimp only [X_s]
      induction (Finset.univ : Finset ι) using Finset.cons_induction with
      | empty => simpa using hzero_inf.of_le (by norm_num)
      | cons a S haS ih =>
        have hadd := (hterm a).add_sectionAlong ih
        exact hadd.congr fun t _ ↦ TotalSpace.ext rfl (heq_of_eq (Finset.sum_cons haS))
    have hXs0 : X_s 0 = 0 := by
      simp [X_s, zero_div, show x 0 = 0 from by ext i; simp [x, frameCoord_apply, hX0]]
    have hXsr : X_s (s * r) = 0 := by
      simp [X_s, mul_div_cancel_left₀ r hs.1.ne',
        show x r = 0 from by ext i; simp [x, frameCoord_apply, hXr]]
    have hY0 : IsJacobiFieldOn I γ (fun _ ↦ 0) (Icc 0 (s * r)) := by
      refine ⟨hγs, hzero_inf.of_le (by norm_num), fun t _ ↦ ?_⟩
      have h0 : alongCurveWithin (leviCivitaConnection I M) γ (fun _ ↦ 0) (Icc 0 (s * r)) =
          fun _ ↦ 0 := funext fun τ ↦ alongCurveWithin_zero _ γ (Icc 0 (s * r)) τ
      simp [h0, alongCurveWithin_zero]
    have h0_le := geodesicIndexForm_jacobi_le hsr_pos
      (mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨hsr_pos.le, hsr_le.le⟩))
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hsr_le) hle)
      hXs_smooth hXs0 hY0 rfl hXsr.symm
    rw [geodesicIndexForm_zero_left, geodesicIndexForm_frame_eq hsr_pos hγs b0 X_s] at h0_le
    have hcongr_t : ∀ t ∈ uIcc (0 : ℝ) (s * r),
        (dotProduct
            (fun i ↦ (frameCoord hγs hsr_pos.le b0
              (alongCurveWithin (leviCivitaConnection I M) γ X_s (Icc 0 (s * r))) t).ofLp i)
            (fun i ↦ (frameCoord hγs hsr_pos.le b0
              (alongCurveWithin (leviCivitaConnection I M) γ X_s (Icc 0 (s * r))) t).ofLp i) -
          dotProduct ((frameCurvMat hγs hsr_pos.le b0 t) *ᵥ
              (fun i ↦ (frameCoord hγs hsr_pos.le b0 X_s t).ofLp i))
            (fun i ↦ (frameCoord hγs hsr_pos.le b0 X_s t).ofLp i)) =
        s⁻¹ ^ 2 * dotProduct (x' (t / s)) (x' (t / s)) -
          dotProduct (R t *ᵥ x (t / s)) (x (t / s)) := fun t ht ↦ by
      rw [uIcc_of_le hsr_pos.le] at ht
      have hderiv_coord :
          (fun i ↦ (frameCoord hγs hsr_pos.le b0
            (alongCurveWithin (leviCivitaConnection I M) γ X_s (Icc 0 (s * r))) t).ofLp i) =
          fun i ↦ s⁻¹ * x' (t / s) i := by
        have hmaps : MapsTo (fun τ : ℝ ↦ τ / s) (Icc 0 (s * r)) (Icc 0 r) := fun τ hτ ↦
          ⟨div_nonneg hτ.1 hs.1.le, (div_le_iff₀ hs.1).mpr (by linarith [hτ.2])⟩
        have hlin : HasDerivWithinAt (fun τ : ℝ ↦ τ / s) s⁻¹ (Icc 0 (s * r)) t :=
          ((hasDerivWithinAt_id t (Icc 0 (s * r))).div_const s).congr_deriv (one_div s)
        have hd2 : HasDerivWithinAt (fun τ ↦ x (τ / s)) (s⁻¹ • x' (t / s)) (Icc 0 (s * r)) t := by
          exact (hxd (t / s) (hmaps ht)).scomp t hlin hmaps
        have heq_on : EqOn (fun τ ↦ (frameCoord hγs hsr_pos.le b0 X_s τ).ofLp)
            (fun τ ↦ x (τ / s)) (Icc 0 (s * r)) := fun τ hτ ↦ funext (hcoord_Xs τ hτ)
        exact (uniqueDiffOn_Icc hsr_pos t ht).eq_deriv _
          ((hasDerivWithinAt_pi.mpr fun i ↦
            (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
              (hasDerivWithinAt_frameCoord hsr_pos hγs b0 hXs_smooth ht)).congr
            (fun τ hτ ↦ (heq_on hτ).symm) (heq_on ht).symm) hd2
      have hR_eq : frameCurvMat hγs hsr_pos.le b0 t = R t := by
        ext i j; simp only [frameCurvMat_apply, R]
        rw [hpar_eq (b0 i) t ht, hpar_eq (b0 j) t ht,
          curveVelocityWithin_subset (Icc_subset_Icc le_rfl hsr_le.le)
            (uniqueDiffOn_Icc hsr_pos t ht) (hγ.mdifferentiableOn t ⟨ht.1, ht.2.trans hsr_le.le⟩)]
      rw [hderiv_coord, funext (hcoord_Xs t ht), hR_eq]
      simp only [dotProduct, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [intervalIntegral.integral_congr hcongr_t] at h0_le
    have hxs_c : ContinuousOn (fun t ↦ x (t / s)) (Icc 0 (s * r)) :=
      hxc.comp (continuous_id.div_const s).continuousOn fun t ht ↦
        ⟨div_nonneg ht.1 hs.1.le, (div_le_iff₀ hs.1).mpr (by linarith [ht.2])⟩
    have hx's_c : ContinuousOn (fun t ↦ x' (t / s)) (Icc 0 (s * r)) :=
      hx'c.comp (continuous_id.div_const s).continuousOn fun t ht ↦
        ⟨div_nonneg ht.1 hs.1.le, (div_le_iff₀ hs.1).mpr (by linarith [ht.2])⟩
    have hint1 : IntervalIntegrable (fun t ↦ s⁻¹ ^ 2 * dotProduct (x' (t / s)) (x' (t / s)))
        volume 0 (s * r) :=
      (continuousOn_const.mul (continuousOn_dotProduct hx's_c hx's_c)).intervalIntegrable_of_Icc
        hsr_pos.le
    have hint2 : IntervalIntegrable (fun t ↦ dotProduct (R t *ᵥ x (t / s)) (x (t / s)))
        volume 0 (s * r) :=
      (continuousOn_dotProduct (continuousOn_mulVec
        (hRc.mono (Icc_subset_Icc le_rfl hsr_le.le)) hxs_c) hxs_c).intervalIntegrable_of_Icc
        hsr_pos.le
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at h0_le
    have hc1 : (∫ t in (0 : ℝ)..(s * r), dotProduct (x' (t / s)) (x' (t / s))) =
        s * ∫ u in (0 : ℝ)..r, dotProduct (x' u) (x' u) := by
      simpa [zero_div, mul_div_cancel_left₀ r hs.1.ne'] using
        intervalIntegral.integral_comp_div (f := fun u ↦ dotProduct (x' u) (x' u)) (a := (0 : ℝ))
          (b := s * r) hs.1.ne'
    have hc2 : (∫ t in (0 : ℝ)..(s * r), dotProduct (R t *ᵥ x (t / s)) (x (t / s))) =
        s * ∫ u in (0 : ℝ)..r, dotProduct (R (s * u) *ᵥ x u) (x u) := by
      simpa [zero_div, mul_div_cancel_left₀ r hs.1.ne', mul_div_cancel₀ _ hs.1.ne'] using
        intervalIntegral.integral_comp_div (f := fun u ↦ dotProduct (R (s * u) *ᵥ x u) (x u))
          (a := (0 : ℝ)) (b := s * r) hs.1.ne'
    rw [hc1, hc2] at h0_le
    have hmul : s⁻¹ ^ 2 * (s * ∫ u in (0 : ℝ)..r, dotProduct (x' u) (x' u)) =
        s⁻¹ * ∫ u in (0 : ℝ)..r, dotProduct (x' u) (x' u) := by field_simp [hs.1.ne']
    linarith
  have hRHS_tend : Tendsto
      (fun s : ℝ ↦ s⁻¹ * (∫ u in (0 : ℝ)..r, dotProduct (x' u) (x' u)) -
        s * (∫ u in (0 : ℝ)..r, dotProduct (R (s * u) *ᵥ x u) (x u))) (𝓝[<] 1)
      (𝓝 ((1 : ℝ)⁻¹ * (∫ u in (0 : ℝ)..r, dotProduct (x' u) (x' u)) -
        1 * (∫ u in (0 : ℝ)..r, dotProduct (R (1 * u) *ᵥ x u) (x u)))) := by
    refine Tendsto.sub
      (((continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).mul_const _)
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul ?_)
    let g : ℝ × ℝ → ℝ := fun p ↦ dotProduct (R (p.1 * p.2) *ᵥ x p.2) (x p.2)
    have hjoint : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 r) :=
      continuousOn_dotProduct (continuousOn_mulVec
        (hRc.comp (continuous_fst.mul continuous_snd).continuousOn fun p hp ↦
          ⟨mul_nonneg hp.1.1 hp.2.1, (mul_le_of_le_one_left hp.2.1 hp.1.2).trans hp.2.2⟩)
        (hxc.comp continuousOn_snd fun _ hp ↦ hp.2)) (hxc.comp continuousOn_snd fun _ hp ↦ hp.2)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjoint
    simpa only [g, intervalIntegral.integral_of_le hr.le] using
      (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
          ((hjoint.comp (continuousOn_const.prodMk continuousOn_id)
            fun u hu ↦ ⟨⟨hs.1.le, hs.2.le⟩, hu⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc)
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
          ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
            hC (s, u) ⟨⟨hs.1.le, hs.2.le⟩, Ioc_subset_Icc_self hu⟩)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          ((hjoint.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, Ioc_subset_Icc_self hu⟩) 1
            (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
              Ioo_subset_Icc_self))) :
        Tendsto (fun s ↦ ∫ u in Ioc (0 : ℝ) r, g (s, u)) (𝓝[<] 1)
          (𝓝 (∫ u in Ioc (0 : ℝ) r, g (1, u))))
  have h_le := ge_of_tendsto hRHS_tend (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hq)
  rw [geodesicIndexForm_frame_eq hr hγ b0 X]
  have h1 : (1 : ℝ)⁻¹ * (∫ u in (0 : ℝ)..r, dotProduct (x' u) (x' u)) -
      1 * (∫ u in (0 : ℝ)..r, dotProduct (R (1 * u) *ᵥ x u) (x u)) =
      ∫ u in (0 : ℝ)..r, (dotProduct (x' u) (x' u) - dotProduct (R u *ᵥ x u) (x u)) := by
    simp only [inv_one, one_mul, intervalIntegral.integral_sub
      ((continuousOn_dotProduct hx'c hx'c).intervalIntegrable_of_Icc hr.le)
      ((continuousOn_dotProduct (continuousOn_mulVec hRc hxc) hxc).intervalIntegrable_of_Icc hr.le)]
  rwa [h1] at h_le

/-- **Conjugate-endpoint zero-index rigidity.** If `0 < r`, `r • v ∈ expDomain I M p`, and
`ENNReal.ofReal r ≤ firstConjugateTime I M p v`, then any `C²` vector field `X` along
`γ(t) = riemannianExp I M p (t • v)` on `[0, r]` vanishing at both `0` and `r` with
`geodesicIndexForm I γ X X 0 r = 0` is a Jacobi field along `γ` on `[0, r]`. -/
theorem isJacobiFieldOn_of_geodesicIndexForm_eq_zero_of_le_firstConjugateTime
    {p : M} {v : TangentSpace I p} {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hle : ENNReal.ofReal r ≤ firstConjugateTime I M p v)
    {X : ∀ t, TangentSpace I (riemannianExp I M p (t • v))}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun t ↦ TotalSpace.mk' E (riemannianExp I M p (t • v)) (X t)) (Icc 0 r))
    (hX0 : X 0 = 0) (hXr : X r = 0)
    (hI : geodesicIndexForm I (fun s ↦ riemannianExp I M p (s • v)) X X 0 r = 0) :
    IsJacobiFieldOn I (fun s ↦ riemannianExp I M p (s • v)) X (Icc 0 r) := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr) hsub
  rw [isJacobiFieldOn_Icc_iff_geodesicIndexForm_eq_zero hr hγ hX]
  intro W hW hW0 hWr
  have hX1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (Icc 0 r) := hX.of_le (by norm_num)
  have hW1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc 0 r) := hW.of_le (by simp)
  have hquad : ∀ s : ℝ, 0 ≤ 2 * s * geodesicIndexForm I γ X W 0 r +
      s ^ 2 * geodesicIndexForm I γ W W 0 r := fun s ↦ by
    let Z : ∀ t, TangentSpace I (γ t) := fun t ↦ X t + s • W t
    have hZ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (Z t)) (Icc 0 r) :=
      hX1.add_sectionAlong (contMDiffOn_const.smul_totalSpace hW1)
    have hnn := geodesicIndexForm_nonneg_of_le_firstConjugateTime hr hdom hle hZ
      (by simp [Z, hX0, hW0]) (by simp [Z, hXr, hWr])
    have hX_u : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (uIcc 0 r) := by rwa [uIcc_of_le hr.le]
    have hsW_u : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (s • W t)) (uIcc 0 r) := by
      rw [uIcc_of_le hr.le]; exact contMDiffOn_const.smul_totalSpace hW1
    have hZ_u : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (Z t)) (uIcc 0 r) := by rwa [uIcc_of_le hr.le]
    have hZ_exp : geodesicIndexForm I γ Z Z 0 r = geodesicIndexForm I γ X X 0 r +
        2 * s * geodesicIndexForm I γ X W 0 r + s ^ 2 * geodesicIndexForm I γ W W 0 r := by
      dsimp only [Z]
      rw [geodesicIndexForm_add_left hX_u hsW_u hZ_u, geodesicIndexForm_add_right hX_u hX_u hsW_u,
        geodesicIndexForm_add_right hsW_u hX_u hsW_u, geodesicIndexForm_smul_left,
        geodesicIndexForm_smul_right, geodesicIndexForm_smul_left, geodesicIndexForm_smul_right,
        geodesicIndexForm_comm γ W X]; ring
    rw [hZ_exp, hI, zero_add] at hnn; exact hnn
  by_contra hne
  let c := geodesicIndexForm I γ W W 0 r
  let b := geodesicIndexForm I γ X W 0 r
  rcases le_or_gt c 0 with hc | hc
  · by_cases hb : 0 < b
    · have hbad := hquad (-1); change 0 ≤ 2 * (-1) * b + (-1) ^ 2 * c at hbad; linarith
    · have hbad := hquad 1; change 0 ≤ 2 * 1 * b + 1 ^ 2 * c at hbad
      linarith [lt_of_le_of_ne (not_lt.mp hb) hne]
  · have hbad := hquad (-b / c)
    change 0 ≤ 2 * (-b / c) * b + (-b / c) ^ 2 * c at hbad
    rw [show 2 * (-b / c) * b + (-b / c) ^ 2 * c = -(b ^ 2 / c) by
      field_simp [hc.ne']; ring] at hbad
    linarith [div_pos (sq_pos_of_ne_zero hne) hc]

end IndexLemma

end TauCeti.Manifold
