/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent.Continuous
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Conjugate-Radius Comparison, Isometry Invariance, and Klingenberg's Geodesic-Loop Lemma

Establishes three core pillars of global Riemannian comparison geometry:

1. **Rauch conjugate-radius lower bounds**: an upper sectional curvature bound `K ≤ κ` (`κ > 0`)
   forces `π / √κ ≤ conjugateRadius`, while nonpositive sectional curvature (`K ≤ 0`) forces
   `conjugateRadius = ⊤`.
2. **Isometry invariance**: smooth Riemannian isometries preserve the cut time `cutTime`,
   pointwise injectivity radius `injectivityRadiusAt`, and global injectivity radius
   `injectivityRadius`.
3. **Klingenberg's geodesic-loop lemma**: on a compact boundaryless smooth Riemannian manifold
   with `injectivityRadius < conjugateRadius`, the real injectivity radius `r` is strictly positive
   and there exists a smooth unit-speed geodesic `γ : ℝ → M` closing as a geodesic loop of length
   `2 * r` (`γ (2 * r) = γ 0`).

## Main declarations

- `RiemannianGeometry.firstConjugateTime_ge_pi_div_sqrt_of_sectionalCurvature_le`,
  `RiemannianGeometry.conjugateRadius_ge_pi_div_sqrt_of_sectionalCurvature_le`: Rauch lower bound
  `π / √κ` on the first conjugate time and global conjugate radius when sectional curvature is
  bounded above by `κ > 0`.
- `RiemannianGeometry.firstConjugateTime_eq_top_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.conjugateRadius_eq_top_of_sectionalCurvature_nonpos`: absence of conjugate
  points (`firstConjugateTime = ⊤` and `conjugateRadius = ⊤`) under nonpositive sectional
  curvature.
- `RiemannianGeometry.cutTime_eq_of_riemannianIsometry`,
  `RiemannianGeometry.injectivityRadiusAt_eq_of_riemannianIsometry`,
  `RiemannianGeometry.injectivityRadius_eq_of_riemannianIsometry`: invariance of cut time and
  pointwise/global injectivity radius under smooth Riemannian isometries.
- `RiemannianGeometry.exists_geodesicLoop_of_injectivityRadius_lt_conjugateRadius`: Klingenberg's
  geodesic-loop lemma for compact Riemannian manifolds with `inj(M) < conj(M)`.
- `RiemannianGeometry.conjugateRadius_euclideanSpace_fin_two`,
  `RiemannianGeometry.conjugateRadius_ge_pi_sphere`,
  `RiemannianGeometry.conjugateRadius_ge_pi_sphere_two`,
  `RiemannianGeometry.exists_geodesicLoop_of_compact_finrank_eq_one`: non-degenerate Euclidean,
  round-sphere, and compact 1-manifold witnesses.

## References

- W. Klingenberg, *Contributions to Riemannian geometry in the large*, Ann. of Math. (2) 69
  (1959), 654–666.
- M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 10 & Ch. 13.
- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 10–11.
- P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171, 2016, Ch. 6.
- T. Sakai, *Riemannian Geometry*, Translations of Mathematical Monographs 149, AMS, 1996,
  Ch. III–IV.
* Yuhang Liu, *Almost Positive Sectional Curvature with Bounded Geometry on $S^2\times S^2$*,
  arXiv:2608.20888 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Rauch conjugate-radius lower bounds -/

section ConjugateRadiusBounds

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Rauch lower bound on the first conjugate time**: on a boundaryless smooth Riemannian
manifold with sectional curvature bounded above by `κ > 0`, no positive time `< π / √κ` is
conjugate to `0` along any unit-speed radial geodesic, so
`ENNReal.ofReal (Real.pi / Real.sqrt κ) ≤ firstConjugateTime I M p v`. -/
theorem firstConjugateTime_ge_pi_div_sqrt_of_sectionalCurvature_le [I.Boundaryless] {κ : ℝ}
    (hκ : 0 < κ)
    (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ κ)
    (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    ENNReal.ofReal (Real.pi / Real.sqrt κ) ≤ firstConjugateTime I M p v := by
  rw [firstConjugateTime_def]
  refine le_iInf₂ fun b ⟨hb, hconj⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  rcases isConjugateOn_iff.mp hconj with ⟨_, _, _, V₀, hV₀, hV₀0, hV₀b, r, hr, hV₀r⟩
  have hγ : IsGeodesicCurveOn I γ (Icc 0 b) := hV₀.isGeodesicCurveOn
  have h0_mem : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hb_mem : b ∈ Icc 0 b := right_mem_Icc.mpr hb.le
  let V : endpointJacobiFieldSpace hγ 0 b :=
    ⟨hV₀.toJacobiFieldSpace, by
      rw [mem_endpointJacobiFieldSpace]
      exact ⟨by simpa [h0_mem] using hV₀0, by simpa [hb_mem] using hV₀b⟩⟩
  let W : ∀ t, TangentSpace I (γ t) := V.val.val
  have hW : IsJacobiFieldOn I γ W (Icc 0 b) := isJacobiFieldOn_of_mem_jacobiFieldSpace V.val
  have hW0 : W 0 = 0 := ((mem_endpointJacobiFieldSpace hγ V.val).mp V.property).1
  have hWb : W b = 0 := ((mem_endpointJacobiFieldSpace hγ V.val).mp V.property).2
  have hWr : W r ≠ 0 := by
    change hV₀.toJacobiFieldSpace.val r ≠ 0
    rw [hV₀.toJacobiFieldSpace_apply hr]
    exact hV₀r
  have hr_pos : 0 < r := hr.1.lt_of_ne' fun h0 ↦ hWr (by subst h0; exact hW0)
  have hγ0 : γ 0 = p := by simp [γ]
  have hvel0 : curveVelocityWithin I γ (Icc 0 b) 0 = v := by
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hb 0 h0_mem)
      ((contMDiffAt_riemannianExp_smul_zero p v).mdifferentiableAt (by simp)
        |>.mdifferentiableWithinAt),
      curveVelocityWithin_univ]
    exact curveVelocity_riemannianExp_smul_zero p v
  have hnorm0 : ‖curveVelocityWithin I γ (Icc 0 b) 0‖ = 1 := by
    have htr : ∀ {x : M} (hx : x = p) (u : TangentSpace I x) (w : TangentSpace I p),
        u = w → ‖u‖ = ‖w‖ := fun hx u w h ↦ by subst hx; rw [h]
    rw [htr hγ0 _ v hvel0, hv]
  have hspeed : ∀ t ∈ Icc 0 b, ‖curveVelocityWithin I γ (Icc 0 b) t‖ = 1 := fun t ht ↦ by
    rw [← hγ.norm_curveVelocityWithin_eq isPreconnected_Icc h0_mem ht, hnorm0]
  have horth : ∀ t ∈ Icc 0 b, ⟪W t, curveVelocityWithin I γ (Icc 0 b) t⟫_ℝ = 0 := fun t ht ↦
    inner_endpointJacobiFieldSpace_velocity_eq_zero V isPreconnected_Icc h0_mem hb_mem hb.ne ht
  have hcurv : ∀ t ∈ Ioo 0 b,
      ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (W t)
        (curveVelocityWithin I γ (Icc 0 b) t) (curveVelocityWithin I γ (Icc 0 b) t), W t⟫_ℝ ≤
        κ * ‖W t‖ ^ 2 := fun t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    have hc := ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
      (isMetricCompatible_leviCivitaConnection I) (γ t) κ).mp (hK (γ t))
      (W t) (curveVelocityWithin I γ (Icc 0 b) t)
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hspeed t htI, horth t htI] at hc
    simpa [one_pow, mul_one, zero_pow two_ne_zero, sub_zero] using hc
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsin_pos : ∀ t ∈ Ioc 0 b, 0 < curvatureSine κ t := fun t ht ↦ by
    rw [curvatureSine_of_pos hκ]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hsqrt_pos ht.1)
      ((lt_div_iff₀' hsqrt_pos).mp (ht.2.trans_lt hlt))) hsqrt_pos
  have hcomp : ∀ t ∈ Ioc 0 b,
      curvatureCotangent κ t * ‖W t‖ ^ 2 ≤
        ⟪alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 b) t, W t⟫_ℝ := fun t ht ↦ by
    simpa only [sub_zero] using hW.curvatureCotangent_mul_norm_sq_le_inner_alongCurveWithin_self
      (a := 0) (b := t) (κ := κ) ht.1.le (Icc_subset_Icc_right ht.2) hW0
      (fun _ ↦ by simpa only [sub_zero] using ht.2.trans_lt hlt)
      (fun u hu ↦ hcurv u ⟨hu.1, hu.2.trans_le ht.2⟩)
  let f : ℝ → ℝ := fun t ↦ ‖W t‖ ^ 2 / curvatureSine κ t ^ 2
  have hf_deriv : ∀ t ∈ Ioc 0 b,
      HasDerivWithinAt f
        (2 * (⟪alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 b) t, W t⟫_ℝ -
          curvatureCotangent κ t * ‖W t‖ ^ 2) / curvatureSine κ t ^ 2)
        (Ioc 0 b) t := fun t ht ↦ by
    have hst : curvatureSine κ t ≠ 0 := (hsin_pos t ht).ne'
    have hnum := (hW.hasDerivWithinAt_norm_sq (Ioc_subset_Icc_self ht)).mono Ioc_subset_Icc_self
    have hden : HasDerivWithinAt (fun s ↦ curvatureSine κ s ^ 2)
        (2 * curvatureSine κ t * curvatureCosine κ t) (Ioc 0 b) t := by
      convert ((hasDerivAt_curvatureSine κ t).fun_pow 2).hasDerivWithinAt using 1
      ring
    refine (hnum.div hden (pow_ne_zero 2 hst)).congr_deriv ?_
    rw [curvatureCotangent_def]
    field_simp [hst]
  have hf_mono : MonotoneOn f (Ioc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 b)
      (fun t ht ↦ (hf_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ div_nonneg (mul_nonneg two_pos.le
        (sub_nonneg.mpr (hcomp t (interior_subset ht)))) (sq_nonneg _))
  have hfr_le : f r ≤ f b := hf_mono ⟨hr_pos, hr.2⟩ (right_mem_Ioc.mpr hb) hr.2
  have hfb : f b = 0 := by simp [f, hWb]
  have hfr_pos : 0 < f r :=
    div_pos (pow_pos (norm_pos_iff.mpr hWr) 2) (pow_pos (hsin_pos r ⟨hr_pos, hr.2⟩) 2)
  linarith

/-- **Rauch conjugate-radius lower bound**: on a boundaryless smooth Riemannian manifold whose
sectional curvature is bounded above by `κ > 0`, the conjugate radius satisfies
`ENNReal.ofReal (Real.pi / Real.sqrt κ) ≤ conjugateRadius I M`. -/
theorem conjugateRadius_ge_pi_div_sqrt_of_sectionalCurvature_le [I.Boundaryless] {κ : ℝ}
    (hκ : 0 < κ)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ κ) :
    ENNReal.ofReal (Real.pi / Real.sqrt κ) ≤ conjugateRadius I M := by
  rw [conjugateRadius_def]
  exact le_iInf₂ fun p v ↦
    firstConjugateTime_ge_pi_div_sqrt_of_sectionalCurvature_le hκ hK p
      (mem_sphere_zero_iff_norm.mp v.property)

/-- Under nonpositive sectional curvature, no positive time along any radial geodesic is conjugate
to `0`, so `firstConjugateTime I M p v = ⊤`. -/
theorem firstConjugateTime_eq_top_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    (p : M) (v : TangentSpace I p) :
    firstConjugateTime I M p v = ⊤ := by
  rw [firstConjugateTime_def, iInf₂_eq_top]
  intro t ⟨_, hconj⟩
  exact absurd hconj (not_isConjugateOn_of_sectionalCurvature_nonpos isPreconnected_Icc
    fun r _ u w hli ↦ hK _ u w hli)

/-- **Cartan–Hadamard conjugate-radius theorem**: on a smooth Riemannian manifold of nonpositive
sectional curvature, there are no conjugate points along any geodesic, so
`conjugateRadius I M = ⊤`. -/
theorem conjugateRadius_eq_top_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ 0) :
    conjugateRadius I M = ⊤ := by
  rw [conjugateRadius_def, iInf₂_eq_top]
  exact fun p v ↦ firstConjugateTime_eq_top_of_sectionalCurvature_nonpos hK p v.val

end ConjugateRadiusBounds

/-! ### 2. Isometry invariance of cut time and injectivity radius -/

section IsometryInvariance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]

private theorem cutTime_le_of_riemannianIsometry (Φ : RiemannianIsometry I J M N) (p : M)
    (v : TangentSpace I p) :
    cutTime I M p v ≤ cutTime J N (Φ p) (mfderiv I J Φ p v) := by
  refine le_of_forall_lt fun c hc ↦ ?_
  have hne : c ≠ ⊤ := ne_top_of_lt hc
  have hlt : ENNReal.ofReal c.toReal < cutTime I M p v := by rwa [ENNReal.ofReal_toReal hne]
  obtain ⟨t', hct', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime ENNReal.toReal_nonneg hlt
  have ht'_pos : 0 < t' := ENNReal.toReal_nonneg.trans_lt hct'
  have hmin' : dist (Φ p) (riemannianExp J N (Φ p) (t' • mfderiv I J Φ p v)) = t' := by
    rw [← map_smul, Φ.riemannianExp_mfderiv, IsometryClass.dist_eq Φ, hmin]
  exact ((ENNReal.ofReal_toReal hne).symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff ht'_pos).mpr hct')).trans_le
    (le_cutTime_of_dist_eq ht'_pos.le hmin')

/-- A smooth Riemannian isometry preserves cut times along radial geodesics:
`cutTime J N (Φ p) (mfderiv I J Φ p v) = cutTime I M p v`. -/
theorem cutTime_eq_of_riemannianIsometry (Φ : RiemannianIsometry I J M N) (p : M)
    (v : TangentSpace I p) :
    cutTime J N (Φ p) (mfderiv I J Φ p v) = cutTime I M p v := by
  refine le_antisymm ?_ (cutTime_le_of_riemannianIsometry Φ p v)
  have hback := cutTime_le_of_riemannianIsometry Φ.symm (Φ p) (mfderiv I J Φ p v)
  have hsymm_v : mfderiv J I Φ.symm (Φ p) (mfderiv I J Φ p v) = v := by
    have hcomp := mfderiv_comp_apply p (Φ.symm.mdifferentiableAt (Φ p)) (Φ.mdifferentiableAt p) v
    have hfun : (Φ.symm : N → M) ∘ Φ = id := funext Φ.symm_apply_apply
    rw [hfun, mfderiv_id] at hcomp
    exact hcomp.symm
  have hcast : ∀ {q : M} (hq : q = p) (w : TangentSpace I q) (w' : TangentSpace I p),
      w = w' → cutTime I M q w = cutTime I M p w' := fun hq w w' h ↦ by subst hq; rw [h]
  rwa [hcast (Φ.symm_apply_apply p) _ v hsymm_v] at hback

/-- A smooth Riemannian isometry preserves the pointwise injectivity radius:
`injectivityRadiusAt J N (Φ p) = injectivityRadiusAt I M p`. -/
theorem injectivityRadiusAt_eq_of_riemannianIsometry (Φ : RiemannianIsometry I J M N) (p : M) :
    injectivityRadiusAt J N (Φ p) = injectivityRadiusAt I M p := by
  refine le_antisymm ?_ ?_
  · rw [injectivityRadiusAt_def]
    refine le_iInf fun v ↦ ?_
    have hv : ‖mfderiv I J Φ p v.val‖ = 1 := by
      rw [Φ.norm_mfderiv, mem_sphere_zero_iff_norm.mp v.property]
    rw [← cutTime_eq_of_riemannianIsometry Φ p v.val]
    exact injectivityRadiusAt_le_cutTime (Φ p) hv
  · rw [injectivityRadiusAt_def]
    refine le_iInf fun w ↦ ?_
    obtain ⟨v, hv_eq⟩ := Φ.mfderiv_surjective p w.val
    have hv : ‖v‖ = 1 := by
      rw [← Φ.norm_mfderiv p v, hv_eq, mem_sphere_zero_iff_norm.mp w.property]
    rw [← hv_eq, cutTime_eq_of_riemannianIsometry Φ p v]
    exact injectivityRadiusAt_le_cutTime p hv

/-- A smooth Riemannian isometry preserves the global injectivity radius:
`injectivityRadius J N = injectivityRadius I M`. -/
theorem injectivityRadius_eq_of_riemannianIsometry (Φ : RiemannianIsometry I J M N) :
    injectivityRadius J N = injectivityRadius I M := by
  refine le_antisymm ?_ ?_
  · rw [injectivityRadius_def]
    refine le_iInf fun p ↦ ?_
    rw [← injectivityRadiusAt_eq_of_riemannianIsometry Φ p]
    exact injectivityRadius_le_injectivityRadiusAt (Φ p)
  · rw [injectivityRadius_def]
    refine le_iInf fun q ↦ ?_
    rw [← Φ.apply_symm_apply q, injectivityRadiusAt_eq_of_riemannianIsometry Φ (Φ.symm q)]
    exact injectivityRadius_le_injectivityRadiusAt (Φ.symm q)

end IsometryInvariance

/-! ### 3. Klingenberg's geodesic-loop lemma -/

section KlingenbergGeodesicLoop

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- If `d(exp_p)_u` is injective at `u ∈ expDomain I M p`, then the variable-base map
`(x, w) ↦ (x, exp_x w)` from `TM` to `M × M` is a smooth local diffeomorphism at `⟨p, u⟩`. -/
private theorem isLocalDiffeomorphAt_prodMk_proj_riemannianExp_of_injective_mfderiv
    {p : M} {u : TangentSpace I p} (hu : u ∈ expDomain I M p)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u)) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) ⟨p, u⟩ := by
  set F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.snd)
  set z₀ : TangentBundle I M := ⟨p, u⟩
  have hFd : MDifferentiableAt I.tangent (I.prod I) F z₀ :=
    ((contMDiffOn_prodMk_proj_riemannianExp z₀ hu).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hu)).mdifferentiableAt (by simp)
  have hπd : MDifferentiableAt I.tangent I (π E (TangentSpace I)) z₀ :=
    (Bundle.contMDiff_proj (n := 1) (TangentSpace I) z₀).mdifferentiableAt one_ne_zero
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u :=
    ((contMDiffOn_riemannianExp p).contMDiffAt ((isOpen_expDomain p).mem_nhds hu)).mdifferentiableAt
      (by simp)
  let ι : TangentSpace I p → TangentBundle I M := TotalSpace.mk p
  have hιd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I.tangent ι u :=
    ((contMDiff_totalSpaceMk (n := 1) p).mdifferentiable one_ne_zero) u
  have hFinj : Function.Injective (mfderiv I.tangent (I.prod I) F z₀) := by
    refine (injective_iff_map_eq_zero _).mpr fun ξ hξ ↦ ?_
    have hfst : mfderiv I.tangent I (π E (TangentSpace I)) z₀ ξ = 0 := by
      have hcomp := mfderiv_comp_apply z₀ (mdifferentiableAt_fst (I := I) (I' := I) (x := F z₀))
        hFd ξ
      have hfun : Prod.fst ∘ F = π E (TangentSpace I) := rfl
      rw [hfun, hξ, map_zero] at hcomp
      exact hcomp
    let L : TangentSpace 𝓘(ℝ, TangentSpace I p) u →ₗ[ℝ] TangentSpace I.tangent z₀ :=
      (mfderiv 𝓘(ℝ, TangentSpace I p) I.tangent ι u).toLinearMap
    let P : TangentSpace I.tangent z₀ →ₗ[ℝ] TangentSpace I p :=
      (mfderiv I.tangent I (π E (TangentSpace I)) z₀).toLinearMap
    have hL_le : LinearMap.range L ≤ LinearMap.ker P := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have hcomp := mfderiv_comp_apply u hπd hιd w
      have hfun : π E (TangentSpace I) ∘ ι = fun _ ↦ p := rfl
      rw [hfun, mfderiv_const] at hcomp
      exact hcomp.symm.trans (zero_apply w)
    have hLinj : Function.Injective L := injective_mfderiv_totalSpaceMk p u
    have hPsurj : Function.Surjective P := Bundle.mfderiv_proj_surjective z₀
    have hdim_range : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ E := by
      rw [LinearMap.finrank_range_of_inj hLinj]
      exact TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, TangentSpace I p)) u
    have hdim_ker : Module.finrank ℝ (LinearMap.ker P) = Module.finrank ℝ E := by
      have h_rn := LinearMap.finrank_range_add_finrank_ker P
      have h_rng : Module.finrank ℝ (LinearMap.range P) = Module.finrank ℝ E := by
        rw [LinearMap.range_eq_top.mpr hPsurj, finrank_top]
        exact TauCeti.finrank_tangentSpace (I := I) p
      have h_dom : Module.finrank ℝ (TangentSpace I.tangent z₀) =
          Module.finrank ℝ E + Module.finrank ℝ E := by
        change Module.finrank ℝ (E × E) = _
        rw [Module.finrank_prod]
      omega
    have hrange_eq : LinearMap.range L = LinearMap.ker P :=
      Submodule.eq_of_le_of_finrank_eq hL_le (hdim_range.trans hdim_ker.symm)
    have hξ_mem : ξ ∈ LinearMap.range L := hrange_eq ▸ (LinearMap.mem_ker.mpr hfst)
    obtain ⟨w, rfl⟩ := hξ_mem
    have hcomp := mfderiv_comp_apply u hFd hιd w
    have hfun : F ∘ ι = fun y ↦ (p, riemannianExp I M p y) := rfl
    rw [hfun, mfderiv_prodMk mdifferentiableAt_const hexp_d, mfderiv_const] at hcomp
    have h1 := ((ContinuousLinearMap.prod_apply _ _ w).symm.trans hcomp).trans hξ
    have hw0 : w = 0 := hinj ((congrArg Prod.snd h1).trans (map_zero _).symm)
    rw [hw0, map_zero]
  exact isLocalDiffeomorphAt_of_injective_mfderiv contMDiffOn_prodMk_proj_riemannianExp
    isOpen_setOfPred_mem_expDomain hu BoundarylessManifold.isInteriorPoint (by simp) hFinj rfl

/-- On a complete boundaryless smooth Riemannian manifold, if the cut time `t` along a unit-speed
radial geodesic from `p` in direction `v` is strictly less than the first conjugate time, then
there is a second unit vector `w ≠ v` at `p` with `exp_p (t • w) = exp_p (t • v)`. -/
private theorem exists_distinct_unit_exp_eq_of_cutTime_lt_firstConjugateTime [CompleteSpace M]
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht_cut : ENNReal.ofReal t = cutTime I M p v)
    (ht_conj : ENNReal.ofReal t < firstConjugateTime I M p v) :
    ∃ w : TangentSpace I p, ‖w‖ = 1 ∧ w ≠ v ∧
      riemannianExp I M p (t • w) = riemannianExp I M p (t • v) := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hexp_cont : Continuous (riemannianExp I M p) := by
    rw [← continuousOn_univ, ← hexp_univ]
    exact (contMDiffOn_riemannianExp p).continuousOn
  have hinj_mf := injective_mfderiv_riemannianExp_of_lt_firstConjugateTime ht
    (hexp_univ ▸ mem_univ _) ht_conj
  have hloc := isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
    (hexp_univ ▸ mem_univ _) hinj_mf
  obtain ⟨U, hU_nhds, hU_inj⟩ := hloc.exists_mem_nhds_injOn
  let s : ℕ → ℝ := fun m ↦ t + 1 / ((m : ℝ) + 1)
  have hs_gt : ∀ m : ℕ, t < s m := fun m ↦ by
    dsimp [s]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hs_le : ∀ m : ℕ, s m ≤ t + 1 := fun m ↦ by
    dsimp [s]
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    simpa [s] using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdist_lt : ∀ m : ℕ, dist p (riemannianExp I M p (s m • v)) < s m := fun m ↦ by
    have hle : dist p (riemannianExp I M p (s m • v)) ≤ s m := by
      simpa [norm_smul, Real.norm_of_nonneg (ht.le.trans (hs_gt m).le), hv] using
        dist_riemannianExp_le p (s m • v)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h1 := le_cutTime_of_dist_eq (ht.le.trans (hs_gt m).le) heq
    rw [← ht_cut] at h1
    exact (hs_gt m).not_ge ((ENNReal.ofReal_le_ofReal_iff ht.le).mp h1)
  choose u hu_exp hu_norm using fun m : ℕ ↦
    exists_riemannianExp_eq_and_norm_eq_dist hexp_univ (riemannianExp I M p (s m • v))
  have hu_mem : ∀ m : ℕ, u m ∈ closedBall (0 : TangentSpace I p) (t + 1) := fun m ↦ by
    rw [mem_closedBall_zero_iff, hu_norm m]
    exact (hdist_lt m).le.trans (hs_le m)
  obtain ⟨u₀, _, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_closedBall (0 : TangentSpace I p) (t + 1)).tendsto_subseq hu_mem
  have hsv_tend : Tendsto (fun m ↦ s (φ m) • v) atTop (𝓝 (t • v)) :=
    (hs_tend.comp hφ_mono.tendsto_atTop).smul_const v
  have hexp_eq : riemannianExp I M p u₀ = riemannianExp I M p (t • v) :=
    tendsto_nhds_unique (hexp_cont.continuousAt.tendsto.comp hu_tend)
      ((hexp_cont.continuousAt.tendsto.comp hsv_tend).congr fun m ↦ (hu_exp (φ m)).symm)
  have hu₀_le : ‖u₀‖ ≤ t :=
    le_of_tendsto_of_tendsto (continuous_norm.continuousAt.tendsto.comp hu_tend)
      (hs_tend.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun m ↦ by
        dsimp only [Function.comp_apply]
        rw [hu_norm (φ m)]
        exact (hdist_lt (φ m)).le)
  have hu₀_ge : t ≤ ‖u₀‖ := by
    calc t = dist p (riemannianExp I M p (t • v)) :=
          (dist_riemannianExp_eq_of_le_cutTime hv ht.le ht_cut.le).symm
      _ = dist p (riemannianExp I M p u₀) := by rw [hexp_eq]
      _ ≤ ‖u₀‖ := dist_riemannianExp_le p u₀
  have hu₀_norm : ‖u₀‖ = t := le_antisymm hu₀_le hu₀_ge
  have hu₀_ne : u₀ ≠ t • v := by
    intro h_eq
    rw [h_eq] at hu_tend
    obtain ⟨m, hm1, hm2⟩ := ((hu_tend.eventually hU_nhds).and (hsv_tend.eventually hU_nhds)).exists
    have hsame : u (φ m) = s (φ m) • v := hU_inj hm1 hm2 (hu_exp (φ m))
    have hns := congrArg norm hsame
    rw [hu_norm (φ m), norm_smul, Real.norm_of_nonneg (ht.le.trans (hs_gt (φ m)).le), hv,
      mul_one] at hns
    exact (hdist_lt (φ m)).ne hns
  refine ⟨t⁻¹ • u₀, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), hu₀_norm, inv_mul_cancel₀ ht.ne']
  · intro h_eq
    apply hu₀_ne
    calc u₀ = t • (t⁻¹ • u₀) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      _ = t • v := by rw [h_eq]
  · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, hexp_eq]

/-- On a compact boundaryless smooth Riemannian manifold with `injectivityRadius < conjugateRadius`,
there exist a base point `p` and two distinct unit tangent vectors `v ≠ w` at `p` whose geodesics
meet at distance `r = (injectivityRadius I M).toReal`. -/
private theorem exists_distinct_unit_exp_eq_at_injectivityRadius [CompactSpace M]
    (hlt : injectivityRadius I M < conjugateRadius I M) :
    ∃ (p : M) (v w : TangentSpace I p), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ v ≠ w ∧
      riemannianExp I M p ((injectivityRadius I M).toReal • v) =
        riemannianExp I M p ((injectivityRadius I M).toReal • w) := by
  set r : ℝ := (injectivityRadius I M).toReal
  have hr_pos_enn : 0 < injectivityRadius I M := injectivityRadius_pos_of_compactSpace
  have hr_ne_top : injectivityRadius I M ≠ ⊤ := ne_top_of_lt hlt
  have hr_pos : 0 < r := ENNReal.toReal_pos hr_pos_enn.ne' hr_ne_top
  have hr_ofReal : ENNReal.ofReal r = injectivityRadius I M := ENNReal.ofReal_toReal hr_ne_top
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ENNReal.ofReal (r + δ₀) < conjugateRadius I M := by
    by_cases htop : conjugateRadius I M = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hrc : r < (conjugateRadius I M).toReal :=
        (ENNReal.toReal_lt_toReal hr_ne_top htop).mpr hlt
      refine ⟨((conjugateRadius I M).toReal - r) / 2, by linarith, ?_⟩
      calc ENNReal.ofReal (r + ((conjugateRadius I M).toReal - r) / 2)
          < ENNReal.ofReal (conjugateRadius I M).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        _ = conjugateRadius I M := ENNReal.ofReal_toReal htop
  have hseq : ∀ k : ℕ, ∃ (p : M) (v : TangentSpace I p),
      ‖v‖ = 1 ∧ cutTime I M p v < ENNReal.ofReal (r + δ₀ / ((k : ℝ) + 1)) := fun k ↦ by
    have hk_pos : 0 < δ₀ / ((k : ℝ) + 1) := by positivity
    have hlt_k : injectivityRadius I M < ENNReal.ofReal (r + δ₀ / ((k : ℝ) + 1)) := by
      rw [← hr_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [injectivityRadius_def, iInf_lt_iff] at hlt_k
    obtain ⟨p, hp⟩ := hlt_k
    rw [injectivityRadiusAt_def, iInf_lt_iff] at hp
    obtain ⟨v, hv⟩ := hp
    exact ⟨p, v.val, mem_sphere_zero_iff_norm.mp v.property, hv⟩
  choose p_seq v_seq hv_norm hv_cut using hseq
  let t_seq : ℕ → ℝ := fun k ↦ (cutTime I M (p_seq k) (v_seq k)).toReal
  have ht_lt_conj : ∀ k : ℕ, cutTime I M (p_seq k) (v_seq k) < conjugateRadius I M := fun k ↦ by
    have hle : r + δ₀ / ((k : ℝ) + 1) ≤ r + δ₀ := by
      have h1 : δ₀ / ((k : ℝ) + 1) ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
      linarith
    exact (hv_cut k).trans_le ((ENNReal.ofReal_le_ofReal hle).trans hδ₀_lt.le)
  have ht_ne_top : ∀ k : ℕ, cutTime I M (p_seq k) (v_seq k) ≠ ⊤ :=
    fun k ↦ ne_top_of_lt (ht_lt_conj k)
  have ht_ofReal : ∀ k : ℕ, ENNReal.ofReal (t_seq k) = cutTime I M (p_seq k) (v_seq k) :=
    fun k ↦ ENNReal.ofReal_toReal (ht_ne_top k)
  have ht_ge_r : ∀ k : ℕ, r ≤ t_seq k := fun k ↦
    (ENNReal.toReal_le_toReal hr_ne_top (ht_ne_top k)).mpr
      (injectivityRadius_le_cutTime (p_seq k) (hv_norm k))
  have ht_pos : ∀ k : ℕ, 0 < t_seq k := fun k ↦ hr_pos.trans_le (ht_ge_r k)
  have ht_tend : Tendsto t_seq atTop (𝓝 r) := by
    have hupper : Tendsto (fun k : ℕ ↦ r + δ₀ / ((k : ℝ) + 1)) atTop (𝓝 r) := by
      simpa [div_eq_mul_inv, add_zero] using (tendsto_const_nhds (x := r)).add
        ((tendsto_const_nhds (x := δ₀)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ht_ge_r fun k ↦ ?_
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
      ((ht_ofReal k).trans_lt (hv_cut k))).le
  have hw_ex : ∀ k : ℕ, ∃ w : TangentSpace I (p_seq k),
      ‖w‖ = 1 ∧ w ≠ v_seq k ∧
      riemannianExp I M (p_seq k) (t_seq k • w) =
        riemannianExp I M (p_seq k) (t_seq k • v_seq k) := fun k ↦
    exists_distinct_unit_exp_eq_of_cutTime_lt_firstConjugateTime (hv_norm k) (ht_pos k)
      (ht_ofReal k) ((ht_ofReal k).trans_lt ((ht_lt_conj k).trans_le
        (conjugateRadius_le_firstConjugateTime (p_seq k) (hv_norm k))))
  choose w_seq hw_norm hw_ne hw_exp using hw_ex
  obtain ⟨p, _, φ₁, hφ₁_mono, hp_tend⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).tendsto_subseq (fun k ↦ mem_univ (p_seq k))
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let e := trivializationAt E (TangentSpace I) p
  have hp_base : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  obtain ⟨C, hC_pos, hC_bound⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) p
  have hev : ∀ᶠ k in atTop, p_seq (φ₁ k) ∈ e.baseSet ∧
      ‖e.continuousLinearMapAt ℝ (p_seq (φ₁ k))‖ < C :=
    (hp_tend.eventually (e.open_baseSet.mem_nhds hp_base)).and (hp_tend.eventually hC_bound)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let idx : ℕ → ℕ := fun k ↦ φ₁ (k + N₀)
  have hidx_tend : Tendsto idx atTop atTop :=
    hφ₁_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₀)
  have hp_tend' : Tendsto (fun k ↦ p_seq (idx k)) atTop (𝓝 p) :=
    hp_tend.comp (tendsto_add_atTop_nat N₀)
  have hbase_idx : ∀ k, p_seq (idx k) ∈ e.baseSet := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left _ _)).1
  have hbound_idx : ∀ k, ‖e.continuousLinearMapAt ℝ (p_seq (idx k))‖ < C :=
    fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left _ _)).2
  let ξ_seq : ℕ → E := fun k ↦ e.continuousLinearMapAt ℝ (p_seq (idx k)) (v_seq (idx k))
  let η_seq : ℕ → E := fun k ↦ e.continuousLinearMapAt ℝ (p_seq (idx k)) (w_seq (idx k))
  have hpair_mem : ∀ k, (ξ_seq k, η_seq k) ∈ closedBall (0 : E) C ×ˢ closedBall (0 : E) C :=
    fun k ↦ ⟨mem_closedBall_zero_iff.mpr <| ((e.continuousLinearMapAt ℝ _).le_opNorm _).trans <| by
        rw [hv_norm]; linarith [hbound_idx k],
      mem_closedBall_zero_iff.mpr <| ((e.continuousLinearMapAt ℝ _).le_opNorm _).trans <| by
        rw [hw_norm]; linarith [hbound_idx k]⟩
  obtain ⟨⟨ξ, η⟩, _, φ₂, hφ₂_mono, hξη_tend⟩ :=
    ((isCompact_closedBall (0 : E) C).prod
      (isCompact_closedBall (0 : E) C)).tendsto_subseq hpair_mem
  let j : ℕ → ℕ := fun k ↦ idx (φ₂ k)
  have hj_tend : Tendsto j atTop atTop := hidx_tend.comp hφ₂_mono.tendsto_atTop
  have hp_j : Tendsto (fun k ↦ p_seq (j k)) atTop (𝓝 p) := hp_tend'.comp hφ₂_mono.tendsto_atTop
  have ht_j : Tendsto (fun k ↦ t_seq (j k)) atTop (𝓝 r) := ht_tend.comp hj_tend
  have hξ_j : Tendsto (fun k ↦ ξ_seq (φ₂ k)) atTop (𝓝 ξ) :=
    (continuous_fst.continuousAt.tendsto.comp hξη_tend)
  have hη_j : Tendsto (fun k ↦ η_seq (φ₂ k)) atTop (𝓝 η) :=
    (continuous_snd.continuousAt.tendsto.comp hξη_tend)
  let v : TangentSpace I p := e.symmL ℝ p ξ
  let w : TangentSpace I p := e.symmL ℝ p η
  have hsymm_cont : ContinuousAt e.toOpenPartialHomeomorph.symm (p, ξ) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (e.open_target.mem_nhds (by rw [e.target_eq]; exact ⟨hp_base, mem_univ _⟩))
  have hsymm_cont' : ContinuousAt e.toOpenPartialHomeomorph.symm (p, η) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (e.open_target.mem_nhds (by rw [e.target_eq]; exact ⟨hp_base, mem_univ _⟩))
  have hsymm_eq : ∀ (x : M) (hx : x ∈ e.baseSet) (u : TangentSpace I x),
      e.toOpenPartialHomeomorph.symm (x, e.continuousLinearMapAt ℝ x u) =
        (⟨x, u⟩ : TangentBundle I M) := fun x hx u ↦ by
    have h1 : e ⟨x, u⟩ = (x, e.continuousLinearMapAt ℝ x u) := by
      rw [e.apply_eq_prod_continuousLinearEquivAt ℝ x hx u,
        congrFun (e.coe_continuousLinearEquivAt_eq hx) u]
    rw [← h1]
    exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.mpr hx)
  have hsymm_at : ∀ y : E, e.toOpenPartialHomeomorph.symm (p, y) =
      (⟨p, e.symmL ℝ p y⟩ : TangentBundle I M) := fun y ↦ by
    have h1 := hsymm_eq p hp_base (e.symmL ℝ p y)
    rwa [e.continuousLinearMapAt_symmL hp_base y] at h1
  have hv_tend : Tendsto (fun k ↦ (⟨p_seq (j k), v_seq (j k)⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, v⟩) := by
    have h1 := hsymm_cont.tendsto.comp (hp_j.prodMk_nhds hξ_j)
    rw [hsymm_at ξ] at h1
    exact h1.congr fun k ↦ hsymm_eq (p_seq (j k)) (hbase_idx (φ₂ k)) (v_seq (j k))
  have hw_tend : Tendsto (fun k ↦ (⟨p_seq (j k), w_seq (j k)⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, w⟩) := by
    have h1 := hsymm_cont'.tendsto.comp (hp_j.prodMk_nhds hη_j)
    rw [hsymm_at η] at h1
    exact h1.congr fun k ↦ hsymm_eq (p_seq (j k)) (hbase_idx (φ₂ k)) (w_seq (j k))
  have hv_norm_p : ‖v‖ = 1 :=
    tendsto_nhds_unique ((TauCeti.continuous_norm_bundle E (TangentSpace I)).continuousAt.tendsto
      |>.comp hv_tend) ((tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (hv_norm (j k)).symm)
  have hw_norm_p : ‖w‖ = 1 :=
    tendsto_nhds_unique ((TauCeti.continuous_norm_bundle E (TangentSpace I)).continuousAt.tendsto
      |>.comp hw_tend) ((tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (hw_norm (j k)).symm)
  have htv_tend : Tendsto (fun k ↦ (⟨p_seq (j k), t_seq (j k) • v_seq (j k)⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, r • v⟩) := by
    have hsymm_r : ContinuousAt e.toOpenPartialHomeomorph.symm (p, r • ξ) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
        (e.open_target.mem_nhds (by rw [e.target_eq]; exact ⟨hp_base, mem_univ _⟩))
    have h1 := hsymm_r.tendsto.comp (hp_j.prodMk_nhds (ht_j.smul hξ_j))
    rw [hsymm_at (r • ξ), map_smul] at h1
    exact h1.congr fun k ↦ by
      have h2 := hsymm_eq (p_seq (j k)) (hbase_idx (φ₂ k)) (t_seq (j k) • v_seq (j k))
      rwa [map_smul] at h2
  have htw_tend : Tendsto (fun k ↦ (⟨p_seq (j k), t_seq (j k) • w_seq (j k)⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, r • w⟩) := by
    have hsymm_r : ContinuousAt e.toOpenPartialHomeomorph.symm (p, r • η) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
        (e.open_target.mem_nhds (by rw [e.target_eq]; exact ⟨hp_base, mem_univ _⟩))
    have h1 := hsymm_r.tendsto.comp (hp_j.prodMk_nhds (ht_j.smul hη_j))
    rw [hsymm_at (r • η), map_smul] at h1
    exact h1.congr fun k ↦ by
      have h2 := hsymm_eq (p_seq (j k)) (hbase_idx (φ₂ k)) (t_seq (j k) • w_seq (j k))
      rwa [map_smul] at h2
  have hexp_tb_cont : Continuous (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) := by
    rw [← continuousOn_univ]
    refine contMDiffOn_riemannianExp_tangentBundle.continuousOn.mono fun z _ ↦ ?_
    rw [mem_ofPred_eq, expDomain_eq_univ_of_completeSpace (I := I) z.proj]
    exact mem_univ _
  have hexp_vw : riemannianExp I M p (r • v) = riemannianExp I M p (r • w) :=
    tendsto_nhds_unique (hexp_tb_cont.continuousAt.tendsto.comp htv_tend)
      ((hexp_tb_cont.continuousAt.tendsto.comp htw_tend).congr fun k ↦ hw_exp (j k))
  have hvw_ne : v ≠ w := by
    intro h_eq
    rw [← h_eq] at htw_tend
    have hinj_exp : Function.Injective
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)) :=
      injective_mfderiv_riemannianExp_of_lt_firstConjugateTime hr_pos
        (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _)
        (hr_ofReal.trans_lt (hlt.trans_le (conjugateRadius_le_firstConjugateTime p hv_norm_p)))
    have hloc := isLocalDiffeomorphAt_prodMk_proj_riemannianExp_of_injective_mfderiv
      (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _) hinj_exp
    obtain ⟨U, hU_nhds, hU_inj⟩ := hloc.exists_mem_nhds_injOn
    obtain ⟨k, hk1, hk2⟩ := ((htv_tend.eventually hU_nhds).and (htw_tend.eventually hU_nhds)).exists
    have hpair : (p_seq (j k), riemannianExp I M (p_seq (j k)) (t_seq (j k) • v_seq (j k))) =
        (p_seq (j k), riemannianExp I M (p_seq (j k)) (t_seq (j k) • w_seq (j k))) :=
      Prod.ext rfl (hw_exp (j k)).symm
    have hsame := TotalSpace.mk_inj.mp (hU_inj hk1 hk2 hpair)
    have hvw_k : v_seq (j k) = w_seq (j k) := smul_right_injective _ (ht_pos (j k)).ne' hsame
    exact hw_ne (j k) hvw_k.symm
  exact ⟨p, v, w, hv_norm_p, hw_norm_p, hvw_ne, hexp_vw⟩

/-- First-variation shrinking lemma: if `exp_p (r • z) = q` with `0 < r < conjugateRadius I M`
and `u ∈ T_q M` forms an obtuse angle with the arrival velocity `γ'(r)` of `γ(t) = exp_p (t • z)`,
then the local inverse `ψ` of `exp_p` near `(r • z, q)` sends `exp_q (s • u)` into
`Metric.ball 0 r` for all sufficiently small `s > 0`. -/
private theorem exists_localInverse_norm_lt_of_inner_velocity_neg [CompleteSpace M]
    {p : M} {z : TangentSpace I p} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 < r)
    (hr_conj : ENNReal.ofReal r < conjugateRadius I M) {q : M}
    (hq : riemannianExp I M p (r • z) = q) (u : TangentSpace I q)
    (hu_neg : ⟪u, hq ▸ curveVelocity I (fun t ↦ riemannianExp I M p (t • z)) r⟫_ℝ < 0) :
    ∃ ψ : M → TangentSpace I p, ContinuousAt ψ q ∧ ψ q = r • z ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0,
        riemannianExp I M p (ψ (riemannianExp I M q (s • u))) = riemannianExp I M q (s • u) ∧
        ‖ψ (riemannianExp I M q (s • u))‖ < r := by
  subst hq
  have hexp_p_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hexp_q_univ : expDomain I M (riemannianExp I M p (r • z)) = univ :=
    expDomain_eq_univ_of_completeSpace (I := I) _
  have hinj := injective_mfderiv_riemannianExp_of_lt_firstConjugateTime hr
    (hexp_p_univ ▸ mem_univ _) (hr_conj.trans_le (conjugateRadius_le_firstConjugateTime p hz))
  have hloc := isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
    (hexp_p_univ ▸ mem_univ _) hinj
  let ψ : M → TangentSpace I p := hloc.localInverse
  let q := riemannianExp I M p (r • z)
  have hψ_loc : IsLocalDiffeomorphAt I 𝓘(ℝ, TangentSpace I p) ∞ ψ q :=
    hloc.localInverse_isLocalDiffeomorphAt
  have hψ_smooth : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞ ψ q := hψ_loc.contMDiffAt
  have hψ_q : ψ q = r • z := hloc.localInverse_left_inv hloc.localInverse_mem_target
  let α : ℝ → M := fun s ↦ riemannianExp I M q (s • u)
  have hα_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ α :=
    (contMDiffOn_univ.mp (hexp_q_univ ▸ contMDiffOn_riemannianExp q)).comp
      (contMDiff_id.smul contMDiff_const)
  have hα0 : α 0 = q := by simp [α]
  have hψα_smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (ψ ∘ α) 0 :=
    hψ_smooth.comp_of_eq hα_smooth.contMDiffAt hα0
  have hright_ev : ∀ᶠ s : ℝ in 𝓝 0, riemannianExp I M p (ψ (α s)) = α s := by
    have hsrc : α ⁻¹' hloc.localInverse.source ∈ 𝓝 (0 : ℝ) :=
      hα_smooth.continuous.continuousAt.preimage_mem_nhds
        (hα0.symm ▸ hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)
    filter_upwards [hsrc] with s hs
    exact hloc.localInverse_right_inv hs
  let F : ℝ → ℝ → M := fun s t ↦ riemannianExp I M p (t • ψ (α s))
  have hF_smooth : ∀ t ∈ uIcc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun y : ℝ × ℝ ↦ F y.1 y.2) (0, t) := fun t _ ↦ by
    have hprod : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TangentSpace I p) ∞
        (fun y : ℝ × ℝ ↦ y.2 • ψ (α y.1)) (0, t) :=
      (contDiffAt_snd.smul
        ((contMDiffAt_iff_contDiffAt.mp hψα_smooth).comp (0, t) contDiffAt_fst)).contMDiffAt
    exact ((contMDiffOn_univ.mp (hexp_p_univ ▸ contMDiffOn_riemannianExp p)).contMDiffAt.comp
      (0, t) hprod).of_le (by simp)
  have hderiv := hasDerivAt_energy (I := I) (F := F) (a := 0) (b := 1) hF_smooth
  have hE_eq : ∀ s : ℝ, energy I (F s) 0 1 = ‖ψ (α s)‖ ^ 2 / 2 := fun s ↦ by
    have hgeo_s : geodesicInterval I M p (ψ (α s)) = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hexp_p_univ, preimage_univ]
    have hFs : F s = maximalGeodesic I M p (ψ (α s)) :=
      funext fun t ↦ riemannianExp_smul p (ψ (α s)) t
    rw [hFs, energy_maximalGeodesic (hgeo_s ▸ mem_univ 0) (hgeo_s ▸ mem_univ 1)]
    ring
  have hF0_eq : F 0 = fun t ↦ riemannianExp I M p ((r * t) • z) := funext fun t ↦ by
    simp only [F, hα0, hψ_q, smul_smul, mul_comm]
  have hF0_geo : IsGeodesicCurve I (F 0) := by
    have hgeo_rz : geodesicInterval I M p (r • z) = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hexp_p_univ, preimage_univ]
    have h1 : F 0 = maximalGeodesic I M p (r • z) := funext fun t ↦ by
      simp only [F, hα0, hψ_q, riemannianExp_smul]
    rw [h1, ← isGeodesicCurveOn_univ]
    exact hgeo_rz ▸ (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p)
      (v := r • z)).isGeodesicCurveOn
  have hacc0 : ∀ t : ℝ, acceleration (leviCivitaConnection I M) (F 0) t = 0 := fun t ↦ by
    simpa only [accelerationWithin_univ] using
      ((isGeodesicCurveOn_univ (I := I)).mpr hF0_geo).accelerationWithin_eq_zero t (mem_univ t)
  have hV0 : variationField I F 0 = 0 := by
    rw [variationField_apply]
    have hconst : (fun s ↦ F s 0) = fun _ ↦ p := funext fun s ↦ by simp [F]
    have hF00 : F 0 0 = p := by simp [F]
    have htr : ∀ {x : M} (hx : x = p) (w : TangentSpace I x),
        TotalSpace.mk' E x w = TotalSpace.mk' E p 0 → w = 0 := fun hx w h ↦ by
      subst hx; exact TotalSpace.mk_inj.mp h
    refine htr hF00 _ ?_
    change TotalSpace.mk' E ((fun s ↦ F s 0) 0) (curveVelocity I (fun s ↦ F s 0) 0) = _
    rw [hconst, curveVelocity_const]
  have hF01 : F 0 1 = q := by simp [F, hα0, hψ_q, q]
  have hV1 : variationField I F 1 = hF01.symm ▸ u := by
    have h1 : (fun s ↦ F s 1) =ᶠ[𝓝 0] α := hright_ev.mono fun s hs ↦ by
      simpa only [F, one_smul] using hs
    have hcv := h1.curveVelocity_eq (I := I)
    rw [curveVelocity_riemannianExp_smul_zero] at hcv
    rw [variationField_apply]
    have hcast : ∀ {x : M} (hx : x = q) (w : TangentSpace I x) (w' : TangentSpace I q),
        TotalSpace.mk' E x w = TotalSpace.mk' E q w' → w = hx.symm ▸ w' := fun hx w w' h ↦ by
      subst hx; exact TotalSpace.mk_inj.mp h
    refine hcast hF01 _ u ?_
    exact TotalSpace.ext hF01 (heq_of_eq hcv)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ riemannianExp I M p (t • z)) :=
    (contMDiffOn_univ.mp (hexp_p_univ ▸ contMDiffOn_riemannianExp p)).comp
      (contMDiff_id.smul contMDiff_const)
  have hvel1 : curveVelocity I (F 0) 1 =
      hF01.symm ▸ (r • curveVelocity I (fun t ↦ riemannianExp I M p (t • z)) r) := by
    have hcomp := curveVelocity_comp (I := I)
      (γ := fun t ↦ riemannianExp I M p (t • z)) (φ := fun t : ℝ ↦ r * t)
      (by simpa using (hasDerivAt_id' (1 : ℝ)).const_mul r)
      ((hγ_smooth (r * 1)).mdifferentiableAt (by simp))
    have hcast : ∀ {x : M} (hx : x = q) (w : TangentSpace I x) (w' : TangentSpace I q),
        TotalSpace.mk' E x w = TotalSpace.mk' E q w' → w = hx.symm ▸ w' := fun hx w w' h ↦ by
      subst hx; exact TotalSpace.mk_inj.mp h
    refine hcast hF01 _ _ ?_
    rw [hF0_eq]
    have hfun : (fun t ↦ riemannianExp I M p ((r * t) • z)) =
        (fun t ↦ riemannianExp I M p (t • z)) ∘ (fun t : ℝ ↦ r * t) := rfl
    rw [hfun, hcomp]
    have hr1 : r * (1 : ℝ) = r := mul_one r
    exact TotalSpace.ext (by simp [q, hr1]) (by rw [hr1]; exact HEq.rfl)
  have hinner_eq : ⟪variationField I F 1, curveVelocity I (F 0) 1⟫_ℝ =
      r * ⟪u, curveVelocity I (fun t ↦ riemannianExp I M p (t • z)) r⟫_ℝ := by
    rw [hV1, hvel1]
    have htr : ∀ {x : M} (hx : x = q) (a b : TangentSpace I q),
        ⟪(hx.symm ▸ a : TangentSpace I x), (hx.symm ▸ b : TangentSpace I x)⟫_ℝ = ⟪a, b⟫_ℝ :=
      fun hx a b ↦ by subst hx; rfl
    rw [htr hF01, real_inner_smul_right]
  have hderiv_val : HasDerivAt (fun s ↦ ‖ψ (α s)‖ ^ 2 / 2)
      (r * ⟪u, curveVelocity I (fun t ↦ riemannianExp I M p (t • z)) r⟫_ℝ) 0 := by
    refine (hderiv.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hE_eq s).symm)).congr_deriv ?_
    simp only [hacc0, inner_zero_right, intervalIntegral.integral_zero, hV0, inner_zero_left,
      sub_zero, hinner_eq]
  have hneg : r * ⟪u, curveVelocity I (fun t ↦ riemannianExp I M p (t • z)) r⟫_ℝ < 0 :=
    mul_neg_of_pos_of_neg hr hu_neg
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv_val).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hs ↦ ne_of_gt hs))
  have hlt_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖ψ (α s)‖ < r := by
    filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hs hs_pos
    rw [slope_def_field, sub_zero, hα0, hψ_q, norm_smul, Real.norm_of_nonneg hr.le, hz,
      mul_one] at hs
    have hsq : ‖ψ (α s)‖ ^ 2 < r ^ 2 := by
      have h1 : ‖ψ (α s)‖ ^ 2 / 2 - r ^ 2 / 2 < 0 := (div_neg_iff.mp hs).resolve_left
        (fun h ↦ hs_pos.not_gt h.2) |>.1
      linarith
    nlinarith [norm_nonneg (ψ (α s))]
  refine ⟨ψ, hψ_smooth.continuousAt, hψ_q, ?_⟩
  filter_upwards [hright_ev.filter_mono nhdsWithin_le_nhds, hlt_ev] with s hs1 hs2
  exact ⟨hs1, hs2⟩

/-- **Klingenberg's geodesic-loop lemma**: on a compact boundaryless smooth Riemannian manifold
with `injectivityRadius I M < conjugateRadius I M`, the real injectivity radius
`r = (injectivityRadius I M).toReal` is strictly positive and there exists an all-time smooth
unit-speed geodesic `γ : ℝ → M` closing as a geodesic loop of length `2 * r`, i.e.,
`γ (2 * r) = γ 0`. -/
theorem exists_geodesicLoop_of_injectivityRadius_lt_conjugateRadius [CompactSpace M]
    (hlt : injectivityRadius I M < conjugateRadius I M) :
    0 < (injectivityRadius I M).toReal ∧
      ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ (∀ t : ℝ, ‖curveVelocity I γ t‖ = 1) ∧
        γ (2 * (injectivityRadius I M).toReal) = γ 0 := by
  set r : ℝ := (injectivityRadius I M).toReal
  have hr_pos_enn : 0 < injectivityRadius I M := injectivityRadius_pos_of_compactSpace
  have hr_ne_top : injectivityRadius I M ≠ ⊤ := ne_top_of_lt hlt
  have hr_pos : 0 < r := ENNReal.toReal_pos hr_pos_enn.ne' hr_ne_top
  have hr_ofReal : ENNReal.ofReal r = injectivityRadius I M := ENNReal.ofReal_toReal hr_ne_top
  have hr_conj : ENNReal.ofReal r < conjugateRadius I M := hr_ofReal.trans_lt hlt
  obtain ⟨p, v, w, hv, hw, hvw, hexp_eq⟩ :=
    exists_distinct_unit_exp_eq_at_injectivityRadius hlt
  let γ₁ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  let γ₂ : ℝ → M := fun t ↦ riemannianExp I M p (t • w)
  have hexp_p : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hgeo₁_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_p, preimage_univ]
  have hgeo₂_univ : geodesicInterval I M p w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_p, preimage_univ]
  have hγ₁_max : γ₁ = maximalGeodesic I M p v := funext fun t ↦ riemannianExp_smul p v t
  have hγ₂_max : γ₂ = maximalGeodesic I M p w := funext fun t ↦ riemannianExp_smul p w t
  have hγ₁_geo : IsGeodesicCurve I γ₁ := by
    rw [hγ₁_max, ← isGeodesicCurveOn_univ]
    exact hgeo₁_univ ▸ (isGeodesicCurveOnFrom_maximalGeodesic (I := I) p v).isGeodesicCurveOn
  have hγ₂_geo : IsGeodesicCurve I γ₂ := by
    rw [hγ₂_max, ← isGeodesicCurveOn_univ]
    exact hgeo₂_univ ▸ (isGeodesicCurveOnFrom_maximalGeodesic (I := I) p w).isGeodesicCurveOn
  have hγ₁_unit : ∀ t : ℝ, ‖curveVelocity I γ₁ t‖ = 1 := fun t ↦ by
    rw [hγ₁_max, norm_eq_sqrt_real_inner, inner_curveVelocity_maximalGeodesic_self
      (hgeo₁_univ ▸ mem_univ t), real_inner_self_eq_norm_sq, hv, one_pow, Real.sqrt_one]
  have hγ₂_unit : ∀ t : ℝ, ‖curveVelocity I γ₂ t‖ = 1 := fun t ↦ by
    rw [hγ₂_max, norm_eq_sqrt_real_inner, inner_curveVelocity_maximalGeodesic_self
      (hgeo₂_univ ▸ mem_univ t), real_inner_self_eq_norm_sq, hw, one_pow, Real.sqrt_one]
  let q : M := γ₁ r
  have hq₂ : γ₂ r = q := hexp_eq.symm
  let ξ₁ : TangentSpace I q := curveVelocity I γ₁ r
  let ξ₂ : TangentSpace I q := hq₂ ▸ curveVelocity I γ₂ r
  have hξ₁_norm : ‖ξ₁‖ = 1 := hγ₁_unit r
  have hξ₂_norm : ‖ξ₂‖ = 1 := by
    have hnorm_tr : ∀ {x : M} (hx : x = q) (a : TangentSpace I x),
        ‖(hx ▸ a : TangentSpace I q)‖ = ‖a‖ := fun hx a ↦ by subst hx; rfl
    rw [show ξ₂ = hq₂ ▸ curveVelocity I γ₂ r from rfl, hnorm_tr hq₂, hγ₂_unit r]
  have hsum_zero : ξ₁ + ξ₂ = 0 := by
    by_contra hsum_ne
    let u : TangentSpace I q := -(ξ₁ + ξ₂)
    have hpos_sum : 0 < 1 + ⟪ξ₁, ξ₂⟫_ℝ := by
      have hsq : 0 < ‖ξ₁ + ξ₂‖ ^ 2 := pow_pos (norm_pos_iff.mpr hsum_ne) 2
      rw [norm_add_sq_real, hξ₁_norm, hξ₂_norm] at hsq
      linarith
    have hu₁ : ⟪u, ξ₁⟫_ℝ < 0 := by
      dsimp [u]
      rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hξ₁_norm,
        real_inner_comm ξ₁ ξ₂]
      linarith
    have hu₂ : ⟪u, ξ₂⟫_ℝ < 0 := by
      dsimp [u]
      rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hξ₂_norm]
      linarith
    obtain ⟨ψ₁, hψ₁_cont, hψ₁_q, hψ₁_ev⟩ :=
      exists_localInverse_norm_lt_of_inner_velocity_neg hv hr_pos hr_conj (q := q) rfl u hu₁
    obtain ⟨ψ₂, hψ₂_cont, hψ₂_q, hψ₂_ev⟩ :=
      exists_localInverse_norm_lt_of_inner_velocity_neg hw hr_pos hr_conj hq₂ u hu₂
    let α : ℝ → M := fun s ↦ riemannianExp I M q (s • u)
    have hα_cont : Continuous α :=
      (contMDiffOn_univ.mp (expDomain_eq_univ_of_completeSpace (I := I) q ▸
        contMDiffOn_riemannianExp q)).continuous.comp (continuous_id.smul continuous_const)
    have hα0 : α 0 = q := by simp [α]
    have hne_0 : ψ₁ (α 0) ≠ ψ₂ (α 0) := by
      rw [hα0, hψ₁_q, hψ₂_q]
      exact fun h ↦ hvw (smul_right_injective _ hr_pos.ne' h)
    have hne_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, ψ₁ (α s) ≠ ψ₂ (α s) := by
      have hpair_cont : ContinuousAt (fun s ↦ (ψ₁ (α s), ψ₂ (α s))) 0 :=
        (hψ₁_cont.comp_of_eq hα_cont.continuousAt hα0).prodMk
          (hψ₂_cont.comp_of_eq hα_cont.continuousAt hα0)
      exact (hpair_cont.eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hne_0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, ⟨h1exp, h1norm⟩, ⟨h2exp, h2norm⟩, hne_s⟩ :=
      (hψ₁_ev.and (hψ₂_ev.and hne_ev)).exists
    have hmem_cut : ∀ y : TangentSpace I p, ‖y‖ < r → y ∈ cutDomain I M p := fun y hy ↦ by
      rcases eq_or_ne y 0 with rfl | hy0
      · exact zero_mem_cutDomain p
      · right
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hu_y : ‖‖y‖⁻¹ • y‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
            inv_mul_cancel₀ hy_pos.ne']
        exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hy).trans_le
          (hr_ofReal.le.trans (injectivityRadius_le_cutTime p hu_y))
    exact hne_s (injOn_riemannianExp_cutDomain p (hmem_cut _ h1norm) (hmem_cut _ h2norm)
      (h1exp.trans h2exp.symm))
  let η : ℝ → M := fun t ↦ γ₂ (2 * r - t)
  have hη_geo : IsGeodesicCurve I η := by
    have h1 := hγ₂_geo.comp_affine (-1) (2 * r)
    convert h1 using 1
    ext t
    simp only [η, Function.comp_apply]
    congr 1
    ring
  have hηr : η r = q := by
    dsimp [η]
    rw [show 2 * r - r = r by ring, hq₂]
  have hvel_η : curveVelocity I η r = hηr.symm ▸ ξ₁ := by
    have hγ₂_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₂ (2 * r - r) :=
      (((isGeodesicCurveOn_univ (I := I)).mpr hγ₂_geo).contMDiffOn_infty.contMDiffAt
        univ_mem).mdifferentiableAt (by simp)
    have hφ_deriv : HasDerivAt (fun t : ℝ ↦ 2 * r - t) (-1) r := by
      simpa only [zero_sub] using (hasDerivAt_const r (2 * r)).fun_sub (hasDerivAt_id' r)
    have hcomp := curveVelocity_comp (I := I) (γ := γ₂) (φ := fun t : ℝ ↦ 2 * r - t)
      hφ_deriv hγ₂_diff
    have h2rr : 2 * r - r = r := by ring
    have hξ₂_neg : ξ₂ = -ξ₁ := eq_neg_of_add_eq_zero_right hsum_zero
    have hcast : ∀ {x : M} (hx : x = q) (a : TangentSpace I x) (b : TangentSpace I q),
        TotalSpace.mk' E x a = TotalSpace.mk' E q b → a = hx.symm ▸ b := fun hx a b h ↦ by
      subst hx; exact TotalSpace.mk_inj.mp h
    refine hcast hηr _ ξ₁ ?_
    have hfun : η = γ₂ ∘ (fun t : ℝ ↦ 2 * r - t) := rfl
    rw [hfun, hcomp]
    have h1 : TotalSpace.mk' E (γ₂ (2 * r - r)) ((-1 : ℝ) • curveVelocity I γ₂ (2 * r - r)) =
        TotalSpace.mk' E (γ₂ r) (-curveVelocity I γ₂ r) := by
      rw [neg_one_smul]
      have htr : ∀ {t₁ t₂ : ℝ} (ht : t₁ = t₂),
          TotalSpace.mk' E (γ₂ t₁) (-curveVelocity I γ₂ t₁) =
            TotalSpace.mk' E (γ₂ t₂) (-curveVelocity I γ₂ t₂) := fun ht ↦ by subst ht; rfl
      exact htr h2rr
    have h2 : TotalSpace.mk' E (γ₂ r) (-curveVelocity I γ₂ r) = TotalSpace.mk' E q (-ξ₂) := by
      refine TotalSpace.ext hq₂ ?_
      have htr : ∀ {x : M} (hx : x = q) (a : TangentSpace I x),
          HEq (-a) (-(hx ▸ a : TangentSpace I q)) := fun hx a ↦ by subst hx; exact HEq.rfl
      exact htr hq₂ (curveVelocity I γ₂ r)
    dsimp only [Function.comp_apply]
    rw [h1, h2, hξ₂_neg, neg_neg]
  have hlift_eq : curveVelocityLiftWithin I γ₁ univ r = curveVelocityLiftWithin I η univ r := by
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_univ, curveVelocityWithin_univ, hvel_η]
    exact (TotalSpace.ext hηr (by
      have htr : ∀ {x : M} (hx : x = q) (b : TangentSpace I q),
          HEq (hx.symm ▸ b : TangentSpace I x) b := fun hx b ↦ by subst hx; exact HEq.rfl
      exact htr hηr ξ₁)).symm
  have heq_on : EqOn γ₁ η univ :=
    ((isGeodesicCurveOn_univ (I := I)).mpr hγ₁_geo).eqOn_of_curveVelocityLiftWithin_eq
      ((isGeodesicCurveOn_univ (I := I)).mpr hη_geo) isPreconnected_univ (mem_univ r) hlift_eq
  refine ⟨hr_pos, γ₁, hγ₁_geo, hγ₁_unit, ?_⟩
  have h2r := heq_on (mem_univ (2 * r))
  simp only [η, sub_self, γ₂, zero_smul, riemannianExp_zero] at h2r
  simpa only [γ₁, zero_smul, riemannianExp_zero] using h2r

end KlingenbergGeodesicLoop

/-! ### 4. Non-degenerate witnesses -/

section Witnesses

/-- Non-degenerate flat witness: Euclidean plane `ℝ²` has zero sectional curvature and therefore
infinite conjugate radius `conjugateRadius = ⊤`. -/
theorem conjugateRadius_euclideanSpace_fin_two :
    conjugateRadius 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) = ⊤ :=
  conjugateRadius_eq_top_of_sectionalCurvature_nonpos fun x u v _ ↦ by
    rw [CovariantDerivative.sectionalCurvature_apply,
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    simp

/-- Non-degenerate positive-curvature witness: the round unit `n`-sphere in any `(n + 1)`-dim
real inner product space has constant sectional curvature `1`, so its conjugate radius is at least
`π`. -/
theorem conjugateRadius_ge_pi_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    ENNReal.ofReal Real.pi ≤ conjugateRadius (𝓡 n) (Metric.sphere (0 : E) 1) := by
  have h := conjugateRadius_ge_pi_div_sqrt_of_sectionalCurvature_le
    (I := 𝓡 n) (M := Metric.sphere (0 : E) 1) (κ := 1) zero_lt_one fun x u v hli ↦ by
      rw [((TauCeti.hasConstantSectionalCurvature_sphere (E := E) (n := n)).hasSectionalCurvatureAt
        x).sectionalCurvature_eq u v hli]
  simpa only [Real.sqrt_one, div_one] using h

/-- Concrete specialization to the round unit `2`-sphere `S² ⊂ ℝ³`:
`ENNReal.ofReal Real.pi ≤ conjugateRadius (𝓡 2) S²`. -/
theorem conjugateRadius_ge_pi_sphere_two :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ENNReal.ofReal Real.pi ≤
      conjugateRadius (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact conjugateRadius_ge_pi_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

/-- Non-degenerate witness for Klingenberg's geodesic-loop lemma: every compact nonempty
`1`-dimensional boundaryless smooth Riemannian manifold automatically satisfies
`injectivityRadius < conjugateRadius` and therefore admits a closed unit-speed geodesic loop of
length `2 * (injectivityRadius I M).toReal`. -/
theorem exists_geodesicLoop_of_compact_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] [Nonempty M]
    (hdim : Module.finrank ℝ E = 1) :
    0 < (injectivityRadius I M).toReal ∧
      ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ (∀ t : ℝ, ‖curveVelocity I γ t‖ = 1) ∧
        γ (2 * (injectivityRadius I M).toReal) = γ 0 := by
  have hconj : conjugateRadius I M = ⊤ := conjugateRadius_eq_top_of_finrank_eq_one hdim
  obtain ⟨p⟩ := ‹Nonempty M›
  have hdim_p : Module.finrank ℝ (TangentSpace I p) = 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hpos : 0 < Module.finrank ℝ (TangentSpace I p) := by rw [hdim_p]; exact zero_lt_one
  have : Nontrivial (TangentSpace I p) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ :=
    (NormedSpace.sphere_nonempty (E := TangentSpace I p) (x := 0) (r := 1)).mpr zero_le_one
  have hinj_lt : injectivityRadius I M < conjugateRadius I M := by
    rw [hconj]
    refine (injectivityRadius_le_cutTime p (mem_sphere_zero_iff_norm.mp hv)).trans_lt ?_
    obtain ⟨D, hD⟩ := (isCompact_univ : IsCompact (univ : Set M)).isBounded.subset_closedBall p
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := max D 0))
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hne : c ≠ ⊤ := ne_top_of_lt hc
    obtain ⟨t', hct', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime ENNReal.toReal_nonneg
      (by rwa [ENNReal.ofReal_toReal hne])
    have ht'_le : t' ≤ max D 0 := by
      have hmem := hD (mem_univ (riemannianExp I M p (t' • v)))
      rw [mem_closedBall, dist_comm, hmin] at hmem
      exact hmem.trans (le_max_left D 0)
    exact (ENNReal.ofReal_toReal hne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hct'.le.trans ht'_le))
  exact exists_geodesicLoop_of_injectivityRadius_lt_conjugateRadius hinj_lt

end Witnesses

end RiemannianGeometry

end
