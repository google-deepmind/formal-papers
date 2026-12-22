module

public import PaperLib.Geometry.Riemannian.BonnetMyers

import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Ray
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Ambrose's Compactness Theorem for Complete Riemannian Manifolds

Variational test-function Ricci curvature inequalities along distance-minimizing geodesic segments
and rays, smooth plateau-cutoff energy and integration-by-parts estimates, Ambrose's compactness
theorem under divergent cumulative Ricci curvature along rays or all-time geodesics (together with
its intrinsic formulation under geodesic completeness) in `namespace TauCeti.Manifold`, and
positive and sharpness witnesses on the round two-sphere and flat Euclidean plane in
`namespace Riemannian`.

## Main declarations
* `TauCeti.Manifold.integral_mul_ricciTensor_le_of_pathELength_eq_edist_Icc`,
  `TauCeti.Manifold.integral_mul_ricciTensor_le_of_pathELength_eq_edist`,
  `TauCeti.Manifold.integral_mul_ricciTensor_le_of_isometry_riemannianExp_smul`: quantitative
  test-function Ricci curvature bounds `∫ φ² Ric(γ', γ') ≤ (n - 1) ∫ (φ')²` along minimizing
  geodesic segments and rays.
* `TauCeti.Manifold.ambroseCutoff`, `TauCeti.Manifold.ambroseCutoff_def`,
  `TauCeti.Manifold.ambroseCutoff_zero`, `TauCeti.Manifold.ambroseCutoff_add_one`,
  `TauCeti.Manifold.ambroseCutoff_nonneg`, `TauCeti.Manifold.ambroseCutoff_le_one`,
  `TauCeti.Manifold.ambroseCutoff_eq_one`, `TauCeti.Manifold.contDiff_ambroseCutoff`,
  `TauCeti.Manifold.integral_deriv_ambroseCutoff_sq`,
  `TauCeti.Manifold.le_integral_ambroseCutoff_sq_mul`: smooth plateau cutoff on `[0, b + 1]`
  (`1 ≤ b`), uniform Dirichlet energy `2 ∫_0^1 (ψ')²`, and integration-by-parts lower bound.
* `TauCeti.Manifold.continuous_ricciTensor_curveVelocity_of_isGeodesicCurveOn_univ`,
  `TauCeti.Manifold.compactSpace_of_completeSpace_of_tendsto_integral_ricciTensor`,
  `TauCeti.Manifold.compactSpace_of_completeSpace_of_forall_geodesic_tendsto_integral_ricciTensor`,
  `TauCeti.Manifold.compactSpace_of_isGeodesicallyCompleteAt_of_tendsto_integral_ricciTensor`:
  continuity of Ricci curvature along all-time geodesics and Ambrose's compactness theorems.
* `Riemannian.integral_sq_le_integral_deriv_sq_sphere_three`,
  `Riemannian.tendsto_integral_ricciTensor_and_compactSpace_sphere_three`,
  `Riemannian.completeSpace_integral_ricciTensor_zero_not_compactSpace_euclideanSpace`:
  round-two-sphere Wirtinger/Ambrose witnesses and flat-Euclidean-plane sharpness witness.

## References

* Absos Ali Shaikh, Chandan Kumar Mondal, *Some results on $\eta$-Ricci Soliton and gradient
  $\rho$-Einstein soliton in a complete Riemannian manifold*, arXiv:1808.04789 (2018) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Test-function Ricci inequalities along minimizing geodesics and rays -/

section TestInequality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Pointwise trace of the tidal curvature operator over a parallel-transported normal orthonormal
basis along a geodesic segment `γ` on `[a, b]`. -/
private theorem sum_inner_curvatureTensor_parallel_eq_ricciTensor
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    {ι : Type*} [Fintype ι]
    (bOrth : OrthonormalBasis ι ℝ (ℝ ∙ curveVelocityWithin I γ (Icc a b) a)ᗮ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∑ i : ι, ⟪(leviCivitaConnection I M).curvatureTensor (γ t)
      (geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t)
      (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t),
      geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t⟫_ℝ =
      (leviCivitaConnection I M).ricciTensor (γ t)
        (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t) := by
  let Pt : TangentSpace I (γ a) →ₗᵢ[ℝ] TangentSpace I (γ t) :=
    { toFun := fun u ↦ geodesicParallelSection hγ hab u t
      map_add' := fun u w ↦ geodesicParallelSection_add hγ hab u w ht
      map_smul' := fun c u ↦ geodesicParallelSection_smul hγ hab c u ht
      norm_map' := fun u ↦ norm_geodesicParallelSection hγ hab u ht }
  let et : TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ t) :=
    LinearIsometryEquiv.ofSurjective Pt
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Pt.toLinearMap)
        ((TauCeti.finrank_tangentSpace (I := I) (γ a)).trans
          (TauCeti.finrank_tangentSpace (I := I) (γ t)).symm)).mp Pt.injective)
  have het_v₀ : et (curveVelocityWithin I γ (Icc a b) a) = curveVelocityWithin I γ (Icc a b) t :=
    geodesicParallelSection_curveVelocityWithin hγ hab ht
  have hmap_orth : (ℝ ∙ curveVelocityWithin I γ (Icc a b) a)ᗮ.map (et.toLinearEquiv : _ →ₗ[ℝ] _) =
      (ℝ ∙ curveVelocityWithin I γ (Icc a b) t)ᗮ := by
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv,
      het_v₀]
  let bt := bOrth.map ((LinearIsometryEquiv.submoduleMap _ et).trans
    (LinearIsometryEquiv.ofEq _ _ hmap_orth))
  have hbt_coe : ∀ i, (bt i : TangentSpace I (γ t)) =
      geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t := fun _ ↦ rfl
  simpa only [hbt_coe] using
    (leviCivitaConnection I M).sum_inner_curvatureTensor_orthogonal_eq_ricciTensor
      (γ t) (curveVelocityWithin I γ (Icc a b) t) bt

/-- On a complete Riemannian manifold, every radial curve `s ↦ exp_p (s • u)` is an all-time
geodesic starting at `p` with initial speed `‖u‖` and directed path length
`‖u‖ₑ * ofReal (t - s)`. -/
private theorem isGeodesicCurveOn_univ_riemannianExp_smul
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (p : M) (u : TangentSpace I p) :
    IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • u)) univ ∧
      ‖curveVelocity I (fun s ↦ riemannianExp I M p (s • u)) 0‖ = ‖u‖ ∧
      ∀ s t : ℝ, pathELength I (fun r ↦ riemannianExp I M p (r • u)) s t =
        ‖u‖ₑ * ENNReal.ofReal (t - s) := by
  have hγ_max : (fun s ↦ riemannianExp I M p (s • u)) = maximalGeodesic I M p u :=
    funext (riemannianExp_smul p u)
  have hJ : geodesicInterval I M p u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  have hvel : ∀ g : ℝ → M, g = maximalGeodesic I M p u → ‖curveVelocity I g 0‖ = ‖u‖ := by
    rintro _ rfl
    rw [← curveVelocityWithin_univ, ← hJ,
      norm_curveVelocityWithin_maximalGeodesic zero_mem_geodesicInterval]
  refine ⟨hγ_max ▸ hJ ▸ (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn,
    hvel _ hγ_max, fun s t ↦ ?_⟩
  rw [hγ_max, pathELength_maximalGeodesic (hJ ▸ mem_univ s) (hJ ▸ mem_univ t)]

/-- **Test-function Ricci inequality along a minimizing geodesic segment on `[a, b]`.** On a
boundaryless `C^∞` Riemannian manifold `(M, g)` of dimension `n = finrank ℝ E ≥ 1` whose extended
metric agrees with the Riemannian extended distance (`[IsRiemannianManifold I M]`), for every
minimizing geodesic segment `γ : [a, b] → M` (`a ≤ b`, of arbitrary constant speed) and every
smooth function `φ : ℝ → ℝ` with `φ a = 0` and `φ b = 0`, one has
`∫ t in a..b, φ t ^ 2 * Ric(γ'(t), γ'(t)) ≤ (n - 1) * ∫ t in a..b, deriv φ t ^ 2`. -/
theorem integral_mul_ricciTensor_le_of_pathELength_eq_edist_Icc
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hn : 1 ≤ Module.finrank ℝ E)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hmin : pathELength I γ a b = edist (γ a) (γ b))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t) ≤
      ((Module.finrank ℝ E : ℝ) - 1) * ∫ t in a..b, deriv φ t ^ 2 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · set v₀ := curveVelocityWithin I γ (Icc a b) a
    rcases eq_or_ne v₀ 0 with hv₀ | hv₀
    · have hzero : ∫ t in a..b, φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t) = 0 := by
        refine (intervalIntegral.integral_congr fun t ht_u ↦ ?_).trans
          intervalIntegral.integral_zero
        have ht : t ∈ Icc a b := uIcc_of_le hab ▸ ht_u
        have hvt : curveVelocityWithin I γ (Icc a b) t = 0 := norm_eq_zero.mp <|
          (hγ.norm_curveVelocityWithin_eq isPreconnected_Icc ht ⟨le_rfl, hab⟩).trans
            (norm_eq_zero.mpr hv₀)
        simp [hvt]
      rw [hzero]
      have hn_nn : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 :=
        sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
      exact mul_nonneg hn_nn (intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _)
    · let W₀ := (ℝ ∙ v₀)ᗮ
      have hfin_W₀ : Module.finrank ℝ W₀ = Module.finrank ℝ E - 1 := by
        have h1 : Module.finrank ℝ (ℝ ∙ v₀) + Module.finrank ℝ W₀ =
            Module.finrank ℝ (TangentSpace I (γ a)) :=
          Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
        rw [finrank_span_singleton hv₀, TauCeti.finrank_tangentSpace] at h1; omega
      let bOrth := stdOrthonormalBasis ℝ W₀
      let cur (i : Fin (Module.finrank ℝ W₀)) (t : ℝ) : ℝ :=
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t)
          (geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t)
          (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t),
          geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t⟫_ℝ
      let g (i : Fin (Module.finrank ℝ W₀)) (t : ℝ) : ℝ := deriv φ t ^ 2 - φ t ^ 2 * cur i t
      have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
      have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
      have hnonneg_each : ∀ i : Fin (Module.finrank ℝ W₀), 0 ≤ ∫ t in a..b, g i t := fun i ↦ by
        let E_i := geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a))
        let V_i : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • E_i t
        have hEi_smooth :=
          contMDiffOn_geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a))
        have hVi_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t ↦ TotalSpace.mk' E (γ t) (V_i t)) (Icc a b) :=
          hφ.contMDiff.contMDiffOn.smul_totalSpace hEi_smooth
        have hVi_a : V_i a = 0 := by dsimp only [V_i]; rw [hφa, zero_smul]
        have hVi_b : V_i b = 0 := by dsimp only [V_i]; rw [hφb, zero_smul]
        refine le_trans (geodesicIndexForm_nonneg_of_pathELength_eq_edist hab hγ hmin
          hVi_smooth hVi_a hVi_b) (le_of_eq ?_)
        rw [geodesicIndexForm_def, uIcc_of_le hab]
        refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
        have ht : t ∈ Icc a b := uIcc_of_le hab ▸ ht_u
        have hEi_coord :
            DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ E_i (γ t)) (Icc a b) t :=
          differentiableWithinAt_sectionCoord γ E_i
            ((hEi_smooth t ht).mdifferentiableWithinAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
        have hDtVi : alongCurveWithin (leviCivitaConnection I M) γ V_i (Icc a b) t =
            deriv φ t • E_i t := by
          rw [alongCurveWithin_smul (leviCivitaConnection I M) γ E_i φ (Icc a b)
            (hφ_diff t).differentiableWithinAt hEi_coord,
            (hφ_diff t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab_lt t ht),
            alongCurveWithin_geodesicParallelSection hγ hab _ ht, smul_zero, add_zero]
        have hnorm_Ei : ‖E_i t‖ = 1 :=
          (norm_geodesicParallelSection hγ hab _ ht).trans (bOrth.orthonormal.1 i)
        dsimp only [g, cur]
        rw [hDtVi, real_inner_self_eq_norm_sq, norm_smul, hnorm_Ei, mul_one, Real.norm_eq_abs,
          sq_abs]
        dsimp only [V_i]
        simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
        ring
      have hvel_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc a b) t)) (Icc a b) :=
        hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦
          (curveVelocityLiftWithin_apply γ (Icc a b) t).symm
      have hcur_cont : ∀ i : Fin (Module.finrank ℝ W₀), ContinuousOn (cur i) (Icc a b) := fun i ↦ by
        have hsec := contMDiffOn_geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a))
        have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
          hsec hvel_smooth hvel_smooth
        exact ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
          hR.continuousOn hsec.continuousOn
      have hφ2_cont : ContinuousOn (fun t : ℝ ↦ φ t ^ 2) (Icc a b) :=
        (hφ.continuous.pow 2).continuousOn
      have hdφ2_int : IntervalIntegrable (fun t : ℝ ↦ deriv φ t ^ 2) volume a b :=
        (hφ'_cont.pow 2).intervalIntegrable a b
      have hint_each : ∀ i : Fin (Module.finrank ℝ W₀), IntervalIntegrable (g i) volume a b :=
        fun i ↦ hdφ2_int.sub ((hφ2_cont.mul (hcur_cont i)).intervalIntegrable_of_Icc hab)
      have hsum_nonneg : 0 ≤ ∫ t in a..b, ∑ i : Fin (Module.finrank ℝ W₀), g i t := by
        rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i]
        exact Finset.sum_nonneg fun i _ ↦ hnonneg_each i
      have hcast_fin : (Module.finrank ℝ W₀ : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
        rw [hfin_W₀, Nat.cast_sub hn, Nat.cast_one]
      have hsum_eq : ∫ t in a..b, ∑ i : Fin (Module.finrank ℝ W₀), g i t =
          ∫ t in a..b, (((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
            φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
              (curveVelocityWithin I γ (Icc a b) t)
              (curveVelocityWithin I γ (Icc a b) t)) := by
        refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
        have ht : t ∈ Icc a b := uIcc_of_le hab ▸ ht_u
        dsimp only [g, cur]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum,
          sum_inner_curvatureTensor_parallel_eq_ricciTensor hab hγ bOrth ht, hcast_fin]
      have hsum_cur_cont : ContinuousOn
          (fun t ↦ ∑ i : Fin (Module.finrank ℝ W₀), φ t ^ 2 * cur i t) (Icc a b) := by fun_prop
      have hric_cont : ContinuousOn (fun t ↦ φ t ^ 2 *
          (leviCivitaConnection I M).ricciTensor (γ t)
            (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))
          (Icc a b) := by
        refine hsum_cur_cont.congr fun t ht ↦ ?_
        dsimp only
        rw [← Finset.mul_sum, sum_inner_curvatureTensor_parallel_eq_ricciTensor hab hγ bOrth ht]
      rw [hsum_eq, intervalIntegral.integral_sub (hdφ2_int.const_mul _)
        (hric_cont.intervalIntegrable_of_Icc hab),
        intervalIntegral.integral_const_mul] at hsum_nonneg
      linarith

/-- **Test-function Ricci inequality along a unit-speed minimizing geodesic segment on `[0, T]`.**
On a boundaryless `C^∞` Riemannian manifold `(M, g)` whose extended metric agrees with the
Riemannian extended distance (`[IsRiemannianManifold I M]`), if `γ : [0, T] → M` (`0 ≤ T`) is a
unit-speed geodesic segment (`‖curveVelocityWithin I γ (Icc 0 T) 0‖ = 1`) realizing
`pathELength I γ 0 T = edist (γ 0) (γ T)`, then for every smooth `φ : ℝ → ℝ` with `φ 0 = 0` and
`φ T = 0`, one has
`∫ t in 0..T, φ t ^ 2 * Ric(γ'(t), γ'(t)) ≤ (n - 1) * ∫ t in 0..T, deriv φ t ^ 2`. -/
theorem integral_mul_ricciTensor_le_of_pathELength_eq_edist
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {T : ℝ} (hT : 0 ≤ T) (hγ : IsGeodesicCurveOn I γ (Icc 0 T))
    (hunit : ‖curveVelocityWithin I γ (Icc 0 T) 0‖ = 1)
    (hmin : pathELength I γ 0 T = edist (γ 0) (γ T))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφT : φ T = 0) :
    ∫ t in (0 : ℝ)..T, φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocityWithin I γ (Icc 0 T) t) (curveVelocityWithin I γ (Icc 0 T) t) ≤
      ((Module.finrank ℝ E : ℝ) - 1) * ∫ t in (0 : ℝ)..T, deriv φ t ^ 2 := by
  have hv₀_ne : curveVelocityWithin I γ (Icc 0 T) 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  have hn : 1 ≤ Module.finrank ℝ E := by
    rw [← TauCeti.finrank_tangentSpace (I := I) (γ 0)]
    exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hv₀_ne⟩)
  exact integral_mul_ricciTensor_le_of_pathELength_eq_edist_Icc hn hT hγ hmin hφ hφ0 hφT

/-- **Test-function Ricci inequality along a minimizing radial geodesic ray.** On a complete
boundaryless `C^∞` Riemannian manifold, if `u : TangentSpace I p` has unit norm (`‖u‖ = 1`) and
`t ↦ exp_p (t • u)` is an isometric embedding of `Ici (0 : ℝ)`, then for every `0 ≤ T` and every
smooth `φ : ℝ → ℝ` with `φ 0 = 0` and `φ T = 0`,
`∫ t in 0..T, φ t ^ 2 * Ric(γ'(t), γ'(t)) ≤ (n - 1) * ∫ t in 0..T, deriv φ t ^ 2`. -/
theorem integral_mul_ricciTensor_le_of_isometry_riemannianExp_smul
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {p : M} {u : TangentSpace I p} (hu : ‖u‖ = 1)
    (hiso : Isometry (fun t : Ici (0 : ℝ) ↦ riemannianExp I M p ((t : ℝ) • u)))
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφT : φ T = 0) :
    ∫ t in (0 : ℝ)..T, φ t ^ 2 *
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • u))
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • u)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • u)) t) ≤
      ((Module.finrank ℝ E : ℝ) - 1) * ∫ t in (0 : ℝ)..T, deriv φ t ^ 2 := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  · obtain ⟨hγ_univ, hvel0, hlen⟩ := isGeodesicCurveOn_univ_riemannianExp_smul (I := I) p u
    set γ : ℝ → M := fun s ↦ riemannianExp I M p (s • u)
    have hγ_Icc : IsGeodesicCurveOn I γ (Icc 0 T) :=
      hγ_univ.mono (uniqueDiffOn_Icc hT_pos) (subset_univ _)
    have hvel_eq : ∀ t ∈ Icc 0 T, curveVelocityWithin I γ (Icc 0 T) t = curveVelocity I γ t :=
      fun t ht ↦ by
        have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
          (hγ_univ.contMDiffOn_infty.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
        rw [← curveVelocityWithin_univ,
          ← curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hT_pos t ht)
            hmd.mdifferentiableWithinAt]
    have hunit : ‖curveVelocityWithin I γ (Icc 0 T) 0‖ = 1 := by
      rw [hvel_eq 0 ⟨le_rfl, hT⟩, hvel0, hu]
    have hmin : pathELength I γ 0 T = edist (γ 0) (γ T) := by
      rw [hlen 0 T, ← ofReal_norm, hu, ENNReal.ofReal_one, one_mul, sub_zero, edist_dist,
        hiso.dist_eq ⟨0, le_rfl⟩ ⟨T, hT⟩, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg hT]
    have hbound := integral_mul_ricciTensor_le_of_pathELength_eq_edist hT hγ_Icc hunit hmin
      hφ hφ0 hφT
    refine (le_of_eq ?_).trans hbound
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc 0 T := uIcc_of_le hT ▸ ht_u
    rw [hvel_eq t ht]

end TestInequality

/-! ### 2. Smooth plateau cutoff and integration-by-parts lower bound -/

section CutoffIBP

/-- **Smooth plateau cutoff on `[0, b + 1]`** constructed from `Real.smoothTransition`: vanishes on
`(-∞, 0]` and `[b + 1, ∞)` and equals `1` on `[1, b]` whenever `1 ≤ b`. -/
def ambroseCutoff (b t : ℝ) : ℝ :=
  Real.smoothTransition t * Real.smoothTransition (b + 1 - t)

/-- Unfolding identity for `ambroseCutoff`. -/
theorem ambroseCutoff_def (b t : ℝ) :
    ambroseCutoff b t = Real.smoothTransition t * Real.smoothTransition (b + 1 - t) := by rfl

@[simp, grind =] theorem ambroseCutoff_zero (b : ℝ) : ambroseCutoff b 0 = 0 := by
  rw [ambroseCutoff_def, Real.smoothTransition.zero, zero_mul]

@[simp, grind =] theorem ambroseCutoff_add_one (b : ℝ) : ambroseCutoff b (b + 1) = 0 := by
  rw [ambroseCutoff_def, sub_self, Real.smoothTransition.zero, mul_zero]

/-- Pointwise nonnegativity of `ambroseCutoff`. -/
theorem ambroseCutoff_nonneg (b t : ℝ) : 0 ≤ ambroseCutoff b t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Pointwise upper bound `ambroseCutoff b t ≤ 1`. -/
theorem ambroseCutoff_le_one (b t : ℝ) : ambroseCutoff b t ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

/-- On the plateau `[1, b]`, `ambroseCutoff b t = 1`. -/
theorem ambroseCutoff_eq_one {b t : ℝ} (ht₁ : 1 ≤ t) (htb : t ≤ b) : ambroseCutoff b t = 1 := by
  rw [ambroseCutoff_def, Real.smoothTransition.one_of_one_le (x := t) ht₁,
    Real.smoothTransition.one_of_one_le (x := b + 1 - t) (by linarith), mul_one]

/-- Smoothness (`C^∞`) of `t ↦ ambroseCutoff b t`. -/
theorem contDiff_ambroseCutoff (b : ℝ) : ContDiff ℝ ∞ (ambroseCutoff b) :=
  Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- **Uniform Dirichlet energy of `ambroseCutoff b` on `[0, b + 1]` (`1 ≤ b`).** The integral
`∫ t in 0..(b + 1), deriv (ambroseCutoff b) t ^ 2` equals
`2 * ∫ t in 0..1, deriv Real.smoothTransition t ^ 2`, independent of `b ≥ 1`. -/
theorem integral_deriv_ambroseCutoff_sq {b : ℝ} (hb : 1 ≤ b) :
    ∫ t in (0 : ℝ)..(b + 1), deriv (ambroseCutoff b) t ^ 2 =
      2 * ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2 := by
  have hd_cont : Continuous fun t ↦ deriv (ambroseCutoff b) t ^ 2 :=
    ((contDiff_ambroseCutoff b).continuous_deriv (by simp)).pow 2
  have hint (p q : ℝ) : IntervalIntegrable (fun t ↦ deriv (ambroseCutoff b) t ^ 2) volume p q :=
    hd_cont.intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 b) (hint b (b + 1)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 b)]
  have h01 : ∫ t in (0 : ℝ)..1, deriv (ambroseCutoff b) t ^ 2 =
      ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2 := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    have hev : ambroseCutoff b =ᶠ[𝓝 t] Real.smoothTransition := by
      filter_upwards [isOpen_Iio.mem_nhds (ht.2.trans_le hb)] with s (hs : s < b)
      rw [ambroseCutoff_def, Real.smoothTransition.one_of_one_le (x := b + 1 - s) (by linarith),
        mul_one]
    rw [hev.deriv_eq]
  have h1b : ∫ t in (1 : ℝ)..b, deriv (ambroseCutoff b) t ^ 2 = 0 := by
    rcases hb.eq_or_lt with rfl | hb_gt
    · simp
    · refine (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [uIoo_of_le hb] at ht
      have hev : ambroseCutoff b =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact ambroseCutoff_eq_one hs.1.le hs.2.le
      rw [hev.deriv_eq, deriv_const, zero_pow two_ne_zero]
  have hbb1 : ∫ t in b..(b + 1), deriv (ambroseCutoff b) t ^ 2 =
      ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2 := by
    have hψ_diff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
    have hcongr : ∫ t in b..(b + 1), deriv (ambroseCutoff b) t ^ 2 =
        ∫ t in b..(b + 1), deriv Real.smoothTransition (b + 1 - t) ^ 2 := by
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le (by linarith)] at ht
      have hev : ambroseCutoff b =ᶠ[𝓝 t] fun s ↦ Real.smoothTransition (b + 1 - s) := by
        filter_upwards [isOpen_Ioi.mem_nhds (hb.trans_lt ht.1)] with s (hs : 1 < s)
        rw [ambroseCutoff_def, Real.smoothTransition.one_of_one_le (x := s) hs.le, one_mul]
      have h2 : HasDerivAt (fun s : ℝ ↦ b + 1 - s) (-1) t :=
        ((hasDerivAt_const t (b + 1)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd_sub : HasDerivAt (fun s ↦ Real.smoothTransition (b + 1 - s))
          (-deriv Real.smoothTransition (b + 1 - t)) t :=
        ((hψ_diff (b + 1 - t)).hasDerivAt.comp t h2).congr_deriv (by ring)
      rw [hev.deriv_eq, hd_sub.deriv, neg_sq]
    rw [hcongr,
      intervalIntegral.integral_comp_sub_left (fun u ↦ deriv Real.smoothTransition u ^ 2) (b + 1)]
    ring_nf
  rw [h01, h1b, hbb1]; ring

/-- **Integration-by-parts lower bound for `ambroseCutoff b` (`1 ≤ b`).** For any continuous
`r : ℝ → ℝ` with primitive `F(T) = ∫ t in 0..T, r t`, if `M ≤ F t` for all `t ∈ Icc b (b + 1)`,
then `∫ t in 0..(b + 1), ambroseCutoff b t ^ 2 * r t ≥ ∫ t in 0..1, ψ(t)² r(t) - F(1) + M`. -/
theorem le_integral_ambroseCutoff_sq_mul {b M : ℝ} (hb : 1 ≤ b) {r : ℝ → ℝ}
    (hr : Continuous r)
    (hF_ge : ∀ t ∈ Icc b (b + 1), M ≤ ∫ s in (0 : ℝ)..t, r s) :
    (∫ t in (0 : ℝ)..1, Real.smoothTransition t ^ 2 * r t) -
      (∫ t in (0 : ℝ)..1, r t) + M ≤
      ∫ t in (0 : ℝ)..(b + 1), ambroseCutoff b t ^ 2 * r t := by
  let ψ := Real.smoothTransition
  let F : ℝ → ℝ := fun T ↦ ∫ s in (0 : ℝ)..T, r s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (r t) t :=
    fun t ↦ (hr.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF_cont : Continuous F :=
    Differentiable.continuous fun t ↦ (hF_deriv t).differentiableAt
  have hint_prod (p q : ℝ) :
      IntervalIntegrable (fun t ↦ ambroseCutoff b t ^ 2 * r t) volume p q :=
    (((contDiff_ambroseCutoff b).continuous.pow 2).mul hr).intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_prod 0 b) (hint_prod b (b + 1)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_prod 0 1) (hint_prod 1 b)]
  have h01 : ∫ t in (0 : ℝ)..1, ambroseCutoff b t ^ 2 * r t =
      ∫ t in (0 : ℝ)..1, ψ t ^ 2 * r t := by
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc 0 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht_u
    rw [ambroseCutoff_def, Real.smoothTransition.one_of_one_le (x := b + 1 - t)
      (by linarith [ht.2]), mul_one]
  have h1b : ∫ t in (1 : ℝ)..b, ambroseCutoff b t ^ 2 * r t = F b - F 1 := by
    have hcongr : ∫ t in (1 : ℝ)..b, ambroseCutoff b t ^ 2 * r t = ∫ t in (1 : ℝ)..b, r t := by
      refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
      have ht : t ∈ Icc 1 b := uIcc_of_le hb ▸ ht_u
      rw [ambroseCutoff_eq_one ht.1 ht.2, one_pow, one_mul]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hr.intervalIntegrable (μ := volume) 0 1) (hr.intervalIntegrable (μ := volume) 1 b)
    dsimp only [F]
    linarith [hcongr, hadj]
  let u : ℝ → ℝ := fun t ↦ ψ (b + 1 - t) ^ 2
  let u' : ℝ → ℝ := fun t ↦ -2 * ψ (b + 1 - t) * deriv ψ (b + 1 - t)
  have hψ_diff : Differentiable ℝ ψ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ b + 1 - s) (-1) t :=
      ((hasDerivAt_const t (b + 1)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun s ↦ ψ (b + 1 - s)) (-deriv ψ (b + 1 - t)) t :=
      ((hψ_diff (b + 1 - t)).hasDerivAt.comp t hsub).congr_deriv (by ring)
    exact (hcomp.pow 2).congr_deriv (by dsimp only [u']; ring)
  have hu'_cont : Continuous u' := by
    dsimp only [u', ψ]; fun_prop
  have hbb1_eq : ∫ t in b..(b + 1), ambroseCutoff b t ^ 2 * r t =
      ∫ t in b..(b + 1), u t * r t := by
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc b (b + 1) := uIcc_of_le (by linarith : b ≤ b + 1) ▸ ht_u
    dsimp only [u]
    rw [ambroseCutoff_def, Real.smoothTransition.one_of_one_le (x := t) (hb.trans ht.1), one_mul]
  have hibp : ∫ t in b..(b + 1), u t * r t =
      u (b + 1) * F (b + 1) - u b * F b - ∫ t in b..(b + 1), u' t * F t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hu_deriv t) (fun t _ ↦ hF_deriv t)
      (hu'_cont.intervalIntegrable b (b + 1)) (hr.intervalIntegrable b (b + 1))
  have hub1 : u (b + 1) = 0 := by
    dsimp only [u, ψ]; rw [sub_self, Real.smoothTransition.zero, zero_pow two_ne_zero]
  have hub : u b = 1 := by
    dsimp only [u, ψ]; rw [add_sub_cancel_left, Real.smoothTransition.one, one_pow]
  have hneg_u'_nn : ∀ t : ℝ, 0 ≤ -u' t := fun t ↦ by
    have h1 : 0 ≤ ψ (b + 1 - t) := Real.smoothTransition.nonneg _
    have h2 : 0 ≤ deriv ψ (b + 1 - t) := Real.smoothTransition.monotone.deriv_nonneg
    dsimp only [u']
    nlinarith
  have hftc_u : ∫ t in b..(b + 1), (-u' t) = 1 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -u s)
      (fun t _ ↦ (hu_deriv t).neg) (hu'_cont.neg.intervalIntegrable b (b + 1))
    rw [hub1, hub] at h1; linarith
  have hM_le : M ≤ ∫ t in b..(b + 1), (-u' t) * F t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : b ≤ b + 1)
      ((hu'_cont.neg.mul continuous_const).intervalIntegrable (μ := volume) b (b + 1))
      ((hu'_cont.neg.mul hF_cont).intervalIntegrable (μ := volume) b (b + 1))
      fun t ht ↦ mul_le_mul_of_nonneg_left (hF_ge t ht) (hneg_u'_nn t)
    dsimp only [Pi.mul_apply, Pi.neg_apply] at hmono
    rw [intervalIntegral.integral_mul_const, hftc_u, one_mul] at hmono
    exact hmono
  have hneg_int : -(∫ t in b..(b + 1), u' t * F t) = ∫ t in b..(b + 1), (-u' t) * F t := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h01, h1b, hbb1_eq, hibp, hub1, hub, zero_mul, one_mul, zero_sub, sub_eq_add_neg (-F b),
    hneg_int]
  dsimp only [F, ψ]
  linarith

end CutoffIBP

/-! ### 3. Continuity along all-time geodesics and Ambrose's compactness theorem -/

section AmbroseCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Along an all-time smooth geodesic `γ : ℝ → M`, the Ricci curvature along the velocity vector
`t ↦ Ric_{γ(t)}(γ'(t), γ'(t))` is continuous on `ℝ`. -/
theorem continuous_ricciTensor_curveVelocity_of_isGeodesicCurveOn_univ
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ univ) :
    Continuous fun t ↦ (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim_pos
  · have hr0 : (fun t ↦ (leviCivitaConnection I M).ricciTensor (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) = fun _ ↦ (0 : ℝ) := by
      ext t
      rw [(leviCivitaConnection I M).ricciTensor_eq_zero_of_finrank_le_one (γ t) (by omega)]
      simp
    rw [hr0]
    exact continuous_const
  · have hγ_curve : IsGeodesicCurve I γ := isGeodesicCurveOn_univ.mp hγ
    let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (γ 0))
    let P (j : Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) : ∀ t, TangentSpace I (γ t) :=
      (hγ_curve.exists_parallelSection_univ 0 (b₀ j)).choose
    have hP0 (j) : P j 0 = b₀ j := (hγ_curve.exists_parallelSection_univ 0 (b₀ j)).choose_spec.1
    have hPsmooth (j) :
        ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P j t)) :=
      (hγ_curve.exists_parallelSection_univ 0 (b₀ j)).choose_spec.2.1
    have hPpar (j) (t : ℝ) : alongCurveWithin (leviCivitaConnection I M) γ (P j) univ t = 0 := by
      rw [alongCurveWithin_univ]
      exact (hγ_curve.exists_parallelSection_univ 0 (b₀ j)).choose_spec.2.2.1 t
    have horth_t : ∀ t : ℝ, Orthonormal ℝ (fun j ↦ P j t) := fun t ↦ by
      rw [orthonormal_iff_ite]
      intro i j
      have hconst :=
        (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
          isPreconnected_univ hγ.mdifferentiableOn
          (fun s _ ↦ (differentiableAt_sectionCoord γ (P i)
            ((hPsmooth i s).mdifferentiableAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
          (fun s _ ↦ (differentiableAt_sectionCoord γ (P j)
            ((hPsmooth j s).mdifferentiableAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
          (fun s _ ↦ hPpar i s) (fun s _ ↦ hPpar j s) (mem_univ t) (mem_univ 0)
      rw [hconst, hP0 i, hP0 j]
      exact orthonormal_iff_ite.mp b₀.orthonormal i j
    have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) univ :=
      hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hterm_cont : ∀ j, ContinuousOn (fun t ↦
        ⟪P j t, (leviCivitaConnection I M).curvatureTensor (γ t) (P j t)
          (curveVelocity I γ t) (curveVelocity I γ t)⟫_ℝ) univ := fun j ↦ by
      have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
        (hPsmooth j).contMDiffOn hvel_on hvel_on
      exact continuousOn_inner_sectionAlong (hPsmooth j).contMDiffOn.continuousOn hR.continuousOn
    have hsum_cont : ContinuousOn (fun t ↦
        ∑ j, ⟪P j t, (leviCivitaConnection I M).curvatureTensor (γ t) (P j t)
          (curveVelocity I γ t) (curveVelocity I γ t)⟫_ℝ) univ := by fun_prop
    rw [← continuousOn_univ]
    refine hsum_cont.congr fun t _ ↦ ?_
    have hne : Nonempty (Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) := by
      rw [TauCeti.finrank_tangentSpace]; exact Fin.pos_iff_nonempty.mp hdim_pos
    have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) =
        Module.finrank ℝ (TangentSpace I (γ t)) := by
      rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
    have hspan_t : ⊤ ≤ Submodule.span ℝ (Set.range (fun j ↦ P j t)) := by
      have hsp :=
        (basisOfLinearIndependentOfCardEqFinrank (horth_t t).linearIndependent hcard).span_eq
      rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp
      exact hsp.ge
    let bt : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) ℝ
        (TangentSpace I (γ t)) :=
      OrthonormalBasis.mk (horth_t t) hspan_t
    have hbt : ∀ j, bt j = P j t := fun j ↦ by simp [bt]
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) bt]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbt]

/-- **Ambrose's Compactness Theorem (ray formulation).** Let `(M, g)` be a complete boundaryless
`C^∞` Riemannian manifold. Suppose there exists a basepoint `p : M` such that for every unit tangent
vector `u : TangentSpace I p` (`‖u‖ = 1`) whose radial geodesic `t ↦ exp_p (t • u)` restricts to an
isometric embedding of `Ici (0 : ℝ)`, the cumulative Ricci integral
`T ↦ ∫ t in 0..T, Ric(γ_u'(t), γ_u'(t))` tends to `+∞` as `T → +∞`. Then `M` is compact. -/
theorem compactSpace_of_completeSpace_of_tendsto_integral_ricciTensor
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hRic : ∃ p : M, ∀ u : TangentSpace I p, ‖u‖ = 1 →
      Isometry (fun t : Ici (0 : ℝ) ↦ riemannianExp I M p ((t : ℝ) • u)) →
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • u))
          (curveVelocity I (fun s ↦ riemannianExp I M p (s • u)) t)
          (curveVelocity I (fun s ↦ riemannianExp I M p (s • u)) t))
        atTop atTop) :
    CompactSpace M := by
  obtain ⟨p, hp⟩ := hRic
  by_contra hnc
  have : NoncompactSpace M := not_compactSpace_iff.mp hnc
  obtain ⟨u, hu1, hiso⟩ := exists_norm_eq_one_isometry_riemannianExp_smul (I := I) p
  have htend := hp u hu1 hiso
  set γ : ℝ → M := fun s ↦ riemannianExp I M p (s • u)
  set r : ℝ → ℝ := fun t ↦
    (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
  rcases le_or_gt (Module.finrank ℝ E) 1 with hdim | hdim
  · have hr0 : ∀ t : ℝ, r t = 0 := fun t ↦ by
      dsimp only [r]
      rw [(leviCivitaConnection I M).ricciTensor_eq_zero_of_finrank_le_one (γ t) hdim]
      simp
    have hF0 : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, r t) = fun _ ↦ (0 : ℝ) :=
      funext fun T ↦ by simp [hr0]
    rw [hF0] at htend
    obtain ⟨T, hT⟩ := (tendsto_atTop.mp htend 1).exists
    linarith
  · obtain ⟨hγ_univ, -, -⟩ := isGeodesicCurveOn_univ_riemannianExp_smul (I := I) p u
    have hr_cont : Continuous r :=
      continuous_ricciTensor_curveVelocity_of_isGeodesicCurveOn_univ hγ_univ
    set C₀ : ℝ := ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2
    set A₀ : ℝ := ∫ t in (0 : ℝ)..1, Real.smoothTransition t ^ 2 * r t
    set F1 : ℝ := ∫ t in (0 : ℝ)..1, r t
    set M₀ : ℝ := ((Module.finrank ℝ E : ℝ) - 1) * (2 * C₀) - A₀ + F1 + 1
    obtain ⟨B, hB⟩ := eventually_atTop.mp (tendsto_atTop.mp htend M₀)
    set b : ℝ := max 1 B
    have hb1 : 1 ≤ b := le_max_left 1 B
    have hF_ge : ∀ t ∈ Icc b (b + 1), M₀ ≤ ∫ s in (0 : ℝ)..t, r s :=
      fun t ht ↦ hB t ((le_max_right 1 B).trans ht.1)
    have hlow := le_integral_ambroseCutoff_sq_mul hb1 hr_cont hF_ge
    have hhigh := integral_mul_ricciTensor_le_of_isometry_riemannianExp_smul hu1 hiso
      (by linarith : 0 ≤ b + 1) (contDiff_ambroseCutoff b)
      (ambroseCutoff_zero b) (ambroseCutoff_add_one b)
    rw [integral_deriv_ambroseCutoff_sq hb1] at hhigh
    change A₀ - F1 + M₀ ≤ ∫ t in (0 : ℝ)..(b + 1), ambroseCutoff b t ^ 2 * r t at hlow
    change ∫ t in (0 : ℝ)..(b + 1), ambroseCutoff b t ^ 2 * r t ≤
      ((Module.finrank ℝ E : ℝ) - 1) * (2 * C₀) at hhigh
    dsimp only [M₀] at hlow
    linarith

/-- **Ambrose's Compactness Theorem (all-geodesic specialization).** If `(M, g)` is a complete
boundaryless `C^∞` Riemannian manifold and `p : M` is a basepoint such that every all-time
unit-speed geodesic `γ : ℝ → M` issuing from `p` (`γ 0 = p`, `‖curveVelocity I γ 0‖ = 1`) satisfies
`Tendsto (fun T ↦ ∫ t in 0..T, Ric(γ'(t), γ'(t))) atTop atTop`, then `M` is compact. -/
theorem compactSpace_of_completeSpace_of_forall_geodesic_tendsto_integral_ricciTensor
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {p : M}
    (hRic : ∀ γ : ℝ → M, IsGeodesicCurveOn I γ univ → γ 0 = p → ‖curveVelocity I γ 0‖ = 1 →
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
        atTop atTop) :
    CompactSpace M := by
  refine compactSpace_of_completeSpace_of_tendsto_integral_ricciTensor (I := I) ⟨p, ?_⟩
  intro u hu1 _
  obtain ⟨hγ_univ, hvel0, -⟩ := isGeodesicCurveOn_univ_riemannianExp_smul (I := I) p u
  exact hRic _ hγ_univ (by simp) (hvel0.trans hu1)

/-- **Intrinsic Ambrose Compactness Theorem** on a preconnected Hausdorff boundaryless `C^∞`
Riemannian manifold `(M, g)` (without a pre-installed `MetricSpace M`): if `(M, g)` is geodesically
complete at `p : M` and every all-time unit-speed geodesic from `p` has cumulative Ricci curvature
diverging to `+∞`, then `M` is compact. -/
theorem compactSpace_of_isGeodesicallyCompleteAt_of_tendsto_integral_ricciTensor
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} (hcomp : IsGeodesicallyCompleteAt I M p)
    (hRic : ∀ γ : ℝ → M, IsGeodesicCurveOn I γ univ → γ 0 = p → ‖curveVelocity I γ 0‖ = 1 →
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
        atTop atTop) :
    CompactSpace M := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : CompleteSpace M := (completeSpace_iff_isGeodesicallyCompleteAt (I := I) p).mpr hcomp
  exact compactSpace_of_completeSpace_of_forall_geodesic_tendsto_integral_ricciTensor
    (I := I) hRic

end AmbroseCompactness

end TauCeti.Manifold

/-! ### 4. Positive and sharpness witnesses on `S² ⊂ ℝ³` and `ℝ²` -/

namespace Riemannian

section SphereWitness
open TauCeti TauCeti.Manifold

private instance instFactFinrankEuclideanSpaceThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **Positive quantitative witness on the unit two-sphere `S² ⊂ ℝ³` (`[0, π]` Wirtinger inequality
and sharpness at `sin`).** Along a minimizing great-circle meridian on
`sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, `integral_mul_ricciTensor_le_of_pathELength_eq_edist`
yields `∫ t in 0..π, φ t ^ 2 ≤ ∫ t in 0..π, deriv φ t ^ 2` for every smooth `φ` vanishing at `0`
and `π`, with equality `π / 2` attained by `φ = Real.sin`. -/
theorem integral_sq_le_integral_deriv_sq_sphere_three :
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ 0 = 0 → φ Real.pi = 0 →
      ∫ t in (0 : ℝ)..Real.pi, φ t ^ 2 ≤ ∫ t in (0 : ℝ)..Real.pi, deriv φ t ^ 2) ∧
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2 = Real.pi / 2 ∧
      ∫ t in (0 : ℝ)..Real.pi, deriv Real.sin t ^ 2 = Real.pi / 2) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := connectedSpace_sphere 2
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
  let ms : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    MetricSpace.ofRiemannianMetric (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  refine ⟨fun φ hφ hφ0 hφpi ↦ ?_, ?_⟩
  · let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 1 1, by simp⟩
    have hpq : ⟪(p : EuclideanSpace ℝ (Fin 3)), (q : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
      simp [p, q, EuclideanSpace.inner_single_right]
    let γ := sphereGreatCircle p q hpq
    have hγ_univ : IsGeodesicCurveOn (𝓡 2) γ univ :=
      isGeodesicCurveOn_univ.mpr (isGeodesicCurve_sphereGreatCircle p q hpq)
    have hγ : IsGeodesicCurveOn (𝓡 2) γ (Icc 0 Real.pi) :=
      hγ_univ.mono (uniqueDiffOn_Icc Real.pi_pos) (subset_univ _)
    have hvel_eq : ∀ t ∈ Icc 0 Real.pi,
        curveVelocityWithin (𝓡 2) γ (Icc 0 Real.pi) t = curveVelocity (𝓡 2) γ t := fun t ht ↦ by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t :=
        (hγ_univ.contMDiffOn_infty.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
      rw [← curveVelocityWithin_univ,
        ← curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc Real.pi_pos t ht)
          hmd.mdifferentiableWithinAt]
    have hunit : ‖curveVelocityWithin (𝓡 2) γ (Icc 0 Real.pi) 0‖ = 1 := by
      rw [hvel_eq 0 ⟨le_rfl, Real.pi_pos.le⟩]
      exact norm_curveVelocity_sphereGreatCircle p q hpq 0
    have hγ_end : γ Real.pi = -p := by
      simpa only [γ, zero_add, sphereGreatCircle_zero] using
        antiperiodic_sphereGreatCircle p q hpq 0
    have hmin : pathELength (𝓡 2) γ 0 Real.pi =
        @edist _ ms.toEMetricSpace.toEDist (γ 0) (γ Real.pi) := by
      have hlen : pathELength (𝓡 2) γ 0 Real.pi = ENNReal.ofReal Real.pi := by
        simpa only [sub_zero] using pathELength_eq_of_norm_curveVelocity_eq_one (I := 𝓡 2)
          (a := 0) (b := Real.pi) (fun t _ ↦ norm_curveVelocity_sphereGreatCircle p q hpq t)
      change pathELength (𝓡 2) γ 0 Real.pi = riemannianEDist (𝓡 2) (γ 0) (γ Real.pi)
      rw [hlen, show γ 0 = p from sphereGreatCircle_zero p q hpq, hγ_end,
        riemannianEDist_neg_sphere (by omega) p]
    have hbound := @integral_mul_ricciTensor_le_of_pathELength_eq_edist
      (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _ (𝓡 2) _
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms.toEMetricSpace _ _ _ _ _
      γ Real.pi Real.pi_pos.le hγ hunit hmin φ hφ hφ0 hφpi
    have hlhs : ∫ t in (0 : ℝ)..Real.pi, φ t ^ 2 *
        (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor (γ t)
          (curveVelocityWithin (𝓡 2) γ (Icc 0 Real.pi) t)
          (curveVelocityWithin (𝓡 2) γ (Icc 0 Real.pi) t) =
        ∫ t in (0 : ℝ)..Real.pi, φ t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
      have ht : t ∈ Icc 0 Real.pi := uIcc_of_le Real.pi_pos.le ▸ ht_u
      rw [hvel_eq t ht, ricciTensor_sphere, real_inner_self_eq_norm_sq,
        norm_curveVelocity_sphereGreatCircle]
      norm_num
    have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) = 1 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [hlhs, hdim, one_mul] at hbound
    exact hbound
  · refine ⟨?_, ?_⟩
    · rw [integral_sin_sq]
      simp only [Real.sin_zero, Real.cos_zero, mul_one, Real.sin_pi, Real.cos_pi, mul_neg,
        neg_zero, sub_self, zero_add, sub_zero]
    · have hderiv : (fun t : ℝ ↦ deriv Real.sin t ^ 2) = fun t ↦ Real.cos t ^ 2 := by
        ext t; rw [Real.deriv_sin]
      rw [hderiv, integral_cos_sq]
      simp only [Real.sin_zero, Real.cos_zero, mul_zero, Real.sin_pi, Real.cos_pi,
        sub_self, zero_add, sub_zero]

/-- **Positive compactness witness on `S² ⊂ ℝ³`.** Equipped with its intrinsic Riemannian metric,
`sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is geodesically complete, every all-time unit-speed
geodesic satisfies `∫ t in 0..T, Ric(γ'(t), γ'(t)) = T → +∞`, and
`compactSpace_of_isGeodesicallyCompleteAt_of_tendsto_integral_ricciTensor` recovers compactness of
`S²`. -/
theorem tendsto_integral_ricciTensor_and_compactSpace_sphere_three :
    let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    IsGeodesicallyCompleteAt (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀ ∧
      (∀ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsGeodesicCurveOn (𝓡 2) γ univ → ‖curveVelocity (𝓡 2) γ 0‖ = 1 →
        (∀ T : ℝ, ∫ t in (0 : ℝ)..T,
          (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor (γ t)
            (curveVelocity (𝓡 2) γ t) (curveVelocity (𝓡 2) γ t) = T) ∧
        Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
          (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor (γ t)
            (curveVelocity (𝓡 2) γ t) (curveVelocity (𝓡 2) γ t)) atTop atTop) ∧
      CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := connectedSpace_sphere 2
  intro p₀
  have hcomp : IsGeodesicallyCompleteAt (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀ :=
    isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 2) p₀
  have hgeo_ric : ∀ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsGeodesicCurveOn (𝓡 2) γ univ → ‖curveVelocity (𝓡 2) γ 0‖ = 1 →
      (∀ T : ℝ, ∫ t in (0 : ℝ)..T,
        (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor (γ t)
          (curveVelocity (𝓡 2) γ t) (curveVelocity (𝓡 2) γ t) = T) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor (γ t)
          (curveVelocity (𝓡 2) γ t) (curveVelocity (𝓡 2) γ t)) atTop atTop := by
    intro γ hγ hunit
    have hconst : ∀ t : ℝ,
        (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor (γ t)
          (curveVelocity (𝓡 2) γ t) (curveVelocity (𝓡 2) γ t) = 1 := fun t ↦ by
      have hnorm : ‖curveVelocity (𝓡 2) γ t‖ = 1 := by
        rw [← curveVelocityWithin_univ] at hunit ⊢
        exact (hγ.norm_curveVelocityWithin_eq isPreconnected_univ (mem_univ t)
          (mem_univ 0)).trans hunit
      rw [ricciTensor_sphere, real_inner_self_eq_norm_sq, hnorm]
      norm_num
    have hint_eq : ∀ T : ℝ, ∫ t in (0 : ℝ)..T,
        (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor (γ t)
          (curveVelocity (𝓡 2) γ t) (curveVelocity (𝓡 2) γ t) = T := fun T ↦ by
      simp_rw [hconst]
      simp
    refine ⟨hint_eq, ?_⟩
    simp_rw [hint_eq]
    exact tendsto_id
  exact ⟨hcomp, hgeo_ric,
    compactSpace_of_isGeodesicallyCompleteAt_of_tendsto_integral_ricciTensor (I := 𝓡 2) hcomp
      (fun γ hγ _ hunit ↦ (hgeo_ric γ hγ hunit).2)⟩

end SphereWitness

section EuclideanSharpness
open TauCeti.Manifold

/-- **Sharpness witness on flat `EuclideanSpace ℝ (Fin 2)`.** Flat `ℝ²` is a complete
`2`-dimensional boundaryless `C^∞` Riemannian manifold with `Ric = 0`; every unit vector `u` at
`p : ℝ²` generates an isometric radial ray `t ↦ exp_p (t • u)` on `Ici 0` whose cumulative Ricci
integral is identically `0` (bounded below, yet not tending to `+∞`), and `ℝ²` is noncompact. -/
theorem completeSpace_integral_ricciTensor_zero_not_compactSpace_euclideanSpace :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ (p : EuclideanSpace ℝ (Fin 2))
          (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p),
        ‖u‖ = 1 →
        Isometry (fun t : Ici (0 : ℝ) ↦
          riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) p
            ((t : ℝ) • u)) ∧
        ∀ T : ℝ, ∫ t in (0 : ℝ)..T,
          (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2))).ricciTensor
              (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) p (t • u))
              (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                (fun s ↦ riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                  (EuclideanSpace ℝ (Fin 2)) p (s • u)) t)
              (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                (fun s ↦ riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                  (EuclideanSpace ℝ (Fin 2)) p (s • u)) t) = 0) ∧
      ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, ?_,
    not_compactSpace_iff.mpr inferInstance⟩
  intro p u hu
  refine ⟨Isometry.of_dist_eq fun s t ↦ ?_, fun T ↦ ?_⟩
  · rw [riemannianExp_model_space, riemannianExp_model_space, dist_add_left, dist_eq_norm,
      ← map_sub, ← sub_smul, ← norm_tangentSpace_vectorSpace, norm_smul, hu, mul_one,
      Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq]
  · refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
    rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]; rfl

end EuclideanSharpness

end Riemannian

end
