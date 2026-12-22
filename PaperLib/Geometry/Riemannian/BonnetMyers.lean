module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import PaperLib.Geometry.Riemannian.SecondVariation
public import TauCeti.AlgebraicTopology.UniversalCover.Compact
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Geometry.Sphere.Connected

import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# The Bonnet–Myers Diameter, Compactness, and Finite Fundamental Group Theorem

Pointwise sectional-to-Ricci curvature bounds (`namespace CovariantDerivative`), the Bonnet–Myers
length bound for minimizing geodesic segments, pairwise distance bound, diameter bound, compactness,
and finiteness of the fundamental group via the universal Riemannian covering
(`namespace TauCeti.Manifold`), plus sharpness witnesses on round unit spheres and flat Euclidean
space (`namespace TauCeti`).

## Main declarations
* `CovariantDerivative.sum_inner_curvatureTensor_orthogonal_eq_ricciTensor`,
  `CovariantDerivative.le_ricciTensor_of_le_sectionalCurvature_fixed`,
  `CovariantDerivative.ricciTensor_le_of_sectionalCurvature_le_fixed`,
  `CovariantDerivative.le_ricciTensor_of_le_sectionalCurvature`,
  `CovariantDerivative.ricciTensor_pos_of_sectionalCurvature_pos`: orthogonal curvature trace and
  pointwise sectional-to-Ricci bridges.
* `TauCeti.Manifold.sub_le_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge`,
  `TauCeti.Manifold.le_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge`,
  `TauCeti.Manifold.pathELength_le_ofReal_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge`,
  `TauCeti.Manifold.dist_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge`,
  `TauCeti.Manifold.isBounded_univ_of_completeSpace_of_ricciTensor_ge`,
  `TauCeti.Manifold.diam_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge`,
  `TauCeti.Manifold.compactSpace_of_completeSpace_of_ricciTensor_ge`,
  `TauCeti.Manifold.riemannianEDist_le_pi_div_sqrt_of_isGeodesicallyCompleteAt_of_ricciTensor_ge`,
  `TauCeti.Manifold.compactSpace_of_isGeodesicallyCompleteAt_of_ricciTensor_ge`,
  `TauCeti.Manifold.finite_fundamentalGroup_of_completeSpace_of_ricciTensor_ge`,
  `TauCeti.Manifold.finite_fundamentalGroup_of_isGeodesicallyCompleteAt_of_ricciTensor_ge`,
  `TauCeti.Manifold.compactSpace_of_completeSpace_of_sectionalCurvature_ge`,
  `TauCeti.Manifold.finite_fundamentalGroup_of_completeSpace_of_sectionalCurvature_ge`.
* `TauCeti.riemannianEDist_neg_sphere`, `TauCeti.riemannianEDist_sphere_le_pi`,
  `TauCeti.iSup_riemannianEDist_sphere_eq_pi`, `TauCeti.diam_ofRiemannianMetric_sphere_eq_pi`,
  `TauCeti.completeSpace_and_ricciTensor_eq_zero_and_not_compactSpace_euclideanSpace`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Orthogonal curvature trace and sectional-to-Ricci bridges -/
namespace CovariantDerivative
section SectionalRicci
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Orthogonal-complement trace formula for Ricci curvature.** Because `R(w, w) w = 0`, the sum of
`⟪R(e_i, w) w, e_i⟫` over any orthonormal basis `(e_i)` of `(ℝ ∙ w)ᗮ` equals
`cov.ricciTensor x w w` for every `w` (including `w = 0`). -/
theorem sum_inner_curvatureTensor_orthogonal_eq_ricciTensor
    (x : M) (w : TangentSpace I x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (ℝ ∙ w)ᗮ) :
    ∑ i : ι, ⟪cov.curvatureTensor x (b i : TangentSpace I x) w w,
      (b i : TangentSpace I x)⟫_ℝ = cov.ricciTensor x w w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · let bFull := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [cov.ricciTensor_eq_sum_inner x bFull w w]
    let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      { toFun := fun z ↦ cov.curvatureTensor x z w w
        map_add' := fun u z ↦ by simp
        map_smul' := fun c z ↦ by simp }
    have hAw : A w = 0 := by
      dsimp only [A]; rw [LinearMap.coe_mk, AddHom.coe_mk, cov.curvatureTensor_self]; simp
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hdecomp : ∀ u : TangentSpace I x,
        u = (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w +
          ∑ i : ι, ⟪(b i : TangentSpace I x), u⟫_ℝ • (b i : TangentSpace I x) := fun u ↦ by
      have hu_orth : u - (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w ∈ (ℝ ∙ w)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hw_sq,
          real_inner_comm u w, sub_self]
      let uOrth : (ℝ ∙ w)ᗮ := ⟨u - (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w, hu_orth⟩
      have hval : (∑ i : ι, ⟪b i, uOrth⟫_ℝ • (b i : TangentSpace I x)) =
          u - (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr' uOrth)
      have hinner : ∀ i : ι, ⟪b i, uOrth⟫_ℝ = ⟪(b i : TangentSpace I x), u⟫_ℝ := fun i ↦ by
        change ⟪(b i : TangentSpace I x), u - (⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = _
        rw [inner_sub_right, real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).property, mul_zero, sub_zero]
      simp_rw [← hinner, hval]; abel
    have hexpand : ∀ j, ⟪bFull j, A (bFull j)⟫_ℝ =
        ∑ i : ι, ⟪(b i : TangentSpace I x), bFull j⟫_ℝ *
          ⟪bFull j, A (b i : TangentSpace I x)⟫_ℝ := fun j ↦ by
      have hAj : A (bFull j) =
          ∑ i : ι, ⟪(b i : TangentSpace I x), bFull j⟫_ℝ • A (b i : TangentSpace I x) := by
        conv_lhs => rw [hdecomp (bFull j)]
        rw [map_add, map_smul, hAw, smul_zero, zero_add, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul A _ _
      rw [hAj, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]
    change ∑ i : ι, ⟪A (b i : TangentSpace I x), (b i : TangentSpace I x)⟫_ℝ =
      ∑ j, ⟪bFull j, A (bFull j)⟫_ℝ
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bFull.sum_inner_mul_inner (b i : TangentSpace I x) (A (b i : TangentSpace I x))]
    exact real_inner_comm _ _

omit [T2Space M] [IsManifold I ∞ M] in
private theorem sum_det_gram_stdOrthonormalBasis (x : M) (v : TangentSpace I x) :
    ∑ i, (Matrix.gram ℝ ![stdOrthonormalBasis ℝ (TangentSpace I x) i, v]).det =
      ((Module.finrank ℝ E : ℝ) - 1) * ‖v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (Matrix.gram ℝ ![b i, v]).det =
      ∑ i, (‖v‖ ^ 2 - ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ) := Finset.sum_congr rfl fun i _ ↦ by
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hbi, real_inner_comm (b i) v]; ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, b.sum_inner_mul_inner v v, TauCeti.finrank_tangentSpace,
    real_inner_self_eq_norm_sq]; ring

/-- **Lower Ricci bound from a lower sectional-curvature bound along planes through `v`.** -/
theorem le_ricciTensor_of_le_sectionalCurvature_fixed
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {x : M} {v : TangentSpace I x} {k : ℝ}
    (hK : ∀ u : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      k ≤ cov.sectionalCurvature hcov x u v) :
    ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤ cov.ricciTensor x v v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hnum := (cov.forall_le_sectionalCurvature_fixed_iff hcov x v k).mp hK
  rw [cov.ricciTensor_eq_sum_inner x b v v]
  calc ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2
      = k * ∑ i, (Matrix.gram ℝ ![b i, v]).det := by
          rw [sum_det_gram_stdOrthonormalBasis]; ring
    _ = ∑ i, k * (Matrix.gram ℝ ![b i, v]).det := Finset.mul_sum _ _ _
    _ ≤ ∑ i, ⟪b i, cov.curvatureTensor x (b i) v v⟫_ℝ :=
          Finset.sum_le_sum fun i _ ↦ by rw [real_inner_comm]; exact hnum (b i)

/-- **Upper Ricci bound from an upper sectional-curvature bound along planes through `v`.** -/
theorem ricciTensor_le_of_sectionalCurvature_le_fixed
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {x : M} {v : TangentSpace I x} {k : ℝ}
    (hK : ∀ u : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      cov.sectionalCurvature hcov x u v ≤ k) :
    cov.ricciTensor x v v ≤ ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hnum := (cov.forall_sectionalCurvature_le_fixed_iff hcov x v k).mp hK
  rw [cov.ricciTensor_eq_sum_inner x b v v]
  calc ∑ i, ⟪b i, cov.curvatureTensor x (b i) v v⟫_ℝ
      ≤ ∑ i, k * (Matrix.gram ℝ ![b i, v]).det :=
          Finset.sum_le_sum fun i _ ↦ by rw [real_inner_comm]; exact hnum (b i)
    _ = k * ∑ i, (Matrix.gram ℝ ![b i, v]).det := (Finset.mul_sum _ _ _).symm
    _ = ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 := by
          rw [sum_det_gram_stdOrthonormalBasis]; ring

/-- **Pointwise lower Ricci bound from a lower sectional-curvature bound at `x`.** If every tangent
two-plane at `x` has sectional curvature at least `k`, then
`((finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤ cov.ricciTensor x v v` for every `v : TangentSpace I x`. -/
theorem le_ricciTensor_of_le_sectionalCurvature
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {x : M} {k : ℝ}
    (hK : ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      k ≤ cov.sectionalCurvature hcov x u v)
    (v : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤ cov.ricciTensor x v v :=
  cov.le_ricciTensor_of_le_sectionalCurvature_fixed hcov (fun u huv ↦ hK u v huv)

/-- **Strict positivity of Ricci curvature from strictly positive sectional curvature** in dimension
`finrank ℝ E ≥ 2` on any nonzero tangent vector `v ≠ 0`. -/
theorem ricciTensor_pos_of_sectionalCurvature_pos
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hn : 2 ≤ Module.finrank ℝ E) {x : M} {v : TangentSpace I x} (hv : v ≠ 0)
    (hK : ∀ u : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      0 < cov.sectionalCurvature hcov x u v) :
    0 < cov.ricciTensor x v v := by
  let W := (ℝ ∙ v)ᗮ
  have hfin_W : 0 < Module.finrank ℝ W := by
    have h1 : Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ W =
        Module.finrank ℝ (TangentSpace I x) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv, TauCeti.finrank_tangentSpace] at h1; omega
  let bOrth := stdOrthonormalBasis ℝ W
  rw [← cov.sum_inner_curvatureTensor_orthogonal_eq_ricciTensor x v bOrth]
  refine Finset.sum_pos (fun i _ ↦ ?_)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hfin_W))
  let u : TangentSpace I x := bOrth i
  have hu_norm : ‖u‖ = 1 := bOrth.orthonormal.1 i
  have horth : ⟪u, v⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bOrth i).property
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdet : 0 < (Matrix.gram ℝ ![u, v]).det := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, horth]; nlinarith
  have hpos := hK u (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdet.ne')
  rw [cov.sectionalCurvature_apply] at hpos
  exact (div_pos_iff_of_pos_right hdet).mp hpos
end SectionalRicci
end CovariantDerivative

/-! ### 2. Bonnet–Myers geodesic length, diameter, compactness, and finite `π₁` -/
namespace TauCeti.Manifold

section BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Pointwise trace of the tidal curvature operator over the parallel-transported normal frame along
a unit-speed geodesic segment `γ` on `[a, b]`. -/
private theorem sum_curvatureTensor_geodesicParallelSection_eq_ricciTensor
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

/-- **Bonnet–Myers Theorem, Part (a) (general interval `[a, b]`).** On a boundaryless `C^∞`
Riemannian manifold `(M, g)` of dimension `n = finrank ℝ E ≥ 2` whose extended metric agrees with
the Riemannian extended distance (`[IsRiemannianManifold I M]`), if
`Ric_x(v, v) ≥ (n - 1) k ‖v‖²` everywhere for some `k > 0`, then every unit-speed minimizing
geodesic segment `γ : [a, b] → M` (`a ≤ b`) satisfies `b - a ≤ π / √k`. -/
theorem sub_le_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hunit : ‖curveVelocityWithin I γ (Icc a b) a‖ = 1)
    (hmin : pathELength I γ a b = edist (γ a) (γ b)) :
    b - a ≤ Real.pi / Real.sqrt k := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  by_contra! hgt
  set L := b - a
  have hL_pos : 0 < L := (div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)).trans hgt
  have hab_lt : a < b := sub_pos.mp hL_pos
  have hnorm_vel : ∀ t ∈ Icc a b, ‖curveVelocityWithin I γ (Icc a b) t‖ = 1 :=
    fun t ht ↦ (hγ.norm_curveVelocityWithin_eq isPreconnected_Icc ht ⟨le_rfl, hab⟩).trans hunit
  set v₀ := curveVelocityWithin I γ (Icc a b) a
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  let W₀ := (ℝ ∙ v₀)ᗮ
  have hfin_W₀ : Module.finrank ℝ W₀ = Module.finrank ℝ E - 1 := by
    have h1 : Module.finrank ℝ (ℝ ∙ v₀) + Module.finrank ℝ W₀ =
        Module.finrank ℝ (TangentSpace I (γ a)) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
    rw [finrank_span_singleton hv₀_ne, TauCeti.finrank_tangentSpace] at h1; omega
  let bOrth := stdOrthonormalBasis ℝ W₀
  let f : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * (t - a) / L)
  have hf_smooth : ContDiff ℝ ∞ f :=
    Real.contDiff_sin.comp (((contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const L)
  have hf_deriv : ∀ t, HasDerivAt f ((Real.pi / L) * Real.cos (Real.pi * (t - a) / L)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - a) / L) (Real.pi / L) t :=
      ((((hasDerivAt_id t).sub_const a).const_mul Real.pi).div_const L).congr_deriv (by ring)
    exact ((Real.hasDerivAt_sin (Real.pi * (t - a) / L)).comp t hlin).congr_deriv (mul_comm _ _)
  let g : Fin (Module.finrank ℝ W₀) → ℝ → ℝ := fun i t ↦
    (Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2 -
      Real.sin (Real.pi * (t - a) / L) ^ 2 *
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t)
          (geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t)
          (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t),
          geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t⟫_ℝ
  have hnonneg_each : ∀ i : Fin (Module.finrank ℝ W₀), 0 ≤ ∫ t in a..b, g i t := fun i ↦ by
    let E_i := geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a))
    let V_i : ∀ t, TangentSpace I (γ t) := fun t ↦ f t • E_i t
    have hEi_smooth := contMDiffOn_geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a))
    have hVi_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (V_i t)) (Icc a b) :=
      hf_smooth.contMDiff.contMDiffOn.smul_totalSpace hEi_smooth
    have hVi_a : V_i a = 0 := by dsimp only [V_i, f]; simp
    have hVi_b : V_i b = 0 := by
      dsimp only [V_i, f]
      rw [show b - a = L from rfl, mul_div_cancel_right₀ _ hL_pos.ne', Real.sin_pi, zero_smul]
    refine le_trans (geodesicIndexForm_nonneg_of_pathELength_eq_edist hab hγ hmin
      hVi_smooth hVi_a hVi_b) (le_of_eq ?_)
    rw [geodesicIndexForm_def, uIcc_of_le hab]
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc a b := uIcc_of_le hab ▸ ht_u
    have hEi_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ E_i (γ t)) (Icc a b) t :=
      differentiableWithinAt_sectionCoord γ E_i
        ((hEi_smooth t ht).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hDtVi : alongCurveWithin (leviCivitaConnection I M) γ V_i (Icc a b) t =
        ((Real.pi / L) * Real.cos (Real.pi * (t - a) / L)) • E_i t := by
      rw [alongCurveWithin_smul (leviCivitaConnection I M) γ E_i f (Icc a b)
        (hf_deriv t).differentiableAt.differentiableWithinAt hEi_coord,
        (hf_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab_lt t ht),
        alongCurveWithin_geodesicParallelSection hγ hab _ ht, smul_zero, add_zero]
    have hnorm_Ei : ‖E_i t‖ = 1 :=
      (norm_geodesicParallelSection hγ hab _ ht).trans (bOrth.orthonormal.1 i)
    dsimp only [g]
    rw [hDtVi, real_inner_self_eq_norm_sq, norm_smul, hnorm_Ei, mul_one, Real.norm_eq_abs,
      sq_abs, mul_pow]
    dsimp only [V_i, f]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring
  have hsum_nonneg : 0 ≤ ∑ i : Fin (Module.finrank ℝ W₀), ∫ t in a..b, g i t :=
    Finset.sum_nonneg fun i _ ↦ hnonneg_each i
  have hvel_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc a b) t)) (Icc a b) :=
    hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦
      (curveVelocityLiftWithin_apply γ (Icc a b) t).symm
  have hint_each : ∀ i : Fin (Module.finrank ℝ W₀),
      IntervalIntegrable (g i) volume a b := fun i ↦ by
    have hsec := contMDiffOn_geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a))
    have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      hsec hvel_smooth hvel_smooth
    have hcurv_cont : ContinuousOn (fun t ↦
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t)
          (geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t)
          (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t),
          geodesicParallelSection hγ hab (bOrth i : TangentSpace I (γ a)) t⟫_ℝ) (Icc a b) :=
      ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
        hR.continuousOn hsec.continuousOn
    have hcos_cont : ContinuousOn
        (fun t : ℝ ↦ (Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2) (Icc a b) := by
      fun_prop
    have hsin_cont : ContinuousOn
        (fun t : ℝ ↦ Real.sin (Real.pi * (t - a) / L) ^ 2) (Icc a b) := by fun_prop
    exact (hcos_cont.sub (hsin_cont.mul hcurv_cont)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i] at hsum_nonneg
  have hpointwise_le : ∀ t ∈ Icc a b,
      ∑ i : Fin (Module.finrank ℝ W₀), g i t ≤
        ((Module.finrank ℝ E : ℝ) - 1) *
          ((Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2 -
            k * Real.sin (Real.pi * (t - a) / L) ^ 2) := fun t ht ↦ by
    have htrace := sum_curvatureTensor_geodesicParallelSection_eq_ricciTensor hab hγ bOrth ht
    have hcast_fin : (Module.finrank ℝ W₀ : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
      rw [hfin_W₀, Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, htrace, hcast_fin]
    have hRic_t := hRic (γ t) (curveVelocityWithin I γ (Icc a b) t)
    rw [hnorm_vel t ht, one_pow, mul_one] at hRic_t
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (t - a) / L) ^ 2 := sq_nonneg _
    nlinarith
  have hrhs_int : IntervalIntegrable (fun t : ℝ ↦
      ((Module.finrank ℝ E : ℝ) - 1) *
        ((Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2 -
          k * Real.sin (Real.pi * (t - a) / L) ^ 2)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hsum_int : IntervalIntegrable (fun t ↦ ∑ i, g i t) volume a b := by
    have hfn : (fun t ↦ ∑ i, g i t) = ∑ i, g i := by ext t; simp
    rw [hfn]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_each i
  have hint_le := intervalIntegral.integral_mono_on hab hsum_int hrhs_int hpointwise_le
  have hrhs_eval : ∫ t in a..b,
      ((Module.finrank ℝ E : ℝ) - 1) *
        ((Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2 -
          k * Real.sin (Real.pi * (t - a) / L) ^ 2) =
      ((Module.finrank ℝ E : ℝ) - 1) * (L / 2) * ((Real.pi / L) ^ 2 - k) := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ ((Module.finrank ℝ E : ℝ) - 1) *
        ((Real.pi / L) ^ 2 * Real.cos (Real.pi * u / L) ^ 2 -
          k * Real.sin (Real.pi * u / L) ^ 2)) a (a := a) (b := b)
    rw [sub_self, show b - a = L from rfl] at hshift
    have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL_pos.ne'
    have hcos : ∫ t in (0 : ℝ)..L, Real.cos (Real.pi * t / L) ^ 2 = L / 2 := by
      have h1 : (fun t : ℝ ↦ Real.cos (Real.pi * t / L) ^ 2) =
          fun t : ℝ ↦ Real.cos ((Real.pi / L) * t) ^ 2 := by
        ext t; rw [div_mul_eq_mul_div]
      rw [h1, intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) hc,
        mul_zero, div_mul_cancel₀ _ hL_pos.ne', integral_cos_sq]
      simp only [inv_div, Real.cos_pi, Real.sin_pi, mul_zero, Real.cos_zero, Real.sin_zero,
        sub_self, zero_add, sub_zero, smul_eq_mul]; field_simp
    have hsin : ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 = L / 2 := by
      have h1 : (fun t : ℝ ↦ Real.sin (Real.pi * t / L) ^ 2) =
          fun t : ℝ ↦ Real.sin ((Real.pi / L) * t) ^ 2 := by
        ext t; rw [div_mul_eq_mul_div]
      rw [h1, intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2) hc,
        mul_zero, div_mul_cancel₀ _ hL_pos.ne', integral_sin_sq]
      simp only [inv_div, Real.sin_zero, Real.cos_zero, mul_one, Real.sin_pi, Real.cos_pi,
        mul_neg, neg_zero, sub_self, zero_add, sub_zero, smul_eq_mul]; field_simp
    rw [hshift, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin]; ring
  rw [hrhs_eval] at hint_le
  have hn_pos : 0 < (Module.finrank ℝ E : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) from Nat.ofNat_le_cast.mpr hn]
  have hpi_lt : Real.pi / L < Real.sqrt k := by
    rw [div_lt_iff₀ hL_pos, mul_comm]; exact (div_lt_iff₀ (Real.sqrt_pos.mpr hk)).mp hgt
  have hsq_lt : (Real.pi / L) ^ 2 < k :=
    (pow_lt_pow_left₀ hpi_lt (by positivity) two_ne_zero).trans_eq (Real.sq_sqrt hk.le)
  have hrhs_neg : ((Module.finrank ℝ E : ℝ) - 1) * (L / 2) * ((Real.pi / L) ^ 2 - k) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hn_pos (half_pos hL_pos)) (sub_neg.mpr hsq_lt)
  linarith

/-- **Bonnet–Myers Theorem, Part (a) (length bound for unit-speed minimizing geodesics on
`[0, L]`).** Let `(M, g)` be a boundaryless `C^∞` Riemannian manifold of dimension
`n = finrank ℝ E ≥ 2` whose extended metric agrees with the Riemannian extended distance
(`[IsRiemannianManifold I M]`), and suppose `Ric_x(v, v) ≥ (n - 1) k ‖v‖²` for some `k > 0`. Then
every unit-speed minimizing geodesic segment `γ : [0, L] → M` (`0 ≤ L`) satisfies `L ≤ π / √k`. -/
theorem le_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L) (hγ : IsGeodesicCurveOn I γ (Icc 0 L))
    (hunit : ‖curveVelocityWithin I γ (Icc 0 L) 0‖ = 1)
    (hmin : pathELength I γ 0 L = edist (γ 0) (γ L)) :
    L ≤ Real.pi / Real.sqrt k := by
  simpa only [sub_zero] using
    sub_le_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge hn hk hRic hL hγ hunit hmin

/-- **Bonnet–Myers Theorem, Part (a) (length bound for arbitrary-speed minimizing geodesics).**
Under the hypotheses of Bonnet–Myers, every minimizing geodesic segment `γ : [a, b] → M` (`a ≤ b`,
including constant geodesics) satisfies `pathELength I γ a b ≤ ENNReal.ofReal (π / √k)`. -/
theorem pathELength_le_ofReal_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hmin : pathELength I γ a b = edist (γ a) (γ b)) :
    pathELength I γ a b ≤ ENNReal.ofReal (Real.pi / Real.sqrt k) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · set c := ‖curveVelocityWithin I γ (Icc a b) a‖
    have hlen : pathELength I γ a b = ENNReal.ofReal (c * (b - a)) := by
      rw [hγ.pathELength_eq isPreconnected_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩,
        ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    rcases (norm_nonneg (curveVelocityWithin I γ (Icc a b) a)).eq_or_lt with hc0 | hc_pos
    · rw [hlen, show c = 0 from hc0.symm, zero_mul, ENNReal.ofReal_zero]; exact bot_le
    · set L := c * (b - a)
      have hL_pos : 0 < L := mul_pos hc_pos (sub_pos.mpr hab_lt)
      let φ : ℝ → ℝ := fun s ↦ c⁻¹ * s + a
      have hmaps : MapsTo φ (Icc 0 L) (Icc a b) := fun s ⟨hs0, hsL⟩ ↦
        ⟨by dsimp only [φ]; linarith [mul_nonneg (inv_nonneg.mpr hc_pos.le) hs0], by
          dsimp only [φ]
          have hle : c⁻¹ * s ≤ b - a :=
            (mul_le_mul_of_nonneg_left hsL (inv_nonneg.mpr hc_pos.le)).trans_eq
              (inv_mul_cancel_left₀ hc_pos.ne' (b - a))
          linarith⟩
      have hγφ : IsGeodesicCurveOn I (γ ∘ φ) (Icc 0 L) :=
        hγ.comp_affine c⁻¹ a (uniqueDiffOn_Icc hL_pos) hmaps
      have hvel0 : ‖curveVelocityWithin I (γ ∘ φ) (Icc 0 L) 0‖ = 1 := by
        have hd : HasDerivWithinAt φ c⁻¹ (Icc 0 L) 0 :=
          ((hasDerivAt_const_mul c⁻¹).add_const a).hasDerivWithinAt
        have hcomp := curveVelocityWithin_comp (I := I) (γ := γ) hd hmaps
          (hγ.mdifferentiableOn _ (hmaps ⟨le_rfl, hL_pos.le⟩))
          (uniqueDiffOn_Icc hL_pos 0 ⟨le_rfl, hL_pos.le⟩)
        have hφ0 : φ 0 = a := by dsimp only [φ]; ring
        have htot : TotalSpace.mk' E ((γ ∘ φ) 0) (curveVelocityWithin I (γ ∘ φ) (Icc 0 L) 0) =
            TotalSpace.mk' E (γ a) (c⁻¹ • curveVelocityWithin I γ (Icc a b) a) := by
          rw [hcomp]
          exact congrArg (fun r : ℝ ↦
            TotalSpace.mk' E (γ r) (c⁻¹ • curveVelocityWithin I γ (Icc a b) r)) hφ0
        have hnorm := congrArg (fun z : TangentBundle I M ↦ ‖z.snd‖) htot
        dsimp only at hnorm
        rw [hnorm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos]
        exact inv_mul_cancel₀ hc_pos.ne'
      have hminφ : pathELength I (γ ∘ φ) 0 L = edist ((γ ∘ φ) 0) ((γ ∘ φ) L) := by
        rw [hγφ.pathELength_eq isPreconnected_Icc ⟨le_rfl, hL_pos.le⟩ ⟨hL_pos.le, le_rfl⟩
          ⟨le_rfl, hL_pos.le⟩, ← ofReal_norm, hvel0, ENNReal.ofReal_one, one_mul, sub_zero,
          show (γ ∘ φ) 0 = γ a by simp [φ],
          show (γ ∘ φ) L = γ b by
            dsimp only [Function.comp_apply, φ]
            rw [inv_mul_cancel_left₀ hc_pos.ne' (b - a), sub_add_cancel],
          ← hmin, hlen]
      rw [hlen]
      exact ENNReal.ofReal_le_ofReal (le_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge
        hn hk hRic hL_pos.le hγφ hvel0 hminφ)

/-- **Bonnet–Myers Theorem, Part (b) (sharp pairwise distance bound).** On a complete boundaryless
`C^∞` Riemannian manifold `(M, g)` of dimension `n ≥ 2` with `Ric_x(v, v) ≥ (n - 1) k ‖v‖²`
(`k > 0`), every pair of points satisfies `dist p q ≤ π / √k`. -/
theorem dist_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    (p q : M) :
    dist p q ≤ Real.pi / Real.sqrt k := by
  obtain ⟨γ, hγ, h0, h1, hlen, -⟩ :=
    exists_isGeodesicCurveOn_Icc_pathELength_eq_edist
      (expDomain_eq_univ_of_completeSpace (I := I) p) q
  have hbound := pathELength_le_ofReal_pi_div_sqrt_of_isGeodesicCurveOn_of_ricciTensor_ge
    hn hk hRic zero_le_one hγ (by rw [h0, h1, hlen])
  rw [hlen, edist_dist] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg k))).mp hbound

/-- **Bonnet–Myers Theorem, Part (b) (boundedness).** Under the hypotheses of Bonnet–Myers,
`(Set.univ : Set M)` is metrically bounded. -/
theorem isBounded_univ_of_completeSpace_of_ricciTensor_ge
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    Bornology.IsBounded (Set.univ : Set M) :=
  Metric.isBounded_iff.mpr ⟨Real.pi / Real.sqrt k, fun p _ q _ ↦
    dist_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge hn hk hRic p q⟩

/-- **Bonnet–Myers Theorem, Part (b) (diameter bound).** Under the hypotheses of Bonnet–Myers,
`Metric.diam (Set.univ : Set M) ≤ π / √k`. -/
theorem diam_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    Metric.diam (Set.univ : Set M) ≤ Real.pi / Real.sqrt k :=
  Metric.diam_le_of_forall_dist_le (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg k)) fun p _ q _ ↦
    dist_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge hn hk hRic p q

/-- **Bonnet–Myers Theorem, Part (b) (compactness).** Every complete boundaryless `C^∞` Riemannian
manifold `(M, g)` of dimension `n ≥ 2` with `Ric_x(v, v) ≥ (n - 1) k ‖v‖²` (`k > 0`) is compact. -/
theorem compactSpace_of_completeSpace_of_ricciTensor_ge
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    CompactSpace M := by
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  exact isCompact_univ_iff.mp (Metric.isCompact_of_isClosed_isBounded isClosed_univ
    (isBounded_univ_of_completeSpace_of_ricciTensor_ge hn hk hRic))

/-- **Intrinsic Bonnet–Myers pairwise distance bound** on a preconnected Hausdorff boundaryless
`C^∞` Riemannian manifold `(M, g)` (without a pre-installed `MetricSpace M`): if `(M, g)` is
geodesically complete at some point `x₀` and `Ric_x(v, v) ≥ (n - 1) k ‖v‖²` (`n ≥ 2`, `k > 0`),
then `riemannianEDist I p q ≤ ENNReal.ofReal (π / √k)` for all `p, q : M`. -/
theorem riemannianEDist_le_pi_div_sqrt_of_isGeodesicallyCompleteAt_of_ricciTensor_ge
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x₀ : M} (hcomp : IsGeodesicallyCompleteAt I M x₀)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    (p q : M) :
    riemannianEDist I p q ≤ ENNReal.ofReal (Real.pi / Real.sqrt k) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : CompleteSpace M := (completeSpace_iff_isGeodesicallyCompleteAt (I := I) x₀).mpr hcomp
  rw [← IsRiemannianManifold.out (I := I) p q, edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (dist_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge hn hk hRic p q)

/-- **Intrinsic Bonnet–Myers compactness theorem** on a preconnected Hausdorff boundaryless `C^∞`
Riemannian manifold `(M, g)` (without a pre-installed `MetricSpace M`) that is geodesically complete
at every point (including when `M` is empty). -/
theorem compactSpace_of_isGeodesicallyCompleteAt_of_ricciTensor_ge
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x₀ : M, IsGeodesicallyCompleteAt I M x₀)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    CompactSpace M := by
  cases isEmpty_or_nonempty M with
  | inl _ => infer_instance
  | inr hne =>
    obtain ⟨x₀⟩ := hne
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    have _ : CompleteSpace M :=
      (completeSpace_iff_isGeodesicallyCompleteAt (I := I) x₀).mpr (hcomp x₀)
    exact compactSpace_of_completeSpace_of_ricciTensor_ge (I := I) hn hk hRic

/-- **Intrinsic Bonnet–Myers Theorem, Part (c) (finiteness of `π₁` under geodesic completeness).**
On any Hausdorff boundaryless `C^∞` Riemannian manifold `(M, g)` of dimension `n ≥ 2` with
`Ric_x(v, v) ≥ (n - 1) k ‖v‖²` (`k > 0`), if `(M, g)` is geodesically complete at the basepoint
`p : M`, then `FundamentalGroup M p` is finite. -/
theorem finite_fundamentalGroup_of_isGeodesicallyCompleteAt_of_ricciTensor_ge
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} (hcomp : IsGeodesicallyCompleteAt I M p)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    Finite (FundamentalGroup M p) := by
  let _ : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  let _ : TauCeti.SemilocallySimplyConnectedSpace M := I.semilocallySimplyConnectedSpace M
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hproj_smooth :
      ContMDiff I I ((⊤ : ℕ∞) + 1) (TauCeti.UniversalCover.proj : TauCeti.UniversalCover p → M) :=
    TauCeti.UniversalCover.contMDiff_proj (I := I) (n := (⊤ : ℕ∞) + 1) p
  have hproj_inv : ∀ x : TauCeti.UniversalCover p,
      (mfderiv I I (TauCeti.UniversalCover.proj : TauCeti.UniversalCover p → M) x).IsInvertible :=
    fun x ↦ (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := I) (n := (⊤ : ℕ∞ω)) p)
      |>.isInvertible_mfderiv (by simp) x
  let gU := gM.pullback (TauCeti.UniversalCover.proj (x₀ := p)) hproj_smooth
    (fun x ↦ (hproj_inv x).injective)
  let _ : RiemannianBundle (fun x : TauCeti.UniversalCover p ↦ TangentSpace I x) :=
    ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : TauCeti.UniversalCover p ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gU
  let _ : IsContinuousRiemannianBundle E (fun x : TauCeti.UniversalCover p ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : T2Space (TauCeti.UniversalCover p) := (TauCeti.UniversalCover.isCoveringMap p).t2Space
  let _ : LocallyCompactSpace (TauCeti.UniversalCover p) :=
    Manifold.locallyCompact_of_finiteDimensional I
  let _ : BoundarylessManifold I (TauCeti.UniversalCover p) :=
    (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := I) (n := 1) p).boundarylessManifold
      one_ne_zero
  let _ : MetricSpace (TauCeti.UniversalCover p) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.UniversalCover p)
  have hloc : TauCeti.IsLocalRiemannianIsometry I I
      (TauCeti.UniversalCover.proj : TauCeti.UniversalCover p → M) :=
    ⟨hproj_smooth.of_le le_self_add, hproj_inv, fun x v w ↦ by
      change inner ℝ (mfderiv I I TauCeti.UniversalCover.proj x v)
          (mfderiv I I TauCeti.UniversalCover.proj x w) = gU.inner x v w
      dsimp only [gU]
      rw [gM.pullback_inner, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl⟩
  have _ : CompleteSpace (TauCeti.UniversalCover p) := by
    let x₀ : TauCeti.UniversalCover p := TauCeti.UniversalCover.basepointLift p
    have hx₀ : TauCeti.UniversalCover.proj x₀ = p := TauCeti.UniversalCover.proj_basepointLift p
    rw [completeSpace_iff_isGeodesicallyCompleteAt (I := I) x₀,
      isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]
    intro v
    let w : TangentSpace I p := tangentSpaceCast I (TauCeti.UniversalCover.proj x₀) p
      (mfderiv I I TauCeti.UniversalCover.proj x₀ v)
    have hinterval : geodesicInterval I M p w = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.mpr hcomp, preimage_univ]
    have hγM : IsGeodesicCurveOnFrom I (maximalGeodesic I M p w) univ p w :=
      hinterval ▸ isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p w
    have hγM_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (maximalGeodesic I M p w) :=
      contMDiffOn_univ.mp hγM.isGeodesicCurveOn.contMDiffOn_infty
    let f : C(ℝ, M) := ⟨maximalGeodesic I M p w, hγM_smooth.continuous⟩
    have hf_coe : (f : ℝ → M) = maximalGeodesic I M p w := rfl
    obtain ⟨γU, ⟨hγU0, hγU_proj⟩, -⟩ := TauCeti.UniversalCover.existsUnique_continuousMap_lifts
      p f (0 : ℝ) x₀ (by rw [hx₀, hf_coe, maximalGeodesic_zero])
    have hγU_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γU :=
      TauCeti.UniversalCover.contMDiff_iff.mpr ⟨γU.continuous, by rwa [hγU_proj, hf_coe]⟩
    have hγU_geo : IsGeodesicCurveOn I γU (Ioo (-1) 2) := by
      apply (hloc.isGeodesicCurveOn_comp_iff (hγU_smooth.contMDiffOn.of_le (by simp))).mp
      rw [hγU_proj, hf_coe]
      exact hγM.isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
    have hγU_from : IsGeodesicCurveOnFrom I γU (Ioo (-1) 2) x₀ v := by
      refine ⟨hγU_geo, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)]
      have htm := tangentMap_curveVelocityLiftWithin (I := I) (J := I) (u := univ)
        (hloc.mdifferentiableAt (γU 0))
        (hγU_smooth.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      rw [hγU_proj, hf_coe, curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
        curveVelocityWithin_univ, hγM.initial_eq] at htm
      have htm_v : tangentMap I I TauCeti.UniversalCover.proj (TotalSpace.mk' E x₀ v) =
          TotalSpace.mk' E p w :=
        TotalSpace.ext hx₀ (TauCeti.heq_tangentSpaceCast hx₀
          (mfderiv I I TauCeti.UniversalCover.proj x₀ v)).symm
      have hgen : ∀ (y : TauCeti.UniversalCover p) (hy : y = x₀) (u : TangentSpace I y),
          tangentMap I I TauCeti.UniversalCover.proj (TotalSpace.mk' E y u) =
            tangentMap I I TauCeti.UniversalCover.proj (TotalSpace.mk' E x₀ v) →
          TotalSpace.mk' E y u = TotalSpace.mk' E x₀ v := fun y hy u hu ↦ by
        subst hy
        have hz' : mfderiv I I TauCeti.UniversalCover.proj x₀ u =
            mfderiv I I TauCeti.UniversalCover.proj x₀ v := by simpa [tangentMap] using hu
        rw [(hproj_inv x₀).injective hz']
      exact hgen (γU 0) hγU0 (curveVelocity I γU 0) (htm.trans htm_v.symm)
    exact hγU_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩
  have hRic_U : ∀ (x : TauCeti.UniversalCover p) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I (TauCeti.UniversalCover p)).ricciTensor x v v := fun x v ↦ by
    have hnorm : ‖mfderiv I I TauCeti.UniversalCover.proj x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hloc.inner_mfderiv]
    rw [← hloc.ricciTensor_mfderiv x v v, ← hnorm]
    exact hRic (TauCeti.UniversalCover.proj x) (mfderiv I I TauCeti.UniversalCover.proj x v)
  have _ : CompactSpace (TauCeti.UniversalCover p) :=
    compactSpace_of_completeSpace_of_ricciTensor_ge (I := I) hn hk hRic_U
  exact TauCeti.UniversalCover.finite_fundamentalGroup_of_compactSpace p

/-- **Bonnet–Myers Theorem, Part (c) (finiteness of the fundamental group).** On a complete
boundaryless `C^∞` Riemannian manifold `(M, g)` of dimension `n ≥ 2` with
`Ric_x(v, v) ≥ (n - 1) k ‖v‖²` (`k > 0`), the fundamental group `FundamentalGroup M p` at every
basepoint `p : M` is finite. -/
theorem finite_fundamentalGroup_of_completeSpace_of_ricciTensor_ge
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    (p : M) :
    Finite (FundamentalGroup M p) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact finite_fundamentalGroup_of_isGeodesicallyCompleteAt_of_ricciTensor_ge
    (isGeodesicallyCompleteAt_of_completeSpace (I := I) p) hn hk hRic

/-- **Bonnet–Myers compactness under a positive lower sectional-curvature bound.** If `(M, g)` is a
complete boundaryless `C^∞` Riemannian manifold of dimension `n ≥ 2` whose sectional curvature is
bounded below by `k > 0`, then `M` is compact and `Metric.diam (Set.univ : Set M) ≤ π / √k`. -/
theorem compactSpace_of_completeSpace_of_sectionalCurvature_ge
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      k ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v) :
    CompactSpace M ∧ Metric.diam (Set.univ : Set M) ≤ Real.pi / Real.sqrt k := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v :=
    fun x v ↦ (leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (hK x) v
  exact ⟨compactSpace_of_completeSpace_of_ricciTensor_ge hn hk hRic,
    diam_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge hn hk hRic⟩

/-- **Bonnet–Myers finite fundamental group under a positive lower sectional-curvature bound.** -/
theorem finite_fundamentalGroup_of_completeSpace_of_sectionalCurvature_ge
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      k ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (p : M) :
    Finite (FundamentalGroup M p) := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact finite_fundamentalGroup_of_completeSpace_of_ricciTensor_ge hn hk
    (fun x v ↦ (leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (hK x) v) p
end BonnetMyers
end TauCeti.Manifold

/-! ### 3. Sharpness witnesses on round unit spheres and flat Euclidean space -/
namespace TauCeti
section SphereSharpness
open TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- On the round unit `n`-sphere (`1 ≤ n`), antipodal points lie at intrinsic Riemannian distance
`π`. -/
theorem riemannianEDist_neg_sphere (hn : 1 ≤ n) (p : sphere (0 : E) 1) :
    riemannianEDist (𝓡 n) p (-p) = ENNReal.ofReal Real.pi := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  have : NeZero n := ⟨by omega⟩
  have : ConnectedSpace (sphere (0 : E) 1) := connectedSpace_sphere n
  have horth_exists : ∃ q : sphere (0 : E) 1, ⟪(p : E), (q : E)⟫_ℝ = 0 := by
    have hfin_orth : 0 < Module.finrank ℝ (ℝ ∙ (p : E))ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p : E))
      have hspan : Module.finrank ℝ (ℝ ∙ (p : E)) = 1 :=
        finrank_span_singleton (norm_ne_zero_iff.mp (by simp))
      have hdim : Module.finrank ℝ E = n + 1 := Fact.out; omega
    have : Nontrivial (ℝ ∙ (p : E))ᗮ := Module.nontrivial_of_finrank_pos hfin_orth
    obtain ⟨⟨w, hw_mem⟩, hw0⟩ := exists_ne (0 : (ℝ ∙ (p : E))ᗮ)
    refine ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm
      (Subtype.coe_ne_coe.mpr hw0))⟩, ?_⟩
    rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_mem,
      mul_zero]
  obtain ⟨q, hpq⟩ := horth_exists
  have hgreat_end : sphereGreatCircle p q hpq Real.pi = -p := by
    simpa only [zero_add, sphereGreatCircle_zero] using antiperiodic_sphereGreatCircle p q hpq 0
  have hgreat_geo : IsGeodesicCurveOn (𝓡 n) (sphereGreatCircle p q hpq) (Icc 0 Real.pi) :=
    (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_sphereGreatCircle p q hpq)).mono
      (uniqueDiffOn_Icc Real.pi_pos) (subset_univ _)
  have hle_edist : riemannianEDist (𝓡 n) p (-p) ≤ ENNReal.ofReal Real.pi := by
    calc riemannianEDist (𝓡 n) p (-p)
        = riemannianEDist (𝓡 n) (sphereGreatCircle p q hpq 0)
            (sphereGreatCircle p q hpq Real.pi) := by rw [sphereGreatCircle_zero, hgreat_end]
      _ ≤ pathELength (𝓡 n) (sphereGreatCircle p q hpq) 0 Real.pi :=
          riemannianEDist_le_pathELength (hgreat_geo.contMDiffOn.of_le (by norm_num)) rfl rfl
            Real.pi_pos.le
      _ = ENNReal.ofReal Real.pi := by
          simpa only [sub_zero] using pathELength_eq_of_norm_curveVelocity_eq_one (I := 𝓡 n)
            (a := 0) (b := Real.pi) (fun t _ ↦ norm_curveVelocity_sphereGreatCircle p q hpq t)
  obtain ⟨v, hv_exp, hv_enorm⟩ :=
    exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace (I := 𝓡 n) p (-p)
  have hnorm_le : ‖v‖ ≤ Real.pi := by
    rw [← ofReal_norm] at hv_enorm
    exact (ENNReal.ofReal_le_ofReal_iff Real.pi_pos.le).mp (hv_enorm.trans_le hle_edist)
  have hcos : Real.cos ‖v‖ = -1 := by
    have hval : ⟪(p : E), (riemannianExp (𝓡 n) (sphere (0 : E) 1) p v : E)⟫_ℝ =
        ⟪(p : E), ((-p : sphere (0 : E) 1) : E)⟫_ℝ :=
      congrArg (fun x : sphere (0 : E) 1 ↦ ⟪(p : E), (x : E)⟫_ℝ) hv_exp
    have hcoe_neg : ((-p : sphere (0 : E) 1) : E) = -(p : E) := rfl
    rw [coe_riemannianExp_sphere, hcoe_neg, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero,
      inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one] at hval
    exact hval
  have hv_eq_pi : ‖v‖ = Real.pi := by
    by_contra hne
    have hgt := Real.strictAntiOn_cos ⟨norm_nonneg v, hnorm_le⟩ ⟨Real.pi_pos.le, le_rfl⟩
      (lt_of_le_of_ne hnorm_le hne)
    rw [Real.cos_pi, hcos] at hgt; exact lt_irrefl _ hgt
  rw [← hv_enorm, ← ofReal_norm, hv_eq_pi]

/-- On the round unit `n`-sphere (`2 ≤ n`), Bonnet–Myers with `k = 1` (`Ric = (n - 1) g`) bounds the
intrinsic Riemannian distance between every pair of points by `π`. -/
theorem riemannianEDist_sphere_le_pi (hn : 2 ≤ n) (p q : sphere (0 : E) 1) :
    riemannianEDist (𝓡 n) p q ≤ ENNReal.ofReal Real.pi := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  have : NeZero n := ⟨by omega⟩
  have : ConnectedSpace (sphere (0 : E) 1) := connectedSpace_sphere n
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hbound := riemannianEDist_le_pi_div_sqrt_of_isGeodesicallyCompleteAt_of_ricciTensor_ge
    (I := 𝓡 n) (isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 n) p)
    (by omega) one_pos (fun x v ↦ by
      rw [hdim, ricciTensor_sphere, real_inner_self_eq_norm_sq, mul_one]) p q
  rwa [Real.sqrt_one, div_one] at hbound

/-- **Sharpness of the Bonnet–Myers diameter bound on the round unit `n`-sphere (`2 ≤ n`, extended
distance).** The intrinsic Riemannian diameter `⨆ p q : Sⁿ, riemannianEDist (𝓡 n) p q` equals
`π = π / √1`, attained by antipodal pairs `(p, -p)`. -/
theorem iSup_riemannianEDist_sphere_eq_pi (hn : 2 ≤ n) :
    (⨆ (p : sphere (0 : E) 1) (q : sphere (0 : E) 1), riemannianEDist (𝓡 n) p q) =
      ENNReal.ofReal Real.pi := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  have : NeZero n := ⟨by omega⟩
  have : ConnectedSpace (sphere (0 : E) 1) := connectedSpace_sphere n
  obtain ⟨p₀⟩ : Nonempty (sphere (0 : E) 1) := inferInstance
  refine le_antisymm (iSup₂_le fun p q ↦ riemannianEDist_sphere_le_pi hn p q) ?_
  calc ENNReal.ofReal Real.pi
      = riemannianEDist (𝓡 n) p₀ (-p₀) := (riemannianEDist_neg_sphere (by omega) p₀).symm
    _ ≤ ⨆ q : sphere (0 : E) 1, riemannianEDist (𝓡 n) p₀ q :=
        le_iSup (fun q : sphere (0 : E) 1 ↦ riemannianEDist (𝓡 n) p₀ q) (-p₀)
    _ ≤ ⨆ (p : sphere (0 : E) 1) (q : sphere (0 : E) 1), riemannianEDist (𝓡 n) p q :=
        le_iSup (fun p : sphere (0 : E) 1 ↦ ⨆ q : sphere (0 : E) 1, riemannianEDist (𝓡 n) p q) p₀

/-- **Sharpness of the Bonnet–Myers real diameter bound on the round unit `n`-sphere (`2 ≤ n`).**
Equipped with its intrinsic Riemannian metric `MetricSpace.ofRiemannianMetric (𝓡 n) Sⁿ`, the unit
sphere has real metric diameter `Metric.diam Set.univ = π = π / √1`. -/
theorem diam_ofRiemannianMetric_sphere_eq_pi (hn : 2 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    have : ConnectedSpace (sphere (0 : E) 1) := connectedSpace_sphere n
    have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
    @Metric.diam (sphere (0 : E) 1)
      (MetricSpace.ofRiemannianMetric (𝓡 n) (sphere (0 : E) 1)).toPseudoMetricSpace
      Set.univ = Real.pi := by
  have : NeZero n := ⟨by omega⟩
  have : ConnectedSpace (sphere (0 : E) 1) := connectedSpace_sphere n
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  let ms : MetricSpace (sphere (0 : E) 1) :=
    MetricSpace.ofRiemannianMetric (𝓡 n) (sphere (0 : E) 1)
  change (⨆ x ∈ (Set.univ : Set (sphere (0 : E) 1)),
    ⨆ y ∈ (Set.univ : Set (sphere (0 : E) 1)), ms.toEMetricSpace.edist x y).toReal = Real.pi
  have hed : (⨆ x ∈ (Set.univ : Set (sphere (0 : E) 1)),
      ⨆ y ∈ (Set.univ : Set (sphere (0 : E) 1)), ms.toEMetricSpace.edist x y) =
      ENNReal.ofReal Real.pi := by
    change (⨆ x ∈ (Set.univ : Set (sphere (0 : E) 1)),
      ⨆ y ∈ (Set.univ : Set (sphere (0 : E) 1)), riemannianEDist (𝓡 n) x y) =
      ENNReal.ofReal Real.pi
    simp only [iSup_univ]; exact iSup_riemannianEDist_sphere_eq_pi hn
  rw [hed, ENNReal.toReal_ofReal Real.pi_pos.le]
end SphereSharpness

section FlatNonCompactSharpness
/-- **Sharpness of strict Ricci positivity (`k > 0`) in Bonnet–Myers.** Flat
`EuclideanSpace ℝ (Fin 2)` is a complete `2`-dimensional boundaryless smooth Riemannian manifold
satisfying `Ric = 0` (i.e. `Ric_x(v, v) ≥ (n - 1) · 0 · ‖v‖²`), yet it is non-compact
(`¬ CompactSpace`). -/
theorem completeSpace_and_ricciTensor_eq_zero_and_not_compactSpace_euclideanSpace :
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2))
          (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).ricciTensor x v v = 0) ∧
      ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨by rw [finrank_euclideanSpace_fin], inferInstance, inferInstance, fun x v ↦ ?_,
    not_compactSpace_iff.mpr inferInstance⟩
  rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]; rfl
end FlatNonCompactSharpness
end TauCeti
end
