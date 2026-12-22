module

public import PaperLib.Geometry.Convex.MixedVolume.Polynomial
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Integral.HadwigerEuler3D
public import PaperLib.Geometry.Symmetrization.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import PaperLib.Geometry.Convex.MixedVolume.CosineTransform
import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Morphometric Valuations on the 3D Convex Ring

Construction and valuation theory (under standard Lean axioms) of the classical Minkowski and
Hadwiger morphometric valuations on the three-dimensional convex ring $\mathcal{R}(\mathbb{R}^3)$
(`EuclideanSpace ℝ (Fin 3)`):

1. Crofton surface area `croftonSurfaceArea3D`, defined by averaging the 1D Euler characteristic
   of line slices over the unit sphere $S^2$ and agreeing with $3 W_1(K)$ on convex bodies.
2. Crofton mean curvature integral `croftonMeanCurvature3D`, defined by averaging the 2D Hadwiger
   Euler characteristic of planar slices over $S^2$ and agreeing with $4\pi \bar{r}(K)$ on convex
   bodies.
3. Three-dimensional Lebesgue volume `volume.real` as a rigid-motion-invariant valuation on
   $\mathcal{R}(\mathbb{R}^3)$.
4. Abstract chain telescoping for additive valuations under the simple-tube intersection condition,
   specialized to volume, Crofton surface area, Crofton mean curvature integral, and the 3D
   Hadwiger Euler characteristic, together with positive witnesses on unit balls and touching unit
   balls and a counterexample showing sharpness of the simple-tube condition.

## Main declarations

- `IntegralGeometry.lineSlice3D`, `IntegralGeometry.lineSlice3D_def`,
  `IntegralGeometry.mem_lineSlice3D`, `IntegralGeometry.lineSlice3D_empty`,
  `IntegralGeometry.lineSlice3D_biUnion`, `IntegralGeometry.lineSlice3D_biInter`,
  `IntegralGeometry.isCompact_lineSlice3D`, `IntegralGeometry.convex_lineSlice3D`,
  `IntegralGeometry.isConvexRing1D_lineSlice3D`
- `IntegralGeometry.lineSliceEuler3D`, `IntegralGeometry.lineSliceEuler3D_def`,
  `IntegralGeometry.lineSliceEuler3D_biUnion_eq_sum`,
  `IntegralGeometry.integrable_lineSliceEuler3D_of_isCompact_convex`,
  `IntegralGeometry.integrable_lineSliceEuler3D`,
  `IntegralGeometry.integral_lineSliceEuler3D_of_convexBody`,
  `IntegralGeometry.integrable_integral_lineSliceEuler3D`
- `IntegralGeometry.croftonSurfaceArea3D`, `IntegralGeometry.croftonSurfaceArea3D_def`,
  `IntegralGeometry.croftonSurfaceArea3D_empty`,
  `IntegralGeometry.croftonSurfaceArea3D_singleton`,
  `IntegralGeometry.croftonSurfaceArea3D_eq_three_mul_quermassintegralMixed`,
  `IntegralGeometry.croftonSurfaceArea3D_biUnion_eq_nerve`,
  `IntegralGeometry.croftonSurfaceArea3D_nonneg_of_isClosed`,
  `IntegralGeometry.croftonSurfaceArea3D_nonneg`,
  `IntegralGeometry.croftonSurfaceArea3D_union_add_inter`,
  `IntegralGeometry.croftonSurfaceArea3D_union_of_disjoint`,
  `IntegralGeometry.croftonSurfaceArea3D_vadd`,
  `IntegralGeometry.croftonSurfaceArea3D_image_affineIsometryEquiv`,
  `IntegralGeometry.croftonSurfaceArea3D_image_linearIsometryEquiv`,
  `IntegralGeometry.croftonSurfaceArea3D_closedBall`
- `IntegralGeometry.planeSlice3D`, `IntegralGeometry.planeSlice3D_def`,
  `IntegralGeometry.mem_planeSlice3D`, `IntegralGeometry.planeSlice3D_empty`,
  `IntegralGeometry.planeSlice3D_biUnion`, `IntegralGeometry.planeSlice3D_biInter`,
  `IntegralGeometry.isCompact_planeSlice3D`, `IntegralGeometry.convex_planeSlice3D`,
  `IntegralGeometry.isConvexRing2D_planeSlice3D`
- `IntegralGeometry.planeSliceEuler3D`, `IntegralGeometry.planeSliceEuler3D_def`,
  `IntegralGeometry.planeSliceEuler3D_biUnion_eq_sum`,
  `IntegralGeometry.integrable_planeSliceEuler3D_of_isCompact_convex`,
  `IntegralGeometry.integrable_planeSliceEuler3D`,
  `IntegralGeometry.integral_planeSliceEuler3D_of_convexBody`,
  `IntegralGeometry.integrable_integral_planeSliceEuler3D`
- `IntegralGeometry.croftonMeanCurvature3D`, `IntegralGeometry.croftonMeanCurvature3D_def`,
  `IntegralGeometry.croftonMeanCurvature3D_empty`,
  `IntegralGeometry.croftonMeanCurvature3D_singleton`,
  `IntegralGeometry.croftonMeanCurvature3D_eq_four_mul_pi_mul_meanRadius`,
  `IntegralGeometry.croftonMeanCurvature3D_biUnion_eq_nerve`,
  `IntegralGeometry.croftonMeanCurvature3D_nonneg_of_convexBody`,
  `IntegralGeometry.croftonMeanCurvature3D_union_add_inter`,
  `IntegralGeometry.croftonMeanCurvature3D_union_of_disjoint`,
  `IntegralGeometry.croftonMeanCurvature3D_vadd`,
  `IntegralGeometry.croftonMeanCurvature3D_image_affineIsometryEquiv`,
  `IntegralGeometry.croftonMeanCurvature3D_image_linearIsometryEquiv`,
  `IntegralGeometry.croftonMeanCurvature3D_closedBall`
- `IntegralGeometry.volume_real_union_add_inter`,
  `IntegralGeometry.volume_real_image_affineIsometryEquiv`,
  `IntegralGeometry.valuation_chain_telescoping`,
  `IntegralGeometry.volume_real_chain_telescoping`,
  `IntegralGeometry.croftonSurfaceArea3D_chain_telescoping`,
  `IntegralGeometry.croftonMeanCurvature3D_chain_telescoping`,
  `IntegralGeometry.hadwigerEuler3D_chain_telescoping`
- `IntegralGeometry.croftonSurfaceArea3D_unitBall`,
  `IntegralGeometry.croftonMeanCurvature3D_unitBall`,
  `IntegralGeometry.croftonSurfaceArea3D_two_touching_unitBalls`,
  `IntegralGeometry.croftonMeanCurvature3D_two_touching_unitBalls`,
  `IntegralGeometry.volume_real_two_touching_unitBalls`,
  `IntegralGeometry.hadwigerEuler3D_two_touching_unitBalls`,
  `IntegralGeometry.two_intersecting_vs_three_chain_counterexample`

## References

* Rhoslyn Coles, Myfanwy E. Evans, *Can solvents tie knots? Helical folds of biopolymers in
  liquid environments*, arXiv:2412.20181 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace IntegralGeometry

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev S2 := Metric.sphere (0 : E3) 1

private noncomputable def orthProj (u : S2) (v : E3) : (ℝ ∙ u.val)ᗮ :=
  ⟨(ℝ ∙ u.val)ᗮ.starProjection v, Submodule.starProjection_apply_mem _ v⟩

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma biInter_isCompact_convex_mv3d {ι : Type*} {s I : Finset ι} {F : ι → Set E3}
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i))
    (hI : I ∈ s.powerset.filter Finset.Nonempty) :
    IsCompact (⋂ i ∈ I, F i) ∧ Convex ℝ (⋂ i ∈ I, F i) := by
  rcases Finset.mem_filter.mp hI with ⟨hIpow, i₀, hi₀⟩
  have hsub := Finset.mem_powerset.mp hIpow
  exact ⟨(hF i₀ (hsub hi₀)).1.of_isClosed_subset
      (isClosed_biInter fun i hi ↦ (hF i (hsub hi)).1.isClosed) (Set.biInter_subset_of_mem hi₀),
    convex_iInter fun i ↦ convex_iInter fun hi ↦ (hF i (hsub hi)).2⟩

private lemma orth_decomp_unit (u : S2) (x : E3) :
    x = (orthProj u x : E3) + ⟪x, u.val⟫ • u.val := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have h1 : x = (ℝ ∙ u.val).starProjection x + (ℝ ∙ u.val)ᗮ.starProjection x :=
    (Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u.val) x).symm
  have hspan : (ℝ ∙ u.val).starProjection x = ⟪x, u.val⟫ • u.val := by
    simp [Submodule.starProjection_singleton, hu, real_inner_comm]
  rw [add_comm, ← hspan]
  exact h1

private lemma inner_orth_unit (u : S2) (w : (ℝ ∙ u.val)ᗮ) : ⟪(w : E3), u.val⟫ = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property

private lemma toSphere_volume_fin_three_univ :
    (volume : Measure E3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hP : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  congr 1
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hG, hP]
  field_simp [hs]
  ring

private lemma unitBallVol_fin_two_eq_pi : ConvexBody.unitBallVol 2 = Real.pi := by
  rw [← ConvexBody.quermassintegralMixed_unitBall (n := 2) 1,
    ConvexBody.quermassintegralMixed_one_unitBall_fin_two]

private lemma unitBallVol_fin_three : ConvexBody.unitBallVol 3 = 4 * Real.pi / 3 := by
  rw [← ConvexBody.quermassintegralMixed_unitBall (n := 3) 0,
    ConvexBody.quermassintegralMixed_zero (by omega), ConvexBody.coe_closedUnitBall,
    ConvexBody.volume_real_closedBall_fin_three 0 zero_le_one]
  ring

private lemma affineIsometryEquiv_image_eq_vadd (e : E3 ≃ᵃⁱ[ℝ] E3) (S : Set E3) :
    e '' S = e 0 +ᵥ (e.linearIsometryEquiv '' S) := by
  ext y
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨e.linearIsometryEquiv x, ⟨x, hx, rfl⟩, ?_⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
  · have h := e.map_vadd 0 x; rw [← hxy]; simpa [vadd_eq_add, add_comm] using h.symm
  · have h := e.map_vadd 0 x; rw [← hy]; simpa [vadd_eq_add, add_comm] using h

private lemma biInter_image_affineIsometryEquiv {ι : Type*} (I : Finset ι) (F : ι → Set E3)
    (e : E3 ≃ᵃⁱ[ℝ] E3) : (⋂ i ∈ I, e '' F i) = e '' (⋂ i ∈ I, F i) := by
  ext y; simp only [Set.mem_iInter, Set.mem_image]
  refine ⟨fun hy ↦ ⟨e.symm y, fun i hi ↦ ?_, e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ i hi ↦ ⟨x, hx i hi, hxy⟩⟩
  rcases hy i hi with ⟨x, hx, rfl⟩; simpa using hx

private lemma closedBall_eq_vadd_smul_unitBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r =
      x +ᵥ (((r • ConvexBody.closedUnitBall E3 : ConvexBody E3) : Set E3)) := by
  rw [ConvexBody.coe_smul, ConvexBody.coe_closedUnitBall]
  rcases hr.eq_or_lt with rfl | hrpos
  · ext y; simp [Metric.closedBall_zero, Set.mem_vadd_set, Set.zero_smul_set, eq_comm]
  · ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_vadd_set, Set.mem_smul_set,
      vadd_eq_add, sub_zero]
    refine ⟨fun hy ↦ ⟨r • (r⁻¹ • (y - x)), ⟨r⁻¹ • (y - x), ?_, rfl⟩, ?_⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le), inv_mul_le_iff₀ hrpos, mul_one]
      exact hy
    · rw [smul_inv_smul₀ hrpos.ne']; abel
    · rw [← hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrpos.le]; nlinarith

/-! ### Section 1: 1D Line Slices and Crofton Surface Area `croftonSurfaceArea3D` -/

section CroftonSurfaceArea

/-- One-dimensional line slice `{t ∈ ℝ | w + t • u ∈ K}` of `K ⊆ ℝ³` along direction `u ∈ S²`
through orthogonal foot `w ∈ (ℝ ∙ u)ᗮ`. -/
def lineSlice3D (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) : Set ℝ :=
  {t : ℝ | (w : EuclideanSpace ℝ (Fin 3)) + t • u.val ∈ K}

lemma lineSlice3D_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) :
    lineSlice3D K u w = {t : ℝ | (w : EuclideanSpace ℝ (Fin 3)) + t • u.val ∈ K} := by rfl

@[simp, grind =]
theorem mem_lineSlice3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {w : (ℝ ∙ u.val)ᗮ} {t : ℝ} :
    t ∈ lineSlice3D K u w ↔ (w : EuclideanSpace ℝ (Fin 3)) + t • u.val ∈ K := by rfl

@[simp, grind =]
theorem lineSlice3D_empty (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : (ℝ ∙ u.val)ᗮ) :
    lineSlice3D (∅ : Set (EuclideanSpace ℝ (Fin 3))) u w = ∅ := by rfl

theorem lineSlice3D_biUnion {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) :
    lineSlice3D (⋃ i ∈ s, F i) u w = ⋃ i ∈ s, lineSlice3D (F i) u w := by ext; simp

theorem lineSlice3D_biInter {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) :
    lineSlice3D (⋂ i ∈ s, F i) u w = ⋂ i ∈ s, lineSlice3D (F i) u w := by ext; simp

private lemma isometry_lineEmbed (u : S2) (w : (ℝ ∙ u.val)ᗮ) :
    Isometry (fun t : ℝ ↦ (w : E3) + t • u.val) := by
  refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
    Real.norm_eq_abs, Real.dist_eq]

/-- Line slicing preserves compactness. -/
theorem isCompact_lineSlice3D {C : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact C)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) :
    IsCompact (lineSlice3D C u w) :=
  (isometry_lineEmbed u w).isClosedEmbedding.isCompact_preimage hc

/-- Line slicing preserves convexity. -/
theorem convex_lineSlice3D {C : Set (EuclideanSpace ℝ (Fin 3))} (hcv : Convex ℝ C)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) :
    Convex ℝ (lineSlice3D C u w) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  have hpt : (w : E3) + (a • t₁ + b • t₂) • u.val =
      a • ((w : E3) + t₁ • u.val) + b • ((w : E3) + t₂ • u.val) := by
    calc (w : E3) + (a • t₁ + b • t₂) • u.val
        = (a + b) • (w : E3) + (a * t₁ + b * t₂) • u.val := by rw [hab, one_smul]; rfl
      _ = a • ((w : E3) + t₁ • u.val) + b • ((w : E3) + t₂ • u.val) := by
          simp only [add_smul, smul_add, smul_smul]; abel
  rw [mem_lineSlice3D, hpt]
  exact hcv ht₁ ht₂ ha hb hab

/-- Line slices of sets in the 3D convex ring lie in the 1D convex ring. -/
theorem isConvexRing1D_lineSlice3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : (ℝ ∙ u.val)ᗮ) : IsConvexRing1D (lineSlice3D K u w) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [lineSlice3D_biUnion]
  exact isConvexRing_biUnion s (fun C ↦ lineSlice3D C u w) fun C hC ↦
    isConvexRing_of_isCompact_convex (isCompact_lineSlice3D (hs C hC).1 u w)
      (convex_lineSlice3D (hs C hC).2 u w)

private lemma lineSlice3D_vadd (v : E3) (K : Set E3) (u : S2) (w : (ℝ ∙ u.val)ᗮ) :
    lineSlice3D (v +ᵥ K) u w = ⟪v, u.val⟫ +ᵥ lineSlice3D K u (w - orthProj u v) := by
  ext t
  simp only [mem_lineSlice3D, Set.mem_vadd_set, vadd_eq_add]
  have hv := orth_decomp_unit u v
  refine ⟨fun ⟨q, hq, hqeq⟩ ↦ ⟨t - ⟪v, u.val⟫, ?_, by ring⟩, fun ⟨s, hs, hs_eq⟩ ↦ ?_⟩
  · have hsub : ((w - orthProj u v : (ℝ ∙ u.val)ᗮ) : E3) + (t - ⟪v, u.val⟫) • u.val = q := by
      have h2 : q = (w : E3) + t • u.val - ((orthProj u v : E3) + ⟪v, u.val⟫ • u.val) := by
        rw [← hv]; exact eq_sub_of_add_eq' hqeq
      rw [h2, Submodule.coe_sub, sub_smul]; abel
    rwa [hsub]
  · refine ⟨((w - orthProj u v : (ℝ ∙ u.val)ᗮ) : E3) + s • u.val, hs, ?_⟩
    rw [← hs_eq, Submodule.coe_sub, add_smul]; nth_rw 1 [hv]; abel

/-- One-dimensional Euler characteristic of the line slice `lineSlice3D K u w`. -/
noncomputable def lineSliceEuler3D (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) : ℤ :=
  eulerChar1D (lineSlice3D K u w)

lemma lineSliceEuler3D_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) :
    lineSliceEuler3D K u w = eulerChar1D (lineSlice3D K u w) := by rfl

/-- Inclusion--exclusion formula for `lineSliceEuler3D` on a finite union of compact convex
sets. -/
theorem lineSliceEuler3D_biUnion_eq_sum {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : (ℝ ∙ u.val)ᗮ) :
    lineSliceEuler3D (⋃ i ∈ s, F i) u w =
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (I.card + 1) * lineSliceEuler3D (⋂ i ∈ I, F i) u w := by
  rw [lineSliceEuler3D_def, lineSlice3D_biUnion,
    eulerChar1D_biUnion_eq_nerve s (fun i ↦ lineSlice3D (F i) u w)
      fun i hi ↦ ⟨isCompact_lineSlice3D (hF i hi).1 u w, convex_lineSlice3D (hF i hi).2 u w⟩]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hF hI
  rw [lineSliceEuler3D_def, eulerChar1D_of_isCompact_convex (isCompact_lineSlice3D hc u w)
    (convex_lineSlice3D hcv u w), lineSlice3D_biInter]

private lemma lineSliceEuler3D_eq_indicator_projShadow {C : Set E3}
    (hc : IsCompact C) (hcv : Convex ℝ C) (u : S2) (w : (ℝ ∙ u.val)ᗮ) :
    (lineSliceEuler3D C u w : ℝ) =
      (Subtype.val ⁻¹' ((ℝ ∙ u.val)ᗮ.starProjection '' C) : Set (ℝ ∙ u.val)ᗮ).indicator
        (fun _ ↦ (1 : ℝ)) w := by
  rw [lineSliceEuler3D_def, eulerChar1D_of_isCompact_convex (isCompact_lineSlice3D hc u w)
    (convex_lineSlice3D hcv u w)]
  have hiff : (lineSlice3D C u w).Nonempty ↔
      w ∈ (Subtype.val ⁻¹' ((ℝ ∙ u.val)ᗮ.starProjection '' C) : Set (ℝ ∙ u.val)ᗮ) := by
    simp only [Set.Nonempty, mem_lineSlice3D, Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨(w : E3) + t • u.val, ht, ?_⟩, fun ⟨x, hx, hwx⟩ ↦ ⟨⟪x, u.val⟫, ?_⟩⟩
    · have hw : (ℝ ∙ u.val)ᗮ.starProjection (w : E3) = (w : E3) :=
        Submodule.starProjection_eq_self_iff.mpr w.property
      have hu0 : (ℝ ∙ u.val)ᗮ.starProjection u.val = 0 := by
        rw [Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self u.val),
          sub_self]
      rw [map_add, map_smul, hw, hu0, smul_zero, add_zero]
    · have hdecomp := orth_decomp_unit u x
      change x = (ℝ ∙ u.val)ᗮ.starProjection x + ⟪x, u.val⟫ • u.val at hdecomp
      rw [hwx] at hdecomp; rwa [← hdecomp]
  by_cases hne : (lineSlice3D C u w).Nonempty
  · rw [nonemptyIndicator_of_nonempty hne, Set.indicator_of_mem (hiff.mp hne)]; norm_num
  · rw [nonemptyIndicator_of_not_nonempty hne, Set.indicator_of_notMem (mt hiff.mpr hne)]
    norm_num

/-- For every compact convex set `C ⊆ ℝ³`, `w ↦ lineSliceEuler3D C u w` is integrable on
`(ℝ ∙ u)ᗮ`. -/
theorem integrable_lineSliceEuler3D_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCompact C) (hcv : Convex ℝ C)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Integrable (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D C u w : ℝ)) := by
  rw [show (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D C u w : ℝ)) =
      (Subtype.val ⁻¹' ((ℝ ∙ u.val)ᗮ.starProjection '' C) : Set (ℝ ∙ u.val)ᗮ).indicator
        (fun _ ↦ (1 : ℝ)) from funext (lineSliceEuler3D_eq_indicator_projShadow hc hcv u)]
  have hcomp : IsCompact (Subtype.val ⁻¹' ((ℝ ∙ u.val)ᗮ.starProjection '' C) : Set (ℝ ∙ u.val)ᗮ) :=
    (isometry_subtypeVal.isClosedEmbedding).isCompact_preimage
      (hc.image (ℝ ∙ u.val)ᗮ.starProjection.continuous)
  exact (integrableOn_const (hs := hcomp.measure_lt_top.ne)).integrable_indicator
    hcomp.measurableSet

/-- For every set `K` in the 3D convex ring, `w ↦ lineSliceEuler3D K u w` is integrable on
`(ℝ ∙ u)ᗮ`. -/
theorem integrable_lineSliceEuler3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Integrable (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D K u w : ℝ)) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [show (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D (⋃ C ∈ s, C) u w : ℝ)) =
      fun w ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * (lineSliceEuler3D (⋂ C ∈ I, C) u w : ℝ) from funext fun w ↦ by
          rw [lineSliceEuler3D_biUnion_eq_sum s (fun C ↦ C) hs u w]; push_cast; rfl]
  refine integrable_finset_sum_fun _ fun I hI ↦ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
  exact (integrable_lineSliceEuler3D_of_isCompact_convex hc hcv u).const_mul _

/-- For every convex body `K ⊆ ℝ³` and unit direction `u ∈ S²`, the orthogonal integral of
`lineSliceEuler3D K u` equals the projection area `K.projArea u`. -/
theorem integral_lineSliceEuler3D_of_convexBody
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D (K : Set (EuclideanSpace ℝ (Fin 3))) u w : ℝ) =
      K.projArea u.val := by
  rw [show (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D (K : Set E3) u w : ℝ)) =
      (Subtype.val ⁻¹' ((ℝ ∙ u.val)ᗮ.starProjection '' (K : Set E3)) : Set (ℝ ∙ u.val)ᗮ).indicator
        (fun _ ↦ (1 : ℝ)) from
        funext (lineSliceEuler3D_eq_indicator_projShadow K.isCompact K.convex u)]
  have hcomp : IsCompact
      (Subtype.val ⁻¹' ((ℝ ∙ u.val)ᗮ.starProjection '' (K : Set E3)) : Set (ℝ ∙ u.val)ᗮ) :=
    (isometry_subtypeVal.isClosedEmbedding).isCompact_preimage
      (K.isCompact.image (ℝ ∙ u.val)ᗮ.starProjection.continuous)
  rw [integral_indicator_const _ hcomp.measurableSet, smul_eq_mul, mul_one,
    K.projArea_def u.val, mem_sphere_zero_iff_norm.mp u.property, one_mul]

private lemma continuous_projArea_on_sphere (K : ConvexBody E3) :
    Continuous (fun u : S2 ↦ K.projArea u.val) := by
  rw [show (fun u : S2 ↦ K.projArea u.val) = fun u : S2 ↦ (1 / 2 : ℝ) *
      ∫ v : S2, |⟪u.val, v.val⟫| ∂ConvexBody.areaMeasure 2 K from funext fun u ↦ by
        linarith [K.two_mul_projArea_eq_integral_abs_inner_areaMeasure u.val]]
  refine continuous_const.mul (Metric.continuous_iff.mpr fun u₀ ε hε ↦ ?_)
  set M := (ConvexBody.areaMeasure 2 K).real Set.univ
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun u hu ↦ ?_⟩
  have hint : ∀ x : S2,
      Integrable (fun v : S2 ↦ |⟪x.val, v.val⟫|) (ConvexBody.areaMeasure 2 K) := fun x ↦
    (continuous_abs.comp
      (continuous_const.inner continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hint u) (hint u₀), ← Real.norm_eq_abs]
  have hle : ‖∫ v : S2, (|⟪u.val, v.val⟫| - |⟪u₀.val, v.val⟫|) ∂ConvexBody.areaMeasure 2 K‖ ≤
      dist u u₀ * M := by
    calc ‖∫ v : S2, (|⟪u.val, v.val⟫| - |⟪u₀.val, v.val⟫|) ∂ConvexBody.areaMeasure 2 K‖
        ≤ ∫ v : S2, ‖|⟪u.val, v.val⟫| - |⟪u₀.val, v.val⟫|‖ ∂ConvexBody.areaMeasure 2 K :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _v : S2, dist u u₀ ∂ConvexBody.areaMeasure 2 K := by
          refine integral_mono ((hint u).sub (hint u₀)).norm (integrable_const _) fun v ↦ ?_
          rw [Real.norm_eq_abs]
          calc |(|⟪u.val, v.val⟫| - |⟪u₀.val, v.val⟫|)|
              ≤ |⟪u.val, v.val⟫ - ⟪u₀.val, v.val⟫| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |⟪u.val - u₀.val, v.val⟫| := by rw [inner_sub_left]
            _ ≤ ‖u.val - u₀.val‖ * ‖v.val‖ := abs_real_inner_le_norm _ _
            _ = dist u u₀ := by
                rw [mem_sphere_zero_iff_norm.mp v.property, mul_one, ← dist_eq_norm]; rfl
      _ = dist u u₀ * M := by rw [integral_const, smul_eq_mul, mul_comm]
  exact lt_of_le_of_lt hle (by
    calc dist u u₀ * M ≤ dist u u₀ * (M + 1) := by nlinarith [dist_nonneg (x := u) (y := u₀)]
      _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hu (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith))

private lemma integrable_integral_lineSliceEuler3D_of_isCompact_convex {C : Set E3}
    (hc : IsCompact C) (hcv : Convex ℝ C) :
    Integrable (fun u : S2 ↦ ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D C u w : ℝ))
      (TauCeti.Probability.uniformSphereMeasure E3) := by
  by_cases hne : C.Nonempty
  · let K : ConvexBody E3 := ⟨C, hcv, hc, hne⟩
    rw [show (fun u : S2 ↦ ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D C u w : ℝ)) =
        fun u : S2 ↦ K.projArea u.val from funext (integral_lineSliceEuler3D_of_convexBody K)]
    exact (continuous_projArea_on_sphere K).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp [lineSliceEuler3D_def]

/-- For every set `K` in the 3D convex ring, the direction function
`u ↦ ∫ w, lineSliceEuler3D K u w` is integrable against `uniformSphereMeasure`. -/
theorem integrable_integral_lineSliceEuler3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) :
    Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D K u w : ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [show (fun u : S2 ↦ ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D (⋃ C ∈ s, C) u w : ℝ)) =
      fun u : S2 ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D (⋂ C ∈ I, C) u w : ℝ) from
      funext fun u ↦ by
        rw [show (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D (⋃ C ∈ s, C) u w : ℝ)) =
            fun w ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (I.card + 1) * (lineSliceEuler3D (⋂ C ∈ I, C) u w : ℝ) from
            funext fun w ↦ by
              rw [lineSliceEuler3D_biUnion_eq_sum s (fun C ↦ C) hs u w]; push_cast; rfl,
          integral_finset_sum_fun]
        · exact Finset.sum_congr rfl fun I _ ↦ integral_const_mul _ _
        · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
          exact (integrable_lineSliceEuler3D_of_isCompact_convex hc hcv u).const_mul _]
  refine integrable_finset_sum_fun _ fun I hI ↦ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
  exact (integrable_integral_lineSliceEuler3D_of_isCompact_convex hc hcv).const_mul _

/-- Crofton surface area on `ℝ³`, defined by averaging the 1D Euler characteristic of
line slices over the unit sphere `S²`. -/
noncomputable def croftonSurfaceArea3D (K : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  4 * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D K u w : ℝ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

lemma croftonSurfaceArea3D_def (K : Set (EuclideanSpace ℝ (Fin 3))) :
    croftonSurfaceArea3D K =
      4 * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D K u w : ℝ))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by rfl

@[simp, grind =]
theorem croftonSurfaceArea3D_empty :
    croftonSurfaceArea3D (∅ : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  simp [croftonSurfaceArea3D_def, lineSliceEuler3D_def]

/-- Crofton surface area coincides with `3 * K.quermassintegralMixed 1` on every convex body
`K ⊆ ℝ³`. -/
theorem croftonSurfaceArea3D_eq_three_mul_quermassintegralMixed
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    croftonSurfaceArea3D (K : Set (EuclideanSpace ℝ (Fin 3))) =
      3 * K.quermassintegralMixed 1 := by
  rw [croftonSurfaceArea3D_def]
  simp_rw [integral_lineSliceEuler3D_of_convexBody K]
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    toSphere_volume_fin_three_univ, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hstep1 : ∫ u : S2, K.projArea u.val ∂(volume : Measure E3).toSphere =
      (1 / 2 : ℝ) * ∫ u : S2, (∫ v : S2, |⟪u.val, v.val⟫| ∂ConvexBody.areaMeasure 2 K)
        ∂(volume : Measure E3).toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    linarith [K.two_mul_projArea_eq_integral_abs_inner_areaMeasure u.val]
  have hprod : Integrable (fun p : S2 × S2 ↦ |⟪p.1.val, p.2.val⟫|)
      ((volume : Measure E3).toSphere.prod (ConvexBody.areaMeasure 2 K)) :=
    (continuous_abs.comp ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner : ∀ v : S2,
      ∫ u : S2, |⟪u.val, v.val⟫| ∂(volume : Measure E3).toSphere = 2 * Real.pi := fun v ↦ by
    rw [ConvexBody.integral_abs_inner_toSphere v.val, mem_sphere_zero_iff_norm.mp v.property,
        mul_one,
      show (3 - 1 : ℕ) = 2 by rfl, unitBallVol_fin_two_eq_pi]
  have harea : (ConvexBody.areaMeasure 2 K).real Set.univ = 3 * K.quermassintegralMixed 1 := by
    simpa using ConvexBody.areaMeasure_real_univ (n := 3) (k := 2) (by omega) (by omega) K
  rw [hstep1, integral_integral_swap hprod]
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, harea]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

@[simp, grind =]
theorem croftonSurfaceArea3D_singleton (p : EuclideanSpace ℝ (Fin 3)) :
    croftonSurfaceArea3D ({p} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  have hcb : ({p} : Set E3) = (ConvexBody.closedBall p 0 le_rfl : Set E3) := by
    simp [ConvexBody.coe_closedBall, Metric.closedBall_zero]
  have hsmul : ConvexBody.closedBall p _ (le_rfl : (0 : ℝ) ≤ 0) =
      p +ᵥ ((0 : ℝ) • ConvexBody.closedUnitBall E3) :=
    SetLike.coe_injective (by
      rw [ConvexBody.coe_closedBall, ConvexBody.coe_vadd]
      exact closedBall_eq_vadd_smul_unitBall p le_rfl)
  rw [hcb, croftonSurfaceArea3D_eq_three_mul_quermassintegralMixed, hsmul,
    ConvexBody.quermassintegralMixed_vadd, ConvexBody.quermassintegralMixed_smul (by omega) le_rfl]
  simp

/-- Inclusion--exclusion / nerve formula for `croftonSurfaceArea3D` on a finite union of
compact convex sets. -/
theorem croftonSurfaceArea3D_biUnion_eq_nerve {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) :
    croftonSurfaceArea3D (⋃ i ∈ s, F i) =
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * croftonSurfaceArea3D (⋂ i ∈ I, F i) := by
  rw [croftonSurfaceArea3D_def]
  have hinner : ∀ u : S2,
      ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D (⋃ i ∈ s, F i) u w : ℝ) =
        ∑ I ∈ s.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (I.card + 1) *
            ∫ w : (ℝ ∙ u.val)ᗮ, (lineSliceEuler3D (⋂ i ∈ I, F i) u w : ℝ) := fun u ↦ by
    rw [show (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D (⋃ i ∈ s, F i) u w : ℝ)) =
        fun w ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (I.card + 1) * (lineSliceEuler3D (⋂ i ∈ I, F i) u w : ℝ) from
        funext fun w ↦ by rw [lineSliceEuler3D_biUnion_eq_sum s F hF u w]; push_cast; rfl,
      integral_finset_sum_fun]
    · exact Finset.sum_congr rfl fun I _ ↦ integral_const_mul _ _
    · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hF hI
      exact (integrable_lineSliceEuler3D_of_isCompact_convex hc hcv u).const_mul _
  simp_rw [hinner]
  rw [integral_finset_sum_fun]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_const_mul, croftonSurfaceArea3D_def]; ring
  · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hF hI
    exact (integrable_integral_lineSliceEuler3D_of_isCompact_convex hc hcv).const_mul _

/-- Crofton surface area is nonnegative on every closed subset of `ℝ³`. -/
theorem croftonSurfaceArea3D_nonneg_of_isClosed {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsClosed K) : 0 ≤ croftonSurfaceArea3D K := by
  rw [croftonSurfaceArea3D_def]
  refine mul_nonneg (by norm_num) (integral_nonneg fun u ↦ integral_nonneg fun w ↦ ?_)
  change (0 : ℝ) ≤ (lineSliceEuler3D K u w : ℝ)
  rw [lineSliceEuler3D_def]
  exact_mod_cast eulerChar1D_nonneg_of_isClosed (hK.preimage (isometry_lineEmbed u w).continuous)

/-- Crofton surface area is nonnegative on the 3D convex ring. -/
theorem croftonSurfaceArea3D_nonneg {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) : 0 ≤ croftonSurfaceArea3D K :=
  croftonSurfaceArea3D_nonneg_of_isClosed hK.isClosed

/-- Valuation additivity of `croftonSurfaceArea3D` on `IsConvexRing`. -/
theorem croftonSurfaceArea3D_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    croftonSurfaceArea3D (A ∪ B) + croftonSurfaceArea3D (A ∩ B) =
      croftonSurfaceArea3D A + croftonSurfaceArea3D B := by
  simp only [croftonSurfaceArea3D_def, ← mul_add]
  congr 1
  rw [← integral_add (integrable_integral_lineSliceEuler3D (hA.union hB))
      (integrable_integral_lineSliceEuler3D (hA.inter hB)),
    ← integral_add (integrable_integral_lineSliceEuler3D hA)
      (integrable_integral_lineSliceEuler3D hB)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← integral_add (integrable_lineSliceEuler3D (hA.union hB) u)
      (integrable_lineSliceEuler3D (hA.inter hB) u),
    ← integral_add (integrable_lineSliceEuler3D hA u)
      (integrable_lineSliceEuler3D hB u)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hadd := eulerChar1D_union_add_inter (isConvexRing1D_lineSlice3D hA u w)
    (isConvexRing1D_lineSlice3D hB u w)
  have h1 : lineSlice3D (A ∪ B) u w = lineSlice3D A u w ∪ lineSlice3D B u w := by ext; simp
  have h2 : lineSlice3D (A ∩ B) u w = lineSlice3D A u w ∩ lineSlice3D B u w := by ext; simp
  simp only [lineSliceEuler3D_def, h1, h2]
  exact_mod_cast hadd

/-- Disjoint additivity of `croftonSurfaceArea3D` on `IsConvexRing`. -/
theorem croftonSurfaceArea3D_union_of_disjoint {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) (hd : Disjoint A B) :
    croftonSurfaceArea3D (A ∪ B) = croftonSurfaceArea3D A + croftonSurfaceArea3D B := by
  have h := croftonSurfaceArea3D_union_add_inter hA hB
  rw [hd.inter_eq, croftonSurfaceArea3D_empty, add_zero] at h
  exact h

/-- Unconditional translation invariance of `croftonSurfaceArea3D`. -/
@[simp, grind =]
theorem croftonSurfaceArea3D_vadd (v : EuclideanSpace ℝ (Fin 3))
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    croftonSurfaceArea3D (v +ᵥ K) = croftonSurfaceArea3D K := by
  simp only [croftonSurfaceArea3D_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [show (fun w : (ℝ ∙ u.val)ᗮ ↦ (lineSliceEuler3D (v +ᵥ K) u w : ℝ)) =
      fun w ↦ (lineSliceEuler3D K u (w - orthProj u v) : ℝ) from funext fun w ↦ by
        rw [lineSliceEuler3D_def, lineSlice3D_vadd, eulerChar1D_vadd, ← lineSliceEuler3D_def]]
  exact integral_sub_right_eq_self (fun w ↦ (lineSliceEuler3D K u w : ℝ)) (orthProj u v)

/-- Rigid-motion invariance of `croftonSurfaceArea3D` under affine isometric equivalences. -/
theorem croftonSurfaceArea3D_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    croftonSurfaceArea3D (e '' K) = croftonSurfaceArea3D K := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [Set.image_iUnion₂, croftonSurfaceArea3D_biUnion_eq_nerve s (fun C ↦ e '' C)
      (fun C hC ↦ ⟨(hs C hC).1.image e.continuous, (hs C hC).2.affine_image e.toAffineMap⟩),
    croftonSurfaceArea3D_biUnion_eq_nerve s (fun C ↦ C) hs]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
  rw [biInter_image_affineIsometryEquiv I (fun C ↦ C) e]
  by_cases hne : (⋂ C ∈ I, C).Nonempty
  · let K₀ : ConvexBody E3 := ⟨⋂ C ∈ I, C, hcv, hc, hne⟩
    have hcoe : e '' (K₀ : Set E3) =
        e 0 +ᵥ ((K₀.map e.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap) :
          Set E3) := by
      rw [affineIsometryEquiv_image_eq_vadd, ConvexBody.coe_map]; rfl
    change croftonSurfaceArea3D (e '' (K₀ : Set E3)) = croftonSurfaceArea3D (K₀ : Set E3)
    rw [hcoe, croftonSurfaceArea3D_vadd, croftonSurfaceArea3D_eq_three_mul_quermassintegralMixed,
      croftonSurfaceArea3D_eq_three_mul_quermassintegralMixed,
      ConvexBody.quermassintegralMixed_linearIsometryEquiv]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]

/-- Orthogonal invariance of `croftonSurfaceArea3D` under linear isometric equivalences. -/
theorem croftonSurfaceArea3D_image_linearIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    croftonSurfaceArea3D (e '' K) = croftonSurfaceArea3D K :=
  croftonSurfaceArea3D_image_affineIsometryEquiv hK e.toAffineIsometryEquiv

/-- Exact Crofton surface area of a closed ball of radius `r ≥ 0` in `ℝ³`:
`croftonSurfaceArea3D (closedBall x r) = 4 * π * r ^ 2`. -/
theorem croftonSurfaceArea3D_closedBall (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ}
    (hr : 0 ≤ r) :
    croftonSurfaceArea3D (Metric.closedBall x r) = 4 * Real.pi * r ^ 2 := by
  rw [closedBall_eq_vadd_smul_unitBall x hr, croftonSurfaceArea3D_vadd,
    croftonSurfaceArea3D_eq_three_mul_quermassintegralMixed,
    ConvexBody.quermassintegralMixed_smul (by omega) hr,
    ConvexBody.quermassintegralMixed_unitBall, unitBallVol_fin_three]
  ring

end CroftonSurfaceArea

/-! ### Section 2: 2D Planar Slices and Crofton Mean Curvature Integral `croftonMeanCurvature3D` -/

section CroftonMeanCurvature

/-- Two-dimensional planar slice of `K ⊆ ℝ³` orthogonal to `u ∈ S²` at signed height `s ∈ ℝ`,
identified with a subset of `ℝ²` via `Convex.orthogonalHyperplaneEquiv`. -/
noncomputable def planeSlice3D (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ((Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property)).symm p :
      EuclideanSpace ℝ (Fin 3)) + s • u.val ∈ K}

lemma planeSlice3D_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    planeSlice3D K u s =
      {p | ((Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property)).symm p :
          EuclideanSpace ℝ (Fin 3)) + s • u.val ∈ K} := by rfl

@[simp, grind =]
theorem mem_planeSlice3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {s : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planeSlice3D K u s ↔
      ((Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property)).symm p :
        EuclideanSpace ℝ (Fin 3)) + s • u.val ∈ K := by rfl

@[simp, grind =]
theorem planeSlice3D_empty (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    planeSlice3D (∅ : Set (EuclideanSpace ℝ (Fin 3))) u s = ∅ := by rfl

theorem planeSlice3D_biUnion {ι : Type*} (I : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    planeSlice3D (⋃ i ∈ I, F i) u s = ⋃ i ∈ I, planeSlice3D (F i) u s := by ext; simp

theorem planeSlice3D_biInter {ι : Type*} (I : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    planeSlice3D (⋂ i ∈ I, F i) u s = ⋂ i ∈ I, planeSlice3D (F i) u s := by ext; simp

private lemma isometry_planeEmbed (u : S2) (s : ℝ) :
    Isometry (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property)).symm p : E3) +
        s • u.val) := by
  refine Isometry.of_dist_eq fun p₁ p₂ ↦ ?_
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe,
    ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]

/-- Planar slicing preserves compactness. -/
theorem isCompact_planeSlice3D {C : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact C)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    IsCompact (planeSlice3D C u s) :=
  (isometry_planeEmbed u s).isClosedEmbedding.isCompact_preimage hc

/-- Planar slicing preserves convexity. -/
theorem convex_planeSlice3D {C : Set (EuclideanSpace ℝ (Fin 3))} (hcv : Convex ℝ C)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    Convex ℝ (planeSlice3D C u s) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  set e := Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property)
  have hpt : (e.symm (a • p₁ + b • p₂) : E3) + s • u.val =
      a • ((e.symm p₁ : E3) + s • u.val) + b • ((e.symm p₂ : E3) + s • u.val) := by
    calc (e.symm (a • p₁ + b • p₂) : E3) + s • u.val
        = a • (e.symm p₁ : E3) + b • (e.symm p₂ : E3) + (a + b) • (s • u.val) := by
          rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul,
            Submodule.coe_smul, hab, one_smul]
      _ = a • ((e.symm p₁ : E3) + s • u.val) + b • ((e.symm p₂ : E3) + s • u.val) := by
          simp only [add_smul, smul_add]; abel
  rw [mem_planeSlice3D, hpt]
  exact hcv hp₁ hp₂ ha hb hab

/-- Planar slices of sets in the 3D convex ring lie in the 2D convex ring. -/
theorem isConvexRing2D_planeSlice3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    IsConvexRing2D (planeSlice3D K u s) := by
  rcases hK with ⟨I, hI, rfl⟩
  rw [planeSlice3D_biUnion]
  exact isConvexRing_biUnion I (fun C ↦ planeSlice3D C u s) fun C hC ↦
    isConvexRing_of_isCompact_convex (isCompact_planeSlice3D (hI C hC).1 u s)
      (convex_planeSlice3D (hI C hC).2 u s)

private lemma planeSlice3D_vadd (v : E3) (K : Set E3) (u : S2) (s : ℝ) :
    planeSlice3D (v +ᵥ K) u s =
      Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property) (orthProj u v) +ᵥ
        planeSlice3D K u (s - ⟪v, u.val⟫) := by
  set e := Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property)
  have hv := orth_decomp_unit u v
  ext p
  simp only [mem_planeSlice3D, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨q, hq, hqeq⟩ ↦ ⟨p - e (orthProj u v), ?_, by abel⟩,
    fun ⟨r, hr, hreq⟩ ↦ ⟨(e.symm r : E3) + (s - ⟪v, u.val⟫) • u.val, hr, ?_⟩⟩
  · have hsub : (e.symm (p - e (orthProj u v)) : E3) + (s - ⟪v, u.val⟫) • u.val = q := by
      have h2 : q = (e.symm p : E3) + s • u.val - ((orthProj u v : E3) + ⟪v, u.val⟫ • u.val) := by
        rw [← hv]; exact eq_sub_of_add_eq' hqeq
      rw [map_sub, e.symm_apply_apply, Submodule.coe_sub, sub_smul, h2]; abel
    rwa [hsub]
  · rw [← hreq, map_add, e.symm_apply_apply, Submodule.coe_add, sub_smul]; nth_rw 1 [hv]; abel

/-- Two-dimensional Hadwiger Euler characteristic of the planar slice `planeSlice3D K u s`. -/
noncomputable def planeSliceEuler3D (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) : ℤ :=
  hadwigerEuler (planeSlice3D K u s)

lemma planeSliceEuler3D_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    planeSliceEuler3D K u s = hadwigerEuler (planeSlice3D K u s) := by rfl

/-- Inclusion--exclusion formula for `planeSliceEuler3D` on a finite union of compact convex
sets. -/
theorem planeSliceEuler3D_biUnion_eq_sum {ι : Type*} (I : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ i ∈ I, IsCompact (F i) ∧ Convex ℝ (F i))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    planeSliceEuler3D (⋃ i ∈ I, F i) u s =
      ∑ J ∈ I.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (J.card + 1) * planeSliceEuler3D (⋂ i ∈ J, F i) u s := by
  rw [planeSliceEuler3D_def, planeSlice3D_biUnion,
    hadwigerEuler_biUnion_eq_nerve I (fun i ↦ planeSlice3D (F i) u s)
      fun i hi ↦ ⟨isCompact_planeSlice3D (hF i hi).1 u s, convex_planeSlice3D (hF i hi).2 u s⟩]
  refine Finset.sum_congr rfl fun J hJ ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hF hJ
  rw [planeSliceEuler3D_def, hadwigerEuler_of_isCompact_convex (isCompact_planeSlice3D hc u s)
    (convex_planeSlice3D hcv u s), planeSlice3D_biInter]

private lemma planeSlice3D_nonempty_iff_mem_image (C : Set E3) (u : S2) (s : ℝ) :
    (planeSlice3D C u s).Nonempty ↔ s ∈ (fun x : E3 ↦ ⟪x, u.val⟫) '' C := by
  set e := Convex.orthogonalHyperplaneEquiv (mem_sphere_zero_iff_norm.mp u.property)
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  simp only [Set.Nonempty, mem_planeSlice3D, Set.mem_image]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨(e.symm p : E3) + s • u.val, hp, ?_⟩,
    fun ⟨x, hx, hxs⟩ ↦ ⟨e (orthProj u x), ?_⟩⟩
  · rw [inner_add_left, inner_orth_unit u (e.symm p), zero_add, inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; simp
  · rw [e.symm_apply_apply, ← hxs, ← orth_decomp_unit u x]; exact hx

private lemma planeSliceEuler3D_eq_indicator_Icc (K : ConvexBody E3) (u : S2) (s : ℝ) :
    (planeSliceEuler3D (K : Set E3) u s : ℝ) =
      (Set.Icc (-K.innerSupportFun (-u.val)) (K.innerSupportFun u.val)).indicator
        (fun _ ↦ (1 : ℝ)) s := by
  rw [planeSliceEuler3D_def,
    hadwigerEuler_of_isCompact_convex (isCompact_planeSlice3D K.isCompact u s)
      (convex_planeSlice3D K.convex u s)]
  have himg : (fun x : E3 ↦ ⟪x, u.val⟫) '' (K : Set E3) =
      Set.Icc (-K.innerSupportFun (-u.val)) (K.innerSupportFun u.val) := by
    have hconv : Convex ℝ ((fun x : E3 ↦ ⟪x, u.val⟫) '' (K : Set E3)) := by
      have hlin : (fun x : E3 ↦ ⟪x, u.val⟫) = (innerSL ℝ u.val).toLinearMap :=
        funext fun x ↦ real_inner_comm u.val x
      rw [hlin]; exact K.convex.linear_image (innerSL ℝ u.val).toLinearMap
    ext t
    refine ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨?_, hxt ▸ K.inner_le_innerSupportFun u.val hx⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · have hneg := K.inner_le_innerSupportFun (-u.val) hx; rw [inner_neg_right] at hneg; linarith
    · obtain ⟨x₁, hx₁, hmax⟩ := K.exists_mem_inner_eq_innerSupportFun u.val
      obtain ⟨x₂, hx₂, hmin⟩ := K.exists_mem_inner_eq_innerSupportFun (-u.val)
      rw [inner_neg_right] at hmin
      exact hconv.ordConnected.out ⟨x₂, hx₂, by linarith⟩ ⟨x₁, hx₁, hmax⟩ ⟨hlo, hhi⟩
  have hiff : (planeSlice3D (K : Set E3) u s).Nonempty ↔
      s ∈ Set.Icc (-K.innerSupportFun (-u.val)) (K.innerSupportFun u.val) := by
    rw [planeSlice3D_nonempty_iff_mem_image, himg]
  by_cases hne : (planeSlice3D (K : Set E3) u s).Nonempty
  · rw [nonemptyIndicator_of_nonempty hne, Set.indicator_of_mem (hiff.mp hne)]; norm_num
  · rw [nonemptyIndicator_of_not_nonempty hne, Set.indicator_of_notMem (mt hiff.mpr hne)]
    norm_num

/-- For every compact convex set `C ⊆ ℝ³`, `s ↦ planeSliceEuler3D C u s` is integrable
on `ℝ`. -/
theorem integrable_planeSliceEuler3D_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCompact C) (hcv : Convex ℝ C)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Integrable (fun s : ℝ ↦ (planeSliceEuler3D C u s : ℝ)) := by
  by_cases hne : C.Nonempty
  · let K : ConvexBody E3 := ⟨C, hcv, hc, hne⟩
    rw [show (fun s : ℝ ↦ (planeSliceEuler3D C u s : ℝ)) =
        (Set.Icc (-K.innerSupportFun (-u.val)) (K.innerSupportFun u.val)).indicator
          (fun _ ↦ (1 : ℝ)) from funext (planeSliceEuler3D_eq_indicator_Icc K u)]
    exact (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp [planeSliceEuler3D_def]

/-- For every set `K` in the 3D convex ring, `s ↦ planeSliceEuler3D K u s` is integrable
on `ℝ`. -/
theorem integrable_planeSliceEuler3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Integrable (fun s : ℝ ↦ (planeSliceEuler3D K u s : ℝ)) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [show (fun t : ℝ ↦ (planeSliceEuler3D (⋃ C ∈ s, C) u t : ℝ)) =
      fun t ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * (planeSliceEuler3D (⋂ C ∈ I, C) u t : ℝ) from funext fun t ↦ by
          rw [planeSliceEuler3D_biUnion_eq_sum s (fun C ↦ C) hs u t]; push_cast; rfl]
  refine integrable_finset_sum_fun _ fun I hI ↦ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
  exact (integrable_planeSliceEuler3D_of_isCompact_convex hc hcv u).const_mul _

/-- For every convex body `K ⊆ ℝ³` and unit direction `u ∈ S²`, the height integral of
`planeSliceEuler3D K u` equals the width `K.innerSupportFun u + K.innerSupportFun (-u)`. -/
theorem integral_planeSliceEuler3D_of_convexBody
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ s : ℝ, (planeSliceEuler3D (K : Set (EuclideanSpace ℝ (Fin 3))) u s : ℝ) =
      K.innerSupportFun u.val + K.innerSupportFun (-u.val) := by
  rw [show (fun s : ℝ ↦ (planeSliceEuler3D (K : Set E3) u s : ℝ)) =
      (Set.Icc (-K.innerSupportFun (-u.val)) (K.innerSupportFun u.val)).indicator
        (fun _ ↦ (1 : ℝ)) from funext (planeSliceEuler3D_eq_indicator_Icc K u),
    integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, Real.volume_real_Icc]
  have hle : -K.innerSupportFun (-u.val) ≤ K.innerSupportFun u.val := by
    obtain ⟨x, hx⟩ := K.nonempty
    have h1 := K.inner_le_innerSupportFun u.val hx
    have h2 := K.inner_le_innerSupportFun (-u.val) hx
    rw [inner_neg_right] at h2; linarith
  rw [max_eq_left (by linarith)]; ring

private lemma integrable_integral_planeSliceEuler3D_of_isCompact_convex {C : Set E3}
    (hc : IsCompact C) (hcv : Convex ℝ C) :
    Integrable (fun u : S2 ↦ ∫ s : ℝ, (planeSliceEuler3D C u s : ℝ))
      (TauCeti.Probability.uniformSphereMeasure E3) := by
  by_cases hne : C.Nonempty
  · let K : ConvexBody E3 := ⟨C, hcv, hc, hne⟩
    rw [show (fun u : S2 ↦ ∫ s : ℝ, (planeSliceEuler3D C u s : ℝ)) =
        fun u : S2 ↦ K.innerSupportFun u.val + K.innerSupportFun (-u.val) from
        funext (integral_planeSliceEuler3D_of_convexBody K)]
    exact ((K.continuous_innerSupportFun.comp continuous_subtypeVal).add
      (K.continuous_innerSupportFun.comp
        (continuous_neg.comp continuous_subtypeVal))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp [planeSliceEuler3D_def]

/-- For every set `K` in the 3D convex ring, the direction function
`u ↦ ∫ s, planeSliceEuler3D K u s` is integrable against `uniformSphereMeasure`. -/
theorem integrable_integral_planeSliceEuler3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) :
    Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∫ s : ℝ, (planeSliceEuler3D K u s : ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [show (fun u : S2 ↦ ∫ t : ℝ, (planeSliceEuler3D (⋃ C ∈ s, C) u t : ℝ)) =
      fun u : S2 ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * ∫ t : ℝ, (planeSliceEuler3D (⋂ C ∈ I, C) u t : ℝ) from
      funext fun u ↦ by
        rw [show (fun t : ℝ ↦ (planeSliceEuler3D (⋃ C ∈ s, C) u t : ℝ)) =
            fun t ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (I.card + 1) * (planeSliceEuler3D (⋂ C ∈ I, C) u t : ℝ) from
            funext fun t ↦ by
              rw [planeSliceEuler3D_biUnion_eq_sum s (fun C ↦ C) hs u t]; push_cast; rfl,
          integral_finset_sum_fun]
        · exact Finset.sum_congr rfl fun I _ ↦ integral_const_mul _ _
        · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
          exact (integrable_planeSliceEuler3D_of_isCompact_convex hc hcv u).const_mul _]
  refine integrable_finset_sum_fun _ fun I hI ↦ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
  exact (integrable_integral_planeSliceEuler3D_of_isCompact_convex hc hcv).const_mul _

/-- Crofton mean curvature integral on `ℝ³`, defined by averaging the 2D Hadwiger Euler
characteristic of planar slices over the unit sphere `S²`. -/
noncomputable def croftonMeanCurvature3D (K : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (2 * Real.pi) *
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ s : ℝ, (planeSliceEuler3D K u s : ℝ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

lemma croftonMeanCurvature3D_def (K : Set (EuclideanSpace ℝ (Fin 3))) :
    croftonMeanCurvature3D K =
      (2 * Real.pi) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (∫ s : ℝ, (planeSliceEuler3D K u s : ℝ))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by rfl

@[simp, grind =]
theorem croftonMeanCurvature3D_empty :
    croftonMeanCurvature3D (∅ : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  simp [croftonMeanCurvature3D_def, planeSliceEuler3D_def]

/-- Crofton mean curvature integral coincides with `4 * π * K.meanRadius` on every convex
body `K ⊆ ℝ³`. -/
theorem croftonMeanCurvature3D_eq_four_mul_pi_mul_meanRadius
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    croftonMeanCurvature3D (K : Set (EuclideanSpace ℝ (Fin 3))) =
      4 * Real.pi * K.meanRadius := by
  rw [croftonMeanCurvature3D_def]
  simp_rw [integral_planeSliceEuler3D_of_convexBody K]
  have hint2 : Integrable (fun u : S2 ↦ K.innerSupportFun (-u.val))
      (TauCeti.Probability.uniformSphereMeasure E3) :=
    (K.continuous_innerSupportFun.comp
      (continuous_neg.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add K.integrable_innerSupportFun_uniformSphereMeasure hint2]
  have hneg : ∫ u : S2, K.innerSupportFun (-u.val)
      ∂TauCeti.Probability.uniformSphereMeasure E3 = K.meanRadius := by
    let φ : S2 → S2 := Subtype.map (LinearIsometryEquiv.neg (R := ℝ) (E := E3))
      fun x hx ↦ by simpa using hx
    have hmap : (TauCeti.Probability.uniformSphereMeasure E3).map φ =
        TauCeti.Probability.uniformSphereMeasure E3 :=
      LinearIsometryEquiv.map_uniformSphereMeasure (LinearIsometryEquiv.neg (R := ℝ) (E := E3))
    have hφ_meas : AEMeasurable φ (TauCeti.Probability.uniformSphereMeasure E3) :=
      (Continuous.subtype_mk (continuous_neg.comp continuous_subtypeVal) _).measurable.aemeasurable
    have hf_meas : AEStronglyMeasurable (fun θ : S2 ↦ K.innerSupportFun θ.val)
        ((TauCeti.Probability.uniformSphereMeasure E3).map φ) :=
      (K.continuous_innerSupportFun.comp continuous_subtypeVal).aestronglyMeasurable
    calc ∫ u : S2, K.innerSupportFun (-u.val) ∂TauCeti.Probability.uniformSphereMeasure E3
        = ∫ u : S2, K.innerSupportFun (φ u).val ∂TauCeti.Probability.uniformSphereMeasure E3 := rfl
      _ = ∫ θ : S2, K.innerSupportFun θ.val
            ∂(TauCeti.Probability.uniformSphereMeasure E3).map φ :=
          (integral_map hφ_meas hf_meas).symm
      _ = ∫ θ : S2, K.innerSupportFun θ.val ∂TauCeti.Probability.uniformSphereMeasure E3 := by
          rw [hmap]
      _ = K.meanRadius := K.meanRadius_def.symm
  rw [← K.meanRadius_def, hneg]; ring

/-- Unconditional translation invariance of `croftonMeanCurvature3D`. -/
@[simp, grind =]
theorem croftonMeanCurvature3D_vadd (v : EuclideanSpace ℝ (Fin 3))
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    croftonMeanCurvature3D (v +ᵥ K) = croftonMeanCurvature3D K := by
  simp only [croftonMeanCurvature3D_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [show (fun s : ℝ ↦ (planeSliceEuler3D (v +ᵥ K) u s : ℝ)) =
      fun s ↦ (planeSliceEuler3D K u (s - ⟪v, u.val⟫) : ℝ) from funext fun s ↦ by
        rw [planeSliceEuler3D_def, planeSlice3D_vadd, hadwigerEuler_vadd,
          ← planeSliceEuler3D_def]]
  exact integral_sub_right_eq_self (fun s ↦ (planeSliceEuler3D K u s : ℝ)) ⟪v, u.val⟫

@[simp, grind =]
theorem croftonMeanCurvature3D_singleton (p : EuclideanSpace ℝ (Fin 3)) :
    croftonMeanCurvature3D ({p} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  have hcb : ({p} : Set E3) = p +ᵥ (ConvexBody.closedBall (0 : E3) 0 le_rfl : Set E3) := by
    rw [ConvexBody.coe_closedBall, Metric.closedBall_zero]; ext x; simp
  rw [hcb, croftonMeanCurvature3D_vadd, croftonMeanCurvature3D_eq_four_mul_pi_mul_meanRadius,
    ConvexBody.meanRadius_closedBall le_rfl, mul_zero]

/-- Inclusion--exclusion / nerve formula for `croftonMeanCurvature3D` on a finite union of
compact convex sets. -/
theorem croftonMeanCurvature3D_biUnion_eq_nerve {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) :
    croftonMeanCurvature3D (⋃ i ∈ s, F i) =
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * croftonMeanCurvature3D (⋂ i ∈ I, F i) := by
  rw [croftonMeanCurvature3D_def]
  have hinner : ∀ u : S2,
      ∫ t : ℝ, (planeSliceEuler3D (⋃ i ∈ s, F i) u t : ℝ) =
        ∑ I ∈ s.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (I.card + 1) *
            ∫ t : ℝ, (planeSliceEuler3D (⋂ i ∈ I, F i) u t : ℝ) := fun u ↦ by
    rw [show (fun t : ℝ ↦ (planeSliceEuler3D (⋃ i ∈ s, F i) u t : ℝ)) =
        fun t ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (I.card + 1) * (planeSliceEuler3D (⋂ i ∈ I, F i) u t : ℝ) from
        funext fun t ↦ by rw [planeSliceEuler3D_biUnion_eq_sum s F hF u t]; push_cast; rfl,
      integral_finset_sum_fun]
    · exact Finset.sum_congr rfl fun I _ ↦ integral_const_mul _ _
    · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hF hI
      exact (integrable_planeSliceEuler3D_of_isCompact_convex hc hcv u).const_mul _
  simp_rw [hinner]
  rw [integral_finset_sum_fun]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_const_mul, croftonMeanCurvature3D_def]; ring
  · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hF hI
    exact (integrable_integral_planeSliceEuler3D_of_isCompact_convex hc hcv).const_mul _

/-- Crofton mean curvature integral is nonnegative on every convex body `K ⊆ ℝ³`. -/
theorem croftonMeanCurvature3D_nonneg_of_convexBody
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ croftonMeanCurvature3D (K : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [croftonMeanCurvature3D_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun u ↦ integral_nonneg fun s ↦ ?_)
  rw [planeSliceEuler3D_eq_indicator_Icc K u s]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s

/-- Valuation additivity of `croftonMeanCurvature3D` on `IsConvexRing`. -/
theorem croftonMeanCurvature3D_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    croftonMeanCurvature3D (A ∪ B) + croftonMeanCurvature3D (A ∩ B) =
      croftonMeanCurvature3D A + croftonMeanCurvature3D B := by
  simp only [croftonMeanCurvature3D_def, ← mul_add]
  congr 1
  rw [← integral_add (integrable_integral_planeSliceEuler3D (hA.union hB))
      (integrable_integral_planeSliceEuler3D (hA.inter hB)),
    ← integral_add (integrable_integral_planeSliceEuler3D hA)
      (integrable_integral_planeSliceEuler3D hB)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← integral_add (integrable_planeSliceEuler3D (hA.union hB) u)
      (integrable_planeSliceEuler3D (hA.inter hB) u),
    ← integral_add (integrable_planeSliceEuler3D hA u)
      (integrable_planeSliceEuler3D hB u)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hadd := hadwigerEuler_union_add_inter (isConvexRing2D_planeSlice3D hA u s)
    (isConvexRing2D_planeSlice3D hB u s)
  have h1 : planeSlice3D (A ∪ B) u s = planeSlice3D A u s ∪ planeSlice3D B u s := by ext; simp
  have h2 : planeSlice3D (A ∩ B) u s = planeSlice3D A u s ∩ planeSlice3D B u s := by ext; simp
  simp only [planeSliceEuler3D_def, h1, h2]
  exact_mod_cast hadd

/-- Disjoint additivity of `croftonMeanCurvature3D` on `IsConvexRing`. -/
theorem croftonMeanCurvature3D_union_of_disjoint {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) (hd : Disjoint A B) :
    croftonMeanCurvature3D (A ∪ B) = croftonMeanCurvature3D A + croftonMeanCurvature3D B := by
  have h := croftonMeanCurvature3D_union_add_inter hA hB
  rw [hd.inter_eq, croftonMeanCurvature3D_empty, add_zero] at h
  exact h

/-- Rigid-motion invariance of `croftonMeanCurvature3D` under affine isometric
equivalences. -/
theorem croftonMeanCurvature3D_image_affineIsometryEquiv
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsConvexRing K)
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    croftonMeanCurvature3D (e '' K) = croftonMeanCurvature3D K := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [Set.image_iUnion₂, croftonMeanCurvature3D_biUnion_eq_nerve s (fun C ↦ e '' C)
      (fun C hC ↦ ⟨(hs C hC).1.image e.continuous, (hs C hC).2.affine_image e.toAffineMap⟩),
    croftonMeanCurvature3D_biUnion_eq_nerve s (fun C ↦ C) hs]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_mv3d hs hI
  rw [biInter_image_affineIsometryEquiv I (fun C ↦ C) e]
  by_cases hne : (⋂ C ∈ I, C).Nonempty
  · let K₀ : ConvexBody E3 := ⟨⋂ C ∈ I, C, hcv, hc, hne⟩
    have hcoe : e '' (K₀ : Set E3) =
        e 0 +ᵥ ((K₀.map e.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap) :
          Set E3) := by
      rw [affineIsometryEquiv_image_eq_vadd, ConvexBody.coe_map]; rfl
    change croftonMeanCurvature3D (e '' (K₀ : Set E3)) = croftonMeanCurvature3D (K₀ : Set E3)
    rw [hcoe, croftonMeanCurvature3D_vadd,
      croftonMeanCurvature3D_eq_four_mul_pi_mul_meanRadius,
      croftonMeanCurvature3D_eq_four_mul_pi_mul_meanRadius,
      ConvexBody.meanRadius_map_linearIsometryEquiv]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]

/-- Orthogonal invariance of `croftonMeanCurvature3D` under linear isometric equivalences. -/
theorem croftonMeanCurvature3D_image_linearIsometryEquiv
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsConvexRing K)
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    croftonMeanCurvature3D (e '' K) = croftonMeanCurvature3D K :=
  croftonMeanCurvature3D_image_affineIsometryEquiv hK e.toAffineIsometryEquiv

/-- Exact Crofton mean curvature integral of a closed ball of radius `r ≥ 0` in `ℝ³`:
`croftonMeanCurvature3D (closedBall x r) = 4 * π * r`. -/
theorem croftonMeanCurvature3D_closedBall (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ}
    (hr : 0 ≤ r) :
    croftonMeanCurvature3D (Metric.closedBall x r) = 4 * Real.pi * r := by
  have hcb : Metric.closedBall x r = x +ᵥ (ConvexBody.closedBall (0 : E3) _ hr : Set E3) := by
    rw [ConvexBody.coe_closedBall]
    ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_vadd_set, vadd_eq_add, sub_zero]
    exact ⟨fun hy ↦ ⟨y - x, hy, by abel⟩,
      fun ⟨z, hz, hy⟩ ↦ by rw [← hy, add_sub_cancel_left]; exact hz⟩
  rw [hcb, croftonMeanCurvature3D_vadd, croftonMeanCurvature3D_eq_four_mul_pi_mul_meanRadius,
    ConvexBody.meanRadius_closedBall hr]

end CroftonMeanCurvature

/-! ### Section 3: Volume Valuation Properties and Abstract Chain Telescoping -/

section VolumeAndTelescoping

/-- Valuation additivity of 3D Lebesgue volume on `IsConvexRing`. -/
theorem volume_real_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    volume.real (A ∪ B) + volume.real (A ∩ B) = volume.real A + volume.real B := by
  have h := congrArg ENNReal.toReal
    (measure_union_add_inter (μ := (volume : Measure E3)) A hB.isCompact.measurableSet)
  rw [ENNReal.toReal_add (hA.union hB).isCompact.measure_lt_top.ne
      (hA.inter hB).isCompact.measure_lt_top.ne,
    ENNReal.toReal_add hA.isCompact.measure_lt_top.ne hB.isCompact.measure_lt_top.ne] at h
  exact h

/-- Rigid-motion invariance of 3D Lebesgue volume on `IsConvexRing` under affine isometric
equivalences. -/
theorem volume_real_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    volume.real (e '' K) = volume.real K := by
  rw [affineIsometryEquiv_image_eq_vadd, Measure.real, Measure.real, measure_vadd,
    show e.linearIsometryEquiv '' K = e.linearIsometryEquiv.symm ⁻¹' K from
      Equiv.image_eq_preimage_symm e.linearIsometryEquiv.toEquiv K,
    e.linearIsometryEquiv.symm.measurePreserving.measure_preimage
      hK.isCompact.measurableSet.nullMeasurableSet]

private lemma iUnion_fin_succ {α : Type*} {m : ℕ} (B : Fin (m + 2) → Set α) :
    (⋃ i : Fin (m + 2), B i) = (⋃ i : Fin (m + 1), B i.castSucc) ∪ B (Fin.last (m + 1)) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inr h) (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi,
    fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (fun hx ↦ ⟨Fin.last (m + 1), hx⟩)⟩

private lemma pred_iUnion_fin_succ {α : Type*} (P : Set α → Prop)
    (hP_union : ∀ {A B}, P A → P B → P (A ∪ B)) :
    ∀ (m : ℕ) (B : Fin (m + 1) → Set α), (∀ i, P (B i)) → P (⋃ i : Fin (m + 1), B i)
  | 0, B, hB => by
    have hu : (⋃ i : Fin 1, B i) = B 0 := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ by rwa [Fin.eq_zero i] at hi, fun hx ↦ ⟨0, hx⟩⟩
    rw [hu]; exact hB 0
  | k + 1, B, hB => by
    rw [iUnion_fin_succ]
    exact hP_union (pred_iUnion_fin_succ P hP_union k (fun i ↦ B i.castSucc) fun i ↦ hB i.castSucc)
      (hB (Fin.last (k + 1)))

private lemma valuation_chain_telescoping_aux {α G : Type*} [AddCommGroup G]
    (P : Set α → Prop) (hP_union : ∀ {A B}, P A → P B → P (A ∪ B)) (v : Set α → G)
    (hv : ∀ {A B}, P A → P B → v (A ∪ B) + v (A ∩ B) = v A + v B) :
    ∀ (m : ℕ) (B : Fin (m + 1) → Set α), (∀ i, P (B i)) →
      (∀ i j k : Fin (m + 1), i < k → k < j → B i ∩ B j ⊆ B k) →
      v (⋃ i : Fin (m + 1), B i) =
        ∑ i : Fin (m + 1), v (B i) -
          ∑ i : Fin m, v (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩)
  | 0, B, _, _ => by
    have hu : (⋃ i : Fin 1, B i) = B 0 := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ by rwa [Fin.eq_zero i] at hi, fun hx ↦ ⟨0, hx⟩⟩
    rw [hu]; simp
  | m + 1, B, hB, htube => by
    let B' : Fin (m + 1) → Set α := fun i ↦ B i.castSucc
    have hinter : (⋃ i : Fin (m + 1), B' i) ∩ B (Fin.last (m + 1)) =
        B (Fin.last m).castSucc ∩ B (Fin.last (m + 1)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
      refine ⟨fun ⟨⟨i, hi⟩, hlast⟩ ↦ ⟨?_, hlast⟩, fun ⟨hm, hlast⟩ ↦ ⟨⟨Fin.last m, hm⟩, hlast⟩⟩
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
      · exact hi
      · exact htube i.castSucc (Fin.last (m + 1)) (Fin.last m).castSucc
          (Fin.castSucc_lt_castSucc_iff.mpr hlt) (Fin.castSucc_lt_last (Fin.last m)) ⟨hi, hlast⟩
    have hval := hv (pred_iUnion_fin_succ P hP_union m B' fun i ↦ hB i.castSucc)
      (hB (Fin.last (m + 1)))
    rw [← iUnion_fin_succ B, hinter] at hval
    have hih := valuation_chain_telescoping_aux P hP_union v hv m B' (fun i ↦ hB i.castSucc)
      fun i j k hik hkj ↦ htube i.castSucc j.castSucc k.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr hik) (Fin.castSucc_lt_castSucc_iff.mpr hkj)
    have hsum1 : ∑ i : Fin (m + 2), v (B i) =
        ∑ i : Fin (m + 1), v (B' i) + v (B (Fin.last (m + 1))) :=
      Fin.sum_univ_castSucc (fun i : Fin (m + 2) ↦ v (B i))
    have hsum2 : ∑ i : Fin (m + 1), v (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) =
        ∑ i : Fin m, v (B' ⟨i.val, by omega⟩ ∩ B' ⟨i.val + 1, by omega⟩) +
          v (B (Fin.last m).castSucc ∩ B (Fin.last (m + 1))) := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [eq_sub_of_add_eq hval, hih, hsum1, hsum2]
    abel

/-- Abstract chain telescoping for any additive valuation on a family of sets satisfying the
simple-tube condition `B i ∩ B j ⊆ B k` for `i < k < j`. -/
theorem valuation_chain_telescoping {α G : Type*} [AddCommGroup G]
    (P : Set α → Prop) (hP_union : ∀ {A B}, P A → P B → P (A ∪ B)) (v : Set α → G)
    (hv : ∀ {A B}, P A → P B → v (A ∪ B) + v (A ∩ B) = v A + v B)
    {n : ℕ} (hn : 1 ≤ n) (B : Fin n → Set α) (hB : ∀ i : Fin n, P (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    v (⋃ i : Fin n, B i) =
      ∑ i : Fin n, v (B i) -
        ∑ i : Fin (n - 1), v (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact valuation_chain_telescoping_aux P hP_union v hv m B hB htube

/-- Simple-tube chain telescoping for 3D Lebesgue volume on `IsConvexRing`. -/
theorem volume_real_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    volume.real (⋃ i : Fin n, B i) =
      ∑ i : Fin n, volume.real (B i) -
        ∑ i : Fin (n - 1), volume.real (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) :=
  valuation_chain_telescoping IsConvexRing IsConvexRing.union volume.real
    volume_real_union_add_inter hn B hB htube

/-- Simple-tube chain telescoping for `croftonSurfaceArea3D` on `IsConvexRing`. -/
theorem croftonSurfaceArea3D_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    croftonSurfaceArea3D (⋃ i : Fin n, B i) =
      ∑ i : Fin n, croftonSurfaceArea3D (B i) -
        ∑ i : Fin (n - 1), croftonSurfaceArea3D (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) :=
  valuation_chain_telescoping IsConvexRing IsConvexRing.union croftonSurfaceArea3D
    croftonSurfaceArea3D_union_add_inter hn B hB htube

/-- Simple-tube chain telescoping for `croftonMeanCurvature3D` on `IsConvexRing`. -/
theorem croftonMeanCurvature3D_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    croftonMeanCurvature3D (⋃ i : Fin n, B i) =
      ∑ i : Fin n, croftonMeanCurvature3D (B i) -
        ∑ i : Fin (n - 1),
          croftonMeanCurvature3D (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) :=
  valuation_chain_telescoping IsConvexRing IsConvexRing.union croftonMeanCurvature3D
    croftonMeanCurvature3D_union_add_inter hn B hB htube

/-- Simple-tube chain telescoping for `hadwigerEuler3D` on `IsConvexRing`. -/
theorem hadwigerEuler3D_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    hadwigerEuler3D (⋃ i : Fin n, B i) =
      ∑ i : Fin n, hadwigerEuler3D (B i) -
        ∑ i : Fin (n - 1), hadwigerEuler3D (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) :=
  valuation_chain_telescoping IsConvexRing IsConvexRing.union hadwigerEuler3D
    hadwigerEuler3D_union_add_inter hn B hB htube

end VolumeAndTelescoping

/-! ### Section 4: Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the closed unit ball in `ℝ³` has Crofton surface area `4 * π`. -/
theorem croftonSurfaceArea3D_unitBall :
    croftonSurfaceArea3D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi := by
  rw [croftonSurfaceArea3D_closedBall 0 zero_le_one]; ring

/-- Positive witness: the closed unit ball in `ℝ³` has Crofton mean curvature integral `4 * π`. -/
theorem croftonMeanCurvature3D_unitBall :
    croftonMeanCurvature3D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi := by
  rw [croftonMeanCurvature3D_closedBall 0 zero_le_one]; ring

private lemma touching_unitBalls_inter :
    Metric.closedBall (spatialPt 0 0 0) 1 ∩ Metric.closedBall (spatialPt 2 0 0) 1 =
      {spatialPt 1 0 0} := by
  ext p
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hp ↦ hp ▸ ⟨?_, ?_⟩⟩
  · have h1' : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 := by
      have hsq : dist p (spatialPt 0 0 0) ^ 2 ≤ 1 ^ 2 := by
        nlinarith [dist_nonneg (x := p) (y := spatialPt 0 0 0)]
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)] at hsq
      simpa [Real.dist_eq] using hsq
    have h2' : (p 0 - 2) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 := by
      have hsq : dist p (spatialPt 2 0 0) ^ 2 ≤ 1 ^ 2 := by
        nlinarith [dist_nonneg (x := p) (y := spatialPt 2 0 0)]
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)] at hsq
      simpa [Real.dist_eq] using hsq
    have hsum : (p 0 - 1) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 ≤ 0 := by nlinarith
    have hp0 : p 0 = 1 := by nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2)]
    have hp2 : p 2 = 0 := by nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2)]
    ext i; fin_cases i <;> simp [hp0, hp1, hp2]
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; norm_num [Real.dist_eq]
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; norm_num [Real.dist_eq]

/-- Positive witness: two touching closed unit balls in `ℝ³` have Crofton surface area
`8 * π`. -/
theorem croftonSurfaceArea3D_two_touching_unitBalls :
    croftonSurfaceArea3D
      (Metric.closedBall (spatialPt 0 0 0) 1 ∪ Metric.closedBall (spatialPt 2 0 0) 1) =
      8 * Real.pi := by
  have h := croftonSurfaceArea3D_union_add_inter (isConvexRing_closedBall (spatialPt 0 0 0) 1)
    (isConvexRing_closedBall (spatialPt 2 0 0) 1)
  rw [touching_unitBalls_inter, croftonSurfaceArea3D_singleton, add_zero,
    croftonSurfaceArea3D_closedBall _ zero_le_one,
    croftonSurfaceArea3D_closedBall _ zero_le_one] at h
  linarith

/-- Positive witness: two touching closed unit balls in `ℝ³` have Crofton mean curvature
integral `8 * π`. -/
theorem croftonMeanCurvature3D_two_touching_unitBalls :
    croftonMeanCurvature3D
      (Metric.closedBall (spatialPt 0 0 0) 1 ∪ Metric.closedBall (spatialPt 2 0 0) 1) =
      8 * Real.pi := by
  have h := croftonMeanCurvature3D_union_add_inter (isConvexRing_closedBall (spatialPt 0 0 0) 1)
    (isConvexRing_closedBall (spatialPt 2 0 0) 1)
  rw [touching_unitBalls_inter, croftonMeanCurvature3D_singleton, add_zero,
    croftonMeanCurvature3D_closedBall _ zero_le_one,
    croftonMeanCurvature3D_closedBall _ zero_le_one] at h
  linarith

/-- Positive witness: two touching closed unit balls in `ℝ³` have Lebesgue volume
`8 * π / 3`. -/
theorem volume_real_two_touching_unitBalls :
    volume.real
      (Metric.closedBall (spatialPt 0 0 0) 1 ∪ Metric.closedBall (spatialPt 2 0 0) 1) =
      8 * Real.pi / 3 := by
  have h := volume_real_union_add_inter (isConvexRing_closedBall (spatialPt 0 0 0) 1)
    (isConvexRing_closedBall (spatialPt 2 0 0) 1)
  have hs0 : volume.real ({spatialPt 1 0 0} : Set E3) = 0 := by simp [Measure.real]
  rw [touching_unitBalls_inter, hs0, add_zero,
    ConvexBody.volume_real_closedBall_fin_three _ zero_le_one,
    ConvexBody.volume_real_closedBall_fin_three _ zero_le_one] at h
  linarith

/-- Positive witness: two touching closed unit balls in `ℝ³` have 3D Hadwiger Euler
characteristic `1`. -/
theorem hadwigerEuler3D_two_touching_unitBalls :
    hadwigerEuler3D
      (Metric.closedBall (spatialPt 0 0 0) 1 ∪ Metric.closedBall (spatialPt 2 0 0) 1) = 1 := by
  have h := hadwigerEuler3D_union_add_inter (isConvexRing_closedBall (spatialPt 0 0 0) 1)
    (isConvexRing_closedBall (spatialPt 2 0 0) 1)
  rw [touching_unitBalls_inter, hadwigerEuler3D_singleton,
    hadwigerEuler3D_closedBall _ zero_le_one, hadwigerEuler3D_closedBall _ zero_le_one] at h
  omega

/-- Negative witness (sharpness of the simple-tube hypothesis): when three closed unit balls
violate `B i ∩ B j ⊆ B k` for `i < k < j`, the chain telescoping identity fails for
`hadwigerEuler3D`. -/
theorem two_intersecting_vs_three_chain_counterexample :
    ∃ B : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ i : Fin 3, IsConvexRing (B i)) ∧
      ¬(B 0 ∩ B 2 ⊆ B 1) ∧
      hadwigerEuler3D (⋃ i : Fin 3, B i) ≠
        ∑ i : Fin 3, hadwigerEuler3D (B i) -
          ∑ i : Fin 2, hadwigerEuler3D (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) := by
  let B₀ : Set E3 := Metric.closedBall (spatialPt 0 0 0) 1
  let B₁ : Set E3 := Metric.closedBall (spatialPt 4 0 0) 1
  let B : Fin 3 → Set E3 := ![B₀, B₁, B₀]
  have h4 : dist (spatialPt 0 0 0) (spatialPt 4 0 0) = 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; simp [Real.dist_eq]
  have hdisj : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    have hd : dist (spatialPt 0 0 0) (spatialPt 4 0 0) ≤ 2 :=
      calc dist (spatialPt 0 0 0) (spatialPt 4 0 0)
          ≤ dist (spatialPt 0 0 0) p + dist p (spatialPt 4 0 0) := dist_triangle _ _ _
        _ ≤ 1 + 1 := add_le_add (by simpa [dist_comm] using Metric.mem_closedBall.mp h1)
            (Metric.mem_closedBall.mp h2)
        _ = 2 := by norm_num
    linarith
  refine ⟨B, fun i ↦ by fin_cases i <;> exact isConvexRing_closedBall _ _, ?_, ?_⟩
  · intro hsub
    have hmem : spatialPt 0 0 0 ∈ B₁ := hsub ⟨by simp [B, B₀], by simp [B, B₀]⟩
    have hle : dist (spatialPt 0 0 0) (spatialPt 4 0 0) ≤ 1 := Metric.mem_closedBall.mp hmem
    linarith
  · have hunion : (⋃ i : Fin 3, B i) = B₀ ∪ B₁ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ, Fin.isValue]
      simp [B]; tauto
    have hrhs : ∑ i : Fin 3, hadwigerEuler3D (B i) -
        ∑ i : Fin 2, hadwigerEuler3D (B ⟨i.val, by omega⟩ ∩ B ⟨i.val + 1, by omega⟩) = 3 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_two]
      change hadwigerEuler3D B₀ + hadwigerEuler3D B₁ + hadwigerEuler3D B₀ -
          (hadwigerEuler3D (B 0 ∩ B 1) + hadwigerEuler3D (B 1 ∩ B 2)) = 3
      rw [show B 0 ∩ B 1 = ∅ from hdisj.inter_eq,
        show B 1 ∩ B 2 = ∅ from hdisj.symm.inter_eq, hadwigerEuler3D_empty,
        hadwigerEuler3D_closedBall _ zero_le_one, hadwigerEuler3D_closedBall _ zero_le_one]
      norm_num
    rw [hunion, hadwigerEuler3D_two_disjoint_balls, hrhs]
    decide

end Witnesses

end IntegralGeometry
