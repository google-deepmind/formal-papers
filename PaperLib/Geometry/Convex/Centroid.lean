/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Symmetrization.Basic
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart

/-!
# Affine Equivariance, Union Decomposition, Simplex Formulas, and Symmetrization of Centroids

General convex-geometry infrastructure for `Convex.centroid`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Affine equivariance**: translation, linear isomorphism equivariance, scaling, negation,
   invertible affine and homothety equivariance, and isometric transfer across inner product spaces.
2. **Finite union decomposition**: real-measure and set-integral splitting, weighted centroid
   decomposition, disjoint-interior overlap criteria, linear functional bounds, and piece removal.
3. **Simplices and triangles**: exact vertex-average centroid formulas for `TauCeti.fullSimplex`,
   full-dimensional simplices, and planar triangles.
4. **Steiner symmetrization**: convexity of Steiner symmetrals under boundedness alone, axial
   centroid vanishing, orthogonal linear moment invariance, and orthogonal centroid projection.
5. **Two-dimensional witnesses**: planar triangle, Steiner projection, and boundary-touching
   rectangle union examples.

## Main results

* `Convex.centroid_vadd`, `Convex.centroid_vadd_of_isCompact`,
  `Convex.centroid_vadd_of_isConvexBody`, `Convex.setIntegral_image_linearEquiv`,
  `Convex.centroid_image_linearEquiv`, `Convex.centroid_smul`, `Convex.centroid_neg`,
  `Convex.centroid_eq_zero_of_neg_eq`, `Convex.centroid_image_affineEquiv`,
  `Convex.centroid_image_affineEquiv_of_isCompact`,
  `Convex.centroid_image_affineEquiv_of_isCompact_interior`,
  `Convex.centroid_image_affineEquiv_of_isConvexBody`, `Convex.centroid_image_homothety`,
  `Convex.centroid_image_linearIsometryEquiv_right`: translation, linear, scaling, negation,
  affine, homothety, and isometric equivariance of `Convex.centroid`.
* `Convex.measureReal_biUnion_eq_sum`, `Convex.setIntegral_biUnion_eq_sum`,
  `Convex.centroid_biUnion_eq`, `Convex.pairwise_volume_inter_eq_zero_of_disjoint_interior`,
  `Convex.pairwise_volume_inter_eq_zero_of_convex_disjoint_interior`,
  `Convex.linearMap_centroid_biUnion_le`, `Convex.le_linearMap_centroid_biUnion`,
  `Convex.setIntegral_sdiff_eq_sub`, `Convex.centroid_sdiff_le_of_le`,
  `Convex.le_centroid_sdiff_of_ge`, `Convex.linearMap_centroid_sdiff_le`,
  `Convex.le_linearMap_centroid_sdiff`: finite-union centroid decomposition, disjoint-interior
  measure-zero overlap criteria, and linear functional bounds under union and piece removal.
* `Convex.centroid_fullSimplex`, `Convex.centroid_fullSimplex_apply`,
  `Convex.centroid_closedInterior`, `Convex.centroid_closedSimplex`,
  `Convex.centroid_closedSimplex_eq_simplex_centroid`, `Convex.centroid_triangle`,
  `Convex.centroid_triangle_closedSimplex`: exact vertex-average formulas for the centroid of
  full-dimensional simplices and planar triangles.
* `Convex.convex_steinerSymmetral_of_isBounded`, `Convex.inner_centroid_steinerSymmetral_self`,
  `Convex.setIntegral_inner_steinerSymmetral_of_inner_eq_zero`,
  `Convex.centroid_steinerSymmetral_eq_orthComplProj`,
  `Convex.centroid_convexBody_steinerSymmetral`: convexity of Steiner symmetrals of bounded convex
  sets and orthogonal projection of centroids under Steiner symmetrization.
* `Convex.exists_triangle_centroid`, `Convex.exists_steinerSymmetral_centroid_orthComplProj`,
  `Convex.exists_biUnion_centroid_witness`: explicit planar examples.

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications, vol. 151, Cambridge University Press, Cambridge, 2014,
  `doi:10.1017/cbo9781139003858`, ISBN 978-1-107-60101-7.
* P. M. Gruber, *Convex and Discrete Geometry*, Springer, Berlin–Heidelberg, 2007,
  `doi:10.1007/978-3-540-71133-9`, ISBN 978-3-540-71132-2.
* M. Berger, *Geometry I*, Universitext, Springer-Verlag, Berlin, 1987,
  `doi:10.1007/978-3-540-93815-6`, ISBN 978-3-540-11658-5.
* Marek Lassak, *Position of the centroid of a planar convex body*, arXiv:2202.01815 (2022)
  (source licensed under CC BY 4.0).

## Tags

centroid, affine equivariance, simplex, Steiner symmetrization, convex geometry
-/

public section

open MeasureTheory Metric Set Function
open scoped InnerProductSpace Pointwise

namespace Convex

/-! ### Private helper lemmas -/

private lemma volReal_pos {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {K : Set E} (hK_cpt : IsCompact K)
    (hK_int : (_root_.interior K).Nonempty) : 0 < volume.real K :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hK_int).trans_le (measure_mono interior_subset)).ne'
    hK_cpt.measure_lt_top.ne

private lemma integral_linearMap_eq_volumeReal_mul_centroid {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] (f : E →ₗ[ℝ] ℝ) {A : Set E}
    (hA_pos : volume.real A ≠ 0) (hA_int : IntegrableOn (fun x : E ↦ x) A) :
    ∫ x in A, f x = volume.real A * f (centroid A) := by
  rw [centroid_def, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA_pos, one_mul]
  exact f.toContinuousLinearMap.integral_comp_comm hA_int

private lemma map_continuousLinearEquiv_addHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (T : E ≃ₗ[ℝ] E) :
    Measure.map (T.toContinuousLinearEquiv : E → E) volume =
      ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ • (volume : Measure E) := by
  simpa [abs_inv] using Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure E) (LinearEquiv.isUnit_det' T).ne_zero

/-! ### Affine equivariance of `Convex.centroid` -/

section AffineEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Equivariance of the centroid under vector translation:
$\mathrm{centroid}(a + K) = a + \mathrm{centroid}(K)$ whenever $0 < \mathrm{vol}(K) < \infty$
and $x \mapsto x$ is integrable on $K$. -/
theorem centroid_vadd (a : E) {K : Set E} (hK_pos : 0 < volume.real K)
    (hK_int : IntegrableOn (fun x : E ↦ x) K) : centroid (a +ᵥ K) = a + centroid K := by
  have hint_eq : ∫ y in a +ᵥ K, y = volume.real K • a + ∫ x in K, x := by
    rw [← show (fun x : E ↦ a + x) '' K = a +ᵥ K from by
        ext y; simp [mem_vadd_set_iff_neg_vadd_mem],
      (measurePreserving_add_left volume a).setIntegral_image_emb
        (Homeomorph.addLeft a).measurableEmbedding (fun z ↦ z) K,
      integral_add (integrableOn_const fun htop ↦ by simp [measureReal_def, htop] at hK_pos)
        hK_int, setIntegral_const]
  rw [centroid_def, centroid_def, measureReal_def, measure_vadd, ← measureReal_def, hint_eq,
    smul_add, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]

/-- Translation equivariance of `Convex.centroid` for compact sets of positive real volume. -/
theorem centroid_vadd_of_isCompact (a : E) {K : Set E} (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K) : centroid (a +ᵥ K) = a + centroid K :=
  centroid_vadd a hK_pos (continuous_id.continuousOn.integrableOn_compact hK_cpt)

/-- Translation equivariance of `Convex.centroid` for full-dimensional convex bodies. -/
theorem centroid_vadd_of_isConvexBody (a : E) {K : Set E} (hK : IsConvexBody K) :
    centroid (a +ᵥ K) = a + centroid K :=
  centroid_vadd_of_isCompact a hK.isCompact (volReal_pos hK.isCompact hK.nonempty_interior)

/-- A linear automorphism $T : E \simeq_{\mathbb{R}} E$ transforms the set integral
$\int_K x\,dx$ by $\int_{T(K)} y\,dy = |\det T| \, T\bigl(\int_K x\,dx\bigr)$. -/
theorem setIntegral_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    ∫ y in T '' K, y = |LinearMap.det (T : E →ₗ[ℝ] E)| • T (∫ x in K, x) := by
  let TC : E ≃L[ℝ] E := T.toContinuousLinearEquiv
  have hme : MeasurableEmbedding (TC : E → E) := TC.toHomeomorph.measurableEmbedding
  have hd_pos : 0 < |LinearMap.det (T : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' T).ne_zero
  have h1 : ∫ y in TC '' K, y ∂Measure.map (TC : E → E) volume = TC (∫ x in K, x) := by
    rw [hme.setIntegral_map (fun y ↦ y) (TC '' K),
      show (TC : E → E) ⁻¹' ((TC : E → E) '' K) = K from TC.toEquiv.preimage_image K]
    exact TC.integral_comp_comm (fun x ↦ x)
  rw [map_continuousLinearEquiv_addHaar T, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hd_pos.le)] at h1
  rw [← show |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ • ∫ y in T '' K, y = T (∫ x in K, x) from h1,
    smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]

/-- Unconditional linear equivariance of `Convex.centroid`:
$\mathrm{centroid}(T(K)) = T(\mathrm{centroid}(K))$ for every $T : E \simeq_{\mathbb{R}} E$. -/
theorem centroid_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    centroid (T '' K) = T (centroid K) := by
  have hd_ne : |LinearMap.det (T : E →ₗ[ℝ] E)| ≠ 0 :=
    abs_ne_zero.mpr (LinearEquiv.isUnit_det' T).ne_zero
  have hvol : volume.real (T '' K) = |LinearMap.det (T : E →ₗ[ℝ] E)| * volume.real K := by
    rw [measureReal_def, show T '' K = (T : E →ₗ[ℝ] E) '' K from rfl,
      Measure.addHaar_image_linearMap volume (T : E →ₗ[ℝ] E) K,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]
  rw [centroid_def, centroid_def, hvol, setIntegral_image_linearEquiv, T.map_smul, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ hd_ne, one_mul]

/-- Scalar homogeneity of `Convex.centroid`:
$\mathrm{centroid}(r \cdot K) = r \cdot \mathrm{centroid}(K)$ for all $r \in \mathbb{R}$ and
$K \subseteq E$. -/
theorem centroid_smul (r : ℝ) (K : Set E) : centroid (r • K) = r • centroid K := by
  by_cases hr : r = 0
  · subst hr; rw [zero_smul]
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · rw [zero_smul_set hKne, ← Set.singleton_zero, centroid_def,
        setIntegral_congr_fun (measurableSet_singleton (0 : E)) fun x hx ↦ hx]
      simp
  · let T : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E r hr
    have himg : T '' K = r • K := by ext x; simp [T, mem_smul_set]
    rw [← himg, centroid_image_linearEquiv]; rfl

/-- Negation equivariance of `Convex.centroid`: $\mathrm{centroid}(-K) = -\mathrm{centroid}(K)$. -/
@[simp] theorem centroid_neg (K : Set E) : centroid (-K) = -centroid K := by
  simpa [← image_neg_eq_neg] using
    centroid_image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) K

/-- If a set $K \subseteq E$ is origin-symmetric ($-K = K$), then $\mathrm{centroid}(K) = 0$. -/
theorem centroid_eq_zero_of_neg_eq {K : Set E} (hK : -K = K) : centroid K = 0 := by
  have h : -centroid K = centroid K := by rw [← centroid_neg, hK]
  have h2 : (2 : ℝ) • centroid K = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h.symm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Equivariance of `Convex.centroid` under invertible affine equivalences $e : E \simeq_a E$
when $0 < \mathrm{vol}(K) < \infty$ and $x \mapsto x$ is integrable on $K$. -/
theorem centroid_image_affineEquiv (e : E ≃ᵃ[ℝ] E) {K : Set E}
    (hK_pos : 0 < volume.real K) (hK_int : IntegrableOn (fun x : E ↦ x) K) :
    centroid (e '' K) = e (centroid K) := by
  -- Step 1: decompose `e` into its linear automorphism `T` followed by translation by `e 0`.
  let T : E ≃ₗ[ℝ] E := e.linear
  let TC : E ≃L[ℝ] E := T.toContinuousLinearEquiv
  have hme : MeasurableEmbedding (TC : E → E) := TC.toHomeomorph.measurableEmbedding
  have he_eq : ∀ x : E, e x = e 0 +ᵥ T x := fun x ↦ by
    simpa [T, vadd_eq_add, add_comm] using e.map_vadd 0 x
  have himg : e '' K = e 0 +ᵥ (T '' K) := by
    ext y; simp only [mem_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h, he_eq x, vadd_eq_add, neg_add_cancel_left]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [he_eq x, vadd_eq_add, h, add_neg_cancel_left]⟩⟩
  -- Step 2: transfer positive finite volume and integrability to `T '' K`.
  have hd_pos : 0 < |LinearMap.det (T : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' T).ne_zero
  have hTK_pos : 0 < volume.real (T '' K) := by
    rw [measureReal_def, show T '' K = (T : E →ₗ[ℝ] E) '' K from rfl,
      Measure.addHaar_image_linearMap volume (T : E →ₗ[ℝ] E) K,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hd_pos.le, ← measureReal_def]
    exact mul_pos hd_pos hK_pos
  have hTK_int : IntegrableOn (fun x : E ↦ x) (T '' K) := by
    have hvol_eq : (volume : Measure E) =
        ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| • Measure.map (TC : E → E) volume := by
      rw [map_continuousLinearEquiv_addHaar T, smul_smul, ← ENNReal.ofReal_mul hd_pos.le,
        mul_inv_cancel₀ hd_pos.ne', ENNReal.ofReal_one, one_smul]
    have hint_map :
        IntegrableOn (fun y : E ↦ y) (TC '' K) (Measure.map (TC : E → E) volume) := by
      have hpre : (TC : E → E) ⁻¹' ((TC : E → E) '' K) = K := TC.toEquiv.preimage_image K
      rw [IntegrableOn, hme.restrict_map, hpre]
      exact (integrable_map_measure aestronglyMeasurable_id
        TC.continuous.measurable.aemeasurable).mpr (TC.toContinuousLinearMap.integrable_comp hK_int)
    rw [IntegrableOn, hvol_eq, Measure.restrict_smul]
    exact hint_map.smul_measure ENNReal.ofReal_ne_top
  -- Step 3: combine translation and linear equivariance.
  rw [himg, centroid_vadd (e 0) hTK_pos hTK_int, centroid_image_linearEquiv, he_eq (centroid K),
    vadd_eq_add]

/-- Affine equivariance of `Convex.centroid` for compact sets of positive real volume. -/
theorem centroid_image_affineEquiv_of_isCompact (e : E ≃ᵃ[ℝ] E) {K : Set E}
    (hK_cpt : IsCompact K) (hK_pos : 0 < volume.real K) : centroid (e '' K) = e (centroid K) :=
  centroid_image_affineEquiv e hK_pos (continuous_id.continuousOn.integrableOn_compact hK_cpt)

/-- Affine equivariance of `Convex.centroid` for compact sets with nonempty interior. -/
theorem centroid_image_affineEquiv_of_isCompact_interior (e : E ≃ᵃ[ℝ] E) {K : Set E}
    (hK_cpt : IsCompact K) (hK_int : (_root_.interior K).Nonempty) :
    centroid (e '' K) = e (centroid K) :=
  centroid_image_affineEquiv_of_isCompact e hK_cpt (volReal_pos hK_cpt hK_int)

/-- Affine equivariance of `Convex.centroid` for full-dimensional convex bodies. -/
theorem centroid_image_affineEquiv_of_isConvexBody (e : E ≃ᵃ[ℝ] E) {K : Set E}
    (hK : IsConvexBody K) : centroid (e '' K) = e (centroid K) :=
  centroid_image_affineEquiv_of_isCompact_interior e hK.isCompact hK.nonempty_interior

/-- Equivariance of `Convex.centroid` under nonzero homotheties $x \mapsto r(x - c) + c$
when $0 < \mathrm{vol}(K) < \infty$ and $x \mapsto x$ is integrable on $K$. -/
theorem centroid_image_homothety (c : E) {r : ℝ} (hr : r ≠ 0) {K : Set E}
    (hK_pos : 0 < volume.real K) (hK_int : IntegrableOn (fun x : E ↦ x) K) :
    centroid (AffineMap.homothety c r '' K) = AffineMap.homothety c r (centroid K) := by
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.homothetyUnitsMulHom c (Units.mk0 r hr)
  have he : (e : E → E) = AffineMap.homothety c r := by
    ext x; exact AffineEquiv.coe_homothetyUnitsMulHom_apply c (Units.mk0 r hr) ▸ rfl
  simpa [he] using centroid_image_affineEquiv e hK_pos hK_int

end AffineEquivariance

section LinearIsometryTransfer

/-- Unconditional equivariance of `Convex.centroid` under a linear isometric equivalence
$g : E \simeq_{\ell i} F$ between finite-dimensional real inner product spaces. -/
theorem centroid_image_linearIsometryEquiv_right {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (g : E ≃ₗᵢ[ℝ] F) (K : Set E) : centroid (g '' K) = g (centroid K) := by
  have hvol : volume.real (g '' K) = volume.real K := by
    have hpre : (g.symm.toMeasurableEquiv : F → E) ⁻¹' K = g '' K := by
      ext y; simp only [mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, mem_image]
      exact ⟨fun hy ↦ ⟨g.symm y, hy, g.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx⟩
    rw [measureReal_def, measureReal_def, ← hpre, g.symm.measurePreserving.measure_preimage_equiv K]
  have hint : ∫ y in g '' K, y = g (∫ x in K, x) := by
    rw [g.measurePreserving.setIntegral_image_emb g.toHomeomorph.measurableEmbedding (fun z ↦ z) K]
    exact g.toLinearIsometry.integral_comp_comm (fun x ↦ x)
  rw [centroid_def, centroid_def, hvol, hint, g.map_smul]

end LinearIsometryTransfer

/-! ### Finite union centroid decomposition and linear bounds -/

section FiniteUnionDecomposition

/-- Real Lebesgue measure of a finite union of null-measurable finite-measure sets with
measure-zero pairwise overlaps equals the sum of their real measures. -/
theorem measureReal_biUnion_eq_sum {E ι : Type*} [MeasureSpace E] (s : Finset ι) {B : ι → Set E}
    (hB_meas : ∀ i ∈ s, NullMeasurableSet (B i) volume)
    (hB_fin : ∀ i ∈ s, volume (B i) ≠ ⊤)
    (hB_disj : (s : Set ι).Pairwise (fun i j ↦ volume (B i ∩ B j) = 0)) :
    volume.real (⋃ i ∈ s, B i) = ∑ i ∈ s, volume.real (B i) :=
  measureReal_biUnion_finset₀ hB_disj hB_meas hB_fin

/-- Bochner set integral over a finite union of null-measurable sets with measure-zero pairwise
overlaps equals the sum of the set integrals over the pieces. -/
theorem setIntegral_biUnion_eq_sum {E ι F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {B : ι → Set E} {f : E → F}
    (hB_meas : ∀ i ∈ s, NullMeasurableSet (B i) volume)
    (hB_disj : (s : Set ι).Pairwise (fun i j ↦ volume (B i ∩ B j) = 0))
    (hf : ∀ i ∈ s, IntegrableOn f (B i)) :
    ∫ x in ⋃ i ∈ s, B i, f x = ∑ i ∈ s, ∫ x in B i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hB_meas hB_disj hf ⊢
    have hdisj_union : AEDisjoint volume (B a) (⋃ i ∈ t, B i) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        (hB_disj.2 i hi (ne_of_mem_of_not_mem hi hat).symm).1
    rw [setIntegral_union₀ hdisj_union (Finset.nullMeasurableSet_biUnion t hB_meas.2) hf.1
        (integrableOn_finset_iUnion.mpr hf.2),
      Finset.sum_insert hat, ih hB_meas.2 hB_disj.1 hf.2]

/-- Sets with pairwise disjoint interiors and measure-zero frontiers have measure-zero pairwise
intersections. -/
theorem pairwise_volume_inter_eq_zero_of_disjoint_interior {E ι : Type*}
    [TopologicalSpace E] [MeasureSpace E] (s : Finset ι) {B : ι → Set E}
    (h_disj : (s : Set ι).Pairwise (Disjoint on (fun i ↦ _root_.interior (B i))))
    (h_fr : ∀ i ∈ s, volume (frontier (B i)) = 0) :
    (s : Set ι).Pairwise (fun i j ↦ volume (B i ∩ B j) = 0) := fun i hi j hj hij ↦ by
  refine measure_mono_null (fun x ⟨hxi, hxj⟩ ↦ ?_) (measure_union_null (h_fr i hi) (h_fr j hj))
  by_cases hxi_int : x ∈ _root_.interior (B i)
  · exact Or.inr ⟨subset_closure hxj, fun hxj_int ↦
      (Set.disjoint_left.mp (h_disj hi hj hij)) hxi_int hxj_int⟩
  · exact Or.inl ⟨subset_closure hxi, hxi_int⟩

/-- Bochner set integral over a set difference `G \ V` for a null-measurable subset `V ⊆ G`. -/
theorem setIntegral_sdiff_eq_sub {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G V : Set E} {f : E → F}
    (hV_meas : NullMeasurableSet V volume) (hf : IntegrableOn f G) (hVG : V ⊆ G) :
    ∫ x in G \ V, f x = (∫ x in G, f x) - ∫ x in V, f x :=
  setIntegral_sdiff₀ hV_meas hf hVG

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- **Finite union centroid decomposition**: the centroid of a finite union $\bigcup_{i \in s} B_i$
of null-measurable finite-measure sets with measure-zero pairwise overlaps is the volume-weighted
average of the centroids of the pieces (evaluating to $0$ when total volume vanishes). -/
theorem centroid_biUnion_eq {ι : Type*} (s : Finset ι) {B : ι → Set E}
    (hB_meas : ∀ i ∈ s, NullMeasurableSet (B i) volume)
    (hB_fin : ∀ i ∈ s, volume (B i) ≠ ⊤)
    (hB_disj : (s : Set ι).Pairwise (fun i j ↦ volume (B i ∩ B j) = 0))
    (hB_int : ∀ i ∈ s, IntegrableOn (fun x : E ↦ x) (B i)) :
    centroid (⋃ i ∈ s, B i) =
      (∑ i ∈ s, volume.real (B i))⁻¹ • ∑ i ∈ s, volume.real (B i) • centroid (B i) := by
  have hpiece : ∀ i ∈ s, volume.real (B i) • centroid (B i) = ∫ x in B i, x := fun i hi ↦ by
    by_cases h0 : volume.real (B i) = 0
    · have hv0 : volume (B i) = 0 := (measureReal_eq_zero_iff (hB_fin i hi)).mp h0
      rw [h0, zero_smul, show volume.restrict (B i) = 0 from Measure.restrict_eq_zero.mpr hv0,
        integral_zero_measure]
    · rw [centroid_def, smul_smul, mul_inv_cancel₀ h0, one_smul]
  rw [centroid_def, measureReal_biUnion_eq_sum s hB_meas hB_fin hB_disj,
    setIntegral_biUnion_eq_sum s hB_meas hB_disj hB_int, Finset.sum_congr rfl hpiece]

/-- Convex sets with pairwise disjoint interiors have measure-zero pairwise intersections under any
additive Haar measure on a finite-dimensional real normed space. -/
theorem pairwise_volume_inter_eq_zero_of_convex_disjoint_interior {ι : Type*}
    [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (s : Finset ι) {B : ι → Set E}
    (h_disj : (s : Set ι).Pairwise (Disjoint on (fun i ↦ _root_.interior (B i))))
    (h_conv : ∀ i ∈ s, Convex ℝ (B i)) :
    (s : Set ι).Pairwise (fun i j ↦ volume (B i ∩ B j) = 0) :=
  pairwise_volume_inter_eq_zero_of_disjoint_interior s h_disj
    fun i hi ↦ (h_conv i hi).addHaar_frontier volume

/-- If a linear functional $f : E \to \mathbb{R}$ satisfies
$\int_{B_i} f(x)\,dx \le \mu\,\mathrm{vol}(B_i)$ on every piece $B_i$ of a finite union
$U = \bigcup_{i \in s} B_i$ of positive total volume and measure-zero overlaps, then
$f(\mathrm{centroid}(U)) \le \mu$. -/
theorem linearMap_centroid_biUnion_le {ι : Type*} [FiniteDimensional ℝ E]
    (s : Finset ι) {B : ι → Set E} (f : E →ₗ[ℝ] ℝ) (μ : ℝ)
    (hB_meas : ∀ i ∈ s, NullMeasurableSet (B i) volume)
    (hB_fin : ∀ i ∈ s, volume (B i) ≠ ⊤)
    (hB_disj : (s : Set ι).Pairwise (fun i j ↦ volume (B i ∩ B j) = 0))
    (hB_int : ∀ i ∈ s, IntegrableOn (fun x : E ↦ x) (B i))
    (hU_pos : 0 < volume.real (⋃ i ∈ s, B i))
    (hle : ∀ i ∈ s, ∫ x in B i, f x ≤ μ * volume.real (B i)) :
    f (centroid (⋃ i ∈ s, B i)) ≤ μ := by
  let fL : E →L[ℝ] ℝ := f.toContinuousLinearMap
  have hf_eq : f (∫ x in ⋃ i ∈ s, B i, x) = ∑ i ∈ s, ∫ x in B i, f x :=
    (fL.integral_comp_comm (integrableOn_finset_iUnion.mpr hB_int)).symm.trans
      (setIntegral_biUnion_eq_sum s hB_meas hB_disj fun i hi ↦ fL.integrable_comp (hB_int i hi))
  have hsum_le : ∑ i ∈ s, ∫ x in B i, f x ≤ μ * volume.real (⋃ i ∈ s, B i) :=
    (Finset.sum_le_sum hle).trans_eq
      (by rw [← Finset.mul_sum, measureReal_biUnion_eq_sum s hB_meas hB_fin hB_disj])
  rw [centroid_def, map_smul, smul_eq_mul, hf_eq]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hU_pos.le)).trans_eq
    (by rw [mul_left_comm, inv_mul_cancel₀ hU_pos.ne', mul_one])

/-- Dual lower bound for `Convex.linearMap_centroid_biUnion_le`. -/
theorem le_linearMap_centroid_biUnion {ι : Type*} [FiniteDimensional ℝ E]
    (s : Finset ι) {B : ι → Set E} (f : E →ₗ[ℝ] ℝ) (μ : ℝ)
    (hB_meas : ∀ i ∈ s, NullMeasurableSet (B i) volume)
    (hB_fin : ∀ i ∈ s, volume (B i) ≠ ⊤)
    (hB_disj : (s : Set ι).Pairwise (fun i j ↦ volume (B i ∩ B j) = 0))
    (hB_int : ∀ i ∈ s, IntegrableOn (fun x : E ↦ x) (B i))
    (hU_pos : 0 < volume.real (⋃ i ∈ s, B i))
    (hge : ∀ i ∈ s, μ * volume.real (B i) ≤ ∫ x in B i, f x) :
    μ ≤ f (centroid (⋃ i ∈ s, B i)) := by
  simpa using linearMap_centroid_biUnion_le s (-f) (-μ) hB_meas hB_fin hB_disj hB_int hU_pos
    fun i hi ↦ by simpa [integral_neg] using neg_le_neg (hge i hi)

/-- Removing a piece $V \subseteq G$ satisfying $\mu\,\mathrm{vol}(V) \le \int_V f(x)\,dx$ from
$G$ satisfying $\int_G f(x)\,dx \le \mu\,\mathrm{vol}(G)$ preserves
$f(\mathrm{centroid}(G \setminus V)) \le \mu$. -/
theorem centroid_sdiff_le_of_le [FiniteDimensional ℝ E] {G V : Set E}
    (f : E →ₗ[ℝ] ℝ) (μ : ℝ) (hVG : V ⊆ G)
    (hV_meas : NullMeasurableSet V volume) (hG_fin : volume G ≠ ⊤)
    (hG_int : IntegrableOn (fun x : E ↦ x) G) (hGV_pos : 0 < volume.real (G \ V))
    (hG_le : ∫ x in G, f x ≤ μ * volume.real G) (hV_ge : μ * volume.real V ≤ ∫ x in V, f x) :
    f (centroid (G \ V)) ≤ μ := by
  let fL : E →L[ℝ] ℝ := f.toContinuousLinearMap
  have hV_fin : volume V ≠ ⊤ := (lt_of_le_of_lt (measure_mono hVG) hG_fin.lt_top).ne
  have hvol_sdiff : volume.real (G \ V) = volume.real G - volume.real V := by
    rw [measureReal_def, measure_sdiff hVG hV_meas hV_fin,
      ENNReal.toReal_sub_of_le (measure_mono hVG) hG_fin, ← measureReal_def, ← measureReal_def]
  have hf_eq : f (∫ x in G \ V, x) = (∫ x in G, f x) - ∫ x in V, f x :=
    (fL.integral_comp_comm (hG_int.mono_set sdiff_subset)).symm.trans
      (setIntegral_sdiff_eq_sub hV_meas (fL.integrable_comp hG_int) hVG)
  rw [centroid_def, map_smul, smul_eq_mul, hf_eq]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hG_le hV_ge)
    (inv_nonneg.mpr hGV_pos.le)).trans_eq ?_
  rw [← mul_sub, ← hvol_sdiff, mul_left_comm, inv_mul_cancel₀ hGV_pos.ne', mul_one]

/-- Dual lower bound for `Convex.centroid_sdiff_le_of_le`. -/
theorem le_centroid_sdiff_of_ge [FiniteDimensional ℝ E] {G V : Set E}
    (f : E →ₗ[ℝ] ℝ) (μ : ℝ) (hVG : V ⊆ G)
    (hV_meas : NullMeasurableSet V volume) (hG_fin : volume G ≠ ⊤)
    (hG_int : IntegrableOn (fun x : E ↦ x) G) (hGV_pos : 0 < volume.real (G \ V))
    (hG_ge : μ * volume.real G ≤ ∫ x in G, f x) (hV_le : ∫ x in V, f x ≤ μ * volume.real V) :
    μ ≤ f (centroid (G \ V)) := by
  simpa using centroid_sdiff_le_of_le (-f) (-μ) hVG hV_meas hG_fin hG_int hGV_pos
    (by simpa [integral_neg] using neg_le_neg hG_ge)
    (by simpa [integral_neg] using neg_le_neg hV_le)

/-- Centroid version of `Convex.centroid_sdiff_le_of_le`. -/
theorem linearMap_centroid_sdiff_le [FiniteDimensional ℝ E] {G V : Set E}
    (f : E →ₗ[ℝ] ℝ) (μ : ℝ) (hVG : V ⊆ G)
    (hV_meas : NullMeasurableSet V volume) (hG_fin : volume G ≠ ⊤)
    (hG_int : IntegrableOn (fun x : E ↦ x) G) (hGV_pos : 0 < volume.real (G \ V))
    (hG_le : f (centroid G) ≤ μ) (hV_ge : volume.real V = 0 ∨ μ ≤ f (centroid V)) :
    f (centroid (G \ V)) ≤ μ := by
  have hG_pos : 0 < volume.real G := hGV_pos.trans_le (measureReal_mono sdiff_subset hG_fin)
  have hG_int_le : ∫ x in G, f x ≤ μ * volume.real G := by
    rw [integral_linearMap_eq_volumeReal_mul_centroid f hG_pos.ne' hG_int, mul_comm μ]
    exact mul_le_mul_of_nonneg_left hG_le hG_pos.le
  have hV_int_ge : μ * volume.real V ≤ ∫ x in V, f x := by
    by_cases hV0 : volume.real V = 0
    · have hv0 : volume V = 0 :=
        (measureReal_eq_zero_iff (lt_of_le_of_lt (measure_mono hVG) hG_fin.lt_top).ne).mp hV0
      rw [hV0, mul_zero, show volume.restrict V = 0 from Measure.restrict_eq_zero.mpr hv0,
        integral_zero_measure]
    · rw [integral_linearMap_eq_volumeReal_mul_centroid f hV0 (hG_int.mono_set hVG), mul_comm μ]
      exact mul_le_mul_of_nonneg_left (hV_ge.resolve_left hV0) measureReal_nonneg
  exact centroid_sdiff_le_of_le f μ hVG hV_meas hG_fin hG_int hGV_pos hG_int_le hV_int_ge

/-- Dual lower bound for `Convex.linearMap_centroid_sdiff_le`. -/
theorem le_linearMap_centroid_sdiff [FiniteDimensional ℝ E] {G V : Set E}
    (f : E →ₗ[ℝ] ℝ) (μ : ℝ) (hVG : V ⊆ G)
    (hV_meas : NullMeasurableSet V volume) (hG_fin : volume G ≠ ⊤)
    (hG_int : IntegrableOn (fun x : E ↦ x) G) (hGV_pos : 0 < volume.real (G \ V))
    (hG_ge : μ ≤ f (centroid G)) (hV_le : volume.real V = 0 ∨ f (centroid V) ≤ μ) :
    μ ≤ f (centroid (G \ V)) := by
  simpa using linearMap_centroid_sdiff_le (-f) (-μ) hVG hV_meas hG_fin hG_int hGV_pos
    (by simpa using neg_le_neg hG_ge) (hV_le.imp id fun h ↦ by simpa using neg_le_neg h)

end FiniteUnionDecomposition

/-! ### Centroids of full-dimensional simplices and planar triangles -/

section SimplexCentroids

private noncomputable def simplexMapAmbientPermWeights {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ k, x k) (fun k ↦ x k)

private lemma simplexMapAmbient_perm_apply {d : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    TauCeti.simplexMapAmbient σ x j = simplexMapAmbientPermWeights x (σ.symm j.succ) := by
  simpa [simplexMapAmbientPermWeights] using
    TauCeti.simplexMapAmbient_apply_of_injective σ.injective x (σ.apply_symm_apply j.succ)

private lemma simplexMapAmbientPermWeights_perm {d : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    simplexMapAmbientPermWeights (TauCeti.simplexMapAmbient σ x) i =
      simplexMapAmbientPermWeights x (σ.symm i) := by
  cases i using Fin.cases with
  | zero =>
    have hsum1 : ∑ i : Fin (d + 1), simplexMapAmbientPermWeights x i = 1 := by
      rw [Fin.sum_univ_succ]; simp [simplexMapAmbientPermWeights]
    have hsum := (Equiv.sum_comp σ.symm (simplexMapAmbientPermWeights x)).trans hsum1
    rw [Fin.sum_univ_succ] at hsum
    change 1 - ∑ k : Fin d, TauCeti.simplexMapAmbient σ x k =
      simplexMapAmbientPermWeights x (σ.symm 0)
    simp_rw [simplexMapAmbient_perm_apply]; linarith
  | succ k => exact simplexMapAmbient_perm_apply σ x k

private noncomputable def simplexMapAmbientPermEquiv {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  AffineEquiv.ofBijective (φ := (TauCeti.simplexMapAmbient σ).toAffineMap) (by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨TauCeti.simplexMapAmbient σ.symm y, ?_⟩⟩
    · ext j
      have h1 : ∀ k : Fin d, simplexMapAmbientPermWeights x (σ.symm k.succ) =
          simplexMapAmbientPermWeights y (σ.symm k.succ) := fun k ↦ by
        simpa [simplexMapAmbient_perm_apply] using congr_fun (congr_arg WithLp.ofLp hxy) k
      have h2 : simplexMapAmbientPermWeights x (σ.symm 0) =
          simplexMapAmbientPermWeights y (σ.symm 0) := by
        rw [← simplexMapAmbientPermWeights_perm σ x 0, ← simplexMapAmbientPermWeights_perm σ y 0]
        exact congrArg (fun z ↦ simplexMapAmbientPermWeights z 0) hxy
      simpa [simplexMapAmbientPermWeights] using (Fin.cases h2 h1 : ∀ i,
        simplexMapAmbientPermWeights x (σ.symm i) =
          simplexMapAmbientPermWeights y (σ.symm i)) (σ j.succ)
    · ext j
      change TauCeti.simplexMapAmbient σ (TauCeti.simplexMapAmbient σ.symm y) j = y j
      rw [simplexMapAmbient_perm_apply, simplexMapAmbientPermWeights_perm, Equiv.symm_symm,
        Equiv.apply_symm_apply]; rfl)

/-- Coordinatewise formula for the centroid of `TauCeti.fullSimplex d`: every coordinate equals
$(d + 1)^{-1}$. -/
theorem centroid_fullSimplex_apply (d : ℕ) (j : Fin d) :
    centroid (TauCeti.fullSimplex d) j = (d + 1 : ℝ)⁻¹ := by
  let Δ := TauCeti.fullSimplex d
  have hsym : ∀ k : Fin d, centroid Δ k = 1 - ∑ l : Fin d, centroid Δ l := fun k ↦ by
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 k.succ
    have himg : simplexMapAmbientPermEquiv σ '' Δ = Δ := by
      have heq : (simplexMapAmbientPermEquiv σ : EuclideanSpace ℝ (Fin d) → _) =
          TauCeti.simplexMapAmbient σ := rfl
      rw [heq]; exact TauCeti.image_simplexMapAmbient_perm σ
    have hfix : simplexMapAmbientPermEquiv σ (centroid Δ) = centroid Δ := by
      rw [← centroid_image_affineEquiv_of_isCompact_interior (simplexMapAmbientPermEquiv σ)
        (TauCeti.isCompact_fullSimplex d) (TauCeti.nonempty_interior_fullSimplex d), himg]
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hfix
    change TauCeti.simplexMapAmbient σ (centroid Δ) k = centroid Δ k at hcoord
    rw [simplexMapAmbient_perm_apply, Equiv.symm_swap, Equiv.swap_apply_right] at hcoord
    exact hcoord.symm
  let s : ℝ := 1 - ∑ l : Fin d, centroid Δ l
  have hsum : ∑ l : Fin d, centroid Δ l = (d : ℝ) * s := by
    calc ∑ l : Fin d, centroid Δ l = ∑ _l : Fin d, s := Finset.sum_congr rfl fun l _ ↦ hsym l
      _ = (d : ℝ) * s := by simp
  have hs : s = (d + 1 : ℝ)⁻¹ := by
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    exact eq_inv_of_mul_eq_one_right (by dsimp [s] at hsum ⊢; linarith)
  rw [hsym j, ← hs]

/-- The centroid of `TauCeti.fullSimplex d` equals $(d + 1)^{-1} \sum_{i=0}^d v^{(d)}_i$. -/
theorem centroid_fullSimplex (d : ℕ) :
    centroid (TauCeti.fullSimplex d) =
      ((d + 1 : ℝ)⁻¹) • ∑ i : Fin (d + 1), (Affine.Simplex.stdEuclideanSimplex d).points i := by
  ext j
  rw [centroid_fullSimplex_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
    Affine.Simplex.stdEuclideanSimplex_points_zero, zero_add]
  have hsum : (∑ i : Fin d, (Affine.Simplex.stdEuclideanSimplex d).points i.succ) j = 1 := by
    simp_rw [Affine.Simplex.stdEuclideanSimplex_points_succ]
    change (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)).ofLp j = 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
  change (d + 1 : ℝ)⁻¹ =
    (d + 1 : ℝ)⁻¹ * (∑ i : Fin d, (Affine.Simplex.stdEuclideanSimplex d).points i.succ) j
  rw [hsum, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Centroid of a full-dimensional simplex**: for any full-dimensional affine simplex
$s : \mathrm{Simplex}\,\mathbb{R}\,E\,(\dim_{\mathbb{R}} E)$ in a finite-dimensional real inner
product space $E$, $\mathrm{centroid}(s.\mathrm{closedSimplex}) = (\dim E + 1)^{-1} \sum_i s_i$. -/
theorem centroid_closedSimplex (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) :
    centroid s.closedSimplex = ((Module.finrank ℝ E + 1 : ℝ)⁻¹) • ∑ i, s.points i := by
  -- Step 1: factor `s.coordMap` through an orthonormal basis `b` and an affine automorphism `e`.
  let d := Module.finrank ℝ E; let b := stdOrthonormalBasis ℝ E
  let L : E →ₗ[ℝ] E := s.coordLinear.comp (b.repr : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hL_inj : Function.Injective L := s.coordLinear_injective.comp b.repr.injective
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.ofLinearEquiv
    (LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩)
    0 (s.points 0)
  have he_repr : ∀ α : EuclideanSpace ℝ (Fin d), e (b.repr.symm α) = s.coordMap α := fun α ↦ by
    simp only [e, AffineEquiv.ofLinearEquiv_apply, vsub_eq_sub, sub_zero, vadd_eq_add]
    change s.coordLinear (b.repr (b.repr.symm α)) + s.points 0 = s.coordMap α
    rw [b.repr.apply_symm_apply, Affine.Simplex.coordMap_eq_add_coordLinear, add_comm]
  let K₀ : Set E := (b.repr.symm : EuclideanSpace ℝ (Fin d) → E) '' TauCeti.fullSimplex d
  have hK₀_int : (_root_.interior K₀).Nonempty := by
    obtain ⟨α, hα⟩ := TauCeti.nonempty_interior_fullSimplex d
    refine ⟨b.repr.symm α, ?_⟩
    rw [show K₀ = b.repr.symm.toHomeomorph '' TauCeti.fullSimplex d from rfl,
      ← b.repr.symm.toHomeomorph.image_interior]
    exact ⟨α, hα, rfl⟩
  have he_img : e '' K₀ = s.closedSimplex := by
    rw [← s.image_coordMap_fullSimplex, image_image]; ext y; simp only [mem_image, he_repr]; rfl
  -- Step 2: push `centroid_fullSimplex` forward via isometric and affine equivariance.
  rw [← he_img, centroid_image_affineEquiv_of_isCompact_interior e
      ((TauCeti.isCompact_fullSimplex d).image b.repr.symm.continuous) hK₀_int,
    centroid_image_linearIsometryEquiv_right b.repr.symm (TauCeti.fullSimplex d), he_repr,
    centroid_fullSimplex d, Affine.Simplex.coordMap_eq_add_coordLinear, map_smul, map_sum,
    Fin.sum_univ_succ, Affine.Simplex.stdEuclideanSimplex_points_zero, map_zero, zero_add]
  -- Step 3: simplify the resulting affine combination of the vertices `s.points i`.
  have hpts : ∀ i : Fin d, s.coordLinear ((Affine.Simplex.stdEuclideanSimplex d).points i.succ) =
      s.points i.succ - s.points 0 := fun i ↦ by
    rw [Affine.Simplex.stdEuclideanSimplex_points_succ, Affine.Simplex.coordLinear_single, one_smul]
  simp_rw [hpts, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, smul_sub]
  rw [Fin.sum_univ_succ, smul_add]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hcoeff : (1 : ℝ) - (d : ℝ) * (d + 1 : ℝ)⁻¹ = (d + 1 : ℝ)⁻¹ := by field_simp [hd1]; ring
  rw [show s.points 0 + ((d + 1 : ℝ)⁻¹ • ∑ i : Fin d, s.points i.succ -
        (d + 1 : ℝ)⁻¹ • (d • s.points 0)) =
      (1 - (d : ℝ) * (d + 1 : ℝ)⁻¹) • s.points 0 +
        (d + 1 : ℝ)⁻¹ • ∑ i : Fin d, s.points i.succ from by
    rw [← Nat.cast_smul_eq_nsmul ℝ d (s.points 0), smul_smul, sub_smul, one_smul, mul_comm]; abel,
    hcoeff]

/-- `Mathlib`'s `Affine.Simplex.closedInterior` version of `Convex.centroid_closedSimplex`. -/
theorem centroid_closedInterior (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) :
    centroid s.closedInterior = ((Module.finrank ℝ E + 1 : ℝ)⁻¹) • ∑ i, s.points i := by
  rw [← s.closedSimplex_eq_closedInterior]; exact centroid_closedSimplex s

/-- For any full-dimensional simplex $s$, `Convex.centroid s.closedSimplex = s.centroid`. -/
theorem centroid_closedSimplex_eq_simplex_centroid (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) :
    centroid s.closedSimplex = s.centroid := by
  rw [centroid_closedSimplex, s.centroid_eq_smul_sum]

/-- **Centroid of a planar triangle**: in any 2-dimensional real inner product space $E$,
$\mathrm{centroid}(t.\mathrm{closedInterior}) = \frac{1}{3}(t_0 + t_1 + t_2)$. -/
theorem centroid_triangle (t : Affine.Triangle ℝ E) (hdim : Module.finrank ℝ E = 2) :
    centroid t.closedInterior = (3 : ℝ)⁻¹ • (t.points 0 + t.points 1 + t.points 2) := by
  let e : Fin 3 ≃ Fin (Module.finrank ℝ E + 1) := finCongr (by rw [hdim])
  let s : Affine.Simplex ℝ E (Module.finrank ℝ E) := t.reindex e
  have hcl : s.closedInterior = t.closedInterior := Affine.Simplex.closedInterior_reindex t e
  have hsum : ∑ i : Fin (Module.finrank ℝ E + 1), s.points i =
      t.points 0 + t.points 1 + t.points 2 := by
    simpa [s, Fin.sum_univ_three, add_assoc] using Equiv.sum_comp e.symm t.points
  rw [← hcl, centroid_closedInterior s, hsum, hdim]; norm_num

/-- `Affine.Simplex.closedSimplex` version of `Convex.centroid_triangle`. -/
theorem centroid_triangle_closedSimplex (t : Affine.Triangle ℝ E)
    (hdim : Module.finrank ℝ E = 2) :
    centroid t.closedSimplex = (3 : ℝ)⁻¹ • (t.points 0 + t.points 1 + t.points 2) := by
  rw [t.closedSimplex_eq_closedInterior]; exact centroid_triangle t hdim

end SimplexCentroids

/-! ### Steiner symmetrization and orthogonal centroid components -/

section SteinerSymmetralBounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isBounded_steinerLineSection {u : E} (hu : u ≠ 0) {K : Set E}
    (hK_bdd : Bornology.IsBounded K) (x : E) :
    Bornology.IsBounded (Set.steinerLineSection u K x) := by
  have hunit : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu
  let e : E := ‖u‖⁻¹ • u; let y : E := EuclideanGeometry.orthComplProj u x
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R + ‖y‖, fun t ht ↦ ?_⟩
  rw [Set.mem_steinerLineSection_iff] at ht
  have hte : ‖t • e‖ ≤ ‖y + t • e‖ + ‖y‖ := by
    calc ‖t • e‖ = ‖(y + t • e) - y‖ := by congr 1; abel
      _ ≤ ‖y + t • e‖ + ‖y‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, hunit, mul_one] at hte
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  linarith [mem_closedBall_zero_iff.mp (hR ht)]

/-- Convexity of `Set.steinerSymmetral u K` assuming only boundedness and convexity of $K$
(no compactness assumption needed). -/
theorem convex_steinerSymmetral_of_isBounded (u : E) {K : Set E}
    (hK_bdd : Bornology.IsBounded K) (hK_conv : Convex ℝ K) :
    Convex ℝ (Set.steinerSymmetral u K) := by
  by_cases hu : u = 0
  · simpa [hu] using hK_conv
  · refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb hab ↦ ?_
    set e : E := ‖u‖⁻¹ • u
    rw [Set.mem_steinerSymmetral_iff_of_ne_zero hu] at hx hy ⊢
    rcases hx with ⟨⟨s₀, hs₀⟩, hx_le⟩; rcases hy with ⟨⟨t₀, ht₀⟩, hy_le⟩
    -- Step 1: show convex combinations of fiber points land in the fiber of `a • x + b • y`.
    let Ix := Set.steinerLineSection u K x; let Iy := Set.steinerLineSection u K y
    let Iz := Set.steinerLineSection u K (a • x + b • y)
    have hIz_bdd := isBounded_steinerLineSection hu hK_bdd (a • x + b • y)
    have hcomb : ∀ s ∈ Ix, ∀ t ∈ Iy, a * s + b * t ∈ Iz := fun s hs t ht ↦ by
      rw [Set.mem_steinerLineSection_iff] at hs ht ⊢
      have hvec : EuclideanGeometry.orthComplProj u (a • x + b • y) + (a * s + b * t) • e =
          a • (EuclideanGeometry.orthComplProj u x + s • e) +
            b • (EuclideanGeometry.orthComplProj u y + t • e) := by
        simp only [map_add, map_smul]; module
      rw [hvec]; exact hK_conv hs ht ha.le hb.le hab
    refine ⟨⟨a * s₀ + b * t₀, hcomb s₀ hs₀ t₀ ht₀⟩, ?_⟩
    -- Step 2: deduce super-additivity of `sSup` and sub-additivity of `sInf` on bounded fibers.
    have hsup_t : ∀ t ∈ Iy, a * sSup Ix + b * t ≤ sSup Iz := fun t ht ↦ by
      have h1 : sSup Ix ≤ (sSup Iz - b * t) / a := csSup_le ⟨s₀, hs₀⟩ fun s hs ↦
        (le_div_iff₀ ha).mpr (by linarith [le_csSup hIz_bdd.bddAbove (hcomb s hs t ht)])
      linarith [(le_div_iff₀ ha).mp h1]
    have hsup : a * sSup Ix + b * sSup Iy ≤ sSup Iz := by
      have h1 : sSup Iy ≤ (sSup Iz - a * sSup Ix) / b := csSup_le ⟨t₀, ht₀⟩ fun t ht ↦
        (le_div_iff₀ hb).mpr (by linarith [hsup_t t ht])
      linarith [(le_div_iff₀ hb).mp h1]
    have hinf_t : ∀ t ∈ Iy, sInf Iz ≤ a * sInf Ix + b * t := fun t ht ↦ by
      have h1 : (sInf Iz - b * t) / a ≤ sInf Ix := le_csInf ⟨s₀, hs₀⟩ fun s hs ↦
        (div_le_iff₀ ha).mpr (by linarith [csInf_le hIz_bdd.bddBelow (hcomb s hs t ht)])
      linarith [(div_le_iff₀ ha).mp h1]
    have hinf : sInf Iz ≤ a * sInf Ix + b * sInf Iy := by
      have h1 : (sInf Iz - a * sInf Ix) / b ≤ sInf Iy := le_csInf ⟨t₀, ht₀⟩ fun t ht ↦
        (div_le_iff₀ hb).mpr (by linarith [hinf_t t ht])
      linarith [(div_le_iff₀ hb).mp h1]
    -- Step 3: bound the axial coordinate `|⟪e, a • x + b • y⟫_ℝ|` by half the fiber length.
    have hinner : |⟪e, a • x + b • y⟫_ℝ| ≤ a * |⟪e, x⟫_ℝ| + b * |⟪e, y⟫_ℝ| := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb])
    exact hinner.trans ((add_le_add (mul_le_mul_of_nonneg_left hx_le ha.le)
      (mul_le_mul_of_nonneg_left hy_le hb.le)).trans (by linarith))

end SteinerSymmetralBounded

section SteinerSymmetralCentroid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Vanishing of the axial centroid component after Steiner symmetrization:
$\langle \mathrm{centroid}(S_u(K)), u \rangle = 0$ for every compact convex $K \subseteq E$
and $u \in E$. -/
theorem inner_centroid_steinerSymmetral_self (u : E) {K : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) :
    ⟪centroid (Set.steinerSymmetral u K), u⟫_ℝ = 0 := by
  have hfix : EuclideanGeometry.orthReflection u (centroid (Set.steinerSymmetral u K)) =
      centroid (Set.steinerSymmetral u K) := by
    rw [← centroid_image_linearIsometryEquiv,
      Set.orthReflection_image_steinerSymmetral u hK_cpt hK_conv]
  have hneg : ⟪centroid (Set.steinerSymmetral u K), u⟫_ℝ =
      -⟪centroid (Set.steinerSymmetral u K), u⟫_ℝ := by
    conv_lhs => rw [← hfix]
    exact EuclideanGeometry.inner_orthReflection_self_left u _
  linarith

private lemma setIntegral_inner_eq_integral_lineSection {e w : E} (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) {A : Set E} (hA_meas : MeasurableSet A)
    (hA_int : IntegrableOn (fun x : E ↦ ⟪x, w⟫_ℝ) A) :
    ∫ x in A, ⟪x, w⟫_ℝ =
      ∫ y : (ℝ ∙ e)ᗮ, volume.real {t : ℝ | (y : E) + t • e ∈ A} * ⟪(y : E), w⟫_ℝ := by
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hme : MeasurableEmbedding (Φ : (ℝ ∙ e)ᗮ × ℝ → E) := Φ.toHomeomorph.measurableEmbedding
  have hinner_Φ : ∀ p : (ℝ ∙ e)ᗮ × ℝ, ⟪Φ p, w⟫_ℝ = ⟪(p.1 : E), w⟫_ℝ := fun p ↦ by
    rw [TauCeti.orthogonalLineEquiv_apply, inner_add_left, real_inner_smul_left, hew, mul_zero,
      add_zero]
  have hS_meas : MeasurableSet (Φ ⁻¹' A) := hA_meas.preimage Φ.continuous.measurable
  have hS_int : Integrable ((Φ ⁻¹' A).indicator (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ ⟪(p.1 : E), w⟫_ℝ))
      (volume.prod volume) := by
    rw [integrable_indicator_iff hS_meas]
    exact ((hmp.integrableOn_comp_preimage hme).mpr hA_int).congr_fun
      (fun p _ ↦ hinner_Φ p) hS_meas
  rw [← hmp.setIntegral_preimage_emb hme (fun x : E ↦ ⟪x, w⟫_ℝ) A]
  simp_rw [hinner_Φ]
  rw [← integral_indicator hS_meas, integral_prod _ hS_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hsect_meas : MeasurableSet {t : ℝ | (y : E) + t • e ∈ A} :=
    hA_meas.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable
  have hsect_ind : ∀ t : ℝ,
      (Φ ⁻¹' A).indicator (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ ⟪(p.1 : E), w⟫_ℝ) (y, t) =
        ({t : ℝ | (y : E) + t • e ∈ A}).indicator (fun _ : ℝ ↦ ⟪(y : E), w⟫_ℝ) t := fun t ↦ by
    by_cases ht : (y : E) + t • e ∈ A <;>
      simp [Φ, indicator, TauCeti.orthogonalLineEquiv_apply, ht]
  simp_rw [hsect_ind]; rw [integral_indicator_const _ hsect_meas, smul_eq_mul]

/-- Preservation of orthogonal linear moments under Steiner symmetrization: if
$\langle u, w \rangle = 0$ and $K$ is compact and convex, then
$\int_{S_u(K)} \langle x, w \rangle\,dx = \int_K \langle x, w \rangle\,dx$. -/
theorem setIntegral_inner_steinerSymmetral_of_inner_eq_zero (u w : E) {K : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (huw : ⟪u, w⟫_ℝ = 0) :
    ∫ x in Set.steinerSymmetral u K, ⟪x, w⟫_ℝ = ∫ x in K, ⟪x, w⟫_ℝ := by
  by_cases hu : u = 0
  · simp [hu]
  · let e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := norm_smul_inv_norm hu
    have hew : ⟪e, w⟫_ℝ = 0 := by rw [real_inner_smul_left, huw, mul_zero]
    rw [← Set.steinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u hK_cpt hK_conv]
    have hS_cpt := Set.isCompact_steinerSymmetral e hK_cpt hK_conv
    have hcont : Continuous (fun x : E ↦ ⟪x, w⟫_ℝ) := continuous_id.inner continuous_const
    rw [setIntegral_inner_eq_integral_lineSection he hew hS_cpt.isClosed.measurableSet
        (hcont.continuousOn.integrableOn_compact hS_cpt),
      setIntegral_inner_eq_integral_lineSection he hew hK_cpt.isClosed.measurableSet
        (hcont.continuousOn.integrableOn_compact hK_cpt)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.ae_lineSection_eq e he
      (Set.steinerSymmetral_ae_eq_tauCeti he hK_cpt hK_conv)] with y hy
    rw [measureReal_def, measureReal_def, measure_congr hy,
      TauCeti.volume_lineSection_steinerSymmetrization e he K y]

private lemma volumeReal_steinerSymmetral_of_isCompact_convex (u : E) {K : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) :
    volume.real (Set.steinerSymmetral u K) = volume.real K := by
  by_cases hu : u = 0
  · simp [hu]
  · let e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := norm_smul_inv_norm hu
    rw [← Set.steinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u hK_cpt hK_conv,
      measureReal_def, measureReal_def,
      measure_congr (Set.steinerSymmetral_ae_eq_tauCeti he hK_cpt hK_conv),
      TauCeti.volume_steinerSymmetrization e he hK_cpt.isClosed.measurableSet.nullMeasurableSet]

/-- **Steiner symmetrization projects the centroid orthogonally**: for any compact convex set
$K \subseteq E$ and any direction $u \in E$ (even when $\mathrm{vol}(K) = 0$ or $u = 0$),
$\mathrm{centroid}(S_u(K)) = P_{u^\perp}(\mathrm{centroid}(K))$. -/
theorem centroid_steinerSymmetral_eq_orthComplProj (u : E) {K : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) :
    centroid (Set.steinerSymmetral u K) = EuclideanGeometry.orthComplProj u (centroid K) := by
  by_cases hu : u = 0
  · simp [hu]
  · refine ext_inner_right ℝ fun w ↦ ?_
    have hw_split : w = (⟪u, w⟫_ℝ / ‖u‖ ^ 2) • u + EuclideanGeometry.orthComplProj u w := by
      rw [EuclideanGeometry.orthComplProj_apply]; abel
    let v : E := EuclideanGeometry.orthComplProj u w
    have hcomm : ∀ {A : Set E}, IsCompact A →
        ⟪centroid A, v⟫_ℝ = (volume.real A)⁻¹ * ∫ x in A, ⟪x, v⟫_ℝ := fun {A} hA_cpt ↦ by
      have hA_int : IntegrableOn (fun x : E ↦ x) A :=
        continuous_id.continuousOn.integrableOn_compact hA_cpt
      rw [centroid_def, real_inner_smul_left, real_inner_comm]
      change (volume.real A)⁻¹ * innerSL ℝ v (∫ x in A, x) = _
      rw [← (innerSL ℝ v).integral_comp_comm hA_int]
      simp_rw [innerSL_apply_apply, real_inner_comm v]
    have hv_eq : ⟪centroid (Set.steinerSymmetral u K), v⟫_ℝ =
        ⟪EuclideanGeometry.orthComplProj u (centroid K), v⟫_ℝ := by
      rw [hcomm (Set.isCompact_steinerSymmetral u hK_cpt hK_conv),
        volumeReal_steinerSymmetral_of_isCompact_convex u hK_cpt hK_conv,
        setIntegral_inner_steinerSymmetral_of_inner_eq_zero u v hK_cpt hK_conv
          (EuclideanGeometry.inner_orthComplProj_right u w),
        ← hcomm hK_cpt, EuclideanGeometry.inner_orthComplProj_eq,
        EuclideanGeometry.orthComplProj_orthComplProj]
    rw [hw_split, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_centroid_steinerSymmetral_self u hK_cpt hK_conv,
      EuclideanGeometry.inner_orthComplProj_left, hv_eq]

/-- `ConvexBody` specialization of `Convex.centroid_steinerSymmetral_eq_orthComplProj`. -/
theorem centroid_convexBody_steinerSymmetral (u : E) (K : ConvexBody E) :
    centroid (K.steinerSymmetral u : Set E) =
      EuclideanGeometry.orthComplProj u (centroid (K : Set E)) :=
  centroid_steinerSymmetral_eq_orthComplProj u K.isCompact K.convex

end SteinerSymmetralCentroid

/-! ### Concrete two-dimensional witnesses -/

section Witnesses

private noncomputable def rightTriangle3 :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Affine.Simplex.ofLinearIndependentSubZero ![!₂[0, 0], !₂[3, 0], !₂[0, 3]] (by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h0 := congr_fun (congr_arg WithLp.ofLp hg) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hg) 1
    fin_cases i <;> simp [Fin.sum_univ_two] at h0 h1 ⊢ <;> linarith)

/-- Concrete 2D witness for `Convex.centroid_triangle`: the right triangle with vertices
$(0, 0), (3, 0), (0, 3)$ in $\mathbb{R}^2$ has centroid $(1, 1)$. -/
theorem exists_triangle_centroid :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      t.points = ![!₂[0, 0], !₂[3, 0], !₂[0, 3]] ∧
      centroid t.closedInterior = !₂[(1 : ℝ), 1] := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  refine ⟨rightTriangle3, rfl, ?_⟩
  rw [centroid_triangle rightTriangle3 hdim]
  ext i; fin_cases i <;> simp [rightTriangle3]

/-- Concrete 2D witness for `Convex.centroid_steinerSymmetral_eq_orthComplProj`: Steiner
symmetrization of the right triangle with vertices $(0, 0), (3, 0), (0, 3)$ along $e_0 = (1, 0)$
moves its centroid from $(1, 1)$ to $(0, 1) = P_{e_0^\perp}(1, 1)$. -/
theorem exists_steinerSymmetral_centroid_orthComplProj :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ Convex ℝ K ∧
      centroid (Set.steinerSymmetral u K) = EuclideanGeometry.orthComplProj u (centroid K) ∧
      centroid (Set.steinerSymmetral u K) = !₂[(0 : ℝ), 1] ∧
      centroid (Set.steinerSymmetral u K) ≠ centroid K := by
  let K := rightTriangle3.closedInterior
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hK_cpt : IsCompact K := rightTriangle3.isCompact_closedInterior
  have hK_conv : Convex ℝ K := by
    rw [show K = rightTriangle3.closedSimplex from
      rightTriangle3.closedSimplex_eq_closedInterior.symm]
    exact rightTriangle3.convex_closedSimplex
  have hcentK : centroid K = !₂[(1 : ℝ), 1] := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [show K = rightTriangle3.closedInterior from rfl, centroid_triangle rightTriangle3 hdim]
    ext i; fin_cases i <;> simp [rightTriangle3]
  have hproj := centroid_steinerSymmetral_eq_orthComplProj u hK_cpt hK_conv
  have hval : centroid (Set.steinerSymmetral u K) = !₂[(0 : ℝ), 1] := by
    rw [hproj, hcentK,
      EuclideanGeometry.orthComplProj_apply_of_norm_eq_one (by simp [u, PiLp.norm_single])]
    ext i; fin_cases i <;> simp [u, PiLp.inner_apply, PiLp.single_apply]
  refine ⟨K, u, hK_cpt, hK_conv, hproj, hval, fun heq ↦ ?_⟩
  rw [hval, hcentK] at heq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0

private def rect2D (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁}

private lemma rect2D_eq_preimage (a₀ b₀ a₁ b₁ : ℝ) :
    rect2D a₀ b₀ a₁ b₁ =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁] := by
  ext x; simp only [rect2D, mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two]; rfl

private lemma volumeReal_rect2D {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    volume.real (rect2D a₀ b₀ a₁ b₁) = (b₀ - a₀) * (b₁ - a₁) := by
  rw [measureReal_def, rect2D_eq_preimage,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi (Fin.forall_fin_two.mpr
        ⟨measurableSet_Icc, measurableSet_Icc⟩)).nullMeasurableSet,
    volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h₀),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]

private lemma isCompact_rect2D (a₀ b₀ a₁ b₁ : ℝ) : IsCompact (rect2D a₀ b₀ a₁ b₁) := by
  rw [show rect2D a₀ b₀ a₁ b₁ =
    (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ) ⁻¹' Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁] from
      rect2D_eq_preimage a₀ b₀ a₁ b₁]
  exact (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).isCompact_preimage.mpr
    (isCompact_univ_pi (Fin.forall_fin_two.mpr ⟨isCompact_Icc, isCompact_Icc⟩))

private lemma convex_rect2D (a₀ b₀ a₁ b₁ : ℝ) : Convex ℝ (rect2D a₀ b₀ a₁ b₁) :=
  fun _ hx _ hy _ _ hc hd hcd ↦
    ⟨convex_Icc a₀ b₀ hx.1 hy.1 hc hd hcd, convex_Icc a₁ b₁ hx.2 hy.2 hc hd hcd⟩

private lemma centroid_rect2D {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    centroid (rect2D a₀ b₀ a₁ b₁) = !₂[(a₀ + b₀) / 2, (a₁ + b₁) / 2] := by
  let c : EuclideanSpace ℝ (Fin 2) := !₂[(a₀ + b₀) / 2, (a₁ + b₁) / 2]
  let r₀ := (b₀ - a₀) / 2; let r₁ := (b₁ - a₁) / 2; let sym := rect2D (-r₀) r₀ (-r₁) r₁
  have hvadd : c +ᵥ sym = rect2D a₀ b₀ a₁ b₁ := by
    ext x; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, rect2D, sym, mem_ofPred_eq,
      PiLp.add_apply, PiLp.neg_apply]
    change (-((a₀ + b₀) / 2) + x 0 ∈ Icc (-r₀) r₀ ∧ -((a₁ + b₁) / 2) + x 1 ∈ Icc (-r₁) r₁) ↔
      (x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁)
    simp only [r₀, r₁]; constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hneg : -sym = sym := by
    ext x; simp only [mem_neg, sym, rect2D, mem_ofPred_eq]
    change (-x 0 ∈ Icc (-r₀) r₀ ∧ -x 1 ∈ Icc (-r₁) r₁) ↔
      (x 0 ∈ Icc (-r₀) r₀ ∧ x 1 ∈ Icc (-r₁) r₁)
    constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hvol : 0 < volume.real sym := by
    rw [volumeReal_rect2D (by dsimp [r₀]; linarith) (by dsimp [r₁]; linarith)]
    exact mul_pos (by dsimp [r₀]; linarith) (by dsimp [r₁]; linarith)
  rw [← hvadd, centroid_vadd_of_isCompact c (isCompact_rect2D (-r₀) r₀ (-r₁) r₁) hvol,
    centroid_eq_zero_of_neg_eq hneg, add_zero]

private lemma mem_interior_rect2D_fst {a₀ b₀ a₁ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ _root_.interior (rect2D a₀ b₀ a₁ b₁)) : x 0 ∈ Ioo a₀ b₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hstep : ∀ s : ℝ, |s| < ε → x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      Metric.ball x ε := fun s hs ↦ by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
      norm_one, mul_one]; exact hs
  have h1 := (interior_subset (hball (hstep (-(ε / 2))
    (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)))).1.1
  have h2 := (interior_subset (hball (hstep (ε / 2)
    (by rw [abs_of_pos (half_pos hε)]; linarith)))).1.2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
    mul_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Concrete 2D witness for `Convex.centroid_biUnion_eq` and
`Convex.pairwise_volume_inter_eq_zero_of_convex_disjoint_interior`: the union of the two
boundary-touching rectangles $[0, 1] \times [0, 1]$ (volume $1$, centroid $(1/2, 1/2)$) and
$[1, 3] \times [0, 1]$ (volume $2$, centroid $(2, 1/2)$) has non-disjoint carriers, measure-zero
intersection, and weighted centroid $(3/2, 1/2)$. -/
theorem exists_biUnion_centroid_witness :
    ∃ (B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, Convex ℝ (B i) ∧ IsCompact (B i)) ∧ ¬ Disjoint (B 0) (B 1) ∧
      volume (B 0 ∩ B 1) = 0 ∧ volume.real (B 0) = 1 ∧ volume.real (B 1) = 2 ∧
      centroid (B 0) = !₂[(1 / 2 : ℝ), 1 / 2] ∧ centroid (B 1) = !₂[(2 : ℝ), 1 / 2] ∧
      centroid (B 0 ∪ B 1) = !₂[(3 / 2 : ℝ), 1 / 2] := by
  let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![rect2D 0 1 0 1, rect2D 1 3 0 1]
  have hconv : ∀ i, Convex ℝ (B i) ∧ IsCompact (B i) := fun i ↦ by
    fin_cases i <;> exact ⟨convex_rect2D _ _ _ _, isCompact_rect2D _ _ _ _⟩
  have hnot_disj : ¬ Disjoint (B 0) (B 1) := by
    rw [Set.not_disjoint_iff]; refine ⟨!₂[1, 0], ?_, ?_⟩ <;> simp [B, rect2D]
  have hdisj_int : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      (Disjoint on (fun i ↦ _root_.interior (B i))) := fun i _ j _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact absurd (mem_interior_rect2D_fst hxi).2 (not_lt.mpr (mem_interior_rect2D_fst hxj).1.le)
    · exact absurd (mem_interior_rect2D_fst hxj).2 (not_lt.mpr (mem_interior_rect2D_fst hxi).1.le)
    · exact hij rfl
  have hpair_null := pairwise_volume_inter_eq_zero_of_convex_disjoint_interior Finset.univ
    hdisj_int fun i _ ↦ (hconv i).1
  have hvol0 : volume.real (B 0) = 1 := by
    simpa [B] using volumeReal_rect2D (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1) (by norm_num)
      (by norm_num)
  have hvol1 : volume.real (B 1) = 2 := by
    simpa [B] using (volumeReal_rect2D (a₀ := 1) (b₀ := 3) (a₁ := 0) (b₁ := 1) (by norm_num)
      (by norm_num)).trans (by norm_num)
  have hcent0 : centroid (B 0) = !₂[(1 / 2 : ℝ), 1 / 2] := by
    simpa [B] using centroid_rect2D (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1) (by norm_num)
      (by norm_num)
  have hcent1 : centroid (B 1) = !₂[(2 : ℝ), 1 / 2] := by
    simpa [B] using (centroid_rect2D (a₀ := 1) (b₀ := 3) (a₁ := 0) (b₁ := 1) (by norm_num)
      (by norm_num)).trans (by ext i; fin_cases i <;> norm_num)
  have hcent_union : centroid (B 0 ∪ B 1) = !₂[(3 / 2 : ℝ), 1 / 2] := by
    rw [show B 0 ∪ B 1 = ⋃ i ∈ (Finset.univ : Finset (Fin 2)), B i from by
      ext x; simp [Fin.exists_fin_two], centroid_biUnion_eq Finset.univ
      (fun i _ ↦ (hconv i).1.nullMeasurableSet volume)
      (fun i _ ↦ (hconv i).2.measure_lt_top.ne) hpair_null
      (fun i _ ↦ continuous_id.continuousOn.integrableOn_compact (hconv i).2),
      Fin.sum_univ_two, Fin.sum_univ_two, hvol0, hvol1, hcent0, hcent1]
    ext i; fin_cases i <;> norm_num
  exact ⟨B, hconv, hnot_disj, hpair_null (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide),
    hvol0, hvol1, hcent0, hcent1, hcent_union⟩

end Witnesses

end Convex
