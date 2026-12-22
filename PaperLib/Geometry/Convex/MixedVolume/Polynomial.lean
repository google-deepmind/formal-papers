module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.MixedVolume.Basic
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Minkowski's Polynomial Theorem and Multilinearity of Mixed Volumes

Complete proof of Minkowski's polynomial theorem (`Convex.volumeReal_sum_smul_eq_sum_mixedVolume`),
the two-body binomial expansion
(`Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair`), diagonal normalization
(`Convex.mixedVolume_const`, `Convex.mixedVolumePair_zero`, `Convex.mixedVolumePair_self`),
multilinearity (`Convex.mixedVolume_update_smul`, `Convex.mixedVolume_update_add`), and
nonnegativity (`Convex.mixedVolume_nonneg`), together with the facet-body infrastructure used for
polytope facet recursion in `PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial`.

## Main declarations

- `Convex.orthogonalHyperplaneEquiv`, `Convex.facetBody`,
  `Convex.volumeReal_facetShadow_eq_facetBody`, `Convex.facetBody_add`, `Convex.facetBody_smul`,
  `Convex.facetBody_singleton`, `Convex.facetBody_finset_sum`, `Convex.isPolytope_facetBody`
- `Convex.volumeReal_sum_smul_eq_sum_mixedVolume`,
  `Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair`
- `Convex.mixedVolume_const`, `Convex.mixedVolumePair_zero`, `Convex.mixedVolumePair_self`,
  `Convex.mixedVolume_update_smul`, `Convex.mixedVolume_update_add`, `Convex.mixedVolume_nonneg`
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Convex-body sum, polytope, and facet-body helpers -/

/-- Coercion of a finite Minkowski sum of convex bodies to sets. -/
theorem coe_finset_sum_convexBody {ι E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] (I : Finset ι) (K : ι → ConvexBody E) :
    ((∑ i ∈ I, K i : ConvexBody E) : Set E) = ∑ i ∈ I, (K i : Set E) := by
  classical
  induction I using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ConvexBody.coe_add, ih]

/-- Finite additivity of `ConvexBody.supportFun` over Minkowski sums. -/
theorem supportFun_finset_sum_convexBody {ι E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E]
    (s : Finset ι) (K : ι → ConvexBody E) (φ : StrongDual ℝ E) :
    (∑ i ∈ s, K i).supportFun φ = ∑ i ∈ s, (K i).supportFun φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ConvexBody.supportFun_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ConvexBody.supportFun_add, ih]

/-- Finite Minkowski sums of polytopes are polytopes. -/
theorem isPolytope_finset_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (P : ι → Set E) (hP : ∀ i ∈ s, IsPolytope (P i)) :
    IsPolytope (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isPolytope_singleton (0 : E)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hP a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

/-- Scalar multiples of a polytope are polytopes. -/
theorem isPolytope_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : IsPolytope P) (c : ℝ) : IsPolytope (c • P) :=
  (show ((c • LinearMap.id : E →ₗ[ℝ] E) '' P) = c • P by ext; simp [Set.mem_smul_set]) ▸
    hP.image_linearMap (c • LinearMap.id : E →ₗ[ℝ] E)

/-- Adding a singleton convex body translates the underlying carrier set. -/
theorem coe_singleton_add_convexBody {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (v : E) (K : ConvexBody E) :
    ((ConvexBody.singleton v + K : ConvexBody E) : Set E) = v +ᵥ (K : Set E) := by
  rw [ConvexBody.coe_add, ConvexBody.coe_singleton]
  ext y; simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, rfl, z, hz, h⟩ ↦ ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ ↦ ⟨v, rfl, z, hz, h⟩⟩

/-- Inner support function of a translated convex body `ConvexBody.singleton v + K`. -/
theorem innerSupportFun_singleton_add_convexBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E) (K : ConvexBody E) (u : E) :
    (ConvexBody.singleton v + K).innerSupportFun u = ⟪v, u⟫ + K.innerSupportFun u := by
  simp only [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add]
  rw [ConvexBody.supportFun_def, ConvexBody.coe_singleton, Set.image_singleton, csSup_singleton,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- If `0 ∈ interior K` and `0 ∈ L`, then `0 ∈ interior (K + L)`. -/
theorem zero_mem_interior_add_convexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ (L : Set E)) :
    (0 : E) ∈ interior ((K + L : ConvexBody E) : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  exact mem_interior.mpr ⟨Metric.ball 0 r, fun x hx ↦
    by rw [ConvexBody.coe_add]; exact ⟨x, hball hx, 0, hL, add_zero x⟩,
    Metric.isOpen_ball, Metric.mem_ball_self hr⟩

/-- Positive dilation preserves `0 ∈ interior K`. -/
theorem zero_mem_interior_smul_convexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c) :
    (0 : E) ∈ interior ((c • K : ConvexBody E) : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  refine mem_interior.mpr ⟨Metric.ball 0 (c * r), fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos hc hr)⟩
  rw [ConvexBody.coe_smul]
  refine ⟨c⁻¹ • x, hball ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact (mul_lt_mul_of_pos_left hx (inv_pos.mpr hc)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])

/-- Nonempty finite Minkowski sums of convex bodies containing `0` in their interiors contain `0`
in their interior. -/
theorem zero_mem_interior_finset_sum_convexBody {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} (hs : s.Nonempty) (K : ι → ConvexBody E)
    (h0 : ∀ i ∈ s, (0 : E) ∈ interior (K i : Set E)) :
    (0 : E) ∈ interior ((∑ i ∈ s, K i : ConvexBody E) : Set E) := by
  classical
  have hmem : ∀ t : Finset ι, (∀ i ∈ t, (0 : E) ∈ (K i : Set E)) →
      (0 : E) ∈ ((∑ i ∈ t, K i : ConvexBody E) : Set E) := fun t ht ↦ by
    rw [coe_finset_sum_convexBody]
    induction t using Finset.induction_on with
    | empty => exact Set.mem_singleton 0
    | insert a u ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨0, ht a (Finset.mem_insert_self a u), 0,
        ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi), add_zero 0⟩
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.add_sum_erase s K ha]
  exact zero_mem_interior_add_convexBody (h0 a ha)
    (hmem _ fun i hi ↦ interior_subset (h0 i (Finset.mem_of_mem_erase hi)))

/-- Shrinking a convex body by `(k + 1)⁻¹` converges to `{0}` in the Hausdorff metric. -/
theorem tendsto_inv_smul_zero_convexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ConvexBody E) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) • B) atTop (𝓝 (0 : ConvexBody E)) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : (0 : ℝ) • B = (0 : ConvexBody E) := by
    ext x; simp [ConvexBody.coe_smul, zero_smul_set B.nonempty]
  rw [← h0]; exact hinv.smul (tendsto_const_nhds (x := B))

/-- Finite sums of convergent sequences in a `ContinuousAdd` monoid converge to the sum. -/
theorem tendsto_finset_sum_seq {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) (f : ι → ℕ → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : β)))
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence from a `1 / (k + 1)` distance bound. -/
theorem tendsto_of_dist_le_inv_nat {E : Type*} [PseudoMetricSpace E]
    (A : ℕ → E) (B : E) (hd : ∀ k : ℕ, dist (A k) B ≤ ((k : ℝ) + 1)⁻¹) :
    Tendsto A atTop (𝓝 B) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ (hd k).trans_lt ?_⟩
  rw [one_div] at hN
  exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN

/-- Inner polytope approximation preserving membership of `0`. -/
theorem exists_polytope_zero_mem_approx {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ (K : Set (EuclideanSpace ℝ (Fin n))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexBody (EuclideanSpace ℝ (Fin n)), IsPolytope (P : Set (EuclideanSpace ℝ (Fin n))) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ (P : Set (EuclideanSpace ℝ (Fin n))) ∧ dist P K ≤ ε := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨P₀, ⟨S, hS⟩, hP₀K, hd⟩ := exists_polytope_subset_dist_le K hε
  let S' : Finset E := insert 0 S
  let P : ConvexBody E := ⟨convexHull ℝ (S' : Set E), convex_convexHull ℝ _,
    S'.finite_toSet.isCompact_convexHull ℝ,
    (Finset.coe_nonempty.mpr (Finset.insert_nonempty 0 S)).convexHull⟩
  have hPK : (P : Set E) ⊆ (K : Set E) := convexHull_min (fun x hx ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS
    · exact h0K
    · exact hP₀K (hS ▸ subset_convexHull ℝ (S : Set E) hxS)) K.convex
  have hP₀P : (P₀ : Set E) ⊆ (P : Set E) := hS ▸ convexHull_mono (by simp [S'])
  refine ⟨P, ⟨S', rfl⟩, subset_convexHull ℝ (S' : Set E) (by simp [S']),
    Metric.hausdorffDist_le_of_mem_dist hε.le (fun x hxP ↦ ⟨x, hPK hxP, by simp [hε.le]⟩)
      fun y hyK ↦ ?_⟩
  have hle : infDist y (P : Set E) ≤ ε :=
    (infDist_le_infDist_of_subset hP₀P P₀.nonempty).trans <|
    (infDist_le_hausdorffDist_of_mem hyK (hausdorffEDist_ne_top_of_nonempty_of_bounded
      K.nonempty P₀.nonempty K.isCompact.isBounded P₀.isCompact.isBounded)).trans
      (by rw [Metric.hausdorffDist_comm]; exact hd)
  obtain ⟨x, hxP, hxy⟩ := P.isCompact.exists_infDist_eq_dist P.nonempty y
  exact ⟨x, hxP, hxy ▸ hle⟩

/-- The facet shadow of a polytope in any unit direction is a polytope in `(ℝ ∙ u)ᗮ`. -/
theorem isPolytope_facetShadow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ConvexBody E) (hP : IsPolytope (P : Set E))
    {u : E} (hu : ‖u‖ = 1) : IsPolytope (facetShadow u (P : Set E)) := by
  classical
  obtain ⟨S, hS⟩ := hP
  let Smax : Finset E := S.filter fun x ↦ ⟪x, u⟫ = P.innerSupportFun u
  let proj : E →ₗ[ℝ] (ℝ ∙ u)ᗮ :=
    { toFun := fun x ↦ ⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x) }
  have hS_sub : ∀ z ∈ S, z ∈ P := fun z hz ↦
    SetLike.mem_coe.mp (hS ▸ subset_convexHull ℝ (S : Set E) hz)
  refine ⟨Smax.image proj, le_antisymm ?_ ?_⟩
  · refine convexHull_min (fun y hy ↦ ?_) (facetShadow_convexBody_convex P hu)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
    rw [mem_facetShadow_convexBody_iff hu]
    have hsub := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal] at hsub
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
    have hx' : ((proj x : (ℝ ∙ u)ᗮ) : E) + t • u = x := by
      change (ℝ ∙ u)ᗮ.starProjection x + t • u = x; rw [ht]; abel
    have ht_eq : t = ⟪x, u⟫ := by
      have hy0 : ⟪((proj x : (ℝ ∙ u)ᗮ) : E), u⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (proj x).property
      rw [← hx', inner_add_left, hy0, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    rw [← hxu, ← ht_eq, hx']; exact hS_sub x hxS
  · intro y hy
    rw [mem_facetShadow_convexBody_iff hu] at hy
    have hmem : (y : E) + P.innerSupportFun u • u ∈ convexHull ℝ (S : Set E) := hS.symm ▸ hy
    rw [Finset.convexHull_eq] at hmem
    obtain ⟨w, hw0, hw1, hweq⟩ := hmem
    have hzero : ∀ x ∈ S, ⟪x, u⟫ < P.innerSupportFun u → w x = 0 := fun x hx hlt ↦ by
      by_contra hne
      have hsum_lt : ∑ z ∈ S, w z * ⟪z, u⟫ < ∑ z ∈ S, w z * P.innerSupportFun u :=
        Finset.sum_lt_sum (fun z hz ↦ mul_le_mul_of_nonneg_left
          (P.inner_le_innerSupportFun u (hS_sub z hz)) (hw0 z hz))
          ⟨x, hx, mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne (hw0 x hx) (Ne.symm hne))⟩
      have hcm := congrArg (fun a ↦ ⟪a, u⟫) hweq
      rw [Finset.centerMass_eq_of_sum_1 _ id hw1, sum_inner] at hcm
      simp only [id_eq, real_inner_smul_left] at hcm
      have hy0 : ⟪(y : E), u⟫ = 0 := by
        rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
      rw [inner_add_left, hy0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one] at hcm
      rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt; linarith
    have hproj_y : proj ((y : E) + P.innerSupportFun u • u) = y := Subtype.ext <| by
      change (ℝ ∙ u)ᗮ.starProjection ((y : E) + P.innerSupportFun u • u) = (y : E)
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property,
        Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    have hnot : ∀ x ∈ S, x ∉ Smax → w x = 0 := fun x hx hxnot ↦ hzero x hx <| lt_of_le_of_ne
      (P.inner_le_innerSupportFun u (hS_sub x hx)) (fun h ↦ hxnot (Finset.mem_filter.mpr ⟨hx, h⟩))
    have hy_comb : y = ∑ x ∈ Smax, w x • proj x := by
      have h1 := congrArg proj hweq
      rw [hproj_y, Finset.centerMass_eq_of_sum_1 _ id hw1, map_sum] at h1
      simp only [id_eq, map_smul] at h1; rw [← h1]
      exact (Finset.sum_subset (Finset.filter_subset _ S) fun x hx hn ↦ by
        rw [hnot x hx hn, zero_smul]).symm
    have hw1_Smax : ∑ x ∈ Smax, w x = 1 :=
      (Finset.sum_subset (Finset.filter_subset _ S) hnot).trans hw1
    rw [hy_comb]
    exact (convex_convexHull ℝ _).sum_mem (fun x hx ↦ hw0 x (Finset.mem_filter.mp hx).1) hw1_Smax
      fun x hx ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem proj hx))

/-- Linear isometry identifying the orthogonal hyperplane `(ℝ ∙ u)ᗮ` of a unit vector
`u ∈ EuclideanSpace ℝ (Fin (n + 1))` with `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def orthogonalHyperplaneEquiv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) :
    (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hrank : finrank ℝ (ℝ ∙ u)ᗮ = n := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton (fun h ↦ by simp [h] at hu)] at h1
    omega
  exact ((stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr hrank)).repr

/-- The facet shadow of a convex body `K` transported to `EuclideanSpace ℝ (Fin n)` via
`Convex.orthogonalHyperplaneEquiv`. -/
noncomputable def facetBody {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ‖u‖ = 1) (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := orthogonalHyperplaneEquiv hu '' facetShadow u (K : Set _)
  convex' := (facetShadow_convexBody_convex K hu).linear_image
    (orthogonalHyperplaneEquiv hu).toLinearEquiv.toLinearMap
  isCompact' := (facetShadow_convexBody_isCompact K hu).image
    (orthogonalHyperplaneEquiv hu).continuous
  nonempty' := (facetShadow_convexBody_nonempty K hu).image _

/-- Unfolding lemma for the carrier of `Convex.facetBody`. -/
theorem coe_facetBody {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    ((facetBody hu K : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      orthogonalHyperplaneEquiv hu '' facetShadow u (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rfl

/-- `volume.real` of `facetShadow u K` equals `volume.real` of `facetBody hu K`. -/
theorem volumeReal_facetShadow_eq_facetBody {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    volume.real (facetShadow u (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      volume.real ((facetBody hu K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  let e := orthogonalHyperplaneEquiv hu
  change volume.real (facetShadow u (K : Set _)) =
    volume.real ((e : (ℝ ∙ u)ᗮ → EuclideanSpace ℝ (Fin n)) '' facetShadow u (K : Set _))
  have hpre : (e : (ℝ ∙ u)ᗮ → EuclideanSpace ℝ (Fin n)) '' facetShadow u (K : Set _) =
      e.symm.toHomeomorph.toMeasurableEquiv ⁻¹' facetShadow u (K : Set _) :=
    e.toEquiv.image_eq_preimage_symm _
  rw [Measure.real, Measure.real, hpre, e.symm.measurePreserving.measure_preimage_equiv]

/-- Additivity of `Convex.facetBody` under Minkowski addition. -/
theorem facetBody_add {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    facetBody hu (K + L) = facetBody hu K + facetBody hu L := by
  let e := orthogonalHyperplaneEquiv hu
  ext y
  change y ∈ e '' facetShadow u ((K + L : ConvexBody _) : Set _) ↔
    y ∈ e '' facetShadow u (K : Set _) + e '' facetShadow u (L : Set _)
  rw [facetShadow_convexBody_add K L hu]; simp only [Set.mem_image, Set.mem_add]
  exact ⟨fun ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, hy⟩ ↦
      ⟨e y₁, ⟨y₁, hy₁, rfl⟩, e y₂, ⟨y₂, hy₂, rfl⟩, (map_add e y₁ y₂).symm.trans hy⟩,
    fun ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, hy⟩ ↦
      ⟨y₁ + y₂, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, (map_add e y₁ y₂).trans hy⟩⟩

/-- Positive homogeneity of `Convex.facetBody`. -/
theorem facetBody_smul {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    facetBody hu (c • K) = c • facetBody hu K := by
  let e := orthogonalHyperplaneEquiv hu
  ext y
  change y ∈ e '' facetShadow u ((c • K : ConvexBody _) : Set _) ↔
    y ∈ c • (e '' facetShadow u (K : Set _))
  rw [facetShadow_convexBody_smul hc K hu]; simp only [Set.mem_image, Set.mem_smul_set]
  exact ⟨fun ⟨_, ⟨y₀, hy₀, rfl⟩, hy⟩ ↦ ⟨e y₀, ⟨y₀, hy₀, rfl⟩, (map_smul e c y₀).symm.trans hy⟩,
    fun ⟨_, ⟨y₀, hy₀, rfl⟩, hy⟩ ↦ ⟨c • y₀, ⟨y₀, hy₀, rfl⟩, (map_smul e c y₀).trans hy⟩⟩

/-- `Convex.facetBody` of a singleton convex body is the singleton of its orthogonal projection. -/
theorem facetBody_singleton {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    facetBody hu (ConvexBody.singleton v) = ConvexBody.singleton
      (orthogonalHyperplaneEquiv hu
        ⟨(ℝ ∙ u)ᗮ.starProjection v, Submodule.starProjection_apply_mem _ v⟩) := by
  let e := orthogonalHyperplaneEquiv hu
  let pv : (ℝ ∙ u)ᗮ := ⟨(ℝ ∙ u)ᗮ.starProjection v, Submodule.starProjection_apply_mem _ v⟩
  have hsub := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal v
  rw [Submodule.orthogonal_orthogonal] at hsub
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
  have hv_eq : (pv : EuclideanSpace ℝ (Fin (n + 1))) + t • u = v := by
    change (ℝ ∙ u)ᗮ.starProjection v + t • u = v; rw [ht]; abel
  have ht_eq : t = ⟪v, u⟫ := by
    have h0 : ⟪(pv : EuclideanSpace ℝ (Fin (n + 1))), u⟫ = 0 := by
      rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp pv.property
    rw [← hv_eq, inner_add_left, h0, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hsf : (ConvexBody.singleton v).innerSupportFun u = ⟪v, u⟫ := by
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_def,
      ConvexBody.coe_singleton, Set.image_singleton, csSup_singleton,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hsh : facetShadow u ((ConvexBody.singleton v : ConvexBody _) : Set _) = {pv} := by
    ext y; rw [mem_facetShadow_convexBody_iff hu, hsf, ConvexBody.coe_singleton,
      Set.mem_singleton_iff, Set.mem_singleton_iff, ← ht_eq, ← hv_eq, add_right_cancel_iff,
      Subtype.ext_iff]
  ext y
  change y ∈ e '' facetShadow u ((ConvexBody.singleton v : ConvexBody _) : Set _) ↔
    y ∈ ({e pv} : Set (EuclideanSpace ℝ (Fin n)))
  rw [hsh, Set.image_singleton]

/-- Finite additivity of `Convex.facetBody` over Minkowski sums. -/
theorem facetBody_finset_sum {ι : Type*} {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) (s : Finset ι)
    (K : ι → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    facetBody hu (∑ i ∈ s, K i) = ∑ i ∈ s, facetBody hu (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) = ConvexBody.singleton 0 := by
      ext; rfl
    have hz : (⟨(ℝ ∙ u)ᗮ.starProjection 0, Submodule.starProjection_apply_mem _ 0⟩ : (ℝ ∙ u)ᗮ) =
        0 := Subtype.ext (map_zero _)
    have hpt : orthogonalHyperplaneEquiv hu
        ⟨(ℝ ∙ u)ᗮ.starProjection 0, Submodule.starProjection_apply_mem _ 0⟩ = 0 := by
      rw [hz, map_zero]
    rw [h0, facetBody_singleton, hpt]; ext; rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, facetBody_add hu, ih]

/-- `Convex.facetBody` of a polytope is a polytope in `EuclideanSpace ℝ (Fin n)`. -/
theorem isPolytope_facetBody {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (P : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hP : IsPolytope (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsPolytope ((facetBody hu P : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) :=
  (isPolytope_facetShadow P hP hu).image_linearMap
    (orthogonalHyperplaneEquiv hu).toLinearEquiv.toLinearMap

/-- Existence of a polytope in `EuclideanSpace ℝ (Fin n)` containing `0` in its interior
(the unit cube `[-1, 1]^n`). -/
theorem exists_polytope_zero_mem_interior {n : ℕ} :
    ∃ B : ConvexBody (EuclideanSpace ℝ (Fin n)),
      IsPolytope (B : Set (EuclideanSpace ℝ (Fin n))) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (B : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let vert : (Fin n → Bool) → E := fun f ↦
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if f i then (1 : ℝ) else -1
  let S : Finset E := Finset.univ.image vert
  have hS_ne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun _ ↦ true)⟩
  let B : ConvexBody E := ⟨convexHull ℝ (S : Set E), convex_convexHull ℝ _,
    S.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr hS_ne).convexHull⟩
  refine ⟨B, ⟨S, rfl⟩, mem_interior.mpr ⟨Metric.ball 0 1, fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩⟩
  have hcoord : ∀ i : Fin n, |x i| ≤ 1 := fun i ↦ by
    have h1 := PiLp.norm_apply_le x i; rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx))
  let w : (Fin n → Bool) → ℝ := fun f ↦
    ∏ i : Fin n, (if f i then (1 + x i) / 2 else (1 - x i) / 2)
  have hw0 : ∀ f, 0 ≤ w f := fun f ↦ Finset.prod_nonneg fun i _ ↦ by
    have := abs_le.mp (hcoord i); cases f i <;> simp <;> linarith
  have hw1 : ∑ f : Fin n → Bool, w f = 1 := by
    rw [(Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦
      if b then (1 + x i) / 2 else (1 - x i) / 2)).symm]
    exact Finset.prod_eq_one fun i _ ↦ by simp; ring
  have hcomb : ∑ f : Fin n → Bool, w f • vert f = x := by
    ext j
    have hproj : (∑ f : Fin n → Bool, w f • vert f) j =
        ∑ f : Fin n → Bool, w f * (vert f) j := by
      have hsum : ∀ s : Finset (Fin n → Bool),
          (∑ f ∈ s, w f • vert f) j = ∑ f ∈ s, w f * (vert f) j := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, ih]
      exact hsum Finset.univ
    rw [hproj, Finset.sum_congr rfl fun f _ ↦ show w f * (vert f) j =
        ∏ i : Fin n, ((if f i then (1 + x i) / 2 else (1 - x i) / 2) *
          if i = j then (if f i then (1 : ℝ) else -1) else 1) by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j]; simp [w, vert],
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦
        (if b then (1 + x i) / 2 else (1 - x i) / 2) *
          if i = j then (if b then (1 : ℝ) else -1) else 1)).symm, Finset.prod_eq_single j]
    · simp; ring
    · intro i _ hij; simp [hij]; ring
    · intro hj; exact absurd (Finset.mem_univ j) hj
  change x ∈ convexHull ℝ (S : Set E)
  rw [← hcomb]
  exact (convex_convexHull ℝ _).sum_mem (fun f _ ↦ hw0 f) hw1 fun f _ ↦
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem vert (Finset.mem_univ f)))

/-- Two continuous functions on `Fin m → ℝ` that agree on the strictly positive orthant agree on
the nonnegative orthant. -/
theorem real_eq_of_eq_on_pos {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ lam : Fin m → ℝ, (∀ j, 0 < lam j) → f lam = g lam)
    (lam : Fin m → ℝ) (hlam : ∀ j, 0 ≤ lam j) : f lam = g lam := by
  let seq : ℕ → Fin m → ℝ := fun k j ↦ lam j + ((k : ℝ) + 1)⁻¹
  have htend : Tendsto seq atTop (𝓝 lam) := tendsto_pi_nhds.mpr fun j ↦ by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add hinv
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp htend)
    ((hg.continuousAt.tendsto.comp htend).congr fun k ↦
      (heq (seq k) fun j ↦ add_pos_of_nonneg_of_pos (hlam j) (by positivity)).symm)

/-- Continuity of `μ ↦ ∑ j, max (μ j) 0 • P j` on `Fin m → ℝ`. -/
theorem continuous_sum_max_smul_convexBody {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Fin m → ConvexBody E) :
    Continuous (fun μ : Fin m → ℝ ↦ ∑ j : Fin m, (max (μ j) 0) • P j) := by
  classical
  have h : ∀ s : Finset (Fin m),
      Continuous (fun μ : Fin m → ℝ ↦ ∑ j ∈ s, (max (μ j) 0) • P j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_apply a).max continuous_const).smul continuous_const).add ih
  exact h Finset.univ

/-! ### Induction on dimension for Minkowski's polynomial theorem on polytopes -/

private lemma mixedVolume_eq_of_polynomial {n m : ℕ}
    (P : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (c : (Fin n → Fin m) → ℝ)
    (hc_symm : ∀ f (e : Equiv.Perm (Fin n)), c (f ∘ e) = c f)
    (hc_vol : ∀ (lam : Fin m → ℝ), (∀ j, 0 ≤ lam j) →
      volume.real ((∑ j, lam j • P j : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) =
      ∑ f : Fin n → Fin m, (∏ a : Fin n, lam (f a)) * c f)
    (f : Fin n → Fin m) :
    mixedVolume (fun a ↦ (P (f a) : Set (EuclideanSpace ℝ (Fin n)))) = c f := by
  classical
  have hF : ∀ I : Finset (Fin n),
      volume.real (∑ a ∈ I, (P (f a) : Set (EuclideanSpace ℝ (Fin n)))) =
      ∑ g : Fin n → Fin n, (∏ a : Fin n, if g a ∈ I then (1 : ℝ) else 0) * c (f ∘ g) := by
    intro I
    let μ : Fin m → ℝ := fun j ↦ ∑ a ∈ I, if f a = j then (1 : ℝ) else 0
    have hμ : ∀ j, 0 ≤ μ j := fun j ↦ Finset.sum_nonneg fun a _ ↦ by split_ifs <;> norm_num
    have hsum_eq : (∑ j : Fin m, μ j • P j : ConvexBody (EuclideanSpace ℝ (Fin n))) =
        ∑ a ∈ I, P (f a) := by
      rw [ConvexBody.eq_iff_supportFun_eq]; ext φ
      rw [supportFun_finset_sum_convexBody, supportFun_finset_sum_convexBody]
      simp_rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (hμ _), μ, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by simp
    rw [← coe_finset_sum_convexBody, ← hsum_eq, hc_vol μ hμ]
    have hexp : ∀ h : Fin n → Fin m, (∏ a : Fin n, μ (h a)) =
        ∑ g : Fin n → Fin n, if h = f ∘ g then
          ∏ a : Fin n, if g a ∈ I then (1 : ℝ) else 0 else 0 := fun h ↦ by
      have hμ' : ∀ j, μ j = ∑ b : Fin n, if b ∈ I ∧ f b = j then (1 : ℝ) else 0 := fun j ↦ by
        simp only [μ, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
        exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext b; simp [and_comm]))
      simp_rw [hμ', Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hfg : h = f ∘ g
      · subst hfg; simp only [ite_true]; exact Finset.prod_congr rfl fun a _ ↦ by simp
      · simp only [hfg, ite_false]
        obtain ⟨a, ha⟩ : ∃ a, f (g a) ≠ h a := by
          by_contra hall; push Not at hall; exact hfg (funext fun a ↦ (hall a).symm)
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
    simp_rw [hexp, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_eq_single (f ∘ g)]
    · simp
    · intro h _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [mixedVolume_def]
  exact polarization_extract_symmetric (α := Fin m) c hc_symm
    (fun I ↦ volume.real (∑ a ∈ I, (P (f a) : Set (EuclideanSpace ℝ (Fin n))))) f hF

private lemma polytope_polynomial_and_nonneg (n : ℕ) :
    ∀ (m : ℕ) (P : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))),
      (∀ j, IsPolytope (P j : Set (EuclideanSpace ℝ (Fin n)))) →
      (∀ (lam : Fin m → ℝ), (∀ j, 0 ≤ lam j) →
        volume.real ((∑ j, lam j • P j : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
        ∑ f : Fin n → Fin m, (∏ a : Fin n, lam (f a)) *
          mixedVolume (fun a ↦ (P (f a) : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ f : Fin n → Fin m,
        0 ≤ mixedVolume (fun a ↦ (P (f a) : Set (EuclideanSpace ℝ (Fin n))))) := by
  induction n with
  | zero =>
    intro m P _
    refine ⟨fun lam _ ↦ ?_, fun _ ↦ by rw [mixedVolume_fin_zero]; exact zero_le_one⟩
    have hEq : ((∑ j : Fin m, lam j • P j : ConvexBody (EuclideanSpace ℝ (Fin 0))) :
        Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by
      obtain ⟨x, hx⟩ := (∑ j : Fin m, lam j • P j : ConvexBody _).nonempty
      exact Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 0)).measure_preimage_equiv (Set.univ : Set (Fin 0 → ℝ))
    have hpi : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1; simp
    have hvol : volume.real ((∑ j : Fin m, lam j • P j : ConvexBody (EuclideanSpace ℝ (Fin 0))) :
        Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [hEq, Measure.real]; simpa [hpi] using congrArg ENNReal.toReal h1
    rw [hvol]; simp [mixedVolume_fin_zero]
  | succ n ih =>
    let E := EuclideanSpace ℝ (Fin (n + 1))
    have step_int : ∀ (m : ℕ) (P : Fin m → ConvexBody E),
        (∀ j, IsPolytope (P j : Set E)) → (∀ j, (0 : E) ∈ interior (P j : Set E)) →
        (∀ (lam : Fin m → ℝ), (∀ j, 0 ≤ lam j) →
          volume.real ((∑ j, lam j • P j : ConvexBody E) : Set E) =
          ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) *
            mixedVolume (fun a ↦ (P (f a) : Set E))) ∧
        (∀ f : Fin (n + 1) → Fin m, 0 ≤ mixedVolume (fun a ↦ (P (f a) : Set E))) := by
      intro m P hP h0P
      by_cases hm : m = 0
      · subst hm
        refine ⟨fun lam _ ↦ ?_, fun f ↦ Fin.elim0 (f 0)⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        change volume.real ({0} : Set E) = 0; simp [Measure.real]
      · have h0sum : (0 : E) ∈ interior ((∑ j : Fin m, P j : ConvexBody E) : Set E) :=
          zero_mem_interior_finset_sum_convexBody ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ P
            (fun j _ ↦ h0P j)
        have hsum_poly : IsPolytope ((∑ j : Fin m, P j : ConvexBody E) : Set E) := by
          rw [coe_finset_sum_convexBody]
          exact isPolytope_finset_sum Finset.univ (fun j ↦ (P j : Set E)) (fun j _ ↦ hP j)
        obtain ⟨U, hU_unit, hU_rep⟩ := exists_unit_finset_hrep_of_polytope _ hsum_poly ⟨0, h0sum⟩
        let raw : (Fin (n + 1) → Fin m) → ℝ := fun f ↦
          ((n + 1 : ℝ))⁻¹ * ∑ u : U, (P (f 0)).innerSupportFun u.val *
            mixedVolume (fun a : Fin n ↦ ((facetBody (hU_unit u.val u.property) (P (f a.succ)) :
              ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
        have hraw_nn : ∀ f, 0 ≤ raw f := fun f ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ mul_nonneg
            (le_trans (by simp) ((P (f 0)).inner_le_innerSupportFun u.val (interior_subset
                (h0P _))))
            ((ih m (fun j ↦ facetBody (hU_unit u.val u.property) (P j))
              (fun j ↦ isPolytope_facetBody _ _ (hP j))).2 (fun a ↦ f a.succ)))
        have hraw_pos : ∀ (lam : Fin m → ℝ), (∀ j, 0 < lam j) →
            volume.real ((∑ j, lam j • P j : ConvexBody E) : Set E) =
            ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) * raw f := fun lam hlam ↦ by
          have h0lam : (0 : E) ∈ interior ((∑ j : Fin m, lam j • P j : ConvexBody E) : Set E) :=
            zero_mem_interior_finset_sum_convexBody ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
              (fun j ↦ lam j • P j) (fun j _ ↦ zero_mem_interior_smul_convexBody (h0P j) (hlam j))
          have hrep_lam := hrep_sum_smul_of_hrep_sum P h0sum U hU_unit hU_rep (fun j ↦ (hlam j).le)
          rw [volumeReal_eq_sum_innerSupportFun_mul_facetShadow _ h0lam U hU_unit hrep_lam,
            ← Finset.sum_coe_sort U]
          have hterm : ∀ u : U,
              (∑ j : Fin m, lam j • P j).innerSupportFun u.val *
                volume.real (facetShadow u.val
                    ((∑ j : Fin m, lam j • P j : ConvexBody E) : Set E)) =
              ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) *
                ((P (f 0)).innerSupportFun u.val *
                  mixedVolume (fun a : Fin n ↦ ((facetBody (hU_unit u.val u.property) (P
                      (f a.succ)) :
                    ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) := by
            intro u
            rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, supportFun_finset_sum_convexBody,
              volumeReal_facetShadow_eq_facetBody (hU_unit u.val u.property),
              facetBody_finset_sum (hU_unit u.val u.property),
              show (∑ j : Fin m, facetBody (hU_unit u.val u.property) (lam j • P j)) =
                ∑ j : Fin m, lam j • facetBody (hU_unit u.val u.property) (P j) from
                Finset.sum_congr rfl fun j _ ↦ facetBody_smul _ (hlam j).le (P j),
              (ih m (fun j ↦ facetBody (hU_unit u.val u.property) (P j))
                (fun j ↦ isPolytope_facetBody _ _ (hP j))).1 lam (fun j ↦ (hlam j).le)]
            simp_rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (hlam _).le,
              ← ConvexBody.innerSupportFun_eq_supportFun_toDual, Finset.sum_mul, Finset.mul_sum]
            let e : (Fin m × (Fin n → Fin m)) ≃ (Fin (n + 1) → Fin m) :=
              { toFun := fun p ↦ Fin.cons p.1 p.2
                invFun := fun f ↦ (f 0, fun a ↦ f a.succ)
                left_inv := fun ⟨j, g⟩ ↦ by ext <;> simp
                right_inv := fun f ↦ by ext a; refine Fin.cases ?_ ?_ a <;> simp }
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv e _ _ fun ⟨j, g⟩ ↦ by
              simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]; ring
          simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ by rw [← Finset.mul_sum]; dsimp only [raw]; ring
        let c : (Fin (n + 1) → Fin m) → ℝ := fun f ↦
          (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ e : Equiv.Perm (Fin (n + 1)), raw (f ∘ e)
        have hc_symm : ∀ f (e : Equiv.Perm (Fin (n + 1))), c (f ∘ e) = c f := fun f e ↦ by
          dsimp only [c]; congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun σ ↦ by simp [Function.comp_assoc]
        have hraw_ge : ∀ (lam : Fin m → ℝ), (∀ j, 0 ≤ lam j) →
            volume.real ((∑ j, lam j • P j : ConvexBody E) : Set E) =
            ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) * raw f := fun lam hlam ↦ by
          have hcontL : Continuous (fun μ : Fin m → ℝ ↦
              volume.real ((∑ j : Fin m, (max (μ j) 0) • P j : ConvexBody E) : Set E)) :=
            continuous_volumeReal_convexBody.comp (continuous_sum_max_smul_convexBody P)
          have hcontR : Continuous (fun μ : Fin m → ℝ ↦
              ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), μ (f a)) * raw f) := by fun_prop
          have heq := real_eq_of_eq_on_pos hcontL hcontR (fun μ hμ ↦ by
            rw [show (∑ j : Fin m, (max (μ j) 0) • P j : ConvexBody E) = ∑ j, μ j • P j from
              Finset.sum_congr rfl fun j _ ↦ by rw [max_eq_left (hμ j).le]]
            exact hraw_pos μ hμ) lam hlam
          rwa [show (∑ j : Fin m, (max (lam j) 0) • P j : ConvexBody E) = ∑ j, lam j • P j from
            Finset.sum_congr rfl fun j _ ↦ by rw [max_eq_left (hlam j)]] at heq
        have hc_vol : ∀ (lam : Fin m → ℝ), (∀ j, 0 ≤ lam j) →
            volume.real ((∑ j, lam j • P j : ConvexBody E) : Set E) =
            ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) * c f := fun lam hlam ↦ by
          rw [hraw_ge lam hlam]
          have hperm : ∀ e : Equiv.Perm (Fin (n + 1)),
              ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) * raw (f ∘ e) =
              ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) * raw f := fun e ↦
            Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin m))) _ _ fun f ↦ by
              congr 1; exact (Fintype.prod_equiv e _ _ fun a ↦ by simp).symm
          have hfac : ((Nat.factorial (n + 1) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have havg : ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) * raw f =
              (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ e : Equiv.Perm (Fin (n + 1)),
                ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) * raw (f ∘ e) := by
            simp_rw [hperm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
              Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hfac]
          rw [havg, Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ ↦ by simp only [c, ← Finset.mul_sum]; ring
        exact ⟨fun lam hlam ↦ (hc_vol lam hlam).trans (Finset.sum_congr rfl fun f _ ↦ by
            rw [mixedVolume_eq_of_polynomial P c hc_symm hc_vol f]),
          fun f ↦ by
            rw [mixedVolume_eq_of_polynomial P c hc_symm hc_vol f]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hraw_nn _)⟩
    intro m P hP
    obtain ⟨B, hB_poly, hB_int⟩ := exists_polytope_zero_mem_interior (n := n + 1)
    choose x₀ hx₀ using fun j : Fin m ↦ (P j).nonempty
    let P' : Fin m → ConvexBody E := fun j ↦ ConvexBody.singleton (-x₀ j) + P j
    let Pε : ℕ → Fin m → ConvexBody E := fun k j ↦ P' j + (((k : ℝ) + 1)⁻¹) • B
    have hPε_poly : ∀ k j, IsPolytope (Pε k j : Set E) := fun k j ↦ by
      rw [ConvexBody.coe_add, ConvexBody.coe_add, ConvexBody.coe_singleton, ConvexBody.coe_smul]
      exact ((isPolytope_singleton (-x₀ j)).add (hP j)).add (isPolytope_smul hB_poly _)
    have hPε_int : ∀ k j, (0 : E) ∈ interior (Pε k j : Set E) := fun k j ↦ by
      rw [show Pε k j = (((k : ℝ) + 1)⁻¹) • B + P' j from add_comm _ _]
      exact zero_mem_interior_add_convexBody (zero_mem_interior_smul_convexBody hB_int
        (by positivity))
        (by rw [coe_singleton_add_convexBody]; exact ⟨x₀ j, hx₀ j, neg_add_cancel _⟩)
    have hPε_tend : ∀ j, Tendsto (fun k ↦ Pε k j) atTop (𝓝 (P' j)) := fun j ↦ by
      simpa using tendsto_const_nhds.add (tendsto_inv_smul_zero_convexBody B)
    have hmv_P' : ∀ f : Fin (n + 1) → Fin m,
        mixedVolume (fun a ↦ (P' (f a) : Set E)) = mixedVolume (fun a ↦ (P (f a) : Set E)) :=
      fun f ↦ by
        rw [show (fun a ↦ (P' (f a) : Set E)) = fun a ↦ (-x₀ (f a)) +ᵥ (P (f a) : Set E) from
          funext fun a ↦ coe_singleton_add_convexBody _ _]
        exact mixedVolume_vadd _ _
    have hmv_tend : ∀ f : Fin (n + 1) → Fin m,
        Tendsto (fun k ↦ mixedVolume (fun a ↦ (Pε k (f a) : Set E))) atTop
          (𝓝 (mixedVolume (fun a ↦ (P (f a) : Set E)))) := fun f ↦
      hmv_P' f ▸ continuous_mixedVolume.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun a ↦ hPε_tend (f a))
    refine ⟨fun lam hlam ↦ ?_, fun f ↦ ge_of_tendsto (hmv_tend f) (Eventually.of_forall fun k ↦
      (step_int m (Pε k) (hPε_poly k) (hPε_int k)).2 f)⟩
    have hvol_P' : volume.real ((∑ j, lam j • P j : ConvexBody E) : Set E) =
        volume.real ((∑ j, lam j • P' j : ConvexBody E) : Set E) := by
      have hcb : (∑ j : Fin m, lam j • P' j : ConvexBody E) =
          ConvexBody.singleton (∑ j : Fin m, lam j • (-x₀ j)) + ∑ j : Fin m, lam j • P j := by
        rw [ConvexBody.eq_iff_supportFun_eq]; ext φ
        rw [ConvexBody.supportFun_add, supportFun_finset_sum_convexBody,
          supportFun_finset_sum_convexBody]
        have hsing : ∀ z : E, (ConvexBody.singleton z).supportFun φ = φ z := fun z ↦ by
          rw [ConvexBody.supportFun_def, ConvexBody.coe_singleton, Set.image_singleton,
            csSup_singleton]
        rw [hsing, map_sum]
        simp_rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (hlam _), P',
          ConvexBody.supportFun_add, hsing, mul_add, Finset.sum_add_distrib, map_smul, smul_eq_mul]
      rw [hcb, coe_singleton_add_convexBody, Measure.real, Measure.real, measure_vadd]
    rw [hvol_P']
    have hL : Tendsto (fun k ↦ volume.real ((∑ j, lam j • Pε k j : ConvexBody E) : Set E)) atTop
        (𝓝 (volume.real ((∑ j, lam j • P' j : ConvexBody E) : Set E))) :=
      continuous_volumeReal_convexBody.continuousAt.tendsto.comp
        (tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦ tendsto_const_nhds.smul (hPε_tend j))
    have hR : Tendsto (fun k ↦ ∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) *
          mixedVolume (fun a ↦ (Pε k (f a) : Set E))) atTop
        (𝓝 (∑ f : Fin (n + 1) → Fin m, (∏ a : Fin (n + 1), lam (f a)) *
          mixedVolume (fun a ↦ (P (f a) : Set E)))) :=
      tendsto_finset_sum_seq Finset.univ _ _ fun f _ ↦ tendsto_const_nhds.mul (hmv_tend f)
    exact tendsto_nhds_unique hL (hR.congr fun k ↦
      ((step_int m (Pε k) (hPε_poly k) (hPε_int k)).1 lam hlam).symm)

/-! ### Minkowski's polynomial theorem, binomial expansion, multilinearity, and nonnegativity -/

/-- **Minkowski's polynomial theorem**: for convex bodies
`K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))` and nonnegative coefficients
`lam : Fin m → ℝ`, the volume of `∑ j, lam j • K j` is a homogeneous polynomial of degree `n`
whose coefficients are the Minkowski mixed volumes. -/
theorem volumeReal_sum_smul_eq_sum_mixedVolume {n m : ℕ}
    (K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {lam : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    volume.real ((∑ j : Fin m, lam j • K j : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      ∑ f : Fin n → Fin m, (∏ a : Fin n, lam (f a)) *
        mixedVolume (fun a ↦ (K (f a) : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hex : ∀ k : ℕ, ∀ j : Fin m, ∃ P : ConvexBody E,
      IsPolytope (P : Set E) ∧ dist P (K j) ≤ ((k : ℝ) + 1)⁻¹ := fun k j ↦ by
    obtain ⟨P, hP, _, hd⟩ := exists_polytope_subset_dist_le (K j)
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
    exact ⟨P, hP, hd⟩
  choose P hP_poly hP_dist using hex
  have hP_tend : ∀ j : Fin m, Tendsto (fun k ↦ P k j) atTop (𝓝 (K j)) := fun j ↦
    tendsto_of_dist_le_inv_nat (fun k ↦ P k j) (K j) (fun k ↦ hP_dist k j)
  have hL : Tendsto (fun k ↦ volume.real ((∑ j, lam j • P k j : ConvexBody E) : Set E)) atTop
      (𝓝 (volume.real ((∑ j, lam j • K j : ConvexBody E) : Set E))) :=
    continuous_volumeReal_convexBody.continuousAt.tendsto.comp
      (tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦ tendsto_const_nhds.smul (hP_tend j))
  have hR : Tendsto (fun k ↦ ∑ f : Fin n → Fin m, (∏ a : Fin n, lam (f a)) *
        mixedVolume (fun a ↦ (P k (f a) : Set E))) atTop
      (𝓝 (∑ f : Fin n → Fin m, (∏ a : Fin n, lam (f a)) *
        mixedVolume (fun a ↦ (K (f a) : Set E)))) :=
    tendsto_finset_sum_seq Finset.univ _ _ fun f _ ↦ tendsto_const_nhds.mul
      (continuous_mixedVolume.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun a ↦ hP_tend (f a)))
  exact tendsto_nhds_unique hL (hR.congr fun k ↦
    ((polytope_polynomial_and_nonneg n m (P k) (hP_poly k)).1 lam hlam).symm)

/-- **Two-body Minkowski binomial expansion**: for convex bodies `K, L` in
`EuclideanSpace ℝ (Fin n)` and `a, b ≥ 0`, `volume.real (a • K + b • L)` equals
`∑ k ∈ range (n + 1), (n.choose k) * a^k * b^(n - k) * V(K[k], L[n - k])`. -/
theorem volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real ((a • K + b • L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * a ^ k * b ^ (n - k) *
          mixedVolumePair k (K : Set (EuclideanSpace ℝ (Fin n)))
            (L : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let pair : Fin 2 → ConvexBody E := ![K, L]
  have hsum2 : (∑ j : Fin 2, (![a, b] j) • pair j : ConvexBody E) = a • K + b • L := by
    rw [Fin.sum_univ_two]; simp [pair]
  rw [← hsum2, volumeReal_sum_smul_eq_sum_mixedVolume pair
    (fun j ↦ by fin_cases j <;> [exact ha; exact hb])]
  have hprod : ∀ f : Fin n → Fin 2,
      (∏ i : Fin n, (![a, b] : Fin 2 → ℝ) (f i)) =
      a ^ (Finset.univ.filter fun i ↦ f i = 0).card *
        b ^ (n - (Finset.univ.filter fun i ↦ f i = 0).card) := fun f ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ f i = 0)]
    congr 1
    · calc _ = ∏ _i ∈ Finset.univ.filter (fun i ↦ f i = 0), a :=
            Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; rfl
        _ = _ := Finset.prod_const _
    · have hcard : (Finset.univ.filter fun i : Fin n ↦ ¬ f i = 0).card =
          n - (Finset.univ.filter fun i ↦ f i = 0).card := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i ↦ f i = 0)
        rw [Finset.card_univ, Fintype.card_fin] at h; omega
      calc _ = ∏ _i ∈ Finset.univ.filter (fun i ↦ ¬ f i = 0), b :=
            Finset.prod_congr rfl fun i hi ↦ by
              have hne : f i ≠ 0 := (Finset.mem_filter.mp hi).2
              generalize h : f i = x at hne ⊢; fin_cases x <;> [contradiction; rfl]
        _ = _ := by rw [Finset.prod_const, hcard]
  have hmv : ∀ f : Fin n → Fin 2,
      mixedVolume (fun i ↦ (pair (f i) : Set E)) =
      mixedVolumePair (Finset.univ.filter fun i ↦ f i = 0).card (K : Set E) (L : Set E) := by
    intro f
    let S := Finset.univ.filter fun i : Fin n ↦ f i = 0
    let T := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < S.card
    have hcardT : T.card = S.card := by
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      rw [← Finset.card_range S.card]
      exact Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    let e1 : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ S} := Fintype.equivOfCardEq (by simp [hcardT])
    have hc2 : (Finset.univ.filter (· ∉ T)).card = (Finset.univ.filter (· ∉ S)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := (· ∈ T))
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := (· ∈ S))
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at h1 h2; omega
    let e2 : {i : Fin n // i ∉ T} ≃ {i : Fin n // i ∉ S} :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hc2)
    let e : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ if hi : i ∈ T then (e1 ⟨i, hi⟩).val else (e2 ⟨i, hi⟩).val
        invFun := fun j ↦ if hj : j ∈ S then (e1.symm ⟨j, hj⟩).val else (e2.symm ⟨j, hj⟩).val
        left_inv := fun i ↦ by
          by_cases hi : i ∈ T
          · simp only [hi, dite_true, (e1 ⟨i, hi⟩).property]
            exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, hi⟩)
          · simp only [hi, dite_false, (e2 ⟨i, hi⟩).property]
            exact congrArg Subtype.val (e2.symm_apply_apply ⟨i, hi⟩)
        right_inv := fun j ↦ by
          by_cases hj : j ∈ S
          · simp only [hj, dite_true, (e1.symm ⟨j, hj⟩).property]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨j, hj⟩)
          · simp only [hj, dite_false, (e2.symm ⟨j, hj⟩).property]
            exact congrArg Subtype.val (e2.apply_symm_apply ⟨j, hj⟩) }
    rw [mixedVolumePair_def, ← mixedVolume_comp_equiv _ e]
    congr 1; funext i; dsimp only [Function.comp_apply]
    by_cases hi : (i : ℕ) < S.card
    · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have heS : e i ∈ S := by
          simp only [e, Equiv.coe_fn_mk, hiT, dite_true]; exact (e1 ⟨i, hiT⟩).property
      have hite : (if (i : ℕ) < S.card then (K : Set E) else (L : Set E)) = (K : Set E) := by
        simp [hi]
      rw [(Finset.mem_filter.mp heS).2]; exact hite.symm
    · have hiT : i ∉ T := by simp [T, hi]
      have heS : e i ∉ S := by
        simp only [e, Equiv.coe_fn_mk, hiT, dite_false]; exact (e2 ⟨i, hiT⟩).property
      have hne0 : f (e i) ≠ 0 := by simpa [S] using heS
      have hf1 : f (e i) = 1 := by
        generalize h : f (e i) = x at hne0 ⊢; fin_cases x <;> [contradiction; rfl]
      have hite : (if (i : ℕ) < S.card then (K : Set E) else (L : Set E)) = (L : Set E) := by
        simp [hi]
      rw [hf1]; exact hite.symm
  simp_rw [hprod, hmv]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun f : Fin n → Fin 2 ↦ (Finset.univ.filter fun i ↦ f i = 0).card)
    (fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2],
    Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun f : Fin n → Fin 2 ↦
      (Finset.univ.filter fun i ↦ f i = 0).card = k).card = n.choose k := by
    have hbij : (Finset.univ.filter fun f : Fin n → Fin 2 ↦
        (Finset.univ.filter fun i ↦ f i = 0).card = k).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card :=
      Finset.card_bij (fun f _ ↦ Finset.univ.filter fun i ↦ f i = 0)
        (fun f hf ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩)
        (fun f₁ _ f₂ _ h ↦ funext fun i ↦ by
          have hi : f₁ i = 0 ↔ f₂ i = 0 := by simpa using Finset.ext_iff.mp h i
          generalize h1 : f₁ i = x at hi ⊢; generalize h2 : f₂ i = y at hi ⊢
          fin_cases x <;> fin_cases y <;> simp_all)
        (fun S hS ↦ ⟨fun i ↦ if i ∈ S then 0 else 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [show (Finset.univ.filter fun i : Fin n ↦
            (if i ∈ S then (0 : Fin 2) else 1) = 0) = S by ext i; simp,
            (Finset.mem_powersetCard.mp hS).2]⟩, by ext i; simp⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]; ring

/-- Diagonal normalization: `V(K, ..., K) = volume.real K` for every convex body `K`. -/
@[simp]
theorem mixedVolume_const {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun _ : Fin n ↦ (K : Set (EuclideanSpace ℝ (Fin n)))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa using (volumeReal_sum_smul_eq_sum_mixedVolume (fun _ : Fin 1 ↦ K) (lam := fun _ ↦ 1)
    (fun _ ↦ zero_le_one)).symm

/-- Binary mixed volume with `k = 0`: `V(K[0], L[n]) = volume.real L`. -/
@[simp]
theorem mixedVolumePair_zero {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolumePair 0 (K : Set (EuclideanSpace ℝ (Fin n)))
      (L : Set (EuclideanSpace ℝ (Fin n))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [mixedVolumePair_def]; simp

/-- Binary mixed volume of identical bodies: `V(K[k], K[n - k]) = volume.real K`. -/
@[simp]
theorem mixedVolumePair_self {n : ℕ} (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolumePair k (K : Set (EuclideanSpace ℝ (Fin n)))
      (K : Set (EuclideanSpace ℝ (Fin n))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [mixedVolumePair_def]; simp

/-- Positive homogeneity of `Convex.mixedVolume` in a single slot. -/
theorem mixedVolume_update_smul {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    {c : ℝ} (hc : 0 ≤ c) :
    mixedVolume (Function.update (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin n)))) i
      ((c • K i : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) =
      c * mixedVolume (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K' : Fin n → ConvexBody E := Function.update K i (c • K i)
  have hF : ∀ I : Finset (Fin n),
      volume.real (∑ j ∈ I, (K' j : Set E)) =
      ∑ f : Fin n → Fin n, (∏ a : Fin n, if f a ∈ I then (1 : ℝ) else 0) *
        ((∏ a : Fin n, if f a = i then c else 1) * mixedVolume (fun a ↦ (K (f a) : Set E))) := by
    intro I
    let lam : Fin n → ℝ := fun j ↦ (if j ∈ I then 1 else 0) * (if j = i then c else 1)
    have hlam : ∀ j, 0 ≤ lam j := fun j ↦ mul_nonneg (by split_ifs <;> norm_num)
      (by split_ifs <;> [exact hc; exact zero_le_one])
    have hsum : (∑ j : Fin n, lam j • K j : ConvexBody E) = ∑ j ∈ I, K' j := by
      rw [ConvexBody.eq_iff_supportFun_eq]; ext φ
      rw [supportFun_finset_sum_convexBody, supportFun_finset_sum_convexBody]
      simp_rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (hlam _), lam]
      rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hj]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [K', hj, ConvexBody.supportFun_smul_eq_mul_of_nonneg hc]
      · simp [K', hj, hji]
    rw [← coe_finset_sum_convexBody, ← hsum, volumeReal_sum_smul_eq_sum_mixedVolume K hlam]
    exact Finset.sum_congr rfl fun f _ ↦ by simp only [lam, Finset.prod_mul_distrib, mul_assoc]
  have hpol := polarization_extract_symmetric (α := Fin n)
    (fun A ↦ (∏ a : Fin n, if A a = i then c else 1) * mixedVolume (fun a ↦ (K (A a) : Set E)))
    (fun A e ↦ by
      congr 1
      · exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
      · exact mixedVolume_comp_equiv (fun a ↦ (K (A a) : Set E)) e)
    (fun I ↦ volume.real (∑ j ∈ I, (K' j : Set E))) id hF
  have hLHS : mixedVolume (Function.update (fun j ↦ (K j : Set E)) i
        ((c • K i : ConvexBody E) : Set E)) =
      (Nat.factorial n : ℝ)⁻¹ * ∑ I : Finset (Fin n),
        (-1 : ℝ) ^ (n - I.card) * volume.real (∑ j ∈ I, (K' j : Set E)) := by
    rw [mixedVolume_def]; congr 1
    refine Finset.sum_congr rfl fun I _ ↦ by
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [K', hji]
  rw [hLHS, hpol]; simp [Finset.prod_ite_eq']

/-- Additivity of `Convex.mixedVolume` in a single slot. -/
theorem mixedVolume_update_add {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin n)))) i
      ((A + B : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) =
      mixedVolume (Function.update (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin n)))) i
        (A : Set (EuclideanSpace ℝ (Fin n)))) +
      mixedVolume (Function.update (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin n)))) i
        (B : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K' : Fin n → ConvexBody E := Function.update K i (A + B)
  let P : Fin (n + 1) → ConvexBody E := Fin.cons B (Function.update K i A)
  let Φ : (Fin n → Fin n) → ℝ := fun g ↦
    ∑ S : Finset (Fin n) with ∀ a ∈ S, g a = i,
      mixedVolume (fun a : Fin n ↦
        if a ∈ S then (B : Set E) else ((Function.update K i A) (g a) : Set E))
  have hΦ_symm : ∀ (g : Fin n → Fin n) (e : Equiv.Perm (Fin n)), Φ (g ∘ e) = Φ g := fun g e ↦ by
    refine Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ by
        obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp ha; exact (Finset.mem_filter.mp hS).2 b hbS⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)
      (fun T hT ↦ ⟨T.map e.symm.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a ha ↦ by
          obtain ⟨b, hbT, rfl⟩ := Finset.mem_map.mp ha
          simpa using (Finset.mem_filter.mp hT).2 b hbT⟩,
        by ext a; simp⟩)
      fun S _ ↦ by
        rw [← mixedVolume_comp_equiv (fun a ↦
          if a ∈ S.map e.toEmbedding then (B : Set E)
          else ((Function.update K i A) (g a) : Set E)) e]
        congr 1; funext a; simp
  have hF : ∀ I : Finset (Fin n),
      volume.real (∑ j ∈ I, (K' j : Set E)) =
      ∑ g : Fin n → Fin n, (∏ a : Fin n, if g a ∈ I then (1 : ℝ) else 0) * Φ g := by
    intro I
    let lam : Fin (n + 1) → ℝ :=
      Fin.cons (if i ∈ I then 1 else 0) (fun j ↦ if j ∈ I then 1 else 0)
    have h01 : ∀ j : Fin n, (0 : ℝ) ≤ if j ∈ I then 1 else 0 := fun j ↦ by
      split_ifs <;> norm_num
    have hlam : ∀ j, 0 ≤ lam j := fun j ↦ Fin.cases (h01 i) h01 j
    have hsum : (∑ j : Fin (n + 1), lam j • P j : ConvexBody E) = ∑ j ∈ I, K' j := by
      rw [ConvexBody.eq_iff_supportFun_eq]; ext φ
      rw [Fin.sum_univ_succ, ConvexBody.supportFun_add, supportFun_finset_sum_convexBody,
        supportFun_finset_sum_convexBody]
      simp only [lam, P, Fin.cons_zero, Fin.cons_succ]
      rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (h01 i)]
      simp_rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (h01 _)]
      have hfilt : ∑ j : Fin n, (if j ∈ I then (1 : ℝ) else 0) *
          (Function.update K i A j).supportFun φ =
          ∑ j ∈ I, (Function.update K i A j).supportFun φ := by
        rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hj]]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rw [hfilt]
      by_cases hiI : i ∈ I
      · simp only [hiI, ite_true, one_mul]
        rw [← Finset.add_sum_erase I (fun j ↦ (K' j).supportFun φ) hiI,
          ← Finset.add_sum_erase I (fun j ↦ (Function.update K i A j).supportFun φ) hiI]
        simp only [K', Function.update_self, ConvexBody.supportFun_add]
        have heq : ∑ j ∈ I.erase i, (Function.update K i A j).supportFun φ =
            ∑ j ∈ I.erase i, (Function.update K i (A + B) j).supportFun φ :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        rw [heq]; ring
      · simp only [hiI, ite_false, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have hne : j ≠ i := fun h ↦ hiI (h ▸ hj)
          simp [K', hne]
    rw [← coe_finset_sum_convexBody, ← hsum, volumeReal_sum_smul_eq_sum_mixedVolume P hlam]
    simp_rw [Φ, Finset.mul_sum]; rw [Finset.sum_sigma']
    refine (Finset.sum_bij
      (fun (p : Σ _ : Fin n → Fin n, Finset (Fin n)) _ ↦
        fun a : Fin n ↦ if a ∈ p.2 then (0 : Fin (n + 1)) else (p.1 a).succ)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
        have hS : p₁.2 = p₂.2 := by
          ext a; have ha := congrFun h a
          by_cases ha1 : a ∈ p₁.2 <;> by_cases ha2 : a ∈ p₂.2
          · simp [ha1, ha2]
          · simp only [ha1, ha2, ite_true, ite_false] at ha
            exact absurd ha.symm (Fin.succ_ne_zero _)
          · simp only [ha1, ha2, ite_true, ite_false] at ha
            exact absurd ha (Fin.succ_ne_zero _)
          · simp [ha1, ha2]
        have hg : p₁.1 = p₂.1 := funext fun a ↦ by
          by_cases ha1 : a ∈ p₁.2
          · rw [h1 a ha1, h2 a (hS ▸ ha1)]
          · have ha := congrFun h a
            simp only [ha1, hS ▸ ha1, ite_false] at ha; exact Fin.succ_injective _ ha
        cases p₁; cases p₂; dsimp at hg hS; subst hg; subst hS; rfl)
      (fun f _ ↦ by
        let g : Fin n → Fin n := fun a ↦ Fin.cases i id (f a)
        let S : Finset (Fin n) := Finset.univ.filter fun a ↦ f a = 0
        refine ⟨⟨g, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun a ha ↦ by simp [g, (Finset.mem_filter.mp ha).2]⟩⟩,
          funext fun a ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ (f a) with h0 | ⟨b, hb⟩
        · simp [S, h0]
        · simp [S, g, hb, Fin.succ_ne_zero])
      fun p hp ↦ ?_).symm
    have hS := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    congr 1
    · exact Finset.prod_congr rfl fun a _ ↦ by by_cases ha : a ∈ p.2 <;> simp [lam, ha, hS]
    · congr 1; funext a; by_cases ha : a ∈ p.2
      · simp only [ha, ite_true, P, Fin.cons_zero]
      · simp only [ha, ite_false, P, Fin.cons_succ]
  have hpol := polarization_extract_symmetric Φ hΦ_symm
    (fun I ↦ volume.real (∑ j ∈ I, (K' j : Set E))) id hF
  have hLHS : mixedVolume (Function.update (fun j ↦ (K j : Set E)) i
        ((A + B : ConvexBody E) : Set E)) =
      (Nat.factorial n : ℝ)⁻¹ * ∑ I : Finset (Fin n),
        (-1 : ℝ) ^ (n - I.card) * volume.real (∑ j ∈ I, (K' j : Set E)) := by
    rw [mixedVolume_def]; congr 1
    refine Finset.sum_congr rfl fun I _ ↦ by
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [K', hji]
  rw [hLHS, hpol]
  have hfilt : (Finset.univ.filter fun S : Finset (Fin n) ↦ ∀ a ∈ S, a = i) = {∅, {i}} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hS ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
    by_cases hiS : i ∈ S
    · right; ext a; simp only [Finset.mem_singleton]; exact ⟨hS a, fun h ↦ h ▸ hiS⟩
    · left; ext a; simp only [Finset.notMem_empty, iff_false]; exact fun ha ↦ hiS (hS a ha ▸ ha)
  dsimp only [Φ, id_eq]
  rw [hfilt, Finset.sum_pair (Finset.singleton_nonempty i).ne_empty.symm]
  congr 1 <;> (congr 1; funext a; by_cases hai : a = i <;> simp [hai])

/-- Nonnegativity of `Convex.mixedVolume` on convex bodies. -/
theorem mixedVolume_nonneg {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ mixedVolume (fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hex : ∀ k : ℕ, ∀ i : Fin n, ∃ P : ConvexBody E,
      IsPolytope (P : Set E) ∧ dist P (K i) ≤ ((k : ℝ) + 1)⁻¹ := fun k i ↦ by
    obtain ⟨P, hP, _, hd⟩ := exists_polytope_subset_dist_le (K i)
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
    exact ⟨P, hP, hd⟩
  choose P hP_poly hP_dist using hex
  exact ge_of_tendsto (continuous_mixedVolume.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_of_dist_le_inv_nat (fun k ↦ P k i) (K i)
      (fun k ↦ hP_dist k i)))
    (Eventually.of_forall fun k ↦ (polytope_polynomial_and_nonneg n n (P k) (hP_poly k)).2 id)

end Convex
