/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.Belts

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Subfacet Inward Steps and Belt Subfacet Geometry

Supporting geometric and measure-theoretic infrastructure for McMullen's belt cardinality bound
(`BeltBound.lean`):

1. **Subfacet inward-step lemma (`exists_pos_inward_mem_interior_subfacet`)**: at any point in the
   relative interior of a subfacet `G = F₁ ∩ F₂`, sufficiently short inward steps land in
   `interior P`.
2. **Belt subfacet structure (`subfacet_proj_data`, `beltSubfacet_vertex_structure`)**: bijection
   between `ℬ = {G' | BeltSubfacet P G G'}` and the `2m` vertices of `Q = subfacetProj G '' P`,
   together with the two-dimensional normal-cone representation at each vertex.
3. **Normal-cone covering and slice volumes (`normalCone_extremePoints_cover`,
   `normalCone_inter_subset_orth`, `slice_intrinsicInterior_properties`)**: the normal cones at the
   vertices of `Q` cover `W` with lower-dimensional pairwise intersections, and every belt subfacet
   has the same positive `(d - 2)`-dimensional Haar volume along `vectorSpan ℝ G`.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.exists_pos_inward_mem_interior_subfacet`
- `PaperLib.Geometry.Convex.Parallelohedron.subfacet_proj_data`
- `PaperLib.Geometry.Convex.Parallelohedron.beltSubfacet_vertex_structure`
- `PaperLib.Geometry.Convex.Parallelohedron.normalCone_extremePoints_cover`
- `PaperLib.Geometry.Convex.Parallelohedron.normalCone_inter_subset_orth`
- `PaperLib.Geometry.Convex.Parallelohedron.slice_intrinsicInterior_properties`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Theorem 3.
- P. M. Gruber, *Convex and Discrete Geometry*, Springer, 2007, Chapter 32.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Subfacet Inward-Step Lemma -/

section SubfacetInwardStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma inner_lt_of_ne_subfacet_facets
    {P G F₁ F₂ : Set E} (hG : IsSubfacet P G)
    (huniq : ∀ F : Set E, IsFacet P F → G ⊆ F → F = F₁ ∨ F = F₂)
    {x : E} (hx : x ∈ intrinsicInterior ℝ G)
    {uF : {F : Set E // IsFacet P F} → E} {cF : {F : Set E // IsFacet P F} → ℝ}
    (hprops : ∀ F : {F : Set E // IsFacet P F},
      ‖uF F‖ = 1 ∧ uF F ∈ normalCone P F.val ∧
        F.val = supportFaceSet P (uF F) ∧ ∀ y ∈ F.val, ⟪y, uF F⟫ = cF F)
    (hP_inter : P = ⋂ F : {F : Set E // IsFacet P F}, {y : E | ⟪y, uF F⟫ ≤ cF F})
    (F : {F : Set E // IsFacet P F}) (hne₁ : F.val ≠ F₁) (hne₂ : F.val ≠ F₂) :
    ⟪x, uF F⟫ < cF F := by
  obtain ⟨_, _, hF_supp, _⟩ := hprops F
  have hle : ⟪x, uF F⟫ ≤ cF F :=
    Set.mem_iInter.mp (hP_inter ▸ hG.isFace.subset (intrinsicInterior_subset hx)) F
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let a : E →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ cF F - ⟪z, uF F⟫
      linear := -(innerSL ℝ (uF F)).toLinearMap
      map_vadd' p v := by
        simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply, inner_add_left, real_inner_comm v (uF F)]
        ring }
  have ha_nn : ∀ z ∈ G, 0 ≤ a z := fun z hz ↦ by
    have hzf : ⟪z, uF F⟫ ≤ cF F := Set.mem_iInter.mp (hP_inter ▸ hG.isFace.subset hz) F
    simp only [a, AffineMap.coe_mk]; linarith
  have ha_x : a x = 0 := by simp only [a, AffineMap.coe_mk]; linarith
  have hGsubF : G ⊆ F.val := by
    rw [hF_supp]
    intro z hz
    have hzero := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior ha_nn hx ha_x hz
    simp only [a, AffineMap.coe_mk] at hzero
    refine ⟨hG.isFace.subset hz, fun y hyP ↦ ?_⟩
    have hyf : ⟪y, uF F⟫ ≤ cF F := Set.mem_iInter.mp (hP_inter ▸ hyP) F
    linarith
  rcases huniq F.val F.property hGsubF with h1 | h2
  · exact hne₁ h1
  · exact hne₂ h2

/-- **Inward-step lemma at a subfacet relative interior point**: if `G = F₁ ∩ F₂` is a subfacet of
a full-dimensional polytope `P` where `F₁, F₂` are the unique two facets containing `G` with
outward unit normals `u₁, u₂`, and `x ∈ intrinsicInterior ℝ G`, then there exists `r > 0` such that
`x + v ∈ interior P` whenever `‖v‖ < r`, `⟪v, u₁⟫ < 0`, and `⟪v, u₂⟫ < 0`. -/
theorem exists_pos_inward_mem_interior_subfacet
    {P G F₁ F₂ : Set E} (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hG : IsSubfacet P G) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂)
    (hGF₁ : G ⊆ F₁) (hGF₂ : G ⊆ F₂)
    (huniq : ∀ F : Set E, IsFacet P F → G ⊆ F → F = F₁ ∨ F = F₂)
    {u₁ u₂ : E} (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ normalCone P F₁)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_mem : u₂ ∈ normalCone P F₂)
    {x : E} (hx : x ∈ intrinsicInterior ℝ G) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E, ‖v‖ < r → ⟪v, u₁⟫ < 0 → ⟪v, u₂⟫ < 0 → x + v ∈ interior P := by
  classical
  obtain ⟨uF, cF, hprops, hP_inter⟩ := hP.eq_iInter_facet_halfspace hPint
  let ι := {F : Set E // IsFacet P F}
  let _ : Fintype ι := hP.finite_facets.fintype
  obtain ⟨huF₁_norm, huF₁_mem, _, hF₁_eq⟩ := hprops ⟨F₁, hF₁⟩
  obtain ⟨huF₂_norm, huF₂_mem, _, hF₂_eq⟩ := hprops ⟨F₂, hF₂⟩
  have huF₁ : uF ⟨F₁, hF₁⟩ = u₁ := (hP.existsUnique_unit_normal_of_isFacet hPint hF₁).unique
    ⟨huF₁_norm, huF₁_mem⟩ ⟨hu₁_norm, hu₁_mem⟩
  have huF₂ : uF ⟨F₂, hF₂⟩ = u₂ := (hP.existsUnique_unit_normal_of_isFacet hPint hF₂).unique
    ⟨huF₂_norm, huF₂_mem⟩ ⟨hu₂_norm, hu₂_mem⟩
  let others : Finset ι := Finset.univ.filter (fun F : ι ↦ F.val ≠ F₁ ∧ F.val ≠ F₂)
  let vals : Finset ℝ := insert 1 (others.image (fun F ↦ cF F - ⟪x, uF F⟫))
  have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let r : ℝ := vals.min' hvals_ne
  have hr_pos : 0 < r := (Finset.lt_min'_iff vals hvals_ne).mpr fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨hne₁, hne₂⟩ := (Finset.mem_filter.mp hF).right
      exact sub_pos.mpr (inner_lt_of_ne_subfacet_facets hG huniq hx hprops hP_inter F hne₁ hne₂)
  refine ⟨r, hr_pos, fun v hv_norm hv₁ hv₂ ↦ mem_interior.mpr ⟨⋂ F : ι, {y : E | ⟪y, uF F⟫ < cF F},
    hP_inter ▸ Set.iInter_mono fun F y (hy : ⟪y, uF F⟫ < cF F) ↦ hy.le,
    isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const,
    Set.mem_iInter.mpr fun F ↦ ?_⟩⟩
  by_cases h1 : F.val = F₁
  · obtain rfl : F = ⟨F₁, hF₁⟩ := Subtype.ext h1
    rw [Set.mem_ofPred_eq, inner_add_left, hF₁_eq x (hGF₁ (intrinsicInterior_subset hx)), huF₁]
    linarith
  · by_cases h2 : F.val = F₂
    · obtain rfl : F = ⟨F₂, hF₂⟩ := Subtype.ext h2
      rw [Set.mem_ofPred_eq, inner_add_left, hF₂_eq x (hGF₂ (intrinsicInterior_subset hx)), huF₂]
      linarith
    · have hr_le : r ≤ cF F - ⟪x, uF F⟫ :=
        Finset.min'_le vals _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, h1, h2⟩)))
      obtain ⟨huF_norm, _, _, _⟩ := hprops F
      have hvu : ⟪v, uF F⟫ ≤ ‖v‖ := by simpa [huF_norm] using real_inner_le_norm v (uF F)
      rw [Set.mem_ofPred_eq, inner_add_left]; linarith

end SubfacetInwardStep

/-! ### 2. Belt Subfacet Geometry, Vertex Bijection, and `L`-Volumes -/

section BeltGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma extremePoints_eq_pair_of_one_dim {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsPolytope K) (hdim : Module.finrank ℝ (vectorSpan ℝ K) = 1) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ K.extremePoints ℝ = {v₁, v₂} := by
  have hnot_sub : ¬ (K.extremePoints ℝ).Subsingleton := fun hsub ↦ by
    have hKsub : K.Subsingleton := by
      rw [hK.convexHull_extremePoints]
      rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩ <;> simp [*]
    have h0 : Module.finrank ℝ (vectorSpan ℝ K) = 0 := by
      rw [← affineDim_def, affineDim_eq_zero_iff_subsingleton]; exact hKsub
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Set.not_subsingleton_iff.mp hnot_sub
  refine ⟨v₁, v₂, h12, Subset.antisymm (fun w hw ↦ ?_) (fun _ hx ↦ hx.elim (· ▸ hv₁) (· ▸ hv₂))⟩
  by_contra hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  obtain ⟨hne1, hne2⟩ := hne
  have hsp : Submodule.span ℝ ({v₂ - v₁} : Set V) = vectorSpan ℝ K :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hv₂.left hv₁.left)))
      (by rw [finrank_span_singleton (sub_ne_zero.mpr h12.symm), hdim])
  obtain ⟨t, ht⟩ :=
    Submodule.mem_span_singleton.mp (hsp.symm ▸ vsub_mem_vectorSpan ℝ hw.left hv₁.left)
  have hweq : w = v₁ + t • (v₂ - v₁) := eq_add_of_sub_eq' ht.symm
  have ht0 : t ≠ 0 := fun h0 ↦ hne1 (by rw [hweq, h0, zero_smul, add_zero])
  have ht1 : t ≠ 1 := fun h1 ↦ hne2 (by rw [hweq, h1, one_smul, add_sub_cancel])
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · have h1mt : 0 < 1 - t := by linarith
    refine hne1 (hv₁.right hw.left hv₂.left ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1mt,
      mul_pos (neg_pos.mpr htneg) (inv_pos.mpr h1mt), by field_simp; ring, ?_⟩)
    rw [hweq]
    have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt.ne'
    have hc2 : (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 := by ring
    calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
        = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
      _ = v₁ := by rw [hc1, hc2]; simp
  · rcases lt_or_gt_of_ne ht1 with htlt1 | htgt1
    · exact hne1 (hw.right hv₁.left hv₂.left
        ⟨1 - t, t, sub_pos.mpr htlt1, htpos, sub_add_cancel 1 t, by rw [hweq]; module⟩).symm
    · refine h12 (hv₂.right hv₁.left hw.left
        ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ htgt1),
        inv_pos.mpr htpos, sub_add_cancel 1 t⁻¹, ?_⟩)
      rw [hweq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ htpos.ne']; module

private lemma two_extremePoints_of_one_dim_polytope {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsPolytope K) (hdim : Module.finrank ℝ (vectorSpan ℝ K) = 1) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ K.extremePoints ℝ = {v₁, v₂} ∧
      2 • symmetryCenter K - v₁ = v₂ ∧ 2 • symmetryCenter K - v₂ = v₁ := by
  obtain ⟨v₁, v₂, h12, hext⟩ := extremePoints_eq_pair_of_one_dim hK hdim
  have hK_eq : K = convexHull ℝ {v₁, v₂} := hext ▸ hK.convexHull_extremePoints
  let c : V := (1 / 2 : ℝ) • (v₁ + v₂)
  have h2c : 2 • c = v₁ + v₂ := by
    dsimp only [c]; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hrefl : (fun y : V ↦ 2 • c - y) '' K = K := by
    let T : V →ᵃ[ℝ] V :=
      { toFun := fun y ↦ v₁ + v₂ - y
        linear := -LinearMap.id
        map_vadd' := fun _ _ ↦ by
          simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.id_apply]; abel }
    have hTfun : (fun y : V ↦ 2 • c - y) = ⇑T := funext fun y ↦ by rw [h2c]; rfl
    rw [hTfun, hK_eq, T.image_convexHull]
    congr 1
    ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff, T, AffineMap.coe_mk]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ hz.elim (fun h ↦ Or.inr (by rw [← hzy, h]; abel))
        (fun h ↦ Or.inl (by rw [← hzy, h]; abel)),
      fun hy ↦ hy.elim (fun h ↦ ⟨v₂, Or.inr rfl, by rw [h]; abel⟩)
        (fun h ↦ ⟨v₁, Or.inl rfl, by rw [h]; abel⟩)⟩
  have hc_eq : c = symmetryCenter K :=
    eq_symmetryCenter_of_reflect_eq ⟨v₁, hK_eq ▸ subset_convexHull ℝ _ (Or.inl rfl)⟩
      hK.isCompact.isBounded hrefl
  exact ⟨v₁, v₂, h12, hext, by rw [← hc_eq, h2c]; abel, by rw [← hc_eq, h2c]; abel⟩

private lemma subfacet_eq_inter_preimage_proj {P G K F₁ F₂ : Set E}
    (hK : IsSubfacet P K) (hKinter : K = F₁ ∩ F₂)
    {w₁ w₂ : (vectorSpan ℝ G)ᗮ}
    (hF₁_supp : F₁ = supportFaceSet P (w₁ : E)) (hF₂_supp : F₂ = supportFaceSet P (w₂ : E))
    {x₀ : E} (hx₀K : x₀ ∈ K) (hK_img : subfacetProj G '' K = {subfacetProj G x₀}) :
    K = P ∩ subfacetProj G ⁻¹' {subfacetProj G x₀} := by
  have hKsub₁ : K ⊆ F₁ := hKinter ▸ Set.inter_subset_left
  have hKsub₂ : K ⊆ F₂ := hKinter ▸ Set.inter_subset_right
  refine Subset.antisymm (fun x hx ↦ ⟨hK.isFace.subset hx, by
    rw [Set.mem_preimage, ← hK_img]; exact ⟨x, hx, rfl⟩⟩) fun x ⟨hxP, hxv⟩ ↦ ?_
  have hpx : subfacetProj G x = subfacetProj G x₀ := hxv
  rw [hKinter]
  refine ⟨?_, ?_⟩
  · rw [hF₁_supp, mem_supportFaceSet_iff]
    refine ⟨hxP, fun y hyP ↦ ?_⟩
    have heq : ⟪x, (w₁ : E)⟫ = ⟪x₀, (w₁ : E)⟫ := by
      rw [← inner_subfacetProj_left G x w₁, ← inner_subfacetProj_left G x₀ w₁, hpx]
    rw [heq]; exact (hF₁_supp ▸ hKsub₁ hx₀K).right y hyP
  · rw [hF₂_supp, mem_supportFaceSet_iff]
    refine ⟨hxP, fun y hyP ↦ ?_⟩
    have heq : ⟪x, (w₂ : E)⟫ = ⟪x₀, (w₂ : E)⟫ := by
      rw [← inner_subfacetProj_left G x w₂, ← inner_subfacetProj_left G x₀ w₂, hpx]
    rw [heq]; exact (hF₂_supp ▸ hKsub₂ hx₀K).right y hyP

private lemma singleton_eq_supportFaceSet_proj {P G K F₁ F₂ : Set E}
    (hK : IsSubfacet P K) (hKinter : K = F₁ ∩ F₂)
    {w₁ w₂ : (vectorSpan ℝ G)ᗮ}
    (hF₁_supp : F₁ = supportFaceSet P (w₁ : E)) (hF₂_supp : F₂ = supportFaceSet P (w₂ : E))
    {x₀ : E} (hx₀K : x₀ ∈ K) (hK_img : subfacetProj G '' K = {subfacetProj G x₀}) :
    {subfacetProj G x₀} = supportFaceSet (subfacetProj G '' P) (w₁ + w₂) := by
  have hKsub₁ : K ⊆ F₁ := hKinter ▸ Set.inter_subset_left
  have hKsub₂ : K ⊆ F₂ := hKinter ▸ Set.inter_subset_right
  ext y
  simp only [mem_singleton_iff, mem_supportFaceSet_iff]
  constructor
  · rintro rfl
    refine ⟨⟨x₀, hK.isFace.subset hx₀K, rfl⟩, ?_⟩
    rintro _ ⟨z, hzP, rfl⟩
    rw [inner_add_right, inner_add_right, inner_subfacetProj_left, inner_subfacetProj_left,
      inner_subfacetProj_left, inner_subfacetProj_left]
    exact add_le_add ((hF₁_supp ▸ hKsub₁ hx₀K).right z hzP) ((hF₂_supp ▸ hKsub₂ hx₀K).right z hzP)
  · rintro ⟨⟨z, hzP, rfl⟩, hmax⟩
    have hge := hmax (subfacetProj G x₀) ⟨x₀, hK.isFace.subset hx₀K, rfl⟩
    rw [inner_add_right, inner_add_right, inner_subfacetProj_left, inner_subfacetProj_left,
      inner_subfacetProj_left, inner_subfacetProj_left] at hge
    have h1 : ⟪z, (w₁ : E)⟫ ≤ ⟪x₀, (w₁ : E)⟫ := (hF₁_supp ▸ hKsub₁ hx₀K).right z hzP
    have h2 : ⟪z, (w₂ : E)⟫ ≤ ⟪x₀, (w₂ : E)⟫ := (hF₂_supp ▸ hKsub₂ hx₀K).right z hzP
    have hzF₁ : z ∈ F₁ := by
      rw [hF₁_supp, mem_supportFaceSet_iff]
      exact ⟨hzP, fun y hyP ↦ by linarith [(hF₁_supp ▸ hKsub₁ hx₀K).right y hyP]⟩
    have hzF₂ : z ∈ F₂ := by
      rw [hF₂_supp, mem_supportFaceSet_iff]
      exact ⟨hzP, fun y hyP ↦ by linarith [(hF₂_supp ▸ hKsub₂ hx₀K).right y hyP]⟩
    exact mem_singleton_iff.mp (hK_img ▸ ⟨z, hKinter ▸ ⟨hzF₁, hzF₂⟩, rfl⟩)

omit [FiniteDimensional ℝ E] in
private lemma eq_zero_of_inner_sub_eq_zero_of_nonempty_interior {P : Set E}
    (hPint : (interior P).Nonempty) {x₀ w : E} (hall : ∀ y ∈ P, ⟪y - x₀, w⟫ = 0) : w = 0 := by
  have horth : w ∈ (vectorSpan ℝ P)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; rw [vectorSpan_def] at hz
    refine Submodule.span_induction (p := fun z _ ↦ ⟪z, w⟫ = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hz
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    have hrew : a -ᵥ b = (a - x₀) - (b - x₀) := by simp only [vsub_eq_sub]; abel
    rw [hrew, inner_sub_left, hall a ha, hall b hb, sub_self]
  have haff : affineSpan ℝ P = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hPint) ▸ affineSpan_mono ℝ interior_subset)
  have htop : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, haff, AffineSubspace.direction_top]
  rw [htop, Submodule.top_orthogonal_eq_bot] at horth
  exact horth

omit [FiniteDimensional ℝ E] in
private lemma linearIndependent_facet_normals_of_subfacet {P G K F₁ F₂ : Set E}
    (hPint : (interior P).Nonempty) (hFne : F₁ ≠ F₂) (hKinter : K = F₁ ∩ F₂)
    {w₁ w₂ : (vectorSpan ℝ G)ᗮ} (hw₁_norm : ‖w₁‖ = 1) (hw₂_norm : ‖w₂‖ = 1)
    (hF₁_supp : F₁ = supportFaceSet P (w₁ : E)) (hF₂_supp : F₂ = supportFaceSet P (w₂ : E))
    {x₀ : E} (hx₀K : x₀ ∈ K) :
    LinearIndependent ℝ ![w₁, w₂] := by
  have hKsub₁ : K ⊆ F₁ := hKinter ▸ Set.inter_subset_left
  have hKsub₂ : K ⊆ F₂ := hKinter ▸ Set.inter_subset_right
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hsum : f 0 • (w₁ : E) + f 1 • (w₂ : E) = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (Subtype.val : (vectorSpan ℝ G)ᗮ → E) hf
  have h0 : f 0 = 0 := by
    by_contra hf0
    have hw₁_eq : (w₁ : E) = (-(f 1 / f 0)) • (w₂ : E) := by
      have h1 : f 0 • (w₁ : E) = (-f 1) • (w₂ : E) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum
      calc (w₁ : E) = (f 0)⁻¹ • (f 0 • (w₁ : E)) := (inv_smul_smul₀ hf0 _).symm
        _ = (f 0)⁻¹ • ((-f 1) • (w₂ : E)) := by rw [h1]
        _ = (-(f 1 / f 0)) • (w₂ : E) := by rw [smul_smul]; congr 1; ring
    have habs : |-(f 1 / f 0)| = 1 := by
      have hn := congrArg norm hw₁_eq
      rw [norm_smul, Real.norm_eq_abs] at hn
      have h1 : ‖(w₁ : E)‖ = 1 := hw₁_norm
      have h2 : ‖(w₂ : E)‖ = 1 := hw₂_norm
      rw [h1, h2, mul_one] at hn; exact hn.symm
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · rw [hpos, one_smul] at hw₁_eq
      exact hFne (by rw [hF₁_supp, hF₂_supp, hw₁_eq])
    · rw [hneg, neg_one_smul] at hw₁_eq
      have hw₂0 : (w₂ : E) = 0 :=
        eq_zero_of_inner_sub_eq_zero_of_nonempty_interior hPint fun y hyP ↦ by
          have hle1 : ⟪y, -(w₂ : E)⟫ ≤ ⟪x₀, -(w₂ : E)⟫ :=
            hw₁_eq ▸ (hF₁_supp ▸ hKsub₁ hx₀K).right y hyP
          have hle2 : ⟪y, (w₂ : E)⟫ ≤ ⟪x₀, (w₂ : E)⟫ := (hF₂_supp ▸ hKsub₂ hx₀K).right y hyP
          rw [inner_neg_right, inner_neg_right] at hle1; rw [inner_sub_left]; linarith
      have h2 : ‖(w₂ : E)‖ = 1 := hw₂_norm
      rw [hw₂0, norm_zero] at h2; norm_num at h2
  have h1 : f 1 = 0 := by
    rw [h0, zero_smul, zero_add] at hsum
    rcases smul_eq_zero.mp hsum with h | h
    · exact h
    · have h2 : ‖(w₂ : E)‖ = 1 := hw₂_norm; rw [h, norm_zero] at h2; norm_num at h2
  intro i; fin_cases i <;> assumption

private lemma normalCone_vertex_coeff_nonneg {P G K F₁ F₂ : Set E}
    (hK : IsSubfacet P K) (hF₂ : IsFacet P F₂) (hKsub₁ : K ⊆ F₁) (hKsub₂ : K ⊆ F₂)
    (hnot : ¬ F₂ ⊆ F₁) {w₁ w₂ : (vectorSpan ℝ G)ᗮ}
    (hF₁_supp : F₁ = supportFaceSet P (w₁ : E)) (hF₂_supp : F₂ = supportFaceSet P (w₂ : E))
    {x₀ : E} (hx₀K : x₀ ∈ K) {a b : ℝ}
    (hw : ∀ y ∈ subfacetProj G '' P, ⟪y, a • w₁ + b • w₂⟫ ≤ ⟪subfacetProj G x₀, a • w₁ + b • w₂⟫) :
    0 ≤ a := by
  obtain ⟨y₂, hy₂F₂, hy₂nF₁⟩ := Set.not_subset.mp hnot
  have hlt : ⟪y₂, (w₁ : E)⟫ < ⟪x₀, (w₁ : E)⟫ := by
    refine lt_of_le_of_ne ((hF₁_supp ▸ hKsub₁ hx₀K).right y₂ (hF₂.isFace.subset hy₂F₂)) fun heq ↦
      hy₂nF₁ ?_
    rw [hF₁_supp, mem_supportFaceSet_iff]
    exact ⟨hF₂.isFace.subset hy₂F₂, fun z hzP ↦ heq.symm ▸ (hF₁_supp ▸ hKsub₁ hx₀K).right z hzP⟩
  have heq2 : ⟪y₂, (w₂ : E)⟫ = ⟪x₀, (w₂ : E)⟫ :=
    le_antisymm ((hF₂_supp ▸ hKsub₂ hx₀K).right y₂ (hF₂.isFace.subset hy₂F₂))
      ((hF₂_supp ▸ hy₂F₂).right x₀ (hK.isFace.subset hx₀K))
  have hle := hw (subfacetProj G y₂) (Set.mem_image_of_mem _ (hF₂.isFace.subset hy₂F₂))
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, inner_subfacetProj_left,
    inner_subfacetProj_left, inner_subfacetProj_left, inner_subfacetProj_left, heq2] at hle
  nlinarith

private lemma normalCone_vertex_eq_cone_normals {P G K F₁ F₂ : Set E}
    (hPint : (interior P).Nonempty) (hG : IsSubfacet P G) (hK : IsSubfacet P K)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hKinter : K = F₁ ∩ F₂)
    (hKF₁ : K ≠ F₁) (hKF₂ : K ≠ F₂) {w₁ w₂ : (vectorSpan ℝ G)ᗮ}
    (hF₁_supp : F₁ = supportFaceSet P (w₁ : E)) (hF₂_supp : F₂ = supportFaceSet P (w₂ : E))
    (hw_li : LinearIndependent ℝ ![w₁, w₂]) {x₀ : E} (hx₀K : x₀ ∈ K) :
    normalCone (subfacetProj G '' P) {subfacetProj G x₀} =
      {w | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • w₁ + b • w₂} := by
  have hKsub₁ : K ⊆ F₁ := hKinter ▸ Set.inter_subset_left
  have hKsub₂ : K ⊆ F₂ := hKinter ▸ Set.inter_subset_right
  have hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
  let b₂ : Module.Basis (Fin 2) ℝ (vectorSpan ℝ G)ᗮ :=
    Module.Basis.mk hw_li (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin, hW])).ge
  have hb0 : b₂ 0 = w₁ := by simp [b₂]
  have hb1 : b₂ 1 = w₂ := by simp [b₂]
  ext w
  have hvQ : subfacetProj G x₀ ∈ subfacetProj G '' P := ⟨x₀, hK.isFace.subset hx₀K, rfl⟩
  rw [mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hvQ)]
  simp only [mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  constructor
  · intro hw
    let a : ℝ := b₂.repr w 0
    let b : ℝ := b₂.repr w 1
    have hw_eq : w = a • w₁ + b • w₂ := by
      conv_lhs => rw [← b₂.sum_repr w, Fin.sum_univ_two, hb0, hb1]
    have hnot21 : ¬ F₂ ⊆ F₁ := fun hsub ↦ hKF₂ (by rw [hKinter, Set.inter_eq_right.mpr hsub])
    have hnot12 : ¬ F₁ ⊆ F₂ := fun hsub ↦ hKF₁ (by rw [hKinter, Set.inter_eq_left.mpr hsub])
    have ha : 0 ≤ a :=
      normalCone_vertex_coeff_nonneg hK hF₂ hKsub₁ hKsub₂ hnot21 hF₁_supp hF₂_supp hx₀K
        (hw_eq ▸ hw)
    have hb : 0 ≤ b :=
      normalCone_vertex_coeff_nonneg hK hF₁ hKsub₂ hKsub₁ hnot12 hF₂_supp hF₁_supp hx₀K
        (by rw [add_comm]; exact hw_eq ▸ hw)
    exact ⟨a, b, ha, hb, hw_eq⟩
  · rintro ⟨a, b, ha, hb, rfl⟩ _ ⟨z, hzP, rfl⟩
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_subfacetProj_left,
      inner_subfacetProj_left, inner_subfacetProj_left, inner_subfacetProj_left]
    exact add_le_add (mul_le_mul_of_nonneg_left ((hF₁_supp ▸ hKsub₁ hx₀K).right z hzP) ha)
      (mul_le_mul_of_nonneg_left ((hF₂_supp ▸ hKsub₂ hx₀K).right z hzP) hb)

/-- Projection, diamond-facet, and 2D normal-cone representation for any subfacet `K` parallel
to `G`. -/
theorem subfacet_proj_data {P G K : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hG : IsSubfacet P G) (hK : IsSubfacet P K) (hspan : vectorSpan ℝ K = vectorSpan ℝ G) :
    let π := subfacetProj G
    let Q := π '' P
    ∃ (v : (vectorSpan ℝ G)ᗮ) (F₁ F₂ : Set E) (w₁ w₂ : (vectorSpan ℝ G)ᗮ),
      v ∈ Q.extremePoints ℝ ∧ π '' K = {v} ∧ K = P ∩ π ⁻¹' {v} ∧
      IsFacet P F₁ ∧ IsFacet P F₂ ∧ F₁ ≠ F₂ ∧ K = F₁ ∩ F₂ ∧
      (∀ F : Set E, IsFacet P F → K ⊆ F → F = F₁ ∨ F = F₂) ∧
      ‖w₁‖ = 1 ∧ (w₁ : E) ∈ normalCone P F₁ ∧
      ‖w₂‖ = 1 ∧ (w₂ : E) ∈ normalCone P F₂ ∧
      LinearIndependent ℝ ![w₁, w₂] ∧
      normalCone Q {v} = {w | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • w₁ + b • w₂} := by
  intro π Q
  obtain ⟨hQ, _⟩ := isPolytope_image_subfacetProj G hP hPint
  obtain ⟨F₁, F₂, hF₁, hF₂, hFne, hKinter, hKF₁, hKF₂, huniq⟩ := hK.diamond_property hP hPint
  obtain ⟨u₁, ⟨hu₁_norm, hu₁_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₁
  obtain ⟨u₂, ⟨hu₂_norm, hu₂_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₂
  have hF₁_supp : F₁ = supportFaceSet P u₁ :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₁ hu₁_norm hu₁_mem).left
  have hF₂_supp : F₂ = supportFaceSet P u₂ :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₂ hu₂_norm hu₂_mem).left
  let w₁ : (vectorSpan ℝ G)ᗮ :=
    ⟨u₁, (Submodule.orthogonal_le (hspan ▸ vectorSpan_mono ℝ (hKinter ▸ Set.inter_subset_left)))
      (normalCone_subset_orthogonal_vectorSpan P F₁ hu₁_mem)⟩
  let w₂ : (vectorSpan ℝ G)ᗮ :=
    ⟨u₂, (Submodule.orthogonal_le (hspan ▸ vectorSpan_mono ℝ (hKinter ▸ Set.inter_subset_right)))
      (normalCone_subset_orthogonal_vectorSpan P F₂ hu₂_mem)⟩
  obtain ⟨x₀, hx₀K⟩ := hK.nonempty
  have hK_img : π '' K = {π x₀} :=
    image_subfacetProj_eq_singleton_of_vectorSpan_le G hspan.le hx₀K
  have hK_pre := subfacet_eq_inter_preimage_proj (w₁ := w₁) (w₂ := w₂)
    hK hKinter hF₁_supp hF₂_supp hx₀K hK_img
  have hv_supp := singleton_eq_supportFaceSet_proj (w₁ := w₁) (w₂ := w₂)
    hK hKinter hF₁_supp hF₂_supp hx₀K hK_img
  have hv_ext : π x₀ ∈ Q.extremePoints ℝ := by
    have hv_face : IsFace Q {π x₀} := hv_supp ▸ isFace_supportFaceSet Q (w₁ + w₂)
    rwa [hQ.isFace_iff_isExtreme (convex_singleton (π x₀)), isExtreme_singleton] at hv_face
  have hw_li := linearIndependent_facet_normals_of_subfacet (w₁ := w₁) (w₂ := w₂) hPint hFne hKinter
    hu₁_norm hu₂_norm hF₁_supp hF₂_supp hx₀K
  have hnc_eq := normalCone_vertex_eq_cone_normals (w₁ := w₁) (w₂ := w₂) hPint hG hK hF₁ hF₂ hKinter
    hKF₁.ne hKF₂.ne hF₁_supp hF₂_supp hw_li hx₀K
  exact ⟨π x₀, F₁, F₂, w₁, w₂, hv_ext, hK_img, hK_pre, hF₁, hF₂, hFne, hKinter, huniq,
    hu₁_norm, hu₁_mem, hu₂_norm, hu₂_mem, hw_li, hnc_eq⟩

private lemma facet_in_belt_preimage {P G F : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : IsFacet P F) (hle : vectorSpan ℝ G ≤ vectorSpan ℝ F) :
    F = P ∩ subfacetProj G ⁻¹' (subfacetProj G '' F) := by
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  have hF_supp : F = supportFaceSet P u :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).left
  let w : (vectorSpan ℝ G)ᗮ :=
    ⟨u, (Submodule.orthogonal_le hle) (normalCone_subset_orthogonal_vectorSpan P F hu_mem)⟩
  refine Subset.antisymm (fun x hx ↦ ⟨hF.isFace.subset hx, ⟨x, hx, rfl⟩⟩) ?_
  rintro x ⟨hxP, y, hyF, hxy⟩
  rw [hF_supp, mem_supportFaceSet_iff]
  refine ⟨hxP, fun z hzP ↦ ?_⟩
  have heq : ⟪x, u⟫ = ⟪y, u⟫ := by
    have h1 : ⟪subfacetProj G x, w⟫ = ⟪subfacetProj G y, w⟫ := by rw [hxy]
    simpa only [inner_subfacetProj_left, w] using h1
  rw [heq]; exact (hF_supp ▸ hyF).right z hzP

private lemma finrank_vectorSpan_facet_of_proj {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G)
    {e : Set (vectorSpan ℝ G)ᗮ} (he_fac : IsFacet (subfacetProj G '' P) e) :
    Module.finrank ℝ (vectorSpan ℝ e) = 1 := by
  obtain ⟨_, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  have hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
  have haff : affineSpan ℝ (subfacetProj G '' P) = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hQint) ▸ affineSpan_mono ℝ interior_subset)
  have htop : vectorSpan ℝ (subfacetProj G '' P) = ⊤ := by
    rw [← direction_affineSpan (k := ℝ) (s := subfacetProj G '' P), haff,
      AffineSubspace.direction_top]
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) = 2 := by
    rw [htop, finrank_top, hW]
  have h1 := he_fac.finrank_vectorSpan
  omega

private lemma subfacetProj_symmetryCenter_facet {P G F : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hF_sym : PaperLib.Convex.IsCentrallySymmetric F)
    {e : Set (vectorSpan ℝ G)ᗮ} (he_fac : IsFacet (subfacetProj G '' P) e)
    (hFe : subfacetProj G '' F = e) :
    subfacetProj G (symmetryCenter F) = symmetryCenter e := by
  obtain ⟨hQ, _⟩ := isPolytope_image_subfacetProj G hP hPint
  refine eq_symmetryCenter_of_reflect_eq he_fac.nonempty
    (hQ.of_isFace he_fac.isFace).isCompact.isBounded ?_
  rw [← hFe]; ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨2 • symmetryCenter F - x,
      two_smul_symmetryCenter_sub_mem hF_sym hx, by rw [← hxy, map_sub, map_nsmul]⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨subfacetProj G (2 • symmetryCenter F - x),
      ⟨_, two_smul_symmetryCenter_sub_mem hF_sym hx, rfl⟩,
      by rw [← hxy, map_sub, map_nsmul, sub_sub_cancel]⟩⟩

private lemma singleton_ne_subfacetProj_image {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G)
    (v : (vectorSpan ℝ G)ᗮ) :
    ({v} : Set (vectorSpan ℝ G)ᗮ) ≠ subfacetProj G '' P := fun heq ↦ by
  obtain ⟨_, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  have haff : affineSpan ℝ (subfacetProj G '' P) = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hQint) ▸ affineSpan_mono ℝ interior_subset)
  have htop : vectorSpan ℝ (subfacetProj G '' P) = ⊤ := by
    rw [← direction_affineSpan (k := ℝ) (s := subfacetProj G '' P), haff,
      AffineSubspace.direction_top]
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) = 2 := by
    rw [htop, finrank_top, hG.finrank_orthogonal_vectorSpan hPint]
  have h0 : Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) = 0 := by
    rw [← heq, vectorSpan_singleton, finrank_bot]
  omega

private lemma exists_beltSubfacet_image_eq_singleton {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) {v : (vectorSpan ℝ G)ᗮ}
    (hv_ext : v ∈ (subfacetProj G '' P).extremePoints ℝ) :
    ∃ G' ∈ {K : Set E | BeltSubfacet P G K}, subfacetProj G '' G' = {v} := by
  obtain ⟨hQ, _⟩ := isPolytope_image_subfacetProj G hP hPint
  obtain ⟨_, hbij⟩ := belt_eq_and_bijOn_facets_proj hP hPint hFacSym hG
  have hv_face : IsFace (subfacetProj G '' P) {v} := by
    rw [hQ.isFace_iff_isExtreme (convex_singleton v), isExtreme_singleton]; exact hv_ext
  obtain ⟨e, he_fac, hve_sub⟩ := exists_isFacet_superset hQ hv_face (singleton_nonempty v)
    (singleton_ne_subfacetProj_image hP hPint hG v)
  obtain ⟨F, ⟨hF_fac, G₁, hG₁b, hG₁F⟩, hFe⟩ := hbij.surjOn he_fac
  dsimp only at hFe
  let G₂ : Set E := (2 • symmetryCenter F) +ᵥ (-G₁)
  have hG₂b : BeltSubfacet P G G₂ := .step hG₁b hF_fac (hFacSym F hF_fac) hG₁F
  obtain ⟨v₁, _, _, _, _, hv₁_ext, hG₁_img, -⟩ :=
    subfacet_proj_data hP hPint hG (hG₁b.isSubfacet hP hG) hG₁b.vectorSpan_eq
  obtain ⟨v₂, _, _, _, _, _, hG₂_img, -⟩ :=
    subfacet_proj_data hP hPint hG (hG₂b.isSubfacet hP hG) hG₂b.vectorSpan_eq
  have hv₁_e : v₁ ∈ e := by
    have hsub := Set.image_mono (f := subfacetProj G) hG₁F
    rwa [hG₁_img, hFe, Set.singleton_subset_iff] at hsub
  obtain ⟨p₁, p₂, _, hpext, hswap₁, hswap₂⟩ := two_extremePoints_of_one_dim_polytope
    (hQ.of_isFace he_fac.isFace) (finrank_vectorSpan_facet_of_proj hP hPint hG he_fac)
  have hc_e := subfacetProj_symmetryCenter_facet hP hPint (hFacSym F hF_fac) he_fac hFe
  have hv₂_eq : v₂ = 2 • symmetryCenter e - v₁ := by
    obtain ⟨x₁, hx₁⟩ := (hG₁b.isSubfacet hP hG).nonempty
    have hv₁_x₁ : subfacetProj G x₁ = v₁ := mem_singleton_iff.mp (hG₁_img ▸ ⟨x₁, hx₁, rfl⟩)
    have hx₂_mem : 2 • symmetryCenter F - x₁ ∈ G₂ :=
      ⟨-x₁, by simpa using hx₁, by simp only [vadd_eq_add, two_smul]; abel⟩
    have hv₂_x₂ : subfacetProj G (2 • symmetryCenter F - x₁) = v₂ :=
      mem_singleton_iff.mp (hG₂_img ▸ ⟨_, hx₂_mem, rfl⟩)
    rw [← hv₂_x₂, map_sub, map_nsmul, hc_e, hv₁_x₁]
  have hv₁_ext_e : v₁ ∈ ({p₁, p₂} : Set (vectorSpan ℝ G)ᗮ) := by
    rw [← hpext, he_fac.isFace.extremePoints_eq]; exact ⟨hv₁_ext, hv₁_e⟩
  have hv_ext_e : v ∈ ({p₁, p₂} : Set (vectorSpan ℝ G)ᗮ) := by
    rw [← hpext, he_fac.isFace.extremePoints_eq]; exact ⟨hv_ext, hve_sub rfl⟩
  rcases hv₁_ext_e with rfl | rfl <;> rcases hv_ext_e with rfl | rfl
  · exact ⟨G₁, hG₁b, hG₁_img⟩
  · exact ⟨G₂, hG₂b, (hswap₁ ▸ hv₂_eq) ▸ hG₂_img⟩
  · exact ⟨G₂, hG₂b, (hswap₂ ▸ hv₂_eq) ▸ hG₂_img⟩
  · exact ⟨G₁, hG₁b, hG₁_img⟩

private lemma existsUnique_beltSubfacet_image_eq_singleton {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) {v : (vectorSpan ℝ G)ᗮ}
    (hv : v ∈ (subfacetProj G '' P).extremePoints ℝ) :
    ∃! G' ∈ {K : Set E | BeltSubfacet P G K}, subfacetProj G '' G' = {v} := by
  obtain ⟨G', hG'b, hG'img⟩ := exists_beltSubfacet_image_eq_singleton hP hPint hFacSym hG hv
  refine ⟨G', ⟨hG'b, hG'img⟩, fun G'' ⟨hG''b, hG''img⟩ ↦ ?_⟩
  obtain ⟨v', _, _, _, _, _, hG'img', hG'pre, -⟩ :=
    subfacet_proj_data hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
  obtain ⟨v'', _, _, _, _, _, hG''img', hG''pre, -⟩ :=
    subfacet_proj_data hP hPint hG (hG''b.isSubfacet hP hG) hG''b.vectorSpan_eq
  have hv1 : v' = v := singleton_eq_singleton_iff.mp (hG'img'.symm.trans hG'img)
  have hv2 : v'' = v := singleton_eq_singleton_iff.mp (hG''img'.symm.trans hG''img)
  rw [hG''pre, hG'pre, hv1, hv2]

private lemma card_proj_facets_containing_vertex_eq_two {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) {v : (vectorSpan ℝ G)ᗮ}
    (hv_ext : v ∈ (subfacetProj G '' P).extremePoints ℝ)
    (Efin : Finset (Set (vectorSpan ℝ G)ᗮ))
    (hEfin : ∀ e, e ∈ Efin ↔ IsFacet (subfacetProj G '' P) e)
    [DecidablePred (fun e : Set (vectorSpan ℝ G)ᗮ ↦ v ∈ e)] :
    (Efin.filter (fun e ↦ v ∈ e)).card = 2 := by
  classical
  obtain ⟨hbelt_eq, hbij⟩ := belt_eq_and_bijOn_facets_proj hP hPint hFacSym hG
  obtain ⟨G', ⟨hG'b, hG'img⟩, -⟩ :=
    existsUnique_beltSubfacet_image_eq_singleton hP hPint hFacSym hG hv_ext
  obtain ⟨_, F₁, F₂, _, _, _, _, _, hF₁, hF₂, hFne, hKinter, huniqF, -⟩ :=
    subfacet_proj_data hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
  have hF₁_belt : F₁ ∈ belt P G := ⟨hF₁, G', hG'b, hKinter ▸ Set.inter_subset_left⟩
  have hF₂_belt : F₂ ∈ belt P G := ⟨hF₂, G', hG'b, hKinter ▸ Set.inter_subset_right⟩
  have he₁_fac := hbij.mapsTo hF₁_belt
  have he₂_fac := hbij.mapsTo hF₂_belt
  have hene : subfacetProj G '' F₁ ≠ subfacetProj G '' F₂ :=
    fun heq ↦ hFne (hbij.injOn hF₁_belt hF₂_belt heq)
  have hfilt : Efin.filter (fun e ↦ v ∈ e) = {subfacetProj G '' F₁, subfacetProj G '' F₂} := by
    ext e
    simp only [Finset.mem_filter, hEfin, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he_fac, hve⟩
      obtain ⟨F, hF_belt, hFe⟩ := hbij.surjOn he_fac
      dsimp only at hFe
      have hF_fac : IsFacet P F := hF_belt.left
      have hFle : vectorSpan ℝ G ≤ vectorSpan ℝ F := (hbelt_eq ▸ hF_belt).right
      have hFpre := facet_in_belt_preimage hP hPint hF_fac hFle
      have hG'F : G' ⊆ F := fun x hx ↦ by
        rw [hFpre]
        refine ⟨(hG'b.isSubfacet hP hG).isFace.subset hx, ?_⟩
        rw [Set.mem_preimage, hFe]
        have hpx : subfacetProj G x = v := mem_singleton_iff.mp (hG'img ▸ ⟨x, hx, rfl⟩)
        exact hpx ▸ hve
      rcases huniqF F hF_fac hG'F with rfl | rfl
      · exact Or.inl hFe.symm
      · exact Or.inr hFe.symm
    · rintro (rfl | rfl)
      · refine ⟨he₁_fac, ?_⟩
        have hsub := Set.image_mono (f := subfacetProj G) (hKinter ▸ Set.inter_subset_left)
        rwa [hG'img, Set.singleton_subset_iff] at hsub
      · refine ⟨he₂_fac, ?_⟩
        have hsub := Set.image_mono (f := subfacetProj G) (hKinter ▸ Set.inter_subset_right)
        rwa [hG'img, Set.singleton_subset_iff] at hsub
  rw [hfilt, Finset.card_pair hene]

private lemma card_vertices_in_proj_facet_eq_two {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G)
    (Vfin : Finset (vectorSpan ℝ G)ᗮ)
    (hVfin : ∀ v, v ∈ Vfin ↔ v ∈ (subfacetProj G '' P).extremePoints ℝ)
    {e : Set (vectorSpan ℝ G)ᗮ} (he_fac : IsFacet (subfacetProj G '' P) e)
    [DecidablePred (fun v : (vectorSpan ℝ G)ᗮ ↦ v ∈ e)] :
    (Vfin.filter (fun v ↦ v ∈ e)).card = 2 := by
  classical
  obtain ⟨hQ, _⟩ := isPolytope_image_subfacetProj G hP hPint
  obtain ⟨p₁, p₂, hpne, hpext, -⟩ := two_extremePoints_of_one_dim_polytope
    (hQ.of_isFace he_fac.isFace) (finrank_vectorSpan_facet_of_proj hP hPint hG he_fac)
  have hfilt : Vfin.filter (fun v ↦ v ∈ e) = {p₁, p₂} := by
    ext v
    simp only [Finset.mem_filter, hVfin, Finset.mem_insert, Finset.mem_singleton]
    have hmem : v ∈ e.extremePoints ℝ ↔ v ∈ (subfacetProj G '' P).extremePoints ℝ ∧ v ∈ e := by
      rw [he_fac.isFace.extremePoints_eq]; rfl
    rw [← hmem, hpext]; rfl
  rw [hfilt, Finset.card_pair hpne]

private lemma ncard_beltSubfacet_eq_extremePoints {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hG : IsSubfacet P G)
    (huniq_v : ∀ v ∈ (subfacetProj G '' P).extremePoints ℝ,
      ∃! G' ∈ {K : Set E | BeltSubfacet P G K}, subfacetProj G '' G' = {v}) :
    ({G' : Set E | BeltSubfacet P G G'}).ncard =
      ((subfacetProj G '' P).extremePoints ℝ).ncard := by
  let ℬ : Set (Set E) := {G' : Set E | BeltSubfacet P G G'}
  let f : ∀ G' ∈ ℬ, (vectorSpan ℝ G)ᗮ := fun G' hG' ↦
    (subfacet_proj_data hP hPint hG (hG'.isSubfacet hP hG) hG'.vectorSpan_eq).choose
  have hf_spec : ∀ G' (hG' : G' ∈ ℬ),
      f G' hG' ∈ (subfacetProj G '' P).extremePoints ℝ ∧ subfacetProj G '' G' = {f G' hG'} :=
    fun G' hG' ↦ by
      obtain ⟨_, _, _, _, hv_ext, himg, -⟩ :=
        (subfacet_proj_data hP hPint hG (hG'.isSubfacet hP hG) hG'.vectorSpan_eq).choose_spec
      exact ⟨hv_ext, himg⟩
  exact Set.ncard_congr f (fun G' hG' ↦ (hf_spec G' hG').left)
    (fun G₁ G₂ h₁ h₂ hEq ↦ (huniq_v (f G₁ h₁) (hf_spec G₁ h₁).left).unique
      ⟨h₁, (hf_spec G₁ h₁).right⟩ ⟨h₂, hEq ▸ (hf_spec G₂ h₂).right⟩)
    (fun v hv ↦ by
      obtain ⟨G', ⟨hG'b, hG'img⟩, -⟩ := huniq_v v hv
      exact ⟨G', hG'b, singleton_eq_singleton_iff.mp ((hf_spec G' hG'b).right.symm.trans hG'img)⟩)

/-- **Belt subfacet vertex bijection and cardinality**: `ℬ = {G' | BeltSubfacet P G G'}` is finite,
has cardinality `2m = (belt P G).ncard` (`2 ≤ m`), bijects onto the extreme points of
`subfacetProj G '' P`, and contains every subfacet of `P` parallel to `G`. -/
theorem beltSubfacet_vertex_structure {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hPsym : PaperLib.Convex.IsCentrallySymmetric P)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) :
    let π := subfacetProj G
    let Q := π '' P
    let ℬ : Set (Set E) := {G' : Set E | BeltSubfacet P G G'}
    ℬ.Finite ∧
    (∃ m : ℕ, 2 ≤ m ∧ (belt P G).ncard = 2 * m ∧ ℬ.ncard = 2 * m) ∧
    (∀ v ∈ Q.extremePoints ℝ, ∃! G' ∈ ℬ, π '' G' = {v}) ∧
    (∀ K : Set E, IsSubfacet P K → vectorSpan ℝ K = vectorSpan ℝ G → K ∈ ℬ) := by
  classical
  intro π Q ℬ
  obtain ⟨hQ, _⟩ := isPolytope_image_subfacetProj G hP hPint
  obtain ⟨_, hbij⟩ := belt_eq_and_bijOn_facets_proj hP hPint hFacSym hG
  obtain ⟨m, hm2, hbelt_card⟩ := belt_ncard_even_and_ge_four hP hPint hPsym hFacSym hG
  have hℬ_fin : ℬ.Finite := hP.finite_faces.subset fun G' hG' ↦ (hG'.isSubfacet hP hG).isFace
  have huniq_v : ∀ v ∈ Q.extremePoints ℝ, ∃! G' ∈ ℬ, π '' G' = {v} := fun _ hv ↦
    existsUnique_beltSubfacet_image_eq_singleton hP hPint hFacSym hG hv
  have hall_K : ∀ K : Set E, IsSubfacet P K → vectorSpan ℝ K = vectorSpan ℝ G → K ∈ ℬ := by
    intro K hK hspan
    obtain ⟨v, _, _, _, _, hv_ext, _, hK_pre, -⟩ := subfacet_proj_data hP hPint hG hK hspan
    obtain ⟨G', ⟨hG'b, hG'img⟩, -⟩ := huniq_v v hv_ext
    obtain ⟨v', _, _, _, _, _, hG'img', hG'pre, -⟩ :=
      subfacet_proj_data hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
    have hv' : v' = v := singleton_eq_singleton_iff.mp (hG'img'.symm.trans hG'img)
    exact (by rw [hK_pre, hG'pre, hv'] : K = G') ▸ hG'b
  let Vfin : Finset (vectorSpan ℝ G)ᗮ := hQ.extremePoints_finite.toFinset
  let Efin : Finset (Set (vectorSpan ℝ G)ᗮ) := hQ.finite_facets.toFinset
  have hVE_card : Vfin.card = Efin.card := by
    have hdeg_e : ∀ e ∈ Efin, (Vfin.filter (fun v ↦ v ∈ e)).card = 2 := fun e he ↦
      card_vertices_in_proj_facet_eq_two hP hPint hG Vfin (fun _ ↦ Set.Finite.mem_toFinset _)
        ((Set.Finite.mem_toFinset _).mp he)
    have hdeg_v : ∀ v ∈ Vfin, (Efin.filter (fun e ↦ v ∈ e)).card = 2 := fun v hv ↦
      card_proj_facets_containing_vertex_eq_two hP hPint hFacSym hG
        ((Set.Finite.mem_toFinset _).mp hv) Efin (fun _ ↦ Set.Finite.mem_toFinset _)
    have hdouble : ∑ v ∈ Vfin, (Efin.filter (fun e ↦ v ∈ e)).card =
        ∑ e ∈ Efin, (Vfin.filter (fun v ↦ v ∈ e)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl hdeg_v, Finset.sum_congr rfl hdeg_e, Finset.sum_const,
      Finset.sum_const, smul_eq_mul, smul_eq_mul] at hdouble
    omega
  have hE_eq_belt : Efin.card = (belt P G).ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hQ.finite_facets]
    exact (Set.ncard_congr (fun F _ ↦ π '' F) (fun _ h ↦ hbij.mapsTo h)
      (fun _ _ h₁ h₂ hEq ↦ hbij.injOn h₁ h₂ hEq)
      (fun e he ↦ let ⟨F, hF, hFe⟩ := hbij.surjOn he; ⟨F, hF, hFe⟩)).symm
  have hℬ_card : ℬ.ncard = Vfin.card := by
    rw [← Set.ncard_eq_toFinset_card _ hQ.extremePoints_finite]
    exact ncard_beltSubfacet_eq_extremePoints hP hPint hG huniq_v
  exact ⟨hℬ_fin, ⟨m, hm2, hbelt_card, by rw [hℬ_card, hVE_card, hE_eq_belt, hbelt_card]⟩,
    huniq_v, hall_K⟩

/-- The normal cones at the extreme points of a nonempty convex polytope cover the ambient space. -/
theorem normalCone_extremePoints_cover {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Q : Set W} (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    (⋃ v ∈ Q.extremePoints ℝ, normalCone Q {v}) = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
  let F := supportFaceSet Q w
  have hF_ne : F.Nonempty := supportFaceSet_nonempty hQ.isCompact hQne w
  have hF_poly : IsPolytope F := hQ.of_isFace (isFace_supportFaceSet Q w)
  have hF_ext_ne : (F.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hFe : F = ∅ := by rw [hF_poly.convexHull_extremePoints, hemp, convexHull_empty]
    exact hF_ne.ne_empty hFe
  obtain ⟨v, hvF⟩ := hF_ext_ne
  rw [(isFace_supportFaceSet Q w).extremePoints_eq] at hvF
  exact ⟨v, hvF.left, Set.singleton_subset_iff.mpr hvF.right⟩

/-- Vectors belonging to the normal cones of two points `v₁, v₂ ∈ Q` are orthogonal to `v₁ - v₂`. -/
theorem normalCone_inter_subset_orth {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Q : Set W} {v₁ v₂ : W} (hv₁ : v₁ ∈ Q) (hv₂ : v₂ ∈ Q) :
    normalCone Q {v₁} ∩ normalCone Q {v₂} ⊆ {w : W | ⟪w, v₁ - v₂⟫ = 0} := by
  rintro w ⟨hw₁, hw₂⟩
  have h1 : ⟪v₂, w⟫ ≤ ⟪v₁, w⟫ := (hw₁ rfl).right v₂ hv₂
  have h2 : ⟪v₁, w⟫ ≤ ⟪v₂, w⟫ := (hw₂ rfl).right v₁ hv₁
  rw [Set.mem_ofPred_eq, inner_sub_right, real_inner_comm v₁ w, real_inner_comm v₂ w]
  linarith

private lemma slice_subspace_decomposition (G : Set E) (x : E) :
    x - (subfacetProj G x : E) ∈ vectorSpan ℝ G := by
  have h1 : x - (vectorSpan ℝ G)ᗮ.starProjection x ∈ (vectorSpan ℝ G)ᗮᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  rwa [Submodule.orthogonal_orthogonal] at h1

private lemma subfacetProj_coe_vectorSpan (G : Set E) (z : vectorSpan ℝ G) :
    subfacetProj G (z : E) = 0 := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_subfacetProj_left, inner_zero_left]
  exact (Submodule.mem_orthogonal (vectorSpan ℝ G) (u : E)).mp u.property (z : E) z.property

private lemma subfacetProj_add_orthogonal_vectorSpan (G : Set E)
    (y : (vectorSpan ℝ G)ᗮ) (z : vectorSpan ℝ G) :
    subfacetProj G ((y : E) + (z : E)) = y := by
  rw [map_add, subfacetProj_coe_orthogonal, subfacetProj_coe_vectorSpan, add_zero]

private noncomputable def sliceEmbed (G : Set E) (vG : (vectorSpan ℝ G)ᗮ) :
    vectorSpan ℝ G →ᵃⁱ[ℝ] E :=
  (AffineIsometryEquiv.constVAdd ℝ E (vG : E)).toAffineIsometry.comp
    (vectorSpan ℝ G).subtypeₗᵢ.toAffineIsometry

omit [FiniteDimensional ℝ E] in
private lemma sliceEmbed_apply (G : Set E) (vG : (vectorSpan ℝ G)ᗮ) (z : vectorSpan ℝ G) :
    sliceEmbed G vG z = (vG : E) + (z : E) := rfl

private lemma subfacet_slice_preimage_properties {P G : Set E}
    (hP : IsPolytope P) (hG : IsSubfacet P G)
    {vG : (vectorSpan ℝ G)ᗮ} (hG_img : subfacetProj G '' G = {vG}) :
    let ψ := sliceEmbed G vG
    IsCompact (ψ ⁻¹' G) ∧
      intrinsicInterior ℝ G = (fun z : vectorSpan ℝ G ↦ (vG : E) + (z : E)) '' interior (ψ ⁻¹' G) ∧
      (interior (ψ ⁻¹' G)).Nonempty := by
  intro ψ
  let L := vectorSpan ℝ G
  let G₀ : Set L := ψ ⁻¹' G
  have hψ_fun : ⇑ψ = fun z : L ↦ (vG : E) + (z : E) := funext (sliceEmbed_apply G vG)
  have hG₀_img : ψ '' G₀ = G := by
    ext x
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz, fun hxG ↦ ?_⟩
    have hpx : subfacetProj G x = vG := mem_singleton_iff.mp (hG_img ▸ ⟨x, hxG, rfl⟩)
    let z : L := ⟨x - (vG : E), hpx ▸ slice_subspace_decomposition G x⟩
    refine ⟨z, ?_, ?_⟩
    · simp only [G₀, Set.mem_preimage, hψ_fun, z]; simpa using hxG
    · simp only [hψ_fun, z]; abel
  have hG₀_cpt : IsCompact G₀ := by
    obtain ⟨R, hR⟩ := (hG.isPolytope hP).isCompact.isBounded.subset_closedBall (vG : E)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : L) R)
      ((hG.isPolytope hP).isCompact.isClosed.preimage ψ.continuous) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖ψ z - (vG : E)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hz
    rwa [sliceEmbed_apply, add_sub_cancel_left] at h1
  have hG₀_ne : G₀.Nonempty := by
    obtain ⟨x, hx⟩ := hG.nonempty
    obtain ⟨z, hz, _⟩ := (hG₀_img.symm ▸ hx : x ∈ ψ '' G₀)
    exact ⟨z, hz⟩
  have hmap_span : (vectorSpan ℝ G₀).map L.subtype = vectorSpan ℝ G := by
    have himgψ : ψ.toAffineMap '' G₀ = G := hG₀_img
    rw [← direction_affineSpan, ← direction_affineSpan, ← himgψ, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
    rfl
  have haff_top : affineSpan ℝ G₀ = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hG₀_ne.mono (subset_affineSpan ℝ G₀))).mp (by
        rw [direction_affineSpan]
        exact Submodule.eq_top_of_finrank_eq
          (by rw [← Submodule.finrank_map_subtype_eq L (vectorSpan ℝ G₀), hmap_span]))
  have hri_G₀ : intrinsicInterior ℝ G₀ = interior G₀ := by
    ext z; rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
    simp [haff_top]
  have hri_G : intrinsicInterior ℝ G = ψ '' interior G₀ := by
    conv_lhs => rw [← hG₀_img]
    rw [AffineIsometry.intrinsicInterior_image, hri_G₀]
  have hint_G₀_ne : (interior G₀).Nonempty := by
    obtain ⟨x, hx⟩ := hG.nonempty.intrinsicInterior (hG.isPolytope hP).convex
    rw [hri_G] at hx; obtain ⟨z, hz, _⟩ := hx; exact ⟨z, hz⟩
  exact ⟨hG₀_cpt, hψ_fun ▸ hri_G, hint_G₀_ne⟩

private lemma slice_intrinsicInterior_eq_vadd_pos {G G' : Set E}
    (hGne : G.Nonempty) {vG v' : (vectorSpan ℝ G)ᗮ}
    (hG_img : subfacetProj G '' G = {vG}) (hG'_img : subfacetProj G '' G' = {v'})
    {G₀ : Set (vectorSpan ℝ G)}
    (hri_G : intrinsicInterior ℝ G = (fun z : vectorSpan ℝ G ↦ (vG : E) + (z : E)) '' interior G₀)
    {c t : E} (hceq : G' = c +ᵥ G) {y : (vectorSpan ℝ G)ᗮ} (hy : y = subfacetProj G t + v') :
    let tL : vectorSpan ℝ G := ⟨t - (subfacetProj G t : E), slice_subspace_decomposition G t⟩
    let cL : vectorSpan ℝ G := ⟨c - (subfacetProj G c : E), slice_subspace_decomposition G c⟩
    {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'} =
      (tL + cL) +ᵥ interior G₀ := by
  intro tL cL
  have hv'_eq : v' = subfacetProj G c + vG := by
    obtain ⟨x, hxG⟩ := hGne
    have hpx : subfacetProj G x = vG := mem_singleton_iff.mp (hG_img ▸ ⟨x, hxG, rfl⟩)
    have hpcx : subfacetProj G (c + x) = v' :=
      mem_singleton_iff.mp (hG'_img ▸ ⟨c + x, hceq ▸ vadd_mem_vadd_set hxG, rfl⟩)
    rw [← hpcx, map_add, hpx]
  have hri_eq : t +ᵥ intrinsicInterior ℝ G' = (t + c) +ᵥ intrinsicInterior ℝ G := by
    have h1 : intrinsicInterior ℝ (c +ᵥ G) = c +ᵥ intrinsicInterior ℝ G := by
      have h := (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry.intrinsicInterior_image G
      have himg (S : Set E) : (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry '' S =
          c +ᵥ S := by ext x; rfl
      rwa [himg G, himg (intrinsicInterior ℝ G)] at h
    rw [hceq, h1, vadd_vadd]
  have htc : t + c = ((subfacetProj G t : E) + (tL : E)) + ((subfacetProj G c : E) + (cL : E)) := by
    dsimp only [tL, cL]; abel
  have hy_coe : (y : E) = (subfacetProj G t : E) + (subfacetProj G c : E) + (vG : E) := by
    rw [hy, hv'_eq, Submodule.coe_add, Submodule.coe_add]; abel
  have hshift (z : vectorSpan ℝ G) :
      -(t + c) + ((y : E) + (z : E)) = (vG : E) + ((-(tL + cL) + z : vectorSpan ℝ G) : E) := by
    rw [htc, hy_coe, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_add]; abel
  ext z
  simp only [Set.mem_ofPred_eq, hri_eq, hri_G, Set.mem_vadd_set_iff_neg_vadd_mem,
    Set.mem_image, vadd_eq_add, hshift z]
  exact ⟨fun ⟨w, hw, hweq⟩ ↦ (Subtype.ext (add_left_cancel hweq) : w = -(tL + cL) + z) ▸ hw,
    fun hz ↦ ⟨-(tL + cL) + z, hz, rfl⟩⟩

private lemma slice_intrinsicInterior_eq_vadd_neg {G G' : Set E}
    (hGne : G.Nonempty) {vG v' : (vectorSpan ℝ G)ᗮ}
    (hG_img : subfacetProj G '' G = {vG}) (hG'_img : subfacetProj G '' G' = {v'})
    {G₀ : Set (vectorSpan ℝ G)}
    (hri_G : intrinsicInterior ℝ G = (fun z : vectorSpan ℝ G ↦ (vG : E) + (z : E)) '' interior G₀)
    {c t : E} (hceq : G' = c +ᵥ (-G)) {y : (vectorSpan ℝ G)ᗮ} (hy : y = subfacetProj G t + v') :
    let tL : vectorSpan ℝ G := ⟨t - (subfacetProj G t : E), slice_subspace_decomposition G t⟩
    let cL : vectorSpan ℝ G := ⟨c - (subfacetProj G c : E), slice_subspace_decomposition G c⟩
    {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'} =
      (tL + cL) +ᵥ (-(interior G₀)) := by
  intro tL cL
  have hv'_eq : v' = subfacetProj G c - vG := by
    obtain ⟨x, hxG⟩ := hGne
    have hpx : subfacetProj G x = vG := mem_singleton_iff.mp (hG_img ▸ ⟨x, hxG, rfl⟩)
    have hpcx : subfacetProj G (c + (-x)) = v' :=
      mem_singleton_iff.mp (hG'_img ▸ ⟨c + (-x),
        hceq ▸ vadd_mem_vadd_set (Set.neg_mem_neg.mpr hxG), rfl⟩)
    rw [← hpcx, map_add, map_neg, hpx, sub_eq_add_neg]
  have hri_eq : t +ᵥ intrinsicInterior ℝ G' = (t + c) +ᵥ (-(intrinsicInterior ℝ G)) := by
    have hneg : intrinsicInterior ℝ (-G) = -(intrinsicInterior ℝ G) := by
      simpa [Set.image_neg_eq_neg] using
        (LinearIsometryEquiv.neg (R := ℝ) (E := E)).toLinearIsometry.toAffineIsometry
          |>.intrinsicInterior_image G
    have h1 : intrinsicInterior ℝ (c +ᵥ (-G)) = c +ᵥ (-(intrinsicInterior ℝ G)) := by
      have h :=
        (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry.intrinsicInterior_image (-G)
      have himg (S : Set E) : (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry '' S =
          c +ᵥ S := by ext x; rfl
      rwa [himg (-G), himg (intrinsicInterior ℝ (-G)), hneg] at h
    rw [hceq, h1, vadd_vadd]
  have htc : t + c = ((subfacetProj G t : E) + (tL : E)) + ((subfacetProj G c : E) + (cL : E)) := by
    dsimp only [tL, cL]; abel
  have hy_coe : (y : E) = (subfacetProj G t : E) + (subfacetProj G c : E) - (vG : E) := by
    rw [hy, hv'_eq, Submodule.coe_add, Submodule.coe_sub]; abel
  have hshift (z : vectorSpan ℝ G) :
      -(-(t + c) + ((y : E) + (z : E))) =
        (vG : E) + ((-(-(tL + cL) + z) : vectorSpan ℝ G) : E) := by
    rw [htc, hy_coe, Submodule.coe_neg, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_add]
    abel
  ext z
  simp only [Set.mem_ofPred_eq, hri_eq, hri_G, Set.mem_vadd_set_iff_neg_vadd_mem,
    Set.mem_neg, Set.mem_image, vadd_eq_add, hshift z]
  exact ⟨fun ⟨w, hw, hweq⟩ ↦ (Subtype.ext (add_left_cancel hweq) : w = -(-(tL + cL) + z)) ▸ hw,
    fun hz ↦ ⟨-(-(tL + cL) + z), hz, rfl⟩⟩

private lemma slice_intrinsicInterior_eq_empty_of_ne {G G' : Set E}
    {v' : (vectorSpan ℝ G)ᗮ} (hG'_img : subfacetProj G '' G' = {v'})
    {t : E} {y : (vectorSpan ℝ G)ᗮ} (hy : y ≠ subfacetProj G t + v') :
    {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, hp, htp⟩
  dsimp only [vadd_eq_add] at htp
  have hp_img : subfacetProj G p = v' :=
    mem_singleton_iff.mp (hG'_img ▸ ⟨p, intrinsicInterior_subset hp, rfl⟩)
  have hpy : subfacetProj G ((y : E) + (z : E)) = y :=
    subfacetProj_add_orthogonal_vectorSpan G y z
  have hptp : subfacetProj G (t + p) = subfacetProj G t + v' := by rw [map_add, hp_img]
  exact hy (by rw [← hpy, ← htp, hptp])

/-- Uniform `(d - 2)`-dimensional Haar volume of belt subfacet relative interiors along
`vectorSpan ℝ G`. -/
theorem slice_intrinsicInterior_properties {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)] [BorelSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G)) [Measure.IsAddHaarMeasure μL] :
    ∃ volG : ℝ, 0 < volG ∧
      ∀ (G' : Set E) (_hG' : BeltSubfacet P G G') (v' : (vectorSpan ℝ G)ᗮ),
        subfacetProj G '' G' = {v'} → ∀ (t : E) (y : (vectorSpan ℝ G)ᗮ),
          let S : Set (vectorSpan ℝ G) :=
            {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'}
          IsOpen S ∧ μL S < ⊤ ∧
            (y = subfacetProj G t + v' → μL S = ENNReal.ofReal volG) ∧
            (y ≠ subfacetProj G t + v' → μL S = 0) := by
  obtain ⟨vG, _, _, _, _, _, hG_img, -⟩ := subfacet_proj_data hP hPint hG hG rfl
  let ψ := sliceEmbed G vG
  obtain ⟨hG₀_cpt, hri_G, hint_G₀_ne⟩ := subfacet_slice_preimage_properties hP hG hG_img
  have hvol_pos : 0 < μL (interior (ψ ⁻¹' G)) := isOpen_interior.measure_pos μL hint_G₀_ne
  have hvol_lt_top : μL (interior (ψ ⁻¹' G)) < ⊤ :=
    (measure_mono interior_subset).trans_lt hG₀_cpt.measure_lt_top
  refine ⟨(μL (interior (ψ ⁻¹' G))).toReal, ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne, ?_⟩
  intro G' hG' v' hG'_img t y
  dsimp only
  by_cases hy : y = subfacetProj G t + v'
  · obtain ⟨c, hceq | hceq⟩ := hG'.exists_vadd_eq
    · rw [slice_intrinsicInterior_eq_vadd_pos hG.nonempty hG_img hG'_img hri_G hceq hy]
      refine ⟨isOpen_interior.vadd _, ?_, fun _ ↦ ?_, fun hne ↦ (hne hy).elim⟩
      · rw [measure_vadd]; exact hvol_lt_top
      · rw [measure_vadd, ENNReal.ofReal_toReal hvol_lt_top.ne]
    · rw [slice_intrinsicInterior_eq_vadd_neg hG.nonempty hG_img hG'_img hri_G hceq hy]
      have hneg_meas : μL (-(interior (ψ ⁻¹' G))) = μL (interior (ψ ⁻¹' G)) := by
        have hsmul : -(interior (ψ ⁻¹' G)) = (-1 : ℝ) • interior (ψ ⁻¹' G) := by ext z; simp
        rw [hsmul, Measure.addHaar_smul μL (-1 : ℝ) (interior (ψ ⁻¹' G))]; simp
      refine ⟨isOpen_interior.neg.vadd _, ?_, fun _ ↦ ?_, fun hne ↦ (hne hy).elim⟩
      · rw [measure_vadd, hneg_meas]; exact hvol_lt_top
      · rw [measure_vadd, hneg_meas, ENNReal.ofReal_toReal hvol_lt_top.ne]
  · rw [slice_intrinsicInterior_eq_empty_of_ne hG'_img hy]
    exact ⟨isOpen_empty, by simp, fun heq ↦ (hy heq).elim, fun _ ↦ by simp⟩

end BeltGeometry

end PaperLib.Geometry.Convex.Parallelohedron
