/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Extreme

/-!
# Planar Minkowski Sum Vertex Bounds and Complex Polytope Extrema

Planar polygon vertex–facet duality, sharp Minkowski sum and zonotope extreme-point bounds in two
real dimensions, and complex-plane norm and argument extrema on convex polytopes. All results in
this module are proved under standard Lean axioms.

## Main results

- `Convex.ncard_extremePoints_eq_ncard_facets_of_nonempty_interior`: every convex polytope `P`
  with nonempty interior in a `2`-dimensional real inner product space has the same number of
  extreme points as facets.
- `Convex.ncard_extremePoints_add_le`: for all convex polytopes `P, Q` in a `2`-dimensional real
  inner product space, `|(P + Q).extremePoints ℝ| ≤ |P.extremePoints ℝ| + |Q.extremePoints ℝ|`.
- `Convex.ncard_extremePoints_zonotope_le_two_mul`: every nonempty finite family of `m` planar
  generators spans a zonotope with at most `2 * m` extreme points.
- `Complex.ncard_extremePoints_add_le`, `Complex.ncard_extremePoints_zonotope_le_two_mul`:
  specializations of the planar Minkowski sum and zonotope extreme-point bounds to `ℂ`.
- `Complex.exists_mem_extremePoints_norm_eq_sSup`,
  `Complex.sSup_norm_polytope_eq_sSup_extremePoints`: maximum-modulus attainment at extreme points
  for nonempty convex polytopes in `ℂ`.
- `Complex.exists_strict_halfplane_of_zero_notMem_polytope`: strict half-plane separation from the
  origin for nonempty convex polytopes in `ℂ` avoiding `0`.
- `Complex.arg_polytope_eq_Icc_extremePoints`: exact principal-argument interval characterization
  in the slit plane `ℂ \ (-∞, 0]`.
- `Convex.ncard_extremePoints_orthogonal_segments_add_euclidean_two`,
  `Convex.ncard_extremePoints_parallel_segments_add_euclidean_two`,
  `Complex.ncard_extremePoints_orthogonal_segments_add_complex`,
  `Complex.ncard_extremePoints_parallel_segments_add_complex`: concrete sharpness and
  strict-inequality witnesses on orthogonal and parallel unit segments in `ℝ²` and `ℂ`.

## References

* [B. Grünbaum, *Convex Polytopes*][grunbaum2003] (2003), 2nd ed., Graduate Texts in
  Mathematics 221, Springer, New York, doi:10.1007/978-1-4613-0019-9.
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014] (2014), 2nd expanded
  ed., Encyclopedia of Mathematics and its Applications 151, Cambridge University Press,
  Sections 1.4, 2.2, and 2.4, ISBN 978-1-107-60101-7, doi:10.1017/CBO9781139003858.
* Marco de Angelis, *Exact bounds on the amplitude and phase of the interval discrete Fourier
  transform in polynomial time*, arXiv:2205.13978 (2022) (source licensed under CC BY 4.0).

## Tags

convex polytope, Minkowski sum, zonotope, extreme point, facet, slit plane, complex argument
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Private planar and one-dimensional polytope helpers -/

section PlanarHelpers

private lemma vadd_interior_nonempty {E : Type*} [NormedAddCommGroup E] {P : Set E} {p : E}
    (hp : p ∈ interior P) : (0 : E) ∈ interior ((-p) +ᵥ P) := by
  have h : (-p) +ᵥ p ∈ (-p) +ᵥ interior P := vadd_mem_vadd_set hp
  rw [vadd_eq_add, neg_add_cancel] at h
  rwa [interior_vadd]

private lemma isPolytope_vadd {E : Type*} [AddCommGroup E] [Module ℝ E] {v : E} {P : Set E}
    (hP : _root_.Convex.IsPolytope P) : _root_.Convex.IsPolytope (v +ᵥ P) := by
  have himg : (fun x : E ↦ x + v) '' P = v +ᵥ P := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm v y).trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm y v).trans hyx⟩⟩
  exact himg ▸ hP.translate v

private lemma affineEquiv_image_extremePoints' {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (e : F ≃ᵃ[ℝ] G) (s : Set F) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : F, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private lemma ncard_extremePoints_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (S : Set E) :
    ((v +ᵥ S).extremePoints ℝ).ncard = (S.extremePoints ℝ).ncard := by
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ v
  have himg (T : Set E) : (e : E → E) '' T = v +ᵥ T := by
    ext x
    simp only [Set.mem_image, e, AffineEquiv.vaddConst_apply, vadd_eq_add, mem_vadd_set]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm v y).trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm y v).trans hyx⟩⟩
  rw [← himg S, ← affineEquiv_image_extremePoints' e S,
    Set.ncard_image_of_injective _ e.injective]

private lemma ncard_facets_vadd {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (v : E) (P : Set E) :
    {F : Set E | _root_.Convex.IsFacet (v +ᵥ P) F}.ncard =
      {F : Set E | _root_.Convex.IsFacet P F}.ncard := by
  have hbij : {F : Set E | _root_.Convex.IsFacet (v +ᵥ P) F} =
      (fun F : Set E ↦ v +ᵥ F) '' {F : Set E | _root_.Convex.IsFacet P F} := by
    ext F
    simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun hF ↦ ⟨(-v) +ᵥ F,
        by simpa [vadd_vadd] using (_root_.Convex.isFacet_vadd (-v) (v +ᵥ P) F).mpr hF,
        by simp [vadd_vadd]⟩,
      fun ⟨G, hG, hGF⟩ ↦ hGF ▸ (_root_.Convex.isFacet_vadd v P G).mpr hG⟩
  rw [hbij, Set.ncard_image_of_injective _ fun A B hAB ↦ by
    simpa [vadd_vadd] using congrArg ((-v) +ᵥ ·) hAB]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma finrank_vectorSpan_of_interior_nonempty {K : Set E} (hK : (interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
  rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hK).symm.le.trans
    (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

private lemma vectorSpan_extremePoints_eq {P : Set E} (hP : _root_.Convex.IsPolytope P) :
    vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
  nth_rw 2 [hP.convexHull_extremePoints]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

private lemma finrank_vectorSpan_add_one_le_ncard_extremePoints {P : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPne : P.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin := hP.extremePoints_finite
  obtain ⟨v₀, hv₀⟩ := hP.isCompact.extremePoints_nonempty hPne
  let V : Finset E := hfin.toFinset
  let T : Finset E := V.erase v₀
  have hv₀V : v₀ ∈ V := hfin.mem_toFinset.mpr hv₀
  have hspan_le :
      vectorSpan ℝ P ≤ Submodule.span ℝ ((T.image (fun v ↦ v - v₀) : Finset E) : Set E) := by
    rw [← vectorSpan_extremePoints_eq hP, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a -ᵥ b ∈ Submodule.span ℝ ((T.image (fun v ↦ v - v₀) : Finset E) : Set E)
    have haV : a ∈ V := hfin.mem_toFinset.mpr ha
    have hbV : b ∈ V := hfin.mem_toFinset.mpr hb
    have hmem (x : E) (hxV : x ∈ V) :
        x - v₀ ∈ Submodule.span ℝ ((T.image (fun v ↦ v - v₀) : Finset E) : Set E) := by
      by_cases hxv : x = v₀
      · subst hxv; simp
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxv, hxV⟩, rfl⟩))
    rw [vsub_eq_sub, show a - b = (a - v₀) - (b - v₀) by abel]
    exact Submodule.sub_mem _ (hmem a haV) (hmem b hbV)
  have hfin_le := (Submodule.finrank_mono hspan_le).trans
    ((finrank_span_finset_le_card (T.image (fun v ↦ v - v₀))).trans Finset.card_image_le)
  have hTcard : T.card + 1 = V.card := Finset.card_erase_add_one hv₀V
  rw [Set.ncard_eq_toFinset_card _ hfin]
  change Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ V.card
  omega

private lemma eq_or_eq_of_mem_extremePoints_finrank_le_one [FiniteDimensional ℝ E]
    {S : Set E} (hdim : Module.finrank ℝ (vectorSpan ℝ S) ≤ 1) {v₁ v₂ w : E}
    (hv₁ : v₁ ∈ S.extremePoints ℝ) (hv₂ : v₂ ∈ S.extremePoints ℝ) (hw : w ∈ S.extremePoints ℝ)
    (h12 : v₁ ≠ v₂) : w = v₁ ∨ w = v₂ := by
  by_contra hne
  push Not at hne
  have hsub1 : v₂ - v₁ ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hv₂.1 hv₁.1
  have hne1 : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ S) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨v₂ - v₁, hsub1⟩, 0, Subtype.coe_ne_coe.mp hne1⟩⟩
  have hspan : Submodule.span ℝ {v₂ - v₁} = vectorSpan ℝ S :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hsub1))
      (by rw [finrank_span_singleton hne1]; omega)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ vsub_mem_vectorSpan ℝ hw.1 hv₁.1)
  have hw_eq : w = v₁ + t • (v₂ - v₁) := eq_add_of_sub_eq' ht.symm
  have ht0 : t ≠ 0 := fun h0 ↦ hne.1 (by rw [hw_eq, h0, zero_smul, add_zero])
  have ht1 : t ≠ 1 := fun h1 ↦ hne.2 (by rw [hw_eq, h1, one_smul, add_sub_cancel])
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have h1mt : 0 < 1 - t := by linarith
    refine hne.1 (hv₁.2 hw.1 hv₂.1 ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1mt,
      mul_pos (neg_pos.mpr ht_neg) (inv_pos.mpr h1mt), by field_simp; ring, ?_⟩)
    rw [hw_eq]
    have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt.ne'
    have hc2 : (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 := by ring
    calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
        = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
      _ = v₁ := by rw [hc1, hc2]; simp
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · exact hne.1 (hw.2 hv₁.1 hv₂.1
        ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t, by rw [hw_eq]; module⟩).symm
    · refine h12 (hv₂.2 hv₁.1 hw.1 ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ ht_gt1),
        inv_pos.mpr ht_pos, sub_add_cancel 1 t⁻¹, ?_⟩)
      rw [hw_eq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ ht_pos.ne']
      module

private lemma ncard_extremePoints_le_two_of_finrank_le_one [FiniteDimensional ℝ E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P)
    (hdim : Module.finrank ℝ (vectorSpan ℝ P) ≤ 1) :
    (P.extremePoints ℝ).ncard ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have hfin := hP.extremePoints_finite
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ hfin.toFinset.card by rwa [Set.ncard_eq_toFinset_card _ hfin] at hgt)
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have hmem {x : E} (hx : x ∈ ({v₁, v₂, v₃} : Finset E)) : x ∈ P.extremePoints ℝ :=
    hfin.mem_toFinset.mp (hs_sub (hs_eq ▸ hx))
  exact (eq_or_eq_of_mem_extremePoints_finrank_le_one hdim (hmem (by simp)) (hmem (by simp))
    (hmem (by simp)) h12).elim (fun h ↦ h13 h.symm) (fun h ↦ h23 h.symm)

private lemma ncard_extremePoints_eq_two_of_finrank_eq_one [FiniteDimensional ℝ E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P)
    (hdim : Module.finrank ℝ (vectorSpan ℝ P) = 1) :
    (P.extremePoints ℝ).ncard = 2 := by
  have hne : P.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, vectorSpan_empty, finrank_bot] at hdim
    omega
  have hge := finrank_vectorSpan_add_one_le_ncard_extremePoints hP hne
  have hle := ncard_extremePoints_le_two_of_finrank_le_one hP (by omega)
  omega

private lemma finrank_vectorSpan_le_one_of_interior_empty [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {K : Set E} (hK : _root_.Convex ℝ K) (hKne : K.Nonempty)
    (hint : ¬ (interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) ≤ 1 := by
  have hne_top : vectorSpan ℝ K ≠ ⊤ := fun htop ↦ by
    obtain ⟨x₀, hx₀⟩ := hKne
    have haff : affineSpan ℝ K = ⊤ :=
      (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, subset_affineSpan ℝ K hx₀⟩).mp
        (by rw [direction_affineSpan]; exact htop)
    exact hint (hK.interior_nonempty_iff_affineSpan_eq_top.mpr haff)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
  rw [finrank_top, hdim] at hlt
  omega

private lemma interior_nonempty_of_finrank_vectorSpan_eq_two [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {K : Set E} (hK : _root_.Convex ℝ K) (hKne : K.Nonempty)
    (hKdim : Module.finrank ℝ (vectorSpan ℝ K) = 2) :
    (interior K).Nonempty := by
  by_contra hint
  have hle := finrank_vectorSpan_le_one_of_interior_empty hdim hK hKne hint
  omega

private lemma vectorSpan_add_eq_sup {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A B : Set F} (hA : A.Nonempty) (hB : B.Nonempty) :
    vectorSpan ℝ (A + B) = vectorSpan ℝ A ⊔ vectorSpan ℝ B := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, _, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, rfl⟩
    change (a₁ + b₁) -ᵥ (a₂ + b₂) ∈ vectorSpan ℝ A ⊔ vectorSpan ℝ B
    rw [vsub_eq_sub, show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ha₁ ha₂))
      (Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ hb₁ hb₂))
  · obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨b₀, hb₀⟩ := hB
    refine sup_le ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      change a₁ -ᵥ a₂ ∈ vectorSpan ℝ (A + B)
      simpa [vsub_eq_sub, add_sub_add_right_eq_sub] using
        vsub_mem_vectorSpan ℝ (Set.add_mem_add ha₁ hb₀) (Set.add_mem_add ha₂ hb₀)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      change b₁ -ᵥ b₂ ∈ vectorSpan ℝ (A + B)
      simpa [vsub_eq_sub, add_sub_add_left_eq_sub] using
        vsub_mem_vectorSpan ℝ (Set.add_mem_add ha₀ hb₁) (Set.add_mem_add ha₀ hb₂)

private lemma ncard_unit_mem_submodule_le_two {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : Submodule ℝ F)
    (hL : Module.finrank ℝ L = 1) :
    ({u : F | ‖u‖ = 1 ∧ u ∈ L}).Finite ∧ ({u : F | ‖u‖ = 1 ∧ u ∈ L}).ncard ≤ 2 := by
  obtain ⟨w₀, hw₀L, hw₀_ne⟩ : ∃ w₀ ∈ L, w₀ ≠ (0 : F) := by
    by_contra h
    push Not at h
    have hbot : L = ⊥ := eq_bot_iff.mpr h
    rw [hbot, finrank_bot] at hL
    omega
  have hspan : Submodule.span ℝ {w₀} = L :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hw₀L))
      (by rw [finrank_span_singleton hw₀_ne, hL])
  let u₀ : F := ‖w₀‖⁻¹ • w₀
  have hsub : {u : F | ‖u‖ = 1 ∧ u ∈ L} ⊆ ({u₀, -u₀} : Set F) := by
    intro u ⟨hu_norm, huL⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ huL)
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    rw [norm_smul, Real.norm_eq_abs] at hu_norm
    have hr_abs : |r| = ‖w₀‖⁻¹ := eq_inv_of_mul_eq_one_left hu_norm
    rcases abs_eq (inv_nonneg.mpr hw₀_pos.le) |>.mp hr_abs with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_smul ‖w₀‖⁻¹ w₀)
  have hfin : ({u₀, -u₀} : Set F).Finite := Set.toFinite _
  have hcard : ({u₀, -u₀} : Set F).ncard ≤ 2 :=
    (Set.ncard_insert_le u₀ {-u₀}).trans (by simp)
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

end PlanarHelpers

/-! ### 2. Planar polygon vertex–facet duality and Minkowski sum vertex bound -/

section PlanarMinkowski

private lemma ncard_extremePoints_eq_ncard_facets_of_zero_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {Q : Set E}
    (hQ : _root_.Convex.IsPolytope Q) (h0Q : (0 : E) ∈ interior Q) :
    (Q.extremePoints ℝ).ncard = {F : Set E | _root_.Convex.IsFacet Q F}.ncard := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- Step 1: Every facet of a 2-dimensional polytope is a 1-dimensional segment with 2 vertices.
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ Q) = 2 := by
    rw [finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q⟩, hdim]
  have hfacet_card (P : Set E) (hP : _root_.Convex.IsPolytope P)
      (hdimP : Module.finrank ℝ (vectorSpan ℝ P) = 2)
      (F : Set E) (hF : _root_.Convex.IsFacet P F) : (F.extremePoints ℝ).ncard = 2 := by
    have hF_dim : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by
      have := hF.finrank_vectorSpan
      omega
    exact ncard_extremePoints_eq_two_of_finrank_eq_one (hP.of_isFace hF.isFace) hF_dim
  -- Step 2: Polarity shows Q° is simplicial and hence Q is simple (degree 2 at every vertex).
  obtain ⟨hQ'_poly, h0Q', -⟩ :=
    _root_.Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hQ h0Q
  have hdimQ' :
      Module.finrank ℝ (vectorSpan ℝ (InnerProductSpace.oneSidedPolar Q)) = 2 := by
    rw [finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q'⟩, hdim]
  have hQ'_simp : _root_.Convex.IsSimplicialPolytope (InnerProductSpace.oneSidedPolar Q) := by
    rw [_root_.Convex.isSimplicialPolytope_iff_ncard_extremePoints]
    refine ⟨hQ'_poly, fun F' hF' ↦ ?_⟩
    have hF'_dim : Module.finrank ℝ (vectorSpan ℝ F') = 1 := by
      have := hF'.finrank_vectorSpan
      omega
    rw [hfacet_card _ hQ'_poly hdimQ' F' hF', hF'_dim]
  have hQ_simple : _root_.Convex.IsSimplePolytope Q :=
    (_root_.Convex.isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope hQ h0Q).mp hQ'_simp
  -- Step 3: Double-count the vertex-facet incidence pairs of Q.
  let V : Finset E := hQ.extremePoints_finite.toFinset
  let ℱ : Finset (Set E) := hQ.finite_facets.toFinset
  have hsumV : ∑ v ∈ V, (ℱ.filter (fun F ↦ v ∈ F)).card = 2 * V.card := by
    have h2 : 2 * V.card = ∑ _v ∈ V, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvQ : v ∈ Q.extremePoints ℝ := hQ.extremePoints_finite.mem_toFinset.mp hv
    have hset : ((ℱ.filter (fun F ↦ v ∈ F) : Finset (Set E)) : Set (Set E)) =
        {F : Set E | _root_.Convex.IsFacet Q F ∧ v ∈ F} := by
      ext F
      simp [ℱ]
    rw [← Set.ncard_coe_finset, hset, (_root_.Convex.isSimplePolytope_iff.mp hQ_simple).2 v hvQ,
      hdimQ]
  have hsumF : ∑ F ∈ ℱ, (V.filter (fun v ↦ v ∈ F)).card = 2 * ℱ.card := by
    have h2 : 2 * ℱ.card = ∑ _F ∈ ℱ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hFQ : _root_.Convex.IsFacet Q F := hQ.finite_facets.mem_toFinset.mp hF
    have hset : ((V.filter (fun v ↦ v ∈ F) : Finset E) : Set E) = F.extremePoints ℝ := by
      ext v
      rw [hFQ.isFace.extremePoints_eq]
      simp [V, hQ.extremePoints_finite.mem_toFinset, and_comm]
    rw [← Set.ncard_coe_finset, hset, hfacet_card Q hQ hdimQ F hFQ]
  have hcomm : ∑ v ∈ V, (ℱ.filter (fun F ↦ v ∈ F)).card =
      ∑ F ∈ ℱ, (V.filter (fun v ↦ v ∈ F)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hcard_eq : V.card = ℱ.card := by omega
  change hQ.extremePoints_finite.toFinset.card = hQ.finite_facets.toFinset.card at hcard_eq
  rw [Set.ncard_eq_toFinset_card _ hQ.extremePoints_finite,
    Set.ncard_eq_toFinset_card _ hQ.finite_facets]
  exact hcard_eq

/-- **Planar polygon vertex–facet duality**: in a `2`-dimensional real inner product space, every
convex polytope `P` with nonempty interior has the same number of extreme points as facets. -/
theorem ncard_extremePoints_eq_ncard_facets_of_nonempty_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {P : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty) :
    (P.extremePoints ℝ).ncard = {F : Set E | _root_.Convex.IsFacet P F}.ncard := by
  obtain ⟨p, hp⟩ := hPint
  rw [← ncard_extremePoints_vadd (-p) P, ← ncard_facets_vadd (-p) P]
  exact ncard_extremePoints_eq_ncard_facets_of_zero_mem_interior
    Fact.out (isPolytope_vadd hP) (vadd_interior_nonempty hp)

private noncomputable def unitSupportingDirs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Set E) : Set E :=
  {u : E | ‖u‖ = 1 ∧
    1 ≤ Module.finrank ℝ (vectorSpan ℝ (_root_.Convex.supportFaceSet P u))}

private lemma unitSupportingDirs_finite_and_ncard_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {P : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPne : P.Nonempty) :
    (unitSupportingDirs P).Finite ∧
      (unitSupportingDirs P).ncard ≤ (P.extremePoints ℝ).ncard := by
  have hdim : Module.finrank ℝ E = 2 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  have hd_le : Module.finrank ℝ (vectorSpan ℝ P) ≤ 2 := hdim ▸ Submodule.finrank_le _
  rcases Nat.le_succ_iff.mp hd_le with hd_le1 | hd2
  · rcases Nat.le_succ_iff.mp hd_le1 with hd0 | hd1
    · -- Step 1: 0-dimensional polytopes have no 1-dimensional supporting faces.
      have hempty : unitSupportingDirs P = ∅ := by
        ext u
        simp only [unitSupportingDirs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
          not_le]
        intro _
        have hle := Submodule.finrank_mono
          (vectorSpan_mono ℝ (_root_.Convex.supportFaceSet_subset P u))
        omega
      rw [hempty]
      exact ⟨finite_empty, by simp⟩
    · -- Step 2: 1-dimensional segments have 2 vertices and at most 2 orthogonal unit directions.
      have hPcard : (P.extremePoints ℝ).ncard = 2 :=
        ncard_extremePoints_eq_two_of_finrank_eq_one hP hd1
      have horth_dim : Module.finrank ℝ ((vectorSpan ℝ P)ᗮ) = 1 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ P)
        omega
      obtain ⟨hfin, hle⟩ := ncard_unit_mem_submodule_le_two ((vectorSpan ℝ P)ᗮ) horth_dim
      have hsub : unitSupportingDirs P ⊆ {u : E | ‖u‖ = 1 ∧ u ∈ (vectorSpan ℝ P)ᗮ} := by
        intro u ⟨hu_norm, hu_dim⟩
        refine ⟨hu_norm, ?_⟩
        have hle_span : vectorSpan ℝ (_root_.Convex.supportFaceSet P u) ≤ vectorSpan ℝ P :=
          vectorSpan_mono ℝ (_root_.Convex.supportFaceSet_subset P u)
        have hle_fin := Submodule.finrank_mono hle_span
        have heq_span : vectorSpan ℝ (_root_.Convex.supportFaceSet P u) = vectorSpan ℝ P :=
          Submodule.eq_of_le_of_finrank_eq hle_span (by omega)
        rw [← heq_span]
        exact _root_.Convex.normalCone_subset_orthogonal_vectorSpan P
          (_root_.Convex.supportFaceSet P u) Subset.rfl
      exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hle |>.trans_eq hPcard.symm⟩
  · -- Step 3: Full-dimensional polygons inject unit supporting directions into facets.
    have hPint : (interior P).Nonempty :=
      interior_nonempty_of_finrank_vectorSpan_eq_two hdim hP.convex hPne hd2
    have hmaps : Set.MapsTo (_root_.Convex.supportFaceSet P) (unitSupportingDirs P)
        {F : Set E | _root_.Convex.IsFacet P F} := by
      intro u ⟨hu_norm, hu_dim⟩
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
      have hle_span : vectorSpan ℝ (_root_.Convex.supportFaceSet P u) ≤ vectorSpan ℝ P :=
        vectorSpan_mono ℝ (_root_.Convex.supportFaceSet_subset P u)
      have hle_fin := Submodule.finrank_mono hle_span
      have hne2 : Module.finrank ℝ (vectorSpan ℝ (_root_.Convex.supportFaceSet P u)) ≠ 2 := by
        intro heq2
        have heq_span : vectorSpan ℝ (_root_.Convex.supportFaceSet P u) = vectorSpan ℝ P :=
          Submodule.eq_of_le_of_finrank_eq hle_span (by omega)
        have htop_span : vectorSpan ℝ P = ⊤ :=
          Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top, hdim, hd2])
        have hu_orth : u ∈ (⊤ : Submodule ℝ E)ᗮ := by
          rw [← htop_span, ← heq_span]
          exact _root_.Convex.normalCone_subset_orthogonal_vectorSpan P
            (_root_.Convex.supportFaceSet P u) Subset.rfl
        rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hu_orth
        exact hu_ne hu_orth
      change _root_.Convex.IsFacet P (_root_.Convex.supportFaceSet P u)
      rw [_root_.Convex.isFacet_iff_finrank_vectorSpan]
      exact ⟨_root_.Convex.isFace_supportFaceSet P u,
        _root_.Convex.supportFaceSet_nonempty hP.isCompact hPne u, by omega⟩
    have hinj : Set.InjOn (_root_.Convex.supportFaceSet P) (unitSupportingDirs P) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hF : _root_.Convex.IsFacet P (_root_.Convex.supportFaceSet P u₁) := hmaps hu₁
      obtain ⟨u, -, huniq⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
      have h1 : u₁ = u := huniq u₁ ⟨hu₁.1, Subset.rfl⟩
      have h2 : u₂ = u := huniq u₂ ⟨hu₂.1, heq ▸ Subset.rfl⟩
      exact h1.trans h2.symm
    have hsub_fac : (_root_.Convex.supportFaceSet P) '' unitSupportingDirs P ⊆
        {F : Set E | _root_.Convex.IsFacet P F} := by
      rintro _ ⟨u, hu, rfl⟩
      exact hmaps hu
    have hfin : (unitSupportingDirs P).Finite :=
      (hP.finite_facets.subset hsub_fac).of_finite_image hinj
    have hle : (unitSupportingDirs P).ncard ≤ {F : Set E | _root_.Convex.IsFacet P F}.ncard :=
      Set.ncard_le_ncard_of_injOn (_root_.Convex.supportFaceSet P) hmaps hinj hP.finite_facets
    exact ⟨hfin,
      hle.trans_eq (ncard_extremePoints_eq_ncard_facets_of_nonempty_interior hP hPint).symm⟩

/-- **Planar Minkowski sum vertex-count theorem**: for any two convex polytopes `P` and `Q` in a
`2`-dimensional real inner product space,
`((P + Q).extremePoints ℝ).ncard ≤ (P.extremePoints ℝ).ncard + (Q.extremePoints ℝ).ncard`. -/
theorem ncard_extremePoints_add_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {P Q : Set E}
    (hP : _root_.Convex.IsPolytope P) (hQ : _root_.Convex.IsPolytope Q) :
    ((P + Q).extremePoints ℝ).ncard ≤
      (P.extremePoints ℝ).ncard + (Q.extremePoints ℝ).ncard := by
  classical
  have hdim : Module.finrank ℝ E = 2 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  -- Step 1: Dispose of empty summands and record positive vertex counts for nonempty summands.
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · simp
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · simp
  have hP_pos : 1 ≤ (P.extremePoints ℝ).ncard :=
    (Set.ncard_pos hP.extremePoints_finite).mpr (hP.isCompact.extremePoints_nonempty hPne)
  have hQ_pos : 1 ≤ (Q.extremePoints ℝ).ncard :=
    (Set.ncard_pos hQ.extremePoints_finite).mpr (hQ.isCompact.extremePoints_nonempty hQne)
  have hPQ : _root_.Convex.IsPolytope (P + Q) := hP.add hQ
  have hPQne : (P + Q).Nonempty := hPne.add hQne
  by_cases hPQint : (interior (P + Q)).Nonempty
  · -- Step 2: When P + Q has nonempty interior, inject facets via outward unit normals.
    rw [ncard_extremePoints_eq_ncard_facets_of_nonempty_interior hPQ hPQint]
    have hdimPQ : Module.finrank ℝ (vectorSpan ℝ (P + Q)) = 2 := by
      rw [finrank_vectorSpan_of_interior_nonempty hPQint, hdim]
    choose u hu_norm hu_mem using fun F : {F : Set E | _root_.Convex.IsFacet (P + Q) F} ↦
      (hPQ.existsUnique_unit_normal_of_isFacet hPQint F.property).exists
    let φ : Set E → E := fun F ↦ if hF : _root_.Convex.IsFacet (P + Q) F then u ⟨F, hF⟩ else 0
    have hmaps : Set.MapsTo φ {F : Set E | _root_.Convex.IsFacet (P + Q) F}
        (unitSupportingDirs P ∪ unitSupportingDirs Q) := by
      intro F hF
      have hF' : _root_.Convex.IsFacet (P + Q) F := hF
      change (if h : _root_.Convex.IsFacet (P + Q) F then u ⟨F, h⟩ else 0) ∈
        unitSupportingDirs P ∪ unitSupportingDirs Q
      rw [dite_eq_left hF']
      have hFsupp : F = _root_.Convex.supportFaceSet (P + Q) (u ⟨F, hF'⟩) :=
        (hPQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet
          hPQint hF' (hu_norm ⟨F, hF'⟩) (hu_mem ⟨F, hF'⟩)).1
      have hadd : F = _root_.Convex.supportFaceSet P (u ⟨F, hF'⟩) +
          _root_.Convex.supportFaceSet Q (u ⟨F, hF'⟩) :=
        hFsupp.trans (_root_.Convex.supportFaceSet_add
          hP.isCompact hPne hQ.isCompact hQne (u ⟨F, hF'⟩))
      have hspan_eq : vectorSpan ℝ F =
          vectorSpan ℝ (_root_.Convex.supportFaceSet P (u ⟨F, hF'⟩)) ⊔
            vectorSpan ℝ (_root_.Convex.supportFaceSet Q (u ⟨F, hF'⟩)) := by
        nth_rw 1 [hadd]
        exact vectorSpan_add_eq_sup
          (_root_.Convex.supportFaceSet_nonempty hP.isCompact hPne (u ⟨F, hF'⟩))
          (_root_.Convex.supportFaceSet_nonempty hQ.isCompact hQne (u ⟨F, hF'⟩))
      have hF_dim1 : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by
        have := hF'.finrank_vectorSpan
        omega
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
        (vectorSpan ℝ (_root_.Convex.supportFaceSet P (u ⟨F, hF'⟩)))
        (vectorSpan ℝ (_root_.Convex.supportFaceSet Q (u ⟨F, hF'⟩)))
      rw [← hspan_eq, hF_dim1] at hsup_eq
      by_cases hP1 :
          1 ≤ Module.finrank ℝ (vectorSpan ℝ (_root_.Convex.supportFaceSet P (u ⟨F, hF'⟩)))
      · exact Or.inl ⟨hu_norm ⟨F, hF'⟩, hP1⟩
      · exact Or.inr ⟨hu_norm ⟨F, hF'⟩, by omega⟩
    have hinj : Set.InjOn φ {F : Set E | _root_.Convex.IsFacet (P + Q) F} := by
      intro F₁ hF₁ F₂ hF₂ heq
      have hF₁' : _root_.Convex.IsFacet (P + Q) F₁ := hF₁
      have hF₂' : _root_.Convex.IsFacet (P + Q) F₂ := hF₂
      change (if h : _root_.Convex.IsFacet (P + Q) F₁ then u ⟨F₁, h⟩ else 0) =
        (if h : _root_.Convex.IsFacet (P + Q) F₂ then u ⟨F₂, h⟩ else 0) at heq
      rw [dite_eq_left hF₁', dite_eq_left hF₂'] at heq
      have h1 : F₁ = _root_.Convex.supportFaceSet (P + Q) (u ⟨F₁, hF₁'⟩) :=
        (hPQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet
          hPQint hF₁' (hu_norm ⟨F₁, hF₁'⟩) (hu_mem ⟨F₁, hF₁'⟩)).1
      have h2 : F₂ = _root_.Convex.supportFaceSet (P + Q) (u ⟨F₂, hF₂'⟩) :=
        (hPQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet
          hPQint hF₂' (hu_norm ⟨F₂, hF₂'⟩) (hu_mem ⟨F₂, hF₂'⟩)).1
      rw [h1, h2, heq]
    -- Step 3: Bound by |U(P) ∪ U(Q)| ≤ |U(P)| + |U(Q)| ≤ |ext(P)| + |ext(Q)|.
    obtain ⟨hUP_fin, hUP_le⟩ := unitSupportingDirs_finite_and_ncard_le hP hPne
    obtain ⟨hUQ_fin, hUQ_le⟩ := unitSupportingDirs_finite_and_ncard_le hQ hQne
    have hle_union := Set.ncard_le_ncard_of_injOn φ hmaps hinj (hUP_fin.union hUQ_fin)
    exact hle_union.trans ((Set.ncard_union_le _ _).trans (add_le_add hUP_le hUQ_le))
  · -- Step 4: Degenerate case int(P + Q) = ∅ has at most 2 extreme points.
    have hdim_le : Module.finrank ℝ (vectorSpan ℝ (P + Q)) ≤ 1 :=
      finrank_vectorSpan_le_one_of_interior_empty hdim hPQ.convex hPQne hPQint
    have hle2 := ncard_extremePoints_le_two_of_finrank_le_one hPQ hdim_le
    omega

private lemma ncard_extremePoints_segment_le_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) : ((segment ℝ 0 x).extremePoints ℝ).ncard ≤ 2 := by
  have hpoly : _root_.Convex.IsPolytope (segment ℝ 0 x) := _root_.Convex.isPolytope_segment 0 x
  have hspan_le : vectorSpan ℝ (segment ℝ 0 x) ≤ Submodule.span ℝ {x} := by
    rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a -ᵥ b ∈ Submodule.span ℝ {x}
    rcases ha with rfl | hax <;> rcases hb with rfl | hbx
    · simp
    · rw [mem_singleton_iff.mp hbx]
      simp [(Submodule.span ℝ {x}).neg_mem (Submodule.subset_span (mem_singleton x))]
    · rw [mem_singleton_iff.mp hax]
      simp
    · rw [mem_singleton_iff.mp hax, mem_singleton_iff.mp hbx]
      simp
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ (segment ℝ 0 x)) ≤ 1 := by
    refine (Submodule.finrank_mono hspan_le).trans ?_
    simpa using finrank_span_le_card ({x} : Set E)
  exact ncard_extremePoints_le_two_of_finrank_le_one hpoly hdim_le

/-- **Planar zonotope vertex-count theorem**: in a `2`-dimensional real inner product space, the
zonotope generated by a nonempty finite family `s` of `m` vectors has at most `2 * m` extreme
points. -/
theorem ncard_extremePoints_zonotope_le_two_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (v : ι → E) :
    ((_root_.Convex.zonotope s v).extremePoints ℝ).ncard ≤ 2 * s.card := by
  have hdim : Module.finrank ℝ E = 2 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.card_singleton, mul_one, _root_.Convex.zonotope_singleton]
    exact ncard_extremePoints_segment_le_two (v a)
  | cons a s₀ ha hs₀ ih =>
    classical
    rw [Finset.cons_eq_insert, ← Finset.singleton_union,
      _root_.Convex.zonotope_union (Finset.disjoint_singleton_left.mpr ha),
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr ha), Finset.card_singleton]
    have h1 : ((_root_.Convex.zonotope {a} v).extremePoints ℝ).ncard ≤ 2 := by
      rw [_root_.Convex.zonotope_singleton]
      exact ncard_extremePoints_segment_le_two (v a)
    have hadd := ncard_extremePoints_add_le
      (_root_.Convex.isPolytope_zonotope {a} v) (_root_.Convex.isPolytope_zonotope s₀ v)
    omega

end PlanarMinkowski

end Convex

/-! ### 3. Complex plane specializations and convex-polytope extrema -/

namespace Complex

private lemma finrank_real_complex_two : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨by rw [Module.finrank_eq_card_basis _root_.Complex.basisOneI, Fintype.card_fin]⟩

/-- **Planar Minkowski sum vertex-count theorem in `ℂ`**: for any two convex polytopes
`P` and `Q` in `ℂ`,
`((P + Q).extremePoints ℝ).ncard ≤ (P.extremePoints ℝ).ncard + (Q.extremePoints ℝ).ncard`. -/
theorem ncard_extremePoints_add_le {P Q : Set ℂ}
    (hP : _root_.Convex.IsPolytope P) (hQ : _root_.Convex.IsPolytope Q) :
    ((P + Q).extremePoints ℝ).ncard ≤
      (P.extremePoints ℝ).ncard + (Q.extremePoints ℝ).ncard := by
  have : Fact (Module.finrank ℝ ℂ = 2) := finrank_real_complex_two
  exact Convex.ncard_extremePoints_add_le hP hQ

/-- **Planar zonotope vertex-count theorem in `ℂ`**: the zonotope generated by a nonempty
finite family `s` of `m` complex numbers has at most `2 * m` extreme points. -/
theorem ncard_extremePoints_zonotope_le_two_mul {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (v : ι → ℂ) :
    ((_root_.Convex.zonotope s v).extremePoints ℝ).ncard ≤ 2 * s.card := by
  have : Fact (Module.finrank ℝ ℂ = 2) := finrank_real_complex_two
  exact Convex.ncard_extremePoints_zonotope_le_two_mul s hs v

/-- **Maximum-modulus attainment at an extreme point**: every nonempty convex polytope `P ⊆ ℂ`
attains its supremum norm at an extreme point `v ∈ P.extremePoints ℝ`. -/
theorem exists_mem_extremePoints_norm_eq_sSup {P : Set ℂ}
    (hP : _root_.Convex.IsPolytope P) (hne : P.Nonempty) :
    ∃ v ∈ P.extremePoints ℝ, ‖v‖ = sSup (norm '' P) := by
  set M : ℝ := sSup (norm '' P)
  have hcomp_norm : IsCompact (norm '' P) := hP.isCompact.image continuous_norm
  obtain ⟨x₀, hx₀P, hx₀_eq⟩ : ∃ x₀ ∈ P, ‖x₀‖ = M := hcomp_norm.sSup_mem (hne.image norm)
  have hy_le : ∀ y ∈ P, ‖y‖ ≤ M := fun y hyP ↦
    le_csSup hcomp_norm.bddAbove ⟨y, hyP, rfl⟩
  by_cases hM : M ≤ 0
  · have hM0 : M = 0 := le_antisymm hM (hx₀_eq ▸ norm_nonneg x₀)
    obtain ⟨v, hv_ext⟩ := hP.isCompact.extremePoints_nonempty hne
    have hv_le : ‖v‖ ≤ M := hy_le v (extremePoints_subset hv_ext)
    exact ⟨v, hv_ext, le_antisymm hv_le (hM0 ▸ norm_nonneg v)⟩
  · push Not at hM
    let F : Set ℂ := _root_.Convex.supportFaceSet P x₀
    have hx₀F : x₀ ∈ F := by
      refine ⟨hx₀P, fun y hyP ↦ (real_inner_le_norm y x₀).trans ?_⟩
      rw [real_inner_self_eq_norm_sq, sq]
      exact mul_le_mul_of_nonneg_right ((hy_le y hyP).trans hx₀_eq.symm.le) (norm_nonneg x₀)
    have hF_face : _root_.Convex.IsFace P F := _root_.Convex.isFace_supportFaceSet P x₀
    have hF_poly : _root_.Convex.IsPolytope F := hP.of_isFace hF_face
    obtain ⟨v, hvF⟩ := hF_poly.isCompact.extremePoints_nonempty ⟨x₀, hx₀F⟩
    have hv_eq := hF_face.extremePoints_eq
    rw [hv_eq] at hvF
    obtain ⟨hv_ext, hvF_mem⟩ := hvF
    have hle : ‖v‖ ≤ M := hy_le v hvF_mem.1
    have hge : M ≤ ‖v‖ := by
      have hinner : ⟪x₀, x₀⟫ ≤ ⟪v, x₀⟫ := hvF_mem.2 x₀ hx₀P
      have h1 : M * M ≤ ‖v‖ * M := by
        calc M * M = ‖x₀‖ ^ 2 := by rw [hx₀_eq, sq]
          _ = ⟪x₀, x₀⟫ := (real_inner_self_eq_norm_sq x₀).symm
          _ ≤ ⟪v, x₀⟫ := hinner
          _ ≤ ‖v‖ * ‖x₀‖ := real_inner_le_norm v x₀
          _ = ‖v‖ * M := by rw [hx₀_eq]
      exact le_of_mul_le_mul_right h1 hM
    exact ⟨v, hv_ext, le_antisymm hle hge⟩

/-- **Extreme-point reduction for the supremum norm**: for every nonempty convex polytope `P ⊆ ℂ`,
`sSup (norm '' P) = sSup (norm '' (P.extremePoints ℝ))`. -/
theorem sSup_norm_polytope_eq_sSup_extremePoints {P : Set ℂ}
    (hP : _root_.Convex.IsPolytope P) (hne : P.Nonempty) :
    sSup (norm '' P) = sSup (norm '' (P.extremePoints ℝ)) := by
  obtain ⟨v, hv_ext, hv_norm⟩ := exists_mem_extremePoints_norm_eq_sSup hP hne
  have hbdd : BddAbove (norm '' P) := (hP.isCompact.image continuous_norm).bddAbove
  have hne_ext : (norm '' (P.extremePoints ℝ)).Nonempty := ⟨‖v‖, v, hv_ext, rfl⟩
  refine le_antisymm ?_ (csSup_le_csSup hbdd hne_ext (Set.image_mono extremePoints_subset))
  rw [← hv_norm]
  exact le_csSup (hbdd.mono (Set.image_mono extremePoints_subset)) ⟨v, hv_ext, rfl⟩

/-- **Strict half-plane separation from the origin**: every nonempty convex polytope `P ⊆ ℂ` with
`0 ∉ P` lies in an open half-plane `{z : ℂ | 0 < (z * starRingEnd ℂ u).re}` for some unit
complex number `u`. -/
theorem exists_strict_halfplane_of_zero_notMem_polytope {P : Set ℂ}
    (hP : _root_.Convex.IsPolytope P) (hne : P.Nonempty) (h0 : (0 : ℂ) ∉ P) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ P, 0 < (z * starRingEnd ℂ u).re := by
  obtain ⟨f, c, hc0, hcf⟩ := geometric_hahn_banach_point_closed hP.convex hP.isCompact.isClosed h0
  rw [map_zero] at hc0
  let w : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm f
  have hw_eq (z : ℂ) : (z * starRingEnd ℂ w).re = f z :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ) (y := f) (x := z)
  obtain ⟨z₀, hz₀⟩ := hne
  have hw_ne : w ≠ 0 := by
    intro h0w
    have h0z : f z₀ = 0 := by
      rw [← hw_eq z₀, h0w, map_zero, mul_zero, _root_.Complex.zero_re]
    linarith [hcf z₀ hz₀]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : ℂ := ‖w‖⁻¹ • w
  refine ⟨u, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : z * starRingEnd ℂ u = (‖w‖⁻¹ : ℝ) • (z * starRingEnd ℂ w) := by
      simp only [u, _root_.Complex.real_smul, map_mul, _root_.Complex.conj_ofReal]
      ring
    rw [hmul, _root_.Complex.smul_re, hw_eq z]
    exact mul_pos (inv_pos.mpr hw_pos) (hc0.trans (hcf z hz))

private lemma arg_mem_Ioo_of_mem_slitPlane {z : ℂ} (hz : z.re > 0 ∨ z.im ≠ 0) :
    z.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hslit : z ∈ _root_.Complex.slitPlane := _root_.Complex.mem_slitPlane_iff.mpr hz
  exact ⟨_root_.Complex.neg_pi_lt_arg z, lt_of_le_of_ne (_root_.Complex.arg_le_pi z)
    (_root_.Complex.slitPlane_arg_ne_pi hslit)⟩

private lemma arg_sub_lt_pi_of_convex_slitPlane {P : Set ℂ} (hconv : _root_.Convex ℝ P)
    (hslit : ∀ z ∈ P, 0 < z.re ∨ z.im ≠ 0) {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ P) (hv₂ : v₂ ∈ P) :
    v₂.arg - v₁.arg < Real.pi := by
  by_contra hge
  push Not at hge
  obtain ⟨ha_gt, ha_lt⟩ := arg_mem_Ioo_of_mem_slitPlane (hslit v₁ hv₁)
  obtain ⟨hb_gt, hb_lt⟩ := arg_mem_Ioo_of_mem_slitPlane (hslit v₂ hv₂)
  set a : ℝ := v₁.arg
  set b : ℝ := v₂.arg
  have ha_neg : a < 0 := by linarith
  have hb_pos : 0 < b := by linarith
  have hsin_a : Real.sin a < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ha_neg ha_gt
  have hsin_b : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
    rcases hslit v₁ hv₁ with h | h <;> simp [h0] at h
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
    rcases hslit v₂ hv₂ with h | h <;> simp [h0] at h
  set r₁ : ℝ := ‖v₁‖
  set r₂ : ℝ := ‖v₂‖
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hv₁_ne
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr hv₂_ne
  set w₁ : ℝ := r₂ * Real.sin b
  set w₂ : ℝ := r₁ * (-Real.sin a)
  have hw₁ : 0 < w₁ := mul_pos hr₂ hsin_b
  have hw₂ : 0 < w₂ := mul_pos hr₁ (neg_pos.mpr hsin_a)
  set w : ℝ := w₁ + w₂
  have hw : 0 < w := add_pos hw₁ hw₂
  let z : ℂ := (w₁ / w) • v₁ + (w₂ / w) • v₂
  have hzP : z ∈ P :=
    hconv hv₁ hv₂ (div_nonneg hw₁.le hw.le) (div_nonneg hw₂.le hw.le)
      (by rw [← add_div, div_self hw.ne'])
  have him : z.im = 0 := by
    simp only [z, _root_.Complex.add_im, _root_.Complex.real_smul, _root_.Complex.mul_im,
      _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, zero_mul, add_zero]
    rw [← _root_.Complex.norm_mul_sin_arg v₁, ← _root_.Complex.norm_mul_sin_arg v₂]
    change (w₁ / w) * (r₁ * Real.sin a) + (w₂ / w) * (r₂ * Real.sin b) = 0
    dsimp [w₁, w₂]
    ring
  have hre : z.re ≤ 0 := by
    simp only [z, _root_.Complex.add_re, _root_.Complex.real_smul, _root_.Complex.mul_re,
      _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, zero_mul, sub_zero]
    rw [← _root_.Complex.norm_mul_cos_arg v₁, ← _root_.Complex.norm_mul_cos_arg v₂]
    have hsin_sub : Real.sin (b - a) ≤ 0 := by
      have h1 : 0 ≤ b - a - Real.pi := by linarith
      have h2 : b - a - Real.pi ≤ Real.pi := by linarith
      have hsin_pi : Real.sin (b - a) = -Real.sin (b - a - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [hsin_pi, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    have hcalc : (w₁ / w) * (r₁ * Real.cos a) + (w₂ / w) * (r₂ * Real.cos b) =
        (r₁ * r₂ / w) * Real.sin (b - a) := by
      rw [Real.sin_sub b a]
      dsimp [w₁, w₂]
      ring
    rw [hcalc]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_pos hr₁ hr₂).le hw.le) hsin_sub
  rcases hslit z hzP with hpos | hne
  · linarith
  · exact hne him

private lemma convex_rotatedCone (u : ℂ) (δ : ℝ) :
    _root_.Convex ℝ {z : ℂ | 0 < (z * starRingEnd ℂ u).re ∧
      -Real.sin δ * (z * starRingEnd ℂ u).re ≤ Real.cos δ * (z * starRingEnd ℂ u).im ∧
      Real.cos δ * (z * starRingEnd ℂ u).im ≤ Real.sin δ * (z * starRingEnd ℂ u).re} := by
  intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht12
  have hmul : (t₁ • z₁ + t₂ • z₂) * starRingEnd ℂ u =
      t₁ • (z₁ * starRingEnd ℂ u) + t₂ • (z₂ * starRingEnd ℂ u) := by
    simp only [_root_.Complex.real_smul]; ring
  rw [mem_ofPred_eq, hmul, _root_.Complex.add_re, _root_.Complex.add_im,
    _root_.Complex.smul_re, _root_.Complex.smul_re, _root_.Complex.smul_im,
    _root_.Complex.smul_im]
  simp only [smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have ht₂_pos : 0 < t₂ := by linarith
      simpa using mul_pos ht₂_pos hz₂.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ht₁_pos hz₁.1) (mul_nonneg ht₂ hz₂.1.le)
  · nlinarith [hz₁.2.1, hz₂.2.1]
  · nlinarith [hz₁.2.2, hz₂.2.2]

private lemma mem_rotatedCone_of_arg_mem_Icc {v : ℂ} (hv_ne : v ≠ 0) {θ₀ δ : ℝ}
    (hδ_lt : δ < Real.pi / 2)
    (hv_ge : θ₀ - δ ≤ v.arg) (hv_le : v.arg ≤ θ₀ + δ) :
    let u : ℂ := _root_.Complex.exp (θ₀ * _root_.Complex.I)
    0 < (v * starRingEnd ℂ u).re ∧
      -Real.sin δ * (v * starRingEnd ℂ u).re ≤ Real.cos δ * (v * starRingEnd ℂ u).im ∧
      Real.cos δ * (v * starRingEnd ℂ u).im ≤ Real.sin δ * (v * starRingEnd ℂ u).re := by
  intro u
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set ψ : ℝ := v.arg - θ₀
  have hψ_ge : -δ ≤ ψ := by linarith
  have hψ_le : ψ ≤ δ := by linarith
  have hψ_Ioo : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ_Ioo
  have hprod : v * starRingEnd ℂ u =
      ‖v‖ * (_root_.Complex.cos ψ + _root_.Complex.sin ψ * _root_.Complex.I) := by
    have hconj : starRingEnd ℂ u = _root_.Complex.exp ((-θ₀) * _root_.Complex.I) := by
      dsimp [u]
      rw [← _root_.Complex.exp_conj, map_mul, _root_.Complex.conj_ofReal,
        _root_.Complex.conj_I]
      ring_nf
    calc v * starRingEnd ℂ u
        = (‖v‖ * _root_.Complex.exp (v.arg * _root_.Complex.I)) *
            _root_.Complex.exp ((-θ₀) * _root_.Complex.I) := by
            rw [_root_.Complex.norm_mul_exp_arg_mul_I, hconj]
      _ = ‖v‖ * (_root_.Complex.exp (v.arg * _root_.Complex.I) *
            _root_.Complex.exp ((-θ₀) * _root_.Complex.I)) := by ring
      _ = ‖v‖ * _root_.Complex.exp (ψ * _root_.Complex.I) := by
            rw [← _root_.Complex.exp_add]
            congr 2
            dsimp [ψ]
            push_cast
            ring
      _ = ‖v‖ * (_root_.Complex.cos ψ + _root_.Complex.sin ψ * _root_.Complex.I) := by
            rw [_root_.Complex.exp_mul_I]
  have hre_eq : (v * starRingEnd ℂ u).re = ‖v‖ * Real.cos ψ := by
    rw [hprod]
    simp [_root_.Complex.cos_ofReal_re, _root_.Complex.sin_ofReal_re]
  have him_eq : (v * starRingEnd ℂ u).im = ‖v‖ * Real.sin ψ := by
    rw [hprod]
    simp [_root_.Complex.cos_ofReal_re, _root_.Complex.sin_ofReal_re]
  have hre_pos : 0 < (v * starRingEnd ℂ u).re := by
    rw [hre_eq]
    exact mul_pos hv_pos hcos_pos
  have hsin_sub : Real.sin (ψ - δ) ≤ 0 := by
    rw [show ψ - δ = -(δ - ψ) by ring, Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_add : 0 ≤ Real.sin (ψ + δ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hsin_sub
  rw [Real.sin_add] at hsin_add
  refine ⟨hre_pos, ?_, ?_⟩
  · rw [hre_eq, him_eq]; nlinarith [hv_pos]
  · rw [hre_eq, him_eq]; nlinarith [hv_pos]

private lemma arg_mem_Icc_of_mem_rotatedCone {z : ℂ} {a b : ℝ}
    (hab : a ≤ b) (ha_gt : -Real.pi < a) (hb_lt : b < Real.pi) (hba_lt : b - a < Real.pi)
    (hz : let θ₀ : ℝ := (a + b) / 2
      let δ : ℝ := (b - a) / 2
      let u : ℂ := _root_.Complex.exp (θ₀ * _root_.Complex.I)
      0 < (z * starRingEnd ℂ u).re ∧
        -Real.sin δ * (z * starRingEnd ℂ u).re ≤ Real.cos δ * (z * starRingEnd ℂ u).im ∧
        Real.cos δ * (z * starRingEnd ℂ u).im ≤ Real.sin δ * (z * starRingEnd ℂ u).re) :
    z.arg ∈ Set.Icc a b := by
  dsimp only at hz
  set θ₀ : ℝ := (a + b) / 2
  set δ : ℝ := (b - a) / 2
  have hθ₀ : θ₀ = (a + b) / 2 := rfl
  have hδ : δ = (b - a) / 2 := rfl
  have hδ_nonneg : 0 ≤ δ := by linarith
  have hδ_lt : δ < Real.pi / 2 := by linarith
  set u : ℂ := _root_.Complex.exp (θ₀ * _root_.Complex.I)
  set w : ℂ := z * starRingEnd ℂ u
  obtain ⟨hw_re, hw_ge, hw_le⟩ := hz
  have hw_ne : w ≠ 0 := fun h0w ↦ by simp [h0w] at hw_re
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_arg_eq : w.arg = Real.arcsin (w.im / ‖w‖) :=
    _root_.Complex.arg_of_re_nonneg hw_re.le
  have habs_lt : |w.im / ‖w‖| < 1 := by
    rw [abs_div, abs_of_pos hw_pos, div_lt_one hw_pos, ← sq_lt_sq₀ (abs_nonneg _) hw_pos.le,
      sq_abs, ← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply, ← sq, ← sq]
    nlinarith [sq_pos_of_pos hw_re]
  have hφ_Ioo : w.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [hw_arg_eq]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp habs_lt).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp habs_lt).2⟩
  have hsin_sub_nonpos : Real.sin (w.arg - δ) ≤ 0 := by
    have hmul : ‖w‖ * Real.sin (w.arg - δ) ≤ 0 := by
      calc ‖w‖ * Real.sin (w.arg - δ)
          = Real.cos δ * (‖w‖ * Real.sin w.arg) - Real.sin δ * (‖w‖ * Real.cos w.arg) := by
              rw [Real.sin_sub]; ring
        _ = Real.cos δ * w.im - Real.sin δ * w.re := by
              rw [_root_.Complex.norm_mul_sin_arg, _root_.Complex.norm_mul_cos_arg]
        _ ≤ 0 := sub_nonpos.mpr hw_le
    exact nonpos_of_mul_nonpos_right hmul hw_pos
  have hsin_add_nonneg : 0 ≤ Real.sin (w.arg + δ) := by
    have hmul : 0 ≤ ‖w‖ * Real.sin (w.arg + δ) := by
      calc 0 ≤ Real.cos δ * w.im + Real.sin δ * w.re := by linarith
        _ = Real.cos δ * (‖w‖ * Real.sin w.arg) + Real.sin δ * (‖w‖ * Real.cos w.arg) := by
              rw [_root_.Complex.norm_mul_sin_arg, _root_.Complex.norm_mul_cos_arg]
        _ = ‖w‖ * Real.sin (w.arg + δ) := by rw [Real.sin_add]; ring
    exact nonneg_of_mul_nonneg_right hmul hw_pos
  have hφ_le : w.arg ≤ δ := by
    by_contra hgt
    push Not at hgt
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := w.arg - δ)
      (by linarith) (by linarith [hφ_Ioo.2])
    linarith
  have hφ_ge : -δ ≤ w.arg := by
    by_contra hlt
    push Not at hlt
    have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := w.arg + δ)
      (by linarith) (by linarith [hφ_Ioo.1])
    linarith
  have hz_eq : z =
      ‖w‖ * (_root_.Complex.cos ↑(w.arg + θ₀) +
        _root_.Complex.sin ↑(w.arg + θ₀) * _root_.Complex.I) := by
    have hu_mul : starRingEnd ℂ u * u = 1 := by
      dsimp [u]
      rw [← _root_.Complex.exp_conj, ← _root_.Complex.exp_add, map_mul,
        _root_.Complex.conj_ofReal, _root_.Complex.conj_I]
      simp
    calc z = z * (starRingEnd ℂ u * u) := by rw [hu_mul, mul_one]
      _ = w * u := by dsimp [w]; ring
      _ = (‖w‖ * _root_.Complex.exp (w.arg * _root_.Complex.I)) *
            _root_.Complex.exp (θ₀ * _root_.Complex.I) := by
          rw [_root_.Complex.norm_mul_exp_arg_mul_I]
      _ = ‖w‖ * _root_.Complex.exp (↑(w.arg + θ₀) * _root_.Complex.I) := by
          rw [mul_assoc, ← _root_.Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = ‖w‖ * (_root_.Complex.cos ↑(w.arg + θ₀) +
            _root_.Complex.sin ↑(w.arg + θ₀) * _root_.Complex.I) := by
          rw [_root_.Complex.exp_mul_I]
  have hθ_ge : a ≤ w.arg + θ₀ := by linarith
  have hθ_le : w.arg + θ₀ ≤ b := by linarith
  have hθ_Ioc : w.arg + θ₀ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hz_arg : z.arg = w.arg + θ₀ := by
    rw [hz_eq]
    exact _root_.Complex.arg_mul_cos_add_sin_mul_I hw_pos hθ_Ioc
  exact hz_arg ▸ ⟨hθ_ge, hθ_le⟩

private lemma arg_mem_Icc_of_polytope {P : Set ℂ} (hP : _root_.Convex.IsPolytope P)
    (h0 : (0 : ℂ) ∉ P) {a b : ℝ} (hab : a ≤ b) (ha_gt : -Real.pi < a) (hb_lt : b < Real.pi)
    (hba_lt : b - a < Real.pi)
    (hvert : ∀ v ∈ P.extremePoints ℝ, a ≤ v.arg ∧ v.arg ≤ b)
    {z : ℂ} (hzP : z ∈ P) : z.arg ∈ Set.Icc a b := by
  set θ₀ : ℝ := (a + b) / 2
  set δ : ℝ := (b - a) / 2
  have hθ₀ : θ₀ = (a + b) / 2 := rfl
  have hδ : δ = (b - a) / 2 := rfl
  set u : ℂ := _root_.Complex.exp (θ₀ * _root_.Complex.I)
  let H : Set ℂ := {z : ℂ | 0 < (z * starRingEnd ℂ u).re ∧
    -Real.sin δ * (z * starRingEnd ℂ u).re ≤ Real.cos δ * (z * starRingEnd ℂ u).im ∧
    Real.cos δ * (z * starRingEnd ℂ u).im ≤ Real.sin δ * (z * starRingEnd ℂ u).re}
  have hEH : P.extremePoints ℝ ⊆ H := by
    intro v hvE
    have hv_ne : v ≠ 0 := fun h0v ↦ h0 (h0v ▸ extremePoints_subset hvE)
    obtain ⟨hva, hvb⟩ := hvert v hvE
    exact mem_rotatedCone_of_arg_mem_Icc hv_ne (by linarith) (by linarith) (by linarith)
  have hPH : P ⊆ H := by
    rw [hP.convexHull_extremePoints]
    exact convexHull_min hEH (convex_rotatedCone u δ)
  exact arg_mem_Icc_of_mem_rotatedCone hab ha_gt hb_lt hba_lt (hPH hzP)

/-- **Slit-plane argument interval of a convex polytope**: if `P ⊆ ℂ` is a nonempty convex
polytope disjoint from `(-∞, 0]` (`0 ∉ P` and `∀ z ∈ P, 0 < z.re ∨ z.im ≠ 0`), then
`Complex.arg '' P` equals
`Set.Icc (sInf (Complex.arg '' (P.extremePoints ℝ))) (sSup (Complex.arg '' (P.extremePoints ℝ)))`.
-/
theorem arg_polytope_eq_Icc_extremePoints {P : Set ℂ}
    (hP : _root_.Convex.IsPolytope P) (hne : P.Nonempty) (h0 : (0 : ℂ) ∉ P)
    (hslit : ∀ z ∈ P, 0 < z.re ∨ z.im ≠ 0) :
    _root_.Complex.arg '' P =
      Set.Icc (sInf (_root_.Complex.arg '' (P.extremePoints ℝ)))
        (sSup (_root_.Complex.arg '' (P.extremePoints ℝ))) := by
  let E : Set ℂ := P.extremePoints ℝ
  have hE_fin : E.Finite := hP.extremePoints_finite
  have hE_ne : E.Nonempty := hP.isCompact.extremePoints_nonempty hne
  have hS_fin : (_root_.Complex.arg '' E).Finite := hE_fin.image _root_.Complex.arg
  have hS_ne : (_root_.Complex.arg '' E).Nonempty := hE_ne.image _root_.Complex.arg
  set a : ℝ := sInf (_root_.Complex.arg '' E)
  set b : ℝ := sSup (_root_.Complex.arg '' E)
  obtain ⟨v₁, hv₁E, hv₁_arg⟩ : ∃ v₁ ∈ E, v₁.arg = a := hS_fin.isCompact.sInf_mem hS_ne
  obtain ⟨v₂, hv₂E, hv₂_arg⟩ : ∃ v₂ ∈ E, v₂.arg = b := hS_fin.isCompact.sSup_mem hS_ne
  have hv₁P : v₁ ∈ P := extremePoints_subset hv₁E
  have hv₂P : v₂ ∈ P := extremePoints_subset hv₂E
  have hab : a ≤ b := le_csSup hS_fin.bddAbove (hv₁_arg ▸ ⟨v₁, hv₁E, rfl⟩)
  obtain ⟨ha_gt, _⟩ := arg_mem_Ioo_of_mem_slitPlane (hslit v₁ hv₁P)
  obtain ⟨_, hb_lt⟩ := arg_mem_Ioo_of_mem_slitPlane (hslit v₂ hv₂P)
  have hba_lt : b - a < Real.pi := by
    rw [← hv₁_arg, ← hv₂_arg]
    exact arg_sub_lt_pi_of_convex_slitPlane hP.convex hslit hv₁P hv₂P
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hzP, rfl⟩
    exact arg_mem_Icc_of_polytope hP h0 hab (hv₁_arg ▸ ha_gt) (hv₂_arg ▸ hb_lt) hba_lt
      (fun v hvE ↦ ⟨csInf_le hS_fin.bddBelow ⟨v, hvE, rfl⟩,
        le_csSup hS_fin.bddAbove ⟨v, hvE, rfl⟩⟩) hzP
  · intro θ hθ
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • v₁ + t • v₂
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_maps : Set.MapsTo γ (Set.Icc 0 1) _root_.Complex.slitPlane := by
      intro t ht
      have htP : γ t ∈ P :=
        hP.convex hv₁P hv₂P (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      exact _root_.Complex.mem_slitPlane_iff.mpr (hslit (γ t) htP)
    have harg_cont : ContinuousOn (_root_.Complex.arg ∘ γ) (Set.Icc 0 1) :=
      _root_.Complex.continuousOn_arg.comp hγ_cont.continuousOn hγ_maps
    have hconn : IsPreconnected ((_root_.Complex.arg ∘ γ) '' Set.Icc 0 1) :=
      isPreconnected_Icc.image (_root_.Complex.arg ∘ γ) harg_cont
    have h0_mem : a ∈ (_root_.Complex.arg ∘ γ) '' Set.Icc 0 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, hv₁_arg]⟩
    have h1_mem : b ∈ (_root_.Complex.arg ∘ γ) '' Set.Icc 0 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ, hv₂_arg]⟩
    obtain ⟨t, ht, rfl⟩ := hconn.Icc_subset h0_mem h1_mem hθ
    exact ⟨γ t, hP.convex hv₁P hv₂P (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t), rfl⟩

end Complex

/-! ### 4. Concrete sharpness witnesses in `ℝ²` and `ℂ` -/

section Witnesses

private lemma extremePoints_segment_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hxy : x ≠ y) :
    (segment ℝ x y).extremePoints ℝ = {x, y} := by
  refine Subset.antisymm (by rw [← convexHull_pair]; exact extremePoints_convexHull_subset) ?_
  have hleft (u v : E) (huv : u ≠ v) : u ∈ (segment ℝ u v).extremePoints ℝ := by
    refine ⟨left_mem_segment ℝ u v, fun a ha b hb hab ↦ ?_⟩
    rw [segment_eq_image ℝ u v] at ha hb
    obtain ⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩ := ha
    obtain ⟨s₂, ⟨hs₂0, hs₂1⟩, rfl⟩ := hb
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hmix⟩ := hab
    have hzero : (t₁ * s₁ + t₂ * s₂) • (v - u) = 0 := by
      have h1 : t₁ • ((1 - s₁) • u + s₁ • v) + t₂ • ((1 - s₂) • u + s₂ • v) =
          (t₁ + t₂) • u + (t₁ * s₁ + t₂ * s₂) • (v - u) := by module
      rw [h1, ht12, one_smul] at hmix
      exact add_eq_left.mp hmix
    have hcoeff : t₁ * s₁ + t₂ * s₂ = 0 :=
      (smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr huv.symm)
    have hs₁_eq : s₁ = 0 := by nlinarith
    simp [hs₁_eq]
  intro z hz
  rcases hz with hzx | hzy
  · rw [hzx]
    exact hleft x y hxy
  · rw [mem_singleton_iff.mp hzy, segment_symm ℝ x y]
    exact hleft y x hxy.symm

private lemma extremePoints_Icc_zero_one :
    (Icc (0 : ℝ) 1).extremePoints ℝ = {0, 1} := by
  rw [← segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
  exact extremePoints_segment_of_ne zero_ne_one

private lemma ncard_extremePoints_add_segments_eq_four
    {E : Type*} [AddCommGroup E] [Module ℝ E] (e : (ℝ × ℝ) ≃ₗ[ℝ] E) {u v : E}
    (hu : e (1, 0) = u) (hv : e (0, 1) = v) :
    ((segment ℝ 0 u + segment ℝ 0 v).extremePoints ℝ).ncard = 4 := by
  have he (a b : ℝ) : e (a, b) = a • u + b • v := by
    rw [show (a, b) = a • (1, 0) + b • (0, 1) by ext <;> simp, map_add, map_smul, map_smul,
      hu, hv]
  have himg : segment ℝ 0 u + segment ℝ 0 v = e '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_add, segment_eq_image, Set.mem_image, Set.mem_prod, Prod.exists,
      smul_zero, zero_add]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, he a b⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨a • u, ⟨a, ha, rfl⟩, b • v, ⟨b, hb, rfl⟩, (he a b).symm⟩
  rw [himg, ← image_extremePoints e, extremePoints_prod, extremePoints_Icc_zero_one,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_prod, Set.ncard_pair zero_ne_one]

private lemma segment_zero_add_self {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    segment ℝ 0 v + segment ℝ 0 v = segment ℝ 0 ((2 : ℝ) • v) := by
  ext x
  simp only [Set.mem_add, segment_eq_image, Set.mem_image, Set.mem_Icc, smul_zero, zero_add]
  constructor
  · rintro ⟨_, ⟨a, ⟨ha0, ha1⟩, rfl⟩, _, ⟨b, ⟨hb0, hb1⟩, rfl⟩, rfl⟩
    exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by module⟩
  · rintro ⟨c, ⟨hc0, hc1⟩, rfl⟩
    exact ⟨c • v, ⟨c, ⟨hc0, hc1⟩, rfl⟩, c • v, ⟨c, ⟨hc0, hc1⟩, rfl⟩, by module⟩

namespace Convex

private noncomputable def euclideanTwoProdEquiv :
    (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv p := by ext <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

/-- **Concrete equality witness in `EuclideanSpace ℝ (Fin 2)`**: the orthogonal unit segments
`segment ℝ 0 e₀` and `segment ℝ 0 e₁` each have `2` extreme points, and their Minkowski sum (the
unit square) has `4 = 2 + 2` extreme points. -/
theorem ncard_extremePoints_orthogonal_segments_add_euclidean_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ((segment ℝ 0 e₀).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ 0 e₁).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ 0 e₀ + segment ℝ 0 e₁).extremePoints ℝ).ncard = 4 := by
  intro e₀ e₁
  have he₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0) h
    simp [e₀] at this
  have he₁ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 1) h
    simp [e₁] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [extremePoints_segment_of_ne he₀, Set.ncard_pair he₀]
  · rw [extremePoints_segment_of_ne he₁, Set.ncard_pair he₁]
  · refine ncard_extremePoints_add_segments_eq_four euclideanTwoProdEquiv ?_ ?_
    · ext i; fin_cases i <;> simp [euclideanTwoProdEquiv, e₀]
    · ext i; fin_cases i <;> simp [euclideanTwoProdEquiv, e₁]

/-- **Concrete strict-inequality witness in `EuclideanSpace ℝ (Fin 2)`**: the parallel unit
segments `segment ℝ 0 e₀` and `segment ℝ 0 e₀` each have `2` extreme points, whereas their Minkowski
sum `segment ℝ 0 (2 • e₀)` has `2 < 2 + 2 = 4` extreme points. -/
theorem ncard_extremePoints_parallel_segments_add_euclidean_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ((segment ℝ 0 e₀).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ 0 e₀ + segment ℝ 0 e₀).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ 0 e₀ + segment ℝ 0 e₀).extremePoints ℝ).ncard <
        ((segment ℝ 0 e₀).extremePoints ℝ).ncard + ((segment ℝ 0 e₀).extremePoints ℝ).ncard := by
  intro e₀
  have he₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0) h
    simp [e₀] at this
  have h2e₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ (2 : ℝ) • e₀ := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0) h
    simp [e₀] at this
  have hcard1 : ((segment ℝ 0 e₀).extremePoints ℝ).ncard = 2 := by
    rw [extremePoints_segment_of_ne he₀, Set.ncard_pair he₀]
  have hcard2 : ((segment ℝ 0 e₀ + segment ℝ 0 e₀).extremePoints ℝ).ncard = 2 := by
    rw [segment_zero_add_self, extremePoints_segment_of_ne h2e₀, Set.ncard_pair h2e₀]
  exact ⟨hcard1, hcard2, by omega⟩

end Convex

namespace Complex

private noncomputable def complexProdEquiv : (ℝ × ℝ) ≃ₗ[ℝ] ℂ where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re, z.im)
  left_inv p := by ext <;> rfl
  right_inv z := by apply _root_.Complex.ext <;> rfl
  map_add' p q := by apply _root_.Complex.ext <;> simp
  map_smul' r p := by apply _root_.Complex.ext <;> simp

/-- **Concrete equality witness in `ℂ`**: the orthogonal unit segments `segment ℝ (0 : ℂ) 1` and
`segment ℝ (0 : ℂ) Complex.I` each have `2` extreme points, and their Minkowski sum (the unit
square) has `4 = 2 + 2` extreme points. -/
theorem ncard_extremePoints_orthogonal_segments_add_complex :
    ((segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ (0 : ℂ) _root_.Complex.I).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ (0 : ℂ) 1 + segment ℝ (0 : ℂ) _root_.Complex.I).extremePoints ℝ).ncard = 4 := by
  have h1 : (0 : ℂ) ≠ 1 := zero_ne_one
  have hI : (0 : ℂ) ≠ _root_.Complex.I := _root_.Complex.I_ne_zero.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [extremePoints_segment_of_ne h1, Set.ncard_pair h1]
  · rw [extremePoints_segment_of_ne hI, Set.ncard_pair hI]
  · refine ncard_extremePoints_add_segments_eq_four complexProdEquiv ?_ ?_
    · apply _root_.Complex.ext <;> simp [complexProdEquiv]
    · apply _root_.Complex.ext <;> simp [complexProdEquiv]

/-- **Concrete strict-inequality witness in `ℂ`**: the parallel unit segments `segment ℝ (0 : ℂ) 1`
and `segment ℝ (0 : ℂ) 1` each have `2` extreme points, whereas their Minkowski sum
`segment ℝ (0 : ℂ) 2` has `2 < 2 + 2 = 4` extreme points. -/
theorem ncard_extremePoints_parallel_segments_add_complex :
    ((segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ (0 : ℂ) 1 + segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard = 2 ∧
      ((segment ℝ (0 : ℂ) 1 + segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard <
        ((segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard +
          ((segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard := by
  have h1 : (0 : ℂ) ≠ 1 := zero_ne_one
  have h2 : (0 : ℂ) ≠ 2 := by norm_num
  have hcard1 : ((segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard = 2 := by
    rw [extremePoints_segment_of_ne h1, Set.ncard_pair h1]
  have hcard2 : ((segment ℝ (0 : ℂ) 1 + segment ℝ (0 : ℂ) 1).extremePoints ℝ).ncard = 2 := by
    rw [segment_zero_add_self, show (2 : ℝ) • (1 : ℂ) = 2 by simp [_root_.Complex.real_smul],
      extremePoints_segment_of_ne h2, Set.ncard_pair h2]
  exact ⟨hcard1, hcard2, by omega⟩

end Complex

end Witnesses
