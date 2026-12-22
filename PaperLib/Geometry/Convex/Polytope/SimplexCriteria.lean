module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Combinatorial Simplex Criteria and Concrete Polytope Witnesses

Combinatorial characterizations of full-dimensional simplices among convex polytopes in
finite-dimensional real normed and inner product spaces, together with concrete witnesses on
`TauCeti.fullSimplex` and `Convex.symmUnitCube`:

- **Vertex-count and facet-count characterizations**: `Convex.isSimplex_iff_ncard_extremePoints`,
  `Convex.isSimplex_iff_ncard_facets`.
- **Pairwise ridge-sharing criterion**
  (`Convex.isSimplex_of_isSimplicialPolytope_of_card_inter_facets`): a full-dimensional simplicial
  polytope whose distinct facets share at least $\dim E - 1$ vertices is a simplex.
- **Planar pairwise-intersecting-facets criterion**
  (`Convex.isSimplex_of_pairwise_facet_inter_nonempty_finrank_two`): in dimension $2$, a polytope
  with nonempty interior whose facets pairwise meet is a triangle.
- **Grünbaum–Ziegler simple-and-simplicial theorem**
  (`Convex.IsSimplePolytope.isSimplex_of_isSimplicialPolytope`): in dimension $\ne 2$, a polytope
  with nonempty interior that is both simple and simplicial is a simplex.
- **Concrete and sharpness witnesses**: `TauCeti.fullSimplex n`, `Convex.symmUnitCube 2` (simple and
  simplicial yet not a simplex), and `Convex.symmUnitCube 3` (simple and not simplicial).

## Main declarations

- `Convex.isSimplex_iff_ncard_extremePoints`, `Convex.isSimplex_iff_ncard_facets`
- `Convex.isSimplex_of_isSimplicialPolytope_of_card_inter_facets`
- `Convex.isSimplex_of_pairwise_facet_inter_nonempty_finrank_two`
- `Convex.IsSimplePolytope.isSimplex_of_isSimplicialPolytope`
- `Convex.isSimplicialPolytope_fullSimplex`, `Convex.isSimplePolytope_fullSimplex`
- `Convex.isSimplePolytope_symmUnitCube_two`, `Convex.isSimplicialPolytope_symmUnitCube_two`,
  `Convex.not_isSimplex_symmUnitCube_two`
- `Convex.isSimplePolytope_symmUnitCube_three`,
  `Convex.not_isSimplicialPolytope_symmUnitCube_three`
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Private affine and 1-dimensional helpers -/

section Helpers

private lemma exists_sdiff_singleton_of_ncard {α : Type*} {A B : Set α} (hBA : B ⊆ A)
    (hfin : A.Finite) (hcard : B.ncard + 1 = A.ncard) : ∃ x ∈ A, B = A \ {x} := by
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hBA hfin
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (by omega : (A \ B).ncard = 1)
  refine ⟨x, (show x ∈ A \ B from hx ▸ mem_singleton x).1, Set.ext fun y ↦ ?_⟩
  simp only [Set.mem_sdiff, mem_singleton_iff]
  exact ⟨fun hy ↦ ⟨hBA hy, fun hyx ↦ (show y ∈ A \ B from hx ▸ hyx ▸ mem_singleton x).2 hy⟩,
    fun ⟨hyA, hyne⟩ ↦ by_contra fun hnot ↦
      hyne (mem_singleton_iff.mp (hx ▸ (⟨hyA, hnot⟩ : y ∈ A \ B)))⟩

private lemma vadd_interior_nonempty {E : Type*} [NormedAddCommGroup E] {P : Set E} {p : E}
    (hp : p ∈ interior P) : (0 : E) ∈ interior ((-p) +ᵥ P) := by
  have h : (-p) +ᵥ p ∈ (-p) +ᵥ interior P := vadd_mem_vadd_set hp
  rw [vadd_eq_add, neg_add_cancel] at h; rwa [interior_vadd]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma vectorSpan_eq_top_of_interior_nonempty {K : Set E} (hK : (interior K).Nonempty) :
    vectorSpan ℝ K = ⊤ := by
  rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hK).symm.le.trans
    (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top]

private lemma finrank_vectorSpan_of_interior_nonempty {K : Set E} (hK : (interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
  rw [vectorSpan_eq_top_of_interior_nonempty hK, finrank_top]

private lemma vectorSpan_extremePoints_eq {P : Set E} (hP : IsPolytope P) :
    vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
  nth_rw 2 [hP.convexHull_extremePoints]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

private lemma finrank_vectorSpan_add_one_le_ncard_extremePoints {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin := hP.extremePoints_finite
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, h, convexHull_empty])
  have hfin_ne : hfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) hfin.toFinset
    (Nat.sub_add_cancel hfin_ne.card_pos).symm
  rw [Finset.coe_image, Set.image_id, hfin.coe_toFinset, vectorSpan_extremePoints_eq hP] at hle
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.le_of_pred_lt (Nat.lt_of_le_of_lt hle (Nat.pred_lt hfin_ne.card_pos.ne'))

private lemma eq_or_eq_of_mem_extremePoints_finrank_le_one [FiniteDimensional ℝ E]
    {S : Set E} (hdim : Module.finrank ℝ (vectorSpan ℝ S) ≤ 1) {v₁ v₂ w : E}
    (hv₁ : v₁ ∈ S.extremePoints ℝ) (hv₂ : v₂ ∈ S.extremePoints ℝ) (hw : w ∈ S.extremePoints ℝ)
    (h12 : v₁ ≠ v₂) : w = v₁ ∨ w = v₂ := by
  by_contra hne; push Not at hne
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
    rw [hw_eq]; have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt.ne'
    have hc2 : (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 := by ring
    calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
        = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
      _ = v₁ := by rw [hc1, hc2]; simp
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · exact hne.1 (hw.2 hv₁.1 hv₂.1
        ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t, by rw [hw_eq]; module⟩).symm
    · refine h12 (hv₂.2 hv₁.1 hw.1 ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ ht_gt1),
        inv_pos.mpr ht_pos, sub_add_cancel 1 t⁻¹, ?_⟩)
      rw [hw_eq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ ht_pos.ne']; module

private lemma ncard_extremePoints_le_two_of_finrank_le_one [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P) (hdim : Module.finrank ℝ (vectorSpan ℝ P) ≤ 1) :
    (P.extremePoints ℝ).ncard ≤ 2 := by
  classical
  by_contra hgt; push Not at hgt; have hfin := hP.extremePoints_finite
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ hfin.toFinset.card by rwa [Set.ncard_eq_toFinset_card _ hfin] at hgt)
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have hmem {x : E} (hx : x ∈ ({v₁, v₂, v₃} : Finset E)) : x ∈ P.extremePoints ℝ :=
    hfin.mem_toFinset.mp (hs_sub (hs_eq ▸ hx))
  exact (eq_or_eq_of_mem_extremePoints_finrank_le_one hdim (hmem (by simp)) (hmem (by simp))
    (hmem (by simp)) h12).elim (fun h ↦ h13 h.symm) (fun h ↦ h23 h.symm)

private lemma eq_of_isFacet_subset [FiniteDimensional ℝ E] {P F₁ F₂ : Set E}
    (hP : IsPolytope P) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hsub : F₁ ⊆ F₂) :
    F₁ = F₂ := by
  by_contra hne
  have hdisj : Disjoint (intrinsicInterior ℝ F₁) (intrinsicInterior ℝ F₂) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hexp : IsExposed ℝ F₂ F₁ := by
      simpa [Set.inter_eq_left.mpr hsub] using hF₁.isFace.inter_of_subset hF₂.isFace.subset
    exact hne (hexp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hx1) hx2)
  have hlt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hF₁.isFace.convex hP.convex) hF₁.nonempty hsub hdisj
  have h1 := hF₁.finrank_vectorSpan; have h2 := hF₂.finrank_vectorSpan; omega

private lemma mem_extremePoints_iff_isFace_singleton [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P) {v : E} :
    v ∈ P.extremePoints ℝ ↔ IsFace P {v} := by
  rw [hP.isFace_iff_isExtreme (convex_singleton v), isExtreme_singleton]

private lemma isPolytope_vadd {v : E} {P : Set E} (hP : IsPolytope P) : IsPolytope (v +ᵥ P) := by
  classical
  obtain ⟨S, rfl⟩ := hP; refine ⟨S.image (v + ·), ?_⟩
  rw [Finset.coe_image, show (fun x : E ↦ v + x) '' (S : Set E) = v +ᵥ (S : Set E) by
    ext x; simp only [mem_image, mem_vadd_set, vadd_eq_add], convexHull_vadd]

private lemma affineEquiv_image_extremePoints' {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (e : F ≃ᵃ[ℝ] G) (s : Set F) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : F, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private lemma extremePoints_vadd (v : E) (S : Set E) :
    (v +ᵥ S).extremePoints ℝ = v +ᵥ (S.extremePoints ℝ) := by
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ v
  have himg (T : Set E) : (e : E → E) '' T = v +ᵥ T := by
    ext x; simp only [Set.mem_image, e, AffineEquiv.vaddConst_apply, vadd_eq_add, mem_vadd_set]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm v y).trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm y v).trans hyx⟩⟩
  rw [← himg S, ← himg (S.extremePoints ℝ), affineEquiv_image_extremePoints']

private lemma ncard_facets_vadd (v : E) (P : Set E) :
    {F : Set E | IsFacet (v +ᵥ P) F}.ncard = {F : Set E | IsFacet P F}.ncard := by
  have hbij : {F : Set E | IsFacet (v +ᵥ P) F} =
      (fun F : Set E ↦ v +ᵥ F) '' {F : Set E | IsFacet P F} := by
    ext F; simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun hF ↦ ⟨(-v) +ᵥ F, by simpa [vadd_vadd] using (isFacet_vadd (-v) (v +ᵥ P) F).mpr hF,
      by simp [vadd_vadd]⟩, fun ⟨G, hG, hGF⟩ ↦ hGF ▸ (isFacet_vadd v P G).mpr hG⟩
  rw [hbij, Set.ncard_image_of_injective _ fun A B hAB ↦ by
    simpa [vadd_vadd] using congrArg ((-v) +ᵥ ·) hAB]

private lemma mem_extremePoints_inter_of_isFace {P A B : Set E}
    (hA : IsFace P A) (hB : IsFace P B) :
    (A ∩ B).extremePoints ℝ = A.extremePoints ℝ ∩ B.extremePoints ℝ := by
  rw [(hA.inter hB).extremePoints_eq, hA.extremePoints_eq, hB.extremePoints_eq]; ext x
  exact ⟨fun ⟨hxP, hxA, hxB⟩ ↦ ⟨⟨hxP, hxA⟩, ⟨hxP, hxB⟩⟩,
    fun ⟨⟨hxP, hxA⟩, ⟨_, hxB⟩⟩ ↦ ⟨hxP, hxA, hxB⟩⟩

end Helpers

/-! ### 2. Vertex-count and facet-count characterizations of simplices -/

/-- **Vertex-count characterization of simplices**: a full-dimensional convex polytope `P` (with
`(interior P).Nonempty`) is a simplex if and only if it has
`Module.finrank ℝ (vectorSpan ℝ P) + 1` extreme points. -/
theorem isSimplex_iff_ncard_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) (hPint : (interior P).Nonempty) :
    IsSimplex P ↔ (P.extremePoints ℝ).ncard = Module.finrank ℝ (vectorSpan ℝ P) + 1 := by
  classical
  have hfin := hP.extremePoints_finite
  have hfd : FiniteDimensional ℝ E := by
    have htop : vectorSpan ℝ (P.extremePoints ℝ) = ⊤ := by
      rw [vectorSpan_extremePoints_eq hP]
      exact vectorSpan_eq_top_of_interior_nonempty hPint
    have hfg : (⊤ : Submodule ℝ E).FG := by
      rw [← htop, vectorSpan_def]
      exact Submodule.fg_span (hfin.vsub hfin)
    exact Module.finite_def.mpr hfg
  rw [isSimplex_iff_of_finiteDimensional, finrank_vectorSpan_of_interior_nonempty hPint]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · rw [hs, extremePoints_closedSimplex s, Set.ncard_range_of_injective s.independent.injective,
      Nat.card_fin]
  · have hV : hfin.toFinset.card = Module.finrank ℝ E + 1 := by
      rwa [Set.ncard_eq_toFinset_card _ hfin] at hcard
    let e := (finCongr hV.symm).trans hfin.toFinset.equivFin.symm
    let p : Fin (Module.finrank ℝ E + 1) → E := fun i ↦ (e i).val
    have hrange : Set.range p = P.extremePoints ℝ := by
      rw [← hfin.coe_toFinset]; ext x; simp only [Set.mem_range, Finset.mem_coe, p]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    exact ⟨⟨p, by rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin _),
      hrange, vectorSpan_extremePoints_eq hP, finrank_vectorSpan_of_interior_nonempty hPint]⟩,
      by rw [Affine.Simplex.closedSimplex_def, hrange, ← hP.convexHull_extremePoints]⟩

section PolarCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma dual_vert_spec [Nontrivial E] {Q : Set E} (hQ : IsPolytope Q)
    (h0Q : (0 : E) ∈ interior Q) {w : E}
    (hw : w ∈ (InnerProductSpace.oneSidedPolar Q).extremePoints ℝ) :
    IsFacet Q (dualFace Q {w}) ∧
      dualFace (InnerProductSpace.oneSidedPolar Q) (dualFace Q {w}) = {w} := by
  obtain ⟨hQ'_poly, h0Q', hQ''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hQ h0Q
  have h1 := isFacet_dualFace_singleton_of_mem_extremePoints hQ'_poly h0Q' hw
  have h2 := dualFace_dualFace_of_zero_mem_interior hQ'_poly h0Q'
    ((mem_extremePoints_iff_isFace_singleton hQ'_poly).mp hw)
  rw [hQ''] at h1 h2; exact ⟨h1, h2⟩

private lemma ncard_facets_eq_ncard_extremePoints_oneSidedPolar [Nontrivial E]
    {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    {F : Set E | IsFacet P F}.ncard =
      ((InnerProductSpace.oneSidedPolar P).extremePoints ℝ).ncard := by
  let P' := InnerProductSpace.oneSidedPolar P
  have hbij : {F : Set E | IsFacet P F} = (fun w : E ↦ dualFace P {w}) '' (P'.extremePoints ℝ) := by
    ext F; simp only [mem_ofPred_eq, mem_image]; refine ⟨fun hF ↦ ?_, fun ⟨w, hw, hwF⟩ ↦ ?_⟩
    · obtain ⟨w, hw, hw_eq⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF
      exact ⟨w, hw, by rw [← dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace, hw_eq]⟩
    · exact hwF ▸ (dual_vert_spec hP h0 hw).1
  have hinj : Set.InjOn (fun w : E ↦ dualFace P {w}) (P'.extremePoints ℝ) :=
    fun w₁ hw₁ w₂ hw₂ heq ↦ singleton_eq_singleton_iff.mp
      (((dual_vert_spec hP h0 hw₁).2).symm.trans
        ((congrArg (dualFace P') heq).trans (dual_vert_spec hP h0 hw₂).2))
  rw [hbij, hinj.ncard_image]

private lemma ncard_facets_of_isSimplex [Nontrivial E] {Q : Set E} (hQ : IsSimplex Q) :
    {F : Set E | IsFacet Q F}.ncard = Module.finrank ℝ E + 1 := by
  have hpoly := IsSimplex.isPolytope hQ; have hsimple := IsSimplex.isSimplePolytope hQ
  have hdimQ := finrank_vectorSpan_of_interior_nonempty hQ.nonempty_interior
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hQ
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hv0 : s.points 0 ∈ s.closedSimplex.extremePoints ℝ := by
    rw [extremePoints_closedSimplex s]; exact ⟨0, rfl⟩
  have hdeg := hsimple.2 (s.points 0) hv0; rw [hdimQ] at hdeg
  let F₀ : Set E := convexHull ℝ (s.points '' ({(0 : Fin (Module.finrank ℝ E + 1))}ᶜ : Set _))
  have hface := (isFace_closedSimplex_iff s).mpr ⟨{0}ᶜ, rfl⟩
  have hnot : s.points 0 ∉ F₀ := fun hmem ↦ by
    obtain ⟨m, hm, hm0⟩ := extremePoints_convexHull_subset (by
      rw [hface.extremePoints_eq]; exact ⟨hv0, hmem⟩ : s.points 0 ∈ F₀.extremePoints ℝ)
    exact hm (s.independent.injective hm0)
  have hF₀_fac : IsFacet s.closedSimplex F₀ := by
    rw [isFacet_iff_finrank_vectorSpan, hdimQ]
    let i₁ : Fin (Module.finrank ℝ E + 1) := ⟨1, by omega⟩
    refine ⟨hface, ⟨s.points i₁, subset_convexHull ℝ _ ⟨i₁, fun h ↦ by simp [i₁, Fin.ext_iff] at h,
      rfl⟩⟩, ?_⟩
    let g : {i : Fin (Module.finrank ℝ E + 1) // i ≠ 0} → E :=
      s.points ∘ Function.Embedding.subtype _
    have hrange : Set.range g = s.points '' ({0}ᶜ : Set _) := by ext x; simp [g]
    have hcard : Fintype.card {i : Fin (Module.finrank ℝ E + 1) // i ≠ 0} =
        (Module.finrank ℝ E - 1) + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp; omega
    have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range g)) = Module.finrank ℝ E - 1 :=
      (s.independent.comp_embedding (Function.Embedding.subtype _)).finrank_vectorSpan hcard
    dsimp [F₀]; rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, ← hrange]
    omega
  have hall : {F : Set E | IsFacet s.closedSimplex F} =
      insert F₀ {F : Set E | IsFacet s.closedSimplex F ∧ s.points 0 ∈ F} := by
    ext F; simp only [mem_ofPred_eq, mem_insert_iff]
    refine ⟨fun hF ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hF₀_fac) And.left⟩
    by_cases h0F : s.points 0 ∈ F
    · exact Or.inr ⟨hF, h0F⟩
    · left; refine eq_of_isFacet_subset hpoly hF hF₀_fac ?_
      obtain ⟨I, rfl⟩ := (isFace_closedSimplex_iff s).mp hF.isFace
      exact convexHull_mono (Set.image_mono fun k hk hk0 ↦ h0F (subset_convexHull ℝ _
        ⟨0, mem_singleton_iff.mp hk0 ▸ hk, rfl⟩))
  have hnotMem : F₀ ∉ {F : Set E | IsFacet s.closedSimplex F ∧ s.points 0 ∈ F} := fun h ↦ hnot h.2
  have hfin_set : {F : Set E | IsFacet s.closedSimplex F ∧ s.points 0 ∈ F}.Finite :=
    hpoly.finite_facets.subset fun _ h ↦ h.1
  rw [hall, Set.ncard_insert_of_notMem hnotMem hfin_set, hdeg]

/-- **Facet-count characterization of simplices**: for a convex polytope `P` with nonempty interior
in a nontrivial finite-dimensional real inner product space, `P` is a simplex if and only if it has
`Module.finrank ℝ (vectorSpan ℝ P) + 1` facets. -/
theorem isSimplex_iff_ncard_facets [Nontrivial E] {P : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) :
    IsSimplex P ↔ {F : Set E | IsFacet P F}.ncard = Module.finrank ℝ (vectorSpan ℝ P) + 1 := by
  obtain ⟨p, hp⟩ := hPint; let Q : Set E := (-p) +ᵥ P
  have hQ : IsPolytope Q := isPolytope_vadd hP
  have h0Q : (0 : E) ∈ interior Q := vadd_interior_nonempty hp
  obtain ⟨hQ'_poly, h0Q', hQ''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hQ h0Q
  have hdimQ := finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q⟩
  have hdimQ' := finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q'⟩
  rw [finrank_vectorSpan_of_interior_nonempty ⟨p, hp⟩, ← isSimplex_vadd_iff P (-p),
    ← ncard_facets_vadd (-p) P]
  change IsSimplex Q ↔ {F : Set E | IsFacet Q F}.ncard = Module.finrank ℝ E + 1
  refine ⟨ncard_facets_of_isSimplex, fun hcard ↦ ?_⟩
  have hQ'simp : IsSimplex (InnerProductSpace.oneSidedPolar Q) := by
    rwa [isSimplex_iff_ncard_extremePoints hQ'_poly ⟨0, h0Q'⟩, hdimQ',
      ← ncard_facets_eq_ncard_extremePoints_oneSidedPolar hQ h0Q]
  have hQ''card := ncard_facets_of_isSimplex hQ'simp
  rw [ncard_facets_eq_ncard_extremePoints_oneSidedPolar hQ'_poly h0Q', hQ''] at hQ''card
  rwa [isSimplex_iff_ncard_extremePoints hQ ⟨0, h0Q⟩, hdimQ]

/-! ### 3. Dual ridge-edge correspondence and combinatorial simplex criteria -/

private lemma finrank_vectorSpan_dualFace_inter_le_one
    {P E₁ E₂ : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hE₁ : IsFacet P E₁) {x : E} (hsub_ins : E₁.extremePoints ℝ ⊆ insert x (E₁ ∩ E₂)) :
    Module.finrank ℝ (vectorSpan ℝ (dualFace (InnerProductSpace.oneSidedPolar P) (E₁ ∩ E₂))) ≤
      1 := by
  obtain ⟨x₀, hx₀⟩ := hE₁.nonempty
  obtain ⟨v₁, -, hv₁_eq⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hE₁
  have hv_on_E₁ (y : E) (hy : y ∈ E₁) : ⟪y, v₁⟫ = 1 :=
    (mem_dualFace_iff.mp (hv₁_eq ▸ mem_singleton v₁)).2 y hy
  have hx₀_not : x₀ ∉ vectorSpan ℝ E₁ := fun hmem ↦ by
    have hv_orth : ∀ z ∈ vectorSpan ℝ E₁, ⟪z, v₁⟫ = 0 := fun z hz ↦ by
      rw [vectorSpan_def] at hz
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.mp hy
      rw [vsub_eq_sub, inner_sub_left, hv_on_E₁ a ha, hv_on_E₁ b hb, sub_self]
    linarith [hv_orth x₀ hmem, hv_on_E₁ x₀ hx₀]
  have hx₀_ne : x₀ ≠ 0 := fun h0x ↦ by
    have h1 := hv_on_E₁ x₀ hx₀; rw [h0x, inner_zero_left] at h1; linarith
  have hspan_E₁_ge :
      vectorSpan ℝ E₁ ⊔ Submodule.span ℝ {x₀} ≤ Submodule.span ℝ E₁ := by
    refine sup_le ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr (Submodule.subset_span hx₀)))
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hdisj : Disjoint (vectorSpan ℝ E₁) (Submodule.span ℝ {x₀}) :=
    Submodule.disjoint_span_singleton.mpr fun hmem ↦ False.elim (hx₀_not hmem)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ E₁) (Submodule.span ℝ {x₀})
  have hE₁_dim : Module.finrank ℝ (vectorSpan ℝ E₁) + 1 = Module.finrank ℝ E := by
    rw [← finrank_vectorSpan_of_interior_nonempty ⟨0, h0⟩]; exact hE₁.finrank_vectorSpan
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx₀_ne] at hsum
  have hspan_E₁_dim : Module.finrank ℝ E ≤ Module.finrank ℝ (Submodule.span ℝ E₁) := by
    have := Submodule.finrank_mono hspan_E₁_ge; omega
  have hE₁_le_sup :
      Submodule.span ℝ E₁ ≤ Submodule.span ℝ (E₁ ∩ E₂) ⊔ Submodule.span ℝ {x} := by
    rw [Submodule.span_le]; nth_rw 1 [(hP.of_isFace hE₁.isFace).convexHull_extremePoints]
    refine convexHull_min (fun y hy ↦ ?_) (Submodule.convex _)
    exact (hsub_ins hy).elim (fun hyx ↦ Submodule.mem_sup_right (Submodule.subset_span hyx))
      fun hyI ↦ Submodule.mem_sup_left (Submodule.subset_span hyI)
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (E₁ ∩ E₂)) (Submodule.span ℝ {x})
  have hsing_le : Module.finrank ℝ (Submodule.span ℝ ({x} : Set E)) ≤ 1 := by
    simpa using finrank_span_le_card ({x} : Set E)
  have hmono_sup := Submodule.finrank_mono hE₁_le_sup
  have horth_le : vectorSpan ℝ (dualFace (InnerProductSpace.oneSidedPolar P) (E₁ ∩ E₂)) ≤
      (Submodule.span ℝ (E₁ ∩ E₂))ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    change a -ᵥ b ∈ (Submodule.span ℝ (E₁ ∩ E₂))ᗮ; rw [Submodule.mem_orthogonal]; intro z hz
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [real_inner_smul_left, hu, mul_zero]) hz
    rw [vsub_eq_sub, inner_sub_right, (mem_dualFace_iff.mp ha).2 y hy,
      (mem_dualFace_iff.mp hb).2 y hy, sub_self]
  have h1 := Submodule.finrank_mono horth_le
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (E₁ ∩ E₂)); omega

/-- **Pairwise ridge-sharing criterion for simplicial polytopes**: let `P` be a simplicial
polytope with nonempty interior in a nontrivial finite-dimensional real inner product space. If
every pair of distinct facets `E₁ ≠ E₂` of `P` shares at least `Module.finrank ℝ E - 1` extreme
points, then `P` is a simplex. -/
theorem isSimplex_of_isSimplicialPolytope_of_card_inter_facets [Nontrivial E]
    {P : Set E} (hP : IsSimplicialPolytope P) (hPint : (interior P).Nonempty)
    (hinter : ∀ E₁ E₂ : Set E, IsFacet P E₁ → IsFacet P E₂ → E₁ ≠ E₂ →
      Module.finrank ℝ E - 1 ≤ (E₁.extremePoints ℝ ∩ E₂.extremePoints ℝ).ncard) :
    IsSimplex P := by
  classical
  obtain ⟨p, hp⟩ := hPint; let Q : Set E := (-p) +ᵥ P
  have hQ_simp : IsSimplicialPolytope Q := (isSimplicialPolytope_vadd (-p) P).mpr hP
  have h0Q : (0 : E) ∈ interior Q := vadd_interior_nonempty hp
  have hQ_inter : ∀ F₁ F₂ : Set E, IsFacet Q F₁ → IsFacet Q F₂ → F₁ ≠ F₂ →
      Module.finrank ℝ E - 1 ≤ (F₁.extremePoints ℝ ∩ F₂.extremePoints ℝ).ncard := by
    intro F₁ F₂ hF₁ hF₂ hne
    have hE₁ : IsFacet P (p +ᵥ F₁) := by simpa [Q, vadd_vadd] using (isFacet_vadd p Q F₁).mpr hF₁
    have hE₂ : IsFacet P (p +ᵥ F₂) := by simpa [Q, vadd_vadd] using (isFacet_vadd p Q F₂).mpr hF₂
    have hcard := hinter (p +ᵥ F₁) (p +ᵥ F₂) hE₁ hE₂ fun heq ↦ hne <| by
      simpa [vadd_vadd] using congrArg ((-p) +ᵥ ·) heq
    have htr_inter : (p +ᵥ F₁).extremePoints ℝ ∩ (p +ᵥ F₂).extremePoints ℝ =
        (fun x : E ↦ p + x) '' (F₁.extremePoints ℝ ∩ F₂.extremePoints ℝ) := by
      rw [extremePoints_vadd p F₁, extremePoints_vadd p F₂]
      ext y; simp only [mem_inter_iff, mem_vadd_set, vadd_eq_add, mem_image]
      exact ⟨fun ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩ ↦
          ⟨a, ⟨ha, (add_left_cancel (hay.trans hby.symm)) ▸ hb⟩, hay⟩,
        fun ⟨a, ⟨ha, hb⟩, hay⟩ ↦ ⟨⟨a, ha, hay⟩, ⟨a, hb, hay⟩⟩⟩
    rwa [htr_inter, Set.ncard_image_of_injective _ (add_right_injective p)] at hcard
  suffices hQsimp : IsSimplex Q by rwa [← isSimplex_vadd_iff P (-p)]
  obtain ⟨hQ'_poly, h0Q', -⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hQ_simp.isPolytope h0Q
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ Q) = Module.finrank ℝ E :=
    finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q⟩
  have hdimQ' : Module.finrank ℝ (vectorSpan ℝ (InnerProductSpace.oneSidedPolar Q)) =
      Module.finrank ℝ E := finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q'⟩
  rw [isSimplex_iff_ncard_facets hQ_simp.isPolytope ⟨0, h0Q⟩, hdimQ,
    ncard_facets_eq_ncard_extremePoints_oneSidedPolar hQ_simp.isPolytope h0Q]
  let Q' := InnerProductSpace.oneSidedPolar Q
  change (Q'.extremePoints ℝ).ncard = Module.finrank ℝ E + 1
  have hge : Module.finrank ℝ E + 1 ≤ (Q'.extremePoints ℝ).ncard := by
    rw [← hdimQ']
    exact finrank_vectorSpan_add_one_le_ncard_extremePoints hQ'_poly ⟨0, interior_subset h0Q'⟩
  obtain ⟨v₀, hv₀⟩ : (Q'.extremePoints ℝ).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let E₀ : Set E := dualFace Q {v₀}
  have hfac_dual (w : E) (hw : w ∈ Q'.extremePoints ℝ) :=
    (dual_vert_spec hQ_simp.isPolytope h0Q hw).1
  have hdual_vert (w : E) (hw : w ∈ Q'.extremePoints ℝ) :=
    (dual_vert_spec hQ_simp.isPolytope h0Q hw).2
  have hE₀_fac : IsFacet Q E₀ := hfac_dual v₀ hv₀
  have hE₀_poly : IsPolytope E₀ := hQ_simp.isPolytope.of_isFace hE₀_fac.isFace
  have hE₀_card : (E₀.extremePoints ℝ).ncard = Module.finrank ℝ E := by
    have h1 := hQ_simp.ncard_extremePoints_of_isFacet hE₀_fac
    have h2 := hE₀_fac.finrank_vectorSpan; omega
  have hne_dual {w : E} (hw : w ∈ Q'.extremePoints ℝ \ {v₀}) : E₀ ≠ dualFace Q {w} :=
    fun heq ↦ hw.2 <| mem_singleton_iff.mpr <| (singleton_eq_singleton_iff.mp
      ((hdual_vert v₀ hv₀).symm.trans
        ((congrArg (dualFace Q') heq).trans (hdual_vert w hw.1)))).symm
  have hex_miss : ∀ w ∈ Q'.extremePoints ℝ \ {v₀},
      ∃ x ∈ E₀.extremePoints ℝ,
        E₀.extremePoints ℝ ∩ (dualFace Q {w}).extremePoints ℝ = E₀.extremePoints ℝ \ {x} := by
    intro w hw; let Ew : Set E := dualFace Q {w}
    have hEw_fac : IsFacet Q Ew := hfac_dual w hw.1
    have hne_sub : E₀.extremePoints ℝ ∩ Ew.extremePoints ℝ ≠ E₀.extremePoints ℝ :=
      fun heq ↦ hne_dual hw <| eq_of_isFacet_subset hQ_simp.isPolytope hE₀_fac hEw_fac <| by
        rw [hE₀_poly.convexHull_extremePoints]
        exact convexHull_min (fun x hx ↦ extremePoints_subset ((heq ▸ hx).2))
          (hEw_fac.isFace.convex hQ_simp.isPolytope.convex)
    have hge_inter : Module.finrank ℝ E - 1 ≤ (E₀.extremePoints ℝ ∩ Ew.extremePoints ℝ).ncard :=
      hQ_inter E₀ Ew hE₀_fac hEw_fac (hne_dual hw)
    have hlt_inter : (E₀.extremePoints ℝ ∩ Ew.extremePoints ℝ).ncard <
        (E₀.extremePoints ℝ).ncard := Set.ncard_lt_ncard
      (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hne_sub⟩) hE₀_poly.extremePoints_finite
    exact exists_sdiff_singleton_of_ncard inter_subset_left hE₀_poly.extremePoints_finite
      (by dsimp only [Ew] at hge_inter hlt_inter; omega)
  choose f hf_mem hf_eq using hex_miss
  let g : E → E := fun w ↦ if hw : w ∈ Q'.extremePoints ℝ \ {v₀} then f w hw else 0
  have hmaps : Set.MapsTo g (Q'.extremePoints ℝ \ {v₀}) (E₀.extremePoints ℝ) := fun w hw ↦ by
    simp only [g, hw, ↓reduceDIte]; exact hf_mem w hw
  have hinj : Set.InjOn g (Q'.extremePoints ℝ \ {v₀}) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    simp only [g, hw₁, hw₂, ↓reduceDIte] at heq
    have hEw₁_fac := hfac_dual w₁ hw₁.1; have hEw₂_fac := hfac_dual w₂ hw₂.1
    have hI₁ := hE₀_fac.isFace.inter hEw₁_fac.isFace
    have hI₂ := hE₀_fac.isFace.inter hEw₂_fac.isFace
    have hI_eq : E₀ ∩ dualFace Q {w₁} = E₀ ∩ dualFace Q {w₂} := by
      rw [(hQ_simp.isPolytope.of_isFace hI₁).convexHull_extremePoints,
        (hQ_simp.isPolytope.of_isFace hI₂).convexHull_extremePoints,
        mem_extremePoints_inter_of_isFace hE₀_fac.isFace hEw₁_fac.isFace,
        mem_extremePoints_inter_of_isFace hE₀_fac.isFace hEw₂_fac.isFace,
        hf_eq w₁ hw₁, hf_eq w₂ hw₂, heq]
    have hsub_ins : E₀.extremePoints ℝ ⊆ insert (f w₁ hw₁) (E₀ ∩ dualFace Q {w₁}) := fun y hy ↦ by
      by_cases hyf : y = f w₁ hw₁
      · exact Or.inl hyf
      · have hyI : y ∈ E₀.extremePoints ℝ ∩ (dualFace Q {w₁}).extremePoints ℝ := by
          rw [hf_eq w₁ hw₁]; exact ⟨hy, hyf⟩
        exact Or.inr ⟨extremePoints_subset hyI.1, extremePoints_subset hyI.2⟩
    have hdim_le := finrank_vectorSpan_dualFace_inter_le_one hQ_simp.isPolytope h0Q hE₀_fac hsub_ins
    have hR'_face := isFace_dualFace_of_isPolytope hQ_simp.isPolytope hI₁
    have hv₀_in : v₀ ∈ dualFace Q' E₀ := by rw [hdual_vert v₀ hv₀]; exact mem_singleton v₀
    have hw₁_in : w₁ ∈ dualFace Q' (dualFace Q {w₁}) := by
      rw [hdual_vert w₁ hw₁.1]; exact mem_singleton w₁
    have hw₂_in : w₂ ∈ dualFace Q' (dualFace Q {w₂}) := by
      rw [hdual_vert w₂ hw₂.1]; exact mem_singleton w₂
    have hv₀_ext : v₀ ∈ (dualFace Q' (E₀ ∩ dualFace Q {w₁})).extremePoints ℝ :=
      hR'_face.extremePoints_eq ▸ ⟨hv₀, dualFace_antitone Q' inter_subset_left hv₀_in⟩
    have hw₁_ext : w₁ ∈ (dualFace Q' (E₀ ∩ dualFace Q {w₁})).extremePoints ℝ :=
      hR'_face.extremePoints_eq ▸ ⟨hw₁.1, dualFace_antitone Q' inter_subset_right hw₁_in⟩
    have hw₂_ext : w₂ ∈ (dualFace Q' (E₀ ∩ dualFace Q {w₁})).extremePoints ℝ := by
      have hmem : w₂ ∈ dualFace Q' (E₀ ∩ dualFace Q {w₁}) := by
        rw [hI_eq]; exact dualFace_antitone Q' inter_subset_right hw₂_in
      exact hR'_face.extremePoints_eq ▸ ⟨hw₂.1, hmem⟩
    exact ((eq_or_eq_of_mem_extremePoints_finrank_le_one hdim_le hv₀_ext hw₁_ext hw₂_ext
      (Ne.symm hw₁.2)).resolve_left hw₂.2).symm
  have hle_diff : (Q'.extremePoints ℝ \ {v₀}).ncard ≤ (E₀.extremePoints ℝ).ncard :=
    Set.ncard_le_ncard_of_injOn g hmaps hinj hE₀_poly.extremePoints_finite
  have hadd := Set.ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hv₀)
    hQ'_poly.extremePoints_finite
  rw [Set.ncard_singleton] at hadd; omega

private lemma isSimplicialPolytope_of_finrank_eq_two {P : Set E}
    (hdim : Module.finrank ℝ (vectorSpan ℝ P) = 2) (hP : IsPolytope P) :
    IsSimplicialPolytope P := by
  rw [isSimplicialPolytope_iff_ncard_extremePoints]; refine ⟨hP, fun F hF ↦ ?_⟩
  have hF_dim : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by have := hF.finrank_vectorSpan; omega
  have hge := finrank_vectorSpan_add_one_le_ncard_extremePoints (hP.of_isFace hF.isFace) hF.nonempty
  have hle := ncard_extremePoints_le_two_of_finrank_le_one (hP.of_isFace hF.isFace) (by omega)
  omega

/-- **Planar pairwise-intersecting-facets criterion**: in a 2-dimensional real inner product space,
every convex polytope with nonempty interior whose facets pairwise intersect nonemptily is a
triangle (`Convex.IsSimplex`). -/
theorem isSimplex_of_pairwise_facet_inter_nonempty_finrank_two {P : Set E}
    (hdim : Module.finrank ℝ E = 2) (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hinter : ∀ F₁ F₂ : Set E, IsFacet P F₁ → IsFacet P F₂ → (F₁ ∩ F₂).Nonempty) :
    IsSimplex P := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hsimp := isSimplicialPolytope_of_finrank_eq_two
    (by rw [finrank_vectorSpan_of_interior_nonempty hPint, hdim]) hP
  refine isSimplex_of_isSimplicialPolytope_of_card_inter_facets hsimp hPint fun F₁ F₂ hF₁ hF₂ _ ↦ ?_
  have hI_poly : IsPolytope (F₁ ∩ F₂) := hP.of_isFace (hF₁.isFace.inter hF₂.isFace)
  have hI_ext_ne : ((F₁ ∩ F₂).extremePoints ℝ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact (hinter F₁ F₂ hF₁ hF₂).ne_empty
      (by rw [hI_poly.convexHull_extremePoints, hemp, convexHull_empty])
  have hpos : 0 < (F₁.extremePoints ℝ ∩ F₂.extremePoints ℝ).ncard := by
    rw [← mem_extremePoints_inter_of_isFace hF₁.isFace hF₂.isFace]
    exact (Set.ncard_pos hI_poly.extremePoints_finite).mpr hI_ext_ne
  omega

private lemma isFace_of_eq_closedSimplex {n : ℕ} {A : Set E} {s : Affine.Simplex ℝ E n}
    (hA : A = s.closedSimplex) (I : Set (Fin (n + 1))) :
    IsFace A (convexHull ℝ (s.points '' I)) := by
  subst hA; exact (isFace_closedSimplex_iff s).mpr ⟨I, rfl⟩

private lemma exists_adjacent_facets_of_isSimplicial [Nontrivial E]
    {Q F : Set E} (h0Q : (0 : E) ∈ interior Q) (hQ_simp : IsSimplicialPolytope Q)
    (hF : IsFacet Q F) {f₀ : E} (hf₀_eq : dualFace (InnerProductSpace.oneSidedPolar Q) F = {f₀}) :
    ∃ (g w : E → E), ∀ x ∈ F.extremePoints ℝ,
      g x ∈ (InnerProductSpace.oneSidedPolar Q).extremePoints ℝ ∧ g x ≠ f₀ ∧
      IsFacet Q (dualFace Q {g x}) ∧
      dualFace (InnerProductSpace.oneSidedPolar Q) (dualFace Q {g x}) = {g x} ∧
      convexHull ℝ (F.extremePoints ℝ \ {x}) ⊆ dualFace Q {g x} ∧
      w x ∈ Q.extremePoints ℝ ∧ w x ∉ F.extremePoints ℝ ∧
      (dualFace Q {g x}).extremePoints ℝ = insert (w x) (F.extremePoints ℝ \ {x}) := by
  classical
  let Q' := InnerProductSpace.oneSidedPolar Q
  obtain ⟨hQ'_poly, -, -⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hQ_simp.isPolytope h0Q
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ Q) = Module.finrank ℝ E :=
    finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q⟩
  have hF_poly : IsPolytope F := hQ_simp.isPolytope.of_isFace hF.isFace
  obtain ⟨sF, hFsF⟩ := (isSimplicialPolytope_iff.mp hQ_simp).2 F hF
  have hF_ext_eq : F.extremePoints ℝ = Set.range sF.points := by
    nth_rw 1 [hFsF]; exact extremePoints_closedSimplex sF
  have hF_ext_card : (F.extremePoints ℝ).ncard = Module.finrank ℝ E := by
    have h1 := hQ_simp.ncard_extremePoints_of_isFacet hF; have h2 := hF.finrank_vectorSpan; omega
  have hF_ext_sub : F.extremePoints ℝ ⊆ Q.extremePoints ℝ := by
    rw [hF.isFace.extremePoints_eq]; exact inter_subset_left
  let R : E → Set E := fun x ↦ convexHull ℝ (F.extremePoints ℝ \ {x})
  have hR_isFace_F (x : E) (hx : x ∈ F.extremePoints ℝ) : IsFace F (R x) := by
    obtain ⟨i, rfl⟩ := hF_ext_eq ▸ hx
    have hset : F.extremePoints ℝ \ {sF.points i} = sF.points '' ({i}ᶜ : Set _) := by
      rw [hF_ext_eq]; ext y
      simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_compl_iff]
      exact ⟨fun ⟨⟨j, hj⟩, hne⟩ ↦ ⟨j, fun hji ↦ hne (hji ▸ hj.symm), hj⟩,
        fun ⟨j, hji, hj⟩ ↦ ⟨⟨j, hj⟩, fun h ↦ hji (sF.independent.injective (hj.trans h))⟩⟩
    dsimp [R]; rw [hset]; exact isFace_of_eq_closedSimplex hFsF {i}ᶜ
  have hex : ∀ x ∈ F.extremePoints ℝ, ∃ gx wx : E,
      gx ∈ Q'.extremePoints ℝ ∧ gx ≠ f₀ ∧ IsFacet Q (dualFace Q {gx}) ∧
      dualFace Q' (dualFace Q {gx}) = {gx} ∧ R x ⊆ dualFace Q {gx} ∧
      wx ∈ Q.extremePoints ℝ ∧ wx ∉ F.extremePoints ℝ ∧
      (dualFace Q {gx}).extremePoints ℝ = insert wx (F.extremePoints ℝ \ {x}) := by
    intro x hx
    have hR_face : IsFace Q (R x) := hF.isFace.trans hQ_simp.isPolytope (hR_isFace_F x hx)
    let Rx' := dualFace Q' (R x)
    have hRx'_face : IsFace Q' Rx' := isFace_dualFace_of_isPolytope hQ_simp.isPolytope hR_face
    have hf₀_in : f₀ ∈ Rx' := dualFace_antitone Q'
      (convexHull_min (Set.sdiff_subset.trans extremePoints_subset)
        (hF.isFace.convex hQ_simp.isPolytope.convex)) (hf₀_eq ▸ mem_singleton f₀)
    have hRx'_ne : Rx' ≠ {f₀} := fun heq ↦ by
      have h1 := dualFace_dualFace_of_zero_mem_interior hQ_simp.isPolytope h0Q hR_face
      have h2 := dualFace_dualFace_of_zero_mem_interior hQ_simp.isPolytope h0Q hF.isFace
      change dualFace Q Rx' = R x at h1; rw [heq, ← hf₀_eq, h2] at h1
      have hke : x ∈ (R x).extremePoints ℝ := by
        rw [(hR_isFace_F x hx).extremePoints_eq]; exact ⟨hx, h1 ▸ extremePoints_subset hx⟩
      exact (extremePoints_convexHull_subset hke).2 rfl
    obtain ⟨gx, hgx_Rx', hgx_ne⟩ : ∃ gx ∈ Rx'.extremePoints ℝ, gx ≠ f₀ := by
      by_contra hall; push Not at hall
      refine hRx'_ne (Subset.antisymm ?_ (singleton_subset_iff.mpr hf₀_in))
      rw [(hQ'_poly.of_isFace hRx'_face).convexHull_extremePoints]
      exact (convexHull_mono fun g hg ↦ mem_singleton_iff.mpr (hall g hg)).trans
        (by rw [convexHull_singleton])
    have hgx_ext : gx ∈ Q'.extremePoints ℝ := (hRx'_face.extremePoints_eq ▸ hgx_Rx').1
    have hR_sub : R x ⊆ dualFace Q {gx} := by
      have hrev := dualFace_antitone Q
        (singleton_subset_iff.mpr (hRx'_face.extremePoints_eq ▸ hgx_Rx').2)
      rwa [dualFace_dualFace_of_zero_mem_interior hQ_simp.isPolytope h0Q hR_face] at hrev
    obtain ⟨hG_fac, hdual_g⟩ := dual_vert_spec hQ_simp.isPolytope h0Q hgx_ext
    have hx_not_G : x ∉ dualFace Q {gx} := fun hxG ↦
      hgx_ne <| singleton_eq_singleton_iff.mp <| by
        rw [← hdual_g, ← hf₀_eq]; congr 1
        refine (eq_of_isFacet_subset hQ_simp.isPolytope hF hG_fac ?_).symm
        rw [hF_poly.convexHull_extremePoints]
        refine convexHull_min (fun y hy ↦ ?_) (hG_fac.isFace.convex hQ_simp.isPolytope.convex)
        exact if hyx : y = x then hyx ▸ hxG else hR_sub (subset_convexHull ℝ _ ⟨hy, hyx⟩)
    have hG_poly : IsPolytope (dualFace Q {gx}) := hQ_simp.isPolytope.of_isFace hG_fac.isFace
    have hG_card : ((dualFace Q {gx}).extremePoints ℝ).ncard = Module.finrank ℝ E := by
      have h1 := hQ_simp.ncard_extremePoints_of_isFacet hG_fac; have h2 := hG_fac.finrank_vectorSpan
      omega
    have hsub : F.extremePoints ℝ \ {x} ⊆ (dualFace Q {gx}).extremePoints ℝ :=
      fun y ⟨hyF, hyx⟩ ↦ hG_fac.isFace.extremePoints_eq ▸
        ⟨hF_ext_sub hyF, hR_sub (subset_convexHull ℝ _ ⟨hyF, hyx⟩)⟩
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (singleton_subset_iff.mpr hx) hF_poly.extremePoints_finite
    rw [Set.ncard_singleton, hF_ext_card] at hadd
    obtain ⟨wx, hwx_ext, hdiff_eq⟩ :=
      exists_sdiff_singleton_of_ncard hsub hG_poly.extremePoints_finite (by omega)
    have hw_not_R : wx ∉ F.extremePoints ℝ \ {x} := fun hmem ↦ (hdiff_eq ▸ hmem).2 rfl
    have hwx_not_F : wx ∉ F.extremePoints ℝ := fun hwF ↦
      if hwx : wx = x then hx_not_G (hwx ▸ extremePoints_subset hwx_ext) else hw_not_R ⟨hwF, hwx⟩
    exact ⟨gx, wx, hgx_ext, hgx_ne, hG_fac, hdual_g, hR_sub,
      (hG_fac.isFace.extremePoints_eq ▸ hwx_ext).1, hwx_not_F,
      by rw [hdiff_eq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hwx_ext]⟩
  choose g w hgw using hex
  refine ⟨fun x ↦ if hx : x ∈ F.extremePoints ℝ then g x hx else 0,
    fun x ↦ if hx : x ∈ F.extremePoints ℝ then w x hx else 0, fun x hx ↦ ?_⟩
  simp only [hx, ↓reduceDIte]; exact hgw x hx

private lemma exists_shared_apex_of_isSimple_isSimplicial [Nontrivial E]
    {Q : Set E} (hd3 : 3 ≤ Module.finrank ℝ E) (h0Q : (0 : E) ∈ interior Q)
    (hQ_simple : IsSimplePolytope Q) (hQ_simp : IsSimplicialPolytope Q) :
    ∃ (F : Set E) (G : E → Set E) (w₀ : E),
      IsFacet Q F ∧ w₀ ∈ Q.extremePoints ℝ ∧ w₀ ∉ F.extremePoints ℝ ∧
      (∀ x ∈ F.extremePoints ℝ, IsFacet Q (G x) ∧
        (G x).extremePoints ℝ = insert w₀ (F.extremePoints ℝ \ {x})) := by
  classical
  let Q' := InnerProductSpace.oneSidedPolar Q
  obtain ⟨hQ'_poly, h0Q', hQ''⟩ :=
    isPolytope_oneSidedPolar_of_zero_mem_interior hQ_simp.isPolytope h0Q
  have hQ'_simp : IsSimplicialPolytope Q' :=
    (isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope hQ_simp.isPolytope h0Q).mpr hQ_simple
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ Q) = Module.finrank ℝ E :=
    finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q⟩
  have hdimQ' : Module.finrank ℝ (vectorSpan ℝ (InnerProductSpace.oneSidedPolar Q)) =
      Module.finrank ℝ E := finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q'⟩
  obtain ⟨v_init, hv_init⟩ : (Q.extremePoints ℝ).Nonempty := by
    have := finrank_vectorSpan_add_one_le_ncard_extremePoints
      hQ_simp.isPolytope ⟨0, interior_subset h0Q⟩
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨F, hF, -⟩ := exists_isFacet_superset hQ_simp.isPolytope
    ((mem_extremePoints_iff_isFace_singleton hQ_simp.isPolytope).mp hv_init)
    (singleton_nonempty v_init)
    (fun h ↦ by rw [← h, vectorSpan_singleton, finrank_bot] at hdimQ; omega)
  have hF_poly : IsPolytope F := hQ_simp.isPolytope.of_isFace hF.isFace
  have hF_ext_card : (F.extremePoints ℝ).ncard = Module.finrank ℝ E := by
    have h1 := hQ_simp.ncard_extremePoints_of_isFacet hF; have h2 := hF.finrank_vectorSpan; omega
  have hF_ext_sub : F.extremePoints ℝ ⊆ Q.extremePoints ℝ := by
    rw [hF.isFace.extremePoints_eq]; exact inter_subset_left
  obtain ⟨f₀, hf₀_ext, hf₀_eq⟩ :=
    exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hQ_simp.isPolytope h0Q hF
  obtain ⟨g, w, hgw⟩ := exists_adjacent_facets_of_isSimplicial h0Q hQ_simp hF hf₀_eq
  let G : E → Set E := fun x ↦ dualFace Q {g x}
  have hw_const (x₁ : E) (hx₁ : x₁ ∈ F.extremePoints ℝ)
      (x₂ : E) (hx₂ : x₂ ∈ F.extremePoints ℝ) : w x₁ = w x₂ := by
    by_cases h12 : x₁ = x₂
    · subst h12; rfl
    obtain ⟨-, -, hG₁_fac, hdual_g₁, hR₁_sub, hw₁_Q, hw₁_not_F, hG₁_ext_eq⟩ := hgw x₁ hx₁
    obtain ⟨hg₂_ext, hg₂_ne, hG₂_fac, -, hR₂_sub, -, -, hG₂_ext_eq⟩ := hgw x₂ hx₂
    obtain ⟨z, hzF, hz12⟩ : (F.extremePoints ℝ \ {x₁, x₂}).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      have hsub2 : ({x₁, x₂} : Set E) ⊆ F.extremePoints ℝ := fun y hy ↦ by
        rcases hy with rfl | rfl <;> assumption
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub2 hF_poly.extremePoints_finite
      rw [Set.ncard_pair h12] at hadd; omega
    have hz1 : z ≠ x₁ := fun h ↦ hz12 (Or.inl h); have hz2 : z ≠ x₂ := fun h ↦ hz12 (Or.inr h)
    let e : Set E := convexHull ℝ {z, w x₁}
    have he_face : IsFace Q e := by
      obtain ⟨sG, hGsG⟩ := (isSimplicialPolytope_iff.mp hQ_simp).2 (G x₁) hG₁_fac
      have hG_ext_sG : (G x₁).extremePoints ℝ = Set.range sG.points := by
        nth_rw 1 [hGsG]; exact extremePoints_closedSimplex sG
      obtain ⟨iz, hiz⟩ : z ∈ Set.range sG.points := by
        rw [← hG_ext_sG, hG₁_ext_eq]; exact Or.inr ⟨hzF, hz1⟩
      obtain ⟨iw, hiw⟩ : w x₁ ∈ Set.range sG.points := by
        rw [← hG_ext_sG, hG₁_ext_eq]; exact Or.inl rfl
      refine hG₁_fac.isFace.trans hQ_simp.isPolytope ?_
      dsimp [e]; rw [show ({z, w x₁} : Set E) = sG.points '' ({iz, iw} : Set _) by
        ext y; simp [hiz, hiw]]
      exact isFace_of_eq_closedSimplex hGsG {iz, iw}
    let Z' : Set E := dualFace Q' {z}; let e' : Set E := dualFace Q' e
    have hZ'_fac : IsFacet Q' Z' :=
      isFacet_dualFace_singleton_of_mem_extremePoints hQ_simp.isPolytope h0Q (hF_ext_sub hzF)
    have hZ'_poly : IsPolytope Z' := hQ'_poly.of_isFace hZ'_fac.isFace
    have he'_face_Z' : IsFace Z' e' :=
      (isFace_dualFace_of_isPolytope hQ_simp.isPolytope he_face).mono hZ'_fac.isFace.subset
        (dualFace_antitone Q' (singleton_subset_iff.mpr (subset_convexHull ℝ _ (Or.inl rfl))))
    have he'_ne : e'.Nonempty := by
      have hg₁_in : g x₁ ∈ dualFace Q' (G x₁) := by rw [hdual_g₁]; exact mem_singleton (g x₁)
      refine ⟨g x₁, dualFace_antitone Q' (convexHull_min (fun y hy ↦ ?_)
        (hG₁_fac.isFace.convex hQ_simp.isPolytope.convex)) hg₁_in⟩
      rcases hy with rfl | rfl
      · exact hR₁_sub (subset_convexHull ℝ _ ⟨hzF, hz1⟩)
      · exact extremePoints_subset (by rw [hG₁_ext_eq]; exact Or.inl rfl)
    have hf₀_not_e' : f₀ ∉ e' := fun hf₀e' ↦ hw₁_not_F <| by
      have h1 := dualFace_antitone Q (singleton_subset_iff.mpr hf₀e')
      rw [dualFace_dualFace_of_zero_mem_interior hQ_simp.isPolytope h0Q he_face, ← hf₀_eq,
        dualFace_dualFace_of_zero_mem_interior hQ_simp.isPolytope h0Q hF.isFace] at h1
      rw [hF.isFace.extremePoints_eq]; exact ⟨hw₁_Q, h1 (subset_convexHull ℝ _ (Or.inr rfl))⟩
    have hf₀_in_Z' : f₀ ∈ Z' :=
      dualFace_antitone Q' (singleton_subset_iff.mpr (extremePoints_subset hzF))
        (hf₀_eq ▸ mem_singleton f₀)
    obtain ⟨M', hM'_fac, he'_sub_M'⟩ := exists_isFacet_superset hZ'_poly he'_face_Z' he'_ne
      (fun h ↦ hf₀_not_e' (h ▸ hf₀_in_Z'))
    have he'_fac_Z' : IsFacet Z' e' := by
      suffices hMeq : M' = e' from hMeq ▸ hM'_fac
      have hM'_Q' : IsFace Q' M' := hZ'_fac.isFace.trans hQ'_poly hM'_fac.isFace
      let M := dualFace Q M'
      have hM_face : IsFace Q M := by
        have h := isFace_dualFace_of_isPolytope hQ'_poly hM'_Q'; rwa [hQ''] at h
      have hM_sub_e : M ⊆ e := by
        have h := dualFace_antitone Q he'_sub_M'
        rwa [dualFace_dualFace_of_zero_mem_interior hQ_simp.isPolytope h0Q he_face] at h
      have hz_in_M : z ∈ M := by
        have h := dualFace_antitone Q hM'_fac.isFace.subset
        rw [dualFace_dualFace_of_zero_mem_interior hQ_simp.isPolytope h0Q
          ((mem_extremePoints_iff_isFace_singleton hQ_simp.isPolytope).mp (hF_ext_sub hzF))] at h
        exact h (mem_singleton z)
      have hinvM : dualFace Q' M = M' := by
        have h := dualFace_dualFace_of_zero_mem_interior hQ'_poly h0Q' hM'_Q'; rwa [hQ''] at h
      have hw_in_M : w x₁ ∈ M := by
        by_contra hwnot
        have hM_face_e : IsFace e M := IsExposed.mono hM_face he_face.subset hM_sub_e
        have hM_ext_sub : M.extremePoints ℝ ⊆ {z, w x₁} := by
          rw [hM_face_e.extremePoints_eq]
          exact inter_subset_left.trans extremePoints_convexHull_subset
        have hM_sub_z : M ⊆ {z} := by
          rw [(hQ_simp.isPolytope.of_isFace hM_face).convexHull_extremePoints]
          refine (convexHull_mono fun y hy ↦ ?_).trans (by rw [convexHull_singleton])
          exact (hM_ext_sub hy).elim mem_singleton_iff.mpr fun h ↦
            False.elim (hwnot (h ▸ extremePoints_subset hy))
        exact hM'_fac.ne
          (by rw [← hinvM, Subset.antisymm hM_sub_z (singleton_subset_iff.mpr hz_in_M)])
      rw [← hinvM, Subset.antisymm hM_sub_e <| convexHull_min
        (fun y hy ↦ by rcases hy with rfl | rfl <;> assumption)
        (hM_face.convex hQ_simp.isPolytope.convex)]
    have hZ'_dim : Module.finrank ℝ (vectorSpan ℝ Z') + 1 = Module.finrank ℝ E := by
      have h2 := hZ'_fac.finrank_vectorSpan
      change Module.finrank ℝ (vectorSpan ℝ Z') + 1 =
        Module.finrank ℝ (vectorSpan ℝ (InnerProductSpace.oneSidedPolar Q)) at h2
      rwa [hdimQ'] at h2
    have hZ'_card : (Z'.extremePoints ℝ).ncard = Module.finrank ℝ E := by
      have h1 := hQ'_simp.ncard_extremePoints_of_isFacet hZ'_fac; omega
    have hf₀_ext_Z' : f₀ ∈ Z'.extremePoints ℝ := by
      rw [hZ'_fac.isFace.extremePoints_eq]; exact ⟨hf₀_ext, hf₀_in_Z'⟩
    have hdiff_card : (Z'.extremePoints ℝ \ {f₀}).ncard = Module.finrank ℝ E - 1 := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset
        (singleton_subset_iff.mpr hf₀_ext_Z') hZ'_poly.extremePoints_finite
      rw [Set.ncard_singleton, hZ'_card] at hadd; omega
    have he'_ext_ge : Module.finrank ℝ E - 1 ≤ (e'.extremePoints ℝ).ncard := by
      have hge := finrank_vectorSpan_add_one_le_ncard_extremePoints
        (hZ'_poly.of_isFace he'_face_Z') he'_ne
      have h1 := he'_fac_Z'.finrank_vectorSpan; omega
    have he'_ext_eq : e'.extremePoints ℝ = Z'.extremePoints ℝ \ {f₀} :=
      Set.eq_of_subset_of_ncard_le
        (fun y hy ↦ ⟨(he'_face_Z'.extremePoints_eq ▸ hy).1,
          fun hyf ↦ hf₀_not_e' (hyf ▸ extremePoints_subset hy)⟩)
        (by omega) (hZ'_poly.extremePoints_finite.subset Set.sdiff_subset)
    have hg₂_in_Z' : g x₂ ∈ Z' := ⟨hg₂_ext.1, fun y hy ↦ by
      rw [mem_singleton_iff.mp hy, real_inner_comm]
      exact (mem_dualFace_iff.mp (hR₂_sub (subset_convexHull ℝ _ ⟨hzF, hz2⟩))).2
        (g x₂) (mem_singleton _)⟩
    have hg₂_in_e' : g x₂ ∈ e' := extremePoints_subset <| by
      rw [he'_ext_eq, hZ'_fac.isFace.extremePoints_eq]; exact ⟨⟨hg₂_ext, hg₂_in_Z'⟩, hg₂_ne⟩
    have hw₁_in_G₂ : w x₁ ∈ G x₂ := ⟨hw₁_Q.1, fun y hy ↦ by
      rw [mem_singleton_iff.mp hy, real_inner_comm]
      exact (mem_dualFace_iff.mp hg₂_in_e').2 (w x₁) (subset_convexHull ℝ _ (Or.inr rfl))⟩
    have hw₁_ext_G₂ : w x₁ ∈ (G x₂).extremePoints ℝ := by
      rw [hG₂_fac.isFace.extremePoints_eq]; exact ⟨hw₁_Q, hw₁_in_G₂⟩
    rw [hG₂_ext_eq] at hw₁_ext_G₂
    exact hw₁_ext_G₂.resolve_right fun h ↦ hw₁_not_F h.1
  obtain ⟨x₀, hx₀⟩ : (F.extremePoints ℝ).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨-, -, -, -, -, hw₀_Q, hw₀_not_F, -⟩ := hgw x₀ hx₀
  refine ⟨F, G, w x₀, hF, hw₀_Q, hw₀_not_F, fun x hx ↦ ?_⟩
  obtain ⟨-, -, hGx_fac, -, -, -, -, hGx_ext⟩ := hgw x hx
  exact ⟨hGx_fac, by rw [hGx_ext, hw_const x hx x₀ hx₀]⟩

private lemma isSimplex_of_isSimple_of_isSimplicial_of_ge_three [Nontrivial E]
    {Q : Set E} (hd3 : 3 ≤ Module.finrank ℝ E) (h0Q : (0 : E) ∈ interior Q)
    (hQ_simple : IsSimplePolytope Q) (hQ_simp : IsSimplicialPolytope Q) :
    IsSimplex Q := by
  classical
  obtain ⟨F, G, w₀, hF, hw₀_Q, hw₀_not_F, hG_spec⟩ :=
    exists_shared_apex_of_isSimple_isSimplicial hd3 h0Q hQ_simple hQ_simp
  have hF_poly : IsPolytope F := hQ_simp.isPolytope.of_isFace hF.isFace
  have hF_dim : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ E - 1 := by
    have hdimQ := finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q⟩
    have := hF.finrank_vectorSpan; omega
  have hF_ext_card : (F.extremePoints ℝ).ncard = Module.finrank ℝ E := by
    have := hQ_simp.ncard_extremePoints_of_isFacet hF; omega
  have hF_ext_sub : F.extremePoints ℝ ⊆ Q.extremePoints ℝ := by
    rw [hF.isFace.extremePoints_eq]; exact inter_subset_left
  let Δ : Set E := convexHull ℝ (insert w₀ (F.extremePoints ℝ))
  have hΔ_poly : IsPolytope Δ :=
    ⟨(hF_poly.extremePoints_finite.insert w₀).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hΔ_sub_Q : Δ ⊆ Q := convexHull_min (fun y hy ↦
    hy.elim (fun h ↦ h ▸ hw₀_Q.1) fun hyF ↦ (hF_ext_sub hyF).1) hQ_simp.isPolytope.convex
  have hcard_ins : (insert w₀ (F.extremePoints ℝ)).ncard = Module.finrank ℝ E + 1 := by
    rw [Set.ncard_insert_of_notMem hw₀_not_F hF_poly.extremePoints_finite, hF_ext_card]
  have hΔ_int : (interior Δ).Nonempty := by
    obtain ⟨x₀, hx₀⟩ : (F.extremePoints ℝ).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨uF, ⟨huF_norm, huF_mem⟩, -⟩ :=
      hQ_simp.isPolytope.existsUnique_unit_normal_of_isFacet ⟨0, h0Q⟩ hF
    have hFsupp := (hQ_simp.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet
      ⟨0, h0Q⟩ hF huF_norm huF_mem).1
    have hw₀_lt : ⟪w₀, uF⟫ < ⟪x₀, uF⟫ := by
      refine lt_of_le_of_ne ((huF_mem (extremePoints_subset hx₀)).2 w₀ hw₀_Q.1) fun heq ↦
        hw₀_not_F (hF.isFace.extremePoints_eq ▸ ⟨hw₀_Q, ?_⟩)
      rw [hFsupp, mem_supportFaceSet_iff]
      exact ⟨hw₀_Q.1, fun y hyQ ↦ heq.symm ▸ (huF_mem (extremePoints_subset hx₀)).2 y hyQ⟩
    have hdiff_not : w₀ - x₀ ∉ vectorSpan ℝ F := fun hdiff ↦ by
      have hzero := (Submodule.mem_orthogonal _ uF).mp
        (normalCone_subset_orthogonal_vectorSpan Q F huF_mem) (w₀ - x₀) hdiff
      rw [inner_sub_left] at hzero; linarith
    have hF_sub_Δ : F ⊆ Δ := by
      rw [hF_poly.convexHull_extremePoints]; exact convexHull_mono (subset_insert w₀ _)
    have hspan_le : vectorSpan ℝ F ≤ vectorSpan ℝ Δ := by
      rw [← direction_affineSpan, ← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_mono ℝ hF_sub_Δ)
    have hdiff_in : w₀ - x₀ ∈ vectorSpan ℝ Δ :=
      vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr hx₀))
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hspan_le fun heq ↦ hdiff_not (heq.symm ▸ hdiff_in))
    have hle := Submodule.finrank_le (vectorSpan ℝ Δ)
    have hdir_top : (affineSpan ℝ Δ).direction = ⊤ :=
      Submodule.eq_of_le_of_finrank_le le_top (by rw [direction_affineSpan, finrank_top]; omega)
    exact (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨w₀, subset_affineSpan ℝ _ (subset_convexHull ℝ _ (Or.inl rfl))⟩).mp hdir_top)
  have hΔ_ext : Δ.extremePoints ℝ = insert w₀ (F.extremePoints ℝ) := by
    have hge :=
      finrank_vectorSpan_add_one_le_ncard_extremePoints hΔ_poly (hΔ_int.mono interior_subset)
    rw [finrank_vectorSpan_of_interior_nonempty hΔ_int] at hge
    exact Set.eq_of_subset_of_ncard_le extremePoints_convexHull_subset (by omega)
      (hF_poly.extremePoints_finite.insert w₀)
  have hΔ_isSimplex : IsSimplex Δ := by
    rw [isSimplex_iff_ncard_extremePoints hΔ_poly hΔ_int,
      finrank_vectorSpan_of_interior_nonempty hΔ_int, hΔ_ext, hcard_ins]
  have hΔ_facet_is_Q_facet (H : Set E) (hH : IsFacet Δ H) : IsFacet Q H := by
    have hH_poly : IsPolytope H := hΔ_poly.of_isFace hH.isFace
    have hH_sub : H.extremePoints ℝ ⊆ insert w₀ (F.extremePoints ℝ) := by
      rw [hH.isFace.extremePoints_eq, hΔ_ext]; exact inter_subset_left
    have hH_card : (H.extremePoints ℝ).ncard = Module.finrank ℝ E := by
      have h1 := (IsSimplex.isSimplicialPolytope hΔ_isSimplex).ncard_extremePoints_of_isFacet hH
      have h2 := hH.finrank_vectorSpan
      have hdimΔ := finrank_vectorSpan_of_interior_nonempty hΔ_int; omega
    obtain ⟨v_miss, hv_miss_in, hH_ext_eq⟩ := exists_sdiff_singleton_of_ncard hH_sub
      (hF_poly.extremePoints_finite.insert w₀) (by omega)
    rcases hv_miss_in with hvw | hxF
    · refine (show H = F from ?_) ▸ hF
      rw [hH_poly.convexHull_extremePoints, hF_poly.convexHull_extremePoints, hH_ext_eq, hvw,
        Set.insert_sdiff_self_of_notMem hw₀_not_F]
    · obtain ⟨hGx_fac, hGx_ext⟩ := hG_spec v_miss hxF
      have hw₀_ne : w₀ ∉ ({v_miss} : Set E) := fun h ↦
        hw₀_not_F ((mem_singleton_iff.mp h).symm ▸ hxF)
      refine (show H = G v_miss from ?_) ▸ hGx_fac
      rw [hH_poly.convexHull_extremePoints,
        (hQ_simp.isPolytope.of_isFace hGx_fac.isFace).convexHull_extremePoints, hH_ext_eq, hGx_ext,
        Set.insert_sdiff_of_notMem _ hw₀_ne]
  have hQ_eq_Δ : Q = Δ := by
    refine Subset.antisymm ?_ hΔ_sub_Q
    rw [hΔ_poly.eq_iInter_facet_normalCone_halfspace hΔ_int]
    intro y hyQ; rw [mem_iInter]; rintro ⟨H, hHΔ⟩ u huΔ z hzH
    have hHQ : IsFacet Q H := hΔ_facet_is_Q_facet H hHΔ
    obtain ⟨uQ, ⟨huQ_norm, huQ_mem⟩, -⟩ :=
      hQ_simp.isPolytope.existsUnique_unit_normal_of_isFacet ⟨0, h0Q⟩ hHQ
    have huQ_in_Δ : uQ ∈ normalCone Δ H :=
      (mem_normalCone_iff_forall hHΔ.isFace.subset).mpr fun a ha b hb ↦
        (huQ_mem ha).2 b (hΔ_sub_Q hb)
    have hrayΔ := (hΔ_poly.normalCone_eq_ray_and_supportFaceSet_of_isFacet
      hΔ_int hHΔ huQ_norm huQ_in_Δ).2
    have hrayQ := (hQ_simp.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet
      ⟨0, h0Q⟩ hHQ huQ_norm huQ_mem).2
    have huQ' : u ∈ normalCone Q H := by rwa [hrayQ, ← hrayΔ]
    exact (huQ' hzH).2 y hyQ
  exact hQ_eq_Δ ▸ hΔ_isSimplex

/-- **Grünbaum–Ziegler simple-and-simplicial theorem**: in any finite-dimensional real inner product
space with `Module.finrank ℝ E ≠ 2`, a convex polytope with nonempty interior that is both simple
and simplicial is a simplex. -/
theorem IsSimplePolytope.isSimplex_of_isSimplicialPolytope {P : Set E}
    (hdim : Module.finrank ℝ E ≠ 2) (hPint : (interior P).Nonempty)
    (hsimple : IsSimplePolytope P) (hsimp : IsSimplicialPolytope P) :
    IsSimplex P := by
  have hP : IsPolytope P := hsimple.isPolytope
  have hdimP := finrank_vectorSpan_of_interior_nonempty hPint
  by_cases hd0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    obtain ⟨p, hp⟩ := hPint
    have hPeq : P = {p} := Set.ext fun x ↦
      ⟨fun _ ↦ Subsingleton.elim x p, fun h ↦ (mem_singleton_iff.mp h) ▸ interior_subset hp⟩
    rw [isSimplex_iff_ncard_extremePoints hP ⟨p, hp⟩, hdimP, hd0, hPeq, extremePoints_singleton,
      Set.ncard_singleton]
  by_cases hd1 : Module.finrank ℝ E = 1
  · rw [isSimplex_iff_ncard_extremePoints hP hPint, hdimP, hd1]
    have hge := finrank_vectorSpan_add_one_le_ncard_extremePoints hP (hPint.mono interior_subset)
    have hle := ncard_extremePoints_le_two_of_finrank_le_one hP (by omega); omega
  have hd3 : 3 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p, hp⟩ := hPint; rw [← isSimplex_vadd_iff P (-p)]
  exact isSimplex_of_isSimple_of_isSimplicial_of_ge_three hd3 (vadd_interior_nonempty hp)
    ((isSimplePolytope_vadd (-p) P).mpr hsimple) ((isSimplicialPolytope_vadd (-p) P).mpr hsimp)

/-! ### 4. Concrete and sharpness witnesses -/

/-- Every standard full-dimensional simplex `TauCeti.fullSimplex n` is a simplicial polytope. -/
theorem isSimplicialPolytope_fullSimplex (n : ℕ) :
    IsSimplicialPolytope (TauCeti.fullSimplex n) :=
  IsSimplex.isSimplicialPolytope (by simpa using isSimplex_stdEuclideanSimplex n)

/-- Every standard full-dimensional simplex `TauCeti.fullSimplex n` is a simple polytope. -/
theorem isSimplePolytope_fullSimplex (n : ℕ) :
    IsSimplePolytope (TauCeti.fullSimplex n) :=
  IsSimplex.isSimplePolytope (by simpa using isSimplex_stdEuclideanSimplex n)

private lemma zero_mem_interior_symmUnitCube (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (symmUnitCube n) :=
  mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans
    (closedBall_subset_symmUnitCube n), Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

private lemma oneSidedPolar_symmUnitCube_eq_crossPolytope (n : ℕ) (hn : 1 ≤ n) :
    InnerProductSpace.oneSidedPolar (symmUnitCube n) =
      convexHull ℝ (crossPolytopeVertices n : Set (EuclideanSpace ℝ (Fin n))) := by
  let X := convexHull ℝ (crossPolytopeVertices n : Set (EuclideanSpace ℝ (Fin n)))
  have hX_polar : InnerProductSpace.oneSidedPolar X = symmUnitCube n := by
    rw [InnerProductSpace.oneSidedPolar_convexHull]; ext x
    rw [InnerProductSpace.mem_oneSidedPolar, mem_symmUnitCube_iff]
    refine ⟨fun h i ↦ ?_, fun hx v hv ↦ ?_⟩
    · have h1 := h (-EuclideanSpace.single i 1)
        (Finset.mem_coe.mpr (mem_crossPolytopeVertices.mpr (Or.inr ⟨i, rfl⟩)))
      have h2 := h (EuclideanSpace.single i 1)
        (Finset.mem_coe.mpr (mem_crossPolytopeVertices.mpr (Or.inl ⟨i, rfl⟩)))
      rw [inner_neg_left, EuclideanSpace.inner_single_left] at h1
      rw [EuclideanSpace.inner_single_left] at h2
      simp only [conj_trivial, one_mul] at h1 h2
      exact abs_le.mpr ⟨by linarith, h2⟩
    · rcases mem_crossPolytopeVertices.mp (Finset.mem_coe.mp hv) with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [EuclideanSpace.inner_single_left]; simp only [conj_trivial, one_mul]
        exact (abs_le.mp (hx i)).2
      · rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp only [conj_trivial, one_mul]
        linarith [(abs_le.mp (hx i)).1]
  rw [← hX_polar, InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
    ((Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)).isClosed (convex_convexHull ℝ _)
    (interior_subset (zero_mem_interior_convexHull_crossPolytopeVertices hn))]

private lemma isPolytope_symmUnitCube (n : ℕ) (hn : 1 ≤ n) : IsPolytope (symmUnitCube n) := by
  obtain ⟨hP, -, -⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior ⟨crossPolytopeVertices n, rfl⟩
    (zero_mem_interior_convexHull_crossPolytopeVertices hn)
  rw [← oneSidedPolar_symmUnitCube_eq_crossPolytope n hn,
    InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      (isConvexBody_symmUnitCube n).isCompact.isClosed (isConvexBody_symmUnitCube n).convex
      (zero_mem_symmUnitCube n)] at hP
  exact hP

private lemma isSimplePolytope_symmUnitCube (n : ℕ) (hn : 1 ≤ n) :
    IsSimplePolytope (symmUnitCube n) := by
  classical
  let P := symmUnitCube n; have hP := isPolytope_symmUnitCube n hn
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior P := zero_mem_interior_symmUnitCube n
  rw [← isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope hP h0]
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  have hdimP' : Module.finrank ℝ (vectorSpan ℝ (InnerProductSpace.oneSidedPolar P)) = n := by
    rw [finrank_vectorSpan_of_interior_nonempty ⟨0, h0'⟩, finrank_euclideanSpace_fin]
  rw [isSimplicialPolytope_iff_ncard_extremePoints]; refine ⟨hP'_poly, fun F hF ↦ ?_⟩
  have hF_dim : Module.finrank ℝ (vectorSpan ℝ F) = n - 1 := by
    have := hF.finrank_vectorSpan; dsimp [P] at hdimP'; omega
  have hge := finrank_vectorSpan_add_one_le_ncard_extremePoints
    (hP'_poly.of_isFace hF.isFace) hF.nonempty
  obtain ⟨v, hv_ext, hv_eq⟩ :=
    exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP'_poly h0' hF
  rw [hP''] at hv_ext hv_eq
  have hF_eq : F = dualFace (InnerProductSpace.oneSidedPolar P) {v} := by
    rw [← dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hF.isFace, hP'', hv_eq]
  let g : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ v i • EuclideanSpace.single i (1 : ℝ)
  have hsub : F.extremePoints ℝ ⊆ ↑(Finset.univ.image g) := fun y hy ↦ by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    have hy_ext : y ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ :=
      (hF.isFace.extremePoints_eq ▸ hy).1
    have hy_in : y ∈ F := extremePoints_subset hy
    dsimp [P] at hy_ext; rw [oneSidedPolar_symmUnitCube_eq_crossPolytope n hn] at hy_ext
    rcases mem_crossPolytopeVertices.mp (Finset.mem_coe.mp (extremePoints_convexHull_subset hy_ext))
      with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h1 : ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = 1 := by
        have := (mem_dualFace_iff.mp (hF_eq ▸ hy_in)).2 v (mem_singleton v)
        rwa [real_inner_comm] at this
      rw [EuclideanSpace.inner_single_left] at h1; simp only [conj_trivial, one_mul] at h1
      exact ⟨i, by simp [g, h1]⟩
    · have h1 : ⟪-EuclideanSpace.single i (1 : ℝ), v⟫ = 1 := by
        have := (mem_dualFace_iff.mp (hF_eq ▸ hy_in)).2 v (mem_singleton v)
        rwa [real_inner_comm] at this
      rw [inner_neg_left, EuclideanSpace.inner_single_left] at h1
      simp only [conj_trivial, one_mul] at h1
      exact ⟨i, by simp [g, show v i = -1 by linarith]⟩
  have hle : (F.extremePoints ℝ).ncard ≤ n :=
    ((Set.ncard_coe_finset _).symm ▸ Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      (Finset.card_image_le.trans (by simp))
  omega

/-- Positive witness in $\mathbb{R}^2$: the symmetric unit square `Convex.symmUnitCube 2` is a
simple polytope. -/
theorem isSimplePolytope_symmUnitCube_two : IsSimplePolytope (symmUnitCube 2) :=
  isSimplePolytope_symmUnitCube 2 (by omega)

/-- Positive witness in $\mathbb{R}^2$: the symmetric unit square `Convex.symmUnitCube 2` is a
simplicial polytope (every edge is a $1$-simplex). -/
theorem isSimplicialPolytope_symmUnitCube_two : IsSimplicialPolytope (symmUnitCube 2) :=
  isSimplicialPolytope_of_finrank_eq_two
    (by rw [finrank_vectorSpan_of_interior_nonempty ⟨0, zero_mem_interior_symmUnitCube 2⟩,
      finrank_euclideanSpace_fin])
    (isPolytope_symmUnitCube 2 (by omega))

/-- Sharpness witness in $\mathbb{R}^2$: `Convex.symmUnitCube 2` is not a simplex (even though it
is both simple and simplicial), showing that the `Module.finrank ℝ E ≠ 2` hypothesis in
`IsSimplePolytope.isSimplex_of_isSimplicialPolytope` cannot be omitted. -/
theorem not_isSimplex_symmUnitCube_two : ¬ IsSimplex (symmUnitCube 2) := fun hsimp ↦
  not_isHomotheticSet_neg_of_isSimplex (by rw [finrank_euclideanSpace_fin]) hsimp
    ⟨0, 1, zero_lt_one, by rw [one_smul, zero_vadd, neg_symmUnitCube]⟩

/-- Positive witness in $\mathbb{R}^3$: the symmetric unit $3$-cube `Convex.symmUnitCube 3` is a
simple polytope. -/
theorem isSimplePolytope_symmUnitCube_three : IsSimplePolytope (symmUnitCube 3) :=
  isSimplePolytope_symmUnitCube 3 (by omega)

/-- Negative witness in $\mathbb{R}^3$: the symmetric unit $3$-cube `Convex.symmUnitCube 3` is not
a simplicial polytope. -/
theorem not_isSimplicialPolytope_symmUnitCube_three : ¬ IsSimplicialPolytope (symmUnitCube 3) :=
  fun hsimp ↦ not_isHomotheticSet_neg_of_isSimplex (by rw [finrank_euclideanSpace_fin]; omega)
    (isSimplePolytope_symmUnitCube_three.isSimplex_of_isSimplicialPolytope
      (by rw [finrank_euclideanSpace_fin]; omega) ⟨0, zero_mem_interior_symmUnitCube 3⟩ hsimp)
    ⟨0, 1, zero_lt_one, by rw [one_smul, zero_vadd, neg_symmUnitCube]⟩

end PolarCriteria

end Convex
