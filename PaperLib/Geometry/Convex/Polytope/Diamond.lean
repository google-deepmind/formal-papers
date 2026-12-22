module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# The Diamond Property of Convex Polytope Face Lattices

Reusable theory for the diamond property of convex polytope face lattices in
finite-dimensional real normed spaces, built on `Convex.IsPolytope`, `Convex.IsFace`,
`Convex.IsKFace`, `Convex.IsFacet`, `Convex.dualFaceOrderIsoOfZeroMemInterior`, and
`Convex.affineDim`:

- **Polytope facet and `k`-face finsets** (`Convex.facetsFinset`, `Convex.kFacesFinset`):
  bundled finite sets of facets and nonempty `k`-faces with membership and cardinality APIs.
- **The diamond property** (`Convex.ncard_facets_containing_codimTwo_eq_two`,
  `Convex.exists_unique_pair_facets_of_codimTwo`, `Convex.ncard_faces_between_eq_two`):
  every `(affineDim P - 2)`-face `G` of a convex polytope `P` with `2 ≤ affineDim P` lies in
  precisely two facets `F₁ ≠ F₂` of `P` (with `G = F₁ ∩ F₂`), and more generally every interval
  `[G, H]` of length two in the face lattice of `P` contains precisely two intermediate faces.
- **Mod-2 boundary-of-boundary cancellation** (`Convex.zmodTwo_sum_facet_facets_eq_zero`):
  for any polytope `P` with `2 ≤ affineDim P` and any `f : Set E → ZMod 2`,
  `∑ F ∈ facetsFinset P, ∑ G ∈ facetsFinset F, f G = 0`.
- **Concrete and sharpness witnesses**: a vertex of `Convex.symmUnitCube 2` lies in two edges, an
  edge of `Convex.symmUnitCube 3` lies in two facets, and the `2 ≤ affineDim P` hypothesis is sharp
  on `[-1, 1] ⊂ ℝ`.

## Main declarations

- `Convex.facetsFinset`, `Convex.facetsFinset_def`, `Convex.mem_facetsFinset_iff`,
  `Convex.coe_facetsFinset`, `Convex.card_facetsFinset`.
- `Convex.kFacesFinset`, `Convex.kFacesFinset_def`, `Convex.mem_kFacesFinset_iff`,
  `Convex.coe_kFacesFinset`, `Convex.card_kFacesFinset`.
- `Convex.ncard_facets_containing_codimTwo_eq_two`,
  `Convex.ncard_facets_containing_eq_two_of_affineDim_add_two`,
  `Convex.card_facetsFinset_filter_superset_eq_two`,
  `Convex.exists_unique_pair_facets_of_codimTwo`,
  `Convex.ncard_faces_between_eq_two`.
- `Convex.sum_facet_facets_eq_zero_of_add_self_eq_zero`,
  `Convex.zmodTwo_sum_facet_facets_eq_zero`.
- `Convex.exists_codimTwo_diamond_euclidean_fin_two`,
  `Convex.exists_codimTwo_diamond_euclidean_fin_three`,
  `Convex.exists_not_ncard_facets_containing_eq_two_real`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Finsets of facets and graded faces -/

section FinsetAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite set of all facets of a convex polytope `P` (empty if `P` is not a polytope). -/
noncomputable def facetsFinset (P : Set E) : Finset (Set E) :=
  @dite _ (IsPolytope P) (Classical.propDecidable _)
    (fun hP ↦ hP.finite_facets.toFinset)
    (fun _ ↦ ∅)

/-- Definitional unfolding of `Convex.facetsFinset`. -/
theorem facetsFinset_def (P : Set E) :
    facetsFinset P =
      @dite _ (IsPolytope P) (Classical.propDecidable _)
        (fun hP ↦ hP.finite_facets.toFinset)
        (fun _ ↦ ∅) := rfl

/-- Membership characterization for `Convex.facetsFinset` on a convex polytope. -/
@[grind =]
theorem mem_facetsFinset_iff {P F : Set E} (hP : IsPolytope P) :
    F ∈ facetsFinset P ↔ IsFacet P F := by
  rw [facetsFinset_def, dite_eq_left_of_eq_true (eq_true hP), Set.Finite.mem_toFinset]
  rfl

/-- Coercion of `facetsFinset P` to `Set (Set E)` equals the set of facets of `P`. -/
theorem coe_facetsFinset {P : Set E} (hP : IsPolytope P) :
    (facetsFinset P : Set (Set E)) = {F : Set E | IsFacet P F} := by
  ext F
  simp [mem_facetsFinset_iff hP]

/-- Cardinality of `facetsFinset P` equals `{F : Set E | IsFacet P F}.ncard`. -/
theorem card_facetsFinset {P : Set E} (hP : IsPolytope P) :
    (facetsFinset P).card = {F : Set E | IsFacet P F}.ncard := by
  rw [← Set.ncard_coe_finset, coe_facetsFinset hP]

/-- The finite set of all `k`-faces of a convex polytope `P` (empty if `P` is not a polytope). -/
noncomputable def kFacesFinset (P : Set E) (k : ℕ) : Finset (Set E) :=
  @dite _ (IsPolytope P) (Classical.propDecidable _)
    (fun hP ↦ (hP.finite_faces.subset (t := {F : Set E | IsKFace P k F})
      fun _ h ↦ h.1).toFinset)
    (fun _ ↦ ∅)

/-- Definitional unfolding of `Convex.kFacesFinset`. -/
theorem kFacesFinset_def (P : Set E) (k : ℕ) :
    kFacesFinset P k =
      @dite _ (IsPolytope P) (Classical.propDecidable _)
        (fun hP ↦ (hP.finite_faces.subset (t := {F : Set E | IsKFace P k F})
          fun _ h ↦ h.1).toFinset)
        (fun _ ↦ ∅) := rfl

/-- Membership characterization for `Convex.kFacesFinset` on a convex polytope. -/
@[grind =]
theorem mem_kFacesFinset_iff {P F : Set E} {k : ℕ} (hP : IsPolytope P) :
    F ∈ kFacesFinset P k ↔ IsKFace P k F := by
  rw [kFacesFinset_def, dite_eq_left_of_eq_true (eq_true hP), Set.Finite.mem_toFinset]
  rfl

/-- Coercion of `kFacesFinset P k` to `Set (Set E)` equals the set of `k`-faces of `P`. -/
theorem coe_kFacesFinset {P : Set E} {k : ℕ} (hP : IsPolytope P) :
    (kFacesFinset P k : Set (Set E)) = {F : Set E | IsKFace P k F} := by
  ext F
  simp [mem_kFacesFinset_iff hP]

/-- Cardinality of `kFacesFinset P k` equals `{F : Set E | IsKFace P k F}.ncard`. -/
theorem card_kFacesFinset {P : Set E} {k : ℕ} (hP : IsPolytope P) :
    (kFacesFinset P k).card = {F : Set E | IsKFace P k F}.ncard := by
  rw [← Set.ncard_coe_finset, coe_kFacesFinset hP]

end FinsetAPI

/-! ### 2. One-dimensional polytopes and polar-duality diamond proof -/

section InnerProductDiamond

private lemma eq_or_eq_of_mem_extremePoints_finrank_le_one' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
      rw [hw_eq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ ht_pos.ne']; module

private lemma ncard_extremePoints_le_two_of_finrank_le_one' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P) (hdim : Module.finrank ℝ (vectorSpan ℝ P) ≤ 1) :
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
  exact (eq_or_eq_of_mem_extremePoints_finrank_le_one' hdim (hmem (by simp)) (hmem (by simp))
    (hmem (by simp)) h12).elim (fun h ↦ h13 h.symm) (fun h ↦ h23 h.symm)

private lemma ncard_extremePoints_eq_two_of_nonempty_ne_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : IsPolytope D) (hDne : D.Nonempty) (hDsing : ∀ v : E, D ≠ {v})
    (hdim : Module.finrank ℝ (vectorSpan ℝ D) ≤ 1) :
    (D.extremePoints ℝ).ncard = 2 := by
  have hle : (D.extremePoints ℝ).ncard ≤ 2 := ncard_extremePoints_le_two_of_finrank_le_one' hD hdim
  have hne_ext : (D.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hDeq := hD.convexHull_extremePoints
    rw [hemp, convexHull_empty] at hDeq
    exact hDne.ne_empty hDeq
  have hge1 : 1 ≤ (D.extremePoints ℝ).ncard :=
    (Set.ncard_pos hD.extremePoints_finite).mpr hne_ext
  have hne1 : (D.extremePoints ℝ).ncard ≠ 1 := fun h1 ↦ by
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1
    have hDeq : D = {v} := by
      have hconv := hD.convexHull_extremePoints
      rwa [hv, convexHull_singleton] at hconv
    exact hDsing v hDeq
  omega

private lemma mem_extremePoints_iff_isFace_singleton' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P) {v : E} :
    v ∈ P.extremePoints ℝ ↔ IsFace P {v} := by
  rw [hP.isFace_iff_isExtreme (convex_singleton v), isExtreme_singleton]

private lemma finrank_vectorSpan_of_interior_nonempty' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : (interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
  rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hK).symm.le.trans
    (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

private lemma ncard_facets_containing_codimTwo_eq_two_of_zero_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P G : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : 2 ≤ Module.finrank ℝ E) (hG : IsKFace P (Module.finrank ℝ E - 2) G) :
    {F : Set E | IsFacet P F ∧ G ⊆ F}.ncard = 2 := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [isKFace_iff] at hG
  obtain ⟨hG_face, hG_ne, hG_dim⟩ := hG
  have hP_dim : affineDim P = Module.finrank ℝ E := by
    rw [affineDim_def, finrank_vectorSpan_of_interior_nonempty' ⟨0, h0⟩]
  let P' := InnerProductSpace.oneSidedPolar P
  let D' := dualFace P' G
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  have hD'_face : IsFace P' D' := isFace_dualFace_of_isPolytope hP hG_face
  have hD'_poly : IsPolytope D' := hP'_poly.of_isFace hD'_face
  have hGP : G ≠ P := fun h ↦ by
    have hdim_eq : affineDim G = affineDim P := congrArg affineDim h
    rw [hG_dim, hP_dim] at hdim_eq
    omega
  obtain ⟨F₀, hF₀, hGF₀⟩ := exists_isFacet_superset hP hG_face hG_ne hGP
  obtain ⟨v₀, _, hv₀_eq⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF₀
  have hv₀_D' : v₀ ∈ D' :=
    dualFace_antitone P' hGF₀ (hv₀_eq ▸ mem_singleton v₀)
  have hD'_ne : D'.Nonempty := ⟨v₀, hv₀_D'⟩
  have hD'_not_sing : ∀ v : E, D' ≠ {v} := fun v hDv ↦ by
    have hv_face : IsFace P' {v} := hDv ▸ hD'_face
    have hv_ext : v ∈ P'.extremePoints ℝ :=
      (mem_extremePoints_iff_isFace_singleton' hP'_poly).mpr hv_face
    have hfac : IsFacet P (dualFace P {v}) := by
      have h := isFacet_dualFace_singleton_of_mem_extremePoints hP'_poly h0' hv_ext
      rwa [hP''] at h
    have hG_eq : dualFace P {v} = G := by
      rw [← hDv]
      exact dualFace_dualFace_of_zero_mem_interior hP h0 hG_face
    rw [hG_eq] at hfac
    have hdim_fac := hfac.finrank_vectorSpan
    rw [← affineDim_def, ← affineDim_def, hG_dim, hP_dim] at hdim_fac
    omega
  obtain ⟨xG, hxG⟩ := hG_ne
  have hxG_not : xG ∉ vectorSpan ℝ G := fun hmem ↦ by
    have hv₀_orth : ∀ z ∈ vectorSpan ℝ G, ⟪z, v₀⟫ = 0 := fun z hz ↦ by
      rw [vectorSpan_def] at hz
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.mp hy
      rw [vsub_eq_sub, inner_sub_left,
        (mem_dualFace_iff.mp hv₀_D').2 a ha, (mem_dualFace_iff.mp hv₀_D').2 b hb, sub_self]
    have h1 : ⟪xG, v₀⟫ = 1 := (mem_dualFace_iff.mp hv₀_D').2 xG hxG
    linarith [hv₀_orth xG hmem]
  have hxG_ne : xG ≠ 0 := fun h0x ↦ by
    have h1 : ⟪xG, v₀⟫ = 1 := (mem_dualFace_iff.mp hv₀_D').2 xG hxG
    rw [h0x, inner_zero_left] at h1
    linarith
  have hspan_ge : vectorSpan ℝ G ⊔ Submodule.span ℝ {xG} ≤ Submodule.span ℝ G := by
    refine sup_le ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr (Submodule.subset_span hxG)))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hdisj : Disjoint (vectorSpan ℝ G) (Submodule.span ℝ {xG}) :=
    Submodule.disjoint_span_singleton.mpr fun hmem ↦ False.elim (hxG_not hmem)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ G) (Submodule.span ℝ {xG})
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hxG_ne,
    ← affineDim_def, hG_dim] at hsum
  have hspan_G_dim : Module.finrank ℝ E - 1 ≤ Module.finrank ℝ (Submodule.span ℝ G) := by
    have hmono := Submodule.finrank_mono hspan_ge
    omega
  have horth_le : vectorSpan ℝ D' ≤ (Submodule.span ℝ G)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a -ᵥ b ∈ (Submodule.span ℝ G)ᗮ
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [real_inner_smul_left, hu, mul_zero]) hz
    rw [vsub_eq_sub, inner_sub_right, (mem_dualFace_iff.mp ha).2 y hy,
      (mem_dualFace_iff.mp hb).2 y hy, sub_self]
  have hD'_dim : Module.finrank ℝ (vectorSpan ℝ D') ≤ 1 := by
    have h1 := Submodule.finrank_mono horth_le
    have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ G)
    omega
  have hD'_card : (D'.extremePoints ℝ).ncard = 2 :=
    ncard_extremePoints_eq_two_of_nonempty_ne_singleton hD'_poly hD'_ne hD'_not_sing hD'_dim
  have hbij : {F : Set E | IsFacet P F ∧ G ⊆ F} =
      (fun w : E ↦ dualFace P {w}) '' D'.extremePoints ℝ := by
    ext F
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hF, hGF⟩
      obtain ⟨w, hw_ext, hw_eq⟩ :=
        exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF
      have hw_in_D' : w ∈ D' :=
        dualFace_antitone P' hGF (hw_eq ▸ mem_singleton w)
      have hinv := dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace
      exact ⟨w, hD'_face.extremePoints_eq ▸ ⟨hw_ext, hw_in_D'⟩, by rw [← hinv, hw_eq]⟩
    · rintro ⟨w, hw_ext_D', rfl⟩
      have hw_ext : w ∈ P'.extremePoints ℝ := (hD'_face.extremePoints_eq ▸ hw_ext_D').1
      have hw_in_D' : w ∈ D' := (hD'_face.extremePoints_eq ▸ hw_ext_D').2
      have hF_fac : IsFacet P (dualFace P {w}) := by
        have h := isFacet_dualFace_singleton_of_mem_extremePoints hP'_poly h0' hw_ext
        rwa [hP''] at h
      refine ⟨hF_fac, ?_⟩
      have hrev := dualFace_antitone P (singleton_subset_iff.mpr hw_in_D')
      rwa [dualFace_dualFace_of_zero_mem_interior hP h0 hG_face] at hrev
  have hinj : Set.InjOn (fun w : E ↦ dualFace P {w}) (D'.extremePoints ℝ) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁_ext : w₁ ∈ P'.extremePoints ℝ := (hD'_face.extremePoints_eq ▸ hw₁).1
    have hw₂_ext : w₂ ∈ P'.extremePoints ℝ := (hD'_face.extremePoints_eq ▸ hw₂).1
    have h1 := dualFace_dualFace_of_zero_mem_interior hP'_poly h0'
      ((mem_extremePoints_iff_isFace_singleton' hP'_poly).mp hw₁_ext)
    have h2 := dualFace_dualFace_of_zero_mem_interior hP'_poly h0'
      ((mem_extremePoints_iff_isFace_singleton' hP'_poly).mp hw₂_ext)
    rw [hP''] at h1 h2
    have heq' := congrArg (dualFace P') heq
    rw [h1, h2] at heq'
    exact singleton_eq_singleton_iff.mp heq'
  rw [hbij, hinj.ncard_image, hD'_card]

end InnerProductDiamond

/-! ### 3. Reduction from arbitrary finite-dimensional normed spaces and main diamond theorems -/

section SubspaceTransfer

private lemma isPolytope_preimage_subtypeₗᵢ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Submodule ℝ E} {P : Set E}
    (hP : IsPolytope P) (hPV : P ⊆ V) : IsPolytope (V.subtypeₗᵢ ⁻¹' P) := by
  classical
  let ι := V.subtypeₗᵢ
  have hPext : P.extremePoints ℝ ⊆ V := extremePoints_subset.trans hPV
  let S' : Finset V := (hP.extremePoints_finite.preimage ι.injective.injOn).toFinset
  have himg_S' : ι '' (S' : Set V) = P.extremePoints ℝ := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, S', Set.Finite.mem_toFinset, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hPext hx⟩, hx, rfl⟩⟩
  have hPeq : ι '' convexHull ℝ (S' : Set V) = ι '' (ι ⁻¹' P) := by
    rw [show ι '' convexHull ℝ (S' : Set V) = ι.toLinearMap '' convexHull ℝ (S' : Set V) from rfl,
      LinearMap.image_convexHull,
      show ι.toLinearMap '' (S' : Set V) = ι '' (S' : Set V) from rfl,
      himg_S', ← hP.convexHull_extremePoints]
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun hx ↦ ⟨⟨x, hPV hx⟩, hx, rfl⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
  exact ⟨S', ι.injective.image_injective hPeq⟩

private lemma zero_mem_interior_preimage_subtypeₗᵢ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E}
    (h0 : (0 : E) ∈ intrinsicInterior ℝ P) :
    (0 : vectorSpan ℝ P) ∈ interior ((vectorSpan ℝ P).subtypeₗᵢ ⁻¹' P) := by
  let V := vectorSpan ℝ P
  let ι := V.subtypeₗᵢ
  have h0P : (0 : E) ∈ P := intrinsicInterior_subset h0
  have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp h0).2
  have hcont : Continuous (ι : V → E) := ι.continuous
  have htend : Tendsto (ι : V → E) (𝓝 (0 : V)) (𝓝 (0 : E)) :=
    hcont.tendsto' 0 0 (map_zero ι)
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [htend.eventually hev] with v hv
  have hvA : ι v ∈ affineSpan ℝ P := by
    have hvdir : (v : E) ∈ (affineSpan ℝ P).direction := by
      rw [direction_affineSpan]
      exact v.property
    have hmem : (v : E) +ᵥ (0 : E) ∈ affineSpan ℝ P :=
      AffineSubspace.vadd_mem_of_mem_direction hvdir (subset_affineSpan ℝ P h0P)
    simpa [ι] using hmem
  exact hv hvA

private lemma isFace_image_subtypeₗᵢ_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (B A : Set V) :
    IsFace (V.subtypeₗᵢ '' B) (V.subtypeₗᵢ '' A) ↔ IsFace B A := by
  let ι := V.subtypeₗᵢ
  constructor
  · intro hF hAne
    obtain ⟨L, hL⟩ := hF (hAne.image ι)
    refine ⟨L.comp ι.toContinuousLinearMap, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply]
    constructor
    · intro hxA
      have hmem : ι x ∈ ι '' A := mem_image_of_mem ι hxA
      rw [hL] at hmem
      refine ⟨?_, fun y hyB ↦ hmem.2 (ι y) (mem_image_of_mem ι hyB)⟩
      obtain ⟨z, hzB, hzx⟩ := hmem.1
      exact ι.injective hzx ▸ hzB
    · rintro ⟨hxB, hmax⟩
      have hmem : ι x ∈ {z ∈ ι '' B | ∀ w ∈ ι '' B, L w ≤ L z} := by
        refine ⟨mem_image_of_mem ι hxB, ?_⟩
        rintro _ ⟨y, hyB, rfl⟩
        exact hmax y hyB
      rw [← hL] at hmem
      obtain ⟨z, hzA, hzx⟩ := hmem
      exact ι.injective hzx ▸ hzA
  · intro hF hAne
    obtain ⟨l, hl⟩ := hF hAne.of_image
    let u : V := (InnerProductSpace.toDual ℝ V).symm l
    have hu (v : V) : ⟪ι u, ι v⟫ = l v := by
      rw [ι.inner_map_map]
      exact InnerProductSpace.toDual_symm_apply
    refine ⟨innerSL ℝ (ι u), ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, innerSL_apply_apply]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [hl] at hxA
      refine ⟨⟨x, hxA.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hyB, rfl⟩
      rw [hu y, hu x]
      exact hxA.2 y hyB
    · rintro ⟨⟨x, hxB, rfl⟩, hmax⟩
      refine ⟨x, ?_, rfl⟩
      rw [hl]
      refine ⟨hxB, fun y hyB ↦ ?_⟩
      rw [← hu y, ← hu x]
      exact hmax (ι y) ⟨y, hyB, rfl⟩

private lemma affineDim_image_subtypeₗᵢ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : Submodule ℝ E) (S : Set V) :
    affineDim (V.subtypeₗᵢ '' S) = affineDim S := by
  let ι := V.subtypeₗᵢ
  have hmap : vectorSpan ℝ (ι '' S) = (vectorSpan ℝ S).map V.subtype := by
    rw [← direction_affineSpan, ← direction_affineSpan,
      show ι '' S = V.subtype.toAffineMap '' S from rfl,
      ← AffineSubspace.map_span, AffineSubspace.map_direction]
    rfl
  rw [affineDim_def, affineDim_def, hmap]
  exact Submodule.finrank_map_subtype_eq V (vectorSpan ℝ S)

private lemma isFacet_image_subtypeₗᵢ_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (B A : Set V) :
    IsFacet (V.subtypeₗᵢ '' B) (V.subtypeₗᵢ '' A) ↔ IsFacet B A := by
  rw [isFacet_iff, isFacet_iff, isFace_image_subtypeₗᵢ_iff, Set.image_nonempty,
    V.subtypeₗᵢ.injective.image_injective.ne_iff, affineDim_image_subtypeₗᵢ,
    affineDim_image_subtypeₗᵢ]

private lemma ncard_facets_containing_codimTwo_eq_two_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P G : Set E} (hP : IsPolytope P) (hd : 2 ≤ affineDim P)
    (hG : IsKFace P (affineDim P - 2) G) :
    {F : Set E | IsFacet P F ∧ G ⊆ F}.ncard = 2 := by
  rw [isKFace_iff] at hG
  obtain ⟨hG_face, hG_ne, hG_dim⟩ := hG
  have hP_ne : P.Nonempty := hG_ne.mono hG_face.subset
  obtain ⟨x₀, hx₀⟩ := hP_ne.intrinsicInterior hP.convex
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ (-x₀)
  let P₀ : Set E := e '' P
  let G₀ : Set E := e '' G
  have hP₀ : IsPolytope P₀ := hP.image_affineEquiv e
  have h0P₀ : (0 : E) ∈ intrinsicInterior ℝ P₀ := by
    rw [AffineEquiv.intrinsicInterior_image]
    exact ⟨x₀, hx₀, by simp [e]⟩
  have hP₀_dim : affineDim P₀ = affineDim P := affineDim_image_affineEquiv e P
  have hG₀_face : IsFace P₀ G₀ := hG_face.image_affineEquiv e
  have hG₀_ne : G₀.Nonempty := hG_ne.image e
  have hG₀_dim : affineDim G₀ = affineDim P₀ - 2 := by
    rw [affineDim_image_affineEquiv, hG_dim, hP₀_dim]
  have hbij₀ : {F : Set E | IsFacet P F ∧ G ⊆ F}.ncard =
      {F₀ : Set E | IsFacet P₀ F₀ ∧ G₀ ⊆ F₀}.ncard := by
    have himg : {F₀ : Set E | IsFacet P₀ F₀ ∧ G₀ ⊆ F₀} =
        (Set.image e) '' {F : Set E | IsFacet P F ∧ G ⊆ F} := by
      ext F₀
      simp only [mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨hF₀, hGF₀⟩ ↦ ⟨e.symm '' F₀, ⟨?_, ?_⟩, ?_⟩, fun ⟨F, ⟨hF, hGF⟩, hFF₀⟩ ↦ ?_⟩
      · have h := hF₀.image_affineEquiv e.symm
        rwa [show e.symm '' P₀ = P by rw [← Set.image_comp]; simp] at h
      · intro x hx
        exact ⟨e x, hGF₀ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      · rw [← Set.image_comp]; simp
      · subst hFF₀
        exact ⟨hF.image_affineEquiv e, Set.image_mono hGF⟩
    rw [himg, Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]
  rw [hbij₀]
  let V := vectorSpan ℝ P₀
  let ι := V.subtypeₗᵢ
  have hP₀_sub_V : P₀ ⊆ V := fun x hx ↦ by
    simpa using vsub_mem_vectorSpan ℝ hx (intrinsicInterior_subset h0P₀)
  let P' : Set V := ι ⁻¹' P₀
  let G' : Set V := ι ⁻¹' G₀
  have hP'_img : ι '' P' = P₀ := by
    ext x
    simp only [P', Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hP₀_sub_V hx⟩, hx, rfl⟩⟩
  have hG'_img : ι '' G' = G₀ := by
    ext x
    simp only [G', Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨⟨x, hP₀_sub_V (hG₀_face.subset hx)⟩, hx, rfl⟩⟩
  have hP' : IsPolytope P' := isPolytope_preimage_subtypeₗᵢ hP₀ hP₀_sub_V
  have h0P' : (0 : V) ∈ interior P' := zero_mem_interior_preimage_subtypeₗᵢ h0P₀
  have hV_dim : Module.finrank ℝ V = affineDim P₀ := by
    rw [affineDim_def]
  have hG'_kface : IsKFace P' (Module.finrank ℝ V - 2) G' := by
    rw [isKFace_iff]
    refine ⟨(isFace_image_subtypeₗᵢ_iff V P' G').mp (by rwa [hP'_img, hG'_img]), ?_, ?_⟩
    · rw [← Set.image_nonempty (f := ι), hG'_img]
      exact hG₀_ne
    · rw [← affineDim_image_subtypeₗᵢ V G', hG'_img, hG₀_dim, hV_dim]
  have hbij' : {F₀ : Set E | IsFacet P₀ F₀ ∧ G₀ ⊆ F₀}.ncard =
      {F' : Set V | IsFacet P' F' ∧ G' ⊆ F'}.ncard := by
    have himg : {F₀ : Set E | IsFacet P₀ F₀ ∧ G₀ ⊆ F₀} =
        (Set.image ι) '' {F' : Set V | IsFacet P' F' ∧ G' ⊆ F'} := by
      ext F₀
      simp only [mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hF₀, hGF₀⟩
        refine ⟨ι ⁻¹' F₀, ⟨?_, Set.preimage_mono hGF₀⟩, ?_⟩
        · have hF₀_img : ι '' (ι ⁻¹' F₀) = F₀ := by
            ext x
            simp only [Set.mem_image, Set.mem_preimage]
            exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
              fun hx ↦ ⟨⟨x, hP₀_sub_V (hF₀.isFace.subset hx)⟩, hx, rfl⟩⟩
          rwa [← isFacet_image_subtypeₗᵢ_iff V P' (ι ⁻¹' F₀), hP'_img, hF₀_img]
        · ext x
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
            fun hx ↦ ⟨⟨x, hP₀_sub_V (hF₀.isFace.subset hx)⟩, hx, rfl⟩⟩
      · rintro ⟨F', ⟨hF', hGF'⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rwa [← hP'_img, isFacet_image_subtypeₗᵢ_iff]
        · rw [← hG'_img]
          exact Set.image_mono hGF'
    rw [himg, Set.ncard_image_of_injective _ (Set.image_injective.mpr ι.injective)]
  rw [hbij']
  exact ncard_facets_containing_codimTwo_eq_two_of_zero_mem_interior hP' h0P'
    (by rw [hV_dim, hP₀_dim]; exact hd) hG'_kface

end SubspaceTransfer

section DiamondTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Diamond property for convex polytope face lattices**: for any convex polytope `P` with
`2 ≤ affineDim P` and any `(affineDim P - 2)`-face `G` of `P`, there are precisely two facets
of `P` containing `G`. -/
theorem ncard_facets_containing_codimTwo_eq_two {P G : Set E} (hP : IsPolytope P)
    (hd : 2 ≤ affineDim P) (hG : IsKFace P (affineDim P - 2) G) :
    {F : Set E | IsFacet P F ∧ G ⊆ F}.ncard = 2 := by
  let E' := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃ᵃ[ℝ] E' :=
    (LinearEquiv.ofFinrankEq E E' (by simp [E'])).toAffineEquiv
  have hP' : IsPolytope (e '' P) := hP.image_affineEquiv e
  have hd' : 2 ≤ affineDim (e '' P) := by rwa [affineDim_image_affineEquiv]
  have hG' : IsKFace (e '' P) (affineDim (e '' P) - 2) (e '' G) := by
    rw [affineDim_image_affineEquiv]
    exact hG.image_affineEquiv e
  have hbij : {F : Set E | IsFacet P F ∧ G ⊆ F}.ncard =
      {F' : Set E' | IsFacet (e '' P) F' ∧ e '' G ⊆ F'}.ncard := by
    have himg : {F' : Set E' | IsFacet (e '' P) F' ∧ e '' G ⊆ F'} =
        (Set.image e) '' {F : Set E | IsFacet P F ∧ G ⊆ F} := by
      ext F'
      simp only [mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨hF', hGF'⟩ ↦ ⟨e.symm '' F', ⟨?_, ?_⟩, ?_⟩, fun ⟨F, ⟨hF, hGF⟩, hFF'⟩ ↦ ?_⟩
      · have h := hF'.image_affineEquiv e.symm
        rwa [show e.symm '' (e '' P) = P by rw [← Set.image_comp]; simp] at h
      · intro x hx
        exact ⟨e x, hGF' ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      · rw [← Set.image_comp]; simp
      · subst hFF'
        exact ⟨hF.image_affineEquiv e, Set.image_mono hGF⟩
    rw [himg, Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]
  rw [hbij]
  exact ncard_facets_containing_codimTwo_eq_two_inner hP' hd' hG'

/-- Codimension-two diamond property phrased with `affineDim G + 2 = affineDim P`. -/
theorem ncard_facets_containing_eq_two_of_affineDim_add_two {P G : Set E} (hP : IsPolytope P)
    (hG : IsFace P G) (hGne : G.Nonempty) (hdim : affineDim G + 2 = affineDim P) :
    {F : Set E | IsFacet P F ∧ G ⊆ F}.ncard = 2 :=
  ncard_facets_containing_codimTwo_eq_two hP (by omega)
    (isKFace_iff.mpr ⟨hG, hGne, by omega⟩)

/-- `Finset.card` version of the diamond property for `facetsFinset P`. -/
theorem card_facetsFinset_filter_superset_eq_two {P G : Set E} (hP : IsPolytope P)
    (hd : 2 ≤ affineDim P) (hG : IsKFace P (affineDim P - 2) G)
    [DecidablePred fun F : Set E ↦ G ⊆ F] :
    ((facetsFinset P).filter fun F ↦ G ⊆ F).card = 2 := by
  have hcoe : (((facetsFinset P).filter fun F ↦ G ⊆ F : Finset (Set E)) : Set (Set E)) =
      {F : Set E | IsFacet P F ∧ G ⊆ F} := by
    ext F
    simp [mem_facetsFinset_iff hP]
  rw [← Set.ncard_coe_finset, hcoe]
  exact ncard_facets_containing_codimTwo_eq_two hP hd hG

/-- Every `(affineDim P - 2)`-face `G` of a convex polytope `P` (`2 ≤ affineDim P`) is the
intersection `F₁ ∩ F₂` of a unique pair of distinct facets `F₁ ≠ F₂` of `P`. -/
theorem exists_unique_pair_facets_of_codimTwo {P G : Set E} (hP : IsPolytope P)
    (hd : 2 ≤ affineDim P) (hG : IsKFace P (affineDim P - 2) G) :
    ∃ F₁ F₂ : Set E, F₁ ≠ F₂ ∧ IsFacet P F₁ ∧ IsFacet P F₂ ∧ G = F₁ ∩ F₂ ∧
      {F : Set E | IsFacet P F ∧ G ⊆ F} = {F₁, F₂} := by
  have hcard := ncard_facets_containing_codimTwo_eq_two hP hd hG
  obtain ⟨F₁, F₂, hne, hset⟩ := Set.ncard_eq_two.mp hcard
  have hF₁ : IsFacet P F₁ ∧ G ⊆ F₁ := by
    have hm : F₁ ∈ ({F₁, F₂} : Set (Set E)) := mem_insert F₁ {F₂}
    rwa [← hset] at hm
  have hF₂ : IsFacet P F₂ ∧ G ⊆ F₂ := by
    have hm : F₂ ∈ ({F₁, F₂} : Set (Set E)) := mem_insert_of_mem F₁ (mem_singleton F₂)
    rwa [← hset] at hm
  rw [isKFace_iff] at hG
  have hI_face : IsFace P (F₁ ∩ F₂) := hF₁.1.isFace.inter hF₂.1.isFace
  have hGI : G ⊆ F₁ ∩ F₂ := subset_inter hF₁.2 hF₂.2
  have hGF₁_face : IsFace (F₁ ∩ F₂) G := by
    rw [isFace_iff]
    simpa [Set.inter_eq_left.mpr hGI] using (isFace_iff.mp hG.1).inter_of_subset hI_face.subset
  have hI_ne_F₁ : F₁ ∩ F₂ ≠ F₁ := fun heq ↦ by
    have h12 : F₁ ⊆ F₂ := inter_eq_left.mp heq
    have hF₁_face_F₂ : IsFace F₂ F₁ := by
      rw [isFace_iff]
      simpa [Set.inter_eq_left.mpr h12] using
        (isFace_iff.mp hF₁.1.isFace).inter_of_subset hF₂.1.isFace.subset
    have hlt := affineDim_lt_of_isFace_ne (hF₂.1.isFace.convex hP.convex) hF₁_face_F₂
      hF₁.1.nonempty hne
    have hdim₁ := hF₁.1.finrank_vectorSpan
    have hdim₂ := hF₂.1.finrank_vectorSpan
    rw [← affineDim_def, ← affineDim_def] at hdim₁ hdim₂
    omega
  have hI_lt : affineDim (F₁ ∩ F₂) < affineDim F₁ :=
    affineDim_lt_of_isFace_ne (hF₁.1.isFace.convex hP.convex)
      (by
        rw [isFace_iff]
        simpa [inter_comm] using
          (isFace_iff.mp hF₂.1.isFace).inter_of_subset hF₁.1.isFace.subset)
      (hG.2.1.mono hGI) hI_ne_F₁
  have hGeI : G = F₁ ∩ F₂ := by
    by_contra hGneI
    have hG_lt := affineDim_lt_of_isFace_ne (hI_face.convex hP.convex) hGF₁_face hG.2.1 hGneI
    have hdim₁ := hF₁.1.finrank_vectorSpan
    rw [← affineDim_def, ← affineDim_def] at hdim₁
    omega
  exact ⟨F₁, F₂, hne, hF₁.1, hF₂.1, hGeI, hset⟩

/-- **Interval diamond property**: for any two faces `G ⊆ H` of a convex polytope `P` with either
`G.Nonempty ∧ affineDim G + 2 = affineDim H` or `G = ∅ ∧ affineDim H = 1`, there are precisely
two faces `F` of `P` strictly between `G` and `H`. -/
theorem ncard_faces_between_eq_two {P G H : Set E} (hP : IsPolytope P)
    (hG : IsFace P G) (hH : IsFace P H) (hGH : G ⊆ H)
    (hdim : (G.Nonempty ∧ affineDim G + 2 = affineDim H) ∨ (G = ∅ ∧ affineDim H = 1)) :
    {F : Set E | IsFace P F ∧ G ⊂ F ∧ F ⊂ H}.ncard = 2 := by
  have hHpoly : IsPolytope H := hP.of_isFace hH
  rcases hdim with ⟨hGne, hGdim⟩ | ⟨rfl, hHdim⟩
  · have hbij : {F : Set E | IsFace P F ∧ G ⊂ F ∧ F ⊂ H} =
        {F : Set E | IsFacet H F ∧ G ⊆ F} := by
      ext F
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨hFP, hGF, hFH⟩
        have hF_face_H : IsFace H F := by
          rw [isFace_iff]
          simpa [Set.inter_eq_left.mpr hFH.subset] using
            (isFace_iff.mp hFP).inter_of_subset hH.subset
        have hFne : F.Nonempty := by
          obtain ⟨x, hx⟩ := hGne
          exact ⟨x, hGF.subset hx⟩
        have hlt1 : affineDim G < affineDim F :=
          affineDim_lt_of_isFace_ne ((hF_face_H.convex (hH.convex hP.convex)))
            (by
              rw [isFace_iff]
              simpa [Set.inter_eq_left.mpr hGF.subset] using
                (isFace_iff.mp hG).inter_of_subset hFP.subset)
            hGne hGF.ne
        have hlt2 : affineDim F < affineDim H :=
          affineDim_lt_of_isFace_ne (hH.convex hP.convex) hF_face_H hFne hFH.ne
        rw [isFacet_iff]
        exact ⟨⟨hF_face_H, hFne, hFH.ne, by omega⟩, hGF.subset⟩
      · rintro ⟨hF_fac, hGF⟩
        have hFP : IsFace P F := hH.trans hP hF_fac.isFace
        have hFdim : affineDim F + 1 = affineDim H := by
          have h := hF_fac.finrank_vectorSpan
          rw [← affineDim_def, ← affineDim_def] at h
          exact h
        have hGneF : G ≠ F := fun heq ↦ by
          rw [heq] at hGdim
          omega
        exact ⟨hFP, hGF.ssubset_of_ne hGneF, hF_fac.ssubset⟩
    have hG_face_H : IsFace H G := by
      rw [isFace_iff]
      simpa [Set.inter_eq_left.mpr hGH] using (isFace_iff.mp hG).inter_of_subset hH.subset
    rw [hbij]
    exact ncard_facets_containing_eq_two_of_affineDim_add_two hHpoly hG_face_H hGne hGdim
  · have hHne : H.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, affineDim_empty] at hHdim
      omega
    have hHsing : ∀ v : E, H ≠ {v} := fun v heq ↦ by
      rw [heq, affineDim_singleton] at hHdim
      omega
    have hHext : (H.extremePoints ℝ).ncard = 2 :=
      ncard_extremePoints_eq_two_of_nonempty_ne_singleton hHpoly hHne hHsing
        (by rw [← affineDim_def]; omega)
    have hbij : {F : Set E | IsFace P F ∧ (∅ : Set E) ⊂ F ∧ F ⊂ H} =
        (fun v : E ↦ ({v} : Set E)) '' H.extremePoints ℝ := by
      ext F
      simp only [mem_ofPred_eq, Set.mem_image, ssubset_iff_subset_ne, Set.empty_subset, true_and]
      constructor
      · rintro ⟨hFP, hFne, hFH, hFneH⟩
        have hFne' : F.Nonempty := Set.ne_empty_iff_nonempty.mp hFne.symm
        have hF_face_H : IsFace H F := by
          rw [isFace_iff]
          simpa [Set.inter_eq_left.mpr hFH] using
            (isFace_iff.mp hFP).inter_of_subset hH.subset
        have hF_lt : affineDim F < affineDim H :=
          affineDim_lt_of_isFace_ne (hH.convex hP.convex) hF_face_H hFne' hFneH
        have hF_sub : F.Subsingleton :=
          affineDim_eq_zero_iff_subsingleton.mp (by omega)
        obtain ⟨v, hvF⟩ := hFne'
        have hFv : F = {v} := Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hF_sub hy hvF))
          (singleton_subset_iff.mpr hvF)
        have hv_ext : v ∈ H.extremePoints ℝ :=
          (mem_extremePoints_iff_isFace_singleton' hHpoly).mpr (hFv ▸ hF_face_H)
        exact ⟨v, hv_ext, hFv.symm⟩
      · rintro ⟨v, hv_ext, rfl⟩
        have hv_face_H : IsFace H {v} := (mem_extremePoints_iff_isFace_singleton' hHpoly).mp hv_ext
        have hv_ne_H : ({v} : Set E) ≠ H := fun heq ↦ hHsing v heq.symm
        exact ⟨hH.trans hP hv_face_H, (Set.singleton_nonempty v).ne_empty.symm,
          hv_face_H.subset, hv_ne_H⟩
    have hinj : Set.InjOn (fun v : E ↦ ({v} : Set E)) (H.extremePoints ℝ) :=
      fun _ _ _ _ h ↦ singleton_eq_singleton_iff.mp h
    rw [hbij, hinj.ncard_image, hHext]

end DiamondTheorems

/-! ### 4. Boundary-of-boundary cancellation over `ZMod 2` -/

section BoundarySquaredZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Boundary-of-boundary cancellation** in any additive commutative monoid of characteristic
`2`: summing `f G` over all facets `G` of all facets `F` of a polytope `P` with
`2 ≤ affineDim P` vanishes. -/
theorem sum_facet_facets_eq_zero_of_add_self_eq_zero {M : Type*} [AddCommMonoid M]
    (h2 : ∀ m : M, m + m = 0) {P : Set E} (hP : IsPolytope P) (hd : 2 ≤ affineDim P)
    (f : Set E → M) :
    ∑ F ∈ facetsFinset P, ∑ G ∈ facetsFinset F, f G = 0 := by
  classical
  let R := kFacesFinset P (affineDim P - 2)
  have hinner (F : Set E) (hFP : F ∈ facetsFinset P) :
      (∑ G ∈ facetsFinset F, f G) = ∑ G ∈ R, if G ⊆ F then f G else 0 := by
    have hF : IsFacet P F := (mem_facetsFinset_iff hP).mp hFP
    have hFpoly : IsPolytope F := hP.of_isFace hF.isFace
    have hFdim : affineDim F + 1 = affineDim P := by
      have h := hF.finrank_vectorSpan
      rw [← affineDim_def, ← affineDim_def] at h
      exact h
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext G
    rw [Finset.mem_filter, mem_facetsFinset_iff hFpoly, mem_kFacesFinset_iff hP, isKFace_iff]
    constructor
    · intro hGF
      exact ⟨⟨hF.isFace.trans hP hGF.isFace, hGF.nonempty, by
        have h := hGF.finrank_vectorSpan
        rw [← affineDim_def, ← affineDim_def] at h
        omega⟩, hGF.isFace.subset⟩
    · rintro ⟨⟨hGP, hGne, hGdim⟩, hGF⟩
      rw [isFacet_iff]
      refine ⟨?_, hGne, fun heq ↦ by rw [heq] at hGdim; omega, by omega⟩
      rw [isFace_iff]
      simpa [Set.inter_eq_left.mpr hGF] using (isFace_iff.mp hGP).inter_of_subset hF.isFace.subset
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_eq_zero fun G hGR ↦ ?_
  have hG : IsKFace P (affineDim P - 2) G := (mem_kFacesFinset_iff hP).mp hGR
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_facetsFinset_filter_superset_eq_two hP hd hG, two_nsmul, h2]

/-- **Mod-2 boundary-of-boundary cancellation**: for any convex polytope `P` with
`2 ≤ affineDim P` and any `f : Set E → ZMod 2`,
`∑ F ∈ facetsFinset P, ∑ G ∈ facetsFinset F, f G = 0`. -/
theorem zmodTwo_sum_facet_facets_eq_zero {P : Set E} (hP : IsPolytope P)
    (hd : 2 ≤ affineDim P) (f : Set E → ZMod 2) :
    ∑ F ∈ facetsFinset P, ∑ G ∈ facetsFinset F, f G = 0 :=
  sum_facet_facets_eq_zero_of_add_self_eq_zero
    (fun m ↦ by fin_cases m <;> decide) hP hd f

end BoundarySquaredZero

/-! ### 5. Concrete and sharpness witnesses -/

section Witnesses

private lemma isPolytope_symmUnitCube' (n : ℕ) : IsPolytope (symmUnitCube n) := by
  let g : Fin n ⊕ Fin n → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := Sum.elim
    (fun i ↦ ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).toContinuousAffineMap) -
      ContinuousAffineMap.const ℝ _ 1)
    (fun i ↦ ((innerSL ℝ (-EuclideanSpace.single i (1 : ℝ))).toContinuousAffineMap) -
      ContinuousAffineMap.const ℝ _ 1)
  have hpres : symmUnitCube n = {x | ∀ j, g j x ≤ 0} := by
    ext x
    simp only [mem_symmUnitCube_iff, mem_ofPred_eq, Sum.forall, g, Sum.elim_inl, Sum.elim_inr,
      ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, inner_neg_left, conj_trivial, one_mul,
      ContinuousAffineMap.coe_const, Function.const_apply, sub_nonpos]
    constructor
    · intro hx
      exact ⟨fun i ↦ (abs_le.mp (hx i)).2, fun i ↦ by linarith [(abs_le.mp (hx i)).1]⟩
    · rintro ⟨h1, h2⟩ i
      exact abs_le.mpr ⟨by linarith [h2 i], h1 i⟩
  have hne : (symmUnitCube n).Nonempty := ⟨0, zero_mem_symmUnitCube n⟩
  have hcomp : IsCompact (symmUnitCube n) := (isConvexBody_symmUnitCube n).isCompact
  have hpoly : TauCeti.IsConvexPolyhedron (symmUnitCube n) :=
    hpres ▸ TauCeti.isConvexPolyhedron_setOf_forall g
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2

private lemma affineDim_symmUnitCube (n : ℕ) : affineDim (symmUnitCube n) = n := by
  have hle : affineDim (symmUnitCube n) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [affineDim_def]
    exact Submodule.finrank_le _
  rw [finrank_euclideanSpace_fin] at hle
  have hge : n ≤ affineDim (symmUnitCube n) := by
    have hball := affineDim_mono (closedBall_subset_symmUnitCube n)
    rwa [affineDim_closedBall_eq_finrank (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one,
      finrank_euclideanSpace_fin] at hball
  omega

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: the vertex `(1, 1)` of the symmetric unit
square `[-1, 1]^2` is a `0`-face lying in precisely two facets (edges). -/
theorem exists_codimTwo_diamond_euclidean_fin_two :
    ∃ (P G : Set (EuclideanSpace ℝ (Fin 2))),
      IsPolytope P ∧ affineDim P = 2 ∧ IsKFace P 0 G ∧
        {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFacet P F ∧ G ⊆ F}.ncard = 2 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv_mem : v ∈ symmUnitCube 2 := mem_symmUnitCube_iff.mpr fun i ↦ by
    fin_cases i <;> simp [v]
  have hv_face : IsFace (symmUnitCube 2) {v} := by
    intro _
    refine ⟨innerSL ℝ v, ?_⟩
    ext x
    simp only [mem_singleton_iff, mem_ofPred_eq, innerSL_apply_apply]
    constructor
    · rintro rfl
      refine ⟨hv_mem, fun y hy ↦ ?_⟩
      have hy' := mem_symmUnitCube_iff.mp hy
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      linarith [(abs_le.mp (hy' 0)).2, (abs_le.mp (hy' 1)).2]
    · rintro ⟨hx, hmax⟩
      have hx' := mem_symmUnitCube_iff.mp hx
      have hle := hmax v hv_mem
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hle
      simp only [RCLike.inner_apply, conj_trivial, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hle
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, v, Matrix.cons_val_zero]
        linarith [(abs_le.mp (hx' 0)).2, (abs_le.mp (hx' 1)).2]
      · simp only [Fin.mk_one, v, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [(abs_le.mp (hx' 0)).2, (abs_le.mp (hx' 1)).2]
  have hP := isPolytope_symmUnitCube' 2
  have hdim := affineDim_symmUnitCube 2
  have hG : IsKFace (symmUnitCube 2) 0 {v} :=
    isKFace_iff.mpr ⟨hv_face, singleton_nonempty v, affineDim_singleton v⟩
  exact ⟨symmUnitCube 2, {v}, hP, hdim, hG,
    ncard_facets_containing_codimTwo_eq_two hP (by omega) (by simpa [hdim] using hG)⟩

/-- Concrete witness on `EuclideanSpace ℝ (Fin 3)`: the edge `{x ∈ [-1, 1]^3 | x₀ = 1 ∧ x₁ = 1}`
of the symmetric unit `3`-cube is a `1`-face lying in precisely two facets. -/
theorem exists_codimTwo_diamond_euclidean_fin_three :
    ∃ (P G : Set (EuclideanSpace ℝ (Fin 3))),
      IsPolytope P ∧ affineDim P = 3 ∧ IsKFace P 1 G ∧
        {F : Set (EuclideanSpace ℝ (Fin 3)) | IsFacet P F ∧ G ⊆ F}.ncard = 2 := by
  let G : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ symmUnitCube 3 | x 0 = 1 ∧ x 1 = 1}
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -1]
  have hp₁ : p₁ ∈ G := ⟨mem_symmUnitCube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [p₁],
    rfl, rfl⟩
  have hp₂ : p₂ ∈ G := ⟨mem_symmUnitCube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [p₂],
    rfl, rfl⟩
  have hG_face : IsFace (symmUnitCube 3) G := by
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    intro _
    refine ⟨innerSL ℝ u, ?_⟩
    ext x
    simp only [G, mem_ofPred_eq, innerSL_apply_apply]
    constructor
    · rintro ⟨hx, hx0, hx1⟩
      refine ⟨hx, fun y hy ↦ ?_⟩
      have hy' := mem_symmUnitCube_iff.mp hy
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply, u, hx0, hx1]
      linarith [(abs_le.mp (hy' 0)).2, (abs_le.mp (hy' 1)).2]
    · rintro ⟨hx, hmax⟩
      have hx' := mem_symmUnitCube_iff.mp hx
      have hle := hmax p₁ hp₁.1
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hle
      simp [RCLike.inner_apply, u, p₁] at hle
      exact ⟨hx, by linarith [(abs_le.mp (hx' 0)).2, (abs_le.mp (hx' 1)).2],
        by linarith [(abs_le.mp (hx' 0)).2, (abs_le.mp (hx' 1)).2]⟩
  have hG_dim : affineDim G = 1 := by
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
    have he₂_ne : e₂ ≠ 0 := by
      intro h0
      have := congrFun (congrArg WithLp.ofLp h0) 2
      simp [e₂] at this
    have hvec_eq : vectorSpan ℝ G = Submodule.span ℝ {e₂} := by
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a - b ∈ Submodule.span ℝ {e₂}
        rw [Submodule.mem_span_singleton]
        refine ⟨a 2 - b 2, ?_⟩
        ext i
        fin_cases i
        · simp [e₂, ha.2.1, hb.2.1]
        · simp [e₂, ha.2.2, hb.2.2]
        · simp [e₂]
      · rw [Submodule.span_le, singleton_subset_iff]
        have hdiff : p₁ - p₂ = (2 : ℝ) • e₂ := by
          ext i
          fin_cases i
          · simp [p₁, p₂, e₂]
          · simp [p₁, p₂, e₂]
          · simp [p₁, p₂, e₂]; norm_num
        have hmem_span : p₁ - p₂ ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hp₁ hp₂
        rw [hdiff] at hmem_span
        simpa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using
          (vectorSpan ℝ G).smul_mem (2⁻¹ : ℝ) hmem_span
    rw [affineDim_def, hvec_eq, finrank_span_singleton he₂_ne]
  have hP := isPolytope_symmUnitCube' 3
  have hdim := affineDim_symmUnitCube 3
  have hG : IsKFace (symmUnitCube 3) 1 G := isKFace_iff.mpr ⟨hG_face, ⟨p₁, hp₁⟩, hG_dim⟩
  exact ⟨symmUnitCube 3, G, hP, hdim, hG,
    ncard_facets_containing_codimTwo_eq_two hP (by omega) (by simpa [hdim] using hG)⟩

/-- Sharpness witness on `ℝ`: the endpoint `{1}` of `[-1, 1]` (of affine dimension `1 < 2`)
satisfies `IsKFace (Icc (-1 : ℝ) 1) (affineDim (Icc (-1 : ℝ) 1) - 2) {1}` yet lies in only `1`
facet (`{1}` itself), showing `2 ≤ affineDim P` cannot be omitted in
`ncard_facets_containing_codimTwo_eq_two`. -/
theorem exists_not_ncard_facets_containing_eq_two_real :
    ∃ (P G : Set ℝ), IsPolytope P ∧ affineDim P = 1 ∧
      IsKFace P (affineDim P - 2) G ∧
      {F : Set ℝ | IsFacet P F ∧ G ⊆ F}.ncard ≠ 2 := by
  let P : Set ℝ := Icc (-1 : ℝ) 1
  have hP : IsPolytope P := ⟨{-1, 1}, by
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]⟩
  have hP_dim : affineDim P = 1 := by
    have hle : affineDim P ≤ 1 := by
      rw [affineDim_def, ← Module.finrank_self ℝ]
      exact Submodule.finrank_le _
    have hge : 1 ≤ affineDim P := by
      have h01 : (1 : ℝ) - (-1) ≠ 0 := by norm_num
      have hmem : (1 : ℝ) - (-1) ∈ vectorSpan ℝ P :=
        vsub_mem_vectorSpan ℝ ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
      have hpos : 0 < affineDim P := by
        rw [affineDim_def, Module.finrank_pos_iff]
        exact ⟨⟨⟨1 - (-1), hmem⟩, 0, Subtype.coe_ne_coe.mp h01⟩⟩
      omega
    omega
  have h1_face : IsFace P {1} := by
    intro _
    refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_⟩
    ext x
    simp only [mem_singleton_iff, mem_ofPred_eq, ContinuousLinearMap.id_apply, P]
    constructor
    · rintro rfl; exact ⟨⟨by norm_num, le_rfl⟩, fun y ⟨_, hy⟩ ↦ hy⟩
    · rintro ⟨⟨_, hx2⟩, hmax⟩; linarith [hmax 1 ⟨by norm_num, le_rfl⟩]
  have h1_fac : IsFacet P {1} := by
    rw [isFacet_iff]
    refine ⟨h1_face, singleton_nonempty 1, fun heq ↦ ?_, by rw [affineDim_singleton, hP_dim]⟩
    have hm : (-1 : ℝ) ∈ ({1} : Set ℝ) := heq ▸ ⟨le_rfl, by norm_num⟩
    norm_num at hm
  have h1_kface : IsKFace P (affineDim P - 2) {1} := by
    rw [isKFace_iff, hP_dim]
    exact ⟨h1_face, singleton_nonempty 1, affineDim_singleton 1⟩
  have hset : {F : Set ℝ | IsFacet P F ∧ ({1} : Set ℝ) ⊆ F} = {{1}} := by
    ext F
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hF, h1F⟩ ↦ ?_, fun hF ↦ by rw [hF]; exact ⟨h1_fac, Subset.rfl⟩⟩
    have hFdim : affineDim F = 0 := by
      have h := hF.finrank_vectorSpan
      rw [← affineDim_def, ← affineDim_def, hP_dim] at h
      omega
    have hFsub : F.Subsingleton := affineDim_eq_zero_iff_subsingleton.mp hFdim
    exact Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hFsub hy (h1F (mem_singleton 1)))) h1F
  refine ⟨P, {1}, hP, hP_dim, h1_kface, ?_⟩
  rw [hset, Set.ncard_singleton]
  decide

end Witnesses

end Convex
