/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.Belts
public import PaperLib.Geometry.Convex.Parallelohedron.TilingPolytope

import PaperLib.Geometry.Convex.Parallelohedron.BeltGeometry
import PaperLib.Geometry.Convex.Parallelohedron.CentralSymmetry
import PaperLib.Geometry.Convex.Parallelohedron.CircleAngleMeasure
import PaperLib.Geometry.Convex.Parallelohedron.FacetSymmetry
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Belt Cardinality Bound and McMullen Necessity for Parallelohedra

This module proves the belt-cardinality bound of McMullen's necessity theorem (McMullen 1980,
Theorem 3) and assembles the full necessity direction of the Venkov--McMullen characterization:
every convex compact body `P` with nonempty interior that tiles a finite-dimensional real inner
product space by a countable family of translates satisfies `Convex.IsParallelohedron P`
(`IsTranslationalTilingData.isParallelohedron`).

## Proof overview

Fix a subfacet `G` of the centrally symmetric polytope `P` (whose facets are centrally symmetric by
`FacetSymmetry.lean`). Let `L = vectorSpan ℝ G`, `W = Lᗮ` (`dim W = 2`), `π = subfacetProj G`,
and `Q = π '' P`.

1. Using `BeltGeometry.lean` and `CircleAngleMeasure.lean`, the belt subfacets
   `ℬ = {G' | BeltSubfacet P G G'}` biject with the `2m` vertices of `Q` (`m ≥ 2`), have equal
   positive `(d - 2)`-dimensional Haar volume `volG` in `L`, and their inward dihedral angles sum
   to `(2m - 2)π`.
2. On every coset `y + L` (`y ∈ W`), intersections with faces `K ∉ ℬ ∪ belt P G ∪ {P}` lie in a
   countable union of proper affine subspaces of `L`, hence form a Haar-null set `N y`.
3. At every point `x = y + z` (`z ∉ N y`), the open inward sectors of incident tiles are pairwise
   disjoint and their closures cover `W`, giving `Θ(x) + ℓ(x) * π = 2π` with each subfacet angle
   in `(0, π)`, hence `Θ(x) ≤ (2π / 3) * k(x)`.
4. Integrating `Θ_R ≤ (2π / 3) * k_{R + 2D}` over `L` on the finitely many active cosets `y ∈ Y`,
   cancelling `volG > 0` and `π > 0`, and letting `R → ∞` via `tendsto_tileBall_ncard_div` yields
   `2m - 2 ≤ (4 / 3) m`, hence `m ≤ 3` and `(belt P G).ncard ∈ {4, 6}`.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.belt_ncard_eq_four_or_six`
- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.isParallelohedron`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Theorem 3.
- B. A. Venkov, *On a class of Euclidean polyhedra*, Vestnik Leningrad. Univ. Ser. Mat. Fiz. Him.
  **9** (1954), 11--31.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

section BeltBoundHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unpacked projection, adjacent-facet, and normal-cone data for a belt subfacet `K` parallel to
`G`. -/
private structure BeltSubfacetProj (P G K : Set E) where
  vertex : (vectorSpan ℝ G)ᗮ
  facet₁ : Set E
  facet₂ : Set E
  normal₁ : (vectorSpan ℝ G)ᗮ
  normal₂ : (vectorSpan ℝ G)ᗮ
  vertex_mem_extremePoints : vertex ∈ (subfacetProj G '' P).extremePoints ℝ
  image_eq : subfacetProj G '' K = {vertex}
  eq_inter_preimage : K = P ∩ subfacetProj G ⁻¹' {vertex}
  isFacet₁ : IsFacet P facet₁
  isFacet₂ : IsFacet P facet₂
  ne_facets : facet₁ ≠ facet₂
  eq_inter : K = facet₁ ∩ facet₂
  facet_subset_eq : ∀ F : Set E, IsFacet P F → K ⊆ F → F = facet₁ ∨ F = facet₂
  norm_normal₁ : ‖normal₁‖ = 1
  normal₁_mem : (normal₁ : E) ∈ normalCone P facet₁
  norm_normal₂ : ‖normal₂‖ = 1
  normal₂_mem : (normal₂ : E) ∈ normalCone P facet₂
  linearIndependent : LinearIndependent ℝ ![normal₁, normal₂]
  normalCone_eq : normalCone (subfacetProj G '' P) {vertex} =
    {w | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • normal₁ + b • normal₂}

private noncomputable def mkBeltSubfacetProj {P G K : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hG : IsSubfacet P G) (hK : IsSubfacet P K) (hspan : vectorSpan ℝ K = vectorSpan ℝ G) :
    BeltSubfacetProj P G K := by
  have h := subfacet_proj_data hP hPint hG hK hspan
  let v := h.choose
  have h₁ := h.choose_spec
  let F₁ := h₁.choose
  have h₂ := h₁.choose_spec
  let F₂ := h₂.choose
  have h₃ := h₂.choose_spec
  let w₁ := h₃.choose
  have h₄ := h₃.choose_spec
  let w₂ := h₄.choose
  obtain ⟨hv_ext, himg, hpre, hF₁, hF₂, hFne, hinter, huniq, hw₁_norm, hw₁_mem,
      hw₂_norm, hw₂_mem, hw_li, hnc⟩ := h₄.choose_spec
  exact
    { vertex := v, facet₁ := F₁, facet₂ := F₂, normal₁ := w₁, normal₂ := w₂
      vertex_mem_extremePoints := hv_ext, image_eq := himg, eq_inter_preimage := hpre
      isFacet₁ := hF₁, isFacet₂ := hF₂, ne_facets := hFne, eq_inter := hinter
      facet_subset_eq := huniq, norm_normal₁ := hw₁_norm, normal₁_mem := hw₁_mem
      norm_normal₂ := hw₂_norm, normal₂_mem := hw₂_mem, linearIndependent := hw_li
      normalCone_eq := hnc }

private def BeltSubfacetProj.openSector {P G K : Set E} (d : BeltSubfacetProj P G K) :
    Set (vectorSpan ℝ G)ᗮ :=
  {ω | ⟪ω, d.normal₁⟫ < 0 ∧ ⟪ω, d.normal₂⟫ < 0}

private def BeltSubfacetProj.closedSector {P G K : Set E} (d : BeltSubfacetProj P G K) :
    Set (vectorSpan ℝ G)ᗮ :=
  {ω | ⟪ω, d.normal₁⟫ ≤ 0 ∧ ⟪ω, d.normal₂⟫ ≤ 0}

private lemma beltSubfacetProj_angle_props {P G K : Set E}
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2) (d : BeltSubfacetProj P G K) :
    let σ := circleAngleMeasure hW
    let θ := (σ d.openSector).toReal
    0 < θ ∧ θ < Real.pi ∧ σ d.openSector = ENNReal.ofReal θ ∧
      σ d.closedSector = ENNReal.ofReal θ ∧
      (σ (normalCone (subfacetProj G '' P) {d.vertex})).toReal = Real.pi - θ := by
  intro σ θ
  obtain ⟨δ, ⟨hδ0, hδπ⟩, hN, hU, hC⟩ :=
    circleAngleMeasure_dual_cone hW d.norm_normal₁ d.norm_normal₂ d.linearIndependent
  rw [← d.normalCone_eq] at hN
  have hθ_eq : θ = Real.pi - δ := by
    dsimp only [θ, BeltSubfacetProj.openSector]
    rw [hU, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · dsimp only [BeltSubfacetProj.openSector]; rw [hθ_eq, hU]
  · dsimp only [BeltSubfacetProj.closedSector]; rw [hθ_eq, hC]
  · rw [hN, ENNReal.toReal_ofReal hδ0.le, hθ_eq]; ring

private lemma sum_subfacet_angles_eq {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2)
    [Fintype {K : Set E // BeltSubfacet P G K}] {m : ℕ}
    (hcard_ℬ : Fintype.card {K : Set E // BeltSubfacet P G K} = 2 * m)
    (huniq_v : ∀ v ∈ (subfacetProj G '' P).extremePoints ℝ,
      ∃! K ∈ {K : Set E | BeltSubfacet P G K}, subfacetProj G '' K = {v})
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val) :
    ∑ K : {K : Set E // BeltSubfacet P G K},
      (circleAngleMeasure hW (projOf K).openSector).toReal = (2 * (m : ℝ) - 2) * Real.pi := by
  let σ := circleAngleMeasure hW
  let Q := subfacetProj G '' P
  obtain ⟨hQ, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  have hvOf_inj : Function.Injective
      (fun K : {K : Set E // BeltSubfacet P G K} ↦ (projOf K).vertex) := fun K₁ K₂ hEq ↦
    Subtype.ext <| by
      dsimp only at hEq
      rw [(projOf K₁).eq_inter_preimage, (projOf K₂).eq_inter_preimage, hEq]
  have hcov : (⋃ K ∈ (Finset.univ : Finset {K : Set E // BeltSubfacet P G K}),
      normalCone Q {(projOf K).vertex}) = Set.univ := by
    rw [← normalCone_extremePoints_cover hQ (hQint.mono interior_subset)]
    ext w; simp only [Set.mem_iUnion, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun ⟨K, hw⟩ ↦ ⟨(projOf K).vertex, (projOf K).vertex_mem_extremePoints, hw⟩,
      fun ⟨v, hv, hw⟩ ↦ ?_⟩
    obtain ⟨K, ⟨hKb, hKimg⟩, -⟩ := huniq_v v hv
    have hv_eq : (projOf ⟨K, hKb⟩).vertex = v :=
      singleton_eq_singleton_iff.mp ((projOf ⟨K, hKb⟩).image_eq.symm.trans hKimg)
    exact ⟨⟨K, hKb⟩, hv_eq.symm ▸ hw⟩
  have hpw : Set.Pairwise (↑(Finset.univ : Finset {K : Set E // BeltSubfacet P G K}))
      (Function.onFun (AEDisjoint σ) fun K ↦ normalCone Q {(projOf K).vertex}) :=
    fun K₁ _ K₂ _ hne ↦ measure_mono_null
      (normalCone_inter_subset_orth (projOf K₁).vertex_mem_extremePoints.left
        (projOf K₂).vertex_mem_extremePoints.left)
      (circleAngleMeasure_orth_eq_zero hW (sub_ne_zero.mpr fun h ↦ hne (hvOf_inj h)))
  have hmeas_sum := measure_biUnion_finset₀ hpw
    (fun K _ ↦ (isClosed_normalCone Q {(projOf K).vertex}).measurableSet.nullMeasurableSet)
  rw [hcov, circleAngleMeasure_univ hW] at hmeas_sum
  have hsum_nc : ∑ K : {K : Set E // BeltSubfacet P G K},
      (σ (normalCone Q {(projOf K).vertex})).toReal = 2 * Real.pi := by
    have htoReal := congrArg ENNReal.toReal hmeas_sum
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top σ _)]
      at htoReal
    exact htoReal.symm
  have h1 : ∑ K : {K : Set E // BeltSubfacet P G K},
        (σ (normalCone Q {(projOf K).vertex})).toReal =
      ∑ K : {K : Set E // BeltSubfacet P G K}, (Real.pi - (σ (projOf K).openSector).toReal) :=
    Finset.sum_congr rfl fun K _ ↦
      (beltSubfacetProj_angle_props hW (projOf K)).right.right.right.right
  rw [hsum_nc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_ℬ, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat] at h1
  linarith

private lemma not_vectorSpan_le_of_badFace {P G K : Set E}
    (hPint : (interior P).Nonempty) (hG : IsSubfacet P G)
    (hbelt_eq : belt P G = {F : Set E | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F})
    (hall_K : ∀ K : Set E, IsSubfacet P K → vectorSpan ℝ K = vectorSpan ℝ G →
      BeltSubfacet P G K)
    (hK_face : IsFace P K) (hK_ne : K.Nonempty) (hKneP : K ≠ P)
    (hKnℬ : ¬ BeltSubfacet P G K) (hKnBelt : K ∉ belt P G) :
    ¬ (vectorSpan ℝ G ≤ vectorSpan ℝ K) := by
  intro hle
  have hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
  have haffP : affineSpan ℝ P = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hPint) ▸ affineSpan_mono ℝ interior_subset)
  have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [← direction_affineSpan, haffP, AffineSubspace.direction_top, finrank_top]
  have hdimL : Module.finrank ℝ (vectorSpan ℝ G) = Module.finrank ℝ E - 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ G); omega
  have hdimK_ge : Module.finrank ℝ (vectorSpan ℝ G) ≤ Module.finrank ℝ (vectorSpan ℝ K) :=
    Submodule.finrank_mono hle
  have hdimK_lt : Module.finrank ℝ (vectorSpan ℝ K) < Module.finrank ℝ E := by
    obtain ⟨u, hu⟩ := (isFace_iff_exists_supportFaceSet hK_ne).mp hK_face
    have hu_ne : u ≠ 0 := fun h0 ↦ hKneP (by rw [hu, h0, supportFaceSet_zero])
    have hu_orth : u ∈ (vectorSpan ℝ K)ᗮ :=
      normalCone_subset_orthogonal_vectorSpan P K (hu ▸ Subset.rfl)
    have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ K)ᗮ :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨u, hu_orth⟩, fun h0 ↦ hu_ne (congrArg Subtype.val h0)⟩
    have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ K); omega
  have hE2 : 2 ≤ Module.finrank ℝ E := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ G); omega
  have hcases : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E - 1 ∨
      Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E - 2 := by omega
  rcases hcases with h1 | h2
  · have hK_fac : IsFacet P K := by
      rw [isFacet_iff_finrank_vectorSpan, hdimP]; exact ⟨hK_face, hK_ne, by omega⟩
    exact hKnBelt (hbelt_eq.symm ▸ ⟨hK_fac, hle⟩)
  · have hK_sf : IsSubfacet P K := by
      rw [isSubfacet_iff, affineDim_def, affineDim_def, hdimP]; exact ⟨hK_face, hK_ne, by omega⟩
    exact hKnℬ (hall_K K hK_sf (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm)

private lemma measure_badSlice_eq_zero {G : Set E} {T : Set E} (hTc : T.Countable)
    {BadFaces : Set (Set E)} (hBad_fin : BadFaces.Finite)
    (hBad_not_le : ∀ K ∈ BadFaces, ¬ (vectorSpan ℝ G ≤ vectorSpan ℝ K))
    [MeasurableSpace (vectorSpan ℝ G)] [BorelSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G)) [Measure.IsAddHaarMeasure μL] (y : (vectorSpan ℝ G)ᗮ) :
    μL (⋃ s ∈ T, ⋃ K ∈ BadFaces, {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ s +ᵥ K}) = 0 := by
  let L := vectorSpan ℝ G
  refine (measure_biUnion_null_iff hTc).mpr fun s _ ↦
    (measure_biUnion_null_iff hBad_fin.countable).mpr fun K hK ↦ ?_
  set S : Set L := {z : L | (y : E) + (z : E) ∈ s +ᵥ K}
  by_cases hemp : S = ∅
  · rw [hemp, measure_empty]
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  let M : Submodule ℝ L := (vectorSpan ℝ K).comap L.subtype
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ hBad_not_le K hK fun x hxL ↦ by
    have hxM : (⟨x, hxL⟩ : L) ∈ M := htop ▸ Submodule.mem_top
    exact hxM
  have hS_sub : S ⊆ z₀ +ᵥ (M : Set L) := fun z hz ↦ by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe, Submodule.mem_comap,
      Submodule.coe_subtype]
    obtain ⟨p, hpK, hzp⟩ := hz
    obtain ⟨p₀, hp₀K, hz₀p₀⟩ := hz₀
    have hdiff : ((-z₀ + z : L) : E) = p - p₀ := by
      rw [Submodule.coe_add, Submodule.coe_neg]
      have h1 : (y : E) + (z : E) = s + p := hzp.symm
      have h2 : (y : E) + (z₀ : E) = s + p₀ := hz₀p₀.symm
      have hsub : ((y : E) + (z : E)) - ((y : E) + (z₀ : E)) = (s + p) - (s + p₀) := by rw [h1, h2]
      have h3 : (z : E) - (z₀ : E) = p - p₀ := by convert hsub using 1 <;> abel
      rw [← h3]; abel
    rw [hdiff]; exact vsub_mem_vectorSpan ℝ hpK hp₀K
  refine measure_mono_null hS_sub ?_
  rw [measure_vadd]
  exact Measure.addHaar_submodule μL M hM_ne_top

private lemma minimalFace_mem_belt_or_subfacets
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G) {G₀' : Set E} (hG₀'b : BeltSubfacet P G G₀')
    {t₀ s : E} (ht₀T : t₀ ∈ T) (hsT : s ∈ T)
    {y : (vectorSpan ℝ G)ᗮ} {z : vectorSpan ℝ G}
    (hxt₀ : (y : E) + (z : E) ∈ t₀ +ᵥ intrinsicInterior ℝ G₀')
    (hxs : (y : E) + (z : E) ∈ s +ᵥ P)
    (hzN : z ∉ ⋃ r ∈ T, ⋃ K ∈
      {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧ ¬ BeltSubfacet P G K ∧ K ∉ belt P G},
      {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ r +ᵥ K}) :
    BeltSubfacet P G (minimalFace P ((-s) +ᵥ ((y : E) + (z : E)))) ∨
      minimalFace P ((-s) +ᵥ ((y : E) + (z : E))) ∈ belt P G := by
  let x : E := (y : E) + (z : E)
  have hpx : (-s) +ᵥ x ∈ P := Set.mem_vadd_set_iff_neg_vadd_mem.mp hxs
  have hxt₀P : x ∈ t₀ +ᵥ P :=
    vadd_set_mono (intrinsicInterior_subset.trans (hG₀'b.isSubfacet hP hG).isFace.subset) hxt₀
  have hK_neP : minimalFace P ((-s) +ᵥ x) ≠ P := fun heq ↦ by
    have hri : (-s) +ᵥ x ∈ intrinsicInterior ℝ P :=
      heq ▸ mem_intrinsicInterior_minimalFace hP hpx
    have haffP : affineSpan ℝ P = ⊤ :=
      hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp h.nonempty_interior
    have hx_intP : (-s) +ᵥ x ∈ interior P := by
      rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hri
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset hri.right fun q hq ↦
        hq (haffP ▸ AffineSubspace.mem_top ℝ E q)
    have hx_ints : x ∈ interior (s +ᵥ P) := by
      rwa [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
    by_cases hst : s = t₀
    · subst hst
      have hKeq : G₀' = minimalFace P ((-s) +ᵥ x) :=
        (eq_minimalFace_iff_mem_intrinsicInterior hP (hG₀'b.isSubfacet hP hG).isFace hpx).mpr
          (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxt₀)
      exact (hG₀'b.isSubfacet hP hG).ne (hKeq.trans heq)
    · have hcl : t₀ +ᵥ P = closure (interior (t₀ +ᵥ P)) := by
        have h1 : closure (interior P) = P :=
          hP.convex.closure_interior_eq_closure_of_nonempty_interior h.nonempty_interior |>.trans
            hP.isCompact.isClosed.closure_eq
        have h2 : t₀ +ᵥ P = (Homeomorph.addLeft t₀) '' P := rfl
        have h3 : interior (t₀ +ᵥ P) = (Homeomorph.addLeft t₀) '' interior P := by
          rw [interior_vadd_set]; rfl
        rw [h3, ← (Homeomorph.addLeft t₀).image_closure, h1, h2]
      obtain ⟨q, hqs, hqt⟩ :=
        mem_closure_iff.mp (hcl ▸ hxt₀P) (interior (s +ᵥ P)) isOpen_interior hx_ints
      exact Set.disjoint_left.mp (h.disjoint_interior s hsT t₀ ht₀T hst) hqs hqt
  by_contra hneither; push Not at hneither
  obtain ⟨hnℬ, hnBelt⟩ := hneither
  have hbad : minimalFace P ((-s) +ᵥ x) ∈
      {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧ ¬ BeltSubfacet P G K ∧ K ∉ belt P G} :=
    ⟨isFace_minimalFace hP hpx, minimalFace_nonempty P ((-s) +ᵥ x), hK_neP, hnℬ, hnBelt⟩
  exact hzN (Set.mem_iUnion₂.mpr ⟨s, hsT, Set.mem_iUnion₂.mpr ⟨minimalFace P ((-s) +ᵥ x), hbad,
    Set.mem_vadd_set_iff_neg_vadd_mem.mpr (mem_minimalFace P ((-s) +ᵥ x))⟩⟩)

omit [FiniteDimensional ℝ E] in
private lemma inward_step_scaled_mem_interior {P : Set E} {s x v : E} {r : ℝ} (hr : 0 < r)
    (hstep : ∀ ε : ℝ, 0 < ε → ‖ε • v‖ < r → ((-s) +ᵥ x) + ε • v ∈ interior P) :
    ∃ r' : ℝ, 0 < r' ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) r', x + ε • v ∈ interior (s +ᵥ P) := by
  refine ⟨r / (‖v‖ + 1), div_pos hr (by positivity), fun ε ⟨hε0, hεr⟩ ↦ ?_⟩
  rw [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
  have hnorm : ‖ε • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    rw [lt_div_iff₀ (by positivity)] at hεr
    nlinarith
  convert hstep ε hε0 hnorm using 1
  simp only [vadd_eq_add]; abel

private lemma exists_incident_tile_along_ray
    {P T : Set E} (h : IsTranslationalTilingData P T) (x : E) (v : E) :
    ∃ s ∈ T, x ∈ s +ᵥ P ∧ ∀ u ∈ normalCone P (minimalFace P ((-s) +ᵥ x)), ⟪v, u⟫ ≤ 0 := by
  have hstep_n : ∀ n : ℕ, ∃ s ∈ T, x + (1 / (n + 1 : ℝ)) • v ∈ s +ᵥ P := fun n ↦ by
    obtain ⟨s, hsT, hxs⟩ := Set.mem_iUnion₂.mp (h.iUnion_vadd_eq_univ ▸ Set.mem_univ _)
    exact ⟨s, hsT, hxs⟩
  choose sn hsnT hxsn using hstep_n
  let Bset : Set E := {s ∈ T | ((s +ᵥ P) ∩ Metric.closedBall x (‖v‖ + 1)).Nonempty}
  have hBfin : Bset.Finite := h.finite_inter_bounded Metric.isBounded_closedBall
  have hsn_in : ∀ n : ℕ, sn n ∈ Bset := fun n ↦ by
    refine ⟨hsnT n, x + (1 / (n + 1 : ℝ)) • v, hxsn n, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hle1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith [norm_nonneg v]
  let _ : Finite Bset := hBfin.to_subtype
  obtain ⟨⟨s, hsT, _⟩, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨sn n, hsn_in n⟩ : Bset))
  have hinf' : {n : ℕ | sn n = s}.Infinite :=
    (Set.infinite_coe_iff.mp hinf).mono fun _ hn ↦ congrArg Subtype.val hn
  have hxsP : x ∈ s +ᵥ P := by
    have htend : Tendsto (fun n : ℕ ↦ x + (1 / (n + 1 : ℝ)) • v) atTop (𝓝 x) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add (h0.smul_const v)
    refine (h.isCompact.vadd s).isClosed.mem_of_frequently_of_tendsto ?_ htend
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hN⟩ := hinf'.exists_gt N
    exact ⟨n, hN.le, hn ▸ hxsn n⟩
  obtain ⟨n₀, hn₀⟩ := hinf'.nonempty
  refine ⟨s, hsT, hxsP, fun u hu ↦ ?_⟩
  have hε_pos : (0 : ℝ) < 1 / (n₀ + 1 : ℝ) := by positivity
  have hmem : (-s) +ᵥ (x + (1 / (n₀ + 1 : ℝ)) • v) ∈ P :=
    Set.mem_vadd_set_iff_neg_vadd_mem.mp (hn₀ ▸ hxsn n₀)
  have hle := (hu (mem_minimalFace P ((-s) +ᵥ x))).right _ hmem
  have heq : (-s) +ᵥ (x + (1 / (n₀ + 1 : ℝ)) • v) = ((-s) +ᵥ x) + (1 / (n₀ + 1 : ℝ)) • v := by
    simp only [vadd_eq_add]; abel
  rw [heq, inner_add_left, real_inner_smul_left] at hle
  exact nonpos_of_mul_nonpos_right (by linarith) hε_pos

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma subfacet_angle_sum_le_two_pi_div_three_mul_card
    {Sx_sub Sx_fac : Finset E} {f : E → ℝ}
    (hsub_ne : Sx_sub.Nonempty)
    (hsub_pos : ∀ s ∈ Sx_sub, 0 < f s) (hsub_lt : ∀ s ∈ Sx_sub, f s < Real.pi)
    (heq : (∑ s ∈ Sx_sub, f s) + (Sx_fac.card : ℝ) * Real.pi = 2 * Real.pi) :
    ∑ s ∈ Sx_sub, f s ≤ (2 * Real.pi / 3) * (Sx_sub.card : ℝ) := by
  have hΘ_pos : 0 < ∑ s ∈ Sx_sub, f s := Finset.sum_pos hsub_pos hsub_ne
  have hℓ_lt : Sx_fac.card < 2 := by
    by_contra hge; push Not at hge
    have h2 : (2 : ℝ) ≤ (Sx_fac.card : ℝ) := by exact_mod_cast hge
    nlinarith [Real.pi_pos]
  have hΘ_lt_kπ : ∑ s ∈ Sx_sub, f s < (Sx_sub.card : ℝ) * Real.pi := by
    calc ∑ s ∈ Sx_sub, f s < ∑ _s ∈ Sx_sub, Real.pi := Finset.sum_lt_sum_of_nonempty hsub_ne hsub_lt
      _ = (Sx_sub.card : ℝ) * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]
  have hℓ_cases : Sx_fac.card = 0 ∨ Sx_fac.card = 1 := by omega
  rcases hℓ_cases with hℓ0 | hℓ1
  · rw [hℓ0, Nat.cast_zero, zero_mul, add_zero] at heq
    have hk_gt2 : (2 : ℝ) < (Sx_sub.card : ℝ) := by nlinarith [Real.pi_pos]
    have hk_ge3 : 3 ≤ Sx_sub.card := by
      have : (2 : ℕ) < Sx_sub.card := by exact_mod_cast hk_gt2
      omega
    have hk3 : (3 : ℝ) ≤ (Sx_sub.card : ℝ) := by exact_mod_cast hk_ge3
    nlinarith [Real.pi_pos]
  · rw [hℓ1, Nat.cast_one, one_mul] at heq
    have hk_gt1 : (1 : ℝ) < (Sx_sub.card : ℝ) := by nlinarith [Real.pi_pos]
    have hk_ge2 : 2 ≤ Sx_sub.card := by
      have : (1 : ℕ) < Sx_sub.card := by exact_mod_cast hk_gt1
      omega
    have hk2 : (2 : ℝ) ≤ (Sx_sub.card : ℝ) := by exact_mod_cast hk_ge2
    nlinarith [Real.pi_pos]

open Classical in
private lemma openSector_inward_step
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val)
    (facNormal : ∀ F ∈ belt P G, {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F})
    {x s : E} (hsP : x ∈ s +ᵥ P)
    (hKof : BeltSubfacet P G (minimalFace P ((-s) +ᵥ x)) ∨
      minimalFace P ((-s) +ᵥ x) ∈ belt P G)
    {ω : (vectorSpan ℝ G)ᗮ}
    (hω : ω ∈ if hℬs : BeltSubfacet P G (minimalFace P ((-s) +ᵥ x))
      then (projOf ⟨minimalFace P ((-s) +ᵥ x), hℬs⟩).openSector
      else if hFs : minimalFace P ((-s) +ᵥ x) ∈ belt P G
        then {ω | ⟪ω, (facNormal (minimalFace P ((-s) +ᵥ x)) hFs).val⟫ < 0}
      else ∅) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) r, x + ε • (ω : E) ∈ interior (s +ᵥ P) := by
  have hpx : (-s) +ᵥ x ∈ P := Set.mem_vadd_set_iff_neg_vadd_mem.mp hsP
  have hri := mem_intrinsicInterior_minimalFace hP hpx
  by_cases hℬs : BeltSubfacet P G (minimalFace P ((-s) +ᵥ x))
  · simp only [hℬs, ↓reduceDIte] at hω
    let d := projOf ⟨minimalFace P ((-s) +ᵥ x), hℬs⟩
    obtain ⟨r, hr, hstep⟩ := exists_pos_inward_mem_interior_subfacet hP h.nonempty_interior
      (hℬs.isSubfacet hP hG) d.isFacet₁ d.isFacet₂
      (d.eq_inter.le.trans Set.inter_subset_left) (d.eq_inter.le.trans Set.inter_subset_right)
      d.facet_subset_eq d.norm_normal₁ d.normal₁_mem d.norm_normal₂ d.normal₂_mem hri
    refine inward_step_scaled_mem_interior hr fun ε hε0 hnorm ↦
      hstep (ε • (ω : E)) hnorm ?_ ?_
    · rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hε0 hω.left
    · rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hε0 hω.right
  · have hFs : minimalFace P ((-s) +ᵥ x) ∈ belt P G := hKof.resolve_left hℬs
    simp only [hℬs, hFs, ↓reduceDIte] at hω
    obtain ⟨hw₀_norm, hw₀_mem⟩ := (facNormal (minimalFace P ((-s) +ᵥ x)) hFs).property
    obtain ⟨r, hr, hstep⟩ := exists_pos_inward_mem_interior_facet hP h.nonempty_interior
      hFs.left hw₀_norm hw₀_mem hri
    refine inward_step_scaled_mem_interior hr fun ε hε0 hnorm ↦ hstep (ε • (ω : E)) hnorm ?_
    have hω' : ⟪(ω : E), ((facNormal (minimalFace P ((-s) +ᵥ x)) hFs).val : E)⟫ < 0 := hω
    rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hε0 hω'

open Classical in
private lemma openSectors_disjoint_and_closedSectors_cover
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val)
    (facNormal : ∀ F ∈ belt P G, {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F})
    {x : E} {Sx : Finset E} (hSx_mem : ∀ s, s ∈ Sx ↔ s ∈ T ∧ x ∈ s +ᵥ P)
    (hKof_case : ∀ s ∈ Sx,
      BeltSubfacet P G (minimalFace P ((-s) +ᵥ x)) ∨ minimalFace P ((-s) +ᵥ x) ∈ belt P G) :
    let Kof : E → Set E := fun s ↦ minimalFace P ((-s) +ᵥ x)
    let U_s : E → Set (vectorSpan ℝ G)ᗮ := fun s ↦
      if hℬs : BeltSubfacet P G (Kof s) then (projOf ⟨Kof s, hℬs⟩).openSector
      else if hFs : Kof s ∈ belt P G then {ω | ⟪ω, (facNormal (Kof s) hFs).val⟫ < 0}
      else ∅
    let C_s : E → Set (vectorSpan ℝ G)ᗮ := fun s ↦
      if hℬs : BeltSubfacet P G (Kof s) then (projOf ⟨Kof s, hℬs⟩).closedSector
      else if hFs : Kof s ∈ belt P G then {ω | ⟪ω, (facNormal (Kof s) hFs).val⟫ ≤ 0}
      else ∅
    Set.PairwiseDisjoint (Sx : Set E) U_s ∧ (⋃ s ∈ Sx, C_s s) = Set.univ := by
  intro Kof U_s C_s
  refine ⟨fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro ω hω₁ hω₂
    obtain ⟨r₁, hr₁, hstep₁⟩ := openSector_inward_step h hP hG projOf facNormal
      ((hSx_mem s₁).mp hs₁).right (hKof_case s₁ hs₁) hω₁
    obtain ⟨r₂, hr₂, hstep₂⟩ := openSector_inward_step h hP hG projOf facNormal
      ((hSx_mem s₂).mp hs₂).right (hKof_case s₂ hs₂) hω₂
    let ε : ℝ := min r₁ r₂ / 2
    have hε_pos : 0 < ε := half_pos (lt_min hr₁ hr₂)
    exact Set.disjoint_left.mp
      (h.disjoint_interior s₁ ((hSx_mem s₁).mp hs₁).left s₂ ((hSx_mem s₂).mp hs₂).left hne)
      (hstep₁ ε ⟨hε_pos, by dsimp only [ε]; linarith [min_le_left r₁ r₂]⟩)
      (hstep₂ ε ⟨hε_pos, by dsimp only [ε]; linarith [min_le_right r₁ r₂]⟩)
  · ext ω; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨s, hsT, hxsP, hstep_pos⟩ := exists_incident_tile_along_ray h x (ω : E)
    have hsSx : s ∈ Sx := (hSx_mem s).mpr ⟨hsT, hxsP⟩
    refine ⟨s, hsSx, ?_⟩
    by_cases hℬs : BeltSubfacet P G (Kof s)
    · simp only [C_s, hℬs, ↓reduceDIte]
      let d := projOf ⟨Kof s, hℬs⟩
      exact ⟨hstep_pos _ (normalCone_antitone P (d.eq_inter.le.trans Set.inter_subset_left)
          d.normal₁_mem),
        hstep_pos _ (normalCone_antitone P (d.eq_inter.le.trans Set.inter_subset_right)
          d.normal₂_mem)⟩
    · have hFs : Kof s ∈ belt P G := (hKof_case s hsSx).resolve_left hℬs
      simp only [C_s, hℬs, hFs, ↓reduceDIte]
      exact hstep_pos _ (facNormal (Kof s) hFs).property.right

open Classical in
private lemma sum_openSector_measure_eq_two_pi
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2)
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val)
    (facNormal : ∀ F ∈ belt P G, {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F})
    {x : E} {Sx : Finset E} (hSx_mem : ∀ s, s ∈ Sx ↔ s ∈ T ∧ x ∈ s +ᵥ P)
    (hKof_case : ∀ s ∈ Sx,
      BeltSubfacet P G (minimalFace P ((-s) +ᵥ x)) ∨ minimalFace P ((-s) +ᵥ x) ∈ belt P G) :
    let Kof : E → Set E := fun s ↦ minimalFace P ((-s) +ᵥ x)
    let U_s : E → Set (vectorSpan ℝ G)ᗮ := fun s ↦
      if hℬs : BeltSubfacet P G (Kof s) then (projOf ⟨Kof s, hℬs⟩).openSector
      else if hFs : Kof s ∈ belt P G then {ω | ⟪ω, (facNormal (Kof s) hFs).val⟫ < 0}
      else ∅
    ∑ s ∈ Sx, (circleAngleMeasure hW (U_s s)).toReal = 2 * Real.pi := by
  intro Kof U_s
  let σ := circleAngleMeasure hW
  let C_s : E → Set (vectorSpan ℝ G)ᗮ := fun s ↦
    if hℬs : BeltSubfacet P G (Kof s) then (projOf ⟨Kof s, hℬs⟩).closedSector
    else if hFs : Kof s ∈ belt P G then {ω | ⟪ω, (facNormal (Kof s) hFs).val⟫ ≤ 0}
    else ∅
  obtain ⟨hU_disj, hC_cov⟩ :=
    openSectors_disjoint_and_closedSectors_cover h hP hG projOf facNormal hSx_mem hKof_case
  have hU_meas : ∀ s ∈ Sx, MeasurableSet (U_s s) := fun s hs ↦ by
    by_cases hℬs : BeltSubfacet P G (Kof s)
    · simp only [U_s, hℬs, ↓reduceDIte, BeltSubfacetProj.openSector, Set.ofPred_and]
      exact ((isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const)).measurableSet
    · have hFs : Kof s ∈ belt P G := (hKof_case s hs).resolve_left hℬs
      simp only [U_s, hℬs, hFs, ↓reduceDIte]
      exact (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hUC_eq : ∀ s ∈ Sx, σ (U_s s) = σ (C_s s) := fun s hs ↦ by
    by_cases hℬs : BeltSubfacet P G (Kof s)
    · simp only [U_s, C_s, hℬs, ↓reduceDIte]
      obtain ⟨_, _, hU, hC, _⟩ := beltSubfacetProj_angle_props hW (projOf ⟨Kof s, hℬs⟩)
      rw [hU, hC]
    · have hFs : Kof s ∈ belt P G := (hKof_case s hs).resolve_left hℬs
      simp only [U_s, C_s, hℬs, hFs, ↓reduceDIte]
      rw [circleAngleMeasure_halfspace_lt hW (facNormal (Kof s) hFs).property.left,
        circleAngleMeasure_halfspace_le hW (facNormal (Kof s) hFs).property.left]
  have hle1 : ∑ s ∈ Sx, σ (U_s s) ≤ ENNReal.ofReal (2 * Real.pi) := by
    rw [← measure_biUnion_finset hU_disj hU_meas, ← circleAngleMeasure_univ hW]
    exact measure_mono (Set.subset_univ _)
  have hle2 : ENNReal.ofReal (2 * Real.pi) ≤ ∑ s ∈ Sx, σ (U_s s) := by
    rw [← circleAngleMeasure_univ hW, ← hC_cov]
    exact (measure_biUnion_finset_le Sx C_s).trans_eq
      (Finset.sum_congr rfl fun s hs ↦ (hUC_eq s hs).symm)
  have hreal := congrArg ENNReal.toReal (le_antisymm hle1 hle2)
  rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top σ _),
    ENNReal.toReal_ofReal (by positivity)] at hreal

open Classical in
private lemma thetaR_le_sum_subfacet_tiles
    {P T G : Set E} (hP : IsPolytope P) (hG : IsSubfacet P G)
    [Fintype {K : Set E // BeltSubfacet P G K}] (θ : {K : Set E // BeltSubfacet P G K} → ℝ)
    (hθ_nn : ∀ K, 0 ≤ θ K) {y : (vectorSpan ℝ G)ᗮ} {z : vectorSpan ℝ G}
    {SR Sx : Finset E} (hSR_T : ∀ t ∈ SR, t ∈ T)
    (hSx_mem : ∀ s, s ∈ Sx ↔ s ∈ T ∧ (y : E) + (z : E) ∈ s +ᵥ P) :
    let x : E := (y : E) + (z : E)
    let Kof : E → Set E := fun s ↦ minimalFace P ((-s) +ᵥ x)
    let Sx_sub : Finset E := Sx.filter (fun s ↦ BeltSubfacet P G (Kof s))
    (∑ t ∈ SR, ∑ G' : {K : Set E // BeltSubfacet P G K},
      Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
        (fun _ ↦ θ G') z) ≤
      ∑ s ∈ Sx_sub, if hℬs : BeltSubfacet P G (Kof s) then θ ⟨Kof s, hℬs⟩ else 0 := by
  intro x Kof Sx_sub
  have hinner : ∀ t ∈ SR,
      (∑ G' : {K : Set E // BeltSubfacet P G K},
        Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
          (fun _ ↦ θ G') z) ≤
      if t ∈ Sx_sub then
        (if hℬt : BeltSubfacet P G (Kof t) then θ ⟨Kof t, hℬt⟩ else 0) else 0 := by
    intro t ht
    by_cases ht_in : t ∈ Sx_sub
    · simp only [ht_in, ↓reduceIte]
      obtain ⟨htSx, hℬt⟩ := Finset.mem_filter.mp ht_in
      simp only [hℬt, ↓reduceDIte]
      have htP : (-t) +ᵥ x ∈ P := Set.mem_vadd_set_iff_neg_vadd_mem.mp ((hSx_mem t).mp htSx).right
      let Gt : {K : Set E // BeltSubfacet P G K} := ⟨Kof t, hℬt⟩
      refine le_of_eq ((Finset.sum_eq_single Gt (fun G' _ hne ↦ by
        refine Set.indicator_of_notMem (fun hmem ↦ hne (Subtype.ext ?_)) _
        exact (eq_minimalFace_iff_mem_intrinsicInterior hP
          (G'.property.isSubfacet hP hG).isFace htP).mpr
            (Set.mem_vadd_set_iff_neg_vadd_mem.mp hmem))
        (fun hnot ↦ (hnot (Finset.mem_univ Gt)).elim)).trans (by
          refine Set.indicator_of_mem ?_ _
          exact Set.mem_vadd_set_iff_neg_vadd_mem.mpr (mem_intrinsicInterior_minimalFace hP htP)))
    · simp only [ht_in, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun G' _ ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _)
      have htP : x ∈ t +ᵥ P :=
        vadd_set_mono (intrinsicInterior_subset.trans (G'.property.isSubfacet hP hG).isFace.subset)
          hmem
      have hKeq : G'.val = Kof t :=
        (eq_minimalFace_iff_mem_intrinsicInterior hP (G'.property.isSubfacet hP hG).isFace
          (Set.mem_vadd_set_iff_neg_vadd_mem.mp htP)).mpr
            (Set.mem_vadd_set_iff_neg_vadd_mem.mp hmem)
      exact ht_in (Finset.mem_filter.mpr ⟨(hSx_mem t).mpr ⟨hSR_T t ht, htP⟩, hKeq ▸ G'.property⟩)
  calc _ ≤ ∑ t ∈ SR, if t ∈ Sx_sub then
          (if hℬt : BeltSubfacet P G (Kof t) then θ ⟨Kof t, hℬt⟩ else 0) else 0 :=
        Finset.sum_le_sum hinner
    _ = ∑ t ∈ SR.filter (· ∈ Sx_sub),
          if hℬt : BeltSubfacet P G (Kof t) then θ ⟨Kof t, hℬt⟩ else 0 := by rw [Finset.sum_filter]
    _ ≤ ∑ s ∈ Sx_sub, if hℬs : BeltSubfacet P G (Kof s) then θ ⟨Kof s, hℬs⟩ else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun _ ht ↦ (Finset.mem_filter.mp ht).right)
          fun s _ _ ↦ by
            by_cases hℬs : BeltSubfacet P G (Kof s)
            · simp only [hℬs, ↓reduceDIte]; exact hθ_nn _
            · simp only [hℬs, ↓reduceDIte]; exact le_rfl

open Classical in
private lemma card_subfacet_tiles_le_kR'
    {P T G : Set E} (hP : IsPolytope P) [Fintype {K : Set E // BeltSubfacet P G K}]
    {y : (vectorSpan ℝ G)ᗮ} {z : vectorSpan ℝ G} {SR' Sx : Finset E}
    (hSx_sub : Sx ⊆ SR') (hSx_mem : ∀ s, s ∈ Sx ↔ s ∈ T ∧ (y : E) + (z : E) ∈ s +ᵥ P) :
    let Sx_sub : Finset E :=
      Sx.filter (fun s ↦ BeltSubfacet P G (minimalFace P ((-s) +ᵥ ((y : E) + (z : E)))))
    (Sx_sub.card : ℝ) ≤ ∑ s ∈ SR', ∑ G' : {K : Set E // BeltSubfacet P G K},
      Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ s +ᵥ intrinsicInterior ℝ G'.val}
        (fun _ ↦ (1 : ℝ)) z := by
  intro Sx_sub
  have hsub_SR' : Sx_sub ⊆ SR' := (Finset.filter_subset _ Sx).trans hSx_sub
  calc (Sx_sub.card : ℝ) = ∑ _s ∈ Sx_sub, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ Sx_sub, ∑ G' : {K : Set E // BeltSubfacet P G K},
          Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ s +ᵥ intrinsicInterior ℝ G'.val}
            (fun _ ↦ (1 : ℝ)) z := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        obtain ⟨hsSx, hℬs⟩ := Finset.mem_filter.mp hs
        have hsP : (-s) +ᵥ ((y : E) + (z : E)) ∈ P :=
          Set.mem_vadd_set_iff_neg_vadd_mem.mp ((hSx_mem s).mp hsSx).right
        let Gs : {K : Set E // BeltSubfacet P G K} :=
          ⟨minimalFace P ((-s) +ᵥ ((y : E) + (z : E))), hℬs⟩
        have hle := Finset.single_le_sum
          (f := fun G' : {K : Set E // BeltSubfacet P G K} ↦
            Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ s +ᵥ intrinsicInterior ℝ G'.val}
              (fun _ ↦ (1 : ℝ)) z)
          (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) (Finset.mem_univ Gs)
        have hmem : z ∈ {w : vectorSpan ℝ G | (y : E) + (w : E) ∈
            s +ᵥ intrinsicInterior ℝ Gs.val} :=
          Set.mem_vadd_set_iff_neg_vadd_mem.mpr (mem_intrinsicInterior_minimalFace hP hsP)
        have hval : Set.indicator
            {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ s +ᵥ intrinsicInterior ℝ Gs.val}
            (fun _ ↦ (1 : ℝ)) z = 1 := Set.indicator_of_mem hmem _
        linarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_SR' fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z

open Classical in
private lemma subfacet_tiles_angle_bound
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2)
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val)
    (facNormal : ∀ F ∈ belt P G, {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F})
    {x : E} {Sx : Finset E} (hSx_mem : ∀ s, s ∈ Sx ↔ s ∈ T ∧ x ∈ s +ᵥ P)
    (hKof_case : ∀ s ∈ Sx,
      BeltSubfacet P G (minimalFace P ((-s) +ᵥ x)) ∨ minimalFace P ((-s) +ᵥ x) ∈ belt P G)
    {t₀ : E} (ht₀_sub : t₀ ∈ Sx.filter (fun s : E ↦ BeltSubfacet P G (minimalFace P ((-s) +ᵥ x)))) :
    let Kof : E → Set E := fun s ↦ minimalFace P ((-s) +ᵥ x)
    let Sx_sub : Finset E := Sx.filter (fun s ↦ BeltSubfacet P G (Kof s))
    (∑ s ∈ Sx_sub, if hℬs : BeltSubfacet P G (Kof s) then
        (circleAngleMeasure hW (projOf ⟨Kof s, hℬs⟩).openSector).toReal else 0) ≤
      (2 * Real.pi / 3) * (Sx_sub.card : ℝ) := by
  intro Kof Sx_sub
  let Sx_fac : Finset E := Sx.filter (fun s ↦ ¬ BeltSubfacet P G (Kof s))
  let f : E → ℝ := fun s ↦ (circleAngleMeasure hW
    (if hℬs : BeltSubfacet P G (Kof s) then (projOf ⟨Kof s, hℬs⟩).openSector
      else if hFs : Kof s ∈ belt P G then {ω | ⟪ω, (facNormal (Kof s) hFs).val⟫ < 0}
      else ∅)).toReal
  have hsum_U : ∑ s ∈ Sx, f s = 2 * Real.pi :=
    sum_openSector_measure_eq_two_pi h hP hG hW projOf facNormal hSx_mem hKof_case
  have hfac_sum : ∑ s ∈ Sx_fac, f s = (Sx_fac.card : ℝ) * Real.pi := by
    calc _ = ∑ _s ∈ Sx_fac, Real.pi := Finset.sum_congr rfl fun s hs ↦ by
            obtain ⟨hsSx, hℬs⟩ := Finset.mem_filter.mp hs
            have hFs : Kof s ∈ belt P G := (hKof_case s hsSx).resolve_left hℬs
            simp only [f, hℬs, hFs, ↓reduceDIte]
            rw [circleAngleMeasure_halfspace_lt hW (facNormal (Kof s) hFs).property.left,
              ENNReal.toReal_ofReal Real.pi_pos.le]
      _ = (Sx_fac.card : ℝ) * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub_eq : ∑ s ∈ Sx_sub, f s =
      ∑ s ∈ Sx_sub, if hℬs : BeltSubfacet P G (Kof s) then
        (circleAngleMeasure hW (projOf ⟨Kof s, hℬs⟩).openSector).toReal else 0 :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hℬs : BeltSubfacet P G (Kof s) := (Finset.mem_filter.mp hs).right
      simp only [f, hℬs, ↓reduceDIte]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Sx (fun s ↦ BeltSubfacet P G (Kof s)) f).symm
  rw [hsum_U, hsub_eq, hfac_sum] at hsplit
  refine subfacet_angle_sum_le_two_pi_div_three_mul_card ⟨t₀, ht₀_sub⟩ ?_ ?_ hsplit.symm
  · intro s hs
    have hℬs : BeltSubfacet P G (Kof s) := (Finset.mem_filter.mp hs).right
    simp only [hℬs, ↓reduceDIte]
    exact (beltSubfacetProj_angle_props hW (projOf ⟨Kof s, hℬs⟩)).left
  · intro s hs
    have hℬs : BeltSubfacet P G (Kof s) := (Finset.mem_filter.mp hs).right
    simp only [hℬs, ↓reduceDIte]
    exact (beltSubfacetProj_angle_props hW (projOf ⟨Kof s, hℬs⟩)).right.left

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma hitting_tiles_subset_tileBall {P T : Set E} {D R : ℝ}
    (hD : ∀ p ∈ P, ‖p‖ ≤ D) {t₀ x : E} (ht₀_norm : ‖t₀‖ ≤ R) (hxt₀P : x ∈ t₀ +ᵥ P) :
    {s ∈ T | x ∈ s +ᵥ P} ⊆ tileBall T (R + 2 * D) := by
  rintro s ⟨hsT, hxs⟩
  obtain ⟨p₁, hp₁P, hp₁⟩ := hxt₀P
  obtain ⟨p₂, hp₂P, hp₂⟩ := hxs
  refine ⟨hsT, ?_⟩
  rw [eq_sub_of_add_eq (hp₂.trans hp₁.symm)]
  calc ‖t₀ + p₁ - p₂‖ ≤ ‖t₀ + p₁‖ + ‖p₂‖ := norm_sub_le _ _
    _ ≤ (‖t₀‖ + ‖p₁‖) + ‖p₂‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (R + D) + D := add_le_add (add_le_add ht₀_norm (hD p₁ hp₁P)) (hD p₂ hp₂P)
    _ = R + 2 * D := by ring

open Classical in
private lemma pointwise_thetaR_le_kR'
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2)
    [Fintype {K : Set E // BeltSubfacet P G K}]
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val)
    (facNormal : ∀ F ∈ belt P G, {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F})
    {D R : ℝ} (hD : ∀ p ∈ P, ‖p‖ ≤ D)
    {y : (vectorSpan ℝ G)ᗮ} {z : vectorSpan ℝ G}
    (hzN : z ∉ ⋃ s ∈ T, ⋃ K ∈
      {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧ ¬ BeltSubfacet P G K ∧ K ∉ belt P G},
      {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ s +ᵥ K}) :
    let SR : Finset E := (h.tileBall_finite R).toFinset
    let SR' : Finset E := (h.tileBall_finite (R + 2 * D)).toFinset
    let θ : {K : Set E // BeltSubfacet P G K} → ℝ :=
      fun K ↦ (circleAngleMeasure hW (projOf K).openSector).toReal
    (∑ t ∈ SR, ∑ G' : {K : Set E // BeltSubfacet P G K},
      Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
        (fun _ ↦ θ G') z) ≤
      (2 * Real.pi / 3) * (∑ s ∈ SR', ∑ G' : {K : Set E // BeltSubfacet P G K},
        Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ s +ᵥ intrinsicInterior ℝ G'.val}
          (fun _ ↦ (1 : ℝ)) z) := by
  intro SR SR' θ
  by_cases hΘ0 : (∑ t ∈ SR, ∑ G' : {K : Set E // BeltSubfacet P G K},
      Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
        (fun _ ↦ θ G') z) ≤ 0
  · exact hΘ0.trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z))
  push Not at hΘ0
  let x : E := (y : E) + (z : E)
  obtain ⟨t₀, ht₀SR, G₀', hxt₀⟩ : ∃ t₀ ∈ SR, ∃ G₀' : {K : Set E // BeltSubfacet P G K},
      x ∈ t₀ +ᵥ intrinsicInterior ℝ G₀'.val := by
    by_contra hnone; push Not at hnone
    have hzero : (∑ t ∈ SR, ∑ G' : {K : Set E // BeltSubfacet P G K},
        Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
          (fun _ ↦ θ G') z) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun G' _ ↦ by
        refine Set.indicator_of_notMem ?_ _; exact hnone t ht G'
    linarith
  obtain ⟨ht₀T, ht₀_norm⟩ := (Set.Finite.mem_toFinset _).mp ht₀SR
  have hxt₀P : x ∈ t₀ +ᵥ P := vadd_set_mono
    (intrinsicInterior_subset.trans (G₀'.property.isSubfacet hP hG).isFace.subset) hxt₀
  have hSx_sub_set := hitting_tiles_subset_tileBall (T := T) hD ht₀_norm hxt₀P
  let Sx : Finset E := ((h.tileBall_finite (R + 2 * D)).subset hSx_sub_set).toFinset
  have hSx_mem : ∀ s, s ∈ Sx ↔ s ∈ T ∧ x ∈ s +ᵥ P := fun _ ↦ Set.Finite.mem_toFinset _
  have hKof_case : ∀ s ∈ Sx, BeltSubfacet P G (minimalFace P ((-s) +ᵥ x)) ∨
      minimalFace P ((-s) +ᵥ x) ∈ belt P G := fun s hs ↦ by
    obtain ⟨hsT, hxs⟩ := (hSx_mem s).mp hs
    exact minimalFace_mem_belt_or_subfacets h hP hG G₀'.property ht₀T hsT hxt₀ hxs hzN
  have ht₀_sub : t₀ ∈ Sx.filter (fun s : E ↦ BeltSubfacet P G (minimalFace P ((-s) +ᵥ x))) := by
    refine Finset.mem_filter.mpr ⟨(hSx_mem t₀).mpr ⟨ht₀T, hxt₀P⟩, ?_⟩
    have hKeq : G₀'.val = minimalFace P ((-t₀) +ᵥ x) :=
      (eq_minimalFace_iff_mem_intrinsicInterior hP (G₀'.property.isSubfacet hP hG).isFace
        (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxt₀P)).mpr
          (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxt₀)
    exact hKeq ▸ G₀'.property
  have hΘ_le := thetaR_le_sum_subfacet_tiles hP hG θ
    (fun K ↦ (beltSubfacetProj_angle_props hW (projOf K)).left.le)
    (fun t ht ↦ ((h.tileBall_finite R).mem_toFinset.mp ht).left) hSx_mem
  have hcomb := subfacet_tiles_angle_bound h hP hG hW projOf facNormal hSx_mem hKof_case ht₀_sub
  have hk_ge := card_subfacet_tiles_le_kR' (SR' := SR') hP
    (fun s hs ↦ (h.tileBall_finite (R + 2 * D)).mem_toFinset.mpr
      (hSx_sub_set ((hSx_mem s).mp hs))) hSx_mem
  exact hΘ_le.trans (hcomb.trans (mul_le_mul_of_nonneg_left hk_ge (by positivity)))

open Classical in
private lemma integral_slice_indicator_eq {G : Set E}
    [MeasurableSpace (vectorSpan ℝ G)] [BorelSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G)) {volG : ℝ} (hvolG_pos : 0 < volG)
    {G' : Set E} {v' : (vectorSpan ℝ G)ᗮ} {t : E} {y : (vectorSpan ℝ G)ᗮ}
    (hslice :
      let S : Set (vectorSpan ℝ G) :=
        {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'}
      IsOpen S ∧ μL S < ⊤ ∧
        (y = subfacetProj G t + v' → μL S = ENNReal.ofReal volG) ∧
        (y ≠ subfacetProj G t + v' → μL S = 0))
    (c : ℝ) :
    Integrable
      (Set.indicator {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'}
        (fun _ ↦ c)) μL ∧
    (∫ z : vectorSpan ℝ G,
      Set.indicator {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'}
        (fun _ ↦ c) z ∂μL) =
      if y = subfacetProj G t + v' then volG * c else 0 := by
  obtain ⟨hopen, hlt, heq_y, hne_y⟩ := hslice
  refine ⟨(integrable_indicator_iff hopen.measurableSet).mpr (integrableOn_const hlt.ne), ?_⟩
  rw [integral_indicator_const c hopen.measurableSet, Measure.real, smul_eq_mul]
  by_cases hy : y = subfacetProj G t + v'
  · rw [heq_y hy, ENNReal.toReal_ofReal hvolG_pos.le]; simp only [hy, ↓reduceIte]
  · rw [hne_y hy]; simp only [hy, ↓reduceIte, ENNReal.toReal_zero, zero_mul]

open Classical in
private lemma sum_integral_slice_weighted {P G : Set E}
    [MeasurableSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G)) [Fintype {K : Set E // BeltSubfacet P G K}]
    (vOf : {K : Set E // BeltSubfacet P G K} → (vectorSpan ℝ G)ᗮ)
    (w : {K : Set E // BeltSubfacet P G K} → ℝ)
    {volG : ℝ} {S : Finset E} {Y : Finset (vectorSpan ℝ G)ᗮ}
    (hY_mem : ∀ t ∈ S, ∀ G' : {K : Set E // BeltSubfacet P G K}, subfacetProj G t + vOf G' ∈ Y)
    (hint : ∀ t ∈ S, ∀ (G' : {K : Set E // BeltSubfacet P G K}) (y : (vectorSpan ℝ G)ᗮ),
      Integrable (Set.indicator {z : vectorSpan ℝ G | (y : E) + (z : E) ∈
          t +ᵥ intrinsicInterior ℝ G'.val} (fun _ ↦ w G')) μL ∧
      (∫ z : vectorSpan ℝ G, Set.indicator {z : vectorSpan ℝ G | (y : E) + (z : E) ∈
          t +ᵥ intrinsicInterior ℝ G'.val} (fun _ ↦ w G') z ∂μL) =
        if y = subfacetProj G t + vOf G' then volG * w G' else 0) :
    (∑ y ∈ Y, ∫ z : vectorSpan ℝ G,
      (∑ t ∈ S, ∑ G' : {K : Set E // BeltSubfacet P G K},
        Set.indicator {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
          (fun _ ↦ w G') z) ∂μL) =
      (S.card : ℝ) * (∑ G' : {K : Set E // BeltSubfacet P G K}, w G') * volG := by
  have hterm : ∀ y ∈ Y,
      (∫ z : vectorSpan ℝ G, (∑ t ∈ S, ∑ G' : {K : Set E // BeltSubfacet P G K},
        Set.indicator {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
          (fun _ ↦ w G') z) ∂μL) =
      ∑ t ∈ S, ∑ G' : {K : Set E // BeltSubfacet P G K},
        if y = subfacetProj G t + vOf G' then volG * w G' else 0 := fun y _ ↦ by
    rw [MeasureTheory.integral_finsetSum S fun t ht ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun G' _ ↦ (hint t ht G' y).left]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun G' _ ↦ (hint t ht G' y).left]
    exact Finset.sum_congr rfl fun G' _ ↦ (hint t ht G' y).right
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hswap : ∀ t ∈ S,
      (∑ y ∈ Y, ∑ G' : {K : Set E // BeltSubfacet P G K},
        if y = subfacetProj G t + vOf G' then volG * w G' else 0) =
      volG * ∑ G' : {K : Set E // BeltSubfacet P G K}, w G' := fun t ht ↦ by
    rw [Finset.sum_comm]
    have hinner : ∀ G' : {K : Set E // BeltSubfacet P G K},
        (∑ y ∈ Y, if y = subfacetProj G t + vOf G' then volG * w G' else 0) = volG * w G' :=
      fun G' ↦ by
        rw [Finset.sum_ite_eq' Y (subfacetProj G t + vOf G')]
        simp only [hY_mem t ht G', ↓reduceIte]
    rw [Finset.sum_congr rfl fun G' _ ↦ hinner G', ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]; ring

private lemma belt_ratio_of_sum_ineq {m : ℕ} {volG a b : ℝ}
    (hvolG_pos : 0 < volG) (ha_pos : 0 < a)
    (hineq : a * ((2 * (m : ℝ) - 2) * Real.pi) * volG ≤
      (2 * Real.pi / 3) * (b * (2 * (m : ℝ)) * volG)) :
    (2 * (m : ℝ) - 2) ≤ (4 / 3 : ℝ) * (m : ℝ) * (b / a) := by
  have hfac_pos : 0 < Real.pi * volG := mul_pos Real.pi_pos hvolG_pos
  have hcancel : a * (2 * (m : ℝ) - 2) ≤ (4 / 3 : ℝ) * (m : ℝ) * b := by nlinarith
  rw [mul_div_assoc', le_div_iff₀ ha_pos]
  linarith

open Classical in
private lemma integral_slice_le_two_pi_div_three
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2)
    [MeasurableSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G)) [Fintype {K : Set E // BeltSubfacet P G K}]
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val)
    (facNormal : ∀ F ∈ belt P G, {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F})
    {D R : ℝ} (hD : ∀ p ∈ P, ‖p‖ ≤ D) (y : (vectorSpan ℝ G)ᗮ)
    (hN_null_y : μL (⋃ s ∈ T, ⋃ K ∈
      {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧ ¬ BeltSubfacet P G K ∧ K ∉ belt P G},
      {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ s +ᵥ K}) = 0)
    (hint : ∀ (t : E) (G' : {K : Set E // BeltSubfacet P G K}) (c : ℝ),
      Integrable (Set.indicator
        {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
        (fun _ ↦ c)) μL) :
    let SR : Finset E := (h.tileBall_finite R).toFinset
    let SR' : Finset E := (h.tileBall_finite (R + 2 * D)).toFinset
    let θ : {K : Set E // BeltSubfacet P G K} → ℝ :=
      fun K ↦ (circleAngleMeasure hW (projOf K).openSector).toReal
    (∫ z : vectorSpan ℝ G, (∑ t ∈ SR, ∑ G' : {K : Set E // BeltSubfacet P G K},
      Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ t +ᵥ intrinsicInterior ℝ G'.val}
        (fun _ ↦ θ G') z) ∂μL) ≤
    (2 * Real.pi / 3) * (∫ z : vectorSpan ℝ G, (∑ s ∈ SR',
      ∑ G' : {K : Set E // BeltSubfacet P G K},
        Set.indicator {w : vectorSpan ℝ G | (y : E) + (w : E) ∈ s +ᵥ intrinsicInterior ℝ G'.val}
          (fun _ ↦ (1 : ℝ)) z) ∂μL) := by
  intro SR SR' θ
  rw [← integral_const_mul]
  refine integral_mono_ae
    (MeasureTheory.integrable_finsetSum SR fun t _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun G' _ ↦ hint t G' (θ G'))
    ((MeasureTheory.integrable_finsetSum SR' fun s _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun G' _ ↦ hint s G' 1).const_mul _) ?_
  filter_upwards [compl_mem_ae_iff.mpr hN_null_y] with z hz
  exact pointwise_thetaR_le_kR' h hP hG hW projOf facNormal hD hz

open Classical in
private lemma belt_radius_ineq
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2)
    [MeasurableSpace (vectorSpan ℝ G)] [BorelSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G))
    [Fintype {K : Set E // BeltSubfacet P G K}] {m : ℕ}
    (hcard_ℬ : Fintype.card {K : Set E // BeltSubfacet P G K} = 2 * m)
    (projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val)
    (facNormal : ∀ F ∈ belt P G, {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F})
    (hsum_θ : ∑ K : {K : Set E // BeltSubfacet P G K},
      (circleAngleMeasure hW (projOf K).openSector).toReal = (2 * (m : ℝ) - 2) * Real.pi)
    {volG : ℝ} (hvolG_pos : 0 < volG)
    (hslice_vol : ∀ (G' : Set E), BeltSubfacet P G G' → ∀ (v' : (vectorSpan ℝ G)ᗮ),
      subfacetProj G '' G' = {v'} → ∀ (t : E) (y : (vectorSpan ℝ G)ᗮ),
        let S : Set (vectorSpan ℝ G) :=
          {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'}
        IsOpen S ∧ μL S < ⊤ ∧
          (y = subfacetProj G t + v' → μL S = ENNReal.ofReal volG) ∧
          (y ≠ subfacetProj G t + v' → μL S = 0))
    (hN_null : ∀ y : (vectorSpan ℝ G)ᗮ,
      μL (⋃ s ∈ T, ⋃ K ∈
        {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧ ¬ BeltSubfacet P G K ∧ K ∉ belt P G},
        {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ s +ᵥ K}) = 0)
    {D R : ℝ} (hD_pos : 0 < D) (hD : ∀ p ∈ P, ‖p‖ ≤ D) (hDR : D < R) :
    (2 * (m : ℝ) - 2) ≤ (4 / 3 : ℝ) * (m : ℝ) *
      (((tileBall T (R + 2 * D)).ncard : ℝ) / ((tileBall T R).ncard : ℝ)) := by
  let SR : Finset E := (h.tileBall_finite R).toFinset
  let SR' : Finset E := (h.tileBall_finite (R + 2 * D)).toFinset
  have hSR_sub : SR ⊆ SR' := fun t ht ↦ (Set.Finite.mem_toFinset _).mpr
    (tileBall_mono (by linarith) ((Set.Finite.mem_toFinset _).mp ht))
  let θ : {K : Set E // BeltSubfacet P G K} → ℝ :=
    fun K ↦ (circleAngleMeasure hW (projOf K).openSector).toReal
  let Y : Finset (vectorSpan ℝ G)ᗮ :=
    (SR' ×ˢ (Finset.univ : Finset {K : Set E // BeltSubfacet P G K})).image
      (fun p ↦ subfacetProj G p.fst + (projOf p.snd).vertex)
  have hint_ind (t : E) (G' : {K : Set E // BeltSubfacet P G K}) (y : (vectorSpan ℝ G)ᗮ) (c : ℝ) :=
    integral_slice_indicator_eq μL hvolG_pos
      (hslice_vol G'.val G'.property (projOf G').vertex (projOf G').image_eq t y) c
  have hY_mem (t : E) (ht : t ∈ SR') (G' : {K : Set E // BeltSubfacet P G K}) :
      subfacetProj G t + (projOf G').vertex ∈ Y :=
    Finset.mem_image.mpr ⟨(t, G'), Finset.mem_product.mpr ⟨ht, Finset.mem_univ G'⟩, rfl⟩
  have hInt_le := fun y (_ : y ∈ Y) ↦
    integral_slice_le_two_pi_div_three (R := R) h hP hG hW μL projOf facNormal hD y (hN_null y)
      (fun t G' c ↦ (hint_ind t G' y c).left)
  have hLHS := sum_integral_slice_weighted (Y := Y) μL (fun G' ↦ (projOf G').vertex) θ
    (fun t ht G' ↦ hY_mem t (hSR_sub ht) G') (fun t _ G' y ↦ hint_ind t G' y (θ G'))
  have hRHS := sum_integral_slice_weighted (Y := Y) μL (fun G' ↦ (projOf G').vertex)
    (fun _ ↦ (1 : ℝ)) hY_mem (fun s _ G' y ↦ hint_ind s G' y 1)
  rw [hsum_θ] at hLHS
  rw [Finset.sum_const, Finset.card_univ, hcard_ℬ, nsmul_eq_mul, mul_one, Nat.cast_mul,
    Nat.cast_ofNat] at hRHS
  have hsum_ineq : (SR.card : ℝ) * ((2 * (m : ℝ) - 2) * Real.pi) * volG ≤
      (2 * Real.pi / 3) * ((SR'.card : ℝ) * (2 * (m : ℝ)) * volG) :=
    hLHS.symm.trans_le ((Finset.sum_le_sum hInt_le).trans_eq
      ((Finset.mul_sum _ _ _).symm.trans (by rw [hRHS])))
  rw [← Set.ncard_eq_toFinset_card _ (h.tileBall_finite R),
    ← Set.ncard_eq_toFinset_card _ (h.tileBall_finite (R + 2 * D))] at hsum_ineq
  exact belt_ratio_of_sum_ineq hvolG_pos (Nat.cast_pos.mpr (h.tileBall_ncard_pos
    (fun p hp ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hD p hp) hDR)) hsum_ineq

private lemma belt_half_card_le_three
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)ᗮ] [BorelSpace (vectorSpan ℝ G)ᗮ]
    (hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2)
    [MeasurableSpace (vectorSpan ℝ G)] [BorelSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G)) [Measure.IsAddHaarMeasure μL]
    [Fintype {K : Set E // BeltSubfacet P G K}] {m : ℕ}
    (hcard_ℬ : Fintype.card {K : Set E // BeltSubfacet P G K} = 2 * m)
    (hbelt_eq : belt P G = {F : Set E | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F})
    (huniq_v : ∀ v ∈ (subfacetProj G '' P).extremePoints ℝ,
      ∃! K ∈ {K : Set E | BeltSubfacet P G K}, subfacetProj G '' K = {v})
    (hall_K : ∀ K : Set E, IsSubfacet P K → vectorSpan ℝ K = vectorSpan ℝ G →
      BeltSubfacet P G K) : m ≤ 3 := by
  classical
  let projOf : ∀ K : {K : Set E // BeltSubfacet P G K}, BeltSubfacetProj P G K.val := fun K ↦
    mkBeltSubfacetProj hP h.nonempty_interior hG (K.property.isSubfacet hP hG)
      K.property.vectorSpan_eq
  have hfac_ex : ∀ F ∈ belt P G, ∃ w : (vectorSpan ℝ G)ᗮ, ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F := by
    intro F hF
    obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ :=
      hP.existsUnique_unit_normal_of_isFacet h.nonempty_interior hF.left
    exact ⟨⟨u, (Submodule.orthogonal_le (hbelt_eq ▸ hF).right)
      (normalCone_subset_orthogonal_vectorSpan P F hu_mem)⟩, hu_norm, hu_mem⟩
  let facNormal : ∀ F ∈ belt P G,
      {w : (vectorSpan ℝ G)ᗮ // ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F} :=
    fun F hF ↦ ⟨(hfac_ex F hF).choose, (hfac_ex F hF).choose_spec⟩
  have hsum_θ := sum_subfacet_angles_eq hP h.nonempty_interior hW hcard_ℬ huniq_v projOf
  obtain ⟨volG, hvolG_pos, hslice_vol⟩ :=
    slice_intrinsicInterior_properties hP h.nonempty_interior hG μL
  have hBad_fin : {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧
      ¬ BeltSubfacet P G K ∧ K ∉ belt P G}.Finite :=
    hP.finite_faces.subset fun _ hK ↦ hK.left
  have hN_null : ∀ y : (vectorSpan ℝ G)ᗮ, μL (⋃ s ∈ T, ⋃ K ∈
      {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧ ¬ BeltSubfacet P G K ∧ K ∉ belt P G},
      {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ s +ᵥ K}) = 0 := fun y ↦
    measure_badSlice_eq_zero h.countable hBad_fin (fun K ⟨h1, h2, h3, h4, h5⟩ ↦
      not_vectorSpan_le_of_badFace h.nonempty_interior hG hbelt_eq hall_K h1 h2 h3 h4 h5) μL y
  obtain ⟨D, hD_pos, hD⟩ := h.isCompact.isBounded.exists_pos_norm_le
  have htend : Tendsto (fun R : ℝ ↦ (4 / 3 : ℝ) * (m : ℝ) *
      (((tileBall T (R + 2 * D)).ncard : ℝ) / ((tileBall T R).ncard : ℝ)))
      atTop (𝓝 ((4 / 3 : ℝ) * (m : ℝ) * 1)) :=
    (h.tendsto_tileBall_ncard_div (by positivity : (0 : ℝ) ≤ 2 * D)).const_mul _
  have hlim : (2 * (m : ℝ) - 2) ≤ (4 / 3 : ℝ) * (m : ℝ) * 1 :=
    ge_of_tendsto htend (by
      filter_upwards [eventually_gt_atTop D] with R hR
      exact belt_radius_ineq h hP hG hW μL hcard_ℬ projOf facNormal hsum_θ
        hvolG_pos hslice_vol hN_null hD_pos hD hR)
  exact_mod_cast (by linarith : (m : ℝ) ≤ 3)

end BeltBoundHelpers

section BeltBoundMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Belt cardinality bound for convex translational tiles** (McMullen 1980, Theorem 3): for every
subfacet `G` of a convex compact body with nonempty interior that tiles a finite-dimensional real
inner product space by a countable family of translates, the belt `belt P G` has cardinality
`4` or `6`. -/
theorem IsTranslationalTilingData.belt_ncard_eq_four_or_six
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hG : IsSubfacet P G) :
    (belt P G).ncard = 4 ∨ (belt P G).ncard = 6 := by
  classical
  have hP : IsPolytope P := h.isPolytope
  have hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F :=
    fun _ hF ↦ h.facet_isCentrallySymmetric hF
  have hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 :=
    hG.finrank_orthogonal_vectorSpan h.nonempty_interior
  obtain ⟨hℬ_fin, ⟨m, hm2, hbelt_card, hℬ_card⟩, huniq_v, hall_K⟩ :=
    beltSubfacet_vertex_structure hP h.nonempty_interior h.isCentrallySymmetric hFacSym hG
  have hbelt_eq := belt_eq_setOf_isFacet_vectorSpan_le hP h.nonempty_interior hFacSym hG
  let _ : MeasurableSpace (vectorSpan ℝ G)ᗮ := borel _
  have _ : BorelSpace (vectorSpan ℝ G)ᗮ := ⟨rfl⟩
  let _ : MeasurableSpace (vectorSpan ℝ G) := borel _
  have _ : BorelSpace (vectorSpan ℝ G) := ⟨rfl⟩
  let μL : Measure (vectorSpan ℝ G) := (stdOrthonormalBasis ℝ (vectorSpan ℝ G)).toBasis.addHaar
  let _ : Fintype {K : Set E // BeltSubfacet P G K} := hℬ_fin.fintype
  have hcard_ℬ : Fintype.card {K : Set E // BeltSubfacet P G K} = 2 * m := by
    rw [← hℬ_card, Set.ncard_eq_toFinset_card _ hℬ_fin, Set.Finite.card_toFinset]
    exact Fintype.card_congr (Equiv.refl _)
  have hm3 : m ≤ 3 :=
    belt_half_card_le_three h hP hG hW μL hcard_ℬ hbelt_eq huniq_v hall_K
  rw [hbelt_card]; omega

/-- **McMullen's necessity theorem (1980)**: every convex compact body with nonempty interior that
tiles a finite-dimensional real inner product space by a countable family of translates is a
parallelohedron (`Convex.IsParallelohedron`). -/
theorem IsTranslationalTilingData.isParallelohedron
    {P T : Set E} (h : IsTranslationalTilingData P T) :
    IsParallelohedron P :=
  ⟨h.isPolytope, h.nonempty_interior, h.isCentrallySymmetric,
    fun _ hF ↦ h.facet_isCentrallySymmetric hF,
    fun _ hG ↦ h.belt_ncard_eq_four_or_six hG⟩

end BeltBoundMain

end PaperLib.Geometry.Convex.Parallelohedron
