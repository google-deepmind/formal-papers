/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Geometry.Convex.Polytope.Divergence
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Tomography.Basic

import PaperLib.Analysis.Fourier.SpectralMeasure.TubePigeonhole
import PaperLib.Analysis.Fourier.SpectralMeasure.WeakTilingPolytope
import PaperLib.Geometry.Convex.Polytope.FourierAsymptotics
import PaperLib.Geometry.Convex.Polytope.MinkowskiUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Central Symmetry of Spectral Convex Bodies and Polytope Facets

Unconditional proofs under standard Lean axioms of central symmetry for compact convex spectral sets
and for facets of spectral convex polytopes in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`),
combining directional tube and subslab-phase pigeonhole results, polytope Fourier slab
asymptotics, weak-tiling polytopality, and Minkowski uniqueness:

1. **Opposite facet area equality**
   (`PaperLib.MeasureTheory.isFacet_opposite_measureReal_eq_of_isSpectralPair`): in dimension
   $d \ge 2$, every facet $F$ of a full-dimensional spectral convex polytope $P \subseteq
   \mathbb{R}^d$
   with outward unit normal $u$ has the same $(d - 1)$-dimensional Euclidean Hausdorff measure as
   the
   opposite supporting face $F(P, -u)$.
2. **Kolountzakis's theorem**
   (`PaperLib.MeasureTheory.kolountzakis_isCentrallySymmetric_of_isSpectralSet`): every compact
   convex spectral set $\Omega \subseteq \mathbb{R}^d$ with nonempty interior is centrally
   symmetric.
3. **Opposite subfacet measure equality**
   (`PaperLib.MeasureTheory.isFacet_subfacet_opposite_measureReal_eq_of_isSpectralPair`): in
   dimension $d \ge 3$, if $P \subseteq \mathbb{R}^d$ is an origin-symmetric full-dimensional
   spectral convex polytope and $F$ is a facet with outward unit normal $u$, then for every unit
   tangent vector $v \perp u$, the codimension-two supporting faces $F(F, -v)$ and $F(F, v)$ have
   equal $(d - 2)$-dimensional Euclidean Hausdorff measure.
4. **Greenfeld–Lev facet symmetry theorem**
   (`PaperLib.MeasureTheory.greenfeld_lev_facets_centrallySymmetric_of_isSpectralSet`): every facet
   of a centrally symmetric spectral convex polytope $\Omega \subseteq \mathbb{R}^d$ with nonempty
   interior is centrally symmetric.

## Main results

* `PaperLib.MeasureTheory.isFacet_opposite_measureReal_eq_of_isSpectralPair`
* `PaperLib.MeasureTheory.kolountzakis_isCentrallySymmetric_of_isSpectralSet`
* `PaperLib.MeasureTheory.isFacet_subfacet_opposite_measureReal_eq_of_isSpectralPair`
* `PaperLib.MeasureTheory.greenfeld_lev_facets_centrallySymmetric_of_isSpectralSet`

## References

* M. Kolountzakis, *Non-symmetric convex domains have no basis of exponentials*, Illinois J. Math.
  **44** (2000), no. 3, 542–550.
* M. Kolountzakis and M. Papadimitrakis, *A class of non-convex polytopes that admit no
  orthonormal basis of exponentials*, Illinois J. Math. **46** (2002), no. 4, 1227–1232.
* R. Greenfeld and N. Lev, *Fuglede's spectral set conjecture for convex polytopes*, Anal. PDE
  **10** (2017), no. 6, 1497–1538, doi:10.2140/apde.2017.10.1497.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, 2014,
  doi:10.1017/CBO9781139003858.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).

## Tags

spectral set, convex polytope, central symmetry, Minkowski uniqueness, Kolountzakis, Greenfeld-Lev
-/

public section
noncomputable section

open Filter Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Orthogonal Decompositions, Measures, and Supporting-Face Helpers -/

section Helpers

private lemma span_pair_starProjection_add_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (x : E) :
    x = ⟪x, u⟫_ℝ • u +
      (⟪x, v⟫_ℝ • v + (Submodule.span ℝ ({u, v} : Set E))ᗮ.starProjection x) := by
  let U₂ := Submodule.span ℝ ({u, v} : Set E)
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have hmem : ⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v ∈ U₂ :=
    U₂.add_mem (U₂.smul_mem _ (Submodule.subset_span (by simp)))
      (U₂.smul_mem _ (Submodule.subset_span (by simp)))
  have horth : x - (⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v) ∈ U₂ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | rfl
      · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          huu, huv, mul_one, mul_zero, add_zero, real_inner_comm, sub_self]
      · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hvu, hvv, mul_zero, mul_one, zero_add, real_inner_comm, sub_self]
    | zero => rw [inner_zero_left]
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
    | smul a x₁ _ hx₁ => rw [real_inner_smul_left, hx₁, mul_zero]
  have hproj : U₂.starProjection x = ⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v :=
    Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  have hsplit := (U₂.starProjection_add_starProjection_orthogonal x).symm
  rw [hproj, add_assoc] at hsplit
  exact hsplit

private lemma fourier_integral_polytope_eq_zero_of_isSpectralPair {d : ℕ}
    {P Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hP_cpt : IsCompact P) (hPint : (interior P).Nonempty)
    (hpair : _root_.MeasureTheory.IsSpectralPair ((volume P)⁻¹ • volume.restrict P) Λ)
    {l₁ l₂ : EuclideanSpace ℝ (Fin d)} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hne : l₁ ≠ l₂) :
    ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪l₁ - l₂, x⟫_ℝ : ℂ)) ∂μHE[d] = 0 := by
  have hP_pos : 0 < volume P :=
    (isOpen_interior.measure_pos volume hPint).trans_le (measure_mono interior_subset)
  have hP_fin : volume P < ⊤ := hP_cpt.measure_lt_top
  have : IsProbabilityMeasure ((volume P)⁻¹ • volume.restrict P) := hpair.isProbabilityMeasure
  have horth := (orthonormal_expCharLp_iff _ Λ).mp hpair.orthonormal l₂ hl₂ l₁ hl₁ hne.symm
  rw [fourierMeasure_smul,
    PaperLib.Convex.fourierMeasure_restrict_eq_setIntegral_euclideanHausdorffMeasure] at horth
  have hscalar_pos : 0 < ((volume P)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hP_fin.ne) (ENNReal.inv_ne_top.mpr hP_pos.ne')
  have hscalar_ne : (((volume P)⁻¹).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscalar_pos.ne'
  exact (mul_eq_zero.mp horth).resolve_left hscalar_ne

private lemma euclideanHausdorffMeasure_supportFaceSet_lt_top {d : ℕ} (hdim : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    μHE[d - 1] (_root_.Convex.supportFaceSet P w) < ∞ := by
  by_cases hzero : μHE[d - 1] (_root_.Convex.supportFaceSet P w) = 0
  · rw [hzero]; exact ENNReal.zero_lt_top
  · have hpos : 0 < μHE[d - 1] (_root_.Convex.supportFaceSet P w) := pos_iff_ne_zero.mpr hzero
    have hfac := PaperLib.Convex.isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos
      (by simpa only [finrank_euclideanSpace_fin] using hdim) hP hPint hw
      (by simpa only [finrank_euclideanSpace_fin] using hpos)
    simpa only [finrank_euclideanSpace_fin] using
      PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top hP hPint hfac

private lemma exists_inner_eq_const_on_supportFaceSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKcpt : IsCompact K) (hKne : K.Nonempty) (w : E) :
    ∃ c : ℝ, ∀ x ∈ _root_.Convex.supportFaceSet K w, ⟪x, w⟫_ℝ = c := by
  obtain ⟨x₀, hx₀⟩ := _root_.Convex.supportFaceSet_nonempty hKcpt hKne w
  exact ⟨⟪x₀, w⟫_ℝ, fun x hx ↦ le_antisymm (hx₀.2 x hx.1) (hx.2 x₀ hx₀.1)⟩

private lemma exists_inner_eq_const_on_facet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P F : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) :
    ∃ c₀ : ℝ, ∀ x ∈ F, ⟪x, PaperLib.Convex.facetUnitNormal hP hPint hF⟫_ℝ = c₀ := by
  obtain ⟨x₀, hx₀⟩ := hF.nonempty
  have hu_mem := PaperLib.Convex.facetUnitNormal_mem_normalCone hP hPint hF
  exact ⟨⟪x₀, PaperLib.Convex.facetUnitNormal hP hPint hF⟫_ℝ, fun x hx ↦
    le_antisymm ((hu_mem hx₀).2 x (hF.isFace.subset hx))
      ((hu_mem hx).2 x₀ (hF.isFace.subset hx₀))⟩

private lemma setIntegral_image_isometry_euclideanHausdorffMeasure
    {W E : Type*} [MetricSpace W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) {φ : W → E} (hφ_iso : Isometry φ)
    {S₀ : Set W} (hS₀ : MeasurableSet S₀) (g : E → ℂ) :
    ∫ x in φ '' S₀, g x ∂μHE[k] = ∫ w in S₀, g (φ w) ∂μHE[k] := by
  have hφ_me : MeasurableEmbedding φ := hφ_iso.isClosedEmbedding.measurableEmbedding
  have hS_img_meas : MeasurableSet (φ '' S₀) := hφ_me.measurableSet_image.mpr hS₀
  have hrest : (μHE[k] : Measure E).restrict (φ '' S₀) =
      ((μHE[k] : Measure W).restrict S₀).map φ := by
    calc (μHE[k] : Measure E).restrict (φ '' S₀)
        = ((μHE[k] : Measure E).restrict (Set.range φ)).restrict (φ '' S₀) := by
          rw [Measure.restrict_restrict hS_img_meas,
            Set.inter_eq_left.mpr (Set.image_subset_range _ _)]
      _ = ((μHE[k] : Measure W).map φ).restrict (φ '' S₀) := by
          rw [hφ_iso.map_euclideanHausdorffMeasure]
      _ = ((μHE[k] : Measure W).restrict (φ ⁻¹' (φ '' S₀))).map φ := by
          rw [Measure.restrict_map hφ_iso.continuous.measurable hS_img_meas]
      _ = ((μHE[k] : Measure W).restrict S₀).map φ := by
          rw [hφ_iso.injective.preimage_image]
  rw [hrest, hφ_me.integral_map]

private noncomputable def projOntoOrth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) : E →ₗ[ℝ] (ℝ ∙ u)ᗮ where
  toFun x := ⟨x - ⟪x, u⟫_ℝ • u, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    ring⟩
  map_add' x y := by
    ext
    simp only [Submodule.coe_add, inner_add_left, add_smul]
    module
  map_smul' r x := by
    ext
    simp only [SetLike.val_smul, RingHom.id_apply, real_inner_smul_left]
    module

private lemma coe_projOntoOrth_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (x : E) :
    (projOntoOrth hu x : E) = x - ⟪x, u⟫_ℝ • u := rfl

private lemma facet_preimage_data {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) (c₀ : ℝ)
    (hF_inner : ∀ x ∈ F, ⟪x, PaperLib.Convex.facetUnitNormal hP hPint hF⟫_ℝ = c₀) :
    let u := PaperLib.Convex.facetUnitNormal hP hPint hF
    let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c₀ • u + (w : E)
    let F₀ : Set (ℝ ∙ u)ᗮ := φ ⁻¹' F
    φ '' F₀ = F ∧ _root_.Convex.IsPolytope F₀ ∧ (interior F₀).Nonempty ∧
      Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
  intro u φ F₀
  have hu_norm : ‖u‖ = 1 := PaperLib.Convex.facetUnitNormal_norm hP hPint hF
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  have hF_eq_img : φ '' F₀ = F := by
    ext x
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ?_⟩
    have hx_orth : x - c₀ • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hF_inner x hx]
      ring
    exact ⟨⟨x - c₀ • u, hx_orth⟩, by simpa [F₀, φ] using hx, by simp [φ]⟩
  have hproj_img : projOntoOrth hu_norm '' F = F₀ := by
    ext w
    simp only [Set.mem_image, F₀, Set.mem_preimage, φ]
    constructor
    · rintro ⟨x, hxF, rfl⟩
      rw [coe_projOntoOrth_apply, hF_inner x hxF, add_sub_cancel]
      exact hxF
    · intro hwF
      refine ⟨c₀ • u + (w : E), hwF, Subtype.ext ?_⟩
      have hwu : ⟪(w : E), u⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
      rw [coe_projOntoOrth_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu_norm, hwu]
      module
  have hF₀_poly : _root_.Convex.IsPolytope F₀ := by
    rw [← hproj_img]
    exact (hP.of_isFace hF.isFace).image_linearMap (projOntoOrth hu_norm)
  have hF₀_ne : F₀.Nonempty := by
    obtain ⟨y, hyF⟩ := hF.nonempty
    exact ⟨projOntoOrth hu_norm y, hproj_img ▸ ⟨y, hyF, rfl⟩⟩
  have hdim_P : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    have htop : affineSpan ℝ P = ⊤ := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp hPint
    have hdir : vectorSpan ℝ P = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    rw [hdir, finrank_top]
  have hdim_F : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ E - 1 := by
    have hfac := hF.finrank_vectorSpan
    rw [hdim_P] at hfac
    omega
  let ψ : (ℝ ∙ u)ᗮ →ᵃ[ℝ] E :=
    { toFun := φ
      linear := (ℝ ∙ u)ᗮ.subtype
      map_vadd' _ _ := by simp [φ, vadd_eq_add]; abel }
  have himg_ψ : ψ '' F₀ = F := hF_eq_img
  have hmap_span : (vectorSpan ℝ F₀).map (ℝ ∙ u)ᗮ.subtype = vectorSpan ℝ F := by
    rw [← direction_affineSpan, ← direction_affineSpan, ← himg_ψ, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
  have hdimW : Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, add_comm] at h
    omega
  have hfin_F₀ : Module.finrank ℝ (vectorSpan ℝ F₀) = Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    rw [← Submodule.finrank_map_subtype_eq (ℝ ∙ u)ᗮ (vectorSpan ℝ F₀), hmap_span, hdim_F, hdimW]
  have hvec_top : vectorSpan ℝ F₀ = ⊤ := Submodule.eq_top_of_finrank_eq hfin_F₀
  have haff_top : affineSpan ℝ F₀ = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hF₀_ne.mono (subset_affineSpan ℝ F₀))).mp (by rwa [direction_affineSpan])
  have hint_F₀ : (interior F₀).Nonempty :=
    hF₀_poly.convex.interior_nonempty_iff_affineSpan_eq_top.mpr haff_top
  exact ⟨hF_eq_img, hF₀_poly, hint_F₀, hdimW⟩

private lemma supportFaceSet_facet_preimage_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (c₀ : ℝ) {F : Set E}
    (hF_eq : (fun w : (ℝ ∙ u)ᗮ ↦ c₀ • u + (w : E)) ''
      ((fun w : (ℝ ∙ u)ᗮ ↦ c₀ • u + (w : E)) ⁻¹' F) = F)
    {v : E} (hvu : v ∈ (ℝ ∙ u)ᗮ) :
    (fun w : (ℝ ∙ u)ᗮ ↦ c₀ • u + (w : E)) ''
        _root_.Convex.supportFaceSet ((fun w : (ℝ ∙ u)ᗮ ↦ c₀ • u + (w : E)) ⁻¹' F)
          (⟨v, hvu⟩ : (ℝ ∙ u)ᗮ) =
      _root_.Convex.supportFaceSet F v := by
  let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c₀ • u + (w : E)
  let F₀ : Set (ℝ ∙ u)ᗮ := φ ⁻¹' F
  let v_W : (ℝ ∙ u)ᗮ := ⟨v, hvu⟩
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvu
  have hinner_eq (w : (ℝ ∙ u)ᗮ) : ⟪φ w, v⟫_ℝ = ⟪w, v_W⟫_ℝ := by
    change ⟪c₀ • u + (w : E), v⟫_ℝ = ⟪(w : E), v⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, huv, mul_zero, zero_add]
  ext x
  simp only [Set.mem_image, _root_.Convex.mem_supportFaceSet_iff]
  constructor
  · rintro ⟨w, ⟨hwF₀, hwmax⟩, rfl⟩
    refine ⟨hwF₀, fun y hyF ↦ ?_⟩
    have hy' : y ∈ φ '' F₀ := hF_eq ▸ hyF
    obtain ⟨w', hw'F₀, rfl⟩ := hy'
    rw [hinner_eq w', hinner_eq w]
    exact hwmax w' hw'F₀
  · rintro ⟨hxF, hxmax⟩
    have hx' : x ∈ φ '' F₀ := hF_eq ▸ hxF
    obtain ⟨w, hwF₀, rfl⟩ := hx'
    refine ⟨w, ⟨hwF₀, fun w' hw'F₀ ↦ ?_⟩, rfl⟩
    rw [← hinner_eq w', ← hinner_eq w]
    exact hxmax (φ w') hw'F₀

private lemma euclideanHausdorffMeasure_subfacet_lt_top {d : ℕ} (hdim : 3 ≤ d)
    {P F : Set (EuclideanSpace ℝ (Fin d))} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (hwu : w ∈ (ℝ ∙ PaperLib.Convex.facetUnitNormal hP hPint hF)ᗮ) :
    μHE[d - 2] (_root_.Convex.supportFaceSet F w) < ∞ := by
  let u := PaperLib.Convex.facetUnitNormal hP hPint hF
  have hu_norm : ‖u‖ = 1 := PaperLib.Convex.facetUnitNormal_norm hP hPint hF
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  obtain ⟨c₀, hF_inner⟩ := exists_inner_eq_const_on_facet hP hPint hF
  let φ : (ℝ ∙ u)ᗮ → EuclideanSpace ℝ (Fin d) := fun y ↦ c₀ • u + (y : EuclideanSpace ℝ (Fin d))
  have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c₀
  let G := _root_.Convex.supportFaceSet F w
  have hF_cpt : IsCompact F := hF.isFace.isCompact hP.isCompact
  have hG_cpt : IsCompact G := _root_.Convex.isCompact_supportFaceSet hF_cpt w
  obtain ⟨a_w, hG_inner_w⟩ := exists_inner_eq_const_on_supportFaceSet hF_cpt hF.nonempty w
  let G₀ : Set (ℝ ∙ u)ᗮ := φ ⁻¹' G
  have hG_img : φ '' G₀ = G := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hxG ↦ ?_⟩
    have hxF : x ∈ F := hxG.1
    have hx_orth : x - c₀ • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hF_inner x hxF]
      ring
    exact ⟨⟨x - c₀ • u, hx_orth⟩, by simpa [G₀, φ] using hxG, by simp [φ]⟩
  have hG₀_cpt : IsCompact G₀ := hφ_iso.isClosedEmbedding.isCompact_preimage hG_cpt
  let w_W : (ℝ ∙ u)ᗮ := ⟨w, hwu⟩
  have hw_W : ‖w_W‖ = 1 := hw
  have hG₀_sub : G₀ ⊆ {y : (ℝ ∙ u)ᗮ | ⟪y, w_W⟫_ℝ = a_w} := by
    intro y hy
    have hφy_w : ⟪φ y, w⟫_ℝ = a_w := hG_inner_w (φ y) hy
    have huw : ⟪u, w⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwu
    change ⟪c₀ • u + (y : EuclideanSpace ℝ (Fin d)), w⟫_ℝ = a_w at hφy_w
    rw [inner_add_left, real_inner_smul_left, huw, mul_zero, zero_add] at hφy_w
    exact hφy_w
  let ψ : (ℝ ∙ w_W)ᗮ → (ℝ ∙ u)ᗮ := fun z ↦ a_w • w_W + (z : (ℝ ∙ u)ᗮ)
  have hψ_iso : Isometry ψ := TauCeti.isometry_smul_add_coe a_w
  have hpre_cpt : IsCompact (ψ ⁻¹' G₀) := hψ_iso.isClosedEmbedding.isCompact_preimage hG₀_cpt
  have hdimW : Module.finrank ℝ (ℝ ∙ u)ᗮ = d - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin, add_comm] at h
    omega
  have hdimW1 : Module.finrank ℝ (ℝ ∙ u)ᗮ - 1 = d - 2 := by omega
  have hres := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hw_W a_w
  rw [hdimW1] at hres
  have hμG : μHE[d - 2] G = volume (ψ ⁻¹' G₀) := by
    calc μHE[d - 2] G
        = μHE[d - 2] (φ '' G₀) := by rw [hG_img]
      _ = μHE[d - 2] G₀ := hφ_iso.euclideanHausdorffMeasure_image G₀
      _ = ((μHE[d - 2] : Measure (ℝ ∙ u)ᗮ).restrict {y : (ℝ ∙ u)ᗮ | ⟪y, w_W⟫_ℝ = a_w}) G₀ := by
          rw [Measure.restrict_apply hG₀_cpt.isClosed.measurableSet, Set.inter_eq_left.mpr hG₀_sub]
      _ = ((volume : Measure (ℝ ∙ w_W)ᗮ).map ψ) G₀ := by rw [hres]
      _ = volume (ψ ⁻¹' G₀) :=
          Measure.map_apply hψ_iso.continuous.measurable hG₀_cpt.isClosed.measurableSet
  rw [hμG]
  exact hpre_cpt.measure_lt_top

end Helpers

/-! ### 2. Opposite Facet Area Equality and Kolountzakis's Theorem -/

section Kolountzakis

/-- In dimension $d \ge 2$, every facet $F$ of a full-dimensional spectral convex polytope
$P \subseteq \mathbb{R}^d$ has the same $(d - 1)$-dimensional Euclidean Hausdorff measure as the
opposite supporting face `supportFaceSet P (-facetUnitNormal hP hPint hF)`. -/
theorem isFacet_opposite_measureReal_eq_of_isSpectralPair
    {d : ℕ} (hdim : 2 ≤ d) {P Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hpair : _root_.MeasureTheory.IsSpectralPair ((volume P)⁻¹ • volume.restrict P) Λ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : _root_.Convex.IsFacet P F) :
    (μHE[d - 1]).real
        (_root_.Convex.supportFaceSet P (-PaperLib.Convex.facetUnitNormal hP hPint hF)) =
      (μHE[d - 1]).real F := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E := PaperLib.Convex.facetUnitNormal hP hPint hF
  have hu : ‖u‖ = 1 := PaperLib.Convex.facetUnitNormal_norm hP hPint hF
  let Fopp : Set E := _root_.Convex.supportFaceSet P (-u)
  let A : ℝ := (μHE[d - 1]).real F
  let B : ℝ := (μHE[d - 1]).real Fopp
  have hA_nn : 0 ≤ A := measureReal_nonneg
  have hB_nn : 0 ≤ B := measureReal_nonneg
  have hF_supp : F = _root_.Convex.supportFaceSet P u :=
    PaperLib.Convex.facetUnitNormal_supportFaceSet hP hPint hF
  have hF_cpt : IsCompact F := hF.isFace.isCompact hP.isCompact
  have hFopp_cpt : IsCompact Fopp := _root_.Convex.isCompact_supportFaceSet hP.isCompact (-u)
  have hF_fin : μHE[d - 1] F < ∞ := by
    simpa only [finrank_euclideanSpace_fin] using
      PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top hP hPint hF
  have hFopp_fin : μHE[d - 1] Fopp < ∞ :=
    euclideanHausdorffMeasure_supportFaceSet_lt_top (by omega) hP hPint
      (by simpa only [norm_neg] using hu)
  obtain ⟨R, hR_pos, hR_ball⟩ := hP.isCompact.isBounded.exists_pos_norm_le
  have hF_ball : ∀ x ∈ F, ‖x‖ ≤ R := fun x hx ↦ hR_ball x (hF.isFace.subset hx)
  have hFopp_ball : ∀ x ∈ Fopp, ‖x‖ ≤ R := fun x hx ↦
    hR_ball x (_root_.Convex.supportFaceSet_subset P (-u) hx)
  obtain ⟨c₁, hF_inner⟩ := exists_inner_eq_const_on_facet hP hPint hF
  obtain ⟨c₂', hFopp_inner'⟩ :=
    exists_inner_eq_const_on_supportFaceSet hP.isCompact (hPint.mono interior_subset) (-u)
  let c₂ : ℝ := -c₂'
  have hFopp_inner : ∀ x ∈ Fopp, ⟪x, u⟫_ℝ = c₂ := fun x hx ↦ by
    have h := hFopp_inner' x hx
    rw [inner_neg_right] at h
    dsimp only [c₂]
    linarith
  obtain ⟨c_slab, hc_slab_pos, C_slab, hC_slab_nn, hslab⟩ :=
    PaperLib.Convex.exists_polytope_fourier_slab_bound
      (E := E) (show 2 ≤ Module.finrank ℝ E by rw [finrank_euclideanSpace_fin]; exact hdim)
      hP hPint hu
  have hbound : ∀ ε : ℝ, 0 < ε → |A - B| ≤ ε := by
    intro ε hε
    let δ : ℝ := ε / (4 * (2 * Real.pi * R * (A + B) + 1))
    have hδ_pos : 0 < δ := by positivity
    let T : ℝ := max 1 (max (2 * (δ + 1) / c_slab) (4 * C_slab / ε))
    obtain ⟨l₁, hl₁, l₂, hl₂, hne, hproj_le, hT_le⟩ :=
      exists_sub_mem_tube_of_isSpectralPair hdim hP.isCompact.isClosed.measurableSet
        ((isOpen_interior.measure_pos volume hPint).trans_le (measure_mono interior_subset))
        hP.isCompact.measure_lt_top hpair u hu hδ_pos (T := T)
    let ξ : E := l₁ - l₂
    let t : ℝ := ⟪ξ, u⟫_ℝ
    let η : E := (ℝ ∙ u)ᗮ.starProjection ξ
    have hη_orth : η ∈ (ℝ ∙ u)ᗮ := Submodule.starProjection_apply_mem _ _
    have hξ_eq : t • u + η = ξ := by
      have hsplit := ((ℝ ∙ u).starProjection_add_starProjection_orthogonal ξ).symm
      rw [Submodule.starProjection_unit_singleton ℝ hu ξ,
        show inner ℝ u ξ = t from real_inner_comm ξ u] at hsplit
      exact hsplit.symm
    have h1_le_T : 1 ≤ T := le_max_left _ _
    have ht_abs : T ≤ |t| := hT_le
    have ht_ge_one : 1 ≤ |t| := h1_le_T.trans ht_abs
    have ht_pos : 0 < |t| := zero_lt_one.trans_le ht_ge_one
    have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
    have hη_le : ‖η‖ ≤ δ := hproj_le
    have hcone : 2 * (‖η‖ + 1) ≤ c_slab * |t| := by
      have hT_cone : 2 * (δ + 1) / c_slab ≤ T := (le_max_left _ _).trans (le_max_right _ _)
      have hmul : 2 * (δ + 1) ≤ c_slab * T := (div_le_iff₀' hc_slab_pos).mp hT_cone
      calc 2 * (‖η‖ + 1) ≤ 2 * (δ + 1) := by linarith
        _ ≤ c_slab * T := hmul
        _ ≤ c_slab * |t| := mul_le_mul_of_nonneg_left ht_abs hc_slab_pos.le
    have hslab_bd := hslab t η hη_orth hcone ht_ne
    have hP_zero : ∫ x in P,
        Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[d] = 0 := by
      rw [hξ_eq]
      exact fourier_integral_polytope_eq_zero_of_isSpectralPair hP.isCompact hPint hpair hl₁ hl₂ hne
    rw [finrank_euclideanSpace_fin] at hslab_bd
    rw [hP_zero, mul_zero, zero_sub, norm_neg] at hslab_bd
    let I_F : ℂ := ∫ x in F,
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[d - 1]
    let I_Fopp : ℂ := ∫ x in Fopp,
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[d - 1]
    have hI_diff : ‖I_F - I_Fopp‖ ≤ ε / 4 := by
      have hC_le : C_slab / |t| ≤ ε / 4 := by
        have hT_C : 4 * C_slab / ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
        have hmul : 4 * C_slab ≤ ε * T := (div_le_iff₀' hε).mp hT_C
        rw [div_le_div_iff₀ ht_pos (by positivity)]
        calc C_slab * 4 = 4 * C_slab := by ring
          _ ≤ ε * T := hmul
          _ ≤ ε * |t| := mul_le_mul_of_nonneg_left ht_abs hε.le
      calc ‖I_F - I_Fopp‖
          = ‖(∫ x in _root_.Convex.supportFaceSet P u,
                Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[d - 1]) -
              I_Fopp‖ := by rw [← hF_supp]
        _ ≤ C_slab / |t| := hslab_bd
        _ ≤ ε / 4 := hC_le
    let z₁ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c₁ : ℝ) : ℂ)) * (A : ℂ)
    let z₂ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c₂ : ℝ) : ℂ)) * (B : ℂ)
    have hI_F_bd : ‖I_F - z₁‖ ≤ (2 * Real.pi * R * ‖η‖) * A :=
      PaperLib.Convex.norm_setIntegral_exp_sub_phase_mul_measureReal_le (d - 1)
        hF_cpt hF_fin hF_inner hF_ball t η
    have hI_Fopp_bd : ‖I_Fopp - z₂‖ ≤ (2 * Real.pi * R * ‖η‖) * B :=
      PaperLib.Convex.norm_setIntegral_exp_sub_phase_mul_measureReal_le (d - 1)
        hFopp_cpt hFopp_fin hFopp_inner hFopp_ball t η
    have hz₁_norm : ‖z₁‖ = A := by
      dsimp only [z₁]
      rw [norm_mul, show -(2 * (Real.pi : ℂ) * Complex.I) * ((t * c₁ : ℝ) : ℂ) =
          ((-(2 * Real.pi * (t * c₁)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hA_nn]
    have hz₂_norm : ‖z₂‖ = B := by
      dsimp only [z₂]
      rw [norm_mul, show -(2 * (Real.pi : ℂ) * Complex.I) * ((t * c₂ : ℝ) : ℂ) =
          ((-(2 * Real.pi * (t * c₂)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hB_nn]
    have hphase_sum : (2 * Real.pi * R * ‖η‖) * (A + B) ≤ ε / 4 := by
      have hden_pos : 0 < 2 * Real.pi * R * (A + B) + 1 := by positivity
      calc (2 * Real.pi * R * ‖η‖) * (A + B)
          ≤ (2 * Real.pi * R * δ) * (A + B) := by gcongr
        _ = (2 * Real.pi * R * (A + B)) * (ε / (4 * (2 * Real.pi * R * (A + B) + 1))) := by
            dsimp only [δ]; ring
        _ ≤ (2 * Real.pi * R * (A + B) + 1) *
            (ε / (4 * (2 * Real.pi * R * (A + B) + 1))) := by gcongr; linarith
        _ = ε / 4 := by field_simp [hden_pos.ne']
    calc |A - B|
        = |‖z₁‖ - ‖z₂‖| := by rw [hz₁_norm, hz₂_norm]
      _ ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
      _ = ‖(z₁ - I_F) + (I_F - I_Fopp) + (I_Fopp - z₂)‖ := by ring_nf
      _ ≤ ‖(z₁ - I_F) + (I_F - I_Fopp)‖ + ‖I_Fopp - z₂‖ := norm_add_le _ _
      _ ≤ (‖z₁ - I_F‖ + ‖I_F - I_Fopp‖) + ‖I_Fopp - z₂‖ := by gcongr; exact norm_add_le _ _
      _ = ‖I_F - z₁‖ + ‖I_F - I_Fopp‖ + ‖I_Fopp - z₂‖ := by rw [norm_sub_rev z₁ I_F]
      _ ≤ (2 * Real.pi * R * ‖η‖) * A + ε / 4 + (2 * Real.pi * R * ‖η‖) * B := by
          gcongr
      _ = (2 * Real.pi * R * ‖η‖) * (A + B) + ε / 4 := by ring
      _ ≤ ε / 4 + ε / 4 := add_le_add hphase_sum le_rfl
      _ ≤ ε := by linarith
  by_contra hne
  have hpos : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hcontra := hbound (|A - B| / 2) (half_pos hpos)
  linarith

/-- **Kolountzakis's Theorem**: every compact convex spectral set $\Omega \subseteq \mathbb{R}^d$
with nonempty interior is centrally symmetric. -/
theorem kolountzakis_isCentrallySymmetric_of_isSpectralSet
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    (hspec : _root_.MeasureTheory.IsSpectralSet Ω) :
    PaperLib.Convex.IsCentrallySymmetric Ω := by
  by_cases hdim1 : d ≤ 1
  · have haff : _root_.Convex.affineDim Ω ≤ 1 := by
      rw [_root_.Convex.affineDim_def]
      exact (Submodule.finrank_le _).trans (by simpa only [finrank_euclideanSpace_fin] using hdim1)
    exact PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one hconv hcomp
      (hint.mono interior_subset) haff
  · have hdim2 : 2 ≤ d := by omega
    have hP : _root_.Convex.IsPolytope Ω :=
      isPolytope_of_isSpectralSet_of_convex hconv hcomp hspec
    obtain ⟨Λ, hpair⟩ := hspec.isSpectralMeasure
    refine PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq_euclideanSpace
      hP hint fun F hF u hu hu_mem ↦ ?_
    have hu_eq : u = PaperLib.Convex.facetUnitNormal hP hint hF :=
      PaperLib.Convex.eq_facetUnitNormal hP hint hF hu hu_mem
    rw [hu_eq]
    exact isFacet_opposite_measureReal_eq_of_isSpectralPair hdim2 hP hint hpair hF

end Kolountzakis

/-! ### 3. Subfacet Area Symmetry and Greenfeld–Lev Facet Symmetry -/

section GreenfeldLev

private lemma abs_sub_int_cos_ge {ε₀ : ℝ} (hε₀ : 0 < ε₀) {K_phase : ℕ} (hKp : 2 ≤ K_phase)
    (hKp_bd : 2 * Real.pi ^ 2 / ε₀ ≤ (K_phase : ℝ)) {x : ℝ} {n : ℤ}
    (hx : |x - (n : ℝ)| ≤ (K_phase : ℝ)⁻¹) :
    1 - ε₀ ≤ Real.cos (2 * Real.pi * x) := by
  have hper : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - (n : ℝ))) := by
    have harg : 2 * Real.pi * x = 2 * Real.pi * (x - (n : ℝ)) + (n : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  let θ : ℝ := 2 * Real.pi * (x - (n : ℝ))
  have hKp_pos : (0 : ℝ) < K_phase := Nat.cast_pos.mpr (by omega)
  have hKp_ge_one : (1 : ℝ) ≤ K_phase := by exact_mod_cast (by omega : 1 ≤ K_phase)
  have hθ_abs : |θ| ≤ 2 * Real.pi / (K_phase : ℝ) := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hθ_sq : θ ^ 2 / 2 ≤ ε₀ := by
    have hsq1 : θ ^ 2 ≤ (2 * Real.pi / (K_phase : ℝ)) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ_abs 2
    have hKp_le_sq : (K_phase : ℝ) ≤ (K_phase : ℝ) ^ 2 := by nlinarith
    calc θ ^ 2 / 2
        ≤ (2 * Real.pi / (K_phase : ℝ)) ^ 2 / 2 := by linarith
      _ = 2 * Real.pi ^ 2 / (K_phase : ℝ) ^ 2 := by ring
      _ ≤ 2 * Real.pi ^ 2 / (K_phase : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hKp_pos hKp_le_sq
      _ ≤ ε₀ := by
          rw [div_le_iff₀ hKp_pos]
          have hmul : 2 * Real.pi ^ 2 ≤ (K_phase : ℝ) * ε₀ := (div_le_iff₀ hε₀).mp hKp_bd
          linarith
  rw [hper]
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

private lemma isFacet_subfacet_measureReal_le_of_isSpectralPair
    {d : ℕ} (hdim : 3 ≤ d) {P Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hsym0 : -P = P)
    (hpair : _root_.MeasureTheory.IsSpectralPair ((volume P)⁻¹ • volume.restrict P) Λ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : _root_.Convex.IsFacet P F)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hvu : v ∈ (ℝ ∙ PaperLib.Convex.facetUnitNormal hP hPint hF)ᗮ) :
    (μHE[d - 2]).real (_root_.Convex.supportFaceSet F v) ≤
      (μHE[d - 2]).real (_root_.Convex.supportFaceSet F (-v)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E := PaperLib.Convex.facetUnitNormal hP hPint hF
  have hu : ‖u‖ = 1 := PaperLib.Convex.facetUnitNormal_norm hP hPint hF
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvu
  let Gpos : Set E := _root_.Convex.supportFaceSet F v
  let Gneg : Set E := _root_.Convex.supportFaceSet F (-v)
  let A : ℝ := (μHE[d - 2]).real Gpos
  let B : ℝ := (μHE[d - 2]).real Gneg
  have hA_nn : 0 ≤ A := measureReal_nonneg
  have hB_nn : 0 ≤ B := measureReal_nonneg
  have hF_supp : F = _root_.Convex.supportFaceSet P u :=
    PaperLib.Convex.facetUnitNormal_supportFaceSet hP hPint hF
  have hFopp_eq : _root_.Convex.supportFaceSet P (-u) = -F := by
    have h2 := _root_.Convex.supportFaceSet_neg P (-u)
    rw [neg_neg, hsym0, ← hF_supp] at h2
    exact h2
  have hF_cpt : IsCompact F := hF.isFace.isCompact hP.isCompact
  have hGpos_cpt : IsCompact Gpos := _root_.Convex.isCompact_supportFaceSet hF_cpt v
  have hGneg_cpt : IsCompact Gneg := _root_.Convex.isCompact_supportFaceSet hF_cpt (-v)
  have hGpos_fin : μHE[d - 2] Gpos < ∞ :=
    euclideanHausdorffMeasure_subfacet_lt_top hdim hP hPint hF hv hvu
  have hGneg_fin : μHE[d - 2] Gneg < ∞ :=
    euclideanHausdorffMeasure_subfacet_lt_top hdim hP hPint hF (by simpa only [norm_neg] using hv)
      ((ℝ ∙ u)ᗮ.neg_mem hvu)
  obtain ⟨R, hR_pos, hR_ball⟩ := hP.isCompact.isBounded.exists_pos_norm_le
  have hGpos_ball : ∀ x ∈ Gpos, ‖x‖ ≤ R := fun x hx ↦
    hR_ball x (hF.isFace.subset (_root_.Convex.supportFaceSet_subset F v hx))
  have hGneg_ball : ∀ x ∈ Gneg, ‖x‖ ≤ R := fun x hx ↦
    hR_ball x (hF.isFace.subset (_root_.Convex.supportFaceSet_subset F (-v) hx))
  obtain ⟨c₀, hF_inner⟩ := exists_inner_eq_const_on_facet hP hPint hF
  obtain ⟨a, hGpos_inner⟩ := exists_inner_eq_const_on_supportFaceSet hF_cpt hF.nonempty v
  obtain ⟨b', hGneg_inner'⟩ := exists_inner_eq_const_on_supportFaceSet hF_cpt hF.nonempty (-v)
  let b : ℝ := -b'
  have hGneg_inner : ∀ x ∈ Gneg, ⟪x, v⟫_ℝ = b := fun x hx ↦ by
    have h := hGneg_inner' x hx
    rw [inner_neg_right] at h
    dsimp only [b]
    linarith
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_nn, hslab⟩ :=
    PaperLib.Convex.exists_polytope_fourier_slab_bound
      (E := E) (show 2 ≤ Module.finrank ℝ E by rw [finrank_euclideanSpace_fin]; omega)
      hP hPint hu
  obtain ⟨c₂, hc₂_pos, C₂, hC₂_nn, hsubslab⟩ :=
    PaperLib.Convex.exists_facet_fourier_subslab_bound
      (E := E) (show 3 ≤ Module.finrank ℝ E by rw [finrank_euclideanSpace_fin]; exact hdim)
      hP hPint hF hv hvu
  have happrox : ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < 1 / 2 → ∀ ε : ℝ, 0 < ε → A * (1 - ε₀) ≤ B + ε := by
    intro ε₀ hε₀ _ ε hε
    let K_phase : ℕ := max 2 (Nat.ceil (2 * Real.pi ^ 2 / ε₀) + 1)
    have hKp_ge : 2 ≤ K_phase := le_max_left _ _
    have hKp_bd : 2 * Real.pi ^ 2 / ε₀ ≤ (K_phase : ℝ) := by
      have h1 : 2 * Real.pi ^ 2 / ε₀ ≤ ((Nat.ceil (2 * Real.pi ^ 2 / ε₀) + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by push_cast; linarith)
      exact h1.trans (Nat.cast_le.mpr (le_max_right 2 _))
    let δ : ℝ := ε / (4 * (2 * Real.pi * R * (A + B) + 1))
    have hδ_pos : 0 < δ := by positivity
    let S : ℝ := max 1 (max (2 * (δ + 1) / c₂) (4 * C₂ / ε))
    let M₀ : ℝ := max ((2 + 2 * (δ + 1)) / c₁) (4 * Real.pi * C₁ / ε)
    have hM₀_nn : 0 ≤ M₀ := le_trans (by positivity) (le_max_left _ _)
    obtain ⟨l₁, hl₁, l₂, hl₂, hne, hproj_le, hS_le, _, hM₀_le, n, hphase_le⟩ :=
      exists_sub_mem_subslab_phase_of_isSpectralPair hdim hP.isCompact.isClosed.measurableSet
        ((isOpen_interior.measure_pos volume hPint).trans_le (measure_mono interior_subset))
        hP.isCompact.measure_lt_top hpair u v hu hv huv c₀ a hKp_ge hδ_pos hM₀_nn (S := S)
        (T₀ := 1)
    let ξ : E := l₁ - l₂
    let t : ℝ := ⟪ξ, u⟫_ℝ
    let s : ℝ := ⟪ξ, v⟫_ℝ
    let ζ : E := (Submodule.span ℝ ({u, v} : Set E))ᗮ.starProjection ξ
    let η : E := s • v + ζ
    have hζ_u : ζ ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ _) u
        (Submodule.subset_span (Set.mem_insert u {v}))
    have hζ_v : ζ ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ _) v
        (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v)))
    have hη_u : η ∈ (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.add_mem ((ℝ ∙ u)ᗮ.smul_mem s hvu) hζ_u
    have hξ_decomp : t • u + η = ξ :=
      (span_pair_starProjection_add_orthogonal hu hv huv ξ).symm
    have hs_ge_one : 1 ≤ |s| := (le_max_left _ _).trans hS_le
    have hs_pos : 0 < |s| := zero_lt_one.trans_le hs_ge_one
    have hs_ne : s ≠ 0 := abs_pos.mp hs_pos
    have hζ_le : ‖ζ‖ ≤ δ := hproj_le
    have hη_le : ‖η‖ ≤ |s| + δ := by
      calc ‖s • v + ζ‖ ≤ ‖s • v‖ + ‖ζ‖ := norm_add_le _ _
        _ = |s| + ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
        _ ≤ |s| + δ := add_le_add_right hζ_le _
    have hM₀_cone : (2 + 2 * (δ + 1)) / c₁ ≤ M₀ := le_max_left _ _
    have ht_ge_cone : (2 + 2 * (δ + 1)) / c₁ * |s| ≤ |t| :=
      (mul_le_mul_of_nonneg_right hM₀_cone (abs_nonneg s)).trans hM₀_le
    have hcone₁ : 2 * (‖η‖ + 1) ≤ c₁ * |t| := by
      have hmul : (2 + 2 * (δ + 1)) * |s| ≤ c₁ * |t| := by
        calc (2 + 2 * (δ + 1)) * |s|
            = c₁ * ((2 + 2 * (δ + 1)) / c₁ * |s|) := by field_simp [hc₁_pos.ne']
          _ ≤ c₁ * |t| := mul_le_mul_of_nonneg_left ht_ge_cone hc₁_pos.le
      calc 2 * (‖η‖ + 1) ≤ 2 * (|s| + δ + 1) := by linarith
        _ = 2 * |s| + 2 * (δ + 1) * 1 := by ring
        _ ≤ 2 * |s| + 2 * (δ + 1) * |s| := by gcongr
        _ = (2 + 2 * (δ + 1)) * |s| := by ring
        _ ≤ c₁ * |t| := hmul
    have ht_pos : 0 < |t| := by
      have hpos : 0 < 2 * (‖η‖ + 1) := by positivity
      exact pos_of_mul_pos_right (hpos.trans_le hcone₁) hc₁_pos.le
    have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
    have hcone₂ : 2 * (‖ζ‖ + 1) ≤ c₂ * |s| := by
      have hS_cone : 2 * (δ + 1) / c₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
      have hmul : 2 * (δ + 1) ≤ c₂ * S := (div_le_iff₀' hc₂_pos).mp hS_cone
      calc 2 * (‖ζ‖ + 1) ≤ 2 * (δ + 1) := by linarith
        _ ≤ c₂ * S := hmul
        _ ≤ c₂ * |s| := mul_le_mul_of_nonneg_left hS_le hc₂_pos.le
    have hslab_bd := hslab t η hη_u hcone₁ ht_ne
    have hsubslab_bd := hsubslab s ζ hζ_u hζ_v hcone₂ hs_ne
    rw [finrank_euclideanSpace_fin] at hslab_bd hsubslab_bd
    have hP_zero : ∫ x in P,
        Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[d] = 0 := by
      rw [hξ_decomp]
      exact fourier_integral_polytope_eq_zero_of_isSpectralPair hP.isCompact hPint hpair hl₁ hl₂ hne
    rw [hP_zero, mul_zero, zero_sub, norm_neg] at hslab_bd
    let I_F : ℂ := ∫ x in F,
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[d - 1]
    let I_Fneg : ℂ := ∫ x in -F,
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[d - 1]
    have hI_diff_norm : ‖I_F - I_Fneg‖ ≤ C₁ / |t| := by
      simpa only [I_F, I_Fneg, hF_supp, hFopp_eq] using hslab_bd
    let α : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c₀ : ℝ) : ℂ))
    have hα_norm : ‖α‖ = 1 := by
      dsimp only [α]
      rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((t * c₀ : ℝ) : ℂ) =
          ((-(2 * Real.pi * (t * c₀)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    let J : ℂ := ∫ x in F,
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪η, x⟫_ℝ : ℂ)) ∂μHE[d - 1]
    have hI_F_eq : I_F = α * J := by
      dsimp only [I_F, J]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hF_cpt.isClosed.measurableSet fun x hxF ↦ ?_
      have hxu : ⟪u, x⟫_ℝ = c₀ := (real_inner_comm x u).trans (hF_inner x hxF)
      have hinner : ⟪t • u + η, x⟫_ℝ = t * c₀ + ⟪η, x⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left, hxu]
      dsimp only [α]
      rw [← Complex.exp_add]
      congr 1
      rw [hinner]
      push_cast
      ring
    have hI_Fneg_eq : I_Fneg = star I_F := by
      dsimp only [I_Fneg, I_F]
      have himg : (fun x : E ↦ -x) '' F = -F := Set.image_neg_eq_neg
      rw [← himg, setIntegral_image_isometry_euclideanHausdorffMeasure (d - 1) isometry_neg
        hF_cpt.isClosed.measurableSet]
      have hfun : (fun x : E ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, -x⟫_ℝ : ℂ))) =
          fun x : E ↦ star (Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ))) := by
        ext x
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [inner_neg_right, Complex.ofReal_neg, map_mul, map_neg, map_ofNat,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hfun]
      simp_rw [Complex.star_def]
      exact integral_conj
    let W₁ : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) * J
    have h2re_eq : -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) * (I_F - I_Fneg) =
        ((2 * (α * W₁).re : ℝ) : ℂ) := by
      have hstar_s : star (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) =
          2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) := by
        simp [Complex.conj_I]
      rw [hI_Fneg_eq, hI_F_eq, mul_sub]
      have hterm2 : -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) * star (α * J) =
          -(star (α * W₁)) := by
        apply star_injective
        rw [star_neg, star_involutive, star_mul, hstar_s, star_involutive]
        dsimp only [W₁]
        ring
      rw [hterm2, sub_neg_eq_add, show -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) * (α * J) =
          α * W₁ by dsimp only [W₁]; ring, Complex.star_def, Complex.add_conj]
    have hre_W₁_bd : |(α * W₁).re| ≤ ε / 4 := by
      have hmul_norm : ‖-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) * (I_F - I_Fneg)‖ ≤
          (2 * Real.pi * |s|) * (C₁ / |t|) := by
        rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num), Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hI_diff_norm (by positivity)
      rw [h2re_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmul_norm
      have hM₀_C : 4 * Real.pi * C₁ / ε ≤ M₀ := le_max_right _ _
      have hpiC_le : 4 * Real.pi * C₁ * |s| ≤ ε * |t| := by
        have h1 : 4 * Real.pi * C₁ / ε * |s| ≤ |t| :=
          (mul_le_mul_of_nonneg_right hM₀_C (abs_nonneg s)).trans hM₀_le
        calc 4 * Real.pi * C₁ * |s| = ε * (4 * Real.pi * C₁ / ε * |s|) := by
              field_simp [hε.ne']
          _ ≤ ε * |t| := mul_le_mul_of_nonneg_left h1 hε.le
      have hratio : (2 * Real.pi * |s|) * (C₁ / |t|) ≤ 2 * (ε / 4) := by
        rw [show (2 * Real.pi * |s|) * (C₁ / |t|) = (2 * Real.pi * C₁ * |s|) / |t| by ring,
          div_le_iff₀ ht_pos]
        linarith
      linarith
    let z_a : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((s * a : ℝ) : ℂ)) * (A : ℂ)
    let z_b : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((s * b : ℝ) : ℂ)) * (B : ℂ)
    let W₂ : ℂ := z_a - z_b
    let I_Gpos : ℂ := ∫ x in Gpos,
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ)) ∂μHE[d - 2]
    let I_Gneg : ℂ := ∫ x in Gneg,
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ)) ∂μHE[d - 2]
    have hW₁_sub_I : ‖W₁ - (I_Gpos - I_Gneg)‖ ≤ C₂ / |s| := by
      simpa only [W₁, J, I_Gpos, I_Gneg, Gpos, Gneg, η] using hsubslab_bd
    have hI_Gpos_bd : ‖I_Gpos - z_a‖ ≤ (2 * Real.pi * R * ‖ζ‖) * A :=
      PaperLib.Convex.norm_setIntegral_exp_sub_phase_mul_measureReal_le (d - 2)
        hGpos_cpt hGpos_fin hGpos_inner hGpos_ball s ζ
    have hI_Gneg_bd : ‖I_Gneg - z_b‖ ≤ (2 * Real.pi * R * ‖ζ‖) * B :=
      PaperLib.Convex.norm_setIntegral_exp_sub_phase_mul_measureReal_le (d - 2)
        hGneg_cpt hGneg_fin hGneg_inner hGneg_ball s ζ
    have hC₂_le : C₂ / |s| ≤ ε / 4 := by
      have hS_C₂ : 4 * C₂ / ε ≤ S := (le_max_right _ _).trans (le_max_right _ _)
      have hmul : 4 * C₂ ≤ ε * S := (div_le_iff₀' hε).mp hS_C₂
      rw [div_le_div_iff₀ hs_pos (by positivity)]
      calc C₂ * 4 = 4 * C₂ := by ring
        _ ≤ ε * S := hmul
        _ ≤ ε * |s| := mul_le_mul_of_nonneg_left hS_le hε.le
    have hphase_ζ : (2 * Real.pi * R * ‖ζ‖) * (A + B) ≤ ε / 4 := by
      have hden_pos : 0 < 2 * Real.pi * R * (A + B) + 1 := by positivity
      calc (2 * Real.pi * R * ‖ζ‖) * (A + B)
          ≤ (2 * Real.pi * R * δ) * (A + B) := by gcongr
        _ = (2 * Real.pi * R * (A + B)) * (ε / (4 * (2 * Real.pi * R * (A + B) + 1))) := by
            dsimp only [δ]; ring
        _ ≤ (2 * Real.pi * R * (A + B) + 1) *
            (ε / (4 * (2 * Real.pi * R * (A + B) + 1))) := by gcongr; linarith
        _ = ε / 4 := by field_simp [hden_pos.ne']
    have hW₁_W₂_bd : ‖W₁ - W₂‖ ≤ ε / 2 := by
      calc ‖W₁ - W₂‖
          = ‖(W₁ - (I_Gpos - I_Gneg)) + ((I_Gpos - z_a) - (I_Gneg - z_b))‖ := by
              dsimp only [W₂]; ring_nf
        _ ≤ ‖W₁ - (I_Gpos - I_Gneg)‖ + ‖(I_Gpos - z_a) - (I_Gneg - z_b)‖ := norm_add_le _ _
        _ ≤ ‖W₁ - (I_Gpos - I_Gneg)‖ + (‖I_Gpos - z_a‖ + ‖I_Gneg - z_b‖) := by
              gcongr; exact norm_sub_le _ _
        _ ≤ C₂ / |s| + ((2 * Real.pi * R * ‖ζ‖) * A + (2 * Real.pi * R * ‖ζ‖) * B) := by
              gcongr
        _ = C₂ / |s| + (2 * Real.pi * R * ‖ζ‖) * (A + B) := by ring
        _ ≤ ε / 4 + ε / 4 := add_le_add hC₂_le hphase_ζ
        _ = ε / 2 := by ring
    have hαW₂_eq : (α * W₂).re =
        A * Real.cos (2 * Real.pi * (t * c₀ + s * a)) -
          B * Real.cos (2 * Real.pi * (t * c₀ + s * b)) := by
      have hexp_re : ∀ θ : ℝ,
          (Complex.exp (-(2 * Real.pi * Complex.I) * (θ : ℂ))).re = Real.cos (2 * Real.pi * θ) :=
        fun θ ↦ by
          rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (θ : ℂ) =
              ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have h1 : α * z_a =
          Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c₀ + s * a : ℝ) : ℂ)) * (A : ℂ) := by
        dsimp only [α, z_a]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have h2 : α * z_b =
          Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c₀ + s * b : ℝ) : ℂ)) * (B : ℂ) := by
        dsimp only [α, z_b]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      dsimp only [W₂]
      rw [mul_sub, Complex.sub_re, h1, h2, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
        hexp_re (t * c₀ + s * a), hexp_re (t * c₀ + s * b), mul_comm _ A, mul_comm _ B]
    have hdiff_re : |(α * W₁).re - (α * W₂).re| ≤ ε / 2 := by
      rw [← Complex.sub_re, ← mul_sub]
      calc |(α * (W₁ - W₂)).re| ≤ ‖α * (W₁ - W₂)‖ := Complex.abs_re_le_norm _
        _ = ‖α‖ * ‖W₁ - W₂‖ := norm_mul _ _
        _ = ‖W₁ - W₂‖ := by rw [hα_norm, one_mul]
        _ ≤ ε / 2 := hW₁_W₂_bd
    have hcos_upper : (α * W₂).re ≤ 3 * ε / 4 := by
      have h1 : (α * W₁).re ≤ ε / 4 := (abs_le.mp hre_W₁_bd).2
      have h2 : (α * W₂).re - (α * W₁).re ≤ ε / 2 := by
        rw [abs_sub_comm] at hdiff_re; exact (abs_le.mp hdiff_re).2
      linarith
    have hcos_a : 1 - ε₀ ≤ Real.cos (2 * Real.pi * (t * c₀ + s * a)) :=
      abs_sub_int_cos_ge hε₀ hKp_ge hKp_bd hphase_le
    have hA_cos : A * (1 - ε₀) ≤ A * Real.cos (2 * Real.pi * (t * c₀ + s * a)) :=
      mul_le_mul_of_nonneg_left hcos_a hA_nn
    have hB_cos : B * Real.cos (2 * Real.pi * (t * c₀ + s * b)) ≤ B := by
      calc B * Real.cos (2 * Real.pi * (t * c₀ + s * b))
          ≤ B * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hB_nn
        _ = B := mul_one _
    rw [hαW₂_eq] at hcos_upper
    linarith
  by_contra hlt
  push Not at hlt
  let d₀ : ℝ := A - B
  have hd₀_pos : 0 < d₀ := sub_pos.mpr hlt
  let ε : ℝ := d₀ / 4
  let ε₀ : ℝ := min (1 / 4) (d₀ / (4 * (|A| + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_lt : ε₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_pos : 0 < ε := by positivity
  have hkey := happrox ε₀ hε₀_pos hε₀_lt ε hε_pos
  rw [mul_sub, mul_one] at hkey
  have hA_err : A * ε₀ ≤ d₀ / 4 := by
    have h1 : A * ε₀ ≤ |A| * ε₀ := mul_le_mul_of_nonneg_right (le_abs_self A) hε₀_pos.le
    have h2 : |A| * ε₀ ≤ |A| * (d₀ / (4 * (|A| + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg A)
    have hden_pos : 0 < |A| + 1 := by positivity
    have h3 : |A| * (d₀ / (4 * (|A| + 1))) ≤ (|A| + 1) * (d₀ / (4 * (|A| + 1))) := by
      gcongr; linarith
    have h4 : (|A| + 1) * (d₀ / (4 * (|A| + 1))) = d₀ / 4 := by field_simp [hden_pos.ne']
    linarith
  dsimp only [ε] at hkey
  dsimp only [d₀] at hkey hA_err
  linarith

/-- In dimension $d \ge 3$, if $P \subseteq \mathbb{R}^d$ is an origin-symmetric full-dimensional
spectral convex polytope and $F$ is a facet of $P$ with outward unit normal $u$, then for every
unit tangent vector $v \in (\mathbb{R} u)^\perp$, the codimension-two supporting faces
`supportFaceSet F (-v)` and `supportFaceSet F v` have equal $(d - 2)$-dimensional Euclidean
Hausdorff measure. -/
theorem isFacet_subfacet_opposite_measureReal_eq_of_isSpectralPair
    {d : ℕ} (hdim : 3 ≤ d) {P Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hsym0 : -P = P)
    (hpair : _root_.MeasureTheory.IsSpectralPair ((volume P)⁻¹ • volume.restrict P) Λ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : _root_.Convex.IsFacet P F)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hvu : v ∈ (ℝ ∙ PaperLib.Convex.facetUnitNormal hP hPint hF)ᗮ) :
    (μHE[d - 2]).real (_root_.Convex.supportFaceSet F (-v)) =
      (μHE[d - 2]).real (_root_.Convex.supportFaceSet F v) := by
  have hle₁ := isFacet_subfacet_measureReal_le_of_isSpectralPair hdim hP hPint hsym0 hpair hF hv hvu
  have hle₂ := isFacet_subfacet_measureReal_le_of_isSpectralPair hdim hP hPint hsym0 hpair hF
    (by simpa only [norm_neg] using hv)
    ((ℝ ∙ PaperLib.Convex.facetUnitNormal hP hPint hF)ᗮ.neg_mem hvu)
  rw [neg_neg] at hle₂
  exact le_antisymm hle₂ hle₁

/-- **Greenfeld–Lev Facet Symmetry Theorem**: every facet $F$ of a centrally symmetric spectral
convex polytope $\Omega \subseteq \mathbb{R}^d$ with nonempty interior is centrally symmetric. -/
theorem greenfeld_lev_facets_centrallySymmetric_of_isSpectralSet
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpoly : _root_.Convex.IsPolytope Ω) (hint : (interior Ω).Nonempty)
    (hsym : PaperLib.Convex.IsCentrallySymmetric Ω) (hspec : _root_.MeasureTheory.IsSpectralSet Ω)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : _root_.Convex.IsFacet Ω F) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  by_cases hdim2 : d ≤ 2
  · have haff_Ω : _root_.Convex.affineDim Ω ≤ 2 := by
      rw [_root_.Convex.affineDim_def]
      exact (Submodule.finrank_le _).trans (by simpa only [finrank_euclideanSpace_fin] using hdim2)
    have haff_F : _root_.Convex.affineDim F ≤ 1 := by
      have hfac := hF.finrank_vectorSpan
      rw [_root_.Convex.affineDim_def] at haff_Ω ⊢
      omega
    exact PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one
      (hF.isFace.convex hpoly.convex) (hF.isFace.isCompact hpoly.isCompact) hF.nonempty haff_F
  · have hdim3 : 3 ≤ d := by omega
    let E := EuclideanSpace ℝ (Fin d)
    obtain ⟨c, hc_sym⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp hsym
    obtain ⟨p, hp_int⟩ := hint
    have h2cp_int : 2 • c - p ∈ interior Ω := by
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun y hy ↦ ?_⟩)
      have hy_dist : 2 • c - y ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        rwa [show (2 • c - y) - p = -(y - (2 • c - p)) by abel, norm_neg]
      have h2cy : 2 • c - y ∈ Ω := interior_subset (hr_ball hy_dist)
      have hy_eq : 2 • c - (2 • c - y) = y := by abel
      exact hy_eq ▸ hc_sym (2 • c - y) h2cy
    have hc_int : c ∈ interior Ω := by
      have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (2 • c - p) = c := by
        rw [two_smul, smul_sub, smul_add]
        module
      exact hmid ▸ hpoly.convex.interior hp_int h2cp_int (by norm_num) (by norm_num) (by norm_num)
    let P : Set E := (-c) +ᵥ Ω
    let F' : Set E := (-c) +ᵥ F
    have hP_poly : _root_.Convex.IsPolytope P := by
      have hfun : P = (fun x ↦ x + (-c)) '' Ω := by
        ext z
        simp only [P, Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
        exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm (-c) y ▸ h⟩,
          fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm y (-c) ▸ h⟩⟩
      rw [hfun]
      exact hpoly.translate (-c)
    have h0_int : (0 : E) ∈ interior P := by
      rw [show P = (-c) +ᵥ Ω from rfl, interior_vadd]
      exact ⟨c, hc_int, by simp⟩
    have hP_int : (interior P).Nonempty := ⟨0, h0_int⟩
    have hP_sym0 : -P = P := by
      ext y
      simp only [P, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
      constructor
      · intro hcny
        have hsym_mem := hc_sym (c + (-y)) hcny
        have heq : 2 • c - (c + (-y)) = c + y := by rw [two_smul]; abel
        rwa [heq] at hsym_mem
      · intro hcy
        have hsym_mem := hc_sym (c + y) hcy
        have heq : 2 • c - (c + y) = c + (-y) := by rw [two_smul]; abel
        rwa [heq] at hsym_mem
    have hF' : _root_.Convex.IsFacet P F' := (_root_.Convex.isFacet_vadd (-c) Ω F).mpr hF
    have hspecP : _root_.MeasureTheory.IsSpectralSet P := hspec.vadd (-c)
    obtain ⟨Λ, hpair⟩ := hspecP.isSpectralMeasure
    let u := PaperLib.Convex.facetUnitNormal hP_poly hP_int hF'
    obtain ⟨c₀, hF'_inner⟩ := exists_inner_eq_const_on_facet hP_poly hP_int hF'
    let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c₀ • u + (w : E)
    have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c₀
    let F₀ : Set (ℝ ∙ u)ᗮ := φ ⁻¹' F'
    obtain ⟨hF'_eq, hF₀_poly, hint_F₀, hdimW⟩ :=
      facet_preimage_data hP_poly hP_int hF' c₀ hF'_inner
    have hdimW_sub : Module.finrank ℝ (ℝ ∙ u)ᗮ - 1 = d - 2 := by
      rw [show Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 from hdimW,
        finrank_euclideanSpace_fin]
      omega
    have hF₀_sym : PaperLib.Convex.IsCentrallySymmetric F₀ := by
      refine PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq
        hF₀_poly hint_F₀ fun G hG v_W hv_W hv_mem ↦ ?_
      have hG_supp : G = _root_.Convex.supportFaceSet F₀ v_W :=
        (hF₀_poly.normalCone_eq_ray_and_supportFaceSet_of_isFacet hint_F₀ hG hv_W hv_mem).1
      let v : E := (v_W : E)
      have hv_norm : ‖v‖ = 1 := hv_W
      have hv_orth : v ∈ (ℝ ∙ u)ᗮ := v_W.property
      have hv_orth_neg : -v ∈ (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.neg_mem hv_orth
      have himg_pos : φ '' _root_.Convex.supportFaceSet F₀ v_W =
        _root_.Convex.supportFaceSet F' v :=
        supportFaceSet_facet_preimage_eq c₀ hF'_eq hv_orth
      have himg_neg : φ '' _root_.Convex.supportFaceSet F₀ (-v_W) =
          _root_.Convex.supportFaceSet F' (-v) := by
        simpa only [show (⟨-v, hv_orth_neg⟩ : (ℝ ∙ u)ᗮ) = -v_W from rfl] using
          supportFaceSet_facet_preimage_eq c₀ hF'_eq hv_orth_neg
      have harea_eq :
          (μHE[d - 2]).real (_root_.Convex.supportFaceSet F' (-v)) =
            (μHE[d - 2]).real (_root_.Convex.supportFaceSet F' v) :=
        isFacet_subfacet_opposite_measureReal_eq_of_isSpectralPair hdim3 hP_poly hP_int hP_sym0
          hpair hF' hv_norm hv_orth
      rw [hdimW_sub, hG_supp, measureReal_def, measureReal_def,
        ← hφ_iso.euclideanHausdorffMeasure_image (_root_.Convex.supportFaceSet F₀ (-v_W)),
        ← hφ_iso.euclideanHausdorffMeasure_image (_root_.Convex.supportFaceSet F₀ v_W),
        himg_neg, himg_pos]
      exact harea_eq
    have hF'_sym : PaperLib.Convex.IsCentrallySymmetric F' := by
      obtain ⟨c_W, hc_W⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp hF₀_sym
      refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨φ c_W, fun x hxF' ↦ ?_⟩
      have hx_img : x ∈ φ '' F₀ := hF'_eq ▸ hxF'
      obtain ⟨w, hwF₀, rfl⟩ := hx_img
      have hrefl_eq : 2 • φ c_W - φ w = φ (2 • c_W - w) := by
        change 2 • (c₀ • u + (c_W : E)) - (c₀ • u + (w : E)) =
          c₀ • u + ((2 • c_W - w : (ℝ ∙ u)ᗮ) : E)
        rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, two_smul, two_smul]
        abel
      rw [hrefl_eq, ← hF'_eq]
      exact ⟨2 • c_W - w, hc_W w hwF₀, rfl⟩
    exact (PaperLib.Convex.isCentrallySymmetric_vadd_iff (-c) F).mp hF'_sym

end GreenfeldLev

/-! ### 4. Non-Vacuity Examples -/

section Examples

example : PaperLib.Convex.IsCentrallySymmetric (_root_.MeasureTheory.unitCubeIcc 3) := by
  have hconv : Convex ℝ (_root_.MeasureTheory.unitCubeIcc 3) := by
    intro x hx y hy a b ha hb hab i
    simp only [_root_.MeasureTheory.mem_unitCubeIcc_iff] at hx hy ⊢
    exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  have hcomp : IsCompact (_root_.MeasureTheory.unitCubeIcc 3) := by
    have heq : _root_.MeasureTheory.unitCubeIcc 3 =
        (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [_root_.MeasureTheory.mem_unitCubeIcc_iff, Set.mem_preimage, Set.mem_univ_pi,
        Set.mem_Icc]
      rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hint : (interior (_root_.MeasureTheory.unitCubeIcc 3)).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    refine ⟨p, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 4)) fun y hy ↦ ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [_root_.MeasureTheory.mem_unitCubeIcc_iff]
    intro i
    have hyi : |y i - 1 / 2| ≤ ‖y - p‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, p] using PiLp.norm_apply_le (y - p) i
    have habs := abs_lt.mp (hyi.trans_lt hy)
    exact ⟨by linarith, by linarith⟩
  exact kolountzakis_isCentrallySymmetric_of_isSpectralSet hconv hcomp hint
    (_root_.MeasureTheory.isSpectralSet_unitCube 3)

end Examples

end PaperLib.MeasureTheory
