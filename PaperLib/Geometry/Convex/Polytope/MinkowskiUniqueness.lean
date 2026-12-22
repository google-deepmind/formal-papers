module

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Tomography.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.Convex.DifferenceBody
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Parallel
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Polytope Minkowski Uniqueness and Low-Dimensional Central Symmetry

This module proves Minkowski's uniqueness criterion for central symmetry of convex polytopes in
finite-dimensional real inner product spaces, together with low-dimensional central symmetry and
facet Hausdorff measure positivity, all under standard Lean axioms:

- **Low-dimensional central symmetry**: any nonempty compact convex set of affine dimension at
  most `1` in a finite-dimensional real inner product space is centrally symmetric
  (`PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one`).
- **Facet Hausdorff measure**: every facet of a full-dimensional convex polytope has strictly
  positive, finite `(d - 1)`-dimensional Euclidean Hausdorff measure
  (`PaperLib.Convex.euclideanHausdorffMeasure_facet_pos`,
  `PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top`), and any supporting face in a unit
  direction with positive `(d - 1)`-dimensional Euclidean Hausdorff measure is a facet
  (`PaperLib.Convex.isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos`).
- **Polytope Minkowski uniqueness**: if `P` is a convex polytope with nonempty interior such that
  every facet `F` with outward unit normal `u` has the same `(d - 1)`-dimensional Euclidean
  Hausdorff measure as the opposite supporting face `_root_.Convex.supportFaceSet P (-u)`, then
  `P` is centrally symmetric
  (`PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq`, with Euclidean
  coordinate specialization
  `PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq_euclideanSpace`).

## Main results

- `PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one`: central symmetry for nonempty
  compact convex sets of affine dimension at most `1`.
- `PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top`,
  `PaperLib.Convex.euclideanHausdorffMeasure_facet_pos`,
  `PaperLib.Convex.isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos`: finiteness,
  positivity, and facet detection for `(d - 1)`-dimensional Euclidean Hausdorff measure.
- `PaperLib.Convex.isCentrallySymmetric_of_eq_vadd_smul_neg`: central symmetry from
  equal-volume negative homothety.
- `PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq`,
  `PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq_euclideanSpace`:
  Minkowski uniqueness for central symmetry of convex polytopes.

## References

* H. Minkowski, *Allgemeine Lehrsätze über die convexen Polyeder*, Nachr. Ges. Wiss. Göttingen
  Math.-Phys. Kl. (1897), 198–219.
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014] (2014), 2nd expanded
  ed., Encyclopedia of Mathematics and its Applications 151, Cambridge University Press,
  Section 7.2 and Theorem 8.1.1, ISBN 978-1-107-60101-7, doi:10.1017/CBO9781139003858.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).

## Tags

convex polytope, Minkowski uniqueness, central symmetry, facet, Hausdorff measure, Brunn-Minkowski
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Convex

/-! ### Low-dimensional central symmetry -/

section LowDim

/-- Every nonempty compact convex set of affine dimension at most `1` in a finite-dimensional
real inner product space is centrally symmetric. -/
theorem isCentrallySymmetric_of_affineDim_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Set E} (hFconv : Convex ℝ F) (hFcpt : IsCompact F) (hFne : F.Nonempty)
    (hdim : _root_.Convex.affineDim F ≤ 1) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  have hdim' : Module.finrank ℝ (vectorSpan ℝ F) ≤ 1 := by
    simpa [_root_.Convex.affineDim_def] using hdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim' with h0 | h1
  · have hsub : F.Subsingleton :=
      _root_.Convex.affineDim_eq_zero_iff_subsingleton.mp (by
        simpa [_root_.Convex.affineDim_def] using h0)
    obtain ⟨x₀, hx₀⟩ := hFne
    refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨x₀, fun x hx ↦ ?_⟩
    have hxeq : x = x₀ := hsub hx hx₀
    subst hxeq
    simpa [two_smul] using hx₀
  · obtain ⟨x₀, hx₀⟩ := hFne
    have hne_bot : vectorSpan ℝ F ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at h1
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e : E := ‖v‖⁻¹ • v
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le), inv_mul_cancel₀ hv_norm.ne']
    have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (he_norm ▸ one_ne_zero)
    have he_mem : e ∈ vectorSpan ℝ F := (vectorSpan ℝ F).smul_mem ‖v‖⁻¹ hv_mem
    have hspan_eq : Submodule.span ℝ {e} = vectorSpan ℝ F :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_mem))
        (by rw [finrank_span_singleton he_ne, h1])
    have hcoord (x : E) (hx : x ∈ F) : x = x₀ + ⟪x - x₀, e⟫ • e := by
      have hsub : x - x₀ ∈ Submodule.span ℝ {e} := hspan_eq ▸ vsub_mem_vectorSpan ℝ hx hx₀
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
      have hinner : ⟪x - x₀, e⟫ = t := by
        rw [← ht, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
      rw [hinner, ht]
      abel
    let φ : E → ℝ := fun x ↦ ⟪x - x₀, e⟫
    have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).inner continuous_const
    have hS_cpt : IsCompact (φ '' F) := hFcpt.image hφ_cont
    have hS_ne : (φ '' F).Nonempty := ⟨φ x₀, x₀, hx₀, rfl⟩
    have hS_conv : Convex ℝ (φ '' F) := by
      let f : E →ᵃ[ℝ] ℝ :=
        { toFun := φ
          linear := (innerSL ℝ e).toLinearMap
          map_vadd' p w := by
            simp only [vadd_eq_add, φ, innerSL_apply_apply, ContinuousLinearMap.coe_coe]
            rw [show w + p - x₀ = (p - x₀) + w by abel, inner_add_left, real_inner_comm w e]
            ring }
      change Convex ℝ (f '' F)
      exact hFconv.affine_image f
    obtain ⟨a, ha_mem, ha_le⟩ := hS_cpt.exists_isLeast hS_ne
    obtain ⟨b, hb_mem, hb_ge⟩ := hS_cpt.exists_isGreatest hS_ne
    have hS_eq : φ '' F = Set.Icc a b :=
      Subset.antisymm (fun _ ht ↦ ⟨ha_le ht, hb_ge ht⟩)
        (fun _ ht ↦ hS_conv.ordConnected.out ha_mem hb_mem ht)
    let c : E := x₀ + ((a + b) / 2) • e
    refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨c, fun x hx ↦ ?_⟩
    have htx : φ x ∈ Set.Icc a b := hS_eq ▸ ⟨x, hx, rfl⟩
    have hty : a + b - φ x ∈ Set.Icc a b := ⟨by linarith [htx.2], by linarith [htx.1]⟩
    rw [← hS_eq] at hty
    obtain ⟨y, hyF, hy_eq⟩ := hty
    have hrefl : 2 • c - x = y := by
      have hx' := hcoord x hx
      have hy' := hcoord y hyF
      have hphi : ⟪y - x₀, e⟫ = a + b - ⟪x - x₀, e⟫ := hy_eq
      change 2 • c - x = y
      rw [two_smul, hx', hy', hphi]
      dsimp only [c]
      rw [sub_smul, add_smul]
      module
    exact hrefl ▸ hyF

end LowDim

/-! ### Facet Hausdorff measure and negative homothety symmetry -/

section FacetMeasure

private lemma exists_unit_normal_of_isFacet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) :
    ∃ u : E, ∃ c : ℝ,
      ‖u‖ = 1 ∧ u ∈ _root_.Convex.normalCone P F ∧ F = _root_.Convex.supportFaceSet P u ∧
        ∀ x ∈ F, ⟪x, u⟫ = c := by
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ :=
    hP.existsUnique_unit_normal_of_isFacet hPint hF
  obtain ⟨y₀, hy₀F⟩ := hF.nonempty
  have hsupp :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).1
  refine ⟨u, ⟪y₀, u⟫, hu_norm, hu_mem, hsupp, fun x hxF ↦ ?_⟩
  exact le_antisymm ((hu_mem hy₀F).2 x (hF.isFace.subset hxF))
    ((hu_mem hxF).2 y₀ (hF.isFace.subset hy₀F))

private lemma volume_preimage_facet_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) (c : ℝ)
    {F : Set E} (hFcpt : IsCompact F) (hFsub : F ⊆ {x : E | ⟪x, u⟫ = c}) :
    volume ((fun w : (ℝ ∙ u)ᗮ ↦ c • u + (w : E)) ⁻¹' F) = μHE[Module.finrank ℝ E - 1] F := by
  let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c • u + (w : E)
  have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c
  have hres := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu c
  have h1 : (μHE[Module.finrank ℝ E - 1].restrict {x : E | ⟪x, u⟫ = c}) F =
      μHE[Module.finrank ℝ E - 1] F := by
    rw [Measure.restrict_apply hFcpt.isClosed.measurableSet, inter_eq_left.mpr hFsub]
  rw [← h1, hres, Measure.map_apply hφ_iso.continuous.measurable hFcpt.isClosed.measurableSet]

/-- Every facet of a convex polytope with nonempty interior has finite `(d - 1)`-dimensional
Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_facet_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P F : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) :
    μHE[Module.finrank ℝ E - 1] F < ∞ := by
  obtain ⟨u, c, hu_norm, -, -, hinner⟩ := exists_unit_normal_of_isFacet hP hPint hF
  have hF_cpt : IsCompact F := hF.isFace.isCompact hP.isCompact
  have hφ_iso : Isometry (fun y : (ℝ ∙ u)ᗮ ↦ c • u + (y : E)) :=
    TauCeti.isometry_smul_add_coe c
  have hpre_cpt : IsCompact ((fun y : (ℝ ∙ u)ᗮ ↦ c • u + (y : E)) ⁻¹' F) :=
    hφ_iso.isClosedEmbedding.isCompact_preimage hF_cpt
  rw [← volume_preimage_facet_eq hu_norm c hF_cpt (fun x hx ↦ hinner x hx)]
  exact hpre_cpt.measure_lt_top

/-- Every facet of a convex polytope with nonempty interior has strictly positive
`(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_facet_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P F : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) :
    0 < μHE[Module.finrank ℝ E - 1] F := by
  obtain ⟨u, c, hu_norm, -, -, hinner⟩ := exists_unit_normal_of_isFacet hP hPint hF
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  have hF_cpt : IsCompact F := hF.isFace.isCompact hP.isCompact
  have hF_conv : Convex ℝ F := hF.isFace.convex hP.convex
  let φ : (ℝ ∙ u)ᗮ → E := fun y ↦ c • u + (y : E)
  rw [← volume_preimage_facet_eq hu_norm c hF_cpt (fun x hx ↦ hinner x hx)]
  let ψ : (ℝ ∙ u)ᗮ →ᵃ[ℝ] E :=
    { toFun := φ
      linear := (ℝ ∙ u)ᗮ.subtype
      map_vadd' p v := by simp [φ, vadd_eq_add]; abel }
  let F₀ : Set (ℝ ∙ u)ᗮ := φ ⁻¹' F
  have hF₀_conv : Convex ℝ F₀ := hF_conv.affine_preimage ψ
  have hF₀_ne : F₀.Nonempty := by
    obtain ⟨y, hyF⟩ := hF.nonempty
    have hy_orth : y - c • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hinner y hyF]
      ring
    exact ⟨⟨y - c • u, hy_orth⟩, by simpa [F₀, φ] using hyF⟩
  have hdim_F : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ E - 1 := by
    have hfac := hF.finrank_vectorSpan
    have htop : affineSpan ℝ P = ⊤ := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp hPint
    have hdir : vectorSpan ℝ P = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [hdir, finrank_top]
    omega
  have himg : ψ '' F₀ = F := by
    ext x; refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ?_⟩
    have hx_orth : x - c • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hinner x hx]
      ring
    exact ⟨⟨x - c • u, hx_orth⟩, by simpa [F₀, φ] using hx, by simp [ψ, φ]⟩
  have hmap_span : (vectorSpan ℝ F₀).map (ℝ ∙ u)ᗮ.subtype = vectorSpan ℝ F := by
    rw [← direction_affineSpan, ← direction_affineSpan, ← himg, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
  have hfin_F₀ : Module.finrank ℝ (vectorSpan ℝ F₀) = Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    rw [← Submodule.finrank_map_subtype_eq (ℝ ∙ u)ᗮ (vectorSpan ℝ F₀), hmap_span, hdim_F,
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu_ne]
  have hvec_top : vectorSpan ℝ F₀ = ⊤ := Submodule.eq_top_of_finrank_eq hfin_F₀
  have haff_top : affineSpan ℝ F₀ = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hF₀_ne.mono (subset_affineSpan ℝ F₀))).mp (by rwa [direction_affineSpan])
  have hint_F₀ : (interior F₀).Nonempty :=
    hF₀_conv.interior_nonempty_iff_affineSpan_eq_top.mpr haff_top
  exact (isOpen_interior.measure_pos volume hint_F₀).trans_le (measure_mono interior_subset)

/-- Any supporting face of a convex polytope with nonempty interior in a unit direction whose
`(d - 1)`-dimensional Euclidean Hausdorff measure is strictly positive is a facet of the polytope
(for `1 ≤ finrank ℝ E`). -/
theorem isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E) {P : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {u : E} (hu : ‖u‖ = 1)
    (hpos : 0 < μHE[Module.finrank ℝ E - 1] (_root_.Convex.supportFaceSet P u)) :
    _root_.Convex.IsFacet P (_root_.Convex.supportFaceSet P u) := by
  let G := _root_.Convex.supportFaceSet P u
  have hGface : _root_.Convex.IsFace P G := _root_.Convex.isFace_supportFaceSet P u
  have hGne : G.Nonempty :=
    _root_.Convex.supportFaceSet_nonempty hP.isCompact (hPint.mono interior_subset) u
  have hGcpt : IsCompact G := _root_.Convex.isCompact_supportFaceSet hP.isCompact u
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    have htop : affineSpan ℝ P = ⊤ := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp hPint
    have hdir : vectorSpan ℝ P = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    rw [hdir, finrank_top]
  have hG_orth : vectorSpan ℝ G ≤ (ℝ ∙ u)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hxG, y, hyG, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, vsub_eq_sub,
      inner_sub_left]
    have h1 := hxG.2 y hyG.1
    have h2 := hyG.2 x hxG.1
    linarith
  have hdimG_le : Module.finrank ℝ (vectorSpan ℝ G) ≤ Module.finrank ℝ E - 1 := by
    calc Module.finrank ℝ (vectorSpan ℝ G)
        ≤ Module.finrank ℝ (ℝ ∙ u)ᗮ := Submodule.finrank_mono hG_orth
      _ = Module.finrank ℝ E - 1 :=
          Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu_ne
  have hdimG_ge : Module.finrank ℝ E - 1 ≤ Module.finrank ℝ (vectorSpan ℝ G) := by
    by_contra hlt
    push Not at hlt
    let s : AffineSubspace ℝ E := affineSpan ℝ G
    obtain ⟨q₀, hq₀⟩ := hGne
    let q : s := ⟨q₀, subset_affineSpan ℝ G hq₀⟩
    let : Nonempty s := ⟨q⟩
    have hfin_G : μHE[Module.finrank ℝ s.direction] G < ∞ := by
      have hvol := AffineSubspace.volume_preimage_coe_vadd s q G
      rw [inter_eq_left.mpr (subset_affineSpan ℝ G)] at hvol
      rw [← hvol]
      exact ((AffineSubspace.isometry_coe_vadd s q).isClosedEmbedding.isCompact_preimage
        hGcpt).measure_lt_top
    have hsdir : Module.finrank ℝ s.direction < Module.finrank ℝ E - 1 := by
      have hdir : s.direction = vectorSpan ℝ G := direction_affineSpan ℝ G
      rw [hdir]
      exact hlt
    rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hsdir G with hz | htop
    · exact hpos.ne' hz
    · exact hfin_G.ne htop
  rw [_root_.Convex.isFacet_iff_finrank_vectorSpan, hdimP]
  have hdimG_eq : Module.finrank ℝ (vectorSpan ℝ G) = Module.finrank ℝ E - 1 :=
    le_antisymm hdimG_le hdimG_ge
  exact ⟨hGface, hGne, by dsimp only [G] at hdimG_eq; omega⟩

/-- If a compact set `P` with nonempty interior in a positive-dimensional inner product space
satisfies `-P = v +ᵥ r • P` for some `v` and `r > 0`, then `P` is centrally symmetric. -/
theorem isCentrallySymmetric_of_eq_vadd_smul_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E) {P : Set E}
    (hPcomp : IsCompact P) (hPint : (interior P).Nonempty)
    {v : E} {r : ℝ} (hr : 0 < r) (hEq : -P = v +ᵥ r • P) :
    PaperLib.Convex.IsCentrallySymmetric P := by
  have hPpos : 0 < volume P :=
    (isOpen_interior.measure_pos volume hPint).trans_le (measure_mono interior_subset)
  have hPfin : volume P ≠ ∞ := hPcomp.measure_lt_top.ne
  have hVpos : 0 < volume.real P := ENNReal.toReal_pos hPpos.ne' hPfin
  have hvol_eq : volume.real (-P) = r ^ Module.finrank ℝ E * volume.real P := by
    rw [hEq, measureReal_def, measure_vadd, ← measureReal_def,
      _root_.Convex.volumeReal_smul_nonneg hr.le]
  rw [_root_.Convex.volumeReal_neg] at hvol_eq
  have hrpow : r ^ Module.finrank ℝ E = 1 := by
    have hmul : 1 * volume.real P = r ^ Module.finrank ℝ E * volume.real P := by
      simpa using hvol_eq
    exact (mul_right_cancel₀ hVpos.ne' hmul).symm
  have hr1 : r = 1 :=
    (pow_left_inj₀ hr.le zero_le_one (Nat.ne_of_gt hdim)).mp (by simpa using hrpow)
  rw [hr1, one_smul] at hEq
  refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨(-(2⁻¹ : ℝ)) • v, fun x hx ↦ ?_⟩
  have hxneg : -x ∈ v +ᵥ P := hEq ▸ Set.neg_mem_neg.mpr hx
  obtain ⟨y, hyP, hy_eq⟩ := Set.mem_vadd_set.mp hxneg
  rw [vadd_eq_add] at hy_eq
  have hy_eq' : 2 • ((-(2⁻¹ : ℝ)) • v) - x = y := by
    rw [two_smul, ← add_smul, show (-(2⁻¹ : ℝ)) + (-(2⁻¹ : ℝ)) = -1 by norm_num, neg_one_smul]
    calc -v - x = -v + (v + y) := by rw [hy_eq, sub_eq_add_neg]
      _ = y := by abel
  exact hy_eq' ▸ hyP

end FacetMeasure

/-! ### Collar volume estimates and cone-volume bound for polytopes -/

section PolytopeVariation

private lemma exists_closedBall_subset_of_zero_mem_interior
    {E : Type*} [NormedAddCommGroup E]
    {P : Set E} (h0 : (0 : E) ∈ interior P) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E) r ⊆ P := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  exact ⟨ε / 2, half_pos hε, fun x hx ↦ interior_subset <| hball <|
    (Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hε)⟩

private lemma facet_offset_pos_of_zero_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (h0 : (0 : E) ∈ interior P)
    {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hle : ∀ x ∈ P, ⟪x, u⟫ ≤ c) :
    0 < c := by
  obtain ⟨r, hr_pos, hr_ball⟩ := exists_closedBall_subset_of_zero_mem_interior h0
  have hmem : (r / 2) • u ∈ P := hr_ball <| by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (half_pos hr_pos).le, hu, mul_one]
    exact (half_lt_self hr_pos).le
  have h := hle _ hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h
  exact lt_of_lt_of_le (half_pos hr_pos) h

private lemma linearIndependent_pair_of_unit_ne
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : v ≠ u) (huvn : v ≠ -u) :
    0 < 1 - ⟪u, v⟫ ^ 2 ∧ Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set E)) = 2 := by
  have h1 : ⟪u, v⟫ < 1 := by
    have hpos : 0 < ‖u - v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
    rw [norm_sub_sq_real, hu, hv] at hpos; linarith
  have h2 : -1 < ⟪u, v⟫ := by
    have hpos : 0 < ‖u + v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (fun hadd ↦ huvn (eq_neg_of_add_eq_zero_right hadd)))
    rw [norm_add_sq_real, hu, hv] at hpos; linarith
  have h1ρ : 0 < 1 - ⟪u, v⟫ ^ 2 := by nlinarith
  let b : Fin 2 → E := fun i ↦ if i = 0 then u else v
  have hb : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    change g 0 • u + g 1 • v = 0 at hg
    have heq1 : g 0 + g 1 * ⟪u, v⟫ = 0 := by
      have h := congrArg (fun z : E ↦ ⟪z, u⟫) hg
      rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm u v, inner_zero_left] at h
    have heq2 : g 0 * ⟪u, v⟫ + g 1 = 0 := by
      have h := congrArg (fun z : E ↦ ⟪z, v⟫) hg
      rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one, inner_zero_left] at h
    have hg0 : g 0 = 0 := by
      have hmul : (1 - ⟪u, v⟫ ^ 2) * g 0 = 0 := by
        calc (1 - ⟪u, v⟫ ^ 2) * g 0 = (g 0 + g 1 * ⟪u, v⟫) - ⟪u, v⟫ * (g 0 * ⟪u, v⟫ + g 1) :=
              by ring
          _ = 0 := by rw [heq1, heq2]; ring
      exact (mul_eq_zero.mp hmul).resolve_left h1ρ.ne'
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at heq2; exact heq2
    fin_cases i <;> assumption
  have hrange : Set.range b = {u, v} := by ext x; simp [b, Fin.exists_fin_two, eq_comm]
  exact ⟨h1ρ, by rw [← hrange, finrank_span_eq_card hb, Fintype.card_fin]⟩

private lemma volume_badTube_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : v ≠ u) (huvn : v ≠ -u)
    (c₁ c₂ RP RQ : ℝ) (hRQ : 0 ≤ RQ) :
    ∃ (T : ℝ → Set E) (C : ℝ≥0∞), C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
      volume (T t) ≤ ENNReal.ofReal (t ^ 2) * C ∧
      ∀ x : E, ‖x‖ ≤ RP + RQ → |⟪x, u⟫ - c₁| ≤ t * RQ → |⟪x, v⟫ - c₂| ≤ 3 * t * RQ →
        x ∈ T t := by
  obtain ⟨h1ρ, hfin_span⟩ := linearIndependent_pair_of_unit_ne hu hv huv huvn
  let ρ : ℝ := ⟪u, v⟫
  let S : Submodule ℝ E := Submodule.span ℝ ({u, v} : Set E)
  let V : Submodule ℝ E := Sᗮ
  let w₀E : E := ((c₁ - ρ * c₂) / (1 - ρ ^ 2)) • u + ((c₂ - ρ * c₁) / (1 - ρ ^ 2)) • v
  have hw₀S : w₀E ∈ S := Submodule.add_mem S
    (Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert u {v})))
    (Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))
  have hw₀V : w₀E ∈ Vᗮ := by
    rw [show Vᗮ = S from Submodule.orthogonal_orthogonal S]; exact hw₀S
  let w₀ : Vᗮ := ⟨w₀E, hw₀V⟩
  have hw₀_u : ⟪w₀E, u⟫ = c₁ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm u v]
    change (c₁ - ρ * c₂) / (1 - ρ ^ 2) + (c₂ - ρ * c₁) / (1 - ρ ^ 2) * ρ = c₁
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h1ρ.ne']; ring
  have hw₀_v : ⟪w₀E, v⟫ = c₂ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    change (c₁ - ρ * c₂) / (1 - ρ ^ 2) * ρ + (c₂ - ρ * c₁) / (1 - ρ ^ 2) = c₂
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h1ρ.ne']; ring
  let Cuv : ℝ := 8 * RQ / (1 - ρ ^ 2)
  have hCuv_nn : 0 ≤ Cuv := by positivity
  let T : ℝ → Set E := fun t ↦ V.measurableEquivProd 0 ⁻¹'
    (Metric.closedBall (0 : V) (RP + RQ) ×ˢ Metric.closedBall w₀ (Cuv * t))
  let C : ℝ≥0∞ :=
    volume (Metric.closedBall (0 : V) (RP + RQ)) *
      (ENNReal.ofReal (Cuv ^ 2) * volume (Metric.ball (0 : Vᗮ) 1))
  have hC_lt : C < ∞ := ENNReal.mul_lt_top (isCompact_closedBall (0 : V) (RP + RQ)).measure_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hfinV_orth : Module.finrank ℝ Vᗮ = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S
    have h2 := Submodule.finrank_add_finrank_orthogonal V
    change Module.finrank ℝ S + Module.finrank ℝ V = Module.finrank ℝ E at h1
    rw [hfin_span] at h1; omega
  refine ⟨T, C, hC_lt, fun t ht ↦ ⟨?_, fun x hx_norm hxu hxv ↦ ?_⟩⟩
  · rw [Submodule.volume_preimage_measurableEquivProd_prod,
      Measure.addHaar_closedBall volume w₀ (mul_nonneg hCuv_nn ht), hfinV_orth, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg Cuv)]
    refine le_of_eq ?_; ring
  · refine Set.mem_preimage.mpr (Set.mk_mem_prod ?_ ?_)
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hle := (V.norm_measurableEquivProd_le (p := (0 : E)) (k := (0 : E)) (by simp) x).1
      simp only [add_zero, sub_zero] at hle
      exact hle.trans hx_norm
    · rw [Metric.mem_closedBall, dist_eq_norm]
      let w : Vᗮ := (V.measurableEquivProd 0 x).2
      have hdecomp : ((V.measurableEquivProd 0 x).1 : E) + 0 + (w : E) = x :=
        Submodule.measurableEquivProd_fst_add_add_snd V 0 x
      have hw_u : ⟪(w : E), u⟫ = ⟪x, u⟫ := by
        have horth : ⟪((V.measurableEquivProd 0 x).1 : E), u⟫ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal S _).mp (V.measurableEquivProd 0 x).1.property u
            (Submodule.subset_span (Set.mem_insert u {v}))
        rw [← hdecomp, add_zero, inner_add_left, horth, zero_add]
      have hw_v : ⟪(w : E), v⟫ = ⟪x, v⟫ := by
        have horth : ⟪((V.measurableEquivProd 0 x).1 : E), v⟫ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal S _).mp (V.measurableEquivProd 0 x).1.property v
            (Submodule.subset_span (Set.mem_insert_of_mem u rfl))
        rw [← hdecomp, add_zero, inner_add_left, horth, zero_add]
      have hdiffS : (w : E) - w₀E ∈ S := by
        rw [← show Vᗮ = S from Submodule.orthogonal_orthogonal S]
        exact Vᗮ.sub_mem w.property hw₀V
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hdiffS
      have heq1 : a + b * ρ = ⟪x, u⟫ - c₁ := by
        have h := congrArg (fun z : E ↦ ⟪z, u⟫) hab
        rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm u v,
          inner_sub_left, hw_u, hw₀_u] at h
      have heq2 : a * ρ + b = ⟪x, v⟫ - c₂ := by
        have h := congrArg (fun z : E ↦ ⟪z, v⟫) hab
        rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
          inner_sub_left, hw_v, hw₀_v] at h
      have ha_eq : (1 - ρ ^ 2) * a = (⟪x, u⟫ - c₁) - ρ * (⟪x, v⟫ - c₂) := by
        rw [← heq1, ← heq2]; ring
      have hb_eq : (1 - ρ ^ 2) * b = (⟪x, v⟫ - c₂) - ρ * (⟪x, u⟫ - c₁) := by
        rw [← heq1, ← heq2]; ring
      have hρ_le : |ρ| ≤ 1 := by simpa [ρ, hu, hv] using abs_real_inner_le_norm u v
      have ha_abs : |a| ≤ 4 * (t * RQ) / (1 - ρ ^ 2) := by
        have hnum : |(⟪x, u⟫ - c₁) - ρ * (⟪x, v⟫ - c₂)| ≤ 4 * (t * RQ) :=
          (abs_sub _ _).trans <| by
            rw [abs_mul]; linarith [mul_le_mul hρ_le hxv (abs_nonneg _) zero_le_one]
        rwa [le_div_iff₀ h1ρ, mul_comm |a| _, ← abs_of_pos h1ρ, ← abs_mul, ha_eq]
      have hb_abs : |b| ≤ 4 * (t * RQ) / (1 - ρ ^ 2) := by
        have hnum : |(⟪x, v⟫ - c₂) - ρ * (⟪x, u⟫ - c₁)| ≤ 4 * (t * RQ) :=
          (abs_sub _ _).trans <| by
            rw [abs_mul]; linarith [mul_le_mul hρ_le hxu (abs_nonneg _) zero_le_one]
        rwa [le_div_iff₀ h1ρ, mul_comm |b| _, ← abs_of_pos h1ρ, ← abs_mul, hb_eq]
      change ‖(w : E) - w₀E‖ ≤ Cuv * t
      rw [← hab]
      calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = |a| + |b| := by simp [norm_smul, Real.norm_eq_abs, hu, hv]
        _ ≤ 4 * (t * RQ) / (1 - ρ ^ 2) + 4 * (t * RQ) / (1 - ρ ^ 2) := add_le_add ha_abs hb_abs
        _ = Cuv * t := by dsimp [Cuv]; ring

private noncomputable def facetOutPrism
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (c : ℝ) (F : Set E) (h : ℝ) : Set E :=
  (TauCeti.orthogonalLineEquiv u hu) ''
    (((fun w : (ℝ ∙ u)ᗮ ↦ c • u + (w : E)) ⁻¹' F) ×ˢ Set.Ioc c (c + h))

private lemma volume_outPrism_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) (c : ℝ)
    {F : Set E} (hFcpt : IsCompact F) (hFsub : F ⊆ {x : E | ⟪x, u⟫ = c}) {h : ℝ} :
    volume (facetOutPrism u hu c F h) = μHE[Module.finrank ℝ E - 1] F * ENNReal.ofReal h := by
  let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c • u + (w : E)
  let e := TauCeti.orthogonalLineEquiv u hu
  have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c
  have hpre_cpt : IsCompact (φ ⁻¹' F) := hφ_iso.isClosedEmbedding.isCompact_preimage hFcpt
  have hS_meas : MeasurableSet ((φ ⁻¹' F) ×ˢ Set.Ioc c (c + h)) :=
    hpre_cpt.isClosed.measurableSet.prod measurableSet_Ioc
  have himg_eq : e '' ((φ ⁻¹' F) ×ˢ Set.Ioc c (c + h)) =
      e.symm ⁻¹' ((φ ⁻¹' F) ×ˢ Set.Ioc c (c + h)) :=
    e.toEquiv.image_eq_preimage_symm _
  have himg_meas : MeasurableSet (e '' ((φ ⁻¹' F) ×ˢ Set.Ioc c (c + h))) := by
    rw [himg_eq]
    exact hS_meas.preimage e.symm.continuous.measurable
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u hu
  have hvol_img : volume (e '' ((φ ⁻¹' F) ×ˢ Set.Ioc c (c + h))) =
      volume (φ ⁻¹' F) * volume (Set.Ioc c (c + h)) := by
    rw [← hmp.measure_preimage himg_meas.nullMeasurableSet]
    change (volume.prod volume) (e ⁻¹' (e '' ((φ ⁻¹' F) ×ˢ Set.Ioc c (c + h)))) = _
    rw [Set.preimage_image_eq _ e.injective, Measure.prod_prod]
  have hmeas_F : volume (φ ⁻¹' F) = μHE[Module.finrank ℝ E - 1] F :=
    volume_preimage_facet_eq hu c hFcpt hFsub
  change volume (e '' ((φ ⁻¹' F) ×ˢ Set.Ioc c (c + h))) = _
  rw [hvol_img, hmeas_F, Real.volume_Ioc, add_sub_cancel_left]

private lemma sdiff_add_smul_subset_outPrism_union_badTube
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : Set E} (h0P : (0 : E) ∈ interior P) (hQcpt : IsCompact Q)
    (u : {F : Set E // _root_.Convex.IsFacet P F} → E)
    (c : {F : Set E // _root_.Convex.IsFacet P F} → ℝ)
    (hu_norm : ∀ F, ‖u F‖ = 1)
    (hF_supp : ∀ F, F.val = _root_.Convex.supportFaceSet P (u F))
    (hF_inner : ∀ F, ∀ x ∈ F.val, ⟪x, u F⟫ = c F)
    (hP_iInter : P = ⋂ F, {x : E | ⟪x, u F⟫ ≤ c F})
    {RP RQ : ℝ} (hRP_bdd : ∀ p ∈ P, ‖p‖ ≤ RP) (hRQ_bdd : ∀ q ∈ Q, ‖q‖ ≤ RQ)
    (T_bad : {p : {F : Set E // _root_.Convex.IsFacet P F} ×
      {F : Set E // _root_.Convex.IsFacet P F} // u p.2 ≠ u p.1 ∧ u p.2 ≠ -u p.1} →
      ℝ → Set E)
    (hT_bad : ∀ p t, 0 ≤ t → ∀ x : E, ‖x‖ ≤ RP + RQ → |⟪x, u p.val.1⟫ - c p.val.1| ≤ t * RQ →
      |⟪x, u p.val.2⟫ - c p.val.2| ≤ 3 * t * RQ → x ∈ T_bad p t)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    let hQ := fun F ↦ sSup ((fun q : E ↦ ⟪q, u F⟫) '' Q)
    (P + t • Q) \ P ⊆
      (⋃ F, facetOutPrism (u F) (hu_norm F) (c F) F.val (t * hQ F)) ∪
        ⋃ p, T_bad p t := by
  intro hQ x hx
  obtain ⟨hx_add, hx_notP⟩ := hx
  obtain ⟨p, hpP, _, ⟨q, hqQ, rfl⟩, rfl⟩ := hx_add
  have hc_pos (F : {F : Set E // _root_.Convex.IsFacet P F}) : 0 < c F :=
    facet_offset_pos_of_zero_mem_interior h0P (hu_norm F) fun z hz ↦ by
      rw [hP_iInter, Set.mem_iInter] at hz; exact hz F
  have hp_le (G : {F : Set E // _root_.Convex.IsFacet P F}) : ⟪p, u G⟫ ≤ c G := by
    rw [hP_iInter, Set.mem_iInter] at hpP; exact hpP G
  have hF_ex : ∃ F, c F < ⟪p + t • q, u F⟫ := by
    by_contra hall; push Not at hall
    exact hx_notP (hP_iInter ▸ Set.mem_iInter.mpr hall)
  obtain ⟨F, hF_gt⟩ := hF_ex
  have hx_norm : ‖p + t • q‖ ≤ RP + RQ := by
    calc ‖p + t • q‖ ≤ ‖p‖ + ‖t • q‖ := norm_add_le _ _
      _ = ‖p‖ + t * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ RP + 1 * RQ := by gcongr; exacts [hRP_bdd p hpP, hRQ_bdd q hqQ]
      _ = RP + RQ := by ring
  let s : ℝ := ⟪p + t • q, u F⟫ - c F
  have hs_pos : 0 < s := sub_pos.mpr hF_gt
  have hhQ_le : ⟪q, u F⟫ ≤ hQ F :=
    le_csSup (hQcpt.image (continuous_id.inner continuous_const)).bddAbove ⟨q, hqQ, rfl⟩
  have hs_le_hQ : s ≤ t * hQ F := by
    have h1 : ⟪p + t • q, u F⟫ = ⟪p, u F⟫ + t * ⟪q, u F⟫ := by
      rw [inner_add_left, real_inner_smul_left]
    have h3 := hp_le F
    dsimp [s]; nlinarith [ht_pos]
  have hs_le_RQ : s ≤ t * RQ := by
    have h1 : ⟪p + t • q, u F⟫ - c F ≤ ⟪p + t • q, u F⟫ - ⟪p, u F⟫ :=
      sub_le_sub_left (hp_le F) _
    have h2 : ⟪p + t • q, u F⟫ - ⟪p, u F⟫ = t * ⟪q, u F⟫ := by
      rw [inner_add_left, real_inner_smul_left]; ring
    have h3 : ⟪q, u F⟫ ≤ RQ := by
      calc ⟪q, u F⟫ ≤ ‖q‖ * ‖u F‖ := real_inner_le_norm q (u F)
        _ = ‖q‖ := by rw [hu_norm F, mul_one]
        _ ≤ RQ := hRQ_bdd q hqQ
    dsimp [s]; nlinarith [ht_pos]
  let y : E := (p + t • q) - s • u F
  have hy_inner : ⟪y, u F⟫ = c F := by
    dsimp [y, s]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm F,
      one_pow, mul_one]
    ring
  by_cases hyF : y ∈ F.val
  · left
    rw [Set.mem_iUnion]
    refine ⟨F, ?_⟩
    have hy_orth : y - c F • u F ∈ (ℝ ∙ u F)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm F, hy_inner]
      ring
    refine ⟨(⟨y - c F • u F, hy_orth⟩, ⟪p + t • q, u F⟫),
      ⟨by simpa using hyF, hF_gt, by linarith [hs_le_hQ]⟩, ?_⟩
    rw [TauCeti.orthogonalLineEquiv_apply]
    dsimp [y, s]; module
  · right
    have hy_notP : y ∉ P := fun hyP ↦ hyF <| by
      rw [hF_supp F]
      refine ⟨hyP, fun z hzP ↦ ?_⟩
      rw [hy_inner]
      rw [hP_iInter, Set.mem_iInter] at hzP
      exact hzP F
    have hG_ex : ∃ G, c G < ⟪y, u G⟫ := by
      by_contra hall; push Not at hall
      exact hy_notP (hP_iInter ▸ Set.mem_iInter.mpr hall)
    obtain ⟨G, hG_gt⟩ := hG_ex
    have hne_u : u G ≠ u F := by
      intro heq
      have hGF : G.val = F.val := by rw [hF_supp G, hF_supp F, heq]
      obtain ⟨z, hzF⟩ := F.property.nonempty
      have hc_eq : c G = c F := by
        rw [← hF_inner G z (hGF ▸ hzF), ← hF_inner F z hzF, heq]
      rw [heq, hc_eq, hy_inner] at hG_gt
      exact lt_irrefl _ hG_gt
    have hne_neg : u G ≠ -u F := by
      intro heq
      rw [heq, inner_neg_right, hy_inner] at hG_gt
      linarith [hc_pos F, hc_pos G]
    have hyp_dist : ‖y - p‖ ≤ 2 * t * RQ := by
      have hsub : y - p = t • q - s • u F := by dsimp [y]; abel
      rw [hsub]
      calc ‖t • q - s • u F‖ ≤ ‖t • q‖ + ‖s • u F‖ := norm_sub_le _ _
        _ = t * ‖q‖ + s * ‖u F‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hs_pos.le]
        _ = t * ‖q‖ + s := by rw [hu_norm F, mul_one]
        _ ≤ t * RQ + t * RQ := add_le_add (mul_le_mul_of_nonneg_left (hRQ_bdd q hqQ) ht_pos.le)
            hs_le_RQ
        _ = 2 * t * RQ := by ring
    have hy_G_bd : 0 < ⟪y, u G⟫ - c G ∧ ⟪y, u G⟫ - c G ≤ 2 * t * RQ := by
      refine ⟨sub_pos.mpr hG_gt, ?_⟩
      have h1 : ⟪y, u G⟫ - c G ≤ ⟪y, u G⟫ - ⟪p, u G⟫ := sub_le_sub_left (hp_le G) _
      rw [← inner_sub_left] at h1
      have h2 : ⟪y - p, u G⟫ ≤ ‖y - p‖ := by
        simpa [hu_norm G] using real_inner_le_norm (y - p) (u G)
      exact h1.trans (h2.trans hyp_dist)
    have hx_F_bd : |⟪p + t • q, u F⟫ - c F| ≤ t * RQ := by
      rw [abs_of_pos hs_pos]; exact hs_le_RQ
    have hRQ_nn : 0 ≤ RQ := (norm_nonneg q).trans (hRQ_bdd q hqQ)
    have hx_G_bd : |⟪p + t • q, u G⟫ - c G| ≤ 3 * t * RQ := by
      have hx_eq : ⟪p + t • q, u G⟫ - c G = (⟪y, u G⟫ - c G) + s * ⟪u F, u G⟫ := by
        have h1 : p + t • q = y + s • u F := by dsimp [y]; abel
        rw [h1, inner_add_left, real_inner_smul_left]; ring
      have hρ : |⟪u F, u G⟫| ≤ 1 := by
        simpa [hu_norm F, hu_norm G] using abs_real_inner_le_norm (u F) (u G)
      rw [hx_eq]
      calc |(⟪y, u G⟫ - c G) + s * ⟪u F, u G⟫|
          ≤ |⟪y, u G⟫ - c G| + |s * ⟪u F, u G⟫| := abs_add_le _ _
        _ = (⟪y, u G⟫ - c G) + s * |⟪u F, u G⟫| := by
            rw [abs_of_pos hy_G_bd.1, abs_mul, abs_of_pos hs_pos]
        _ ≤ 2 * t * RQ + (t * RQ) * 1 := by
            refine add_le_add hy_G_bd.2 (mul_le_mul hs_le_RQ hρ (abs_nonneg _)
              (mul_nonneg ht_pos.le hRQ_nn))
        _ = 3 * t * RQ := by ring
    rw [Set.mem_iUnion]
    exact ⟨⟨(F, G), hne_u, hne_neg⟩,
      hT_bad ⟨(F, G), hne_u, hne_neg⟩ t ht_pos.le (p + t • q) hx_norm hx_F_bd hx_G_bd⟩

private lemma volumeReal_add_smul_le_polytope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P Q : Set E} (hP : _root_.Convex.IsPolytope P) (h0P : (0 : E) ∈ interior P)
    (hQcpt : IsCompact Q) (h0Q : (0 : E) ∈ Q)
    (u : {F : Set E // _root_.Convex.IsFacet P F} → E)
    (c : {F : Set E // _root_.Convex.IsFacet P F} → ℝ)
    (hu_norm : ∀ F, ‖u F‖ = 1)
    (hF_supp : ∀ F, F.val = _root_.Convex.supportFaceSet P (u F))
    (hF_inner : ∀ F, ∀ x ∈ F.val, ⟪x, u F⟫ = c F)
    (hP_iInter : P = ⋂ F, {x : E | ⟪x, u F⟫ ≤ c F}) :
    let hQ : {F : Set E // _root_.Convex.IsFacet P F} → ℝ :=
      fun F ↦ sSup ((fun q : E ↦ ⟪q, u F⟫) '' Q)
    let : Fintype {F : Set E // _root_.Convex.IsFacet P F} := hP.finite_facets.fintype
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      volume.real (P + t • Q) ≤
        volume.real P + t * (∑ F, hQ F * (μHE[Module.finrank ℝ E - 1]).real F.val) + C * t ^ 2 := by
  classical
  intro hQ
  let ι := {F : Set E // _root_.Convex.IsFacet P F}
  let : Fintype ι := hP.finite_facets.fintype
  obtain ⟨RP, _, hRP_bdd⟩ := hP.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨RQ, hRQ_pos, hRQ_bdd⟩ := hQcpt.isBounded.exists_pos_norm_le
  have hhQ_nn (F : ι) : 0 ≤ hQ F := by
    have hbdd : BddAbove ((fun q : E ↦ ⟪q, u F⟫) '' Q) :=
      (hQcpt.image (continuous_id.inner continuous_const)).bddAbove
    simpa using le_csSup hbdd ⟨0, h0Q, by simp⟩
  let badIdx := {p : ι × ι // u p.2 ≠ u p.1 ∧ u p.2 ≠ -u p.1}
  have hbad_data : ∀ p : badIdx,
      ∃ (T : ℝ → Set E) (C : ℝ≥0∞), C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
        volume (T t) ≤ ENNReal.ofReal (t ^ 2) * C ∧
        ∀ x : E, ‖x‖ ≤ RP + RQ → |⟪x, u p.val.1⟫ - c p.val.1| ≤ t * RQ →
          |⟪x, u p.val.2⟫ - c p.val.2| ≤ 3 * t * RQ → x ∈ T t := fun p ↦
    volume_badTube_bound (u p.val.1) (u p.val.2) (hu_norm p.val.1)
        (hu_norm p.val.2) p.property.1 p.property.2
      (c p.val.1) (c p.val.2) RP RQ hRQ_pos.le
  choose T_bad C_bad hC_bad_lt hT_bad using hbad_data
  have : Fintype badIdx := Subtype.fintype _
  let C_total : ℝ≥0∞ := ∑ p : badIdx, C_bad p
  have hC_total_lt : C_total < ∞ := ENNReal.sum_lt_top.mpr fun p _ ↦ hC_bad_lt p
  refine ⟨C_total.toReal, ENNReal.toReal_nonneg, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [Set.zero_smul_set ⟨0, h0Q⟩, add_zero]; simp
  have hcov := sdiff_add_smul_subset_outPrism_union_badTube h0P hQcpt u c hu_norm
    hF_supp hF_inner hP_iInter hRP_bdd hRQ_bdd T_bad (fun p s hs ↦ (hT_bad p s hs).2)
    ht_pos ht.2
  have hvol_le : volume (P + t • Q) ≤
      volume P + ((∑ F : ι, volume (facetOutPrism (u F) (hu_norm F) (c F) F.val (t * hQ F))) +
        ∑ p : badIdx, volume (T_bad p t)) := by
    calc volume (P + t • Q) ≤ volume (P ∪ (P + t • Q) \ P) := measure_mono (fun x hx ↦ by
          by_cases hxP : x ∈ P
          · exact Or.inl hxP
          · exact Or.inr ⟨hx, hxP⟩)
      _ ≤ volume P + volume ((P + t • Q) \ P) := measure_union_le _ _
      _ ≤ volume P + volume ((⋃ F : ι, facetOutPrism (u F) (hu_norm F) (c F) F.val (t * hQ F)) ∪
            ⋃ p : badIdx, T_bad p t) := add_le_add le_rfl (measure_mono hcov)
      _ ≤ volume P + (volume (⋃ F : ι, facetOutPrism (u F) (hu_norm F) (c F) F.val (t * hQ F)) +
            volume (⋃ p : badIdx, T_bad p t)) := add_le_add le_rfl (measure_union_le _ _)
      _ ≤ volume P + ((∑ F : ι, volume (facetOutPrism (u F) (hu_norm F) (c F) F.val (t * hQ F))) +
            ∑ p : badIdx, volume (T_bad p t)) := by
          gcongr
          · exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
          · exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
  have hout_eq (F : ι) :
      volume (facetOutPrism (u F) (hu_norm F) (c F) F.val (t * hQ F)) =
        μHE[Module.finrank ℝ E - 1] F.val * ENNReal.ofReal (t * hQ F) :=
    volume_outPrism_eq (hu_norm F) (c F) (F.property.isFace.isCompact hP.isCompact)
      (fun x hx ↦ hF_inner F x hx)
  have hbad_le : ∑ p : badIdx, volume (T_bad p t) ≤ ENNReal.ofReal (t ^ 2) * C_total := by
    calc ∑ p : badIdx, volume (T_bad p t)
        ≤ ∑ p : badIdx, ENNReal.ofReal (t ^ 2) * C_bad p :=
          Finset.sum_le_sum fun p _ ↦ (hT_bad p t ht.1).1
      _ = ENNReal.ofReal (t ^ 2) * C_total := by
          dsimp [C_total]; rw [Finset.mul_sum]
  have hfin_out (F : ι) : μHE[Module.finrank ℝ E - 1] F.val * ENNReal.ofReal (t * hQ F) < ∞ :=
    ENNReal.mul_lt_top (euclideanHausdorffMeasure_facet_lt_top hP ⟨0,
      h0P⟩ F.property) ENNReal.ofReal_lt_top
  have hrhs_lt : volume P +
      ((∑ F : ι, μHE[Module.finrank ℝ E - 1] F.val * ENNReal.ofReal (t * hQ F)) +
        ENNReal.ofReal (t ^ 2) * C_total) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hP.isCompact.measure_lt_top, ENNReal.add_lt_top.mpr
      ⟨ENNReal.sum_lt_top.mpr fun F _ ↦ hfin_out F,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_total_lt⟩⟩
  have hreal := ENNReal.toReal_mono hrhs_lt.ne <|
    hvol_le.trans (add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun F _ ↦ le_of_eq (hout_eq F))
      hbad_le))
  rw [ENNReal.toReal_add hP.isCompact.measure_lt_top.ne (ENNReal.add_lt_top.mpr
      ⟨ENNReal.sum_lt_top.mpr fun F _ ↦ hfin_out F,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_total_lt⟩).ne,
    ENNReal.toReal_add (ENNReal.sum_lt_top.mpr fun F _ ↦ hfin_out F).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_total_lt).ne,
    ENNReal.toReal_sum fun F _ ↦ (hfin_out F).ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t)] at hreal
  have hsum_eq :
      ∑ F : ι, (μHE[Module.finrank ℝ E - 1] F.val * ENNReal.ofReal (t * hQ F)).toReal =
        t * ∑ F : ι, hQ F * (μHE[Module.finrank ℝ E - 1]).real F.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ht.1 (hhQ_nn F))]
    change (μHE[Module.finrank ℝ E - 1]).real F.val * (t * hQ F) = _
    ring
  rw [hsum_eq] at hreal
  simpa only [measureReal_def, add_assoc, mul_comm (t ^ 2) C_total.toReal] using hreal

private def facetCone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c : ℝ) (F : Set E) : Set E :=
  {x : E | 0 < ⟪x, u⟫ ∧ ⟪x, u⟫ ≤ c ∧
    (c / ⟪x, u⟫) • x ∈ (fun w : (ℝ ∙ u)ᗮ ↦ c • u + (w : E)) ''
      interior ((fun w : (ℝ ∙ u)ᗮ ↦ c • u + (w : E)) ⁻¹' F)}

private lemma facetCone_subset_and_disjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (h0P : (0 : E) ∈ interior P)
    (u : {F : Set E // _root_.Convex.IsFacet P F} → E)
    (c : {F : Set E // _root_.Convex.IsFacet P F} → ℝ)
    (hu_norm : ∀ F, ‖u F‖ = 1)
    (hF_supp : ∀ F, F.val = _root_.Convex.supportFaceSet P (u F))
    (hF_inner : ∀ F, ∀ x ∈ F.val, ⟪x, u F⟫ = c F)
    (hP_iInter : P = ⋂ F, {x : E | ⟪x, u F⟫ ≤ c F}) :
    (∀ F, facetCone (u F) (c F) F.val ⊆ P) ∧
      Pairwise (fun F₁ F₂ ↦ Disjoint (facetCone (u F₁) (c F₁) F₁.val)
        (facetCone (u F₂) (c F₂) F₂.val)) ∧
      (∀ F, MeasurableSet (facetCone (u F) (c F) F.val)) := by
  let ι := {F : Set E // _root_.Convex.IsFacet P F}
  have hc_pos (F : ι) : 0 < c F :=
    facet_offset_pos_of_zero_mem_interior h0P (hu_norm F) fun z hz ↦ by
      rw [hP_iInter, Set.mem_iInter] at hz; exact hz F
  let φ : (F : ι) → (ℝ ∙ u F)ᗮ → E := fun F w ↦ c F • u F + (w : E)
  have hF_int_intrinsic (F : ι) :
      φ F '' interior (φ F ⁻¹' F.val) ⊆ intrinsicInterior ℝ F.val := by
    let ψ : (ℝ ∙ u F)ᗮ →ᵃⁱ[ℝ] E :=
      (AffineIsometryEquiv.constVAdd ℝ E (c F • u F)).toAffineIsometry.comp
        (ℝ ∙ u F)ᗮ.subtypeₗᵢ.toAffineIsometry
    have himg_F : ψ '' (φ F ⁻¹' F.val) = F.val := by
      ext x; refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ (show ψ w ∈ F.val from hw), fun hx ↦ ?_⟩
      have hx_orth : x - c F • u F ∈ (ℝ ∙ u F)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm F, hF_inner F x hx]
        ring
      exact ⟨⟨x - c F • u F, hx_orth⟩, by simpa [φ] using hx, by
        change c F • u F + (x - c F • u F) = x; abel⟩
    have hψ_eq : ⇑ψ = φ F := funext fun w ↦ by simp [ψ, φ, vadd_eq_add]
    conv_rhs => rw [← himg_F, AffineIsometry.intrinsicInterior_image]
    rw [hψ_eq]
    exact Set.image_mono interior_subset_intrinsicInterior
  refine ⟨?_, ?_, ?_⟩
  · intro F x hx
    obtain ⟨hx_pos, hx_le, y, hy_int, hy_eq⟩ := hx
    let s : ℝ := ⟪x, u F⟫ / c F
    have hs_pos : 0 < s := div_pos hx_pos (hc_pos F)
    have hs_le : s ≤ 1 := (div_le_one (hc_pos F)).mpr hx_le
    have hy_pre : y ∈ φ F ⁻¹' F.val := interior_subset hy_int
    have hyP : φ F y ∈ P := F.property.isFace.subset hy_pre
    have hx_comb : (1 - s) • (0 : E) + s • φ F y = x := by
      have hy' : φ F y = (c F / ⟪x, u F⟫) • x := hy_eq
      rw [smul_zero, zero_add, hy', smul_smul]
      have hmul : s * (c F / ⟪x, u F⟫) = 1 := by
        dsimp [s]; field_simp [hx_pos.ne', (hc_pos F).ne']
      rw [hmul, one_smul]
    rw [← hx_comb]
    exact hP.convex (interior_subset h0P) hyP (sub_nonneg.mpr hs_le) hs_pos.le (sub_add_cancel 1 s)
  · intro F₁ F₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hx₁_pos, -, w₁, hw₁_int, hw₁_eq⟩ := hx₁
    obtain ⟨hx₂_pos, -, w₂, hw₂_int, hw₂_eq⟩ := hx₂
    let s₁ : ℝ := ⟪x, u F₁⟫ / c F₁
    let s₂ : ℝ := ⟪x, u F₂⟫ / c F₂
    have hs₁_pos : 0 < s₁ := div_pos hx₁_pos (hc_pos F₁)
    have hs₂_pos : 0 < s₂ := div_pos hx₂_pos (hc_pos F₂)
    let y₁ : E := φ F₁ w₁
    let y₂ : E := φ F₂ w₂
    have hy₁_int : y₁ ∈ intrinsicInterior ℝ F₁.val := hF_int_intrinsic F₁ ⟨w₁, hw₁_int, rfl⟩
    have hy₁F : y₁ ∈ F₁.val := intrinsicInterior_subset hy₁_int
    have hw₂_pre : w₂ ∈ φ F₂ ⁻¹' F₂.val := interior_subset hw₂_int
    have hy₂F : y₂ ∈ F₂.val := hw₂_pre
    have hx_y₁ : x = s₁ • y₁ := by
      have hw₁' : φ F₁ w₁ = (c F₁ / ⟪x, u F₁⟫) • x := hw₁_eq
      dsimp [y₁, s₁]; rw [hw₁', smul_smul]
      rw [show s₁ * (c F₁ / ⟪x, u F₁⟫) = 1 by dsimp [s₁]; field_simp [hx₁_pos.ne', (hc_pos F₁).ne'],
        one_smul]
    have hx_y₂ : x = s₂ • y₂ := by
      have hw₂' : φ F₂ w₂ = (c F₂ / ⟪x, u F₂⟫) • x := hw₂_eq
      dsimp [y₂, s₂]; rw [hw₂', smul_smul]
      rw [show s₂ * (c F₂ / ⟪x, u F₂⟫) = 1 by dsimp [s₂]; field_simp [hx₂_pos.ne', (hc_pos F₂).ne'],
        one_smul]
    have hx_y₁' : s₁ • y₁ = s₂ • y₂ := hx_y₁.symm.trans hx_y₂
    have hs₁_le_s₂ : s₁ ≤ s₂ := by
      have h_eq : s₁ * c F₁ = s₂ * ⟪y₂, u F₁⟫ := by
        have := congrArg (fun z : E ↦ ⟪z, u F₁⟫) hx_y₁'
        rwa [real_inner_smul_left, real_inner_smul_left, hF_inner F₁ y₁ hy₁F] at this
      have hy₂_P : ⟪y₂, u F₁⟫ ≤ c F₁ := by
        have := F₂.property.isFace.subset hy₂F
        rw [hP_iInter, Set.mem_iInter] at this
        exact this F₁
      have hmul : s₁ * c F₁ ≤ s₂ * c F₁ := h_eq ▸ mul_le_mul_of_nonneg_left hy₂_P hs₂_pos.le
      exact le_of_mul_le_mul_right hmul (hc_pos F₁)
    have hs₂_le_s₁ : s₂ ≤ s₁ := by
      have h_eq : s₁ * ⟪y₁, u F₂⟫ = s₂ * c F₂ := by
        have := congrArg (fun z : E ↦ ⟪z, u F₂⟫) hx_y₁'
        rwa [real_inner_smul_left, real_inner_smul_left, hF_inner F₂ y₂ hy₂F] at this
      have hy₁_P : ⟪y₁, u F₂⟫ ≤ c F₂ := by
        have := F₁.property.isFace.subset hy₁F
        rw [hP_iInter, Set.mem_iInter] at this
        exact this F₂
      have hmul : s₂ * c F₂ ≤ s₁ * c F₂ := h_eq ▸ mul_le_mul_of_nonneg_left hy₁_P hs₁_pos.le
      exact le_of_mul_le_mul_right hmul (hc_pos F₂)
    have hs_eq : s₁ = s₂ := le_antisymm hs₁_le_s₂ hs₂_le_s₁
    have hy_eq : y₁ = y₂ := by
      rw [hs_eq] at hx_y₁'
      exact smul_right_injective E hs₂_pos.ne' hx_y₁'
    have hconst_F₁ : ∀ z ∈ F₁.val, ⟪z, u F₂⟫ = c F₂ := by
      let a : E →ᵃ[ℝ] ℝ :=
        { toFun := fun z ↦ c F₂ - ⟪z, u F₂⟫
          linear := -(innerSL ℝ (u F₂)).toLinearMap
          map_vadd' p v := by
            simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
              innerSL_apply_apply, inner_add_left, real_inner_comm v (u F₂)]
            ring }
      have ha_nn : ∀ z ∈ F₁.val, 0 ≤ a z := fun z hz ↦ by
        have hzP := F₁.property.isFace.subset hz
        rw [hP_iInter, Set.mem_iInter] at hzP
        have hzP2 : ⟪z, u F₂⟫ ≤ c F₂ := hzP F₂
        change 0 ≤ c F₂ - ⟪z, u F₂⟫
        linarith
      have ha_y₁ : a y₁ = 0 := by
        change c F₂ - ⟪y₁, u F₂⟫ = 0
        rw [hy_eq, hF_inner F₂ y₂ hy₂F, sub_self]
      intro z hz
      have hzero := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior ha_nn hy₁_int ha_y₁ hz
      change c F₂ - ⟪z, u F₂⟫ = 0 at hzero
      linarith
    have hF₁_sub_F₂ : F₁.val ⊆ F₂.val := by
      rw [hF_supp F₂]
      intro z hz
      refine ⟨F₁.property.isFace.subset hz, fun w hwP ↦ ?_⟩
      rw [hconst_F₁ z hz]
      rw [hP_iInter, Set.mem_iInter] at hwP
      exact hwP F₂
    have hu₂_mem : u F₂ ∈ _root_.Convex.normalCone P F₁.val := by
      rw [_root_.Convex.mem_normalCone_iff, ← hF_supp F₂]
      exact hF₁_sub_F₂
    have hu_eq : u F₂ = u F₁ :=
      (hP.existsUnique_unit_normal_of_isFacet ⟨0, h0P⟩ F₁.property).unique
        ⟨hu_norm F₂, hu₂_mem⟩ ⟨hu_norm F₁, by
          rw [_root_.Convex.mem_normalCone_iff, ← hF_supp F₁]⟩
    have hF_eq : F₁.val = F₂.val := by rw [hF_supp F₁, hF_supp F₂, hu_eq]
    exact hne (Subtype.ext hF_eq)
  · intro F
    let projF : E → (ℝ ∙ u F)ᗮ := fun x ↦
      (ℝ ∙ u F)ᗮ.orthogonalProjectionOnto ((c F / ⟪x, u F⟫) • x - c F • u F)
    have hproj_meas : Measurable projF := by
      have h1 : Measurable fun x : E ↦ c F / ⟪x, u F⟫ :=
        measurable_const.div (continuous_id.inner continuous_const).measurable
      have h2 : Measurable fun x : E ↦ (c F / ⟪x, u F⟫) • x - c F • u F :=
        (h1.smul measurable_id).sub measurable_const
      exact (ℝ ∙ u F)ᗮ.orthogonalProjectionOnto.continuous.measurable.comp h2
    have hC_eq : facetCone (u F) (c F) F.val =
        {x : E | 0 < ⟪x, u F⟫} ∩ {x : E | ⟪x, u F⟫ ≤ c F} ∩
          (projF ⁻¹' interior (φ F ⁻¹' F.val)) := by
      ext x
      simp only [facetCone, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_assoc]
      refine and_congr_right fun hx_pos ↦ and_congr_right fun _ ↦ ?_
      have horth : (c F / ⟪x, u F⟫) • x - c F • u F ∈ (ℝ ∙ u F)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hu_norm F, one_pow, mul_one]
        field_simp [hx_pos.ne']; ring
      have hproj_val : (projF x : E) = (c F / ⟪x, u F⟫) • x - c F • u F :=
        congrArg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, horth⟩)
      constructor
      · rintro ⟨w, hw, hw_eq⟩
        have hw' : projF x = w := Subtype.ext (by rw [hproj_val, ← hw_eq]; module)
        exact hw' ▸ hw
      · intro hw
        refine ⟨projF x, hw, ?_⟩
        dsimp only
        rw [hproj_val]
        abel
    rw [hC_eq]
    exact ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet.inter
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet).inter
      (isOpen_interior.measurableSet.preimage hproj_meas)

private lemma volume_facetCone_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E)
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {F : Set E} (hF : _root_.Convex.IsFacet P F)
    {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc_pos : 0 < c)
    (hF_inner : ∀ x ∈ F, ⟪x, u⟫ = c) (hC_meas : MeasurableSet (facetCone u c F)) :
    volume (facetCone u c F) =
      μHE[Module.finrank ℝ E - 1] F * ENNReal.ofReal (c / Module.finrank ℝ E) := by
  let d := Module.finrank ℝ E
  let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c • u + (w : E)
  let F₀ : Set (ℝ ∙ u)ᗮ := φ ⁻¹' F
  let F_int : Set (ℝ ∙ u)ᗮ := interior F₀
  have hCF_sep : facetCone u c F = {x ∈ facetCone u c F | ⟪u, x⟫ ∈ Set.Ioc 0 c} := by
    ext x; refine ⟨fun hx ↦ ⟨hx, ?_⟩, And.left⟩
    rw [real_inner_comm]; exact ⟨hx.1, hx.2.1⟩
  rw [hCF_sep, TauCeti.volume_sep_inner_mem_eq_setLIntegral u hu hC_meas.nullMeasurableSet
    measurableSet_Ioc]
  have hF₀_vol : volume F_int = μHE[d - 1] F := by
    have hF₀_conv : Convex ℝ F₀ := by
      let ψ : (ℝ ∙ u)ᗮ →ᵃ[ℝ] E :=
        { toFun := φ
          linear := (ℝ ∙ u)ᗮ.subtype
          map_vadd' p v := by simp [φ, vadd_eq_add]; abel }
      exact (hF.isFace.convex hP.convex).affine_preimage ψ
    rw [measure_interior_of_null_frontier (hF₀_conv.addHaar_frontier volume)]
    exact volume_preimage_facet_eq hu c (hF.isFace.isCompact hP.isCompact) hF_inner
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hfin_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = d - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu_ne
  have hsec (t : ℝ) (ht : t ∈ Set.Ioc 0 c) :
      volume {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ facetCone u c F} =
        ENNReal.ofReal ((t / c) ^ (d - 1)) * μHE[d - 1] F := by
    have hset : {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ facetCone u c F} = (t / c) • F_int := by
      ext y
      have hy_inner : ⟪(y : E) + t • u, u⟫ = t := by
        have hy_orth : ⟪(y : E), u⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
        rw [inner_add_left, hy_orth, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      have hs_pos : 0 < t / c := div_pos ht.1 hc_pos
      simp only [Set.mem_ofPred_eq, facetCone, hy_inner, ht.1, ht.2, true_and]
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs_pos.ne']
      constructor
      · rintro ⟨w, hw, hw_eq⟩
        have hw' : (t / c)⁻¹ • y = w := Subtype.ext (by
          have hinv : (t / c)⁻¹ = c / t := inv_div t c
          have hsub := congrArg (· - c • u) hw_eq
          dsimp at hsub
          rw [smul_add, smul_smul, div_mul_cancel₀ _ ht.1.ne'] at hsub
          simp only [add_sub_cancel_left] at hsub
          simpa [hinv] using hsub.symm)
        exact hw' ▸ hw
      · intro hy_int
        refine ⟨(t / c)⁻¹ • y, hy_int, ?_⟩
        have hinv : (t / c)⁻¹ = c / t := inv_div t c
        dsimp
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht.1.ne', hinv, add_comm]
    rw [hset, Measure.addHaar_smul_of_nonneg volume (div_nonneg ht.1.le hc_pos.le),
      hfin_orth, hF₀_vol]
  have hlint :
      ∫⁻ t in Set.Ioc 0 c, volume {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ facetCone u c F} =
        (∫⁻ t in Set.Ioc 0 c, ENNReal.ofReal ((t / c) ^ (d - 1))) * μHE[d - 1] F := by
    rw [← lintegral_mul_const' _ _ (euclideanHausdorffMeasure_facet_lt_top hP hPint hF).ne]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hsec t ht
  rw [hlint, mul_comm]
  congr 1
  have hcont : Continuous fun t : ℝ ↦ (t / c) ^ (d - 1) := by fun_prop
  have hint_eq : ∫⁻ t in Set.Ioc 0 c, ENNReal.ofReal ((t / c) ^ (d - 1)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..c, (t / c) ^ (d - 1)) := by
    rw [intervalIntegral.integral_of_le hc_pos.le,
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
          pow_nonneg (div_nonneg ht.1.le hc_pos.le) _))]
  have hval : ∫ t in (0 : ℝ)..c, (t / c) ^ (d - 1) = c / d := by
    have hdiv : (fun t : ℝ ↦ (t / c) ^ (d - 1)) = fun t : ℝ ↦ (c ^ (d - 1))⁻¹ * t ^ (d - 1) := by
      ext t; rw [div_pow, div_eq_inv_mul]
    rw [hdiv, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdm1 : (↑(d - 1) + 1 : ℝ) = d := by rw [Nat.cast_sub hdim]; ring
    rw [hdm1, show d - 1 + 1 = d by omega]
    calc (c ^ (d - 1))⁻¹ * (c ^ d / (d : ℝ))
        = (c ^ (d - 1))⁻¹ * ((c ^ (d - 1) * c) / (d : ℝ)) := by
          rw [← pow_succ, Nat.sub_add_cancel hdim]
      _ = c / d := by field_simp [hc_pos.ne', hdne]
  rw [hint_eq, hval]

private lemma sum_facet_cone_volume_le_finrank_mul_volumeReal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E)
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (h0P : (0 : E) ∈ interior P)
    (u : {F : Set E // _root_.Convex.IsFacet P F} → E)
    (c : {F : Set E // _root_.Convex.IsFacet P F} → ℝ)
    (hu_norm : ∀ F, ‖u F‖ = 1)
    (hF_supp : ∀ F, F.val = _root_.Convex.supportFaceSet P (u F))
    (hF_inner : ∀ F, ∀ x ∈ F.val, ⟪x, u F⟫ = c F)
    (hP_iInter : P = ⋂ F, {x : E | ⟪x, u F⟫ ≤ c F}) :
    let : Fintype {F : Set E // _root_.Convex.IsFacet P F} := hP.finite_facets.fintype
    ∑ F, c F * (μHE[Module.finrank ℝ E - 1]).real F.val ≤
      (Module.finrank ℝ E : ℝ) * volume.real P := by
  classical
  let ι := {F : Set E // _root_.Convex.IsFacet P F}
  let : Fintype ι := hP.finite_facets.fintype
  let d := Module.finrank ℝ E
  have hc_pos (F : ι) : 0 < c F :=
    facet_offset_pos_of_zero_mem_interior h0P (hu_norm F) fun z hz ↦ by
      rw [hP_iInter, Set.mem_iInter] at hz; exact hz F
  obtain ⟨hC_sub_P, hC_disj, hC_meas⟩ := facetCone_subset_and_disjoint hP h0P u c hu_norm
    hF_supp hF_inner hP_iInter
  have hC_vol (F : ι) :
      volume (facetCone (u F) (c F) F.val) = μHE[d - 1] F.val * ENNReal.ofReal (c F / d) :=
    volume_facetCone_eq hdim hP ⟨0, h0P⟩ F.property (hu_norm F) (hc_pos F) (hF_inner F) (hC_meas F)
  have hsum_le : ∑ F : ι, volume (facetCone (u F) (c F) F.val) ≤ volume P := by
    calc ∑ F : ι, volume (facetCone (u F) (c F) F.val)
        = ∑' F : ι, volume (facetCone (u F) (c F) F.val) := (tsum_fintype _).symm
      _ = volume (⋃ F : ι, facetCone (u F) (c F) F.val) := (measure_iUnion hC_disj hC_meas).symm
      _ ≤ volume P := measure_mono (Set.iUnion_subset hC_sub_P)
  have hreal := ENNReal.toReal_mono hP.isCompact.measure_lt_top.ne hsum_le
  rw [ENNReal.toReal_sum fun F _ ↦ by
    rw [hC_vol F]; exact (ENNReal.mul_lt_top (euclideanHausdorffMeasure_facet_lt_top hP ⟨0,
      h0P⟩ F.property) ENNReal.ofReal_lt_top).ne] at hreal
  have hsum_eq : ∑ F : ι, (volume (facetCone (u F) (c F) F.val)).toReal =
      (∑ F : ι, c F * (μHE[d - 1]).real F.val) / d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [hC_vol F, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg (hc_pos F).le (by positivity))]
    change (μHE[d - 1]).real F.val * (c F / d) = _
    ring
  dsimp only [d] at hreal hsum_eq
  rw [hsum_eq, div_le_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm] at hreal
  simpa only [measureReal_def] using hreal

end PolytopeVariation

/-! ### Main Minkowski uniqueness theorem -/

section MainTheorem

private lemma hasDerivWithinAt_rpow_of_quadratic_upper_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E)
    (K L : ConvexBody E) (hV_pos : 0 < volume.real (K : Set E))
    (hV_eq : volume.real (L : Set E) = volume.real (K : Set E))
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      volume.real ((K : Set E) + t • (L : Set E)) ≤
        volume.real (K : Set E) + t * (Module.finrank ℝ E * volume.real (K : Set E)) +
          C * t ^ 2) :
    HasDerivWithinAt
      (fun t : ℝ ↦ volume.real ((K : Set E) + t • (L : Set E)) ^ (Module.finrank ℝ E : ℝ)⁻¹)
      (volume.real (L : Set E) ^ (Module.finrank ℝ E : ℝ)⁻¹) (Ioi 0) 0 := by
  let d : ℕ := Module.finrank ℝ E
  let V₀ : ℝ := volume.real (K : Set E)
  let C' : ℝ := (C / ((d : ℝ) * V₀)) * V₀ ^ (d : ℝ)⁻¹
  have hf_upper (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      volume.real ((K : Set E) + t • (L : Set E)) ^ (d : ℝ)⁻¹ ≤
        V₀ ^ (d : ℝ)⁻¹ + t * V₀ ^ (d : ℝ)⁻¹ + C' * t ^ 2 := by
    have h2 := hupper t ht
    have hfac : V₀ + t * ((d : ℝ) * V₀) + C * t ^ 2 =
        V₀ * (1 + ((d : ℝ) * t + (C / V₀) * t ^ 2)) := by
      dsimp [V₀]; field_simp [hV_pos.ne']; ring
    rw [hfac] at h2
    have hrpow_mono : volume.real ((K : Set E) + t • (L : Set E)) ^ (d : ℝ)⁻¹ ≤
        (V₀ * (1 + ((d : ℝ) * t + (C / V₀) * t ^ 2))) ^ (d : ℝ)⁻¹ :=
      Real.rpow_le_rpow measureReal_nonneg h2 (by positivity)
    have hnn1 : 0 ≤ 1 + ((d : ℝ) * t + (C / V₀) * t ^ 2) := by
      have ht0 := ht.1; positivity
    rw [Real.mul_rpow hV_pos.le hnn1] at hrpow_mono
    let a : ℝ := t + (C / ((d : ℝ) * V₀)) * t ^ 2
    have hbern : 1 + ((d : ℝ) * t + (C / V₀) * t ^ 2) ≤ (1 + a) ^ d := by
      have ha_ge : -2 ≤ a := by
        have ht0 := ht.1
        have ha_nn : 0 ≤ a := by dsimp [a]; positivity
        linarith
      have hpow := one_add_mul_le_pow ha_ge d
      refine le_trans (le_of_eq ?_) hpow
      dsimp [a]; field_simp [show (d : ℝ) ≠ 0 by positivity, hV_pos.ne']
    have ha_ge0 : 0 ≤ 1 + a := by
      have ht0 := ht.1; dsimp [a]; positivity
    have hrpow_bern : (1 + ((d : ℝ) * t + (C / V₀) * t ^ 2)) ^ (d : ℝ)⁻¹ ≤ 1 + a := by
      calc (1 + ((d : ℝ) * t + (C / V₀) * t ^ 2)) ^ (d : ℝ)⁻¹
          ≤ ((1 + a) ^ d) ^ (d : ℝ)⁻¹ := Real.rpow_le_rpow hnn1 hbern (by positivity)
        _ = 1 + a := Real.pow_rpow_inv_natCast ha_ge0 (by omega)
    calc volume.real ((K : Set E) + t • (L : Set E)) ^ (d : ℝ)⁻¹
        ≤ V₀ ^ (d : ℝ)⁻¹ * (1 + ((d : ℝ) * t + (C / V₀) * t ^ 2)) ^ (d : ℝ)⁻¹ := hrpow_mono
      _ ≤ V₀ ^ (d : ℝ)⁻¹ * (1 + a) := by gcongr
      _ = V₀ ^ (d : ℝ)⁻¹ + t * V₀ ^ (d : ℝ)⁻¹ + C' * t ^ 2 := by dsimp [a, C']; ring
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi, hV_eq]
  have htend0 : Tendsto (fun t : ℝ ↦ C' * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((continuous_const_mul C').continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add htend0) ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (Ioo_mem_nhdsGT zero_lt_one)] with t ⟨ht0, _⟩
    have hbm := K.volume_real_rpow_add_mul_le_volume_real_add_smul_rpow L (by omega) ht0.le
    rw [hV_eq] at hbm
    have h0eq : (K : Set E) + (0 : ℝ) • (L : Set E) = (K : Set E) := by
      rw [Set.zero_smul_set L.nonempty]; simp
    rw [slope_def_field, h0eq, sub_zero]
    rw [le_div_iff₀ ht0]
    linarith
  · filter_upwards [inter_mem self_mem_nhdsWithin (Ioo_mem_nhdsGT zero_lt_one)] with t ⟨ht0, ht1⟩
    have hup := hf_upper t ⟨ht0.le, ht1.2.le⟩
    have h0eq : (K : Set E) + (0 : ℝ) • (L : Set E) = (K : Set E) := by
      rw [Set.zero_smul_set L.nonempty]; simp
    rw [slope_def_field, h0eq, sub_zero]
    rw [div_le_iff₀ ht0]
    dsimp [V₀, d] at hup ⊢
    linarith

private lemma sum_innerSupportFun_neg_eq_of_opposite_area
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E)
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (harea : ∀ F : Set E, _root_.Convex.IsFacet P F →
      ∀ u : E, ‖u‖ = 1 → u ∈ _root_.Convex.normalCone P F →
        (μHE[Module.finrank ℝ E - 1]).real (_root_.Convex.supportFaceSet P (-u)) =
          (μHE[Module.finrank ℝ E - 1]).real F)
    (u : {F : Set E // _root_.Convex.IsFacet P F} → E)
    (c : {F : Set E // _root_.Convex.IsFacet P F} → ℝ)
    (hu_norm : ∀ F, ‖u F‖ = 1)
    (hu_mem : ∀ F, u F ∈ _root_.Convex.normalCone P F.val)
    (hF_supp : ∀ F, F.val = _root_.Convex.supportFaceSet P (u F))
    (hF_inner : ∀ F, ∀ x ∈ F.val, ⟪x, u F⟫ = c F) :
    let : Fintype {F : Set E // _root_.Convex.IsFacet P F} := hP.finite_facets.fintype
    ∑ F, sSup ((fun q : E ↦ ⟪q, u F⟫) '' (-P)) * (μHE[Module.finrank ℝ E - 1]).real F.val =
      ∑ F, c F * (μHE[Module.finrank ℝ E - 1]).real F.val := by
  classical
  let ι := {F : Set E // _root_.Convex.IsFacet P F}
  let : Fintype ι := hP.finite_facets.fintype
  have hOppFacet (F : ι) :
      _root_.Convex.IsFacet P (_root_.Convex.supportFaceSet P (-u F)) := by
    have heq := harea F.val F.property (u F) (hu_norm F) (hu_mem F)
    have hpos_F : 0 < (μHE[Module.finrank ℝ E - 1]).real F.val :=
      ENNReal.toReal_pos
        (euclideanHausdorffMeasure_facet_pos hP hPint F.property).ne'
        (euclideanHausdorffMeasure_facet_lt_top hP hPint F.property).ne
    have hpos_opp_real :
        0 < (μHE[Module.finrank ℝ E - 1]).real (_root_.Convex.supportFaceSet P (-u F)) :=
      heq.symm ▸ hpos_F
    rw [measureReal_def] at hpos_opp_real
    have hpos_opp :
        0 < μHE[Module.finrank ℝ E - 1] (_root_.Convex.supportFaceSet P (-u F)) :=
      (ENNReal.toReal_pos_iff.mp hpos_opp_real).1
    exact isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos hdim hP hPint
      (by simp [hu_norm F]) hpos_opp
  let σ : ι → ι := fun F ↦ ⟨_root_.Convex.supportFaceSet P (-u F), hOppFacet F⟩
  have hσ_u (F : ι) : u (σ F) = -u F := by
    have hnorm_neg : ‖-u F‖ = 1 := by simp [hu_norm F]
    have hmem_neg : -u F ∈ _root_.Convex.normalCone P (σ F).val := by
      rw [_root_.Convex.mem_normalCone_iff]
    exact (hP.existsUnique_unit_normal_of_isFacet hPint (σ F).property).unique
      ⟨hu_norm (σ F), hu_mem (σ F)⟩ ⟨hnorm_neg, hmem_neg⟩
  have hσ_invol : Function.Involutive σ := fun F ↦ Subtype.ext <| by
    change _root_.Convex.supportFaceSet P (-u (σ F)) = F.val
    rw [hσ_u F, neg_neg, ← hF_supp F]
  have hh_neg_eq (F : ι) : sSup ((fun q : E ↦ ⟪q, u F⟫) '' (-P)) = c (σ F) := by
    obtain ⟨y, hy⟩ := (σ F).property.nonempty
    have hyP : y ∈ P := (σ F).property.isFace.subset hy
    have hy_max : ∀ q ∈ -P, ⟪q, u F⟫ ≤ c (σ F) := by
      intro q hq
      have hzP : -q ∈ P := hq
      have hy_supp : y ∈ _root_.Convex.supportFaceSet P (-u F) := hy
      have hle := hy_supp.2 (-q) hzP
      have hyc : ⟪y, -u F⟫ = c (σ F) := by rw [← hσ_u F]; exact hF_inner (σ F) y hy
      rw [inner_neg_left, inner_neg_right] at hle
      linarith
    have hy_att : c (σ F) ∈ (fun q : E ↦ ⟪q, u F⟫) '' (-P) := by
      refine ⟨-y, Set.neg_mem_neg.mpr hyP, ?_⟩
      dsimp only
      rw [inner_neg_left, ← inner_neg_right, ← hσ_u F]
      exact hF_inner (σ F) y hy
    exact le_antisymm (csSup_le ⟨c (σ F), hy_att⟩ fun _ ⟨q, hq, hqeq⟩ ↦ hqeq ▸ hy_max q hq)
      (le_csSup (hP.isCompact.neg.image (continuous_id.inner continuous_const)).bddAbove hy_att)
  calc ∑ F : ι, sSup ((fun q : E ↦ ⟪q, u F⟫) '' (-P)) *
        (μHE[Module.finrank ℝ E - 1]).real F.val
      = ∑ F : ι, c (σ F) * (μHE[Module.finrank ℝ E - 1]).real (σ F).val := by
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [hh_neg_eq F, ← harea F.val F.property (u F) (hu_norm F) (hu_mem F)]
    _ = ∑ F : ι, c F * (μHE[Module.finrank ℝ E - 1]).real F.val :=
        Fintype.sum_bijective σ hσ_invol.bijective _ _ fun _ ↦ rfl

/-- **Polytope Minkowski uniqueness for central symmetry**: if `P` is a convex polytope in a
finite-dimensional real inner product space `E` with `(interior P).Nonempty` such that every
facet `F` of `P` with unit outward normal `u ∈ _root_.Convex.normalCone P F` has the same
`(d - 1)`-dimensional Euclidean Hausdorff measure as its opposite supporting face
`_root_.Convex.supportFaceSet P (-u)`, then `P` is centrally symmetric. -/
theorem isCentrallySymmetric_of_forall_isFacet_area_opposite_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (harea : ∀ F : Set E, _root_.Convex.IsFacet P F →
      ∀ u : E, ‖u‖ = 1 → u ∈ _root_.Convex.normalCone P F →
        (μHE[Module.finrank ℝ E - 1]).real (_root_.Convex.supportFaceSet P (-u)) =
          (μHE[Module.finrank ℝ E - 1]).real F) :
    PaperLib.Convex.IsCentrallySymmetric P := by
  classical
  by_cases hdim1 : Module.finrank ℝ E ≤ 1
  · have haff : _root_.Convex.affineDim P ≤ 1 := by
      rw [_root_.Convex.affineDim_def]
      exact (Submodule.finrank_le _).trans hdim1
    exact isCentrallySymmetric_of_affineDim_le_one hP.convex hP.isCompact
      (hPint.mono interior_subset) haff
  obtain ⟨p₀, hp₀, h0int, _⟩ :=
    _root_.Convex.IsConvexBody.exists_mem_interior_zero_mem ⟨hP.convex, hP.isCompact, hPint⟩
  let P₀ : Set E := (-p₀) +ᵥ P
  have hP₀_poly : _root_.Convex.IsPolytope P₀ := by
    have hfun : P₀ = (fun x ↦ x + (-p₀)) '' P := by
      ext z
      simp only [P₀, Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm (-p₀) y ▸ h⟩,
        fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm y (-p₀) ▸ h⟩⟩
    rw [hfun]
    exact hP.translate (-p₀)
  have hP₀_area : ∀ F : Set E, _root_.Convex.IsFacet P₀ F →
      ∀ u : E, ‖u‖ = 1 → u ∈ _root_.Convex.normalCone P₀ F →
        (μHE[Module.finrank ℝ E - 1]).real (_root_.Convex.supportFaceSet P₀ (-u)) =
          (μHE[Module.finrank ℝ E - 1]).real F := by
    intro F hF u hu_norm hu_mem
    let F' : Set E := p₀ +ᵥ F
    have hFF' : (-p₀) +ᵥ F' = F := by simp [F', vadd_vadd]
    have hF'face : _root_.Convex.IsFacet P F' := by rwa [← hFF', _root_.Convex.isFacet_vadd] at hF
    have hu_mem' : u ∈ _root_.Convex.normalCone P F' := by
      rwa [← hFF', _root_.Convex.normalCone_vadd] at hu_mem
    have hsupp : _root_.Convex.supportFaceSet P₀ (-u) =
        (-p₀) +ᵥ _root_.Convex.supportFaceSet P (-u) :=
      _root_.Convex.supportFaceSet_vadd P (-p₀) (-u)
    rw [hsupp, measureReal_def, measure_vadd, ← measureReal_def,
      show (μHE[Module.finrank ℝ E - 1]).real F = (μHE[Module.finrank ℝ E - 1]).real F' by
        rw [← hFF', measureReal_def, measure_vadd, ← measureReal_def]]
    exact harea F' hF'face u hu_norm hu_mem'
  rw [← PaperLib.Convex.isCentrallySymmetric_vadd_iff (-p₀) P]
  change PaperLib.Convex.IsCentrallySymmetric P₀
  obtain ⟨u, c, hprops, hP₀_iInter⟩ :=
    hP₀_poly.eq_iInter_facet_halfspace ⟨0, h0int⟩
  have hu_norm : ∀ F, ‖u F‖ = 1 := fun F ↦ (hprops F).1
  have hu_mem : ∀ F, u F ∈ _root_.Convex.normalCone P₀ F.val := fun F ↦ (hprops F).2.1
  have hF_supp : ∀ F, F.val = _root_.Convex.supportFaceSet P₀ (u F) := fun F ↦ (hprops F).2.2.1
  have hF_inner : ∀ F, ∀ x ∈ F.val, ⟪x, u F⟫ = c F := fun F ↦ (hprops F).2.2.2
  have hsum_neg_eq := sum_innerSupportFun_neg_eq_of_opposite_area (by omega) hP₀_poly ⟨0, h0int⟩
    hP₀_area u c hu_norm hu_mem hF_supp hF_inner
  have hcone := sum_facet_cone_volume_le_finrank_mul_volumeReal (by omega) hP₀_poly h0int u c
    hu_norm hF_supp hF_inner hP₀_iInter
  have h0P₀ : (0 : E) ∈ P₀ := interior_subset h0int
  have h0negP₀ : (0 : E) ∈ -P₀ := by simpa using Set.neg_mem_neg.mpr h0P₀
  obtain ⟨C, hC_nn, hupper⟩ := volumeReal_add_smul_le_polytope hP₀_poly h0int
    hP₀_poly.isCompact.neg h0negP₀ u c hu_norm hF_supp hF_inner hP₀_iInter
  let K : ConvexBody E := ⟨P₀, hP₀_poly.convex, hP₀_poly.isCompact, ⟨0, h0P₀⟩⟩
  let L : ConvexBody E := ⟨-P₀, hP₀_poly.convex.neg, hP₀_poly.isCompact.neg, ⟨0, h0negP₀⟩⟩
  have hK_pos : volume (K : Set E) ≠ 0 :=
    ((isOpen_interior.measure_pos volume ⟨0, h0int⟩).trans_le (measure_mono interior_subset)).ne'
  have hL_pos : volume (L : Set E) ≠ 0 := by
    have h0neg : (0 : E) ∈ interior (-P₀) := by
      have h := (Homeomorph.neg E).image_interior P₀
      simp only [Homeomorph.coe_neg, Set.image_neg_eq_neg] at h
      have h0mem : (0 : E) ∈ -interior P₀ := by simpa using Set.neg_mem_neg.mpr h0int
      exact h ▸ h0mem
    exact ((isOpen_interior.measure_pos volume ⟨0, h0neg⟩).trans_le
      (measure_mono interior_subset)).ne'
  have hV_pos : 0 < volume.real (K : Set E) :=
    ENNReal.toReal_pos hK_pos hP₀_poly.isCompact.measure_lt_top.ne
  have hV_eq : volume.real (L : Set E) = volume.real (K : Set E) := _root_.Convex.volumeReal_neg P₀
  have hderiv := hasDerivWithinAt_rpow_of_quadratic_upper_bound (by omega) K L hV_pos hV_eq hC_nn
    fun t ht ↦ by
      have h1 := hupper t ht
      rw [hsum_neg_eq] at h1
      change volume.real (P₀ + t • (-P₀)) ≤
        volume.real P₀ + t * (Module.finrank ℝ E * volume.real P₀) + C * t ^ 2
      exact h1.trans (by linarith [mul_le_mul_of_nonneg_left hcone ht.1])
  obtain ⟨v, r, hr, hEq⟩ :=
    (K.hasDerivWithinAt_volume_real_add_smul_rpow_iff_exists_eq_vadd_smul L
      (by omega) hK_pos hL_pos).mp hderiv
  exact isCentrallySymmetric_of_eq_vadd_smul_neg (by omega) hP₀_poly.isCompact ⟨0, h0int⟩ hr hEq

/-- **Polytope Minkowski uniqueness in `EuclideanSpace ℝ (Fin d)`**: a convex polytope
`P ⊆ ℝ^d` with nonempty interior whose facets all have the same `(d - 1)`-dimensional Euclidean
Hausdorff measure as their opposite supporting faces is centrally symmetric. -/
theorem isCentrallySymmetric_of_forall_isFacet_area_opposite_eq_euclideanSpace
    {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (harea : ∀ F : Set (EuclideanSpace ℝ (Fin d)), _root_.Convex.IsFacet P F →
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → u ∈ _root_.Convex.normalCone P F →
        (μHE[d - 1]).real (_root_.Convex.supportFaceSet P (-u)) = (μHE[d - 1]).real F) :
    PaperLib.Convex.IsCentrallySymmetric P := by
  refine isCentrallySymmetric_of_forall_isFacet_area_opposite_eq hP hPint fun F hF u hu hm ↦ ?_
  simpa only [finrank_euclideanSpace_fin] using harea F hF u hu hm

end MainTheorem

/-! ### Non-vacuity and sharpness examples -/

section Examples

example : PaperLib.Convex.IsCentrallySymmetric (Set.Icc (0 : ℝ) 2) := by
  refine isCentrallySymmetric_of_affineDim_le_one (convex_Icc 0 2) isCompact_Icc
    ⟨1, by norm_num⟩ ?_
  rw [_root_.Convex.affineDim_def]
  exact (Submodule.finrank_le _).trans (by simp)

example : ¬ PaperLib.Convex.IsCentrallySymmetric (TauCeti.fullSimplex 2) := by
  intro hsym
  refine not_isHomotheticSet_neg_stdEuclideanSimplex_two ?_
  rw [Affine.Simplex.stdEuclideanSimplex_closedSimplex]
  obtain ⟨c, hc⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp hsym
  refine ⟨-(2 • c), 1, one_pos, ?_⟩
  ext x
  simp only [Set.mem_neg, Set.mem_vadd_set, one_smul, vadd_eq_add]
  constructor
  · intro hx
    refine ⟨2 • c - (-x), hc (-x) hx, ?_⟩
    abel
  · rintro ⟨y, hy, hxy⟩
    have h1 : -x = 2 • c - y := by rw [← hxy]; abel
    exact h1 ▸ hc y hy

end Examples

end PaperLib.Convex
