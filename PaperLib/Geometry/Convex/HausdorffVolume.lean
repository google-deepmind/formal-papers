module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.MixedVolume.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.Convex.Polytope.MakaiVolume
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hausdorff Continuity of Convex-Body Volume and Planar Hull Areas

This module extends `PaperLib.Geometry.Convex.MixedVolume.Basic` and
`PaperLib.Geometry.Convex.Polytope.MakaiVolume` with Hausdorff continuity of real Lebesgue
volume on `ConvexBody E` for arbitrary finite-dimensional real inner product spaces `E`, together
with coordinate-explicit planar area formulas and strict positivity criteria in
`EuclideanSpace ℝ (Fin 2)`:

- Monotonicity and nonnegativity of `volume.real` on `ConvexBody E` (`ConvexBody.volumeReal_nonneg`,
  `ConvexBody.volumeReal_mono`).
- Bridge `ConvexBody.volumeReal_continuous_euclideanSpace` to
  `Convex.continuous_volumeReal_convexBody` on `EuclideanSpace ℝ (Fin n)`, and generalization
  `ConvexBody.volumeReal_continuous` to any finite-dimensional real inner product space `E` via
  Hausdorff-isometric and Haar-measure-preserving orthonormal coordinate transport.
- Measure-preserving coordinate equivalence `EuclideanSpace.finTwoMeasurableEquiv` between
  `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`, the vertical-slice Fubini formula for planar regions
  over `[0, 1]` (`EuclideanSpace.volumeReal_region_Icc`), the planar triangle area formula
  (`EuclideanSpace.volumeReal_convexHull_triple`, specialized from
  `Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap` at `d = 2`), and strict
  positivity of `volume.real (convexHull ℝ (graph f ∪ graph g))` for any two distinct continuous
  curves `f ≠ g` on `[0, 1]` (`EuclideanSpace.volumeReal_convexHull_graph_union_pos`).

## Main declarations

- `ConvexBody.volumeReal_nonneg`, `ConvexBody.volumeReal_mono`: basic properties of real Lebesgue
  volume on `ConvexBody E`.
- `ConvexBody.volumeReal_continuous_euclideanSpace`, `ConvexBody.volumeReal_continuous`: Hausdorff
  continuity of `K ↦ volume.real (K : Set E)` on `EuclideanSpace ℝ (Fin n)` and on any
  finite-dimensional real inner product space `E`.
- `EuclideanSpace.finTwoMeasurableEquiv`, `EuclideanSpace.measurePreserving_finTwoMeasurableEquiv`:
  volume-preserving measurable equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`.
- `EuclideanSpace.volumeReal_region_Icc`: Fubini integral formula for the planar area of a
  measurable region between two curves over `[0, 1]`.
- `EuclideanSpace.volumeReal_convexHull_triple`,
  `EuclideanSpace.volumeReal_convexHull_triple_pos`: planar triangle area formula and
  non-collinearity positivity criterion in `EuclideanSpace ℝ (Fin 2)`.
- `EuclideanSpace.volumeReal_convexHull_graph_union_pos`: strict positivity of the convex-hull
  area of the union of the graphs of two distinct continuous functions on `[0, 1]`.

## References

* Guillaume Staerman, Pavlo Mozharovskyi, Stephan Clémençon, *The Area of the Convex Hull of
  Sampled Curves: a Robust Functional Statistical Depth Measure*, arXiv:1910.04085 (2019)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody

section VolumeContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real Lebesgue volume of a convex body `K : ConvexBody E` is nonnegative. -/
theorem volumeReal_nonneg (K : ConvexBody E) : 0 ≤ volume.real (K : Set E) :=
  measureReal_nonneg

/-- Real Lebesgue volume on `ConvexBody E` is monotone with respect to inclusion. -/
theorem volumeReal_mono {K L : ConvexBody E} (hKL : K ≤ L) :
    volume.real (K : Set E) ≤ volume.real (L : Set E) :=
  measureReal_mono hKL L.isCompact.measure_ne_top

/-- Bridge to `Convex.continuous_volumeReal_convexBody`: real Lebesgue volume on
`ConvexBody (EuclideanSpace ℝ (Fin n))` is continuous with respect to the Hausdorff metric. -/
theorem volumeReal_continuous_euclideanSpace {n : ℕ} :
    Continuous (fun K : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) :=
  Convex.continuous_volumeReal_convexBody

private noncomputable def mapLinearIsometryEquiv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (K : ConvexBody V) : ConvexBody W where
  carrier := e '' (K : Set V)
  convex' := K.convex.linear_image e.toLinearMap
  isCompact' := K.isCompact.image e.continuous
  nonempty' := K.nonempty.image e

private lemma hausdorffEDist_image_isometry {V W : Type*} [PseudoEMetricSpace V]
    [PseudoEMetricSpace W] {f : V → W} (hf : Isometry f) (s t : Set V) :
    Metric.hausdorffEDist (f '' s) (f '' t) = Metric.hausdorffEDist s t := by
  have hsup : ∀ a b : Set V,
      (⨆ x ∈ f '' a, Metric.infEDist x (f '' b)) = ⨆ u ∈ a, Metric.infEDist u b := fun a b ↦ by
    refine le_antisymm
      (iSup₂_le fun x ⟨u, hu, hxu⟩ ↦ ?_)
      (iSup₂_le fun u hu ↦ ?_)
    · rw [← hxu, Metric.infEDist_image hf]
      exact le_iSup₂ (f := fun v _ ↦ Metric.infEDist v b) u hu
    · rw [← Metric.infEDist_image hf]
      exact le_iSup₂ (f := fun x _ ↦ Metric.infEDist x (f '' b)) (f u) ⟨u, hu, rfl⟩
  simp only [Metric.hausdorffEDist_def, hsup]

private lemma isometry_mapLinearIsometryEquiv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) : Isometry (mapLinearIsometryEquiv e) := by
  intro K L
  rw [edist_dist, edist_dist]
  change ENNReal.ofReal (Metric.hausdorffDist (e '' (K : Set V)) (e '' (L : Set V))) =
    ENNReal.ofReal (Metric.hausdorffDist (K : Set V) (L : Set V))
  simp only [Metric.hausdorffDist, hausdorffEDist_image_isometry e.isometry]

/-- **Hausdorff Continuity of Convex-Body Volume**: on any finite-dimensional real inner product
space `E`, real Lebesgue volume `K ↦ volume.real (K : Set E)` is continuous with respect to the
Hausdorff metric on `ConvexBody E`. -/
theorem volumeReal_continuous :
    Continuous (fun K : ConvexBody E ↦ volume.real (K : Set E)) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  have hvol : ∀ K : ConvexBody E,
      volume.real (mapLinearIsometryEquiv e K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) =
        volume.real (K : Set E) := fun K ↦ by
    have himg : (mapLinearIsometryEquiv e K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) =
        e.symm ⁻¹' (K : Set E) := by
      ext y
      change y ∈ e '' (K : Set E) ↔ e.symm y ∈ (K : Set E)
      simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [Measure.real, himg, e.symm.measurePreserving.measure_preimage
      K.isCompact.isClosed.measurableSet.nullMeasurableSet, ← Measure.real]
  have hfun : (fun K : ConvexBody E ↦ volume.real (K : Set E)) =
      (fun L : ConvexBody (EuclideanSpace ℝ (Fin (finrank ℝ E))) ↦
        volume.real (L : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))) ∘
        mapLinearIsometryEquiv e := by
    ext K
    exact (hvol K).symm
  rw [hfun]
  exact volumeReal_continuous_euclideanSpace.comp (isometry_mapLinearIsometryEquiv e).continuous

end VolumeContinuity

end ConvexBody

namespace EuclideanSpace

open ContinuousMap

/-- Canonical measurable equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`. -/
noncomputable def finTwoMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))

@[simp]
theorem finTwoMeasurableEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    finTwoMeasurableEquiv p = (p 0, p 1) :=
  rfl

@[simp]
theorem finTwoMeasurableEquiv_symm_apply (q : ℝ × ℝ) :
    (finTwoMeasurableEquiv.symm q) 0 = q.1 ∧ (finTwoMeasurableEquiv.symm q) 1 = q.2 := by
  constructor <;> rfl

/-- The canonical coordinate equivalence `EuclideanSpace.finTwoMeasurableEquiv` preserves Lebesgue
volume. -/
theorem measurePreserving_finTwoMeasurableEquiv :
    MeasurePreserving finTwoMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- **Vertical-Slice Fubini Formula**: for measurable functions `lo, hi : ℝ → ℝ` integrable on
`[0, 1]` with `lo t ≤ hi t` for all `t ∈ [0, 1]`, the planar region
`{p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 0 1 ∧ lo (p 0) ≤ p 1 ∧ p 1 ≤ hi (p 0)}` has real
Lebesgue measure `∫ t in Icc (0 : ℝ) 1, (hi t - lo t)`. -/
theorem volumeReal_region_Icc {lo hi : ℝ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, lo t ≤ hi t)
    (hlo_int : IntegrableOn lo (Icc 0 1)) (hhi_int : IntegrableOn hi (Icc 0 1)) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Icc (0 : ℝ) 1 ∧ lo (p 0) ≤ p 1 ∧ p 1 ≤ hi (p 0)} =
      ∫ t in Icc (0 : ℝ) 1, (hi t - lo t) := by
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
  have hS_meas : MeasurableSet S :=
    (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le (hlo.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hhi.comp measurable_fst)))
  have hpre : {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (0 : ℝ) 1 ∧ lo (p 0) ≤ p 1 ∧ p 1 ≤ hi (p 0)} =
      finTwoMeasurableEquiv ⁻¹' S := by
    ext p
    rfl
  rw [Measure.real, hpre, measurePreserving_finTwoMeasurableEquiv.measure_preimage
    hS_meas.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  have hslice : (fun t : ℝ ↦ (volume : Measure ℝ) (Prod.mk t ⁻¹' S)) =
      (Icc (0 : ℝ) 1).indicator (fun t ↦ ENNReal.ofReal (hi t - lo t)) := by
    ext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hset : Prod.mk t ⁻¹' S = Icc (lo t) (hi t) := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨ht, h1, h2⟩⟩
      rw [Set.indicator_of_mem ht, hset, Real.volume_Icc]
    · have hset : Prod.mk t ⁻¹' S = ∅ := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hmem
        exact absurd hmem ht
      rw [Set.indicator_of_notMem ht, hset, measure_empty]
  have hnonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ hi t - lo t :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ sub_nonneg.mpr (hle t ht)
  have hint_nonneg : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (hi t - lo t) :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦ sub_nonneg.mpr (hle t ht)
  rw [hslice, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ hi t - lo t) (hhi_int.sub hlo_int)
      hnonneg,
    ENNReal.toReal_ofReal hint_nonneg]

/-- **Planar Triangle Area Formula**: for any three points `p₀, p₁, p₂ : EuclideanSpace ℝ (Fin 2)`,
the real 2D Lebesgue measure of `convexHull ℝ {p₀, p₁, p₂}` equals
`|(p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)| / 2` (specialized from
`Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap` at `d = 2`). -/
theorem volumeReal_convexHull_triple (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) =
      |(p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)| / 2 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]
  have hrange : ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) = Set.range p := by
    ext z
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [p]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : LinearMap.det (Convex.vertexDiffLinearMap p) =
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) := by
    rw [← LinearMap.det_toMatrix b (Convex.vertexDiffLinearMap p), Matrix.det_fin_two]
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, Convex.vertexDiffLinearMap_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, PiLp.sub_apply, p]
    norm_num
    ring
  rw [hrange, Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap p, hdet]
  norm_num
  ring

/-- Three points `p₀, p₁, p₂ : EuclideanSpace ℝ (Fin 2)` with nonzero cross-product determinant
span a convex hull of strictly positive planar area. -/
theorem volumeReal_convexHull_triple_pos (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hne : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) ≠ 0) :
    0 < volume.real (convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [volumeReal_convexHull_triple]
  exact div_pos (abs_pos.mpr hne) zero_lt_two

/-- **Distinct Continuous Curves Have Positive Hull Area**: if `f, g : C(Set.Icc (0 : ℝ) 1, ℝ)`
are distinct continuous curves (`f ≠ g`), then the convex hull of the union of their graphs in
`EuclideanSpace ℝ (Fin 2)` has strictly positive planar Lebesgue measure. -/
theorem volumeReal_convexHull_graph_union_pos (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) (hfg : f ≠ g) :
    0 < volume.real (convexHull ℝ
      ({p : EuclideanSpace ℝ (Fin 2) | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = f t} ∪
       {p : EuclideanSpace ℝ (Fin 2) | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = g t})) := by
  let G : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = f t} ∪
    {p | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = g t}
  have hG_cpt : IsCompact (convexHull ℝ G) := by
    let φf : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ finTwoMeasurableEquiv.symm ((t : ℝ), f t)
    let φg : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ finTwoMeasurableEquiv.symm ((t : ℝ), g t)
    have hG_eq : G = Set.range φf ∪ Set.range φg := by
      ext p
      simp only [G, φf, φg, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨t, h0, h1⟩ | ⟨t, h0, h1⟩)
        · left; exact ⟨t, by ext i; fin_cases i <;> simp [h0, h1]⟩
        · right; exact ⟨t, by ext i; fin_cases i <;> simp [h0, h1]⟩
      · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
        · left; exact ⟨t, by simp⟩
        · right; exact ⟨t, by simp⟩
    have hcont_f : Continuous φf :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_subtypeVal; exact f.continuous])
    have hcont_g : Continuous φg :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_subtypeVal; exact g.continuous])
    rw [hG_eq]
    exact ((isCompact_range hcont_f).union (isCompact_range hcont_g)).convexHull
  have hex : ∃ t : Set.Icc (0 : ℝ) 1, f t ≠ g t := by
    by_contra hall
    push Not at hall
    exact hfg (DFunLike.ext f g hall)
  obtain ⟨t₀, ht₀⟩ := hex
  have hsub_pos : ∀ p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
      p₀ ∈ G → p₁ ∈ G → p₂ ∈ G →
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) ≠ 0 →
      0 < volume.real (convexHull ℝ G) := by
    intro p₀ p₁ p₂ hp₀ hp₁ hp₂ hdet
    have htri : convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ convexHull ℝ G :=
      convexHull_mono (by rintro z (rfl | rfl | rfl) <;> assumption)
    exact (volumeReal_convexHull_triple_pos p₀ p₁ p₂ hdet).trans_le
      (measureReal_mono htri hG_cpt.measure_ne_top)
  let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  by_cases h0 : (t₀ : ℝ) = 0
  · refine hsub_pos
      (finTwoMeasurableEquiv.symm (1, f tOne))
      (finTwoMeasurableEquiv.symm (0, f t₀))
      (finTwoMeasurableEquiv.symm (0, g t₀))
      (Or.inl ⟨tOne, by simp [tOne]⟩)
      (Or.inl ⟨t₀, by simp [h0]⟩)
      (Or.inr ⟨t₀, by simp [h0]⟩) ?_
    simp only [finTwoMeasurableEquiv_symm_apply]
    intro hzero
    exact ht₀ (sub_eq_zero.mp (by linear_combination -hzero)).symm
  · refine hsub_pos
      (finTwoMeasurableEquiv.symm (0, f tZero))
      (finTwoMeasurableEquiv.symm ((t₀ : ℝ), f t₀))
      (finTwoMeasurableEquiv.symm ((t₀ : ℝ), g t₀))
      (Or.inl ⟨tZero, by simp [tZero]⟩)
      (Or.inl ⟨t₀, by simp⟩)
      (Or.inr ⟨t₀, by simp⟩) ?_
    simp only [finTwoMeasurableEquiv_symm_apply, sub_zero]
    intro hzero
    have hmul : (t₀ : ℝ) * (g t₀ - f t₀) = 0 := by linear_combination hzero
    rcases mul_eq_zero.mp hmul with ht0' | hfg'
    · exact h0 ht0'
    · exact ht₀ (sub_eq_zero.mp hfg').symm

end EuclideanSpace

end
