module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

import PaperLib.Analysis.BoundedVariation.SteinerProjection.Coarea
import PaperLib.Analysis.BoundedVariation.SteinerProjection.VolpertSlicing
import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Planar Convex Hull Perimeter Inequality and Connected Domain Diameter Bounds

This module establishes one-dimensional perimeter lower bounds, diameter-to-perimeter bounds for
open preconnected planar domains of finite area and finite perimeter, and the planar perimeter
contraction inequality for the convex hull:

1. **One-dimensional perimeter and reduced-boundary lower bounds**: any nonempty open set `U` of
   finite Lebesgue measure in a one-dimensional real inner product space (in particular
   `EuclideanSpace ℝ (Fin 1)` or `ℝ`) satisfies `(2 : ℝ≥0∞) ≤ TauCeti.perimeter volume ⊤ U`, and
   when the perimeter is finite, `(2 : ℝ≥0∞) ≤ Measure.count (TauCeti.reducedBoundary volume ⊤ U)`.
2. **Planar diameter and boundedness bounds**: for any open preconnected set
   `Ω : Set (EuclideanSpace ℝ (Fin 2))` with `volume Ω < ∞` and
   `TauCeti.perimeter volume ⊤ Ω < ∞`, every pair `x, y ∈ Ω` satisfies
   `2 * ‖x - y‖ ≤ (TauCeti.perimeter volume ⊤ Ω).toReal`, whence `Bornology.IsBounded Ω` and
   `2 * Metric.diam Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal`.
3. **Planar convex-hull perimeter contraction**: for any open preconnected set
   `Ω : Set (EuclideanSpace ℝ (Fin 2))` with `volume Ω < ∞`,
   `TauCeti.perimeter volume ⊤ (interior (convexHull ℝ Ω)) ≤ TauCeti.perimeter volume ⊤ Ω`.

## Main declarations

- `MeasureTheory.two_le_perimeter_of_finrank_eq_one`,
  `MeasureTheory.two_le_count_reducedBoundary_of_finrank_eq_one`,
  `MeasureTheory.two_le_perimeter_of_isOpen_of_volume_lt_top`,
  `MeasureTheory.two_le_count_reducedBoundary_of_isOpen_of_volume_lt_top`,
  `MeasureTheory.two_le_count_reducedBoundary_real`: one-dimensional perimeter and
  reduced-boundary counting lower bounds.
- `MeasureTheory.two_mul_norm_sub_le_perimeter_of_isPreconnected_finTwo`,
  `MeasureTheory.isBounded_of_isOpen_isPreconnected_volume_lt_top_perimeter_lt_top`,
  `MeasureTheory.two_mul_diam_le_perimeter_of_isPreconnected_finTwo`: diameter and boundedness
  estimates for planar open preconnected sets of finite area and finite perimeter.
- `MeasureTheory.perimeter_interior_convexHull_le`: convexification reduces perimeter in the
  plane for open preconnected sets of finite area.

## References

* Michiel van den Berg, Andrea Malchiodi, *On some variational problems involving capacity,
  torsional rigidity, perimeter and measure*, arXiv:2109.04915 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Set Filter Metric Module MeasureTheory Measure TopologicalSpace TauCeti
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-! ### Part 1: One-Dimensional Perimeter and Reduced-Boundary Lower Bounds -/

section OneDimensional

private noncomputable def realEquivOfFinrankEqOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = 1) :
    ℝ ≃ₗᵢ[ℝ] E :=
  ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by rw [finrank_self, hE]))).repr.trans
    (stdOrthonormalBasis ℝ E).repr.symm

/-- Any null-measurable set of positive finite Lebesgue measure in a `1`-dimensional real inner
product space has perimeter at least `2`. -/
theorem two_le_perimeter_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : finrank ℝ E = 1) {s : Set E} (hs : NullMeasurableSet s volume) (h0 : volume s ≠ 0)
    (hfin : volume s ≠ ∞) :
    (2 : ℝ≥0∞) ≤ TauCeti.perimeter volume ⊤ s := by
  let e : ℝ ≃ₗᵢ[ℝ] E := realEquivOfFinrankEqOne hE
  have he : MeasurePreserving e volume volume := e.measurePreserving
  have hs_pre : NullMeasurableSet (e ⁻¹' s) volume :=
    hs.preimage he.quasiMeasurePreserving
  have hvol_eq : volume (e ⁻¹' s) = volume s := he.measure_preimage hs
  have h2 := TauCeti.Real.two_le_perimeter hs_pre (hvol_eq ▸ h0) (hvol_eq ▸ hfin)
  have hper := e.perimeter_comap he e.symm.continuous.measurable (Ω := (⊤ : Opens E)) (s := s)
  have hcomap : Opens.comap (ContinuousMap.ofClass e) ⊤ = ⊤ := rfl
  rw [hcomap] at hper
  exact h2.trans_eq hper

/-- Any null-measurable set of positive finite Lebesgue measure and finite perimeter in a
`1`-dimensional real inner product space has at least two reduced-boundary points. -/
theorem two_le_count_reducedBoundary_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : finrank ℝ E = 1) {s : Set E} (hs : NullMeasurableSet s volume) (h0 : volume s ≠ 0)
    (hfin : volume s ≠ ∞) (hper : TauCeti.perimeter volume ⊤ s ≠ ∞) :
    (2 : ℝ≥0∞) ≤ Measure.count (reducedBoundary volume ⊤ s) := by
  have hs_res : NullMeasurableSet s (volume.restrict ((⊤ : Opens E) : Set E)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hs
  have hlfp : HasLocallyFinitePerimeterOn volume ⊤ s :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top hs_res hper
  have hpeq : TauCeti.perimeter volume ⊤ s = Measure.count (reducedBoundary volume ⊤ s) := by
    rw [hlfp.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary,
      show finrank ℝ E - 1 = 0 by omega, Measure.euclideanHausdorffMeasure_zero,
      TauCeti.hausdorffMeasure_zero_eq_count]
  exact (two_le_perimeter_of_finrank_eq_one hE hs h0 hfin).trans_eq hpeq

/-- Every nonempty open subset `U ⊆ EuclideanSpace ℝ (Fin 1)` of finite Lebesgue measure has
perimeter at least `2`. -/
theorem two_le_perimeter_of_isOpen_of_volume_lt_top
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUvol : volume U ≠ ∞) :
    (2 : ℝ≥0∞) ≤ TauCeti.perimeter volume ⊤ U :=
  two_le_perimeter_of_finrank_eq_one finrank_euclideanSpace_fin
    hU.measurableSet.nullMeasurableSet (hU.measure_ne_zero volume hUne) hUvol

/-- Every nonempty open subset `U ⊆ EuclideanSpace ℝ (Fin 1)` of finite Lebesgue measure and
finite perimeter has at least two reduced-boundary points. -/
theorem two_le_count_reducedBoundary_of_isOpen_of_volume_lt_top
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUvol : volume U ≠ ∞) (hUper : TauCeti.perimeter volume ⊤ U ≠ ∞) :
    (2 : ℝ≥0∞) ≤ Measure.count (reducedBoundary volume ⊤ U) :=
  two_le_count_reducedBoundary_of_finrank_eq_one finrank_euclideanSpace_fin
    hU.measurableSet.nullMeasurableSet (hU.measure_ne_zero volume hUne) hUvol hUper

/-- Every null-measurable subset `s ⊆ ℝ` of positive finite Lebesgue measure and finite perimeter
has at least two reduced-boundary points. -/
theorem two_le_count_reducedBoundary_real {s : Set ℝ} (hs : NullMeasurableSet s volume)
    (h0 : volume s ≠ 0) (hfin : volume s ≠ ∞) (hper : TauCeti.perimeter volume ⊤ s ≠ ∞) :
    (2 : ℝ≥0∞) ≤ Measure.count (reducedBoundary volume ⊤ s) :=
  two_le_count_reducedBoundary_of_finrank_eq_one (finrank_self (R := ℝ)) hs h0 hfin hper

end OneDimensional

/-! ### Part 2: Planar Diameter and Boundedness Bounds -/

section PlanarDiameter

private lemma orthogonalProjectionOnto_add_inner_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : E} (he : ‖e‖ = 1) (z : E) :
    ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z : E) + ⟪e, z⟫ • e = z := by
  have h := Submodule.starProjection_orthogonal_val (K := (ℝ ∙ e)) z
  rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) he z] at h
  change (ℝ ∙ e)ᗮ.starProjection z + ⟪e, z⟫ • e = z
  rw [h]; abel

private lemma orthogonalProjectionOnto_add_smul_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : E} (x' : (ℝ ∙ e)ᗮ) (t : ℝ) :
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ((x' : E) + t • e) = x' := by
  simp

private lemma isOpen_orthogonalProjectionOnto_image {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : E} (he : ‖e‖ = 1) {Ω : Set E} (hΩo : IsOpen Ω) :
    IsOpen ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' Ω) := by
  rw [Metric.isOpen_iff]
  rintro x' ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩo z hz
  refine ⟨r, hr, fun y' hy' ↦ ?_⟩
  let y : E := (y' : E) + ⟪e, z⟫ • e
  have hdecomp := orthogonalProjectionOnto_add_inner_smul he z
  have hy_mem : y ∈ Ω := by
    refine hrΩ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy' ⊢
    have hsub : y - z = ((y' - (ℝ ∙ e)ᗮ.orthogonalProjectionOnto z : (ℝ ∙ e)ᗮ) : E) := by
      dsimp only [y]
      conv_lhs => rhs; rw [← hdecomp]
      simp only [Submodule.coe_sub]
      abel
    simpa [hsub] using hy'
  exact ⟨y, hy_mem, orthogonalProjectionOnto_add_smul_eq_self y' ⟪e, z⟫⟩

private lemma exists_unit_orth_finTwo {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 ∧ ⟪e, v⟫ = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
  have hnorm_v : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv
    rw [PiLp.norm_sq_eq_of_L2] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  have he_norm : ‖e‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg e])
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [e, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_sq]
    linarith
  have he_inner : ⟪e, v⟫ = 0 := by
    rw [PiLp.inner_apply]
    simp only [e, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  exact ⟨e, he_norm, he_inner⟩

private lemma two_mul_volume_proj_le_perimeter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩv : volume Ω < ∞) (hΩp : TauCeti.perimeter volume ⊤ Ω < ∞) :
    2 * volume ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' Ω) ≤ TauCeti.perimeter volume ⊤ Ω := by
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  have hπ_open : IsOpen (π '' Ω) := isOpen_orthogonalProjectionOnto_image he hΩo
  have hΩ_res : NullMeasurableSet Ω (volume.restrict ((⊤ : Opens E) : Set E)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hΩo.measurableSet.nullMeasurableSet
  have hlfp : HasLocallyFinitePerimeterOn volume ⊤ Ω :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top hΩ_res hΩp.ne
  have hae_slice := ae_volpert_slicing_reducedBoundary_of_volume_lt_top he
    hΩo.measurableSet.nullMeasurableSet hΩv hΩp
  have hfib : (∫⁻ x' in π '' Ω, (2 : ℝ≥0∞)) ≤
      ∫⁻ x' : (ℝ ∙ e)ᗮ, Measure.count {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ Ω} := by
    calc (∫⁻ x' in π '' Ω, (2 : ℝ≥0∞))
        ≤ ∫⁻ x' in π '' Ω,
            Measure.count {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ Ω} := by
          refine setLIntegral_mono_ae' hπ_open.measurableSet ?_
          filter_upwards [hae_slice] with x' hx' hx'_mem
          obtain ⟨z, hz, rfl⟩ := hx'_mem
          let sx : Set ℝ := {t : ℝ | ((π z : E) + t • e) ∈ Ω}
          have hsx_open : IsOpen sx :=
            hΩo.preimage (continuous_const.add (continuous_id.smul continuous_const))
          have hsx_ne : sx.Nonempty := by
            refine ⟨⟪e, z⟫, ?_⟩
            change ((π z : E) + ⟪e, z⟫ • e) ∈ Ω
            rwa [orthogonalProjectionOnto_add_inner_smul he z]
          have h2 := two_le_count_reducedBoundary_real hsx_open.measurableSet.nullMeasurableSet
            (hsx_open.measure_ne_zero volume hsx_ne) hx'.2.1.ne hx'.2.2.1.ne
          rwa [hx'.2.2.2.2.1] at h2
      _ ≤ ∫⁻ x' : (ℝ ∙ e)ᗮ,
            Measure.count {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ Ω} :=
          setLIntegral_le_lintegral _ _
  have hco := lintegral_abs_inner_outerNormal_reducedBoundary_eq_count he Ω
  have hup : (∫⁻ x in reducedBoundary volume ⊤ Ω,
        ENNReal.ofReal |⟪e, outerNormal volume ⊤ Ω x⟫| ∂μHE[finrank ℝ E - 1]) ≤
      TauCeti.perimeter volume ⊤ Ω := by
    rw [hlfp.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
    calc (∫⁻ x in reducedBoundary volume ⊤ Ω,
          ENNReal.ofReal |⟪e, outerNormal volume ⊤ Ω x⟫| ∂μHE[finrank ℝ E - 1])
        ≤ ∫⁻ _ in reducedBoundary volume ⊤ Ω, (1 : ℝ≥0∞) ∂μHE[finrank ℝ E - 1] := by
          refine setLIntegral_mono_ae' measurableSet_reducedBoundary_measurability
            (Eventually.of_forall fun x hx ↦ ?_)
          rw [ENNReal.ofReal_le_one]
          exact (abs_real_inner_le_norm e (outerNormal volume ⊤ Ω x)).trans_eq
            (by rw [he, norm_outerNormal hx, mul_one])
      _ = μHE[finrank ℝ E - 1] (reducedBoundary volume ⊤ Ω) := by
          rw [setLIntegral_const, one_mul]
  rw [setLIntegral_const] at hfib
  exact hfib.trans (hco.symm.trans_le hup)

private lemma ofReal_norm_sub_le_volume_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) (hE2 : finrank ℝ E = 2) {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : ⟪e, x - y⟫ = 0) :
    ENNReal.ofReal ‖x - y‖ ≤ volume ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' Ω) := by
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  have he0 : e ≠ 0 := fun h0 ↦ by simp [h0] at he
  have hdim1 : finrank ℝ (ℝ ∙ e)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he0, hE2] at hsum
    omega
  let ι : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ := realEquivOfFinrankEqOne hdim1
  have hι : MeasurePreserving ι volume volume := ι.measurePreserving
  let S : Set ℝ := ι ⁻¹' (π '' Ω)
  have hS_pre : IsPreconnected S := by
    have himg : S = ι.symm '' (π '' Ω) := by
      ext t; simp [S, ι.symm_apply_eq]
    rw [himg]
    exact (hΩc.image π π.continuous.continuousOn).image ι.symm ι.symm.continuous.continuousOn
  let a : ℝ := ι.symm (π x)
  let b : ℝ := ι.symm (π y)
  have haS : a ∈ S := by simp [S, a, mem_image_of_mem _ hx]
  have hbS : b ∈ S := by simp [S, b, mem_image_of_mem _ hy]
  have huIcc : uIcc a b ⊆ S := hS_pre.ordConnected.uIcc_subset haS hbS
  have hvol_S : volume S = volume (π '' Ω) :=
    hι.measure_preimage
      (isOpen_orthogonalProjectionOnto_image he hΩo).measurableSet.nullMeasurableSet
  have hsub_orth : x - y ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hxy
  have hnorm_ab : |b - a| = ‖x - y‖ := by
    calc |b - a| = ‖b - a‖ := (Real.norm_eq_abs _).symm
      _ = ‖ι (b - a)‖ := (ι.norm_map _).symm
      _ = ‖π y - π x‖ := by simp [a, b]
      _ = ‖π (y - x)‖ := by rw [map_sub]
      _ = ‖π (x - y)‖ := by rw [← neg_sub x y, map_neg, norm_neg]
      _ = ‖x - y‖ := by
          have hmem : π (x - y) = ⟨x - y, hsub_orth⟩ :=
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hsub_orth⟩
          rw [hmem]
          rfl
  calc ENNReal.ofReal ‖x - y‖
      = ENNReal.ofReal |b - a| := by rw [hnorm_ab]
    _ = volume (uIcc a b) := by
        rw [Set.uIcc, Real.volume_Icc, max_sub_min_eq_abs]
    _ ≤ volume S := measure_mono huIcc
    _ = volume (π '' Ω) := hvol_S

/-- **Diameter-type chord bound for planar open preconnected sets of finite area and perimeter.**
For every open preconnected set `Ω : Set (EuclideanSpace ℝ (Fin 2))` with `volume Ω < ∞` and
`TauCeti.perimeter volume ⊤ Ω < ∞`, any two points `x, y ∈ Ω` satisfy
`2 * ‖x - y‖ ≤ (TauCeti.perimeter volume ⊤ Ω).toReal`. -/
theorem two_mul_norm_sub_le_perimeter_of_isPreconnected_finTwo
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩv : volume Ω < ∞) (hΩp : TauCeti.perimeter volume ⊤ Ω < ∞) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, 2 * ‖x - y‖ ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let v : EuclideanSpace ℝ (Fin 2) := ‖x - y‖⁻¹ • (x - y)
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
    obtain ⟨e, he, hev⟩ := exists_unit_orth_finTwo hv
    have hex_orth : ⟪e, x - y⟫ = 0 := by
      rw [show x - y = ‖x - y‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hpos.ne'],
        real_inner_smul_right, hev, mul_zero]
    have h1 := ofReal_norm_sub_le_volume_proj he finrank_euclideanSpace_fin hΩo hΩc hx hy hex_orth
    have h2 := two_mul_volume_proj_le_perimeter he hΩo hΩv hΩp
    have hle : ENNReal.ofReal (2 * ‖x - y‖) ≤ TauCeti.perimeter volume ⊤ Ω := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact (by gcongr : 2 * ENNReal.ofReal ‖x - y‖ ≤
        2 * volume ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' Ω)).trans h2
    have hreal := ENNReal.toReal_mono hΩp.ne hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- Every open preconnected set `Ω : Set (EuclideanSpace ℝ (Fin 2))` of finite Lebesgue measure
and finite perimeter is bounded. -/
theorem isBounded_of_isOpen_isPreconnected_volume_lt_top_perimeter_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩv : volume Ω < ∞) (hΩp : TauCeti.perimeter volume ⊤ Ω < ∞) :
    Bornology.IsBounded Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Bornology.isBounded_empty
  · rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨(TauCeti.perimeter volume ⊤ Ω).toReal / 2, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h := two_mul_norm_sub_le_perimeter_of_isPreconnected_finTwo hΩo hΩc hΩv hΩp y hy x₀ hx₀
    linarith

/-- For every open preconnected set `Ω : Set (EuclideanSpace ℝ (Fin 2))` with `volume Ω < ∞` and
`TauCeti.perimeter volume ⊤ Ω < ∞`, `2 * Metric.diam Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal`. -/
theorem two_mul_diam_le_perimeter_of_isPreconnected_finTwo
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩv : volume Ω < ∞) (hΩp : TauCeti.perimeter volume ⊤ Ω < ∞) :
    2 * Metric.diam Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := by
  have hdiam : Metric.diam Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal / 2 := by
    refine Metric.diam_le_of_forall_dist_le (div_nonneg ENNReal.toReal_nonneg (by norm_num))
      fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have h := two_mul_norm_sub_le_perimeter_of_isPreconnected_finTwo hΩo hΩc hΩv hΩp x hx y hy
    linarith
  linarith

end PlanarDiameter

/-! ### Part 3: Planar Convex-Hull Perimeter Contraction -/

section ConvexHullPerimeter

private lemma proj_convexHull_eq_of_isPreconnected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1) (hE2 : finrank ℝ E = 2)
    {Ω : Set E} (hΩc : IsPreconnected Ω) :
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' convexHull ℝ Ω =
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' Ω := by
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  refine Subset.antisymm ?_ (image_mono (subset_convexHull ℝ Ω))
  have he0 : e ≠ 0 := fun h0 ↦ by simp [h0] at he
  have hdim1 : finrank ℝ (ℝ ∙ e)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he0, hE2] at hsum
    omega
  let ι : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ := realEquivOfFinrankEqOne hdim1
  have himg_pre : IsPreconnected (ι.symm '' (π '' Ω)) :=
    (hΩc.image π π.continuous.continuousOn).image ι.symm ι.symm.continuous.continuousOn
  have hconv_R : Convex ℝ (ι.symm '' (π '' Ω)) := himg_pre.ordConnected.convex
  have hconv_proj : Convex ℝ (π '' Ω) := by
    have heq : π '' Ω = ι '' (ι.symm '' (π '' Ω)) := by
      ext y; simp
    rw [heq]
    exact hconv_R.linear_image ι.toLinearMap
  have hsub : convexHull ℝ Ω ⊆ π ⁻¹' (π '' Ω) :=
    convexHull_min (fun z hz ↦ mem_image_of_mem π hz) (hconv_proj.linear_preimage π.toLinearMap)
  rintro x' ⟨z, hz, rfl⟩
  exact hsub hz

private lemma count_reducedBoundary_slice_le_two_of_isOpen_convex {C : Set ℝ}
    (hCo : IsOpen C) (hCc : Convex ℝ C) (hCb : Bornology.IsBounded C) :
    Measure.count (reducedBoundary volume ⊤ C) ≤ 2 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · have hrb : reducedBoundary volume (⊤ : Opens ℝ) ∅ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      have hf := reducedBoundary_subset_frontier hx
      simp at hf
    rw [hrb, measure_empty]
    exact bot_le
  · have hbddA : BddAbove C := hCb.bddAbove
    have hbddB : BddBelow C := hCb.bddBelow
    let a : ℝ := sInf C
    let b : ℝ := sSup C
    have hC_eq : C = Ioo a b := by
      ext t
      constructor
      · intro ht
        obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.mp hCo t ht
        have hmem_l : t - ε / 2 ∈ C := hεC (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith)
        have hmem_r : t + ε / 2 ∈ C := hεC (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith)
        exact ⟨(csInf_le hbddB hmem_l).trans_lt (by linarith),
          (by linarith : t < t + ε / 2).trans_le (le_csSup hbddA hmem_r)⟩
      · rintro ⟨hat, htb⟩
        have hl : ∃ t₁ ∈ C, t₁ < t := by
          by_contra! hno
          exact hat.not_ge (le_csInf ⟨t₀, ht₀⟩ hno)
        have hr : ∃ t₂ ∈ C, t < t₂ := by
          by_contra! hno
          exact htb.not_ge (csSup_le ⟨t₀, ht₀⟩ hno)
        obtain ⟨t₁, ht₁, ht₁t⟩ := hl
        obtain ⟨t₂, ht₂, htt₂⟩ := hr
        exact hCc.ordConnected.out ht₁ ht₂ ⟨ht₁t.le, htt₂.le⟩
    have hrb_sub : reducedBoundary volume ⊤ C ⊆ ({a} ∪ {b} : Set ℝ) := by
      intro t ht
      have hfront : t ∈ frontier (Ioo a b) := hC_eq ▸ reducedBoundary_subset_frontier ht
      have hcl : t ∈ Icc a b := closure_minimal Ioo_subset_Icc_self isClosed_Icc hfront.1
      have hni : t ∉ Ioo a b := fun hmem ↦ hfront.2 (interior_maximal Subset.rfl isOpen_Ioo hmem)
      rcases hcl with ⟨hat, htb⟩
      by_cases hta : t = a
      · exact Or.inl hta
      · have halt : a < t := lt_of_le_of_ne hat (Ne.symm hta)
        exact Or.inr (le_antisymm htb (not_lt.mp fun hlt ↦ hni ⟨halt, hlt⟩))
    calc Measure.count (reducedBoundary volume ⊤ C)
        ≤ Measure.count ({a} ∪ {b} : Set ℝ) := measure_mono hrb_sub
      _ ≤ Measure.count ({a} : Set ℝ) + Measure.count ({b} : Set ℝ) :=
          measure_union_le {a} {b}
      _ = 2 := by rw [Measure.count_singleton, Measure.count_singleton]; norm_num

private lemma measurePreserving_sphere_lie {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving L
      ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) 1))
      ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) 1)) := by
  refine ⟨L.continuous.measurable, ?_⟩
  ext A hA
  have himg : L '' (L ⁻¹' A ∩ sphere (0 : E) 1) = A ∩ sphere (0 : E) 1 := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyA, hyS⟩, rfl⟩
      exact ⟨hyA, by simpa [mem_sphere_zero_iff_norm, L.norm_map] using hyS⟩
    · rintro ⟨hxA, hxS⟩
      refine ⟨L.symm x, ⟨?_, ?_⟩, L.apply_symm_apply x⟩
      · simpa using hxA
      · simpa [mem_sphere_zero_iff_norm, L.symm.norm_map] using hxS
  rw [Measure.map_apply L.continuous.measurable hA,
    Measure.restrict_apply (hA.preimage L.continuous.measurable),
    Measure.restrict_apply hA, ← himg, L.isometry.euclideanHausdorffMeasure_image]

private lemma exists_lie_map_eq_finTwo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L v = w := by
  by_cases hvw : v = w
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hvw⟩
  · have hvw_ne : v - w ≠ 0 := sub_ne_zero.mpr hvw
    have hvw_pos : 0 < ‖v - w‖ := norm_pos_iff.mpr hvw_ne
    let u : E := ‖v - w‖⁻¹ • (v - w)
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hvw_pos.ne']
    let K : Submodule ℝ E := (ℝ ∙ u)ᗮ
    refine ⟨K.reflection, ?_⟩
    have h2inner : 2 * ⟪v - w, v⟫ = ‖v - w‖ ^ 2 := by
      have h := norm_sub_sq_real v w
      rw [hv, hw, real_inner_comm w v] at h
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hv]
      linarith
    have hproj : (ℝ ∙ u).starProjection v = (2⁻¹ : ℝ) • (v - w) := by
      rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) hu1 v]
      simp only [u, real_inner_smul_left, smul_smul]
      congr 1
      have hne : ‖v - w‖ ≠ 0 := hvw_pos.ne'
      field_simp [hne]
      linarith
    rw [Submodule.reflection_apply, Submodule.starProjection_orthogonal_val, hproj]
    module

private lemma setLIntegral_sphere_abs_inner_eq_const {ν : EuclideanSpace ℝ (Fin 2)}
    (hν : ‖ν‖ = 1) :
    (∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ENNReal.ofReal |⟪e, ν⟫| ∂μHE[1]) =
      ∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal |⟪e, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫| ∂μHE[1] := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  obtain ⟨L, hL⟩ := exists_lie_map_eq_finTwo hν he₀
  have hmp : MeasurePreserving L
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (sphere 0 1))
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (sphere 0 1)) := by
    have h := measurePreserving_sphere_lie L
    rwa [finrank_euclideanSpace_fin] at h
  have hcomp := hmp.lintegral_comp_emb L.toHomeomorph.measurableEmbedding
    (fun e ↦ ENNReal.ofReal |⟪e, e₀⟫|)
  rw [← hcomp]
  refine lintegral_congr_ae (Eventually.of_forall fun e ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← hL, L.inner_map_map]

private lemma cauchyCrofton_constant_pos_and_ne_top :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let c₀ : ℝ≥0∞ := ∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ENNReal.ofReal |⟪e, e₀⟫| ∂μHE[1]
    c₀ ≠ 0 ∧ c₀ ≠ ∞ := by
  intro e₀ c₀
  have htop : c₀ ≠ ∞ := by
    have hle : c₀ ≤ μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      calc c₀ ≤ ∫⁻ _ in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℝ≥0∞) ∂μHE[1] := by
            refine setLIntegral_mono_ae' isClosed_sphere.measurableSet
              (Eventually.of_forall fun e he ↦ ?_)
            rw [ENNReal.ofReal_le_one]
            rw [mem_sphere_zero_iff_norm] at he
            have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
            exact (abs_real_inner_le_norm e e₀).trans_eq (by rw [he, he₀, mul_one])
        _ = μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
            rw [setLIntegral_const, one_mul]
    have hfin : μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) < ∞ := by
      rw [euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
        (n := 1) finrank_euclideanSpace_fin]
      exact ENNReal.ofReal_lt_top
    exact (hle.trans_lt hfin).ne
  refine ⟨fun hc0 ↦ ?_, htop⟩
  have hmeas_f : Measurable fun e : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal |⟪e, e₀⟫| :=
    (continuous_abs.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const))).measurable.ennreal_ofReal
  have hae0 : ∀ᵐ e ∂((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (sphere 0 1)),
      ENNReal.ofReal |⟪e, e₀⟫| = 0 := (lintegral_eq_zero_iff hmeas_f).mp hc0
  have hnull_ne : μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {e | ⟪e, e₀⟫ ≠ 0}) = 0 := by
    have hset : {e : EuclideanSpace ℝ (Fin 2) | ENNReal.ofReal |⟪e, e₀⟫| ≠ 0} =
        {e | ⟪e, e₀⟫ ≠ 0} := by
      ext e
      simp [ENNReal.ofReal_eq_zero]
    rw [inter_comm, ← Measure.restrict_apply' isClosed_sphere.measurableSet, ← hset]
    exact ae_iff.mp hae0
  have hsub_eq : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {e | ⟪e, e₀⟫ = 0} ⊆
      ({EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} ∪
        {-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    intro e ⟨heS, he0⟩
    rw [mem_sphere_zero_iff_norm] at heS
    have h0 : e 0 = 0 := by
      simpa [e₀, PiLp.inner_apply, Fin.sum_univ_two] using he0
    have hsq : e 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) heS
      rw [PiLp.norm_sq_eq_of_L2] at h
      simpa [Fin.sum_univ_two, h0, Real.norm_eq_abs, sq_abs] using h
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · refine Or.inl (mem_singleton_iff.mpr ?_)
      ext i; fin_cases i <;> simp [h0, h1]
    · refine Or.inr (mem_singleton_iff.mpr ?_)
      ext i; fin_cases i <;> simp [h0, hm1]
  have hnull_eq : μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {e | ⟪e, e₀⟫ = 0}) = 0 := by
    let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let F : Set (EuclideanSpace ℝ (Fin 2)) := {p₁} ∪ {-p₁}
    have hF0 : μHE[0] F ≠ ⊤ := by
      rw [Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count]
      have hle2 : Measure.count F ≤ 2 := by
        calc Measure.count F
            ≤ Measure.count ({p₁} : Set (EuclideanSpace ℝ (Fin 2))) +
                Measure.count ({-p₁} : Set (EuclideanSpace ℝ (Fin 2))) := measure_union_le _ _
          _ = 2 := by rw [Measure.count_singleton, Measure.count_singleton]; norm_num
      exact (hle2.trans_lt (by norm_num)).ne
    have hF1 : μHE[1] F = 0 :=
      (Measure.euclideanHausdorffMeasure_zero_or_top (by norm_num : (0 : ℕ) < 1) F).resolve_right
        hF0
    exact measure_mono_null hsub_eq hF1
  have hS0 : μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
    have hcov : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {e | ⟪e, e₀⟫ = 0}) ∪
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {e | ⟪e, e₀⟫ ≠ 0}) := fun e he ↦ by
      by_cases h : ⟪e, e₀⟫ = 0
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
    exact nonpos_iff_eq_zero.mp
      ((measure_mono hcov).trans
        ((measure_union_le _ _).trans_eq (by rw [hnull_eq, hnull_ne, add_zero])))
  have hSpos : 0 < μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      (n := 1) finrank_euclideanSpace_fin]
    exact ENNReal.ofReal_pos.mpr (roundSphereVolume_pos 1)
  exact hSpos.ne' hS0

private lemma cauchyCrofton_formula_finTwo {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs_lfp : HasLocallyFinitePerimeterOn volume ⊤ s)
    (hs_per : TauCeti.perimeter volume ⊤ s < ∞) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let c₀ : ℝ≥0∞ := ∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ENNReal.ofReal |⟪e, e₀⟫| ∂μHE[1]
    (∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∫⁻ x in reducedBoundary volume ⊤ s,
          ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[1] ∂μHE[1]) =
      c₀ * TauCeti.perimeter volume ⊤ s := by
  intro e₀ c₀
  let μS : Measure (EuclideanSpace ℝ (Fin 2)) := μHE[1].restrict (sphere 0 1)
  let μR : Measure (EuclideanSpace ℝ (Fin 2)) := μHE[1].restrict (reducedBoundary volume ⊤ s)
  have hSfin : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply_univ,
      euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
        (n := 1) finrank_euclideanSpace_fin]
    exact ENNReal.ofReal_lt_top⟩
  have hRfin : IsFiniteMeasure μR := ⟨by
    rw [Measure.restrict_apply_univ,
      show (1 : ℕ) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 by simp,
      ← hs_lfp.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
    exact hs_per⟩
  let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |⟪p.1, outerNormalBorel volume ⊤ s p.2⟫|
  have hFm : Measurable F :=
    (continuous_abs.measurable.comp (continuous_inner.measurable.comp
      (measurable_fst.prodMk (measurable_outerNormalBorel.comp measurable_snd)))).ennreal_ofReal
  have hLHS : (∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∫⁻ x in reducedBoundary volume ⊤ s,
          ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[1] ∂μHE[1]) =
      ∫⁻ e, ∫⁻ x, F (e, x) ∂μR ∂μS := by
    refine lintegral_congr_ae (Eventually.of_forall fun e ↦ ?_)
    refine setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦ ?_
    simp [F, outerNormalBorel_of_mem hx]
  have hswap : (∫⁻ e, ∫⁻ x, F (e, x) ∂μR ∂μS) = ∫⁻ x, ∫⁻ e, F (e, x) ∂μS ∂μR :=
    lintegral_lintegral_swap hFm.aemeasurable
  have hRHS : (∫⁻ x, ∫⁻ e, F (e, x) ∂μS ∂μR) = c₀ * TauCeti.perimeter volume ⊤ s := by
    have hinner : (∫⁻ x, ∫⁻ e, F (e, x) ∂μS ∂μR) =
        ∫⁻ _ in reducedBoundary volume ⊤ s, c₀ ∂μHE[1] := by
      refine setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦ ?_
      have hx_eq : (∫⁻ e, F (e, x) ∂μS) =
          ∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[1] := by
        refine setLIntegral_congr_fun isClosed_sphere.measurableSet fun e _ ↦ ?_
        simp [F, outerNormalBorel_of_mem hx]
      rw [hx_eq, setLIntegral_sphere_abs_inner_eq_const (norm_outerNormal hx)]
    rw [hinner, setLIntegral_const,
      show (1 : ℕ) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 by simp,
      ← hs_lfp.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  exact hLHS.trans (hswap.trans hRHS)

/-- **Planar convex-hull perimeter contraction.** For every open preconnected set
`Ω : Set (EuclideanSpace ℝ (Fin 2))` of finite Lebesgue measure, taking the interior of its convex
hull does not increase the perimeter:
`TauCeti.perimeter volume ⊤ (interior (convexHull ℝ Ω)) ≤ TauCeti.perimeter volume ⊤ Ω`. -/
theorem perimeter_interior_convexHull_le {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hΩv : volume Ω < ∞) :
    TauCeti.perimeter volume ⊤ (interior (convexHull ℝ Ω)) ≤ TauCeti.perimeter volume ⊤ Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | _
  · simp
  by_cases hΩp : TauCeti.perimeter volume ⊤ Ω < ∞
  swap
  · rw [not_lt_top_iff.mp hΩp]
    exact le_top
  let C : Set (EuclideanSpace ℝ (Fin 2)) := interior (convexHull ℝ Ω)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    isBounded_of_isOpen_isPreconnected_volume_lt_top_perimeter_lt_top hΩo hΩc hΩv hΩp
  have hconv_open : IsOpen (convexHull ℝ Ω) := IsOpen.convexHull hΩo
  have hC_eq : C = convexHull ℝ Ω := hconv_open.interior_eq
  have hCo : IsOpen C := isOpen_interior
  have hCc : Convex ℝ C := hC_eq ▸ convex_convexHull ℝ Ω
  have hC_bdd : Bornology.IsBounded C := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall 0
    have hsub : convexHull ℝ Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
      convexHull_min hR (convex_closedBall 0 R)
    exact (isBounded_closedBall.subset hsub).subset hC_eq.subset
  have hCv : volume C < ∞ := by
    obtain ⟨R, hR⟩ := hC_bdd.subset_ball 0
    exact (measure_mono hR).trans_lt measure_ball_lt_top
  have hCp : TauCeti.perimeter volume ⊤ C < ∞ := hCc.perimeter_lt_top hC_bdd
  have hC_res : NullMeasurableSet C
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hCo.measurableSet.nullMeasurableSet
  have hΩ_res : NullMeasurableSet Ω
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hΩo.measurableSet.nullMeasurableSet
  have hC_lfp : HasLocallyFinitePerimeterOn volume ⊤ C :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top hC_res hCp.ne
  have hΩ_lfp : HasLocallyFinitePerimeterOn volume ⊤ Ω :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top hΩ_res hΩp.ne
  have hslice_le (e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1) :
      (∫⁻ x in reducedBoundary volume ⊤ C,
          ENNReal.ofReal |⟪e, outerNormal volume ⊤ C x⟫| ∂μHE[1]) ≤
        ∫⁻ x in reducedBoundary volume ⊤ Ω,
          ENNReal.ofReal |⟪e, outerNormal volume ⊤ Ω x⟫| ∂μHE[1] := by
    have hcoC := lintegral_abs_inner_outerNormal_reducedBoundary_eq_count he C
    have hcoΩ := lintegral_abs_inner_outerNormal_reducedBoundary_eq_count he Ω
    rw [finrank_euclideanSpace_fin] at hcoC hcoΩ
    rw [hcoC, hcoΩ]
    refine lintegral_mono_ae ?_
    have haeC := ae_volpert_slicing_reducedBoundary_of_volume_lt_top he
      hCo.measurableSet.nullMeasurableSet hCv hCp
    have haeΩ := ae_volpert_slicing_reducedBoundary_of_volume_lt_top he
      hΩo.measurableSet.nullMeasurableSet hΩv hΩp
    have hproj_eq : (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' C =
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' Ω := by
      rw [hC_eq]
      exact proj_convexHull_eq_of_isPreconnected he finrank_euclideanSpace_fin hΩc
    filter_upwards [haeC, haeΩ] with x' hCx' hΩx'
    let Cx' : Set ℝ := {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e ∈ C}
    let Ωx' : Set ℝ := {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e ∈ Ω}
    have hCx'_open : IsOpen Cx' :=
      hCo.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hCx'_conv : Convex ℝ Cx' := by
      intro t₁ ht₁ t₂ ht₂ a b ha hb hab
      change (x' : EuclideanSpace ℝ (Fin 2)) + (a * t₁ + b * t₂) • e ∈ C
      have hcomb : (x' : EuclideanSpace ℝ (Fin 2)) + (a * t₁ + b * t₂) • e =
          a • ((x' : EuclideanSpace ℝ (Fin 2)) + t₁ • e) +
            b • ((x' : EuclideanSpace ℝ (Fin 2)) + t₂ • e) := by
        calc (x' : EuclideanSpace ℝ (Fin 2)) + (a * t₁ + b * t₂) • e
            = (a + b) • (x' : EuclideanSpace ℝ (Fin 2)) + (a * t₁ + b * t₂) • e := by
              rw [hab, one_smul]
          _ = a • ((x' : EuclideanSpace ℝ (Fin 2)) + t₁ • e) +
                b • ((x' : EuclideanSpace ℝ (Fin 2)) + t₂ • e) := by
              rw [add_smul, smul_add, smul_add, add_smul, smul_smul, smul_smul]
              abel
      rw [hcomb]
      exact hCc ht₁ ht₂ ha hb hab
    have hCx'_bdd : Bornology.IsBounded Cx' := by
      obtain ⟨R, hR⟩ := hC_bdd.subset_ball 0
      refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr ⟨R, fun t ht ↦ ?_⟩
      have hnorm_add : ‖(x' : EuclideanSpace ℝ (Fin 2)) + t • e‖ < R := by
        simpa [Metric.mem_ball, dist_zero_right] using hR ht
      have hnorm_sq : ‖(x' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + t ^ 2 =
          ‖(x' : EuclideanSpace ℝ (Fin 2)) + t • e‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp x'.property, mul_zero, mul_zero,
          add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      have ht_sq : t ^ 2 ≤ R ^ 2 := by
        have hnonneg : 0 ≤ ‖(x' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := sq_nonneg _
        nlinarith [norm_nonneg ((x' : EuclideanSpace ℝ (Fin 2)) + t • e)]
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact abs_le.mpr (abs_le_of_sq_le_sq' ht_sq
        (by linarith [norm_nonneg ((x' : EuclideanSpace ℝ (Fin 2)) + t • e)]))
    have hC_le2 : Measure.count {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e ∈
        reducedBoundary volume ⊤ C} ≤ 2 := by
      rw [← hCx'.2.2.2.2.1]
      exact count_reducedBoundary_slice_le_two_of_isOpen_convex hCx'_open hCx'_conv hCx'_bdd
    by_cases hx'_mem : x' ∈ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' Ω
    · have hΩx'_open : IsOpen Ωx' :=
        hΩo.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hΩx'_ne : Ωx'.Nonempty := by
        obtain ⟨z, hz, rfl⟩ := hx'_mem
        refine ⟨⟪e, z⟫, ?_⟩
        change (((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin 2)) +
          ⟪e, z⟫ • e ∈ Ω)
        rwa [orthogonalProjectionOnto_add_inner_smul he z]
      have hΩ_ge2 : (2 : ℝ≥0∞) ≤ Measure.count {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e ∈
          reducedBoundary volume ⊤ Ω} := by
        have h2 := two_le_count_reducedBoundary_real hΩx'_open.measurableSet.nullMeasurableSet
          (hΩx'_open.measure_ne_zero volume hΩx'_ne) hΩx'.2.1.ne hΩx'.2.2.1.ne
        rwa [hΩx'.2.2.2.2.1] at h2
      exact hC_le2.trans hΩ_ge2
    · have hx'_notC : x' ∉ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' C := hproj_eq ▸ hx'_mem
      have hCx'_emp : Cx' = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht ↦ hx'_notC ?_
        exact ⟨(x' : EuclideanSpace ℝ (Fin 2)) + t • e, ht,
          orthogonalProjectionOnto_add_smul_eq_self x' t⟩
      have hrb_emp : reducedBoundary volume ⊤ Cx' = ∅ := by
        rw [hCx'_emp]
        refine eq_empty_of_forall_notMem fun t ht ↦ ?_
        have hf := reducedBoundary_subset_frontier ht
        simp at hf
      rw [← hCx'.2.2.2.2.1,
        show {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e ∈ C} = Cx' from rfl,
        hrb_emp, measure_empty]
      exact bot_le
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let c₀ : ℝ≥0∞ := ∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ENNReal.ofReal |⟪e, e₀⟫| ∂μHE[1]
  have ⟨hc0_ne0, hc0_neTop⟩ := cauchyCrofton_constant_pos_and_ne_top
  have hint_le :
      (∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∫⁻ x in reducedBoundary volume ⊤ C,
            ENNReal.ofReal |⟪e, outerNormal volume ⊤ C x⟫| ∂μHE[1] ∂μHE[1]) ≤
        ∫⁻ e in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∫⁻ x in reducedBoundary volume ⊤ Ω,
            ENNReal.ofReal |⟪e, outerNormal volume ⊤ Ω x⟫| ∂μHE[1] ∂μHE[1] :=
    setLIntegral_mono_ae' isClosed_sphere.measurableSet
      (Eventually.of_forall fun e he ↦ hslice_le e (mem_sphere_zero_iff_norm.mp he))
  rw [cauchyCrofton_formula_finTwo hC_lfp hCp,
    cauchyCrofton_formula_finTwo hΩ_lfp hΩp] at hint_le
  exact (ENNReal.mul_le_mul_iff_right hc0_ne0 hc0_neTop).mp hint_le

end ConvexHullPerimeter

end MeasureTheory
