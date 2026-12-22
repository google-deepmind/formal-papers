/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Geometry.Convex.Polytope.Divergence

import PaperLib.Geometry.Convex.Polytope.MinkowskiUniqueness
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fourier Asymptotics for Convex Polytopes

This module establishes oscillatory-integral estimates and slab asymptotic decompositions for
Fourier transforms of indicator measures of full-dimensional convex polytopes and their facets in
finite-dimensional real inner product spaces, proved unconditionally under standard Lean axioms:

* Phase-stability estimate (`PaperLib.Convex.norm_setIntegral_exp_sub_phase_mul_measureReal_le`):
  bounding the deviation from a constant exponential phase on a compact subset of a hyperplane
  with finite `k`-dimensional Euclidean Hausdorff measure.
* Non-tangential facet Fourier decay (`PaperLib.Convex.exists_norm_integral_exp_facet_le`):
  for a facet `F` of a full-dimensional convex polytope `P`, the Fourier integral over `F` decays
  as `O(|⟪ξ, v⟫|⁻¹)` for every unit tangent direction `v ⊥ u_F`.
* Polytope Fourier slab decomposition (`PaperLib.Convex.exists_polytope_fourier_slab_bound`):
  for a unit direction `u` and frequencies `ξ = t u + η` with `η ⊥ u` in a cone
  `2 (‖η‖ + 1) ≤ c |t|`, `-(2πi t) ∫_P e^{-2πi⟪ξ, x⟫} dμHE[d]` equals the difference of the
  Fourier integrals over the two supporting faces `F(P, u)` and `F(P, -u)` up to `O(|t|⁻¹)`.
* Subslab recursion on facets (`PaperLib.Convex.exists_facet_fourier_subslab_bound`):
  in dimension `d ≥ 3`, reducing a facet integral in a secondary cone `s v + ζ` (`v ⊥ u_F`,
  `ζ ⊥ u_F, v`) to its codimension-two supporting faces `F(F, v)` and `F(F, -v)` up to
  `O(|s|⁻¹)`.

## Main results

* `PaperLib.Convex.fourierMeasure_restrict_eq_setIntegral_euclideanHausdorffMeasure`
* `PaperLib.Convex.norm_setIntegral_exp_sub_phase_mul_measureReal_le`
* `PaperLib.Convex.exists_norm_integral_exp_facet_le`
* `PaperLib.Convex.exists_polytope_fourier_slab_bound`
* `PaperLib.Convex.exists_facet_fourier_subslab_bound`

## References

* L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*, Classics in Mathematics, Springer, Berlin, 2003, Chapter VII,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* R. Schneider, *Convex bodies: the Brunn-Minkowski theory*, 2nd expanded edition, Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014,
  Sections 2.4 and 5.4, doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, zbl:1287.52001.
* L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of functions*, 2nd edition,
  Textbooks in Mathematics, CRC Press, Boca Raton, FL, 2025, Chapters 2 and 4,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, zbl:1569.28001.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace PaperLib.Convex

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Fourier Measure and Phase-Stability Estimates -/

section PhaseStability

/-- The Fourier transform of `volume.restrict P` on `EuclideanSpace ℝ (Fin d)` equals the
set integral of `x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))` against
`μHE[d]`. -/
theorem fourierMeasure_restrict_eq_setIntegral_euclideanHausdorffMeasure
    {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fourierMeasure (volume.restrict P) ξ =
      ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μHE[d] := by
  rw [MeasureTheory.fourierMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  simp only [MeasureTheory.expChar_def]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * Complex.I)
  have hderiv (s : ℝ) : HasDerivAt f (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const Complex.I
    simpa [f] using h1.cexp
  have hbd : ∀ s ∈ Set.univ, ‖deriv f s‖ ≤ (1 : ℝ) := fun s _ ↦ by
    rw [(hderiv s).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hderiv s).differentiableAt)
    hbd convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
  simpa [f, Real.norm_eq_abs] using hmv

private lemma norm_exp_neg_two_pi_I_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ x : E) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ) =
    ((-(2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_setIntegral_exp_le_measureReal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) {S : Set E} (hS_fin : μHE[k] S < ⊤) (ξ : E) :
    ‖∫ x in S, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μHE[k]‖ ≤
      (μHE[k]).real S := by
  have hbd : ∀ x ∈ S,
      ‖Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [norm_exp_neg_two_pi_I_inner]
  simpa only [one_mul] using
    MeasureTheory.norm_setIntegral_le_of_norm_le_const hS_fin hbd

/-- Phase-stability estimate on a compact set `S` lying in a hyperplane `{x | ⟪x, u⟫ = c}` and
contained in the closed ball of radius `R` with finite `k`-dimensional Euclidean Hausdorff measure.
-/
theorem norm_setIntegral_exp_sub_phase_mul_measureReal_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) {S : Set E} (hS_cpt : IsCompact S) (hS_fin : μHE[k] S < ⊤)
    {u : E} {c R : ℝ} (hS_inner : ∀ x ∈ S, ⟪x, u⟫_ℝ = c) (hS_ball : ∀ x ∈ S, ‖x‖ ≤ R)
    (t : ℝ) (η : E) :
    ‖∫ x in S, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ)) ∂μHE[k] -
      Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c : ℝ) : ℂ)) * ((μHE[k]).real S : ℂ)‖ ≤
      (2 * Real.pi * R * ‖η‖) * (μHE[k]).real S := by
  let μ : Measure E := μHE[k]
  let α : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c : ℝ) : ℂ))
  let f : E → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ))
  have hS_meas : MeasurableSet S := hS_cpt.isClosed.measurableSet
  have hμS_fin : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hf_int : IntegrableOn f S μ := by
    refine (integrable_const (1 : ℝ)).mono' (hf_cont.continuousOn.aestronglyMeasurable hS_meas) ?_
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [f]
    rw [norm_exp_neg_two_pi_I_inner]
  have hα_int : IntegrableOn (fun _ : E ↦ α) S μ := integrable_const α
  have hconst_eq : ∫ _ in S, α ∂μ = α * ((μ.real S : ℝ) : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, mul_comm]
  have hsub_eq : ∫ x in S, f x ∂μ - α * ((μ.real S : ℝ) : ℂ) =
      ∫ x in S, (f x - α) ∂μ := by
    rw [← hconst_eq, ← integral_sub hf_int hα_int]
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((t * c : ℝ) : ℂ) =
      ((-(2 * Real.pi * (t * c)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hpt_bd : ∀ x ∈ S, ‖f x - α‖ ≤ 2 * Real.pi * R * ‖η‖ := fun x hx ↦ by
    have hinner : ⟪t • u + η, x⟫_ℝ = t * c + ⟪η, x⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm, hS_inner x hx]
    have hfx_eq :
        f x = α * Complex.exp (((-(2 * Real.pi * ⟪η, x⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [f, α]
      rw [← Complex.exp_add]
      congr 1
      rw [hinner]
      push_cast
      ring
    rw [hfx_eq, ← mul_sub_one, norm_mul, hα_norm, one_mul]
    have hcirc := norm_exp_ofReal_mul_I_sub_one_le (-(2 * Real.pi * ⟪η, x⟫_ℝ))
    have habs : |-(2 * Real.pi * ⟪η, x⟫_ℝ)| ≤ 2 * Real.pi * R * ‖η‖ := by
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      calc 2 * Real.pi * |⟪η, x⟫_ℝ|
          ≤ 2 * Real.pi * (‖η‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm η x) (by positivity)
        _ ≤ 2 * Real.pi * (‖η‖ * R) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hS_ball x hx) (norm_nonneg η)) (by positivity)
        _ = 2 * Real.pi * R * ‖η‖ := by ring
    exact hcirc.trans habs
  rw [hsub_eq]
  exact MeasureTheory.norm_setIntegral_le_of_norm_le_const hS_fin hpt_bd

end PhaseStability

/-! ### 2. Affine Facet Reduction to the Orthogonal Hyperplane -/

section FacetReduction

private lemma setIntegral_image_isometry_euclideanHausdorffMeasure
    {W E : Type*} [MetricSpace W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) {φ : W → E} (hφ_iso : Isometry φ)
    {S₀ : Set W} (hS₀ : MeasurableSet S₀) (g : E → ℂ) :
    ∫ x in φ '' S₀, g x ∂μHE[k] = ∫ w in S₀, g (φ w) ∂μHE[k] := by
  have hφ_emb : IsClosedEmbedding φ := hφ_iso.isClosedEmbedding
  have hφ_me : MeasurableEmbedding φ := hφ_emb.measurableEmbedding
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

private lemma inner_eq_const_on_facet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) :
    ∀ x ∈ F, ⟪x, facetUnitNormal hP hPint hF⟫_ℝ =
      ⟪hF.nonempty.some, facetUnitNormal hP hPint hF⟫_ℝ := by
  intro x hx
  have hu_mem := facetUnitNormal_mem_normalCone hP hPint hF
  have hx₀ := hF.nonempty.some_mem
  exact le_antisymm ((hu_mem hx₀).2 x (hF.isFace.subset hx))
    ((hu_mem hx).2 hF.nonempty.some (hF.isFace.subset hx₀))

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

private lemma inner_projOntoOrth_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (ξ : E) (w : (ℝ ∙ u)ᗮ) :
    ⟪projOntoOrth hu ξ, w⟫_ℝ = ⟪ξ, (w : E)⟫_ℝ := by
  have hwu : ⟪u, (w : E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  change ⟪(projOntoOrth hu ξ : E), (w : E)⟫_ℝ = ⟪ξ, (w : E)⟫_ℝ
  rw [coe_projOntoOrth_apply, inner_sub_left, real_inner_smul_left, hwu, mul_zero, sub_zero]

private def facetOffset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) : ℝ :=
  ⟪hF.nonempty.some, facetUnitNormal hP hPint hF⟫_ℝ

private def facetShift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c₀ : ℝ) : (ℝ ∙ u)ᗮ → E :=
  fun w ↦ c₀ • u + (w : E)

private lemma facetShift_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c₀ : ℝ) : Isometry (facetShift u c₀) :=
  (isometry_add_left (c₀ • u)).comp isometry_subtypeVal

private lemma facet_preimage_data {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) :
    let u := facetUnitNormal hP hPint hF
    let c₀ := facetOffset hP hPint hF
    let F₀ : Set (ℝ ∙ u)ᗮ := facetShift u c₀ ⁻¹' F
    facetShift u c₀ '' F₀ = F ∧ _root_.Convex.IsPolytope F₀ ∧ (interior F₀).Nonempty ∧
      Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
  intro u c₀ F₀
  have hu_norm : ‖u‖ = 1 := facetUnitNormal_norm hP hPint hF
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  have hF_inner : ∀ x ∈ F, ⟪x, u⟫_ℝ = c₀ := inner_eq_const_on_facet hP hPint hF
  have hF_eq_img : facetShift u c₀ '' F₀ = F := by
    ext x
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ?_⟩
    have hx_orth : x - c₀ • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hF_inner x hx]
      ring
    exact ⟨⟨x - c₀ • u, hx_orth⟩, by simpa [F₀, facetShift] using hx, by simp [facetShift]⟩
  have hproj_img : projOntoOrth hu_norm '' F = F₀ := by
    ext w
    simp only [Set.mem_image, F₀, Set.mem_preimage, facetShift]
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
    { toFun := facetShift u c₀
      linear := (ℝ ∙ u)ᗮ.subtype
      map_vadd' _ _ := by simp [facetShift, vadd_eq_add]; abel }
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
    (hF_eq : facetShift u c₀ '' (facetShift u c₀ ⁻¹' F) = F)
    {v : E} (hvu : v ∈ (ℝ ∙ u)ᗮ) :
    facetShift u c₀ '' _root_.Convex.supportFaceSet (facetShift u c₀ ⁻¹' F) (⟨v, hvu⟩ : (ℝ ∙ u)ᗮ) =
      _root_.Convex.supportFaceSet F v := by
  let F₀ : Set (ℝ ∙ u)ᗮ := facetShift u c₀ ⁻¹' F
  let v_W : (ℝ ∙ u)ᗮ := ⟨v, hvu⟩
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvu
  have hinner_eq (w : (ℝ ∙ u)ᗮ) : ⟪facetShift u c₀ w, v⟫_ℝ = ⟪w, v_W⟫_ℝ := by
    change ⟪c₀ • u + (w : E), v⟫_ℝ = ⟪(w : E), v⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, huv, mul_zero, zero_add]
  ext x
  simp only [Set.mem_image, _root_.Convex.mem_supportFaceSet_iff]
  constructor
  · rintro ⟨w, ⟨hwF₀, hwmax⟩, rfl⟩
    refine ⟨hwF₀, fun y hyF ↦ ?_⟩
    have hy' : y ∈ facetShift u c₀ '' F₀ := hF_eq ▸ hyF
    obtain ⟨w', hw'F₀, rfl⟩ := hy'
    rw [hinner_eq w', hinner_eq w]
    exact hwmax w' hw'F₀
  · rintro ⟨hxF, hxmax⟩
    have hx' : x ∈ facetShift u c₀ '' F₀ := hF_eq ▸ hxF
    obtain ⟨w, hwF₀, rfl⟩ := hx'
    refine ⟨w, ⟨hwF₀, fun w' hw'F₀ ↦ ?_⟩, rfl⟩
    rw [← hinner_eq w', ← hinner_eq w]
    exact hxmax (facetShift u c₀ w') hw'F₀

end FacetReduction

/-! ### 3. Facet Decay and Slab Asymptotics -/

section SlabBounds

/-- Non-tangential Fourier decay on a facet `F` of a full-dimensional convex polytope `P`: for
every unit tangent vector `v ∈ (ℝ ∙ facetUnitNormal hP hPint hF)ᗮ` and frequency `ξ` with
`⟪ξ, v⟫ ≠ 0`, the Fourier integral over `F` is `O(|⟪ξ, v⟫|⁻¹)`. -/
theorem exists_norm_integral_exp_facet_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ v : E), ‖v‖ = 1 → v ∈ (ℝ ∙ facetUnitNormal hP hPint hF)ᗮ →
      ⟪ξ, v⟫_ℝ ≠ 0 →
      ‖∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
        ∂μHE[Module.finrank ℝ E - 1]‖ ≤ C / (2 * Real.pi * |⟪ξ, v⟫_ℝ|) := by
  classical
  let u := facetUnitNormal hP hPint hF
  have hu_norm : ‖u‖ = 1 := facetUnitNormal_norm hP hPint hF
  let c₀ := facetOffset hP hPint hF
  let F₀ : Set (ℝ ∙ u)ᗮ := facetShift u c₀ ⁻¹' F
  obtain ⟨hF_eq_img, hF₀_poly, hint_F₀, hdimW⟩ := facet_preimage_data hP hPint hF
  let C : ℝ := ∑ G ∈ _root_.Convex.facetsFinset F₀, (μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1]).real G
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  refine ⟨C, hC_nn, fun ξ v hv_norm hv_orth hξv_ne ↦ ?_⟩
  let ξ_W : (ℝ ∙ u)ᗮ := projOntoOrth hu_norm ξ
  let v_W : (ℝ ∙ u)ᗮ := ⟨v, hv_orth⟩
  let u₀ : Set (ℝ ∙ u)ᗮ → (ℝ ∙ u)ᗮ := fun G ↦
    if hG : _root_.Convex.IsFacet F₀ G then facetUnitNormal hF₀_poly hint_F₀ hG else 0
  have hu₀ : ∀ G, _root_.Convex.IsFacet F₀ G →
      ‖u₀ G‖ = 1 ∧ u₀ G ∈ _root_.Convex.normalCone F₀ G := fun G hG ↦ by
    simp only [u₀, hG, ↓reduceDIte]
    exact ⟨facetUnitNormal_norm hF₀_poly hint_F₀ hG,
      facetUnitNormal_mem_normalCone hF₀_poly hint_F₀ hG⟩
  have hdiv := polytope_fourier_divergence hF₀_poly hint_F₀ u₀ hu₀ ξ_W v_W
  have hξv_W : ⟪ξ_W, v_W⟫_ℝ = ⟪ξ, v⟫_ℝ := inner_projOntoOrth_coe hu_norm ξ v_W
  have hF₀_int_eq :
      ‖∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E - 1]‖ =
        ‖∫ w in F₀, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ_W, w⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ]‖ := by
    have hF_eq : F = facetShift u c₀ '' F₀ := hF_eq_img.symm
    have hF₀_meas : MeasurableSet F₀ := hF₀_poly.isCompact.isClosed.measurableSet
    rw [hF_eq, setIntegral_image_isometry_euclideanHausdorffMeasure (Module.finrank ℝ E - 1)
      (facetShift_isometry u c₀) hF₀_meas, ← hdimW]
    let α : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((c₀ * ⟪ξ, u⟫_ℝ : ℝ) : ℂ))
    have hα_norm : ‖α‖ = 1 := by
      dsimp only [α]
      rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((c₀ * ⟪ξ, u⟫_ℝ : ℝ) : ℂ) =
        ((-(2 * Real.pi * (c₀ * ⟪ξ, u⟫_ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hfun_eq : (fun w : (ℝ ∙ u)ᗮ ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, facetShift u c₀ w⟫_ℝ : ℂ))) =
        fun w : (ℝ ∙ u)ᗮ ↦
          α * Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ_W, w⟫_ℝ : ℂ)) := by
      ext w
      dsimp only [α, facetShift]
      rw [← Complex.exp_add]
      congr 1
      have hinner : ⟪ξ, c₀ • u + (w : E)⟫_ℝ = c₀ * ⟪ξ, u⟫_ℝ + ⟪ξ_W, w⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, inner_projOntoOrth_coe]
      rw [hinner]
      push_cast
      ring
    rw [hfun_eq, integral_const_mul, norm_mul, hα_norm, one_mul]
  have hrhs_bd :
      ‖∑ G ∈ _root_.Convex.facetsFinset F₀,
          (⟪u₀ G, v_W⟫_ℝ : ℂ) *
            ∫ w in G, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ_W, w⟫_ℝ : ℂ))
              ∂μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1]‖ ≤ C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun G hG ↦ ?_)
    have hG_fac : _root_.Convex.IsFacet F₀ G := (_root_.Convex.mem_facetsFinset_iff hF₀_poly).mp hG
    have hG_fin : μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1] G < ⊤ :=
      euclideanHausdorffMeasure_facet_lt_top hF₀_poly hint_F₀ hG_fac
    have hinner_bd : ‖(⟪u₀ G, v_W⟫_ℝ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |⟪u₀ G, v_W⟫_ℝ| ≤ ‖u₀ G‖ * ‖v_W‖ := abs_real_inner_le_norm (u₀ G) v_W
        _ = 1 * 1 := by rw [(hu₀ G hG_fac).1, show ‖v_W‖ = ‖v‖ from rfl, hv_norm]
        _ = 1 := mul_one 1
    have hint_bd := norm_setIntegral_exp_le_measureReal (Module.finrank ℝ (ℝ ∙ u)ᗮ - 1) hG_fin ξ_W
    rw [norm_mul]
    calc ‖(⟪u₀ G, v_W⟫_ℝ : ℂ)‖ *
            ‖∫ w in G, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ_W, w⟫_ℝ : ℂ))
              ∂μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1]‖
        ≤ 1 * (μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1]).real G :=
          mul_le_mul hinner_bd hint_bd (norm_nonneg _) zero_le_one
      _ = (μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1]).real G := one_mul _
  have hLHS_norm :
      ‖-(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ_W, v_W⟫_ℝ : ℂ))‖ =
        2 * Real.pi * |⟪ξ, v⟫_ℝ| := by
    rw [hξv_W, norm_neg, norm_mul, norm_mul, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hdenom_pos : 0 < 2 * Real.pi * |⟪ξ, v⟫_ℝ| :=
    mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hξv_ne)
  rw [hF₀_int_eq, le_div_iff₀ hdenom_pos, mul_comm, ← hLHS_norm, ← norm_mul, hdiv]
  exact hrhs_bd

/-- Polytope Fourier slab decomposition in dimension `d ≥ 2`: for a unit direction `u`, inside a
conical slab `2 * (‖η‖ + 1) ≤ c * |t|` around `ℝ ∙ u` (`η ∈ (ℝ ∙ u)ᗮ`, `t ≠ 0`), multiplying the
polytope Fourier integral by `-(2πi t)` isolates the difference of the two supporting faces
`supportFaceSet P u` and `supportFaceSet P (-u)` up to `O(|t|⁻¹)`. -/
theorem exists_polytope_fourier_slab_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {P : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {u : E} (hu : ‖u‖ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (η : E), η ∈ (ℝ ∙ u)ᗮ →
      2 * (‖η‖ + 1) ≤ c * |t| → t ≠ 0 →
      ‖-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
        ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E] -
        ((∫ x in _root_.Convex.supportFaceSet P u,
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 1]) -
         (∫ x in _root_.Convex.supportFaceSet P (-u),
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪t • u + η, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 1]))‖ ≤ C / |t| := by
  classical
  let Fpos := _root_.Convex.supportFaceSet P u
  let Fneg := _root_.Convex.supportFaceSet P (-u)
  let S_rem : Finset (Set E) := ((_root_.Convex.facetsFinset P).erase Fpos).erase Fneg
  have hrem_fac : ∀ F : {G : Set E // G ∈ S_rem}, _root_.Convex.IsFacet P F.val := fun F ↦
    (_root_.Convex.mem_facetsFinset_iff hP).mp
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ F.property))
  have hrem_ne_pos : ∀ F : {G : Set E // G ∈ S_rem}, F.val ≠ Fpos := fun F ↦
    Finset.ne_of_mem_erase (Finset.erase_subset _ _ F.property)
  have hrem_ne_neg : ∀ F : {G : Set E // G ∈ S_rem}, F.val ≠ Fneg := fun F ↦
    Finset.ne_of_mem_erase F.property
  have hfacet_bound : ∀ F : {G : Set E // G ∈ S_rem},
      ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ (ξ v : E), ‖v‖ = 1 →
        v ∈ (ℝ ∙ facetUnitNormal hP hPint (hrem_fac F))ᗮ → ⟪ξ, v⟫_ℝ ≠ 0 →
        ‖∫ x in F.val, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E - 1]‖ ≤ C_F / (2 * Real.pi * |⟪ξ, v⟫_ℝ|) :=
    fun F ↦ exists_norm_integral_exp_facet_le hP hPint (hrem_fac F)
  choose C_F hC_F_nn hC_F_bd using hfacet_bound
  let wOf (F : {G : Set E // G ∈ S_rem}) : E :=
    let uF := facetUnitNormal hP hPint (hrem_fac F)
    u - ⟪u, uF⟫_ℝ • uF
  have hwOf_pos (F : {G : Set E // G ∈ S_rem}) : 0 < ‖wOf F‖ := by
    let uF := facetUnitNormal hP hPint (hrem_fac F)
    have huF_norm : ‖uF‖ = 1 := facetUnitNormal_norm hP hPint (hrem_fac F)
    have huF_ne_pos : uF ≠ u := fun heq ↦ hrem_ne_pos F <| by
      rw [facetUnitNormal_supportFaceSet hP hPint (hrem_fac F),
        show facetUnitNormal hP hPint (hrem_fac F) = u from heq]
    have huF_ne_neg : uF ≠ -u := fun heq ↦ hrem_ne_neg F <| by
      rw [facetUnitNormal_supportFaceSet hP hPint (hrem_fac F),
        show facetUnitNormal hP hPint (hrem_fac F) = -u from heq]
    have h1 : ⟪u, uF⟫_ℝ < 1 := by
      have hpos : 0 < ‖u - uF‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huF_ne_pos.symm))
      rw [norm_sub_sq_real, hu, huF_norm] at hpos
      linarith
    have h2 : -1 < ⟪u, uF⟫_ℝ := by
      have hpos : 0 < ‖u + uF‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (fun hadd ↦ huF_ne_neg (eq_neg_of_add_eq_zero_right hadd)))
      rw [norm_add_sq_real, hu, huF_norm] at hpos
      linarith
    have h1ρ : 0 < 1 - ⟪u, uF⟫_ℝ ^ 2 := by nlinarith
    have hsq : ‖wOf F‖ ^ 2 = 1 - ⟪u, uF⟫_ℝ ^ 2 := by
      dsimp only [wOf]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, huF_norm, mul_one, sq_abs,
        real_inner_smul_right]
      change 1 ^ 2 - 2 * (⟪u, uF⟫_ℝ * ⟪u, uF⟫_ℝ) + ⟪u, uF⟫_ℝ ^ 2 = 1 - ⟪u, uF⟫_ℝ ^ 2
      ring
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hsq
      linarith
  let c : ℝ :=
    if hS : S_rem.Nonempty then
      S_rem.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun F ↦ ‖wOf F‖
    else 1
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with hS
    · exact (Finset.lt_inf'_iff _).mpr fun F _ ↦ hwOf_pos F
    · exact one_pos
  have hc_le (F : {G : Set E // G ∈ S_rem}) : c ≤ ‖wOf F‖ := by
    have hS : S_rem.Nonempty := ⟨F.val, F.property⟩
    simp only [c, hS, ↓reduceDIte]
    exact Finset.inf'_le (fun G : {G : Set E // G ∈ S_rem} ↦ ‖wOf G‖) (Finset.mem_attach _ F)
  let C : ℝ := ∑ F ∈ S_rem.attach, C_F F / (Real.pi * c)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun F _ ↦ div_nonneg (hC_F_nn F) (by positivity)
  refine ⟨c, hc_pos, C, hC_nn, fun t η hη hcone ht_ne ↦ ?_⟩
  let ξ : E := t • u + η
  let u' : Set E → E := fun F ↦
    if hF : _root_.Convex.IsFacet P F then facetUnitNormal hP hPint hF else 0
  have hu' : ∀ F, _root_.Convex.IsFacet P F →
      ‖u' F‖ = 1 ∧ u' F ∈ _root_.Convex.normalCone P F := fun F hF ↦ by
    simp only [u', hF, ↓reduceDIte]
    exact ⟨facetUnitNormal_norm hP hPint hF, facetUnitNormal_mem_normalCone hP hPint hF⟩
  have hdiv := polytope_fourier_divergence hP hPint u' hu' ξ u
  have hξu : ⟪ξ, u⟫_ℝ = t := by
    have hηu : ⟪η, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hη
    dsimp only [ξ]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hηu]
    ring
  rw [hξu] at hdiv
  let I_set (S : Set E) : ℂ :=
    ∫ x in S, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
      ∂μHE[Module.finrank ℝ E - 1]
  have hFpos_zero : Fpos ∉ _root_.Convex.facetsFinset P → I_set Fpos = 0 := fun hmem ↦ by
    have hnot : ¬ _root_.Convex.IsFacet P Fpos :=
      fun h ↦ hmem ((_root_.Convex.mem_facetsFinset_iff hP).mpr h)
    have hzero : μHE[Module.finrank ℝ E - 1] Fpos = 0 := by
      by_contra hne
      exact hnot (isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos
        (by omega : 1 ≤ Module.finrank ℝ E) hP hPint hu (pos_iff_ne_zero.mpr hne))
    dsimp only [I_set]
    rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
  have hFneg_zero : Fneg ∉ _root_.Convex.facetsFinset P → I_set Fneg = 0 := fun hmem ↦ by
    have hnot : ¬ _root_.Convex.IsFacet P Fneg :=
      fun h ↦ hmem ((_root_.Convex.mem_facetsFinset_iff hP).mpr h)
    have hzero : μHE[Module.finrank ℝ E - 1] Fneg = 0 := by
      by_contra hne
      exact hnot (isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos
        (by omega : 1 ≤ Module.finrank ℝ E) hP hPint (by simpa [norm_neg] using hu)
        (pos_iff_ne_zero.mpr hne))
    dsimp only [I_set]
    rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
  have hu'Fpos (hmem : Fpos ∈ _root_.Convex.facetsFinset P) :
      (⟪u' Fpos, u⟫_ℝ : ℂ) * I_set Fpos = I_set Fpos := by
    have hfac := (_root_.Convex.mem_facetsFinset_iff hP).mp hmem
    have huF : u' Fpos = u := by
      simp only [u', hfac, ↓reduceDIte]
      exact (eq_facetUnitNormal hP hPint hfac hu Subset.rfl).symm
    rw [huF, real_inner_self_eq_norm_sq, hu]
    simp
  have hu'Fneg (hmem : Fneg ∈ _root_.Convex.facetsFinset P) :
      (⟪u' Fneg, u⟫_ℝ : ℂ) * I_set Fneg = -I_set Fneg := by
    have hfac := (_root_.Convex.mem_facetsFinset_iff hP).mp hmem
    have huF : u' Fneg = -u := by
      simp only [u', hfac, ↓reduceDIte]
      exact (eq_facetUnitNormal hP hPint hfac (by simpa [norm_neg] using hu) Subset.rfl).symm
    rw [huF, inner_neg_left, real_inner_self_eq_norm_sq, hu]
    simp
  have hFneg_ne_Fpos : Fpos ∈ _root_.Convex.facetsFinset P → Fneg ≠ Fpos := fun hmem heq ↦ by
    have hfac_pos := (_root_.Convex.mem_facetsFinset_iff hP).mp hmem
    have hu1 : facetUnitNormal hP hPint hfac_pos = u :=
      (eq_facetUnitNormal hP hPint hfac_pos hu Subset.rfl).symm
    have hu2 : facetUnitNormal hP hPint hfac_pos = -u :=
      (eq_facetUnitNormal hP hPint hfac_pos (by simpa [norm_neg] using hu)
        (by rw [← heq]; exact Subset.rfl)).symm
    have hsame : u = -u := hu1.symm.trans hu2
    have hu0 : u = 0 := by
      have h2 : (2 : ℝ) • u = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hsame
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [hu0] at hu
  have hsum_split :
      (∑ F ∈ _root_.Convex.facetsFinset P, (⟪u' F, u⟫_ℝ : ℂ) * I_set F) -
          (I_set Fpos - I_set Fneg) =
        ∑ F ∈ S_rem, (⟪u' F, u⟫_ℝ : ℂ) * I_set F := by
    let term : Set E → ℂ := fun F ↦ (⟪u' F, u⟫_ℝ : ℂ) * I_set F
    have hstep1 : ∑ F ∈ _root_.Convex.facetsFinset P, term F - I_set Fpos =
        ∑ F ∈ (_root_.Convex.facetsFinset P).erase Fpos, term F := by
      by_cases hmem : Fpos ∈ _root_.Convex.facetsFinset P
      · rw [← Finset.add_sum_erase (_root_.Convex.facetsFinset P) term hmem,
          show term Fpos = I_set Fpos from hu'Fpos hmem, add_sub_cancel_left]
      · rw [hFpos_zero hmem, sub_zero, Finset.erase_eq_of_notMem hmem]
    have hstep2 : ∑ F ∈ (_root_.Convex.facetsFinset P).erase Fpos, term F + I_set Fneg =
        ∑ F ∈ S_rem, term F := by
      dsimp only [S_rem]
      by_cases hmem : Fneg ∈ _root_.Convex.facetsFinset P
      · have hne : Fneg ≠ Fpos := by
          by_cases hmem_pos : Fpos ∈ _root_.Convex.facetsFinset P
          · exact hFneg_ne_Fpos hmem_pos
          · intro heq; exact hmem_pos (heq ▸ hmem)
        have hmem1 : Fneg ∈ (_root_.Convex.facetsFinset P).erase Fpos :=
          Finset.mem_erase.mpr ⟨hne, hmem⟩
        rw [← Finset.add_sum_erase ((_root_.Convex.facetsFinset P).erase Fpos) term hmem1,
          show term Fneg = -I_set Fneg from hu'Fneg hmem]
        ring
      · have hnot1 : Fneg ∉ (_root_.Convex.facetsFinset P).erase Fpos :=
          fun h ↦ hmem (Finset.erase_subset _ _ h)
        rw [hFneg_zero hmem, add_zero, Finset.erase_eq_of_notMem hnot1]
    calc (∑ F ∈ _root_.Convex.facetsFinset P, term F) - (I_set Fpos - I_set Fneg)
        = (∑ F ∈ _root_.Convex.facetsFinset P, term F - I_set Fpos) + I_set Fneg := by ring
      _ = ∑ F ∈ S_rem, term F := by rw [hstep1, hstep2]
  have hP_eq : -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
      ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
        ∂μHE[Module.finrank ℝ E] - (I_set Fpos - I_set Fneg) =
      ∑ F ∈ S_rem, (⟪u' F, u⟫_ℝ : ℂ) * I_set F := by
    rw [hdiv, hsum_split]
  change ‖-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
      ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
        ∂μHE[Module.finrank ℝ E] - (I_set Fpos - I_set Fneg)‖ ≤ C / |t|
  rw [hP_eq, ← Finset.sum_attach S_rem]
  refine (norm_sum_le _ _).trans ?_
  rw [show C / |t| = ∑ F ∈ S_rem.attach, (C_F F / (Real.pi * c)) / |t| by
    dsimp only [C]; rw [Finset.sum_div]]
  refine Finset.sum_le_sum fun F _ ↦ ?_
  let uF := facetUnitNormal hP hPint (hrem_fac F)
  have huF_norm : ‖uF‖ = 1 := facetUnitNormal_norm hP hPint (hrem_fac F)
  let vF : E := ‖wOf F‖⁻¹ • wOf F
  have hwF_pos : 0 < ‖wOf F‖ := hwOf_pos F
  have hvF_norm : ‖vF‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwF_pos.le), inv_mul_cancel₀ hwF_pos.ne']
  have hvF_orth : vF ∈ (ℝ ∙ uF)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp only [vF, wOf, uF]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, huF_norm]
    ring
  have huvF : ⟪u, vF⟫_ℝ = ‖wOf F‖ := by
    have huw : ⟪u, wOf F⟫_ℝ = ‖wOf F‖ ^ 2 := by
      have h1 : ⟪u, wOf F⟫_ℝ = 1 - ⟪u, uF⟫_ℝ ^ 2 := by
        dsimp only [wOf, uF]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
        ring
      have h2 : ‖wOf F‖ ^ 2 = 1 - ⟪u, uF⟫_ℝ ^ 2 := by
        dsimp only [wOf, uF]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, huF_norm, mul_one, sq_abs,
          real_inner_smul_right]
        ring
      exact h1.trans h2.symm
    dsimp only [vF]
    rw [real_inner_smul_right, huw, sq, ← mul_assoc, inv_mul_cancel₀ hwF_pos.ne', one_mul]
  have hξvF_lower : (c * |t|) / 2 ≤ |⟪ξ, vF⟫_ℝ| := by
    have hlin : ⟪ξ, vF⟫_ℝ = t * ‖wOf F‖ + ⟪η, vF⟫_ℝ := by
      dsimp only [ξ]
      rw [inner_add_left, real_inner_smul_left, huvF]
    have hη_bd : |⟪η, vF⟫_ℝ| ≤ (c * |t|) / 2 := by
      calc |⟪η, vF⟫_ℝ| ≤ ‖η‖ * ‖vF‖ := abs_real_inner_le_norm η vF
        _ = ‖η‖ := by rw [hvF_norm, mul_one]
        _ ≤ ‖η‖ + 1 := le_add_of_nonneg_right zero_le_one
        _ ≤ (c * |t|) / 2 := by linarith [hcone]
    have htri : |t| * ‖wOf F‖ - |⟪η, vF⟫_ℝ| ≤ |⟪ξ, vF⟫_ℝ| := by
      rw [hlin, show |t| * ‖wOf F‖ = |t * ‖wOf F‖| by rw [abs_mul, abs_of_pos hwF_pos]]
      exact abs_sub_abs_le_abs_add (t * ‖wOf F‖) (⟪η, vF⟫_ℝ)
    have hc_w : c * |t| ≤ |t| * ‖wOf F‖ := by
      rw [mul_comm c |t|]
      exact mul_le_mul_of_nonneg_left (hc_le F) (abs_nonneg t)
    linarith
  have ht_abs_pos : 0 < |t| := abs_pos.mpr ht_ne
  have hξvF_pos : 0 < |⟪ξ, vF⟫_ℝ| := lt_of_lt_of_le (by positivity) hξvF_lower
  have hξvF_ne : ⟪ξ, vF⟫_ℝ ≠ 0 := abs_pos.mp hξvF_pos
  have hF_bd := hC_F_bd F ξ vF hvF_norm hvF_orth hξvF_ne
  have hu'u_bd : ‖(⟪u' F.val, u⟫_ℝ : ℂ)‖ ≤ 1 := by
    have hu'eq : u' F.val = uF := by simp only [u', uF, hrem_fac F, ↓reduceDIte]
    rw [hu'eq, Complex.norm_real, Real.norm_eq_abs]
    calc |⟪uF, u⟫_ℝ| ≤ ‖uF‖ * ‖u‖ := abs_real_inner_le_norm uF u
      _ = 1 := by rw [huF_norm, hu, mul_one]
  rw [norm_mul]
  calc ‖(⟪u' F.val, u⟫_ℝ : ℂ)‖ * ‖I_set F.val‖
      ≤ 1 * (C_F F / (2 * Real.pi * |⟪ξ, vF⟫_ℝ|)) :=
        mul_le_mul hu'u_bd hF_bd (norm_nonneg _) zero_le_one
    _ = C_F F / (2 * Real.pi * |⟪ξ, vF⟫_ℝ|) := one_mul _
    _ ≤ C_F F / (2 * Real.pi * ((c * |t|) / 2)) := by
        refine div_le_div_of_nonneg_left (hC_F_nn F) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hξvF_lower (by positivity)
    _ = (C_F F / (Real.pi * c)) / |t| := by
        field_simp [Real.pi_pos.ne', hc_pos.ne', ht_abs_pos.ne']

/-- Facet Fourier subslab decomposition in dimension `d ≥ 3`: for a facet `F` with canonical
outward unit normal `u_F` and a unit tangent vector `v ∈ (ℝ ∙ u_F)ᗮ`, inside a conical subslab
`2 * (‖ζ‖ + 1) ≤ c * |s|` (`ζ ⊥ u_F, v`, `s ≠ 0`), multiplying the facet Fourier integral by
`-(2πi s)` isolates the difference of the codimension-two supporting faces `supportFaceSet F v` and
`supportFaceSet F (-v)` up to `O(|s|⁻¹)`. -/
theorem exists_facet_fourier_subslab_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 3 ≤ Module.finrank ℝ E) {P F : Set E}
    (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F)
    {v : E} (hv : ‖v‖ = 1) (hvu : v ∈ (ℝ ∙ facetUnitNormal hP hPint hF)ᗮ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (ζ : E),
      ζ ∈ (ℝ ∙ facetUnitNormal hP hPint hF)ᗮ → ζ ∈ (ℝ ∙ v)ᗮ →
      2 * (‖ζ‖ + 1) ≤ c * |s| → s ≠ 0 →
      ‖-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) *
        ∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E - 1] -
        ((∫ x in _root_.Convex.supportFaceSet F v,
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 2]) -
         (∫ x in _root_.Convex.supportFaceSet F (-v),
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 2]))‖ ≤ C / |s| := by
  let u := facetUnitNormal hP hPint hF
  let c₀ := facetOffset hP hPint hF
  let F₀ : Set (ℝ ∙ u)ᗮ := facetShift u c₀ ⁻¹' F
  obtain ⟨hF_eq_img, hF₀_poly, hint_F₀, hdimW⟩ := facet_preimage_data hP hPint hF
  have hdimW' : Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := hdimW
  have hdimW_ge : 2 ≤ Module.finrank ℝ (ℝ ∙ u)ᗮ := by omega
  have hdimW_sub : Module.finrank ℝ (ℝ ∙ u)ᗮ - 1 = Module.finrank ℝ E - 2 := by omega
  let v_W : (ℝ ∙ u)ᗮ := ⟨v, hvu⟩
  have hv_W : ‖v_W‖ = 1 := hv
  obtain ⟨c, hc_pos, C, hC_nn, hbound⟩ :=
    exists_polytope_fourier_slab_bound hdimW_ge hF₀_poly hint_F₀ hv_W
  refine ⟨c, hc_pos, C, hC_nn, fun s ζ hζu hζv hcone hs_ne ↦ ?_⟩
  let ζ_W : (ℝ ∙ u)ᗮ := ⟨ζ, hζu⟩
  have hζ_W_orth : ζ_W ∈ (ℝ ∙ v_W)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪v, ζ⟫_ℝ = 0
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hζv
  have hcone_W : 2 * (‖ζ_W‖ + 1) ≤ c * |s| := hcone
  have hbd := hbound s ζ_W hζ_W_orth hcone_W hs_ne
  have hF₀_meas : MeasurableSet F₀ := hF₀_poly.isCompact.isClosed.measurableSet
  have hsupp_pos_meas : MeasurableSet (_root_.Convex.supportFaceSet F₀ v_W) :=
    (_root_.Convex.isCompact_supportFaceSet hF₀_poly.isCompact v_W).isClosed.measurableSet
  have hvu_neg : -v ∈ (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.neg_mem hvu
  let v_W_neg : (ℝ ∙ u)ᗮ := ⟨-v, hvu_neg⟩
  have hsupp_neg_meas : MeasurableSet (_root_.Convex.supportFaceSet F₀ v_W_neg) :=
    (_root_.Convex.isCompact_supportFaceSet hF₀_poly.isCompact v_W_neg).isClosed.measurableSet
  have hinner_φ (w : (ℝ ∙ u)ᗮ) :
      ⟪s • v + ζ, facetShift u c₀ w⟫_ℝ = ⟪s • v_W + ζ_W, w⟫_ℝ := by
    have hvu' : ⟪v, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hvu
    have hζu' : ⟪ζ, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hζu
    change ⟪s • v + ζ, c₀ • u + (w : E)⟫_ℝ = ⟪s • v + ζ, (w : E)⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, inner_add_left, real_inner_smul_left,
      hvu', hζu']
    ring
  have hI_F :
      ∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E - 1] =
        ∫ w in F₀, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v_W + ζ_W, w⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ] := by
    rw [show F = facetShift u c₀ '' F₀ from hF_eq_img.symm,
      setIntegral_image_isometry_euclideanHausdorffMeasure (Module.finrank ℝ E - 1)
        (facetShift_isometry u c₀) hF₀_meas, hdimW']
    simp_rw [hinner_φ]
  have hI_pos :
      ∫ x in _root_.Convex.supportFaceSet F v,
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 2] =
        ∫ w in _root_.Convex.supportFaceSet F₀ v_W,
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v_W + ζ_W, w⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1] := by
    have himg : facetShift u c₀ '' _root_.Convex.supportFaceSet F₀ v_W =
        _root_.Convex.supportFaceSet F v :=
      supportFaceSet_facet_preimage_eq c₀ hF_eq_img hvu
    rw [← himg, setIntegral_image_isometry_euclideanHausdorffMeasure (Module.finrank ℝ E - 2)
      (facetShift_isometry u c₀) hsupp_pos_meas, hdimW_sub]
    simp_rw [hinner_φ]
  have hI_neg :
      ∫ x in _root_.Convex.supportFaceSet F (-v),
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v + ζ, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 2] =
        ∫ w in _root_.Convex.supportFaceSet F₀ (-v_W),
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪s • v_W + ζ_W, w⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ (ℝ ∙ u)ᗮ - 1] := by
    have himg : facetShift u c₀ '' _root_.Convex.supportFaceSet F₀ v_W_neg =
        _root_.Convex.supportFaceSet F (-v) :=
      supportFaceSet_facet_preimage_eq c₀ hF_eq_img hvu_neg
    rw [show (-v_W : (ℝ ∙ u)ᗮ) = v_W_neg from rfl, ← himg,
      setIntegral_image_isometry_euclideanHausdorffMeasure (Module.finrank ℝ E - 2)
        (facetShift_isometry u c₀) hsupp_neg_meas, hdimW_sub]
    simp_rw [hinner_φ]
  rw [hI_F, hI_pos, hI_neg]
  exact hbd

end SlabBounds

/-! ### 4. Non-Vacuity Examples -/

section Examples

example :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (η : EuclideanSpace ℝ (Fin 2)),
        η ∈ (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))ᗮ →
        2 * (‖η‖ + 1) ≤ c * |t| → t ≠ 0 →
        ‖-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
          ∫ x in TauCeti.fullSimplex 2,
            Complex.exp (-(2 * Real.pi * Complex.I) *
              (⟪t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + η, x⟫_ℝ : ℂ)) ∂μHE[2] -
          ((∫ x in _root_.Convex.supportFaceSet (TauCeti.fullSimplex 2)
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
            Complex.exp (-(2 * Real.pi * Complex.I) *
              (⟪t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + η, x⟫_ℝ : ℂ)) ∂μHE[1]) -
           (∫ x in _root_.Convex.supportFaceSet (TauCeti.fullSimplex 2)
              (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
            Complex.exp (-(2 * Real.pi * Complex.I) *
              (⟪t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + η, x⟫_ℝ : ℂ)) ∂μHE[1]))‖ ≤
          C / |t| := by
  have hS : IsSimplex (TauCeti.fullSimplex 2) := by
    simpa using isSimplex_stdEuclideanSimplex 2
  simpa only [finrank_euclideanSpace_fin] using
    exists_polytope_fourier_slab_bound (by simp)
      (_root_.Convex.IsSimplex.isPolytope hS)
      hS.nonempty_interior
      (u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)

example :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ξ v : EuclideanSpace ℝ (Fin 2)), ‖v‖ = 1 →
        v ∈ (ℝ ∙ facetUnitNormal
          (_root_.Convex.IsSimplex.isPolytope
            (by simpa using isSimplex_stdEuclideanSimplex 2 :
              IsSimplex (TauCeti.fullSimplex 2)))
          (by simpa using isSimplex_stdEuclideanSimplex 2 :
            IsSimplex (TauCeti.fullSimplex 2)).nonempty_interior
          _root_.Convex.isFacet_fullSimplex_two_left)ᗮ →
        ⟪ξ, v⟫_ℝ ≠ 0 →
        ‖∫ x in _root_.Convex.supportFaceSet (TauCeti.fullSimplex 2)
            (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μHE[1]‖ ≤
          C / (2 * Real.pi * |⟪ξ, v⟫_ℝ|) := by
  have hS : IsSimplex (TauCeti.fullSimplex 2) := by
    simpa using isSimplex_stdEuclideanSimplex 2
  simpa only [finrank_euclideanSpace_fin] using
    exists_norm_integral_exp_facet_le
      (_root_.Convex.IsSimplex.isPolytope hS)
      hS.nonempty_interior
      _root_.Convex.isFacet_fullSimplex_two_left

end Examples

end PaperLib.Convex
