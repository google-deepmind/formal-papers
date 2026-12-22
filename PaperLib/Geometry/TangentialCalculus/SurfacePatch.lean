/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.TangentialCalculus.Operators
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Curved Surface Patches, Voss–Weyl Pullback, and Rectangular Conormal Flux

This module develops the intrinsic Euclidean Hausdorff surface and curve measures on `Fin 3 → ℝ`,
the Voss–Weyl coordinate pullback identity for tangential vector divergence, and 1D curve
integration and boundary conormal triple-product identities on rectangular parameter patches.

## Main declarations

* `TangentialCalculus.euclideanSurfaceMeasure`, `TangentialCalculus.euclideanCurveMeasure`:
  `2`- and `1`-dimensional Euclidean Hausdorff measures pushed forward from
  `EuclideanSpace ℝ (Fin 3)` to `Fin 3 → ℝ`.
* `TangentialCalculus.pullbackTangentialVec`, `TangentialCalculus.pullbackAreaFlux`,
  `TangentialCalculus.vecSurfaceDiv_mul_surfaceAreaElement`: Voss–Weyl coordinate divergence
  identity on regular `C²` parametric patches.
* `TangentialCalculus.integral_curve_image_eq_integral_mul_norm_deriv`,
  `TangentialCalculus.boxSideConormal`, `TangentialCalculus.boxSide_conormal_flux_eq`:
  1D curve integration and four-side outward conormal triple-product identities.
-/

@[expose] public section

open Function Matrix MeasureTheory Measure PaperLib Set WithLp
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace TangentialCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Euclidean Hausdorff surface and curve measures on `Fin 3 → ℝ` -/

section EuclideanMeasures

/-- The `2`-dimensional Euclidean Hausdorff surface measure on `Fin 3 → ℝ`, defined as the
pushforward along `WithLp.ofLp` of `μHE[2]` on `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanSurfaceMeasure : Measure (Fin 3 → ℝ) :=
  Measure.map WithLp.ofLp (μHE[2] : Measure ℝ³)

theorem euclideanSurfaceMeasure_def :
    euclideanSurfaceMeasure = Measure.map WithLp.ofLp (μHE[2] : Measure ℝ³) := rfl

/-- The `1`-dimensional Euclidean Hausdorff curve measure on `Fin 3 → ℝ`, defined as the
pushforward along `WithLp.ofLp` of `μHE[1]` on `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanCurveMeasure : Measure (Fin 3 → ℝ) :=
  Measure.map WithLp.ofLp (μHE[1] : Measure ℝ³)

theorem euclideanCurveMeasure_def :
    euclideanCurveMeasure = Measure.map WithLp.ofLp (μHE[1] : Measure ℝ³) := rfl

private lemma measurableEmbedding_ofLp3 :
    MeasurableEmbedding (WithLp.ofLp : ℝ³ → (Fin 3 → ℝ)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-- Evaluating `euclideanSurfaceMeasure` on any set `S ⊆ Fin 3 → ℝ` equals `μHE[2]` of its `L²`
image `WithLp.toLp 2 '' S` (equivalently `WithLp.ofLp ⁻¹' S`). -/
theorem euclideanSurfaceMeasure_apply (S : Set (Fin 3 → ℝ)) :
    euclideanSurfaceMeasure S = μHE[2] (WithLp.ofLp ⁻¹' S : Set ℝ³) := by
  rw [euclideanSurfaceMeasure_def, measurableEmbedding_ofLp3.map_apply]

/-- Evaluating `euclideanCurveMeasure` on any set `S ⊆ Fin 3 → ℝ` equals `μHE[1]` of
`WithLp.ofLp ⁻¹' S`. -/
theorem euclideanCurveMeasure_apply (S : Set (Fin 3 → ℝ)) :
    euclideanCurveMeasure S = μHE[1] (WithLp.ofLp ⁻¹' S : Set ℝ³) := by
  rw [euclideanCurveMeasure_def, measurableEmbedding_ofLp3.map_apply]

/-- `euclideanSurfaceMeasure` of `WithLp.ofLp '' E` equals `μHE[2] E`. -/
@[simp]
theorem euclideanSurfaceMeasure_image_ofLp (E : Set ℝ³) :
    euclideanSurfaceMeasure (WithLp.ofLp '' E) = μHE[2] E := by
  rw [euclideanSurfaceMeasure_apply, preimage_image_eq E (WithLp.ofLp_injective 2)]

/-- `euclideanCurveMeasure` of `WithLp.ofLp '' E` equals `μHE[1] E`. -/
@[simp]
theorem euclideanCurveMeasure_image_ofLp (E : Set ℝ³) :
    euclideanCurveMeasure (WithLp.ofLp '' E) = μHE[1] E := by
  rw [euclideanCurveMeasure_apply, preimage_image_eq E (WithLp.ofLp_injective 2)]

/-- Integrability on `S ⊆ Fin 3 → ℝ` with respect to `euclideanSurfaceMeasure` is equivalent to
`μHE[2]`-integrability of `x ↦ g x.ofLp` on `WithLp.ofLp ⁻¹' S`. -/
theorem integrableOn_euclideanSurfaceMeasure_iff {F : Type*} [NormedAddCommGroup F]
    {g : (Fin 3 → ℝ) → F} {S : Set (Fin 3 → ℝ)} :
    IntegrableOn g S euclideanSurfaceMeasure ↔
      IntegrableOn (fun x : ℝ³ ↦ g x.ofLp) (WithLp.ofLp ⁻¹' S) μHE[2] := by
  rw [IntegrableOn, IntegrableOn, euclideanSurfaceMeasure_def,
    measurableEmbedding_ofLp3.restrict_map, measurableEmbedding_ofLp3.integrable_map_iff]
  rfl

/-- Integrability on `S ⊆ Fin 3 → ℝ` with respect to `euclideanCurveMeasure` is equivalent to
`μHE[1]`-integrability of `x ↦ g x.ofLp` on `WithLp.ofLp ⁻¹' S`. -/
theorem integrableOn_euclideanCurveMeasure_iff {F : Type*} [NormedAddCommGroup F]
    {g : (Fin 3 → ℝ) → F} {S : Set (Fin 3 → ℝ)} :
    IntegrableOn g S euclideanCurveMeasure ↔
      IntegrableOn (fun x : ℝ³ ↦ g x.ofLp) (WithLp.ofLp ⁻¹' S) μHE[1] := by
  rw [IntegrableOn, IntegrableOn, euclideanCurveMeasure_def,
    measurableEmbedding_ofLp3.restrict_map, measurableEmbedding_ofLp3.integrable_map_iff]
  rfl

/-- Bochner set integral transport from `euclideanSurfaceMeasure` on `S ⊆ Fin 3 → ℝ` to `μHE[2]`
on `WithLp.ofLp ⁻¹' S ⊆ ℝ³`. -/
theorem setIntegral_euclideanSurfaceMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin 3 → ℝ) → F) (S : Set (Fin 3 → ℝ)) :
    ∫ x in S, g x ∂euclideanSurfaceMeasure =
      ∫ y in WithLp.ofLp ⁻¹' S, g y.ofLp ∂(μHE[2] : Measure ℝ³) := by
  rw [euclideanSurfaceMeasure_def, measurableEmbedding_ofLp3.restrict_map,
    measurableEmbedding_ofLp3.integral_map]

/-- Bochner set integral transport from `euclideanCurveMeasure` on `S ⊆ Fin 3 → ℝ` to `μHE[1]`
on `WithLp.ofLp ⁻¹' S ⊆ ℝ³`. -/
theorem setIntegral_euclideanCurveMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin 3 → ℝ) → F) (S : Set (Fin 3 → ℝ)) :
    ∫ x in S, g x ∂euclideanCurveMeasure =
      ∫ y in WithLp.ofLp ⁻¹' S, g y.ofLp ∂(μHE[1] : Measure ℝ³) := by
  rw [euclideanCurveMeasure_def, measurableEmbedding_ofLp3.restrict_map,
    measurableEmbedding_ofLp3.integral_map]

/-- Singletons have zero `μHE[1]` measure in `ℝ³`. -/
theorem euclideanHausdorffMeasure_one_singleton (x : ℝ³) :
    (μHE[1] : Measure ℝ³) ({x} : Set ℝ³) = 0 := by
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  have : NullSingletonClass (μH[(1 : ℕ)] : Measure ℝ³) :=
    Measure.nullSingletonClass_hausdorff ℝ³ (by norm_num)
  exact measure_singleton x

/-- Singletons have zero `euclideanCurveMeasure` in `Fin 3 → ℝ`. -/
theorem euclideanCurveMeasure_singleton (x : Fin 3 → ℝ) :
    euclideanCurveMeasure ({x} : Set (Fin 3 → ℝ)) = 0 := by
  have himg : ({x} : Set (Fin 3 → ℝ)) = WithLp.ofLp '' ({toLp 2 x} : Set ℝ³) := by simp
  rw [himg, euclideanCurveMeasure_image_ofLp, euclideanHausdorffMeasure_one_singleton]

/-- Any Lipschitz curve image `γ '' s` of a bounded interval `s ⊆ Set.Icc c d` has `2`-dimensional
Euclidean Hausdorff measure zero in `ℝ³`. -/
theorem euclideanHausdorffMeasure_two_image_eq_zero_of_lipschitzOnWith {K : ℝ≥0}
    {γ : ℝ → ℝ³} {s : Set ℝ} {c d : ℝ} (hs : s ⊆ Icc c d) (hγ : LipschitzOnWith K γ s) :
    (μHE[2] : Measure ℝ³) (γ '' s) = 0 := by
  have h1_fin : (μHE[1] : Measure ℝ³) (γ '' s) < ⊤ := by
    refine lt_of_le_of_lt (hγ.euclideanHausdorffMeasure_image_le 1) ?_
    have hs_fin : (μHE[1] : Measure ℝ) s < ⊤ := by
      rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real]
      exact lt_of_le_of_lt (measure_mono hs) measure_Icc_lt_top
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hs_fin
  rw [Measure.euclideanHausdorffMeasure_lt_top_iff] at h1_fin
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  rcases Measure.hausdorffMeasure_zero_or_top (show ((1 : ℕ) : ℝ) < ((2 : ℕ) : ℝ) by norm_num)
    (γ '' s) with h2 | h1_top
  · exact h2
  · exact absurd h1_top h1_fin.ne

/-- Any `C¹` curve on an open neighborhood of `Icc c d` sends any `s ⊆ Icc c d` to a set of finite
`1`-dimensional Euclidean Hausdorff measure in `ℝ³`. -/
theorem euclideanHausdorffMeasure_one_image_lt_top_of_contDiffOn {γ : ℝ → ℝ³} {U s : Set ℝ}
    {c d : ℝ} (hU : IsOpen U) (hsub : Icc c d ⊆ U) (hs : s ⊆ Icc c d) (hγ : ContDiffOn ℝ 1 γ U) :
    (μHE[1] : Measure ℝ³) (γ '' s) < ⊤ := by
  rcases le_or_gt c d with hcd | hdc
  · have hderiv_cont : ContinuousOn (fun t ↦ ‖fderiv ℝ γ t‖₊) (Icc c d) :=
      continuous_nnNorm.comp_continuousOn ((hγ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hderiv_cont
    have hdiff : ∀ t ∈ Icc c d, DifferentiableAt ℝ γ t := fun t ht ↦
      (hγ.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt one_ne_zero
    have hlip : LipschitzOnWith M γ (Icc c d) :=
      (convex_Icc c d).lipschitzOnWith_of_nnNorm_fderiv_le hdiff
        (fun t ht ↦ hM (mem_image_of_mem _ ht))
    refine lt_of_le_of_lt ((hlip.mono hs).euclideanHausdorffMeasure_image_le 1) ?_
    have hs_fin : (μHE[1] : Measure ℝ) s < ⊤ := by
      rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real]
      exact lt_of_le_of_lt (measure_mono hs) measure_Icc_lt_top
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hs_fin
  · rw [Set.subset_empty_iff.mp (hs.trans (Icc_eq_empty_of_lt hdc).subset)]
    simp

/-- Any `C¹` curve on an open neighborhood of `Icc c d` sends `Icc c d` to a `μHE[2]`-null set in
`ℝ³`. -/
theorem euclideanHausdorffMeasure_two_image_Icc_eq_zero_of_contDiffOn {γ : ℝ → ℝ³} {U : Set ℝ}
    {c d : ℝ} (hU : IsOpen U) (hsub : Icc c d ⊆ U) (hγ : ContDiffOn ℝ 1 γ U) :
    (μHE[2] : Measure ℝ³) (γ '' Icc c d) = 0 := by
  have h1_fin := euclideanHausdorffMeasure_one_image_lt_top_of_contDiffOn hU hsub Subset.rfl hγ
  rw [Measure.euclideanHausdorffMeasure_lt_top_iff] at h1_fin
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  rcases Measure.hausdorffMeasure_zero_or_top (show ((1 : ℕ) : ℝ) < ((2 : ℕ) : ℝ) by norm_num)
    (γ '' Icc c d) with h2 | h1_top
  · exact h2
  · exact absurd h1_top h1_fin.ne

end EuclideanMeasures

/-! ### 2. Voss–Weyl coordinate pullback identity on regular `C²` patches -/

section VossWeyl

/-- Contravariant tangent parameter components
`q_tan^α(r) = ∑_β I^{αβ}(r) ⟨∂_β σ(r), q(σ(r))⟩` of an ambient vector field
`q : (Fin 3 → ℝ) → (Fin 3 → ℝ)` along `σ : ℝ² → ℝ³`. -/
def pullbackTangentialVec (σ : ℝ² → ℝ³) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : ℝ²) : Fin 2 → ℝ :=
  ParametricSurface.invFirstFundForm σ r *ᵥ
    fun β : Fin 2 ↦ inner ℝ (ParametricSurface.paramTangent σ r β) (toLp 2 (q (σ r).ofLp))

theorem pullbackTangentialVec_def (σ : ℝ² → ℝ³) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : ℝ²) :
    pullbackTangentialVec σ q r =
      ParametricSurface.invFirstFundForm σ r *ᵥ
        fun β : Fin 2 ↦ inner ℝ (ParametricSurface.paramTangent σ r β) (toLp 2 (q (σ r).ofLp)) :=
  rfl

/-- Area-weighted contravariant parameter flux
`F_α(r) = surfaceAreaElement σ r * pullbackTangentialVec σ q r α`. -/
def pullbackAreaFlux (σ : ℝ² → ℝ³) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : ℝ²) : Fin 2 → ℝ :=
  fun α ↦ ParametricSurface.surfaceAreaElement σ r * pullbackTangentialVec σ q r α

theorem pullbackAreaFlux_def (σ : ℝ² → ℝ³) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : ℝ²) :
    pullbackAreaFlux σ q r =
      fun α ↦ ParametricSurface.surfaceAreaElement σ r * pullbackTangentialVec σ q r α := rfl

@[simp]
theorem pullbackAreaFlux_apply (σ : ℝ² → ℝ³) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : ℝ²) (α : Fin 2) :
    pullbackAreaFlux σ q r α =
      ParametricSurface.surfaceAreaElement σ r * pullbackTangentialVec σ q r α := rfl

private def ofLp3CLM : ℝ³ →L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private def toLp2CLM : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def toLp3CLM : (Fin 3 → ℝ) →L[ℝ] ℝ³ :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma ofLp3CLM_apply (x : ℝ³) : ofLp3CLM x = x.ofLp := rfl

private lemma toLp2CLM_apply (r : Fin 2 → ℝ) : toLp2CLM r = toLp 2 r := rfl

private lemma toLp3CLM_apply (v : Fin 3 → ℝ) : toLp3CLM v = toLp 2 v := rfl

private lemma toLp2CLM_single (α : Fin 2) :
    toLp2CLM (Pi.single α 1) = EuclideanSpace.single α 1 := by
  ext β; simp [toLp2CLM_apply, EuclideanSpace.single]

/-- Entrywise bridge identifying the `α`-th column of `paramJacobian` of `r ↦ (σ (toLp 2 r)).ofLp`
with `(ParametricSurface.paramTangent σ p α).ofLp`. -/
theorem paramJacobian_comp_toLp_ofLp {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ p) (i : Fin 3) (α : Fin 2) :
    paramJacobian (fun r : Fin 2 → ℝ ↦ (σ (toLp 2 r)).ofLp) p.ofLp i α =
      (ParametricSurface.paramTangent σ p α).ofLp i := by
  rw [paramJacobian_apply]
  let pi_i : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hfn : (fun s : Fin 2 → ℝ ↦ (σ (toLp 2 s)).ofLp i) =
      fun s ↦ pi_i (ofLp3CLM (σ (toLp2CLM s))) := rfl
  have hd : HasFDerivAt (fun s : Fin 2 → ℝ ↦ pi_i (ofLp3CLM (σ (toLp2CLM s))))
      ((pi_i.comp ofLp3CLM).comp ((fderiv ℝ σ p).comp toLp2CLM)) p.ofLp := by
    have h1 : HasFDerivAt toLp2CLM toLp2CLM p.ofLp := toLp2CLM.hasFDerivAt
    have h2 : HasFDerivAt σ (fderiv ℝ σ p) (toLp2CLM p.ofLp) := by
      simpa [toLp2CLM_apply] using hσ.hasFDerivAt
    exact (pi_i.comp ofLp3CLM).hasFDerivAt.comp p.ofLp (h2.comp p.ofLp h1)
  rw [hfn, hd.fderiv]
  simp [ContinuousLinearMap.comp_apply, toLp2CLM_single, ParametricSurface.paramTangent_def, pi_i,
    ofLp3CLM_apply]

private lemma metricTensor_paramJacobian_eq_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ p) :
    metricTensor (paramJacobian (fun r : Fin 2 → ℝ ↦ (σ (toLp 2 r)).ofLp) p.ofLp) =
      ParametricSurface.firstFundForm σ p := by
  ext α β
  rw [metricTensor_apply, ParametricSurface.firstFundForm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hcol : ∀ γ : Fin 2,
      (fun i ↦ paramJacobian (fun r : Fin 2 → ℝ ↦ (σ (toLp 2 r)).ofLp) p.ofLp i γ) =
        (ParametricSurface.paramTangent σ p γ).ofLp :=
    fun γ ↦ funext fun i ↦ paramJacobian_comp_toLp_ofLp hσ i γ
  rw [hcol α, hcol β]

private lemma isUnitNormal_unitNormal_ofLp {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross σ p ≠ 0) :
    IsUnitNormal (ParametricSurface.unitNormal σ p).ofLp := by
  rw [isUnitNormal_def]
  have h := ParametricSurface.inner_self_unitNormal_of_ne_zero hnc
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h

private lemma pullbackTangentialVec_sum_smul_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : DifferentiableAt ℝ σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0)
    (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    (∑ α : Fin 2, pullbackTangentialVec σ q p α • (ParametricSurface.paramTangent σ p α).ofLp) =
      tangentProj (ParametricSurface.unitNormal σ p).ofLp *ᵥ q (σ p).ofLp := by
  let J := paramJacobian (fun r : Fin 2 → ℝ ↦ (σ (toLp 2 r)).ofLp) p.ofLp
  have hJcol : ∀ α : Fin 2, (fun i ↦ J i α) = (ParametricSurface.paramTangent σ p α).ofLp := by
    intro α; ext i; exact paramJacobian_comp_toLp_ofLp hσ i α
  have hcross : crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1) ≠ 0 := by
    rw [hJcol 0, hJcol 1]
    intro h0
    apply hnc
    rw [ParametricSurface.normalCross_def]
    change toLp 2 (crossProduct _ _) = 0
    rw [h0]; rfl
  have hn : IsUnitNormal (ParametricSurface.unitNormal σ p).ofLp :=
    isUnitNormal_unitNormal_ofLp hnc
  have horth : ∀ α : Fin 2,
      dotProduct (fun i ↦ J i α) (ParametricSurface.unitNormal σ p).ofLp = 0 := by
    intro α
    rw [hJcol α, dotProduct_comm]
    have h := ParametricSurface.inner_paramTangent_unitNormal σ p α
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hproj := jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj_of_orth
    hcross hn (horth 0) (horth 1)
  have hG : metricTensor J = ParametricSurface.firstFundForm σ p :=
    metricTensor_paramJacobian_eq_firstFundForm hσ
  have hJTq : (fun β : Fin 2 ↦
      inner ℝ (ParametricSurface.paramTangent σ p β) (toLp 2 (q (σ p).ofLp))) =
      Jᵀ *ᵥ q (σ p).ofLp := by
    ext β
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [mulVec, dotProduct, ← hJcol β, mul_comm]
  rw [← hproj, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hG,
    ← ParametricSurface.invFirstFundForm_def, ← hJTq, ← pullbackTangentialVec_def]
  ext i
  simp [Fin.sum_univ_two, mulVec, dotProduct, ← hJcol 0, ← hJcol 1, mul_comm]

private lemma differentiableAt_paramTangent_of_contDiffAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (β : Fin 2) :
    DifferentiableAt ℝ (fun r ↦ ParametricSurface.paramTangent σ r β) p :=
  (hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single β 1)).differentiableAt

private lemma differentiableAt_firstFundForm_entry_of_contDiffAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (α β : Fin 2) :
    DifferentiableAt ℝ (fun r ↦ ParametricSurface.firstFundForm σ r α β) p :=
  (differentiableAt_paramTangent_of_contDiffAt hσ α).inner ℝ
    (differentiableAt_paramTangent_of_contDiffAt hσ β)

private lemma differentiableAt_det_firstFundForm_of_contDiffAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    DifferentiableAt ℝ (fun r ↦ (ParametricSurface.firstFundForm σ r).det) p := by
  have hdet : (fun r ↦ (ParametricSurface.firstFundForm σ r).det) =
      fun r ↦ ParametricSurface.firstFundForm σ r 0 0 * ParametricSurface.firstFundForm σ r 1 1 -
        ParametricSurface.firstFundForm σ r 0 1 * ParametricSurface.firstFundForm σ r 1 0 := by
    funext r; exact Matrix.det_fin_two _
  rw [hdet]
  exact ((differentiableAt_firstFundForm_entry_of_contDiffAt hσ 0 0).mul
    (differentiableAt_firstFundForm_entry_of_contDiffAt hσ 1 1)).sub
    ((differentiableAt_firstFundForm_entry_of_contDiffAt hσ 0 1).mul
      (differentiableAt_firstFundForm_entry_of_contDiffAt hσ 1 0))

private lemma differentiableAt_surfaceAreaElement_of_contDiffAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0) :
    DifferentiableAt ℝ (ParametricSurface.surfaceAreaElement σ) p := by
  have hdet_ne : (ParametricSurface.firstFundForm σ p).det ≠ 0 :=
    ((ParametricSurface.firstFundForm_det_pos_iff σ p).mpr hnc).ne'
  have hfn : ParametricSurface.surfaceAreaElement σ =
      fun r ↦ √((ParametricSurface.firstFundForm σ r).det) :=
    funext (ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm σ)
  rw [hfn]
  exact ((Real.hasDerivAt_sqrt hdet_ne).comp_hasFDerivAt p
    (differentiableAt_det_firstFundForm_of_contDiffAt hσ).hasFDerivAt).differentiableAt

private lemma differentiableAt_invFirstFundForm_entry_of_contDiffAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0) (α β : Fin 2) :
    DifferentiableAt ℝ (fun r ↦ ParametricSurface.invFirstFundForm σ r α β) p := by
  have hdet_ne : (ParametricSurface.firstFundForm σ p).det ≠ 0 :=
    ((ParametricSurface.firstFundForm_det_pos_iff σ p).mpr hnc).ne'
  have hdet_diff := differentiableAt_det_firstFundForm_of_contDiffAt hσ
  have hadj_diff : DifferentiableAt ℝ
      (fun r ↦ (ParametricSurface.firstFundForm σ r).adjugate α β) p :=
    Matrix.differentiableAt_adjugate_apply (ParametricSurface.firstFundForm σ) p
      (differentiableAt_firstFundForm_entry_of_contDiffAt hσ) α β
  have hfn : (fun r ↦ ParametricSurface.invFirstFundForm σ r α β) =
      fun r ↦ ((ParametricSurface.firstFundForm σ r).det)⁻¹ *
        (ParametricSurface.firstFundForm σ r).adjugate α β := by
    funext r
    rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]
  rw [hfn]
  exact (hdet_diff.fun_inv hdet_ne).mul hadj_diff

/-- Differentiability of `pullbackTangentialVec` at a `C²` regular point `p : ℝ²` when `q` is
ambiently differentiable at `(σ p).ofLp`. -/
theorem differentiableAt_pullbackTangentialVec {σ : ℝ² → ℝ³} {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0)
    (hq : DifferentiableAt ℝ q (σ p).ofLp) :
    DifferentiableAt ℝ (pullbackTangentialVec σ q) p := by
  have hσ1 : DifferentiableAt ℝ σ p := hσ.differentiableAt (by norm_num)
  have hqσ : DifferentiableAt ℝ (fun r ↦ toLp 2 (q (σ r).ofLp)) p := by
    have h1 : DifferentiableAt ℝ (fun r ↦ (σ r).ofLp) p := ofLp3CLM.differentiableAt.comp p hσ1
    have h2 : DifferentiableAt ℝ (fun r ↦ q (σ r).ofLp) p := hq.comp p h1
    exact toLp3CLM.differentiableAt.comp p h2
  rw [differentiableAt_pi]
  intro α
  have hfn : (fun r ↦ pullbackTangentialVec σ q r α) =
      fun r ↦ ∑ β : Fin 2, ParametricSurface.invFirstFundForm σ r α β *
        inner ℝ (ParametricSurface.paramTangent σ r β) (toLp 2 (q (σ r).ofLp)) := by
    funext r; simp [pullbackTangentialVec_def, mulVec, dotProduct]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun β _ ↦
    (differentiableAt_invFirstFundForm_entry_of_contDiffAt hσ hnc α β).mul
      ((differentiableAt_paramTangent_of_contDiffAt hσ β).inner ℝ hqσ)

/-- Differentiability of the coordinate-space area flux `r ↦ pullbackAreaFlux σ q (toLp 2 r)` at
`p.ofLp` when `σ` is `C²` and regular at `p` and `q` is differentiable at `(σ p).ofLp`. -/
theorem differentiableAt_pullbackAreaFlux_comp_toLp {σ : ℝ² → ℝ³} {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0)
    (hq : DifferentiableAt ℝ q (σ p).ofLp) :
    DifferentiableAt ℝ (fun r : Fin 2 → ℝ ↦ pullbackAreaFlux σ q (toLp 2 r)) p.ofLp := by
  have hflux : DifferentiableAt ℝ (pullbackAreaFlux σ q) p := by
    rw [differentiableAt_pi]
    intro α
    exact (differentiableAt_surfaceAreaElement_of_contDiffAt hσ hnc).mul
      (differentiableAt_pi.mp (differentiableAt_pullbackTangentialVec hσ hnc hq) α)
  have hp : toLp2CLM p.ofLp = p := by simp [toLp2CLM_apply]
  have hcomp := (hp ▸ hflux).comp p.ofLp toLp2CLM.differentiableAt
  exact hcomp

private lemma partialDeriv_areaElement_eq_christoffel_trace {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0) (α : Fin 2) :
    Curvilinear.partialDeriv α (ParametricSurface.areaElement σ) p =
      ParametricSurface.areaElement σ p *
        ∑ β : Fin 2, ParametricSurface.christoffelSecond σ p β α β := by
  let e : ℝ² := EuclideanSpace.single α 1
  let γ : ℝ → ℝ² := fun t ↦ p + t • e
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hd1 := ParametricSurface.hasDerivAt_areaElement_comp hγ0 hγ hσ hnc
  have hd2 := ParametricSurface.hasDerivAt_areaElement_comp_eq_sum_partialDeriv hγ0 hγ hσ hnc
  have heq := hd2.unique hd1
  have he_lhs :
      (∑ l : Fin 2, Curvilinear.partialDeriv l (ParametricSurface.areaElement σ) p * e l) =
        Curvilinear.partialDeriv α (ParametricSurface.areaElement σ) p := by
    simp [e, PiLp.single_apply]
  have he_rhs : (∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
      ParametricSurface.invFirstFundForm σ p a b *
        Curvilinear.partialDeriv l (fun q ↦ ParametricSurface.firstFundForm σ q b a) p * e l) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        ParametricSurface.invFirstFundForm σ p a b *
          Curvilinear.partialDeriv α (fun q ↦ ParametricSurface.firstFundForm σ q b a) p := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [e, PiLp.single_apply]
  rw [he_lhs, he_rhs] at heq
  rw [heq]
  have hsymm_inv := ParametricSurface.invFirstFundForm_isSymm σ p
  have hchrist :
      (∑ a : Fin 2, ∑ b : Fin 2,
        ParametricSurface.invFirstFundForm σ p a b *
          Curvilinear.partialDeriv α (fun q ↦ ParametricSurface.firstFundForm σ q b a) p) =
      2 * ∑ β : Fin 2, ParametricSurface.christoffelSecond σ p β α β := by
    simp_rw [ParametricSurface.partialDeriv_firstFundForm_eq hσ α, mul_add, Finset.sum_add_distrib]
    have h1 :
        (∑ a : Fin 2, ∑ b : Fin 2,
          ParametricSurface.invFirstFundForm σ p a b *
            ParametricSurface.christoffelFirst σ p b α a) =
        ∑ β : Fin 2, ParametricSurface.christoffelSecond σ p β α β := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [ParametricSurface.christoffelSecond_def]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(hsymm_inv.apply b a).symm, ParametricSurface.christoffelFirst_comm hσ b α a]
    have h2 :
        (∑ a : Fin 2, ∑ b : Fin 2,
          ParametricSurface.invFirstFundForm σ p a b *
            ParametricSurface.christoffelFirst σ p a α b) =
        ∑ β : Fin 2, ParametricSurface.christoffelSecond σ p β α β := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [ParametricSurface.christoffelSecond_def]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [ParametricSurface.christoffelFirst_comm hσ β α b]
    rw [h1, h2, two_mul]
  rw [hchrist]
  ring

private lemma fderiv_comp_toLp_single (g : ℝ² → ℝ) (p : ℝ²) (α : Fin 2)
    (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun r : Fin 2 → ℝ ↦ g (toLp 2 r)) p.ofLp (Pi.single α 1) =
      Curvilinear.partialDeriv α g p := by
  have hp : toLp2CLM p.ofLp = p := by simp [toLp2CLM_apply]
  have hd : HasFDerivAt (fun r : Fin 2 → ℝ ↦ g (toLp2CLM r))
      ((fderiv ℝ g p).comp toLp2CLM) p.ofLp :=
    (hp ▸ hg.hasFDerivAt).comp p.ofLp toLp2CLM.hasFDerivAt
  change fderiv ℝ (fun r : Fin 2 → ℝ ↦ g (toLp2CLM r)) p.ofLp (Pi.single α 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, toLp2CLM_single,
    Curvilinear.partialDeriv_eq_fderiv]

private lemma paramGrad_pullback_tangent_inner {σ : ℝ² → ℝ³}
    {q qTanAmb : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0)
    (hq : DifferentiableAt ℝ q (σ p).ofLp)
    (hqTan_pull_ev : (fun r : ℝ² ↦ qTanAmb (σ r).ofLp) =ᶠ[𝓝 p]
      fun r : ℝ² ↦ ∑ β : Fin 2,
        pullbackTangentialVec σ q r β • (ParametricSurface.paramTangent σ r β).ofLp)
    (α γ : Fin 2) :
    (∑ i : Fin 3, (ParametricSurface.paramTangent σ p α).ofLp i *
      paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp γ) =
    ∑ β : Fin 2,
      (Curvilinear.partialDeriv γ (fun r ↦ pullbackTangentialVec σ q r β) p *
          ParametricSurface.firstFundForm σ p α β +
        pullbackTangentialVec σ q p β * ParametricSurface.christoffelFirst σ p γ β α) := by
  let vPull : ℝ² → Fin 2 → ℝ := pullbackTangentialVec σ q
  have hvPull_diff : ∀ β : Fin 2, DifferentiableAt ℝ (fun r ↦ vPull r β) p :=
    fun β ↦ differentiableAt_pi.mp (differentiableAt_pullbackTangentialVec hσ hnc hq) β
  have htan_coord_diff : ∀ β : Fin 2, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun r ↦ (ParametricSurface.paramTangent σ r β).ofLp i) p := fun β i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp ofLp3CLM).differentiableAt.comp p
      (differentiableAt_paramTangent_of_contDiffAt hσ β)
  have hpGrad : ∀ i : Fin 3,
      paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp γ =
        ∑ β : Fin 2,
          (Curvilinear.partialDeriv γ (fun r ↦ vPull r β) p *
              (ParametricSurface.paramTangent σ p β).ofLp i +
            vPull p β * (ParametricSurface.paramSecondDeriv σ p γ β).ofLp i) := by
    intro i; rw [paramGrad_apply]
    have hev_s : (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) =ᶠ[𝓝 p.ofLp]
        fun s : Fin 2 → ℝ ↦ ∑ β : Fin 2,
          vPull (toLp 2 s) β * (ParametricSurface.paramTangent σ (toLp 2 s) β).ofLp i := by
      have hp_eq : toLp2CLM p.ofLp = p := by simp [toLp2CLM_apply]
      filter_upwards [toLp2CLM.continuous.continuousAt.eventually (hp_eq ▸ hqTan_pull_ev)] with s hs
      simpa only [toLp2CLM_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vPull] using
        congrFun hs i
    rw [hev_s.fderiv_eq, fderiv_comp_toLp_single
      (fun r : ℝ² ↦ ∑ β : Fin 2, vPull r β * (ParametricSurface.paramTangent σ r β).ofLp i) p γ
      (DifferentiableAt.fun_sum fun β _ ↦ (hvPull_diff β).fun_mul (htan_coord_diff β i))]
    have hsum_pd :
        Curvilinear.partialDeriv γ
            (fun r : ℝ² ↦ ∑ β : Fin 2, vPull r β * (ParametricSurface.paramTangent σ r β).ofLp i)
            p =
          ∑ β : Fin 2, Curvilinear.partialDeriv γ
            (fun r ↦ vPull r β * (ParametricSurface.paramTangent σ r β).ofLp i) p := by
      simp_rw [Fin.sum_univ_two]
      exact Curvilinear.partialDeriv_add
        ((hvPull_diff 0).fun_mul (htan_coord_diff 0 i))
        ((hvPull_diff 1).fun_mul (htan_coord_diff 1 i)) γ
    rw [hsum_pd]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Curvilinear.partialDeriv_mul (hvPull_diff β) (htan_coord_diff β i) γ]; congr 2
    rw [Curvilinear.partialDeriv_eq_fderiv]
    let pi_i : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hd_pt : HasFDerivAt
        (fun r : ℝ² ↦ (pi_i.comp ofLp3CLM) (ParametricSurface.paramTangent σ r β))
        ((pi_i.comp ofLp3CLM).comp
          (fderiv ℝ (fun r ↦ ParametricSurface.paramTangent σ r β) p)) p :=
      (pi_i.comp ofLp3CLM).hasFDerivAt.comp p
        (differentiableAt_paramTangent_of_contDiffAt hσ β).hasFDerivAt
    change fderiv ℝ (fun r ↦ (pi_i.comp ofLp3CLM) (ParametricSurface.paramTangent σ r β)) p
      (EuclideanSpace.single γ 1) = _
    rw [hd_pt.fderiv, ContinuousLinearMap.comp_apply, ← ParametricSurface.paramSecondDeriv_def]
    rfl
  simp_rw [hpGrad, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [mul_add]; rw [Finset.sum_add_distrib]; congr 1
  · have hI : ParametricSurface.firstFundForm σ p α β =
        ∑ i : Fin 3, (ParametricSurface.paramTangent σ p α).ofLp i *
          (ParametricSurface.paramTangent σ p β).ofLp i := by
      rw [ParametricSurface.firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]; simp [dotProduct, mul_comm]
    rw [hI, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hC : ParametricSurface.christoffelFirst σ p γ β α =
        ∑ i : Fin 3, (ParametricSurface.paramTangent σ p α).ofLp i *
          (ParametricSurface.paramSecondDeriv σ p γ β).ofLp i := by
      rw [ParametricSurface.christoffelFirst_def, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]; simp [dotProduct, mul_comm]
    rw [hC, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecSurfaceDiv_tangent_eq_christoffel {σ : ℝ² → ℝ³}
    {nField q qTanAmb : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0)
    (hn_unit : IsUnitNormal (nField (σ p).ofLp))
    (hnp_eq : nField (σ p).ofLp = (ParametricSurface.unitNormal σ p).ofLp)
    (hq : DifferentiableAt ℝ q (σ p).ofLp) (hqTan_diff : DifferentiableAt ℝ qTanAmb (σ p).ofLp)
    (hqTan_pull_ev : (fun r : ℝ² ↦ qTanAmb (σ r).ofLp) =ᶠ[𝓝 p]
      fun r : ℝ² ↦ ∑ β : Fin 2,
        pullbackTangentialVec σ q r β • (ParametricSurface.paramTangent σ r β).ofLp) :
    vecSurfaceDiv (nField (σ p).ofLp) qTanAmb (σ p).ofLp =
      (∑ α : Fin 2, Curvilinear.partialDeriv α (fun r ↦ pullbackTangentialVec σ q r α) p) +
        ∑ α : Fin 2, pullbackTangentialVec σ q p α *
          ∑ β : Fin 2, ParametricSurface.christoffelSecond σ p β α β := by
  have hσ1 : DifferentiableAt ℝ σ p := hσ.differentiableAt (by norm_num)
  let Jp := paramJacobian (fun r : Fin 2 → ℝ ↦ (σ (toLp 2 r)).ofLp) p.ofLp
  have hJcol : ∀ α : Fin 2, (fun i ↦ Jp i α) = (ParametricSurface.paramTangent σ p α).ofLp :=
    fun α ↦ funext fun i ↦ paramJacobian_comp_toLp_ofLp hσ1 i α
  have hcross : crossProduct (fun i ↦ Jp i 0) (fun i ↦ Jp i 1) ≠ 0 := by
    rw [hJcol 0, hJcol 1]; intro h0; apply hnc
    rw [ParametricSurface.normalCross_def]; change toLp 2 (crossProduct _ _) = 0; rw [h0]; rfl
  have horth_Jp : ∀ α : Fin 2, dotProduct (fun i ↦ Jp i α) (nField (σ p).ofLp) = 0 := fun α ↦ by
    rw [hJcol α, hnp_eq, dotProduct_comm]
    have h := ParametricSurface.inner_paramTangent_unitNormal σ p α
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hσ_coord_diff : DifferentiableAt ℝ (fun r : Fin 2 → ℝ ↦ (σ (toLp 2 r)).ofLp) p.ofLp := by
    have hp : toLp2CLM p.ofLp = p := by simp [toLp2CLM_apply]
    exact ofLp3CLM.differentiableAt.comp p.ofLp ((hp ▸ hσ1).comp p.ofLp toLp2CLM.differentiableAt)
  rw [vecSurfaceDiv_eq_sum_scalarTangentialGrad]
  have hcomp_grad : ∀ i : Fin 3,
      scalarTangentialGrad (nField (σ p).ofLp) (fun y ↦ qTanAmb y i) (σ p).ofLp i =
        (Jp *ᵥ ((metricTensor Jp)⁻¹ *ᵥ
          paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp)) i := fun i ↦ by
    have heq := explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad
      (differentiableAt_pi.mp hqTan_diff i) hσ_coord_diff hcross hn_unit (horth_Jp 0) (horth_Jp 1)
    rw [← heq, explicitScalarTangentialGrad_def]; rfl
  simp_rw [hcomp_grad]
  have htrace :
      (∑ i : Fin 3,
        (Jp *ᵥ ((metricTensor Jp)⁻¹ *ᵥ
          paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp)) i) =
      ∑ α : Fin 2, ∑ γ : Fin 2,
        ParametricSurface.invFirstFundForm σ p α γ *
          ∑ i : Fin 3, (ParametricSurface.paramTangent σ p α).ofLp i *
            paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp γ := by
    rw [metricTensor_paramJacobian_eq_firstFundForm hσ1, ← ParametricSurface.invFirstFundForm_def]
    simp only [mulVec, dotProduct]
    calc (∑ i : Fin 3, ∑ α : Fin 2, Jp i α *
            ∑ γ : Fin 2, ParametricSurface.invFirstFundForm σ p α γ *
              paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp γ)
        = ∑ α : Fin 2, ∑ i : Fin 3, ∑ γ : Fin 2,
            ParametricSurface.invFirstFundForm σ p α γ *
              (Jp i α *
                paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp γ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ α : Fin 2, ∑ γ : Fin 2,
            ParametricSurface.invFirstFundForm σ p α γ *
              ∑ i : Fin 3, (ParametricSurface.paramTangent σ p α).ofLp i *
                paramGrad (fun s : Fin 2 → ℝ ↦ qTanAmb (σ (toLp 2 s)).ofLp i) p.ofLp γ := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← hJcol α]
  rw [htrace]
  simp_rw [paramGrad_pullback_tangent_inner hσ hnc hq hqTan_pull_ev]
  have hinvI := ParametricSurface.invFirstFundForm_mul_firstFundForm hnc
  have hs01 : ParametricSurface.invFirstFundForm σ p 0 1 =
      ParametricSurface.invFirstFundForm σ p 1 0 :=
    (ParametricSurface.invFirstFundForm_isSymm σ p).apply 1 0
  let vPull : ℝ² → Fin 2 → ℝ := pullbackTangentialVec σ q
  have hpart1 :
      (∑ α : Fin 2, ∑ γ : Fin 2, ParametricSurface.invFirstFundForm σ p α γ *
        ∑ β : Fin 2, Curvilinear.partialDeriv γ (fun r ↦ vPull r β) p *
          ParametricSurface.firstFundForm σ p α β) =
      ∑ α : Fin 2, Curvilinear.partialDeriv α (fun r ↦ vPull r α) p := by
    have hmul00 := congrFun (congrFun hinvI 0) 0
    have hmul01 := congrFun (congrFun hinvI 0) 1
    have hmul10 := congrFun (congrFun hinvI 1) 0
    have hmul11 := congrFun (congrFun hinvI 1) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, ite_true, ite_false] at hmul00 hmul01 hmul10 hmul11 ⊢
    rw [hs01] at hmul00 hmul01 ⊢
    linear_combination
      Curvilinear.partialDeriv 0 (fun r ↦ vPull r 0) p * hmul00 +
        Curvilinear.partialDeriv 0 (fun r ↦ vPull r 1) p * hmul01 +
        Curvilinear.partialDeriv 1 (fun r ↦ vPull r 0) p * hmul10 +
        Curvilinear.partialDeriv 1 (fun r ↦ vPull r 1) p * hmul11
  have hpart2 :
      (∑ α : Fin 2, ∑ γ : Fin 2, ParametricSurface.invFirstFundForm σ p α γ *
        ∑ β : Fin 2, vPull p β * ParametricSurface.christoffelFirst σ p γ β α) =
      ∑ β : Fin 2, vPull p β *
        ∑ γ : Fin 2, ParametricSurface.christoffelSecond σ p γ β γ := by
    simp only [ParametricSurface.christoffelSecond_def, Fin.sum_univ_two, Fin.isValue]
    rw [hs01, ParametricSurface.christoffelFirst_comm hσ 0 1 0,
      ParametricSurface.christoffelFirst_comm hσ 0 1 1]
    ring
  simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  rw [hpart1, hpart2]

/-- **Voss–Weyl coordinate pullback identity for tangential divergence**: at a `C²` regular point
`p : ℝ²` where `nField` is differentiable at `(σ p).ofLp` and agrees with `unitNormal σ` along `σ`
near `p`, and `q` is differentiable at `(σ p).ofLp`,
`(div_Γ q)(σ p) * surfaceAreaElement σ p =
  (κ(σ p) * (q(σ p) ⬝ᵥ n(σ p))) * surfaceAreaElement σ p +
  ∑_α ∂_α (pullbackAreaFlux σ q ∘ toLp 2)(p) α`. -/
theorem vecSurfaceDiv_mul_surfaceAreaElement {σ : ℝ² → ℝ³}
    {nField q : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : ParametricSurface.normalCross σ p ≠ 0)
    (hn_diff : DifferentiableAt ℝ nField (σ p).ofLp)
    (hn_eq : (fun r ↦ nField (σ r).ofLp) =ᶠ[𝓝 p] fun r ↦ (ParametricSurface.unitNormal σ r).ofLp)
    (hq : DifferentiableAt ℝ q (σ p).ofLp) :
    vecSurfaceDiv (nField (σ p).ofLp) q (σ p).ofLp * ParametricSurface.surfaceAreaElement σ p =
      (meanCurvature nField (σ p).ofLp * dotProduct (q (σ p).ofLp) (nField (σ p).ofLp)) *
          ParametricSurface.surfaceAreaElement σ p +
        ∑ α : Fin 2,
          fderiv ℝ (fun r : Fin 2 → ℝ ↦ pullbackAreaFlux σ q (toLp 2 r) α)
            p.ofLp (Pi.single α 1) := by
  have hnp_eq : nField (σ p).ofLp = (ParametricSurface.unitNormal σ p).ofLp := hn_eq.self_of_nhds
  have hn_unit : IsUnitNormal (nField (σ p).ofLp) := by
    rw [hnp_eq]; exact isUnitNormal_unitNormal_ofLp hnc
  let qTanAmb : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ tangentProj (nField y) *ᵥ q y
  let qNormAmb : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct (q y) (nField y)
  have hqTan_diff : DifferentiableAt ℝ qTanAmb (σ p).ofLp := by
    rw [differentiableAt_pi]; intro i
    have hrow : (fun y ↦ qTanAmb y i) =
        fun y ↦ ∑ j : Fin 3, tangentProj (nField y) i j * q y j := funext fun _ ↦ rfl
    rw [hrow]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (((differentiableAt_const _).sub
      ((differentiableAt_pi.mp hn_diff i).mul (differentiableAt_pi.mp hn_diff j)))).mul
      (differentiableAt_pi.mp hq j)
  have hqNorm_diff : DifferentiableAt ℝ qNormAmb (σ p).ofLp :=
    DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.mp hq i).mul (differentiableAt_pi.mp hn_diff i)
  have hq_split : q = fun y ↦ qTanAmb y + qNormAmb y • nField y := funext fun y ↦ by
    dsimp only [qTanAmb, qNormAmb]
    rw [tangentProj_mulVec, dotProduct_comm (nField y) (q y), sub_add_cancel]
  have hdiv_norm : vecSurfaceDiv (nField (σ p).ofLp) (fun y ↦ qNormAmb y • nField y) (σ p).ofLp =
      meanCurvature nField (σ p).ofLp * dotProduct (q (σ p).ofLp) (nField (σ p).ofLp) := by
    rw [vecSurfaceDiv_scalar_mul (nField (σ p).ofLp) hqNorm_diff hn_diff]
    have horth : dotProduct (scalarTangentialGrad (nField (σ p).ofLp) qNormAmb (σ p).ofLp)
        (nField (σ p).ofLp) = 0 := by
      rw [dotProduct_comm]; exact isTangentialVec_scalarTangentialGrad hn_unit qNormAmb (σ p).ofLp
    rw [horth, zero_add, ← meanCurvature_eq_vecSurfaceDiv, mul_comm]
  have hdiv_split : vecSurfaceDiv (nField (σ p).ofLp) q (σ p).ofLp =
      vecSurfaceDiv (nField (σ p).ofLp) qTanAmb (σ p).ofLp +
        meanCurvature nField (σ p).ofLp * dotProduct (q (σ p).ofLp) (nField (σ p).ofLp) := by
    conv_lhs => rw [hq_split]
    rw [vecSurfaceDiv_add (nField (σ p).ofLp) hqTan_diff (hqNorm_diff.fun_smul hn_diff), hdiv_norm]
  have hnc_ev : ∀ᶠ r in 𝓝 p, ParametricSurface.normalCross σ r ≠ 0 :=
    ((differentiableAt_surfaceAreaElement_of_contDiffAt hσ hnc).continuousAt.eventually_ne
      ((ParametricSurface.surfaceAreaElement_ne_zero_iff σ p).mpr hnc)).mono fun r hr ↦
      (ParametricSurface.surfaceAreaElement_ne_zero_iff σ r).mp hr
  have hσ1_ev : ∀ᶠ r in 𝓝 p, DifferentiableAt ℝ σ r :=
    (hσ.eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
  have hqTan_pull_ev :
      (fun r : ℝ² ↦ qTanAmb (σ r).ofLp) =ᶠ[𝓝 p]
        fun r : ℝ² ↦ ∑ β : Fin 2,
          pullbackTangentialVec σ q r β • (ParametricSurface.paramTangent σ r β).ofLp := by
    filter_upwards [hn_eq, hnc_ev, hσ1_ev] with r hnr hncr hσr
    dsimp only [qTanAmb]
    rw [hnr, ← pullbackTangentialVec_sum_smul_paramTangent hσr hncr q]
  have hdiv_tan :=
    vecSurfaceDiv_tangent_eq_christoffel hσ hnc hn_unit hnp_eq hq hqTan_diff hqTan_pull_ev
  have hflux_div :
      (∑ α : Fin 2,
        fderiv ℝ (fun r : Fin 2 → ℝ ↦ pullbackAreaFlux σ q (toLp 2 r) α)
          p.ofLp (Pi.single α 1)) =
      vecSurfaceDiv (nField (σ p).ofLp) qTanAmb (σ p).ofLp *
        ParametricSurface.surfaceAreaElement σ p := by
    have harea_eq : ParametricSurface.surfaceAreaElement σ = ParametricSurface.areaElement σ :=
      funext fun r ↦ by
        rw [ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm,
          ParametricSurface.areaElement_def]
    have harea_diff := differentiableAt_surfaceAreaElement_of_contDiffAt hσ hnc
    have hv_diff : ∀ α : Fin 2, DifferentiableAt ℝ (fun r ↦ pullbackTangentialVec σ q r α) p :=
      fun α ↦ differentiableAt_pi.mp (differentiableAt_pullbackTangentialVec hσ hnc hq) α
    have hterm : ∀ α : Fin 2,
        fderiv ℝ (fun r : Fin 2 → ℝ ↦ pullbackAreaFlux σ q (toLp 2 r) α) p.ofLp (Pi.single α 1) =
          ParametricSurface.surfaceAreaElement σ p *
              Curvilinear.partialDeriv α (fun r ↦ pullbackTangentialVec σ q r α) p +
            ParametricSurface.surfaceAreaElement σ p *
              (pullbackTangentialVec σ q p α *
                ∑ β : Fin 2, ParametricSurface.christoffelSecond σ p β α β) := fun α ↦ by
      rw [fderiv_comp_toLp_single (fun r ↦ pullbackAreaFlux σ q r α) p α
        (harea_diff.mul (hv_diff α))]
      change Curvilinear.partialDeriv α
        (fun r ↦ ParametricSurface.surfaceAreaElement σ r * pullbackTangentialVec σ q r α) p = _
      rw [Curvilinear.partialDeriv_mul harea_diff (hv_diff α) α, harea_eq,
        partialDeriv_areaElement_eq_christoffel_trace hσ hnc α]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdiv_tan]; ring
  rw [hdiv_split, add_mul, hflux_div, add_comm]

end VossWeyl

/-! ### 3. 1D `μHE[1]` curve integration and rectangular boundary conormal flux identities -/

section CurveAndBoxFlux

private lemma injective_fderiv_curve_of_deriv_ne_zero {γ : ℝ → ℝ³} {t : ℝ} (h : deriv γ t ≠ 0) :
    Injective (fderiv ℝ γ t) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h1 : fderiv ℝ γ t c = c • deriv γ t := by simp
  rw [h1] at hc
  exact (smul_eq_zero.mp hc).resolve_right h

private lemma normDet_fderiv_curve_eq_norm_deriv (γ : ℝ → ℝ³) (t : ℝ) :
    (fderiv ℝ γ t : ℝ →ₗ[ℝ] ℝ³).normDet = ‖deriv γ t‖ := by
  rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe, fderiv_apply_one_eq_deriv]

/-- **1D Bochner curve integral pullback formula**: for an injective regular curve `γ : ℝ → ℝ³` on
a measurable set `E ⊆ ℝ`, integrating `g : ℝ³ → ℝ` over `γ '' E` with respect to `μHE[1]` equals
`∫ t in E, g (γ t) * ‖deriv γ t‖`. -/
theorem integral_curve_image_eq_integral_mul_norm_deriv {γ : ℝ → ℝ³} {E : Set ℝ}
    (hE : MeasurableSet E) (hd : ∀ t ∈ E, DifferentiableAt ℝ γ t)
    (hreg : ∀ t ∈ E, deriv γ t ≠ 0) (hinj : InjOn γ E) (g : ℝ³ → ℝ) :
    ∫ y in γ '' E, g y ∂(μHE[1] : Measure ℝ³) = ∫ t in E, g (γ t) * ‖deriv γ t‖ := by
  have h := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hE hd
    (fun t ht ↦ injective_fderiv_curve_of_deriv_ne_zero (hreg t ht)) hinj g
  rw [Module.finrank_self] at h
  simpa only [normDet_fderiv_curve_eq_norm_deriv, smul_eq_mul, mul_comm] using h

/-- **1D Bochner curve integrability criterion**: `g : ℝ³ → ℝ` is `μHE[1]`-integrable on `γ '' E`
iff `t ↦ g (γ t) * ‖deriv γ t‖` is Lebesgue-integrable on `E`. -/
theorem integrableOn_curve_image_iff_integrableOn_mul_norm_deriv {γ : ℝ → ℝ³} {E : Set ℝ}
    (hE : MeasurableSet E) (hd : ∀ t ∈ E, DifferentiableAt ℝ γ t)
    (hreg : ∀ t ∈ E, deriv γ t ≠ 0) (hinj : InjOn γ E) (g : ℝ³ → ℝ) :
    IntegrableOn g (γ '' E) (μHE[1] : Measure ℝ³) ↔
      IntegrableOn (fun t ↦ g (γ t) * ‖deriv γ t‖) E := by
  have h := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul hE hd
    (fun t ht ↦ injective_fderiv_curve_of_deriv_ne_zero (hreg t ht)) hinj g
  rw [Module.finrank_self] at h
  simpa only [normDet_fderiv_curve_eq_norm_deriv, smul_eq_mul, mul_comm] using h

/-- Open parameter rectangle `Ioo (a 0) (b 0) × Ioo (a 1) (b 1)` in `ℝ²`. -/
def openParamBox (a b : Fin 2 → ℝ) : Set ℝ² :=
  {ξ : ℝ² | ξ 0 ∈ Ioo (a 0) (b 0) ∧ ξ 1 ∈ Ioo (a 1) (b 1)}

/-- Closed parameter rectangle `Icc (a 0) (b 0) × Icc (a 1) (b 1)` in `ℝ²`. -/
def closedParamBox (a b : Fin 2 → ℝ) : Set ℝ² :=
  {ξ : ℝ² | ξ 0 ∈ Icc (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)}

theorem openParamBox_def (a b : Fin 2 → ℝ) :
    openParamBox a b = {ξ : ℝ² | ξ 0 ∈ Ioo (a 0) (b 0) ∧ ξ 1 ∈ Ioo (a 1) (b 1)} := rfl

theorem closedParamBox_def (a b : Fin 2 → ℝ) :
    closedParamBox a b = {ξ : ℝ² | ξ 0 ∈ Icc (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} := rfl

theorem openParamBox_subset_closedParamBox (a b : Fin 2 → ℝ) :
    openParamBox a b ⊆ closedParamBox a b :=
  fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

theorem isOpen_openParamBox (a b : Fin 2 → ℝ) : IsOpen (openParamBox a b) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

theorem isCompact_closedParamBox (a b : Fin 2 → ℝ) : IsCompact (closedParamBox a b) := by
  let e : (Fin 2 → ℝ) ≃ₜ ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph
  have heq : closedParamBox a b = e '' Icc a b := by
    ext ξ; constructor
    · intro hξ
      refine ⟨ξ.ofLp, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
      · fin_cases i <;> [exact hξ.1.1; exact hξ.2.1]
      · fin_cases i <;> [exact hξ.1.2; exact hξ.2.2]
      · simp [e]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨hr.1 0, hr.2 0⟩, ⟨hr.1 1, hr.2 1⟩⟩
  rw [heq]
  exact isCompact_Icc.image e.continuous

theorem measurableSet_openParamBox (a b : Fin 2 → ℝ) : MeasurableSet (openParamBox a b) :=
  (isOpen_openParamBox a b).measurableSet

theorem measurableSet_closedParamBox (a b : Fin 2 → ℝ) : MeasurableSet (closedParamBox a b) :=
  (isCompact_closedParamBox a b).isClosed.measurableSet

@[simp]
theorem mem_openParamBox_iff (a b : Fin 2 → ℝ) (ξ : ℝ²) :
    ξ ∈ openParamBox a b ↔ ξ 0 ∈ Ioo (a 0) (b 0) ∧ ξ 1 ∈ Ioo (a 1) (b 1) := Iff.rfl

@[simp]
theorem mem_closedParamBox_iff (a b : Fin 2 → ℝ) (ξ : ℝ²) :
    ξ ∈ closedParamBox a b ↔ ξ 0 ∈ Icc (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1) := Iff.rfl

/-- For nondegenerate bounds `a 0 < b 0` and `a 1 < b 1`, `openParamBox a b` is nonempty. -/
theorem nonempty_openParamBox {a b : Fin 2 → ℝ} (hlt : ∀ α, a α < b α) :
    (openParamBox a b).Nonempty := by
  refine ⟨toLp 2 ![(a 0 + b 0) / 2, (a 1 + b 1) / 2], ?_⟩
  simp only [mem_openParamBox_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mem_Ioo]
  exact ⟨⟨by linarith [hlt 0], by linarith [hlt 0]⟩, ⟨by linarith [hlt 1], by linarith [hlt 1]⟩⟩

/-- For nondegenerate bounds `a 0 < b 0` and `a 1 < b 1`, the closure of `openParamBox a b` is
`closedParamBox a b`. -/
theorem closure_openParamBox_eq_closedParamBox {a b : Fin 2 → ℝ} (hlt : ∀ α, a α < b α) :
    closure (openParamBox a b) = closedParamBox a b := by
  let e : (Fin 2 → ℝ) ≃ₜ ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph
  have hopen : openParamBox a b = e '' (Set.pi univ fun α : Fin 2 ↦ Ioo (a α) (b α)) := by
    ext ξ; constructor
    · intro hξ
      refine ⟨ξ.ofLp, fun α _ ↦ ?_, by simp [e]⟩
      fin_cases α <;> [exact hξ.1; exact hξ.2]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr 0 trivial, hr 1 trivial⟩
  have hclosed : closedParamBox a b = e '' (Set.pi univ fun α : Fin 2 ↦ Icc (a α) (b α)) := by
    ext ξ; constructor
    · intro hξ
      refine ⟨ξ.ofLp, fun α _ ↦ ?_, by simp [e]⟩
      fin_cases α <;> [exact hξ.1; exact hξ.2]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr 0 trivial, hr 1 trivial⟩
  rw [hopen, hclosed, ← e.image_closure, closure_pi_set]
  congr 1; ext r
  simp [closure_Ioo (hlt _).ne]

/-- Under a `C¹` map `σ : ℝ² → ℝ³` on an open set `U ⊇ closedParamBox a b`, the image of
`openParamBox a b` agrees `μHE[2]`-almost everywhere with the image of `closedParamBox a b`
(the four boundary edge curves are `μHE[2]`-null). -/
theorem image_openParamBox_ae_eq_closedParamBox {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hle : a ≤ b) :
    (σ '' openParamBox a b : Set ℝ³) =ᵐ[μHE[2]] (σ '' closedParamBox a b : Set ℝ³) := by
  have hsub_img : σ '' openParamBox a b ⊆ σ '' closedParamBox a b :=
    image_mono (openParamBox_subset_closedParamBox a b)
  -- Helper: any affine slice curve t ↦ p₀ + t • d inside U on Icc c d has μHE[2] image 0
  have hslice_null : ∀ (p₀ d : ℝ²) (c₁ c₂ : ℝ),
      (∀ t ∈ Icc c₁ c₂, p₀ + t • d ∈ U) →
      (μHE[2] : Measure ℝ³) ((fun t : ℝ ↦ σ (p₀ + t • d)) '' Icc c₁ c₂) = 0 := by
    intro p₀ d c₁ c₂ hmem
    let L : ℝ → ℝ² := fun t ↦ p₀ + t • d
    have hL_cont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hL_smooth : ContDiff ℝ 1 L :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    let V : Set ℝ := L ⁻¹' U
    have hV_open : IsOpen V := hU.preimage hL_cont
    have hV_sub : Icc c₁ c₂ ⊆ V := hmem
    have hγ_c1 : ContDiffOn ℝ 1 (σ ∘ L) V := hσ.comp hL_smooth.contDiffOn Subset.rfl
    exact euclideanHausdorffMeasure_two_image_Icc_eq_zero_of_contDiffOn hV_open hV_sub hγ_c1
  have hdiff_sub : σ '' closedParamBox a b \ σ '' openParamBox a b ⊆
      ((fun t ↦ σ (toLp 2 ![a 0, 0] + t • EuclideanSpace.single 1 1)) '' Icc (a 1) (b 1)) ∪
      ((fun t ↦ σ (toLp 2 ![b 0, 0] + t • EuclideanSpace.single 1 1)) '' Icc (a 1) (b 1)) ∪
      ((fun t ↦ σ (toLp 2 ![0, a 1] + t • EuclideanSpace.single 0 1)) '' Icc (a 0) (b 0)) ∪
      ((fun t ↦ σ (toLp 2 ![0, b 1] + t • EuclideanSpace.single 0 1)) '' Icc (a 0) (b 0)) := by
    rintro _ ⟨⟨ξ, hξ_cl, rfl⟩, hnot_open⟩
    have hedge : ξ 0 = a 0 ∨ ξ 0 = b 0 ∨ ξ 1 = a 1 ∨ ξ 1 = b 1 := by
      by_contra! hh
      apply hnot_open
      exact ⟨ξ, ⟨⟨lt_of_le_of_ne hξ_cl.1.1 hh.1.symm, lt_of_le_of_ne hξ_cl.1.2 hh.2.1⟩,
        ⟨lt_of_le_of_ne hξ_cl.2.1 hh.2.2.1.symm, lt_of_le_of_ne hξ_cl.2.2 hh.2.2.2⟩⟩, rfl⟩
    rcases hedge with h0a | h0b | h1a | h1b
    · left; left; left
      refine ⟨ξ 1, hξ_cl.2, congrArg σ ?_⟩
      ext k; fin_cases k <;> simp [h0a, EuclideanSpace.single]
    · left; left; right
      refine ⟨ξ 1, hξ_cl.2, congrArg σ ?_⟩
      ext k; fin_cases k <;> simp [h0b, EuclideanSpace.single]
    · left; right
      refine ⟨ξ 0, hξ_cl.1, congrArg σ ?_⟩
      ext k; fin_cases k <;> simp [h1a, EuclideanSpace.single]
    · right
      refine ⟨ξ 0, hξ_cl.1, congrArg σ ?_⟩
      ext k; fin_cases k <;> simp [h1b, EuclideanSpace.single]
  have hn1 : (μHE[2] : Measure ℝ³)
      ((fun t ↦ σ (toLp 2 ![a 0, 0] + t • EuclideanSpace.single 1 1)) '' Icc (a 1) (b 1)) = 0 :=
    hslice_null _ _ _ _ fun t ht ↦ hsub ⟨by simp [EuclideanSpace.single, hle 0],
      by simpa [EuclideanSpace.single] using ht⟩
  have hn2 : (μHE[2] : Measure ℝ³)
      ((fun t ↦ σ (toLp 2 ![b 0, 0] + t • EuclideanSpace.single 1 1)) '' Icc (a 1) (b 1)) = 0 :=
    hslice_null _ _ _ _ fun t ht ↦ hsub ⟨by simp [EuclideanSpace.single, hle 0],
      by simpa [EuclideanSpace.single] using ht⟩
  have hn3 : (μHE[2] : Measure ℝ³)
      ((fun t ↦ σ (toLp 2 ![0, a 1] + t • EuclideanSpace.single 0 1)) '' Icc (a 0) (b 0)) = 0 :=
    hslice_null _ _ _ _ fun t ht ↦ hsub ⟨by simpa [EuclideanSpace.single] using ht,
      by simp [EuclideanSpace.single, hle 1]⟩
  have hn4 : (μHE[2] : Measure ℝ³)
      ((fun t ↦ σ (toLp 2 ![0, b 1] + t • EuclideanSpace.single 0 1)) '' Icc (a 0) (b 0)) = 0 :=
    hslice_null _ _ _ _ fun t ht ↦ hsub ⟨by simpa [EuclideanSpace.single] using ht,
      by simp [EuclideanSpace.single, hle 1]⟩
  have hnull : (μHE[2] : Measure ℝ³) (σ '' closedParamBox a b \ σ '' openParamBox a b) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    exact measure_union_null (measure_union_null (measure_union_null hn1 hn2) hn3) hn4
  refine ae_eq_set.mpr ⟨?_, hnull⟩
  rw [Set.sdiff_eq_empty.mpr hsub_img, measure_empty]

/-- **Right-edge (`ξ₀ = const`, outward) conormal triple-product identity**:
at a regular point `ξ : ℝ²`, taking unit boundary tangent `t = -‖∂₁σ(ξ)‖⁻¹ • ∂₁σ(ξ)` gives
outward unit conormal `n_co = conormal N t` satisfying
`(q(σ ξ) ⬝ᵥ n_co) * ‖∂₁σ(ξ)‖ = pullbackAreaFlux σ q ξ 0`. -/
theorem dotProduct_conormal_right_edge_mul_norm {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    dotProduct (q (σ ξ).ofLp)
        (conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (-(‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 1).ofLp))) *
      ‖ParametricSurface.paramTangent σ ξ 1‖ =
    pullbackAreaFlux σ q ξ 0 := by
  let a0 := (ParametricSurface.paramTangent σ ξ 0).ofLp
  let a1 := (ParametricSurface.paramTangent σ ξ 1).ofLp
  let c := a0 ⨯₃ a1
  have ha1_ne : ParametricSurface.paramTangent σ ξ 1 ≠ 0 := by
    intro h0; apply hnc
    simp [ParametricSurface.normalCross_def, h0]
  have ha1_norm_ne : ‖ParametricSurface.paramTangent σ ξ 1‖ ≠ 0 := norm_ne_zero_iff.mpr ha1_ne
  have hc_norm_ne : ‖ParametricSurface.normalCross σ ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hN : (ParametricSurface.unitNormal σ ξ).ofLp = ‖ParametricSurface.normalCross σ ξ‖⁻¹ • c :=
    rfl
  have hcross_ca1 : crossProduct c (-a1) =
      (dotProduct a1 a1) • a0 - (dotProduct a0 a1) • a1 := by
    rw [map_neg, cross_cross_eq_smul_sub_smul a0 a1 a1]
    abel
  have hconorm :
      conormal (ParametricSurface.unitNormal σ ξ).ofLp
        (-(‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ • a1)) =
      (‖ParametricSurface.normalCross σ ξ‖⁻¹ * ‖ParametricSurface.paramTangent σ ξ 1‖⁻¹) •
        ((dotProduct a1 a1) • a0 - (dotProduct a0 a1) • a1) := by
    rw [conormal_def, hN, ← smul_neg, LinearMap.map_smul₂, map_smul, hcross_ca1, smul_smul,
      mul_comm]
  rw [hconorm, dotProduct_smul, smul_eq_mul]
  have hdet : (ParametricSurface.firstFundForm σ ξ).det =
      ‖ParametricSurface.normalCross σ ξ‖ ^ 2 :=
    ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross σ ξ
  have hinv00 : ParametricSurface.invFirstFundForm σ ξ 0 0 =
      ((ParametricSurface.firstFundForm σ ξ).det)⁻¹ * dotProduct a1 a1 := by
    rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
      Ring.inverse_eq_inv]
    rw [ParametricSurface.firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  have hinv01 : ParametricSurface.invFirstFundForm σ ξ 0 1 =
      -((ParametricSurface.firstFundForm σ ξ).det)⁻¹ * dotProduct a0 a1 := by
    rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Ring.inverse_eq_inv, mul_neg, neg_mul]
    rw [ParametricSurface.firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm a1 a0]
  rw [pullbackAreaFlux_apply, ParametricSurface.surfaceAreaElement_def, pullbackTangentialVec_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
  rw [hinv00, hinv01, hdet]
  have hin0 : inner ℝ (ParametricSurface.paramTangent σ ξ 0) (toLp 2 (q (σ ξ).ofLp)) =
      dotProduct (q (σ ξ).ofLp) a0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hin1 : inner ℝ (ParametricSurface.paramTangent σ ξ 1) (toLp 2 (q (σ ξ).ofLp)) =
      dotProduct (q (σ ξ).ofLp) a1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hin0, hin1]
  have hdot_expand :
      dotProduct (q (σ ξ).ofLp) ((dotProduct a1 a1) • a0 - (dotProduct a0 a1) • a1) =
        dotProduct a1 a1 * dotProduct (q (σ ξ).ofLp) a0 -
          dotProduct a0 a1 * dotProduct (q (σ ξ).ofLp) a1 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change (‖ParametricSurface.normalCross σ ξ‖⁻¹ * ‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ *
      dotProduct (q (σ ξ).ofLp) ((dotProduct a1 a1) • a0 - (dotProduct a0 a1) • a1)) *
      ‖ParametricSurface.paramTangent σ ξ 1‖ = _
  rw [hdot_expand]
  field_simp [ha1_norm_ne, hc_norm_ne]; ring

/-- **Left-edge (`ξ₀ = const`, outward) conormal triple-product identity**:
taking unit boundary tangent `t = ‖∂₁σ(ξ)‖⁻¹ • ∂₁σ(ξ)` gives
`(q(σ ξ) ⬝ᵥ conormal N t) * ‖∂₁σ(ξ)‖ = - pullbackAreaFlux σ q ξ 0`. -/
theorem dotProduct_conormal_left_edge_mul_norm {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    dotProduct (q (σ ξ).ofLp)
        (conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 1).ofLp)) *
      ‖ParametricSurface.paramTangent σ ξ 1‖ =
    -pullbackAreaFlux σ q ξ 0 := by
  have h := dotProduct_conormal_right_edge_mul_norm hnc q
  rw [conormal_neg_right, dotProduct_neg, neg_mul] at h
  linarith

/-- **Top-edge (`ξ₁ = const`, outward) conormal triple-product identity**:
taking unit boundary tangent `t = ‖∂₀σ(ξ)‖⁻¹ • ∂₀σ(ξ)` gives
`(q(σ ξ) ⬝ᵥ conormal N t) * ‖∂₀σ(ξ)‖ = pullbackAreaFlux σ q ξ 1`. -/
theorem dotProduct_conormal_top_edge_mul_norm {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    dotProduct (q (σ ξ).ofLp)
        (conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 0).ofLp)) *
      ‖ParametricSurface.paramTangent σ ξ 0‖ =
    pullbackAreaFlux σ q ξ 1 := by
  let a0 := (ParametricSurface.paramTangent σ ξ 0).ofLp
  let a1 := (ParametricSurface.paramTangent σ ξ 1).ofLp
  let c := a0 ⨯₃ a1
  have ha0_ne : ParametricSurface.paramTangent σ ξ 0 ≠ 0 := by
    intro h0; apply hnc
    simp [ParametricSurface.normalCross_def, h0]
  have ha0_norm_ne : ‖ParametricSurface.paramTangent σ ξ 0‖ ≠ 0 := norm_ne_zero_iff.mpr ha0_ne
  have hc_norm_ne : ‖ParametricSurface.normalCross σ ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hN : (ParametricSurface.unitNormal σ ξ).ofLp = ‖ParametricSurface.normalCross σ ξ‖⁻¹ • c :=
    rfl
  have hcross_ca0 : crossProduct c a0 =
      (dotProduct a0 a0) • a1 - (dotProduct a1 a0) • a0 :=
    cross_cross_eq_smul_sub_smul a0 a1 a0
  have hconorm :
      conormal (ParametricSurface.unitNormal σ ξ).ofLp
        (‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ • a0) =
      (‖ParametricSurface.normalCross σ ξ‖⁻¹ * ‖ParametricSurface.paramTangent σ ξ 0‖⁻¹) •
        ((dotProduct a0 a0) • a1 - (dotProduct a1 a0) • a0) := by
    rw [conormal_def, hN, LinearMap.map_smul₂, map_smul, hcross_ca0, smul_smul, mul_comm]
  rw [hconorm, dotProduct_smul, smul_eq_mul]
  have hdet : (ParametricSurface.firstFundForm σ ξ).det =
      ‖ParametricSurface.normalCross σ ξ‖ ^ 2 :=
    ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross σ ξ
  have hinv10 : ParametricSurface.invFirstFundForm σ ξ 1 0 =
      -((ParametricSurface.firstFundForm σ ξ).det)⁻¹ * dotProduct a1 a0 := by
    rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Ring.inverse_eq_inv, mul_neg, neg_mul]
    rw [ParametricSurface.firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm a0 a1]
  have hinv11 : ParametricSurface.invFirstFundForm σ ξ 1 1 =
      ((ParametricSurface.firstFundForm σ ξ).det)⁻¹ * dotProduct a0 a0 := by
    rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Ring.inverse_eq_inv]
    rw [ParametricSurface.firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  rw [pullbackAreaFlux_apply, ParametricSurface.surfaceAreaElement_def, pullbackTangentialVec_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
  rw [hinv10, hinv11, hdet]
  have hin0 : inner ℝ (ParametricSurface.paramTangent σ ξ 0) (toLp 2 (q (σ ξ).ofLp)) =
      dotProduct (q (σ ξ).ofLp) a0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hin1 : inner ℝ (ParametricSurface.paramTangent σ ξ 1) (toLp 2 (q (σ ξ).ofLp)) =
      dotProduct (q (σ ξ).ofLp) a1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hin0, hin1]
  have hdot_expand :
      dotProduct (q (σ ξ).ofLp) ((dotProduct a0 a0) • a1 - (dotProduct a1 a0) • a0) =
        dotProduct a0 a0 * dotProduct (q (σ ξ).ofLp) a1 -
          dotProduct a1 a0 * dotProduct (q (σ ξ).ofLp) a0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change (‖ParametricSurface.normalCross σ ξ‖⁻¹ * ‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ *
      dotProduct (q (σ ξ).ofLp) ((dotProduct a0 a0) • a1 - (dotProduct a1 a0) • a0)) *
      ‖ParametricSurface.paramTangent σ ξ 0‖ = _
  rw [hdot_expand]
  field_simp [ha0_norm_ne, hc_norm_ne]; ring

/-- **Bottom-edge (`ξ₁ = const`, outward) conormal triple-product identity**:
taking unit boundary tangent `t = -‖∂₀σ(ξ)‖⁻¹ • ∂₀σ(ξ)` gives
`(q(σ ξ) ⬝ᵥ conormal N t) * ‖∂₀σ(ξ)‖ = - pullbackAreaFlux σ q ξ 1`. -/
theorem dotProduct_conormal_bottom_edge_mul_norm {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    dotProduct (q (σ ξ).ofLp)
        (conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (-(‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 0).ofLp))) *
      ‖ParametricSurface.paramTangent σ ξ 0‖ =
    -pullbackAreaFlux σ q ξ 1 := by
  have h := dotProduct_conormal_top_edge_mul_norm hnc q
  rw [conormal_neg_right, dotProduct_neg, neg_mul, h]

/-- Outward unit conormal on each of the four sides (`s : Fin 4`) of a parameter rectangle:
* `0`: right edge `ξ₀ = b 0` (`t = -‖∂₁σ‖⁻¹ ∂₁σ`),
* `1`: left edge `ξ₀ = a 0` (`t = +‖∂₁σ‖⁻¹ ∂₁σ`),
* `2`: top edge `ξ₁ = b 1` (`t = +‖∂₀σ‖⁻¹ ∂₀σ`),
* `3`: bottom edge `ξ₁ = a 1` (`t = -‖∂₀σ‖⁻¹ ∂₀σ`). -/
def boxSideConormal (σ : ℝ² → ℝ³) (s : Fin 4) (ξ : ℝ²) : Fin 3 → ℝ :=
  match s with
  | 0 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (-(‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ • (ParametricSurface.paramTangent σ ξ 1).ofLp))
  | 1 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ • (ParametricSurface.paramTangent σ ξ 1).ofLp)
  | 2 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ • (ParametricSurface.paramTangent σ ξ 0).ofLp)
  | 3 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (-(‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ • (ParametricSurface.paramTangent σ ξ 0).ofLp))

theorem boxSideConormal_def (σ : ℝ² → ℝ³) (s : Fin 4) (ξ : ℝ²) :
    boxSideConormal σ s ξ =
      match s with
      | 0 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (-(‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 1).ofLp))
      | 1 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 1).ofLp)
      | 2 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 0).ofLp)
      | 3 => conormal (ParametricSurface.unitNormal σ ξ).ofLp
          (-(‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ •
            (ParametricSurface.paramTangent σ ξ 0).ofLp)) := rfl

@[simp]
theorem boxSideConormal_zero (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    boxSideConormal σ 0 ξ = conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (-(‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ • (ParametricSurface.paramTangent σ ξ 1).ofLp)) :=
  rfl

@[simp]
theorem boxSideConormal_one (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    boxSideConormal σ 1 ξ = conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (‖ParametricSurface.paramTangent σ ξ 1‖⁻¹ • (ParametricSurface.paramTangent σ ξ 1).ofLp) :=
  rfl

@[simp]
theorem boxSideConormal_two (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    boxSideConormal σ 2 ξ = conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ • (ParametricSurface.paramTangent σ ξ 0).ofLp) :=
  rfl

@[simp]
theorem boxSideConormal_three (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    boxSideConormal σ 3 ξ = conormal (ParametricSurface.unitNormal σ ξ).ofLp
      (-(‖ParametricSurface.paramTangent σ ξ 0‖⁻¹ • (ParametricSurface.paramTangent σ ξ 0).ofLp)) :=
  rfl

/-- `boxSideConormal σ s ξ` is a unit vector whenever `normalCross σ ξ ≠ 0`. -/
theorem boxSideConormal_isUnitNormal {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (s : Fin 4) :
    IsUnitNormal (boxSideConormal σ s ξ) := by
  have hn := isUnitNormal_unitNormal_ofLp hnc
  have ht_unit : ∀ α : Fin 2,
      IsUnitNormal (‖ParametricSurface.paramTangent σ ξ α‖⁻¹ •
        (ParametricSurface.paramTangent σ ξ α).ofLp) := by
    intro α
    have hne : ParametricSurface.paramTangent σ ξ α ≠ 0 := by
      refine Fin.cases ?_ (fun j ↦ ?_) α
      · intro h0; apply hnc
        change toLp 2 (crossProduct (ParametricSurface.paramTangent σ ξ 0).ofLp _) = 0
        rw [h0]; simp
      · rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]
        intro h0; apply hnc
        change toLp 2 (crossProduct _ (ParametricSurface.paramTangent σ ξ 1).ofLp) = 0
        rw [h0]; simp
    have hnorm_ne : ‖ParametricSurface.paramTangent σ ξ α‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    rw [isUnitNormal_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hdot : dotProduct (ParametricSurface.paramTangent σ ξ α).ofLp
        (ParametricSurface.paramTangent σ ξ α).ofLp =
          ‖ParametricSurface.paramTangent σ ξ α‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hdot]; field_simp [hnorm_ne]
  have hnt : ∀ α : Fin 2,
      dotProduct (ParametricSurface.unitNormal σ ξ).ofLp
        (‖ParametricSurface.paramTangent σ ξ α‖⁻¹ •
          (ParametricSurface.paramTangent σ ξ α).ofLp) = 0 := by
    intro α
    rw [dotProduct_smul, smul_eq_mul]
    have h := ParametricSurface.inner_unitNormal_paramTangent σ ξ α
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    rw [h, mul_zero]
  fin_cases s
  · exact isUnitNormal_conormal hn (ht_unit 1).neg (by rw [dotProduct_neg, hnt 1, neg_zero])
  · exact isUnitNormal_conormal hn (ht_unit 1) (hnt 1)
  · exact isUnitNormal_conormal hn (ht_unit 0) (hnt 0)
  · exact isUnitNormal_conormal hn (ht_unit 0).neg (by rw [dotProduct_neg, hnt 0, neg_zero])

/-- Parameter-space curve `ℝ → ℝ²` tracing side `s : Fin 4` of `[a 0, b 0] × [a 1, b 1]`. -/
def boxSideParam (a b : Fin 2 → ℝ) (s : Fin 4) (t : ℝ) : ℝ² :=
  match s with
  | 0 => toLp 2 ![b 0, t]
  | 1 => toLp 2 ![a 0, t]
  | 2 => toLp 2 ![t, b 1]
  | 3 => toLp 2 ![t, a 1]

theorem boxSideParam_def (a b : Fin 2 → ℝ) (s : Fin 4) (t : ℝ) :
    boxSideParam a b s t =
      match s with
      | 0 => toLp 2 ![b 0, t]
      | 1 => toLp 2 ![a 0, t]
      | 2 => toLp 2 ![t, b 1]
      | 3 => toLp 2 ![t, a 1] := rfl

@[simp] theorem boxSideParam_zero (a b : Fin 2 → ℝ) (t : ℝ) :
    boxSideParam a b 0 t = toLp 2 ![b 0, t] := rfl

@[simp] theorem boxSideParam_one (a b : Fin 2 → ℝ) (t : ℝ) :
    boxSideParam a b 1 t = toLp 2 ![a 0, t] := rfl

@[simp] theorem boxSideParam_two (a b : Fin 2 → ℝ) (t : ℝ) :
    boxSideParam a b 2 t = toLp 2 ![t, b 1] := rfl

@[simp] theorem boxSideParam_three (a b : Fin 2 → ℝ) (t : ℝ) :
    boxSideParam a b 3 t = toLp 2 ![t, a 1] := rfl

/-- Lower endpoint of parameter interval for side `s : Fin 4`. -/
def boxSideLower (a : Fin 2 → ℝ) (s : Fin 4) : ℝ :=
  match s with | 0 => a 1 | 1 => a 1 | 2 => a 0 | 3 => a 0

theorem boxSideLower_def (a : Fin 2 → ℝ) (s : Fin 4) :
    boxSideLower a s = match s with | 0 => a 1 | 1 => a 1 | 2 => a 0 | 3 => a 0 := rfl

@[simp] theorem boxSideLower_zero (a : Fin 2 → ℝ) : boxSideLower a 0 = a 1 := rfl

@[simp] theorem boxSideLower_one (a : Fin 2 → ℝ) : boxSideLower a 1 = a 1 := rfl

@[simp] theorem boxSideLower_two (a : Fin 2 → ℝ) : boxSideLower a 2 = a 0 := rfl

@[simp] theorem boxSideLower_three (a : Fin 2 → ℝ) : boxSideLower a 3 = a 0 := rfl

/-- Upper endpoint of parameter interval for side `s : Fin 4`. -/
def boxSideUpper (b : Fin 2 → ℝ) (s : Fin 4) : ℝ :=
  match s with | 0 => b 1 | 1 => b 1 | 2 => b 0 | 3 => b 0

theorem boxSideUpper_def (b : Fin 2 → ℝ) (s : Fin 4) :
    boxSideUpper b s = match s with | 0 => b 1 | 1 => b 1 | 2 => b 0 | 3 => b 0 := rfl

@[simp] theorem boxSideUpper_zero (b : Fin 2 → ℝ) : boxSideUpper b 0 = b 1 := rfl

@[simp] theorem boxSideUpper_one (b : Fin 2 → ℝ) : boxSideUpper b 1 = b 1 := rfl

@[simp] theorem boxSideUpper_two (b : Fin 2 → ℝ) : boxSideUpper b 2 = b 0 := rfl

@[simp] theorem boxSideUpper_three (b : Fin 2 → ℝ) : boxSideUpper b 3 = b 0 := rfl

/-- Every point on closed side `s` belongs to `closedParamBox a b` when `a ≤ b`. -/
theorem boxSideParam_mem_closedParamBox {a b : Fin 2 → ℝ} (hle : a ≤ b) (s : Fin 4)
    {t : ℝ} (ht : t ∈ Icc (boxSideLower a s) (boxSideUpper b s)) :
    boxSideParam a b s t ∈ closedParamBox a b := by
  fin_cases s
  · exact ⟨⟨hle 0, le_rfl⟩, ht⟩
  · exact ⟨⟨le_rfl, hle 0⟩, ht⟩
  · exact ⟨ht, ⟨hle 1, le_rfl⟩⟩
  · exact ⟨ht, ⟨le_rfl, hle 1⟩⟩

/-- Velocity vector of `τ ↦ σ (boxSideParam a b s τ)` along side `s : Fin 4`. -/
theorem deriv_comp_boxSideParam {σ : ℝ² → ℝ³} {a b : Fin 2 → ℝ} (s : Fin 4) {t : ℝ}
    (hσ : DifferentiableAt ℝ σ (boxSideParam a b s t)) :
    deriv (fun τ ↦ σ (boxSideParam a b s τ)) t =
      match s with
      | 0 => ParametricSurface.paramTangent σ (boxSideParam a b 0 t) 1
      | 1 => ParametricSurface.paramTangent σ (boxSideParam a b 1 t) 1
      | 2 => ParametricSurface.paramTangent σ (boxSideParam a b 2 t) 0
      | 3 => ParametricSurface.paramTangent σ (boxSideParam a b 3 t) 0 := by
  fin_cases s
  · have hL : HasDerivAt (boxSideParam a b 0) (EuclideanSpace.single 1 1) t := by
      have hfn : boxSideParam a b 0 = fun τ ↦ toLp 2 ![b 0, 0] + τ • EuclideanSpace.single 1 1 := by
        funext τ; ext k; fin_cases k <;> simp [EuclideanSpace.single]
      rw [hfn]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (toLp 2 ![b 0, 0])
    exact (hσ.hasFDerivAt.comp_hasDerivAt t hL).deriv
  · have hL : HasDerivAt (boxSideParam a b 1) (EuclideanSpace.single 1 1) t := by
      have hfn : boxSideParam a b 1 = fun τ ↦ toLp 2 ![a 0, 0] + τ • EuclideanSpace.single 1 1 := by
        funext τ; ext k; fin_cases k <;> simp [EuclideanSpace.single]
      rw [hfn]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (toLp 2 ![a 0, 0])
    exact (hσ.hasFDerivAt.comp_hasDerivAt t hL).deriv
  · have hL : HasDerivAt (boxSideParam a b 2) (EuclideanSpace.single 0 1) t := by
      have hfn : boxSideParam a b 2 = fun τ ↦ toLp 2 ![0, b 1] + τ • EuclideanSpace.single 0 1 := by
        funext τ; ext k; fin_cases k <;> simp [EuclideanSpace.single]
      rw [hfn]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (toLp 2 ![0, b 1])
    exact (hσ.hasFDerivAt.comp_hasDerivAt t hL).deriv
  · have hL : HasDerivAt (boxSideParam a b 3) (EuclideanSpace.single 0 1) t := by
      have hfn : boxSideParam a b 3 = fun τ ↦ toLp 2 ![0, a 1] + τ • EuclideanSpace.single 0 1 := by
        funext τ; ext k; fin_cases k <;> simp [EuclideanSpace.single]
      rw [hfn]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (toLp 2 ![0, a 1])
    exact (hσ.hasFDerivAt.comp_hasDerivAt t hL).deriv

/-- Unified side-flux evaluation: for every side `s : Fin 4` and parameter `t`,
`(q(σ(γ_s t)) ⬝ᵥ boxSideConormal σ s (γ_s t)) * ‖deriv (σ ∘ γ_s) t‖` equals the signed
`pullbackAreaFlux` along side `s`. -/
theorem boxSide_conormal_flux_eq {σ : ℝ² → ℝ³} {a b : Fin 2 → ℝ} (s : Fin 4) {t : ℝ}
    (hσ : DifferentiableAt ℝ σ (boxSideParam a b s t))
    (hnc : ParametricSurface.normalCross σ (boxSideParam a b s t) ≠ 0)
    (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    dotProduct (q (σ (boxSideParam a b s t)).ofLp)
        (boxSideConormal σ s (boxSideParam a b s t)) *
      ‖deriv (fun τ ↦ σ (boxSideParam a b s τ)) t‖ =
    match s with
    | 0 => pullbackAreaFlux σ q (boxSideParam a b 0 t) 0
    | 1 => -pullbackAreaFlux σ q (boxSideParam a b 1 t) 0
    | 2 => pullbackAreaFlux σ q (boxSideParam a b 2 t) 1
    | 3 => -pullbackAreaFlux σ q (boxSideParam a b 3 t) 1 := by
  rw [deriv_comp_boxSideParam s hσ]
  fin_cases s <;> dsimp only [boxSideConormal]
  · exact dotProduct_conormal_right_edge_mul_norm hnc q
  · exact dotProduct_conormal_left_edge_mul_norm hnc q
  · exact dotProduct_conormal_top_edge_mul_norm hnc q
  · exact dotProduct_conormal_bottom_edge_mul_norm hnc q

theorem continuous_boxSideParam (a b : Fin 2 → ℝ) (s : Fin 4) :
    Continuous (boxSideParam a b s) := by
  fin_cases s
  · exact toLp2CLM.continuous.comp (continuous_pi <| Fin.cases continuous_const
      (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact continuous_id))
  · exact toLp2CLM.continuous.comp (continuous_pi <| Fin.cases continuous_const
      (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact continuous_id))
  · exact toLp2CLM.continuous.comp (continuous_pi <| Fin.cases continuous_id
      (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact continuous_const))
  · exact toLp2CLM.continuous.comp (continuous_pi <| Fin.cases continuous_id
      (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact continuous_const))

theorem differentiableAt_boxSideParam (a b : Fin 2 → ℝ) (s : Fin 4) (t : ℝ) :
    DifferentiableAt ℝ (boxSideParam a b s) t := by
  fin_cases s
  · exact toLp2CLM.differentiableAt.comp t (differentiableAt_pi.mpr <|
      Fin.cases (differentiableAt_const _)
        (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact differentiableAt_id))
  · exact toLp2CLM.differentiableAt.comp t (differentiableAt_pi.mpr <|
      Fin.cases (differentiableAt_const _)
        (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact differentiableAt_id))
  · exact toLp2CLM.differentiableAt.comp t (differentiableAt_pi.mpr <|
      Fin.cases differentiableAt_id (fun j ↦ by
        rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact differentiableAt_const _))
  · exact toLp2CLM.differentiableAt.comp t (differentiableAt_pi.mpr <|
      Fin.cases differentiableAt_id (fun j ↦ by
        rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact differentiableAt_const _))

/-- Continuity of `pullbackAreaFlux` on any `closedParamBox` inside a `C¹` regular open
neighborhood `U`. -/
theorem continuousOn_pullbackAreaFlux {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ1 : ContDiffOn ℝ 1 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hq_cont : ContinuousOn q (WithLp.ofLp '' (σ '' closedParamBox a b)))
    (α : Fin 2) :
    ContinuousOn (fun ξ ↦ pullbackAreaFlux σ q ξ α) (closedParamBox a b) := by
  have hσ_cont : ContinuousOn σ (closedParamBox a b) := hσ1.continuousOn.mono hsub
  have hpt_cont : ∀ β : Fin 2, ContinuousOn (fun ξ ↦ ParametricSurface.paramTangent σ ξ β)
      (closedParamBox a b) := fun β ↦
    ((hσ1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).clm_apply continuousOn_const
  have hI_cont : ∀ γ δ : Fin 2, ContinuousOn (fun ξ ↦ ParametricSurface.firstFundForm σ ξ γ δ)
      (closedParamBox a b) := fun γ δ ↦ (hpt_cont γ).inner (hpt_cont δ)
  have hdet_cont : ContinuousOn (fun ξ ↦ (ParametricSurface.firstFundForm σ ξ).det)
      (closedParamBox a b) := by
    have hdet_fn : (fun ξ ↦ (ParametricSurface.firstFundForm σ ξ).det) =
        fun ξ ↦ ParametricSurface.firstFundForm σ ξ 0 0 * ParametricSurface.firstFundForm σ ξ 1 1 -
          ParametricSurface.firstFundForm σ ξ 0 1 * ParametricSurface.firstFundForm σ ξ 1 0 :=
      funext fun _ ↦ Matrix.det_fin_two _
    rw [hdet_fn]
    exact ((hI_cont 0 0).mul (hI_cont 1 1)).sub ((hI_cont 0 1).mul (hI_cont 1 0))
  have harea_cont : ContinuousOn (ParametricSurface.surfaceAreaElement σ) (closedParamBox a b) := by
    have hfn : ParametricSurface.surfaceAreaElement σ =
        fun ξ ↦ √((ParametricSurface.firstFundForm σ ξ).det) :=
      funext (ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm σ)
    rw [hfn]; exact Real.continuous_sqrt.comp_continuousOn hdet_cont
  have hadj_cont : ∀ β : Fin 2,
      ContinuousOn (fun ξ ↦ (ParametricSurface.firstFundForm σ ξ).adjugate α β)
        (closedParamBox a b) := by
    intro β
    fin_cases α <;> fin_cases β
    · simpa [Matrix.adjugate_fin_two] using hI_cont 1 1
    · simpa [Matrix.adjugate_fin_two] using (hI_cont 0 1).neg
    · simpa [Matrix.adjugate_fin_two] using (hI_cont 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hI_cont 0 0
  have hinv_cont : ∀ β : Fin 2,
      ContinuousOn (fun ξ ↦ ParametricSurface.invFirstFundForm σ ξ α β)
        (closedParamBox a b) := fun β ↦ by
    have hfn : (fun ξ ↦ ParametricSurface.invFirstFundForm σ ξ α β) =
        fun ξ ↦ ((ParametricSurface.firstFundForm σ ξ).det)⁻¹ *
          (ParametricSurface.firstFundForm σ ξ).adjugate α β := by
      funext ξ
      rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv]
    rw [hfn]
    exact (hdet_cont.inv₀ fun ξ hξ ↦
      ((ParametricSurface.firstFundForm_det_pos_iff σ ξ).mpr (hnc ξ (hsub hξ))).ne').mul
      (hadj_cont β)
  have hqσ_cont : ContinuousOn (fun ξ ↦ toLp 2 (q (σ ξ).ofLp)) (closedParamBox a b) := by
    have h1 : ContinuousOn (fun ξ ↦ (σ ξ).ofLp) (closedParamBox a b) :=
      ofLp3CLM.continuous.comp_continuousOn hσ_cont
    have h2 : ContinuousOn (fun ξ ↦ q (σ ξ).ofLp) (closedParamBox a b) :=
      hq_cont.comp h1 fun ξ hξ ↦ ⟨σ ξ, ⟨ξ, hξ, rfl⟩, rfl⟩
    exact toLp3CLM.continuous.comp_continuousOn h2
  have hv_cont : ContinuousOn (fun ξ ↦ pullbackTangentialVec σ q ξ α) (closedParamBox a b) := by
    have hfn : (fun ξ ↦ pullbackTangentialVec σ q ξ α) =
        fun ξ ↦ ParametricSurface.invFirstFundForm σ ξ α 0 *
            inner ℝ (ParametricSurface.paramTangent σ ξ 0) (toLp 2 (q (σ ξ).ofLp)) +
          ParametricSurface.invFirstFundForm σ ξ α 1 *
            inner ℝ (ParametricSurface.paramTangent σ ξ 1) (toLp 2 (q (σ ξ).ofLp)) := by
      funext ξ; simp [pullbackTangentialVec_def, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hfn]
    exact ((hinv_cont 0).mul ((hpt_cont 0).inner hqσ_cont)).add
      ((hinv_cont 1).mul ((hpt_cont 1).inner hqσ_cont))
  exact harea_cont.mul hv_cont

end CurveAndBoxFlux

end TangentialCalculus

end
