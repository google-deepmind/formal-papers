module

public import PaperLib.Geometry.Convex.ProjectionBody
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cauchy's Surface Area Formula for Convex Bodies

Unconditional proof under standard Lean axioms of **Cauchy's surface area formula** for any convex
body
`K : ConvexBody E` with nonempty interior in a nontrivial finite-dimensional real inner product
space `E`.

## Proof outline

1. **Directional variation** (`ConvexBody.integral_abs_inner_outerNormal_eq_two_mul_projArea`):
   For `‖u‖ = 1`, `∫ |⟪u, ν_K⟫_ℝ| ∂|Dχ_K| = 2 * K.projArea u`. Polar decomposition and Fubini along
   lines parallel to `u` pair `φ ∈ 𝓓(⊤, ℝ)` with `⟪u, ν_K⟫_ℝ d|Dχ_K|` via endpoint jumps
   `φ(y + b(y) • u) - φ(y + a(y) • u)`. The upper bound approximates `sign(⟪u, ν_K⟫_ℝ)` in
   `L¹(|Dχ_K|)` by clamped continuous functions smoothed via `exists_testFunction_dist_le`.
   The lower bound builds a smooth midpoint `m` and margin `δ > 0` on any compact
   `F ⊆ P_{uᗮ}(interior K)` using `ContDiffBump`, composes with `Real.smoothTransition` and a
   radial cutoff, and finishes by inner regularity and nullity of the convex shadow frontier.
2. **Sphere integration, ball calibration, and monotonicity**: Integrating over `sphere 0 1`
   against `volume.toSphere`, swapping integrals, and applying `Submodule.reflection` invariance
   calibrates `∫ |⟪u, v⟫_ℝ| dσ = 2 * ω_{n-1}` at `closedBall 0 1`, yielding Cauchy's formula and
   perimeter monotonicity under projection comparisons.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace LineDeriv
open scoped Distributions ENNReal InnerProductSpace Pointwise Topology

namespace ConvexBody

section LineSliceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def shadow (S : Set E) (u : E) : Set (ℝ ∙ u)ᗮ :=
  Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' S)

private lemma mem_shadow_iff_exists_line {S : Set E} {u : E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ shadow S u ↔ ∃ t : ℝ, (y : E) + t • u ∈ S := by
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨(y : E) + t • u, ht, ?_⟩⟩
  · have hsub := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x
    rw [hxy, Submodule.orthogonal_orthogonal] at hsub
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
    exact ⟨t, by rwa [show (y : E) + t • u = x by rw [ht]; abel]⟩
  · rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]

private lemma shadow_eq_image_proj (S : Set E) (u : E) :
    shadow S u = (fun x : E ↦ (⟨(ℝ ∙ u)ᗮ.starProjection x,
      Submodule.starProjection_apply_mem _ x⟩ : (ℝ ∙ u)ᗮ)) '' S :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, Subtype.ext h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, congrArg Subtype.val h⟩⟩

private lemma convex_shadow {S : Set E} (hS : Convex ℝ S) (u : E) : Convex ℝ (shadow S u) :=
  (shadow_eq_image_proj S u).symm ▸ hS.linear_image
    (((ℝ ∙ u)ᗮ.starProjection.toLinearMap).codRestrict _ (Submodule.starProjection_apply_mem _))

private lemma isCompact_shadow {S : Set E} (hS : IsCompact S) (u : E) : IsCompact (shadow S u) :=
  (shadow_eq_image_proj S u).symm ▸ hS.image ((ℝ ∙ u)ᗮ.starProjection.continuous.subtype_mk _)

private lemma isOpen_shadow_of_isOpen [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) (u : E) :
    IsOpen (shadow U u) :=
  (shadow_eq_image_proj U u).symm ▸
    (((ℝ ∙ u)ᗮ.starProjection.toLinearMap).codRestrict _ (Submodule.starProjection_apply_mem _)
      ).isOpenMap_of_finiteDimensional
        (fun y ↦ ⟨(y : E), Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.property)⟩) U hU

private lemma exists_Icc_slice {K : ConvexBody E} {u : E} (hu : ‖u‖ = 1) {y : (ℝ ∙ u)ᗮ}
    (hy : y ∈ shadow (K : Set E) u) :
    ∃ a b : ℝ, a ≤ b ∧ {t : ℝ | (y : E) + t • u ∈ (K : Set E)} = Set.Icc a b := by
  have hne := mem_shadow_iff_exists_line.mp hy
  have hiso : Isometry (fun t : ℝ ↦ (y : E) + t • u) := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
      Real.norm_eq_abs, Real.dist_eq]
  have hcpt := hiso.isClosedEmbedding.isCompact_preimage K.isCompact
  have hconv : Convex ℝ {t : ℝ | (y : E) + t • u ∈ (K : Set E)} := fun s hs t ht a b ha hb hab ↦ by
    change (y : E) + (a * s + b * t) • u ∈ (K : Set E)
    rw [show (y : E) + (a * s + b * t) • u = a • ((y : E) + s • u) + b • ((y : E) + t • u) by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
      conv_lhs => rw [← one_smul ℝ (y : E), ← hab, add_smul]
      abel]
    exact K.convex hs ht ha hb hab
  obtain ⟨a, ha, hamin⟩ := hcpt.exists_isLeast hne
  obtain ⟨b, hb, hbmax⟩ := hcpt.exists_isGreatest hne
  exact ⟨a, b, hamin hb, Subset.antisymm (fun _ hx ↦ ⟨hamin hx, hbmax hx⟩)
    ((hconv.isConnected hne).Icc_subset ha hb)⟩

private lemma interior_shadow_subset_shadow_interior {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    interior (shadow (K : Set E) u) ⊆ shadow (interior (K : Set E)) u := by
  obtain ⟨x₀, hx₀⟩ := hK
  let y₀ : (ℝ ∙ u)ᗮ := ⟨(ℝ ∙ u)ᗮ.starProjection x₀, Submodule.starProjection_apply_mem _ x₀⟩
  intro y hy; by_cases hy0 : y = y₀
  · exact hy0 ▸ ⟨x₀, hx₀, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hdist : 0 < ‖y - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
  set ε : ℝ := δ / (2 * ‖y - y₀‖); have hε : 0 < ε := by positivity
  obtain ⟨x₂, hx₂, hx₂_proj⟩ := hball (show y + ε • (y - y₀) ∈ Metric.ball y δ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    linarith [show ε * ‖y - y₀‖ = δ / 2 by dsimp only [ε]; field_simp])
  set a : ℝ := ε / (1 + ε); set b : ℝ := 1 / (1 + ε)
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp; ring
  refine ⟨a • x₀ + b • x₂, K.convex.combo_interior_self_mem_interior hx₀ hx₂ (by positivity)
    (by positivity) hab, ?_⟩
  rw [map_add, map_smul, map_smul, hx₂_proj]
  change a • (y₀ : E) + b • ((y : E) + ε • ((y : E) - (y₀ : E))) = (y : E)
  rw [smul_add, smul_smul, smul_sub, show b * ε = a by dsimp only [a, b]; field_simp,
    show a • (y₀ : E) + (b • (y : E) + (a • (y : E) - a • (y₀ : E))) = (a + b) • (y : E) by
      rw [add_smul]; abel, hab, one_smul]

end LineSliceHelpers

section DirectionalVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma locallyIntegrableOn_and_finite_variation (K : ConvexBody E) :
    LocallyIntegrableOn ((K : Set E).indicator (1 : E → ℝ)) (⊤ : Opens E) volume ∧
      (∀ C, IsCompact C → C ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, C ⊆ (U : Set E) ∧
          TauCeti.totalVariationOn volume U ((K : Set E).indicator 1) ≠ ∞) :=
  ⟨((integrableOn_const K.isCompact.measure_lt_top.ne).integrable_indicator
      K.isClosed.measurableSet).locallyIntegrable.locallyIntegrableOn _,
    fun C _ _ ↦ ⟨⊤, subset_univ C, by
      rw [← TauCeti.perimeter_def]; exact (K.convex.perimeter_lt_top K.isBounded).ne⟩⟩

private lemma variationMeasure_univ_eq_perimeter (K : ConvexBody E) :
    TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1) univ =
      TauCeti.perimeter volume ⊤ (K : Set E) := by
  obtain ⟨hloc, hfin⟩ := locallyIntegrableOn_and_finite_variation K
  rw [TauCeti.variationMeasure_univ hloc hfin, TauCeti.perimeter_def]

private lemma isFiniteMeasure_variationMeasure (K : ConvexBody E) :
    IsFiniteMeasure (TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)) :=
  ⟨by rw [variationMeasure_univ_eq_perimeter]; exact K.convex.perimeter_lt_top K.isBounded⟩

private lemma integrable_mul_inner_outerNormal (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1)
    {φ : E → ℝ} (hφc : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hφb : ∀ x, |φ x| ≤ C) :
    Integrable (fun x : (⊤ : Opens E) ↦ φ x * ⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ)
      (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
  have := isFiniteMeasure_variationMeasure K
  refine Integrable.of_bound ((hφc.comp continuous_subtypeVal).aestronglyMeasurable.mul
    (aestronglyMeasurable_const.inner
      (TauCeti.measurable_polarDensity.neg.aestronglyMeasurable.congr
        (TauCeti.ae_outerNormal_eq.mono fun _ h ↦ h.symm)))) C ?_
  filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hφb x) (abs_real_inner_le_norm _ _) (abs_nonneg _) hC).trans_eq
    (by rw [hu, TauCeti.norm_outerNormal hx, mul_one, mul_one])

private lemma integrable_abs_inner_outerNormal (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    Integrable (fun x : (⊤ : Opens E) ↦ |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ|)
      (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
  simpa only [one_mul, Real.norm_eq_abs] using (integrable_mul_inner_outerNormal K hu
    continuous_const zero_le_one (φ := fun _ ↦ (1 : ℝ)) fun _ ↦ by norm_num).norm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_lineDeriv_testFunction (φ : 𝓓((⊤ : Opens E), ℝ)) (u : E) :
    Continuous (fun x : E ↦ lineDeriv ℝ (φ : E → ℝ) x u) := by
  have h1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  exact ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun x ↦
    ((h1.differentiable one_ne_zero x).lineDeriv_eq_fderiv (v := u)).symm

private lemma integral_mul_inner_outerNormal_eq_integral_lineJump (K : ConvexBody E)
    {u : E} (hu : ‖u‖ = 1) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun y : (ℝ ∙ u)ᗮ ↦ ∫ t : ℝ, lineDeriv ℝ (φ : E → ℝ) ((y : E) + t • u) u *
        (K : Set E).indicator 1 ((y : E) + t • u)) volume ∧
      ∫ x : (⊤ : Opens E), φ x * ⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ
        ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) =
        ∫ y : (ℝ ∙ u)ᗮ, ∫ t : ℝ, lineDeriv ℝ (φ : E → ℝ) ((y : E) + t • u) u *
          (K : Set E).indicator 1 ((y : E) + t • u) := by
  obtain ⟨hloc, hfin⟩ := locallyIntegrableOn_and_finite_variation K
  let F (x : E) : ℝ := lineDeriv ℝ (φ : E → ℝ) x u * (K : Set E).indicator 1 x
  have hf_int : Integrable F volume :=
    (funext fun x ↦ by by_cases hx : x ∈ (K : Set E) <;> simp [F, hx] :
      F = (K : Set E).indicator (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x u)) ▸
      ((continuous_lineDeriv_testFunction φ u).continuousOn.integrableOn_compact
        K.isCompact).integrable_indicator K.isClosed.measurableSet
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u hu
  have hfun_eq : (fun p : (ℝ ∙ u)ᗮ × ℝ ↦ F (TauCeti.orthogonalLineEquiv u hu p)) =
      fun p ↦ F ((p.1 : E) + p.2 • u) :=
    funext fun ⟨_, _⟩ ↦ by rw [TauCeti.orthogonalLineEquiv_apply]
  have hprod_int : Integrable (fun p : (ℝ ∙ u)ᗮ × ℝ ↦ F ((p.1 : E) + p.2 • u))
      (volume.prod volume) := hfun_eq ▸ hmp.integrable_comp_of_integrable hf_int
  refine ⟨hprod_int.integral_prod_left, ?_⟩
  have houter : ∫ x : (⊤ : Opens E), φ x * ⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ
        ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) =
      -∫ x : (⊤ : Opens E), φ x * ⟪u, TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x⟫_ℝ
        ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
    rw [← integral_neg]
    exact integral_congr_ae (TauCeti.ae_outerNormal_eq.mono fun _ hx ↦ by
      dsimp only; rw [hx, inner_neg_right, mul_neg])
  rw [houter, ← TauCeti.integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hloc hfin φ,
    ← hmp.integral_comp (TauCeti.orthogonalLineEquiv u hu).toHomeomorph.measurableEmbedding
      (g := F), hfun_eq]
  exact integral_prod _ hprod_int

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_lineDeriv_indicator_eq_sub {K : ConvexBody E} {u : E}
    (φ : 𝓓((⊤ : Opens E), ℝ)) {y : (ℝ ∙ u)ᗮ} {a b : ℝ} (hab : a ≤ b)
    (hslice : {t : ℝ | (y : E) + t • u ∈ (K : Set E)} = Set.Icc a b) :
    ∫ t : ℝ, lineDeriv ℝ (φ : E → ℝ) ((y : E) + t • u) u *
        (K : Set E).indicator 1 ((y : E) + t • u) =
      φ ((y : E) + b • u) - φ ((y : E) + a • u) := by
  have h1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  rw [show (fun t : ℝ ↦ lineDeriv ℝ (φ : E → ℝ) ((y : E) + t • u) u *
      (K : Set E).indicator 1 ((y : E) + t • u)) =
      (Set.Icc a b).indicator (fun t ↦ lineDeriv ℝ (φ : E → ℝ) ((y : E) + t • u) u) by
    ext t; have ht : (y : E) + t • u ∈ (K : Set E) ↔ t ∈ Set.Icc a b := by rw [← hslice]; rfl
    by_cases h : t ∈ Set.Icc a b <;> simp [h, ht.mpr, mt ht.mp],
    integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ (φ : E → ℝ) ((y : E) + s • u)) (fun t _ ↦ ?_)
    (((continuous_lineDeriv_testFunction φ u).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable a b)
  have hd := h1.differentiable one_ne_zero ((y : E) + t • u)
  rw [hd.lineDeriv_eq_fderiv]
  exact hd.hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const u).const_add (y : E))

private lemma integral_mul_inner_outerNormal_le_two_mul_projArea (K : ConvexBody E)
    {u : E} (hu : ‖u‖ = 1) (φ : 𝓓((⊤ : Opens E), ℝ)) {C : ℝ} (hφ : ∀ x, |φ x| ≤ C) :
    ∫ x : (⊤ : Opens E), φ x * ⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ
      ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) ≤ 2 * C * K.projArea u := by
  obtain ⟨hI, heq⟩ := integral_mul_inner_outerNormal_eq_integral_lineJump K hu φ
  rw [heq]; have hP := isCompact_shadow K.isCompact u
  refine (integral_mono hI ((integrableOn_const (C := 2 * C) hP.measure_lt_top.ne
    ).integrable_indicator hP.isClosed.measurableSet) fun y ↦ ?_).trans_eq ?_
  · by_cases hy : y ∈ shadow (K : Set E) u
    · obtain ⟨a, b, hab, hslice⟩ := exists_Icc_slice hu hy
      rw [indicator_of_mem hy, integral_lineDeriv_indicator_eq_sub φ hab hslice]
      linarith [(abs_le.mp (hφ ((y : E) + b • u))).2, (abs_le.mp (hφ ((y : E) + a • u))).1]
    · rw [indicator_of_notMem hy]
      simp [fun t ↦ indicator_of_notMem (fun h ↦ hy (mem_shadow_iff_exists_line.mpr ⟨t, h⟩))
        (1 : E → ℝ)]
  · rw [integral_indicator_const _ hP.isClosed.measurableSet, smul_eq_mul, mul_comm,
      K.projArea_def, hu, one_mul]; rfl

private lemma abs_sub_clamp_le {a x : ℝ} (ha : |a| ≤ 1) :
    |a - max (-1 : ℝ) (min 1 x)| ≤ |a - x| := by
  have ⟨_, _⟩ := abs_le.mp ha
  rcases le_total x (-1) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rcases le_total x 1 with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
    · rw [min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

private lemma integral_abs_inner_outerNormal_le (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    ∫ x : (⊤ : Opens E), |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ|
      ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) ≤ 2 * K.projArea u := by
  set lam := TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)
  have := isFiniteMeasure_variationMeasure K
  have : LocallyCompactSpace (⊤ : Opens E) := (⊤ : Opens E).isOpen.locallyCompactSpace
  let ν (x : (⊤ : Opens E)) : E := -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let s (x : (⊤ : Opens E)) : ℝ := if 0 ≤ ⟪u, ν x⟫_ℝ then 1 else -1
  have hs_abs (x) : |s x| ≤ 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_mul (x) : s x * ⟪u, ν x⟫_ℝ = |⟪u, ν x⟫_ℝ| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hs_int : Integrable s lam := Integrable.of_bound
    (Measurable.ite (measurableSet_le measurable_const
      ((innerSL ℝ u).continuous.measurable.comp TauCeti.measurable_polarDensity.neg))
      measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hs_abs x)
  obtain ⟨g, hg_cpt, hg_L1, hg_cont, hg_int⟩ :=
    hs_int.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let gc (x : E) : ℝ := max (-1 : ℝ) (min 1 (g ⟨x, trivial⟩))
  have hK_cpt := hg_cpt.isCompact.image continuous_subtypeVal
  have hgc_supp : tsupport gc ⊆ Subtype.val '' tsupport g := by
    have hsub : Function.support gc ⊆ Subtype.val '' Function.support g := fun x hx ↦
      ⟨⟨x, trivial⟩, fun hg0 ↦ hx (by simp [gc, hg0]), rfl⟩
    exact closure_minimal (hsub.trans (image_mono subset_closure)) hK_cpt.isClosed
  set M : ℝ := lam.real univ; set A : ℝ := M + 2 * K.projArea u
  have hA : 0 ≤ A := add_nonneg measureReal_nonneg (mul_nonneg zero_le_two (K.projArea_nonneg u))
  set δ : ℝ := ε / (2 * (A + 1)); have hδ_pos : 0 < δ := div_pos hε (by linarith)
  obtain ⟨ψ, -, hψ_dist⟩ := (continuous_const.max (continuous_const.min
    (hg_cont.comp (continuous_id.subtype_mk fun _ ↦ trivial)))).exists_testFunction_dist_le
    (Ω := (⊤ : Opens E)) hK_cpt hgc_supp one_pos (subset_univ _) hδ_pos
  have hψ_le (x : E) : |ψ x| ≤ 1 + δ := by
    have hgc1 : |gc x| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    linarith [abs_sub_abs_le_abs_sub (ψ x) (gc x), Real.dist_eq (ψ x) (gc x) ▸ hψ_dist x]
  have hint_abs := integrable_abs_inner_outerNormal K hu
  have hint_ψ := integrable_mul_inner_outerNormal K hu ψ.continuous (by linarith) hψ_le
  have hdiff_le : (∫ x : (⊤ : Opens E), |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ∂lam) -
      (∫ x : (⊤ : Opens E), ψ x * ⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ ∂lam) ≤
      ε / 2 + M * δ := by
    rw [← integral_sub hint_abs hint_ψ]
    refine (integral_mono_ae (hint_abs.sub hint_ψ)
      (show Integrable (fun x : (⊤ : Opens E) ↦ ‖s x - g x‖ + δ) lam from
        (hs_int.sub hg_int).norm.add (integrable_const δ)) ?_).trans ?_
    · filter_upwards [TauCeti.ae_outerNormal_eq, TauCeti.ae_mem_reducedBoundary] with x hx hmem
      have hinner_le : |⟪u, ν x⟫_ℝ| ≤ 1 := by
        dsimp only [ν]; rw [← hx]
        exact (abs_real_inner_le_norm u _).trans
          (by rw [hu, TauCeti.norm_outerNormal hmem, mul_one])
      dsimp only [Pi.sub_apply]; rw [hx]
      calc |⟪u, ν x⟫_ℝ| - ψ x * ⟪u, ν x⟫_ℝ
          ≤ |(s x - ψ x) * ⟪u, ν x⟫_ℝ| := by
            rw [show |⟪u, ν x⟫_ℝ| - ψ x * ⟪u, ν x⟫_ℝ = (s x - ψ x) * ⟪u, ν x⟫_ℝ by
              rw [← hs_mul x]; ring]; exact le_abs_self _
        _ = |s x - ψ x| * |⟪u, ν x⟫_ℝ| := abs_mul _ _
        _ ≤ |s x - ψ x| := mul_le_of_le_one_right (abs_nonneg _) hinner_le
        _ ≤ |s x - gc x| + |gc x - ψ x| := abs_sub_le (s x) (gc x) (ψ x)
        _ ≤ ‖s x - g x‖ + δ := by
            rw [Real.norm_eq_abs, abs_sub_comm (gc x)]
            exact add_le_add (abs_sub_clamp_le (hs_abs x))
              (by simpa [Real.dist_eq] using hψ_dist x)
    · rw [integral_add (f := fun x ↦ ‖s x - g x‖) (g := fun _ ↦ δ)
        (hs_int.sub hg_int).norm (integrable_const δ), integral_const, smul_eq_mul]
      change (∫ x : (⊤ : Opens E), ‖s x - g x‖ ∂lam) + M * δ ≤ ε / 2 + M * δ; linarith
  have hAδ : A * δ ≤ ε / 2 := by
    rw [show A * δ = (A / (A + 1)) * (ε / 2) by dsimp only [δ]; field_simp]
    exact mul_le_of_le_one_left (half_pos hε).le ((div_le_one (by linarith)).mpr (by linarith))
  linarith [integral_mul_inner_outerNormal_le_two_mul_projArea K hu ψ hψ_le,
    show 2 * (1 + δ) * K.projArea u + M * δ = 2 * K.projArea u + A * δ by dsimp only [A]; ring]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_smooth_midpoint_margin (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1)
    {F : Set (ℝ ∙ u)ᗮ} (hFc : IsCompact F) (hFne : F.Nonempty)
    (hFsub : F ⊆ shadow (interior (K : Set E)) u) :
    ∃ (m : (ℝ ∙ u)ᗮ → ℝ) (δ : ℝ), ContDiff ℝ (⊤ : ℕ∞) m ∧ 0 < δ ∧
      ∀ z ∈ F, (z : E) + (m z - δ) • u ∈ (K : Set E) ∧
        (z : E) + (m z + δ) • u ∈ (K : Set E) := by
  choose t_fn r_fn hr_pos hball_in using (fun y hy ↦ by
    obtain ⟨t, ht⟩ := mem_shadow_iff_exists_line.mp (hFsub hy)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht)
    exact ⟨t, r, hr, hball⟩ : ∀ y ∈ F, ∃ t : ℝ, ∃ r > 0,
      Metric.ball ((y : E) + t • u) r ⊆ interior (K : Set E))
  classical
  let t (y : (ℝ ∙ u)ᗮ) : ℝ := if hy : y ∈ F then t_fn y hy else 0
  let r (y : (ℝ ∙ u)ᗮ) : ℝ := if hy : y ∈ F then r_fn y hy else 1
  have hr_all (y) : 0 < r y := by dsimp only [r]; split_ifs with hy; exacts [hr_pos y hy, one_pos]
  obtain ⟨s₀, hs₀F, hs₀_fin, hFs₀⟩ := hFc.elim_finite_subcover_image
    (c := fun y : (ℝ ∙ u)ᗮ ↦ Metric.ball y (r y / 4)) (fun _ _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (by linarith [hr_all y])))
  let s : Finset (ℝ ∙ u)ᗮ := hs₀_fin.toFinset
  have hFs {z} (hz : z ∈ F) : ∃ i ∈ s, z ∈ Metric.ball i (r i / 4) :=
    let ⟨i, his, hzi⟩ := mem_iUnion₂.mp (hFs₀ hz); ⟨i, hs₀_fin.mem_toFinset.mpr his, hzi⟩
  have hs_ne : s.Nonempty := let ⟨_, hy₀⟩ := hFne; let ⟨y, hys, _⟩ := hFs hy₀; ⟨y, hys⟩
  let β (i : (ℝ ∙ u)ᗮ) : ContDiffBump (0 : (ℝ ∙ u)ᗮ) :=
    ⟨r i / 4, r i / 2, by linarith [hr_all i], by linarith [hr_all i]⟩
  let b_fun (i z : (ℝ ∙ u)ᗮ) : ℝ := β i (z - i)
  have hb_smooth (i) : ContDiff ℝ (⊤ : ℕ∞) (b_fun i) :=
    (β i).contDiff.comp (contDiff_id.sub contDiff_const)
  let c (z : (ℝ ∙ u)ᗮ) : ℝ := ∑ i ∈ s, b_fun i z
  have hc_smooth : ContDiff ℝ (⊤ : ℕ∞) c := ContDiff.sum fun i _ ↦ hb_smooth i
  have hc_ge_one {z} (hz : z ∈ F) : 1 ≤ c z := by
    obtain ⟨i, his, hzi⟩ := hFs hz; rw [Metric.mem_ball, dist_eq_norm] at hzi
    exact ((β i).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hzi.le)) ▸
      Finset.single_le_sum (fun j _ ↦ (β j).nonneg) his
  let D (z : (ℝ ∙ u)ᗮ) : ℝ := c z + Real.smoothTransition (2 - 4 * c z)
  have hD_pos (z) : 0 < D z := by
    dsimp only [D]; rcases le_or_gt (c z) (1 / 4 : ℝ) with h | h
    · have := Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 - 4 * c z)
      linarith [Finset.sum_nonneg (s := s) fun i _ ↦ (β i).nonneg (x := z - i)]
    · linarith [Real.smoothTransition.nonneg (2 - 4 * c z)]
  let m (z : (ℝ ∙ u)ᗮ) : ℝ := (∑ i ∈ s, b_fun i z * t i) / D z
  set δ : ℝ := s.inf' hs_ne (fun i ↦ r i / 3)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ by linarith [hr_all i]
  refine ⟨m, δ, (ContDiff.sum fun i _ ↦ (hb_smooth i).mul contDiff_const).div
    (hc_smooth.add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul hc_smooth)))) (fun z ↦ (hD_pos z).ne'),
    hδ_pos, fun z hz ↦ ?_⟩
  have hc_pos : 0 < c z := by linarith [hc_ge_one hz]
  have hDc : D z = c z := by
    dsimp only [D]; rw [Real.smoothTransition.zero_of_nonpos (by linarith [hc_ge_one hz]), add_zero]
  let s' := s.filter (fun i ↦ b_fun i z ≠ 0); let w (i : (ℝ ∙ u)ᗮ) : ℝ := b_fun i z / c z
  have hw_sum : ∑ i ∈ s', w i = 1 := by
    rw [← Finset.sum_div, Finset.sum_filter_of_ne (fun _ _ h ↦ h), div_self hc_pos.ne']
  have hwm : ∑ i ∈ s', w i * t i = m z := by
    have hfilt : ∑ i ∈ s', b_fun i z * t i = ∑ i ∈ s, b_fun i z * t i :=
      Finset.sum_filter_of_ne fun _ _ hne h0 ↦ hne (by simp [h0])
    simp only [w, m, hDc, div_mul_eq_mul_div, ← Finset.sum_div, hfilt]
  have hpt (sgn : ℝ) (hsgn : |sgn| = 1) : (z : E) + (m z + sgn * δ) • u ∈ (K : Set E) := by
    rw [show (z : E) + (m z + sgn * δ) • u = ∑ i ∈ s', w i • ((z : E) + (t i + sgn * δ) • u) by
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul, smul_smul]
      congr 1; rw [← Finset.sum_smul]; congr 1
      conv_lhs => rw [← hwm, show sgn * δ = (∑ i ∈ s', w i) * (sgn * δ) by rw [hw_sum, one_mul]]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine K.convex.sum_mem (fun i _ ↦ div_nonneg (β i).nonneg hc_pos.le) hw_sum fun i hi ↦ ?_
    obtain ⟨hi_mem, hi_ne⟩ := Finset.mem_filter.mp hi
    have hdist : dist z i < r i / 2 := by
      have hmem : z - i ∈ Function.support (β i) := hi_ne
      rw [(β i).support_eq, Metric.mem_ball, dist_zero_right] at hmem; rwa [dist_eq_norm]
    have hiF : i ∈ F := hs₀F (hs₀_fin.mem_toFinset.mp hi_mem)
    refine interior_subset ((by simp only [t, r, dite_eq_left hiF]; exact hball_in i hiF :
      Metric.ball ((i : E) + t i • u) (r i) ⊆ interior (K : Set E)) ?_)
    rw [Metric.mem_ball, dist_eq_norm,
      show ((z : E) + (t i + sgn * δ) • u) - ((i : E) + t i • u) =
        ((z : E) - (i : E)) + (sgn * δ) • u by rw [add_smul]; abel]
    calc ‖((z : E) - (i : E)) + (sgn * δ) • u‖
        ≤ ‖(z : E) - (i : E)‖ + ‖(sgn * δ) • u‖ := norm_add_le _ _
      _ = dist z i + δ := by
          rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
          exact congrArg (· + δ) (dist_eq_norm z i).symm
      _ < r i := by linarith [Finset.inf'_le (f := fun i ↦ r i / 3) hi_mem, hr_all i]
  exact ⟨by simpa [sub_eq_add_neg] using hpt (-1) (by norm_num), by simpa using hpt 1 (by norm_num)⟩

private lemma two_mul_volume_real_le_integral_abs_inner_of_compact_subset (K : ConvexBody E)
    {u : E} (hu : ‖u‖ = 1) {F : Set (ℝ ∙ u)ᗮ} (hFc : IsCompact F)
    (hFsub : F ⊆ shadow (interior (K : Set E)) u) :
    2 * volume.real F ≤ ∫ x : (⊤ : Opens E),
        |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ|
      ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp only [measureReal_empty, mul_zero]; exact integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨m, δ, hm_smooth, hδ_pos, hmem_pm⟩ :=
    exists_smooth_midpoint_margin K hu hFc hFne hFsub
  let P_u : E →L[ℝ] (ℝ ∙ u)ᗮ :=
    ((ℝ ∙ u)ᗮ.starProjection).codRestrict (ℝ ∙ u)ᗮ (Submodule.starProjection_apply_mem _)
  let h (x : E) : ℝ := 2 * Real.smoothTransition ((⟪u, x⟫_ℝ - m (P_u x) + δ) / (2 * δ)) - 1
  have hPu (y : (ℝ ∙ u)ᗮ) (s : ℝ) : P_u ((y : E) + s • u) = y := Subtype.ext <| by
    change (ℝ ∙ u)ᗮ.starProjection ((y : E) + s • u) = (y : E)
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  have hinner (y : (ℝ ∙ u)ᗮ) (s : ℝ) : ⟪u, (y : E) + s • u⟫_ℝ = s := by
    rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property, zero_add,
      inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  obtain ⟨R, hR_pos, hKR⟩ := K.isBounded.exists_pos_norm_le
  let θ : ContDiffBump (0 : E) := ⟨R, R + 1, hR_pos, by linarith⟩
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨fun x ↦ θ x * h x,
    θ.contDiff.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((((innerSL ℝ u).contDiff.sub (hm_smooth.comp P_u.contDiff)).add contDiff_const).div_const
        _))).sub contDiff_const),
    θ.hasCompactSupport.mul_right, subset_univ _⟩
  have hφ_abs (x : E) : |φ x| ≤ 1 := by
    have hh1 : |h x| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.smoothTransition.nonneg ((⟪u, x⟫_ℝ - m (P_u x) + δ) / (2 * δ))],
       by linarith [Real.smoothTransition.le_one ((⟪u, x⟫_ℝ - m (P_u x) + δ) / (2 * δ))]⟩
    change |θ x * h x| ≤ 1; rw [abs_mul, abs_of_nonneg θ.nonneg]
    exact (mul_le_mul θ.le_one hh1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hφ_eq {x : E} (hx : x ∈ (K : Set E)) : φ x = h x := by
    change θ x * h x = h x
    rw [θ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hKR x hx)), one_mul]
  obtain ⟨hI, heq⟩ := integral_mul_inner_outerNormal_eq_integral_lineJump K hu φ
  refine ((?_ : 2 * volume.real F ≤ _).trans_eq heq.symm).trans
    (integral_mono (integrable_mul_inner_outerNormal K hu φ.continuous zero_le_one hφ_abs)
      (integrable_abs_inner_outerNormal K hu) fun x ↦ (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hφ_abs x))
  rw [show 2 * volume.real F = ∫ y : (ℝ ∙ u)ᗮ, F.indicator (fun _ ↦ (2 : ℝ)) y by
    rw [integral_indicator_const _ hFc.isClosed.measurableSet, smul_eq_mul, mul_comm]]
  refine integral_mono ((integrableOn_const hFc.measure_lt_top.ne).integrable_indicator
    hFc.isClosed.measurableSet) hI fun y ↦ ?_
  by_cases hyK : y ∈ shadow (K : Set E) u
  · obtain ⟨a, b, hab, hslice⟩ := exists_Icc_slice hu hyK
    have hmem {t : ℝ} (ht : t ∈ Set.Icc a b) : (y : E) + t • u ∈ (K : Set E) := by
      change t ∈ {t | (y : E) + t • u ∈ (K : Set E)}; rwa [hslice]
    rw [integral_lineDeriv_indicator_eq_sub φ hab hslice,
      hφ_eq (hmem (right_mem_Icc.mpr hab)), hφ_eq (hmem (left_mem_Icc.mpr hab))]
    by_cases hyF : y ∈ F
    · rw [indicator_of_mem hyF]; obtain ⟨hm_lo, hm_hi⟩ := hmem_pm y hyF
      have h1 : a ≤ m y - δ := (hslice ▸ hm_lo : m y - δ ∈ Set.Icc a b).1
      have h2 : m y + δ ≤ b := (hslice ▸ hm_hi : m y + δ ∈ Set.Icc a b).2
      dsimp only [h]
      rw [hinner, hinner, hPu, hPu,
        Real.smoothTransition.one_of_one_le
          ((one_le_div (by positivity : 0 < 2 * δ)).mpr (by linarith)),
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]; norm_num
    · rw [indicator_of_notMem hyF]; dsimp only [h]; rw [hinner, hinner, hPu, hPu]
      linarith [Real.smoothTransition.monotone (div_le_div_of_nonneg_right
        (by linarith : a - m y + δ ≤ b - m y + δ) (by positivity : 0 ≤ 2 * δ))]
  · rw [indicator_of_notMem fun hy ↦ hyK
      (let ⟨x, hx, hxy⟩ := hFsub hy; ⟨x, interior_subset hx, hxy⟩)]
    simp [fun t ↦ indicator_of_notMem (fun h ↦ hyK (mem_shadow_iff_exists_line.mpr ⟨t, h⟩))
      (1 : E → ℝ)]

/-- **Directional variation formula for a convex body**: for any convex body `K : ConvexBody E`
with nonempty interior and any unit direction `u : E` (`‖u‖ = 1`), integrating `|⟪u, ν_K⟫_ℝ|`
against the perimeter measure `|Dχ_K|` equals twice the projection area `2 * K.projArea u`. -/
theorem integral_abs_inner_outerNormal_eq_two_mul_projArea
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : ‖u‖ = 1) :
    ∫ x : (⊤ : Opens E), |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ|
      ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) = 2 * K.projArea u := by
  refine le_antisymm (integral_abs_inner_outerNormal_le K hu) ?_
  set U := shadow (interior (K : Set E)) u; set P := shadow (K : Set E) u
  have hvol_eq : volume U = volume P := le_antisymm
    (measure_mono fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, interior_subset hx, hxy⟩) <| by
      rw [← measure_interior_of_null_frontier ((convex_shadow K.convex u).addHaar_frontier volume)]
      exact measure_mono (interior_shadow_subset_shadow_interior hK u)
  rw [K.projArea_def, hu, one_mul]; change 2 * volume.real P ≤ _; rw [measureReal_def, ← hvol_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, hFU, hFc, hU_lt⟩ := (isOpen_shadow_of_isOpen isOpen_interior u).measurableSet
    |>.exists_isCompact_lt_add (hvol_eq ▸ (isCompact_shadow K.isCompact u).measure_lt_top.ne)
      (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith : ENNReal.ofReal (ε / 2) ≠ 0)
  have hreal_le : (volume U).toReal ≤ volume.real F + ε / 2 := by
    have hF : volume F ≠ ∞ := hFc.measure_lt_top.ne
    rw [measureReal_def, ← ENNReal.toReal_ofReal (half_pos hε).le,
      ← ENNReal.toReal_add hF ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF, ENNReal.ofReal_ne_top⟩) hU_lt.le
  linarith [two_mul_volume_real_le_integral_abs_inner_of_compact_subset K hu hFc hFU]

/-! ### Sphere integration and Cauchy's surface area formula -/

private lemma integral_sphere_abs_inner_eq_of_norm_eq {v w : E} (hvw : ‖v‖ = ‖w‖) :
    ∫ u : sphere (0 : E) 1, |⟪(u : E), v⟫_ℝ| ∂(volume : Measure E).toSphere =
      ∫ u : sphere (0 : E) 1, |⟪(u : E), w⟫_ℝ| ∂(volume : Measure E).toSphere := by
  let T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (v - w))ᗮ.reflection
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map T fun _ hx ↦ by simpa using hx
  have hg_mp : MeasurePreserving g (volume : Measure E).toSphere (volume : Measure E).toSphere :=
    ⟨T.continuous.measurable.subtype_map _,
      by rw [T.map_toSphere volume, T.measurePreserving.map_eq]⟩
  let gH : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    ⟨⟨g, Subtype.map T.symm fun _ hx ↦ by simpa using hx,
      fun u ↦ Subtype.ext (T.symm_apply_apply u.val), fun u ↦ Subtype.ext
          (T.apply_symm_apply u.val)⟩,
      (T.continuous.comp continuous_subtypeVal).subtype_mk _,
      (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  rw [← hg_mp.integral_comp gH.measurableEmbedding fun u : sphere (0 : E) 1 ↦ |⟪(u : E), w⟫_ℝ|]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    change |⟪(u : E), v⟫_ℝ| = |⟪T (u : E), w⟫_ℝ|
    rw [← Submodule.reflection_sub hvw, T.inner_map_map])

private lemma integral_sphere_abs_inner_mul_perimeter_toReal
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    (∫ u : sphere (0 : E) 1, |⟪(u : E), e₀⟫_ℝ| ∂(volume : Measure E).toSphere) *
        (TauCeti.perimeter volume ⊤ (K : Set E)).toReal =
      2 * ∫ u : sphere (0 : E) 1, K.projArea (u : E) ∂(volume : Measure E).toSphere := by
  set σ := (volume : Measure E).toSphere
  set lam := TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)
  have := isFiniteMeasure_variationMeasure K
  obtain ⟨hloc, hfin⟩ := locallyIntegrableOn_and_finite_variation K
  let ν (x : (⊤ : Opens E)) : E := -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x
  have hν_norm : ∀ᵐ x ∂lam, ‖ν x‖ = 1 :=
    (TauCeti.ae_norm_polarDensity_eq_one hloc hfin).mono fun x hx ↦ by simp only [ν, norm_neg, hx]
  have hF_int : Integrable (fun p : sphere (0 : E) 1 × (⊤ : Opens E) ↦
      |⟪(p.1 : E), ν p.2⟫_ℝ|) (σ.prod lam) := by
    refine Integrable.of_bound (continuous_abs.comp_aestronglyMeasurable
      ((continuous_subtypeVal.comp continuous_fst).measurable.aestronglyMeasurable.inner
        (TauCeti.measurable_polarDensity.neg.comp measurable_snd).aestronglyMeasurable)) 1 ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hν_norm] with p hp
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [(by simp : ‖(p.1 : E)‖ = 1), hp, mul_one])
  calc (∫ u : sphere (0 : E) 1, |⟪(u : E), e₀⟫_ℝ| ∂σ) *
          (TauCeti.perimeter volume ⊤ (K : Set E)).toReal
      = ∫ x : (⊤ : Opens E), (∫ u : sphere (0 : E) 1, |⟪(u : E), ν x⟫_ℝ| ∂σ) ∂lam := by
        rw [integral_congr_ae (hν_norm.mono fun _ hx ↦
          integral_sphere_abs_inner_eq_of_norm_eq (hx.trans he₀.symm)),
          integral_const, smul_eq_mul, measureReal_def, variationMeasure_univ_eq_perimeter,
          mul_comm]
    _ = ∫ u : sphere (0 : E) 1, (∫ x : (⊤ : Opens E), |⟪(u : E), ν x⟫_ℝ| ∂lam) ∂σ :=
        (integral_integral_swap hF_int).symm
    _ = 2 * ∫ u : sphere (0 : E) 1, K.projArea (u : E) ∂σ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun u ↦
          (integral_congr_ae (TauCeti.ae_outerNormal_eq.mono fun _ hx ↦ by rw [hx])).trans
            (integral_abs_inner_outerNormal_eq_two_mul_projArea K hK (by simp)))

/-- **Exact spherical integral of `|⟪u, v⟫_ℝ|`**: in any nontrivial finite-dimensional real inner
product space `E` of dimension `n`, for every unit vector `v` (`‖v‖ = 1`),
`∫ u : sphere 0 1, |⟪u, v⟫_ℝ| ∂volume.toSphere = 2 * ω_{n-1}`. -/
theorem integral_sphere_abs_inner_eq_two_mul_unitBall_volume [Nontrivial E]
    {v : E} (hv : ‖v‖ = 1) :
    ∫ u : sphere (0 : E) 1, |⟪(u : E), v⟫_ℝ| ∂(volume : Measure E).toSphere =
      2 * (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1)) := by
  let B : ConvexBody E := closedBall (0 : E) 1 zero_le_one
  have hrel := integral_sphere_abs_inner_mul_perimeter_toReal B
    ⟨0, by rw [coe_closedBall]; exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 one_pos)⟩
    hv
  have hperim : (TauCeti.perimeter volume ⊤ (B : Set E)).toReal =
      (volume : Measure E).toSphere.real univ := by
    rw [coe_closedBall, TauCeti.perimeter_closedBall one_pos, one_pow, ENNReal.ofReal_one,
      mul_one, ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.toSphere_real_apply_univ,
      measureReal_def]
  set ω : ℝ := Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
    Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1)
  have hint_B : ∫ u : sphere (0 : E) 1, B.projArea (u : E) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ * ω := by
    simp_rw [show ∀ u : sphere (0 : E) 1, B.projArea (u : E) = ω from fun u ↦ by
      rw [projArea_closedBall 0 zero_le_one (u : E), (by simp : ‖(u : E)‖ = 1),
        one_mul, one_pow, one_mul]]
    rw [integral_const, smul_eq_mul]
  rw [hperim, hint_B] at hrel
  have hpos : 0 < (volume : Measure E).toSphere.real univ :=
    Measure.toSphere_real_apply_univ (μ := (volume : Measure E)) ▸
      mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
        (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne)
  nlinarith

/-- **Cauchy's Surface Area Formula (multiplicative Gamma form)**: for any convex body
`K : ConvexBody E` with nonempty interior in a nontrivial finite-dimensional real inner product
space `E`, `ω_{n-1} * (TauCeti.perimeter volume ⊤ K).toReal = ∫ u : sphere 0 1, K.projArea u dσ`. -/
theorem unitBall_volume_sub_one_mul_perimeter_toReal_eq_integral_projArea [Nontrivial E]
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1)) *
      (TauCeti.perimeter volume ⊤ (K : Set E)).toReal =
      ∫ u : sphere (0 : E) 1, K.projArea (u : E) ∂(volume : Measure E).toSphere := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have he₀ : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have hrel := integral_sphere_abs_inner_mul_perimeter_toReal K hK he₀
  rw [integral_sphere_abs_inner_eq_two_mul_unitBall_volume he₀] at hrel; linarith

/-- **Cauchy's Surface Area Formula**: for any convex body `K : ConvexBody E` with nonempty
interior in a nontrivial finite-dimensional real inner product space `E`,
`P(K) = ω_{n-1}⁻¹ * ∫_{S^{n-1}} K.projArea u dσ(u)`, normalized by the unit ball in
`EuclideanSpace ℝ (Fin (finrank ℝ E - 1))`. -/
theorem cauchySurfaceAreaFormula [Nontrivial E]
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (TauCeti.perimeter volume ⊤ (K : Set E)).toReal =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1))⁻¹ *
        ∫ u : sphere (0 : E) 1, K.projArea (u : E) ∂(volume : Measure E).toSphere := by
  have hω : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) =
      Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1) := by
    rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) :=
    hω ▸ div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  rw [← unitBall_volume_sub_one_mul_perimeter_toReal_eq_integral_projArea K hK, ← hω,
    inv_mul_cancel_left₀ hω_pos.ne']

/-- **Cauchy's Surface Area Formula (hyperplane unit ball form)**: normalized by the unit ball in
any codimension-1 hyperplane `(ℝ ∙ e₀)ᗮ` (`e₀ ≠ 0`). -/
theorem cauchySurfaceAreaFormula_hyperplaneBall
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) {e₀ : E} (he₀ : e₀ ≠ 0) :
    (TauCeti.perimeter volume ⊤ (K : Set E)).toReal =
      (volume.real (Metric.ball (0 : (ℝ ∙ e₀)ᗮ) 1))⁻¹ *
        ∫ u : sphere (0 : E) 1, K.projArea (u : E) ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := ⟨⟨e₀, 0, he₀⟩⟩
  rw [show volume.real (Metric.ball (0 : (ℝ ∙ e₀)ᗮ) 1) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) by
    rw [TauCeti.volume_real_unitBall, TauCeti.volume_real_unitBall,
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he₀,
      finrank_euclideanSpace_fin]]
  exact cauchySurfaceAreaFormula K hK

/-- **Cauchy's Surface Area Formula (`ℝ≥0∞` form)**: expresses `TauCeti.perimeter volume ⊤ K`
directly as `ENNReal.ofReal` of the normalized spherical integral of `K.projArea`. -/
theorem perimeter_eq_ofReal_cauchySurfaceAreaFormula [Nontrivial E]
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    TauCeti.perimeter volume ⊤ (K : Set E) =
      ENNReal.ofReal
        ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1))⁻¹ *
          ∫ u : sphere (0 : E) 1, K.projArea (u : E) ∂(volume : Measure E).toSphere) := by
  rw [← cauchySurfaceAreaFormula K hK,
    ENNReal.ofReal_toReal (K.convex.perimeter_lt_top K.isBounded).ne]

/-! ### Degenerate convex bodies and perimeter monotonicity -/

/-- A convex body with empty interior has zero perimeter. -/
theorem perimeter_eq_zero_of_interior_eq_empty (K : ConvexBody E)
    (hK : interior (K : Set E) = ∅) :
    TauCeti.perimeter volume ⊤ (K : Set E) = 0 := by
  rw [TauCeti.perimeter_congr_ae (t := ∅) (ae_restrict_of_ae
    (ae_eq_empty.mpr (K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr hK))),
    TauCeti.perimeter_empty]

/-- In dimension at least `2`, a convex body with empty interior has zero projection area in some
unit direction `ξ ∈ sphere 0 1`. -/
theorem exists_projArea_eq_zero_of_interior_eq_empty (hdim : 2 ≤ finrank ℝ E)
    (K : ConvexBody E) (hK : interior (K : Set E) = ∅) :
    ∃ ξ ∈ sphere (0 : E) 1, K.projArea ξ = 0 := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  set V := (affineSpan ℝ (K : Set E)).direction
  have hV_ne_top : V ≠ ⊤ := fun htop ↦
    (K.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨x₀, subset_affineSpan ℝ _ hx₀⟩).mp htop)).ne_empty hK
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Vᗮ) fun hbot ↦
    hV_ne_top (by simpa [hbot] using (Submodule.orthogonal_orthogonal V).symm)
  have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos <| by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hv_ne]; omega
  obtain ⟨ξ₀, hξ₀_ne⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
  set ξ : E := ‖(ξ₀ : E)‖⁻¹ • (ξ₀ : E)
  have hξ_norm : ‖ξ‖ = 1 := norm_smul_inv_norm (Subtype.coe_ne_coe.mpr hξ₀_ne)
  refine ⟨ξ, by simp [hξ_norm], ?_⟩
  have hv_orth : v ∈ (ℝ ∙ ξ)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      show ⟪ξ, v⟫_ℝ = ‖(ξ₀ : E)‖⁻¹ * ⟪(ξ₀ : E), v⟫_ℝ by simp [ξ, inner_smul_left],
      real_inner_comm v (ξ₀ : E), Submodule.mem_orthogonal_singleton_iff_inner_right.mp ξ₀.property,
      mul_zero]
  let v' : (ℝ ∙ ξ)ᗮ := ⟨v, hv_orth⟩
  let y₀ : (ℝ ∙ ξ)ᗮ := ⟨(ℝ ∙ ξ)ᗮ.starProjection x₀, Submodule.starProjection_apply_mem _ x₀⟩
  have hsub : shadow (K : Set E) ξ ⊆ y₀ +ᵥ ((ℝ ∙ v')ᗮ : Set (ℝ ∙ ξ)ᗮ) := by
    rintro y ⟨x, hx, hxy⟩
    refine ⟨y - y₀, ?_, add_sub_cancel y₀ y⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪v, (y : E) - (y₀ : E)⟫_ℝ = 0; rw [← hxy]
    change ⟪v, (ℝ ∙ ξ)ᗮ.starProjection x - (ℝ ∙ ξ)ᗮ.starProjection x₀⟫_ℝ = 0; rw [← map_sub]
    have horth := Submodule.inner_right_of_mem_orthogonal hv_orth
      ((ℝ ∙ ξ)ᗮ.sub_starProjection_mem_orthogonal (x - x₀))
    have hdiff : ⟪v, x - x₀⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hx₀))
        hv_mem
    rw [inner_sub_right] at horth; linarith
  have hv'_ne_top : (ℝ ∙ v')ᗮ ≠ ⊤ := fun htop ↦ hv_ne <| by
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (htop ▸ trivial : v' ∈ (ℝ ∙ v')ᗮ)
    exact inner_self_eq_zero.mp (h0 : ⟪v, v⟫_ℝ = 0)
  rw [K.projArea_def, hξ_norm, one_mul]
  change volume.real (shadow (K : Set E) ξ) = 0
  rw [measureReal_def, measure_mono_null hsub
    (by rw [measure_vadd]; exact Measure.addHaar_submodule volume _ hv'_ne_top),
    ENNReal.toReal_zero]

/-- **Monotonicity of perimeter from projection areas (dimension `≥ 1`)**: if `L` has nonempty
interior and `K.projArea ξ ≤ L.projArea ξ` for all unit directions `ξ`, then `P(K) ≤ P(L)`. -/
theorem perimeter_le_of_forall_projArea_le_of_nonempty_interior [Nontrivial E]
    {K L : ConvexBody E} (hL : (interior (L : Set E)).Nonempty)
    (h : ∀ ξ ∈ sphere (0 : E) 1, K.projArea ξ ≤ L.projArea ξ) :
    TauCeti.perimeter volume ⊤ (K : Set E) ≤ TauCeti.perimeter volume ⊤ (L : Set E) := by
  rcases (interior (K : Set E)).eq_empty_or_nonempty with hKe | hK
  · rw [perimeter_eq_zero_of_interior_eq_empty K hKe]; exact bot_le
  · rw [perimeter_eq_ofReal_cauchySurfaceAreaFormula K hK,
      perimeter_eq_ofReal_cauchySurfaceAreaFormula L hL]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (integral_mono
      (((K.continuous_projArea hK).comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((L.continuous_projArea hL).comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun u ↦ h u.val u.property)
      (inv_nonneg.mpr measureReal_nonneg))

/-- **Monotonicity of perimeter from projection areas in dimension `≥ 2`**: no nonempty-interior
assumption is needed on either `K` or `L`. -/
theorem perimeter_le_of_forall_projArea_le (hdim : 2 ≤ finrank ℝ E)
    {K L : ConvexBody E} (h : ∀ ξ ∈ sphere (0 : E) 1, K.projArea ξ ≤ L.projArea ξ) :
    TauCeti.perimeter volume ⊤ (K : Set E) ≤ TauCeti.perimeter volume ⊤ (L : Set E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  rcases (interior (K : Set E)).eq_empty_or_nonempty with hKe | hK
  · rw [perimeter_eq_zero_of_interior_eq_empty K hKe]; exact bot_le
  · rcases (interior (L : Set E)).eq_empty_or_nonempty with hLe | hL
    · obtain ⟨ξ, hξ, hL0⟩ := exists_projArea_eq_zero_of_interior_eq_empty hdim L hLe
      linarith [K.projArea_pos_of_nonempty_interior hK (u := ξ) (by rintro rfl; simp at hξ), h ξ hξ]
    · exact perimeter_le_of_forall_projArea_le_of_nonempty_interior hL h

/-- If a linear isometry `φ` fixing `ξ` maps the orthogonal projection of `K` into a translate
(inside `(ℝ ∙ ξ)ᗮ`) of the orthogonal projection of `L`, then `K.projArea ξ ≤ L.projArea ξ`. -/
theorem projArea_le_of_exists_affine_starProjection_subset {K L : ConvexBody E} {ξ : E}
    (φ : E ≃ₗᵢ[ℝ] E) (hφ : φ ξ = ξ) {w : E} (hw : w ∈ (ℝ ∙ ξ)ᗮ)
    (hsub : (w +ᵥ (φ '' ((ℝ ∙ ξ)ᗮ.starProjection '' (K : Set E)))) ⊆
      (ℝ ∙ ξ)ᗮ.starProjection '' (L : Set E)) :
    K.projArea ξ ≤ L.projArea ξ := by
  have hmaps {ψ : E ≃ₗᵢ[ℝ] E} (hψ : ψ ξ = ξ) : ∀ y ∈ (ℝ ∙ ξ)ᗮ, ψ y ∈ (ℝ ∙ ξ)ᗮ := fun y hy ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢; rw [← hψ, ψ.inner_map_map, hy]
  have hsymm : φ.symm ξ = ξ := (by simpa using congrArg φ.symm hφ : ξ = φ.symm ξ).symm
  let φ_perp : (ℝ ∙ ξ)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ ξ)ᗮ :=
    { toFun := fun y ↦ ⟨φ (y : E), hmaps hφ y y.property⟩
      invFun := fun y ↦ ⟨φ.symm (y : E), hmaps hsymm y y.property⟩
      left_inv := fun y ↦ Subtype.ext (φ.symm_apply_apply (y : E))
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply (y : E))
      map_add' := fun x y ↦ Subtype.ext (map_add φ (x : E) (y : E))
      map_smul' := fun c x ↦ Subtype.ext (map_smul φ c (x : E))
      norm_map' := fun x ↦ φ.norm_map (x : E) }
  let w' : (ℝ ∙ ξ)ᗮ := ⟨w, hw⟩
  have hvol_eq : volume (w' +ᵥ (φ_perp '' shadow (K : Set E) ξ)) =
      volume (shadow (K : Set E) ξ) := by
    rw [measure_vadd, φ_perp.image_eq_preimage_symm]
    exact φ_perp.symm.measurePreserving.measure_preimage_equiv
      (f := φ_perp.symm.toMeasurableEquiv) _
  rw [K.projArea_def, L.projArea_def]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ξ)
  change volume.real (shadow (K : Set E) ξ) ≤ volume.real (shadow (L : Set E) ξ)
  rw [measureReal_def, measureReal_def, ← hvol_eq]
  refine ENNReal.toReal_mono (isCompact_shadow L.isCompact ξ).measure_lt_top.ne (measure_mono ?_)
  rintro _ ⟨_, ⟨u, ⟨x, hx, hxu⟩, rfl⟩, rfl⟩
  exact hsub ⟨φ (u : E), ⟨(u : E), ⟨x, hx, hxu⟩, rfl⟩, rfl⟩

/-- Special case of `projArea_le_of_exists_affine_starProjection_subset` with zero translation. -/
theorem projArea_le_of_exists_linearIsometryEquiv_starProjection_subset {K L : ConvexBody E} {ξ : E}
    (φ : E ≃ₗᵢ[ℝ] E) (hφ : φ ξ = ξ)
    (hsub : φ '' ((ℝ ∙ ξ)ᗮ.starProjection '' (K : Set E)) ⊆
      (ℝ ∙ ξ)ᗮ.starProjection '' (L : Set E)) :
    K.projArea ξ ≤ L.projArea ξ :=
  projArea_le_of_exists_affine_starProjection_subset φ hφ (Submodule.zero_mem _)
    (by simpa using hsub)

/-- **Monotonicity of perimeter under affine-congruent projection containment** (`dim ≥ 2`). -/
theorem perimeter_le_of_forall_exists_affine_starProjection_subset (hdim : 2 ≤ finrank ℝ E)
    {K L : ConvexBody E}
    (h : ∀ ξ ∈ sphere (0 : E) 1, ∃ (φ : E ≃ₗᵢ[ℝ] E) (w : E),
      φ ξ = ξ ∧ w ∈ (ℝ ∙ ξ)ᗮ ∧
        (w +ᵥ (φ '' ((ℝ ∙ ξ)ᗮ.starProjection '' (K : Set E)))) ⊆
          (ℝ ∙ ξ)ᗮ.starProjection '' (L : Set E)) :
    TauCeti.perimeter volume ⊤ (K : Set E) ≤ TauCeti.perimeter volume ⊤ (L : Set E) :=
  perimeter_le_of_forall_projArea_le hdim fun ξ hξ ↦
    let ⟨φ, _, hφ, hw, hsub⟩ := h ξ hξ
    projArea_le_of_exists_affine_starProjection_subset φ hφ hw hsub

/-- **Monotonicity of perimeter under linear-isometric projection containment** (`dim ≥ 2`). -/
theorem perimeter_le_of_forall_exists_linearIsometryEquiv_starProjection_subset
    (hdim : 2 ≤ finrank ℝ E) {K L : ConvexBody E}
    (h : ∀ ξ ∈ sphere (0 : E) 1, ∃ φ : E ≃ₗᵢ[ℝ] E, φ ξ = ξ ∧
      φ '' ((ℝ ∙ ξ)ᗮ.starProjection '' (K : Set E)) ⊆ (ℝ ∙ ξ)ᗮ.starProjection '' (L : Set E)) :
    TauCeti.perimeter volume ⊤ (K : Set E) ≤ TauCeti.perimeter volume ⊤ (L : Set E) :=
  perimeter_le_of_forall_projArea_le hdim fun ξ hξ ↦
    let ⟨φ, hφ, hsub⟩ := h ξ hξ
    projArea_le_of_exists_linearIsometryEquiv_starProjection_subset φ hφ hsub

end DirectionalVariation

section Witnesses

private lemma volume_real_unitBall_euclideanFinOne :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq,
    show Real.pi ^ ((1 : ℝ) / 2) = √Real.pi from (Real.sqrt_eq_rpow Real.pi).symm]
  have : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'; field_simp

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: the closed unit ball `closedBall 0 1` has
nonempty interior, perimeter `2 * π`, and spherical projection integral `4 * π`. -/
theorem cauchySurfaceArea_unitBall_euclideanFinTwo :
    let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    (interior (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (TauCeti.perimeter volume ⊤ (B : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 2 * Real.pi ∧
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, B.projArea (u : EuclideanSpace ℝ (Fin 2))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = 4 * Real.pi := by
  intro B
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; simp
  refine ⟨⟨0, by
      rw [coe_closedBall]; exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 one_pos)⟩,
    by rw [coe_closedBall, TauCeti.perimeter_closedBall one_pos, one_pow, ENNReal.ofReal_one,
         mul_one, ENNReal.toReal_mul, ENNReal.toReal_natCast, finrank_euclideanSpace_fin,
         ← measureReal_def, hvol]; norm_num, ?_⟩
  simp_rw [show ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      B.projArea (u : EuclideanSpace ℝ (Fin 2)) = 2 from fun u ↦ by
    rw [projArea_unitBall_euclideanFinTwo, (by simp : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1),
      mul_one]]
  rw [integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, hvol]; norm_num; ring

private lemma projArea_unitSegmentEuclideanFinTwo {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    unitSegmentEuclideanFinTwo.projArea u = 2 * |u 1| := by
  have hdim : finrank ℝ (ℝ ∙ u)ᗮ = 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one
      (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)), finrank_euclideanSpace_fin]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let w : (ℝ ∙ u)ᗮ := ⟨(ℝ ∙ u)ᗮ.starProjection e₀, Submodule.starProjection_apply_mem _ _⟩
  have hw_val : (w : EuclideanSpace ℝ (Fin 2)) = e₀ - u 0 • u := by
    have hproj := Submodule.starProjection_eq_self_iff.mpr (by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        show ⟪u, e₀⟫_ℝ = u 0 by simp [e₀, EuclideanSpace.inner_single_right], sub_self] :
      e₀ - u 0 • u ∈ (ℝ ∙ u)ᗮ)
    rwa [map_sub, map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
      smul_zero, sub_zero] at hproj
  have hw_norm : ‖w‖ = |u 1| := by
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsq : ‖w‖ ^ 2 = |u 1| ^ 2 := by
      change ‖(w : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = _
      rw [hw_val, norm_sub_sq_real, (by simp [e₀, PiLp.norm_single] : ‖e₀‖ = 1), one_pow,
        norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right,
        show ⟪e₀, u⟫_ℝ = u 0 by simp [e₀, EuclideanSpace.inner_single_left], sq_abs]; linarith
    simpa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq
  have hshadow : shadow (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) u =
      Metric.closedBall (0 : (ℝ ∙ u)ᗮ) |u 1| := by
    ext y; rw [mem_closedBall_zero_iff]; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy_le ↦ ?_⟩
    · rw [SetLike.mem_coe, mem_unitSegmentEuclideanFinTwo] at hx
      have hy_eq : y = x 0 • w := Subtype.ext <| by
        rw [← hxy]; conv_lhs => rw [show x = x 0 • e₀ by ext i; fin_cases i <;> simp [e₀, hx.2]]
        rw [map_smul]; rfl
      rw [hy_eq, norm_smul, hw_norm, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx.1)
    · by_cases hw0 : w = 0
      · have hy0 : y = 0 := norm_le_zero_iff.mp (by rwa [← hw_norm, hw0, norm_zero] at hy_le)
        refine ⟨0, ?_, by rw [map_zero, hy0]; rfl⟩
        rw [SetLike.mem_coe, mem_unitSegmentEuclideanFinTwo]
        exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩
      · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
          (by rw [show (ℝ ∙ w) = ⊤ from
                Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hw0, hdim])]
              trivial : y ∈ ℝ ∙ w)
        refine ⟨t • e₀, ?_, by rw [map_smul]; exact congrArg Subtype.val ht⟩
        rw [SetLike.mem_coe, mem_unitSegmentEuclideanFinTwo]
        rw [← ht, norm_smul, Real.norm_eq_abs, hw_norm] at hy_le
        exact ⟨abs_le.mp (by simpa [e₀] using
          (mul_le_iff_le_one_left (hw_norm ▸ norm_pos_iff.mpr hw0)).mp hy_le), by simp [e₀]⟩
  rw [unitSegmentEuclideanFinTwo.projArea_def, hu, one_mul]
  change volume.real (shadow (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) u) = _
  rw [hshadow, TauCeti.volume_real_closedBall_of_finrank_eq_one hdim 0 (abs_nonneg _)]

/-- Sharpness witness 1: dropping `(interior K).Nonempty` breaks Cauchy's surface area formula.
For `unitSegmentEuclideanFinTwo = [-1, 1] × {0} ⊆ ℝ²`, the perimeter is `0` while the spherical
integral of `projArea` equals `8`, so `P(K) ≠ ω₁⁻¹ * ∫ K.projArea dσ`. -/
theorem not_cauchySurfaceArea_unitSegmentEuclideanFinTwo :
    interior (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
      (TauCeti.perimeter volume ⊤
        (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 0 ∧
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          unitSegmentEuclideanFinTwo.projArea (u : EuclideanSpace ℝ (Fin 2))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = 8 ∧
      (TauCeti.perimeter volume ⊤
        (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))).toReal ≠
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹ *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            unitSegmentEuclideanFinTwo.projArea (u : EuclideanSpace ℝ (Fin 2))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  have hE := not_isBounded_setOf_projArea_le_one_unitSegmentEuclideanFinTwo.1
  have hP0 : (TauCeti.perimeter volume ⊤
      (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 0 := by
    rw [perimeter_eq_zero_of_interior_eq_empty _ hE, ENNReal.toReal_zero]
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hI8 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      unitSegmentEuclideanFinTwo.projArea (u : EuclideanSpace ℝ (Fin 2))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = 8 := by
    simp_rw [show ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        unitSegmentEuclideanFinTwo.projArea (u : EuclideanSpace ℝ (Fin 2)) =
          2 * |⟪(u : EuclideanSpace ℝ (Fin 2)), e₁⟫_ℝ| from fun u ↦ by
      rw [projArea_unitSegmentEuclideanFinTwo (by simp)]
      congr 2; simp [e₁, EuclideanSpace.inner_single_right]]
    rw [integral_const_mul,
      integral_sphere_abs_inner_eq_two_mul_unitBall_volume (by simp [e₁, PiLp.norm_single]),
      finrank_euclideanSpace_fin]
    have hbal := volume_real_unitBall_euclideanFinOne
    rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin] at hbal
    norm_num at hbal ⊢; linarith
  exact ⟨hE, hP0, hI8, by rw [hP0, hI8, volume_real_unitBall_euclideanFinOne]; norm_num⟩

/-- Sharpness witness 2: in `EuclideanSpace ℝ (Fin 1)`, dropping `2 ≤ finrank ℝ E` (and
`(interior L).Nonempty`) breaks perimeter monotonicity from projection areas: `closedBall 0 1` and
`singleton 0` have identical projection area `1` in every unit direction, yet perimeter `2 ≠ 0`. -/
theorem not_perimeter_le_of_forall_projArea_le_euclideanFinOne :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 zero_le_one
    let L : ConvexBody (EuclideanSpace ℝ (Fin 1)) := singleton (0 : EuclideanSpace ℝ (Fin 1))
    (∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, K.projArea ξ = 1 ∧ L.projArea ξ = 1) ∧
      TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 1))) = 2 ∧
      TauCeti.perimeter volume ⊤ (L : Set (EuclideanSpace ℝ (Fin 1))) = 0 ∧
      ¬ (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 1))) ≤
          TauCeti.perimeter volume ⊤ (L : Set (EuclideanSpace ℝ (Fin 1)))) := by
  intro K L
  have hPK : TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
    rw [coe_closedBall, TauCeti.perimeter_closedBall one_pos, finrank_euclideanSpace_fin,
      ← ofReal_measureReal measure_ball_lt_top.ne, volume_real_unitBall_euclideanFinOne]; norm_num
  have hPL : TauCeti.perimeter volume ⊤ (L : Set (EuclideanSpace ℝ (Fin 1))) = 0 :=
    perimeter_eq_zero_of_interior_eq_empty L
      ((L.convex.addHaar_eq_zero_iff_interior_eq_empty (μ := volume)).mp
        (by rw [coe_singleton]; exact measure_singleton 0))
  refine ⟨fun ξ hξ ↦ ?_, hPK, hPL, by rw [hPK, hPL]; norm_num⟩
  have hξ_norm : ‖ξ‖ = 1 := by simpa using hξ
  have hdim0 : finrank ℝ (ℝ ∙ ξ)ᗮ = 0 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one
      (norm_ne_zero_iff.mp (hξ_norm ▸ one_ne_zero)), finrank_euclideanSpace_fin]
  have : Subsingleton (ℝ ∙ ξ)ᗮ := Module.finrank_zero_iff.mp hdim0
  refine ⟨by rw [projArea_closedBall 0 zero_le_one ξ, hξ_norm, finrank_euclideanSpace_fin]
             norm_num, ?_⟩
  rw [L.projArea_def, hξ_norm, one_mul]
  change volume.real (shadow (L : Set (EuclideanSpace ℝ (Fin 1))) ξ) = 1
  rw [show shadow (L : Set (EuclideanSpace ℝ (Fin 1))) ξ = Metric.ball (0 : (ℝ ∙ ξ)ᗮ) 1 by
    ext y; simp only [Metric.mem_ball, dist_zero_right, Subsingleton.elim y 0, norm_zero,
      zero_lt_one, iff_true]; exact ⟨0, by simp [L], by simp⟩,
    TauCeti.volume_real_unitBall, hdim0]; norm_num

end Witnesses

end ConvexBody

end

end
