/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ProjectiveCosineLaw
public import PaperLib.Geometry.Riemannian.ParallelTransport

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve

/-!
# Cut-Locus Parallel Transport and `ℝℙ²` Holonomy in `UnitCurvatureCP d`

This module establishes the Levi-Civita parallel-transport and holonomy identities of complex
projective space `UnitCurvatureCP d` equipped with the unit-curvature Fubini–Study metric
`g₁ = 2 g_FS` (`1 / 4 ≤ K ≤ 1`):

1. `ComplexProjective.cutLocus_parallelTransport_inner_eq_cos_psi`: parallel transport of
   `γ_AX'(π)` along the minimizing geodesic `γ_XE` to `E` has inner product `cos ψ` with
   `γ_AE'(π)`.
2. `ComplexProjective.realProjective_closedGeodesic_holonomy_neg`: parallel transport around the
   closed geodesic `σ(s) = [0 : cos(s/2) : sin(s/2)]` of length `2 π` negates a unit normal vector
   tangent to `ℝℙ²`.

## Main declarations

- `ComplexProjective.cutLocus_parallelTransport_inner_eq_cos_psi`
- `ComplexProjective.realProjective_closedGeodesic_holonomy_neg`

## References

* Mikhail G. Katz, *Mutually unbiased bases via complex projective trigonometry*,
  arXiv:2405.20873 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Function Manifold Matrix
open Module Projectivization Set Topology
open scoped ContDiff ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

namespace ComplexProjective
open TauCeti
open TauCeti.Manifold

private abbrev instFinDimRealFinComplexHol (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexHol

section ParallelTransportAndHolonomy

private theorem isGeodesicCurveOn_unitCPGeodesic {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic hu hv huv) s :=
  (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_unitCPGeodesic hu hv huv)).mono hs (subset_univ s)

private theorem tangentSpaceCast_eq_of_heq {d : ℕ} {p₁ p₂ q₁ q₂ : UnitCurvatureCP d}
    (hp : p₁ = q₁) (hq : p₂ = q₂)
    {v₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p₁} {v₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) q₁}
    (hv : HEq v₁ v₂) :
    tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) p₁ p₂ v₁ =
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) q₁ q₂ v₂ := by
  subst hp; subst hq; cases eq_of_heq hv; rfl

private theorem alongCurveWithin_tangentSpaceCast_eq_zero {d : ℕ}
    (cov : _root_.CovariantDerivative 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)
      (fun x : UnitCurvatureCP d ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    {γ₁ γ₂ : ℝ → UnitCurvatureCP d} {V₁ : ∀ t, TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ₁ t)}
    {s : Set ℝ} {t : ℝ} (heq : EqOn γ₁ γ₂ s) (ht : t ∈ s)
    (hzero : alongCurveWithin cov γ₁ V₁ s t = 0) :
    alongCurveWithin cov γ₂ (fun u ↦ tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ u) (γ₂ u) (V₁ u)) s t =
      0 := by
  have hpt : γ₁ t = γ₂ t := heq ht
  have hev_sec : EqOn (sectionCoord ℝ (F := Fin d → ℂ) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := Fin d → ℂ) γ₂
        (fun u ↦ tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t)) s :=
    fun u hu ↦ by
      have htot : TotalSpace.mk' (Fin d → ℂ) (γ₁ u) (V₁ u) =
          TotalSpace.mk' (Fin d → ℂ) (γ₂ u)
            (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ u) (γ₂ u) (V₁ u)) :=
        TotalSpace.ext (heq hu) (TauCeti.heq_tangentSpaceCast (heq hu) (V₁ u)).symm
      rw [sectionCoord_apply, sectionCoord_apply]
      exact congrArg (fun z : TangentBundle 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d) ↦
        (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) (γ₂ t)).continuousLinearMapAt
          ℝ z.proj z.snd) htot
  have hinchart : alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t =
      alongCurveInChartWithin cov γ₂
        (fun u ↦ tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ u) (γ₂ u) (V₁ u)) s (γ₂ t) t := by
    have hchart : EqOn (extChartAt 𝓘(ℝ, Fin d → ℂ) (γ₂ t) ∘ γ₁)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (γ₂ t) ∘ γ₂) s :=
      fun u hu ↦ congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) (γ₂ t)) (heq hu)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr hev_sec (hev_sec ht), hev_sec ht,
      derivWithin_congr hchart (hchart ht), hpt]
  rw [alongCurveWithin_apply, ← hinchart]; rw [alongCurveWithin_apply] at hzero
  have h1 : alongCurveInChartWithin cov γ₁ V₁ s (γ₁ t) t =
      alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t := by rw [hpt]
  rw [h1] at hzero
  have hsymm : ∀ (q : UnitCurvatureCP d), q = γ₂ t → ∀ x : Fin d → ℂ,
      HEq ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) q).symmL ℝ q x)
        ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) (γ₂ t)).symmL ℝ (γ₂ t) x) :=
    fun q hq x ↦ by subst hq; rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

/-- Restriction of `geodesicParallelSection` from `Icc a b` to a subinterval `Icc a b'`. -/
private theorem geodesicParallelSection_restrict {d : ℕ}
    {γ : ℝ → UnitCurvatureCP d} {a b b' : ℝ}
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ (Icc a b))
    (hb' : b' ≤ b) (hab' : a < b')
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ a)) {t : ℝ} (ht : t ∈ Icc a b') :
    geodesicParallelSection (hγ.mono (uniqueDiffOn_Icc hab') (Icc_subset_Icc_right hb'))
        hab'.le v t =
      geodesicParallelSection hγ (hab'.le.trans hb') v t := by
  have hsub : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb'
  refine (eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
    (hγ.mono (uniqueDiffOn_Icc hab') hsub) hab'.le
    (fun r hr ↦ (differentiableWithinAt_sectionCoord γ _
      ((contMDiffOn_geodesicParallelSection hγ (hab'.le.trans hb') v r
        (hsub hr)).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mono hsub)
    (fun r hr ↦ by
      have hal := alongCurveWithin_subset
        (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)) γ
        (geodesicParallelSection hγ (hab'.le.trans hb') v) hsub
        (uniqueDiffOn_Icc hab' r hr)
        (differentiableWithinAt_sectionCoord γ _
          ((contMDiffOn_geodesicParallelSection hγ (hab'.le.trans hb') v r
            (hsub hr)).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt _ _ _))
        (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
          (((contMDiffAt_extChartAt' (mem_chart_source (Fin d → ℂ) (γ r))).comp_contMDiffWithinAt
            r (hγ.contMDiffOn r (hsub hr))).mdifferentiableWithinAt (by simp)))
      rw [hal, alongCurveWithin_geodesicParallelSection hγ (hab'.le.trans hb') v (hsub hr)])
    (geodesicParallelSection_apply_left hγ (hab'.le.trans hb') v) ht).symm

/-- Naturality of `geodesicParallelSection` under a `RiemannianIsometry` `Φ`. -/
private theorem mfderiv_geodesicParallelSection {d : ℕ}
    (Φ : RiemannianIsometry 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (UnitCurvatureCP d) (UnitCurvatureCP d))
    {γ : ℝ → UnitCurvatureCP d} {a b : ℝ}
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ a)) {t : ℝ} (ht : t ∈ Icc a b) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (γ t) (geodesicParallelSection hγ hab v t) =
      geodesicParallelSection (Φ.isGeodesicCurveOn_comp_iff.mpr hγ) hab
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (γ a) v) t := by
  have hV_coord (s : ℝ) (hs : s ∈ Icc a b) :
      DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := Fin d → ℂ) γ (geodesicParallelSection hγ hab v) (γ s)) (Icc a b) s :=
    differentiableWithinAt_sectionCoord γ (geodesicParallelSection hγ hab v)
      ((contMDiffOn_geodesicParallelSection hγ hab v s hs).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) _)
  refine eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
    (Φ.isGeodesicCurveOn_comp_iff.mpr hγ) hab
    (fun s hs ↦
      Φ.isLocalRiemannianIsometry.contMDiff.contMDiffAt.differentiableWithinAt_sectionCoord_mfderiv
        (by simp) (hγ.mdifferentiableOn s hs) (hV_coord s hs))
    (fun s hs ↦ by
      rw [← Φ.isLocalRiemannianIsometry.mfderiv_alongCurveWithin (hγ.mdifferentiableOn s hs)
        (hV_coord s hs), alongCurveWithin_geodesicParallelSection hγ hab v hs, map_zero])
    (by rw [geodesicParallelSection_apply_left]) ht

/-- Explicit affine-chart differentiability of `sectionCoord` for a vector field pushed forward
along `unitCPAffineMap i`. -/
private theorem differentiableWithinAt_sectionCoord_unitCPAffineMap {d : ℕ} (i : Fin (d + 1))
    {z V : ℝ → Fin d → ℂ} {s : Set ℝ} {t : ℝ}
    (hz : DifferentiableWithinAt ℝ z s t) (hV : DifferentiableWithinAt ℝ V s t) :
    DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := Fin d → ℂ) (unitCPAffineMap i ∘ z)
        (fun r ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) (z r)
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z r)).symm (V r)))
        ((unitCPAffineMap i ∘ z) t)) s t := by
  have hsec : sectionCoord ℝ (F := Fin d → ℂ) z
      (fun r ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z r)).symm (V r)) (z t) = V := by
    funext r
    rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  exact (contMDiff_unitCPAffineMap i).contMDiffAt.differentiableWithinAt_sectionCoord_mfderiv
    (by simp) hz.mdifferentiableWithinAt (by rwa [hsec])

/-- Model-case parallel field in the `1`-st affine chart along `β(s) = [0 : cos(s/2) : sin(s/2)]`
for `s ∈ [a, b] ⊆ (-π, π)`: `V_c(s) = (c / cos(s/2), 0, ..., 0)` is Levi-Civita parallel. -/
private theorem parallelSection_chartOne_e1_e2 {d : ℕ} (hd : 2 ≤ d)
    {a b : ℝ} (hab : a < b) (ha : -Real.pi < a) (hb : b < Real.pi) (c : ℂ) :
    let e₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    let e₂ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨2, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [e₂, Fin.ext_iff]
    let β := unitCPGeodesic he₁ he₂ he₁₂
    have hβ_geod : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) β (Icc a b) :=
      isGeodesicCurveOn_unitCPGeodesic he₁ he₂ he₁₂ (uniqueDiffOn_Icc hab)
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    let j₀ : Fin d := ⟨0, by omega⟩
    let j₁ : Fin d := ⟨1, by omega⟩
    let z : ℝ → Fin d → ℂ := fun s ↦ Pi.single j₁ (Real.tan (s / 2) : ℂ)
    let V : ℝ → Fin d → ℂ := fun s ↦ Pi.single j₀ (c / (Real.cos (s / 2) : ℂ))
    (∀ s ∈ Icc a b, β s = unitCPAffineMap i₁ (z s)) ∧
    ∀ s ∈ Icc a b,
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (z s)) (β s)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z s)
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z s)).symm (V s))) =
      geodesicParallelSection hβ_geod hab.le
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (z a)) (β a)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z a)
            ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z a)).symm (V a)))) s := by
  intro e₁ e₂ he₁ he₂ he₁₂ β hβ_geod i₁ j₀ j₁ z V
  have hab_lt : a < b := hab
  have hab : a ≤ b := hab_lt.le
  have hcos_pos : ∀ s ∈ Ioo (-Real.pi) Real.pi, 0 < Real.cos (s / 2) := fun s hs ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hIcc_sub : Icc a b ⊆ Ioo (-Real.pi) Real.pi := fun s hs ↦
    ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hβ_eq : EqOn β (unitCPAffineMap i₁ ∘ z) (Ioo (-Real.pi) Real.pi) := fun s hs ↦ by
    have hc_ne : (Real.cos (s / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcos_pos s hs).ne'
    change unitCPMk (unitCPGeodesicVec e₁ e₂ s) _ =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d) ((affineChart (K := ℂ) i₁).symm (z s))
    rw [unitCPMk_def, affineChart_symm_apply]
    congr 1
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(Real.cos (s / 2) : ℂ), ?_⟩
    ext k
    have hsucc : i₁.succAbove j₁ = (⟨2, by omega⟩ : Fin (d + 1)) := by
      ext; simp [Fin.succAbove, i₁, j₁]
    by_cases hk1 : k = i₁
    · subst hk1
      have hne2 : i₁ ≠ (⟨2, by omega⟩ : Fin (d + 1)) := by simp [i₁, Fin.ext_iff]
      simp [Fin.insertNth_apply_same, unitCPGeodesicVec_def, e₁, e₂, i₁, hne2]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk1
      by_cases hm : m = j₁
      · subst hm
        rw [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
        dsimp only [z]
        rw [Pi.single_eq_same, hsucc, Real.tan_eq_sin_div_cos, Complex.ofReal_div,
          mul_div_cancel₀ _ hc_ne]
        simp [unitCPGeodesicVec_def, e₁, e₂, Fin.ext_iff]
      · have hne2 : i₁.succAbove m ≠ (⟨2, by omega⟩ : Fin (d + 1)) := by
          intro h; rw [← hsucc] at h; exact hm (Fin.succAbove_right_injective h)
        rw [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
        simp [z, hm, unitCPGeodesicVec_def, e₁, e₂, i₁, hk1, hne2]
  refine ⟨fun s hs ↦ hβ_eq (hIcc_sub hs), ?_⟩
  have hz_deriv (s : ℝ) (hs : s ∈ Ioo (-Real.pi) Real.pi) :
      HasDerivAt z (Pi.single j₁ (((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ)) s := by
    have hc : Real.cos (s / 2) ≠ 0 := (hcos_pos s hs).ne'
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (r / 2)) (Real.cos (s / 2) / 2) s := by
      have h := (Real.hasDerivAt_sin (s / 2)).comp s ((hasDerivAt_id' s).div_const 2)
      exact h.congr_deriv (by ring)
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (r / 2)) (-Real.sin (s / 2) / 2) s := by
      have h := (Real.hasDerivAt_cos (s / 2)).comp s ((hasDerivAt_id' s).div_const 2)
      exact h.congr_deriv (by ring)
    have ht' : HasDerivAt (fun r : ℝ ↦ Real.sin (r / 2) / Real.cos (r / 2))
        ((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2) s := by
      refine (hsin.div hcos hc).congr_deriv ?_
      have hid := Real.cos_sq_add_sin_sq (s / 2)
      field_simp [hc]; linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.tan (r / 2)) ((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2) s :=
      ht'.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ Real.tan_eq_sin_div_cos (r / 2))
    have h2 : HasDerivAt (fun r : ℝ ↦ (Real.tan (r / 2) : ℂ))
        (((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun r : ℝ ↦ (Real.tan (r / 2) : ℂ) • (Pi.single j₁ (1 : ℂ) : Fin d → ℂ))
        ((((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ) • (Pi.single j₁ (1 : ℂ) : Fin d → ℂ)) s :=
      h2.smul_const _
    have hz_eq : z = fun r : ℝ ↦ (Real.tan (r / 2) : ℂ) • (Pi.single j₁ (1 : ℂ) : Fin d → ℂ) := by
      funext r; ext k; by_cases hk : k = j₁ <;> simp [z, hk]
    have hd_eq : (((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ) • (Pi.single j₁ (1 : ℂ) : Fin d → ℂ) =
        Pi.single j₁ (((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ) := by
      ext k; by_cases hk : k = j₁ <;> simp [hk]
    rw [hz_eq, ← hd_eq]; exact h3
  have hV_deriv (s : ℝ) (hs : s ∈ Ioo (-Real.pi) Real.pi) :
      HasDerivAt V
        (Pi.single j₀ (c * (((2 : ℝ)⁻¹ * Real.sin (s / 2) / Real.cos (s / 2) ^ 2 : ℝ) : ℂ))) s := by
    have hc : Real.cos (s / 2) ≠ 0 := (hcos_pos s hs).ne'
    have hcos_d : HasDerivAt (fun r : ℝ ↦ Real.cos (r / 2)) (-(Real.sin (s / 2) / 2)) s := by
      have h := (Real.hasDerivAt_cos (s / 2)).comp s ((hasDerivAt_id' s).div_const 2)
      exact h.congr_deriv (by ring)
    have hinv_d : HasDerivAt (fun r : ℝ ↦ (Real.cos (r / 2))⁻¹)
        ((2 : ℝ)⁻¹ * Real.sin (s / 2) / Real.cos (s / 2) ^ 2) s := by
      refine (hcos_d.inv hc).congr_deriv ?_; ring
    have hC : HasDerivAt (fun r : ℝ ↦ c * ((Real.cos (r / 2) : ℂ))⁻¹)
        (c * (((2 : ℝ)⁻¹ * Real.sin (s / 2) / Real.cos (s / 2) ^ 2 : ℝ) : ℂ)) s := by
      simpa [Function.comp_def, Complex.ofReal_inv] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hinv_d).const_mul c
    have h3 := hC.smul_const (Pi.single j₀ (1 : ℂ) : Fin d → ℂ)
    have hV_eq : V = fun r : ℝ ↦ (c * ((Real.cos (r / 2) : ℂ))⁻¹) •
        (Pi.single j₀ (1 : ℂ) : Fin d → ℂ) := by
      funext r; ext k; by_cases hk : k = j₀ <;> simp [V, hk, div_eq_mul_inv]
    have hd_eq : (c * (((2 : ℝ)⁻¹ * Real.sin (s / 2) / Real.cos (s / 2) ^ 2 : ℝ) : ℂ)) •
        (Pi.single j₀ (1 : ℂ) : Fin d → ℂ) =
        Pi.single j₀ (c * (((2 : ℝ)⁻¹ * Real.sin (s / 2) / Real.cos (s / 2) ^ 2 : ℝ) : ℂ)) := by
      ext k; by_cases hk : k = j₀ <;> simp [hk]
    rw [hV_eq, ← hd_eq]; exact h3
  have hode (s : ℝ) (hs : s ∈ Icc a b) :
      derivWithin V (Icc a b) s +
        fsAffineChristoffel (z s) (derivWithin z (Icc a b) s) (V s) = 0 := by
    have hsu : UniqueDiffWithinAt ℝ (Icc a b) s := uniqueDiffOn_Icc hab_lt s hs
    have hs' : s ∈ Ioo (-Real.pi) Real.pi := hIcc_sub hs
    have hc : Real.cos (s / 2) ≠ 0 := (hcos_pos s hs').ne'
    rw [(hV_deriv s hs').hasDerivWithinAt.derivWithin hsu,
      (hz_deriv s hs').hasDerivWithinAt.derivWithin hsu]
    have hr2 : fsR2 (z s) = 1 / Real.cos (s / 2) ^ 2 := by
      rw [fsR2_def, Finset.sum_eq_single j₁]
      · simp only [z, Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.tan_eq_sin_div_cos]
        field_simp [hc]; linarith [Real.cos_sq_add_sin_sq (s / 2)]
      · intro k _ hk; simp [z, hk]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    have h01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    have hVz : fsHinner (V s) (z s) = 0 := by
      rw [fsHinner_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = j₀
      · subst hk; simp [V, z, h01]
      · simp [V, hk]
    have hdz_z : fsHinner (Pi.single j₁ (((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ)) (z s) =
        (((2 : ℝ)⁻¹ * Real.tan (s / 2) / Real.cos (s / 2) ^ 2 : ℝ) : ℂ) := by
      rw [fsHinner_def, Finset.sum_eq_single j₁]
      · simp only [Pi.single_eq_same, z, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1; ring
      · intro k _ hk; simp [z, hk]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    rw [fsAffineChristoffel_def, hr2, hVz, zero_smul, add_zero, hdz_z]
    ext k
    by_cases hk : k = j₀
    · subst hk
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, V, smul_eq_mul, Pi.zero_apply]
      have hC : ((Real.cos (s / 2) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      rw [Real.tan_eq_sin_div_cos]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_ofNat,
        Complex.ofReal_pow, Complex.ofReal_one]
      field_simp [hC]; ring
    · simp [V, hk]
  let Wz : ∀ s : ℝ, TangentSpace 𝓘(ℝ, Fin d → ℂ) ((unitCPAffineMap i₁ ∘ z) s) := fun s ↦
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z s)
      ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z s)).symm (V s))
  have hW_coord : ∀ r ∈ Icc a b, DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := Fin d → ℂ) β
        (fun u ↦ tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) ((unitCPAffineMap i₁ ∘ z) u) (β u) (Wz u))
        (β r)) (Icc a b) r := fun r hr ↦ by
    have heq_on : EqOn (unitCPAffineMap i₁ ∘ z) β (Icc a b) :=
      fun u hu ↦ (hβ_eq (hIcc_sub hu)).symm
    have hev_sec : EqOn
        (sectionCoord ℝ (F := Fin d → ℂ) (unitCPAffineMap i₁ ∘ z) Wz (β r))
        (sectionCoord ℝ (F := Fin d → ℂ) β
          (fun u ↦ tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) ((unitCPAffineMap i₁ ∘ z) u) (β u) (Wz u))
          (β r)) (Icc a b) := fun u hu ↦ by
      have htot : TotalSpace.mk' (Fin d → ℂ) ((unitCPAffineMap i₁ ∘ z) u) (Wz u) =
          TotalSpace.mk' (Fin d → ℂ) (β u)
            (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) ((unitCPAffineMap i₁ ∘ z) u) (β u) (Wz u)) :=
        TotalSpace.ext (heq_on hu) (TauCeti.heq_tangentSpaceCast (heq_on hu) (Wz u)).symm
      rw [sectionCoord_apply, sectionCoord_apply]
      exact congrArg (fun p : TangentBundle 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d) ↦
        (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) (β r)).continuousLinearMapAt
          ℝ p.proj p.snd) htot
    have hd_z := differentiableWithinAt_sectionCoord_unitCPAffineMap i₁ (s := Icc a b)
      (hz_deriv r (hIcc_sub hr)).differentiableAt.differentiableWithinAt
      (hV_deriv r (hIcc_sub hr)).differentiableAt.differentiableWithinAt
    rw [heq_on hr] at hd_z
    exact hd_z.congr (fun u hu ↦ (hev_sec hu).symm) (hev_sec hr).symm
  intro s hs
  refine eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hβ_geod hab hW_coord
    (fun r hr ↦ alongCurveWithin_tangentSpaceCast_eq_zero _
      (fun u hu ↦ (hβ_eq (hIcc_sub hu)).symm) hr (by
        rw [alongCurveWithin_unitCPAffineMap i₁
          (hz_deriv r (hIcc_sub hr)).differentiableAt.differentiableWithinAt
          (hV_deriv r (hIcc_sub hr)).differentiableAt.differentiableWithinAt, hode r hr, map_zero,
          map_zero]))
    rfl hs

/-- Arrival velocity at `t = π` of `γ(t) = [cos(t/2) e₀ + sin(t/2) e^{iφ} (cos θ e₁ + sin θ e₂)]`
in the `1`-st affine chart (`cos θ ≠ 0`): it equals `(-1/2 * e^{-iφ} / cos θ, 0, ...)`. -/
private theorem curveVelocity_arrival_chartOne {d : ℕ} (hd : 2 ≤ d)
    {φ θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    let e₂ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨2, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    let v : EuclideanSpace ℂ (Fin (d + 1)) :=
      Complex.exp (Complex.I * φ) • ((Real.cos θ : ℂ) • e₁ + (Real.sin θ : ℂ) • e₂)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hv : ‖v‖ = 1 := by
      have h1 : ‖Complex.exp (Complex.I * φ)‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
      have h2 : ‖(Real.cos θ : ℂ) • e₁ + (Real.sin θ : ℂ) • e₂‖ = 1 := by
        have h := norm_unitCPGeodesicVec (u := e₁) (v := e₂)
          (by simp [e₁]) (by simp [e₂])
          (by rw [EuclideanSpace.inner_single_left]; simp [e₂, Fin.ext_iff]) (2 * θ)
        simpa [unitCPGeodesicVec_def] using h
      rw [norm_smul, h1, one_mul, h2]
    have h0v : ⟪e₀, v⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [v, e₁, e₂, Fin.ext_iff]
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    let j₀ : Fin d := ⟨0, by omega⟩
    let j₁ : Fin d := ⟨1, by omega⟩
    let z₀ : Fin d → ℂ := Pi.single j₁ (Real.tan θ : ℂ)
    let vel₀ : Fin d → ℂ :=
      Pi.single j₀ (-(2 : ℝ)⁻¹ * Complex.exp (-(Complex.I * φ)) / (Real.cos θ : ℂ))
    unitCPGeodesic he₀ hv h0v Real.pi = unitCPAffineMap i₁ z₀ ∧
    tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ hv h0v Real.pi)
        (unitCPAffineMap i₁ z₀)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ hv h0v) Real.pi) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) z₀
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z₀).symm vel₀) := by
  intro e₀ e₁ e₂ v he₀ hv h0v i₁ j₀ j₁ z₀ vel₀
  let z : ℝ → Fin d → ℂ := fun t ↦
    Pi.single j₀ ((Real.cos (t / 2) / Real.sin (t / 2) : ℝ) *
      Complex.exp (-(Complex.I * φ)) / (Real.cos θ : ℂ)) +
    Pi.single j₁ (Real.tan θ : ℂ)
  have hz_pi : z Real.pi = z₀ := by
    ext k; simp [z, z₀]
  have hsin_pos : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi), 0 < Real.sin (t / 2) := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have h01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hs0 : i₁.succAbove j₀ = 0 := by ext; simp [Fin.succAbove, i₁, j₀]
  have hs2 : i₁.succAbove j₁ = (⟨2, by omega⟩ : Fin (d + 1)) := by
    ext; simp [Fin.succAbove, i₁, j₁]
  have hγ_eq : EqOn (unitCPGeodesic he₀ hv h0v) (unitCPAffineMap i₁ ∘ z) (Ioo 0 (2 * Real.pi)) :=
    fun t ht ↦ by
      have hs_ne : (Real.sin (t / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsin_pos t ht).ne'
      have hc_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
      let lam : ℂ := (Real.sin (t / 2) : ℂ) * Complex.exp (Complex.I * φ) * (Real.cos θ : ℂ)
      change unitCPMk (unitCPGeodesicVec e₀ v t) _ =
        WithMetric.toWithMetric (fubiniStudyUnitMetric d) ((affineChart (K := ℂ) i₁).symm (z t))
      rw [unitCPMk_def, affineChart_symm_apply]
      congr 1
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨lam, ?_⟩
      ext k
      by_cases hk1 : k = i₁
      · subst hk1
        have h10 : i₁ ≠ 0 := by simp [i₁, Fin.ext_iff]
        have h12 : i₁ ≠ (⟨2, by omega⟩ : Fin (d + 1)) := by simp [i₁, Fin.ext_iff]
        simp [Fin.insertNth_apply_same, unitCPGeodesicVec_def, e₀, v, e₁, e₂, i₁, h10, h12, lam]
        ring
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk1
        by_cases hm0 : m = j₀
        · subst hm0
          rw [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
          dsimp only [z]
          rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero, hs0]
          have hexp_inv : Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) = 1 := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          have hs_ne' : Complex.sin (t / 2 : ℂ) ≠ 0 := by simpa using hs_ne
          have hc_ne' : Complex.cos (θ : ℂ) ≠ 0 := by simpa using hc_ne
          simp [unitCPGeodesicVec_def, e₀, v, e₁, e₂, lam, Fin.ext_iff]
          field_simp [hs_ne', hc_ne']
          linear_combination Complex.cos (↑t / 2) * hexp_inv
        · by_cases hm1 : m = j₁
          · subst hm1
            rw [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
            dsimp only [z]
            rw [Pi.add_apply, Pi.single_eq_of_ne h01.symm, Pi.single_eq_same, zero_add, hs2,
              Real.tan_eq_sin_div_cos, Complex.ofReal_div]
            have hc_ne' : Complex.cos (θ : ℂ) ≠ 0 := by simpa using hc_ne
            simp [unitCPGeodesicVec_def, e₀, v, e₁, e₂, Fin.ext_iff, lam]
            field_simp [hc_ne']
          · have hne0 : i₁.succAbove m ≠ 0 := by
              intro h; rw [← hs0] at h; exact hm0 (Fin.succAbove_right_injective h)
            have hne2 : i₁.succAbove m ≠ (⟨2, by omega⟩ : Fin (d + 1)) := by
              intro h; rw [← hs2] at h; exact hm1 (Fin.succAbove_right_injective h)
            rw [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
            simp [z, hm0, hm1, unitCPGeodesicVec_def, e₀, v, e₁, e₂, i₁, hk1, hne0, hne2]
  have hpi_mem : Real.pi ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hpi_eq : unitCPGeodesic he₀ hv h0v Real.pi = unitCPAffineMap i₁ z₀ := by
    rw [← hz_pi]; exact hγ_eq hpi_mem
  refine ⟨hpi_eq, ?_⟩
  have hz_deriv : HasDerivAt z vel₀ Real.pi := by
    have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-(2 : ℝ)⁻¹) Real.pi := by
      have h := (Real.hasDerivAt_cos (Real.pi / 2)).comp Real.pi
        ((hasDerivAt_id' Real.pi).div_const 2)
      refine h.congr_deriv ?_
      simp [Real.sin_pi_div_two]
    have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) 0 Real.pi := by
      have h := (Real.hasDerivAt_sin (Real.pi / 2)).comp Real.pi
        ((hasDerivAt_id' Real.pi).div_const 2)
      refine h.congr_deriv ?_
      simp [Real.cos_pi_div_two]
    have hcot_d : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) / Real.sin (t / 2))
        (-(2 : ℝ)⁻¹) Real.pi := by
      refine (hcos_d.div hsin_d (by rw [Real.sin_pi_div_two]; norm_num)).congr_deriv ?_
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hC : HasDerivAt (fun t : ℝ ↦ ((Real.cos (t / 2) / Real.sin (t / 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * φ)) / (Real.cos θ : ℂ))
        (((-(2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * φ)) / (Real.cos θ : ℂ)) Real.pi := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Real.pi hcot_d).mul_const
          (Complex.exp (-(Complex.I * φ)))).div_const (Real.cos θ : ℂ)
    have hL := (hC.smul_const (Pi.single j₀ (1 : ℂ) : Fin d → ℂ)).add_const
      (Pi.single j₁ (Real.tan θ : ℂ))
    have hz_eq : z = fun t : ℝ ↦ (((Real.cos (t / 2) / Real.sin (t / 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * φ)) / (Real.cos θ : ℂ)) •
        (Pi.single j₀ (1 : ℂ) : Fin d → ℂ) + Pi.single j₁ (Real.tan θ : ℂ) := by
      funext t; ext k; by_cases hk : k = j₀ <;> simp [z, hk]
    have hd_eq : (((-(2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * φ)) / (Real.cos θ : ℂ)) •
        (Pi.single j₀ (1 : ℂ) : Fin d → ℂ) = vel₀ := by
      ext k; by_cases hk : k = j₀ <;> simp [vel₀, hk]
    rw [hz_eq, ← hd_eq]; exact hL
  have hvel_congr : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ hv h0v) Real.pi =
      curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ ∘ z) Real.pi :=
    Filter.EventuallyEq.curveVelocity_eq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hpi_mem) hγ_eq)
  have hcv : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ ∘ z) Real.pi =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z Real.pi)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) z Real.pi) := by
    have h := curveVelocityWithin_map
      ((contMDiff_unitCPAffineMap (d := d) i₁).mdifferentiable (by simp) (z Real.pi))
      uniqueDiffWithinAt_univ
      hz_deriv.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    simpa only [curveVelocityWithin_univ] using h
  have hz_vel : curveVelocity 𝓘(ℝ, Fin d → ℂ) z Real.pi =
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z Real.pi)).symm vel₀ := by
    rw [curveVelocity_eq_deriv, hz_deriv.deriv]; rfl
  refine tangentSpaceCast_eq_of_heq hpi_eq rfl ?_
  rw [hvel_congr, hcv, hz_vel]
  generalize hq : z Real.pi = q at hz_pi ⊢; subst hz_pi; rfl

private lemma tangentSpaceCast_curveVelocity_unitaryUnitCP {d : ℕ}
    (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) {γ₀ : ℝ → UnitCurvatureCP d}
    (hγ₀ : IsGeodesicCurve 𝓘(ℝ, Fin d → ℂ) γ₀) {q : UnitCurvatureCP d} (hq : γ₀ Real.pi = q) :
    tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) ((unitaryUnitCP d U ∘ γ₀) Real.pi) (unitaryUnitCP d U q)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U ∘ γ₀) Real.pi) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) q
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₀ Real.pi) q
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₀ Real.pi)) := by
  have hmap : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U ∘ γ₀) Real.pi =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (γ₀ Real.pi)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₀ Real.pi) := by
    have h := curveVelocityWithin_map
      ((unitaryUnitCP d U).mdifferentiableAt _) uniqueDiffWithinAt_univ
      ((isGeodesicCurve_iff.mp hγ₀).1.mdifferentiable (by norm_num)
        Real.pi).mdifferentiableWithinAt
    simpa only [curveVelocityWithin_univ] using h
  rw [hmap]; generalize hr : γ₀ Real.pi = r at hq ⊢; subst hq; rfl

/-- **Cut-locus geodesic triangle parallel transport theorem (Section 2, item 1)**:
for unit vectors `u₀` and `v₁, v₂ ∈ u₀ᗮ` in `ℂ^{d+1}` (`d ≥ 2`) with `0 < ‖⟪v₁, v₂⟫_ℂ‖ < 1`,
let `A = [u₀]`, `E = [v₁]`, `X = [v₂]`, `γ_AE = unitCPGeodesic hu₀ hv₁ h₁`,
`γ_AX = unitCPGeodesic hu₀ hv₂ h₂`, and let `β : [0, 2θ] → m_A` be the unit-speed minimizing
geodesic from `E` to `X` (so `γ_XE(s) = β(2θ - s)` runs from `X` to `E`). Then the parallel
transport of `γ_AX'(π)` along `γ_XE` from `X` to `E` has Riemannian inner product `cos ψ` with
`γ_AE'(π)`, where `ψ = unitCPAnglePsi A (γ_AE'(0)) (γ_AX'(0))`. -/
theorem cutLocus_parallelTransport_inner_eq_cos_psi {d : ℕ} (hd : 2 ≤ d)
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0)
    (h₁₂ : ⟪v₁, v₂⟫_ℂ ≠ 0) (h₁₂_lt : ‖⟪v₁, v₂⟫_ℂ‖ < 1) :
    let p := unitCPMk u₀ (by intro h; simp [h] at hu₀)
    let γ_AE := unitCPGeodesic hu₀ hv₁ h₁
    let γ_AX := unitCPGeodesic hu₀ hv₂ h₂
    let u₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AE 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AE 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AX 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AX 0)
    let θ := unitCPAngleTheta p u₁ u₂
    let ψ := unitCPAnglePsi p u₁ u₂
    ∃ (β : ℝ → UnitCurvatureCP d) (hβ : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) β (Icc 0 (2 * θ)))
      (hβ_start : β 0 = γ_AE Real.pi) (hβ_end : β (2 * θ) = γ_AX Real.pi),
      (∀ s ∈ Icc 0 (2 * θ), ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) β s‖ = 1) ∧
      (∀ s ∈ Icc 0 (2 * θ), dist p (β s) = Real.pi) ∧
      inner ℝ
        ((geodesicParallelTransport hβ (by
          have hθ0 : 0 ≤ θ := by
            rw [show θ = unitCPAngleTheta p u₁ u₂ from rfl, unitCPAngleTheta_def]
            exact Real.arccos_nonneg _
          linarith)).symm
          (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AX Real.pi) (β (2 * θ))
            (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AX Real.pi)))
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AE Real.pi) (β 0)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AE Real.pi)) =
        Real.cos ψ := by
  intro p γ_AE γ_AX u₁ u₂ θ ψ
  have hherm : unitCPHerm p u₁ u₂ = ⟪v₁, v₂⟫_ℂ :=
    unitCPHerm_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ hv₂ h₁ h₂
  have hθ_eq : θ = Real.arccos ‖⟪v₁, v₂⟫_ℂ‖ := by
    rw [show θ = unitCPAngleTheta p u₁ u₂ from rfl, unitCPAngleTheta_def, hherm]
  have hnorm_pos : 0 < ‖⟪v₁, v₂⟫_ℂ‖ := norm_pos_iff.mpr h₁₂
  have hnorm_le : ‖⟪v₁, v₂⟫_ℂ‖ ≤ 1 := h₁₂_lt.le
  have hθ_nn : 0 ≤ θ := by rw [hθ_eq]; exact Real.arccos_nonneg _
  have hθ_lt : θ < Real.pi / 2 := by
    rw [hθ_eq]; exact Real.arccos_lt_pi_div_two.mpr hnorm_pos
  have hcos_θ : Real.cos θ = ‖⟪v₁, v₂⟫_ℂ‖ := by
    rw [hθ_eq, Real.cos_arccos (by linarith) hnorm_le]
  have hθ_pos : 0 < θ := by
    by_contra hle
    have h0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_nn
    rw [h0, Real.cos_zero] at hcos_θ; linarith
  have hcos_θ_pos : 0 < Real.cos θ := by linarith
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  let φ : ℝ := Complex.arg ⟪v₁, v₂⟫_ℂ
  have hinner_polar : ⟪v₁, v₂⟫_ℂ = Complex.exp (Complex.I * φ) * (Real.cos θ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I ⟪v₁, v₂⟫_ℂ
    rw [← hcos_θ] at h
    calc ⟪v₁, v₂⟫_ℂ = (Real.cos θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := h.symm
      _ = Complex.exp (Complex.I * φ) * (Real.cos θ : ℂ) := by
        rw [mul_comm (φ : ℂ) Complex.I, mul_comm]
  have hcos_ψ : Real.cos ψ = Real.cos φ := by
    simp only [show ψ = unitCPAnglePsi p u₁ u₂ from rfl, unitCPAnglePsi_def, hherm, h₁₂, ↓reduceIte]
    have hre : (⟪v₁, v₂⟫_ℂ).re / ‖⟪v₁, v₂⟫_ℂ‖ = Real.cos φ := by
      have hnorm_e : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
      rw [hinner_polar, norm_mul, hnorm_e, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hcos_θ_pos.le]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_re]
      field_simp [hcos_θ_pos.ne']
    rw [hre, Real.cos_arccos (Real.neg_one_le_cos φ) (Real.cos_le_one φ)]
  have hex_w2 : ∃ w₂ : EuclideanSpace ℂ (Fin (d + 1)),
      ‖w₂‖ = 1 ∧ ⟪u₀, w₂⟫_ℂ = 0 ∧ ⟪v₁, w₂⟫_ℂ = 0 ∧
      v₂ = Complex.exp (Complex.I * φ) • ((Real.cos θ : ℂ) • v₁ + (Real.sin θ : ℂ) • w₂) := by
    let u₂ : EuclideanSpace ℂ (Fin (d + 1)) := Complex.exp (-(Complex.I * φ)) • v₂
    let w₂ : EuclideanSpace ℂ (Fin (d + 1)) :=
      ((Real.sin θ : ℂ)⁻¹) • (u₂ - (Real.cos θ : ℂ) • v₁)
    have hexp_inv : Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp_norm : ‖Complex.exp (-(Complex.I * φ))‖ = 1 := by
      have h : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_neg]; ring
      rw [h]; exact Complex.norm_exp_ofReal_mul_I (-φ)
    have hv₁_exp_v₂ : ⟪v₁, u₂⟫_ℂ = (Real.cos θ : ℂ) := by
      simp only [u₂, inner_smul_right, hinner_polar]
      linear_combination (Real.cos θ : ℂ) * hexp_inv
    have hexp_v₂_v₁ : ⟪u₂, v₁⟫_ℂ = (Real.cos θ : ℂ) := by
      rw [← inner_conj_symm, hv₁_exp_v₂, Complex.conj_ofReal]
    have hexp_v₂_self : ⟪u₂, u₂⟫_ℂ = 1 := by
      simp only [u₂, inner_self_eq_norm_sq_to_K, norm_smul, hexp_norm, one_mul, hv₂]; norm_num
    have hv₁_self : ⟪v₁, v₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₁]; norm_num
    have hw₂_sq : ‖w₂‖ ^ 2 = 1 := by
      have h1 : ⟪w₂, w₂⟫_ℂ = 1 := by
        have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
        have hconj_sin : conj ((Real.sin θ : ℂ)⁻¹) = (Real.sin θ : ℂ)⁻¹ := by
          rw [map_inv₀, Complex.conj_ofReal]
        rw [show w₂ = ((Real.sin θ : ℂ)⁻¹) • (u₂ - (Real.cos θ : ℂ) • v₁) from rfl]
        simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
          hexp_v₂_self, hexp_v₂_v₁, hv₁_exp_v₂, hv₁_self, Complex.conj_ofReal, hconj_sin]
        have htrig : (1 : ℂ) - (Real.cos θ : ℂ) * (Real.cos θ : ℂ) =
            (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
          have hr : (1 : ℝ) - Real.cos θ * Real.cos θ = Real.sin θ * Real.sin θ := by
            nlinarith [Real.cos_sq_add_sin_sq θ]
          exact_mod_cast hr
        calc (Real.sin θ : ℂ)⁻¹ * ((Real.sin θ : ℂ)⁻¹ *
              (1 - (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) -
                (Real.cos θ : ℂ) * ((Real.sin θ : ℂ)⁻¹ *
                  ((Real.cos θ : ℂ) - (Real.cos θ : ℂ) * 1)))
            = (Real.sin θ : ℂ)⁻¹ * ((Real.sin θ : ℂ)⁻¹ *
                ((1 : ℂ) - (Real.cos θ : ℂ) * (Real.cos θ : ℂ))) := by ring
          _ = (Real.sin θ : ℂ)⁻¹ * ((Real.sin θ : ℂ)⁻¹ *
                ((Real.sin θ : ℂ) * (Real.sin θ : ℂ))) := by rw [htrig]
          _ = 1 := by field_simp [hsinC]
      rw [inner_self_eq_norm_sq_to_K] at h1
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
    refine ⟨w₂, (sq_eq_sq₀ (norm_nonneg w₂) zero_le_one).mp (by simpa using hw₂_sq), ?_, ?_, ?_⟩
    · simp only [w₂, u₂, inner_smul_right, inner_sub_right, h₁, h₂]; ring
    · simp only [w₂, inner_smul_right, inner_sub_right, hv₁_exp_v₂, hv₁_self]; ring
    · have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
      simp only [w₂, u₂, smul_smul, mul_inv_cancel₀ hsinC, one_smul, add_sub_cancel]
      rw [hexp_inv, one_smul]
  obtain ⟨w₂, hw₂, hu₀w₂, hv₁w₂, hv₂_eq⟩ := hex_w2
  let i₀ : Fin (d + 1) := 0
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let i₂ : Fin (d + 1) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let fam : Fin (d + 1) → EuclideanSpace ℂ (Fin (d + 1)) :=
    fun i ↦ if i = i₀ then u₀ else if i = i₁ then v₁ else w₂
  have horth : Orthonormal ℂ (({i₀, i₁, i₂} : Set (Fin (d + 1))).domRestrict fam) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hv₁u₀ : ⟪v₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h₁, map_zero]
    have hw₂u₀ : ⟪w₂, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₀w₂, map_zero]
    have hw₂v₁ : ⟪w₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hv₁w₂, map_zero]
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [fam, h01, h02, h12, h01.symm, h02.symm, h12.symm, inner_self_eq_norm_sq_to_K,
        hu₀, hv₁, hw₂, h₁, hu₀w₂, hv₁w₂, hv₁u₀, hw₂u₀, hw₂v₁]
  obtain ⟨b_onb, hb_onb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  obtain ⟨U, hU⟩ := exists_unitary_mulVec_single b_onb
  let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single i₁ 1
  let e₂ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single i₂ 1
  have hU0 : WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp e₀) = u₀ := by
    rw [hU i₀, hb_onb i₀ (mem_insert i₀ _)]; simp [fam]
  have hU1 : WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp e₁) = v₁ := by
    rw [hU i₁, hb_onb i₁ (mem_insert_of_mem _ (mem_insert i₁ _))]; simp [fam, h01.symm]
  have hU2 : WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp e₂) = w₂ := by
    rw [hU i₂, hb_onb i₂ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton i₂)))]
    simp [fam, h02.symm, h12.symm]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁, h01]
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₂, h12]
  let βstd := unitCPGeodesic he₁ he₂ he₁₂
  let β := unitaryUnitCP d U ∘ βstd
  have h2θ_nn : 0 ≤ 2 * θ := by linarith
  have h2θ_pos : 0 < 2 * θ := by linarith
  have h2θ_lt : 2 * θ < Real.pi := by linarith
  have hβstd_geod : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) βstd (Icc 0 (2 * θ)) :=
    isGeodesicCurveOn_unitCPGeodesic he₁ he₂ he₁₂ (uniqueDiffOn_Icc h2θ_pos)
  have hβ_geod : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) β (Icc 0 (2 * θ)) :=
    (unitaryUnitCP d U).isGeodesicCurveOn_comp_iff.mpr hβstd_geod
  let vstd : EuclideanSpace ℂ (Fin (d + 1)) :=
    Complex.exp (Complex.I * φ) • ((Real.cos θ : ℂ) • e₁ + (Real.sin θ : ℂ) • e₂)
  have hUvstd : WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
      WithLp.ofLp vstd) = v₂ := by
    rw [hv₂_eq]; ext k
    simp [vstd, Matrix.mulVec_smul, Matrix.mulVec_add, ← hU1, ← hU2]
  have hvstd : ‖vstd‖ = 1 := by
    have h := norm_unitary_mulVec U vstd; rw [hUvstd, hv₂] at h; exact h.symm
  have he₀vstd : ⟪e₀, vstd⟫_ℂ = 0 := by
    have h := inner_unitary_mulVec U e₀ vstd; rw [hU0, hUvstd, h₂] at h; exact h.symm
  let γstd_AE := unitCPGeodesic he₀ he₁ he₀₁
  let γstd_AX := unitCPGeodesic he₀ hvstd he₀vstd
  have hγAE_eq : γ_AE = unitaryUnitCP d U ∘ γstd_AE := by
    funext t; rw [Function.comp_apply, unitaryUnitCP_comp_unitCPGeodesic]
    simp only [γ_AE, unitCPGeodesic_def, hU0, hU1]
  have hγAX_eq : γ_AX = unitaryUnitCP d U ∘ γstd_AX := by
    funext t; rw [Function.comp_apply, unitaryUnitCP_comp_unitCPGeodesic]
    simp only [γ_AX, unitCPGeodesic_def, hU0, hUvstd]
  have hβ_start : β 0 = γ_AE Real.pi := by
    rw [hγAE_eq]
    dsimp only [β, βstd, γstd_AE, Function.comp_apply]
    rw [unitCPGeodesic_zero, unitCPGeodesic_pi]
  have hβ_end : β (2 * θ) = γ_AX Real.pi := by
    rw [hγAX_eq]
    dsimp only [β, βstd, γstd_AX, Function.comp_apply]
    rw [unitCPGeodesic_pi]
    congr 1
    rw [unitCPGeodesic_def, unitCPMk_eq_iff]
    refine ⟨Complex.exp (Complex.I * φ), Complex.exp_ne_zero _, ?_⟩
    simp [unitCPGeodesicVec_def, vstd]
  refine ⟨β, hβ_geod, hβ_start, hβ_end, ?_, ?_, ?_⟩
  · intro s _
    have hmap : curveVelocity 𝓘(ℝ, Fin d → ℂ) β s =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (βstd s)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) βstd s) := by
      have h := curveVelocityWithin_map
        ((unitaryUnitCP d U).mdifferentiableAt _) uniqueDiffWithinAt_univ
        (((isGeodesicCurve_iff.mp (isGeodesicCurve_unitCPGeodesic he₁ he₂ he₁₂)).1.mdifferentiable
          (by norm_num) s)).mdifferentiableWithinAt
      simpa only [curveVelocityWithin_univ] using h
    rw [hmap, (unitaryUnitCP d U).norm_mfderiv, norm_curveVelocity_unitCPGeodesic]
  · intro s _
    have hpU : p = unitaryUnitCP d U (unitCPMk e₀ (by intro h; simp [h] at he₀)) := by
      rw [unitaryUnitCP_mk]; simp only [p, hU0]
    dsimp only [β, βstd]
    rw [hpU, Function.comp_apply, dist_unitaryUnitCP, unitCPGeodesic_def,
      dist_unitCP_eq_pi_iff he₀ (norm_unitCPGeodesicVec he₁ he₂ he₁₂ s)]
    simp [unitCPGeodesicVec_def, inner_add_right, inner_smul_right, he₀₁,
      show ⟪e₀, e₂⟫_ℂ = 0 by rw [EuclideanSpace.inner_single_left]; simp [e₂, h02]]
  let c : ℂ := -(2 : ℝ)⁻¹ * Complex.exp (-(Complex.I * φ))
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, by omega⟩
  let z (s : ℝ) : Fin d → ℂ := Pi.single j₁ (Real.tan (s / 2) : ℂ)
  let V (s : ℝ) : Fin d → ℂ := Pi.single j₀ (c / (Real.cos (s / 2) : ℂ))
  have ⟨hAE_pt, hAE_vel⟩ := curveVelocity_arrival_chartOne hd (φ := 0) (θ := 0) (by norm_num)
  have ⟨hAX_pt, hAX_vel⟩ := curveVelocity_arrival_chartOne hd (φ := φ) (θ := θ) hcos_θ_pos.ne'
  have hβ0_chart : βstd 0 = unitCPAffineMap i₁ (z 0) := by
    change unitCPMk (unitCPGeodesicVec e₁ e₂ 0) _ =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d) ((affineChart (K := ℂ) i₁).symm (z 0))
    rw [unitCPMk_def, affineChart_symm_apply]; congr 1
    rw [Projectivization.mk_eq_mk_iff']; refine ⟨1, ?_⟩
    ext k; by_cases hk1 : k = i₁
    · subst hk1; simp [Fin.insertNth_apply_same, unitCPGeodesicVec_def, e₁, e₂, i₁]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk1
      simp [z, unitCPGeodesicVec_def, e₁, e₂, hk1]
  let v0_ae : EuclideanSpace ℂ (Fin (d + 1)) :=
    Complex.exp (Complex.I * (0 : ℝ)) • ((Real.cos 0 : ℂ) • e₁ + (Real.sin 0 : ℂ) • e₂)
  have hv0_ae : ‖v0_ae‖ = 1 := by simp [v0_ae, he₁]
  have h0v0_ae : ⟪e₀, v0_ae⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [v0_ae, e₁, e₂, h01]
  have hAE_std_eq : γstd_AE = unitCPGeodesic he₀ hv0_ae h0v0_ae := by
    funext t; dsimp only [γstd_AE]
    rw [unitCPGeodesic_def, unitCPGeodesic_def]; congr 1; simp [unitCPGeodesicVec_def, v0_ae]
  have hAX_std_eq : γstd_AX =
      unitCPGeodesic he₀
        (by
          have h1 : ‖Complex.exp (Complex.I * φ) •
              ((Real.cos θ : ℂ) • e₁ + (Real.sin θ : ℂ) • e₂)‖ = 1 := hvstd
          exact h1)
        (by rw [EuclideanSpace.inner_single_left]; simp [e₁, e₂, h01, h02]) := rfl
  rw [← hAE_std_eq] at hAE_pt hAE_vel
  rw [← hAX_std_eq] at hAX_pt hAX_vel
  have hV_AE_eq :
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γstd_AE Real.pi) (βstd 0)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AE Real.pi) =
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (z 0)) (βstd 0)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z 0)
            ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z 0)).symm
              (Pi.single j₀ (-(2 : ℝ)⁻¹ : ℂ)))) := by
    have hz0 : z 0 = Pi.single j₁ (Real.tan 0 : ℂ) := by simp [z]
    refine tangentSpaceCast_eq_of_heq
      ((show γstd_AE Real.pi = βstd 0 by
        dsimp only [γstd_AE, βstd]; rw [unitCPGeodesic_pi, unitCPGeodesic_zero]).trans
        hβ0_chart) rfl ?_
    refine (TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) hAE_pt _).symm.trans ?_
    rw [hAE_vel]; generalize ha : z 0 = q at hz0 ⊢; subst hz0; dsimp only [i₁, j₀, j₁]; simp
  have hsymm_std :
      (geodesicParallelTransport hβstd_geod h2θ_nn).symm
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γstd_AX Real.pi) (βstd (2 * θ))
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AX Real.pi)) =
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (z 0)) (βstd 0)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z 0)
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z 0)).symm (V 0))) := by
    have hz2 : z (2 * θ) = Pi.single j₁ (Real.tan θ : ℂ) := by simp [z]
    have hV2 : V (2 * θ) =
        Pi.single j₀ (-(2 : ℝ)⁻¹ * Complex.exp (-(Complex.I * φ)) / (Real.cos θ : ℂ)) := by
      simp [V, c]
    have ⟨hβ_chart, hpar⟩ :=
      parallelSection_chartOne_e1_e2 hd h2θ_pos (by linarith [Real.pi_pos]) h2θ_lt c
    have hpar_end := hpar (2 * θ) ⟨h2θ_nn, le_rfl⟩
    have hV_end_eq :
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (z (2 * θ))) (βstd (2 * θ))
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z (2 * θ))
              ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z (2 * θ))).symm (V (2 * θ)))) =
          tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γstd_AX Real.pi) (βstd (2 * θ))
            (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AX Real.pi) := by
      refine tangentSpaceCast_eq_of_heq (by rw [hAX_pt, ← hz2]) rfl ?_
      refine HEq.trans ?_ (TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) hAX_pt
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AX Real.pi))
      rw [hAX_vel]; dsimp only [i₁, j₀, j₁]
      generalize ha : z (2 * θ) = q at hz2 ⊢; rw [hV2]; subst hz2; rfl
    apply (geodesicParallelTransport hβstd_geod h2θ_nn).injective
    rw [LinearIsometryEquiv.apply_symm_apply, geodesicParallelTransport_apply]
    refine (hpar_end.symm.trans hV_end_eq).symm.trans ?_
    generalize hq : hβstd_geod = g; rfl
  have hU_pt_inner :
      inner ℝ
        ((geodesicParallelTransport hβ_geod h2θ_nn).symm
          (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AX Real.pi) (β (2 * θ))
            (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AX Real.pi)))
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AE Real.pi) (β 0)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AE Real.pi)) =
      inner ℝ
        ((geodesicParallelTransport hβstd_geod h2θ_nn).symm
          (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γstd_AX Real.pi) (βstd (2 * θ))
            (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AX Real.pi)))
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γstd_AE Real.pi) (βstd 0)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AE Real.pi)) := by
    have hAE_map :
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AE Real.pi) (β 0)
            (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AE Real.pi) =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (βstd 0)
            (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γstd_AE Real.pi) (βstd 0)
              (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AE Real.pi)) := by
      have h := tangentSpaceCast_curveVelocity_unitaryUnitCP U
        (isGeodesicCurve_unitCPGeodesic he₀ he₁ he₀₁)
        (q := βstd 0)
        (by dsimp only [βstd]; rw [unitCPGeodesic_pi, unitCPGeodesic_zero])
      rw [hγAE_eq]
      exact h
    have hAX_map :
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_AX Real.pi) (β (2 * θ))
            (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_AX Real.pi) =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (βstd (2 * θ))
            (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γstd_AX Real.pi) (βstd (2 * θ))
              (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd_AX Real.pi)) := by
      have h := tangentSpaceCast_curveVelocity_unitaryUnitCP U
        (isGeodesicCurve_unitCPGeodesic he₀ hvstd he₀vstd)
        (q := βstd (2 * θ))
        (by
          dsimp only [βstd]
          rw [unitCPGeodesic_pi, unitCPGeodesic_def, unitCPMk_eq_iff]
          have hexp : Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * φ) = 1 := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          exact ⟨Complex.exp (-(Complex.I * φ)), Complex.exp_ne_zero _, by
            simp [unitCPGeodesicVec_def, vstd, smul_smul, ← mul_assoc, hexp]⟩)
      rw [hγAX_eq]
      exact h
    have hsymm_nat (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) (βstd (2 * θ))) :
        (geodesicParallelTransport hβ_geod h2θ_nn).symm
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (βstd (2 * θ)) w) =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (βstd 0)
            ((geodesicParallelTransport hβstd_geod h2θ_nn).symm w) := by
      apply (geodesicParallelTransport hβ_geod h2θ_nn).injective
      have hm := mfderiv_geodesicParallelSection (unitaryUnitCP d U) hβstd_geod h2θ_nn
        ((geodesicParallelTransport hβstd_geod h2θ_nn).symm w) ⟨h2θ_nn, le_rfl⟩
      rw [LinearIsometryEquiv.apply_symm_apply, geodesicParallelTransport_apply,
        ← hm, ← geodesicParallelTransport_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hAE_map, hAX_map, hsymm_nat, (unitaryUnitCP d U).inner_mfderiv]
  rw [hU_pt_inner, hsymm_std, hV_AE_eq, hcos_ψ]
  have hcast_inner : ∀ (q₁ q₂ : UnitCurvatureCP d) (hq : q₁ = q₂)
      (a b : TangentSpace 𝓘(ℝ, Fin d → ℂ) q₁),
      inner ℝ (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) q₁ q₂ a)
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) q₁ q₂ b) = inner ℝ a b := by
    rintro q₁ _ rfl a b; rfl
  rw [hcast_inner _ _ hβ0_chart.symm, unitCPAffineMap_inner_mfderiv]
  simp only [ContinuousLinearEquiv.apply_symm_apply, z, V, c]
  have hz0_zero : Pi.single (M := fun _ : Fin d ↦ ℂ) j₁ (Real.tan (0 / 2) : ℂ) = 0 := by
    ext k; simp
  rw [hz0_zero, fsMetric_zero, fsHinner_def, Finset.sum_eq_single j₀]
  · simp only [Pi.single_eq_same, zero_div, Real.cos_zero, Complex.ofReal_one, div_one,
      map_neg, Complex.conj_ofReal]
    have hre : (-(2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * (φ : ℂ))) * -(2 : ℂ)⁻¹).re =
        (4 : ℝ)⁻¹ * Real.cos φ := by
      have he : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_neg]; ring
      rw [he]
      have hmul : -(2 : ℂ)⁻¹ * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * -(2 : ℂ)⁻¹ =
          Complex.ofReal (4 : ℝ)⁻¹ * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_inv]; norm_num; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hgoal : 2 * (2 * (-(2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * (φ : ℂ))) * -(2 : ℂ)⁻¹).re) =
        Real.cos φ := by
      rw [hre]; ring
    simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using hgoal
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private theorem geodesicParallelSection_split {d : ℕ}
    {γ : ℝ → UnitCurvatureCP d} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ (Icc a b))
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ a)) :
    geodesicParallelSection hγ (ham.le.trans hmb.le) v b =
      geodesicParallelSection (hγ.mono (uniqueDiffOn_Icc hmb) (Icc_subset_Icc_left ham.le))
        hmb.le
        (geodesicParallelSection (hγ.mono (uniqueDiffOn_Icc ham) (Icc_subset_Icc_right hmb.le))
          ham.le v m) b := by
  have h1 := geodesicParallelSection_restrict hγ hmb.le ham v ⟨ham.le, le_rfl⟩
  refine eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
    (hγ.mono (uniqueDiffOn_Icc hmb) (Icc_subset_Icc_left ham.le)) hmb.le
    (W := geodesicParallelSection hγ (ham.le.trans hmb.le) v)
    (fun r hr ↦ (differentiableWithinAt_sectionCoord γ _
      ((contMDiffOn_geodesicParallelSection hγ (ham.le.trans hmb.le) v r
        (Icc_subset_Icc_left ham.le hr)).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (Fin d → ℂ)
        (TangentSpace 𝓘(ℝ, Fin d → ℂ)) _)).mono (Icc_subset_Icc_left ham.le))
    (fun r hr ↦ by
      have hsub := alongCurveWithin_subset
        (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)) γ
        (geodesicParallelSection hγ (ham.le.trans hmb.le) v) (Icc_subset_Icc_left ham.le)
        (uniqueDiffOn_Icc hmb r hr)
        (differentiableWithinAt_sectionCoord γ _
          ((contMDiffOn_geodesicParallelSection hγ (ham.le.trans hmb.le) v r
            (Icc_subset_Icc_left ham.le hr)).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt _ _ _))
        (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
          (((contMDiffAt_extChartAt' (mem_chart_source _ (γ r))).comp_contMDiffWithinAt r
            (hγ.contMDiffOn r (Icc_subset_Icc_left ham.le hr))).mdifferentiableWithinAt
            (by simp)))
      rw [hsub, alongCurveWithin_geodesicParallelSection hγ (ham.le.trans hmb.le) v
        (Icc_subset_Icc_left ham.le hr)])
    h1.symm ⟨hmb.le, le_rfl⟩

private theorem geodesicParallelSection_shift {d : ℕ}
    {γ : ℝ → UnitCurvatureCP d} {a b c : ℝ} (hab : a ≤ b)
    (hγ1 : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ (Icc (a + c) (b + c)))
    (hγ2 : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) (fun s ↦ γ (s + c)) (Icc a b))
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ (a + c))) :
    geodesicParallelSection hγ1 (by linarith) v (b + c) =
      geodesicParallelSection hγ2 hab v b := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  let V1 := geodesicParallelSection hγ1 (by linarith) v
  have hV1_coord (r : ℝ) (hr : r ∈ Icc a b) :
      DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := Fin d → ℂ) (fun s ↦ γ (s + c)) (fun s ↦ V1 (s + c)) (γ (r + c)))
        (Icc a b) r := by
    have hcomp : sectionCoord ℝ (F := Fin d → ℂ) (fun s ↦ γ (s + c)) (fun s ↦ V1 (s + c))
        (γ (r + c)) = sectionCoord ℝ (F := Fin d → ℂ) γ V1 (γ (r + c)) ∘ (fun s ↦ s + c) := by
      funext s; simp [sectionCoord_apply]
    rw [hcomp]
    have hd1 : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := Fin d → ℂ) γ V1 (γ (r + c))) (Icc (a + c) (b + c)) (r + c) :=
      differentiableWithinAt_sectionCoord γ V1
        ((contMDiffOn_geodesicParallelSection hγ1 (by linarith) v (r + c)
          ⟨by linarith [hr.1], by linarith [hr.2]⟩).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt _ _ (γ (r + c)))
    exact hd1.comp (t := Icc (a + c) (b + c)) r
      (differentiableAt_id.add_const c).differentiableWithinAt
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hV1_par (r : ℝ) (hr : r ∈ Icc a b) :
      alongCurveWithin (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d))
        (fun s ↦ γ (s + c)) (fun s ↦ V1 (s + c)) (Icc a b) r = 0 := by
    have hmap : MapsTo (fun s : ℝ ↦ s + c) (Icc a b) (Icc (a + c) (b + c)) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd1 : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := Fin d → ℂ) γ V1 (γ (r + c))) (Icc (a + c) (b + c)) (r + c) :=
      differentiableWithinAt_sectionCoord γ V1
        ((contMDiffOn_geodesicParallelSection hγ1 (by linarith) v (r + c)
          (hmap hr)).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt _ _ (γ (r + c)))
    have hγc : DifferentiableWithinAt ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) (γ (r + c)) ∘ γ)
        (Icc (a + c) (b + c)) (r + c) :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        (((contMDiffAt_extChartAt' (mem_chart_source _ (γ (r + c)))).comp_contMDiffWithinAt
          (r + c) (hγ1.contMDiffOn (r + c) (hmap hr))).mdifferentiableWithinAt (by simp))
    have hcomp := alongCurveWithin_comp
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)) γ V1 (fun s : ℝ ↦ s + c)
      ((differentiableAt_id.add_const c).differentiableWithinAt) hmap hγc hd1
    have hderiv : derivWithin (fun s : ℝ ↦ s + c) (Icc a b) r = 1 :=
      ((hasDerivAt_id r).add_const c).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab_lt r hr)
    rw [hderiv, one_smul, alongCurveWithin_geodesicParallelSection hγ1 (by linarith) v (hmap hr)]
      at hcomp
    exact hcomp
  exact eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ2 hab
    hV1_coord hV1_par (geodesicParallelSection_apply_left hγ1 (by linarith) v) ⟨hab, le_rfl⟩

private def rot12Mat (d : ℕ) (hd : 2 ≤ d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun r col ↦
    if r = ⟨2, by omega⟩ ∧ col = ⟨1, by omega⟩ then 1
    else if r = ⟨1, by omega⟩ ∧ col = ⟨2, by omega⟩ then -1
    else if r = col ∧ r ≠ ⟨1, by omega⟩ ∧ r ≠ ⟨2, by omega⟩ then 1
    else 0

private theorem rot12Mat_mem_unitaryGroup {d : ℕ} (hd : 2 ≤ d) :
    rot12Mat d hd ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let i₂ : Fin (d + 1) := ⟨2, by omega⟩
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hstar (r col : Fin (d + 1)) : (star (rot12Mat d hd)) r col = star (rot12Mat d hd col r) :=
    rfl
  simp_rw [hstar]
  by_cases ha1 : a = i₁
  · subst ha1; rw [Finset.sum_eq_single i₂]
    · by_cases hb1 : b = i₁
      · subst hb1; simp [rot12Mat, i₁, i₂]
      · simp [rot12Mat, i₁, i₂, h12.symm, hb1, Ne.symm hb1]
    · intro k _ hk2; simp [rot12Mat, i₁, i₂, hk2, h12]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  · by_cases ha2 : a = i₂
    · subst ha2; rw [Finset.sum_eq_single i₁]
      · by_cases hb2 : b = i₂
        · subst hb2; simp [rot12Mat, i₁, i₂, h12]
        · simp [rot12Mat, i₁, i₂, h12, hb2, Ne.symm hb2]
      · intro k _ hk1; simp [rot12Mat, i₁, i₂, hk1, h12.symm]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [rot12Mat, i₁, i₂, ha1, ha2]
        · simp [rot12Mat, i₁, i₂, ha1, ha2, hab]
      · intro k _ hka; simp [rot12Mat, i₁, i₂, ha1, ha2, hka]
      · intro h; exact absurd (Finset.mem_univ a) h

private def rot12Q (d : ℕ) (hd : 2 ≤ d) : Matrix.unitaryGroup (Fin (d + 1)) ℂ :=
  ⟨rot12Mat d hd, rot12Mat_mem_unitaryGroup hd⟩

private theorem rot12Q_comp_geodesic {d : ℕ} (hd : 2 ≤ d) :
    let e₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    let e₂ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨2, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [e₂, Fin.ext_iff]
    ∀ s : ℝ, unitaryUnitCP d (rot12Q d hd) (unitCPGeodesic he₁ he₂ he₁₂ s) =
      unitCPGeodesic he₁ he₂ he₁₂ (s + Real.pi) := by
  intro e₁ e₂ he₁ he₂ he₁₂ s
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let i₂ : Fin (d + 1) := ⟨2, by omega⟩
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  rw [unitCPGeodesic_def, unitCPGeodesic_def, unitaryUnitCP_mk, unitCPMk_eq_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]; ext k
  change (rot12Mat d hd *ᵥ WithLp.ofLp (unitCPGeodesicVec e₁ e₂ s)) k =
    unitCPGeodesicVec e₁ e₂ (s + Real.pi) k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add i₁ i₂ h12]
  · have hdiv : (s + Real.pi) / 2 = s / 2 + Real.pi / 2 := by ring
    by_cases hk1 : k = i₁
    · subst hk1
      simp [rot12Mat, h12, h12.symm, unitCPGeodesicVec_def, e₁, e₂, i₁, i₂,
        hdiv, Real.cos_add_pi_div_two]
    · by_cases hk2 : k = i₂
      · subst hk2
        simp [rot12Mat, h12, h12.symm, unitCPGeodesicVec_def, e₁, e₂, i₁, i₂,
          hdiv, Real.sin_add_pi_div_two]
      · simp [rot12Mat, hk1, hk2, unitCPGeodesicVec_def, e₁, e₂, i₁, i₂]
  · intro j _ hj; simp [unitCPGeodesicVec_def, e₁, e₂, i₁, i₂, hj.1, hj.2]
  · intro h; exact absurd (Finset.mem_univ i₁) h
  · intro h; exact absurd (Finset.mem_univ i₂) h

private theorem rot12Q_chart_deriv {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (ha : a ≠ 0) (c : ℂ) :
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    let j₀ : Fin d := ⟨0, by omega⟩
    let j₁ : Fin d := ⟨1, by omega⟩
    let za : Fin d → ℂ := Pi.single j₁ (a : ℂ)
    let zb : Fin d → ℂ := Pi.single j₁ ((-(a⁻¹) : ℝ) : ℂ)
    unitaryUnitCP d (rot12Q d hd) (unitCPAffineMap i₁ za) = unitCPAffineMap i₁ zb ∧
    tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d (rot12Q d hd) (unitCPAffineMap i₁ za))
        (unitCPAffineMap i₁ zb)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d (rot12Q d hd))
          (unitCPAffineMap i₁ za)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) za
            ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) za).symm (Pi.single j₀ c)))) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) zb
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) zb).symm (Pi.single j₀ (-(a : ℂ)⁻¹ * c))) := by
  intro i₁ j₀ j₁ za zb
  let i₀ : Fin (d + 1) := 0
  let i₂ : Fin (d + 1) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let η : ℝ → Fin d → ℂ := fun t ↦ za + (t : ℂ) • Pi.single j₀ c
  let ζ : ℝ → Fin d → ℂ := fun t ↦ zb + (t : ℂ) • Pi.single j₀ (-(a : ℂ)⁻¹ * c)
  have hη0 : η 0 = za := by simp [η]
  have hζ0 : ζ 0 = zb := by simp [ζ]
  have hi0 : i₁.succAbove j₀ = i₀ := by ext; simp [Fin.succAbove, i₁, i₀, j₀]
  have hi2 : i₁.succAbove j₁ = i₂ := by ext; simp [Fin.succAbove, i₁, i₂, j₁]
  have hcomp_eq : ∀ t : ℝ, unitaryUnitCP d (rot12Q d hd) (unitCPAffineMap i₁ (η t)) =
      unitCPAffineMap i₁ (ζ t) := fun t ↦ by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    rw [unitaryUnitCP_apply, unitCPAffineMap_def, unitCPAffineMap_def,
      WithMetric.ofWithMetric_toWithMetric, affineChart_symm_apply, affineChart_symm_apply,
      unitaryBiholomorph_mk]
    congr 1; rw [Projectivization.mk_eq_mk_iff']
    refine ⟨-(a : ℂ), ?_⟩
    ext k; rw [eq_comm, Matrix.mulVec, dotProduct]
    change (∑ x : Fin (d + 1),
        rot12Mat d hd k x * Fin.insertNth (α := fun _ ↦ ℂ) i₁ 1 (η t) x) =
      -(a : ℂ) * Fin.insertNth (α := fun _ ↦ ℂ) i₁ 1 (ζ t) k
    by_cases hk1 : k = i₁
    · subst hk1; rw [Finset.sum_eq_single i₂]
      · have hins : Fin.insertNth (α := fun _ ↦ ℂ) i₁ 1 (η t) i₂ = η t j₁ := by
          rw [← hi2, Fin.insertNth_apply_succAbove]
        rw [hins, Fin.insertNth_apply_same]
        simp [rot12Mat, i₁, i₂, η, za, hj01.symm]
      · intro m _ hm2; simp [rot12Mat, i₁, i₂, hm2]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk1
      by_cases hm0 : m = j₀
      · subst hm0
        have hins : Fin.insertNth (α := fun _ ↦ ℂ) i₁ 1 (η t) i₀ = η t j₀ := by
          rw [← hi0, Fin.insertNth_apply_succAbove]
        rw [Fin.insertNth_apply_succAbove, Finset.sum_eq_single i₀]
        · rw [hins, hi0]
          have h01' : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := h01
          have h02' : (0 : Fin (d + 1)) ≠ ⟨2, by omega⟩ := h02
          simp [rot12Mat, i₀, h01', h02', η, ζ, za, zb, hj01]
          field_simp [haC]
        · intro r _ hr0
          simp [rot12Mat, i₀, i₁, i₂, h01, h02, hi0, Ne.symm hr0]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · by_cases hm1 : m = j₁
        · subst hm1
          rw [Fin.insertNth_apply_succAbove, Finset.sum_eq_single i₁]
          · simp only [rot12Mat, Matrix.of_apply, hi2, i₁, i₂, and_self, ↓reduceIte, one_mul,
              Fin.insertNth_apply_same, ζ, zb, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hj01.symm, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv]
            field_simp [haC]; ring
          · intro r _ hr1; simp [rot12Mat, hi2, i₁, i₂, h12.symm, hr1]
          · intro h; exact absurd (Finset.mem_univ i₁) h
        · have hne2 : i₁.succAbove m ≠ i₂ := by
            intro h; rw [← hi2] at h; exact hm1 (Fin.succAbove_right_injective h)
          rw [Fin.insertNth_apply_succAbove, Finset.sum_eq_single (i₁.succAbove m)]
          · rw [Fin.insertNth_apply_succAbove]
            simp [rot12Mat, i₁, i₂, hk1, hne2, η, ζ, za, zb, hm0, hm1]
          · intro r _ hr; simp [rot12Mat, i₁, i₂, hk1, hne2, Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hpt : unitaryUnitCP d (rot12Q d hd) (unitCPAffineMap i₁ za) = unitCPAffineMap i₁ zb := by
    simpa [hη0, hζ0] using hcomp_eq 0
  refine ⟨hpt, ?_⟩
  have hη_d : HasDerivAt η (Pi.single j₀ c) 0 := by
    simpa [η] using ((Complex.ofRealCLM.hasDerivAt (x := 0)).smul_const
      (Pi.single j₀ c)).const_add za
  have hζ_d : HasDerivAt ζ (Pi.single j₀ (-(a : ℂ)⁻¹ * c)) 0 := by
    simpa [ζ] using ((Complex.ofRealCLM.hasDerivAt (x := 0)).smul_const
      (Pi.single j₀ (-(a : ℂ)⁻¹ * c))).const_add zb
  have hcv_lhs : curveVelocity 𝓘(ℝ, Fin d → ℂ)
        (unitaryUnitCP d (rot12Q d hd) ∘ (unitCPAffineMap i₁ ∘ η)) 0 =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d (rot12Q d hd))
        (unitCPAffineMap i₁ (η 0))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (η 0)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) η 0)) := by
    have h1 := curveVelocityWithin_map
      ((unitaryUnitCP d (rot12Q d hd)).mdifferentiableAt _) uniqueDiffWithinAt_univ
      (((contMDiff_unitCPAffineMap (d := d) i₁).mdifferentiable (by simp) (η 0)).comp 0
        hη_d.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
    have h2 := curveVelocityWithin_map
      ((contMDiff_unitCPAffineMap (d := d) i₁).mdifferentiable (by simp) (η 0))
      uniqueDiffWithinAt_univ hη_d.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    simpa only [curveVelocityWithin_univ, Function.comp_apply] using h1.trans (congrArg _ h2)
  have hcv_rhs : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ ∘ ζ) 0 =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (ζ 0)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) ζ 0) := by
    have h := curveVelocityWithin_map
      ((contMDiff_unitCPAffineMap (d := d) i₁).mdifferentiable (by simp) (ζ 0))
      uniqueDiffWithinAt_univ hζ_d.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    simpa only [curveVelocityWithin_univ] using h
  have hcv_eq : curveVelocity 𝓘(ℝ, Fin d → ℂ)
        (unitaryUnitCP d (rot12Q d hd) ∘ (unitCPAffineMap i₁ ∘ η)) 0 =
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (ζ 0))
        (unitaryUnitCP d (rot12Q d hd) (unitCPAffineMap i₁ (η 0)))
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ ∘ ζ) 0) := by
    have hfun : unitaryUnitCP d (rot12Q d hd) ∘ (unitCPAffineMap i₁ ∘ η) =
        unitCPAffineMap i₁ ∘ ζ := funext hcomp_eq
    refine tangentSpaceCast_eq_of_heq rfl (hcomp_eq 0) ?_; congr 1
  have hη_vel : curveVelocity 𝓘(ℝ, Fin d → ℂ) η 0 =
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (η 0)).symm (Pi.single j₀ c) := by
    rw [curveVelocity_eq_deriv, hη_d.deriv]; rfl
  have hζ_vel : curveVelocity 𝓘(ℝ, Fin d → ℂ) ζ 0 =
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (ζ 0)).symm (Pi.single j₀ (-(a : ℂ)⁻¹ * c)) := by
    rw [curveVelocity_eq_deriv, hζ_d.deriv]; rfl
  refine tangentSpaceCast_eq_of_heq hpt rfl ?_
  have h2 : HEq
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d (rot12Q d hd))
        (unitCPAffineMap i₁ za)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) za
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) za).symm (Pi.single j₀ c))))
      (curveVelocity 𝓘(ℝ, Fin d → ℂ)
        (unitaryUnitCP d (rot12Q d hd) ∘ (unitCPAffineMap i₁ ∘ η)) 0) := by
    rw [hcv_lhs, hη_vel]; generalize hq : η 0 = q at hη0 ⊢; subst hη0; rfl
  refine h2.trans ?_; rw [hcv_eq]
  have h3 := TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) (hcomp_eq 0).symm
    (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ ∘ ζ) 0)
  refine h3.trans ?_; rw [hcv_rhs, hζ_vel]; generalize hq : ζ 0 = q at hζ0 ⊢; subst hζ0; rfl

private lemma heq_mfderiv_unitaryUnitCP_cast {d : ℕ}
    (Q : Matrix.unitaryGroup (Fin (d + 1)) ℂ) (i : Fin (d + 1))
    {p : UnitCurvatureCP d} {r r₀ v : Fin d → ℂ}
    (hp : p = unitCPAffineMap i r) (hr : r = r₀) :
    HEq
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d Q) p
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i r) p
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) r
            ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) r).symm v))))
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d Q) (unitCPAffineMap i r₀)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i) r₀
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) r₀).symm v))) := by
  subst hp; subst hr; rfl

private theorem geodesicParallelSection_heq {d : ℕ}
    {γ₁ γ₂ : ℝ → UnitCurvatureCP d} {a₁ b₁ a₂ b₂ : ℝ}
    (hγ : γ₁ = γ₂) (ha : a₁ = a₂) (hb : b₁ = b₂) (hab₁ : a₁ ≤ b₁)
    (h1 : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ₁ (Icc a₁ b₁))
    (h2 : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ₂ (Icc a₂ b₂))
    {v₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ₁ a₁)}
    {v₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ₂ a₂)} (hv : HEq v₁ v₂) :
    HEq (geodesicParallelSection h1 hab₁ v₁ b₁)
      (geodesicParallelSection h2 (ha ▸ hb ▸ hab₁) v₂ b₂) := by
  subst hγ; subst ha; subst hb; cases eq_of_heq hv; rfl

/-- **Holonomy `-1` around a closed geodesic in `ℝℙ² ⊂ ℂℙᵈ` (`UnitCurvatureCP d`)**:
along the closed geodesic `σ(s) = [0 : cos(s/2) : sin(s/2) : 0 ...]` of length `2 π` in
`UnitCurvatureCP d` (`d ≥ 2`), parallel transport from `s = 0` to `s = 2 π` sends the unit normal
tangent vector `w = γ_{e₀, e₁}'(π)` (orthogonal to `σ'(0)` and tangent to the standard `ℝℙ²`) to
`-w`. -/
theorem realProjective_closedGeodesic_holonomy_neg {d : ℕ} (hd : 2 ≤ d) :
    let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    let e₂ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨2, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [e₁, Fin.ext_iff]
    have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [e₂, Fin.ext_iff]
    let σ := unitCPGeodesic he₁ he₂ he₁₂
    have hσ : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) σ (Icc 0 (2 * Real.pi)) :=
      (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_unitCPGeodesic he₁ he₂ he₁₂)).mono
        (uniqueDiffOn_Icc (by positivity)) (subset_univ _)
    let w : TangentSpace 𝓘(ℝ, Fin d → ℂ) (σ 0) :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ he₁ he₀₁ Real.pi) (σ 0)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ he₁ he₀₁) Real.pi)
    geodesicParallelTransport hσ (by positivity) w =
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ 0) (σ (2 * Real.pi)) (-w) := by
  intro e₀ e₁ e₂ he₀ he₁ he₂ he₀₁ he₁₂ σ hσ w
  let Q := rot12Q d hd
  have hQ_shift : ∀ s : ℝ, unitaryUnitCP d Q (σ s) = σ (s + Real.pi) := rot12Q_comp_geodesic hd
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, by omega⟩
  let z (s : ℝ) : Fin d → ℂ := Pi.single j₁ (Real.tan (s / 2) : ℂ)
  let V (s : ℝ) : Fin d → ℂ := Pi.single j₀ (-(2 : ℝ)⁻¹ / (Real.cos (s / 2) : ℂ))
  have ⟨hσ_chart, hpar_half⟩ := parallelSection_chartOne_e1_e2 hd
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (-(2 : ℝ)⁻¹ : ℂ)
  let hσ_half : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) σ (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    isGeodesicCurveOn_unitCPGeodesic he₁ he₂ he₁₂
      (uniqueDiffOn_Icc (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos]))
  let W (s : ℝ) : TangentSpace 𝓘(ℝ, Fin d → ℂ) (σ s) :=
    tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (z s)) (σ s)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z s)
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z s)).symm (V s)))
  have hw_eq : w = W 0 := by
    let v0 : EuclideanSpace ℂ (Fin (d + 1)) :=
      Complex.exp (Complex.I * (0 : ℝ)) • ((Real.cos 0 : ℂ) • e₁ + (Real.sin 0 : ℂ) • e₂)
    have hv0 : ‖v0‖ = 1 := by simp [v0, he₁]
    have h0v0 : ⟪e₀, v0⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [v0, e₁, e₂, Fin.ext_iff]
    have ⟨hAE_pt, hAE_vel⟩ := curveVelocity_arrival_chartOne hd (φ := 0) (θ := 0) (by norm_num)
    have hAE_std_eq : unitCPGeodesic he₀ he₁ he₀₁ = unitCPGeodesic he₀ hv0 h0v0 := by
      funext t; rw [unitCPGeodesic_def, unitCPGeodesic_def]; congr 1
      simp [unitCPGeodesicVec_def, v0]
    rw [← hAE_std_eq] at hAE_pt hAE_vel
    have hz0 : z 0 = Pi.single j₁ (Real.tan 0 : ℂ) := by simp [z]
    have hV0 : V 0 = Pi.single j₀
        (-(2 : ℝ)⁻¹ * Complex.exp (-(Complex.I * (0 : ℝ))) / (Real.cos 0 : ℂ)) := by simp [V]
    refine tangentSpaceCast_eq_of_heq ((show unitCPGeodesic he₀ he₁ he₀₁ Real.pi = σ 0 by
      rw [unitCPGeodesic_pi]; dsimp only [σ]; rw [unitCPGeodesic_zero]).trans
      (hσ_chart 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)) rfl ?_
    refine (TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) hAE_pt _).symm.trans ?_
    rw [hAE_vel, hV0]; generalize hq : z 0 = q at hz0 ⊢; subst hz0; rfl
  have hleft_sub : geodesicParallelSection
      (hσ_half.mono (uniqueDiffOn_Icc (show -(Real.pi / 2) < 0 by linarith [Real.pi_pos]))
        (Icc_subset_Icc_right (by linarith [Real.pi_pos])))
      (by linarith [Real.pi_pos]) (W (-(Real.pi / 2))) 0 = W 0 :=
    (geodesicParallelSection_restrict hσ_half (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (W (-(Real.pi / 2))) ⟨by linarith [Real.pi_pos], le_rfl⟩).trans
      (hpar_half 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).symm
  have hsub_3pi2 : Icc (-(Real.pi / 2) + Real.pi) (Real.pi / 2 + Real.pi) ⊆ Icc 0 (2 * Real.pi) :=
    fun _ hr ↦ ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, Real.pi_pos]⟩
  have hsub_2pi : Icc (-(Real.pi / 2) + 2 * Real.pi) (0 + 2 * Real.pi) ⊆ Icc 0 (2 * Real.pi) :=
    fun _ hr ↦ ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, Real.pi_pos]⟩
  have h0_pi2 : geodesicParallelSection
      (hσ.mono (uniqueDiffOn_Icc (show (0 : ℝ) < Real.pi / 2 by positivity))
        (Icc_subset_Icc_right (by linarith [Real.pi_pos])))
      (by positivity : (0 : ℝ) ≤ Real.pi / 2) (W 0) (Real.pi / 2) = W (Real.pi / 2) := by
    have hmid := geodesicParallelSection_split (a := -(Real.pi / 2)) (m := 0) (b := Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hσ_half (W (-(Real.pi / 2)))
    have hright := hpar_half (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [hleft_sub] at hmid; exact hmid.symm.trans hright.symm
  have hσ_neg := (hσ_chart (-(Real.pi / 2)) ⟨le_rfl, by linarith [Real.pi_pos]⟩).symm
  have hσ_pos := (hσ_chart (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩).symm
  have hQ_neg : tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d Q (σ (-(Real.pi / 2))))
      (σ (Real.pi / 2)) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d Q)
        (σ (-(Real.pi / 2))) (W (-(Real.pi / 2)))) = W (Real.pi / 2) := by
    have ⟨hpt, hder⟩ := rot12Q_chart_deriv hd (-1) (by norm_num)
      (-(2 : ℝ)⁻¹ / (Real.cos (-(Real.pi / 2) / 2) : ℂ))
    have hz_neg : z (-(Real.pi / 2)) = Pi.single j₁ ((-1 : ℝ) : ℂ) := by
      dsimp only [z]; rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
        Real.tan_neg, Real.tan_pi_div_four]
    have hz_pos : z (Real.pi / 2) = Pi.single j₁ ((-(-1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      dsimp only [z]; rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring,
        Real.tan_pi_div_four]; norm_num
    have hV_pos : V (Real.pi / 2) = Pi.single j₀ (-((-1 : ℝ) : ℂ)⁻¹ *
        (-(2 : ℝ)⁻¹ / (Real.cos (-(Real.pi / 2) / 2) : ℂ))) := by simp [V, neg_div, Real.cos_neg]
    have hQ_eq : unitaryUnitCP d Q (σ (-(Real.pi / 2))) = σ (Real.pi / 2) := by
      rw [hQ_shift]; congr 1; ring
    refine tangentSpaceCast_eq_of_heq (hQ_eq.trans hσ_pos.symm) rfl ?_
    have h3 := heq_mfderiv_unitaryUnitCP_cast Q i₁ hσ_neg.symm hz_neg
      (v := V (-(Real.pi / 2)))
    refine h3.trans ((TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) hpt _).symm.trans ?_)
    rw [hder, hV_pos]; generalize hz : z (Real.pi / 2) = q at hz_pos ⊢; subst hz_pos; rfl
  have hQ_pos : tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d Q (σ (Real.pi / 2)))
      (σ (3 * Real.pi / 2)) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d Q)
        (σ (Real.pi / 2)) (W (Real.pi / 2))) =
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ (-(Real.pi / 2))) (σ (3 * Real.pi / 2))
        (-W (-(Real.pi / 2))) := by
    have ⟨hpt, hder⟩ := rot12Q_chart_deriv hd 1 one_ne_zero
      (-(2 : ℝ)⁻¹ / (Real.cos (Real.pi / 2 / 2) : ℂ))
    have hz_pos : z (Real.pi / 2) = Pi.single j₁ ((1 : ℝ) : ℂ) := by
      dsimp only [z]; rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    have hz_neg : z (-(Real.pi / 2)) = Pi.single j₁ ((-(1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      dsimp only [z]; rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
        Real.tan_neg, Real.tan_pi_div_four]; norm_num
    have hV_neg : -V (-(Real.pi / 2)) = Pi.single j₀ (-((1 : ℝ) : ℂ)⁻¹ *
        (-(2 : ℝ)⁻¹ / (Real.cos (Real.pi / 2 / 2) : ℂ))) := by
      ext k; by_cases hk : k = j₀ <;> simp [V, hk, neg_div]
    have hQ_eq : unitaryUnitCP d Q (σ (Real.pi / 2)) = σ (3 * Real.pi / 2) := by
      rw [hQ_shift]; congr 1; ring
    have hper : σ (-(Real.pi / 2)) = σ (3 * Real.pi / 2) := by
      dsimp only [σ]
      rw [show 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring, unitCPGeodesic_add_two_pi]
    have hW_neg : -W (-(Real.pi / 2)) =
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁ (z (-(Real.pi / 2))))
          (σ (-(Real.pi / 2)))
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap i₁) (z (-(Real.pi / 2)))
            ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z (-(Real.pi / 2)))).symm
              (-V (-(Real.pi / 2))))) := by simp [W, map_neg]
    rw [hW_neg]
    refine tangentSpaceCast_eq_of_heq (hQ_eq.trans (hper.symm.trans hσ_neg.symm)) rfl ?_
    have h3 := heq_mfderiv_unitaryUnitCP_cast Q i₁ hσ_pos.symm hz_pos
      (v := V (Real.pi / 2))
    refine h3.trans ((TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) hpt _).symm.trans ?_)
    rw [hder, hV_neg]; generalize hz : z (-(Real.pi / 2)) = q at hz_neg ⊢; subst hz_neg; rfl
  have hpi2_3pi2 :
      geodesicParallelSection
          (hσ.mono (uniqueDiffOn_Icc (show Real.pi / 2 < 3 * Real.pi / 2 by linarith [Real.pi_pos]))
            (Icc_subset_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
          (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 2)
          (W (Real.pi / 2)) (3 * Real.pi / 2) =
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ (-(Real.pi / 2))) (σ (3 * Real.pi / 2))
          (-W (-(Real.pi / 2))) := by
    have hfun : (fun s : ℝ ↦ σ (s + Real.pi)) = unitaryUnitCP d Q ∘ σ :=
      funext fun s ↦ (hQ_shift s).symm
    have ha1 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    have hb1 : Real.pi / 2 + Real.pi = 3 * Real.pi / 2 := by ring
    have hsh := @geodesicParallelSection_shift d σ (-(Real.pi / 2)) (Real.pi / 2) Real.pi
      (by linarith [Real.pi_pos])
      (hσ.mono (uniqueDiffOn_Icc (show -(Real.pi / 2) + Real.pi < Real.pi / 2 + Real.pi by
        linarith [Real.pi_pos])) hsub_3pi2)
      (by rw [hfun]; exact (unitaryUnitCP d Q).isGeodesicCurveOn_comp_iff.mpr hσ_half)
      (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ (Real.pi / 2)) (σ (-(Real.pi / 2) + Real.pi))
        (W (Real.pi / 2)))
    have hnat := mfderiv_geodesicParallelSection (unitaryUnitCP d Q) hσ_half
      (by linarith [Real.pi_pos]) (W (-(Real.pi / 2))) ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [← hpar_half (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩] at hnat
    have hvv : HEq (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ (Real.pi / 2))
          (σ (-(Real.pi / 2) + Real.pi)) (W (Real.pi / 2)))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d Q) (σ (-(Real.pi / 2)))
          (W (-(Real.pi / 2)))) := by
      rw [← hQ_neg]
      exact (TauCeti.heq_tangentSpaceCast (congrArg σ ha1.symm) _).trans
        (TauCeti.heq_tangentSpaceCast (by rw [hQ_shift, ha1]) _)
    have hheq1 := geodesicParallelSection_heq rfl ha1 hb1 (by linarith [Real.pi_pos])
      (hσ.mono (uniqueDiffOn_Icc (show -(Real.pi / 2) + Real.pi < Real.pi / 2 + Real.pi by
        linarith [Real.pi_pos])) hsub_3pi2)
      (hσ.mono (uniqueDiffOn_Icc (show Real.pi / 2 < 3 * Real.pi / 2 by linarith [Real.pi_pos]))
        (Icc_subset_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
      (TauCeti.heq_tangentSpaceCast (congrArg σ ha1.symm) (W (Real.pi / 2)))
    have hheq2 := geodesicParallelSection_heq hfun rfl rfl (by linarith [Real.pi_pos])
      (by rw [hfun]; exact (unitaryUnitCP d Q).isGeodesicCurveOn_comp_iff.mpr hσ_half)
      ((unitaryUnitCP d Q).isGeodesicCurveOn_comp_iff.mpr hσ_half) hvv
    refine eq_of_heq (hheq1.symm.trans ?_); rw [hsh]; refine hheq2.trans ?_; rw [← hnat, ← hQ_pos]
    exact TauCeti.heq_tangentSpaceCast
      (show unitaryUnitCP d Q (σ (Real.pi / 2)) = σ (3 * Real.pi / 2) by rw [hQ_shift, hb1]) _
  have h3pi2_2pi :
      geodesicParallelSection
          (hσ.mono (uniqueDiffOn_Icc (show 3 * Real.pi / 2 < 2 * Real.pi by linarith [Real.pi_pos]))
            (Icc_subset_Icc_left (by linarith [Real.pi_pos])))
          (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi)
          (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ (-(Real.pi / 2))) (σ (3 * Real.pi / 2))
            (-W (-(Real.pi / 2)))) (2 * Real.pi) =
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ 0) (σ (2 * Real.pi)) (-W 0) := by
    have hfun : (fun s : ℝ ↦ σ (s + 2 * Real.pi)) = σ := by
      funext s; dsimp only [σ]; exact unitCPGeodesic_add_two_pi he₁ he₂ he₁₂ s
    have hσ_left : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) σ (Icc (-(Real.pi / 2)) 0) :=
      hσ_half.mono (uniqueDiffOn_Icc (show -(Real.pi / 2) < 0 by linarith [Real.pi_pos]))
        (Icc_subset_Icc_right (by linarith [Real.pi_pos]))
    have ha2 : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
    have hb2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    have hsh := @geodesicParallelSection_shift d σ (-(Real.pi / 2)) 0 (2 * Real.pi)
      (by linarith [Real.pi_pos])
      (hσ.mono (uniqueDiffOn_Icc (show -(Real.pi / 2) + 2 * Real.pi < 0 + 2 * Real.pi by
        linarith [Real.pi_pos])) hsub_2pi)
      (by rw [hfun]; exact hσ_left)
      (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (σ (-(Real.pi / 2))) (σ (-(Real.pi / 2) + 2 * Real.pi))
        (-W (-(Real.pi / 2))))
    have hneg_sec : geodesicParallelSection hσ_left (by linarith [Real.pi_pos])
        (-W (-(Real.pi / 2))) 0 = -W 0 := by
      have hsm := geodesicParallelSection_smul hσ_left (by linarith [Real.pi_pos]) (-1 : ℝ)
        (W (-(Real.pi / 2))) (t := 0) ⟨by linarith [Real.pi_pos], le_rfl⟩
      simpa [hleft_sub] using hsm
    have hper_neg : σ (-(Real.pi / 2)) = σ (-(Real.pi / 2) + 2 * Real.pi) := by
      dsimp only [σ]; exact (unitCPGeodesic_add_two_pi he₁ he₂ he₁₂ _).symm
    have hheq1 := geodesicParallelSection_heq rfl ha2 hb2 (by linarith [Real.pi_pos])
      (hσ.mono (uniqueDiffOn_Icc (show -(Real.pi / 2) + 2 * Real.pi < 0 + 2 * Real.pi by
        linarith [Real.pi_pos])) hsub_2pi)
      (hσ.mono (uniqueDiffOn_Icc (show 3 * Real.pi / 2 < 2 * Real.pi by linarith [Real.pi_pos]))
        (Icc_subset_Icc_left (by linarith [Real.pi_pos])))
      ((TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) hper_neg (-W (-(Real.pi / 2)))).trans
        (TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ))
          (show σ (-(Real.pi / 2)) = σ (3 * Real.pi / 2) by rw [← ha2]; exact hper_neg)
          (-W (-(Real.pi / 2)))).symm)
    have hheq2 := geodesicParallelSection_heq hfun rfl rfl (by linarith [Real.pi_pos])
      (by rw [hfun]; exact hσ_left) hσ_left
      (TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) hper_neg (-W (-(Real.pi / 2))))
    refine eq_of_heq (hheq1.symm.trans ?_); rw [hsh]; refine hheq2.trans ?_; rw [hneg_sec]
    exact (TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ)) (show σ 0 = σ (2 * Real.pi) by
      dsimp only [σ]; simpa using (unitCPGeodesic_add_two_pi he₁ he₂ he₁₂ 0).symm) (-W 0)).symm
  rw [geodesicParallelTransport_apply, hw_eq,
    @geodesicParallelSection_split d σ 0 (3 * Real.pi / 2) (2 * Real.pi)
      (by positivity) (by linarith [Real.pi_pos]) hσ (W 0),
    @geodesicParallelSection_split d σ 0 (Real.pi / 2) (3 * Real.pi / 2) (by positivity)
      (by linarith [Real.pi_pos]) (hσ.mono (uniqueDiffOn_Icc (by positivity))
        (Icc_subset_Icc_right (by linarith [Real.pi_pos]))) (W 0),
    h0_pi2, hpi2_3pi2, h3pi2_2pi]

end ParallelTransportAndHolonomy

end ComplexProjective
