module

public import PaperLib.Analysis.BoundedVariation.SteinerProjection.AtomicDerivative
public import PaperLib.Analysis.BoundedVariation.SteinerProjection.Coarea
public import Mathlib.Basic.Real.Sign
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Vol'pert One-Dimensional Reduced-Boundary Slicing

This module proves Vol'pert's reduced-boundary slicing theorem (Ambrosio–Fusco–Pallara,
Theorem 3.108) by combining the rectifiable coarea formula on reduced boundaries
(`PaperLib.Analysis.BoundedVariation.SteinerProjection.Coarea`) with the one-dimensional
finite-atomic-derivative structure theorem and countable `C¹`-dense test family
(`PaperLib.Analysis.BoundedVariation.SteinerProjection.AtomicDerivative`):

1. **Vol'pert slicing of reduced boundaries** (`MeasureTheory.ae_volpert_slicing_reducedBoundary`,
   `MeasureTheory.ae_volpert_slicing_reducedBoundary_of_volume_lt_top`): for a null-measurable set
   `s ⊆ E` of finite perimeter and unit direction `e : E`, for almost every `x' ∈ (ℝ ∙ e)ᗮ`, the
   line section `s_{x'} = {t | (x' : E) + t • e ∈ s}` has finite one-dimensional perimeter with
   `reducedBoundary volume ⊤ s_{x'} = (reducedBoundary volume ⊤ s)_{x'}`,
   `⟪e, outerNormal volume ⊤ s (x' + y • e)⟫ ≠ 0`,
   `outerNormal volume ⊤ s_{x'} y = Real.sign ⟪e, outerNormal volume ⊤ s (x' + y • e)⟫`,
   matching ambient and sliced precise representatives off `(∂* s)_{x'}`, and matching one-sided
   jump limits at every `y ∈ (∂* s)_{x'}`.
2. **Borel good-slice set** (`MeasureTheory.exists_measurableSet_volpert_good_slices`): existence of
   a Borel measurable full-measure subset `G ⊆ {x' | 0 < volume s_{x'} ∧ volume s_{x'} < ⊤}` on
   which all Vol'pert slicing properties hold pointwise.
3. **Two-dimensional unit-disk witness** (`MeasureTheory.volpert_slicing_ball_fin2`).

## Main declarations

- `MeasureTheory.ae_volpert_slicing_reducedBoundary`,
- `MeasureTheory.ae_volpert_slicing_reducedBoundary_of_volume_lt_top`,
- `MeasureTheory.exists_measurableSet_volpert_good_slices`,
- `MeasureTheory.volpert_slicing_ball_fin2`.

## References

* Youjiang Lin, *The Petty projection inequality for sets of finite perimeter*, arXiv:2102.07103
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter Metric Module MeasureTheory Measure TopologicalSpace TestFunction TauCeti
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace MeasureTheory

/-! ### Part 1: Vol'pert Reduced-Boundary Slicing (AFP Theorem 3.108) -/

section VolpertSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma real_sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) +
      (Iio (0 : ℝ)).indicator (fun _ ↦ (-1 : ℝ)) := by
    funext r
    rcases lt_trichotomy r 0 with h | rfl | h
    · simp [Real.sign_of_neg h, not_lt.mpr h.le, h]
    · simp
    · simp [Real.sign_of_pos h, not_lt.mpr h.le, h]
  rw [heq]
  exact (measurable_const.indicator measurableSet_Ioi).add
    (measurable_const.indicator measurableSet_Iio)

private lemma setIntegral_count_finset (S : Finset ℝ) (f : ℝ → ℝ) :
    ∫ t in (S : Set ℝ), f t ∂Measure.count = ∑ t ∈ S, f t := by
  classical
  have hint : IntegrableOn f (S : Set ℝ) Measure.count := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.coe_insert, Set.insert_eq]
        exact (integrableOn_singleton (hx := by simp)).union ih
  rw [setIntegral_finset S hint]
  simp [Measure.real_def]

private lemma locallyIntegrableOn_indicator_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {s : Set F} (hs : NullMeasurableSet s volume) (Ω : Opens F) :
    LocallyIntegrableOn (s.indicator (1 : F → ℝ)) Ω volume := by
  have hmeas : AEStronglyMeasurable (s.indicator (1 : F → ℝ)) volume :=
    aestronglyMeasurable_const.indicator₀ hs
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K _ hK ↦ ?_
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hmeas (M := 1)
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])

private lemma tensor_gaussGreen_lineSection {e : E} (he : ‖e‖ = 1) {s : Set E}
    (hsm : NullMeasurableSet s volume) (hper : perimeter volume ⊤ s < ⊤)
    (η : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), ℝ)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x' : (ℝ ∙ e)ᗮ, η x' * ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv ψ t =
      ∫ x' : (ℝ ∙ e)ᗮ, η x' *
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count := by
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  let f : E → ℝ := fun x ↦ η (π x) * ψ ⟪e, x⟫
  let Φ : E → E := fun x ↦ f x • e
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    (η.contDiff.comp π.contDiff).mul (ψ.contDiff.comp (innerSL ℝ e).contDiff)
  have hΦ_smooth : ContDiff ℝ 1 Φ := (hf_smooth.smul contDiff_const).of_le (by simp)
  have hΦ_cpt : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((η.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
        (orthogonalLineEquiv e he).continuous) fun x hx ↦ ?_
    have hf0 : f x ≠ 0 := fun h0 ↦ hx (by simp [Φ, h0])
    have hη0 : η (π x) ≠ 0 := left_ne_zero_of_mul hf0
    have hψ0 : ψ ⟪e, x⟫ ≠ 0 := right_ne_zero_of_mul hf0
    refine ⟨(π x, ⟪e, x⟫), ⟨subset_tsupport _ hη0, subset_tsupport _ hψ0⟩, ?_⟩
    rw [orthogonalLineEquiv_apply]
    have h := Submodule.starProjection_orthogonal_val (K := (ℝ ∙ e)) x
    rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) he x] at h
    change (ℝ ∙ e)ᗮ.starProjection x + ⟪e, x⟫ • e = x
    rw [h]; abel
  have htrace (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) = η (π x) * deriv ψ ⟪e, x⟫ := by
    have hΦ_fd : fderiv ℝ Φ x = (fderiv ℝ f x).smulRight e :=
      ((hf_smooth.differentiable (by simp) x).hasFDerivAt.smul_const e).fderiv
    rw [hΦ_fd]
    change LinearMap.trace ℝ E ((fderiv ℝ f x).toLinearMap.smulRight e) = _
    rw [LinearMap.trace_smulRight]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
      simpa using (hf_smooth.differentiable (by simp) x).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (fderiv ℝ f x e) 0 := by
      simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
    have hcomp_eq : (fun t : ℝ ↦ f (x + t • e)) = fun t : ℝ ↦ η (π x) * ψ (⟪e, x⟫ + t) := by
      funext t
      have hπ : π (x + t • e) = π x := by
        simp [π, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
          (Submodule.mem_span_singleton_self e)]
      have hinner : ⟪e, x + t • e⟫ = ⟪e, x⟫ + t := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      simp [f, hπ, hinner]
    have hd2 : HasDerivAt (fun t : ℝ ↦ η (π x) * ψ (⟪e, x⟫ + t)) (η (π x) * deriv ψ ⟪e, x⟫) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ψ (⟪e, x⟫ + t)) (deriv ψ ⟪e, x⟫) 0 := by
        simpa [Function.comp_def] using
          ((ψ.contDiff.differentiable (by simp) _).hasDerivAt).comp 0
            ((hasDerivAt_id (0 : ℝ)).const_add ⟪e, x⟫)
      simpa using h1.const_mul (η (π x))
    rw [hcomp_eq] at hcomp
    exact hcomp.unique hd2
  have hsloc : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top (by simpa using hsm) hper.ne
  have hGG := hsloc.integral_trace_fderiv_eq_integral_inner_outerNormal hΦ_smooth hΦ_cpt
    (subset_univ _)
  have hlhs : ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) =
      ∫ x' : (ℝ ∙ e)ᗮ, η x' * ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv ψ t := by
    simp_rw [htrace]
    have hint_E : Integrable (fun x : E ↦ s.indicator (1 : E → ℝ) x * (η (π x) * deriv ψ ⟪e, x⟫))
        volume := by
      have hcont : Continuous (fun x : E ↦ η (π x) * deriv ψ ⟪e, x⟫) :=
        (η.continuous.comp π.continuous).mul
          ((ψ.contDiff.continuous_deriv (by simp)).comp (innerSL ℝ e).continuous)
      have hcpt : HasCompactSupport (fun x : E ↦ η (π x) * deriv ψ ⟪e, x⟫) := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((η.hasCompactSupport.isCompact.prod
            (ψ.hasCompactSupport.deriv).isCompact).image
            (orthogonalLineEquiv e he).continuous) fun x hx ↦ ?_
        have hη0 : η (π x) ≠ 0 := left_ne_zero_of_mul hx
        have hψ0 : deriv ψ ⟪e, x⟫ ≠ 0 := right_ne_zero_of_mul hx
        refine ⟨(π x, ⟪e, x⟫), ⟨subset_tsupport _ hη0, subset_tsupport _ hψ0⟩, ?_⟩
        rw [orthogonalLineEquiv_apply]
        have h := Submodule.starProjection_orthogonal_val (K := (ℝ ∙ e)) x
        rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) he x] at h
        change (ℝ ∙ e)ᗮ.starProjection x + ⟪e, x⟫ • e = x
        rw [h]; abel
      refine (hcont.integrable_of_hasCompactSupport hcpt).norm.mono'
        ((aestronglyMeasurable_const.indicator₀ hsm).mul hcont.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      by_cases hx : x ∈ s
      · simp [hx]
      · rw [Set.indicator_of_notMem hx, norm_zero, zero_mul]
        exact norm_nonneg _
    rw [← integral_indicator₀ hsm]
    have h1 : (∫ x, s.indicator (fun x ↦ η (π x) * deriv ψ ⟪e, x⟫) x) =
        ∫ x, s.indicator (1 : E → ℝ) x * (η (π x) * deriv ψ ⟪e, x⟫) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
    rw [h1, ← (measurePreserving_orthogonalLineEquiv e he).integral_comp
      (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
      (fun x ↦ s.indicator (1 : E → ℝ) x * (η (π x) * deriv ψ ⟪e, x⟫))]
    have hint_prod := (measurePreserving_orthogonalLineEquiv e he).integrable_comp_of_integrable
      hint_E
    dsimp only [Function.comp_def] at hint_prod
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_nullMeasurableSet_lineSection e he hsm] with x' hx'm
    have hsimp (t : ℝ) : s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he (x', t)) *
        (η (π (orthogonalLineEquiv e he (x', t))) *
          deriv ψ ⟪e, orthogonalLineEquiv e he (x', t)⟫) =
        η x' * ({u : ℝ | (x' : E) + u • e ∈ s}.indicator (fun u ↦ deriv ψ u) t) := by
      have hπ : π ((x' : E) + t • e) = x' := by
        simp [π]
      have hinner : ⟪e, (x' : E) + t • e⟫ = t := by
        rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp x'.property,
          zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      rw [orthogonalLineEquiv_apply, hπ, hinner]
      by_cases ht : (x' : E) + t • e ∈ s <;> simp [ht]
    simp_rw [hsimp, integral_const_mul, integral_indicator₀ hx'm]
  have hrhs : ∫ y in reducedBoundary volume ⊤ s,
        ⟪Φ y, outerNormal volume ⊤ s y⟫ ∂μHE[finrank ℝ E - 1] =
      ∫ x' : (ℝ ∙ e)ᗮ, η x' *
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count := by
    let g : E → ℝ := fun y ↦ η (π y) * ψ ⟪e, y⟫ *
      Real.sign ⟪e, outerNormalBorel volume ⊤ s y⟫
    have hg_meas : Measurable g :=
      ((η.continuous.measurable.comp π.continuous.measurable).mul
        (ψ.continuous.measurable.comp (innerSL ℝ e).continuous.measurable)).mul
        (measurable_real_sign.comp (continuous_inner.measurable.comp
          (measurable_const.prodMk measurable_outerNormalBorel)))
    obtain ⟨Mη, hMη⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
    obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hM_fin : μHE[finrank ℝ E - 1] (reducedBoundary volume ⊤ s) < ⊤ := by
      rwa [← hsloc.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
    have hco_int : IntegrableOn (fun y ↦ g y * |⟪e, outerNormal volume ⊤ s y⟫|)
        (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1] := by
      have haesm : AEStronglyMeasurable (fun y ↦ g y * |⟪e, outerNormal volume ⊤ s y⟫|)
          (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)) := by
        have hm : Measurable fun y ↦ g y * |⟪e, outerNormalBorel volume ⊤ s y⟫| :=
          hg_meas.mul (continuous_abs.measurable.comp (continuous_inner.measurable.comp
            (measurable_const.prodMk measurable_outerNormalBorel)))
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
        simp [outerNormalBorel_of_mem hy]
      refine (integrableOn_const (C := max Mη 0 * max Mψ 0) hM_fin.ne).mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      have h1 : |g y| ≤ max Mη 0 * max Mψ 0 := by
        dsimp only [g]
        rw [abs_mul, abs_mul]
        have hsign : |Real.sign ⟪e, outerNormalBorel volume ⊤ s y⟫| ≤ 1 := by
          rcases Real.sign_apply_eq ⟪e, outerNormalBorel volume ⊤ s y⟫ with h | h | h <;>
            simp [h]
        have hηb : |η (π y)| ≤ max Mη 0 := (hMη _).trans (le_max_left _ _)
        have hψb : |ψ ⟪e, y⟫| ≤ max Mψ 0 := (hMψ _).trans (le_max_left _ _)
        calc |η (π y)| * |ψ ⟪e, y⟫| * |Real.sign _|
            ≤ (max Mη 0 * max Mψ 0) * 1 :=
              mul_le_mul (mul_le_mul hηb hψb (abs_nonneg _) (le_max_right _ _))
                hsign (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          _ = max Mη 0 * max Mψ 0 := mul_one _
      have h2 : |⟪e, outerNormal volume ⊤ s y⟫| ≤ 1 := by
        simpa [he, norm_outerNormal hy] using abs_real_inner_le_norm e (outerNormal volume ⊤ s y)
      calc |g y| * |⟪e, outerNormal volume ⊤ s y⟫|
          ≤ (max Mη 0 * max Mψ 0) * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        _ = max Mη 0 * max Mψ 0 := mul_one _
    have hpt : ∫ y in reducedBoundary volume ⊤ s,
          ⟪Φ y, outerNormal volume ⊤ s y⟫ ∂μHE[finrank ℝ E - 1] =
        ∫ y in reducedBoundary volume ⊤ s,
          g y * |⟪e, outerNormal volume ⊤ s y⟫| ∂μHE[finrank ℝ E - 1] := by
      refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
      dsimp only [Φ, f, g]
      rw [real_inner_smul_left, outerNormalBorel_of_mem hy, mul_assoc (η (π y) * ψ ⟪e, y⟫),
        real_sign_mul_abs]
    rw [hpt, (integral_mul_abs_inner_outerNormal_reducedBoundary he s hg_meas hco_int).2.2]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    have hfib : ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          g ((x' : E) + t • e) ∂Measure.count =
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          η x' * (ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫)
            ∂Measure.count := by
      refine setIntegral_congr_fun
        (measurableSet_reducedBoundary_measurability.preimage
          (continuous_const.add (continuous_id.smul continuous_const)).measurable) fun t ht ↦ ?_
      have hπ : π ((x' : E) + t • e) = x' := by
        simp [π]
      have hinner : ⟪e, (x' : E) + t • e⟫ = t := by
        rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp x'.property,
          zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      dsimp only [g]
      rw [hπ, hinner, outerNormalBorel_of_mem ht, mul_assoc]
    dsimp only
    rw [hfib, integral_const_mul]
  exact hlhs.symm.trans (hGG.trans hrhs)

private lemma ae_lineSection_atomic_deriv {e : E} (he : ‖e‖ = 1) {s : Set E}
    (hsm : NullMeasurableSet s volume) (hper : perimeter volume ⊤ s < ⊤) :
    ∀ᵐ x' : (ℝ ∙ e)ᗮ,
      NullMeasurableSet {t : ℝ | (x' : E) + t • e ∈ s} volume ∧
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}.Finite ∧
      (∀ t : ℝ, (x' : E) + t • e ∈ reducedBoundary volume ⊤ s →
        ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ≠ 0) ∧
      (∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv ψ t =
          ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count) := by
  have := (⊤ : Opens (ℝ ∙ e)ᗮ).isOpen.locallyCompactSpace
  have hsloc : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top (by simpa using hsm) hper.ne
  have hM_fin : μHE[finrank ℝ E - 1] (reducedBoundary volume ⊤ s) < ⊤ := by
    rwa [← hsloc.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  have hae_fin : ∀ᵐ x' : (ℝ ∙ e)ᗮ,
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}.Finite := by
    have hco := lintegral_abs_inner_outerNormal_reducedBoundary_eq_count he s
    have hle : ∫⁻ x' : (ℝ ∙ e)ᗮ,
        Measure.count {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} < ⊤ := by
      rw [← hco]
      refine (lintegral_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞)) ?_).trans_lt ?_
      · filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with x hx
        show ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ≤ (1 : ℝ≥0∞)
        rw [ENNReal.ofReal_le_one]
        simpa [he, norm_outerNormal hx] using abs_real_inner_le_norm e (outerNormal volume ⊤ s x)
      · rwa [setLIntegral_const, one_mul]
    have haem : AEMeasurable (fun x' : (ℝ ∙ e)ᗮ ↦
        Measure.count {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}) volume := by
      simpa using aemeasurable_lintegral_count_reducedBoundary_lineSection he s (g := 1)
        measurable_one
    filter_upwards [ae_lt_top' haem hle.ne] with x' hx'
    have hmeas : MeasurableSet {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} :=
      measurableSet_reducedBoundary_measurability.preimage
        (continuous_const.add (continuous_id.smul continuous_const)).measurable
    rw [Measure.count_apply hmeas] at hx'
    exact Set.encard_lt_top_iff.mp (by simpa using hx')
  have hae_nonvert : ∀ᵐ x' : (ℝ ∙ e)ᗮ,
      ∀ t : ℝ, (x' : E) + t • e ∈ reducedBoundary volume ⊤ s →
        ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ≠ 0 := by
    have hnull : ∀ᵐ x' : (ℝ ∙ e)ᗮ,
        x' ∉ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' verticalReducedBoundary s e :=
      ae_iff.mpr (by
        simp only [not_not, Set.ofPred_mem_eq]
        exact volume_image_orthogonalProjection_verticalReducedBoundary he s)
    filter_upwards [hnull] with x' hx' t ht h0
    refine hx' ⟨(x' : E) + t • e, ⟨ht, h0⟩, ?_⟩
    simp
  have hsingle (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      ∀ᵐ x' : (ℝ ∙ e)ᗮ,
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv ψ t =
          ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count := by
    let F₁ : (ℝ ∙ e)ᗮ → ℝ := fun x' ↦ ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv ψ t
    let F₂ : (ℝ ∙ e)ᗮ → ℝ := fun x' ↦
      ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count
    have hF₁_loc : LocallyIntegrable F₁ volume := by
      refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
      have hint_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
          K.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p) * deriv ψ p.2))
          (volume.prod volume) := by
        have haesm : AEStronglyMeasurable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
            K.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p) * deriv ψ p.2))
            (volume.prod volume) := by
          have hs_prod : NullMeasurableSet
              ((orthogonalLineEquiv e he) ⁻¹' s) (volume.prod volume) :=
            hsm.preimage (measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving
          have h1 : AEStronglyMeasurable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ K.indicator (fun _ ↦ (1 : ℝ)) p.1)
              (volume.prod volume) :=
            (measurable_const.indicator hK.isClosed.measurableSet).comp measurable_fst
              |>.aestronglyMeasurable
          have h2 : AEStronglyMeasurable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
              s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p)) (volume.prod volume) := by
            have heq : (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
                s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p)) =
                ((orthogonalLineEquiv e he) ⁻¹' s).indicator (1 : (ℝ ∙ e)ᗮ × ℝ → ℝ) := by
              funext p; by_cases hp : orthogonalLineEquiv e he p ∈ s <;> simp [hp]
            rw [heq]; exact aestronglyMeasurable_const.indicator₀ hs_prod
          have h3 : AEStronglyMeasurable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ deriv ψ p.2)
              (volume.prod volume) :=
            ((ψ.contDiff.continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable
          exact h1.mul (h2.mul h3)
        have hdom : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
            K.indicator (fun _ ↦ (1 : ℝ)) p.1 * |deriv ψ p.2|) (volume.prod volume) :=
          ((integrable_indicator_iff hK.isClosed.measurableSet).mpr
            (integrableOn_const hK.measure_lt_top.ne)).mul_prod
            ((ψ.contDiff.continuous_deriv (by simp)).integrable_of_hasCompactSupport
              ψ.hasCompactSupport.deriv).norm
        refine hdom.mono' haesm (Eventually.of_forall fun p ↦ ?_)
        rw [norm_mul, norm_mul]
        by_cases hpK : p.1 ∈ K
        · by_cases hps : orthogonalLineEquiv e he p ∈ s <;> simp [hpK, hps]
        · simp [hpK]
      have hF₁_intK : Integrable (K.indicator F₁) volume := by
        refine (hint_prod.integral_prod_left).congr ?_
        filter_upwards [ae_nullMeasurableSet_lineSection e he hsm] with x' hx'm
        by_cases hx'K : x' ∈ K
        · simp only [indicator_of_mem hx'K, one_mul, F₁, orthogonalLineEquiv_apply]
          rw [← integral_indicator₀ hx'm]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          by_cases ht : (x' : E) + t • e ∈ s <;> simp [ht]
        · simp [hx'K]
      exact (integrable_indicator_iff hK.isClosed.measurableSet).mp hF₁_intK
    have hF₂_int : Integrable F₂ volume := by
      let g : E → ℝ := fun y ↦ ψ ⟪e, y⟫ * Real.sign ⟪e, outerNormalBorel volume ⊤ s y⟫
      have hg_meas : Measurable g :=
        (ψ.continuous.measurable.comp (innerSL ℝ e).continuous.measurable).mul
          (measurable_real_sign.comp (continuous_inner.measurable.comp
            (measurable_const.prodMk measurable_outerNormalBorel)))
      obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
      have hint : IntegrableOn (fun y ↦ g y * |⟪e, outerNormal volume ⊤ s y⟫|)
          (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1] := by
        have haesm : AEStronglyMeasurable (fun y ↦ g y * |⟪e, outerNormal volume ⊤ s y⟫|)
            (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)) := by
          have hm : Measurable fun y ↦ g y * |⟪e, outerNormalBorel volume ⊤ s y⟫| :=
            hg_meas.mul (continuous_abs.measurable.comp (continuous_inner.measurable.comp
              (measurable_const.prodMk measurable_outerNormalBorel)))
          refine hm.aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
          simp [outerNormalBorel_of_mem hy]
        refine (integrableOn_const (C := max Mψ 0) hM_fin.ne).mono' haesm ?_
        filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_abs]
        have h1 : |g y| ≤ max Mψ 0 := by
          dsimp only [g]
          rw [abs_mul]
          have hsign : |Real.sign ⟪e, outerNormalBorel volume ⊤ s y⟫| ≤ 1 := by
            rcases Real.sign_apply_eq ⟪e, outerNormalBorel volume ⊤ s y⟫ with h | h | h <;>
              simp [h]
          calc |ψ ⟪e, y⟫| * |Real.sign _| ≤ max Mψ 0 * 1 :=
                mul_le_mul ((hMψ _).trans (le_max_left _ _)) hsign (abs_nonneg _) (le_max_right _ _)
            _ = max Mψ 0 := mul_one _
        have h2 : |⟪e, outerNormal volume ⊤ s y⟫| ≤ 1 := by
          simpa [he, norm_outerNormal hy] using abs_real_inner_le_norm e (outerNormal volume ⊤ s y)
        calc |g y| * |⟪e, outerNormal volume ⊤ s y⟫| ≤ max Mψ 0 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          _ = max Mψ 0 := mul_one _
      refine (integral_mul_abs_inner_outerNormal_reducedBoundary he s hg_meas hint).2.1.congr
        (Eventually.of_forall fun x' ↦ ?_)
      refine setIntegral_congr_fun
        (measurableSet_reducedBoundary_measurability.preimage
          (continuous_const.add (continuous_id.smul continuous_const)).measurable) fun t ht ↦ ?_
      have hinner : ⟪e, (x' : E) + t • e⟫ = t := by
        rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp x'.property,
          zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      dsimp only [g]
      rw [hinner, outerNormalBorel_of_mem ht]
    have hsub_loc : LocallyIntegrable (fun x' : (ℝ ∙ e)ᗮ ↦ F₁ x' - F₂ x') volume :=
      hF₁_loc.sub hF₂_int.locallyIntegrable
    have hdiff_loc : LocallyIntegrable (fun x' : (⊤ : Opens (ℝ ∙ e)ᗮ) ↦ F₁ x'.val - F₂ x'.val)
        (volume.comap Subtype.val) := by
      have hcomap : (volume : Measure (ℝ ∙ e)ᗮ).comap
          ((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ) =
          Measure.map (Homeomorph.Set.univ (ℝ ∙ e)ᗮ).symm volume := by
        ext A hA
        have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ) :=
          MeasurableEmbedding.subtypeVal MeasurableSet.univ
        rw [hemb.comap_apply,
          Measure.map_apply (Homeomorph.Set.univ _).symm.continuous.measurable hA]
        congr 1; ext x; simp [Homeomorph.Set.univ]
      rw [hcomap]
      refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
      have hK' : IsCompact (((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ) '' K) :=
        hK.image continuous_subtypeVal
      have hintK := hsub_loc.integrableOn_isCompact hK'
      have hemb_symm : MeasurableEmbedding (Homeomorph.Set.univ (ℝ ∙ e)ᗮ).symm :=
        (Homeomorph.Set.univ (ℝ ∙ e)ᗮ).symm.measurableEmbedding
      rw [IntegrableOn, hemb_symm.restrict_map, hemb_symm.integrable_map_iff]
      have hpre : (Homeomorph.Set.univ (ℝ ∙ e)ᗮ).symm ⁻¹' K = Subtype.val '' K := by
        ext x; simp [Homeomorph.Set.univ]
      rw [hpre]
      exact hintK.integrable
    have hzero_pair (η : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), ℝ)) :
        ∫ x' : (⊤ : Opens (ℝ ∙ e)ᗮ), η x' * (F₁ x'.val - F₂ x'.val)
          ∂(volume.comap Subtype.val) = 0 := by
      have h1 : (∫ x' : (⊤ : Opens (ℝ ∙ e)ᗮ), η x' * (F₁ x'.val - F₂ x'.val)
          ∂(volume.comap Subtype.val)) = ∫ x' : (ℝ ∙ e)ᗮ, η x' * (F₁ x' - F₂ x') := by
        have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ) :=
          MeasurableEmbedding.subtypeVal MeasurableSet.univ
        have hmap : Measure.map ((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ)
            (volume.comap Subtype.val) = volume := by
          ext A hA
          rw [Measure.map_apply hemb.measurable hA, hemb.comap_apply]
          congr 1; ext x; simp
        have haesm_map : AEStronglyMeasurable (fun x' : (ℝ ∙ e)ᗮ ↦ η x' * (F₁ x' - F₂ x'))
            (Measure.map ((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ) (volume.comap Subtype.val)) := by
          rw [hmap]
          exact η.continuous.aestronglyMeasurable.mul hsub_loc.aestronglyMeasurable
        conv_rhs => rw [← hmap]
        rw [integral_map hemb.measurable.aemeasurable haesm_map]
      rw [h1]
      have hint1 : Integrable (fun x' : (ℝ ∙ e)ᗮ ↦ η x' * F₁ x') volume := by
        have hsupp : Function.support (fun x' ↦ η x' * F₁ x') ⊆ tsupport η :=
          fun x' hx' ↦ subset_tsupport _ (left_ne_zero_of_mul hx')
        obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
        exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
          ((hF₁_loc.integrableOn_isCompact η.hasCompactSupport.isCompact).bdd_mul
            η.continuous.aestronglyMeasurable (Eventually.of_forall fun x' ↦ hC x'))
      have hint2 : Integrable (fun x' : (ℝ ∙ e)ᗮ ↦ η x' * F₂ x') volume := by
        obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
        exact hF₂_int.bdd_mul η.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x' ↦ hC x')
      simp_rw [mul_sub]
      rw [integral_sub hint1 hint2, sub_eq_zero]
      exact tensor_gaussGreen_lineSection he hsm hper η ψ
    have hge := ae_nonneg_of_forall_integral_mul_nonneg hdiff_loc
      fun η _ ↦ (hzero_pair η).ge
    have hle := ae_nonneg_of_forall_integral_mul_nonneg hdiff_loc.neg fun η _ ↦ by
      have h0 := hzero_pair η
      have hneg : (∫ x' : (⊤ : Opens (ℝ ∙ e)ᗮ), η x' * -(F₁ x'.val - F₂ x'.val)
          ∂(volume.comap Subtype.val)) =
          -(∫ x' : (⊤ : Opens (ℝ ∙ e)ᗮ), η x' * (F₁ x'.val - F₂ x'.val)
            ∂(volume.comap Subtype.val)) := by
        simp_rw [mul_neg, integral_neg]
      change 0 ≤ ∫ x' : (⊤ : Opens (ℝ ∙ e)ᗮ), η x' * -(F₁ x'.val - F₂ x'.val)
          ∂(volume.comap Subtype.val)
      rw [hneg, h0, neg_zero]
    have hboth :
        ∀ᵐ x' : (⊤ : Opens (ℝ ∙ e)ᗮ) ∂(volume.comap Subtype.val), F₁ x'.val = F₂ x'.val := by
      filter_upwards [hge, hle] with x' h1 h2
      have h1' : 0 ≤ F₁ x'.val - F₂ x'.val := h1
      have h2' : 0 ≤ -(F₁ x'.val - F₂ x'.val) := h2
      linarith
    rw [ae_iff] at hboth ⊢
    have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ) :=
      MeasurableEmbedding.subtypeVal MeasurableSet.univ
    have himg : ((↑) : (⊤ : Opens (ℝ ∙ e)ᗮ) → (ℝ ∙ e)ᗮ) ''
        {x' : (⊤ : Opens (ℝ ∙ e)ᗮ) | ¬ F₁ x'.val = F₂ x'.val} =
        {x' : (ℝ ∙ e)ᗮ | ¬ F₁ x' = F₂ x'} := by
      ext x; simp
    rw [← himg, ← hemb.comap_apply]
    exact hboth
  obtain ⟨ι, hcnt, ψs, hdense⟩ := exists_countable_c1_dense_testFunction_real
  filter_upwards [ae_nullMeasurableSet_lineSection e he hsm, hae_fin, hae_nonvert,
    ae_all_iff.mpr fun i : ι ↦ hsingle (ψs i)] with x' hx'm hx'fin hx'nv hψs_eq
  refine ⟨hx'm, hx'fin, hx'nv, fun φ ↦ ?_⟩
  obtain ⟨R, hR, hφR, happrox⟩ := hdense φ
  let Sx : Finset ℝ := hx'fin.toFinset
  have hSx_eq : {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} = (Sx : Set ℝ) := by
    ext t; simp [Sx]
  have hcount_eq (f : ℝ → ℝ) :
      ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}, f t ∂Measure.count =
        ∑ t ∈ Sx, f t := by
    rw [hSx_eq, setIntegral_count_finset]
  have hlim_zero (ε : ℝ) (hε : 0 < ε) :
      |(∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv φ t) -
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          φ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count| ≤
        (2 * R + (Sx.card : ℝ)) * ε := by
    obtain ⟨i, hi_supp, hi_val, hi_deriv⟩ := happrox ε hε
    have heq := hψs_eq i
    have h1 : |(∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv φ t) -
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv (ψs i) t| ≤ 2 * R * ε := by
      have hintφ : IntegrableOn (fun t : ℝ ↦ deriv φ t) {t : ℝ | (x' : E) + t • e ∈ s} volume :=
        ((φ.contDiff.continuous_deriv (by simp)).integrable_of_hasCompactSupport
          φ.hasCompactSupport.deriv).integrableOn
      have hintψ : IntegrableOn (fun t : ℝ ↦ deriv (ψs i) t)
          {t : ℝ | (x' : E) + t • e ∈ s} volume :=
        (((ψs i).contDiff.continuous_deriv (by simp)).integrable_of_hasCompactSupport
          (ψs i).hasCompactSupport.deriv).integrableOn
      rw [← integral_sub hintφ hintψ, ← integral_indicator₀ hx'm]
      have hsupp_off : ∀ t : ℝ, t ∉ Icc (-R) R →
          {t : ℝ | (x' : E) + t • e ∈ s}.indicator (fun t ↦ deriv φ t - deriv (ψs i) t) t = 0 := by
        intro t ht
        have hφ0 : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ ht (hφR hm)
        have hψ0 : (ψs i : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ ht (hi_supp hm)
        have hd0 : deriv φ t - deriv (ψs i) t = 0 := by
          rw [hφ0.deriv_eq, hψ0.deriv_eq]; simp
        by_cases hm : (x' : E) + t • e ∈ s <;> simp [hm, hd0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_off, ← Real.norm_eq_abs]
      calc ‖∫ t in Icc (-R) R,
            {t : ℝ | (x' : E) + t • e ∈ s}.indicator (fun t ↦ deriv φ t - deriv (ψs i) t) t‖
          ≤ ∫ t in Icc (-R) R,
              ‖{t : ℝ | (x' : E) + t • e ∈ s}.indicator (fun t ↦ deriv φ t - deriv (ψs i) t) t‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _t in Icc (-R) R, ε := by
            refine setIntegral_mono_on ?_ (integrableOn_const isCompact_Icc.measure_lt_top.ne)
              measurableSet_Icc fun t _ ↦ ?_
            · exact ((integrable_indicator_iff₀ hx'm).mpr (hintφ.sub hintψ)).norm.integrableOn
            · by_cases hm : (x' : E) + t • e ∈ s
              · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | (x' : E) + t • e ∈ s} from hm),
                  Real.norm_eq_abs, abs_sub_comm]
                exact hi_deriv t
              · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | (x' : E) + t • e ∈ s} from hm),
                  norm_zero]
                exact hε.le
        _ = 2 * R * ε := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
    have h2 : |(∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          ψs i t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count) -
        ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          φ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count| ≤
        (Sx.card : ℝ) * ε := by
      rw [hcount_eq, hcount_eq, ← Finset.sum_sub_distrib]
      calc |∑ t ∈ Sx,
              (ψs i t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ -
                φ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫)|
          ≤ ∑ t ∈ Sx,
              |ψs i t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ -
                φ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Sx, ε := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [← sub_mul, abs_mul]
            have hsign : |Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫| ≤ 1 := by
              rcases Real.sign_apply_eq ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ with
                h | h | h <;> simp [h]
            calc |ψs i t - φ t| * |Real.sign _| ≤ ε * 1 :=
                  mul_le_mul (hi_val t) hsign (abs_nonneg _) hε.le
              _ = ε := mul_one _
        _ = (Sx.card : ℝ) * ε := by simp
    calc |(∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv φ t) -
          ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            φ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count|
        = |((∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv φ t) -
              ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv (ψs i) t) +
            ((∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
                ψs i t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count) -
              ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
                φ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫
                  ∂Measure.count)| := by
          rw [heq]; ring_nf
      _ ≤ 2 * R * ε + (Sx.card : ℝ) * ε := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (2 * R + (Sx.card : ℝ)) * ε := by ring
  have hle0 : |(∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv φ t) -
      ∫ t in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        φ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ ∂Measure.count| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    have hCpos : 0 < 2 * R + (Sx.card : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) Sx.card]
    refine (hlim_zero (δ / (2 * R + (Sx.card : ℝ) + 1)) (div_pos hδ hCpos)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hCpos]
    nlinarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

private lemma ae_preciseRepresentative_eq_lineSection {e : E} (he : ‖e‖ = 1) {s : Set E}
    (hsm : NullMeasurableSet s volume) (hper : perimeter volume ⊤ s < ⊤) :
    ∀ᵐ x' : (ℝ ∙ e)ᗮ, ∀ y : ℝ, (x' : E) + y • e ∉ reducedBoundary volume ⊤ s →
      TauCeti.MeasureTheory.preciseRepresentative volume (s.indicator (1 : E → ℝ))
          ((x' : E) + y • e) =
        TauCeti.MeasureTheory.preciseRepresentative volume
          ({t : ℝ | (x' : E) + t • e ∈ s}.indicator (1 : ℝ → ℝ)) y := by
  have hsloc : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top (by simpa using hsm) hper.ne
  have hM_fin : μHE[finrank ℝ E - 1] (reducedBoundary volume ⊤ s) < ⊤ := by
    rwa [← hsloc.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  let Q := {q : ℚ × ℚ // q.1 < q.2}
  let L : Q → (ℝ ∙ e)ᗮ → ℝ := fun q w ↦
    ((q.val.2 : ℝ) - (q.val.1 : ℝ))⁻¹ *
      ∫ t in Ioo (q.val.1 : ℝ) (q.val.2 : ℝ), s.indicator (1 : E → ℝ) ((w : E) + t • e)
  let p : Q → (ℝ ∙ e)ᗮ → ℝ := fun q w ↦
    (Measure.count {t : ℝ | t ∈ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ) ∧
      (w : E) + t • e ∈ reducedBoundary volume ⊤ s}).toReal
  have hL_loc (q : Q) : LocallyIntegrable (L q) volume := by
    have hq_pos : (0 : ℝ) < (q.val.2 : ℝ) - (q.val.1 : ℝ) :=
      sub_pos.mpr (Rat.cast_lt.mpr q.property)
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hint_prod : Integrable (fun z : (ℝ ∙ e)ᗮ × ℝ ↦
        (K ×ˢ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)).indicator (fun z ↦
          ((q.val.2 : ℝ) - (q.val.1 : ℝ))⁻¹ *
            s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he z)) z)
        (volume.prod volume) := by
      have hs_prod : NullMeasurableSet ((orthogonalLineEquiv e he) ⁻¹' s) (volume.prod volume) :=
        hsm.preimage (measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving
      have haesm : AEStronglyMeasurable (fun z : (ℝ ∙ e)ᗮ × ℝ ↦
          ((q.val.2 : ℝ) - (q.val.1 : ℝ))⁻¹ *
            s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he z))
          (volume.prod volume) := by
        have h1 : (fun z : (ℝ ∙ e)ᗮ × ℝ ↦
            ((q.val.2 : ℝ) - (q.val.1 : ℝ))⁻¹ *
              s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he z)) =
            fun z ↦ ((q.val.2 : ℝ) - (q.val.1 : ℝ))⁻¹ *
              ((orthogonalLineEquiv e he) ⁻¹' s).indicator (1 : (ℝ ∙ e)ᗮ × ℝ → ℝ) z := by
          funext z; by_cases hz : orthogonalLineEquiv e he z ∈ s <;> simp [hz]
        rw [h1]
        exact aestronglyMeasurable_const.mul (aestronglyMeasurable_const.indicator₀ hs_prod)
      have hmeas_box : MeasurableSet (K ×ˢ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)) :=
        hK.isClosed.measurableSet.prod measurableSet_Ioo
      have hfin_box : (volume.prod volume) (K ×ˢ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)) ≠ ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top hK.measure_lt_top.ne measure_Ioo_lt_top.ne
      refine (integrable_indicator_iff hmeas_box).mpr ?_
      exact Measure.integrableOn_of_bounded hfin_box haesm
        (M := ((q.val.2 : ℝ) - (q.val.1 : ℝ))⁻¹) (Eventually.of_forall fun z ↦ by
          rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
          by_cases hz : orthogonalLineEquiv e he z ∈ s <;> simp [hz, inv_nonneg.mpr hq_pos.le])
    have hintK : Integrable (K.indicator (L q)) volume := by
      refine (hint_prod.integral_prod_left).congr (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ K
      · simp only [indicator_of_mem hw, L]
        rw [← integral_indicator measurableSet_Ioo, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ) <;>
          simp [hw, ht, orthogonalLineEquiv_apply]
      · simp only [indicator_of_notMem hw]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
        simp [hw]
    exact (integrable_indicator_iff hK.isClosed.measurableSet).mp hintK
  have hp_int (q : Q) : Integrable (p q) volume := by
    let gq : E → ℝ≥0∞ := {x : E | ⟪e, x⟫ ∈ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)}.indicator 1
    have hgqm : Measurable gq :=
      measurable_one.indicator (measurableSet_Ioo.preimage (innerSL ℝ e).continuous.measurable)
    have haem := aemeasurable_lintegral_count_reducedBoundary_lineSection he s hgqm
    have hco := lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count he s hgqm
    have hlt : (∫⁻ w : (ℝ ∙ e)ᗮ, ∫⁻ t in {t : ℝ | (w : E) + t • e ∈ reducedBoundary volume ⊤ s},
        gq ((w : E) + t • e) ∂Measure.count) < ⊤ := by
      rw [← hco]
      refine (lintegral_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞)) ?_).trans_lt ?_
      · filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with x hx
        have h1 : gq x ≤ 1 := by
          dsimp only [gq]
          by_cases h : x ∈ {x : E | ⟪e, x⟫ ∈ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)}
          · rw [Set.indicator_of_mem h]; rfl
          · rw [Set.indicator_of_notMem h]; exact zero_le_one
        have h2 : ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ≤ 1 := by
          rw [ENNReal.ofReal_le_one]
          simpa [he, norm_outerNormal hx] using abs_real_inner_le_norm e (outerNormal volume ⊤ s x)
        exact (mul_le_mul' h1 h2).trans_eq (mul_one 1)
      · rwa [setLIntegral_const, one_mul]
    have hfun_eq : p q = fun w : (ℝ ∙ e)ᗮ ↦
        (∫⁻ t in {t : ℝ | (w : E) + t • e ∈ reducedBoundary volume ⊤ s},
          gq ((w : E) + t • e) ∂Measure.count).toReal := by
      funext w
      dsimp only [p]
      congr 1
      have hinner (t : ℝ) : ⟪e, (w : E) + t • e⟫ = t := by
        rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property,
          zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      have hgq_eq : (fun t : ℝ ↦ gq ((w : E) + t • e)) =
          (Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) := by
        funext t
        dsimp only [gq]
        have hmem : (w : E) + t • e ∈ {x : E | ⟪e, x⟫ ∈ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)} ↔
            t ∈ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ) := by
          simp only [mem_ofPred_eq, hinner t]
        by_cases ht : t ∈ Ioo (q.val.1 : ℝ) (q.val.2 : ℝ)
        · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]; rfl
        · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
      rw [hgq_eq, lintegral_indicator_one measurableSet_Ioo,
        Measure.restrict_apply measurableSet_Ioo]
      rfl
    rw [hfun_eq]
    exact integrable_toReal_of_lintegral_ne_top haem hlt.ne
  have hae_good := ae_lineSection_atomic_deriv he hsm hper
  have hae_lebL : ∀ᵐ x' : (ℝ ∙ e)ᗮ, ∀ q : Q,
      Tendsto (fun r ↦ ⨍ w in closedBall x' r, ‖L q w - L q x'‖) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.mpr fun q ↦
      IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume (hL_loc q)
  have hae_lebp : ∀ᵐ x' : (ℝ ∙ e)ᗮ, ∀ q : Q,
      Tendsto (fun r ↦ ⨍ w in closedBall x' r, ‖p q w - p q x'‖) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.mpr fun q ↦
      IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
        (hp_int q).locallyIntegrable
  filter_upwards [hae_good, hae_lebL, hae_lebp] with x' ⟨hx'm, hx'fin, hx'nv, hx'dist⟩ hlebL hlebp
  intro y hy_not
  let S := hx'fin.toFinset
  have hS_eq : {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} = (S : Set ℝ) := by
    ext t; simp [S]
  have hσ (t : ℝ) (ht : t ∈ S) :
      Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ = 1 ∨
      Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ = -1 := by
    have hmem : (x' : E) + t • e ∈ reducedBoundary volume ⊤ s := hx'fin.mem_toFinset.mp ht
    rcases Real.sign_apply_eq_of_ne_zero _ (hx'nv t hmem) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hdist_fin (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv ψ t =
        ∑ t ∈ S, ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ := by
    rw [hx'dist ψ, hS_eq, setIntegral_count_finset]
  have hstruct := reducedBoundary_and_outerNormal_of_atomic_deriv hx'm hσ hdist_fin
  have hy_notS : y ∉ S := fun h ↦ hy_not (hx'fin.mem_toFinset.mp h)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ Disjoint (Ioo (y - δ) (y + δ)) (S : Set ℝ) := by
    by_cases hS : S.Nonempty
    · let d := S.inf' hS (fun z ↦ |z - y|)
      have hd : 0 < d := (Finset.lt_inf'_iff hS).mpr fun z hz ↦
        abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hy_notS (heq ▸ hz))
      refine ⟨d / 2, half_pos hd, Set.disjoint_left.mpr fun z hzI hzS ↦ ?_⟩
      have hle : d ≤ |z - y| := Finset.inf'_le _ hzS
      have hlt : |z - y| < d / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hzI.2], by linarith [hzI.1]⟩
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact ⟨1, one_pos, by simp [hS]⟩
  obtain ⟨δ, hδ, hdisj_δ⟩ := hδ_ex
  obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self y hδ)
  obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (lt_add_of_pos_right y hδ)
  have hq12 : q₁ < q₂ := Rat.cast_lt.mp (hq₁r.trans hq₂l)
  let q : Q := ⟨(q₁, q₂), hq12⟩
  have hdisj_q : Disjoint (Ioo (q₁ : ℝ) q₂) (S : Set ℝ) :=
    hdisj_δ.mono_left (Ioo_subset_Ioo hq₁l.le hq₂r.le)
  obtain ⟨c, hc01, hc_ae⟩ := hstruct.2.2.2.1 (q₁ : ℝ) (q₂ : ℝ) hdisj_q
  have hslice_eq : TauCeti.MeasureTheory.preciseRepresentative volume
      ({t : ℝ | (x' : E) + t • e ∈ s}.indicator (1 : ℝ → ℝ)) y = c := by
    have hEq := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_Ioo
      (locallyIntegrableOn_indicator_one hx'm ⟨Ioo (q₁ : ℝ) q₂, isOpen_Ioo⟩)
      hc_ae continuousOn_const
    exact hEq ⟨hq₁r, hq₂l⟩
  have hLq_x' : L q x' = c := by
    have hq_pos : (0 : ℝ) < (q₂ : ℝ) - (q₁ : ℝ) := sub_pos.mpr (hq₁r.trans hq₂l)
    dsimp only [L, q]
    have hcongr : (∫ t in Ioo (q₁ : ℝ) (q₂ : ℝ), s.indicator (1 : E → ℝ) ((x' : E) + t • e)) =
        ∫ _t in Ioo (q₁ : ℝ) (q₂ : ℝ), c := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hc_ae] with t ht htI
      have h1 : s.indicator (1 : E → ℝ) ((x' : E) + t • e) =
          {u : ℝ | (x' : E) + u • e ∈ s}.indicator (1 : ℝ → ℝ) t := by
        by_cases hm : (x' : E) + t • e ∈ s <;> simp [hm]
      rw [h1, ht htI]
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (hq₁r.trans hq₂l).le,
      ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  have hpq_x' : p q x' = 0 := by
    have hemp : {t : ℝ | t ∈ Ioo (q₁ : ℝ) (q₂ : ℝ) ∧
        (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} = ∅ := by
      refine eq_empty_of_forall_notMem fun t ⟨htI, htR⟩ ↦
        Set.disjoint_left.mp hdisj_q htI (hx'fin.mem_toFinset.mpr htR)
    dsimp only [p, q]
    rw [hemp]
    simp
  rw [hslice_eq]
  refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto ?_
  have hC : 0 < volume.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0 : E) one_pos).ne'
      measure_closedBall_lt_top.ne
  let C : ℝ := 2 * volume.real (closedBall (0 : (ℝ ∙ e)ᗮ) 1) / volume.real (closedBall (0 : E) 1)
  have hr_lim : Tendsto (fun r ↦ C * ((⨍ w in closedBall x' r, ‖L q w - L q x'‖) +
      (⨍ w in closedBall x' r, ‖p q w - p q x'‖))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((hlebL q).add (hlebp q))
  have hdim_orth : finrank ℝ (ℝ ∙ e)ᗮ + 1 = finrank ℝ E := by
    have he0 : e ≠ 0 := by intro h0; simp [h0] at he
    have hspan : finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he0
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    omega
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hr₀ : 0 < min (y - q₁) (q₂ - y) := lt_min (sub_pos.mpr hq₁r) (sub_pos.mpr hq₂l)
  filter_upwards [Ioo_mem_nhdsGT hr₀, hr_lim.eventually (Iio_mem_nhds hε)] with r ⟨hr0, hr_lt⟩ hC_lt
  have hIcc_sub : Icc (y - r) (y + r) ⊆ Ioo (q₁ : ℝ) q₂ := fun t ⟨h1, h2⟩ ↦
    ⟨by linarith [hr_lt.trans_le (min_le_left _ _)],
      by linarith [hr_lt.trans_le (min_le_right _ _)]⟩
  have hB_sub : closedBall ((x' : E) + y • e) r ⊆
      orthogonalLineEquiv e he '' (closedBall x' r ×ˢ Icc (y - r) (y + r)) := by
    intro z hz
    refine ⟨(orthogonalLineEquiv e he).symm z, ?_, (orthogonalLineEquiv e he).apply_symm_apply z⟩
    have hdist : ‖z - ((x' : E) + y • e)‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hpyth : ‖(((orthogonalLineEquiv e he).symm z).1 - x' : (ℝ ∙ e)ᗮ)‖ ^ 2 +
        (((orthogonalLineEquiv e he).symm z).2 - y) ^ 2 = ‖z - ((x' : E) + y • e)‖ ^ 2 := by
      have hdecomp : z - ((x' : E) + y • e) =
          ((((orthogonalLineEquiv e he).symm z).1 - x' : (ℝ ∙ e)ᗮ) : E) +
            (((orthogonalLineEquiv e he).symm z).2 - y) • e := by
        have hz_eq := (orthogonalLineEquiv e he).apply_symm_apply z
        rw [orthogonalLineEquiv_apply] at hz_eq
        conv_lhs => rw [← hz_eq]
        simp only [Submodule.coe_sub]
        module
      rw [hdecomp, norm_add_sq_real, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp
          (((orthogonalLineEquiv e he).symm z).1 - x').property,
        mul_zero, mul_zero, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      rfl
    have hdist_sq : ‖z - ((x' : E) + y • e)‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hnorm_le : ‖(((orthogonalLineEquiv e he).symm z).1 - x' : (ℝ ∙ e)ᗮ)‖ ≤ r := by
      have hsq : ‖(((orthogonalLineEquiv e he).symm z).1 - x' : (ℝ ∙ e)ᗮ)‖ ^ 2 ≤ r ^ 2 := by
        nlinarith [sq_nonneg (((orthogonalLineEquiv e he).symm z).2 - y)]
      nlinarith [norm_nonneg (((orthogonalLineEquiv e he).symm z).1 - x' : (ℝ ∙ e)ᗮ)]
    have ht_le : |((orthogonalLineEquiv e he).symm z).2 - y| ≤ r := by
      have hsq : (((orthogonalLineEquiv e he).symm z).2 - y) ^ 2 ≤ r ^ 2 := by
        nlinarith [sq_nonneg ‖(((orthogonalLineEquiv e he).symm z).1 - x' : (ℝ ∙ e)ᗮ)‖]
      exact abs_le_of_sq_le_sq hsq hr0.le
    refine ⟨by rwa [mem_closedBall, dist_eq_norm], ?_⟩
    rw [← Real.closedBall_eq_Icc, mem_closedBall, Real.dist_eq]
    exact ht_le
  have hB_pos : 0 < volume.real (closedBall ((x' : E) + y • e) r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hr0).ne' measure_closedBall_lt_top.ne
  have hB_fin : volume (closedBall ((x' : E) + y • e) r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have havg_dist : dist (⨍ z in closedBall ((x' : E) + y • e) r, s.indicator (1 : E → ℝ) z) c ≤
      (volume.real (closedBall ((x' : E) + y • e) r))⁻¹ *
        ∫ z in closedBall ((x' : E) + y • e) r, |s.indicator (1 : E → ℝ) z - c| := by
    have hsub_avg : (⨍ z in closedBall ((x' : E) + y • e) r, s.indicator (1 : E → ℝ) z) - c =
        (volume.real (closedBall ((x' : E) + y • e) r))⁻¹ *
          ∫ z in closedBall ((x' : E) + y • e) r, (s.indicator (1 : E → ℝ) z - c) := by
      have hint1 :
          IntegrableOn (s.indicator (1 : E → ℝ)) (closedBall ((x' : E) + y • e) r) volume :=
        (locallyIntegrableOn_univ.mp
          (locallyIntegrableOn_indicator_one hsm ⊤)).integrableOn_isCompact
          (isCompact_closedBall _ _)
      rw [integral_sub hint1 (integrableOn_const hB_fin), setIntegral_const, smul_eq_mul,
        mul_sub, setAverage_eq, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul]
    rw [Real.dist_eq, hsub_avg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB_pos.le)]
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict (closedBall ((x' : E) + y • e) r))
      (fun z : E ↦ s.indicator (1 : E → ℝ) z - c)
    simp only [Real.norm_eq_abs] at hnorm
    exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hB_pos.le)
  have hbox_int : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      (closedBall x' r ×ˢ Icc (y - r) (y + r)).indicator
        (fun p ↦ |s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p) - c|) p)
      (volume.prod volume) := by
    have hs_prod : NullMeasurableSet ((orthogonalLineEquiv e he) ⁻¹' s) (volume.prod volume) :=
      hsm.preimage (measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving
    have hmeas_box : MeasurableSet (closedBall x' r ×ˢ Icc (y - r) (y + r)) :=
      isClosed_closedBall.measurableSet.prod measurableSet_Icc
    have hfin_box : (volume.prod volume) (closedBall x' r ×ˢ Icc (y - r) (y + r)) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_Icc_lt_top.ne
    have haesm : AEStronglyMeasurable
        (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ |s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p) - c|)
        (volume.prod volume) := by
      have h1 : (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
          |s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p) - c|) =
          fun p ↦ |((orthogonalLineEquiv e he) ⁻¹' s).indicator (1 : (ℝ ∙ e)ᗮ × ℝ → ℝ) p - c| := by
        funext p; by_cases hp : orthogonalLineEquiv e he p ∈ s <;> simp [hp]
      rw [h1]
      have h2 := ((aestronglyMeasurable_const (b := (1 : ℝ)).indicator₀ hs_prod).sub
        (aestronglyMeasurable_const (b := c))).norm
      exact h2.congr (Eventually.of_forall fun p ↦ Real.norm_eq_abs _)
    refine (integrable_indicator_iff hmeas_box).mpr ?_
    exact Measure.integrableOn_of_bounded hfin_box haesm (M := 1)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        rcases hc01 with rfl | rfl <;>
          by_cases hp : orthogonalLineEquiv e he p ∈ s <;> simp [hp])
  have hmono_int : (∫ z in closedBall ((x' : E) + y • e) r, |s.indicator (1 : E → ℝ) z - c|) ≤
      ∫ w in closedBall x' r,
        ∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c| := by
    have hbox_meas : MeasurableSet
        (orthogonalLineEquiv e he '' (closedBall x' r ×ˢ Icc (y - r) (y + r))) :=
      (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (isClosed_closedBall.measurableSet.prod measurableSet_Icc)
    have hint_box_E : IntegrableOn (fun z : E ↦ |s.indicator (1 : E → ℝ) z - c|)
        (orthogonalLineEquiv e he '' (closedBall x' r ×ˢ Icc (y - r) (y + r))) volume := by
      rw [← integrable_indicator_iff hbox_meas]
      have hmp := measurePreserving_orthogonalLineEquiv e he
      rw [← hmp.integrable_comp_emb (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding]
      refine hbox_int.congr (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall x' r ×ˢ Icc (y - r) (y + r) <;>
        simp [hz, (orthogonalLineEquiv e he).injective.mem_set_image]
    have h1 : (∫ z in closedBall ((x' : E) + y • e) r, |s.indicator (1 : E → ℝ) z - c|) ≤
        ∫ z in orthogonalLineEquiv e he '' (closedBall x' r ×ˢ Icc (y - r) (y + r)),
          |s.indicator (1 : E → ℝ) z - c| :=
      setIntegral_mono_set hint_box_E (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hB_sub)
    refine h1.trans_eq ?_
    rw [← integral_indicator hbox_meas,
      ← (measurePreserving_orthogonalLineEquiv e he).integral_comp
        (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
        ((orthogonalLineEquiv e he '' (closedBall x' r ×ˢ Icc (y - r) (y + r))).indicator
          (fun z ↦ |s.indicator (1 : E → ℝ) z - c|))]
    have hcomp_eq : (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
        (orthogonalLineEquiv e he '' (closedBall x' r ×ˢ Icc (y - r) (y + r))).indicator
          (fun z ↦ |s.indicator (1 : E → ℝ) z - c|) (orthogonalLineEquiv e he p)) =
        (closedBall x' r ×ˢ Icc (y - r) (y + r)).indicator
          (fun p ↦ |s.indicator (1 : E → ℝ) (orthogonalLineEquiv e he p) - c|) := by
      funext p
      by_cases hp : p ∈ closedBall x' r ×ˢ Icc (y - r) (y + r) <;>
        simp [hp, (orthogonalLineEquiv e he).injective.mem_set_image]
    rw [hcomp_eq, integral_prod _ hbox_int, ← integral_indicator isClosed_closedBall.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall x' r
    · simp only [indicator_of_mem hw]
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Icc (y - r) (y + r) <;> simp [hw, ht, orthogonalLineEquiv_apply]
    · simp only [indicator_of_notMem hw]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ by simp [hw])
  have hfiber_bound : ∀ᵐ w : (ℝ ∙ e)ᗮ ∂volume.restrict (closedBall x' r),
      (∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|) ≤
        (2 * r) * (‖L q w - L q x'‖ + ‖p q w - p q x'‖) := by
    filter_upwards [ae_restrict_of_ae hae_good] with w ⟨hwm, hwfin, hwnv, hwdist⟩
    let Sw := hwfin.toFinset
    have hSw_eq : {t : ℝ | (w : E) + t • e ∈ reducedBoundary volume ⊤ s} = (Sw : Set ℝ) := by
      ext t; simp [Sw]
    by_cases hdisj_w : Disjoint (Ioo (q₁ : ℝ) q₂) (Sw : Set ℝ)
    · have hσw (t : ℝ) (ht : t ∈ Sw) :
          Real.sign ⟪e, outerNormal volume ⊤ s ((w : E) + t • e)⟫ = 1 ∨
          Real.sign ⟪e, outerNormal volume ⊤ s ((w : E) + t • e)⟫ = -1 := by
        have hmem : (w : E) + t • e ∈ reducedBoundary volume ⊤ s := hwfin.mem_toFinset.mp ht
        rcases Real.sign_apply_eq_of_ne_zero _ (hwnv t hmem) with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hdist_w (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
          ∫ t in {t : ℝ | (w : E) + t • e ∈ s}, deriv ψ t =
            ∑ t ∈ Sw, ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((w : E) + t • e)⟫ := by
        rw [hwdist ψ, hSw_eq, setIntegral_count_finset]
      obtain ⟨cw, _, hcw_ae⟩ :=
        (reducedBoundary_and_outerNormal_of_atomic_deriv hwm hσw hdist_w).2.2.2.1
          (q₁ : ℝ) (q₂ : ℝ) hdisj_w
      have hLq_w : L q w = cw := by
        have hq_pos : (0 : ℝ) < (q₂ : ℝ) - (q₁ : ℝ) := sub_pos.mpr (hq₁r.trans hq₂l)
        dsimp only [L, q]
        have hcongr : (∫ t in Ioo (q₁ : ℝ) (q₂ : ℝ), s.indicator (1 : E → ℝ) ((w : E) + t • e)) =
            ∫ _t in Ioo (q₁ : ℝ) (q₂ : ℝ), cw := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hcw_ae] with t ht htI
          have h1 : s.indicator (1 : E → ℝ) ((w : E) + t • e) =
              {u : ℝ | (w : E) + u • e ∈ s}.indicator (1 : ℝ → ℝ) t := by
            by_cases hm : (w : E) + t • e ∈ s <;> simp [hm]
          rw [h1, ht htI]
        rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (hq₁r.trans hq₂l).le,
          ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
      have hIcc_ae := ae_restrict_of_ae_restrict_of_subset hIcc_sub hcw_ae
      have hint_eq : (∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|) =
          (2 * r) * |cw - c| := by
        have hcongr :
            (∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|) =
            ∫ _t in Icc (y - r) (y + r), |cw - c| := by
          refine setIntegral_congr_ae measurableSet_Icc ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hIcc_ae] with t ht htI
          have h1 : s.indicator (1 : E → ℝ) ((w : E) + t • e) =
              {u : ℝ | (w : E) + u • e ∈ s}.indicator (1 : ℝ → ℝ) t := by
            by_cases hm : (w : E) + t • e ∈ s <;> simp [hm]
          rw [h1, ht htI]
        rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      rw [hint_eq, ← hLq_w, ← hLq_x', ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by linarith)
    · rw [Set.not_disjoint_iff] at hdisj_w
      obtain ⟨t₀, ht₀I, ht₀S⟩ := hdisj_w
      have ht₀_mem : t₀ ∈ {t : ℝ | t ∈ Ioo (q₁ : ℝ) (q₂ : ℝ) ∧
          (w : E) + t • e ∈ reducedBoundary volume ⊤ s} :=
        ⟨ht₀I, hwfin.mem_toFinset.mp ht₀S⟩
      have hsub_fin : {t : ℝ | t ∈ Ioo (q₁ : ℝ) (q₂ : ℝ) ∧
          (w : E) + t • e ∈ reducedBoundary volume ⊤ s}.Finite :=
        hwfin.subset fun t ht ↦ ht.2
      have hge1 : (1 : ℝ) ≤ p q w := by
        dsimp only [p, q]
        have hne_top : Measure.count {t : ℝ | t ∈ Ioo (q₁ : ℝ) (q₂ : ℝ) ∧
            (w : E) + t • e ∈ reducedBoundary volume ⊤ s} ≠ ⊤ := by
          rw [Measure.count_apply_finite _ hsub_fin]
          exact ENNReal.natCast_ne_top _
        have h1le : (1 : ℝ≥0∞) ≤ Measure.count {t : ℝ | t ∈ Ioo (q₁ : ℝ) (q₂ : ℝ) ∧
            (w : E) + t • e ∈ reducedBoundary volume ⊤ s} := by
          calc (1 : ℝ≥0∞) = Measure.count ({t₀} : Set ℝ) := by simp
            _ ≤ _ := measure_mono (singleton_subset_iff.mpr ht₀_mem)
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hne_top h1le
      have hint_le : (∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|) ≤
          2 * r := by
        have hint_lhs : IntegrableOn (fun t : ℝ ↦ |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|)
            (Icc (y - r) (y + r)) volume := by
          have h1 : (fun t : ℝ ↦ |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|) =
              fun t ↦ |{u : ℝ | (w : E) + u • e ∈ s}.indicator (1 : ℝ → ℝ) t - c| := by
            funext t; by_cases hm : (w : E) + t • e ∈ s <;> simp [hm]
          rw [h1]
          have h2 :=
            (((locallyIntegrableOn_univ.mp
              (locallyIntegrableOn_indicator_one hwm ⊤)).integrableOn_isCompact
              (k := Icc (y - r) (y + r)) isCompact_Icc).sub
              (integrableOn_const (C := c) measure_Icc_lt_top.ne)).norm
          exact h2.congr (Eventually.of_forall fun t ↦ Real.norm_eq_abs _)
        calc ∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|
            ≤ ∫ _t in Icc (y - r) (y + r), (1 : ℝ) := by
              refine setIntegral_mono_on hint_lhs (integrableOn_const measure_Icc_lt_top.ne)
                measurableSet_Icc fun t _ ↦ ?_
              rcases hc01 with rfl | rfl <;>
                by_cases hm : (w : E) + t • e ∈ s <;> simp [hm]
          _ = 2 * r := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
              ring
      calc (∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|)
          ≤ (2 * r) * 1 := by linarith
        _ ≤ (2 * r) * (‖L q w - L q x'‖ + ‖p q w - p q x'‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have hp_norm : 1 ≤ ‖p q w - p q x'‖ := by
              rw [hpq_x', sub_zero, Real.norm_of_nonneg (by linarith)]
              exact hge1
            linarith [norm_nonneg (L q w - L q x')]
  have houter_le : (∫ w in closedBall x' r,
        ∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|) ≤
      (2 * r) * ((∫ w in closedBall x' r, ‖L q w - L q x'‖) +
        (∫ w in closedBall x' r, ‖p q w - p q x'‖)) := by
    have hintL : IntegrableOn (fun w ↦ ‖L q w - L q x'‖) (closedBall x' r) volume :=
      ((hL_loc q).integrableOn_isCompact (isCompact_closedBall _ _) |>.sub
        (integrableOn_const measure_closedBall_lt_top.ne)).norm
    have hintp : IntegrableOn (fun w ↦ ‖p q w - p q x'‖) (closedBall x' r) volume :=
      ((hp_int q).integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
    have hint_lhs : IntegrableOn (fun w : (ℝ ∙ e)ᗮ ↦
        ∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|)
        (closedBall x' r) volume := by
      refine (integrable_indicator_iff isClosed_closedBall.measurableSet).mp ?_
      refine hbox_int.integral_prod_left.congr (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ closedBall x' r
      · simp only [indicator_of_mem hw]
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Icc (y - r) (y + r) <;> simp [hw, ht, orthogonalLineEquiv_apply]
      · simp only [indicator_of_notMem hw]
        exact integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ by simp [hw])
    calc (∫ w in closedBall x' r,
            ∫ t in Icc (y - r) (y + r), |s.indicator (1 : E → ℝ) ((w : E) + t • e) - c|)
        ≤ ∫ w in closedBall x' r, (2 * r) * (‖L q w - L q x'‖ + ‖p q w - p q x'‖) :=
          setIntegral_mono_ae_restrict hint_lhs ((hintL.add hintp).const_mul (2 * r)) hfiber_bound
      _ = (2 * r) * ((∫ w in closedBall x' r, ‖L q w - L q x'‖) +
            (∫ w in closedBall x' r, ‖p q w - p q x'‖)) := by
          rw [integral_const_mul, integral_add hintL hintp]
  have hvol_ratio : (volume.real (closedBall ((x' : E) + y • e) r))⁻¹ *
      ((2 * r) * volume.real (closedBall x' r)) = C := by
    have hE_ball : volume.real (closedBall ((x' : E) + y • e) r) =
        r ^ finrank ℝ E * volume.real (closedBall (0 : E) 1) := by
      rw [Measure.real_def, Measure.addHaar_closedBall' _ _ hr0.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr0.le _), ← Measure.real_def]
    have horth_ball : volume.real (closedBall x' r) =
        r ^ finrank ℝ (ℝ ∙ e)ᗮ * volume.real (closedBall (0 : (ℝ ∙ e)ᗮ) 1) := by
      rw [Measure.real_def, Measure.addHaar_closedBall' _ _ hr0.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr0.le _), ← Measure.real_def]
    rw [hE_ball, horth_ball, ← hdim_orth, pow_succ]
    dsimp only [C]
    have hr_ne : r ≠ 0 := hr0.ne'
    have hpow_ne : r ^ finrank ℝ (ℝ ∙ e)ᗮ ≠ 0 := pow_ne_zero _ hr_ne
    have hC_ne : volume.real (closedBall (0 : E) 1) ≠ 0 := hC.ne'
    field_simp [hr_ne, hpow_ne, hC_ne]
  have horth_pos : 0 < volume.real (closedBall x' r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x' hr0).ne' measure_closedBall_lt_top.ne
  calc dist (⨍ z in closedBall ((x' : E) + y • e) r, s.indicator (1 : E → ℝ) z) c
      ≤ (volume.real (closedBall ((x' : E) + y • e) r))⁻¹ *
          ((2 * r) * ((∫ w in closedBall x' r, ‖L q w - L q x'‖) +
            (∫ w in closedBall x' r, ‖p q w - p q x'‖))) :=
        havg_dist.trans (mul_le_mul_of_nonneg_left (hmono_int.trans houter_le)
          (inv_nonneg.mpr hB_pos.le))
    _ = C * ((⨍ w in closedBall x' r, ‖L q w - L q x'‖) +
          (⨍ w in closedBall x' r, ‖p q w - p q x'‖)) := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_add, ← hvol_ratio]
        have hne : volume.real (closedBall x' r) ≠ 0 := horth_pos.ne'
        field_simp [hne]
    _ < ε := hC_lt

/-- **Vol'pert's reduced-boundary slicing theorem (Ambrosio–Fusco–Pallara, Theorem 3.108).**
For any unit vector `e : E` and null-measurable set `s ⊆ E` with finite perimeter
`perimeter volume ⊤ s < ⊤`, for `volume`-almost every `x' ∈ (ℝ ∙ e)ᗮ`, the one-dimensional slice
`s_{x'} = {t : ℝ | (x' : E) + t • e ∈ s}` satisfies:
1. `s_{x'}` is null-measurable with finite perimeter `perimeter volume ⊤ s_{x'} < ⊤`,
2. `(reducedBoundary volume ⊤ s)_{x'}` is finite and equals `reducedBoundary volume ⊤ s_{x'}`,
3. `⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ ≠ 0` for every `y ∈ (∂* s)_{x'}`,
4. `outerNormal volume ⊤ s_{x'} y = Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫`,
5. the ambient and sliced precise representatives agree at every `y ∉ (∂* s)_{x'}`, and
6. at every `y ∈ (∂* s)_{x'}`, both the sliced and ambient precise representatives along
   `t ↦ (x' : E) + t • e` have left limit `1` and right limit `0` when
   `⟪e, outerNormal volume ⊤ s (x' + y • e)⟫ > 0`, and left limit `0` and right limit `1` when
   `⟪e, outerNormal volume ⊤ s (x' + y • e)⟫ < 0`. -/
theorem ae_volpert_slicing_reducedBoundary {e : E} (he : ‖e‖ = 1) {s : Set E}
    (hsm : NullMeasurableSet s volume) (hper : perimeter volume ⊤ s < ⊤) :
    ∀ᵐ x' : (ℝ ∙ e)ᗮ, (
      let sx : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ s}
      let R : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}
      NullMeasurableSet sx volume ∧
      perimeter volume ⊤ sx < ⊤ ∧
      R.Finite ∧
      reducedBoundary volume ⊤ sx = R ∧
      (∀ y ∈ R, ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ ≠ 0) ∧
      (∀ y ∈ R, outerNormal volume ⊤ sx y =
        Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫) ∧
      (∀ y ∉ R,
        TauCeti.MeasureTheory.preciseRepresentative volume (s.indicator (1 : E → ℝ))
            ((x' : E) + y • e) =
          TauCeti.MeasureTheory.preciseRepresentative volume (sx.indicator (1 : ℝ → ℝ)) y) ∧
      (∀ y ∈ R,
        TauCeti.MeasureTheory.preciseRepresentative volume (sx.indicator (1 : ℝ → ℝ)) y = 1 / 2 ∧
        Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (sx.indicator (1 : ℝ → ℝ)))
          (𝓝[<] y)
          (𝓝 (if 0 < ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ then (1 : ℝ) else 0)) ∧
        Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (sx.indicator (1 : ℝ → ℝ)))
          (𝓝[>] y)
          (𝓝 (if 0 < ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ then (0 : ℝ) else 1)) ∧
        Tendsto (fun t : ℝ ↦ TauCeti.MeasureTheory.preciseRepresentative volume
            (s.indicator (1 : E → ℝ)) ((x' : E) + t • e))
          (𝓝[<] y)
          (𝓝 (if 0 < ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ then (1 : ℝ) else 0)) ∧
        Tendsto (fun t : ℝ ↦ TauCeti.MeasureTheory.preciseRepresentative volume
            (s.indicator (1 : E → ℝ)) ((x' : E) + t • e))
          (𝓝[>] y)
          (𝓝 (if 0 < ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ then (0 : ℝ) else 1)))) := by
  filter_upwards [ae_lineSection_atomic_deriv he hsm hper,
    ae_preciseRepresentative_eq_lineSection he hsm hper]
    with x' ⟨hx'm, hx'fin, hx'nv, hx'dist⟩ hx'pr
  dsimp only
  let S := hx'fin.toFinset
  have hS_eq : {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} = (S : Set ℝ) := by
    ext t; simp [S]
  have hσ (t : ℝ) (ht : t ∈ S) :
      Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ = 1 ∨
      Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ = -1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ (hx'nv t (hx'fin.mem_toFinset.mp ht)) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hdist_fin (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      ∫ t in {t : ℝ | (x' : E) + t • e ∈ s}, deriv ψ t =
        ∑ t ∈ S, ψ t * Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + t • e)⟫ := by
    rw [hx'dist ψ, hS_eq, setIntegral_count_finset]
  obtain ⟨hper_eq, hrb_eq, hnorm_eq, _, hjumps⟩ :=
    reducedBoundary_and_outerNormal_of_atomic_deriv hx'm hσ hdist_fin
  refine ⟨hx'm, by rw [hper_eq]; exact ENNReal.natCast_lt_top _, hx'fin,
    by rw [hrb_eq, hS_eq], hx'nv, fun y hy ↦ hnorm_eq y (hx'fin.mem_toFinset.mpr hy), hx'pr,
    fun y hy ↦ ?_⟩
  have hyS : y ∈ S := hx'fin.mem_toFinset.mpr hy
  obtain ⟨hval, hL, hR⟩ := hjumps y hyS
  have hsign_iff : Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ = 1 ↔
      0 < ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ := by
    rcases lt_trichotomy ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ 0 with h | h | h
    · simp only [Real.sign_of_neg h, not_lt.mpr h.le, iff_false]
      norm_num
    · exact absurd h (hx'nv y hy)
    · simp [Real.sign_of_pos h, h]
  simp_rw [hsign_iff] at hL hR
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, z ≠ y → δ < |z - y| := by
    let T := S.erase y
    by_cases hT : T.Nonempty
    · let d := T.inf' hT (fun z ↦ |z - y|)
      have hd : 0 < d := (Finset.lt_inf'_iff hT).mpr fun z hz ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1)
      refine ⟨d / 2, half_pos hd, fun z hz hne ↦ ?_⟩
      linarith [Finset.inf'_le (f := fun z ↦ |z - y|) (Finset.mem_erase.mpr ⟨hne, hz⟩)]
    · exact ⟨1, one_pos, fun z hz hne ↦ False.elim (hT ⟨z, Finset.mem_erase.mpr ⟨hne, hz⟩⟩)⟩
  obtain ⟨δ, hδ, hδ_sep⟩ := hsep
  have hambL : Tendsto (fun t : ℝ ↦ TauCeti.MeasureTheory.preciseRepresentative volume
      (s.indicator (1 : E → ℝ)) ((x' : E) + t • e))
      (𝓝[<] y) (𝓝 (if 0 < ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ then (1 : ℝ) else 0)) := by
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self y hδ)] with t ⟨_, htr⟩
    have hnot : (x' : E) + t • e ∉ reducedBoundary volume ⊤ s := fun htR ↦ by
      have hlt := hδ_sep t (hx'fin.mem_toFinset.mpr htR) htr.ne
      rw [abs_of_neg (sub_neg.mpr htr)] at hlt
      linarith
    exact (hx'pr t hnot).symm
  have hambR : Tendsto (fun t : ℝ ↦ TauCeti.MeasureTheory.preciseRepresentative volume
      (s.indicator (1 : E → ℝ)) ((x' : E) + t • e))
      (𝓝[>] y) (𝓝 (if 0 < ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ then (0 : ℝ) else 1)) := by
    refine hR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right y hδ)] with t ⟨htl, _⟩
    have hnot : (x' : E) + t • e ∉ reducedBoundary volume ⊤ s := fun htR ↦ by
      have hlt := hδ_sep t (hx'fin.mem_toFinset.mpr htR) htl.ne'
      rw [abs_of_pos (sub_pos.mpr htl)] at hlt
      linarith
    exact (hx'pr t hnot).symm
  exact ⟨hval, hL, hR, hambL, hambR⟩

/-- **Vol'pert slicing for sets of finite volume and finite perimeter.** Adds `volume s_{x'} < ⊤`
to `MeasureTheory.ae_volpert_slicing_reducedBoundary`. -/
theorem ae_volpert_slicing_reducedBoundary_of_volume_lt_top {e : E} (he : ‖e‖ = 1) {s : Set E}
    (hsm : NullMeasurableSet s volume) (hvol : volume s < ⊤) (hper : perimeter volume ⊤ s < ⊤) :
    ∀ᵐ x' : (ℝ ∙ e)ᗮ, (
      let sx : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ s}
      let R : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}
      NullMeasurableSet sx volume ∧
      volume sx < ⊤ ∧
      perimeter volume ⊤ sx < ⊤ ∧
      R.Finite ∧
      reducedBoundary volume ⊤ sx = R ∧
      (∀ y ∈ R, ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ ≠ 0) ∧
      (∀ y ∈ R, outerNormal volume ⊤ sx y =
        Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫) ∧
      (∀ y ∉ R,
        TauCeti.MeasureTheory.preciseRepresentative volume (s.indicator (1 : E → ℝ))
            ((x' : E) + y • e) =
          TauCeti.MeasureTheory.preciseRepresentative volume (sx.indicator (1 : ℝ → ℝ)) y)) := by
  filter_upwards [ae_volume_lineSection_lt_top e he hsm hvol.ne,
    ae_volpert_slicing_reducedBoundary he hsm hper] with x' hfin hvolp
  exact ⟨hvolp.1, hfin, hvolp.2.1, hvolp.2.2.1, hvolp.2.2.2.1, hvolp.2.2.2.2.1,
    hvolp.2.2.2.2.2.1, hvolp.2.2.2.2.2.2.1⟩

/-- **Existence of a Borel full-measure Vol'pert good-slice set.** For any unit vector `e : E` and
null-measurable set `s ⊆ E` with finite perimeter, there exists a Borel measurable subset
`G ⊆ {x' : (ℝ ∙ e)ᗮ | 0 < volume s_{x'} ∧ volume s_{x'} < ⊤}` of full measure inside the essential
projection `{x' | 0 < volume s_{x'} ∧ volume s_{x'} < ⊤}` on which all Vol'pert slicing identities
hold pointwise. -/
theorem exists_measurableSet_volpert_good_slices {e : E} (he : ‖e‖ = 1) {s : Set E}
    (hsm : NullMeasurableSet s volume) (hper : perimeter volume ⊤ s < ⊤) :
    ∃ G : Set (ℝ ∙ e)ᗮ,
      MeasurableSet G ∧
      G ⊆ {x' : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (x' : E) + t • e ∈ s} ∧
        volume {t : ℝ | (x' : E) + t • e ∈ s} < ⊤} ∧
      volume ({x' : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (x' : E) + t • e ∈ s} ∧
        volume {t : ℝ | (x' : E) + t • e ∈ s} < ⊤} \ G) = 0 ∧
      ∀ x' ∈ G, (
        let sx : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ s}
        let R : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}
        NullMeasurableSet sx volume ∧
        0 < volume sx ∧ volume sx < ⊤ ∧
        perimeter volume ⊤ sx < ⊤ ∧
        R.Finite ∧
        reducedBoundary volume ⊤ sx = R ∧
        (∀ y ∈ R, ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ ≠ 0) ∧
        (∀ y ∈ R, outerNormal volume ⊤ sx y =
          Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫) ∧
        (∀ y ∉ R,
          TauCeti.MeasureTheory.preciseRepresentative volume (s.indicator (1 : E → ℝ))
              ((x' : E) + y • e) =
            TauCeti.MeasureTheory.preciseRepresentative volume (sx.indicator (1 : ℝ → ℝ)) y)) := by
  let essProj : Set (ℝ ∙ e)ᗮ := {x' | 0 < volume {t : ℝ | (x' : E) + t • e ∈ s} ∧
    volume {t : ℝ | (x' : E) + t • e ∈ s} < ⊤}
  have hess_null : NullMeasurableSet essProj volume := by
    have haem := aemeasurable_volume_lineSection e he hsm
    have h1 : NullMeasurableSet {x' : (ℝ ∙ e)ᗮ | (0 : ℝ≥0∞) < volume {t : ℝ | (x' : E) + t • e ∈ s}}
        volume := haem.nullMeasurable measurableSet_Ioi
    have h2 : NullMeasurableSet {x' : (ℝ ∙ e)ᗮ | volume {t : ℝ | (x' : E) + t • e ∈ s} < ⊤}
        volume := haem.nullMeasurable measurableSet_Iio
    exact h1.inter h2
  obtain ⟨B, hBm, hBae⟩ := hess_null
  let bad : Set (ℝ ∙ e)ᗮ := {x' | ¬ (
    let sx : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ s}
    let R : Set ℝ := {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s}
    NullMeasurableSet sx volume ∧
    perimeter volume ⊤ sx < ⊤ ∧
    R.Finite ∧
    reducedBoundary volume ⊤ sx = R ∧
    (∀ y ∈ R, ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫ ≠ 0) ∧
    (∀ y ∈ R, outerNormal volume ⊤ sx y =
      Real.sign ⟪e, outerNormal volume ⊤ s ((x' : E) + y • e)⟫) ∧
    (∀ y ∉ R,
      TauCeti.MeasureTheory.preciseRepresentative volume (s.indicator (1 : E → ℝ))
          ((x' : E) + y • e) =
        TauCeti.MeasureTheory.preciseRepresentative volume (sx.indicator (1 : ℝ → ℝ)) y))}
  have hbad0 : volume bad = 0 := by
    rw [← ae_iff]
    filter_upwards [ae_volpert_slicing_reducedBoundary he hsm hper] with x' hx'
    exact ⟨hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2.1, hx'.2.2.2.2.1, hx'.2.2.2.2.2.1,
      hx'.2.2.2.2.2.2.1⟩
  obtain ⟨N₁, hsub₁, hN₁m, hN₁0⟩ := exists_measurable_superset_of_null hbad0
  obtain ⟨N₂, hsub₂, hN₂m, hN₂0⟩ := exists_measurable_superset_of_null (ae_eq_set.mp hBae).2
  let G : Set (ℝ ∙ e)ᗮ := B \ (N₁ ∪ N₂)
  refine ⟨G, hBm.diff (hN₁m.union hN₂m), ?_, ?_, ?_⟩
  · intro x' ⟨hx'B, hx'N⟩
    by_contra hnot
    exact hx'N (Or.inr (hsub₂ ⟨hx'B, hnot⟩))
  · have hsub : essProj \ G ⊆ (essProj \ B) ∪ N₁ ∪ N₂ := fun x' ⟨hx'E, hx'nG⟩ ↦ by
      by_cases hx'B : x' ∈ B
      · have hx'N : x' ∈ N₁ ∪ N₂ := by
          by_contra hn; exact hx'nG ⟨hx'B, hn⟩
        rcases hx'N with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      · exact Or.inl (Or.inl ⟨hx'E, hx'B⟩)
    have hBae1 : volume (essProj \ B) = 0 := (ae_eq_set.mp hBae).1
    have hle : volume (essProj \ G) ≤ volume (essProj \ B) + volume N₁ + volume N₂ := by
      calc volume (essProj \ G)
          ≤ volume ((essProj \ B) ∪ N₁ ∪ N₂) := measure_mono hsub
        _ ≤ volume ((essProj \ B) ∪ N₁) + volume N₂ := measure_union_le _ _
        _ ≤ volume (essProj \ B) + volume N₁ + volume N₂ :=
            add_le_add_left (measure_union_le _ _) _
    exact nonpos_iff_eq_zero.mp (hle.trans_eq (by rw [hBae1, hN₁0, hN₂0, zero_add, zero_add]))
  · intro x' hx'G
    have hx'E : x' ∈ essProj := by
      by_contra hnot; exact hx'G.2 (Or.inr (hsub₂ ⟨hx'G.1, hnot⟩))
    have hx'good : x' ∉ bad := fun hb ↦ hx'G.2 (Or.inl (hsub₁ hb))
    simp only [bad, mem_ofPred_eq, not_not] at hx'good
    exact ⟨hx'good.1, hx'E.1, hx'E.2, hx'good.2.1, hx'good.2.2.1, hx'good.2.2.2.1,
      hx'good.2.2.2.2.1, hx'good.2.2.2.2.2.1, hx'good.2.2.2.2.2.2⟩

end VolpertSlicing

/-! ### Part 2: Two-Dimensional Unit-Disk Witness -/

section Witness

/-- **Concrete Vol'pert slicing witness on the unit disk in `EuclideanSpace ℝ (Fin 2)`.**
Along the vertical unit vector `e₁`, for every `x' ∈ (ℝ ∙ e₁)ᗮ` with `‖x'‖ < 1`, the reduced
boundary slice of the open unit ball `ball 0 1` consists of the two points `± √(1 - ‖x'‖²)` with
strictly positive/negative outer-normal vertical components `+√(1 - ‖x'‖²)` and `-√(1 - ‖x'‖²)`. -/
theorem volpert_slicing_ball_fin2 :
    (let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ∀ x' : (ℝ ∙ e₁)ᗮ, ‖(x' : EuclideanSpace ℝ (Fin 2))‖ < 1 →
      let r : ℝ := √(1 - ‖(x' : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
      {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e₁ ∈
          reducedBoundary volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} = {-r, r} ∧
      0 < ⟪e₁, outerNormal volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          ((x' : EuclideanSpace ℝ (Fin 2)) + r • e₁)⟫ ∧
      ⟪e₁, outerNormal volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          ((x' : EuclideanSpace ℝ (Fin 2)) + (-r) • e₁)⟫ < 0) := by
  intro e₁ x' hx' r
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hr_pos : 0 < r :=
    Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (x' : EuclideanSpace ℝ (Fin 2))])
  have hrsq : r ^ 2 = 1 - ‖(x' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg (x' : EuclideanSpace ℝ (Fin 2))])
  have hnorm_add (t : ℝ) : ‖(x' : EuclideanSpace ℝ (Fin 2)) + t • e₁‖ ^ 2 =
      ‖(x' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp x'.property, mul_zero, mul_zero,
      add_zero, norm_smul, he₁, mul_one, Real.norm_eq_abs, sq_abs]
  have hrb : {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e₁ ∈
      reducedBoundary volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} = {-r, r} := by
    ext t
    rw [mem_ofPred_eq, reducedBoundary_ball one_pos, mem_sphere_zero_iff_norm,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · intro h
      have hsq : t ^ 2 = r ^ 2 := by
        have h2 := hnorm_add t
        rw [h, one_pow] at h2
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · refine (sq_eq_one_iff.mp ?_).resolve_right
          (by linarith [norm_nonneg ((x' : EuclideanSpace ℝ (Fin 2)) + (-r) • e₁)])
        rw [hnorm_add, neg_sq, hrsq]; ring
      · refine (sq_eq_one_iff.mp ?_).resolve_right
          (by linarith [norm_nonneg ((x' : EuclideanSpace ℝ (Fin 2)) + r • e₁)])
        rw [hnorm_add, hrsq]; ring
  have hmem_pos : (x' : EuclideanSpace ℝ (Fin 2)) + r • e₁ ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← reducedBoundary_ball (μ := volume) one_pos]
    have hr_in : r ∈ {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e₁ ∈
        reducedBoundary volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} := by
      rw [hrb]; exact Or.inr rfl
    exact hr_in
  have hmem_neg : (x' : EuclideanSpace ℝ (Fin 2)) + (-r) • e₁ ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← reducedBoundary_ball (μ := volume) one_pos]
    have hr_in : -r ∈ {t : ℝ | (x' : EuclideanSpace ℝ (Fin 2)) + t • e₁ ∈
        reducedBoundary volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} := by
      rw [hrb]; exact Or.inl rfl
    exact hr_in
  refine ⟨hrb, ?_, ?_⟩
  · rw [outerNormal_ball one_pos hmem_pos, inv_one, one_smul, sub_zero, inner_add_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp x'.property, zero_add,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he₁]
    linarith
  · rw [outerNormal_ball one_pos hmem_neg, inv_one, one_smul, sub_zero, inner_add_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp x'.property, zero_add,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he₁]
    linarith

end Witness

end MeasureTheory
