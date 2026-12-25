/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LogSobolev.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Chi.Moments

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Gaussian Width of Sets and Chi Norm Expectation Bounds

Reusable foundational theory for the Gaussian width of arbitrary bounded subsets `U : Set E`
on a finite-dimensional real inner product space `E` under `stdGaussian E`, Lipschitz
continuity and sharp Borell–TIS Gaussian concentration for `g ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)`,
coordinate-support width bounds, and non-asymptotic two-sided expectation bounds for standard
Gaussian Euclidean norms via the unit-scale chi law `TauCeti.Probability.chiMeasure`.

## Main declarations

* `ProbabilityTheory.gaussianWidthSet`, `ProbabilityTheory.gaussianWidthSet_def`:
  Gaussian width `ω(U) = ∫ g, sSup ((fun u ↦ ⟪g, u⟫) '' U) ∂stdGaussian E`.
* `ProbabilityTheory.gaussianWidthSet_empty`, `ProbabilityTheory.gaussianWidthSet_singleton`,
  `ProbabilityTheory.gaussianWidthSet_mono`, `ProbabilityTheory.gaussianWidthSet_neg`,
  `ProbabilityTheory.gaussianWidthSet_smul_of_nonneg`, `ProbabilityTheory.gaussianWidthSet_nonneg`,
  `ProbabilityTheory.gaussianWidthSet_le_mul_integral_norm`,
  `ProbabilityTheory.gaussianWidthSet_le_integral_norm`: basic monotonicity, reflection and
  positive-scaling invariance, nonnegativity, and norm comparison.
* `ProbabilityTheory.lipschitzWith_sSup_inner`, `ProbabilityTheory.continuous_sSup_inner`,
  `ProbabilityTheory.integrable_sSup_inner_stdGaussian`,
  `ProbabilityTheory.measureReal_sSup_inner_sub_gaussianWidthSet_ge_le`,
  `ProbabilityTheory.measureReal_sSup_inner_sub_ge_le`: `R`-Lipschitz continuity and sharp Gaussian
  upper-tail concentration for set-indexed Gaussian suprema.
* `ProbabilityTheory.gaussianWidthSet_support_le`,
  `ProbabilityTheory.gaussianWidthSet_support_le_sqrt_card`: coordinate-support Gaussian width bound
  on `EuclideanSpace ℝ (Fin N)`.
* `ProbabilityTheory.integrable_norm_stdGaussian`,
  `ProbabilityTheory.integral_norm_stdGaussian_eq_integral_chiMeasure`,
  `ProbabilityTheory.integral_norm_stdGaussian_ge`,
  `PaperLib.ProbabilityTheory.integral_norm_stdGaussian_le`,
  `ProbabilityTheory.integral_norm_stdGaussian_fin_ge`,
  `ProbabilityTheory.integral_norm_stdGaussian_fin_le`,
  `ProbabilityTheory.measureReal_norm_sub_integral_ge_le_stdGaussian`,
  `ProbabilityTheory.measureReal_integral_sub_norm_ge_le_stdGaussian`: chi norm mean inequalities
  `finrank ℝ E / √(finrank ℝ E + 1) ≤ 𝔼‖g‖ ≤ √(finrank ℝ E)` and lower/upper Lipschitz tails.

## References

* Hang Zhang, Afshin Abdi, Faramarz Fekri, *Compressive Sensing with a Multiple Convex Sets
  Domain*, arXiv:1901.07512 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators NNReal Pointwise RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian Width of Arbitrary Sets and Set-Supremum Concentration -/

section GaussianWidthSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- **Gaussian width of a set.** The Gaussian width `ω(U) = ∫ g, sup_{u ∈ U} ⟪g, u⟫ ∂stdGaussian E`
for `U : Set E`, using `Real.sSup` (`0` if `U = ∅` or unbounded in the `g`-direction). -/
def gaussianWidthSet (U : Set E) : ℝ :=
  ∫ g, sSup ((fun u ↦ ⟪g, u⟫) '' U) ∂stdGaussian E

/-- Definitional unfolding of `ProbabilityTheory.gaussianWidthSet`. -/
theorem gaussianWidthSet_def (U : Set E) :
    gaussianWidthSet U = ∫ g, sSup ((fun u ↦ ⟪g, u⟫) '' U) ∂stdGaussian E := rfl

/-- The Gaussian width of the empty set is zero. -/
@[simp, grind =]
theorem gaussianWidthSet_empty : gaussianWidthSet (∅ : Set E) = 0 := by
  simp [gaussianWidthSet_def]

variable [BorelSpace E]

private lemma integrable_inner_left_stdGaussian (u : E) :
    Integrable (fun g : E ↦ ⟪g, u⟫) (stdGaussian E) := by
  have h : (fun g : E ↦ ⟪g, u⟫) = fun g ↦ ⟪u, g⟫ := funext fun g ↦ real_inner_comm u g
  rw [h]
  exact (memLp_inner_stdGaussian u 1 (by simp)).integrable le_rfl

private lemma integral_inner_left_stdGaussian (u : E) :
    ∫ g : E, ⟪g, u⟫ ∂stdGaussian E = 0 := by
  have h : (fun g : E ↦ ⟪g, u⟫) = fun g ↦ ⟪u, g⟫ := funext fun g ↦ real_inner_comm u g
  rw [h]
  exact integral_inner_stdGaussian u

/-- Every standard Gaussian norm `g ↦ ‖g‖` on a finite-dimensional real inner product space is
integrable under `stdGaussian E`. -/
theorem integrable_norm_stdGaussian :
    Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) := by
  have hchi : Integrable (fun x : ℝ ↦ x) (chiMeasure (Module.finrank ℝ E) 1) := by
    simpa only [pow_one] using integrable_pow_chiMeasure (Module.finrank ℝ E : ℝ) 1 1
  rw [← stdGaussian_map_norm E] at hchi
  exact (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mp hchi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma bddAbove_inner_image_of_subset_closedBall {U : Set E} {R : ℝ}
    (hU : U ⊆ Metric.closedBall (0 : E) R) (g : E) :
    BddAbove ((fun u ↦ ⟪g, u⟫) '' U) := by
  refine ⟨‖g‖ * R, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  calc ⟪g, u⟫ ≤ ‖g‖ * ‖u‖ := real_inner_le_norm g u
    _ ≤ ‖g‖ * R := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hU hu)) (norm_nonneg g)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma bddAbove_inner_image_of_isBounded {U : Set E} (hUbdd : Bornology.IsBounded U)
    (g : E) : BddAbove ((fun u ↦ ⟪g, u⟫) '' U) := by
  obtain ⟨R, hR⟩ := hUbdd.subset_closedBall (0 : E)
  exact bddAbove_inner_image_of_subset_closedBall hR g

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `U : Set E` is nonempty and contained in `Metric.closedBall 0 R` (`0 ≤ R`), then
`g ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)` is `R`-Lipschitz on `E`. -/
theorem lipschitzWith_sSup_inner {U : Set E} (hUne : U.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hU : U ⊆ Metric.closedBall (0 : E) R) :
    LipschitzWith ⟨R, hR⟩ (fun g : E ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  have hstep (x y : E) : sSup ((fun u ↦ ⟪x, u⟫) '' U) ≤
      sSup ((fun u ↦ ⟪y, u⟫) '' U) + R * ‖x - y‖ := by
    refine csSup_le (hUne.image (fun u ↦ ⟪x, u⟫)) ?_
    rintro _ ⟨u, hu, rfl⟩
    have huR : ‖u‖ ≤ R := mem_closedBall_zero_iff.mp (hU hu)
    calc ⟪x, u⟫ = ⟪y, u⟫ + ⟪x - y, u⟫ := by rw [← inner_add_left, add_sub_cancel]
      _ ≤ sSup ((fun v ↦ ⟪y, v⟫) '' U) + ‖x - y‖ * ‖u‖ :=
          add_le_add (le_csSup (bddAbove_inner_image_of_subset_closedBall hU y) ⟨u, hu, rfl⟩)
            (real_inner_le_norm (x - y) u)
      _ ≤ sSup ((fun v ↦ ⟪y, v⟫) '' U) + R * ‖x - y‖ := by
          rw [mul_comm R ‖x - y‖]; gcongr
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  change -(R * ‖g₁ - g₂‖) ≤ _ ∧ _ ≤ R * ‖g₁ - g₂‖
  constructor
  · have h21 := hstep g₂ g₁
    rw [norm_sub_rev] at h21
    linarith
  · linarith [hstep g₁ g₂]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `U : Set E` is nonempty and bounded, then `g ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)` is
continuous on `E`. -/
theorem continuous_sSup_inner {U : Set E} (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U) :
    Continuous (fun g : E ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)) := by
  obtain ⟨R, hR⟩ := hUbdd.subset_closedBall (0 : E)
  have hR0 : 0 ≤ R := by
    obtain ⟨u, hu⟩ := hUne
    exact (norm_nonneg u).trans (mem_closedBall_zero_iff.mp (hR hu))
  exact (lipschitzWith_sSup_inner hUne hR0 hR).continuous

/-- If `U : Set E` is bounded, then `g ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)` is integrable under
`stdGaussian E`. -/
theorem integrable_sSup_inner_stdGaussian {U : Set E} (hUbdd : Bornology.IsBounded U) :
    Integrable (fun g : E ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)) (stdGaussian E) := by
  by_cases hUne : U.Nonempty
  · obtain ⟨R, hR⟩ := hUbdd.subset_closedBall (0 : E)
    have hR0 : 0 ≤ R := by
      obtain ⟨u, hu⟩ := hUne
      exact (norm_nonneg u).trans (mem_closedBall_zero_iff.mp (hR hu))
    have hcont := continuous_sSup_inner hUne hUbdd
    have hnorm : Integrable (fun g : E ↦ R * ‖g‖) (stdGaussian E) :=
      (integrable_norm_stdGaussian (E := E)).const_mul R
    refine hnorm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    obtain ⟨u₀, hu₀⟩ := hUne
    have h1 : sSup ((fun u ↦ ⟪g, u⟫) '' U) ≤ R * ‖g‖ := by
      refine csSup_le ⟨⟪g, u₀⟫, u₀, hu₀, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      calc ⟪g, u⟫ ≤ ‖g‖ * ‖u‖ := real_inner_le_norm g u
        _ ≤ ‖g‖ * R := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hu))
            (norm_nonneg g)
        _ = R * ‖g‖ := mul_comm _ _
    have h2 : -(R * ‖g‖) ≤ sSup ((fun u ↦ ⟪g, u⟫) '' U) := by
      have hmin : -(R * ‖g‖) ≤ ⟪g, u₀⟫ := by
        have hcs : |⟪g, u₀⟫| ≤ ‖g‖ * ‖u₀‖ := abs_real_inner_le_norm g u₀
        have hR' : ‖g‖ * ‖u₀‖ ≤ R * ‖g‖ := by
          rw [mul_comm R ‖g‖]
          exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hu₀)) (norm_nonneg g)
        linarith [(abs_le.mp hcs).1]
      exact hmin.trans (le_csSup (bddAbove_inner_image_of_subset_closedBall hR g) ⟨u₀, hu₀, rfl⟩)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h2, h1⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hUne]

/-- The Gaussian width of any singleton `{u}` is zero. -/
@[simp, grind =]
theorem gaussianWidthSet_singleton (u : E) : gaussianWidthSet ({u} : Set E) = 0 := by
  simp only [gaussianWidthSet_def, Set.image_singleton, csSup_singleton]
  exact integral_inner_left_stdGaussian u

/-- Subset monotonicity of `gaussianWidthSet` when the larger set is bounded. -/
theorem gaussianWidthSet_mono {U V : Set E} (hUV : U ⊆ V) (hVbdd : Bornology.IsBounded V) :
    gaussianWidthSet U ≤ gaussianWidthSet V := by
  by_cases hUne : U.Nonempty
  · refine integral_mono (integrable_sSup_inner_stdGaussian (hVbdd.subset hUV))
      (integrable_sSup_inner_stdGaussian hVbdd) fun g ↦ ?_
    exact csSup_le_csSup (bddAbove_inner_image_of_isBounded hVbdd g)
      (Set.Nonempty.image (fun u ↦ ⟪g, u⟫) hUne) (Set.image_mono hUV)
  · rw [Set.not_nonempty_iff_eq_empty.mp hUne, gaussianWidthSet_empty]
    by_cases hVne : V.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hVne
      calc (0 : ℝ) = gaussianWidthSet ({v₀} : Set E) := (gaussianWidthSet_singleton v₀).symm
        _ ≤ gaussianWidthSet V := by
            refine integral_mono (integrable_sSup_inner_stdGaussian Bornology.isBounded_singleton)
              (integrable_sSup_inner_stdGaussian hVbdd) fun g ↦ ?_
            simpa only [Set.image_singleton, csSup_singleton] using
              le_csSup (bddAbove_inner_image_of_isBounded hVbdd g) ⟨v₀, hv₀, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hVne, gaussianWidthSet_empty]

/-- Every bounded set has nonnegative Gaussian width. -/
theorem gaussianWidthSet_nonneg {U : Set E} (hUbdd : Bornology.IsBounded U) :
    0 ≤ gaussianWidthSet U := by
  simpa only [gaussianWidthSet_empty] using gaussianWidthSet_mono (Set.empty_subset U) hUbdd

/-- Negation invariance of Gaussian width: `ω(-U) = ω(U)`. -/
@[simp]
theorem gaussianWidthSet_neg (U : Set E) : gaussianWidthSet (-U) = gaussianWidthSet U := by
  let negIso : E ≃ₗᵢ[ℝ] E :=
    { __ := LinearEquiv.neg ℝ
      norm_map' := norm_neg }
  have hmp : MeasurePreserving negIso.toHomeomorph.toMeasurableEquiv
      (stdGaussian E) (stdGaussian E) :=
    ⟨negIso.toHomeomorph.toMeasurableEquiv.measurable, stdGaussian_map negIso⟩
  have hneg_fn : (negIso.toHomeomorph.toMeasurableEquiv : E → E) = fun g ↦ -g := rfl
  have heq : (fun g : E ↦ sSup ((fun u ↦ ⟪g, u⟫) '' (-U))) =
      (fun g : E ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U)) ∘
        negIso.toHomeomorph.toMeasurableEquiv := by
    rw [hneg_fn]
    funext g
    simp only [Function.comp_apply]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, hu, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, by simpa using hu, by simp⟩
  rw [gaussianWidthSet_def, gaussianWidthSet_def, heq]
  exact hmp.integral_comp' (fun g : E ↦ sSup ((fun u ↦ ⟪g, u⟫) '' U))

/-- Positive scaling of Gaussian width: for `0 ≤ c` and bounded `U`,
`ω(c • U) = c * ω(U)`. -/
theorem gaussianWidthSet_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (U : Set E) :
    gaussianWidthSet (c • U) = c * gaussianWidthSet U := by
  by_cases hUne : U.Nonempty
  · rcases hc.eq_or_lt with rfl | hcpos
    · have hz : (0 : ℝ) • U = {(0 : E)} := by
        ext x; simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ let ⟨u, hu⟩ := hUne; ⟨u, hu, hx.symm⟩⟩
      simp [hz]
    · simp only [gaussianWidthSet_def]
      have hpt (g : E) : sSup ((fun u ↦ ⟪g, u⟫) '' (c • U)) = c * sSup ((fun u ↦ ⟪g, u⟫) '' U) := by
        have himg : (fun u ↦ ⟪g, u⟫) '' (c • U) = (c * ·) '' ((fun u ↦ ⟪g, u⟫) '' U) := by
          ext r; simp only [Set.mem_image, Set.mem_smul_set]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨⟪g, u⟫, ⟨u, hu, rfl⟩, (inner_smul_right g u c).symm⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨c • u, ⟨u, hu, rfl⟩, inner_smul_right g u c⟩
        rw [himg]
        by_cases hb : BddAbove ((fun u ↦ ⟪g, u⟫) '' U)
        · exact ((OrderIso.mulLeft₀ c hcpos).map_csSup' (Set.Nonempty.image _ hUne) hb).symm
        · have hb' : ¬ BddAbove (⇑(OrderIso.mulLeft₀ c hcpos) '' ((fun u ↦ ⟪g, u⟫) '' U)) := by
            rintro ⟨M, hM⟩
            refine hb ⟨M / c, ?_⟩
            rintro _ ⟨u, hu, rfl⟩
            exact (le_div_iff₀' hcpos).mpr (hM ⟨⟪g, u⟫, ⟨u, hu, rfl⟩, rfl⟩)
          change sSup (⇑(OrderIso.mulLeft₀ c hcpos) '' ((fun u ↦ ⟪g, u⟫) '' U)) =
            c * sSup ((fun u ↦ ⟪g, u⟫) '' U)
          rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hb', mul_zero]
      simp_rw [hpt, integral_const_mul]
  · rw [Set.not_nonempty_iff_eq_empty.mp hUne, Set.smul_set_empty, gaussianWidthSet_empty, mul_zero]

/-- Bounding Gaussian width by the expected norm: if `U ⊆ Metric.closedBall 0 R` (`0 ≤ R`), then
`ω(U) ≤ R * 𝔼‖g‖`. -/
theorem gaussianWidthSet_le_mul_integral_norm {U : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hU : U ⊆ Metric.closedBall (0 : E) R) :
    gaussianWidthSet U ≤ R * ∫ g : E, ‖g‖ ∂stdGaussian E := by
  by_cases hUne : U.Nonempty
  · rw [gaussianWidthSet_def, ← integral_const_mul]
    refine integral_mono (integrable_sSup_inner_stdGaussian (Metric.isBounded_closedBall.subset hU))
      ((integrable_norm_stdGaussian (E := E)).const_mul R) fun g ↦ ?_
    refine csSup_le (Set.Nonempty.image (fun u ↦ ⟪g, u⟫) hUne) ?_
    rintro _ ⟨u, hu, rfl⟩
    calc ⟪g, u⟫ ≤ ‖g‖ * ‖u‖ := real_inner_le_norm g u
      _ ≤ ‖g‖ * R := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hU hu)) (norm_nonneg g)
      _ = R * ‖g‖ := mul_comm _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hUne, gaussianWidthSet_empty]
    exact mul_nonneg hR (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Any subset of the unit closed ball satisfies `ω(U) ≤ 𝔼‖g‖`. -/
theorem gaussianWidthSet_le_integral_norm {U : Set E}
    (hU : U ⊆ Metric.closedBall (0 : E) 1) :
    gaussianWidthSet U ≤ ∫ g : E, ‖g‖ ∂stdGaussian E := by
  simpa only [one_mul] using gaussianWidthSet_le_mul_integral_norm zero_le_one hU

/-- **Sharp Borell–TIS upper-tail concentration for set-indexed Gaussian suprema.** If `U : Set E`
is nonempty and contained in `Metric.closedBall 0 R` (`0 ≤ R`), then for every `0 ≤ ε`,
`(stdGaussian E).real {g | ε ≤ sSup ((fun u ↦ ⟪g, u⟫) '' U) - ω(U)} ≤
  exp (-ε ^ 2 / (2 * R ^ 2))`. -/
theorem measureReal_sSup_inner_sub_gaussianWidthSet_ge_le {U : Set E} (hUne : U.Nonempty)
    {R : ℝ} (hR : 0 ≤ R) (hU : U ⊆ Metric.closedBall (0 : E) R) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian E).real
        {g : E | ε ≤ sSup ((fun u ↦ ⟪g, u⟫) '' U) - gaussianWidthSet U} ≤
      Real.exp (-ε ^ 2 / (2 * R ^ 2)) := by
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    (lipschitzWith_sSup_inner hUne hR hU) hε
  change (stdGaussian E).real
      {g : E | ε ≤ sSup ((fun u ↦ ⟪g, u⟫) '' U) - gaussianWidthSet U} ≤
    Real.exp (-ε ^ 2 / (2 * R ^ 2)) at hconc
  exact hconc

/-- Specialized unit-ball Gaussian concentration for `sSup ((fun u ↦ ⟪g, u⟫) '' U)`: if
`U ⊆ Metric.closedBall 0 1` is nonempty and `0 ≤ ε`, then
`(stdGaussian E).real {g | ε ≤ sSup ((fun u ↦ ⟪g, u⟫) '' U) - ω(U)} ≤ exp (-ε ^ 2 / 2)`. -/
theorem measureReal_sSup_inner_sub_ge_le {U : Set E} (hUne : U.Nonempty)
    (hU : U ⊆ Metric.closedBall (0 : E) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian E).real
        {g : E | ε ≤ sSup ((fun u ↦ ⟪g, u⟫) '' U) - gaussianWidthSet U} ≤
      Real.exp (-ε ^ 2 / 2) := by
  simpa using measureReal_sSup_inner_sub_gaussianWidthSet_ge_le hUne zero_le_one hU hε

end GaussianWidthSet

/-! ### 2. Chi / Gaussian Norm Expectation and Concentration Bounds -/

section GaussianNormMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Identifying `∫ g, ‖g‖ ∂stdGaussian E` with the unit-scale chi mean
`∫ x, x ∂chiMeasure (Module.finrank ℝ E) 1`. -/
theorem integral_norm_stdGaussian_eq_integral_chiMeasure :
    ∫ g : E, ‖g‖ ∂stdGaussian E =
      ∫ x : ℝ, x ∂chiMeasure (Module.finrank ℝ E : ℝ) 1 := by
  rw [← stdGaussian_map_norm E]
  symm
  exact integral_map continuous_norm.measurable.aemeasurable continuous_id.aestronglyMeasurable

/-- **Lower bound on the expected standard Gaussian Euclidean norm (`a_d`):**
`d / √(d + 1) ≤ ∫ g, ‖g‖ ∂stdGaussian E` where `d = Module.finrank ℝ E`. -/
theorem integral_norm_stdGaussian_ge :
    (Module.finrank ℝ E : ℝ) / √((Module.finrank ℝ E : ℝ) + 1) ≤
      ∫ g : E, ‖g‖ ∂stdGaussian E := by
  rw [integral_norm_stdGaussian_eq_integral_chiMeasure]
  simpa only [one_mul] using
    mul_div_sqrt_add_one_le_integral_id_chiMeasure
      (k := (Module.finrank ℝ E : ℝ)) (s := 1) (Nat.cast_nonneg _) zero_le_one

/-- **Upper bound on the expected standard Gaussian Euclidean norm (`a_d`):**
`∫ g, ‖g‖ ∂stdGaussian E ≤ √(Module.finrank ℝ E)`. -/
theorem _root_.PaperLib.ProbabilityTheory.integral_norm_stdGaussian_le :
    ∫ g : E, ‖g‖ ∂stdGaussian E ≤ √(Module.finrank ℝ E : ℝ) := by
  rw [integral_norm_stdGaussian_eq_integral_chiMeasure]
  simpa only [one_mul] using
    integral_id_chiMeasure_le (k := (Module.finrank ℝ E : ℝ)) (s := 1) zero_le_one

/-- Upper Lipschitz Gaussian tail for the Euclidean norm:
`(stdGaussian E).real {g | ε ≤ ‖g‖ - 𝔼‖g‖} ≤ exp (-ε ^ 2 / 2)` for `0 ≤ ε`. -/
theorem measureReal_norm_sub_integral_ge_le_stdGaussian {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian E).real {g : E | ε ≤ ‖g‖ - ∫ y : E, ‖y‖ ∂stdGaussian E} ≤
      Real.exp (-ε ^ 2 / 2) := by
  have hlip : LipschitzWith 1 (fun g : E ↦ ‖g‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  simpa using measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip hε

/-- Lower Lipschitz Gaussian tail for the Euclidean norm:
`(stdGaussian E).real {g | ‖g‖ - 𝔼‖g‖ ≤ -ε} ≤ exp (-ε ^ 2 / 2)` for `0 ≤ ε`. -/
theorem measureReal_integral_sub_norm_ge_le_stdGaussian {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian E).real {g : E | ‖g‖ - ∫ y : E, ‖y‖ ∂stdGaussian E ≤ -ε} ≤
      Real.exp (-ε ^ 2 / 2) := by
  have hlip : LipschitzWith 1 (fun g : E ↦ -‖g‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, show -‖x‖ - -‖y‖ = ‖y‖ - ‖x‖ by ring]
      simpa [abs_sub_comm] using abs_norm_sub_norm_le x y
  have hmean : ∫ y : E, -‖y‖ ∂stdGaussian E = -∫ y : E, ‖y‖ ∂stdGaussian E := integral_neg _
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip hε
  simpa only [NNReal.coe_one, one_pow, mul_one, hmean, sub_neg_eq_add,
    show ∀ a b : ℝ, (ε ≤ -a + b ↔ a - b ≤ -ε) from
      fun a b ↦ by constructor <;> intro h <;> linarith]
    using hconc

/-- Specialization of `integral_norm_stdGaussian_ge` to `EuclideanSpace ℝ (Fin M)`. -/
theorem integral_norm_stdGaussian_fin_ge (M : ℕ) :
    (M : ℝ) / √((M : ℝ) + 1) ≤ ∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _ := by
  simpa only [finrank_euclideanSpace_fin] using
    integral_norm_stdGaussian_ge (E := EuclideanSpace ℝ (Fin M))

/-- Specialization of `integral_norm_stdGaussian_le` to `EuclideanSpace ℝ (Fin M)`. -/
theorem integral_norm_stdGaussian_fin_le (M : ℕ) :
    ∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _ ≤ √(M : ℝ) := by
  simpa only [finrank_euclideanSpace_fin] using
    PaperLib.ProbabilityTheory.integral_norm_stdGaussian_le (E := EuclideanSpace ℝ (Fin M))

end GaussianNormMoments

/-! ### 3. Coordinate-Support Gaussian Width Bound -/

section CoordinateSupportWidth

/-- **Coordinate-support Gaussian width bound.** If every vector `u ∈ U` in
`EuclideanSpace ℝ (Fin N)` has `‖u‖ ≤ 1` and vanishes outside a coordinate subset
`S : Finset (Fin N)`, then `ω(U) ≤ ∫ h : EuclideanSpace ℝ S, ‖h‖ ∂stdGaussian _`, i.e. at most the
chi mean `a_{|S|}`. -/
theorem gaussianWidthSet_support_le {N : ℕ} (U : Set (EuclideanSpace ℝ (Fin N)))
    (S : Finset (Fin N)) (hU : ∀ u ∈ U, ‖u‖ ≤ 1 ∧ ∀ j ∉ S, u j = 0) :
    gaussianWidthSet U ≤ ∫ h : EuclideanSpace ℝ S, ‖h‖ ∂stdGaussian _ := by
  by_cases hUne : U.Nonempty
  · have hUbdd : Bornology.IsBounded U :=
      Metric.isBounded_closedBall.subset fun u hu ↦ mem_closedBall_zero_iff.mpr (hU u hu).1
    let proj : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ S :=
      fun g ↦ WithLp.toLp 2 fun j : S ↦ g j.val
    have hproj_cont : Continuous proj :=
      (PiLp.continuous_toLp 2 (fun _ : S ↦ ℝ)).comp
        (continuous_pi fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j.val))
    have hmp : MeasurePreserving proj (stdGaussian (EuclideanSpace ℝ (Fin N)))
        (stdGaussian (EuclideanSpace ℝ S)) := by
      refine ⟨hproj_cont.measurable, ?_⟩
      rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
        Measure.map_map hproj_cont.measurable (WithLp.measurable_toLp 2 _)]
      let restrictFn : (Fin N → ℝ) → (S → ℝ) := fun x j ↦ x j.val
      have hcomp : proj ∘ WithLp.toLp 2 = WithLp.toLp 2 ∘ restrictFn := rfl
      rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _)
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)]
      congr 1
      let e : S ⊕ {j : Fin N // j ∉ S} ≃ Fin N := Equiv.sumCompl (· ∈ S)
      have hsplit := (measurePreserving_sumPiEquivProdPi (fun _ : S ⊕ {j : Fin N // j ∉ S} ↦
        gaussianReal 0 1)).comp ((measurePreserving_piCongrLeft (fun _ : Fin N ↦
        gaussianReal 0 1) e).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e))
      have hfst := measurePreserving_fst.comp hsplit
      have hfn_eq : restrictFn =
          Prod.fst ∘ ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ) ∘
            ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).symm := by
        funext x j; rfl
      rw [hfn_eq]
      exact hfst.map_eq
    have hpt (g : EuclideanSpace ℝ (Fin N)) :
        sSup ((fun u ↦ ⟪g, u⟫) '' U) ≤ ‖proj g‖ := by
      refine csSup_le (Set.Nonempty.image (fun u ↦ ⟪g, u⟫) hUne) ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hu_norm, hu_supp⟩ := hU u hu
      have hsum : ⟪g, u⟫ = ∑ j : S, g j.val * u j.val := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hjS ↦ by simp [hu_supp j hjS]),
          ← Finset.sum_coe_sort S fun j ↦ u.ofLp j * g.ofLp j]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      let uS : EuclideanSpace ℝ S := WithLp.toLp 2 fun j : S ↦ u j.val
      have huS_norm : ‖uS‖ ≤ 1 := by
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
        calc ∑ j : S, (u j.val) ^ 2 = ∑ j ∈ S, (u j) ^ 2 :=
              (Finset.sum_coe_sort S fun j ↦ (u j) ^ 2)
          _ ≤ ∑ j : Fin N, (u j) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
          _ = ‖u‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq u).symm
          _ ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg u) hu_norm 2
      have hinner : ∑ j : S, g j.val * u j.val = ⟪proj g, uS⟫ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [proj, uS, mul_comm]
      dsimp only
      rw [hsum, hinner]
      exact (real_inner_le_norm (proj g) uS).trans (mul_le_of_le_one_right (norm_nonneg _) huS_norm)
    have hproj_int : Integrable (fun g : EuclideanSpace ℝ (Fin N) ↦ ‖proj g‖)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
      (hmp.integrable_comp continuous_norm.aestronglyMeasurable).mpr
        (integrable_norm_stdGaussian (E := EuclideanSpace ℝ S))
    calc gaussianWidthSet U
        ≤ ∫ g : EuclideanSpace ℝ (Fin N), ‖proj g‖ ∂stdGaussian _ :=
          integral_mono (integrable_sSup_inner_stdGaussian hUbdd) hproj_int hpt
      _ = ∫ h : EuclideanSpace ℝ S, ‖h‖ ∂stdGaussian _ := by
          rw [← hmp.map_eq, integral_map hproj_cont.measurable.aemeasurable
            continuous_norm.aestronglyMeasurable]
  · rw [Set.not_nonempty_iff_eq_empty.mp hUne, gaussianWidthSet_empty]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- **Coordinate-support square-root width bound:** if every vector `u ∈ U` in
`EuclideanSpace ℝ (Fin N)` has `‖u‖ ≤ 1` and vanishes outside `S : Finset (Fin N)`, then
`ω(U) ≤ √(S.card)`. -/
theorem gaussianWidthSet_support_le_sqrt_card {N : ℕ} (U : Set (EuclideanSpace ℝ (Fin N)))
    (S : Finset (Fin N)) (hU : ∀ u ∈ U, ‖u‖ ≤ 1 ∧ ∀ j ∉ S, u j = 0) :
    gaussianWidthSet U ≤ √(S.card : ℝ) := by
  refine (gaussianWidthSet_support_le U S hU).trans ?_
  exact (PaperLib.ProbabilityTheory.integral_norm_stdGaussian_le (E := EuclideanSpace ℝ S)).trans_eq
    (by rw [finrank_euclideanSpace, Fintype.card_coe])

end CoordinateSupportWidth

end ProbabilityTheory
