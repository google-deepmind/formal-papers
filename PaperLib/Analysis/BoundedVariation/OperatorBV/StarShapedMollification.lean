/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Star-Shaped Contracted Mollification in Operator BV Spaces

For a bounded or unbounded open domain `U ⊆ E` that is star-shaped with respect to an open ball
`ball x₀ r₀`, this module develops the affine contraction and mollification operator
`PaperLib.OperatorBV.starShapedMollify`, proving:

1. `PaperLib.OperatorBV.starShapedAffineScale` and
   `PaperLib.OperatorBV.closedBall_starShapedAffineScale_subset`: contracting `U` toward `x₀` by
   factor `λ ∈ (0, 1)` pushes `starShapedAffineScale x₀ λ x` away from `Uᶜ` by radius
   `(1 - λ) * r₀ / 2`.
2. `PaperLib.OperatorBV.starShapedMollify`, `PaperLib.OperatorBV.starShapedMollify_contDiff`, and
   `PaperLib.OperatorBV.memLp_starShapedMollify`: smooth `C^∞` and `L¹(U)` regularity of the
   contracted mollification of `u ∈ L¹(U; V)`.
3. `PaperLib.OperatorBV.firstOrderApply_starShapedMollify_setLIntegral_enorm_le`: uniform
   $\mathbb{A}$-variation bound `∫⁻_U ‖A(D) u_λ‖ₑ ≤ (λ / λ^d) * |A u|(U)`.
4. `PaperLib.OperatorBV.tendsto_lintegral_enorm_comp_starShapedAffineScale_sub`,
   `PaperLib.OperatorBV.tendsto_setLIntegral_enorm_starShapedMollify_sub`, and
   `PaperLib.OperatorBV.tendsto_toLp_starShapedMollify`: `L¹(U)` convergence as `λ → 1`.

All results use standard Lean axioms.

## Main definitions

* `PaperLib.OperatorBV.starShapedAffineScale`
* `PaperLib.OperatorBV.starShapedMollify`

## Main results

* `PaperLib.OperatorBV.closedBall_starShapedAffineScale_subset`
* `PaperLib.OperatorBV.starShapedMollify_contDiff`
* `PaperLib.OperatorBV.memLp_starShapedMollify`
* `PaperLib.OperatorBV.firstOrderApply_starShapedMollify_setLIntegral_enorm_le`
* `PaperLib.OperatorBV.tendsto_lintegral_enorm_comp_starShapedAffineScale_sub`
* `PaperLib.OperatorBV.tendsto_setLIntegral_enorm_starShapedMollify_sub`
* `PaperLib.OperatorBV.tendsto_toLp_starShapedMollify`

## References

* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Star-Shaped Affine Contraction -/

section AffineScale

/-- Affine contraction of `x` toward center `x₀` with scaling factor `lam`:
`starShapedAffineScale x₀ lam x = (1 - lam) • x₀ + lam • x`. -/
def starShapedAffineScale {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) (lam : ℝ)
    (x : E) : E :=
  (1 - lam) • x₀ + lam • x

/-- Definitional expansion of `starShapedAffineScale` as a function. -/
theorem starShapedAffineScale_def {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) (lam : ℝ) :
    starShapedAffineScale x₀ lam = fun x ↦ (1 - lam) • x₀ + lam • x := (rfl)

/-- Pointwise evaluation of `starShapedAffineScale`. -/
theorem starShapedAffineScale_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) (lam : ℝ)
    (x : E) : starShapedAffineScale x₀ lam x = (1 - lam) • x₀ + lam • x := (rfl)

private theorem starShapedAffineScale_eq_homothety {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : E) (lam : ℝ) (x : E) :
    starShapedAffineScale x₀ lam x = AffineMap.homothety x₀ lam x := by
  simp only [starShapedAffineScale_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

private theorem starShapedAffineScale_inv_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {lam : ℝ} (hlam : lam ≠ 0) (x : E) :
    starShapedAffineScale x₀ lam⁻¹ (starShapedAffineScale x₀ lam x) = x := by
  have h0 : (1 - lam⁻¹) + lam⁻¹ * (1 - lam) = 0 := by
    field_simp [hlam]
    ring
  calc starShapedAffineScale x₀ lam⁻¹ (starShapedAffineScale x₀ lam x)
      = ((1 - lam⁻¹) + lam⁻¹ * (1 - lam)) • x₀ + (lam⁻¹ * lam) • x := by
        simp only [starShapedAffineScale_apply]
        module
    _ = x := by rw [h0, zero_smul, zero_add, inv_mul_cancel₀ hlam, one_smul]

private theorem starShapedAffineScale_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Injective (starShapedAffineScale x₀ lam) := by
  intro x y hxy
  have h := congrArg (starShapedAffineScale x₀ lam⁻¹) hxy
  simpa only [starShapedAffineScale_inv_cancel x₀ hlam] using h

private theorem image_starShapedAffineScale {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {lam : ℝ} (hlam : lam ≠ 0) (s : Set E) :
    starShapedAffineScale x₀ lam '' s = starShapedAffineScale x₀ lam⁻¹ ⁻¹' s := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_preimage, starShapedAffineScale_inv_cancel x₀ hlam] using hx
  · intro hz
    refine ⟨starShapedAffineScale x₀ lam⁻¹ z, hz, ?_⟩
    simpa only [inv_inv] using starShapedAffineScale_inv_cancel x₀ (inv_ne_zero hlam) z

private theorem isOpen_image_starShapedAffineScale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : E) {lam : ℝ} (hlam : lam ≠ 0) {s : Set E} (hs : IsOpen s) :
    IsOpen (starShapedAffineScale x₀ lam '' s) := by
  rw [image_starShapedAffineScale x₀ hlam]
  exact hs.preimage (by rw [starShapedAffineScale_def]; fun_prop)

private theorem quasiMeasurePreserving_starShapedAffineScale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) {lam : ℝ} (hlam : lam ≠ 0) :
    MeasureTheory.QuasiMeasurePreserving (starShapedAffineScale x₀ lam) μ μ := by
  have h1 : MeasureTheory.QuasiMeasurePreserving (fun y : E ↦ (1 - lam) • x₀ + y) μ μ :=
    (MeasureTheory.measurePreserving_add_left μ ((1 - lam) • x₀)).quasiMeasurePreserving
  have h2 : MeasureTheory.QuasiMeasurePreserving (fun x : E ↦ lam • x) μ μ := by
    refine ⟨(continuous_const_smul lam).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul μ hlam]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hcomp : starShapedAffineScale x₀ lam =
      (fun y : E ↦ (1 - lam) • x₀ + y) ∘ (fun x : E ↦ lam • x) := rfl
  rw [hcomp]
  exact h1.comp h2

/-- If `U` is star-shaped with respect to `ball x₀ r₀`, then for any `lam ∈ (0, 1)` and `x ∈ U`,
the closed ball of radius `(1 - lam) * r₀ / 2` centered at `starShapedAffineScale x₀ lam x` lies
inside `U`. -/
theorem closedBall_starShapedAffineScale_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {x₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hstar : ∀ y ∈ Metric.ball x₀ r₀, ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • y + t • x ∈ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {x : E} (hx : x ∈ U) :
    Metric.closedBall (starShapedAffineScale x₀ lam x) ((1 - lam) * r₀ / 2) ⊆ U := by
  intro z hz
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam.2
  set y : E := x₀ + (1 - lam)⁻¹ • (z - starShapedAffineScale x₀ lam x)
  have hy_ball : y ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = (1 - lam)⁻¹ •
        (z - starShapedAffineScale x₀ lam x) by simp [y]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1)]
    have hz' : ‖z - starShapedAffineScale x₀ lam x‖ ≤ (1 - lam) * r₀ / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    calc (1 - lam)⁻¹ * ‖z - starShapedAffineScale x₀ lam x‖
        ≤ (1 - lam)⁻¹ * ((1 - lam) * r₀ / 2) := mul_le_mul_of_nonneg_left hz' (inv_pos.mpr h1).le
      _ = r₀ / 2 := by field_simp [h1.ne']
      _ < r₀ := half_lt_self hr₀
  have hcomb : (1 - lam) • y + lam • x = z := by
    simp only [y, starShapedAffineScale_apply, smul_add, smul_smul, mul_inv_cancel₀ h1.ne',
      one_smul]
    abel
  rw [← hcomb]
  exact hstar y hy_ball x hx lam ⟨hlam.1.le, hlam.2.le⟩

end AffineScale

/-! ### Section 2: Star-Shaped Contracted Mollification -/

section StarMollify

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Contracted mollification on a star-shaped open set `U`: convolve `(U : Set E).indicator u`
with a normalized smooth bump supported in `closedBall 0 ((1 - lam) * r₀ / 2)` and compose with
`starShapedAffineScale x₀ lam`. -/
def starShapedMollify (μ : Measure E) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (U : Opens E) (u : E → V) (x : E) : V :=
  let ε : ℝ := (1 - lam) * r₀ / 2
  let φ : ContDiffBump (0 : E) :=
    ⟨ε / 2, ε, div_pos (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos) two_pos,
      half_lt_self (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos)⟩
  (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((U : Set E).indicator u))
    (starShapedAffineScale x₀ lam x)

/-- Definitional expansion of `starShapedMollify`. -/
theorem starShapedMollify_def (μ : Measure E) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (U : Opens E) (u : E → V) :
    starShapedMollify μ x₀ hr₀ hlam U u = fun x ↦
      let ε : ℝ := (1 - lam) * r₀ / 2
      let φ : ContDiffBump (0 : E) :=
        ⟨ε / 2, ε, div_pos (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos) two_pos,
          half_lt_self (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos)⟩
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((U : Set E).indicator u))
        (starShapedAffineScale x₀ lam x) := (rfl)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- For any `u ∈ L¹(U; V)`, `starShapedMollify μ x₀ hr₀ hlam U u` is `C^∞` on `E`. -/
theorem starShapedMollify_contDiff {μ : Measure E} [μ.IsAddHaarMeasure]
    (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (U : Opens E) {u : E → V} (hu : IntegrableOn u (U : Set E) μ) :
    ContDiff ℝ ∞ (starShapedMollify μ x₀ hr₀ hlam U u) := by
  rw [starShapedMollify_def]
  set ε : ℝ := (1 - lam) * r₀ / 2
  set φ : ContDiffBump (0 : E) :=
    ⟨ε / 2, ε, div_pos (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos) two_pos,
      half_lt_self (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos)⟩
  have hu_ind : Integrable ((U : Set E).indicator u) μ :=
    hu.integrable_indicator U.isOpen.measurableSet
  have hconv : ContDiff ℝ (⊤ : ℕ∞)
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((U : Set E).indicator u)) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hu_ind.locallyIntegrable
  have haff : ContDiff ℝ ∞ (starShapedAffineScale x₀ lam) := by
    simp_rw [starShapedAffineScale_def]
    exact contDiff_const.add (contDiff_const.smul contDiff_id)
  exact hconv.comp haff

/-- For any `u ∈ L¹(U; V)`, `starShapedMollify μ x₀ hr₀ hlam U u` lies in `L¹(U; V)`. -/
theorem memLp_starShapedMollify {μ : Measure E} [μ.IsAddHaarMeasure]
    (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (U : Opens E) {u : E → V} (hu : IntegrableOn u (U : Set E) μ) :
    MemLp (starShapedMollify μ x₀ hr₀ hlam U u) 1 (μ.restrict (U : Set E)) := by
  have hcont : Continuous (starShapedMollify μ x₀ hr₀ hlam U u) :=
    (starShapedMollify_contDiff x₀ hr₀ hlam U hu).continuous
  rw [starShapedMollify_def]
  set ε : ℝ := (1 - lam) * r₀ / 2
  set φ : ContDiffBump (0 : E) :=
    ⟨ε / 2, ε, div_pos (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos) two_pos,
      half_lt_self (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos)⟩
  set v : E → V := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((U : Set E).indicator u)
  have hv : Integrable v μ :=
    φ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (hu.integrable_indicator U.isOpen.measurableSet)
  refine memLp_one_iff_integrable.mpr ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x in (U : Set E), ‖v (starShapedAffineScale x₀ lam x)‖ₑ ∂μ
      ≤ ∫⁻ x, ‖v (starShapedAffineScale x₀ lam x)‖ₑ ∂μ :=
        (lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ _)
    _ = ∫⁻ x, ‖v (AffineMap.homothety x₀ lam x)‖ₑ ∂μ := by
        simp_rw [starShapedAffineScale_eq_homothety]
    _ = ENNReal.ofReal |(lam ^ Module.finrank ℝ E)⁻¹| * ∫⁻ y, ‖v y‖ₑ ∂μ :=
        Measure.lintegral_comp_homothety μ (fun y ↦ ‖v y‖ₑ) x₀ hlam.1.ne'
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2

end StarMollify

/-! ### Section 3: Uniform $\mathbb{A}$-Variation Bound -/

section VariationBound

private theorem firstOrderApply_comp_starShapedAffineScale
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : E →L[ℝ] (V →L[ℝ] W)) (v : E → V) (x₀ : E) (lam : ℝ) (x : E) :
    firstOrderApply A (fun y ↦ v (starShapedAffineScale x₀ lam y)) x =
      lam • firstOrderApply A v (starShapedAffineScale x₀ lam x) := by
  simp_rw [firstOrderApply_def, starShapedAffineScale_apply, TauCeti.fderiv_comp_add_smul,
    smul_apply, map_smul, Finset.smul_sum]

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniform $\mathbb{A}$-variation bound for contracted mollification.** On a domain `U`
star-shaped with respect to `ball x₀ r₀`, the `A`-variation of `starShapedMollify μ x₀ hr₀ hlam U u`
on `U` is bounded by `(lam / lam ^ d) * aTotalVariationOn A μ U u`. -/
theorem firstOrderApply_starShapedMollify_setLIntegral_enorm_le {μ : Measure E}
    [μ.IsAddHaarMeasure] (A : E →L[ℝ] (V →L[ℝ] W)) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (U : Opens E)
    (hstar : ∀ y ∈ Metric.ball x₀ r₀, ∀ x ∈ (U : Set E), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • y + t • x ∈ (U : Set E))
    {u : E → V} (hu : IntegrableOn u (U : Set E) μ) :
    ∫⁻ x in (U : Set E),
        ‖firstOrderApply A (starShapedMollify μ x₀ hr₀ hlam U u) x‖ₑ ∂μ ≤
      ENNReal.ofReal (lam / lam ^ Module.finrank ℝ E) * aTotalVariationOn A μ U u := by
  set ε : ℝ := (1 - lam) * r₀ / 2
  set φ : ContDiffBump (0 : E) :=
    ⟨ε / 2, ε, div_pos (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos) two_pos,
      half_lt_self (div_pos (mul_pos (sub_pos.mpr hlam.2) hr₀) two_pos)⟩
  set v : E → V := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((U : Set E).indicator u)
  have hu_ind : Integrable ((U : Set E).indicator u) μ :=
    hu.integrable_indicator U.isOpen.measurableSet
  have hv_infty : ContDiff ℝ ∞ v :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hu_ind.locallyIntegrable
  have hv_smooth : ContDiff ℝ 1 v := hv_infty.of_le (by simp)
  let W_open : Opens E :=
    ⟨starShapedAffineScale x₀ lam '' (U : Set E),
      isOpen_image_starShapedAffineScale x₀ hlam.1.ne' U.isOpen⟩
  have hW_ball : ∀ y ∈ (W_open : Set E), Metric.closedBall y φ.rOut ⊆ (U : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    exact closedBall_starShapedAffineScale_subset hr₀ hstar hlam hx
  have hchain (x : E) :
      ‖firstOrderApply A (starShapedMollify μ x₀ hr₀ hlam U u) x‖ₑ =
        ENNReal.ofReal lam * ‖firstOrderApply A v (starShapedAffineScale x₀ lam x)‖ₑ := by
    have hcomp : starShapedMollify μ x₀ hr₀ hlam U u = fun y ↦ v (starShapedAffineScale x₀ lam y) :=
      starShapedMollify_def μ x₀ hr₀ hlam U u
    rw [hcomp, firstOrderApply_comp_starShapedAffineScale, eNorm_smul,
      Real.eNorm_of_nonneg hlam.1.le]
  have hind : (fun x ↦ (U : Set E).indicator
      (fun z ↦ ‖firstOrderApply A v (starShapedAffineScale x₀ lam z)‖ₑ) x) =
      fun x ↦ (W_open : Set E).indicator (fun y ↦ ‖firstOrderApply A v y‖ₑ)
        (starShapedAffineScale x₀ lam x) := by
    funext x
    by_cases hx : x ∈ (U : Set E)
    · have hTx : starShapedAffineScale x₀ lam x ∈ (W_open : Set E) := ⟨x, hx, rfl⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hTx]
    · have hTx : starShapedAffineScale x₀ lam x ∉ (W_open : Set E) := by
        rintro ⟨z, hz, hzx⟩
        exact hx (starShapedAffineScale_injective x₀ hlam.1.ne' hzx ▸ hz)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hTx]
  have hscale : ∫⁻ x in (U : Set E),
      ‖firstOrderApply A (starShapedMollify μ x₀ hr₀ hlam U u) x‖ₑ ∂μ =
      ENNReal.ofReal (lam / lam ^ Module.finrank ℝ E) *
        ∫⁻ y in (W_open : Set E), ‖firstOrderApply A v y‖ₑ ∂μ := by
    simp_rw [hchain]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator U.isOpen.measurableSet, hind]
    simp_rw [starShapedAffineScale_eq_homothety]
    rw [Measure.lintegral_comp_homothety μ
      (Set.indicator (W_open : Set E) fun y ↦ ‖firstOrderApply A v y‖ₑ) x₀ hlam.1.ne',
      lintegral_indicator W_open.isOpen.measurableSet, ← mul_assoc,
      abs_of_pos (inv_pos.mpr (pow_pos hlam.1 _)),
      ← ENNReal.ofReal_mul hlam.1.le, ← div_eq_mul_inv]
  have hae : (U : Set E).indicator u =ᵐ[μ.restrict (U : Set E)] u :=
    (ae_restrict_mem U.isOpen.measurableSet).mono fun _ hx ↦ Set.indicator_of_mem hx u
  rw [hscale, ← hv_smooth.aTotalVariationOn_eq_setLIntegral_enorm (A := A) (μ := μ) (Ω := W_open)]
  gcongr
  calc aTotalVariationOn A μ W_open v
      ≤ aTotalVariationOn A μ U ((U : Set E).indicator u) :=
        φ.aTotalVariationOn_normed_convolution_le (hu_ind.locallyIntegrable.locallyIntegrableOn _)
          hW_ball
    _ = aTotalVariationOn A μ U u := aTotalVariationOn_congr_ae hae

end VariationBound

/-! ### Section 4: `L¹(U)` Convergence as `lam → 1` -/

section Convergence

section AffineConvergence

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem tendsto_lintegral_enorm_comp_starShapedAffineScale_sub_of_continuous
    {μ : Measure E} [μ.IsAddHaarMeasure] (x₀ : E) {g : E → V} (hg : Continuous g)
    (hgc : HasCompactSupport g) {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlim : Tendsto lam atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖g (starShapedAffineScale x₀ (lam n) x) - g x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨R0, hR0⟩ := hgc.isCompact.isBounded.subset_closedBall x₀
  set R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR_sub : tsupport g ⊆ Metric.closedBall x₀ R :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  set bound : E → ℝ≥0∞ :=
    (Metric.closedBall x₀ (2 * R)).indicator fun _ ↦ ENNReal.ofReal (2 * M)
  have hbound_int : ∫⁻ x, bound x ∂μ ≠ ⊤ := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hF_meas (n : ℕ) :
      AEMeasurable (fun x ↦ ‖g (starShapedAffineScale x₀ (lam n) x) - g x‖ₑ) μ := by
    have hcont : Continuous fun x ↦ g (starShapedAffineScale x₀ (lam n) x) - g x :=
      (hg.comp (by rw [starShapedAffineScale_def]; fun_prop)).sub hg
    exact hcont.aestronglyMeasurable.eNorm
  have hF_bound (n : ℕ) :
      (fun x ↦ ‖g (starShapedAffineScale x₀ (lam n) x) - g x‖ₑ) ≤ᵐ[μ] bound := by
    refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall x₀ (2 * R)
    · dsimp only [bound]
      rw [Set.indicator_of_mem hx, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
      linarith [hM (starShapedAffineScale x₀ (lam n) x), hM x]
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hx]
      have hx_dist : 2 * R < dist x x₀ := by
        simpa only [Metric.mem_closedBall, not_le] using hx
      have hx1 : x ∉ tsupport g := fun hm ↦ by
        have := (Metric.mem_closedBall.mp (hR_sub hm)).trans_lt (by linarith : R < 2 * R)
        exact absurd this (not_lt_of_gt hx_dist)
      have hx2 : starShapedAffineScale x₀ (lam n) x ∉ tsupport g := fun hm ↦ by
        have h1 : dist (starShapedAffineScale x₀ (lam n) x) x₀ ≤ R := hR_sub hm
        have hdist : dist (starShapedAffineScale x₀ (lam n) x) x₀ = lam n * dist x x₀ := by
          rw [dist_eq_norm, dist_eq_norm,
            show starShapedAffineScale x₀ (lam n) x - x₀ = lam n • (x - x₀) by
              simp only [starShapedAffineScale_apply]; module,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(hlam n).1])]
        have hlow : R < lam n * dist x x₀ := by
          calc R = (1 / 2 : ℝ) * (2 * R) := by ring
            _ < lam n * (2 * R) := mul_lt_mul_of_pos_right (hlam n).1 (by positivity)
            _ < lam n * dist x x₀ := mul_lt_mul_of_pos_left hx_dist (by linarith [(hlam n).1])
        linarith
      rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2,
        sub_self, eNorm_zero]
  have hF_lim : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ ‖g (starShapedAffineScale x₀ (lam n) x) - g x‖ₑ) atTop (𝓝 0) := by
    refine .of_forall fun x ↦ ?_
    have hT : Tendsto (fun n ↦ starShapedAffineScale x₀ (lam n) x) atTop (𝓝 x) := by
      have h_eq : (1 - (1 : ℝ)) • x₀ + (1 : ℝ) • x = x := by simp
      have h_lim :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).smul_const x₀).add (hlim.smul_const x)
      simpa only [starShapedAffineScale_apply, h_eq] using h_lim
    have hgT : Tendsto (fun n ↦ g (starShapedAffineScale x₀ (lam n) x) - g x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        (hg.continuousAt.tendsto.comp hT).sub_const (g x)
    simpa only [eNorm_zero] using hgT.eNorm
  simpa only [lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence' bound hF_meas hF_bound hbound_int hF_lim

/-- **Affine contraction `L¹` continuity.** For any integrable `f : E → V` and sequence
`lam n ∈ (1/2, 1)` converging to `1`, `f ∘ starShapedAffineScale x₀ (lam n) → f` in `L¹(μ)`. -/
theorem tendsto_lintegral_enorm_comp_starShapedAffineScale_sub {μ : Measure E}
    [μ.IsAddHaarMeasure] (x₀ : E) {f : E → V} (hf : Integrable f μ)
    {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlim : Tendsto lam atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖f (starShapedAffineScale x₀ (lam n) x) - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  set C : ℝ≥0∞ := ENNReal.ofReal (2 ^ Module.finrank ℝ E) + 1
  have hC_ne_top : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  set δ : ℝ≥0∞ := min 1 (ε / (C + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (ENNReal.div_pos hε.ne' (ENNReal.add_ne_top.mpr
    ⟨hC_ne_top, ENNReal.one_ne_top⟩))
  obtain ⟨g, hgc, hfg, hg_cont, hg_int⟩ := hf.exists_hasCompactSupport_lintegral_sub_le hδ_pos.ne'
  have hg_lim := tendsto_lintegral_enorm_comp_starShapedAffineScale_sub_of_continuous
    (μ := μ) x₀ hg_cont hgc hlam hlim
  rw [ENNReal.tendsto_atTop_zero] at hg_lim
  obtain ⟨N, hN⟩ := hg_lim δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  set T : E → E := starShapedAffineScale x₀ (lam n)
  have hlam_pos : 0 < lam n := by linarith [(hlam n).1]
  have hqmp : MeasureTheory.QuasiMeasurePreserving T μ μ :=
    quasiMeasurePreserving_starShapedAffineScale μ x₀ hlam_pos.ne'
  have hm1 : AEMeasurable (fun x ↦ ‖f (T x) - g (T x)‖ₑ) μ :=
    ((hf.aestronglyMeasurable.sub hg_int.aestronglyMeasurable).comp_quasiMeasurePreserving
      hqmp).eNorm
  have hm2 : AEMeasurable (fun x ↦ ‖g (T x) - g x‖ₑ) μ :=
    ((hg_cont.comp (by simp_rw [T, starShapedAffineScale_def]; fun_prop)).sub
      hg_cont).aestronglyMeasurable.eNorm
  have htri (x : E) : ‖f (T x) - f x‖ₑ ≤
      ‖f (T x) - g (T x)‖ₑ + ‖g (T x) - g x‖ₑ + ‖f x - g x‖ₑ := by
    have h1 : ‖f (T x) - f x‖ₑ ≤ ‖f (T x) - g (T x)‖ₑ + ‖g (T x) - f x‖ₑ := by
      simpa only [sub_add_sub_cancel] using eNorm_add_le (f (T x) - g (T x)) (g (T x) - f x)
    have h2 : ‖g (T x) - f x‖ₑ ≤ ‖g (T x) - g x‖ₑ + ‖g x - f x‖ₑ := by
      simpa only [sub_add_sub_cancel] using eNorm_add_le (g (T x) - g x) (g x - f x)
    rw [eNorm_sub_rev (g x) (f x)] at h2
    rw [add_assoc]
    exact h1.trans (by gcongr)
  have hpow : |(lam n ^ Module.finrank ℝ E)⁻¹| ≤ (2 : ℝ) ^ Module.finrank ℝ E := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hlam_pos _)), ← inv_pow, ← one_div]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ hlam_pos]
    linarith [(hlam n).1]
  have hterm1 : ∫⁻ x, ‖f (T x) - g (T x)‖ₑ ∂μ ≤ ENNReal.ofReal (2 ^ Module.finrank ℝ E) * δ := by
    calc ∫⁻ x, ‖f (T x) - g (T x)‖ₑ ∂μ
        = ∫⁻ x, ‖f (AffineMap.homothety x₀ (lam n) x) -
            g (AffineMap.homothety x₀ (lam n) x)‖ₑ ∂μ := by
          simp_rw [T, starShapedAffineScale_eq_homothety]
      _ = ENNReal.ofReal |(lam n ^ Module.finrank ℝ E)⁻¹| * ∫⁻ y, ‖f y - g y‖ₑ ∂μ :=
          Measure.lintegral_comp_homothety μ (fun y ↦ ‖f y - g y‖ₑ) x₀ hlam_pos.ne'
      _ ≤ ENNReal.ofReal (2 ^ Module.finrank ℝ E) * δ :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hpow) hfg zero_le zero_le
  have hC_mul : (C + 1) * δ ≤ ε := by
    calc (C + 1) * δ ≤ (C + 1) * (ε / (C + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ ε := ENNReal.mul_div_le
  have hm12 : AEMeasurable (fun x ↦ ‖f (T x) - g (T x)‖ₑ + ‖g (T x) - g x‖ₑ) μ := hm1.add hm2
  calc ∫⁻ x, ‖f (T x) - f x‖ₑ ∂μ
      ≤ ∫⁻ x, (‖f (T x) - g (T x)‖ₑ + ‖g (T x) - g x‖ₑ + ‖f x - g x‖ₑ) ∂μ :=
        lintegral_mono htri
    _ = (∫⁻ x, ‖f (T x) - g (T x)‖ₑ ∂μ) + (∫⁻ x, ‖g (T x) - g x‖ₑ ∂μ) +
          (∫⁻ x, ‖f x - g x‖ₑ ∂μ) := by
        rw [lintegral_add_left' hm12, lintegral_add_left' hm1]
    _ ≤ ENNReal.ofReal (2 ^ Module.finrank ℝ E) * δ + δ + δ :=
        add_le_add (add_le_add hterm1 (hN n hn)) hfg
    _ = (C + 1) * δ := by
        simp only [C, add_mul, one_mul, add_assoc]
    _ ≤ ε := hC_mul

end AffineConvergence

section MollifyConvergence

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`L¹(U)` convergence of star-shaped contracted mollifications.** For `u ∈ L¹(U; V)` and
`lam n ∈ (1/2, 1)` converging to `1`, `starShapedMollify μ x₀ hr₀ _ U u → u` in `L¹(U)`. -/
theorem tendsto_setLIntegral_enorm_starShapedMollify_sub [CompleteSpace V] {μ : Measure E}
    [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (U : Opens E)
    {u : E → V} (hu : IntegrableOn u (U : Set E) μ) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Set.Ioo (1 / 2 : ℝ) 1) (hlim : Tendsto lam atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫⁻ x in (U : Set E),
        ‖starShapedMollify μ x₀ hr₀ ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u x - u x‖ₑ ∂μ)
      atTop (𝓝 0) := by
  set u₀ : E → V := (U : Set E).indicator u
  have hu₀ : Integrable u₀ μ := hu.integrable_indicator U.isOpen.measurableSet
  let φ : ℕ → ContDiffBump (0 : E) := fun n ↦
    let ε : ℝ := (1 - lam n) * r₀ / 2
    ⟨ε / 2, ε, div_pos (div_pos (mul_pos (sub_pos.mpr (hlam n).2) hr₀) two_pos) two_pos,
      half_lt_self (div_pos (mul_pos (sub_pos.mpr (hlam n).2) hr₀) two_pos)⟩
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    have h0 : ((1 - (1 : ℝ)) * r₀ / 2) = 0 := by ring
    simpa only [φ, h0] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul_const r₀).div_const 2
  have hconv : Tendsto (fun n ↦
      ∫⁻ y, ‖((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u₀) y - u₀ y‖ₑ ∂μ)
      atTop (𝓝 0) :=
    TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hφ hu₀
  have hcomp := tendsto_lintegral_enorm_comp_starShapedAffineScale_sub x₀ hu₀ hlam hlim
  have hupper : Tendsto (fun n ↦ ENNReal.ofReal (2 ^ Module.finrank ℝ E) *
      (∫⁻ y, ‖((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u₀) y - u₀ y‖ₑ ∂μ) +
      ∫⁻ x, ‖u₀ (starShapedAffineScale x₀ (lam n) x) - u₀ x‖ₑ ∂μ) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 ^ Module.finrank ℝ E))
      hconv (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    simpa only [add_zero] using h1.add hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
  set T : E → E := starShapedAffineScale x₀ (lam n)
  set v : E → V := (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u₀
  have hlam_pos : 0 < lam n := by linarith [(hlam n).1]
  have hv_int : Integrable v μ :=
    (φ n).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu₀
  have hqmp : MeasureTheory.QuasiMeasurePreserving T μ μ :=
    quasiMeasurePreserving_starShapedAffineScale μ x₀ hlam_pos.ne'
  have hm1 : AEMeasurable (fun x ↦ ‖v (T x) - u₀ (T x)‖ₑ) μ :=
    ((hv_int.aestronglyMeasurable.sub hu₀.aestronglyMeasurable).comp_quasiMeasurePreserving
      hqmp).eNorm
  have hpow : |(lam n ^ Module.finrank ℝ E)⁻¹| ≤ (2 : ℝ) ^ Module.finrank ℝ E := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hlam_pos _)), ← inv_pow, ← one_div]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ hlam_pos]
    linarith [(hlam n).1]
  have hset : ∫⁻ x in (U : Set E),
      ‖starShapedMollify μ x₀ hr₀ ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u x - u x‖ₑ ∂μ =
      ∫⁻ x in (U : Set E), ‖v (T x) - u₀ x‖ₑ ∂μ := by
    refine setLIntegral_congr_fun U.isOpen.measurableSet fun x hx ↦ ?_
    have hsm : starShapedMollify μ x₀ hr₀ ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u x =
        v (T x) := rfl
    dsimp only [u₀]
    rw [hsm, Set.indicator_of_mem hx]
  calc ∫⁻ x in (U : Set E),
      ‖starShapedMollify μ x₀ hr₀ ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u x - u x‖ₑ ∂μ
      = ∫⁻ x in (U : Set E), ‖v (T x) - u₀ x‖ₑ ∂μ := hset
    _ ≤ ∫⁻ x, ‖v (T x) - u₀ x‖ₑ ∂μ :=
        (lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ _)
    _ ≤ ∫⁻ x, (‖v (T x) - u₀ (T x)‖ₑ + ‖u₀ (T x) - u₀ x‖ₑ) ∂μ :=
        lintegral_mono fun x ↦ by
          simpa only [sub_add_sub_cancel] using eNorm_add_le (v (T x) - u₀ (T x)) (u₀ (T x) - u₀ x)
    _ = (∫⁻ x, ‖v (T x) - u₀ (T x)‖ₑ ∂μ) + ∫⁻ x, ‖u₀ (T x) - u₀ x‖ₑ ∂μ :=
        lintegral_add_left' hm1 _
    _ ≤ ENNReal.ofReal (2 ^ Module.finrank ℝ E) * ∫⁻ y, ‖v y - u₀ y‖ₑ ∂μ +
          ∫⁻ x, ‖u₀ (T x) - u₀ x‖ₑ ∂μ := by
        gcongr
        calc ∫⁻ x, ‖v (T x) - u₀ (T x)‖ₑ ∂μ
            = ∫⁻ x, ‖v (AffineMap.homothety x₀ (lam n) x) -
                u₀ (AffineMap.homothety x₀ (lam n) x)‖ₑ ∂μ := by
              simp_rw [T, starShapedAffineScale_eq_homothety]
          _ = ENNReal.ofReal |(lam n ^ Module.finrank ℝ E)⁻¹| * ∫⁻ y, ‖v y - u₀ y‖ₑ ∂μ :=
              Measure.lintegral_comp_homothety μ (fun y ↦ ‖v y - u₀ y‖ₑ) x₀ hlam_pos.ne'
          _ ≤ ENNReal.ofReal (2 ^ Module.finrank ℝ E) * ∫⁻ y, ‖v y - u₀ y‖ₑ ∂μ := by gcongr

end MollifyConvergence

section LpConvergence

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E]

/-- **Convergence in `L¹(U; V)` for `BVA` elements.** For `u : BVA A μ U`, the `L¹(U)` classes of
the contracted mollifications `starShapedMollify` converge in `E →₁[μ.restrict U] V` to `u.toLp`. -/
theorem tendsto_toLp_starShapedMollify {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E}
    [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (U : Opens E) (u : BVA A μ U)
    {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlim : Tendsto lam atTop (𝓝 1)) :
    Tendsto (fun n ↦ (memLp_starShapedMollify x₀ hr₀
        ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u.integrableOn).toLp
        (starShapedMollify μ x₀ hr₀ ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u))
      atTop (𝓝 u.toLp) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hset := tendsto_setLIntegral_enorm_starShapedMollify_sub x₀ hr₀ U u.integrableOn hlam hlim
  refine hset.congr fun n ↦ ?_
  have hmem := memLp_starShapedMollify x₀ hr₀ ⟨by linarith [(hlam n).1], (hlam n).2⟩ U
    u.integrableOn
  have hae : (⇑(hmem.toLp (starShapedMollify μ x₀ hr₀
      ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u)) - ⇑u.toLp) =ᵐ[μ.restrict (U : Set E)]
      (starShapedMollify μ x₀ hr₀ ⟨by linarith [(hlam n).1], (hlam n).2⟩ U u - ⇑u.toLp) :=
    hmem.coeFn_toLp.mono fun x hx ↦ by
      simp only [Pi.sub_apply, hx]
  rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm
    (hmem.sub (memLp_one_iff_integrable.mpr u.integrableOn)).aestronglyMeasurable]
  rfl

end LpConvergence

end Convergence

/-! ### Section 5: Non-Vacuity Witness on `ball 0 1 ⊂ ℝ²` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `U = ball 0 1`, `u = id`,
and `lam n = 1 - 1 / (n + 3)`, exhibiting `C^∞` smoothness, the uniform Frobenius
`fullGradSymbol` total-variation bound, and `L¹` convergence. -/
private theorem starShapedMollify_unitBall2D_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] (E →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) _ (frobeniusEquiv2D : _ →L[ℝ] _)).comp
        (fullGradSymbol E E)
    let U : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let lam : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
    have hlam : ∀ n, lam n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
      ⟨by have h1 : (1 : ℝ) / ((n : ℝ) + 3) < 1 :=
            (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith,
       sub_lt_self 1 (one_div_pos.mpr (by positivity))⟩
    (∀ n, ContDiff ℝ ∞ (starShapedMollify volume (0 : E) one_pos (hlam n) U (id : E → E))) ∧
      (∀ n, ∫⁻ x in (U : Set E),
          ‖firstOrderApply A (starShapedMollify volume (0 : E) one_pos (hlam n) U (id : E → E))
            x‖ₑ ∂volume ≤
          ENNReal.ofReal (lam n / lam n ^ Module.finrank ℝ E) *
            aTotalVariationOn A volume U (id : E → E)) ∧
      Tendsto (fun n ↦ ∫⁻ x in (U : Set E),
          ‖starShapedMollify volume (0 : E) one_pos (hlam n) U (id : E → E) x - x‖ₑ ∂volume)
        atTop (𝓝 0) := by
  intro E A U lam hlam
  have hhalf : ∀ n, lam n ∈ Set.Ioo (1 / 2 : ℝ) 1 := fun n ↦ by
    refine ⟨?_, (hlam n).2⟩
    have hlt : 1 / ((n : ℝ) + 3) < 1 / 2 :=
      one_div_lt_one_div_of_lt two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hlim : Tendsto lam atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [lam, sub_zero] using tendsto_const_nhds.sub ht
  have hstar : ∀ y ∈ Metric.ball (0 : E) 1, ∀ x ∈ (U : Set E), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • y + t • x ∈ (U : Set E) := fun y hy x hx t ht ↦
    convex_ball (0 : E) 1 hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hu : IntegrableOn (id : E → E) (U : Set E) volume :=
    memBVA_fullGrad_id_unitBall2D.2.2.2.integrableOn
  refine ⟨fun n ↦ starShapedMollify_contDiff (0 : E) one_pos (hlam n) U hu,
    fun n ↦ firstOrderApply_starShapedMollify_setLIntegral_enorm_le A (0 : E) one_pos (hlam n)
      U hstar hu, ?_⟩
  simpa only [id_eq] using
    tendsto_setLIntegral_enorm_starShapedMollify_sub (0 : E) one_pos U hu hhalf hlim

end Witness

end PaperLib.OperatorBV
