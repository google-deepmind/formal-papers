/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.Homogeneous.Basic
public import PaperLib.Topology.ContinuousMap.Cocompact.Basic
public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
public import TauCeti.Analysis.Distribution.TestFunction.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.BoundedVariation.WeakConvergence
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional Derivatives in `C₀*` and Weak Convergence in `BV` and `DotBV`

This module represents the distributional directional derivatives of functions of bounded variation
as elements of the continuous dual `(C₀(↥Ω, ℝ))*` (and `(C₀(E, ℝ))*` on the whole space), and
develops weak convergence for both `TauCeti.BV` and `BoundedVariation.DotBV`.

## Main declarations

* `BoundedVariation.weakLineDerivDual`: for `u : E → ℝ` locally integrable on `Ω` with finite
  total variation, the continuous linear functional in `(C₀(↥Ω, ℝ))*` sending `ψ` to
  `∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u` (defaulting to `0`
  otherwise), with `_def`, `_apply`, `_apply_testFunction`, `_congr_ae`, `_linear_dir`,
  `norm_weakLineDerivDual_le`, and `totalVariationOn_le_sum_norm_weakLineDerivDual`.
* `BoundedVariation.dotBVWeakLineDerivDual`: whole-space counterpart in `(C₀(E, ℝ))*` via
  `Homeomorph.Set.univ E` and `ZeroAtInftyContinuousMap.compCLM`, with the corresponding API and
  scaling-translation identity `dotBVWeakLineDerivDual_scaleShift`.
* `TauCeti.BV.TendstoWeak`: weak convergence in `BV μ Ω` (`L¹_loc(Ω)` convergence plus pointwise
  convergence on `C₀(↥Ω, ℝ)`), with `BV.tendstoWeak_iff_forall_dir`,
  `BV.bddAbove_totalVariationOn_of_tendstoWeak`, `BV.tendstoWeak_of_tendsto_lintegral_of_bdd`, and
  `BV.totalVariationOn_le_liminf_of_tendstoWeak`.
* `BoundedVariation.DotBV.TendstoWeak`: weak convergence in `DotBV μ`, with basis-free
  equivalence, Banach–Steinhaus norm boundedness (`DotBV.bddAbove_norm_of_tendstoWeak`), `L¹_loc` +
  boundedness sufficiency (`DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd`), lower semicontinuity
  (`DotBV.norm_le_liminf_of_tendstoWeak`), closure under linear operations and `DotBV.scaleShift`,
  and the sliding-bump non-vacuity witness (`DotBV.exists_tendstoWeak_zero_const_norm_pos`).

## References

* Lin Zhao, *Cocompact imbedding theorem for functions of bounded variation into Lorentz
  spaces*, arXiv:2112.02327 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BoundedVariation

open MeasureTheory Metric Module Set TopologicalSpace Filter TauCeti TestFunction
open scoped ENNReal NNReal Topology ZeroAtInfty CompactlySupported Distributions
  RealInnerProductSpace

section WeakLineDerivDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u w : E → ℝ}

omit [BorelSpace E] in
private lemma locallyFinite_of_totalVariationOn_ne_top (htv : totalVariationOn μ Ω u ≠ ∞) :
    ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞ :=
  fun _ _ hKΩ ↦ ⟨Ω, hKΩ, htv⟩

/-- When `u` is locally integrable on `Ω` with finite total variation, its variation measure on
`Ω` is a finite measure. -/
theorem isFiniteMeasure_variationMeasure (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) : IsFiniteMeasure (variationMeasure μ Ω u) where
  measure_univ_lt_top := by
    rw [variationMeasure_univ hu (locallyFinite_of_totalVariationOn_ne_top htv)]; exact htv.lt_top

private lemma ae_norm_mul_inner_polarDensity_le (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (v : E) (ψ : C₀(↥Ω, ℝ)) :
    ∀ᵐ x ∂variationMeasure μ Ω u, ‖ψ x * ⟪v, polarDensity μ Ω u x⟫‖ ≤ ‖v‖ * ‖ψ‖ := by
  filter_upwards [ae_norm_polarDensity_eq_one hu
    (locallyFinite_of_totalVariationOn_ne_top htv)] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  have hψ : |ψ x| ≤ ‖ψ‖ := by
    simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm ψ x
  have hin : |⟪v, polarDensity μ Ω u x⟫| ≤ ‖v‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) v (polarDensity μ Ω u x)
    rwa [Real.norm_eq_abs, hx, mul_one] at h
  exact (mul_le_mul hψ hin (abs_nonneg _) (norm_nonneg ψ)).trans_eq (mul_comm _ _)

/-- When `u` is locally integrable on `Ω` with finite total variation, every `ψ : C₀(↥Ω, ℝ)` pairs
integrably with the directional polar density against `variationMeasure μ Ω u`. -/
theorem integrable_mul_inner_polarDensity (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (v : E) (ψ : C₀(↥Ω, ℝ)) :
    Integrable (fun x : Ω ↦ ψ x * ⟪v, polarDensity μ Ω u x⟫) (variationMeasure μ Ω u) := by
  have := isFiniteMeasure_variationMeasure hu htv
  have hinner : Measurable (fun x : Ω ↦ ⟪v, polarDensity μ Ω u x⟫) :=
    (continuous_const.inner continuous_id).measurable.comp measurable_polarDensity
  exact Integrable.of_bound
    ((map_continuous ψ).measurable.mul hinner).aestronglyMeasurable
    (‖v‖ * ‖ψ‖) (ae_norm_mul_inner_polarDensity_le hu htv v ψ)

/-- Bound on the pairing of `ψ : C₀(↥Ω, ℝ)` with the directional polar density. -/
theorem norm_integral_mul_inner_polarDensity_le (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (v : E) (ψ : C₀(↥Ω, ℝ)) :
    ‖∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u‖ ≤
      ‖v‖ * (totalVariationOn μ Ω u).toReal * ‖ψ‖ := by
  have := isFiniteMeasure_variationMeasure hu htv
  have hint := integrable_mul_inner_polarDensity hu htv v ψ
  have hle := integral_mono_ae hint.norm (integrable_const _)
    (ae_norm_mul_inner_polarDensity_le hu htv v ψ)
  refine (norm_integral_le_integral_norm _).trans (hle.trans_eq ?_)
  rw [integral_const, smul_eq_mul, measureReal_def,
    variationMeasure_univ hu (locallyFinite_of_totalVariationOn_ne_top htv)]
  ring

private lemma weakLineDerivDual_map_add (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (v : E) (ψ₁ ψ₂ : C₀(↥Ω, ℝ)) :
    ∫ x : Ω, (ψ₁ + ψ₂) x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u =
      (∫ x : Ω, ψ₁ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u) +
        ∫ x : Ω, ψ₂ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u := by
  simp_rw [add_apply, add_mul]
  exact integral_add (integrable_mul_inner_polarDensity hu htv v ψ₁)
    (integrable_mul_inner_polarDensity hu htv v ψ₂)

private lemma weakLineDerivDual_map_smul (v : E) (c : ℝ) (ψ : C₀(↥Ω, ℝ)) :
    ∫ x : Ω, (c • ψ) x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u =
      c • ∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u := by
  have hfun : (fun x : Ω ↦ (c • ψ) x * ⟪v, polarDensity μ Ω u x⟫) =
      fun x : Ω ↦ c * (ψ x * ⟪v, polarDensity μ Ω u x⟫) := by
    ext x; simp [smul_eq_mul, mul_assoc]
  rw [hfun, integral_const_mul, smul_eq_mul]

/-- The distributional directional derivative of `u` on `Ω` in direction `v`, viewed as a
continuous linear functional on `C₀(↥Ω, ℝ)`. When `u` is locally integrable on `Ω` with finite
total variation, it sends `ψ` to `∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u`;
otherwise it defaults to `0`. -/
def weakLineDerivDual (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (v : E) :
    StrongDual ℝ C₀(↥Ω, ℝ) :=
  @dite _ (LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞) (Classical.propDecidable _)
    (fun h ↦
      LinearMap.mkContinuous
        { toFun := fun ψ ↦ ∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u
          map_add' := fun ψ₁ ψ₂ ↦ weakLineDerivDual_map_add h.1 h.2 v ψ₁ ψ₂
          map_smul' := fun c ψ ↦ weakLineDerivDual_map_smul v c ψ }
        (‖v‖ * (totalVariationOn μ Ω u).toReal)
        (norm_integral_mul_inner_polarDensity_le h.1 h.2 v))
    (fun _ ↦ 0)

/-- Definitional characterization of `BoundedVariation.weakLineDerivDual` at any test function
`ψ : C₀(↥Ω, ℝ)`. -/
theorem weakLineDerivDual_def (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (v : E) (ψ : C₀(↥Ω, ℝ)) :
    weakLineDerivDual μ Ω u v ψ =
      @ite _ (LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞)
        (Classical.propDecidable _)
        (∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u) 0 := by
  by_cases h : LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞ <;>
    simp [weakLineDerivDual, h]

/-- Evaluation of `BoundedVariation.weakLineDerivDual` for a locally integrable function of
finite total variation on `Ω`. -/
theorem weakLineDerivDual_apply (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (v : E) (ψ : C₀(↥Ω, ℝ)) :
    weakLineDerivDual μ Ω u v ψ =
      ∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u := by
  rw [weakLineDerivDual_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hu, htv⟩)]

/-- Outside the domain of locally integrable functions of finite total variation on `Ω`,
`BoundedVariation.weakLineDerivDual` defaults to `0`. -/
theorem weakLineDerivDual_eq_zero_of_not
    (h : ¬ (LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞)) (v : E) :
    weakLineDerivDual μ Ω u v = 0 := by
  ext ψ; rw [weakLineDerivDual_def, ite_eq_right_of_eq_false _ _ (eq_false h), zero_apply]

/-- On a smooth compactly supported test function `φ : 𝓓(Ω, ℝ)` embedded in `C₀(↥Ω, ℝ)`,
`BoundedVariation.weakLineDerivDual` recovers the distributional directional derivative pairing
`-∫ x, lineDeriv ℝ (φ : E → ℝ) x v * u x ∂μ`. -/
theorem weakLineDerivDual_apply_testFunction (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (φ : 𝓓(Ω, ℝ)) (v : E) :
    weakLineDerivDual μ Ω u v
        (CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap) =
      -∫ x, lineDeriv ℝ (φ : E → ℝ) x v * u x ∂μ := by
  rw [weakLineDerivDual_apply hu htv]
  have hcoe : (fun x : Ω ↦
      (CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap) x *
        ⟪v, polarDensity μ Ω u x⟫) = fun x : Ω ↦ φ x * ⟪v, polarDensity μ Ω u x⟫ := by
    ext x
    rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply,
      TestFunction.toCompactlySupportedContinuousMap_apply]
  rw [hcoe, integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity
    hu (locallyFinite_of_totalVariationOn_ne_top htv) φ v, neg_neg]

/-- `BoundedVariation.weakLineDerivDual` depends only on the `μ`-almost-everywhere class of `u`
on `Ω`. -/
theorem weakLineDerivDual_congr_ae (h : u =ᵐ[μ.restrict Ω] w) (v : E) :
    weakLineDerivDual μ Ω u v = weakLineDerivDual μ Ω w v := by
  have hiff : (LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞) ↔
      (LocallyIntegrableOn w Ω μ ∧ totalVariationOn μ Ω w ≠ ∞) := by
    rw [locallyIntegrableOn_congr h, totalVariationOn_congr_ae h]
  by_cases hu : LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞
  · have hw := hiff.mp hu
    ext ψ
    rw [weakLineDerivDual_apply hu.1 hu.2, weakLineDerivDual_apply hw.1 hw.2]
    have hint : ∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u =
        ∫ x : Ω, ψ x * ⟪v, polarDensity μ Ω w x⟫ ∂variationMeasure μ Ω u :=
      integral_congr_ae ((polarDensity_congr_ae h).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hint, variationMeasure_congr_ae h]
  · rw [weakLineDerivDual_eq_zero_of_not hu, weakLineDerivDual_eq_zero_of_not (hiff.not.mp hu)]

/-- `BoundedVariation.weakLineDerivDual` vanishes in the zero direction. -/
@[simp]
theorem weakLineDerivDual_zero_dir (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    weakLineDerivDual μ Ω u 0 = 0 := by
  ext ψ
  by_cases hu : LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞
  · simp [weakLineDerivDual_apply hu.1 hu.2]
  · simp [weakLineDerivDual_eq_zero_of_not hu]

/-- `BoundedVariation.weakLineDerivDual` is additive in the direction vector `v`. -/
theorem weakLineDerivDual_add_dir (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (v₁ v₂ : E) :
    weakLineDerivDual μ Ω u (v₁ + v₂) =
      weakLineDerivDual μ Ω u v₁ + weakLineDerivDual μ Ω u v₂ := by
  ext ψ
  by_cases hu : LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞
  · rw [add_apply, weakLineDerivDual_apply hu.1 hu.2,
      weakLineDerivDual_apply hu.1 hu.2, weakLineDerivDual_apply hu.1 hu.2]
    simp_rw [inner_add_left, mul_add]
    exact integral_add (integrable_mul_inner_polarDensity hu.1 hu.2 v₁ ψ)
      (integrable_mul_inner_polarDensity hu.1 hu.2 v₂ ψ)
  · simp [weakLineDerivDual_eq_zero_of_not hu]

/-- `BoundedVariation.weakLineDerivDual` is homogeneous in the direction vector `v`. -/
theorem weakLineDerivDual_smul_dir (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (c : ℝ) (v : E) :
    weakLineDerivDual μ Ω u (c • v) = c • weakLineDerivDual μ Ω u v := by
  ext ψ
  by_cases hu : LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞
  · rw [smul_apply, smul_eq_mul, weakLineDerivDual_apply hu.1 hu.2,
      weakLineDerivDual_apply hu.1 hu.2]
    simp_rw [real_inner_smul_left, mul_left_comm (ψ _), integral_const_mul]
  · simp [weakLineDerivDual_eq_zero_of_not hu]

/-- `BoundedVariation.weakLineDerivDual` distributes over finite sums of direction vectors. -/
theorem weakLineDerivDual_sum_dir {κ : Type*} (μ : Measure E) (Ω : Opens E) (u : E → ℝ)
    (s : Finset κ) (v : κ → E) :
    weakLineDerivDual μ Ω u (∑ k ∈ s, v k) = ∑ k ∈ s, weakLineDerivDual μ Ω u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, weakLineDerivDual_add_dir, ih]

/-- `BoundedVariation.weakLineDerivDual` is `ℝ`-linear in the direction vector `v`. -/
theorem weakLineDerivDual_linear_dir (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    IsLinearMap ℝ (weakLineDerivDual μ Ω u) where
  map_add := weakLineDerivDual_add_dir μ Ω u
  map_smul := weakLineDerivDual_smul_dir μ Ω u

/-- Operator norm bound `‖weakLineDerivDual μ Ω u v‖ ≤ ‖v‖ * (totalVariationOn μ Ω u).toReal`. -/
theorem norm_weakLineDerivDual_le (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (v : E) :
    ‖weakLineDerivDual μ Ω u v‖ ≤ ‖v‖ * (totalVariationOn μ Ω u).toReal := by
  by_cases hu : LocallyIntegrableOn u Ω μ ∧ totalVariationOn μ Ω u ≠ ∞
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
    rw [weakLineDerivDual_apply hu.1 hu.2]
    exact norm_integral_mul_inner_polarDensity_le hu.1 hu.2 v ψ
  · rw [weakLineDerivDual_eq_zero_of_not hu, norm_zero]; positivity

/-- The total variation on `Ω` is controlled by the sum of the dual norms of
`weakLineDerivDual μ Ω u` along `stdOrthonormalBasis ℝ E`. -/
theorem totalVariationOn_le_sum_norm_weakLineDerivDual (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) :
    totalVariationOn μ Ω u ≤
      ∑ k : Fin (Module.finrank ℝ E),
        ENNReal.ofReal ‖weakLineDerivDual μ Ω u (stdOrthonormalBasis ℝ E k)‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  let ψ : Fin (Module.finrank ℝ E) → 𝓓(Ω, ℝ) :=
    fun k ↦ TestFunction.postcompCLM (innerSL ℝ (b k)) φ
  have hφ_sum : φ = ∑ k, TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b k))
      (ψ k) := by ext x; simp [ψ, b.sum_repr']
  have hdiv : ∀ x : E, divergenceCLM φ x = ∑ k, lineDeriv ℝ (ψ k : E → ℝ) x (b k) := fun x ↦ by
    conv_lhs => rw [hφ_sum]
    simp [TestFunction.lineDerivOp_apply]
  have hint : ∀ k, Integrable (fun x : E ↦ lineDeriv ℝ (ψ k : E → ℝ) x (b k) * u x) μ := fun k ↦ by
    have hcoe : (fun x : E ↦ lineDeriv ℝ (ψ k : E → ℝ) x (b k) * u x) =
        fun x : E ↦ ((lineDerivCLM ℝ (b k) (ψ k) : 𝓓(Ω, ℝ)) : E → ℝ) x • u x := by
      ext x; rw [TestFunction.coe_lineDerivCLM _ le_top, smul_eq_mul]
    rw [hcoe]
    exact (lineDerivCLM ℝ (b k) (ψ k) : 𝓓(Ω, ℝ)).integrable_smul hu
  have hpair : ∫ x, divergenceCLM φ x * u x ∂μ =
      ∑ k, -(weakLineDerivDual μ Ω u (b k)
        (CompactlySupportedContinuousMap.toZeroAtInfty
          (ψ k).toCompactlySupportedContinuousMap)) := by
    simp_rw [hdiv, Finset.sum_mul, integral_finsetSum _ fun k _ ↦ hint k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weakLineDerivDual_apply_testFunction hu htv (ψ k) (b k), neg_neg]
  have hnorm_ψ : ∀ k, ‖CompactlySupportedContinuousMap.toZeroAtInfty
      (ψ k).toCompactlySupportedContinuousMap‖ ≤ 1 := fun k ↦
    (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
      rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply,
        TestFunction.toCompactlySupportedContinuousMap_apply]
      have hval : (ψ k : E → ℝ) x = ⟪b k, φ x⟫ := by simp [ψ]
      rw [hval]
      calc ‖⟪b k, φ x⟫‖ ≤ ‖b k‖ * ‖φ x‖ := norm_inner_le_norm (𝕜 := ℝ) (b k) (φ x)
        _ = 1 * ‖φ x‖ := by rw [b.orthonormal.1 k]
        _ ≤ 1 := by simpa using hφ x
  have hle : ∫ x, divergenceCLM φ x * u x ∂μ ≤ ∑ k, ‖weakLineDerivDual μ Ω u (b k)‖ := by
    rw [hpair]
    refine (Real.le_norm_self _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [norm_neg]
    exact ((weakLineDerivDual μ Ω u (b k)).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hnorm_ψ k))
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq
    (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ norm_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Smooth compactly supported test functions on `Ω` embed with uniformly dense range into
`C₀(↥Ω, ℝ)`. -/
theorem denseRange_testFunction_toZeroAtInfty (Ω : Opens E) :
    DenseRange (fun φ : 𝓓(Ω, ℝ) ↦
      CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap) := by
  have := Ω.isOpen.locallyCompactSpace
  rw [Metric.denseRange_iff]
  intro ψ ε hε
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp
    (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := ↥Ω) (E := ℝ)) ψ (ε / 2)
    (half_pos hε)
  let gExt : E → ℝ := Function.extend Subtype.val g 0
  have hK : IsCompact (Subtype.val '' tsupport g) :=
    g.hasCompactSupport.isCompact.image continuous_subtypeVal
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen (Subtype.coe_image_subset _ _)
  obtain ⟨φ, -, hφ⟩ :=
    (g.hasCompactSupport.continuous_extend_zero Ω.isOpen g.continuous).exists_testFunction_dist_le
      hK (g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtypeVal) hδ hδΩ
      (half_pos hε)
  refine ⟨φ, ?_⟩
  have hdist1 : dist g.toZeroAtInfty
      (CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap) ≤
      ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    refine (ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_
    change dist (φ.toCompactlySupportedContinuousMap.toZeroAtInfty x) (g.toZeroAtInfty x) ≤ ε / 2
    rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply,
      CompactlySupportedContinuousMap.toZeroAtInfty_apply,
      TestFunction.toCompactlySupportedContinuousMap_apply,
      (Subtype.coe_injective.extend_apply g (0 : E → ℝ) x).symm]
    exact hφ x
  exact (dist_triangle _ g.toZeroAtInfty _).trans_lt (by linarith)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma dual_eq_of_eq_on_testFunction {Λ₁ Λ₂ : StrongDual ℝ C₀(↥Ω, ℝ)}
    (h : ∀ φ : 𝓓(Ω, ℝ),
      Λ₁ (CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap) =
        Λ₂ (CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap)) :
    Λ₁ = Λ₂ := by
  ext ψ
  exact congrFun ((denseRange_testFunction_toZeroAtInfty Ω).equalizer Λ₁.continuous Λ₂.continuous
    (funext h)) ψ

/-- Additivity of `BoundedVariation.weakLineDerivDual` in the function argument. -/
theorem weakLineDerivDual_add_fun {u₁ u₂ : E → ℝ} (hu₁ : LocallyIntegrableOn u₁ Ω μ)
    (htv₁ : totalVariationOn μ Ω u₁ ≠ ∞) (hu₂ : LocallyIntegrableOn u₂ Ω μ)
    (htv₂ : totalVariationOn μ Ω u₂ ≠ ∞) (v : E) :
    weakLineDerivDual μ Ω (u₁ + u₂) v =
      weakLineDerivDual μ Ω u₁ v + weakLineDerivDual μ Ω u₂ v := by
  have hu12 := hu₁.add hu₂
  have htv12 := ((totalVariationOn_add_le hu₁).trans_lt
    (ENNReal.add_lt_top.mpr ⟨htv₁.lt_top, htv₂.lt_top⟩)).ne
  refine dual_eq_of_eq_on_testFunction fun φ ↦ ?_
  rw [add_apply, weakLineDerivDual_apply_testFunction hu12 htv12,
    weakLineDerivDual_apply_testFunction hu₁ htv₁, weakLineDerivDual_apply_testFunction hu₂ htv₂]
  have hint : ∀ (f : E → ℝ), LocallyIntegrableOn f Ω μ →
      Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * f x) μ := fun f hf ↦ by
    have hcoe : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * f x) =
        fun x ↦ ((lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : E → ℝ) x • f x := by
      ext x; rw [TestFunction.coe_lineDerivCLM _ le_top, smul_eq_mul]
    rw [hcoe]; exact (lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul hf
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (hint u₁ hu₁) (hint u₂ hu₂), neg_add]

/-- Negation of the function argument negates `BoundedVariation.weakLineDerivDual`. -/
theorem weakLineDerivDual_neg_fun (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (v : E) :
    weakLineDerivDual μ Ω (-u) v = -weakLineDerivDual μ Ω u v := by
  refine dual_eq_of_eq_on_testFunction fun φ ↦ ?_
  rw [neg_apply, weakLineDerivDual_apply_testFunction hu.neg (by simpa using htv),
    weakLineDerivDual_apply_testFunction hu htv]
  simp [integral_neg]

/-- Subtraction of the function argument subtracts `BoundedVariation.weakLineDerivDual`. -/
theorem weakLineDerivDual_sub_fun {u₁ u₂ : E → ℝ} (hu₁ : LocallyIntegrableOn u₁ Ω μ)
    (htv₁ : totalVariationOn μ Ω u₁ ≠ ∞) (hu₂ : LocallyIntegrableOn u₂ Ω μ)
    (htv₂ : totalVariationOn μ Ω u₂ ≠ ∞) (v : E) :
    weakLineDerivDual μ Ω (u₁ - u₂) v =
      weakLineDerivDual μ Ω u₁ v - weakLineDerivDual μ Ω u₂ v := by
  rw [sub_eq_add_neg, sub_eq_add_neg,
    weakLineDerivDual_add_fun hu₁ htv₁ hu₂.neg (by simpa using htv₂),
    weakLineDerivDual_neg_fun hu₂ htv₂]

/-- Scalar multiplication of the function argument scales `BoundedVariation.weakLineDerivDual`. -/
theorem weakLineDerivDual_smul_fun (hu : LocallyIntegrableOn u Ω μ)
    (htv : totalVariationOn μ Ω u ≠ ∞) (c : ℝ) (v : E) :
    weakLineDerivDual μ Ω (c • u) v = c • weakLineDerivDual μ Ω u v := by
  have htvs : totalVariationOn μ Ω (c • u) ≠ ∞ := by
    rw [totalVariationOn_smul]; exact (ENNReal.mul_lt_top (by finiteness) htv.lt_top).ne
  refine dual_eq_of_eq_on_testFunction fun φ ↦ ?_
  rw [smul_apply, smul_eq_mul, weakLineDerivDual_apply_testFunction (hu.smul c) htvs,
    weakLineDerivDual_apply_testFunction hu htv]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, mul_neg]

end WeakLineDerivDual

section ScaleShiftHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine homeomorphism `z ↦ 2 ^ (-j) • z + y` on `E` corresponding to the inverse spatial
change of variables in `dotBVScaleShiftFun`. -/
def scaleShiftHomeomorph (j : ℤ) (y : E) : E ≃ₜ E :=
  (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-j)) (zpow_ne_zero _ two_ne_zero))).trans
    (Homeomorph.addRight y)

/-- Definitional unfolding of `BoundedVariation.scaleShiftHomeomorph`. -/
theorem scaleShiftHomeomorph_def (j : ℤ) (y : E) :
    scaleShiftHomeomorph j y =
      (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-j)) (zpow_ne_zero _ two_ne_zero))).trans
        (Homeomorph.addRight y) :=
  (rfl)

/-- Pointwise evaluation of `BoundedVariation.scaleShiftHomeomorph`. -/
@[simp, grind =]
theorem scaleShiftHomeomorph_apply (j : ℤ) (y z : E) :
    scaleShiftHomeomorph j y z = (2 : ℝ) ^ (-j) • z + y := by
  rw [scaleShiftHomeomorph_def]; rfl

end ScaleShiftHomeomorph

section DotBVWeakLineDerivDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {u w : E → ℝ}

/-- The whole-space distributional directional derivative of `u` in direction `v`, viewed directly
as a continuous linear functional in `(C₀(E, ℝ))*` via `Homeomorph.Set.univ E` and
`ZeroAtInftyContinuousMap.compCLM`. -/
def dotBVWeakLineDerivDual (μ : Measure E) (u : E → ℝ) (v : E) : StrongDual ℝ C₀(E, ℝ) :=
  (weakLineDerivDual μ ⊤ u v).comp
    (ZeroAtInftyContinuousMap.compCLM ℝ ℝ (Homeomorph.Set.univ E).toCocompactMap)

/-- Definitional formula for `BoundedVariation.dotBVWeakLineDerivDual`. -/
theorem dotBVWeakLineDerivDual_def (μ : Measure E) (u : E → ℝ) (v : E) :
    dotBVWeakLineDerivDual μ u v =
      (weakLineDerivDual μ ⊤ u v).comp
        (ZeroAtInftyContinuousMap.compCLM ℝ ℝ (Homeomorph.Set.univ E).toCocompactMap) :=
  (rfl)

/-- Unconditional relation between `BoundedVariation.dotBVWeakLineDerivDual` and
`BoundedVariation.weakLineDerivDual μ ⊤`. -/
theorem dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual (μ : Measure E) (u : E → ℝ) (v : E)
    (ψ : C₀(E, ℝ)) :
    dotBVWeakLineDerivDual μ u v ψ =
      weakLineDerivDual μ ⊤ u v (ψ.comp (Homeomorph.Set.univ E).toCocompactMap) :=
  (rfl)

/-- Evaluation of `BoundedVariation.dotBVWeakLineDerivDual` for a locally integrable function of
finite whole-space total variation. -/
theorem dotBVWeakLineDerivDual_apply (hu : LocallyIntegrable u μ)
    (htv : totalVariationOn μ ⊤ u ≠ ∞) (v : E) (ψ : C₀(E, ℝ)) :
    dotBVWeakLineDerivDual μ u v ψ =
      ∫ x : (⊤ : Opens E), ψ x * ⟪v, polarDensity μ ⊤ u x⟫ ∂variationMeasure μ ⊤ u := by
  rw [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual,
    weakLineDerivDual_apply (hu.locallyIntegrableOn _) htv]
  rfl

/-- Outside the domain of locally integrable functions of finite total variation on `E`,
`BoundedVariation.dotBVWeakLineDerivDual` defaults to `0`. -/
theorem dotBVWeakLineDerivDual_eq_zero_of_not
    (h : ¬ (LocallyIntegrable u μ ∧ totalVariationOn μ ⊤ u ≠ ∞)) (v : E) :
    dotBVWeakLineDerivDual μ u v = 0 := by
  have h' : ¬ (LocallyIntegrableOn u (⊤ : Opens E) μ ∧ totalVariationOn μ ⊤ u ≠ ∞) := by
    simpa [locallyIntegrableOn_univ] using h
  rw [dotBVWeakLineDerivDual_def, weakLineDerivDual_eq_zero_of_not h',
    ContinuousLinearMap.zero_comp]

/-- On a smooth compactly supported test function `φ : 𝓓(⊤, ℝ)` embedded in `C₀(E, ℝ)`,
`BoundedVariation.dotBVWeakLineDerivDual` recovers `-∫ x, lineDeriv ℝ (φ : E → ℝ) x v * u x ∂μ`. -/
theorem dotBVWeakLineDerivDual_apply_testFunction (hu : LocallyIntegrable u μ)
    (htv : totalVariationOn μ ⊤ u ≠ ∞) (φ : 𝓓(⊤, ℝ)) (v : E) :
    dotBVWeakLineDerivDual μ u v
        (CompactlySupportedContinuousMap.toZeroAtInfty
          ⟨⟨φ, φ.continuous⟩, φ.hasCompactSupport⟩) =
      -∫ x, lineDeriv ℝ (φ : E → ℝ) x v * u x ∂μ := by
  rw [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual]
  have hcomp :
      (CompactlySupportedContinuousMap.toZeroAtInfty
          ⟨⟨φ, φ.continuous⟩, φ.hasCompactSupport⟩).comp
        (Homeomorph.Set.univ E).toCocompactMap =
        CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap := by
    ext x
    rw [ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun, Function.comp_apply,
      CompactlySupportedContinuousMap.toZeroAtInfty_apply,
      CompactlySupportedContinuousMap.toZeroAtInfty_apply]
    exact (TestFunction.toCompactlySupportedContinuousMap_apply φ x).symm
  rw [hcomp]
  exact weakLineDerivDual_apply_testFunction (hu.locallyIntegrableOn _) htv φ v

/-- `BoundedVariation.dotBVWeakLineDerivDual` depends only on the `μ`-almost-everywhere class of
`u`. -/
theorem dotBVWeakLineDerivDual_congr_ae (h : u =ᵐ[μ] w) (v : E) :
    dotBVWeakLineDerivDual μ u v = dotBVWeakLineDerivDual μ w v := by
  rw [dotBVWeakLineDerivDual_def, dotBVWeakLineDerivDual_def,
    weakLineDerivDual_congr_ae (by simpa using h)]

/-- `BoundedVariation.dotBVWeakLineDerivDual` vanishes in the zero direction. -/
@[simp]
theorem dotBVWeakLineDerivDual_zero_dir (μ : Measure E) (u : E → ℝ) :
    dotBVWeakLineDerivDual μ u 0 = 0 := by
  ext ψ; simp [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual]

/-- `BoundedVariation.dotBVWeakLineDerivDual` is additive in the direction vector `v`. -/
theorem dotBVWeakLineDerivDual_add_dir (μ : Measure E) (u : E → ℝ) (v₁ v₂ : E) :
    dotBVWeakLineDerivDual μ u (v₁ + v₂) =
      dotBVWeakLineDerivDual μ u v₁ + dotBVWeakLineDerivDual μ u v₂ := by
  ext ψ; simp [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual, weakLineDerivDual_add_dir]

/-- `BoundedVariation.dotBVWeakLineDerivDual` is homogeneous in the direction vector `v`. -/
theorem dotBVWeakLineDerivDual_smul_dir (μ : Measure E) (u : E → ℝ) (c : ℝ) (v : E) :
    dotBVWeakLineDerivDual μ u (c • v) = c • dotBVWeakLineDerivDual μ u v := by
  ext ψ; simp [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual, weakLineDerivDual_smul_dir]

/-- `BoundedVariation.dotBVWeakLineDerivDual` distributes over finite sums of direction vectors. -/
theorem dotBVWeakLineDerivDual_sum_dir {κ : Type*} (μ : Measure E) (u : E → ℝ)
    (s : Finset κ) (v : κ → E) :
    dotBVWeakLineDerivDual μ u (∑ k ∈ s, v k) = ∑ k ∈ s, dotBVWeakLineDerivDual μ u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, dotBVWeakLineDerivDual_add_dir, ih]

/-- `BoundedVariation.dotBVWeakLineDerivDual` is `ℝ`-linear in the direction vector `v`. -/
theorem dotBVWeakLineDerivDual_linear_dir (μ : Measure E) (u : E → ℝ) :
    IsLinearMap ℝ (dotBVWeakLineDerivDual μ u) where
  map_add := dotBVWeakLineDerivDual_add_dir μ u
  map_smul := dotBVWeakLineDerivDual_smul_dir μ u

/-- The operator norm of `BoundedVariation.dotBVWeakLineDerivDual` equals that of
`BoundedVariation.weakLineDerivDual μ ⊤`. -/
theorem norm_dotBVWeakLineDerivDual_eq (μ : Measure E) (u : E → ℝ) (v : E) :
    ‖dotBVWeakLineDerivDual μ u v‖ = ‖weakLineDerivDual μ ⊤ u v‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
    rw [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual]
    exact ((weakLineDerivDual μ ⊤ u v).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (ZeroAtInftyContinuousMap.norm_comp_le ψ (Homeomorph.Set.univ E).toCocompactMap)
      (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ₀ ↦ ?_
    let ψ : C₀(E, ℝ) := ψ₀.comp (Homeomorph.Set.univ E).symm.toCocompactMap
    have hcomp : ψ.comp (Homeomorph.Set.univ E).toCocompactMap = ψ₀ := by
      ext x
      have hx : ((Homeomorph.Set.univ E).symm (x : E) : (⊤ : Opens E)) = x := by ext; simp
      change ψ₀ ((Homeomorph.Set.univ E).symm (x : E)) = ψ₀ x; rw [hx]
    calc ‖weakLineDerivDual μ ⊤ u v ψ₀‖
        = ‖dotBVWeakLineDerivDual μ u v ψ‖ := by
          rw [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual, hcomp]
      _ ≤ ‖dotBVWeakLineDerivDual μ u v‖ * ‖ψ‖ := (dotBVWeakLineDerivDual μ u v).le_opNorm ψ
      _ = ‖dotBVWeakLineDerivDual μ u v‖ * ‖ψ₀‖ := by
          rw [ZeroAtInftyContinuousMap.norm_comp_toCocompactMap ψ₀ (Homeomorph.Set.univ E).symm]

/-- Operator norm bound `‖dotBVWeakLineDerivDual μ u v‖ ≤ ‖v‖ * (totalVariationOn μ ⊤ u).toReal`. -/
theorem norm_dotBVWeakLineDerivDual_le (μ : Measure E) (u : E → ℝ) (v : E) :
    ‖dotBVWeakLineDerivDual μ u v‖ ≤ ‖v‖ * (totalVariationOn μ ⊤ u).toReal := by
  rw [norm_dotBVWeakLineDerivDual_eq]; exact norm_weakLineDerivDual_le μ ⊤ u v

/-- The whole-space total variation is controlled by the sum of the dual norms of
`dotBVWeakLineDerivDual μ u` along `stdOrthonormalBasis ℝ E`. -/
theorem totalVariationOn_le_sum_norm_dotBVWeakLineDerivDual (hu : LocallyIntegrable u μ)
    (htv : totalVariationOn μ ⊤ u ≠ ∞) :
    totalVariationOn μ ⊤ u ≤
      ∑ k : Fin (Module.finrank ℝ E),
        ENNReal.ofReal ‖dotBVWeakLineDerivDual μ u (stdOrthonormalBasis ℝ E k)‖ := by
  simpa only [norm_dotBVWeakLineDerivDual_eq] using
    totalVariationOn_le_sum_norm_weakLineDerivDual (hu.locallyIntegrableOn _) htv

/-- Additivity of `BoundedVariation.dotBVWeakLineDerivDual` in the function argument. -/
theorem dotBVWeakLineDerivDual_add_fun {u₁ u₂ : E → ℝ} (hu₁ : LocallyIntegrable u₁ μ)
    (htv₁ : totalVariationOn μ ⊤ u₁ ≠ ∞) (hu₂ : LocallyIntegrable u₂ μ)
    (htv₂ : totalVariationOn μ ⊤ u₂ ≠ ∞) (v : E) :
    dotBVWeakLineDerivDual μ (u₁ + u₂) v =
      dotBVWeakLineDerivDual μ u₁ v + dotBVWeakLineDerivDual μ u₂ v := by
  ext ψ
  simp only [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual, add_apply]
  rw [weakLineDerivDual_add_fun (hu₁.locallyIntegrableOn _) htv₁ (hu₂.locallyIntegrableOn _) htv₂,
    add_apply]

/-- Negation of the function argument negates `BoundedVariation.dotBVWeakLineDerivDual`. -/
theorem dotBVWeakLineDerivDual_neg_fun (hu : LocallyIntegrable u μ)
    (htv : totalVariationOn μ ⊤ u ≠ ∞) (v : E) :
    dotBVWeakLineDerivDual μ (-u) v = -dotBVWeakLineDerivDual μ u v := by
  ext ψ
  simp only [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual, neg_apply]
  rw [weakLineDerivDual_neg_fun (hu.locallyIntegrableOn _) htv, neg_apply]

/-- Subtraction of the function argument subtracts `BoundedVariation.dotBVWeakLineDerivDual`. -/
theorem dotBVWeakLineDerivDual_sub_fun {u₁ u₂ : E → ℝ} (hu₁ : LocallyIntegrable u₁ μ)
    (htv₁ : totalVariationOn μ ⊤ u₁ ≠ ∞) (hu₂ : LocallyIntegrable u₂ μ)
    (htv₂ : totalVariationOn μ ⊤ u₂ ≠ ∞) (v : E) :
    dotBVWeakLineDerivDual μ (u₁ - u₂) v =
      dotBVWeakLineDerivDual μ u₁ v - dotBVWeakLineDerivDual μ u₂ v := by
  ext ψ
  simp only [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual, sub_apply]
  rw [weakLineDerivDual_sub_fun (hu₁.locallyIntegrableOn _) htv₁ (hu₂.locallyIntegrableOn _) htv₂,
    sub_apply]

/-- Scalar multiplication of the function argument scales
`BoundedVariation.dotBVWeakLineDerivDual`. -/
theorem dotBVWeakLineDerivDual_smul_fun (hu : LocallyIntegrable u μ)
    (htv : totalVariationOn μ ⊤ u ≠ ∞) (c : ℝ) (v : E) :
    dotBVWeakLineDerivDual μ (c • u) v = c • dotBVWeakLineDerivDual μ u v := by
  ext ψ
  rw [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual,
    weakLineDerivDual_smul_fun (hu.locallyIntegrableOn _) htv c v, smul_apply, smul_apply,
    dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual]

omit [MeasurableSpace E] [BorelSpace E] μ in
private lemma denseRange_testFunction_top_toZeroAtInfty :
    DenseRange (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
      CompactlySupportedContinuousMap.toZeroAtInfty
        ⟨⟨φ, φ.continuous⟩, φ.hasCompactSupport⟩) := by
  let e : C₀(↥(⊤ : Opens E), ℝ) ≃ₜ C₀(E, ℝ) :=
    (ZeroAtInftyContinuousMap.congrLeft ℝ ℝ (Homeomorph.Set.univ E)).toHomeomorph
  have hfun :
      (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
        CompactlySupportedContinuousMap.toZeroAtInfty
          ⟨⟨φ, φ.continuous⟩, φ.hasCompactSupport⟩) =
      fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
        e (CompactlySupportedContinuousMap.toZeroAtInfty φ.toCompactlySupportedContinuousMap) := by
    ext φ x
    change φ x =
      (ZeroAtInftyContinuousMap.congrLeft ℝ ℝ (Homeomorph.Set.univ E)
        φ.toCompactlySupportedContinuousMap.toZeroAtInfty) x
    rw [ZeroAtInftyContinuousMap.congrLeft_apply,
      CompactlySupportedContinuousMap.toZeroAtInfty_apply,
      TestFunction.toCompactlySupportedContinuousMap_apply]; rfl
  rw [hfun]
  exact e.surjective.denseRange.comp (denseRange_testFunction_toZeroAtInfty (⊤ : Opens E))
    e.continuous

private lemma locallyIntegrable_dotBVScaleShiftFun [μ.IsAddHaarMeasure]
    (hu : LocallyIntegrable u μ) (j : ℤ) (y : E) :
    LocallyIntegrable (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) μ := by
  have h1 : LocallyIntegrable (fun x ↦ u ((2 : ℝ) ^ j • (x - y))) μ := by
    have hsm : LocallyIntegrable (fun z ↦ u ((2 : ℝ) ^ j • z)) μ :=
      locallyIntegrableOn_univ.mp ((hu.locallyIntegrableOn _).comp_smul_of_mapsTo
        (zpow_ne_zero j two_ne_zero) (mapsTo_univ _ _))
    simpa only [sub_eq_add_neg] using locallyIntegrableOn_univ.mp
      ((hsm.locallyIntegrableOn _).comp_add_right_of_mapsTo (mapsTo_univ _ _))
  exact (h1.smul ((2 : ℝ) ^ (((Module.finrank ℝ E : ℤ) - 1) * j))).congr
    (.of_forall fun x ↦ by simp [dotBVScaleShiftFun_apply])

private lemma integral_lineDeriv_mul_dotBVScaleShiftFun [μ.IsAddHaarMeasure]
    (u : E → ℝ) (j : ℤ) (y v : E) (φ φ' : 𝓓(⊤, ℝ))
    (hφ' : ∀ z, (φ' : E → ℝ) z = φ ((2 : ℝ) ^ (-j) • z + y)) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v * dotBVScaleShiftFun (Module.finrank ℝ E) j y u x ∂μ =
      ∫ z, lineDeriv ℝ (φ' : E → ℝ) z v * u z ∂μ := by
  set d := Module.finrank ℝ E
  set a : ℝ := (2 : ℝ) ^ (((d : ℤ) - 1) * j)
  set r : ℝ := (2 : ℝ) ^ j
  have hr_pos : 0 < r := by positivity
  have hderiv : ∀ z : E, lineDeriv ℝ (φ' : E → ℝ) z v =
      (2 : ℝ) ^ (-j) * lineDeriv ℝ (φ : E → ℝ) ((2 : ℝ) ^ (-j) • z + y) v := fun z ↦ by
    have hg : HasFDerivAt (fun w : E ↦ (2 : ℝ) ^ (-j) • w + y)
        ((2 : ℝ) ^ (-j) • ContinuousLinearMap.id ℝ E) z := by
      simpa using ((hasFDerivAt_id z).const_smul ((2 : ℝ) ^ (-j))).add_const y
    have hφ_at : HasFDerivAt (φ : E → ℝ) (fderiv ℝ (φ : E → ℝ) ((2 : ℝ) ^ (-j) • z + y))
        ((2 : ℝ) ^ (-j) • z + y) :=
      (φ.contDiff.differentiable (by simp) _).hasFDerivAt
    rw [show (φ' : E → ℝ) = (φ : E → ℝ) ∘ (fun w : E ↦ (2 : ℝ) ^ (-j) • w + y) from funext hφ',
      ((hφ_at.comp z hg).hasLineDerivAt v).lineDeriv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
      (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
  have hshift :
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x v * dotBVScaleShiftFun d j y u x ∂μ) =
        ∫ w, lineDeriv ℝ (φ : E → ℝ) (w + y) v * (a * u (r • w)) ∂μ := by
    simpa only [dotBVScaleShiftFun_apply, a, r, add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := μ)
        (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * (a * u (r • (x - y)))) y).symm
  have hscale :
      (∫ z, lineDeriv ℝ (φ : E → ℝ) (r⁻¹ • z + y) v * (a * u (r • (r⁻¹ • z))) ∂μ) =
        r ^ d * ∫ w, lineDeriv ℝ (φ : E → ℝ) (w + y) v * (a * u (r • w)) ∂μ := by
    simpa only [smul_eq_mul] using μ.integral_comp_inv_smul_of_nonneg
      (fun w ↦ lineDeriv ℝ (φ : E → ℝ) (w + y) v * (a * u (r • w))) hr_pos.le
  have hconst : (r ^ d)⁻¹ * (a * ((2 : ℝ) ^ (-j))⁻¹) = 1 := by
    have hrd : (r ^ d)⁻¹ = (2 : ℝ) ^ (-(j * (d : ℤ))) := by
      simp [r, ← zpow_natCast, ← zpow_mul, zpow_neg]
    have h2j : ((2 : ℝ) ^ (-j))⁻¹ = (2 : ℝ) ^ j := by rw [← zpow_neg, neg_neg]
    rw [hrd, h2j]
    calc (2 : ℝ) ^ (-(j * (d : ℤ))) * (a * (2 : ℝ) ^ j)
        = (2 : ℝ) ^ (-(j * (d : ℤ)) + (((d : ℤ) - 1) * j + j)) := by
          simp only [a]; rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      _ = (2 : ℝ) ^ (0 : ℤ) := by congr 1; ring
      _ = 1 := zpow_zero 2
  rw [hshift]
  calc ∫ w, lineDeriv ℝ (φ : E → ℝ) (w + y) v * (a * u (r • w)) ∂μ
      = (r ^ d)⁻¹ *
          ∫ z, lineDeriv ℝ (φ : E → ℝ) (r⁻¹ • z + y) v * (a * u (r • (r⁻¹ • z))) ∂μ := by
        rw [hscale, inv_mul_cancel_left₀ (pow_ne_zero d hr_pos.ne')]
    _ = (r ^ d)⁻¹ *
          ∫ z, ((a * ((2 : ℝ) ^ (-j))⁻¹) * (lineDeriv ℝ (φ' : E → ℝ) z v * u z)) ∂μ := by
        congr 2 with z
        rw [smul_inv_smul₀ hr_pos.ne' z, (zpow_neg 2 j).symm, hderiv z]
        have h2j : (2 : ℝ) ^ (-j) ≠ 0 := zpow_ne_zero _ two_ne_zero; field_simp
    _ = ((r ^ d)⁻¹ * (a * ((2 : ℝ) ^ (-j))⁻¹)) *
          ∫ z, lineDeriv ℝ (φ' : E → ℝ) z v * u z ∂μ := by rw [integral_const_mul]; ring
    _ = ∫ z, lineDeriv ℝ (φ' : E → ℝ) z v * u z ∂μ := by rw [hconst, one_mul]

/-- Action of the scaling-translation group `dotBVScaleShiftFun` on
`BoundedVariation.dotBVWeakLineDerivDual`. -/
theorem dotBVWeakLineDerivDual_scaleShift [μ.IsAddHaarMeasure] (hu : LocallyIntegrable u μ)
    (htv : totalVariationOn μ ⊤ u ≠ ∞) (j : ℤ) (y v : E) (ψ : C₀(E, ℝ)) :
    dotBVWeakLineDerivDual μ (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) v ψ =
      dotBVWeakLineDerivDual μ u v
        (ψ.comp (scaleShiftHomeomorph j y).toCocompactMap) := by
  let P : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) :=
    ZeroAtInftyContinuousMap.compCLM ℝ ℝ (scaleShiftHomeomorph j y).toCocompactMap
  have hLHS := locallyIntegrable_dotBVScaleShiftFun hu j y
  have htvLHS : totalVariationOn μ ⊤ (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) ≠ ∞ := by
    rw [totalVariationOn_dotBVScaleShiftFun]; exact htv
  have h_eq : dotBVWeakLineDerivDual μ (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) v =
      (dotBVWeakLineDerivDual μ u v).comp P := by
    ext ψ₀
    refine congrFun ((denseRange_testFunction_top_toZeroAtInfty (E := E)).equalizer
      (dotBVWeakLineDerivDual μ (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) v).continuous
      ((dotBVWeakLineDerivDual μ u v).comp P).continuous (funext fun φ ↦ ?_)) ψ₀
    let φ' : 𝓓(⊤, ℝ) :=
      { toFun := fun z ↦ φ ((2 : ℝ) ^ (-j) • z + y)
        contDiff' := φ.contDiff.comp ((contDiff_const.smul contDiff_id).add contDiff_const)
        hasCompactSupport' := by
          simpa only [Function.comp_def, scaleShiftHomeomorph_apply] using
            φ.hasCompactSupport.comp_homeomorph (scaleShiftHomeomorph j y)
        tsupport_subset' := subset_univ _ }
    have hPφ : P (CompactlySupportedContinuousMap.toZeroAtInfty
          ⟨⟨φ, φ.continuous⟩, φ.hasCompactSupport⟩) =
        CompactlySupportedContinuousMap.toZeroAtInfty
          ⟨⟨φ', φ'.continuous⟩, φ'.hasCompactSupport⟩ := by
      ext z; simp [P, CompactlySupportedContinuousMap.toZeroAtInfty_apply, φ']
    dsimp only [Function.comp_def]
    rw [ContinuousLinearMap.comp_apply, hPφ,
      dotBVWeakLineDerivDual_apply_testFunction hLHS htvLHS φ v,
      dotBVWeakLineDerivDual_apply_testFunction hu htv φ' v,
      integral_lineDeriv_mul_dotBVScaleShiftFun u j y v φ φ' fun _ ↦ rfl]
  exact congrArg (fun Λ : StrongDual ℝ C₀(E, ℝ) ↦ Λ ψ) h_eq

end DotBVWeakLineDerivDual

section UnbundledWeakHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

private lemma exists_norm_le_of_tendsto_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {g : ℕ → StrongDual ℝ X} {g₀ : StrongDual ℝ X}
    (h : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) : ∃ C : ℝ, ∀ n, ‖g n‖ ≤ C :=
  banach_steinhaus fun x ↦
    let ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (h x)).subset_closedBall 0
    ⟨C, fun n ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hC ⟨n, rfl⟩⟩

private lemma tendsto_weakLineDerivDual_of_tendsto_lintegral_of_bdd
    {ι : Type*} {l : Filter ι} {u : ι → E → ℝ} {u₀ : E → ℝ}
    (hu : ∀ i, LocallyIntegrableOn (u i) Ω μ) (hfin : ∀ i, totalVariationOn μ Ω (u i) ≠ ∞)
    (hu₀ : LocallyIntegrableOn u₀ Ω μ) (hfin₀ : totalVariationOn μ Ω u₀ ≠ ∞)
    (hconv : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0))
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, (totalVariationOn μ Ω (u i)).toReal ≤ C)
    (v : E) (ψ : C₀(↥Ω, ℝ)) :
    Tendsto (fun i ↦ weakLineDerivDual μ Ω (u i) v ψ) l (𝓝 (weakLineDerivDual μ Ω u₀ v ψ)) := by
  have := Ω.isOpen.locallyCompactSpace
  obtain ⟨C, hC⟩ := hbdd
  let C₀ : ℝ := max C 0
  let C_nn : ℝ≥0 := ⟨C₀, le_max_right C 0⟩
  have hC_ev : ∀ᶠ i in l, totalVariationOn μ Ω (u i) ≤ C_nn := by
    filter_upwards [hC] with i hi
    rw [← ENNReal.ofReal_toReal (hfin i), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hi.trans (le_max_left C 0))
  have hcc : ∀ g : C_c(↥Ω, ℝ),
      Tendsto (fun i ↦ weakLineDerivDual μ Ω (u i) v g.toZeroAtInfty) l
        (𝓝 (weakLineDerivDual μ Ω u₀ v g.toZeroAtInfty)) := by
    intro g
    let gExt : E → ℝ := Function.extend Subtype.val g 0
    let f : E → E := fun x ↦ gExt x • v
    have hf_supp : tsupport f ⊆ (↑) '' tsupport g :=
      (tsupport_smul_subset_left gExt (fun _ ↦ v)).trans
        (g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtypeVal)
    have hf_comp : HasCompactSupport f :=
      (g.hasCompactSupport.isCompact.image continuous_subtypeVal).of_isClosed_subset
        (isClosed_tsupport f) hf_supp
    have hpair (w : E → ℝ) (hw : LocallyIntegrableOn w Ω μ)
        (hwfin : totalVariationOn μ Ω w ≠ ∞) :
        weakLineDerivDual μ Ω w v g.toZeroAtInfty =
          ∫ x : Ω, ⟪f x, polarDensity μ Ω w x⟫ ∂variationMeasure μ Ω w := by
      rw [weakLineDerivDual_apply hw hwfin]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hgx : g.toZeroAtInfty x = gExt x := by
        rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply]
        exact (Subtype.coe_injective.extend_apply g (0 : E → ℝ) x).symm
      dsimp only
      rw [hgx, show f x = gExt x • v from rfl, real_inner_smul_left]
    have hlim := tendsto_integral_inner_polarDensity_of_tendsto_lintegral_enorm_sub
      (μ := μ) (Ω := Ω) hu (fun i ↦ locallyFinite_of_totalVariationOn_ne_top (hfin i)) hu₀
      (fun K _ hKΩ ↦ ⟨Ω, hKΩ, le_rfl, C_nn, hC_ev⟩) hconv
      ((g.hasCompactSupport.continuous_extend_zero Ω.isOpen g.continuous).smul continuous_const)
      hf_comp (hf_supp.trans (Subtype.coe_image_subset _ _))
    rw [hpair u₀ hu₀ hfin₀]
    exact hlim.congr' (Eventually.of_forall fun i ↦ (hpair (u i) (hu i) (hfin i)).symm)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖v‖ * (C₀ + (totalVariationOn μ Ω u₀).toReal) + 1
  have hM : 0 < M := by positivity
  let η : ℝ := ε / (3 * M)
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp
    (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := ↥Ω) (E := ℝ)) ψ η
    (div_pos hε (by positivity))
  filter_upwards [hC, (Metric.tendsto_nhds.mp (hcc g)) (ε / 3) (by positivity)] with i hiC hig
  have hdist1 : dist (weakLineDerivDual μ Ω (u i) v ψ)
      (weakLineDerivDual μ Ω (u i) v g.toZeroAtInfty) ≤
      (‖v‖ * C₀) * ‖ψ - g.toZeroAtInfty‖ := by
    rw [Real.dist_eq, ← map_sub]
    have hni : ‖weakLineDerivDual μ Ω (u i) v‖ ≤ ‖v‖ * C₀ :=
      (norm_weakLineDerivDual_le μ Ω (u i) v).trans
        (mul_le_mul_of_nonneg_left (hiC.trans (le_max_left C 0)) (norm_nonneg v))
    exact ((weakLineDerivDual μ Ω (u i) v).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hni (norm_nonneg _))
  have hdist3 : dist (weakLineDerivDual μ Ω u₀ v g.toZeroAtInfty)
      (weakLineDerivDual μ Ω u₀ v ψ) ≤
      (‖v‖ * (totalVariationOn μ Ω u₀).toReal) * ‖ψ - g.toZeroAtInfty‖ := by
    rw [Real.dist_eq, ← map_sub, norm_sub_rev]
    exact ((weakLineDerivDual μ Ω u₀ v).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_weakLineDerivDual_le μ Ω u₀ v) (norm_nonneg _))
  have h13 : (‖v‖ * C₀ + ‖v‖ * (totalVariationOn μ Ω u₀).toReal) * ‖ψ - g.toZeroAtInfty‖ <
      2 * (ε / 3) := by
    have hle1 : ‖v‖ * C₀ + ‖v‖ * (totalVariationOn μ Ω u₀).toReal ≤ M := by dsimp [M]; linarith
    have hψg : ‖ψ - g.toZeroAtInfty‖ < η := by rw [← dist_eq_norm]; exact hg
    have hMeq : M * η = ε / 3 := by dsimp [η]; field_simp [hM.ne']
    calc (‖v‖ * C₀ + ‖v‖ * (totalVariationOn μ Ω u₀).toReal) * ‖ψ - g.toZeroAtInfty‖
        ≤ M * ‖ψ - g.toZeroAtInfty‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ < M * η := mul_lt_mul_of_pos_left hψg hM
      _ < 2 * (ε / 3) := by linarith
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

end UnbundledWeakHelpers

end BoundedVariation

section BVWeak

namespace TauCeti.BV

open BoundedVariation MeasureTheory Metric Module Set TopologicalSpace Filter TauCeti TestFunction
open scoped ENNReal NNReal Topology ZeroAtInfty CompactlySupported Distributions
  RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

/-- Weak convergence in `BV μ Ω`: `u i → u₀` weakly if `u i → u₀` in `L¹_loc(Ω)` and the
distributional directional derivatives `weakLineDerivDual μ Ω (u i) (stdOrthonormalBasis ℝ E k)`
converge pointwise on `C₀(↥Ω, ℝ)` for every basis direction `k`. -/
def TendstoWeak {ι : Type*} (l : Filter ι) (u : ι → BV μ Ω) (u₀ : BV μ Ω) : Prop :=
  (∀ K : Set E, IsCompact K → K ⊆ Ω →
    Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) ∧
  (∀ (k : Fin (Module.finrank ℝ E)) (ψ : C₀(↥Ω, ℝ)),
    Tendsto (fun i ↦ weakLineDerivDual μ Ω (u i) (stdOrthonormalBasis ℝ E k) ψ) l
      (𝓝 (weakLineDerivDual μ Ω u₀ (stdOrthonormalBasis ℝ E k) ψ)))

/-- Definitional characterization of `TauCeti.BV.TendstoWeak`. -/
theorem tendstoWeak_def {ι : Type*} {l : Filter ι} {u : ι → BV μ Ω} {u₀ : BV μ Ω} :
    TendstoWeak l u u₀ ↔
      (∀ K : Set E, IsCompact K → K ⊆ Ω →
        Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) ∧
      (∀ (k : Fin (Module.finrank ℝ E)) (ψ : C₀(↥Ω, ℝ)),
        Tendsto (fun i ↦ weakLineDerivDual μ Ω (u i) (stdOrthonormalBasis ℝ E k) ψ) l
          (𝓝 (weakLineDerivDual μ Ω u₀ (stdOrthonormalBasis ℝ E k) ψ))) :=
  Iff.rfl

/-- Local `L¹` convergence extracted from `TauCeti.BV.TendstoWeak`. -/
theorem TendstoWeak.tendsto_setLIntegral {ι : Type*} {l : Filter ι} {u : ι → BV μ Ω}
    {u₀ : BV μ Ω} (h : TendstoWeak l u u₀) (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0) :=
  h.1 K hK hKΩ

/-- Pointwise convergence in `(C₀(↥Ω, ℝ))*` in an arbitrary direction `v : E` extracted from
`TauCeti.BV.TendstoWeak`. -/
theorem TendstoWeak.tendsto_dual {ι : Type*} {l : Filter ι} {u : ι → BV μ Ω} {u₀ : BV μ Ω}
    (h : TendstoWeak l u u₀) (v : E) (ψ : C₀(↥Ω, ℝ)) :
    Tendsto (fun i ↦ weakLineDerivDual μ Ω (u i) v ψ) l (𝓝 (weakLineDerivDual μ Ω u₀ v ψ)) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : ∀ w : E → ℝ, weakLineDerivDual μ Ω w v ψ =
      ∑ k, ⟪b k, v⟫ * weakLineDerivDual μ Ω w (b k) ψ := fun w ↦ by
    conv_lhs => rw [← b.sum_repr' v]
    rw [weakLineDerivDual_sum_dir]; simp_rw [weakLineDerivDual_smul_dir]; simp [smul_eq_mul]
  simp_rw [hsum]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ (h.2 k ψ).const_mul _

/-- Basis-free characterization of `TauCeti.BV.TendstoWeak` using all directions `v : E`. -/
theorem tendstoWeak_iff_forall_dir {ι : Type*} {l : Filter ι} {u : ι → BV μ Ω} {u₀ : BV μ Ω} :
    TendstoWeak l u u₀ ↔
      (∀ K : Set E, IsCompact K → K ⊆ Ω →
        Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) ∧
      (∀ (v : E) (ψ : C₀(↥Ω, ℝ)),
        Tendsto (fun i ↦ weakLineDerivDual μ Ω (u i) v ψ) l
          (𝓝 (weakLineDerivDual μ Ω u₀ v ψ))) :=
  ⟨fun h ↦ ⟨h.1, fun v ψ ↦ h.tendsto_dual v ψ⟩,
    fun h ↦ ⟨h.1, fun k ψ ↦ h.2 (stdOrthonormalBasis ℝ E k) ψ⟩⟩

/-- Every weakly convergent sequence in `BV μ Ω` has uniformly bounded total variations, by the
Banach–Steinhaus theorem on `C₀(↥Ω, ℝ)`. -/
theorem bddAbove_totalVariationOn_of_tendstoWeak {u : ℕ → BV μ Ω} {u₀ : BV μ Ω}
    (h : TendstoWeak atTop u u₀) :
    ∃ C : ℝ, ∀ n : ℕ, (totalVariationOn μ Ω (u n)).toReal ≤ C := by
  choose C_k hC_k using fun k ↦ exists_norm_le_of_tendsto_apply (h.2 k)
  refine ⟨∑ k, max (C_k k) 0, fun n ↦ ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun k _ ↦ le_max_right (C_k k) 0) ?_⟩
  refine (totalVariationOn_le_sum_norm_weakLineDerivDual
    (u n).integrableOn.locallyIntegrableOn (u n).totalVariationOn_lt_top.ne).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ le_max_right (C_k k) 0]
  exact Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal ((hC_k k n).trans (le_max_left _ _))

/-- Convergence in `L¹_loc(Ω)` together with an eventual uniform bound on total variations implies
`TauCeti.BV.TendstoWeak`. -/
theorem tendstoWeak_of_tendsto_lintegral_of_bdd {ι : Type*} {l : Filter ι} {u : ι → BV μ Ω}
    {u₀ : BV μ Ω}
    (hconv : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0))
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, (totalVariationOn μ Ω (u i)).toReal ≤ C) :
    TendstoWeak l u u₀ :=
  ⟨hconv, fun k ψ ↦
    tendsto_weakLineDerivDual_of_tendsto_lintegral_of_bdd
      (fun i ↦ (u i).integrableOn.locallyIntegrableOn)
      (fun i ↦ (u i).totalVariationOn_lt_top.ne)
      u₀.integrableOn.locallyIntegrableOn u₀.totalVariationOn_lt_top.ne
      hconv hbdd (stdOrthonormalBasis ℝ E k) ψ⟩

/-- Lower semicontinuity of total variation along `TauCeti.BV.TendstoWeak`. -/
theorem totalVariationOn_le_liminf_of_tendstoWeak {ι : Type*} {l : Filter ι} {u : ι → BV μ Ω}
    {u₀ : BV μ Ω} (h : TendstoWeak l u u₀) :
    totalVariationOn μ Ω u₀ ≤ liminf (fun i ↦ totalVariationOn μ Ω (u i)) l :=
  totalVariationOn_le_liminf (.of_forall fun i ↦ (u i).integrableOn.locallyIntegrableOn)
    u₀.integrableOn.locallyIntegrableOn h.1

/-- Monotonicity of `TauCeti.BV.TendstoWeak` under refining the filter. -/
theorem TendstoWeak.mono_filter {ι : Type*} {l₁ l₂ : Filter ι} {u : ι → BV μ Ω} {u₀ : BV μ Ω}
    (h : TendstoWeak l₁ u u₀) (hle : l₂ ≤ l₁) : TendstoWeak l₂ u u₀ :=
  ⟨fun K hK hKΩ ↦ (h.1 K hK hKΩ).mono_left hle, fun k ψ ↦ (h.2 k ψ).mono_left hle⟩

/-- Pullback of `TauCeti.BV.TendstoWeak` along a convergent map. -/
theorem TendstoWeak.comp {ι κ : Type*} {l₁ : Filter κ} {l₂ : Filter ι} {f : κ → ι}
    {u : ι → BV μ Ω} {u₀ : BV μ Ω} (h : TendstoWeak l₂ u u₀) (hf : Tendsto f l₁ l₂) :
    TendstoWeak l₁ (u ∘ f) u₀ :=
  ⟨fun K hK hKΩ ↦ (h.1 K hK hKΩ).comp hf, fun k ψ ↦ (h.2 k ψ).comp hf⟩

end TauCeti.BV

namespace BoundedVariation

open MeasureTheory Metric Module Set TopologicalSpace Filter TauCeti TestFunction
open scoped ENNReal NNReal Topology ZeroAtInfty CompactlySupported Distributions
  RealInnerProductSpace

section DotBVWeak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

namespace DotBV

/-- Weak convergence in `DotBV μ`: `u i → u₀` weakly if `u i → u₀` in `L¹_loc(E)` and the
whole-space distributional directional derivatives `dotBVWeakLineDerivDual μ (u i)` converge
pointwise on `C₀(E, ℝ)` for every basis direction `stdOrthonormalBasis ℝ E k`. -/
def TendstoWeak {ι : Type*} (l : Filter ι) (u : ι → DotBV μ) (u₀ : DotBV μ) : Prop :=
  (∀ K : Set E, IsCompact K →
    Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) ∧
  (∀ (k : Fin (Module.finrank ℝ E)) (ψ : C₀(E, ℝ)),
    Tendsto (fun i ↦ dotBVWeakLineDerivDual μ (u i) (stdOrthonormalBasis ℝ E k) ψ) l
      (𝓝 (dotBVWeakLineDerivDual μ u₀ (stdOrthonormalBasis ℝ E k) ψ)))

/-- Definitional characterization of `BoundedVariation.DotBV.TendstoWeak`. -/
theorem tendstoWeak_def {ι : Type*} {l : Filter ι} {u : ι → DotBV μ} {u₀ : DotBV μ} :
    TendstoWeak l u u₀ ↔
      (∀ K : Set E, IsCompact K →
        Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) ∧
      (∀ (k : Fin (Module.finrank ℝ E)) (ψ : C₀(E, ℝ)),
        Tendsto (fun i ↦ dotBVWeakLineDerivDual μ (u i) (stdOrthonormalBasis ℝ E k) ψ) l
          (𝓝 (dotBVWeakLineDerivDual μ u₀ (stdOrthonormalBasis ℝ E k) ψ))) :=
  Iff.rfl

/-- Local `L¹` convergence extracted from `BoundedVariation.DotBV.TendstoWeak`. -/
theorem TendstoWeak.tendsto_setLIntegral {ι : Type*} {l : Filter ι} {u : ι → DotBV μ}
    {u₀ : DotBV μ} (h : TendstoWeak l u u₀) (K : Set E) (hK : IsCompact K) :
    Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0) :=
  h.1 K hK

/-- Pointwise convergence in `(C₀(E, ℝ))*` in an arbitrary direction `v : E` extracted from
`BoundedVariation.DotBV.TendstoWeak`. -/
theorem TendstoWeak.tendsto_dual {ι : Type*} {l : Filter ι} {u : ι → DotBV μ} {u₀ : DotBV μ}
    (h : TendstoWeak l u u₀) (v : E) (ψ : C₀(E, ℝ)) :
    Tendsto (fun i ↦ dotBVWeakLineDerivDual μ (u i) v ψ) l
      (𝓝 (dotBVWeakLineDerivDual μ u₀ v ψ)) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : ∀ w : E → ℝ, dotBVWeakLineDerivDual μ w v ψ =
      ∑ k, ⟪b k, v⟫ * dotBVWeakLineDerivDual μ w (b k) ψ := fun w ↦ by
    conv_lhs => rw [← b.sum_repr' v]
    rw [dotBVWeakLineDerivDual_sum_dir]
    simp_rw [dotBVWeakLineDerivDual_smul_dir]
    simp [smul_eq_mul]
  simp_rw [hsum]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ (h.2 k ψ).const_mul _

/-- Basis-free characterization of `BoundedVariation.DotBV.TendstoWeak` using all directions
`v : E`. -/
theorem tendstoWeak_iff_forall_dir {ι : Type*} {l : Filter ι} {u : ι → DotBV μ} {u₀ : DotBV μ} :
    TendstoWeak l u u₀ ↔
      (∀ K : Set E, IsCompact K →
        Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) ∧
      (∀ (v : E) (ψ : C₀(E, ℝ)),
        Tendsto (fun i ↦ dotBVWeakLineDerivDual μ (u i) v ψ) l
          (𝓝 (dotBVWeakLineDerivDual μ u₀ v ψ))) :=
  ⟨fun h ↦ ⟨h.1, fun v ψ ↦ h.tendsto_dual v ψ⟩,
    fun h ↦ ⟨h.1, fun k ψ ↦ h.2 (stdOrthonormalBasis ℝ E k) ψ⟩⟩

/-- Every weakly convergent sequence in `DotBV μ` is uniformly bounded in the `DotBV` norm, by the
Banach–Steinhaus theorem on `C₀(E, ℝ)`. -/
theorem bddAbove_norm_of_tendstoWeak {u : ℕ → DotBV μ} {u₀ : DotBV μ}
    (h : TendstoWeak atTop u u₀) :
    ∃ C : ℝ, ∀ n : ℕ, ‖u n‖ ≤ C := by
  choose C_k hC_k using fun k ↦ exists_norm_le_of_tendsto_apply (h.2 k)
  refine ⟨∑ k, max (C_k k) 0, fun n ↦ ?_⟩
  rw [norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun k _ ↦ le_max_right (C_k k) 0) ?_
  refine (totalVariationOn_le_sum_norm_dotBVWeakLineDerivDual
    (u n).locallyIntegrable (u n).totalVariationOn_lt_top.ne).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ le_max_right (C_k k) 0]
  exact Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal ((hC_k k n).trans (le_max_left _ _))

/-- Convergence in `L¹_loc(E)` together with an eventual uniform norm bound implies
`BoundedVariation.DotBV.TendstoWeak`. -/
theorem tendstoWeak_of_tendsto_lintegral_of_bdd {ι : Type*} {l : Filter ι} {u : ι → DotBV μ}
    {u₀ : DotBV μ}
    (hconv : ∀ K : Set E, IsCompact K →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0))
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖u i‖ ≤ C) :
    TendstoWeak l u u₀ := by
  refine ⟨hconv, fun k ψ ↦ ?_⟩
  simp only [dotBVWeakLineDerivDual_apply_eq_weakLineDerivDual]
  exact tendsto_weakLineDerivDual_of_tendsto_lintegral_of_bdd
    (fun i ↦ (u i).locallyIntegrable.locallyIntegrableOn _)
    (fun i ↦ (u i).totalVariationOn_lt_top.ne)
    (u₀.locallyIntegrable.locallyIntegrableOn _) u₀.totalVariationOn_lt_top.ne
    (fun K hK _ ↦ hconv K hK) (by simpa only [norm_def] using hbdd)
    (stdOrthonormalBasis ℝ E k) (ψ.comp (Homeomorph.Set.univ E).toCocompactMap)

/-- Lower semicontinuity of whole-space total variation along
`BoundedVariation.DotBV.TendstoWeak`. -/
theorem totalVariationOn_le_liminf_of_tendstoWeak {ι : Type*} {l : Filter ι} {u : ι → DotBV μ}
    {u₀ : DotBV μ} (h : TendstoWeak l u u₀) :
    totalVariationOn μ ⊤ u₀ ≤ liminf (fun i ↦ totalVariationOn μ ⊤ (u i)) l :=
  totalVariationOn_le_liminf (.of_forall fun i ↦ (u i).locallyIntegrable.locallyIntegrableOn _)
    (u₀.locallyIntegrable.locallyIntegrableOn _) fun K hK _ ↦ h.1 K hK

/-- Lower semicontinuity of the `DotBV` norm along `BoundedVariation.DotBV.TendstoWeak` on a
nonempty
filter under an eventual upper norm bound (guarding against `ℝ`-valued `liminf` defaults). -/
theorem norm_le_liminf_of_tendstoWeak_of_bdd {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → DotBV μ} {u₀ : DotBV μ} (h : TendstoWeak l u u₀)
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖u i‖ ≤ C) :
    ‖u₀‖ ≤ liminf (fun i ↦ ‖u i‖) l := by
  obtain ⟨C, hC⟩ := hbdd
  have hnn : ∀ i : ι, 0 ≤ ‖u i‖ := fun i ↦ by rw [norm_def]; exact ENNReal.toReal_nonneg
  rw [le_liminf_iff (isCoboundedUnder_ge_of_eventually_le l hC)
    ⟨0, eventually_map.mpr (.of_forall hnn)⟩]
  intro y hy
  by_contra hnot
  have hfreq : ∃ᶠ i in l, ‖u i‖ ≤ y := by simpa only [Filter.not_eventually, not_lt] using hnot
  have hy_nn : 0 ≤ y := let ⟨i, hi⟩ := hfreq.exists; (hnn i).trans hi
  have htv : totalVariationOn μ ⊤ u₀ ≤ ENNReal.ofReal y :=
    (totalVariationOn_le_liminf_of_tendstoWeak h).trans
      (liminf_le_of_frequently_le' (hfreq.mono fun i hi ↦ by
        rw [← ofReal_norm (u i)]; exact ENNReal.ofReal_le_ofReal hi))
  exact (not_le_of_gt hy) (by rw [norm_def]; exact ENNReal.toReal_le_of_le_ofReal hy_nn htv)

/-- Lower semicontinuity of the `DotBV` norm along weakly convergent sequences
`u : ℕ → DotBV μ`. -/
theorem norm_le_liminf_of_tendstoWeak {u : ℕ → DotBV μ} {u₀ : DotBV μ}
    (h : TendstoWeak atTop u u₀) :
    ‖u₀‖ ≤ liminf (fun n ↦ ‖u n‖) atTop :=
  norm_le_liminf_of_tendstoWeak_of_bdd h
    (let ⟨C, hC⟩ := bddAbove_norm_of_tendstoWeak h; ⟨C, .of_forall hC⟩)

/-- Monotonicity of `BoundedVariation.DotBV.TendstoWeak` under refining the filter. -/
theorem TendstoWeak.mono_filter {ι : Type*} {l₁ l₂ : Filter ι} {u : ι → DotBV μ} {u₀ : DotBV μ}
    (h : TendstoWeak l₁ u u₀) (hle : l₂ ≤ l₁) : TendstoWeak l₂ u u₀ :=
  ⟨fun K hK ↦ (h.1 K hK).mono_left hle, fun k ψ ↦ (h.2 k ψ).mono_left hle⟩

/-- Pullback of `BoundedVariation.DotBV.TendstoWeak` along a convergent map. -/
theorem TendstoWeak.comp {ι κ : Type*} {l₁ : Filter κ} {l₂ : Filter ι} {f : κ → ι}
    {u : ι → DotBV μ} {u₀ : DotBV μ} (h : TendstoWeak l₂ u u₀) (hf : Tendsto f l₁ l₂) :
    TendstoWeak l₁ (u ∘ f) u₀ :=
  ⟨fun K hK ↦ (h.1 K hK).comp hf, fun k ψ ↦ (h.2 k ψ).comp hf⟩

/-- Sums of weakly convergent families in `DotBV μ` converge weakly to the sum of limits. -/
theorem TendstoWeak.add {ι : Type*} {l : Filter ι} {u v : ι → DotBV μ} {u₀ v₀ : DotBV μ}
    (hu : TendstoWeak l u u₀) (hv : TendstoWeak l v v₀) :
    TendstoWeak l (fun i ↦ u i + v i) (u₀ + v₀) := by
  refine ⟨fun K hK ↦ ?_, fun k ψ ↦ ?_⟩
  · have hsum := (hu.1 K hK).add (hv.1 K hK)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun i ↦ ?_
    have hae : (fun x ↦ ‖(u i + v i : DotBV μ) x - (u₀ + v₀ : DotBV μ) x‖ₑ) =ᵐ[μ.restrict K]
        fun x ↦ ‖(u i x - u₀ x) + (v i x - v₀ x)‖ₑ := by
      filter_upwards [ae_restrict_of_ae (coeFn_add (u i) (v i)),
        ae_restrict_of_ae (coeFn_add u₀ v₀)] with x hi h0
      rw [hi, h0, Pi.add_apply, Pi.add_apply]; congr 1; ring
    rw [lintegral_congr_ae hae]
    have hm₁ : AEMeasurable (fun x ↦ ‖u i x - u₀ x‖ₑ) (μ.restrict K) :=
      ((u i).locallyIntegrable.aestronglyMeasurable.restrict.sub
        u₀.locallyIntegrable.aestronglyMeasurable.restrict).aemeasurable.eNorm
    exact (lintegral_mono fun x ↦ eNorm_add_le _ _).trans_eq (lintegral_add_left' hm₁ _)
  · have hrew : ∀ (a b : DotBV μ),
        dotBVWeakLineDerivDual μ (a + b : DotBV μ) (stdOrthonormalBasis ℝ E k) ψ =
          dotBVWeakLineDerivDual μ a (stdOrthonormalBasis ℝ E k) ψ +
            dotBVWeakLineDerivDual μ b (stdOrthonormalBasis ℝ E k) ψ := fun a b ↦ by
      rw [dotBVWeakLineDerivDual_congr_ae (coeFn_add a b),
        dotBVWeakLineDerivDual_add_fun a.locallyIntegrable a.totalVariationOn_lt_top.ne
          b.locallyIntegrable b.totalVariationOn_lt_top.ne, add_apply]
    simp_rw [hrew]; exact (hu.2 k ψ).add (hv.2 k ψ)

/-- Negating a weakly convergent family in `DotBV μ` converges weakly to the negated limit. -/
theorem TendstoWeak.neg {ι : Type*} {l : Filter ι} {u : ι → DotBV μ} {u₀ : DotBV μ}
    (hu : TendstoWeak l u u₀) : TendstoWeak l (fun i ↦ -u i) (-u₀) := by
  refine ⟨fun K hK ↦ (hu.1 K hK).congr fun i ↦ lintegral_congr_ae ?_, fun k ψ ↦ ?_⟩
  · filter_upwards [ae_restrict_of_ae (coeFn_neg (u i)),
      ae_restrict_of_ae (coeFn_neg u₀)] with x hi h0
    rw [hi, h0, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]
  · have hrew : ∀ a : DotBV μ,
        dotBVWeakLineDerivDual μ (-a : DotBV μ) (stdOrthonormalBasis ℝ E k) ψ =
          -dotBVWeakLineDerivDual μ a (stdOrthonormalBasis ℝ E k) ψ := fun a ↦ by
      rw [dotBVWeakLineDerivDual_congr_ae (coeFn_neg a),
        dotBVWeakLineDerivDual_neg_fun a.locallyIntegrable a.totalVariationOn_lt_top.ne, neg_apply]
    simp_rw [hrew]; exact (hu.2 k ψ).neg

/-- Differences of weakly convergent families in `DotBV μ` converge weakly to the difference of
limits. -/
theorem TendstoWeak.sub {ι : Type*} {l : Filter ι} {u v : ι → DotBV μ} {u₀ v₀ : DotBV μ}
    (hu : TendstoWeak l u u₀) (hv : TendstoWeak l v v₀) :
    TendstoWeak l (fun i ↦ u i - v i) (u₀ - v₀) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Scalar multiples of a weakly convergent family in `DotBV μ` converge weakly to the scaled
limit. -/
theorem TendstoWeak.smul {ι : Type*} {l : Filter ι} {u : ι → DotBV μ} {u₀ : DotBV μ}
    (hu : TendstoWeak l u u₀) (c : ℝ) :
    TendstoWeak l (fun i ↦ c • u i) (c • u₀) := by
  refine ⟨fun K hK ↦ ?_, fun k ψ ↦ ?_⟩
  · have hmul := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) (hu.1 K hK) (.inr eNorm_ne_top)
    rw [mul_zero] at hmul
    refine hmul.congr fun i ↦ ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_smul c (u i)),
      ae_restrict_of_ae (coeFn_smul c u₀)] with x hi h0
    rw [hi, h0, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, eNorm_mul]
  · have hrew : ∀ a : DotBV μ,
        dotBVWeakLineDerivDual μ (c • a : DotBV μ) (stdOrthonormalBasis ℝ E k) ψ =
          c * dotBVWeakLineDerivDual μ a (stdOrthonormalBasis ℝ E k) ψ := fun a ↦ by
      rw [dotBVWeakLineDerivDual_congr_ae (coeFn_smul c a),
        dotBVWeakLineDerivDual_smul_fun a.locallyIntegrable a.totalVariationOn_lt_top.ne,
        smul_apply, smul_eq_mul]
    simp_rw [hrew]; exact (hu.2 k ψ).const_mul c

/-- The homogeneous scaling-translation group action `DotBV.scaleShift j y` preserves weak
convergence in `DotBV μ`. -/
theorem TendstoWeak.scaleShift [μ.IsAddHaarMeasure] [Nontrivial E] {ι : Type*} {l : Filter ι}
    {u : ι → DotBV μ} {u₀ : DotBV μ} (hu : TendstoWeak l u u₀) (j : ℤ) (y : E) :
    TendstoWeak l (fun i ↦ DotBV.scaleShift j y (u i)) (DotBV.scaleShift j y u₀) := by
  set d := Module.finrank ℝ E
  set a : ℝ := (2 : ℝ) ^ (((d : ℤ) - 1) * j)
  set r : ℝ := (2 : ℝ) ^ j
  have hr_pos : 0 < r := by positivity
  let T : E ≃ₜ E :=
    (Homeomorph.subRight y).trans (Homeomorph.smul (Units.mk0 r hr_pos.ne'))
  let e : E ≃ᵐ E := T.toMeasurableEquiv
  have he_map : Measure.map e μ = ENNReal.ofReal (|r ^ d|⁻¹) • μ := by
    have hme : Measurable (fun x : E ↦ x - y) := by fun_prop
    rw [show (e : E → E) = (r • ·) ∘ (· - y) from funext fun _ ↦ rfl,
      ← Measure.map_map (measurable_const_smul r) hme,
      (measurePreserving_sub_right μ y).map_eq, Measure.map_addHaar_smul μ hr_pos.ne']
    simp [d]
  refine ⟨fun K hK ↦ ?_, fun k ψ ↦ ?_⟩
  · let K' : Set E := T '' K
    have hK' : IsCompact K' := hK.image T.continuous
    have hlim := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ * ENNReal.ofReal (|r ^ d|⁻¹))
      (hu.1 K' hK') (.inr (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top))
    rw [mul_zero] at hlim
    refine hlim.congr fun i ↦ ?_
    have hae : (fun x ↦ ‖(DotBV.scaleShift j y (u i) : E → ℝ) x -
        (DotBV.scaleShift j y u₀ : E → ℝ) x‖ₑ) =ᵐ[μ.restrict K]
        fun x ↦ ‖a‖ₑ * ‖(u i) (T x) - u₀ (T x)‖ₑ := by
      filter_upwards [ae_restrict_of_ae (DotBV.scaleShift_apply_ae j y (u i)),
        ae_restrict_of_ae (DotBV.scaleShift_apply_ae j y u₀)] with x hi h0
      rw [hi, h0, dotBVScaleShiftFun_apply, dotBVScaleShiftFun_apply]
      change ‖a * (u i) (T x) - a * u₀ (T x)‖ₑ = ‖a‖ₑ * ‖(u i) (T x) - u₀ (T x)‖ₑ
      rw [← mul_sub, eNorm_mul]
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ eNorm_ne_top]
    have hchange : ∫⁻ x in K, ‖(u i) (T x) - u₀ (T x)‖ₑ ∂μ =
        ENNReal.ofReal (|r ^ d|⁻¹) * ∫⁻ z in K', ‖u i z - u₀ z‖ₑ ∂μ := by
      rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator hK'.measurableSet]
      have hind : K.indicator (fun x ↦ ‖(u i) (T x) - u₀ (T x)‖ₑ) =
          fun x ↦ K'.indicator (fun z ↦ ‖u i z - u₀ z‖ₑ) (e x) := by
        ext x
        change K.indicator (fun x ↦ ‖(u i) (T x) - u₀ (T x)‖ₑ) x =
          K'.indicator (fun z ↦ ‖u i z - u₀ z‖ₑ) (T x)
        by_cases hx : x ∈ K
        · have hx' : T x ∈ K' := ⟨x, hx, rfl⟩; simp [hx, hx']
        · have hx' : T x ∉ K' := fun ⟨w, hw, hwe⟩ ↦ hx (T.injective hwe ▸ hw)
          simp [hx, hx']
      rw [hind, ← lintegral_map_equiv (K'.indicator fun z ↦ ‖u i z - u₀ z‖ₑ) e,
        he_map, lintegral_smul_measure, smul_eq_mul]
    rw [hchange, mul_assoc]
  · have hrew : ∀ w : DotBV μ,
        dotBVWeakLineDerivDual μ (DotBV.scaleShift j y w) (stdOrthonormalBasis ℝ E k) ψ =
          dotBVWeakLineDerivDual μ w (stdOrthonormalBasis ℝ E k)
            (ψ.comp (scaleShiftHomeomorph j y).toCocompactMap) := fun w ↦ by
      rw [dotBVWeakLineDerivDual_congr_ae (DotBV.scaleShift_apply_ae j y w)]
      exact dotBVWeakLineDerivDual_scaleShift w.locallyIntegrable w.totalVariationOn_lt_top.ne
        j y _ ψ
    simp_rw [hrew]; exact hu.2 k (ψ.comp (scaleShiftHomeomorph j y).toCocompactMap)

/-! ### Non-vacuity witness: sliding a compactly supported bump -/

/-- Translating any compactly supported function `w ∈ MemDotBV μ` along `n • v` (`v ≠ 0`) produces
a sequence converging weakly to `0` in `DotBV μ`. -/
theorem tendstoWeak_scaleShift_zero_of_hasCompactSupport [μ.IsAddHaarMeasure] [Nontrivial E]
    {w : E → ℝ} (hw : MemDotBV μ w) (hc : HasCompactSupport w) {v : E} (hv : v ≠ 0) :
    TendstoWeak atTop (fun n : ℕ ↦ DotBV.scaleShift 0 (n • v) (ofFunction w hw)) 0 := by
  refine tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_)
    ⟨‖ofFunction w hw‖, .of_forall fun n ↦ ((DotBV.scaleShift (μ := μ) 0 (n • v)).norm_map _).le⟩
  obtain ⟨R₁, hKR₁⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨R₂, hcR₂⟩ := hc.isCompact.isBounded.subset_ball (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨N, hN⟩ := exists_nat_gt ((max R₁ 0 + max R₂ 0) / ‖v‖)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn_gt : max R₁ 0 + max R₂ 0 < (n : ℝ) * ‖v‖ :=
    (div_lt_iff₀ hvpos).mp (hN.trans_le (by exact_mod_cast hn))
  have hae : (fun x ↦ ‖(DotBV.scaleShift 0 (n • v) (ofFunction w hw) : E → ℝ) x -
      (0 : DotBV μ) x‖ₑ) =ᵐ[μ.restrict K] 0 := by
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (DotBV.scaleShift_apply_ae (μ := μ) 0 (n • v) (ofFunction w hw)),
      ae_restrict_of_ae (dotBVScaleShiftFun_congr_ae (μ := μ) 0 (n • v)
        (coeFn_ofFunction w hw)),
      ae_restrict_of_ae (coeFn_zero (μ := μ))] with x hxK h1 h2 h0
    rw [h1.trans h2, h0, Pi.zero_apply, sub_zero, dotBVScaleShiftFun_apply]
    have hx_norm : ‖x‖ < max R₁ 0 :=
      (by simpa [mem_ball_zero_iff] using hKR₁ hxK : ‖x‖ < R₁).trans_le (le_max_left R₁ 0)
    have hshift : max R₂ 0 ≤ ‖x - n • v‖ := by
      have hnv : ‖n • v‖ = (n : ℝ) * ‖v‖ := by
        rw [← Nat.cast_smul_eq_nsmul ℝ n v, norm_smul, Real.norm_natCast]
      have htri : ‖n • v‖ ≤ ‖x‖ + ‖x - n • v‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le x (x - n • v)
      linarith
    have hnot : x - n • v ∉ tsupport w := fun hmem ↦
      (not_lt_of_ge ((le_max_left R₂ 0).trans hshift))
        (by simpa [mem_ball_zero_iff] using hcR₂ hmem)
    rw [zpow_zero, one_smul, image_eq_zero_of_notMem_tsupport hnot, mul_zero, eNorm_zero,
      Pi.zero_apply]
  rw [lintegral_congr_ae hae]; simp

/-- **Non-vacuity witness for weak convergence in `DotBV`**: translating a smooth compactly
supported bump `n ↦ DotBV.scaleShift 0 (n • v) w₀` (`v ≠ 0`) converges weakly to `0` while
maintaining constant strictly positive `DotBV` norm (and hence failing to converge in norm). -/
theorem exists_tendstoWeak_zero_const_norm_pos [μ.IsAddHaarMeasure] [Nontrivial E] :
    ∃ (w₀ : DotBV μ) (v : E), 0 < ‖w₀‖ ∧
      (∀ n : ℕ, ‖DotBV.scaleShift 0 (n • v) w₀‖ = ‖w₀‖) ∧
      TendstoWeak atTop (fun n : ℕ ↦ DotBV.scaleShift 0 (n • v) w₀) 0 ∧
      ¬ Tendsto (fun n : ℕ ↦ DotBV.scaleShift 0 (n • v) w₀) atTop (𝓝 0) := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hmem : MemDotBV μ φ :=
    (φ.contDiff (n := 1)).memDotBV_of_hasCompactSupport φ.hasCompactSupport
  let w₀ : DotBV μ := ofFunction φ hmem
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hae : (φ : E → ℝ) =ᵐ[μ] 0 :=
      (coeFn_ofFunction φ hmem).symm.trans
        ((by rw [h0] : (w₀ : E → ℝ) =ᵐ[μ] (0 : DotBV μ)).trans coeFn_zero)
    have hfalse : ∀ᵐ x ∂μ.restrict (ball (0 : E) 1), False := by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with x hx hx0
      exact one_ne_zero ((φ.one_of_mem_closedBall (ball_subset_closedBall hx)).symm.trans hx0)
    exact (measure_ball_pos μ 0 zero_lt_one).ne' (by simpa [ae_iff] using hfalse)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨w₀, v, hw₀_pos, fun n ↦ (DotBV.scaleShift (μ := μ) 0 (n • v)).norm_map w₀,
    tendstoWeak_scaleShift_zero_of_hasCompactSupport hmem φ.hasCompactSupport hv, fun hnorm ↦ ?_⟩
  have hnorm_lim :
      Tendsto (fun n : ℕ ↦ ‖DotBV.scaleShift (μ := μ) 0 (n • v) w₀‖) atTop (𝓝 ‖(0 : DotBV μ)‖) :=
    hnorm.norm
  simp only [LinearIsometryEquiv.norm_map, norm_zero] at hnorm_lim
  exact hw₀_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hnorm_lim)

end DotBV

end DotBVWeak

end BoundedVariation
