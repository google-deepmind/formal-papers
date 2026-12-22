/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FirstOrderElliptic.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# First-Order Operator Functions of Bounded Variation and Operator Sobolev Spaces

For finite-dimensional real inner product spaces `E`, `V`, `W`, an open set `Ω : Opens E`,
`μ : Measure E`, and `A : E →L[ℝ] (V →L[ℝ] W)`, this module develops
$\mathrm{BV}^{\mathbb{A}}(\Omega)$ for `firstOrderApply A`:

1. `OperatorBV.adjointSymbolCLM`: formal adjoint symbol `E →L[ℝ] (W →L[ℝ] V)`.
2. `OperatorBV.aTotalVariationOn`: variational $\mathbb{A}$-total variation, smooth test-field
   equivalence, seminorm rules, kernel invariance (`A(D) P = 0`), `L¹_loc` lower semicontinuity,
   integral formulas, and whole-space mollification convergence.
3. `OperatorBV.HasWeakFirstOrderDerivOn`, `OperatorBV.HasWeakFDerivOn.hasWeakFirstOrderDerivOn`,
   and `OperatorBV.hasWeakFirstOrderDerivOn_of_contDiffOn`.
4. `OperatorBV.MemBVA`, `OperatorBV.bvaSubmodule`, `OperatorBV.BVA` (`‖u‖₁ + |A u|(Ω)`),
   `OperatorBV.BVA.restrictL`, `OperatorBV.StrictTendstoBVA`, and
   `OperatorBV.exists_testFunction_strictTendsto_top`.
5. Concrete witnesses: constants on bounded domains and `id` on `ball 0 1 ⊂ ℝ²`.

## Main declarations

* `OperatorBV.adjointSymbolCLM`, `OperatorBV.adjointSymbolCLM_apply`,
  `OperatorBV.adjointSymbolCLM_def`.
* `OperatorBV.aTotalVariationOn`, `OperatorBV.aTotalVariationOn_eq_iSup_testFunction`,
  `OperatorBV.aTotalVariationOn_eq_zero_of_contDiffOn`,
  `OperatorBV.aTotalVariationOn_add_of_firstOrderApply_eq_zero`,
  `OperatorBV.aTotalVariationOn_le_liminf`,
  `OperatorBV.HasWeakFirstOrderDerivOn.aTotalVariationOn_eq_setLIntegral_enorm`,
  `ContDiffOn.aTotalVariationOn_eq_setLIntegral_enorm`,
  `ContDiff.aTotalVariationOn_eq_setLIntegral_enorm`,
  `OperatorBV.aTotalVariationOn_convolution_le`,
  `ContDiffBump.aTotalVariationOn_normed_convolution_le`,
  `OperatorBV.tendsto_aTotalVariationOn_normed_convolution`.
* `OperatorBV.HasWeakFirstOrderDerivOn`, `OperatorBV.HasWeakFDerivOn.hasWeakFirstOrderDerivOn`.
* `OperatorBV.MemBVA`, `OperatorBV.bvaSubmodule`, `OperatorBV.BVA`, `OperatorBV.BVA.restrictL`,
  `OperatorBV.StrictTendstoBVA`, `OperatorBV.exists_testFunction_strictTendsto_top`.
* `OperatorBV.aTotalVariationOn_const`, `OperatorBV.frobeniusEquiv2D`,
  `OperatorBV.memBVA_fullGrad_id_unitBall2D`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Formal Adjoint Symbol and Test-Field Helpers -/

section AdjointSymbolCLM
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The formal adjoint symbol `ξ ↦ (A ξ)*` bundled as `E →L[ℝ] (W →L[ℝ] V)`. -/
def adjointSymbolCLM (A : E →L[ℝ] (V →L[ℝ] W)) : E →L[ℝ] (W →L[ℝ] V) where
  toFun := adjointSymbol A; map_add' := adjointSymbol_add A
  map_smul' := adjointSymbol_smul A; cont := (contDiff_adjointSymbol A).continuous

/-- Definitional expansion of `adjointSymbolCLM` as a function. -/
theorem adjointSymbolCLM_def (A : E →L[ℝ] (V →L[ℝ] W)) :
    (adjointSymbolCLM A : E → W →L[ℝ] V) = adjointSymbol A := (rfl)

@[simp, grind =] theorem adjointSymbolCLM_apply (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) :
    adjointSymbolCLM A ξ = adjointSymbol A ξ := (rfl)

@[simp] theorem adjointSymbolCLM_zero : adjointSymbolCLM (0 : E →L[ℝ] (V →L[ℝ] W)) = 0 := by
  ext ξ w; rw [adjointSymbolCLM_apply, adjointSymbol_def]; simp

@[simp, grind =] theorem adjointSymbolCLM_adjointSymbolCLM (A : E →L[ℝ] (V →L[ℝ] W)) :
    adjointSymbolCLM (adjointSymbolCLM A) = A := by
  ext ξ v
  rw [adjointSymbolCLM_apply, adjointSymbol_def, adjointSymbolCLM_apply, adjointSymbol_def]; simp
end AdjointSymbolCLM

section TestFieldHelpers
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem continuous_firstOrderApply_of_contDiff (B : E →L[ℝ] (W →L[ℝ] V))
    {φ : E → W} (hφ : ContDiff ℝ 1 φ) : Continuous (firstOrderApply B φ) := by
  have hfd := hφ.continuous_fderiv one_ne_zero; simp_rw [funext (firstOrderApply_def B φ)]; fun_prop

private theorem tsupport_firstOrderApply_subset (B : E →L[ℝ] (W →L[ℝ] V)) (φ : E → W) :
    tsupport (firstOrderApply B φ) ⊆ tsupport φ :=
  (closure_mono (support_firstOrderApply_subset B φ)).trans (tsupport_fderiv_subset ℝ)

private theorem integrable_inner_of_continuous_tsupport [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {u g : E → V} (hu : LocallyIntegrableOn u Ω μ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) :
    Integrable (fun x ↦ ⟪u x, g x⟫_ℝ) μ := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have huK := hu.integrableOn_compact_subset hgΩ hgc.isCompact
  exact (integrableOn_iff_integrable_of_support_subset (s := tsupport g) fun x hx ↦ by
    by_contra hxK; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])).mp <|
    Integrable.mono' (huK.norm.const_mul C) (continuous_inner.comp_aestronglyMeasurable₂
      huK.aestronglyMeasurable hg.aestronglyMeasurable.restrict) (.of_forall fun x ↦
      (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans_eq
        (mul_comm _ _)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integral_inner_congr_ae_of_tsupport_subset [MeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {u v g : E → V} (h : u =ᵐ[μ.restrict Ω] v) (hg : tsupport g ⊆ (Ω : Set E)) :
    ∫ x, ⟪u x, g x⟫_ℝ ∂μ = ∫ x, ⟪v x, g x⟫_ℝ ∂μ := by
  refine integral_congr_ae ((ae_imp_of_ae_restrict h).mono fun x hx ↦ ?_); dsimp only
  by_cases hxΩ : x ∈ (Ω : Set E); · rw [hx hxΩ]
  · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (hg hm)]

private abbrev toTestFunctionOne {Ω : Opens E} (ψ : 𝓓(Ω, W)) : 𝓓^{1}(Ω, W) :=
  ⟨ψ, ψ.contDiff.of_le (by simp), ψ.hasCompactSupport, ψ.tsupport_subset⟩

private theorem abs_integral_inner_sub_le [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {w g₁ g₂ : E → V} (hw : LocallyIntegrableOn w Ω μ) (hg₁ : Continuous g₁)
    (hc₁ : HasCompactSupport g₁) (hs₁ : tsupport g₁ ⊆ K) (hg₂ : Continuous g₂)
    (hc₂ : HasCompactSupport g₂) (hs₂ : tsupport g₂ ⊆ K) {M : ℝ} (hM : ∀ x, ‖g₁ x - g₂ x‖ ≤ M) :
    |∫ x, ⟪w x, g₁ x⟫_ℝ ∂μ - ∫ x, ⟪w x, g₂ x⟫_ℝ ∂μ| ≤ (∫ x in K, ‖w x‖ ∂μ) * M := by
  rw [← integral_sub (integrable_inner_of_continuous_tsupport hw hg₁ hc₁ (hs₁.trans hKΩ))
    (integrable_inner_of_continuous_tsupport hw hg₂ hc₂ (hs₂.trans hKΩ)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hs₁ hm),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hs₂ hm)], ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hw.integrableOn_compact_subset hKΩ hK).norm.const_mul M)
    ((ae_restrict_mem hK.isClosed.measurableSet).mono fun x _ ↦ by
      rw [← inner_sub_right]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)).trans_eq (mul_comm _ _)))).trans_eq
    (by rw [integral_const_mul, mul_comm])

private theorem exists_testFunction_approx_inner [FiniteDimensional ℝ W]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
    (B : E →L[ℝ] (W →L[ℝ] V)) {u : E → V} (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓^{1}(Ω, W)) :
    ∃ (K : Set E) (C₁ : ℝ), IsCompact K ∧ K ⊆ Ω ∧ 0 ≤ C₁ ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ ψ : 𝓓(Ω, W), tsupport (ψ : E → W) ⊆ K ∧ (∀ x, dist (ψ x) (φ x) ≤ ε) ∧
        |∫ x, ⟪u x, firstOrderApply B ψ x⟫_ℝ ∂μ - ∫ x, ⟪u x, firstOrderApply B φ x⟫_ℝ ∂μ| ≤
          C₁ * ε ∧ ∀ g : E → W, LocallyIntegrableOn g Ω μ →
          |∫ x, ⟪g x, ψ x⟫_ℝ ∂μ - ∫ x, ⟪g x, φ x⟫_ℝ ∂μ| ≤ (∫ x in K, ‖g x‖ ∂μ) * ε := by
  obtain ⟨δ, hδ, hδΩ⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  set K := cthickening δ (tsupport (φ : E → W))
  have hK : IsCompact K := φ.hasCompactSupport.isCompact.cthickening
  set MB : ℝ := ∑ i, ‖B (stdOrthonormalBasis ℝ E i)‖
  have hMB : 0 ≤ MB := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨K, (∫ x in K, ‖u x‖ ∂μ) * MB, hK, hδΩ,
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hMB, fun {ε} hε ↦ ?_⟩
  obtain ⟨ψ, hψK, hψd⟩ := φ.contDiff.exists_testFunction_dist_le_and_dist_fderiv_le
    φ.hasCompactSupport.isCompact subset_rfl hδ hδΩ hε
  refine ⟨ψ, hψK, fun x ↦ (hψd x).1, (abs_integral_inner_sub_le hK hδΩ hu
    (continuous_firstOrderApply_of_contDiff B (ψ.contDiff.of_le (by simp)))
    (hasCompactSupport_firstOrderApply B ψ.hasCompactSupport)
    ((tsupport_firstOrderApply_subset B ψ).trans hψK)
    (continuous_firstOrderApply_of_contDiff B φ.contDiff)
    (hasCompactSupport_firstOrderApply B φ.hasCompactSupport)
    ((tsupport_firstOrderApply_subset B φ).trans (self_subset_cthickening _)) (M := MB * ε)
    fun x ↦ ?_).trans_eq (mul_assoc _ _ _).symm, fun g hg ↦
    abs_integral_inner_sub_le hK hδΩ hg ψ.continuous ψ.hasCompactSupport hψK φ.continuous
      φ.hasCompactSupport (self_subset_cthickening _)
      fun x ↦ by simpa [dist_eq_norm] using (hψd x).1⟩
  have hlin : firstOrderApply B ψ x - firstOrderApply B φ x = ∑ i, B (stdOrthonormalBasis ℝ E i)
      ((fderiv ℝ (ψ : E → W) x - fderiv ℝ (φ : E → W) x) (stdOrthonormalBasis ℝ E i)) := by
    simp only [firstOrderApply_def, ← Finset.sum_sub_distrib, ← map_sub, sub_apply]
  rw [hlin, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (ContinuousLinearMap.le_opNorm _ _)
    |>.trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans <| by
      simpa [(stdOrthonormalBasis ℝ E).orthonormal.1 i, dist_eq_norm] using (hψd x).2)
      (norm_nonneg _)))
end TestFieldHelpers

/-! ### Section 2: Variational $\mathbb{A}$-Total Variation (`aTotalVariationOn`) -/

section ATotalVariation
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω Ω' : Opens E} {u v : E → V}

/-- The **variational $\mathbb{A}$-total variation** `|A u|(Ω)` of `u : E → V` on `Ω` relative
to `μ`: the supremum of `∫ ⟪u, firstOrderApply (adjointSymbolCLM A) φ⟫ ∂μ` over
`φ ∈ 𝓓^{1}(Ω, W)` with `‖φ x‖ ≤ 1`. -/
def aTotalVariationOn (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) (u : E → V) :
    ℝ≥0∞ := ⨆ (φ : 𝓓^{1}(Ω, W)) (_ : ∀ x, ‖φ x‖ ≤ 1),
  ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ)

/-- Definitional expansion of `aTotalVariationOn`. -/
theorem aTotalVariationOn_def : aTotalVariationOn A μ Ω u = ⨆ (φ : 𝓓^{1}(Ω, W))
    (_ : ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) := (rfl)

/-- Every admissible `C¹` test field pairing bounds `aTotalVariationOn` from below. -/
theorem ofReal_integral_le_aTotalVariationOn (φ : 𝓓^{1}(Ω, W)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) ≤
      aTotalVariationOn A μ Ω u :=
  le_iSup₂ (f := fun (φ : 𝓓^{1}(Ω, W)) (_ : ∀ x, ‖φ x‖ ≤ 1) ↦
    ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ)) φ hφ

/-- Upper bounds for `aTotalVariationOn` are tested on admissible `C¹` test fields. -/
theorem aTotalVariationOn_le_iff {c : ℝ≥0∞} : aTotalVariationOn A μ Ω u ≤ c ↔
    ∀ φ : 𝓓^{1}(Ω, W), (∀ x, ‖φ x‖ ≤ 1) →
      ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) ≤ c := iSup₂_le_iff

/-- Every admissible `C¹` test field pairing is bounded in absolute value by `aTotalVariationOn`. -/
theorem ofReal_abs_integral_le_aTotalVariationOn (φ : 𝓓^{1}(Ω, W)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal |∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ| ≤
      aTotalVariationOn A μ Ω u := by
  rcases le_total 0 (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) with h | h
  · rw [abs_of_nonneg h]; exact ofReal_integral_le_aTotalVariationOn φ hφ
  · have hcoe : ((-φ : 𝓓^{1}(Ω, W)) : E → W) = -⇑φ := rfl
    rw [abs_of_nonpos h, show -∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ =
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) (-φ : 𝓓^{1}(Ω, W)) x⟫_ℝ ∂μ by
        simp [hcoe, ← integral_neg]]
    exact ofReal_integral_le_aTotalVariationOn (-φ) fun x ↦ by simpa using hφ x

@[simp, grind =] theorem aTotalVariationOn_zero : aTotalVariationOn A μ Ω 0 = 0 := by
  simp [aTotalVariationOn_def]

/-- **Locality.** `aTotalVariationOn` on `Ω` depends only on `u` almost everywhere on `Ω`. -/
theorem aTotalVariationOn_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    aTotalVariationOn A μ Ω u = aTotalVariationOn A μ Ω v := by
  simp_rw [aTotalVariationOn_def]; congr 1 with φ
  rw [integral_inner_congr_ae_of_tsupport_subset h
    ((tsupport_firstOrderApply_subset (adjointSymbolCLM A) φ).trans φ.tsupport_subset)]

/-- **Monotonicity in the open set.** Shrinking `Ω` does not increase `aTotalVariationOn`. -/
theorem aTotalVariationOn_mono (h : Ω' ≤ Ω) :
    aTotalVariationOn A μ Ω' u ≤ aTotalVariationOn A μ Ω u :=
  aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ofReal_integral_le_aTotalVariationOn
    (A := A) (μ := μ) (u := u) ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans h⟩ hφ

@[simp, grind =] theorem aTotalVariationOn_neg :
    aTotalVariationOn A μ Ω (-u) = aTotalVariationOn A μ Ω u := by
  have key (w : E → V) : aTotalVariationOn A μ Ω (-w) ≤ aTotalVariationOn A μ Ω w :=
    aTotalVariationOn_le_iff.mpr fun φ hφ ↦ by
      have hcoe : ((-φ : 𝓓^{1}(Ω, W)) : E → W) = -⇑φ := rfl
      rw [show ∫ x, ⟪(-w) x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ =
        ∫ x, ⟪w x, firstOrderApply (adjointSymbolCLM A) (-φ : 𝓓^{1}(Ω, W)) x⟫_ℝ ∂μ by simp [hcoe]]
      exact ofReal_integral_le_aTotalVariationOn (-φ) fun x ↦ by simpa using hφ x
  exact le_antisymm (key u) (by simpa using key (-u))

private theorem aTotalVariationOn_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    aTotalVariationOn A μ Ω (c • u) = ENNReal.ofReal c * aTotalVariationOn A μ Ω u := by
  simp_rw [aTotalVariationOn_def, ENNReal.mul_iSup]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul hc, ← integral_const_mul]; congr 2 with x; simp [real_inner_smul_left]

/-- Scaling homogeneity: `|A(c u)|(Ω) = ‖c‖ₑ * |A u|(Ω)`. -/
theorem aTotalVariationOn_smul (c : ℝ) :
    aTotalVariationOn A μ Ω (c • u) = ‖c‖ₑ * aTotalVariationOn A μ Ω u := by
  rw [Real.eNorm_eq_ofReal_abs]; rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, aTotalVariationOn_smul_of_nonneg hc]
  · rw [abs_of_nonpos hc, ← aTotalVariationOn_smul_of_nonneg (neg_nonneg.mpr hc), neg_smul,
      aTotalVariationOn_neg]

/-- A `C¹` test field bounded pointwise by `c` pairs to at most `c |A u|(Ω)`. -/
theorem ofReal_abs_integral_le_ofReal_mul_aTotalVariationOn (φ : 𝓓^{1}(Ω, W)) {c : ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ c) : ENNReal.ofReal |∫ x, ⟪u x,
      firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ| ≤
      ENNReal.ofReal c * aTotalVariationOn A μ Ω u := by
  rcases le_or_gt c 0 with hc | hc
  · have hφ0 : φ = 0 := by ext x; exact norm_le_zero_iff.1 ((hφ x).trans hc)
    simp [hφ0]
  rw [← aTotalVariationOn_smul_of_nonneg hc.le, show ∫ x,
      ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = ∫ x, ⟪(c • u) x,
        firstOrderApply (adjointSymbolCLM A) (c⁻¹ • φ : 𝓓^{1}(Ω, W)) x⟫_ℝ ∂μ by
    congr 1 with x
    have hcoe : ((c⁻¹ • φ : 𝓓^{1}(Ω, W)) : E → W) = c⁻¹ • (φ : E → W) := rfl
    rw [hcoe, firstOrderApply_smul _ c⁻¹ (φ.contDiff.differentiable one_ne_zero x), Pi.smul_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]]
  exact ofReal_abs_integral_le_aTotalVariationOn (c⁻¹ • φ) fun x ↦ by
    simpa [norm_smul, abs_of_pos hc, inv_mul_le_iff₀ hc] using hφ x

/-- **Subadditivity.** For `u` locally integrable on `Ω`, `|A(u + v)|(Ω) ≤ |A u|(Ω) + |A v|(Ω)`. -/
theorem aTotalVariationOn_add_le [OpensMeasurableSpace E] (hu : LocallyIntegrableOn u Ω μ) :
    aTotalVariationOn A μ Ω (u + v) ≤ aTotalVariationOn A μ Ω u + aTotalVariationOn A μ Ω v := by
  refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hiu := integrable_inner_of_continuous_tsupport hu
    (continuous_firstOrderApply_of_contDiff (adjointSymbolCLM A) φ.contDiff)
    (hasCompactSupport_firstOrderApply (adjointSymbolCLM A) φ.hasCompactSupport)
    ((tsupport_firstOrderApply_subset (adjointSymbolCLM A) φ).trans φ.tsupport_subset)
  by_cases hiv : Integrable (fun x ↦ ⟪v x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ) μ
  · rw [show ∫ x, ⟪(u + v) x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ =
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ +
        ∫ x, ⟪v x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ by
          simp_rw [Pi.add_apply, inner_add_left]; exact integral_add hiu hiv]
    exact ENNReal.ofReal_add_le.trans (add_le_add (ofReal_integral_le_aTotalVariationOn φ hφ)
      (ofReal_integral_le_aTotalVariationOn φ hφ))
  · rw [integral_undef fun h ↦ hiv ((h.sub hiu).congr (.of_forall fun x ↦ by
      simp [inner_add_left]))]; simp

/-- **Smooth test-function characterization.** For `u` locally integrable on `Ω`,
`aTotalVariationOn A μ Ω u` equals the supremum over smooth `φ ∈ 𝓓(Ω, W)` with `‖φ x‖ ≤ 1`. -/
theorem aTotalVariationOn_eq_iSup_testFunction [OpensMeasurableSpace E]
    (hu : LocallyIntegrableOn u Ω μ) :
    aTotalVariationOn A μ Ω u = ⨆ (φ : 𝓓(Ω, W)) (_ : ∀ x, ‖φ x‖ ≤ 1),
      ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) := by
  refine le_antisymm ?_ (iSup₂_le fun φ hφ ↦
    ofReal_integral_le_aTotalVariationOn (toTestFunctionOne φ) hφ)
  refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  set I : ℝ := ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ
  rcases le_or_gt I 0 with hI | hI; · rw [ENNReal.ofReal_of_nonpos hI]; exact zero_le
  obtain ⟨K, C₁, -, -, hC₁, happrox⟩ := exists_testFunction_approx_inner (adjointSymbolCLM A) hu φ
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set ε : ℝ := (η : ℝ) / (I + C₁ + 1)
  have hε : 0 < ε := div_pos (NNReal.coe_pos.2 hη) (by positivity)
  have h1 : 0 < 1 + ε := by linarith
  obtain ⟨ψ, -, hψd, hψI, -⟩ := happrox hε
  let ψ' : 𝓓(Ω, W) := (1 + ε)⁻¹ • ψ
  have hψ'norm (x : E) : ‖ψ' x‖ ≤ 1 := by
    rw [show ‖ψ' x‖ = (1 + ε)⁻¹ * ‖ψ x‖ by
      simp [ψ', norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le)]]
    exact (inv_mul_le_one₀ h1).2 ((norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add (hφ x) (by simpa [dist_eq_norm] using hψd x)))
  have hsm (x) : firstOrderApply (adjointSymbolCLM A) ψ' x =
      (1 + ε)⁻¹ • firstOrderApply (adjointSymbolCLM A) ψ x :=
    firstOrderApply_smul _ _ (ψ.contDiff.differentiable (by simp) x)
  have hψ'I : ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ' x⟫_ℝ ∂μ =
      (1 + ε)⁻¹ * ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ := by
    simp_rw [hsm, real_inner_smul_right, integral_const_mul]
  have hle_S := hψ'I ▸ le_iSup₂ (f := fun (ψ : 𝓓(Ω, W)) (_ : ∀ x, ‖ψ x‖ ≤ 1) ↦
    ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ)) ψ' hψ'norm
  have h2 := mul_le_mul_of_nonneg_left (show I - C₁ * ε ≤
    ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ by linarith [(abs_le.1 hψI).1])
    (inv_nonneg.2 h1.le)
  have h3 : I - (1 + ε)⁻¹ * (I - C₁ * ε) ≤ (η : ℝ) := by
    rw [show I - (1 + ε)⁻¹ * (I - C₁ * ε) = ε * (I + C₁) / (1 + ε) by field_simp; ring,
      div_le_iff₀ h1]
    have h4 : ε * (I + C₁ + 1) = (η : ℝ) := div_mul_cancel₀ _ (by positivity)
    nlinarith [NNReal.coe_nonneg η]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans <| ENNReal.ofReal_add_le.trans <|
    add_le_add hle_S ENNReal.ofReal_coe_nnreal.le

/-- **Lower semicontinuity under distributional convergence.** -/
theorem aTotalVariationOn_le_liminf_of_tendsto_integral {ι : Type*} {l : Filter ι}
    {u : ι → E → V} {u₀ : E → V} (h : ∀ φ : 𝓓^{1}(Ω, W),
      Tendsto (fun i ↦ ∫ x, ⟪u i x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) l
        (𝓝 (∫ x, ⟪u₀ x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ))) :
    aTotalVariationOn A μ Ω u₀ ≤ liminf (fun i ↦ aTotalVariationOn A μ Ω (u i)) l := by
  obtain rfl | hl := l.eq_or_neBot; · simp
  refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp (h φ)).liminf_eq]
  exact liminf_le_liminf (.of_forall fun _ ↦ ofReal_integral_le_aTotalVariationOn φ hφ)

/-- **Lower semicontinuity under `L¹_loc(Ω)` convergence.** Safe for both `l.NeBot` and `l = ⊥`. -/
theorem aTotalVariationOn_le_liminf [OpensMeasurableSpace E] {ι : Type*} {l : Filter ι}
    {u : ι → E → V} {u₀ : E → V} (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ)
    (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (h : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    aTotalVariationOn A μ Ω u₀ ≤ liminf (fun i ↦ aTotalVariationOn A μ Ω (u i)) l := by
  refine aTotalVariationOn_le_liminf_of_tendsto_integral fun φ ↦ ?_
  set ψ := firstOrderApply (adjointSymbolCLM A) φ
  have hψc := continuous_firstOrderApply_of_contDiff (adjointSymbolCLM A) φ.contDiff
  have hψs := hasCompactSupport_firstOrderApply (adjointSymbolCLM A) φ.hasCompactSupport
  obtain ⟨C, hC⟩ := hψc.norm.bddAbove_range_of_hasCompactSupport hψs.norm
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
  set K := tsupport (φ : E → W)
  have hbound (w : E → V) : ‖∫ x, ⟪w x, ψ x⟫_ℝ ∂μ‖ₑ ≤ ENNReal.ofReal C * ∫⁻ x in K, ‖w x‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator φ.hasCompactSupport.isCompact.isClosed.measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
        ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal <| (abs_real_inner_le_norm _ _).trans <| by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC ⟨x, rfl⟩) (norm_nonneg _)
    · rw [show ψ x = 0 from image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (tsupport_firstOrderApply_subset (adjointSymbolCLM A) φ hm),
        inner_zero_right, eNorm_zero]
      exact zero_le
  rw [tendsto_iff_edist_tendsto_0]
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (h K φ.hasCompactSupport.isCompact φ.tsupport_subset) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) (hu.mono fun i hi ↦ ?_)
  rw [eDist_eq_eNorm_sub, ← integral_sub (integrable_inner_of_continuous_tsupport hi hψc hψs
      ((tsupport_firstOrderApply_subset _ _).trans φ.tsupport_subset))
    (integrable_inner_of_continuous_tsupport hu₀ hψc hψs
      ((tsupport_firstOrderApply_subset _ _).trans φ.tsupport_subset))]
  simpa only [inner_sub_left] using hbound fun x ↦ u i x - u₀ x

/-- Convergence of $\mathbb{A}$-variations under `L¹_loc(Ω)` convergence and vanishing defect. -/
theorem tendsto_aTotalVariationOn_of_le_add [OpensMeasurableSpace E] {ι : Type*} {l : Filter ι}
    {w : ι → E → V} (hw : ∀ i, LocallyIntegrableOn (w i) Ω μ) (hu : LocallyIntegrableOn u Ω μ)
    (hL : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ ∫⁻ x in K, ‖w i x - u x‖ₑ ∂μ) l (𝓝 0))
    {b : ι → ℝ≥0∞} (hb : Tendsto b l (𝓝 0))
    (hwb : ∀ i, aTotalVariationOn A μ Ω (w i) ≤ aTotalVariationOn A μ Ω u + b i) :
    Tendsto (fun i ↦ aTotalVariationOn A μ Ω (w i)) l (𝓝 (aTotalVariationOn A μ Ω u)) := by
  obtain rfl | hl := l.eq_or_neBot; · exact tendsto_bot
  have hbound := tendsto_const_nhds.add hb (a := aTotalVariationOn A μ Ω u); rw [add_zero] at hbound
  exact tendsto_of_le_liminf_of_limsup_le (aTotalVariationOn_le_liminf (.of_forall hw) hu hL)
    ((limsup_le_limsup (.of_forall hwb)).trans_eq hbound.limsup_eq)

/-- A bound on `aTotalVariationOn` holding frequently is preserved under `L¹(Ω)` convergence. -/
theorem aTotalVariationOn_le_of_tendsto_L1 [OpensMeasurableSpace E] {ι : Type*} {l : Filter ι}
    {u : ι → E →₁[μ.restrict Ω] V} {v : E →₁[μ.restrict Ω] V} {C : ℝ≥0∞}
    (h : Tendsto u l (𝓝 v)) (hC : ∃ᶠ i in l, aTotalVariationOn A μ Ω (u i) ≤ C) :
    aTotalVariationOn A μ Ω v ≤ C := by
  refine (aTotalVariationOn_le_liminf
    (.of_forall fun i ↦ IntegrableOn.locallyIntegrableOn (L1.integrable_coeFn (u i)))
    (IntegrableOn.locallyIntegrableOn (L1.integrable_coeFn v)) fun K _ hK ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_edist_tendsto_0.mp h) (fun _ ↦ zero_le) fun i ↦ ?_).trans
    (liminf_le_of_frequently_le' hC)
  rw [L1.edist_def]; simpa only [eDist_eq_eNorm_sub] using
    (lintegral_mono_set hK : (∫⁻ x in K, ‖u i x - v x‖ₑ ∂μ) ≤ ∫⁻ x in Ω, ‖u i x - v x‖ₑ ∂μ)
end ATotalVariation

/-! ### Section 3: Distributional $\mathbb{A}$-Derivatives, Smooth Formula, and Kernel Invariance -/

section WeakFirstOrderDeriv
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω Ω' : Opens E}

/-- `HasWeakFirstOrderDerivOn A μ Ω u g` states that `g : E → W` is the distributional
`A`-derivative of `u : E → V` on `Ω` relative to `μ`. -/
def HasWeakFirstOrderDerivOn (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E)
    (u : E → V) (g : E → W) : Prop :=
  LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn g Ω μ ∧ ∀ φ : 𝓓^{1}(Ω, W),
    ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ x, ⟪g x, φ x⟫_ℝ ∂μ

theorem hasWeakFirstOrderDerivOn_def {u : E → V} {g : E → W} :
    HasWeakFirstOrderDerivOn A μ Ω u g = (LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
      ∀ φ : 𝓓^{1}(Ω, W),
        ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ x, ⟪g x, φ x⟫_ℝ ∂μ) := (rfl)

@[simp, grind =] theorem hasWeakFirstOrderDerivOn_iff {u : E → V} {g : E → W} :
    HasWeakFirstOrderDerivOn A μ Ω u g ↔ (LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
      ∀ φ : 𝓓^{1}(Ω, W),
        ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ x, ⟪g x, φ x⟫_ℝ ∂μ) :=
  (Iff.rfl)

theorem HasWeakFirstOrderDerivOn.locallyIntegrableOn {u : E → V} {g : E → W}
    (h : HasWeakFirstOrderDerivOn A μ Ω u g) : LocallyIntegrableOn u Ω μ := h.1

theorem HasWeakFirstOrderDerivOn.locallyIntegrableOn_deriv {u : E → V} {g : E → W}
    (h : HasWeakFirstOrderDerivOn A μ Ω u g) : LocallyIntegrableOn g Ω μ := h.2.1

theorem HasWeakFirstOrderDerivOn.integral_inner_firstOrderApply_eq_neg {u : E → V} {g : E → W}
    (h : HasWeakFirstOrderDerivOn A μ Ω u g) (φ : 𝓓^{1}(Ω, W)) :
    ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ x, ⟪g x, φ x⟫_ℝ ∂μ := h.2.2 φ

theorem hasWeakFirstOrderDerivOn_zero :
    HasWeakFirstOrderDerivOn A μ Ω (0 : E → V) (0 : E → W) :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ ↦ by simp⟩

theorem HasWeakFirstOrderDerivOn.neg {u : E → V} {g : E → W}
    (h : HasWeakFirstOrderDerivOn A μ Ω u g) : HasWeakFirstOrderDerivOn A μ Ω (-u) (-g) :=
  ⟨h.1.neg, h.2.1.neg, fun φ ↦ by simp only [Pi.neg_apply, inner_neg_left, integral_neg, h.2.2 φ]⟩

theorem HasWeakFirstOrderDerivOn.add [OpensMeasurableSpace E] {u₁ u₂ : E → V} {g₁ g₂ : E → W}
    (h₁ : HasWeakFirstOrderDerivOn A μ Ω u₁ g₁) (h₂ : HasWeakFirstOrderDerivOn A μ Ω u₂ g₂) :
    HasWeakFirstOrderDerivOn A μ Ω (u₁ + u₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ ?_⟩
  have hφc := continuous_firstOrderApply_of_contDiff (adjointSymbolCLM A) φ.contDiff
  have hφs := hasCompactSupport_firstOrderApply (adjointSymbolCLM A) φ.hasCompactSupport
  have hφt := (tsupport_firstOrderApply_subset (adjointSymbolCLM A) φ).trans φ.tsupport_subset
  rw [show ∫ x, ⟪(u₁ + u₂) x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ =
      ∫ x, ⟪u₁ x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ +
        ∫ x, ⟪u₂ x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ by
      simp only [Pi.add_apply, inner_add_left]
      exact integral_add (integrable_inner_of_continuous_tsupport h₁.1 hφc hφs hφt)
        (integrable_inner_of_continuous_tsupport h₂.1 hφc hφs hφt),
    show ∫ x, ⟪(g₁ + g₂) x, φ x⟫_ℝ ∂μ = ∫ x, ⟪g₁ x, φ x⟫_ℝ ∂μ + ∫ x, ⟪g₂ x, φ x⟫_ℝ ∂μ by
      simp only [Pi.add_apply, inner_add_left]
      exact integral_add (integrable_inner_of_continuous_tsupport h₁.2.1 φ.continuous
          φ.hasCompactSupport φ.tsupport_subset) (integrable_inner_of_continuous_tsupport
          h₂.2.1 φ.continuous φ.hasCompactSupport φ.tsupport_subset), h₁.2.2 φ, h₂.2.2 φ, neg_add]

theorem HasWeakFirstOrderDerivOn.sub [OpensMeasurableSpace E] {u₁ u₂ : E → V} {g₁ g₂ : E → W}
    (h₁ : HasWeakFirstOrderDerivOn A μ Ω u₁ g₁) (h₂ : HasWeakFirstOrderDerivOn A μ Ω u₂ g₂) :
    HasWeakFirstOrderDerivOn A μ Ω (u₁ - u₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasWeakFirstOrderDerivOn.smul {u : E → V} {g : E → W}
    (h : HasWeakFirstOrderDerivOn A μ Ω u g) (c : ℝ) :
    HasWeakFirstOrderDerivOn A μ Ω (c • u) (c • g) := ⟨h.1.smul c, h.2.1.smul c, fun φ ↦ by
  simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, h.2.2 φ, mul_neg]⟩

theorem HasWeakFirstOrderDerivOn.congr_ae {u v : E → V} {g₁ g₂ : E → W}
    (h : HasWeakFirstOrderDerivOn A μ Ω u g₁) (huv : u =ᵐ[μ.restrict Ω] v)
    (hg : g₁ =ᵐ[μ.restrict Ω] g₂) : HasWeakFirstOrderDerivOn A μ Ω v g₂ :=
  ⟨h.1.congr huv, h.2.1.congr hg, fun φ ↦ by
    rw [← integral_inner_congr_ae_of_tsupport_subset huv
        ((tsupport_firstOrderApply_subset (adjointSymbolCLM A) φ).trans φ.tsupport_subset),
      ← integral_inner_congr_ae_of_tsupport_subset hg φ.tsupport_subset, h.2.2 φ]⟩

theorem HasWeakFirstOrderDerivOn.mono {u : E → V} {g : E → W}
    (h : HasWeakFirstOrderDerivOn A μ Ω u g) (hΩ : Ω' ≤ Ω) : HasWeakFirstOrderDerivOn A μ Ω' u g :=
  ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, fun φ ↦
    h.2.2 ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- Testing against `𝓓^{1}(Ω, W)` is equivalent to testing against smooth `𝓓(Ω, W)` when
`u` and `g` are locally integrable on `Ω`. -/
theorem hasWeakFirstOrderDerivOn_iff_testFunction [OpensMeasurableSpace E] {u : E → V}
    {g : E → W} (hu : LocallyIntegrableOn u Ω μ) (hg : LocallyIntegrableOn g Ω μ) :
    HasWeakFirstOrderDerivOn A μ Ω u g ↔ ∀ φ : 𝓓(Ω, W),
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ x, ⟪g x, φ x⟫_ℝ ∂μ := by
  refine ⟨fun h φ ↦ h.2.2 (toTestFunctionOne φ), fun h ↦ ⟨hu, hg, fun φ ↦ ?_⟩⟩
  obtain ⟨K, C₁, -, -, hC₁, happrox⟩ := exists_testFunction_approx_inner (adjointSymbolCLM A) hu φ
  have hgK : 0 ≤ ∫ x in K, ‖g x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set δ : ℝ := ε / (C₁ + ∫ x in K, ‖g x‖ ∂μ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ψ, -, -, hψ₁, hψ₂⟩ := happrox hδ
  calc dist (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) (-∫ x, ⟪g x, φ x⟫_ℝ ∂μ)
      ≤ dist (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ)
          (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ) +
        dist (-∫ x, ⟪g x, ψ x⟫_ℝ ∂μ) (-∫ x, ⟪g x, φ x⟫_ℝ ∂μ) := by
        rw [← h ψ]; exact dist_triangle _ _ _
    _ = |∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ -
          ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ| +
        |∫ x, ⟪g x, ψ x⟫_ℝ ∂μ - ∫ x, ⟪g x, φ x⟫_ℝ ∂μ| := by
        rw [dist_comm, Real.dist_eq, dist_neg_neg, Real.dist_eq]
    _ ≤ C₁ * δ + (∫ x in K, ‖g x‖ ∂μ) * δ := add_le_add hψ₁ (hψ₂ g hg)
    _ ≤ 0 + ε := by
        rw [zero_add, ← add_mul]; dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Almost-everywhere uniqueness of weak `A`-derivatives.** -/
theorem HasWeakFirstOrderDerivOn.ae_eq [BorelSpace E] {u : E → V} {g₁ g₂ : E → W}
    (h₁ : HasWeakFirstOrderDerivOn A μ Ω u g₁) (h₂ : HasWeakFirstOrderDerivOn A μ Ω u g₂) :
    g₁ =ᵐ[μ.restrict Ω] g₂ := by
  set b := stdOrthonormalBasis ℝ W
  have hentry (i) : (fun x ↦ ⟪g₁ x - g₂ x, b i⟫_ℝ) =ᵐ[μ.restrict Ω] 0 := by
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪g₁ x - g₂ x, b i⟫_ℝ) Ω μ := by
      simpa only [Function.comp_def, Pi.sub_apply, innerSLFlip_apply_apply] using
        (innerSLFlip ℝ (b i)).locallyIntegrableOn_comp (h₁.2.1.sub h₂.2.1)
    have hz := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc hψs ↦ by
      let φ : 𝓓^{1}(Ω, W) := toTestFunctionOne (TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ (b i)) ⟨ψ, hψ, hψc, hψs⟩)
      have h0 : ∫ x, ⟪g₁ x - g₂ x, φ x⟫_ℝ ∂μ = 0 := by
        simp_rw [inner_sub_left]
        rw [integral_sub (integrable_inner_of_continuous_tsupport h₁.2.1 φ.continuous
            φ.hasCompactSupport φ.tsupport_subset) (integrable_inner_of_continuous_tsupport h₂.2.1
            φ.continuous φ.hasCompactSupport φ.tsupport_subset),
          neg_injective ((h₁.2.2 φ).symm.trans (h₂.2.2 φ)), sub_self]
      simpa only [show ∀ x, φ x = ψ x • b i from fun x ↦ by simp [φ],
        real_inner_smul_right, smul_eq_mul] using h0
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    exact hz.mono fun x hx hxΩ ↦ hx hxΩ
  filter_upwards [Filter.eventually_all.2 hentry] with x hx
  refine sub_eq_zero.mp ?_; rw [← b.sum_repr' (g₁ x - g₂ x)]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [real_inner_comm, hx i]

private theorem sum_inner_mul_inner_comm {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : OrthonormalBasis ι ℝ F) (x y : F) :
    ∑ j, ⟪y, b j⟫_ℝ * ⟪x, b j⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← b.sum_inner_mul_inner x y]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm (b j), real_inner_comm (b j), mul_comm]

/-- **Consistency with weak Fréchet derivatives.** -/
theorem HasWeakFDerivOn.hasWeakFirstOrderDerivOn [OpensMeasurableSpace E] {u : E → V}
    {U : E → E →L[ℝ] V} (h : HasWeakFDerivOn μ Ω u U) : HasWeakFirstOrderDerivOn A μ Ω u
      (fun x ↦ ∑ i, A (stdOrthonormalBasis ℝ E i) (U x (stdOrthonormalBasis ℝ E i))) := by
  set bE := stdOrthonormalBasis ℝ E; set bW := stdOrthonormalBasis ℝ W
  set g : E → W := fun x ↦ ∑ i, A (bE i) (U x (bE i))
  have hg_loc : LocallyIntegrableOn g Ω μ := locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦
    (A (bE i)).locallyIntegrableOn_comp (h.hasWeakLineDerivOn (bE i)).locallyIntegrableOn_deriv
  refine (hasWeakFirstOrderDerivOn_iff_testFunction h.locallyIntegrableOn hg_loc).mpr fun ψ ↦ ?_
  have hcomp (i j) : HasWeakLineDerivOn μ Ω (fun x ↦ ⟪A (bE i) (u x), bW j⟫_ℝ)
      (fun x ↦ ⟪A (bE i) (U x (bE i)), bW j⟫_ℝ) (bE i) := by
    simpa only [ContinuousLinearMap.comp_apply, innerSLFlip_apply_apply] using
      (h.hasWeakLineDerivOn (bE i)).clm_comp ((innerSLFlip ℝ (bW j)).comp (A (bE i)))
  let ψj : Fin (Module.finrank ℝ W) → 𝓓(Ω, ℝ) :=
    fun j ↦ TestFunction.postcompCLM (innerSL ℝ (bW j)) ψ
  have hψj (j) (x : E) : (ψj j : E → ℝ) x = ⟪ψ x, bW j⟫_ℝ := by simp [ψj, real_inner_comm]
  have hdψj (i j) (x : E) :
      lineDeriv ℝ (ψj j : E → ℝ) x (bE i) = ⟪fderiv ℝ (ψ : E → W) x (bE i), bW j⟫_ℝ := by
    have hf := (innerSL ℝ (bW j)).hasFDerivAt.comp x
      (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hcoe : (ψj j : E → ℝ) = ⇑(innerSL ℝ (bW j)) ∘ ⇑ψ := rfl
    rw [hcoe, (hf.hasLineDerivAt (bE i)).lineDeriv]; simp [real_inner_comm]
  have hintL (i j) := integrable_lineDeriv_smul_of_locallyIntegrableOn
    (hcomp i j).locallyIntegrableOn (ψj j) (bE i)
  have hintR (i j) := (ψj j).integrable_smul (hcomp i j).locallyIntegrableOn_deriv
  calc ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ
      = ∫ x, ∑ i, ∑ j, lineDeriv ℝ (ψj j : E → ℝ) x (bE i) • ⟪A (bE i) (u x), bW j⟫_ℝ ∂μ := by
        congr 1 with x; simp only [firstOrderApply_def, adjointSymbolCLM_apply, inner_sum,
          inner_adjointSymbol_right, hdψj, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (sum_inner_mul_inner_comm bW _ _).symm
    _ = ∑ i, ∑ j, ∫ x, lineDeriv ℝ (ψj j : E → ℝ) x (bE i) • ⟪A (bE i) (u x), bW j⟫_ℝ ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hintL i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hintL i j
    _ = ∑ i, ∑ j, -∫ x, (ψj j : E → ℝ) x • ⟪A (bE i) (U x (bE i)), bW j⟫_ℝ ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          (hcomp i j).integral_lineDeriv_smul_eq_neg_integral_smul (ψj j)
    _ = -∫ x, ⟪g x, ψ x⟫_ℝ ∂μ := by
        rw [show ∑ i, ∑ j, -∫ x, (ψj j : E → ℝ) x • ⟪A (bE i) (U x (bE i)), bW j⟫_ℝ ∂μ =
            -∫ x, ∑ i, ∑ j, (ψj j : E → ℝ) x • ⟪A (bE i) (U x (bE i)), bW j⟫_ℝ ∂μ by
          simp_rw [Finset.sum_neg_distrib]; congr 1
          rw [integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hintR i j]
          exact Finset.sum_congr rfl fun i _ ↦
            (integral_finsetSum Finset.univ fun j _ ↦ hintR i j).symm]
        congr 1; congr 1 with x; simp only [g, sum_inner, hψj, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ sum_inner_mul_inner_comm bW _ _

/-- **Consistency with classical `C¹` derivatives.** -/
theorem hasWeakFirstOrderDerivOn_of_contDiffOn [BorelSpace E] [μ.IsAddHaarMeasure]
    {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakFirstOrderDerivOn A μ Ω u (firstOrderApply A u) := by
  simpa only [← funext (firstOrderApply_def A u)] using
    OperatorBV.HasWeakFDerivOn.hasWeakFirstOrderDerivOn (A := A)
      (hasWeakFDerivOn_of_differentiableOn (μ := μ)
        ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
          Ω.isOpen.measurableSet)
        fun _ hx ↦ (hu.differentiableOn one_ne_zero).differentiableAt
          (Ω.isOpen.mem_nhds hx))

/-- A function with weak `A`-derivative `g` on `Ω` satisfies `|A u|(Ω) ≤ ∫⁻_Ω ‖g‖ₑ ∂μ`. -/
theorem HasWeakFirstOrderDerivOn.aTotalVariationOn_le_setLIntegral_enorm [OpensMeasurableSpace E]
    {u : E → V} {g : E → W} (h : HasWeakFirstOrderDerivOn A μ Ω u g) :
    aTotalVariationOn A μ Ω u ≤ ∫⁻ x in Ω, ‖g x‖ₑ ∂μ := by
  refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_; rw [h.2.2 φ]
  refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs, ← lintegral_indicator Ω.isOpen.measurableSet]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  by_cases hx : x ∈ (Ω : Set E)
  · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((abs_real_inner_le_norm (g x) (φ x)).trans (mul_le_of_le_one_right (norm_nonneg _) (hφ x)))
  · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]

/-- Against an additive Haar measure, `HasWeakFirstOrderDerivOn A μ Ω u g` gives
`aTotalVariationOn A μ Ω u = ∫⁻ x in Ω, ‖g x‖ₑ ∂μ`. -/
theorem HasWeakFirstOrderDerivOn.aTotalVariationOn_eq_setLIntegral_enorm [BorelSpace E]
    [μ.IsAddHaarMeasure] {u : E → V} {g : E → W} (h : HasWeakFirstOrderDerivOn A μ Ω u g) :
    aTotalVariationOn A μ Ω u = ∫⁻ x in Ω, ‖g x‖ₑ ∂μ := by
  refine le_antisymm h.aTotalVariationOn_le_setLIntegral_enorm ?_
  let toDualW : W →L[ℝ] StrongDual ℝ W :=
    (InnerProductSpace.toDual ℝ W).toContinuousLinearEquiv.toContinuousLinearMap
  set G : E → W →L[ℝ] ℝ := fun x ↦ toDualW (g x)
  have hG : LocallyIntegrableOn G Ω μ := toDualW.locallyIntegrableOn_comp h.2.1
  have hnorm : (fun x ↦ ‖g x‖ₑ) = fun x ↦ ‖G x‖ₑ := funext fun x ↦ by
    change ‖g x‖ₑ = ‖(InnerProductSpace.toDual ℝ W) (g x)‖ₑ; rw [LinearIsometryEquiv.eNorm_map]
  rw [hnorm, ← hG.iSup_ofReal_integral_apply_eq_setLIntegral_enorm]
  refine iSup₂_le fun φ hφ ↦ ?_
  rw [show ∫ x, G x (φ x) ∂μ = ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A)
      (-toTestFunctionOne φ : 𝓓^{1}(Ω, W)) x⟫_ℝ ∂μ by
    rw [h.2.2 (-toTestFunctionOne φ)]; simp [G, toDualW, ← integral_neg]]
  exact ofReal_integral_le_aTotalVariationOn (-toTestFunctionOne φ) fun x ↦ by
    simpa [toTestFunctionOne] using hφ x

end WeakFirstOrderDeriv

end OperatorBV

namespace ContDiffOn

open OperatorBV

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E}

/-- **Smooth formula on `Ω`.** -/
theorem aTotalVariationOn_eq_setLIntegral_enorm [BorelSpace E]
    [μ.IsAddHaarMeasure] {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) :
    aTotalVariationOn A μ Ω u = ∫⁻ x in Ω, ‖firstOrderApply A u x‖ₑ ∂μ :=
  (hasWeakFirstOrderDerivOn_of_contDiffOn hu).aTotalVariationOn_eq_setLIntegral_enorm

end ContDiffOn

namespace ContDiff

open OperatorBV

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E}

/-- **Smooth formula.** -/
theorem aTotalVariationOn_eq_setLIntegral_enorm [BorelSpace E] [μ.IsAddHaarMeasure]
    {u : E → V} (hu : ContDiff ℝ 1 u) :
    aTotalVariationOn A μ Ω u = ∫⁻ x in Ω, ‖firstOrderApply A u x‖ₑ ∂μ :=
  hu.contDiffOn.aTotalVariationOn_eq_setLIntegral_enorm

end ContDiff

namespace OperatorBV

section WeakFirstOrderDeriv

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω Ω' : Opens E}

/-- **Kernel vanishing.** Any `C¹` solution `P` of `A(D) P = 0` on `Ω` has `|A P|(Ω) = 0`. -/
theorem aTotalVariationOn_eq_zero_of_contDiffOn [BorelSpace E] [μ.IsAddHaarMeasure]
    {P : E → V} (hP : ContDiffOn ℝ 1 P Ω) (hAP : ∀ x ∈ (Ω : Set E), firstOrderApply A P x = 0) :
    aTotalVariationOn A μ Ω P = 0 := by
  rw [hP.aTotalVariationOn_eq_setLIntegral_enorm,
    setLIntegral_congr_fun Ω.isOpen.measurableSet (g := fun _ ↦ 0) fun x hx ↦ by simp [hAP x hx],
    lintegral_zero]

/-- **Kernel invariance.** Adding a `C¹` solution `P` of `A(D) P = 0` on `Ω` leaves
`aTotalVariationOn` unchanged for locally integrable `u`. -/
theorem aTotalVariationOn_add_of_firstOrderApply_eq_zero [BorelSpace E] [μ.IsAddHaarMeasure]
    {u P : E → V} (hu : LocallyIntegrableOn u Ω μ) (hP : ContDiffOn ℝ 1 P Ω)
    (hAP : ∀ x ∈ (Ω : Set E), firstOrderApply A P x = 0) :
    aTotalVariationOn A μ Ω (u + P) = aTotalVariationOn A μ Ω u := by
  have hP0 := aTotalVariationOn_eq_zero_of_contDiffOn (μ := μ) hP hAP
  refine le_antisymm ((aTotalVariationOn_add_le hu).trans (by rw [hP0, add_zero])) ?_
  calc aTotalVariationOn A μ Ω u = aTotalVariationOn A μ Ω ((u + P) + (-P)) := by simp
    _ ≤ aTotalVariationOn A μ Ω (u + P) + aTotalVariationOn A μ Ω (-P) :=
        aTotalVariationOn_add_le
          (hu.add (hP.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet))
    _ = aTotalVariationOn A μ Ω (u + P) := by rw [aTotalVariationOn_neg, hP0, add_zero]
end WeakFirstOrderDeriv

/-! ### Section 4: Whole-Space Mollification and Convolution Bounds -/

section Mollification
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E}
  {Ω Ω' : Opens E} {u : E → V} {ρ : E → ℝ}

/-- Translating `u` from `Ω` back to `Ω'` does not increase `aTotalVariationOn` when
`Ω' + h ⊆ Ω`. -/
theorem aTotalVariationOn_comp_add_right_le [μ.IsAddRightInvariant] {h : E}
    (hVO : MapsTo (· + h) Ω' Ω) :
    aTotalVariationOn A μ Ω' (fun x ↦ u (x + h)) ≤ aTotalVariationOn A μ Ω u := by
  refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hts : tsupport (fun y : E ↦ φ (y - h)) ⊆ Ω := fun y hy ↦ by
    rw [tsupport_comp_sub_right] at hy; simpa using hVO (φ.tsupport_subset hy)
  let ψ : 𝓓^{1}(Ω, W) := ⟨fun y ↦ φ (y - h), φ.contDiff.comp (contDiff_id.sub contDiff_const),
    by simpa [sub_eq_add_neg, Function.comp_def, Homeomorph.addRight] using
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-h)), hts⟩
  have hψd (y : E) : firstOrderApply (adjointSymbolCLM A) ψ y =
      firstOrderApply (adjointSymbolCLM A) φ (y - h) := by
    have hψ : (ψ : E → W) = fun z ↦ φ (z - h) := rfl
    rw [firstOrderApply_def, firstOrderApply_def, hψ]; simp only [fderiv_comp_sub]
  rw [show ∫ x, ⟪u (x + h), firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ =
      ∫ y, ⟪u y, firstOrderApply (adjointSymbolCLM A) ψ y⟫_ℝ ∂μ by
    simpa only [hψd, add_sub_cancel_right] using integral_add_right_eq_self (μ := μ)
      (fun y ↦ ⟪u y, firstOrderApply (adjointSymbolCLM A) ψ y⟫_ℝ) h]
  exact ofReal_integral_le_aTotalVariationOn ψ fun y ↦ by simpa [ψ] using hφ (y - h)

private theorem integral_inner_convolution_eq [SFinite μ] [μ.IsAddRightInvariant]
    {g : E → V} {s : Set E} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hρ : Integrable ρ μ) (hρc : HasCompactSupport ρ) (hu : LocallyIntegrableOn u s μ)
    (hs : ∀ t ∈ tsupport ρ, ∀ x ∈ tsupport g, x - t ∈ s) :
    ∫ x, ⟪(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x, g x⟫_ℝ ∂μ =
      ∫ t, ρ t * ∫ x, ⟪u (x - t), g x⟫_ℝ ∂μ ∂μ := by
  set K := (fun p : E × E ↦ p.1 - p.2) '' (tsupport g ×ˢ tsupport ρ)
  have hK : IsCompact K := (hgc.isCompact.prod hρc.isCompact).image (by fun_prop)
  have hKs : K ⊆ s := by rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact hs t ht x hx
  have hmem {x t : E} (hx : g x ≠ 0) (ht : ρ t ≠ 0) : x - t ∈ K :=
    Set.mem_image_of_mem _ (Set.mk_mem_prod (subset_tsupport _ hx) (subset_tsupport _ ht))
  have hw : Integrable (K.indicator u) μ :=
    (hu.integrableOn_compact_subset hKs hK).integrable_indicator hK.measurableSet
  have hconv_int := hρ.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hw
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hint : Integrable (fun p : E × E ↦ ⟪ρ p.2 • K.indicator u (p.1 - p.2), g p.1⟫_ℝ)
      (μ.prod μ) := Integrable.mono' (hconv_int.norm.const_mul C)
    (continuous_inner.comp_aestronglyMeasurable₂ hconv_int.aestronglyMeasurable
      (hg.comp continuous_fst).aestronglyMeasurable) (.of_forall fun p ↦
      (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hC p.1) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  calc ∫ x, ⟪(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x, g x⟫_ℝ ∂μ
      = ∫ x, ∫ t, ⟪ρ t • K.indicator u (x - t), g x⟫_ℝ ∂μ ∂μ := by
        refine integral_congr_ae
          ((hρ.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hw).mono fun x hx ↦ ?_)
        dsimp only; by_cases hgx : g x = 0; · simp [hgx]
        have heq := convolution_indicator_eq_of_forall_sub_mem (μ := μ)
          (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := ρ) (g := u) (s := K) (x := x)
          fun t ht ↦ hmem hgx ht
        rw [← heq, convolution_def]
        change (innerSLFlip ℝ (g x)) (∫ t, (ContinuousLinearMap.lsmul ℝ ℝ (ρ t))
          (K.indicator u (x - t)) ∂μ) = ∫ t, (innerSLFlip ℝ (g x))
            ((ContinuousLinearMap.lsmul ℝ ℝ (ρ t)) (K.indicator u (x - t))) ∂μ
        exact ((innerSLFlip ℝ (g x)).integral_comp_comm hx.integrable).symm
    _ = ∫ t, ∫ x, ⟪ρ t • K.indicator u (x - t), g x⟫_ℝ ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ t, ρ t * ∫ x, ⟪u (x - t), g x⟫_ℝ ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
        by_cases hρt : ρ t = 0; · simp [hρt]
        simp_rw [real_inner_smul_left]; rw [integral_const_mul]
        refine congrArg (ρ t * ·) (integral_congr_ae (.of_forall fun x ↦ ?_)); dsimp only
        by_cases hgx : g x = 0; · simp [hgx]
        rw [Set.indicator_of_mem (hmem hgx hρt)]

/-- **Convolution estimate for `aTotalVariationOn`.** -/
theorem aTotalVariationOn_convolution_le [SFinite μ] [μ.IsAddRightInvariant]
    (hρ : Integrable ρ μ) (hρc : HasCompactSupport ρ) (hu : LocallyIntegrableOn u Ω μ)
    (hΩ : ∀ t ∈ tsupport ρ, ∀ x ∈ Ω', x - t ∈ Ω) :
    aTotalVariationOn A μ Ω' (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) ≤
      (∫⁻ t, ‖ρ t‖ₑ ∂μ) * aTotalVariationOn A μ Ω u := by
  refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  set g := firstOrderApply (adjointSymbolCLM A) φ
  have htrans (t : E) (ht : t ∈ tsupport ρ) :
      ‖∫ x, ⟪u (x - t), g x⟫_ℝ ∂μ‖ₑ ≤ aTotalVariationOn A μ Ω u := by
    rw [Real.eNorm_eq_ofReal_abs]; simp_rw [sub_eq_add_neg]
    exact (ofReal_abs_integral_le_aTotalVariationOn φ hφ).trans
      (aTotalVariationOn_comp_add_right_le fun x hx ↦ by simpa [sub_eq_add_neg] using hΩ t ht x hx)
  rw [integral_inner_convolution_eq
    (continuous_firstOrderApply_of_contDiff (adjointSymbolCLM A) φ.contDiff)
    (hasCompactSupport_firstOrderApply (adjointSymbolCLM A) φ.hasCompactSupport) hρ hρc hu
    fun t ht x hx ↦
      hΩ t ht x (φ.tsupport_subset (tsupport_firstOrderApply_subset (adjointSymbolCLM A) φ hx))]
  calc ENNReal.ofReal (∫ t, ρ t * ∫ x, ⟪u (x - t), g x⟫_ℝ ∂μ ∂μ)
      ≤ ‖∫ t, ρ t * ∫ x, ⟪u (x - t), g x⟫_ℝ ∂μ ∂μ‖ₑ := Real.ofReal_le_eNorm _
    _ ≤ ∫⁻ t, ‖ρ t‖ₑ * ‖∫ x, ⟪u (x - t), g x⟫_ℝ ∂μ‖ₑ ∂μ := by
        simpa only [eNorm_mul] using
          eNorm_integral_le_lintegral_eNorm fun t ↦ ρ t * ∫ x, ⟪u (x - t), g x⟫_ℝ ∂μ
    _ ≤ ∫⁻ t, ‖ρ t‖ₑ * aTotalVariationOn A μ Ω u ∂μ := lintegral_mono fun t ↦ by
        by_cases ht : t ∈ tsupport ρ; · exact mul_le_mul_right (htrans t ht) _
        · simp [image_eq_zero_of_notMem_tsupport ht]
    _ = (∫⁻ t, ‖ρ t‖ₑ ∂μ) * aTotalVariationOn A μ Ω u :=
        lintegral_mul_const'' _ hρ.aemeasurable.eNorm

end Mollification

end OperatorBV

namespace ContDiffBump

open OperatorBV

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E}
  {Ω Ω' : Opens E} {u : E → V}

/-- **Mollification does not increase `aTotalVariationOn`.** -/
theorem aTotalVariationOn_normed_convolution_le [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : E))
    (hu : LocallyIntegrableOn u Ω μ) (hΩ : ∀ x ∈ Ω', closedBall x φ.rOut ⊆ Ω) :
    aTotalVariationOn A μ Ω' (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) ≤
      aTotalVariationOn A μ Ω u := by
  have hnorm : ∫⁻ t, ‖φ.normed μ t‖ₑ ∂μ = 1 := by
    simp_rw [Real.eNorm_of_nonneg (φ.nonneg_normed _)]
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  simpa [hnorm] using aTotalVariationOn_convolution_le φ.integrable_normed
    φ.hasCompactSupport_normed hu fun t ht x hx ↦ hΩ x hx <| by
      rw [φ.tsupport_normed_eq, mem_closedBall_zero_iff] at ht; simpa [dist_eq_norm] using ht

end ContDiffBump

namespace OperatorBV

section Mollification

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E}
  {u : E → V} [μ.IsAddHaarMeasure]

/-- **Whole-space mollification convergence.** -/
theorem tendsto_aTotalVariationOn_normed_convolution {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : E)} (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hu : LocallyIntegrable u μ) : Tendsto (fun i ↦
      aTotalVariationOn A μ ⊤ ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u))
      l (𝓝 (aTotalVariationOn A μ ⊤ u)) := by
  rcases l.eq_or_neBot with rfl | _; · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le (aTotalVariationOn_le_liminf
    (.of_forall fun i ↦ ((φ i).hasCompactSupport_normed.continuous_convolution_left _
      (φ i).continuous_normed hu).locallyIntegrable.locallyIntegrableOn _)
    (hu.locallyIntegrableOn _) fun K hK _ ↦
      tendsto_setLIntegral_enorm_normed_convolution_sub hφ hu hK)
    (limsup_le_of_le (h := .of_forall fun i ↦ (φ i).aTotalVariationOn_normed_convolution_le
      (hu.locallyIntegrableOn _) fun _ _ ↦ subset_univ _))
end Mollification

/-! ### Section 5: The Banach Space `BVA A μ Ω` and `StrictTendstoBVA` -/

section MemBVA
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω Ω' : Opens E} {u v : E → V}

/-- `MemBVA A μ Ω u` means `u` is integrable on `Ω` with finite `A`-total variation on `Ω`. -/
def MemBVA (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) (u : E → V) : Prop :=
  IntegrableOn u Ω μ ∧ aTotalVariationOn A μ Ω u < ⊤

theorem memBVA_def : MemBVA A μ Ω u = (IntegrableOn u Ω μ ∧ aTotalVariationOn A μ Ω u < ⊤) := (rfl)

@[simp, grind =] theorem memBVA_iff :
    MemBVA A μ Ω u ↔ IntegrableOn u Ω μ ∧ aTotalVariationOn A μ Ω u < ⊤ := (Iff.rfl)

theorem MemBVA.integrableOn (hu : MemBVA A μ Ω u) : IntegrableOn u Ω μ := hu.1

theorem MemBVA.aTotalVariationOn_lt_top (hu : MemBVA A μ Ω u) :
    aTotalVariationOn A μ Ω u < ⊤ := hu.2

theorem MemBVA.mono (hu : MemBVA A μ Ω u) (hΩ : Ω' ≤ Ω) : MemBVA A μ Ω' u :=
  ⟨hu.1.mono_set hΩ, (aTotalVariationOn_mono hΩ).trans_lt hu.2⟩

theorem memBVA_congr_ae (h : u =ᵐ[μ.restrict Ω] v) : MemBVA A μ Ω u ↔ MemBVA A μ Ω v := by
  rw [memBVA_iff, memBVA_iff, aTotalVariationOn_congr_ae h]
  exact and_congr (integrable_congr h) Iff.rfl

theorem MemBVA.zero : MemBVA A μ Ω 0 := ⟨integrableOn_zero, by simp⟩

theorem MemBVA.neg (hu : MemBVA A μ Ω u) : MemBVA A μ Ω (-u) := ⟨hu.1.neg, by simpa using hu.2⟩

theorem memBVA_neg_iff : MemBVA A μ Ω (-u) ↔ MemBVA A μ Ω u :=
  ⟨fun hu ↦ by simpa using hu.neg, MemBVA.neg⟩

theorem MemBVA.smul (hu : MemBVA A μ Ω u) (c : ℝ) : MemBVA A μ Ω (c • u) :=
  ⟨hu.1.smul c, by rw [aTotalVariationOn_smul]; exact ENNReal.mul_lt_top (by finiteness) hu.2⟩

theorem MemBVA.add [OpensMeasurableSpace E] (hu : MemBVA A μ Ω u) (hv : MemBVA A μ Ω v) :
    MemBVA A μ Ω (u + v) :=
  ⟨hu.1.add hv.1, (aTotalVariationOn_add_le hu.1.locallyIntegrableOn).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)⟩

theorem MemBVA.sub [OpensMeasurableSpace E] (hu : MemBVA A μ Ω u) (hv : MemBVA A μ Ω v) :
    MemBVA A μ Ω (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

variable [OpensMeasurableSpace E]

/-- The submodule of `L¹(Ω; V)` consisting of classes with finite `aTotalVariationOn`. -/
def bvaSubmodule (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) :
    Submodule ℝ (E →₁[μ.restrict Ω] V) where
  carrier := {u | aTotalVariationOn A μ Ω u < ⊤}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [aTotalVariationOn_congr_ae (Lp.coeFn_zero V 1 (μ.restrict Ω)), aTotalVariationOn_zero]
    exact ENNReal.zero_lt_top
  add_mem' := by
    intro u v hu hv; simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [aTotalVariationOn_congr_ae (Lp.coeFn_add u v)]
    exact (aTotalVariationOn_add_le (IntegrableOn.locallyIntegrableOn
      (L1.integrable_coeFn u))).trans_lt (ENNReal.add_lt_top.mpr ⟨hu, hv⟩)
  smul_mem' := by
    intro c u hu; simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [aTotalVariationOn_congr_ae (Lp.coeFn_smul c u), aTotalVariationOn_smul]
    exact ENNReal.mul_lt_top (by finiteness) hu

@[simp, grind =] theorem mem_bvaSubmodule_iff (u : E →₁[μ.restrict Ω] V) :
    u ∈ bvaSubmodule A μ Ω ↔ aTotalVariationOn A μ Ω u < ⊤ := (Iff.rfl)

/-- Almost-everywhere classes of integrable functions `u : E → V` with finite `A`-total variation
on `Ω`, equipped with the complete norm `‖u‖_{L¹(Ω)} + |A u|(Ω)`. -/
structure BVA (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) where
  /-- The underlying `L¹(Ω; V)` class inside `bvaSubmodule`. -/
  toSubmodule : bvaSubmodule A μ Ω

namespace BVA
/-- The underlying `L¹(Ω; V)` class of a `BVA` element. -/
def toLp (u : BVA A μ Ω) : E →₁[μ.restrict Ω] V := u.toSubmodule.val

instance : CoeFun (BVA A μ Ω) (fun _ ↦ E → V) := ⟨fun u ↦ u.toLp⟩

theorem toLp_injective : Function.Injective (toLp : BVA A μ Ω → E →₁[μ.restrict Ω] V) := by
  rintro ⟨u⟩ ⟨v⟩ h; congr 1; exact Subtype.ext h

@[ext] theorem ext {u v : BVA A μ Ω} (h : (u : E → V) =ᵐ[μ.restrict Ω] v) : u = v :=
  toLp_injective (Lp.ext h)

theorem integrableOn (u : BVA A μ Ω) : IntegrableOn (u : E → V) Ω μ := L1.integrable_coeFn u.toLp

theorem aTotalVariationOn_lt_top (u : BVA A μ Ω) : aTotalVariationOn A μ Ω u < ⊤ :=
    u.toSubmodule.property

theorem memBVA (u : BVA A μ Ω) : MemBVA A μ Ω u := ⟨u.integrableOn, u.aTotalVariationOn_lt_top⟩

/-- Construct a `BVA` class from a function satisfying `MemBVA`. -/
def ofFunction (u : E → V) (hu : MemBVA A μ Ω u) : BVA A μ Ω :=
  ⟨⟨hu.integrableOn.integrable.toL1 u, (mem_bvaSubmodule_iff _).mpr <| by
    rw [aTotalVariationOn_congr_ae hu.integrableOn.integrable.coeFn_toL1]
    exact hu.aTotalVariationOn_lt_top⟩⟩

theorem toLp_ofFunction (u : E → V) (hu : MemBVA A μ Ω u) :
    (ofFunction u hu).toLp = hu.integrableOn.integrable.toL1 u := (rfl)

theorem coeFn_ofFunction (u : E → V) (hu : MemBVA A μ Ω u) :
    (ofFunction u hu : E → V) =ᵐ[μ.restrict Ω] u := hu.integrableOn.integrable.coeFn_toL1

@[simp] theorem aTotalVariationOn_ofFunction (u : E → V) (hu : MemBVA A μ Ω u) :
    aTotalVariationOn A μ Ω (ofFunction u hu) = aTotalVariationOn A μ Ω u :=
  aTotalVariationOn_congr_ae (coeFn_ofFunction u hu)

@[simp] theorem ofFunction_coeFn (u : BVA A μ Ω) : ofFunction u u.memBVA = u :=
  ext (coeFn_ofFunction u u.memBVA)

instance : Zero (BVA A μ Ω) := ⟨⟨0⟩⟩

instance : Add (BVA A μ Ω) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩

instance : Neg (BVA A μ Ω) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩

instance : Sub (BVA A μ Ω) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩

instance : SMul ℝ (BVA A μ Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

instance : SMul ℕ (BVA A μ Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

instance : SMul ℤ (BVA A μ Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

@[simp] theorem toLp_zero : (0 : BVA A μ Ω).toLp = 0 := (rfl)

@[simp] theorem toLp_add (u v : BVA A μ Ω) : (u + v).toLp = u.toLp + v.toLp := (rfl)

@[simp] theorem toLp_neg (u : BVA A μ Ω) : (-u).toLp = -u.toLp := (rfl)

@[simp] theorem toLp_sub (u v : BVA A μ Ω) : (u - v).toLp = u.toLp - v.toLp := (rfl)

@[simp] theorem toLp_smul (c : ℝ) (u : BVA A μ Ω) : (c • u).toLp = c • u.toLp := (rfl)

@[simp] theorem toLp_nsmul (c : ℕ) (u : BVA A μ Ω) : (c • u).toLp = c • u.toLp := (rfl)

@[simp] theorem toLp_zsmul (c : ℤ) (u : BVA A μ Ω) : (c • u).toLp = c • u.toLp := (rfl)

instance : AddCommGroup (BVA A μ Ω) :=
  Function.Injective.addCommGroup toLp toLp_injective toLp_zero toLp_add toLp_neg toLp_sub
    (fun u n ↦ toLp_nsmul n u) (fun u n ↦ toLp_zsmul n u)

instance : Module ℝ (BVA A μ Ω) :=
  Function.Injective.module ℝ ({ toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } :
    BVA A μ Ω →+ (E →₁[μ.restrict Ω] V)) toLp_injective toLp_smul

theorem coeFn_sub (u v : BVA A μ Ω) :
    (u - v : BVA A μ Ω) =ᵐ[μ.restrict Ω] (u : E → V) - v := Lp.coeFn_sub u.toLp v.toLp

/-- The `BVA` norm is `‖u‖_{L¹(Ω)} + (aTotalVariationOn A μ Ω u).toReal`. -/
instance instNorm : Norm (BVA A μ Ω) where norm u := ‖u.toLp‖ + (aTotalVariationOn A μ Ω u).toReal

/-- Characteristic formula for the `BVA` norm. -/
theorem norm_def (u : BVA A μ Ω) : ‖u‖ = ‖u.toLp‖ + (aTotalVariationOn A μ Ω u).toReal := (rfl)

private theorem norm_smul_eq (c : ℝ) (u : BVA A μ Ω) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  rw [norm_def, norm_def, toLp_smul, aTotalVariationOn_congr_ae (Lp.coeFn_smul c u.toLp),
    aTotalVariationOn_smul]; simp [norm_smul, ENNReal.toReal_mul, mul_add]

/-- The `L¹`-plus-`A`-variation norm makes `BVA A μ Ω` a normed additive commutative group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BVA A μ Ω) :=
  let core : NormedSpace.Core ℝ (BVA A μ Ω) := {
    norm_nonneg u := add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    norm_smul c u := by exact norm_smul_eq c u
    norm_triangle u v := by
      rw [norm_def, norm_def, norm_def, toLp_add,
        aTotalVariationOn_congr_ae (Lp.coeFn_add u.toLp v.toLp)]
      have ht := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨u.aTotalVariationOn_lt_top.ne, v.aTotalVariationOn_lt_top.ne⟩)
        (aTotalVariationOn_add_le u.integrableOn.locallyIntegrableOn)
      rw [ENNReal.toReal_add u.aTotalVariationOn_lt_top.ne v.aTotalVariationOn_lt_top.ne] at ht
      linarith [norm_add_le u.toLp v.toLp]
    norm_eq_zero_iff u := ⟨fun h ↦ toLp_injective <| by
      rw [toLp_zero]; exact norm_eq_zero.mp (by
        have := ENNReal.toReal_nonneg (a := aTotalVariationOn A μ Ω u)
        rw [norm_def] at h; linarith [norm_nonneg u.toLp]),
      by rintro rfl; rw [norm_def, toLp_zero,
        aTotalVariationOn_congr_ae (Lp.coeFn_zero V 1 (μ.restrict Ω))]; simp⟩ }
  NormedAddCommGroup.ofCore core

/-- `BVA A μ Ω` is a normed real vector space. -/
instance instNormedSpace : NormedSpace ℝ (BVA A μ Ω) where
  norm_smul_le c u := by exact (norm_smul_eq c u).le

theorem norm_toLp_le (u : BVA A μ Ω) : ‖u.toLp‖ ≤ ‖u‖ := by
  rw [norm_def]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Forgetting finite `A`-total variation gives a continuous linear inclusion into `L¹(Ω; V)`. -/
def toLpCLM : BVA A μ Ω →L[ℝ] (E →₁[μ.restrict Ω] V) :=
  ({ toFun := toLp, map_add' := toLp_add, map_smul' := toLp_smul } :
    BVA A μ Ω →ₗ[ℝ] (E →₁[μ.restrict Ω] V)).mkContinuous 1 fun u ↦ by simpa using norm_toLp_le u

@[simp] theorem toLpCLM_apply (u : BVA A μ Ω) : toLpCLM u = u.toLp := (rfl)

theorem toLpCLM_injective : Function.Injective (toLpCLM : BVA A μ Ω →L[ℝ] _) := toLp_injective

private theorem variation_sub_limit_le {u : ℕ → BVA A μ Ω} {v : E →₁[μ.restrict Ω] V}
    (hv : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 v)) (N M : ℕ) {C : ℝ}
    (hbound : ∀ n ≥ N, ‖u n - u M‖ ≤ C) :
    aTotalVariationOn A μ Ω (v - (u M).toLp : E →₁[μ.restrict Ω] V) ≤ ENNReal.ofReal C := by
  refine aTotalVariationOn_le_of_tendsto_L1 (hv.sub tendsto_const_nhds) (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop N] with n hn; rw [← toLp_sub]
  exact (ENNReal.le_ofReal_iff_toReal_le (u n - u M).aTotalVariationOn_lt_top.ne
    ((norm_nonneg _).trans (hbound N le_rfl))).mpr
    ((le_add_of_nonneg_left (norm_nonneg (u n - u M).toLp)).trans (hbound n hn))

/-- Completeness of `BVA A μ Ω`: every Cauchy sequence for `‖u‖_{L¹} + |A u|(Ω)` converges. -/
instance instCompleteSpace : CompleteSpace (BVA A μ Ω) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
      ((toLpCLM (A := A) (μ := μ) (Ω := Ω)).uniformContinuous.comp_cauchySeq hu)
    have hv' : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 v) := hv
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hvar : aTotalVariationOn A μ Ω (v - (u N₀).toLp : E →₁[μ.restrict Ω] V) < ⊤ :=
      (variation_sub_limit_le hv' N₀ N₀ fun n hn ↦ by
        simpa only [dist_eq_norm] using (hN₀ n hn N₀ le_rfl).le).trans_lt (by finiteness)
    have hvBVA : MemBVA A μ Ω v := ⟨L1.integrable_coeFn v, by
      have hsum := aTotalVariationOn_add_le (A := A) (v := u N₀)
        (IntegrableOn.locallyIntegrableOn (L1.integrable_coeFn (v - (u N₀).toLp)))
      have hae : ((v - (u N₀).toLp : E →₁[μ.restrict Ω] V) : E → V) + u N₀ =ᵐ[μ.restrict Ω] v := by
        filter_upwards [Lp.coeFn_sub v (u N₀).toLp] with x hx
        simp only [Pi.add_apply, hx, Pi.sub_apply, sub_add_cancel]
      rw [aTotalVariationOn_congr_ae hae] at hsum
      exact hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hvar, (u N₀).aTotalVariationOn_lt_top⟩)⟩
    let f := ofFunction v hvBVA
    have hf : f.toLp = v := Integrable.toL1_coeFn v (L1.integrable_coeFn v)
    refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbound : ∀ m ≥ N, ‖u m - u n‖ ≤ ε / 4 := fun m hm ↦ by
      simpa only [dist_eq_norm] using (hN m hm n hn).le
    have hL1 : ‖v - (u n).toLp‖ ≤ ε / 4 := by
      refine le_of_tendsto (hv'.sub tendsto_const_nhds).norm ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [← toLp_sub]; exact (norm_toLp_le _).trans (hbound m hm)
    have hvarto := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ ε / 4)
      (variation_sub_limit_le hv' N n hbound)
    rw [dist_comm, dist_eq_norm, norm_def, toLp_sub, hf]; linarith

/-- Continuous linear restriction `BVA A μ Ω →L[ℝ] BVA A μ Ω'` when `Ω' ≤ Ω`. -/
def restrictL (hΩ : Ω' ≤ Ω) : BVA A μ Ω →L[ℝ] BVA A μ Ω' :=
  let R : (E →₁[μ.restrict Ω] V) →L[ℝ] (E →₁[μ.restrict Ω'] V) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hΩ le_rfl)
  let hR_coe (x : E →₁[μ.restrict Ω] V) : (R x : E → V) =ᵐ[μ.restrict Ω'] x :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hΩ le_rfl) x
  let hmem (u : BVA A μ Ω) : R u.toLp ∈ bvaSubmodule A μ Ω' := by
    rw [mem_bvaSubmodule_iff, aTotalVariationOn_congr_ae (hR_coe u.toLp)]
    exact (aTotalVariationOn_mono hΩ).trans_lt u.aTotalVariationOn_lt_top
  ({ toFun := fun u ↦ ⟨⟨R u.toLp, hmem u⟩⟩
     map_add' := fun u v ↦ toLp_injective (by
       change R (u + v).toLp = R u.toLp + R v.toLp; simp)
     map_smul' := fun c u ↦ toLp_injective (by
       change R (c • u).toLp = c • R u.toLp; simp) } :
     BVA A μ Ω →ₗ[ℝ] BVA A μ Ω').mkContinuous 1 fun u ↦ by
    have hL1 : ‖R u.toLp‖ ≤ ‖u.toLp‖ := by
      rw [Lp.norm_def, Lp.norm_def,
        ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]
      exact (eLpNorm_congr_ae (hR_coe u.toLp)).le.trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl))
    have htv : (aTotalVariationOn A μ Ω' (R u.toLp)).toReal ≤
        (aTotalVariationOn A μ Ω u).toReal :=
      ENNReal.toReal_mono u.aTotalVariationOn_lt_top.ne <| by
        rw [aTotalVariationOn_congr_ae (hR_coe u.toLp)]; exact aTotalVariationOn_mono hΩ
    change ‖(⟨⟨R u.toLp, hmem u⟩⟩ : BVA A μ Ω')‖ ≤ 1 * ‖u‖
    rw [norm_def, norm_def, one_mul]
    exact add_le_add hL1 htv

/-- `BVA.restrictL` agrees almost everywhere on `Ω'` with `u`. -/
theorem coeFn_restrictL (hΩ : Ω' ≤ Ω) (u : BVA A μ Ω) :
    (restrictL hΩ u : E → V) =ᵐ[μ.restrict Ω'] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using Measure.restrict_mono hΩ le_rfl) u.toLp

/-- `BVA.restrictL` does not increase `aTotalVariationOn`. -/
theorem aTotalVariationOn_restrictL_le (hΩ : Ω' ≤ Ω) (u : BVA A μ Ω) :
    aTotalVariationOn A μ Ω' (restrictL hΩ u) ≤ aTotalVariationOn A μ Ω u := by
  rw [aTotalVariationOn_congr_ae (coeFn_restrictL hΩ u)]
  exact aTotalVariationOn_mono hΩ

/-- `BVA.restrictL` is a contraction on `BVA`. -/
theorem norm_restrictL_le (hΩ : Ω' ≤ Ω) (u : BVA A μ Ω) : ‖restrictL hΩ u‖ ≤ ‖u‖ :=
  (ContinuousLinearMap.le_opNorm (restrictL hΩ) u).trans
    (mul_le_of_le_one_left (norm_nonneg u)
      (by unfold restrictL; exact LinearMap.mkContinuous_norm_le _ zero_le_one _))

end BVA
end MemBVA

section StrictConvergence
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace E]

/-- **Strict convergence in $\mathrm{BV}^{\mathbb{A}}(\Omega)$**: `u i → u₀` in `L¹(Ω; V)` and
`|A(u i)|(Ω) → |A u₀|(Ω)` along filter `l`. -/
def StrictTendstoBVA (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E)
    {ι : Type*} (u : ι → E → V) (u₀ : E → V) (l : Filter ι) : Prop :=
  Tendsto (fun i ↦ ∫⁻ x in Ω, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0) ∧
    Tendsto (fun i ↦ aTotalVariationOn A μ Ω (u i)) l (𝓝 (aTotalVariationOn A μ Ω u₀))

theorem strictTendstoBVA_def (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E)
    {ι : Type*} (u : ι → E → V) (u₀ : E → V) (l : Filter ι) :
    StrictTendstoBVA A μ Ω u u₀ l = (Tendsto (fun i ↦ ∫⁻ x in Ω, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0) ∧
      Tendsto (fun i ↦ aTotalVariationOn A μ Ω (u i)) l (𝓝 (aTotalVariationOn A μ Ω u₀))) := (rfl)

@[simp, grind =] theorem strictTendstoBVA_iff (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E)
    (Ω : Opens E) {ι : Type*} (u : ι → E → V) (u₀ : E → V) (l : Filter ι) :
    StrictTendstoBVA A μ Ω u u₀ l ↔ (Tendsto (fun i ↦ ∫⁻ x in Ω, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0) ∧
      Tendsto (fun i ↦ aTotalVariationOn A μ Ω (u i)) l (𝓝 (aTotalVariationOn A μ Ω u₀))) :=
  (Iff.rfl)

private theorem toReal_aTotalVariationOn_sub_le [OpensMeasurableSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E} (u v : BVA A μ Ω) :
    (aTotalVariationOn A μ Ω u).toReal - (aTotalVariationOn A μ Ω v).toReal ≤ ‖u - v‖ := by
  have htri := aTotalVariationOn_add_le (A := A) (μ := μ) (Ω := Ω) (v := v)
    (u - v).integrableOn.locallyIntegrableOn
  have hae : ((u - v : BVA A μ Ω) : E → V) + v =ᵐ[μ.restrict Ω] u := by
    filter_upwards [BVA.coeFn_sub u v] with x hx
    simp only [Pi.add_apply, hx, Pi.sub_apply, sub_add_cancel]
  rw [aTotalVariationOn_congr_ae hae] at htri
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(u - v).aTotalVariationOn_lt_top.ne, v.aTotalVariationOn_lt_top.ne⟩) htri
  rw [ENNReal.toReal_add (u - v).aTotalVariationOn_lt_top.ne v.aTotalVariationOn_lt_top.ne] at hle
  have hnorm_ge : (aTotalVariationOn A μ Ω ((u - v : BVA A μ Ω) : E → V)).toReal ≤ ‖u - v‖ := by
    rw [BVA.norm_def]; exact le_add_of_nonneg_left (norm_nonneg (u - v).toLp)
  linarith

/-- Norm convergence in `BVA A μ Ω` implies strict convergence. -/
theorem StrictTendstoBVA.of_tendsto_bva [OpensMeasurableSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E}
    {ι : Type*} {l : Filter ι} {u : ι → BVA A μ Ω} {u₀ : BVA A μ Ω} (h : Tendsto u l (𝓝 u₀)) :
    StrictTendstoBVA A μ Ω (fun i ↦ (u i : E → V)) (u₀ : E → V) l := by
  refine ⟨?_, ?_⟩
  · have hnorm : Tendsto (fun i ↦ ‖(u i).toLp - u₀.toLp‖ₑ) l (𝓝 0) := by
      simpa only [Function.comp_def, BVA.toLpCLM_apply, tendsto_iff_edist_tendsto_0,
        eDist_eq_eNorm_sub] using
        ((BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)).continuous.tendsto u₀).comp h
    refine hnorm.congr fun i ↦ ?_
    rw [MeasureTheory.Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    exact lintegral_congr_ae ((Lp.coeFn_sub (u i).toLp u₀.toLp).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply])
  · have hreal : Tendsto (fun i ↦ (aTotalVariationOn A μ Ω (u i)).toReal) l
        (𝓝 (aTotalVariationOn A μ Ω u₀).toReal) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with i hi
      rw [Real.dist_eq, abs_lt]
      have h1 := toReal_aTotalVariationOn_sub_le (u i) u₀
      have h2 := toReal_aTotalVariationOn_sub_le u₀ (u i)
      rw [norm_sub_rev] at h2; rw [dist_eq_norm] at hi; exact ⟨by linarith, by linarith⟩
    simpa only [ENNReal.ofReal_toReal u₀.aTotalVariationOn_lt_top.ne] using
      (ENNReal.tendsto_ofReal hreal).congr fun i ↦
        ENNReal.ofReal_toReal (u i).aTotalVariationOn_lt_top.ne

/-- **Whole-space strict smooth compactly supported approximation.** For `u` in `MemBVA A μ ⊤ u`
with bounded support, `φ : ℕ → 𝓓(⊤, V)` converges strictly to `u`. -/
theorem exists_testFunction_strictTendsto_top [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)}
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → V} (hu : MemBVA A μ ⊤ u)
    (hsupp : Bornology.IsBounded (Function.support u)) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), V), Tendsto (fun n ↦ ∫⁻ x, ‖φ n x - u x‖ₑ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫⁻ x, ‖firstOrderApply A (φ n) x‖ₑ ∂μ) atTop
        (𝓝 (aTotalVariationOn A μ ⊤ u)) := by
  have hu_int : Integrable u μ := by
    simpa only [IntegrableOn, Opens.coe_top, Measure.restrict_univ] using hu.integrableOn
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  let φ : ℕ → 𝓓((⊤ : Opens E), V) := fun n ↦
    ⟨(ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u,
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
        hu_int.locallyIntegrable,
      (ρ n).hasCompactSupport_normed.convolution _ hsupp.isCompact_closure,
      fun _ _ ↦ Opens.mem_top _⟩
  refine ⟨φ, tendsto_lintegral_enorm_normed_convolution_sub hρ hu_int, ?_⟩
  have heq (n) : ∫⁻ x, ‖firstOrderApply A (φ n) x‖ₑ ∂μ = aTotalVariationOn A μ ⊤ (φ n) := by
    have hsm : ContDiff ℝ 1 (φ n : E → V) := (φ n).contDiff.of_le (by simp)
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (hsm.aTotalVariationOn_eq_setLIntegral_enorm (A := A) (μ := μ) (Ω := ⊤)).symm
  simp_rw [heq]; exact tendsto_aTotalVariationOn_normed_convolution hρ hu_int.locallyIntegrable
end StrictConvergence

/-! ### Section 6: Concrete Non-Vacuity and Planar Witnesses -/

section Witnesses
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Against an additive Haar measure, every constant function has zero `aTotalVariationOn`. -/
@[simp] theorem aTotalVariationOn_const (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) (c : V) :
    aTotalVariationOn A μ Ω (fun _ ↦ c) = 0 :=
  aTotalVariationOn_eq_zero_of_contDiffOn contDiffOn_const fun x _ ↦ firstOrderApply_const A c x

/-- On a bounded open set, every constant function belongs to `MemBVA`. -/
theorem memBVA_const_of_isBounded (A : E →L[ℝ] (V →L[ℝ] W)) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (c : V) : MemBVA A μ Ω (fun _ ↦ c) :=
  ⟨integrableOn_const hΩ.measure_lt_top.ne, by simp⟩

/-- On the open unit ball in `ℝ²`, every constant field has `aTotalVariationOn = 0` and
belongs to `MemBVA`. -/
theorem aTotalVariationOn_const_unitBall2D_eq_zero
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] (V →L[ℝ] W)) (c : V) :
    aTotalVariationOn A volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun _ ↦ c) = 0 ∧
      MemBVA A volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun _ ↦ c) :=
  ⟨aTotalVariationOn_const A _ c, memBVA_const_of_isBounded A Metric.isBounded_ball c⟩

/-- The canonical Frobenius isomorphism identifying `E →L[ℝ] E` on `E = ℝ²` with
`EuclideanSpace ℝ (Fin 2 × Fin 2)`. -/
def frobeniusEquiv2D :
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun T ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ T (EuclideanSpace.single p.1 1) p.2)
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp
      invFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin 2, v i * M (i, j)
          map_add' := fun _ _ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by ext j; simp [mul_assoc, mul_add] }
      left_inv := fun T ↦ by
        ext v j
        have hv : v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) := by
          ext k; simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
            PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; fin_cases k <;> simp
        conv_rhs => rw [hv, map_sum]
        simp [map_smul, Fin.sum_univ_two]
      right_inv := fun M ↦ by
        ext ⟨i, j⟩
        simp only [Fin.sum_univ_two, Fin.isValue, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply, ite_mul, one_mul, zero_mul]
        fin_cases i <;> simp }

@[simp] theorem frobeniusEquiv2D_apply
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (p : Fin 2 × Fin 2) :
    frobeniusEquiv2D T p = T (EuclideanSpace.single p.1 1) p.2 := (rfl)

/-- On the open unit ball in `ℝ²`, `id` has positive finite `aTotalVariationOn` equal to
`√2 * volume (ball 0 1)` for Frobenius-valued `fullGradSymbol`, and belongs to `MemBVA`. -/
theorem memBVA_fullGrad_id_unitBall2D :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] (E →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) _ (frobeniusEquiv2D : _ →L[ℝ] _)).comp
        (fullGradSymbol E E)
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    aTotalVariationOn A volume Ω id = ENNReal.ofReal √2 * volume (Metric.ball (0 : E) 1) ∧
      0 < aTotalVariationOn A volume Ω id ∧ aTotalVariationOn A volume Ω id < ⊤ ∧
      MemBVA A volume Ω id := by
  intro E A Ω
  have heval (x : E) : firstOrderApply A id x = frobeniusEquiv2D (ContinuousLinearMap.id ℝ E) := by
    have hcomp : firstOrderApply A id x =
        frobeniusEquiv2D (firstOrderApply (fullGradSymbol E E) id x) := by
      simp [firstOrderApply_def, A, map_sum]
    rw [hcomp, firstOrderApply_fullGradSymbol, fderiv_id]
  have hid (v : E) : ContinuousLinearMap.id ℝ E v = v := rfl
  have hnorm : ‖frobeniusEquiv2D (ContinuousLinearMap.id ℝ E)‖ = √2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, frobeniusEquiv2D_apply, hid,
      EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  have htv : aTotalVariationOn A volume Ω id =
      ENNReal.ofReal √2 * volume (Metric.ball (0 : E) 1) := by
    rw [(contDiff_id (𝕜 := ℝ) (E := E)).aTotalVariationOn_eq_setLIntegral_enorm]
    simp_rw [heval, ← ofReal_norm, hnorm]; simp [Ω]
  have hpos : 0 < ENNReal.ofReal √2 * volume (Metric.ball (0 : E) 1) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).ne'
      (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hlt : ENNReal.ofReal √2 * volume (Metric.ball (0 : E) 1) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hint : IntegrableOn (id : E → E) Ω volume :=
    (continuous_id.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall
  exact ⟨htv, htv ▸ hpos, htv ▸ hlt, ⟨hint, htv ▸ hlt⟩⟩
end Witnesses
end OperatorBV
