/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Operator Derivative Vector Measures and the Total-Variation Identity

For finite-dimensional real inner product spaces `E`, `V`, `W`, a symbol `A : E →L[ℝ] (V →L[ℝ] W)`,
`μ : Measure E`, and `Ω : Opens E`, this module develops the distributional $\mathbb{A}$-derivative
vector measure `m : VectorMeasure E W` (`HasADerivMeasure` and `aDerivMeasure`):

1. **Finite variation (`OperatorBV.isFiniteMeasure_variation_of_finiteDimensional`)**: finite-dim
   inner-product vector measures have finite total variation, plus disjoint-support identities.
2. **Distributional $\mathbb{A}$-derivative measures (`OperatorBV.HasADerivMeasure`)**: test-field
   equivalence, uniqueness, algebraic closure, and `withDensityᵥ` on weak/`C¹` derivatives.
3. **Riesz–Markov–Kakutani existence (`OperatorBV.MemBVA.exists_hasADerivMeasure`)**: canonical
   derivative measure `OperatorBV.aDerivMeasure A μ Ω u` for `u` in `MemBVA A μ Ω u`.
4. **Variation identity (`OperatorBV.HasADerivMeasure.variation_eq_aTotalVariationOn`)**:
   `m.variation U = aTotalVariationOn A μ U u` for `U ≤ Ω`, and `m.variation univ = |A u|(Ω)`.
5. **Planar witnesses**: constants and `id` under `fullGradSymbol` on `ball 0 1 ⊂ ℝ²`.

## Main declarations

* `OperatorBV.isFiniteMeasure_variation_of_finiteDimensional`,
  `OperatorBV.variation_add_eq_of_disjoint_support`,
  `OperatorBV.variation_sub_eq_of_disjoint_support`,
  `OperatorBV.variation_add_eq_of_mutuallySingular`,
  `OperatorBV.variation_sub_withDensityᵥ_eq_of_disjoint`,
  `OperatorBV.variation_sub_withDensityᵥ_le_of_disjoint`.
* `OperatorBV.HasADerivMeasure`, `OperatorBV.hasADerivMeasure_def`,
  `OperatorBV.hasADerivMeasure_iff`, `OperatorBV.hasADerivMeasure_iff_testFunction`,
  `OperatorBV.HasADerivMeasure.unique`,
  `OperatorBV.HasADerivMeasure.of_hasWeakFirstOrderDerivOn`,
  `OperatorBV.HasADerivMeasure.eq_withDensityᵥ_of_contDiffOn`.
* `OperatorBV.MemBVA.exists_hasADerivMeasure`, `OperatorBV.aDerivMeasure`,
  `OperatorBV.aDerivMeasure_eq`, `OperatorBV.aDerivMeasure_of_not_memBVA`,
  `OperatorBV.MemBVA.hasADerivMeasure`.
* `OperatorBV.HasADerivMeasure.aTotalVariationOn_le_variation`,
  `OperatorBV.HasADerivMeasure.variation_le_aTotalVariationOn`,
  `OperatorBV.HasADerivMeasure.variation_eq_aTotalVariationOn`,
  `OperatorBV.HasADerivMeasure.variation_univ`, `OperatorBV.MemBVA.aDerivMeasure_variation_univ`,
  `OperatorBV.MemBVA.aDerivMeasure_eq_zero_iff_aTotalVariationOn_eq_zero`.
* `OperatorBV.aDerivMeasure_const`, `OperatorBV.aDerivMeasure_const_unitBall2D_eq_zero`,
  `OperatorBV.aDerivMeasure_fullGrad_id_unitBall2D`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BoundedContinuousFunction CompactlySupported ContDiff Distributions ENNReal
  InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Finite Variation and Disjoint-Support Variation Identities -/

section VariationHelpers

/-- Every vector measure valued in a finite-dimensional real inner product space has finite total
variation. -/
theorem isFiniteMeasure_variation_of_finiteDimensional {X W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (m : VectorMeasure X W) : IsFiniteMeasure m.variation := by
  set bW := stdOrthonormalBasis ℝ W
  let σ : Fin (Module.finrank ℝ W) → SignedMeasure X :=
    fun j ↦ VectorMeasure.mapRangeL (innerSL ℝ (bW j)) m
  have hfin : IsFiniteMeasure (∑ j, (σ j).variation) := ⟨by simp [ENNReal.sum_lt_top]⟩
  refine isFiniteMeasure_of_le (∑ j, (σ j).variation)
    (VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ ?_)
  have hnorm : ‖m s‖ ≤ ∑ j, ‖σ j s‖ := calc
    ‖m s‖ = ‖∑ j, ⟪bW j, m s⟫_ℝ • bW j‖ := by rw [bW.sum_repr' (m s)]
    _ ≤ ∑ j, ‖⟪bW j, m s⟫_ℝ • bW j‖ := norm_sum_le _ _
    _ = ∑ j, ‖σ j s‖ := Finset.sum_congr rfl fun j _ ↦ by simp [σ, norm_smul, bW.orthonormal.1 j]
  calc ‖m s‖ₑ = ENNReal.ofReal ‖m s‖ := (ofReal_norm (m s)).symm
    _ ≤ ENNReal.ofReal (∑ j, ‖σ j s‖) := ENNReal.ofReal_le_ofReal hnorm
    _ = ∑ j, ‖σ j s‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact Finset.sum_congr rfl fun j _ ↦ ofReal_norm _
    _ ≤ ∑ j, (σ j).variation s :=
        Finset.sum_le_sum fun j _ ↦ VectorMeasure.eNorm_measure_le_variation (σ j) s
    _ = (∑ j, (σ j).variation) s := by simp

section DisjointSupport
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]

private theorem restrict_eq_self_of_variation_compl_eq_zero {m : VectorMeasure X F} {s : Set X}
    (hs : MeasurableSet s) (h : m.variation sᶜ = 0) : m.restrict s = m := by
  ext t ht; rw [VectorMeasure.restrict_apply _ hs ht]
  have hzero : m (t ∩ sᶜ) = 0 := by
    rw [← eNorm_eq_zero, ← nonpos_iff_eq_zero, ← h]
    exact (VectorMeasure.eNorm_measure_le_variation m _).trans (measure_mono inter_subset_right)
  calc m (t ∩ s) = m (t ∩ s) + m (t ∩ sᶜ) := by rw [hzero, add_zero]
    _ = m (t ∩ s ∪ t ∩ sᶜ) := (m.of_union
        (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (ht.inter hs) (ht.inter hs.compl)).symm
    _ = m t := by rw [← inter_union_distrib_left, union_compl_self, inter_univ]

private theorem restrict_eq_zero_of_variation_eq_zero {m : VectorMeasure X F} {s : Set X}
    (hs : MeasurableSet s) (h : m.variation s = 0) : m.restrict s = 0 := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht, zero_apply, ← eNorm_eq_zero, ← nonpos_iff_eq_zero, ← h]
  exact (VectorMeasure.eNorm_measure_le_variation m _).trans (measure_mono inter_subset_right)

private theorem vectorMeasure_restrict_add (m₁ m₂ : VectorMeasure X F) (s : Set X) :
    (m₁ + m₂).restrict s = m₁.restrict s + m₂.restrict s := by
  by_cases hs : MeasurableSet s
  · ext t ht; simp [VectorMeasure.restrict_apply _ hs ht]
  · simp [VectorMeasure.restrict_not_measurable _ hs]

/-- **Variation additivity for disjoint-support vector measures.** If `m₁` vanishes outside `s`
and `m₂` vanishes on `s`, then `(m₁ + m₂).variation = m₁.variation + m₂.variation`. -/
theorem variation_add_eq_of_disjoint_support {m₁ m₂ : VectorMeasure X F} {s : Set X}
    (hs : MeasurableSet s) (h₁ : m₁.variation sᶜ = 0) (h₂ : m₂.variation s = 0) :
    (m₁ + m₂).variation = m₁.variation + m₂.variation := by
  have hs1 : (m₁ + m₂).variation.restrict s = m₁.variation := by
    rw [← VectorMeasure.variation_restrict hs, vectorMeasure_restrict_add,
      restrict_eq_self_of_variation_compl_eq_zero hs h₁,
      restrict_eq_zero_of_variation_eq_zero hs h₂, add_zero]
  have hs2 : (m₁ + m₂).variation.restrict sᶜ = m₂.variation := by
    rw [← VectorMeasure.variation_restrict hs.compl, vectorMeasure_restrict_add,
      restrict_eq_zero_of_variation_eq_zero hs.compl h₁,
      restrict_eq_self_of_variation_compl_eq_zero hs.compl (by simpa using h₂), zero_add]
  rw [← Measure.restrict_add_restrict_compl (μ := (m₁ + m₂).variation) hs, hs1, hs2]

/-- Variation additivity for subtraction of disjoint-support vector measures. -/
theorem variation_sub_eq_of_disjoint_support {m₁ m₂ : VectorMeasure X F} {s : Set X}
    (hs : MeasurableSet s) (h₁ : m₁.variation sᶜ = 0) (h₂ : m₂.variation s = 0) :
    (m₁ - m₂).variation = m₁.variation + m₂.variation := by
  rw [sub_eq_add_neg, variation_add_eq_of_disjoint_support hs h₁ (by simpa using h₂),
    VectorMeasure.variation_neg]

/-- If two vector measures have mutually singular variations, their sum's variation is the sum of
their variations. -/
theorem variation_add_eq_of_mutuallySingular {m₁ m₂ : VectorMeasure X F}
    (h : m₁.variation ⟂ₘ m₂.variation) : (m₁ + m₂).variation = m₁.variation + m₂.variation := by
  obtain ⟨s, hs, h₁, h₂⟩ := h
  exact variation_add_eq_of_disjoint_support hs.compl (by simpa using h₁) h₂

/-- Subtracting a density measure restricted to a set `t` disjoint from `s` preserves the
variation on `s`. -/
theorem variation_sub_withDensityᵥ_eq_of_disjoint [NormedSpace ℝ F] {m : VectorMeasure X F}
    {ν : Measure X} {g : X → F} {s t : Set X} (hs : MeasurableSet s) (hd : Disjoint s t) :
    (m - (ν.restrict t).withDensityᵥ g).variation s = m.variation s := by
  have hr : (ν.restrict t).restrict s = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ,
      Measure.restrict_apply hs, hd.inter_eq, measure_empty]
  have hw0 : ((ν.restrict t).withDensityᵥ g).variation s = 0 := by
    refine le_antisymm ?_ zero_le
    calc ((ν.restrict t).withDensityᵥ g).variation s
        ≤ ((ν.restrict t).withDensity fun x ↦ ‖g x‖ₑ) s :=
          Measure.le_iff'.1 (Measure.variation_withDensityᵥ_le (ν.restrict t) g) s
      _ = ∫⁻ x in s, ‖g x‖ₑ ∂(ν.restrict t) := withDensity_apply _ hs
      _ = 0 := by rw [hr, lintegral_zero_measure]
  refine le_antisymm ((VectorMeasure.variation_sub_le s).trans_eq (by simp [hw0])) ?_
  calc m.variation s = ((m - (ν.restrict t).withDensityᵥ g) +
        (ν.restrict t).withDensityᵥ g).variation s := by rw [sub_add_cancel]
    _ ≤ ((m - (ν.restrict t).withDensityᵥ g).variation +
          ((ν.restrict t).withDensityᵥ g).variation) s := VectorMeasure.variation_add_le s
    _ = (m - (ν.restrict t).withDensityᵥ g).variation s := by simp [hw0]

/-- Subtracting a density measure supported on `t` disjoint from `s` does not increase the
variation on `s`. -/
theorem variation_sub_withDensityᵥ_le_of_disjoint [NormedSpace ℝ F] {m : VectorMeasure X F}
    {ν : Measure X} {g : X → F} {s t : Set X} (hs : MeasurableSet s) (hd : Disjoint s t) :
    (m - (ν.restrict t).withDensityᵥ g).variation s ≤ m.variation s :=
  (variation_sub_withDensityᵥ_eq_of_disjoint hs hd).le
end DisjointSupport

end VariationHelpers

/-! ### Section 2: Distributional $\mathbb{A}$-Derivative Measures (`HasADerivMeasure`) -/

section ZeroExt

variable {E : Type*} [NormedAddCommGroup E]

private def zeroExt {Ω : Opens E} (f : C_c(Ω, ℝ)) : E → ℝ := Function.extend Subtype.val f 0

private lemma zeroExt_coe {Ω : Opens E} (f : C_c(Ω, ℝ)) (x : Ω) : zeroExt f x = f x :=
  Subtype.val_injective.extend_apply _ _ x

private lemma zeroExt_of_notMem {Ω : Opens E} (f : C_c(Ω, ℝ)) {x : E} (hx : x ∉ (Ω : Set E)) :
    zeroExt f x = 0 := Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

private lemma zeroExt_add {Ω : Opens E} (f g : C_c(Ω, ℝ)) (x : E) :
    zeroExt (f + g) x = zeroExt f x + zeroExt g x := by
  by_cases hx : x ∈ (Ω : Set E)
  · simp [zeroExt_coe _ ⟨x, hx⟩]
  · simp [zeroExt_of_notMem _ hx]

private lemma zeroExt_smul {Ω : Opens E} (c : ℝ) (f : C_c(Ω, ℝ)) (x : E) :
    zeroExt (c • f) x = c * zeroExt f x := by
  by_cases hx : x ∈ (Ω : Set E)
  · simp [zeroExt_coe _ ⟨x, hx⟩]
  · simp [zeroExt_of_notMem _ hx]

private lemma continuous_zeroExt {Ω : Opens E} (f : C_c(Ω, ℝ)) : Continuous (zeroExt f) :=
  f.hasCompactSupport.continuous_extend_zero Ω.isOpen f.continuous

private lemma tsupport_zeroExt_subset {Ω : Opens E} (f : C_c(Ω, ℝ)) :
    tsupport (zeroExt f) ⊆ (↑) '' tsupport f :=
  f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtypeVal

private lemma isCompact_image_tsupport {Ω : Opens E} (f : C_c(Ω, ℝ)) :
    IsCompact (((↑) : Ω → E) '' tsupport f) :=
  f.hasCompactSupport.isCompact.image continuous_subtypeVal

private lemma zeroExt_toCompactlySupportedContinuousMap [NormedSpace ℝ E] {Ω : Opens E}
    (φ : 𝓓(Ω, ℝ)) (x : E) : zeroExt φ.toCompactlySupportedContinuousMap x = φ x := by
  by_cases hx : x ∈ (Ω : Set E)
  · rw [zeroExt_coe _ ⟨x, hx⟩, TestFunction.toCompactlySupportedContinuousMap_apply]
  · rw [zeroExt_of_notMem _ hx]; simp [φ.zero_on_compl hx]

private lemma exists_approx_testFunction [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Opens E)
    (f : C_c(Ω, ℝ)) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), ∀ n x, |φ n x - zeroExt f x| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_image_tsupport f).exists_cthickening_subset_open Ω.isOpen
    (Subtype.coe_image_subset _ _)
  choose φ _ hφ using fun n : ℕ ↦ (continuous_zeroExt f).exists_testFunction_dist_le
    (isCompact_image_tsupport f) (tsupport_zeroExt_subset f) hδ hδΩ
    (Nat.one_div_pos_of_nat (n := n))
  exact ⟨φ, fun n x ↦ by simpa [Real.dist_eq] using hφ n x⟩

end ZeroExt

section TestFieldApprox

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem continuous_firstOrderApply_of_contDiff (B : E →L[ℝ] (W →L[ℝ] V))
    {φ : E → W} (hφ : ContDiff ℝ 1 φ) : Continuous (firstOrderApply B φ) := by
  have hfd := hφ.continuous_fderiv one_ne_zero; simp_rw [funext (firstOrderApply_def B φ)]; fun_prop

private theorem tsupport_firstOrderApply_subset (B : E →L[ℝ] (W →L[ℝ] V)) (φ : E → W) :
    tsupport (firstOrderApply B φ) ⊆ tsupport φ :=
  (closure_mono (support_firstOrderApply_subset B φ)).trans (tsupport_fderiv_subset ℝ)

private theorem integrable_inner_firstOrderApply [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} (B : E →L[ℝ] (W →L[ℝ] V)) {u : E → V}
    (hu : IntegrableOn u Ω μ) (φ : 𝓓^{1}(Ω, W)) :
    Integrable (fun x ↦ ⟪u x, firstOrderApply B φ x⟫_ℝ) μ := by
  have hgc := continuous_firstOrderApply_of_contDiff B φ.contDiff
  obtain ⟨C, hC⟩ := hgc.bounded_above_of_compact_support
    (hasCompactSupport_firstOrderApply B φ.hasCompactSupport)
  have huK := hu.mono_set ((tsupport_firstOrderApply_subset B φ).trans φ.tsupport_subset)
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (firstOrderApply B φ))
    fun x hx ↦ by by_contra hxK; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])).mp
    (Integrable.mono' (huK.norm.const_mul C) (continuous_inner.comp_aestronglyMeasurable₂
      huK.aestronglyMeasurable hgc.aestronglyMeasurable.restrict) (.of_forall fun x ↦
      (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans_eq (mul_comm _ _))))

private theorem firstOrderApply_finsetSum {ι : Type*} (s : Finset ι)
    (B : E →L[ℝ] (W →L[ℝ] V)) (ψ : ι → E → W) (x : E)
    (hψ : ∀ i ∈ s, DifferentiableAt ℝ (ψ i) x) :
    firstOrderApply B (∑ i ∈ s, ψ i) x = ∑ i ∈ s, firstOrderApply B (ψ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hψ
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      firstOrderApply_add B hψ.1 (DifferentiableAt.sum hψ.2), ih hψ.2]

private theorem norm_innerSL_le_one : ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ by
      simpa only [one_mul, innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm w₁ w₂

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integral_inner_congr_ae_of_tsupport_subset [MeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {u v g : E → V} (h : u =ᵐ[μ.restrict Ω] v) (hg : tsupport g ⊆ (Ω : Set E)) :
    ∫ x, ⟪u x, g x⟫_ℝ ∂μ = ∫ x, ⟪v x, g x⟫_ℝ ∂μ := by
  refine integral_congr_ae ((ae_imp_of_ae_restrict h).mono fun x hx ↦ ?_); dsimp only
  if hxΩ : x ∈ (Ω : Set E) then rw [hx hxΩ]
  else simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (hg hm)]

private abbrev toTestFunctionOne {Ω : Opens E} (ψ : 𝓓(Ω, W)) : 𝓓^{1}(Ω, W) :=
  ⟨ψ, ψ.contDiff.of_le (by simp), ψ.hasCompactSupport, ψ.tsupport_subset⟩

private theorem abs_integral_inner_firstOrderApply_sub_le
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
    (B : E →L[ℝ] (W →L[ℝ] V)) {u : E → V} (hu : IntegrableOn u Ω μ)
    (ψ : 𝓓(Ω, W)) (φ : 𝓓^{1}(Ω, W)) {ε : ℝ}
    (hDf : ∀ x, dist (fderiv ℝ (ψ : E → W) x) (fderiv ℝ (φ : E → W) x) ≤ ε) :
    |∫ x, ⟪u x, firstOrderApply B ψ x⟫_ℝ ∂μ - ∫ x, ⟪u x, firstOrderApply B φ x⟫_ℝ ∂μ| ≤
      (∫ x in Ω, ‖u x‖ ∂μ) * (∑ i, ‖B (stdOrthonormalBasis ℝ E i)‖) * ε := by
  have h1 : Integrable (fun x ↦ ⟪u x, firstOrderApply B ψ x⟫_ℝ) μ :=
    integrable_inner_firstOrderApply B hu (toTestFunctionOne ψ)
  have h2 := integrable_inner_firstOrderApply B hu φ
  have hsupp : ∫ x, (⟪u x, firstOrderApply B ψ x⟫_ℝ - ⟪u x, firstOrderApply B φ x⟫_ℝ) ∂μ =
      ∫ x in Ω, (⟪u x, firstOrderApply B ψ x⟫_ℝ - ⟪u x, firstOrderApply B φ x⟫_ℝ) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx
          ((tsupport_firstOrderApply_subset B ψ).trans ψ.tsupport_subset hm),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx
          ((tsupport_firstOrderApply_subset B φ).trans φ.tsupport_subset hm)]).symm
  rw [← integral_sub h1 h2, hsupp, ← Real.norm_eq_abs]
  set MB : ℝ := ∑ i, ‖B (stdOrthonormalBasis ℝ E i)‖
  have hbound (x : E) : ‖firstOrderApply B ψ x - firstOrderApply B φ x‖ ≤ MB * ε := by
    have hlin : firstOrderApply B ψ x - firstOrderApply B φ x = ∑ i, B (stdOrthonormalBasis ℝ E i)
        ((fderiv ℝ (ψ : E → W) x - fderiv ℝ (φ : E → W) x) (stdOrthonormalBasis ℝ E i)) := by
      simp only [firstOrderApply_def, ← Finset.sum_sub_distrib, ← map_sub, sub_apply]
    rw [hlin, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans <| by
          simpa [(stdOrthonormalBasis ℝ E).orthonormal.1 i, dist_eq_norm] using hDf x)
        (norm_nonneg _)))
  exact (norm_integral_le_of_norm_le (hu.norm.const_mul (MB * ε))
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x _ ↦ by
      rw [← inner_sub_right]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans_eq (mul_comm _ _)))).trans_eq
    (by rw [integral_const_mul]; ring)

end TestFieldApprox

section HasADerivMeasure

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E}
  {u v : E → V} {m m₁ m₂ : VectorMeasure E W}

/-- `HasADerivMeasure A μ Ω u m` asserts that `m : VectorMeasure E W` is the distributional
$\mathbb{A}$-derivative measure of `u` on `Ω` relative to `μ`: `u` is integrable on `Ω`, `m` is
supported on `Ω`, and integration by parts holds against every `φ ∈ 𝓓^{1}(Ω, W)`. -/
def HasADerivMeasure (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E)
    (u : E → V) (m : VectorMeasure E W) : Prop :=
  IntegrableOn u Ω μ ∧ (∀ s : Set E, MeasurableSet s → m (s ∩ (Ω : Set E)) = m s) ∧
    ∀ φ : 𝓓^{1}(Ω, W),
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ᵛ x, φ x ∂[innerSL ℝ; m]

/-- Definitional expansion of `HasADerivMeasure`. -/
theorem hasADerivMeasure_def : HasADerivMeasure A μ Ω u m = (IntegrableOn u Ω μ ∧
    (∀ s : Set E, MeasurableSet s → m (s ∩ (Ω : Set E)) = m s) ∧ ∀ φ : 𝓓^{1}(Ω, W),
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ᵛ x, φ x ∂[innerSL ℝ; m]) :=
  (rfl)

/-- Characterization of `HasADerivMeasure`. -/
@[simp, grind =]
theorem hasADerivMeasure_iff : HasADerivMeasure A μ Ω u m ↔ IntegrableOn u Ω μ ∧
    (∀ s : Set E, MeasurableSet s → m (s ∩ (Ω : Set E)) = m s) ∧ ∀ φ : 𝓓^{1}(Ω, W),
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = -∫ᵛ x, φ x ∂[innerSL ℝ; m] :=
  (Iff.rfl)

/-- A function admitting an $\mathbb{A}$-derivative measure on `Ω` is integrable on `Ω`. -/
theorem HasADerivMeasure.integrableOn (h : HasADerivMeasure A μ Ω u m) : IntegrableOn u Ω μ := h.1

/-- An $\mathbb{A}$-derivative measure on `Ω` equals its own restriction to `Ω`. -/
theorem HasADerivMeasure.restrict_domain [OpensMeasurableSpace E]
    (h : HasADerivMeasure A μ Ω u m) : m.restrict (Ω : Set E) = m := by
  ext s hs; rw [VectorMeasure.restrict_apply _ Ω.isOpen.measurableSet hs]; exact h.2.1 s hs

/-- The variation of an $\mathbb{A}$-derivative measure on `Ω` vanishes outside `Ω`. -/
theorem HasADerivMeasure.variation_compl_domain_eq_zero [OpensMeasurableSpace E]
    (h : HasADerivMeasure A μ Ω u m) : m.variation (Ω : Set E)ᶜ = 0 := by
  refine (VectorMeasure.variation_apply_eq_zero Ω.isOpen.measurableSet.compl).2 fun t ht htm ↦ ?_
  rw [← h.2.1 t htm, Set.disjoint_iff_inter_eq_empty.mp (subset_compl_iff_disjoint_right.mp ht),
    m.empty]

/-- Restricting the variation of an $\mathbb{A}$-derivative measure on `Ω` to `Ω` leaves it
unchanged. -/
theorem HasADerivMeasure.variation_restrict_domain [OpensMeasurableSpace E]
    (h : HasADerivMeasure A μ Ω u m) : m.variation.restrict (Ω : Set E) = m.variation := by
  rw [← VectorMeasure.variation_restrict Ω.isOpen.measurableSet, h.restrict_domain]

omit [FiniteDimensional ℝ E] in
private lemma integrable_testFunction_vectorMeasure [OpensMeasurableSpace E]
    {k : ℕ∞} (m : VectorMeasure E W) (φ : 𝓓^{k}(Ω, W)) : m.Integrable (φ : E → W) := by
  have _ := isFiniteMeasure_variation_of_finiteDimensional m
  exact φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

/-- Testing `HasADerivMeasure` against `C¹` compactly supported test fields `𝓓^{1}(Ω, W)` is
equivalent to testing against smooth compactly supported test fields `𝓓(Ω, W)`. -/
theorem hasADerivMeasure_iff_testFunction [OpensMeasurableSpace E] :
    HasADerivMeasure A μ Ω u m ↔ IntegrableOn u Ω μ ∧
      (∀ s : Set E, MeasurableSet s → m (s ∩ (Ω : Set E)) = m s) ∧ ∀ φ : 𝓓(Ω, W),
        ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ =
          -∫ᵛ x, φ x ∂[innerSL ℝ; m] := by
  refine ⟨fun ⟨hu, hdom, h⟩ ↦ ⟨hu, hdom, fun φ ↦ h (toTestFunctionOne φ)⟩,
    fun ⟨hu, hdom, h⟩ ↦ ⟨hu, hdom, fun φ ↦ dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩⟩
  have _ := isFiniteMeasure_variation_of_finiteDimensional m
  obtain ⟨δ, hδ, hδΩ⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  set C₁ : ℝ := (∫ x in Ω, ‖u x‖ ∂μ) * ∑ i, ‖adjointSymbolCLM A (stdOrthonormalBasis ℝ E i)‖
  set C₂ : ℝ := ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ * m.variation.real Set.univ
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  set η : ℝ := ε / (C₁ + C₂ + 1)
  obtain ⟨ψ, -, hψ⟩ := φ.contDiff.exists_testFunction_dist_le_and_dist_fderiv_le
    φ.hasCompactSupport.isCompact subset_rfl hδ hδΩ (show 0 < η from div_pos hε (by positivity))
  have hL := abs_integral_inner_firstOrderApply_sub_le (adjointSymbolCLM A) hu ψ φ fun x ↦ (hψ x).2
  have hR : ‖∫ᵛ x, ψ x ∂[innerSL ℝ; m] - ∫ᵛ x, φ x ∂[innerSL ℝ; m]‖ ≤ C₂ * η := by
    rw [← VectorMeasure.integral_sub (integrable_testFunction_vectorMeasure m ψ)
      (integrable_testFunction_vectorMeasure m φ)]
    exact (VectorMeasure.norm_integral_le_of_norm_le_const (C := η) (.of_forall fun x ↦ by
      simpa [dist_eq_norm] using (hψ x).1)).trans_eq (by dsimp [C₂]; ring)
  calc dist (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ) (-∫ᵛ x, φ x ∂[innerSL ℝ; m])
    _ ≤ |∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ -
          ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ| +
        |∫ᵛ x, ψ x ∂[innerSL ℝ; m] - ∫ᵛ x, φ x ∂[innerSL ℝ; m]| := by
          calc dist (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ)
                (-∫ᵛ x, φ x ∂[innerSL ℝ; m])
              ≤ dist (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ)
                  (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ) +
                dist (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ)
                  (-∫ᵛ x, φ x ∂[innerSL ℝ; m]) := dist_triangle _ _ _
            _ = |∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ ∂μ -
                  ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ| +
                |∫ᵛ x, ψ x ∂[innerSL ℝ; m] - ∫ᵛ x, φ x ∂[innerSL ℝ; m]| := by
                rw [dist_comm (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ),
                  h ψ, dist_neg_neg, Real.dist_eq, Real.dist_eq]
    _ ≤ C₁ * η + C₂ * η :=
        add_le_add (hL.trans_eq (by simp [C₁])) ((Real.norm_eq_abs _).symm.trans_le hR)
    _ ≤ 0 + ε := by
        rw [zero_add, ← add_mul]; dsimp [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
private lemma integral_innerSL_mapRangeL_toSpanSingleton [OpensMeasurableSpace E]
    (σ : SignedMeasure E) (w : W) {k : ℕ∞} (φ : 𝓓^{k}(Ω, W)) :
    ∫ᵛ x, φ x ∂[innerSL ℝ; VectorMeasure.mapRangeL (ContinuousLinearMap.toSpanSingleton ℝ w) σ] =
      ∫ᵛ x, ⟪w, φ x⟫_ℝ ∂[ContinuousLinearMap.mul ℝ ℝ; σ] := by
  have hσ : σ.Integrable (φ : E → W) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h1 := VectorMeasure.map_integral_comp_eq_integral_mapRangeL σ hσ
    (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.toSpanSingleton ℝ w)
    (ContinuousLinearMap.id ℝ ℝ) (B := (ContinuousLinearMap.mul ℝ ℝ).comp (innerSL ℝ w))
    (B' := innerSL ℝ) fun x y ↦ by
      change ⟪w, x⟫_ℝ * y = ⟪x, y • w⟫_ℝ; rw [real_inner_smul_right, real_inner_comm w x, mul_comm]
  have h2 := VectorMeasure.map_integral_comp_eq_integral_mapRangeL σ hσ
    (innerSL ℝ w) (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
    (B := ContinuousLinearMap.mul ℝ ℝ) (B' := (ContinuousLinearMap.mul ℝ ℝ).comp (innerSL ℝ w))
    fun _ _ ↦ rfl
  rw [show VectorMeasure.mapRangeL (ContinuousLinearMap.id ℝ ℝ) σ = σ by ext; rfl] at h2
  simp only [ContinuousLinearMap.id_apply] at h1 h2; exact h1.symm.trans h2.symm

omit [FiniteDimensional ℝ E] in
private lemma integral_innerSL_mapRangeL_innerSL [OpensMeasurableSpace E]
    (m : VectorMeasure E W) (w : W) (φ : 𝓓(Ω, ℝ)) :
    ∫ᵛ x, φ x • w ∂[innerSL ℝ; m] = ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
      VectorMeasure.mapRangeL (innerSL ℝ w) m] := by
  have _ := isFiniteMeasure_variation_of_finiteDimensional m
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply] using
    VectorMeasure.map_integral_comp_eq_integral_mapRangeL m
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      (ContinuousLinearMap.toSpanSingleton ℝ w) (innerSL ℝ w) (ContinuousLinearMap.id ℝ ℝ)
      (B := innerSL ℝ) (B' := ContinuousLinearMap.mul ℝ ℝ) fun r y ↦ by
        change ⟪r • w, y⟫_ℝ = r * ⟪w, y⟫_ℝ; rw [real_inner_smul_left]

private theorem signedMeasure_eq_zero_of_restrict_domain_of_forall_testFunction [BorelSpace E]
    (Ω : Opens E) (σ : SignedMeasure E) (hdom : ∀ s : Set E, MeasurableSet s → σ (s ∩ Ω) = σ s)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] = 0) : σ = 0 := by
  have := Ω.isOpen.locallyCompactSpace
  set j := σ.toJordanDecomposition
  have hemb : Topology.IsOpenEmbedding (Subtype.val : Ω → E) := Ω.isOpen.isOpenEmbedding_subtypeVal
  let ν₁ : Measure Ω := j.posPart.comap Subtype.val
  let ν₂ : Measure Ω := j.negPart.comap Subtype.val
  have hfin (ν : Measure E) [IsFiniteMeasure ν] : IsFiniteMeasure (ν.comap Subtype.val) :=
    ⟨by rw [hemb.measurableEmbedding.comap_apply]
        exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ν₁ := hfin j.posPart
  have : IsFiniteMeasure ν₂ := hfin j.negPart
  have _ : j.posPart.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have _ : j.negPart.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have _ := Measure.Regular.comap' j.posPart hemb; have _ := Measure.Regular.comap' j.negPart hemb
  have hφ_eq (φ : 𝓓(Ω, ℝ)) : ∫ x : Ω, φ x ∂ν₁ = ∫ x : Ω, φ x ∂ν₂ := by
    have hmap (ν : Measure E) : ∫ x : Ω, φ x ∂(ν.comap Subtype.val) = ∫ y, φ y ∂ν := by
      rw [← integral_map continuous_subtypeVal.aemeasurable φ.continuous.aestronglyMeasurable,
        hemb.measurableEmbedding.map_comap, Subtype.range_coe]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [φ.zero_on_compl hy]
    have hσφ := h φ
    rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport), sub_eq_zero] at hσφ
    rw [hmap j.posPart, hmap j.negPart, hσφ]
  have hν : ν₁ = ν₂ := Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ by
    obtain ⟨φ, hφ⟩ := exists_approx_testFunction Ω f
    have ht (ν : Measure Ω) [IsFiniteMeasure ν] :
        Tendsto (fun n ↦ ∫ x : Ω, φ n x ∂ν) atTop (𝓝 (∫ x : Ω, f x ∂ν)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm (fun n ↦ ?_) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ν.real Set.univ)))
      have hφi : Integrable (fun x : Ω ↦ φ n x) ν := Integrable.of_bound
        ((φ n).continuous.comp continuous_subtypeVal).aestronglyMeasurable
        ‖(φ n).toBoundedContinuousFunction‖
        (.of_forall fun x ↦ (φ n).toBoundedContinuousFunction.norm_coe_le_norm x)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← integral_sub hφi f.integrable]
      have hbd : ∀ x : Ω, ‖(φ n x : ℝ) - f x‖ ≤ 1 / ((n : ℝ) + 1) := fun x ↦ by
        rw [Real.norm_eq_abs, ← zeroExt_coe f x]; exact hφ n x.val
      exact (norm_integral_le_of_norm_le_const (μ := ν) (C := 1 / ((n : ℝ) + 1))
        (.of_forall hbd)).trans_eq (by rw [mul_comm]; ring)
    have ht₁ : Tendsto (fun n ↦ ∫ x : Ω, φ n x ∂ν₁) atTop (𝓝 (∫ x : Ω, f x ∂ν₁)) := ht ν₁
    have ht₂ : Tendsto (fun n ↦ ∫ x : Ω, φ n x ∂ν₂) atTop (𝓝 (∫ x : Ω, f x ∂ν₂)) := ht ν₂
    exact tendsto_nhds_unique ht₁ (ht₂.congr fun n ↦ (hφ_eq (φ n)).symm)
  have hres : j.posPart.restrict (Ω : Set E) = j.negPart.restrict (Ω : Set E) := by
    have hmap (ν : Measure E) :
        (ν.comap (Subtype.val : Ω → E)).map Subtype.val = ν.restrict (Ω : Set E) := by
      rw [hemb.measurableEmbedding.map_comap, Subtype.range_coe]
    rw [← hmap j.posPart, ← hmap j.negPart]
    change ν₁.map Subtype.val = ν₂.map Subtype.val
    rw [hν]
  ext s hs
  have hjp : j.posPart (s ∩ Ω) = j.negPart (s ∩ Ω) := by
    simpa [Measure.restrict_apply hs] using congrArg (fun ν : Measure E ↦ ν s) hres
  conv_lhs =>
    rw [← hdom s hs, ← σ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [Measure.toSignedMeasure_sub_apply (hs.inter Ω.isOpen.measurableSet),
    measureReal_def, measureReal_def, hjp, sub_self, zero_apply]

/-- **Uniqueness of the $\mathbb{A}$-derivative measure.** Two vector measures representing the
distributional $\mathbb{A}$-derivative of `u` on `Ω` coincide. -/
theorem HasADerivMeasure.unique [BorelSpace E]
    (h₁ : HasADerivMeasure A μ Ω u m₁) (h₂ : HasADerivMeasure A μ Ω u m₂) : m₁ = m₂ := by
  set bW := stdOrthonormalBasis ℝ W
  have hentry (j : Fin (Module.finrank ℝ W)) :
      VectorMeasure.mapRangeL (innerSL ℝ (bW j)) m₁ =
        VectorMeasure.mapRangeL (innerSL ℝ (bW j)) m₂ := by
    refine sub_eq_zero.1 <| signedMeasure_eq_zero_of_restrict_domain_of_forall_testFunction Ω _
      (fun s hs ↦ by simp [VectorMeasure.mapRangeL_apply, h₁.2.1 s hs, h₂.2.1 s hs]) fun φ ↦ ?_
    let Φ : 𝓓^{1}(Ω, W) := toTestFunctionOne
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (bW j)) φ)
    have hmap (m : VectorMeasure E W) : ∫ᵛ x, Φ x ∂[innerSL ℝ; m] =
        ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; VectorMeasure.mapRangeL (innerSL ℝ (bW j)) m] := by
      simpa [show ∀ x : E, Φ x = φ x • bW j from fun _ ↦ by simp [Φ]] using
        integral_innerSL_mapRangeL_innerSL m (bW j) φ
    have hφint₁ : (VectorMeasure.mapRangeL (innerSL ℝ (bW j)) m₁).Integrable (φ : E → ℝ) :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hφint₂ : (VectorMeasure.mapRangeL (innerSL ℝ (bW j)) m₂).Integrable (φ : E → ℝ) :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    rw [VectorMeasure.integral_sub_vectorMeasure hφint₁ hφint₂, ← hmap m₁, ← hmap m₂]
    exact sub_eq_zero.2 (neg_injective ((h₁.2.2 Φ).symm.trans (h₂.2.2 Φ)))
  ext s hs; rw [← bW.sum_repr' (m₁ s), ← bW.sum_repr' (m₂ s)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := DFunLike.congr_fun (hentry j) s
  simp only [VectorMeasure.mapRangeL_apply, innerSL_apply_apply] at hj; rw [hj]

/-- The zero function has zero $\mathbb{A}$-derivative measure. -/
theorem hasADerivMeasure_zero : HasADerivMeasure A μ Ω (0 : E → V) (0 : VectorMeasure E W) :=
  ⟨integrableOn_zero, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Additivity of `HasADerivMeasure`. -/
theorem HasADerivMeasure.add [OpensMeasurableSpace E]
    (h₁ : HasADerivMeasure A μ Ω u m₁) (h₂ : HasADerivMeasure A μ Ω v m₂) :
    HasADerivMeasure A μ Ω (u + v) (m₁ + m₂) := by
  refine ⟨h₁.1.add h₂.1, fun s hs ↦ by simp [h₁.2.1 s hs, h₂.2.1 s hs], fun φ ↦ ?_⟩
  rw [show ∫ x, ⟪(u + v) x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ =
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ +
        ∫ x, ⟪v x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ by
      simp only [Pi.add_apply, inner_add_left]; exact integral_add
        (integrable_inner_firstOrderApply _ h₁.1 φ) (integrable_inner_firstOrderApply _ h₂.1 φ),
    h₁.2.2 φ, h₂.2.2 φ, VectorMeasure.integral_add_vectorMeasure
      (integrable_testFunction_vectorMeasure m₁ φ) (integrable_testFunction_vectorMeasure m₂ φ),
    neg_add]

/-- Negation preserves `HasADerivMeasure`. -/
theorem HasADerivMeasure.neg (h : HasADerivMeasure A μ Ω u m) :
    HasADerivMeasure A μ Ω (-u) (-m) := ⟨h.1.neg, fun s hs ↦ by simp [h.2.1 s hs], fun φ ↦ by
  simp only [Pi.neg_apply, inner_neg_left, integral_neg, h.2.2 φ,
    VectorMeasure.integral_neg_vectorMeasure]⟩

/-- Subtraction preserves `HasADerivMeasure`. -/
theorem HasADerivMeasure.sub [OpensMeasurableSpace E]
    (h₁ : HasADerivMeasure A μ Ω u m₁) (h₂ : HasADerivMeasure A μ Ω v m₂) :
    HasADerivMeasure A μ Ω (u - v) (m₁ - m₂) := by simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiplication preserves `HasADerivMeasure`. -/
theorem HasADerivMeasure.smul (c : ℝ) (h : HasADerivMeasure A μ Ω u m) :
    HasADerivMeasure A μ Ω (c • u) (c • m) := ⟨h.1.smul c, fun s hs ↦ by simp [h.2.1 s hs],
  fun φ ↦ by simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, h.2.2 φ,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_neg]⟩

/-- `HasADerivMeasure` depends only on the `μ`-almost-everywhere class of `u` on `Ω`. -/
theorem HasADerivMeasure.congr_ae (h : HasADerivMeasure A μ Ω u m)
    (huv : u =ᵐ[μ.restrict Ω] v) : HasADerivMeasure A μ Ω v m := by
  refine ⟨h.1.congr huv, h.2.1, fun φ ↦ ?_⟩; rw [← h.2.2 φ]
  exact integral_inner_congr_ae_of_tsupport_subset huv.symm
    ((tsupport_firstOrderApply_subset (adjointSymbolCLM A) φ).trans φ.tsupport_subset)

/-- A function with an integrable weak $\mathbb{A}$-derivative `g` on `Ω` has
$\mathbb{A}$-derivative measure `(μ.restrict Ω).withDensityᵥ g`. -/
theorem HasADerivMeasure.of_hasWeakFirstOrderDerivOn [OpensMeasurableSpace E] {g : E → W}
    (hw : HasWeakFirstOrderDerivOn A μ Ω u g) (hu : IntegrableOn u Ω μ)
    (hg : IntegrableOn g Ω μ) : HasADerivMeasure A μ Ω u ((μ.restrict Ω).withDensityᵥ g) := by
  refine ⟨hu, fun s hs ↦ ?_, fun φ ↦ ?_⟩
  · rw [withDensityᵥ_apply hg (hs.inter Ω.isOpen.measurableSet), withDensityᵥ_apply hg hs,
      Measure.restrict_restrict (hs.inter Ω.isOpen.measurableSet),
      Measure.restrict_restrict hs, Set.inter_assoc, Set.inter_self]
  · obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hφint := VectorMeasure.integrable_withDensityᵥ_of_bound (ν := μ.restrict Ω) (g := g)
      φ.continuous.aestronglyMeasurable C (.of_forall hC)
    rw [hw.integral_inner_firstOrderApply_eq_neg φ,
      VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hg hφint,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [φ.zero_on_compl hx]]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm (φ x) (g x))

/-- Uniqueness form for weak $\mathbb{A}$-derivatives: any $\mathbb{A}$-derivative measure of a
function with integrable weak $\mathbb{A}$-derivative `g` equals `(μ.restrict Ω).withDensityᵥ g`. -/
theorem HasADerivMeasure.eq_withDensityᵥ_of_hasWeakFirstOrderDerivOn [BorelSpace E] {g : E → W}
    (hm : HasADerivMeasure A μ Ω u m) (hw : HasWeakFirstOrderDerivOn A μ Ω u g)
    (hg : IntegrableOn g Ω μ) : m = (μ.restrict Ω).withDensityᵥ g :=
  hm.unique (HasADerivMeasure.of_hasWeakFirstOrderDerivOn hw hm.integrableOn hg)

/-- Against an additive Haar measure, an integrable `C¹` function on `Ω` with integrable classical
$\mathbb{A}$-derivative has $\mathbb{A}$-derivative measure
`(μ.restrict Ω).withDensityᵥ (firstOrderApply A u)`. -/
theorem hasADerivMeasure_withDensityᵥ_of_contDiffOn [BorelSpace E] [μ.IsAddHaarMeasure]
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω μ)
    (hAu : IntegrableOn (firstOrderApply A u) Ω μ) :
    HasADerivMeasure A μ Ω u ((μ.restrict Ω).withDensityᵥ (firstOrderApply A u)) :=
  HasADerivMeasure.of_hasWeakFirstOrderDerivOn (hasWeakFirstOrderDerivOn_of_contDiffOn hu) hui hAu

/-- Against an additive Haar measure, any $\mathbb{A}$-derivative measure of a `C¹` function on `Ω`
with integrable classical $\mathbb{A}$-derivative equals
`(μ.restrict Ω).withDensityᵥ (firstOrderApply A u)`. -/
theorem HasADerivMeasure.eq_withDensityᵥ_of_contDiffOn [BorelSpace E] [μ.IsAddHaarMeasure]
    (hm : HasADerivMeasure A μ Ω u m) (hu : ContDiffOn ℝ 1 u Ω)
    (hAu : IntegrableOn (firstOrderApply A u) Ω μ) :
    m = (μ.restrict Ω).withDensityᵥ (firstOrderApply A u) :=
  hm.unique (hasADerivMeasure_withDensityᵥ_of_contDiffOn hu hm.integrableOn hAu)

/-- On every open subset `U ≤ Ω`, `aTotalVariationOn A μ U u ≤ m.variation U`. -/
theorem HasADerivMeasure.aTotalVariationOn_le_variation [OpensMeasurableSpace E]
    (hm : HasADerivMeasure A μ Ω u m) {U : Opens E} (hU : U ≤ Ω) :
    aTotalVariationOn A μ U u ≤ m.variation (U : Set E) := by
  refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  let φΩ : 𝓓^{1}(Ω, W) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  change ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φΩ x⟫_ℝ ∂μ) ≤ _
  rw [hm.2.2 φΩ]
  refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans
    (le_of_eq_of_le (Real.eNorm_eq_ofReal_abs _).symm ?_)
  have hB : ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal norm_innerSL_le_one
  calc ‖∫ᵛ x, φΩ x ∂[innerSL ℝ; m]‖ₑ
      ≤ ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ₑ * ∫⁻ x, ‖φΩ x‖ₑ ∂m.variation :=
        VectorMeasure.eNorm_integral_le_lintegral_eNorm
    _ ≤ 1 * ∫⁻ x, (U : Set E).indicator (fun _ ↦ 1) x ∂m.variation := by
        refine mul_le_mul hB (lintegral_mono fun x ↦ ?_) zero_le zero_le_one
        if hx : x ∈ (U : Set E) then
          rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hφ x)
        else
          have hφ0 : φΩ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
          rw [Set.indicator_of_notMem hx, hφ0, eNorm_zero]
    _ = m.variation (U : Set E) := by simp [lintegral_indicator U.isOpen.measurableSet]

/-- Every function admitting an $\mathbb{A}$-derivative measure on `Ω` belongs to `MemBVA`. -/
theorem HasADerivMeasure.memBVA [OpensMeasurableSpace E] (hm : HasADerivMeasure A μ Ω u m) :
    MemBVA A μ Ω u := by
  have _ := isFiniteMeasure_variation_of_finiteDimensional m
  exact memBVA_iff.mpr ⟨hm.integrableOn,
    (hm.aTotalVariationOn_le_variation le_rfl).trans_lt (measure_lt_top m.variation _)⟩

end HasADerivMeasure

/-! ### Section 3: Riesz–Markov–Kakutani Existence and `aDerivMeasure` -/

section Existence

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E]
  {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E} {u v : E → V}
  {m : VectorMeasure E W}

private theorem exists_isFiniteMeasure_regular_of_abs_le (Ω : Opens E) {C : ℝ} (hC : 0 ≤ C)
    (T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) (hT : ∀ φ : 𝓓(Ω, ℝ), |T φ| ≤ C * ‖φ.toBoundedContinuousFunction‖) :
    ∃ ν₁ ν₂ : Measure Ω, IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧
      ν₁.Regular ∧ ν₂.Regular ∧ ∀ φ : 𝓓(Ω, ℝ), T φ = ∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂ := by
  have hT_bound (φ : 𝓓(Ω, ℝ)) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ x, |φ x| ≤ c) : |T φ| ≤ C * c :=
    (hT φ).trans (mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.norm_le hc0).2
      fun x ↦ by simpa [TestFunction.coe_toBoundedContinuousFunction] using hc x) hC)
  let approx (f : C_c(Ω, ℝ)) : ℕ → 𝓓(Ω, ℝ) := (exists_approx_testFunction Ω f).choose
  have happrox (f : C_c(Ω, ℝ)) := (exists_approx_testFunction Ω f).choose_spec
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let extendFun (f : C_c(Ω, ℝ)) : ℝ := limUnder atTop fun n ↦ T (approx f n)
  have htend {f : C_c(Ω, ℝ)} {φ : ℕ → 𝓓(Ω, ℝ)} {ε : ℕ → ℝ}
      (hφ : ∀ n x, |φ n x - zeroExt f x| ≤ ε n) (hε : Tendsto ε atTop (𝓝 0)) :
      Tendsto (fun n ↦ T (φ n)) atTop (𝓝 (extendFun f)) := by
    have hdiff {ψ₁ ψ₂ : 𝓓(Ω, ℝ)} {δ₁ δ₂ : ℝ} (h1 : ∀ x, |ψ₁ x - zeroExt f x| ≤ δ₁)
        (h2 : ∀ x, |ψ₂ x - zeroExt f x| ≤ δ₂) : |T ψ₁ - T ψ₂| ≤ C * (δ₁ + δ₂) := by
      rw [← map_sub]; exact hT_bound (ψ₁ - ψ₂)
        (add_nonneg ((abs_nonneg _).trans (h1 0)) ((abs_nonneg _).trans (h2 0))) fun x ↦ by
          simpa using (abs_sub_le (ψ₁ x) (zeroExt f x) (ψ₂ x)).trans
            (add_le_add (h1 x) ((abs_sub_comm _ _).trans_le (h2 x)))
    have hlim : Tendsto (fun n ↦ T (approx f n)) atTop (𝓝 (extendFun f)) :=
      tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0
        (fun N : ℕ ↦ C * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1))) (fun m n N hm hn ↦ by
          rw [Real.dist_eq]; exact (hdiff (happrox f m) (happrox f n)).trans
            (mul_le_mul_of_nonneg_left (add_le_add (Nat.one_div_le_one_div hm)
              (Nat.one_div_le_one_div hn)) hC)) (by simpa using (h0.add h0).const_mul C)
    simpa only [zero_add] using ((squeeze_zero_norm
      (fun n ↦ (Real.norm_eq_abs _).trans_le (hdiff (hφ n) (happrox f n)))
      (by simpa using (hε.add h0).const_mul C)).add hlim).congr
      fun n ↦ sub_add_cancel _ _
  let Λ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ := {
    toFun := extendFun
    map_add' := fun f g ↦ tendsto_nhds_unique (htend (f := f + g) (φ := approx f + approx g)
      (fun n x ↦ by
        rw [show (approx f + approx g) n x - zeroExt (f + g) x =
          (approx f n x - zeroExt f x) + (approx g n x - zeroExt g x) by
            rw [Pi.add_apply, FunLike.coe_add, Pi.add_apply, zeroExt_add]; ring]
        exact (abs_add_le _ _).trans (add_le_add (happrox f n x) (happrox g n x)))
      (by simpa using h0.add h0)) (((htend (happrox f) h0).add (htend (happrox g) h0)).congr
        fun n ↦ (map_add T _ _).symm)
    map_smul' := fun c f ↦ tendsto_nhds_unique (htend (f := c • f) (φ := c • approx f)
      (ε := fun n ↦ |c| * (1 / ((n : ℝ) + 1))) (fun n x ↦ by
        change |c * _ - zeroExt (c • f) x| ≤ _; rw [zeroExt_smul, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (happrox f n x) (abs_nonneg c))
      (by simpa using h0.const_mul |c|)) (((htend (happrox f) h0).const_mul c).congr
        fun n ↦ by rw [Pi.smul_apply, map_smul, smul_eq_mul]) }
  have hΛ_test (φ : 𝓓(Ω, ℝ)) : Λ φ.toCompactlySupportedContinuousMap = T φ :=
    tendsto_nhds_unique (htend (φ := fun _ ↦ φ) (ε := 0) (fun _ x ↦ by
      simp [zeroExt_toCompactlySupportedContinuousMap]) tendsto_const_nhds) tendsto_const_nhds
  have hΛ_bound (g : C_c(Ω, ℝ)) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ x : Ω, |g x| ≤ c) :
      |Λ g| ≤ C * c := by
    classical
    refine le_of_tendsto_of_tendsto' (htend (happrox g) h0).abs
      (by simpa only [add_zero] using (h0.const_add c).const_mul C)
      fun n ↦ hT_bound _ (by positivity) fun x ↦ ?_
    have hgx : |zeroExt g x| ≤ c :=
      if hx : x ∈ (Ω : Set E) then by simpa [zeroExt_coe _ ⟨x, hx⟩] using hc ⟨x, hx⟩
      else by simpa [zeroExt_of_notMem _ hx] using hc0
    linarith [abs_sub_abs_le_abs_sub (approx g n x) (zeroExt g x), happrox g n x]
  have hbdd (f : C_c(Ω, ℝ)) : BddAbove (Λ '' Icc 0 f) := by
    obtain ⟨B, hB⟩ := (continuous_zeroExt f).bounded_above_of_compact_support
      ((isCompact_image_tsupport f).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_zeroExt_subset f))
    refine ⟨C * max B 0, fun _ ⟨g, ⟨hg0, hgf⟩, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
      (hΛ_bound g (le_max_right B 0) fun x ↦ ?_)⟩
    rw [abs_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self _).trans
      (by rw [← zeroExt_coe f x]; exact (hB x).trans (le_max_left B 0)))
  have := Ω.isOpen.locallyCompactSpace
  let Λpos := TauCeti.RealRMK.posPart Λ hbdd; let Λneg := TauCeti.RealRMK.negPart Λ hbdd
  let ν₁ : Measure Ω := _root_.RealRMK.rieszMeasure Λpos
  let ν₂ : Measure Ω := _root_.RealRMK.rieszMeasure Λneg
  have hcompact_le (K : Set Ω) (hK : IsCompact K) :
      ν₁ K ≤ ENNReal.ofReal C ∧ ν₂ K ≤ ENNReal.ofReal C := by
    obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
      (hK.image continuous_subtypeVal) (Subtype.coe_image_subset _ _)
    let f : C_c(Ω, ℝ) := χ.toCompactlySupportedContinuousMap
    have hfa (x : Ω) : f x = χ x := TestFunction.toCompactlySupportedContinuousMap_apply χ x
    have hf0 (x : Ω) : 0 ≤ f x := hfa x ▸ (hχ01 x).1
    have hfK (x : Ω) (hx : x ∈ K) : f x = 1 :=
      (hfa x).trans (hχ1.self_of_nhdsSet x (mem_image_of_mem _ hx))
    have hgb (g : C_c(Ω, ℝ)) (hg0 : 0 ≤ g) (hgf : g ≤ f) : |Λ g| ≤ C := (hΛ_bound g zero_le_one
      fun x ↦ by rw [abs_of_nonneg (hg0 x)]; exact (hgf x).trans (hfa x ▸ (hχ01 x).2)).trans_eq
      (mul_one C)
    exact ⟨(_root_.RealRMK.rieszMeasure_le_of_eq_one Λpos hf0 hK hfK).trans
        (ENNReal.ofReal_le_ofReal (TauCeti.RealRMK.posPart_apply_le hbdd hf0 fun g hg0 hgf ↦
          (le_abs_self _).trans (hgb g hg0 hgf))),
      (_root_.RealRMK.rieszMeasure_le_of_eq_one Λneg hf0 hK hfK).trans
        (ENNReal.ofReal_le_ofReal (TauCeti.RealRMK.negPart_apply_le hbdd hf0 fun g hg0 hgf ↦
          (neg_le_abs _).trans (hgb g hg0 hgf)))⟩
  have hfin (ν : Measure Ω) [ν.Regular] (hν : ∀ K, IsCompact K → ν K ≤ ENNReal.ofReal C) :
      IsFiniteMeasure ν := ⟨by rw [isOpen_univ.measure_eq_iSup_isCompact]; exact
    (iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le (hν K)).trans_lt ENNReal.ofReal_lt_top⟩
  have _ : ν₁.Regular := _root_.RealRMK.regular_rieszMeasure Λpos
  have _ : ν₂.Regular := _root_.RealRMK.regular_rieszMeasure Λneg
  refine ⟨ν₁, ν₂, hfin ν₁ fun K hK ↦ (hcompact_le K hK).1,
    hfin ν₂ fun K hK ↦ (hcompact_le K hK).2, inferInstance, inferInstance, fun φ ↦ ?_⟩
  have hrep := (TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart hbdd
    φ.toCompactlySupportedContinuousMap).symm
  simp only [TestFunction.toCompactlySupportedContinuousMap_apply] at hrep; exact hΛ_test φ ▸ hrep

/-- **Riesz–Markov–Kakutani existence of $\mathbb{A}$-derivative measures.** Every function
`u` satisfying `MemBVA A μ Ω u` admits a finite-variation vector measure `m : VectorMeasure E W`
satisfying `HasADerivMeasure A μ Ω u m`. -/
theorem MemBVA.exists_hasADerivMeasure (hu : MemBVA A μ Ω u) :
    ∃ m : VectorMeasure E W, HasADerivMeasure A μ Ω u m := by
  set bW := stdOrthonormalBasis ℝ W
  let B := adjointSymbolCLM A
  let Φ (j : Fin (Module.finrank ℝ W)) := TestFunction.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (bW j)) (E := E) (Ω := Ω) (n := (⊤ : ℕ∞))
  have hint (ψ : 𝓓(Ω, W)) : Integrable (fun x ↦ ⟪u x, firstOrderApply B ψ x⟫_ℝ) μ :=
    integrable_inner_firstOrderApply B hu.integrableOn (toTestFunctionOne ψ)
  have hT_ex (j : Fin (Module.finrank ℝ W)) :
      ∃ ν₁ ν₂ : Measure Ω, IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧
        ∀ φ : 𝓓(Ω, ℝ), -∫ x, ⟪u x, firstOrderApply B (Φ j φ) x⟫_ℝ ∂μ =
          ∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂ := by
    let T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ := {
      toFun := fun φ ↦ -∫ x, ⟪u x, firstOrderApply B (Φ j φ) x⟫_ℝ ∂μ
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [show ∀ x, firstOrderApply B (Φ j (φ₁ + φ₂)) x =
            firstOrderApply B (Φ j φ₁) x + firstOrderApply B (Φ j φ₂) x from fun x ↦ by
          dsimp only [Φ]; rw [map_add]; exact firstOrderApply_add _
            ((Φ j φ₁).contDiff.differentiable (by simp) x)
            ((Φ j φ₂).contDiff.differentiable (by simp) x), inner_add_right]
        rw [integral_add (hint (Φ j φ₁)) (hint (Φ j φ₂)), neg_add]
      map_smul' := fun c φ ↦ by
        simp_rw [show ∀ x, firstOrderApply B (Φ j (c • φ)) x =
            c • firstOrderApply B (Φ j φ) x from fun x ↦ by
          dsimp only [Φ]; rw [map_smul]
          exact firstOrderApply_smul _ c ((Φ j φ).contDiff.differentiable (by simp) x),
          real_inner_smul_right, integral_const_mul, smul_eq_mul]; simp }
    have hT (φ : 𝓓(Ω, ℝ)) :
        |T φ| ≤ (aTotalVariationOn A μ Ω u).toReal * ‖φ.toBoundedContinuousFunction‖ := by
      have hbound := ofReal_abs_integral_le_ofReal_mul_aTotalVariationOn (A := A) (μ := μ)
        (u := u) (toTestFunctionOne (Φ j φ)) (c := ‖φ.toBoundedContinuousFunction‖) fun x ↦ by
        change ‖φ x • bW j‖ ≤ ‖φ.toBoundedContinuousFunction‖
        rw [norm_smul, bW.orthonormal.1 j, mul_one]
        exact φ.toBoundedContinuousFunction.norm_coe_le_norm x
      rw [show |T φ| = |∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A)
          (toTestFunctionOne (Φ j φ)) x⟫_ℝ ∂μ| by
        dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]; exact abs_neg _]
      refine ((ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        hu.aTotalVariationOn_lt_top.ne)).1 hbound).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm])
    obtain ⟨ν₁, ν₂, h₁, h₂, -, -, hrep⟩ :=
      exists_isFiniteMeasure_regular_of_abs_le Ω ENNReal.toReal_nonneg T hT
    exact ⟨ν₁, ν₂, h₁, h₂, hrep⟩
  choose ν₁ ν₂ hfin₁ hfin₂ hrep using hT_ex
  let σ : Fin (Module.finrank ℝ W) → SignedMeasure E := fun j ↦
    ((ν₁ j).map Subtype.val).toSignedMeasure - ((ν₂ j).map Subtype.val).toSignedMeasure
  let m : VectorMeasure E W :=
    ∑ j, VectorMeasure.mapRangeL (ContinuousLinearMap.toSpanSingleton ℝ (bW j)) (σ j)
  refine ⟨m, (hasADerivMeasure_iff_testFunction).2 ⟨hu.integrableOn, fun s hs ↦ ?_, fun φ ↦ ?_⟩⟩
  · have hσ_dom (j : Fin (Module.finrank ℝ W)) : σ j (s ∩ (Ω : Set E)) = σ j s := by
      have hpre : (Subtype.val : Ω → E) ⁻¹' (s ∩ (Ω : Set E)) = (Subtype.val : Ω → E) ⁻¹' s := by
        ext x; simp
      have hmap (ν : Measure Ω) [IsFiniteMeasure ν] :
          (ν.map Subtype.val).real (s ∩ (Ω : Set E)) = (ν.map Subtype.val).real s := by
        simp only [measureReal_def, Measure.map_apply continuous_subtypeVal.measurable
          (hs.inter Ω.isOpen.measurableSet), Measure.map_apply continuous_subtypeVal.measurable hs,
          hpre]
      rw [Measure.toSignedMeasure_sub_apply (hs.inter Ω.isOpen.measurableSet),
        Measure.toSignedMeasure_sub_apply hs, hmap (ν₁ j), hmap (ν₂ j)]
    simp only [m, FunLike.coe_sum, Finset.sum_apply, VectorMeasure.mapRangeL_apply,
      ContinuousLinearMap.toSpanSingleton_apply, hσ_dom]
  · set φj : Fin (Module.finrank ℝ W) → 𝓓(Ω, ℝ) :=
      fun j ↦ TestFunction.postcompCLM (innerSL ℝ (bW j)) φ
    have hφ_sum : ∑ j, Φ j (φj j) = φ := by
      ext x; rw [FunLike.coe_sum, Finset.sum_apply]; simpa [Φ, φj] using bW.sum_repr' (φ x)
    have hL : ∫ x, ⟪u x, firstOrderApply B φ x⟫_ℝ ∂μ =
        ∑ j, ∫ x, ⟪u x, firstOrderApply B (Φ j (φj j)) x⟫_ℝ ∂μ := by
      rw [← integral_finsetSum _ fun j _ ↦ hint (Φ j (φj j))]; congr 1 with x
      conv_lhs => rw [← hφ_sum, FunLike.coe_sum]
      rw [firstOrderApply_finsetSum Finset.univ _ _ x fun j _ ↦
        ((Φ j (φj j)).contDiff.differentiable (by simp) x), inner_sum]
    have hR : ∫ᵛ x, φ x ∂[innerSL ℝ; m] =
        ∑ j, ∫ᵛ x, φj j x ∂[ContinuousLinearMap.mul ℝ ℝ; σ j] := by
      rw [VectorMeasure.integral_finsetSum_vectorMeasure fun j _ ↦
        integrable_testFunction_vectorMeasure _ φ]
      exact Finset.sum_congr rfl fun j _ ↦
        (integral_innerSL_mapRangeL_toSpanSingleton (σ j) (bW j) φ).trans rfl
    rw [hL, hR, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hintM (ν : Measure Ω) [IsFiniteMeasure ν] :
        Integrable (fun x ↦ (φj j : E → ℝ) x) (ν.map Subtype.val) :=
      (φj j).continuous.integrable_of_hasCompactSupport (φj j).hasCompactSupport
    rw [VectorMeasure.integral_mul_toSignedMeasure_sub (hintM (ν₁ j)) (hintM (ν₂ j)),
      integral_map continuous_subtypeVal.aemeasurable (φj j).continuous.aestronglyMeasurable,
      integral_map continuous_subtypeVal.aemeasurable (φj j).continuous.aestronglyMeasurable,
      ← hrep j (φj j), neg_neg]

/-- Canonical $\mathbb{A}$-derivative vector measure of `u` on `Ω` when `MemBVA`, else `0`. -/
def aDerivMeasure (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) (u : E → V) :
    VectorMeasure E W := by
  classical exact if h : MemBVA A μ Ω u then h.exists_hasADerivMeasure.choose else 0

/-- Every `MemBVA` function satisfies `HasADerivMeasure A μ Ω u (aDerivMeasure A μ Ω u)`. -/
theorem MemBVA.hasADerivMeasure (hu : MemBVA A μ Ω u) :
    HasADerivMeasure A μ Ω u (aDerivMeasure A μ Ω u) := by
  classical simpa only [aDerivMeasure, dite_eq_left hu] using hu.exists_hasADerivMeasure.choose_spec

/-- Any `m` satisfying `HasADerivMeasure A μ Ω u m` equals `aDerivMeasure A μ Ω u`. -/
theorem aDerivMeasure_eq (hm : HasADerivMeasure A μ Ω u m) : aDerivMeasure A μ Ω u = m :=
  hm.memBVA.hasADerivMeasure.unique hm

/-- Outside `MemBVA`, `aDerivMeasure` defaults to `0`. -/
theorem aDerivMeasure_of_not_memBVA (h : ¬ MemBVA A μ Ω u) : aDerivMeasure A μ Ω u = 0 := by
  classical rw [aDerivMeasure, dite_eq_right h]

/-- `aDerivMeasure A μ Ω u` is supported on `Ω`. -/
theorem aDerivMeasure_restrict_domain :
    (aDerivMeasure A μ Ω u).restrict (Ω : Set E) = aDerivMeasure A μ Ω u := by
  classical
  exact if hu : MemBVA A μ Ω u then hu.hasADerivMeasure.restrict_domain
  else by simp [aDerivMeasure_of_not_memBVA hu]

/-- The zero function has `aDerivMeasure = 0`. -/
@[simp] theorem aDerivMeasure_zero : aDerivMeasure A μ Ω (0 : E → V) = 0 :=
  aDerivMeasure_eq hasADerivMeasure_zero

/-- Additivity of `aDerivMeasure` on `MemBVA`. -/
theorem aDerivMeasure_add (hu : MemBVA A μ Ω u) (hv : MemBVA A μ Ω v) :
    aDerivMeasure A μ Ω (u + v) = aDerivMeasure A μ Ω u + aDerivMeasure A μ Ω v :=
  aDerivMeasure_eq (hu.hasADerivMeasure.add hv.hasADerivMeasure)

/-- Negation commutes with `aDerivMeasure`. -/
@[simp] theorem aDerivMeasure_neg : aDerivMeasure A μ Ω (-u) = -aDerivMeasure A μ Ω u := by
  classical
  exact if hu : MemBVA A μ Ω u then aDerivMeasure_eq hu.hasADerivMeasure.neg
  else by
    have hnu : ¬ MemBVA A μ Ω (-u) := fun h ↦ hu (memBVA_neg_iff.1 h)
    simp [aDerivMeasure_of_not_memBVA hu, aDerivMeasure_of_not_memBVA hnu]

/-- Subtraction formula for `aDerivMeasure` on `MemBVA`. -/
theorem aDerivMeasure_sub (hu : MemBVA A μ Ω u) (hv : MemBVA A μ Ω v) :
    aDerivMeasure A μ Ω (u - v) = aDerivMeasure A μ Ω u - aDerivMeasure A μ Ω v :=
  aDerivMeasure_eq (hu.hasADerivMeasure.sub hv.hasADerivMeasure)

/-- Real scaling homogeneity of `aDerivMeasure`. -/
theorem aDerivMeasure_smul (c : ℝ) :
    aDerivMeasure A μ Ω (c • u) = c • aDerivMeasure A μ Ω u := by
  classical
  rcases eq_or_ne c 0 with rfl | hc; · simp
  if hu : MemBVA A μ Ω u then exact aDerivMeasure_eq (hu.hasADerivMeasure.smul c)
  else
    have hcu : ¬ MemBVA A μ Ω (c • u) := fun h ↦ hu (by simpa [hc] using h.smul c⁻¹)
    simp [aDerivMeasure_of_not_memBVA hu, aDerivMeasure_of_not_memBVA hcu]

/-- Locality: `aDerivMeasure A μ Ω u` depends only on `u` almost everywhere on `Ω`. -/
theorem aDerivMeasure_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    aDerivMeasure A μ Ω u = aDerivMeasure A μ Ω v := by
  classical
  exact if hu : MemBVA A μ Ω u then (aDerivMeasure_eq (hu.hasADerivMeasure.congr_ae h)).symm
  else by
    have hv : ¬ MemBVA A μ Ω v := fun h' ↦ hu ((memBVA_congr_ae h).2 h')
    rw [aDerivMeasure_of_not_memBVA hu, aDerivMeasure_of_not_memBVA hv]

/-- For `u` with an integrable weak $\mathbb{A}$-derivative `g` on `Ω`,
`aDerivMeasure A μ Ω u = (μ.restrict Ω).withDensityᵥ g`. -/
theorem aDerivMeasure_eq_withDensityᵥ_of_hasWeakFirstOrderDerivOn {g : E → W}
    (hw : HasWeakFirstOrderDerivOn A μ Ω u g) (hu : IntegrableOn u Ω μ)
    (hg : IntegrableOn g Ω μ) : aDerivMeasure A μ Ω u = (μ.restrict Ω).withDensityᵥ g :=
  aDerivMeasure_eq (HasADerivMeasure.of_hasWeakFirstOrderDerivOn hw hu hg)

/-- Against an additive Haar measure, an integrable `C¹` function on `Ω` with integrable
$\mathbb{A}$-derivative satisfies
`aDerivMeasure A μ Ω u = (μ.restrict Ω).withDensityᵥ (firstOrderApply A u)`. -/
theorem aDerivMeasure_eq_withDensityᵥ_of_contDiffOn [μ.IsAddHaarMeasure]
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω μ)
    (hAu : IntegrableOn (firstOrderApply A u) Ω μ) :
    aDerivMeasure A μ Ω u = (μ.restrict Ω).withDensityᵥ (firstOrderApply A u) :=
  aDerivMeasure_eq (hasADerivMeasure_withDensityᵥ_of_contDiffOn hu hui hAu)

end Existence

/-! ### Section 4: Variation Identity (`m.variation U = aTotalVariationOn A μ U u`) -/

section VariationIdentity

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E]
  {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω U : Opens E} {u : E → V} {m : VectorMeasure E W}

private noncomputable def unitDir (v : W) : W := by
  classical exact if v = 0 then 0 else ‖v‖⁻¹ • v

omit [FiniteDimensional ℝ W] in
private lemma norm_unitDir_le (v : W) : ‖unitDir v‖ ≤ 1 := by
  classical rcases eq_or_ne v 0 with rfl | hv <;> simp [unitDir, *, norm_smul]

omit [FiniteDimensional ℝ W] in
private lemma inner_unitDir_self (v : W) : ⟪unitDir v, v⟫_ℝ = ‖v‖ := by
  classical rcases eq_or_ne v 0 with rfl | hv
  · simp [unitDir]
  · simp only [unitDir, hv, ite_false, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_mul]

omit [FiniteDimensional ℝ E] in
private lemma cutoff_pair_lower_bound {U : Opens E} (m : VectorMeasure E W) {p K Vset : Set E}
    (hp : MeasurableSet p) (hKp : K ⊆ p) (hK : IsCompact K) (hVo : IsOpen Vset)
    (hKV : K ⊆ Vset) {ε : ℝ} (hε : 0 ≤ ε) (hKm : m.variation (p \ K) ≤ ENNReal.ofReal ε)
    (hVm : m.variation (Vset \ K) ≤ ENNReal.ofReal ε) (χ : 𝓓(U, ℝ))
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) (hχ1 : ∀ᶠ x in 𝓝ˢ K, χ x = 1) (hχV : tsupport χ ⊆ Vset) :
    ‖m p‖ - 2 * ε ≤ ∫ᵛ x, (TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ (unitDir (m K))) χ) x ∂[innerSL ℝ; m] := by
  have _ := isFiniteMeasure_variation_of_finiteDimensional m
  set w : W := unitDir (m K)
  have hKp_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hV_diff_meas : MeasurableSet (Vset \ K) := hVo.measurableSet.diff hKp_meas
  let ψ := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) χ
  have hχw (x : E) : ‖χ x • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (hχ01 x).1]
    exact (mul_le_of_le_one_right (hχ01 x).1 (norm_unitDir_le _)).trans (hχ01 x).2
  have hsplit : (ψ : E → W) = K.indicator (fun _ ↦ w) +
      (Vset \ K).indicator (fun x ↦ χ x • w) := by
    ext x; simp only [ψ, Pi.add_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    if hxK : x ∈ K then simp [hxK, hKV hxK, hχ1.self_of_nhdsSet x hxK]
    else if hxV : x ∈ Vset then simp [hxK, hxV]
    else simp [hxK, hxV, image_eq_zero_of_notMem_tsupport fun hm ↦ hxV (hχV hm)]
  have hint1 : m.Integrable (K.indicator (fun _ ↦ w)) :=
    (integrableOn_const (measure_lt_top m.variation _).ne).integrable_indicator hKp_meas
  have hint2 : m.Integrable ((Vset \ K).indicator (fun x ↦ χ x • w)) :=
    (integrable_indicator_iff hV_diff_meas).2 (IntegrableOn.mono_set (Integrable.integrableOn
      (Integrable.of_bound (χ.continuous.smul continuous_const).aestronglyMeasurable 1
        (.of_forall hχw))) (subset_univ _))
  have hI2 : ‖∫ᵛ x, (Vset \ K).indicator (fun x ↦ χ x • w) x ∂[innerSL ℝ; m]‖ ≤ ε :=
    VectorMeasure.norm_integral_le_integral_norm.trans (calc
      ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ *
          ∫ x, ‖(Vset \ K).indicator (fun x ↦ χ x • w) x‖ ∂m.variation
        ≤ 1 * ∫ x, (Vset \ K).indicator (fun _ ↦ (1 : ℝ)) x ∂m.variation :=
          mul_le_mul norm_innerSL_le_one (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_const (1 : ℝ)).indicator hV_diff_meas) (.of_forall fun x ↦ by
              dsimp only; if hx : x ∈ Vset \ K then
                rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hχw x
              else simp [hx])) (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one
      _ = m.variation.real (Vset \ K) := by
          rw [one_mul, integral_indicator hV_diff_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε hVm)
  have hm_diff : ‖m p‖ - ε ≤ ‖m K‖ := by
    have htri : ‖m p‖ ≤ ‖m K‖ + ‖m (p \ K)‖ := by
      rw [show m p = m K + m (p \ K) by
        conv_lhs => rw [← union_sdiff_cancel hKp]
        exact m.of_union disjoint_sdiff_self_right hKp_meas (hp.diff hKp_meas)]
      exact norm_add_le _ _
    linarith [(VectorMeasure.norm_measure_le_variation (measure_ne_top _ _)).trans
      (ENNReal.toReal_le_of_le_ofReal hε hKm)]
  rw [show ∫ᵛ x, ψ x ∂[innerSL ℝ; m] =
      ‖m K‖ + ∫ᵛ x, (Vset \ K).indicator (fun x ↦ χ x • w) x ∂[innerSL ℝ; m] by
    rw [← inner_unitDir_self (m K), show ⟪unitDir (m K), m K⟫_ℝ = innerSL ℝ w (m K) from rfl,
      ← VectorMeasure.integral_indicator_const (B := innerSL ℝ) w hKp_meas,
      ← VectorMeasure.integral_add hint1 hint2]; simp [hsplit]]
  linarith [(abs_le.1 (by simpa [Real.norm_eq_abs] using hI2)).1]

/-- **Upper bound on variation (`m.variation U ≤ aTotalVariationOn A μ U u`).** On every open
subset `U ≤ Ω`, `m.variation U` is bounded by the variational $\mathbb{A}$-total variation. -/
theorem HasADerivMeasure.variation_le_aTotalVariationOn (hm : HasADerivMeasure A μ Ω u m)
    (hU : U ≤ Ω) : m.variation (U : Set E) ≤ aTotalVariationOn A μ U u := by
  have _ := isFiniteMeasure_variation_of_finiteDimensional m
  by_contra hlt; push Not at hlt
  obtain ⟨P, hPU, hPdisj, hPmeas, hPgt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation m U.isOpen.measurableSet hlt
  have htv_top : aTotalVariationOn A μ U u < ⊤ := hlt.trans (measure_lt_top m.variation _)
  have hreal_lt : (aTotalVariationOn A μ U u).toReal < ∑ p ∈ P, ‖m p‖ := by
    simpa only [ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top), toReal_eNorm] using
      ENNReal.toReal_strict_mono (ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top).ne hPgt
  set D : ℝ := (∑ p ∈ P, ‖m p‖) - (aTotalVariationOn A μ U u).toReal
  set ε : ℝ := D / (3 * (P.card : ℝ) + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hreal_lt) (by positivity)
  have _ : m.variation.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  choose K hKp hK hKm using fun p : P ↦ (hPmeas p.val p.property).exists_isCompact_sdiff_lt
    (μ := m.variation) (measure_ne_top m.variation _) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨δ₀, hδ₀, hthick⟩ := exists_thickenings_pairwiseDisjoint K hK fun i j hij ↦
    (hPdisj i.property j.property (Subtype.coe_ne_coe.mpr hij)).mono (hKp i) (hKp j)
  choose Wset hKW hWo hWm using fun p : P ↦
    (hK p).exists_isOpen_lt_add (μ := m.variation) (ENNReal.ofReal_pos.mpr hε).ne'
  let Vset : P → Set E := fun p ↦ Wset p ∩ Metric.thickening δ₀ (K p) ∩ (U : Set E)
  have hVo (p : P) : IsOpen (Vset p) := ((hWo p).inter isOpen_thickening).inter U.isOpen
  have hKV (p : P) : K p ⊆ Vset p := subset_inter (subset_inter (hKW p)
    (self_subset_thickening hδ₀ (K p))) ((hKp p).trans (hPU p.val p.property))
  choose χ hχ01 hχ1 hχV using fun p : P ↦ TestFunction.exists_cutoff_tsupport_subset
    (n := (⊤ : ℕ∞)) (hK p) ((hVo p).mem_nhdsSet.mpr (hKV p)) ((hKp p).trans (hPU p.val p.property))
  let ψ : P → 𝓓(U, W) := fun p ↦
    TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (unitDir (m (K p)))) (χ p)
  let φ : 𝓓(U, W) := -∑ p : P, ψ p
  have hφ_norm (x : E) : ‖φ x‖ ≤ 1 := by
    rw [show (φ : E → W) x = -∑ p : P, (χ p : E → ℝ) x • unitDir (m (K p)) by simp [φ, ψ],
      norm_neg]
    by_cases hex : ∃ p₀ : P, x ∈ Vset p₀
    · obtain ⟨p₀, hp₀⟩ := hex; rw [Finset.sum_eq_single p₀]
      · rw [norm_smul, Real.norm_of_nonneg (hχ01 p₀ x).1]
        exact (mul_le_of_le_one_right (hχ01 p₀ x).1 (norm_unitDir_le _)).trans (hχ01 p₀ x).2
      · intro q _ hqp; simp [image_eq_zero_of_notMem_tsupport fun hm ↦
          ((hthick hqp.symm).mono (fun _ h ↦ h.1.2) (fun _ h ↦ h.1.2)).notMem_of_mem_left
            hp₀ (hχV q hm)]
      · intro hm; exact absurd (Finset.mem_univ p₀) hm
    · push Not at hex; simp [fun p ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hex p (hχV p hm)]
  have hterm (p : P) : ‖m p.val‖ - 2 * ε ≤ ∫ᵛ x, ψ p x ∂[innerSL ℝ; m] :=
    cutoff_pair_lower_bound m (hPmeas p.val p.property) (hKp p) (hK p) (hVo p) (hKV p) hε.le
        (hKm p).le
      ((measure_mono (sdiff_subset_sdiff_left fun x (hx : x ∈ Vset p) ↦ hx.1.1)).trans
        (measure_sdiff_lt_of_lt_add (hK p).isClosed.measurableSet.nullMeasurableSet (hKW p)
          (measure_ne_top _ _) (hWm p)).le) (χ p) (hχ01 p) (hχ1 p) (hχV p)
  let φΩ : 𝓓^{1}(Ω, W) :=
    ⟨φ, φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  have hint_pair : ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) (toTestFunctionOne φ) x⟫_ℝ ∂μ =
      ∑ p : P, ∫ᵛ x, ψ p x ∂[innerSL ℝ; m] := by
    change ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φΩ x⟫_ℝ ∂μ = _; rw [hm.2.2 φΩ]
    rw [show -∫ᵛ x, φΩ x ∂[innerSL ℝ; m] = ∫ᵛ x, ∑ p : P, ψ p x ∂[innerSL ℝ; m] by
      rw [← VectorMeasure.integral_fun_neg]; congr 1; ext x; simp [φΩ, φ]]
    exact VectorMeasure.integral_finsetSum _ fun p _ ↦ integrable_testFunction_vectorMeasure m (ψ p)
  have hge : (aTotalVariationOn A μ U u).toReal <
      ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) (toTestFunctionOne φ) x⟫_ℝ ∂μ := by
    rw [hint_pair]
    have hsum_le := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hterm p
    have hcard : ∑ p : P, (‖m p.val‖ - 2 * ε) = (∑ p ∈ P, ‖m p‖) - 2 * (P.card : ℝ) * ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.sum_coe_sort P fun p ↦ ‖m p‖, nsmul_eq_mul]; ring
    have hlt_D : 2 * (P.card : ℝ) * ε < D := by
      dsimp [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hle := ENNReal.toReal_mono htv_top.ne
    (ofReal_integral_le_aTotalVariationOn (A := A) (μ := μ) (u := u) (toTestFunctionOne φ) hφ_norm)
  rw [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := aTotalVariationOn A μ U u)])]
    at hle
  linarith

/-- **Variation identity on open subsets.** For any `HasADerivMeasure A μ Ω u m` and any open
subset `U ≤ Ω`, `m.variation U = aTotalVariationOn A μ U u`. -/
theorem HasADerivMeasure.variation_eq_aTotalVariationOn (hm : HasADerivMeasure A μ Ω u m)
    (hU : U ≤ Ω) : m.variation (U : Set E) = aTotalVariationOn A μ U u :=
  le_antisymm (hm.variation_le_aTotalVariationOn hU) (hm.aTotalVariationOn_le_variation hU)

/-- **Global variation identity.** `m.variation Set.univ = aTotalVariationOn A μ Ω u`. -/
theorem HasADerivMeasure.variation_univ (hm : HasADerivMeasure A μ Ω u m) :
    m.variation Set.univ = aTotalVariationOn A μ Ω u := by
  have hadd := measure_add_measure_compl (μ := m.variation) Ω.isOpen.measurableSet
  rw [hm.variation_compl_domain_eq_zero, add_zero] at hadd
  rw [← hadd, hm.variation_eq_aTotalVariationOn le_rfl]

/-- On `U ≤ Ω`, `(aDerivMeasure A μ Ω u).variation U = aTotalVariationOn A μ U u` for `MemBVA`. -/
theorem MemBVA.aDerivMeasure_variation_eq (hu : MemBVA A μ Ω u) (hU : U ≤ Ω) :
    (aDerivMeasure A μ Ω u).variation (U : Set E) = aTotalVariationOn A μ U u :=
  hu.hasADerivMeasure.variation_eq_aTotalVariationOn hU

/-- For `MemBVA`, `(aDerivMeasure A μ Ω u).variation Set.univ = aTotalVariationOn A μ Ω u`. -/
theorem MemBVA.aDerivMeasure_variation_univ (hu : MemBVA A μ Ω u) :
    (aDerivMeasure A μ Ω u).variation Set.univ = aTotalVariationOn A μ Ω u :=
  hu.hasADerivMeasure.variation_univ

/-- A `MemBVA` function has zero $\mathbb{A}$-derivative measure iff its variational
$\mathbb{A}$-total variation vanishes. -/
theorem MemBVA.aDerivMeasure_eq_zero_iff_aTotalVariationOn_eq_zero (hu : MemBVA A μ Ω u) :
    aDerivMeasure A μ Ω u = 0 ↔ aTotalVariationOn A μ Ω u = 0 := by
  rw [← VectorMeasure.variation_eq_zero, ← Measure.measure_univ_eq_zero,
    hu.aDerivMeasure_variation_univ]

end VariationIdentity

/-! ### Section 5: Concrete Witnesses on the Unit Ball in `ℝ²` -/

section Witnesses

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Against an additive Haar measure, every constant function has `aDerivMeasure = 0`. -/
@[simp] theorem aDerivMeasure_const [μ.IsAddHaarMeasure] (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E)
    (c : V) : aDerivMeasure A μ Ω (fun _ ↦ c) = 0 := by
  classical
  exact if h : MemBVA A μ Ω (fun _ ↦ c) then by
    rw [h.aDerivMeasure_eq_zero_iff_aTotalVariationOn_eq_zero, aTotalVariationOn_const]
  else aDerivMeasure_of_not_memBVA h

/-- On `ball 0 1 ⊂ ℝ²`, every constant field belongs to `MemBVA` and has `aDerivMeasure = 0`. -/
theorem aDerivMeasure_const_unitBall2D_eq_zero
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] (V →L[ℝ] W)) (c : V) :
    aDerivMeasure A volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun _ ↦ c) = 0 ∧
      MemBVA A volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun _ ↦ c) :=
  ⟨aDerivMeasure_const A _ c, (aTotalVariationOn_const_unitBall2D_eq_zero A c).2⟩

/-- On `ball 0 1 ⊂ ℝ²`, `id` under Frobenius-valued `fullGradSymbol` has nonzero
`aDerivMeasure` equal to `(volume.restrict (ball 0 1)).withDensityᵥ (fun _ ↦ constMatrix)`. -/
theorem aDerivMeasure_fullGrad_id_unitBall2D :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] (E →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) _ (frobeniusEquiv2D : _ →L[ℝ] _)).comp
        (fullGradSymbol E E)
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let constMatrix : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      frobeniusEquiv2D (ContinuousLinearMap.id ℝ E)
    aDerivMeasure A volume Ω id = (volume.restrict (Metric.ball (0 : E) 1)).withDensityᵥ
        (fun _ ↦ constMatrix) ∧
      aDerivMeasure A volume Ω id ≠ 0 := by
  intro E A Ω constMatrix
  have hmem := memBVA_fullGrad_id_unitBall2D
  have heval : firstOrderApply A id = fun _ ↦ constMatrix := by
    ext x p
    rw [show firstOrderApply A id x = frobeniusEquiv2D (firstOrderApply (fullGradSymbol E E) id x)
      by simp [firstOrderApply_def, A, map_sum], firstOrderApply_fullGradSymbol, fderiv_id]
  have heq : aDerivMeasure A volume Ω id =
      (volume.restrict (Metric.ball (0 : E) 1)).withDensityᵥ (fun _ ↦ constMatrix) := by
    rw [aDerivMeasure_eq_withDensityᵥ_of_contDiffOn contDiff_id.contDiffOn
      hmem.2.2.2.integrableOn (heval ▸ integrableOn_const measure_ball_lt_top.ne), heval]; rfl
  exact ⟨heq, fun h0 ↦
    hmem.2.1.ne' (hmem.2.2.2.aDerivMeasure_eq_zero_iff_aTotalVariationOn_eq_zero.mp h0)⟩

end Witnesses

end OperatorBV
