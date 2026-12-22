/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Measure.PsiWeak
public import PaperLib.Topology.MetricSpace.Equivalence
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure

/-!
# $\psi$-Weak Relative Compactness, Topology Coincidence, and Polynomial Gauges

This module establishes relative $\psi$-weak compactness criteria on Polish spaces (in terms of
$\psi$-tightness, inf-compact Lyapunov super-weights, and uniform $\psi$-integrability), proves that
local uniform $\psi$-integrability is equivalent to coincidence of the relative weak and $\psi$-weak
topologies, and constructs polynomial gauges $\psi_p(x) = (1 + \Vert x \Vert)^p$ together with
concrete separating families on $\mathbb{R}$.

## Main declarations

- `MeasureTheory.weightedFiniteMeasure`, `MeasureTheory.continuous_weightedFiniteMeasure`:
  continuous embedding $\mu \mapsto \psi \cdot \mu$ into finite Borel measures.
- `MeasureTheory.tfae_psiWeak_compact`, `MeasureTheory.isUniformlyPsiIntegrating_of_tight_psi`,
  `MeasureTheory.isUniformlyPsiIntegrating_tfae`: Prokhorov-style characterizations of relative
  $\psi$-weak compactness on Polish spaces.
- `MeasureTheory.topology_eq_psiWeakOnSetTopology_of_isLocallyUniformlyPsiIntegrating`,
  `MeasureTheory.isLocallyUniformlyPsiIntegrating_iff_topology_eq`,
  `MeasureTheory.continuous_iff_continuous_psiWeakOnSet`,
  `MeasureTheory.continuous_subtype_of_continuous_psiWeakTopology`,
  `MeasureTheory.tendsto_nhds_subtype_iff_tendsto_nhds_psiWeakTopology`,
  `MeasureTheory.metric_continuous_transfer_of_isLocallyUniformlyPsiIntegrating`: coincidence of the
  relative weak and $\psi$-weak topologies and continuity transfer onto locally uniformly
  $\psi$-integrating sets.
- `MeasureTheory.psiPow`, `MeasureTheory.compactSupportProbSet`, `MeasureTheory.tailSpikeProbSeq`,
  `MeasureTheory.tailSpikeSet`: polynomial gauges $(1 + \Vert x \Vert)^p$, compactly supported
  probability measures, and separating witnesses on $\mathbb{R}$ for $0 \le q < p$.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MeasureTheory

/-! ### Part 1: Private Truncation and Integral Helpers -/

private lemma ofReal_integral_psi_eq_lintegral {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ0 : ∀ x, 0 ≤ ψ x) {μ : Measure E} (hμ : Integrable ψ μ) :
    ENNReal.ofReal (∫ x, ψ x ∂μ) = ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal hμ (Eventually.of_forall hψ0)

private lemma integrableOn_and_setIntegral_le_iff_setLIntegral_le {E : Type*} [MeasurableSpace E]
    {ψ : E → ℝ} (hψm : Measurable ψ) {s : Set E} (hs : MeasurableSet s)
    (hψs : ∀ x ∈ s, 0 ≤ ψ x) {μ : Measure E} {ε : ℝ} (hε : 0 ≤ ε) :
    (IntegrableOn ψ s μ ∧ ∫ x in s, ψ x ∂μ ≤ ε) ↔
      ∫⁻ x in s, ENNReal.ofReal (ψ x) ∂μ ≤ ENNReal.ofReal ε := by
  have hnn : 0 ≤ᵐ[μ.restrict s] ψ := ae_restrict_of_forall_mem hs hψs
  refine ⟨fun ⟨hint, hle⟩ ↦ (ofReal_integral_eq_lintegral_ofReal hint hnn).symm ▸
    ENNReal.ofReal_le_ofReal hle, fun hle ↦ ?_⟩
  refine ⟨⟨hψm.aestronglyMeasurable.restrict,
    (hasFiniteIntegral_iff_ofReal hnn).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hψm.aestronglyMeasurable.restrict]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hε)

private lemma trunc_diff_le_indicator {E : Type*} {ψ f : E → ℝ} {C a : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hf : ∀ x, |f x| ≤ C * ψ x) (x : E) :
    |f x - max (-(C * a)) (min (C * a) (f x))| ≤
      Set.indicator {y | a ≤ ψ y} (fun y ↦ C * ψ y) x := by
  set R := C * a
  by_cases hx : |f x| ≤ R
  · obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rw [min_eq_right hx2, max_eq_right hx1, sub_self, abs_zero]
    exact Set.indicator_nonneg (fun y _ ↦ (abs_nonneg (f y)).trans (hf y)) x
  · push Not at hx
    rw [Set.indicator_of_mem ((lt_of_mul_lt_mul_left (hx.trans_le (hf x)) hC.le).le)]
    have hR : 0 < R := mul_pos hC ha
    rcases le_or_gt 0 (f x) with hfx | hfx
    · have hfxR : R < f x := by rwa [abs_of_nonneg hfx] at hx
      rw [min_eq_left hfxR.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith [abs_of_nonneg hfx ▸ hf x]
    · have hfxR : f x < -R := by rw [abs_of_neg hfx] at hx; linarith
      rw [min_eq_right (by linarith), max_eq_left hfxR.le, abs_of_neg (by linarith)]
      linarith [abs_of_neg hfx ▸ hf x]

private def bcfOfAbsBound {E : Type*} [TopologicalSpace E] (f : E → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * M) fun x y ↦ by
    rw [Real.dist_eq]
    change |f x - f y| ≤ 2 * M
    have h1 := abs_le.1 (hM x); have h2 := abs_le.1 (hM y)
    exact abs_le.2 ⟨by linarith, by linarith⟩

private def bcfTrunc {E : Type*} [TopologicalSpace E] (f : E → ℝ) (hf : Continuous f)
    {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  bcfOfAbsBound (fun x ↦ max (-R) (min R (f x))) (continuous_const.max (continuous_const.min hf))
    fun z ↦ abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma bcfTrunc_diff_integral_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ f : E → ℝ} (hψ : Continuous ψ) (hf : IsPsiBounded ψ f)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (hfC : ∀ x, |f x| ≤ C * ψ x) (ν : psiProbSet ψ) :
    |∫ x, f x ∂(ν.val : Measure E) -
        ∫ x, bcfTrunc f hf.continuous (mul_pos hC ha).le x ∂(ν.val : Measure E)| ≤
      C * ∫ x in {x | a ≤ ψ x}, ψ x ∂(ν.val : Measure E) := by
  have hs_m : MeasurableSet {x | a ≤ ψ x} := (isClosed_le continuous_const hψ).measurableSet
  have hf_int := hf.integrable (mem_psiProbSet_iff.1 ν.property)
  have hfR_int := (bcfTrunc f hf.continuous (mul_pos hC ha).le).integrable (ν.val : Measure E)
  rw [← integral_sub hf_int hfR_int]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x, |f x - bcfTrunc f hf.continuous (mul_pos hC ha).le x| ∂(ν.val : Measure E)
      ≤ ∫ x, Set.indicator {x | a ≤ ψ x} (fun x ↦ C * ψ x) x ∂(ν.val : Measure E) :=
        integral_mono (hf_int.sub hfR_int).abs
          (((mem_psiProbSet_iff.1 ν.property).const_mul C).indicator hs_m)
          (trunc_diff_le_indicator hC ha hfC)
    _ = C * ∫ x in {x | a ≤ ψ x}, ψ x ∂(ν.val : Measure E) := by
        rw [integral_indicator hs_m, integral_const_mul]

/-! ### Part 2: Relative $\psi$-Weak Compactness and Topology Coincidence -/

section CompactnessAndCoincidence

/-- The finite Borel measure `(μ : Measure E).withDensity (ENNReal.ofReal ∘ ψ)` associated
with any `μ : psiProbSet ψ`. -/
def weightedFiniteMeasure {E : Type*} [MeasurableSpace E] (ψ : E → ℝ) (μ : psiProbSet ψ) :
    FiniteMeasure E :=
  ⟨(μ.val : Measure E).withDensity (fun x ↦ ENNReal.ofReal (ψ x)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ x, ENNReal.ofReal (ψ x) ∂(μ.val : Measure E)
        ≤ ∫⁻ x, ‖ψ x‖ₑ ∂(μ.val : Measure E) :=
          lintegral_mono fun x ↦
            (Real.eNorm_eq_ofReal_abs (ψ x)).symm ▸ ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ < ⊤ := (mem_psiProbSet_iff.1 μ.property).hasFiniteIntegral⟩⟩

/-- Underlying measure identity for `MeasureTheory.weightedFiniteMeasure`. -/
@[simp]
lemma coe_weightedFiniteMeasure {E : Type*} [MeasurableSpace E] (ψ : E → ℝ) (μ : psiProbSet ψ) :
    (weightedFiniteMeasure ψ μ : Measure E) =
      (μ.val : Measure E).withDensity (fun x ↦ ENNReal.ofReal (ψ x)) := by
  rfl

private lemma weightedFiniteMeasure_ne_zero {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ1 : ∀ x, 1 ≤ ψ x) (μ : psiProbSet ψ) : weightedFiniteMeasure ψ μ ≠ 0 := by
  intro h0; have h1 : (weightedFiniteMeasure ψ μ : Measure E) Set.univ = 0 := by simp [h0]
  rw [coe_weightedFiniteMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have hge : (1 : ℝ≥0∞) ≤ ∫⁻ x, ENNReal.ofReal (ψ x) ∂(μ.val : Measure E) :=
    (by simp : (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂(μ.val : Measure E)).trans_le
      (lintegral_mono fun x ↦ ENNReal.one_le_ofReal.2 (hψ1 x))
  rw [h1] at hge; exact one_ne_zero (nonpos_iff_eq_zero.1 hge)

private lemma mass_weightedFiniteMeasure {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ0 : ∀ x, 0 ≤ ψ x) (μ : psiProbSet ψ) :
    ((weightedFiniteMeasure ψ μ).mass : ℝ) = ∫ x, ψ x ∂(μ.val : Measure E) := by
  rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass, coe_weightedFiniteMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_psi_eq_lintegral hψ0 (mem_psiProbSet_iff.1 μ.property),
    ENNReal.toReal_ofReal (integral_nonneg hψ0)]

private lemma lintegral_weightedFiniteMeasure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (ν : psiProbSet ψ) (g : E →ᵇ ℝ≥0) :
    ∫⁻ x, (g x : ℝ≥0∞) ∂(weightedFiniteMeasure ψ ν : Measure E) =
      ∫⁻ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ∂(ν.val : Measure E) := by
  rw [coe_weightedFiniteMeasure]
  refine (lintegral_withDensity_eq_lintegral_mul _
    (ENNReal.continuous_ofReal.measurable.comp hψ.measurable)
    (ENNReal.continuous_coe.measurable.comp g.continuous.measurable)).trans ?_
  congr 1; ext x; exact mul_comm (ENNReal.ofReal (ψ x)) (g x : ℝ≥0∞)

/-- The map `μ ↦ ψ · μ` is continuous from `(psiProbSet ψ, psiWeakTopology ψ)` into
`FiniteMeasure E`. -/
theorem continuous_weightedFiniteMeasure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    @Continuous (psiProbSet ψ) (FiniteMeasure E) (psiWeakTopology ψ) inferInstance
      (weightedFiniteMeasure ψ) := by
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  rw [continuous_iff_continuousAt]; intro μ
  rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_lintegral_tendsto]; intro g
  have h_eq : ∀ ν : psiProbSet ψ,
      ∫⁻ x, (g x : ℝ≥0∞) ∂(weightedFiniteMeasure ψ ν : Measure E) =
        ENNReal.ofReal (∫ x, (g x : ℝ) * ψ x ∂(ν.val : Measure E)) := fun ν ↦ by
    rw [lintegral_weightedFiniteMeasure hψ ν g]
    have hmul : ∀ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) = ENNReal.ofReal ((g x : ℝ) * ψ x) :=
      fun x ↦ by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg (g x)), ENNReal.ofReal_coe_nnreal]
    simp_rw [hmul]
    exact (ofReal_integral_psi_eq_lintegral (fun x ↦ mul_nonneg (g x).val_nonneg (hψ0 x))
      ((IsPsiBounded.mul_boundedContinuousFunction_nnreal hψ hψ0 g).integrable
        (mem_psiProbSet_iff.1 ν.property))).symm
  simp_rw [h_eq]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_nhds_psiWeakTopology_iff_forall_integral_tendsto.1 tendsto_id)
      (fun x ↦ (g x : ℝ) * ψ x) (IsPsiBounded.mul_boundedContinuousFunction_nnreal hψ hψ0 g))

private def bcnnTrunc {E : Type*} [TopologicalSpace E] (g : E →ᵇ ℝ≥0) (ψ : E → ℝ)
    (hψ : Continuous ψ) (R : ℝ≥0) : E →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ g x * min (Real.toNNReal (ψ x)) R,
      g.continuous.mul ((continuous_real_toNNReal.comp hψ).min continuous_const)⟩
    (dist g 0 * R) fun x y ↦ by
      have hbx : ∀ z, ((g z * min (Real.toNNReal (ψ z)) R : ℝ≥0) : ℝ) ≤ dist g 0 * R := fun z ↦ by
        have hgz : (g z : ℝ) ≤ dist g 0 := by
          simpa using NNReal.coe_le_coe.2
            (nnDist_coe_le_nnDist (f := g) (g := 0) z)
        have hmin : (min (Real.toNNReal (ψ z)) R : ℝ) ≤ R := by exact_mod_cast min_le_right _ _
        push_cast; exact mul_le_mul hgz hmin (by positivity) dist_nonneg
      rw [NNReal.dist_eq]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (hbx x) (by positivity) (hbx y)

private lemma bcnnTrunc_coe {E : Type*} [TopologicalSpace E] (g : E →ᵇ ℝ≥0) {ψ : E → ℝ}
    (hψ : Continuous ψ) (R : ℝ≥0) (x : E) :
    (bcnnTrunc g ψ hψ R x : ℝ≥0∞) = (g x : ℝ≥0∞) * min (ENNReal.ofReal (ψ x)) R := by
  change ((g x * min (Real.toNNReal (ψ x)) R : ℝ≥0) : ℝ≥0∞) = _
  rw [ENNReal.coe_mul, ENNReal.coe_min]; rfl

private lemma integral_psi_le_of_tight {E : Type*} [MeasurableSpace E]
    {ψ : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    (hψ_int : Integrable ψ μ) {K : Set E} (hKm : MeasurableSet K) {M ε : ℝ}
    (hM0 : 0 ≤ M) (hKM : ∀ x ∈ K, ψ x ≤ M) (hKc : ∫ x in Kᶜ, ψ x ∂μ ≤ ε) :
    ∫ x, ψ x ∂μ ≤ M + ε := by
  have h1 : ∫ x in K, ψ x ∂μ ≤ M :=
    calc ∫ x in K, ψ x ∂μ ≤ ∫ x in K, M ∂μ :=
          setIntegral_mono_on hψ_int.integrableOn integrableOn_const hKm hKM
      _ = M * μ.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
          (by simp [(measureReal_mono (subset_univ K) : μ.real K ≤ 1)]) hM0
      _ = M := mul_one _
  linarith [integral_add_compl hKm hψ_int]

private lemma compact_tfae_1_to_2 {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (hcomp : @IsCompact (psiProbSet ψ) (psiWeakTopology ψ)
      (@closure (psiProbSet ψ) (psiWeakTopology ψ) {μ : psiProbSet ψ | μ.val ∈ Θ₀})) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε := by
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  let Φ := weightedFiniteMeasure ψ
  let S : Set (psiProbSet ψ) := {μ : psiProbSet ψ | μ.val ∈ Θ₀}
  let K_fin : Set (FiniteMeasure E) := Φ '' (closure S)
  have hK_fin_comp : IsCompact K_fin := hcomp.image (continuous_weightedFiniteMeasure hψ hψ0)
  let NZ := {ρ : FiniteMeasure E // ρ ≠ 0}; let K_nz : Set NZ := Subtype.val ⁻¹' K_fin
  have hK_nz_comp : IsCompact K_nz := by
    have himg : (Subtype.val : NZ → FiniteMeasure E) '' K_nz = K_fin := by
      ext ρ
      simp only [K_nz, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h,
        fun ⟨ν, hν, hρ⟩ ↦ ⟨hρ ▸ weightedFiniteMeasure_ne_zero hψ1 ν, ⟨ν, hν, hρ⟩⟩⟩
    exact (Topology.IsInducing.subtypeVal (t := {ρ : FiniteMeasure E | ρ ≠ 0})).isCompact_iff.2
      (himg.symm ▸ hK_fin_comp)
  let H := FiniteMeasure.neZeroHomeomorphProbabilityMeasureProdIoi E
  have hHK_comp := hK_nz_comp.image H.continuous
  let P_comp := Prod.fst '' (H '' K_nz); have hP_comp := hHK_comp.image continuous_fst
  let normProb : Θ₀ → ProbabilityMeasure E := fun μ ↦
    (H ⟨Φ ⟨μ.val, hΘ₀ μ.property⟩, weightedFiniteMeasure_ne_zero hψ1 ⟨μ.val, hΘ₀ μ.property⟩⟩).1
  have hP_sub : Set.range normProb ⊆ P_comp := by
    rintro _ ⟨μ, rfl⟩
    exact ⟨H ⟨Φ ⟨μ.val, hΘ₀ μ.property⟩, _⟩, ⟨⟨Φ ⟨μ.val, hΘ₀ μ.property⟩, _⟩,
      ⟨⟨μ.val, hΘ₀ μ.property⟩, subset_closure μ.property, rfl⟩, rfl⟩, rfl⟩
  have htight := isTightMeasureSet_of_isCompact_closure
    (hP_comp.of_isClosed_subset isClosed_closure (closure_minimal hP_sub hP_comp.isClosed))
  obtain ⟨M0, hM0⟩ := ((hHK_comp.image continuous_snd).image
    (NNReal.continuous_coe.comp continuous_subtypeVal)).bddAbove
  let M : ℝ := max M0 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε hε
  obtain ⟨K, hK_comp, hK_le⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight
    (ENNReal.ofReal (ε / M)) (ENNReal.ofReal_pos.2 (div_pos hε hM_pos))
  refine ⟨K, hK_comp, fun μ hμ ↦ ?_⟩
  let ν : psiProbSet ψ := ⟨μ, hΘ₀ hμ⟩
  let nz : NZ := ⟨Φ ν, weightedFiniteMeasure_ne_zero hψ1 ν⟩
  have hmass_le : ((Φ ν).mass : ℝ) ≤ M :=
    (hM0 ⟨(H nz).2, ⟨H nz, ⟨nz, ⟨ν, subset_closure hμ, rfl⟩, rfl⟩, rfl⟩, by simp [H, nz]⟩).trans
      (le_max_left _ _)
  have hΦ_eq : (Φ ν : Measure E) Kᶜ =
      ENNReal.ofReal ((Φ ν).mass : ℝ) * (normProb ⟨μ, hμ⟩ : Measure E) Kᶜ := by
    have hnorm_meas : (normProb ⟨μ, hμ⟩ : Measure E) = (Φ ν).mass⁻¹ • (Φ ν : Measure E) :=
      FiniteMeasure.neZeroHomeomorphProbabilityMeasureProdIoi_apply_fst_toMeasure nz
    have hm_ne : (Φ ν).mass ≠ 0 := (Φ ν).mass_ne_zero_iff.2 nz.property
    rw [hnorm_meas, smul_apply, Measure.nnreal_smul_coe_apply, ENNReal.ofReal_coe_nnreal,
      ← mul_assoc, ENNReal.coe_inv hm_ne, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hm_ne)
        ENNReal.coe_ne_top, one_mul]
  have hlint_le : ∫⁻ x in Kᶜ, ENNReal.ofReal (ψ x) ∂(μ : Measure E) ≤ ENNReal.ofReal ε :=
    calc ∫⁻ x in Kᶜ, ENNReal.ofReal (ψ x) ∂(μ : Measure E) = (Φ ν : Measure E) Kᶜ := by
          rw [coe_weightedFiniteMeasure, withDensity_apply _ hK_comp.isClosed.measurableSet.compl]
      _ = ENNReal.ofReal ((Φ ν).mass : ℝ) * (normProb ⟨μ, hμ⟩ : Measure E) Kᶜ := hΦ_eq
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (ε / M) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hmass_le)
            (hK_le _ ⟨normProb ⟨μ, hμ⟩, ⟨⟨μ, hμ⟩, rfl⟩, rfl⟩)
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_mul hM_pos.le, mul_div_cancel₀ _ hM_pos.ne']
  exact ((integrableOn_and_setIntegral_le_iff_setLIntegral_le hψ.measurable
    hK_comp.isClosed.measurableSet.compl (fun x _ ↦ hψ0 x) hε.le).2 hlint_le).2

private lemma compact_tfae_2_to_1 {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε) :
    @IsCompact (psiProbSet ψ) (psiWeakTopology ψ)
      (@closure (psiProbSet ψ) (psiWeakTopology ψ) {μ : psiProbSet ψ | μ.val ∈ Θ₀}) := by
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  let S : Set (psiProbSet ψ) := {μ : psiProbSet ψ | μ.val ∈ Θ₀}
  by_cases hne : Θ₀.Nonempty
  · obtain ⟨K0, hK0_comp, hK0_le⟩ := htight 1 one_pos
    obtain ⟨M0, hM0⟩ := (hK0_comp.image hψ).bddAbove
    let C_mass : ℝ≥0 := ⟨max M0 0 + 1, by linarith [le_max_right M0 (0 : ℝ)]⟩
    have hmass_bound : ∀ μ (hμ : μ ∈ Θ₀), (weightedFiniteMeasure ψ ⟨μ, hΘ₀ hμ⟩).mass ≤ C_mass :=
      fun μ hμ ↦ by
        rw [← NNReal.coe_le_coe, mass_weightedFiniteMeasure hψ0]
        exact integral_psi_le_of_tight (mem_psiProbSet_iff.1 (hΘ₀ hμ))
          hK0_comp.isClosed.measurableSet (le_max_right _ _)
          (fun x hx ↦ (hM0 ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (hK0_le μ hμ)
    let u : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
    have hu : Tendsto u atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hK_exists : ∀ n : ℕ, ∃ K : Set E, IsCompact K ∧
        ∀ μ (hμ : μ ∈ Θ₀), (weightedFiniteMeasure ψ ⟨μ, hΘ₀ hμ⟩) Kᶜ ≤ u n := fun n ↦ by
      have hun_pos : (0 : ℝ) < (u n : ℝ) := by dsimp [u]; positivity
      obtain ⟨K, hK_comp, hK_le⟩ := htight (u n : ℝ) hun_pos
      refine ⟨K, hK_comp, fun μ hμ ↦ ?_⟩
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        coe_weightedFiniteMeasure, withDensity_apply _ hK_comp.isClosed.measurableSet.compl,
        ← ENNReal.ofReal_coe_nnreal]
      exact ((integrableOn_and_setIntegral_le_iff_setLIntegral_le hψ.measurable
        hK_comp.isClosed.measurableSet.compl (fun x _ ↦ hψ0 x) hun_pos.le).1
        ⟨(mem_psiProbSet_iff.1 (hΘ₀ hμ)).integrableOn, hK_le μ hμ⟩)
    choose K hK_comp hK_bound using hK_exists
    let F_fin : Set (FiniteMeasure E) :=
      {ρ : FiniteMeasure E | ρ.mass ≤ C_mass ∧ ∀ n, ρ (K n)ᶜ ≤ u n}
    have hF_fin_comp :=
      isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C_mass hu hK_comp
        (Or.inl inferInstance)
    let Φ := weightedFiniteMeasure ψ; let K_ψ : Set (psiProbSet ψ) := Φ ⁻¹' F_fin
    suffices hK_ψ_comp : IsCompact K_ψ from
      hK_ψ_comp.of_isClosed_subset isClosed_closure
        (closure_minimal (fun ν hν ↦ ⟨hmass_bound ν.val hν, fun n ↦ hK_bound n ν.val hν⟩)
          (hF_fin_comp.isClosed.preimage (continuous_weightedFiniteMeasure hψ hψ0)))
    rw [isCompact_iff_ultrafilter_le_nhds']; intro U hU
    obtain ⟨ρ₀, hρ₀_mem, hρ₀_lim⟩ :=
      hF_fin_comp.ultrafilter_le_nhds' (U.map Φ) (Ultrafilter.mem_map.2 hU)
    have hP_comp := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hK_comp
      (Or.inl inferInstance)
    have hU_prob : {P : ProbabilityMeasure E | ∀ n, P (K n)ᶜ ≤ u n} ∈ U.map Subtype.val := by
      rw [Ultrafilter.mem_map]; filter_upwards [hU] with ν hν n
      rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      refine le_trans ?_ (ENNReal.coe_le_coe.2 (hν.2 n))
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, coe_weightedFiniteMeasure,
        withDensity_apply _ (hK_comp n).isClosed.measurableSet.compl, ← setLIntegral_one]
      exact setLIntegral_mono' (hK_comp n).isClosed.measurableSet.compl fun x _ ↦
        ENNReal.one_le_ofReal.2 (hψ1 x)
    obtain ⟨μ₀, -, hμ₀_lim⟩ := hP_comp.ultrafilter_le_nhds' (U.map Subtype.val) hU_prob
    have h_ident : ∀ g : E →ᵇ ℝ≥0, ∫⁻ x, (g x : ℝ≥0∞) ∂(ρ₀ : Measure E) =
        ∫⁻ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ∂(μ₀ : Measure E) := fun g ↦ by
      have h_le_1 : ∀ R : ℕ,
          ∫⁻ x, (g x : ℝ≥0∞) * min (ENNReal.ofReal (ψ x)) (R : ℝ≥0∞) ∂(μ₀ : Measure E) ≤
            ∫⁻ x, (g x : ℝ≥0∞) ∂(ρ₀ : Measure E) := fun R ↦ by
        have hlim_L := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hμ₀_lim)
          (bcnnTrunc g ψ hψ (R : ℝ≥0))
        simp_rw [bcnnTrunc_coe, ENNReal.coe_natCast] at hlim_L
        refine le_of_tendsto_of_tendsto' hlim_L
          ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hρ₀_lim) g) fun ν ↦ ?_
        rw [lintegral_weightedFiniteMeasure hψ ν g]
        exact lintegral_mono fun x ↦ mul_le_mul_right (min_le_left _ _) _
      have h_mono_lim : Tendsto (fun R : ℕ ↦
          ∫⁻ x, (g x : ℝ≥0∞) * min (ENNReal.ofReal (ψ x)) (R : ℝ≥0∞) ∂(μ₀ : Measure E))
          atTop (𝓝 (∫⁻ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ∂(μ₀ : Measure E))) :=
        lintegral_tendsto_of_tendsto_of_monotone (fun _ ↦
          ((ENNReal.continuous_coe.measurable.comp g.continuous.measurable).mul
            ((ENNReal.continuous_ofReal.measurable.comp hψ.measurable).min
              measurable_const)).aemeasurable)
          (Eventually.of_forall fun _ _ _ hmn ↦
            mul_le_mul_right (min_le_min_left _ (Nat.cast_le.2 hmn)) _)
          (Eventually.of_forall fun _ ↦ ENNReal.Tendsto.const_mul
            (Tendsto.min tendsto_const_nhds ENNReal.tendsto_nat_nhds_top)
            (Or.inr ENNReal.coe_ne_top))
      have h_second_n : ∀ n : ℕ, ∫⁻ x, (g x : ℝ≥0∞) ∂(ρ₀ : Measure E) ≤
          ∫⁻ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ∂(μ₀ : Measure E) +
            (nnDist g 0 : ℝ≥0∞) * (u n : ℝ≥0∞) := fun n ↦ by
        obtain ⟨Rn_real, hRn⟩ := ((hK_comp n).image hψ).bddAbove
        obtain ⟨Rn, hRn_nat⟩ := exists_nat_ge (max Rn_real 0)
        let gR := bcnnTrunc g ψ hψ (Rn : ℝ≥0)
        have hev_le : ∀ᶠ ν in U, ∫⁻ x, (g x : ℝ≥0∞) ∂(Φ ν : Measure E) ≤
            ∫⁻ x, (gR x : ℝ≥0∞) ∂(ν.val : Measure E) + (nnDist g 0 : ℝ≥0∞) * (u n : ℝ≥0∞) := by
          filter_upwards [hU] with ν hν; rw [lintegral_weightedFiniteMeasure hψ ν g]
          have hpt : ∀ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ≤
              (gR x : ℝ≥0∞) +
                (K n)ᶜ.indicator (fun y ↦ (nnDist g 0 : ℝ≥0∞) * ENNReal.ofReal (ψ y)) x :=
            fun x ↦ by
              have hg_le : (g x : ℝ≥0∞) ≤ (nnDist g 0 : ℝ≥0∞) := ENNReal.coe_le_coe.2 (by
                simpa using nnDist_coe_le_nnDist (f := g) (g := 0) x)
              by_cases hx : x ∈ K n
              · rw [Set.indicator_of_notMem (notMem_compl_iff.2 hx), add_zero,
                  bcnnTrunc_coe g hψ (Rn : ℝ≥0) x, ENNReal.coe_natCast, min_eq_left]
                simpa using ENNReal.ofReal_le_ofReal
                  ((hRn ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans hRn_nat))
              · rw [Set.indicator_of_mem (mem_compl hx)]
                exact le_add_left (mul_le_mul_left hg_le _)
          calc ∫⁻ x, ((g x : ℝ≥0∞) * ENNReal.ofReal (ψ x)) ∂(ν.val : Measure E)
              ≤ ∫⁻ x, ((gR x : ℝ≥0∞) + (K n)ᶜ.indicator
                  (fun y ↦ (nnDist g 0 : ℝ≥0∞) * ENNReal.ofReal (ψ y)) x) ∂(ν.val : Measure E) :=
                lintegral_mono hpt
            _ = ∫⁻ x, (gR x : ℝ≥0∞) ∂(ν.val : Measure E) +
                  (nnDist g 0 : ℝ≥0∞) *
                    ∫⁻ x in (K n)ᶜ, ENNReal.ofReal (ψ x) ∂(ν.val : Measure E) := by
                rw [lintegral_add_left (f := fun x ↦ (gR x : ℝ≥0∞))
                    (ENNReal.continuous_coe.measurable.comp gR.continuous.measurable),
                  lintegral_indicator (hK_comp n).isClosed.measurableSet.compl,
                  lintegral_const_mul (nnDist g 0 : ℝ≥0∞) (f := fun x ↦ ENNReal.ofReal (ψ x))
                    (ENNReal.continuous_ofReal.measurable.comp hψ.measurable)]
            _ ≤ ∫⁻ x, (gR x : ℝ≥0∞) ∂(ν.val : Measure E) + (nnDist g 0 : ℝ≥0∞) * (u n : ℝ≥0∞) := by
                gcongr; rw [← withDensity_apply _ (hK_comp n).isClosed.measurableSet.compl,
                  ← coe_weightedFiniteMeasure, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
                exact ENNReal.coe_le_coe.2 (hν.2 n)
        have hstep := le_of_tendsto_of_tendsto
          ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hρ₀_lim) g)
          (((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hμ₀_lim) gR).add_const _)
          hev_le
        refine hstep.trans ?_; gcongr with x
        rw [bcnnTrunc_coe]; exact mul_le_mul_right (min_le_left _ _) _
      have h_tail_lim : Tendsto (fun n ↦
          ∫⁻ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ∂(μ₀ : Measure E) +
            (nnDist g 0 : ℝ≥0∞) * (u n : ℝ≥0∞))
          atTop (𝓝 (∫⁻ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ∂(μ₀ : Measure E))) := by
        simpa only [← eDist_nnDist, ENNReal.coe_zero, mul_zero, add_zero] using
          (tendsto_const_nhds
            (x := ∫⁻ x, (g x : ℝ≥0∞) * ENNReal.ofReal (ψ x) ∂(μ₀ : Measure E))).add
            (ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 hu) (Or.inr (edist_ne_top g 0)))
      exact le_antisymm (ge_of_tendsto h_tail_lim (Eventually.of_forall h_second_n))
        (le_of_tendsto h_mono_lim (Eventually.of_forall h_le_1))
    have hμ₀_psi : μ₀ ∈ psiProbSet ψ := by
      rw [mem_psiProbSet_iff]
      have h1 := h_ident 1
      simp only [FunLike.coe_one, Pi.one_apply, ENNReal.coe_one, one_mul, lintegral_one] at h1
      exact ⟨hψ.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall hψ0)).2 (h1 ▸ measure_lt_top (ρ₀ : Measure E) Set.univ)⟩
    let ν₀ : psiProbSet ψ := ⟨μ₀, hμ₀_psi⟩
    have hρ₀_eq : ρ₀ = Φ ν₀ := FiniteMeasure.ext_of_forall_lintegral_eq fun g ↦
      (h_ident g).trans (lintegral_weightedFiniteMeasure hψ ν₀ g).symm
    have hρ₀_lim' : Tendsto Φ U (𝓝 (Φ ν₀)) := by rwa [← hρ₀_eq]
    refine ⟨ν₀, by change Φ ν₀ ∈ F_fin; rw [← hρ₀_eq]; exact hρ₀_mem,
      (tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi hψ hψ1).2 ⟨hμ₀_lim, ?_⟩⟩
    simpa only [Φ, Function.comp_def, mass_weightedFiniteMeasure hψ0] using
      (NNReal.continuous_coe.tendsto _).comp hρ₀_lim'.mass
  · have hS_empty : S = ∅ := Set.eq_empty_of_forall_notMem fun ν hν ↦ hne ⟨ν.val, hν⟩
    change IsCompact (closure S); rw [hS_empty, closure_empty]; exact isCompact_empty

private lemma compact_tfae_2_to_3 {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε) :
    ∃ φ : E → ℝ≥0∞, Measurable φ ∧ (∀ x, 1 ≤ φ x) ∧
      (∀ n : ℕ, IsCompact (closure {x | φ x / ENNReal.ofReal (ψ x) ≤ n})) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ μ ∈ Θ₀, ∫⁻ x, φ x ∂(μ : Measure E) ≤ C := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  choose K hK_comp hK_le using fun k : ℕ ↦ htight ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  obtain ⟨M0, hM0⟩ := ((hK_comp 0).image hψ).bddAbove; let M : ℝ := max M0 0
  let g : E → ℝ≥0∞ := fun x ↦ 1 + ∑' k : ℕ, (K k)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
  let φ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ψ x) * g x
  have hg_meas : Measurable g := (Measurable.tsum fun k ↦
    measurable_const.indicator (hK_comp k).isClosed.measurableSet.compl).const_add 1
  refine ⟨φ, (ENNReal.continuous_ofReal.measurable.comp hψ.measurable).mul hg_meas,
    fun x ↦ by
      simpa [φ] using mul_le_mul' (ENNReal.one_le_ofReal.2 (hψ1 x)) (le_self_add : 1 ≤ g x),
    fun n ↦ ?_, ENNReal.ofReal (M + 1 / 2) + 1,
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩, fun μ hμ ↦ ?_⟩
  · have hdiv : ∀ x, φ x / ENNReal.ofReal (ψ x) = g x := fun x ↦ by
      have hpos : ENNReal.ofReal (ψ x) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le (hψ1 x))).ne'
      dsimp [φ]; rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    simp_rw [hdiv]
    let Kn : Set E := ⋃ k ∈ Finset.range n, K k
    have hKn_comp := (Finset.finite_toSet (Finset.range n)).isCompact_biUnion fun k _ ↦ hK_comp k
    have hsub : {x | g x ≤ n} ⊆ Kn := fun x hx ↦ by
      by_contra hxn
      have hsum_ge : (n : ℝ≥0∞) ≤ ∑' k : ℕ, (K k)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
        calc (n : ℝ≥0∞) = ∑ _ ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
          _ = ∑ k ∈ Finset.range n, (K k)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
              Finset.sum_congr rfl fun k hk ↦
                (Set.indicator_of_mem (s := (K k)ᶜ) (fun hxk ↦ hxn (mem_biUnion hk hxk))
                  (fun _ ↦ (1 : ℝ≥0∞))).symm
          _ ≤ ∑' k : ℕ, (K k)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := sum_le_tsum (Finset.range n)
      have hgt : (n : ℝ≥0∞) < g x := (ENNReal.lt_add_right (ENNReal.natCast_ne_top n)
        one_ne_zero).trans_le (by rw [add_comm]; exact add_le_add_right hsum_ge 1)
      exact (lt_of_lt_of_le hgt hx).false
    exact hKn_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub hKn_comp.isClosed)
  · have hμ_int : Integrable ψ (μ : Measure E) := mem_psiProbSet_iff.1 (hΘ₀ hμ)
    have hμ_tail_enn : ∀ k : ℕ,
        ∫⁻ x in (K k)ᶜ, ENNReal.ofReal (ψ x) ∂(μ : Measure E) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦
      ((integrableOn_and_setIntegral_le_iff_setLIntegral_le hψ.measurable
        (hK_comp k).isClosed.measurableSet.compl (fun x _ ↦ hψ0 x) (by positivity)).1
        ⟨hμ_int.integrableOn, hK_le k μ hμ⟩).trans_eq (by
        rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat])
    have hμ_total : ∫⁻ x, ENNReal.ofReal (ψ x) ∂(μ : Measure E) ≤ ENNReal.ofReal (M + 1 / 2) := by
      rw [← ofReal_integral_psi_eq_lintegral hψ0 hμ_int]
      exact ENNReal.ofReal_le_ofReal (integral_psi_le_of_tight hμ_int
        (hK_comp 0).isClosed.measurableSet (le_max_right _ _)
        (fun x hx ↦ (hM0 ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (by simpa using hK_le 0 μ hμ))
    have hφ_eq : φ = fun x ↦ ENNReal.ofReal (ψ x) +
        ∑' k : ℕ, (K k)ᶜ.indicator (fun y ↦ ENNReal.ofReal (ψ y)) x := by
      ext x; simp only [φ, g, mul_add, mul_one]; rw [← ENNReal.tsum_mul_left]
      congr 1; refine tsum_congr fun k ↦ ?_; by_cases hx : x ∈ (K k)ᶜ <;> simp [hx]
    have h_tsum := lintegral_tsum (μ := (μ : Measure E))
      (f := fun k x ↦ (K k)ᶜ.indicator (fun y ↦ ENNReal.ofReal (ψ y)) x)
      fun k ↦ ((ENNReal.continuous_ofReal.measurable.comp hψ.measurable).indicator
        (hK_comp k).isClosed.measurableSet.compl).aemeasurable
    rw [hφ_eq, lintegral_add_left (f := fun x ↦ ENNReal.ofReal (ψ x))
      (ENNReal.continuous_ofReal.measurable.comp hψ.measurable), h_tsum]
    refine add_le_add hμ_total ?_
    calc ∑' k : ℕ, ∫⁻ x, (K k)ᶜ.indicator (fun y ↦ ENNReal.ofReal (ψ y)) x ∂(μ : Measure E)
        = ∑' k : ℕ, ∫⁻ x in (K k)ᶜ, ENNReal.ofReal (ψ x) ∂(μ : Measure E) := by
          congr 1; funext k; exact lintegral_indicator (hK_comp k).isClosed.measurableSet.compl _
      _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := tsum_le_tsum hμ_tail_enn
      _ = 1 := by rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma compact_tfae_3_to_2 {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)}
    (hφ : ∃ φ : E → ℝ≥0∞, Measurable φ ∧ (∀ x, 1 ≤ φ x) ∧
      (∀ n : ℕ, IsCompact (closure {x | φ x / ENNReal.ofReal (ψ x) ≤ n})) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ μ ∈ Θ₀, ∫⁻ x, φ x ∂(μ : Measure E) ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε := by
  obtain ⟨φ, _, _, hK_comp, C, hC_lt, hC_le⟩ := hφ
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  intro ε hε; obtain ⟨n, hn⟩ := exists_nat_gt (C.toReal / ε)
  have hn_pos : 0 < n := by
    by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0, Nat.cast_zero] at hn
    exact absurd hn (not_lt.2 (div_nonneg ENNReal.toReal_nonneg hε.le))
  have hC_bound : C ≤ (n : ℝ≥0∞) * ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hC_lt.ne, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hε).1 hn).le
  let K : Set E := closure {x | φ x / ENNReal.ofReal (ψ x) ≤ n}
  refine ⟨K, hK_comp n, fun μ hμ ↦ ?_⟩
  have hpt : ∀ x ∈ Kᶜ, ENNReal.ofReal (ψ x) ≤ (n : ℝ≥0∞)⁻¹ * φ x := fun x hx ↦ by
    have hgt : (n : ℝ≥0∞) < φ x / ENNReal.ofReal (ψ x) := not_le.1 fun h ↦ hx (subset_closure h)
    have hmul : (n : ℝ≥0∞) * ENNReal.ofReal (ψ x) ≤ φ x :=
      ((ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le (hψ1 x))).ne')
        (Or.inl ENNReal.ofReal_ne_top)).1 hgt).le
    calc ENNReal.ofReal (ψ x) = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal (ψ x)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn_pos.ne')
            (ENNReal.natCast_ne_top n), one_mul]
      _ ≤ (n : ℝ≥0∞)⁻¹ * φ x := mul_le_mul_right hmul _
  have hlint : ∫⁻ x in Kᶜ, ENNReal.ofReal (ψ x) ∂(μ : Measure E) ≤ ENNReal.ofReal ε :=
    calc ∫⁻ x in Kᶜ, ENNReal.ofReal (ψ x) ∂(μ : Measure E)
        ≤ ∫⁻ x in Kᶜ, (n : ℝ≥0∞)⁻¹ * φ x ∂(μ : Measure E) :=
          setLIntegral_mono' (hK_comp n).isClosed.measurableSet.compl hpt
      _ = (n : ℝ≥0∞)⁻¹ * ∫⁻ x in Kᶜ, φ x ∂(μ : Measure E) :=
          lintegral_const_mul' _ _ (by simp [ENNReal.inv_eq_top, hn_pos.ne'])
      _ ≤ (n : ℝ≥0∞)⁻¹ * C :=
          mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (hC_le μ hμ)) _
      _ ≤ (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal ε) := mul_le_mul_right hC_bound _
      _ = ENNReal.ofReal ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel
          (Nat.cast_ne_zero.2 hn_pos.ne') (ENNReal.natCast_ne_top n), one_mul]
  exact ((integrableOn_and_setIntegral_le_iff_setLIntegral_le hψ.measurable
    (hK_comp n).isClosed.measurableSet.compl (fun x _ ↦ hψ0 x) hε.le).2 hlint).2

/-- Characterization of relative `ψ`-weak compactness on Polish spaces via `ψ`-tightness and
inf-compact super-weights. -/
theorem tfae_psiWeak_compact {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ) :
    List.TFAE [
      @IsCompact (psiProbSet ψ) (psiWeakTopology ψ)
        (@closure (psiProbSet ψ) (psiWeakTopology ψ) {μ : psiProbSet ψ | μ.val ∈ Θ₀}),
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε,
      ∃ φ : E → ℝ≥0∞, Measurable φ ∧ (∀ x, 1 ≤ φ x) ∧
        (∀ n : ℕ, IsCompact (closure {x | φ x / ENNReal.ofReal (ψ x) ≤ n})) ∧
        ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ μ ∈ Θ₀, ∫⁻ x, φ x ∂(μ : Measure E) ≤ C
    ] := by
  tfae_have 1 → 2 := compact_tfae_1_to_2 hψ hψ1 hΘ₀
  tfae_have 2 → 1 := compact_tfae_2_to_1 hψ hψ1 hΘ₀
  tfae_have 2 → 3 := compact_tfae_2_to_3 hψ hψ1 hΘ₀
  tfae_have 3 → 2 := compact_tfae_3_to_2 hψ hψ1
  tfae_finish

/-- Uniform `ψ`-tightness implies uniform `ψ`-integrability. -/
theorem isUniformlyPsiIntegrating_of_tight_psi {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε) :
    IsUniformlyPsiIntegrating ψ Θ₀ := by
  rw [isUniformlyPsiIntegrating_iff]
  intro ε hε; obtain ⟨K, hK_comp, hK_le⟩ := htight ε hε
  obtain ⟨M, hM⟩ := (hK_comp.image hψ).bddAbove; let a : ℝ := max (M + 1) 1
  have hsub : {x : E | a ≤ ψ x} ⊆ Kᶜ := fun x (hx : a ≤ ψ x) hxK ↦ by
    have h1 : ψ x ≤ M := hM ⟨x, hxK, rfl⟩; linarith [le_max_left (M + 1) (1 : ℝ)]
  refine ⟨a, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun μ hμ ↦
    ⟨(mem_psiProbSet_iff.1 (hΘ₀ hμ)).integrableOn, ?_⟩⟩
  exact (setIntegral_mono_set (mem_psiProbSet_iff.1 (hΘ₀ hμ)).integrableOn
    (Eventually.of_forall hψ0) (Eventually.of_forall hsub)).trans (hK_le μ hμ)

/-- When sublevel sets `{ψ ≤ n}` are relatively compact, relative `ψ`-weak compactness is also
equivalent to uniform `ψ`-integrability. -/
theorem isUniformlyPsiIntegrating_tfae {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    (hcomp_sub : ∀ n : ℕ, IsCompact (closure {x | ψ x ≤ n}))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ) :
    List.TFAE [
      @IsCompact (psiProbSet ψ) (psiWeakTopology ψ)
        (@closure (psiProbSet ψ) (psiWeakTopology ψ) {μ : psiProbSet ψ | μ.val ∈ Θ₀}),
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε,
      ∃ φ : E → ℝ≥0∞, Measurable φ ∧ (∀ x, 1 ≤ φ x) ∧
        (∀ n : ℕ, IsCompact (closure {x | φ x / ENNReal.ofReal (ψ x) ≤ n})) ∧
        ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ μ ∈ Θ₀, ∫⁻ x, φ x ∂(μ : Measure E) ≤ C,
      IsUniformlyPsiIntegrating ψ Θ₀
    ] := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  tfae_have 1 → 2 := compact_tfae_1_to_2 hψ hψ1 hΘ₀
  tfae_have 2 → 1 := compact_tfae_2_to_1 hψ hψ1 hΘ₀
  tfae_have 2 → 3 := compact_tfae_2_to_3 hψ hψ1 hΘ₀
  tfae_have 3 → 2 := compact_tfae_3_to_2 hψ hψ1
  tfae_have 2 → 4 := isUniformlyPsiIntegrating_of_tight_psi hψ hψ0 hΘ₀
  tfae_have 4 → 2 := fun h ε hε ↦ by
    obtain ⟨a, _, ha_le⟩ := isUniformlyPsiIntegrating_iff.1 h ε hε
    obtain ⟨n, hn⟩ := exists_nat_ge a
    have hK_comp : IsCompact {x : E | ψ x ≤ (n : ℝ)} := by
      simpa only [(isClosed_le hψ continuous_const).closure_eq] using hcomp_sub n
    exact ⟨{x : E | ψ x ≤ (n : ℝ)}, hK_comp, fun μ hμ ↦
      (setIntegral_mono_set (mem_psiProbSet_iff.1 (hΘ₀ hμ)).integrableOn (Eventually.of_forall hψ0)
        (Eventually.of_forall fun _ hx ↦ hn.trans (not_le.1 hx).le)).trans (ha_le μ hμ).2⟩
  tfae_finish

/-- On a locally uniformly `ψ`-integrating subset `Θ₀ ⊆ psiProbSet ψ`, the relative weak
topology coincides with the relative `ψ`-weak topology. -/
theorem topology_eq_psiWeakOnSetTopology_of_isLocallyUniformlyPsiIntegrating {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (hloc : IsLocallyUniformlyPsiIntegrating ψ Θ₀) :
    (instTopologicalSpaceSubtype : TopologicalSpace Θ₀) = psiWeakOnSetTopology ψ Θ₀ := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  refine le_antisymm ?_ (psiWeakOnSetTopology_le_subtype hψ1 Θ₀)
  let _ : TopologicalSpace Θ₀ := instTopologicalSpaceSubtype
  rw [← continuous_id_iff_le]
  rw [continuous_psiWeakOnSetTopology_iff]; intro f hf
  rw [continuous_iff_continuousAt]; intro μ₁
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨C0, _, hfC⟩ := hf.exists_nonneg_bound hψ0; set C := max C0 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfC' : ∀ x, |f x| ≤ C * ψ x := fun x ↦
    (hfC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hψ0 x))
  obtain ⟨U, hU, a, ha, hbound⟩ :=
    isLocallyUniformlyPsiIntegrating_iff.1 hloc μ₁.val μ₁.property (ε / (4 * C)) (by positivity)
  let fR : E →ᵇ ℝ := bcfTrunc f hf.continuous (mul_pos hC ha).le
  have hfR_cont : Continuous (fun μ : Θ₀ ↦ ∫ x, fR x ∂(μ.val : Measure E)) :=
    (ProbabilityMeasure.continuous_integral fR).comp continuous_subtypeVal
  have hU_mem : Subtype.val ⁻¹' U ∈ 𝓝 μ₁ := by rwa [nhdsWithin_eq_map_subtypeVal μ₁.property] at hU
  have hV_mem :
      {μ₂ : Θ₀ | |∫ x, fR x ∂(μ₂.val : Measure E) - ∫ x, fR x ∂(μ₁.val : Measure E)| < ε / 2}
        ∈ 𝓝 μ₁ :=
    (Metric.tendsto_nhds.1 (hfR_cont.tendsto μ₁) (ε / 2) (half_pos hε)).mono fun μ₂ h ↦ by
      simpa [Real.dist_eq] using h
  filter_upwards [hU_mem, hV_mem] with μ₂ hμ₂U hμ₂V
  have h_err : ∀ μ : Θ₀, μ.val ∈ U →
      |∫ x, f x ∂(μ.val : Measure E) - ∫ x, fR x ∂(μ.val : Measure E)| ≤ ε / 4 := fun μ hμU ↦
    calc |∫ x, f x ∂(μ.val : Measure E) - ∫ x, fR x ∂(μ.val : Measure E)|
        ≤ C * ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ.val : Measure E) :=
          bcfTrunc_diff_integral_le hψ hf hC ha hfC' ⟨μ.val, hΘ₀ μ.property⟩
      _ ≤ C * (ε / (4 * C)) := mul_le_mul_of_nonneg_left (hbound μ.val hμU).2 hC.le
      _ = ε / 4 := by field
  have h1 := h_err μ₁ (mem_of_mem_nhdsWithin μ₁.property hU); have h2 := h_err μ₂ hμ₂U
  rw [Real.dist_eq]; dsimp only [id_eq]
  have htri1 := abs_sub_le (∫ x, f x ∂(μ₂.val : Measure E))
    (∫ x, fR x ∂(μ₂.val : Measure E)) (∫ x, f x ∂(μ₁.val : Measure E))
  have htri2 := abs_sub_le (∫ x, fR x ∂(μ₂.val : Measure E))
    (∫ x, fR x ∂(μ₁.val : Measure E)) (∫ x, f x ∂(μ₁.val : Measure E))
  rw [abs_sub_comm (∫ x, f x ∂(μ₁.val : Measure E)) (∫ x, fR x ∂(μ₁.val : Measure E))] at h1
  linarith

/-- On a first-countable `ProbabilityMeasure E`, a subset `Θ₀ ⊆ psiProbSet ψ` is locally
uniformly `ψ`-integrating iff the relative weak and relative `ψ`-weak topologies coincide. -/
theorem isLocallyUniformlyPsiIntegrating_iff_topology_eq {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [FirstCountableTopology (ProbabilityMeasure E)]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ) :
    IsLocallyUniformlyPsiIntegrating ψ Θ₀ ↔
      (instTopologicalSpaceSubtype : TopologicalSpace Θ₀) = psiWeakOnSetTopology ψ Θ₀ := by
  refine ⟨topology_eq_psiWeakOnSetTopology_of_isLocallyUniformlyPsiIntegrating hψ hψ1 hΘ₀, ?_⟩
  intro heq; by_contra hnot
  rw [isLocallyUniformlyPsiIntegrating_iff] at hnot
  push Not at hnot
  obtain ⟨μ₁, hμ₁, ε, hε, hfail⟩ := hnot
  let _ : TopologicalSpace Θ₀ := instTopologicalSpaceSubtype
  obtain ⟨V, hV_basis, hV_anti⟩ := Filter.exists_antitone_basis (𝓝 (⟨μ₁, hμ₁⟩ : Θ₀))
  have hseq_exists : ∀ n : ℕ, ∃ μ₂ : Θ₀, μ₂ ∈ V n ∧
      ε < ∫ x in {x | (n + 1 : ℝ) ≤ ψ x}, ψ x ∂(μ₂.val : Measure E) := fun n ↦ by
    have hU : Subtype.val '' V n ∈ nhdsWithin μ₁ Θ₀ := by
      rw [nhdsWithin_eq_map_subtypeVal hμ₁]
      exact Filter.image_mem_map (hV_basis.mem_of_mem trivial)
    obtain ⟨μ₂, ⟨ν, hνV, rfl⟩, hbad⟩ := hfail (Subtype.val '' V n) hU (n + 1 : ℝ) (by positivity)
    exact ⟨ν, hνV, hbad (mem_psiProbSet_iff.1 (hΘ₀ ν.property)).integrableOn⟩
  choose μs hμs_mem hμs_gt using hseq_exists
  let νs : ℕ → psiProbSet ψ := fun n ↦ ⟨(μs n).val, hΘ₀ (μs n).property⟩
  let ν₁ : psiProbSet ψ := ⟨μ₁, hΘ₀ hμ₁⟩
  have hνs_psi : Tendsto νs atTop (@nhds (psiProbSet ψ) (psiWeakTopology ψ) ν₁) := by
    have h1 : Tendsto μs atTop (@nhds Θ₀ (psiWeakOnSetTopology ψ Θ₀) ⟨μ₁, hμ₁⟩) := by
      rw [← heq]; exact hV_basis.tendsto_right_iff.2 fun n _ ↦
        eventually_atTop.2 ⟨n, fun m hm ↦ hV_anti hm (hμs_mem m)⟩
    let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
    rw [psiWeakOnSetTopology_eq_induced hΘ₀, nhds_induced, tendsto_comap_iff] at h1; exact h1
  obtain ⟨a₀, _, ha₀⟩ := isUniformlyPsiIntegrating_iff.1
    (isUniformlyPsiIntegrating_insert_range_of_tendsto_psiWeak hψ hψ1 hνs_psi) ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge a₀
  have hle : ∫ x in {x | (n + 1 : ℝ) ≤ ψ x}, ψ x ∂((μs n).val : Measure E) ≤ ε :=
    (setIntegral_mono_set (mem_psiProbSet_iff.1 (hΘ₀ (μs n).property)).integrableOn
      (Eventually.of_forall fun x ↦ zero_le_one.trans (hψ1 x))
      (Eventually.of_forall fun _ (hx : (n : ℝ) + 1 ≤ ψ _) ↦ hn.trans (by linarith))).trans
      (ha₀ (μs n).val (Or.inr ⟨n, rfl⟩)).2
  linarith [hμs_gt n]

/-- Continuity on a locally uniformly `ψ`-integrating set agrees between the relative weak
topology and the relative `ψ`-weak topology. -/
theorem continuous_iff_continuous_psiWeakOnSet {E Y : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace Y]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (hloc : IsLocallyUniformlyPsiIntegrating ψ Θ₀) (T : Θ₀ → Y) :
    Continuous T ↔ @Continuous Θ₀ Y (psiWeakOnSetTopology ψ Θ₀) inferInstance T := by
  rw [topology_eq_psiWeakOnSetTopology_of_isLocallyUniformlyPsiIntegrating hψ hψ1 hΘ₀ hloc]

/-- Any `ψ`-weakly continuous map restricts to a weakly continuous map on every locally
uniformly `ψ`-integrating subset. -/
theorem continuous_subtype_of_continuous_psiWeakTopology {E Y : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace Y]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (hloc : IsLocallyUniformlyPsiIntegrating ψ Θ₀)
    {T : psiProbSet ψ → Y} (hT : @Continuous (psiProbSet ψ) Y (psiWeakTopology ψ) inferInstance T) :
    Continuous (fun μ : Θ₀ ↦ T (Set.inclusion hΘ₀ μ)) := by
  rw [continuous_iff_continuous_psiWeakOnSet hψ hψ1 hΘ₀ hloc, psiWeakOnSetTopology_eq_induced hΘ₀]
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  let _ : TopologicalSpace Θ₀ := TopologicalSpace.induced (Set.inclusion hΘ₀) (psiWeakTopology ψ)
  exact hT.comp continuous_induced_dom

/-- Filter convergence in the relative weak topology coincides with `ψ`-weak convergence on
locally uniformly `ψ`-integrating subsets. -/
theorem tendsto_nhds_subtype_iff_tendsto_nhds_psiWeakTopology {E γ : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (hloc : IsLocallyUniformlyPsiIntegrating ψ Θ₀)
    {L : Filter γ} {μs : γ → Θ₀} {μ : Θ₀} :
    Tendsto μs L (𝓝 μ) ↔ Tendsto (fun i ↦ Set.inclusion hΘ₀ (μs i)) L
        (@nhds (psiProbSet ψ) (psiWeakTopology ψ) (Set.inclusion hΘ₀ μ)) := by
  have heq := topology_eq_psiWeakOnSetTopology_of_isLocallyUniformlyPsiIntegrating hψ hψ1 hΘ₀ hloc
  change Tendsto μs L (@nhds Θ₀ instTopologicalSpaceSubtype μ) ↔ _
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  rw [heq, psiWeakOnSetTopology_eq_induced hΘ₀, nhds_induced, tendsto_comap_iff]; rfl

/-- Metric `(ε, δ)` continuity transfer of a `ψ`-weakly continuous map onto a locally uniformly
`ψ`-integrating subset equipped with a weak-metrizing metric `dΘ₀`. -/
theorem metric_continuous_transfer_of_isLocallyUniformlyPsiIntegrating {E Y : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace Y]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ)
    (hloc : IsLocallyUniformlyPsiIntegrating ψ Θ₀)
    {dΘ₀ : Θ₀ → Θ₀ → ℝ} (hdΘ : Topology.MetrizesTopology dΘ₀)
    {dY : Y → Y → ℝ} (hdY : Topology.MetrizesTopology dY)
    {T : psiProbSet ψ → Y} (hT : @Continuous (psiProbSet ψ) Y (psiWeakTopology ψ) inferInstance T) :
    ∀ μ₁ : Θ₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ μ₂ : Θ₀, dΘ₀ μ₁ μ₂ < δ → dY (T (Set.inclusion hΘ₀ μ₁)) (T (Set.inclusion hΘ₀ μ₂)) < ε := by
  intro μ₁ ε hε
  have hc := (continuous_subtype_of_continuous_psiWeakTopology hψ hψ1 hΘ₀ hloc hT).continuousAt
    (x := μ₁)
  have hY : {y : Y | dY (T (Set.inclusion hΘ₀ μ₁)) y < ε} ∈ 𝓝 (T (Set.inclusion hΘ₀ μ₁)) :=
    hdY.mem_nhds_iff.2 ⟨ε, hε, fun _ hy ↦ hy⟩
  exact hdΘ.mem_nhds_iff.1 (hc hY)

end CompactnessAndCoincidence

/-! ### Part 3: Polynomial Gauges, Compactly Supported Measures, and Examples -/

section ConcreteGaugesAndExamples

/-- The polynomial gauge `ψ_p(x) = (1 + ‖x‖)^p`. -/
def psiPow {E : Type*} [SeminormedAddCommGroup E] (p : ℝ) (x : E) : ℝ := (1 + ‖x‖) ^ p

/-- Definitional expansion of `MeasureTheory.psiPow`. -/
lemma psiPow_def {E : Type*} [SeminormedAddCommGroup E] (p : ℝ) :
    psiPow (E := E) p = fun x ↦ (1 + ‖x‖) ^ p := by
  rfl

/-- Evaluation lemma for `MeasureTheory.psiPow`. -/
@[simp]
lemma psiPow_apply {E : Type*} [SeminormedAddCommGroup E] (p : ℝ) (x : E) :
    psiPow p x = (1 + ‖x‖) ^ p := by
  rfl

/-- For `0 ≤ p`, the polynomial gauge `psiPow p` takes values at least `1`. -/
lemma psiPow_ge_one {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 ≤ p) (x : E) :
    1 ≤ psiPow p x :=
  Real.one_le_rpow (by linarith [norm_nonneg x]) hp

/-- The polynomial gauge `psiPow p` is strictly positive everywhere. -/
lemma psiPow_pos {E : Type*} [SeminormedAddCommGroup E] (p : ℝ) (x : E) : 0 < psiPow p x :=
  Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) p

/-- The polynomial gauge `psiPow p` is continuous. -/
theorem continuous_psiPow {E : Type*} [SeminormedAddCommGroup E] (p : ℝ) :
    Continuous (psiPow p : E → ℝ) :=
  (continuous_const.add continuous_norm).rpow continuous_const fun x ↦
    Or.inl (ne_of_gt (by dsimp; linarith [norm_nonneg x]))

/-- Monotonicity of `psiPow p` in the exponent `p`. -/
theorem psiPow_mono_exponent {E : Type*} [SeminormedAddCommGroup E] {q p : ℝ} (hqp : q ≤ p)
    (x : E) : psiPow q x ≤ psiPow p x :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hqp

/-- Sublevel sets `{x | psiPow p x ≤ n}` are relatively compact on proper normed spaces for
`0 < p`. -/
theorem isCompact_closure_le_psiPow {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {p : ℝ} (hp : 0 < p) (n : ℕ) : IsCompact (closure {x : E | psiPow p x ≤ n}) := by
  have hcl : IsClosed {x : E | psiPow p x ≤ (n : ℝ)} :=
    isClosed_le (continuous_psiPow p) continuous_const
  rw [hcl.closure_eq]
  refine (isCompact_closedBall (0 : E) ((n : ℝ) ^ (1 / p))).of_isClosed_subset hcl fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : 1 + ‖x‖ ≤ (n : ℝ) ^ (1 / p) := by
    calc 1 + ‖x‖ = ((1 + ‖x‖) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (by linarith [norm_nonneg x]), mul_one_div_cancel hp.ne',
            Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / p) := Real.rpow_le_rpow (psiPow_pos p x).le hx (by positivity)
  linarith

/-- The set of Borel probability measures supported on some compact subset of `E`. -/
def compactSupportProbSet (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    Set (ProbabilityMeasure E) :=
  {μ : ProbabilityMeasure E | ∃ K : Set E, IsCompact K ∧ (μ : Measure E) Kᶜ = 0}

/-- Definitional expansion of `MeasureTheory.compactSupportProbSet`. -/
lemma compactSupportProbSet_def (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    compactSupportProbSet E =
      {μ : ProbabilityMeasure E | ∃ K : Set E, IsCompact K ∧ (μ : Measure E) Kᶜ = 0} := by
  rfl

/-- Membership characterization for `MeasureTheory.compactSupportProbSet`. -/
@[simp, grind =]
theorem mem_compactSupportProbSet_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : ProbabilityMeasure E} :
    μ ∈ compactSupportProbSet E ↔ ∃ K : Set E, IsCompact K ∧ (μ : Measure E) Kᶜ = 0 := by
  rfl

/-- Every Dirac probability measure has compact support. -/
lemma diracProba_mem_compactSupportProbSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (x : E) : diracProba x ∈ compactSupportProbSet E :=
  ⟨{x}, isCompact_singleton, by
    change Measure.dirac x ({x}ᶜ) = 0
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton x).compl,
      Set.indicator_of_notMem (by simp)]⟩

/-- Every compactly supported probability measure integrates every continuous gauge `ψ`. -/
theorem compactSupportProbSet_subset_psiProbSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) :
    compactSupportProbSet E ⊆ psiProbSet ψ := by
  intro μ ⟨K, hK_comp, hK_null⟩; rw [mem_psiProbSet_iff]
  obtain ⟨M, hM⟩ := (hK_comp.image (continuous_abs.comp hψ)).bddAbove
  refine (integrable_const (max M 0)).mono' hψ.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_iff.2 hK_null] with x hx; exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)

/-- Probability sequence `(1 - (n+1)⁻¹) • δ_0 + (n+1)⁻¹ • δ_{(n+1)^(1/p)}` on `ℝ`. -/
def tailSpikeProbSeq (p : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  twoDiracProba 0 (((n : ℝ) + 1) ^ (1 / p)) (p := ((n : ℝ) + 1)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- Definitional expansion of `MeasureTheory.tailSpikeProbSeq`. -/
lemma tailSpikeProbSeq_def (p : ℝ) :
    tailSpikeProbSeq p = fun n : ℕ ↦
      twoDiracProba 0 (((n : ℝ) + 1) ^ (1 / p)) (p := ((n : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) := by
  rfl

/-- Evaluation lemma for `MeasureTheory.tailSpikeProbSeq`. -/
lemma tailSpikeProbSeq_apply (p : ℝ) (n : ℕ) :
    tailSpikeProbSeq p n = twoDiracProba 0 (((n : ℝ) + 1) ^ (1 / p)) (p := ((n : ℝ) + 1)⁻¹)
      (by positivity) (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) := by
  rfl

/-- Concrete family `{δ_0} ∪ {tailSpikeProbSeq p n | n ∈ ℕ}` separating `ψ_q`-integrability from
`ψ_p`-integrability for `0 ≤ q < p`. -/
def tailSpikeSet (p : ℝ) : Set (ProbabilityMeasure ℝ) :=
  {diracProba 0} ∪ Set.range (tailSpikeProbSeq p)

/-- Definitional expansion of `MeasureTheory.tailSpikeSet`. -/
lemma tailSpikeSet_def (p : ℝ) :
    tailSpikeSet p = {diracProba 0} ∪ Set.range (tailSpikeProbSeq p) := by
  rfl

/-- Membership characterization for `MeasureTheory.tailSpikeSet`. -/
@[simp, grind =]
theorem mem_tailSpikeSet_iff {p : ℝ} {μ : ProbabilityMeasure ℝ} :
    μ ∈ tailSpikeSet p ↔ μ = diracProba 0 ∨ ∃ n : ℕ, tailSpikeProbSeq p n = μ := by
  rfl

/-- Every measure in `tailSpikeSet p` is compactly supported. -/
theorem tailSpikeSet_subset_compactSupportProbSet (p : ℝ) :
    tailSpikeSet p ⊆ compactSupportProbSet ℝ := by
  rintro μ (rfl | ⟨n, rfl⟩)
  · exact diracProba_mem_compactSupportProbSet 0
  · let x : ℝ := ((n : ℝ) + 1) ^ (1 / p); let K : Set ℝ := {0, x}
    have hK : IsCompact K := isCompact_singleton.insert 0
    refine ⟨K, hK, ?_⟩
    rw [tailSpikeProbSeq_apply, twoDiracProba_toMeasure]
    have hm : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
      Set.indicator_of_notMem (by simp [K]), Set.indicator_of_notMem (by simp [K, x, one_div])]
    simp

/-- The sequence `tailSpikeProbSeq p n` converges weakly to `δ_0` on `ℝ`. -/
theorem tendsto_tailSpikeProbSeq_weak (p : ℝ) :
    Tendsto (tailSpikeProbSeq p) atTop (𝓝 (diracProba (0 : ℝ))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have h1 : (fun n : ℕ ↦ ∫ x, f x ∂(tailSpikeProbSeq p n : Measure ℝ)) =
      fun n : ℕ ↦
        (1 - ((n : ℝ) + 1)⁻¹) * f 0 + ((n : ℝ) + 1)⁻¹ * f (((n : ℝ) + 1) ^ (1 / p)) := by
    ext n; rw [tailSpikeProbSeq_apply]
    exact integral_twoDiracProba 0 _ (p := ((n : ℝ) + 1)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      f.continuous.stronglyMeasurable
  have hp : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h0 : ∫ x, f x ∂(diracProba (0 : ℝ) : Measure ℝ) = (1 - 0) * f 0 + 0 := by
    change ∫ x, f x ∂Measure.dirac 0 = _; rw [integral_dirac' _ _ f.continuous.stronglyMeasurable]
    ring
  rw [h1, h0]
  refine Tendsto.add ((tendsto_const_nhds.sub hp).mul_const _)
    (squeeze_zero_norm (fun n ↦ ?_) (by simpa using hp.mul_const ‖f‖))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)

/-- For `0 ≤ q < p`, `tailSpikeSet p` is uniformly `psiPow q`-integrating. -/
theorem isUniformlyPsiIntegrating_psiPow_tailSpikeSet {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q)
    (hqp : q < p) : IsUniformlyPsiIntegrating (psiPow q) (tailSpikeSet p) := by
  have hbound : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ * psiPow q (((n : ℝ) + 1) ^ (1 / p)) ≤
      (2 : ℝ) ^ q * ((n : ℝ) + 1) ^ (q / p - 1) := fun n ↦ by
    set t : ℝ := (n : ℝ) + 1; have ht0 : 0 ≤ t := by positivity
    have hx0 : 0 ≤ t ^ (1 / p) := Real.rpow_nonneg ht0 _
    have hx1 : 1 ≤ t ^ (1 / p) := Real.one_le_rpow (by simp [t]) (by positivity)
    have hsum : 1 + ‖t ^ (1 / p)‖ ≤ 2 * t ^ (1 / p) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hx0]; linarith
    calc t⁻¹ * psiPow q (t ^ (1 / p)) = t⁻¹ * (1 + ‖t ^ (1 / p)‖) ^ q := rfl
      _ ≤ t⁻¹ * (2 * t ^ (1 / p)) ^ q :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum hq0) (by positivity)
      _ = t⁻¹ * (2 ^ q * (t ^ (1 / p)) ^ q) := by rw [Real.mul_rpow (by positivity) hx0]
      _ = (2 : ℝ) ^ q * (t ^ (-1 : ℝ) * t ^ (q / p)) := by
          rw [← Real.rpow_mul ht0, ← Real.rpow_neg_one t, one_div_mul_eq_div, mul_left_comm]
      _ = (2 : ℝ) ^ q * t ^ (q / p - 1) := by
          rw [← Real.rpow_add (by positivity : 0 < t), add_comm, sub_eq_add_neg]
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ q * ((n : ℝ) + 1) ^ (q / p - 1)) atTop (𝓝 0) := by
    have hpow' : Tendsto (fun t : ℝ ↦ t ^ (q / p - 1)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 ((div_lt_one hp).2 hqp))
    simpa using (tendsto_const_nhds.mul
      (hpow'.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)))
  rw [isUniformlyPsiIntegrating_iff]
  intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  let S_sup := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    fun n : ℕ ↦ psiPow q (((n : ℝ) + 1) ^ (1 / p))
  let a : ℝ := max 2 (1 + S_sup)
  have ha0 : psiPow q (0 : ℝ) < a := by
    simp only [psiPow_apply, norm_zero, add_zero, Real.one_rpow]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha_lt : ∀ n < N, psiPow q (((n : ℝ) + 1) ^ (1 / p)) < a := fun n hn ↦ by
    have hle := Finset.le_sup' (f := fun m : ℕ ↦ psiPow q (((m : ℝ) + 1) ^ (1 / p)))
      (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))
    linarith [le_max_right (2 : ℝ) (1 + S_sup)]
  have hs_m : MeasurableSet {x : ℝ | a ≤ psiPow q x} :=
    (isClosed_le continuous_const (continuous_psiPow q)).measurableSet
  have hind_sm : StronglyMeasurable (Set.indicator {x : ℝ | a ≤ psiPow q x} (psiPow q)) :=
    ((continuous_psiPow q).measurable.indicator hs_m).stronglyMeasurable
  refine ⟨a, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  rintro μ (rfl | ⟨n, rfl⟩)
  · refine ⟨(mem_psiProbSet_iff.1 (compactSupportProbSet_subset_psiProbSet (continuous_psiPow q)
      (diracProba_mem_compactSupportProbSet 0))).integrableOn, ?_⟩
    rw [← integral_indicator hs_m]
    change ∫ x, Set.indicator {x : ℝ | a ≤ psiPow q x} (psiPow q) x ∂Measure.dirac 0 ≤ ε
    rw [integral_dirac' _ _ hind_sm, Set.indicator_of_notMem (not_le.2 ha0)]; exact hε.le
  · refine ⟨(mem_psiProbSet_iff.1 (compactSupportProbSet_subset_psiProbSet (continuous_psiPow q)
      (tailSpikeSet_subset_compactSupportProbSet p (Or.inr ⟨n, rfl⟩)))).integrableOn, ?_⟩
    rw [← integral_indicator hs_m, tailSpikeProbSeq_apply, integral_twoDiracProba _ _ _ _ hind_sm,
      Set.indicator_of_notMem (not_le.2 ha0), mul_zero, zero_add]
    by_cases hn : n < N
    · rw [Set.indicator_of_notMem (not_le.2 (ha_lt n hn)), mul_zero]; exact hε.le
    · have hind_le : Set.indicator {x : ℝ | a ≤ psiPow q x} (psiPow q)
          (((n : ℝ) + 1) ^ (1 / p)) ≤ psiPow q (((n : ℝ) + 1) ^ (1 / p)) :=
        Set.indicator_le_self' (fun z _ ↦ (psiPow_pos q z).le) _
      exact ((mul_le_mul_of_nonneg_left hind_le (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)).trans
        (hbound n)).trans (hN n (not_lt.1 hn)).le

/-- For `0 < p`, `tailSpikeSet p` fails to be locally uniformly `psiPow p`-integrating. -/
theorem not_isLocallyUniformlyPsiIntegrating_psiPow_tailSpikeSet {p : ℝ} (hp : 0 < p) :
    ¬ IsLocallyUniformlyPsiIntegrating (psiPow p) (tailSpikeSet p) := by
  intro hloc
  obtain ⟨U, hU, a, _, hbound⟩ := isLocallyUniformlyPsiIntegrating_iff.1 hloc
    (diracProba 0) (Or.inl rfl) (1 / 2) (by norm_num)
  have hmem : ∀ᶠ n : ℕ in atTop, tailSpikeProbSeq p n ∈ U :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_tailSpikeProbSeq_weak p)
      (Eventually.of_forall fun n ↦ Or.inr ⟨n, rfl⟩)) hU
  obtain ⟨N, hN⟩ := exists_nat_ge a
  obtain ⟨n, hnU, hnN⟩ := (hmem.and (eventually_ge_atTop N)).exists
  let x : ℝ := ((n : ℝ) + 1) ^ (1 / p); have hx_nn : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx_ge : (n : ℝ) + 1 ≤ psiPow p x :=
    calc (n : ℝ) + 1 = x ^ p := by
          dsimp [x]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ (1 + ‖x‖) ^ p := Real.rpow_le_rpow hx_nn (by
          rw [Real.norm_eq_abs, abs_of_nonneg hx_nn]; linarith) hp.le
  have hxa : a ≤ psiPow p x := hN.trans ((Nat.cast_le.2 hnN).trans (le_trans (by linarith) hx_ge))
  have hs_m : MeasurableSet {x : ℝ | a ≤ psiPow p x} :=
    (isClosed_le continuous_const (continuous_psiPow p)).measurableSet
  have hind_sm : StronglyMeasurable (Set.indicator {x : ℝ | a ≤ psiPow p x} (psiPow p)) :=
    ((continuous_psiPow p).measurable.indicator hs_m).stronglyMeasurable
  have hle := (hbound (tailSpikeProbSeq p n) hnU).2
  rw [← integral_indicator hs_m, tailSpikeProbSeq_apply,
    integral_twoDiracProba _ _ _ _ hind_sm] at hle
  have hind_x : Set.indicator {z : ℝ | a ≤ psiPow p z} (psiPow p) x = psiPow p x :=
    Set.indicator_of_mem (show x ∈ {z : ℝ | a ≤ psiPow p z} from hxa) (psiPow p)
  rw [hind_x] at hle
  have hnonneg :
      0 ≤ (1 - ((n : ℝ) + 1)⁻¹) * Set.indicator {x : ℝ | a ≤ psiPow p x} (psiPow p) 0 :=
    mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      (Set.indicator_nonneg (fun z _ ↦ (psiPow_pos p z).le) _)
  have hge1 : 1 ≤ ((n : ℝ) + 1)⁻¹ * psiPow p x :=
    (inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left hx_ge (by positivity))
  linarith

end ConcreteGaugesAndExamples

end MeasureTheory
