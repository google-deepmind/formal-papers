/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.Equivalence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable

/-!
# The $\psi$-Weak Topology and Locally Uniformly $\psi$-Integrating Sets

This module develops the $\psi$-weak topology on the space of $\psi$-integrable Borel
probability measures $\mathcal{M}_1^\psi(E)$ for a continuous gauge $\psi : E \to [1, \infty)$,
its metrization, and the notion of (locally) uniformly $\psi$-integrating sets.

## Main declarations

- `MeasureTheory.IsPsiBounded`, `MeasureTheory.psiProbSet`, `MeasureTheory.psiWeakTopology`,
  `MeasureTheory.psiWeakOnSetTopology`, `MeasureTheory.psiWeakDist`: $\psi$-bounded continuous
  test functions, $\psi$-integrable probability measures, explicit `TopologicalSpace` values
  (avoiding subtype diamonds), and $d_\psi(\mu, \nu) = d_{\mathrm{w}}(\mu, \nu) +
  \lvert\int \psi\,d\mu - \int \psi\,d\nu\rvert$.
- `MeasureTheory.metrizesTopology_levyProkhorovDist`,
  `MeasureTheory.tendsto_nhds_psiWeakTopology_iff_forall_integral_tendsto`,
  `MeasureTheory.tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi`,
  `MeasureTheory.isMetricFun_psiWeakDist`, `MeasureTheory.metrizesTopology_psiWeakDist`,
  `MeasureTheory.psiWeakTopology_eq_subtype_iff_bdd`: Lévy–Prokhorov metrization, $\psi$-weak
  filter convergence, $\psi$-weak distance metrization, and bounded-gauge coincidence.
- `MeasureTheory.twoDiracProba`: two-point Dirac convex combination on `ProbabilityMeasure E`.
- `MeasureTheory.IsLocallyUniformlyPsiIntegrating`,
  `MeasureTheory.IsLocallyUniformlyPsiIntegratingWithMetric`,
  `MeasureTheory.IsUniformlyPsiIntegrating`,
  `MeasureTheory.isUniformlyPsiIntegrating_insert_range_of_tendsto_psiWeak`: local/metric/global
  uniform $\psi$-integrability and uniform $\psi$-integrability of convergent sequences.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MeasureTheory

/-! ### Part 1: Gauge Functions, $\psi$-Weak Topologies, and Metrics -/

section PsiWeakDefinitions

/-- A function `f : E → ℝ` is `ψ`-bounded if it is continuous and `|f x| ≤ C * ψ x` everywhere. -/
def IsPsiBounded {E : Type*} [TopologicalSpace E] (ψ f : E → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C * ψ x

/-- Definitional expansion of `MeasureTheory.IsPsiBounded`. -/
lemma isPsiBounded_def {E : Type*} [TopologicalSpace E] (ψ f : E → ℝ) :
    IsPsiBounded ψ f = (Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C * ψ x) := by
  rfl

/-- Characterization of `MeasureTheory.IsPsiBounded`. -/
@[simp, grind =]
theorem isPsiBounded_iff {E : Type*} [TopologicalSpace E] {ψ f : E → ℝ} :
    IsPsiBounded ψ f ↔ Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C * ψ x := by
  rfl

section IsPsiBoundedProps

variable {E : Type*} [TopologicalSpace E] {ψ f : E → ℝ}

/-- A `ψ`-bounded function is continuous. -/
lemma IsPsiBounded.continuous (hf : IsPsiBounded ψ f) : Continuous f :=
  hf.1

/-- Any `ψ`-bounded function with nonnegative gauge admits a nonnegative bounding constant. -/
lemma IsPsiBounded.exists_nonneg_bound (hψ : ∀ x, 0 ≤ ψ x) (hf : IsPsiBounded ψ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * ψ x :=
  let ⟨C, hC⟩ := hf.2
  ⟨max C 0, le_max_right _ _, fun x ↦
    (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hψ x))⟩

/-- A nonnegative continuous gauge `ψ` is itself `ψ`-bounded. -/
lemma IsPsiBounded.self (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) : IsPsiBounded ψ ψ :=
  ⟨hψ, 1, fun x ↦ by rw [one_mul, abs_of_nonneg (hψ0 x)]⟩

/-- Every bounded continuous function is `ψ`-bounded when `1 ≤ ψ` everywhere. -/
lemma IsPsiBounded.of_boundedContinuousFunction (hψ1 : ∀ x, 1 ≤ ψ x) (f : E →ᵇ ℝ) :
    IsPsiBounded ψ f :=
  ⟨f.continuous, ‖f‖, fun x ↦
    (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x : |f x| ≤ ‖f‖).trans
      (le_mul_of_one_le_right (norm_nonneg f) (hψ1 x))⟩

/-- Multiplying a nonnegative continuous gauge `ψ` by a bounded continuous `ℝ≥0` function
yields a `ψ`-bounded function. -/
lemma IsPsiBounded.mul_boundedContinuousFunction_nnreal (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (g : E →ᵇ ℝ≥0) : IsPsiBounded ψ (fun x ↦ (g x : ℝ) * ψ x) := by
  refine ⟨(NNReal.continuous_coe.comp g.continuous).mul hψ, dist g 0, fun x ↦ ?_⟩
  have hg : (g x : ℝ) ≤ dist g 0 := by
    simpa [NNReal.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := 0) x
  exact (abs_of_nonneg (mul_nonneg (g x).val_nonneg (hψ0 x))).le.trans
    (mul_le_mul_of_nonneg_right hg (hψ0 x))

/-- Every `ψ`-bounded function is integrable with respect to any `ψ`-integrable measure. -/
lemma IsPsiBounded.integrable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    (hμ : Integrable ψ μ) (hf : IsPsiBounded ψ f) : Integrable f μ :=
  let ⟨C, hC⟩ := hf.2
  (hμ.const_mul C).mono' hf.1.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).le.trans (hC x))

end IsPsiBoundedProps

/-- The set of Borel probability measures against which `ψ` is integrable. -/
def psiProbSet {E : Type*} [MeasurableSpace E] (ψ : E → ℝ) : Set (ProbabilityMeasure E) :=
  {μ : ProbabilityMeasure E | Integrable ψ (μ : Measure E)}

/-- Definitional expansion of `MeasureTheory.psiProbSet`. -/
lemma psiProbSet_def {E : Type*} [MeasurableSpace E] (ψ : E → ℝ) :
    psiProbSet ψ = {μ : ProbabilityMeasure E | Integrable ψ (μ : Measure E)} := by
  rfl

/-- Membership characterization for `MeasureTheory.psiProbSet`. -/
@[simp, grind =]
theorem mem_psiProbSet_iff {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    {μ : ProbabilityMeasure E} : μ ∈ psiProbSet ψ ↔ Integrable ψ (μ : Measure E) := by
  rfl

/-- Every Dirac probability measure integrates any measurable gauge `ψ`. -/
lemma diracProba_mem_psiProbSet {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ : Measurable ψ) (x : E) : diracProba x ∈ psiProbSet ψ := by
  rw [mem_psiProbSet_iff]; change Integrable ψ (Measure.dirac x)
  exact integrable_dirac' hψ.stronglyMeasurable (by simp)

/-- Larger gauges define smaller sets of integrable probability measures. -/
lemma psiProbSet_mono {E : Type*} [MeasurableSpace E] {ψ₁ ψ₂ : E → ℝ}
    (hψ₁ : Measurable ψ₁) (hnn : ∀ x, 0 ≤ ψ₁ x) (hle : ∀ x, ψ₁ x ≤ ψ₂ x) :
    psiProbSet ψ₂ ⊆ psiProbSet ψ₁ := fun _ hμ ↦
  hμ.mono' hψ₁.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hnn x)] using hle x)

/-- The `ψ`-weak topology on `psiProbSet ψ` (not registered as a global `instance`). -/
@[instance_reducible]
def psiWeakTopology {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (ψ : E → ℝ) :
    TopologicalSpace (psiProbSet ψ) :=
  ⨅ f : {f : E → ℝ // IsPsiBounded ψ f},
    TopologicalSpace.induced
        (fun μ : psiProbSet ψ ↦ ∫ x, f.val x ∂(μ.val : Measure E)) inferInstance

/-- Definitional expansion of `MeasureTheory.psiWeakTopology`. -/
lemma psiWeakTopology_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (ψ : E → ℝ) :
    psiWeakTopology ψ = ⨅ f : {f : E → ℝ // IsPsiBounded ψ f},
      TopologicalSpace.induced (fun μ : psiProbSet ψ ↦ ∫ x, f.val x ∂(μ.val : Measure E))
        inferInstance := by
  rfl

/-- Characterization of continuity into `psiWeakTopology ψ`. -/
theorem continuous_psiWeakTopology_iff {E γ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace γ] {ψ : E → ℝ} {F : γ → psiProbSet ψ} :
    @Continuous γ (psiProbSet ψ) inferInstance (psiWeakTopology ψ) F ↔
      ∀ f : E → ℝ, IsPsiBounded ψ f →
        Continuous (fun i ↦ ∫ x, f x ∂((F i).val : Measure E)) := by
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  rw [psiWeakTopology_def, continuous_iInf_rng]
  simp only [continuous_induced_rng, Subtype.forall, Function.comp_def]

/-- The relative `ψ`-weak topology on an arbitrary subset `Θ₀ : Set (ProbabilityMeasure E)`. -/
@[instance_reducible]
def psiWeakOnSetTopology {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ψ : E → ℝ) (Θ₀ : Set (ProbabilityMeasure E)) : TopologicalSpace Θ₀ :=
  ⨅ f : {f : E → ℝ // IsPsiBounded ψ f},
    TopologicalSpace.induced (fun μ : Θ₀ ↦ ∫ x, f.val x ∂(μ.val : Measure E)) inferInstance

/-- Definitional expansion of `MeasureTheory.psiWeakOnSetTopology`. -/
lemma psiWeakOnSetTopology_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ψ : E → ℝ) (Θ₀ : Set (ProbabilityMeasure E)) :
    psiWeakOnSetTopology ψ Θ₀ = ⨅ f : {f : E → ℝ // IsPsiBounded ψ f},
      TopologicalSpace.induced (fun μ : Θ₀ ↦ ∫ x, f.val x ∂(μ.val : Measure E)) inferInstance := by
  rfl

/-- Characterization of continuity into `psiWeakOnSetTopology ψ Θ₀`. -/
theorem continuous_psiWeakOnSetTopology_iff {E γ : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [TopologicalSpace γ] {ψ : E → ℝ} {Θ₀ : Set (ProbabilityMeasure E)}
    {F : γ → Θ₀} :
    @Continuous γ Θ₀ inferInstance (psiWeakOnSetTopology ψ Θ₀) F ↔
      ∀ f : E → ℝ, IsPsiBounded ψ f →
        Continuous (fun i ↦ ∫ x, f x ∂((F i).val : Measure E)) := by
  let _ : TopologicalSpace Θ₀ := psiWeakOnSetTopology ψ Θ₀
  rw [psiWeakOnSetTopology_def, continuous_iInf_rng]
  simp only [continuous_induced_rng, Subtype.forall, Function.comp_def]

/-- When `Θ₀ ⊆ psiProbSet ψ`, `psiWeakOnSetTopology ψ Θ₀` equals the subspace topology induced
from `psiWeakTopology ψ`. -/
theorem psiWeakOnSetTopology_eq_induced {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {ψ : E → ℝ} {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ psiProbSet ψ) :
    psiWeakOnSetTopology ψ Θ₀ =
      TopologicalSpace.induced (Set.inclusion hΘ₀) (psiWeakTopology ψ) := by
  simp only [psiWeakTopology_def, psiWeakOnSetTopology_def, induced_iInf, induced_compose]
  rfl

/-- On a separable pseudometric Borel space, `levyProkhorovDist` metrizes the weak topology on
`ProbabilityMeasure E`. -/
theorem metrizesTopology_levyProkhorovDist {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    Topology.MetrizesTopology (fun μ ν : ProbabilityMeasure E ↦
      levyProkhorovDist (μ : Measure E) (ν : Measure E)) := by
  let h := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  have hm := Topology.metrizesTopology_dist (X := LevyProkhorov (ProbabilityMeasure E))
  refine Topology.metrizesTopology_iff.2
    ⟨Metric.isMetricFun_iff.2
      ⟨fun μ ν ↦ hm.isMetricFun.nonneg (.ofMeasure μ) (.ofMeasure ν),
       fun μ ↦ hm.isMetricFun.self (.ofMeasure μ),
       fun μ ν heq ↦ congrArg LevyProkhorov.toMeasure (hm.isMetricFun.eq_of_eq_zero heq),
       fun μ ν ↦ hm.isMetricFun.comm (.ofMeasure μ) (.ofMeasure ν),
       fun μ ν κ ↦ hm.isMetricFun.triangle (.ofMeasure μ) (.ofMeasure ν) (.ofMeasure κ)⟩,
     fun μ s ↦ ?_⟩
  have hmem : s ∈ 𝓝 μ ↔ h.symm ⁻¹' s ∈ 𝓝 (h μ) :=
    ⟨fun hs ↦ h.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs),
      fun hs ↦ by convert h.continuous.continuousAt.preimage_mem_nhds hs; ext z; simp⟩
  rw [hmem, hm.mem_nhds_iff]; simp only [mem_preimage, h]
  exact ⟨fun ⟨ε, hε, hsub⟩ ↦ ⟨ε, hε, fun ν hν ↦ hsub _ hν⟩,
    fun ⟨ε, hε, hsub⟩ ↦ ⟨ε, hε, fun ν hν ↦ hsub _ hν⟩⟩

/-- The `ψ`-weak distance `d_ψ(μ, ν) = dw(μ, ν) + |∫ ψ dμ - ∫ ψ dν|`. -/
def psiWeakDist {E : Type*} [MeasurableSpace E]
    (dw : ProbabilityMeasure E → ProbabilityMeasure E → ℝ) (ψ : E → ℝ)
    (μ ν : ProbabilityMeasure E) : ℝ :=
  dw μ ν + |∫ x, ψ x ∂(μ : Measure E) - ∫ x, ψ x ∂(ν : Measure E)|

/-- Definitional expansion of `MeasureTheory.psiWeakDist`. -/
lemma psiWeakDist_def {E : Type*} [MeasurableSpace E]
    (dw : ProbabilityMeasure E → ProbabilityMeasure E → ℝ) (ψ : E → ℝ) :
    psiWeakDist dw ψ = fun μ ν ↦
      dw μ ν + |∫ x, ψ x ∂(μ : Measure E) - ∫ x, ψ x ∂(ν : Measure E)| := by
  rfl

/-- Evaluation lemma for `MeasureTheory.psiWeakDist`. -/
@[simp]
lemma psiWeakDist_apply {E : Type*} [MeasurableSpace E]
    (dw : ProbabilityMeasure E → ProbabilityMeasure E → ℝ) (ψ : E → ℝ)
    (μ ν : ProbabilityMeasure E) : psiWeakDist dw ψ μ ν =
      dw μ ν + |∫ x, ψ x ∂(μ : Measure E) - ∫ x, ψ x ∂(ν : Measure E)| := by
  rfl

end PsiWeakDefinitions

/-! ### Part 2: Convergence, Metrization, and Bounded-Gauge Coincidence -/

section ConvergenceAndMetrization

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
        ∫ x, bcfTrunc f hf.1 (mul_pos hC ha).le x ∂(ν.val : Measure E)| ≤
      C * ∫ x in {x | a ≤ ψ x}, ψ x ∂(ν.val : Measure E) := by
  have hs_m : MeasurableSet {x | a ≤ ψ x} := (isClosed_le continuous_const hψ).measurableSet
  have hf_int := hf.integrable ν.property
  have hfR_int := (bcfTrunc f hf.1 (mul_pos hC ha).le).integrable (ν.val : Measure E)
  rw [← integral_sub hf_int hfR_int]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x, |f x - bcfTrunc f hf.1 (mul_pos hC ha).le x| ∂(ν.val : Measure E)
      ≤ ∫ x, Set.indicator {x | a ≤ ψ x} (fun x ↦ C * ψ x) x ∂(ν.val : Measure E) :=
        integral_mono (hf_int.sub hfR_int).abs ((ν.property.const_mul C).indicator hs_m)
          (trunc_diff_le_indicator hC ha hfC)
    _ = C * ∫ x in {x | a ≤ ψ x}, ψ x ∂(ν.val : Measure E) := by
        rw [integral_indicator hs_m, integral_const_mul]

/-- Filter convergence in `psiWeakTopology ψ` holds iff integrals of all `ψ`-bounded continuous
functions converge. -/
theorem tendsto_nhds_psiWeakTopology_iff_forall_integral_tendsto {E γ : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {ψ : E → ℝ} {L : Filter γ}
    {μs : γ → psiProbSet ψ} {μ : psiProbSet ψ} :
    Tendsto μs L (@nhds (psiProbSet ψ) (psiWeakTopology ψ) μ) ↔
      ∀ f : E → ℝ, IsPsiBounded ψ f →
        Tendsto (fun i ↦ ∫ x, f x ∂((μs i).val : Measure E)) L (𝓝
            (∫ x, f x ∂(μ.val : Measure E))) := by
  change Tendsto μs L (@nhds (psiProbSet ψ) (⨅ f, _) μ) ↔ _
  rw [nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff, Subtype.forall, Function.comp_def]

/-- Filter convergence in `psiWeakOnSetTopology ψ Θ₀` holds iff integrals of all `ψ`-bounded
continuous functions converge. -/
theorem tendsto_nhds_psiWeakOnSetTopology_iff_forall_integral_tendsto {E γ : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {ψ : E → ℝ} {Θ₀ : Set (ProbabilityMeasure E)}
    {L : Filter γ} {μs : γ → Θ₀} {μ : Θ₀} :
    Tendsto μs L (@nhds Θ₀ (psiWeakOnSetTopology ψ Θ₀) μ) ↔
      ∀ f : E → ℝ, IsPsiBounded ψ f →
        Tendsto (fun i ↦ ∫ x, f x ∂((μs i).val : Measure E)) L (𝓝
            (∫ x, f x ∂(μ.val : Measure E))) := by
  change Tendsto μs L (@nhds Θ₀ (⨅ f, _) μ) ↔ _
  rw [nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff, Subtype.forall, Function.comp_def]

private lemma tendsto_tail_psi_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    {μ : Measure E} (hμ : Integrable ψ μ) :
    Tendsto (fun n : ℕ ↦ ∫ x in {x | (n : ℝ) ≤ ψ x}, ψ x ∂μ) atTop (𝓝 0) := by
  have hs_m : ∀ n : ℕ, MeasurableSet {x | (n : ℝ) ≤ ψ x} := fun n ↦
    (isClosed_le continuous_const hψ).measurableSet
  have hdom : Tendsto (fun n : ℕ ↦
      ∫ x, Set.indicator {x | (n : ℝ) ≤ ψ x} ψ x ∂μ) atTop (𝓝 (∫ x, 0 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ψ x)
      (fun n ↦ (hψ.measurable.indicator (hs_m n)).aestronglyMeasurable) hμ
      (fun n ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : (n : ℝ) ≤ ψ x <;> simp [hx, Real.norm_eq_abs, abs_of_nonneg (hψ0 x), hψ0 x])
      (Eventually.of_forall fun x ↦ by
        obtain ⟨n0, hn0⟩ := exists_nat_gt (ψ x)
        exact tendsto_atTop_of_eventually_const (i₀ := n0) fun n hn ↦ by
          simp [not_le.2 (hn0.trans_le (Nat.cast_le.2 hn))])
  rw [integral_zero] at hdom; exact hdom.congr fun n ↦ integral_indicator (hs_m n)

/-- Filter convergence in `psiWeakTopology ψ` holds iff weak convergence holds and the integral
of `ψ` converges. -/
theorem tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi {E γ : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {L : Filter γ} {μs : γ → psiProbSet ψ} {μ : psiProbSet ψ} :
    Tendsto μs L (@nhds (psiProbSet ψ) (psiWeakTopology ψ) μ) ↔
      Tendsto (fun i ↦ (μs i).val) L (𝓝 μ.val) ∧
        Tendsto (fun i ↦ ∫ x, ψ x ∂((μs i).val : Measure E)) L
          (𝓝 (∫ x, ψ x ∂(μ.val : Measure E))) := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  refine ⟨fun h ↦ ?_, fun ⟨hw, hlim⟩ ↦ ?_⟩
  · rw [tendsto_nhds_psiWeakTopology_iff_forall_integral_tendsto] at h
    exact ⟨ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦
      h f (IsPsiBounded.of_boundedContinuousFunction hψ1 f), h ψ (IsPsiBounded.self hψ hψ0)⟩
  · rw [tendsto_nhds_psiWeakTopology_iff_forall_integral_tendsto]; intro f hf
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨C0, _, hfC⟩ := hf.exists_nonneg_bound hψ0; set C := max C0 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hfC' : ∀ x, |f x| ≤ C * ψ x := fun x ↦
      (hfC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hψ0 x))
    let g : E → ℝ≥0 := fun x ↦ Real.toNNReal (ψ x)
    have hg_coe : ∀ x, (g x : ℝ≥0∞) = ENNReal.ofReal (ψ x) := fun _ ↦ rfl
    have hμ_int : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ.val.toFiniteMeasure : Measure E) ≠ ∞ := by
      simp_rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hg_coe]
      rw [← ofReal_integral_psi_eq_lintegral hψ0 μ.property]; exact ENNReal.ofReal_ne_top
    have hlim_nn :
        Tendsto (fun i ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂((μs i).val.toFiniteMeasure : Measure E)) L
          (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂(μ.val.toFiniteMeasure : Measure E))) := by
      simp_rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hg_coe]
      have h1 : (fun i ↦ ∫⁻ x, ENNReal.ofReal (ψ x) ∂((μs i).val : Measure E)) =
          fun i ↦ ENNReal.ofReal (∫ x, ψ x ∂((μs i).val : Measure E)) := by
        ext i; exact (ofReal_integral_psi_eq_lintegral hψ0 (μs i).property).symm
      rw [h1, ← ofReal_integral_psi_eq_lintegral hψ0 μ.property]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    obtain ⟨R0, hR0⟩ := TauCeti.exists_setLIntegral_le_of_tendsto_lintegral
      (continuous_real_toNNReal.comp hψ)
      ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds L).1 hw)
      hμ_int hlim_nn (ENNReal.ofReal_pos.2 (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 6) hC)))
    obtain ⟨n1, hn1⟩ := ((tendsto_tail_psi_zero hψ hψ0 μ.property).eventually
      (gt_mem_nhds (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 6) hC)))).exists
    let a : ℝ := max (max (R0 : ℝ) (n1 : ℝ)) 1
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have ha_R0 : (R0 : ℝ) ≤ a := (le_max_left _ _).trans (le_max_left _ _)
    have ha_n1 : (n1 : ℝ) ≤ a := (le_max_right _ _).trans (le_max_left _ _)
    let fR : E →ᵇ ℝ := bcfTrunc f hf.1 (mul_pos hC ha_pos).le
    have hfR_near := Metric.tendsto_nhds.1
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw fR) (ε / 3) (by positivity)
    have hs_m : MeasurableSet {x | a ≤ ψ x} := (isClosed_le continuous_const hψ).measurableSet
    have hμ_diff : |∫ x, f x ∂(μ.val : Measure E) - ∫ x, fR x ∂(μ.val : Measure E)| ≤ ε / 6 := by
      have hset_mono := setIntegral_mono_set (s := {x | a ≤ ψ x}) (t := {x | (n1 : ℝ) ≤ ψ x})
        μ.property.integrableOn (Eventually.of_forall hψ0)
        (Eventually.of_forall fun _ (hx : a ≤ ψ _) ↦ ha_n1.trans hx)
      calc |∫ x, f x ∂(μ.val : Measure E) - ∫ x, fR x ∂(μ.val : Measure E)|
          ≤ C * ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ.val : Measure E) :=
            bcfTrunc_diff_integral_le hψ hf hC ha_pos hfC' μ
        _ ≤ C * (ε / (6 * C)) := mul_le_mul_of_nonneg_left (hset_mono.trans hn1.le) hC.le
        _ = ε / 6 := by field
    filter_upwards [hR0, hfR_near] with i hRi hfi_near
    have hi_diff :
        |∫ x, f x ∂((μs i).val : Measure E) - ∫ x, fR x ∂((μs i).val : Measure E)| ≤ ε / 6 := by
      have hsub : {x | a ≤ ψ x} ⊆ {x | R0 ≤ g x} := fun x (hx : a ≤ ψ x) ↦
        (Real.le_toNNReal_iff_coe_le (hψ0 x)).2 (ha_R0.trans hx)
      have hlt_enn : ∫⁻ x in {x | a ≤ ψ x}, ENNReal.ofReal (ψ x) ∂((μs i).val : Measure E) ≤
          ENNReal.ofReal (ε / (6 * C)) :=
        (setLIntegral_mono' hs_m fun _ _ ↦ le_rfl).trans ((lintegral_mono_set hsub).trans hRi)
      have hset_le := ((integrableOn_and_setIntegral_le_iff_setLIntegral_le hψ.measurable hs_m
        (fun x _ ↦ hψ0 x) (by positivity)).2 hlt_enn).2
      calc |∫ x, f x ∂((μs i).val : Measure E) - ∫ x, fR x ∂((μs i).val : Measure E)|
          ≤ C * ∫ x in {x | a ≤ ψ x}, ψ x ∂((μs i).val : Measure E) :=
            bcfTrunc_diff_integral_le hψ hf hC ha_pos hfC' (μs i)
        _ ≤ C * (ε / (6 * C)) := mul_le_mul_of_nonneg_left hset_le hC.le
        _ = ε / 6 := by field
    rw [Real.dist_eq] at hfi_near ⊢
    have htri := abs_sub_le (∫ x, f x ∂((μs i).val : Measure E))
      (∫ x, fR x ∂((μs i).val : Measure E)) (∫ x, f x ∂(μ.val : Measure E))
    have htri2 := abs_sub_le (∫ x, fR x ∂((μs i).val : Measure E))
      (∫ x, fR x ∂(μ.val : Measure E)) (∫ x, f x ∂(μ.val : Measure E))
    rw [abs_sub_comm (∫ x, f x ∂(μ.val : Measure E)) (∫ x, fR x ∂(μ.val : Measure E))] at hμ_diff
    linarith

/-- Whenever `dw` satisfies the metric axioms on `ProbabilityMeasure E`, `psiWeakDist dw ψ`
satisfies the metric axioms on `psiProbSet ψ`. -/
theorem isMetricFun_psiWeakDist {E : Type*} [MeasurableSpace E]
    {dw : ProbabilityMeasure E → ProbabilityMeasure E → ℝ} (hdw : Metric.IsMetricFun dw)
    (ψ : E → ℝ) :
    Metric.IsMetricFun (fun μ ν : psiProbSet ψ ↦ psiWeakDist dw ψ μ.val ν.val) := by
  refine Metric.isMetricFun_iff.2 ⟨fun μ ν ↦ add_nonneg (hdw.nonneg μ.val ν.val) (abs_nonneg _),
    fun μ ↦ by simp [psiWeakDist_apply, hdw.self μ.val],
    fun μ ν h ↦ Subtype.ext (hdw.eq_of_eq_zero
      (le_antisymm ((le_add_of_nonneg_right (abs_nonneg _)).trans h.le) (hdw.nonneg μ.val ν.val))),
    fun μ ν ↦ by simp [psiWeakDist_apply, hdw.comm μ.val ν.val, abs_sub_comm],
    fun μ ν κ ↦ ?_⟩
  calc psiWeakDist dw ψ μ.val κ.val
      ≤ (dw μ.val ν.val + dw ν.val κ.val) +
          (|∫ x, ψ x ∂(μ.val : Measure E) - ∫ x, ψ x ∂(ν.val : Measure E)| +
           |∫ x, ψ x ∂(ν.val : Measure E) - ∫ x, ψ x ∂(κ.val : Measure E)|) :=
        add_le_add (hdw.triangle _ _ _) (abs_sub_le _ _ _)
    _ = psiWeakDist dw ψ μ.val ν.val + psiWeakDist dw ψ ν.val κ.val := by
        simp only [psiWeakDist_apply]; ring

/-- Whenever `dw` metrizes the weak topology on `ProbabilityMeasure E`, `psiWeakDist dw ψ`
metrizes `psiWeakTopology ψ` on `psiProbSet ψ`. -/
theorem metrizesTopology_psiWeakDist {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {dw : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdw : Topology.MetrizesTopology dw) {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x) :
    @Topology.MetrizesTopology (psiProbSet ψ) (psiWeakTopology ψ)
      (fun μ ν : psiProbSet ψ ↦ psiWeakDist dw ψ μ.val ν.val) := by
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  let d : psiProbSet ψ → psiProbSet ψ → ℝ := fun μ ν ↦ psiWeakDist dw ψ μ.val ν.val
  refine Topology.metrizesTopology_iff.2 ⟨isMetricFun_psiWeakDist hdw.isMetricFun ψ,
    fun μ s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · let B : Filter (psiProbSet ψ) :=
      ⨅ ε : {ε : ℝ // 0 < ε}, Filter.principal {ν : psiProbSet ψ | d μ ν < ε.val}
    have hB_dw : ∀ ε : ℝ, 0 < ε → ∀ᶠ ν in B, dw μ.val ν.val < ε := fun ε hε ↦ by
      refine Filter.mem_iInf_of_mem ⟨ε, hε⟩ (Filter.mem_principal.2 ?_)
      intro ν (hν : d μ ν < ε)
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hν
    have hB_int : Tendsto (fun ν : psiProbSet ψ ↦ ∫ x, ψ x ∂(ν.val : Measure E)) B
        (𝓝 (∫ x, ψ x ∂(μ.val : Measure E))) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      refine Filter.mem_iInf_of_mem ⟨ε, hε⟩ (Filter.mem_principal.2 ?_)
      intro ν (hν : d μ ν < ε)
      rw [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm]
      exact (le_add_of_nonneg_left (hdw.isMetricFun.nonneg μ.val ν.val)).trans_lt hν
    have hsB : s ∈ B := ((tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi hψ hψ1).2
      ⟨hdw.tendsto_iff.2 hB_dw, hB_int⟩) hs
    have hbasis : B.HasBasis (fun _ : {ε : ℝ // 0 < ε} ↦ True)
        (fun ε ↦ {ν : psiProbSet ψ | d μ ν < ε.val}) :=
      Filter.hasBasis_iInf_principal fun ⟨ε₁, hε₁⟩ ⟨ε₂, hε₂⟩ ↦
        ⟨⟨min ε₁ ε₂, lt_min hε₁ hε₂⟩,
          fun _ (hν : d μ _ < min ε₁ ε₂) ↦ hν.trans_le (min_le_left _ _),
          fun _ (hν : d μ _ < min ε₁ ε₂) ↦ hν.trans_le (min_le_right _ _)⟩
    obtain ⟨⟨ε, hε⟩, -, hsub⟩ := hbasis.mem_iff.1 hsB; exact ⟨ε, hε, fun y hy ↦ hsub hy⟩
  · rintro ⟨ε, hε, hsub⟩
    obtain ⟨hw, hint⟩ := (tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi hψ hψ1).1
      (tendsto_id : Tendsto id (@nhds (psiProbSet ψ) (psiWeakTopology ψ) μ) _)
    filter_upwards [hdw.tendsto_iff.1 hw (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.1 hint (ε / 2) (half_pos hε)] with ν hν1 hν2
    refine hsub ν ?_; rw [Real.dist_eq, abs_sub_comm] at hν2
    exact (add_lt_add hν1 hν2).trans_eq (add_halves ε)

/-- On a separable pseudometric Borel space, `psiWeakDist` built from `levyProkhorovDist`
metrizes `psiWeakTopology ψ`. -/
theorem metrizesTopology_psiWeakDist_levyProkhorov {E : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x) :
    @Topology.MetrizesTopology (psiProbSet ψ) (psiWeakTopology ψ)
      (fun μ ν : psiProbSet ψ ↦ psiWeakDist
        (fun μ₁ ν₁ ↦ levyProkhorovDist (μ₁ : Measure E) (ν₁ : Measure E)) ψ μ.val ν.val) :=
  metrizesTopology_psiWeakDist metrizesTopology_levyProkhorovDist hψ hψ1

/-- The canonical inclusion from `(psiProbSet ψ, psiWeakTopology ψ)` into `ProbabilityMeasure E`
is continuous. -/
theorem continuous_val_psiWeakTopology {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x) :
    @Continuous (psiProbSet ψ) (ProbabilityMeasure E) (psiWeakTopology ψ) inferInstance
      Subtype.val := by
  let _ : TopologicalSpace (psiProbSet ψ) := psiWeakTopology ψ
  exact continuous_iff_continuousAt.2 fun _ ↦
    ((tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi hψ hψ1).1 tendsto_id).1

/-- The `ψ`-weak topology is finer than the subspace weak topology on `psiProbSet ψ`. -/
theorem psiWeakTopology_le_subtype {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x) :
    psiWeakTopology ψ ≤ (instTopologicalSpaceSubtype : TopologicalSpace (psiProbSet ψ)) := by
  rw [← continuous_id_iff_le]
  exact continuous_induced_rng.2 (continuous_val_psiWeakTopology hψ hψ1)

/-- The relative `ψ`-weak topology is finer than the subspace weak topology on any subset `Θ₀`. -/
theorem psiWeakOnSetTopology_le_subtype {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ1 : ∀ x, 1 ≤ ψ x)
    (Θ₀ : Set (ProbabilityMeasure E)) :
    psiWeakOnSetTopology ψ Θ₀ ≤ (instTopologicalSpaceSubtype : TopologicalSpace Θ₀) := by
  let _ : TopologicalSpace Θ₀ := psiWeakOnSetTopology ψ Θ₀
  rw [← continuous_id_iff_le, continuous_induced_rng,
    ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  exact fun f ↦ continuous_iff_continuousAt.2 fun _ ↦
    (tendsto_nhds_psiWeakOnSetTopology_iff_forall_integral_tendsto.1 tendsto_id)
      f (IsPsiBounded.of_boundedContinuousFunction hψ1 f)

/-- Convex combination `(1 - p) • δ_{x₀} + p • δ_{x₁}` as a `ProbabilityMeasure`. -/
def twoDiracProba {E : Type*} [MeasurableSpace E] (x₀ x₁ : E) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbabilityMeasure E :=
  ⟨ENNReal.ofReal (1 - p) • Measure.dirac x₀ + ENNReal.ofReal p • Measure.dirac x₁, ⟨by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

/-- Underlying measure identity for `MeasureTheory.twoDiracProba`. -/
@[simp]
lemma twoDiracProba_toMeasure {E : Type*} [MeasurableSpace E] (x₀ x₁ : E) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoDiracProba x₀ x₁ hp0 hp1 : Measure E) =
      ENNReal.ofReal (1 - p) • Measure.dirac x₀ + ENNReal.ofReal p • Measure.dirac x₁ := by
  rfl

/-- Integration formula for `MeasureTheory.twoDiracProba`. -/
lemma integral_twoDiracProba {E : Type*} [MeasurableSpace E] (x₀ x₁ : E) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : E → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(twoDiracProba x₀ x₁ hp0 hp1 : Measure E) = (1 - p) * f x₀ + p * f x₁ := by
  rw [twoDiracProba_toMeasure]
  rw [integral_add_measure ((integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hf, integral_dirac' _ _ hf,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hp1), ENNReal.toReal_ofReal hp0]

/-- On `psiProbSet ψ`, `psiWeakTopology ψ` coincides with the subspace weak topology if and only
if `ψ` is bounded above. -/
theorem psiWeakTopology_eq_subtype_iff_bdd {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x) :
    psiWeakTopology ψ = (instTopologicalSpaceSubtype : TopologicalSpace (psiProbSet ψ)) ↔
      BddAbove (Set.range ψ) := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  constructor
  · intro heq; by_contra hnb; rw [not_bddAbove_iff] at hnb
    have hnb' : ∀ B : ℝ, ∃ x : E, B < ψ x := fun B ↦
      let ⟨_, ⟨x, rfl⟩, hx⟩ := hnb B; ⟨x, hx⟩
    obtain ⟨x₀, _⟩ := hnb' 0; choose xs hxs using fun n : ℕ ↦ hnb' (max (n + 1 : ℝ) (ψ x₀))
    let p : ℕ → ℝ := fun n ↦ (ψ (xs n))⁻¹
    have hp0 : ∀ n, 0 ≤ p n := fun n ↦ inv_nonneg.2 (hψ0 (xs n))
    have hp1 : ∀ n, p n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (hψ1 (xs n))
    have hp_lim : Tendsto p atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.2
      fun b ↦ let ⟨N, hN⟩ := exists_nat_gt b; ⟨N, fun n hn ↦ (hN.trans_le
        (by exact_mod_cast Nat.le_succ_of_le hn)).le.trans ((le_max_left _ _).trans (hxs n).le)⟩)
    let μs : ℕ → psiProbSet ψ := fun n ↦ ⟨twoDiracProba x₀ (xs n) (hp0 n) (hp1 n), by
      rw [mem_psiProbSet_iff, twoDiracProba_toMeasure]
      exact ((integrable_dirac' hψ.measurable.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac' hψ.measurable.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_ne_top)⟩
    let μ₀ : psiProbSet ψ := ⟨diracProba x₀, diracProba_mem_psiProbSet hψ.measurable x₀⟩
    have hw : Tendsto (fun n ↦ (μs n).val) atTop (𝓝 μ₀.val) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
      have heq_f : (fun n ↦ ∫ x, f x ∂((μs n).val : Measure E)) =
          fun n ↦ (1 - p n) * f x₀ + p n * f (xs n) := by
        ext n; exact integral_twoDiracProba x₀ (xs n) (hp0 n) (hp1 n)
          f.continuous.stronglyMeasurable
      have hμ0_f : ∫ x, f x ∂(μ₀.val : Measure E) = (1 - 0) * f x₀ + 0 := by
        change ∫ x, f x ∂Measure.dirac x₀ = _
        rw [integral_dirac' _ _ f.continuous.stronglyMeasurable]; ring
      rw [heq_f, hμ0_f]
      refine Tendsto.add ((tendsto_const_nhds.sub hp_lim).mul_const _)
        (squeeze_zero_norm (fun n ↦ ?_) (by simpa using hp_lim.mul_const ‖f‖))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 n), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hp0 n)
    have hψ_lim : Tendsto (fun n ↦ ∫ x, ψ x ∂((μs n).val : Measure E)) atTop
        (𝓝 (∫ x, ψ x ∂(μ₀.val : Measure E))) :=
      ((tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi hψ hψ1).1
        (by rw [heq, tendsto_subtype_rng]; exact hw)).2
    have heval : (fun n ↦ ∫ x, ψ x ∂((μs n).val : Measure E)) = fun n ↦ (1 - p n) * ψ x₀ + 1 := by
      ext n; rw [integral_twoDiracProba _ _ _ _ hψ.measurable.stronglyMeasurable,
        inv_mul_cancel₀ (zero_lt_one.trans_le (hψ1 (xs n))).ne']
    rw [heval] at hψ_lim
    have hcontra := tendsto_nhds_unique hψ_lim
      (((tendsto_const_nhds.sub hp_lim).mul_const (ψ x₀)).add (tendsto_const_nhds (x := (1 : ℝ))))
    have h0_val : ∫ x, ψ x ∂(μ₀.val : Measure E) = ψ x₀ := by
      change ∫ x, ψ x ∂Measure.dirac x₀ = ψ x₀
      exact integral_dirac' _ _ hψ.measurable.stronglyMeasurable
    linarith
  · rintro ⟨M, hM⟩; refine le_antisymm (psiWeakTopology_le_subtype hψ hψ1) ?_
    let _ : TopologicalSpace (psiProbSet ψ) := instTopologicalSpaceSubtype
    rw [← continuous_id_iff_le]
    rw [continuous_psiWeakTopology_iff]; intro f hf
    obtain ⟨C, hC, hfC⟩ := hf.exists_nonneg_bound hψ0
    exact (ProbabilityMeasure.continuous_integral (bcfOfAbsBound f hf.1
      fun x ↦ (hfC x).trans (mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) hC))).comp
      continuous_subtypeVal

end ConvergenceAndMetrization

/-! ### Part 3: Locally Uniformly and Uniformly $\psi$-Integrating Sets -/

section UniformlyPsiIntegrating

/-- A subset `Θ₀ ⊆ ProbabilityMeasure E` is *locally uniformly `ψ`-integrating* if around
every `μ₁ ∈ Θ₀` the tail integral `∫_{ψ ≥ a} ψ dμ₂` becomes arbitrarily small uniformly on a
relative weak neighborhood of `μ₁`. -/
def IsLocallyUniformlyPsiIntegrating {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ψ : E → ℝ) (Θ₀ : Set (ProbabilityMeasure E)) : Prop :=
  ∀ μ₁ ∈ Θ₀, ∀ ε : ℝ, 0 < ε → ∃ U ∈ nhdsWithin μ₁ Θ₀, ∃ a : ℝ, 0 < a ∧
    ∀ μ₂ ∈ U, IntegrableOn ψ {x | a ≤ ψ x} (μ₂ : Measure E) ∧
      ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ₂ : Measure E) ≤ ε

/-- Definitional expansion of `MeasureTheory.IsLocallyUniformlyPsiIntegrating`. -/
lemma isLocallyUniformlyPsiIntegrating_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ψ : E → ℝ) (Θ₀ : Set (ProbabilityMeasure E)) :
    IsLocallyUniformlyPsiIntegrating ψ Θ₀ = (∀ μ₁ ∈ Θ₀, ∀ ε : ℝ, 0 < ε →
      ∃ U ∈ nhdsWithin μ₁ Θ₀, ∃ a : ℝ, 0 < a ∧
        ∀ μ₂ ∈ U, IntegrableOn ψ {x | a ≤ ψ x} (μ₂ : Measure E) ∧
          ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ₂ : Measure E) ≤ ε) := by
  rfl

/-- Characterization of `MeasureTheory.IsLocallyUniformlyPsiIntegrating`. -/
@[simp, grind =]
theorem isLocallyUniformlyPsiIntegrating_iff {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ψ : E → ℝ} {Θ₀ : Set (ProbabilityMeasure E)} :
    IsLocallyUniformlyPsiIntegrating ψ Θ₀ ↔ ∀ μ₁ ∈ Θ₀, ∀ ε : ℝ, 0 < ε →
      ∃ U ∈ nhdsWithin μ₁ Θ₀, ∃ a : ℝ, 0 < a ∧
        ∀ μ₂ ∈ U, IntegrableOn ψ {x | a ≤ ψ x} (μ₂ : Measure E) ∧
          ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ₂ : Measure E) ≤ ε := by
  rfl

/-- Metric-ball formulation of local uniform `ψ`-integrability on `Θ₀` for a distance `dΘ₀`. -/
def IsLocallyUniformlyPsiIntegratingWithMetric {E : Type*} [MeasurableSpace E]
    (Θ₀ : Set (ProbabilityMeasure E)) (dΘ₀ : Θ₀ → Θ₀ → ℝ) (ψ : E → ℝ) : Prop :=
  ∀ μ₁ : Θ₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, 0 < a ∧
    ∀ μ₂ : Θ₀, dΘ₀ μ₁ μ₂ ≤ δ →
      IntegrableOn ψ {x | a ≤ ψ x} (μ₂.val : Measure E) ∧
        ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ₂.val : Measure E) ≤ ε

/-- Definitional expansion of `MeasureTheory.IsLocallyUniformlyPsiIntegratingWithMetric`. -/
lemma isLocallyUniformlyPsiIntegratingWithMetric_def {E : Type*} [MeasurableSpace E]
    (Θ₀ : Set (ProbabilityMeasure E)) (dΘ₀ : Θ₀ → Θ₀ → ℝ) (ψ : E → ℝ) :
    IsLocallyUniformlyPsiIntegratingWithMetric Θ₀ dΘ₀ ψ =
      (∀ μ₁ : Θ₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, 0 < a ∧
        ∀ μ₂ : Θ₀, dΘ₀ μ₁ μ₂ ≤ δ → IntegrableOn ψ {x | a ≤ ψ x} (μ₂.val : Measure E) ∧
          ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ₂.val : Measure E) ≤ ε) := by
  rfl

/-- Characterization of `MeasureTheory.IsLocallyUniformlyPsiIntegratingWithMetric`. -/
@[simp, grind =]
theorem isLocallyUniformlyPsiIntegratingWithMetric_iff {E : Type*} [MeasurableSpace E]
    {Θ₀ : Set (ProbabilityMeasure E)} {dΘ₀ : Θ₀ → Θ₀ → ℝ} {ψ : E → ℝ} :
    IsLocallyUniformlyPsiIntegratingWithMetric Θ₀ dΘ₀ ψ ↔
      ∀ μ₁ : Θ₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, 0 < a ∧
        ∀ μ₂ : Θ₀, dΘ₀ μ₁ μ₂ ≤ δ → IntegrableOn ψ {x | a ≤ ψ x} (μ₂.val : Measure E) ∧
          ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ₂.val : Measure E) ≤ ε := by
  rfl

/-- For any metric `dΘ₀` metrizing the subspace weak topology on `Θ₀`, topological and
metric-ball local uniform `ψ`-integrability are equivalent. -/
theorem isLocallyUniformlyPsiIntegrating_iff_metric {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Θ₀ : Set (ProbabilityMeasure E)}
    {dΘ₀ : Θ₀ → Θ₀ → ℝ} (hd : Topology.MetrizesTopology dΘ₀) (ψ : E → ℝ) :
    IsLocallyUniformlyPsiIntegrating ψ Θ₀ ↔
      IsLocallyUniformlyPsiIntegratingWithMetric Θ₀ dΘ₀ ψ := by
  constructor
  · intro h μ₁ ε hε; obtain ⟨U, hU, a, ha, hbound⟩ := h μ₁.val μ₁.property ε hε
    rw [nhdsWithin_eq_map_subtypeVal μ₁.property] at hU
    obtain ⟨δ, hδ, hsub⟩ := hd.mem_nhds_iff.1 hU
    exact ⟨δ / 2, half_pos hδ, a, ha, fun μ₂ hμ₂ ↦
      hbound μ₂.val (hsub μ₂ (hμ₂.trans_lt (half_lt_self hδ)))⟩
  · intro h μ₁ hμ₁ ε hε; obtain ⟨δ, hδ, a, ha, hbound⟩ := h ⟨μ₁, hμ₁⟩ ε hε
    obtain ⟨V, hV, hsub⟩ := (mem_nhds_subtype _ _ _).1
      ((hd.mem_nhds_iff (s := {μ₂ : Θ₀ | dΘ₀ ⟨μ₁, hμ₁⟩ μ₂ < δ})).2 ⟨δ, hδ, fun _ hy ↦ hy⟩)
    exact ⟨V ∩ Θ₀, by rw [inter_comm]; exact inter_mem_nhdsWithin Θ₀ hV, a, ha,
      fun μ₂ hμ₂ ↦ hbound ⟨μ₂, hμ₂.2⟩ (hsub hμ₂.1).le⟩

/-- A subset `Θ₀ ⊆ ProbabilityMeasure E` is *uniformly `ψ`-integrating* if the tail integral
`∫_{ψ ≥ a} ψ dμ` vanishes uniformly over all `μ ∈ Θ₀` as `a → ∞`. -/
def IsUniformlyPsiIntegrating {E : Type*} [MeasurableSpace E]
    (ψ : E → ℝ) (Θ₀ : Set (ProbabilityMeasure E)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ μ ∈ Θ₀, IntegrableOn ψ {x | a ≤ ψ x} (μ : Measure E) ∧
      ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ : Measure E) ≤ ε

/-- Definitional expansion of `MeasureTheory.IsUniformlyPsiIntegrating`. -/
lemma isUniformlyPsiIntegrating_def {E : Type*} [MeasurableSpace E]
    (ψ : E → ℝ) (Θ₀ : Set (ProbabilityMeasure E)) :
    IsUniformlyPsiIntegrating ψ Θ₀ = (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
      ∀ μ ∈ Θ₀, IntegrableOn ψ {x | a ≤ ψ x} (μ : Measure E) ∧
        ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ : Measure E) ≤ ε) := by
  rfl

/-- Characterization of `MeasureTheory.IsUniformlyPsiIntegrating`. -/
@[simp, grind =]
theorem isUniformlyPsiIntegrating_iff {E : Type*} [MeasurableSpace E]
    {ψ : E → ℝ} {Θ₀ : Set (ProbabilityMeasure E)} :
    IsUniformlyPsiIntegrating ψ Θ₀ ↔ ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
      ∀ μ ∈ Θ₀, IntegrableOn ψ {x | a ≤ ψ x} (μ : Measure E) ∧
        ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ : Measure E) ≤ ε := by
  rfl

/-- Every uniformly `ψ`-integrating set is locally uniformly `ψ`-integrating. -/
theorem IsUniformlyPsiIntegrating.isLocallyUniformlyPsiIntegrating {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} {Θ₀ : Set (ProbabilityMeasure E)} (h : IsUniformlyPsiIntegrating ψ Θ₀) :
    IsLocallyUniformlyPsiIntegrating ψ Θ₀ := fun _ _ ε hε ↦
  let ⟨a, ha, hbound⟩ := h ε hε; ⟨Θ₀, self_mem_nhdsWithin, a, ha, hbound⟩

/-- Every locally uniformly `ψ`-integrating set consists of `ψ`-integrable measures. -/
theorem IsLocallyUniformlyPsiIntegrating.subset_psiProbSet {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (h : IsLocallyUniformlyPsiIntegrating ψ Θ₀) :
    Θ₀ ⊆ psiProbSet ψ := by
  intro μ hμ; obtain ⟨U, hU, a, _, hbound⟩ := h μ hμ 1 one_pos
  have hs_m : MeasurableSet {x | a ≤ ψ x} := (isClosed_le continuous_const hψ).measurableSet
  have hhead : IntegrableOn ψ {x | a ≤ ψ x}ᶜ (μ : Measure E) := by
    refine IntegrableOn.of_bound (measure_lt_top _ _)
      hψ.measurable.aestronglyMeasurable.restrict (max a 0) ?_
    filter_upwards [ae_restrict_mem hs_m.compl] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 x)]; exact (not_le.1 hx).le.trans (le_max_left _ _)
  rw [mem_psiProbSet_iff, ← integrableOn_univ, ← union_compl_self {x | a ≤ ψ x}]
  exact (hbound μ (mem_of_mem_nhdsWithin hμ hU)).1.union hhead

/-- Every uniformly `ψ`-integrating set consists of `ψ`-integrable measures. -/
theorem IsUniformlyPsiIntegrating.subset_psiProbSet {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (h : IsUniformlyPsiIntegrating ψ Θ₀) :
    Θ₀ ⊆ psiProbSet ψ := h.isLocallyUniformlyPsiIntegrating.subset_psiProbSet hψ hψ0

/-- Uniform `ψ`-integrability passes downwards under pointwise domination `ψ₁ ≤ ψ₂`. -/
theorem IsUniformlyPsiIntegrating.mono_gauge {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ψ₁ ψ₂ : E → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₁0 : ∀ x, 0 ≤ ψ₁ x) (hle : ∀ x, ψ₁ x ≤ ψ₂ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (h : IsUniformlyPsiIntegrating ψ₂ Θ₀) :
    IsUniformlyPsiIntegrating ψ₁ Θ₀ := by
  intro ε hε; obtain ⟨a, ha, hbound⟩ := h ε hε; refine ⟨a, ha, fun μ hμ ↦ ?_⟩
  obtain ⟨hint₂, hle₂⟩ := hbound μ hμ
  have hs₁ : MeasurableSet {x | a ≤ ψ₁ x} := (isClosed_le continuous_const hψ₁).measurableSet
  have hsub : {x | a ≤ ψ₁ x} ⊆ {x | a ≤ ψ₂ x} := fun x hx ↦ hx.trans (hle x)
  have hint₁ : IntegrableOn ψ₁ {x | a ≤ ψ₁ x} (μ : Measure E) :=
    (hint₂.mono_set hsub).mono' hψ₁.measurable.aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem hs₁] with x _
          simpa [Real.norm_eq_abs, abs_of_nonneg (hψ₁0 x)] using hle x)
  refine ⟨hint₁, (setIntegral_mono_on hint₁ (hint₂.mono_set hsub) hs₁ fun x _ ↦ hle x).trans ?_⟩
  exact (setIntegral_mono_set hint₂ (Eventually.of_forall fun x ↦ (hψ₁0 x).trans (hle x))
    (Eventually.of_forall hsub)).trans hle₂

/-- An `s`-finite measure assigns positive mass to `{x | ψ x = a}` for at most countably
many `a : ℝ`. -/
theorem countable_measure_eq_ne_zero {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [SFinite μ] {ψ : E → ℝ} (hψ : Measurable ψ) :
    Set.Countable {a : ℝ | μ {x | ψ x = a} ≠ 0} := by
  simpa [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (As := fun a : ℝ ↦ {x | ψ x = a}) (fun a ↦ hψ (measurableSet_singleton a))
    (fun _ _ hab ↦ Set.disjoint_left.2 fun _ hxa hxb ↦ hab (hxa.symm.trans hxb))

/-- Every sequence together with its `ψ`-weak limit forms a uniformly `ψ`-integrating set. -/
theorem isUniformlyPsiIntegrating_insert_range_of_tendsto_psiWeak {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {μs : ℕ → psiProbSet ψ} {μ : psiProbSet ψ}
    (hlim : Tendsto μs atTop (@nhds (psiProbSet ψ) (psiWeakTopology ψ) μ)) :
    IsUniformlyPsiIntegrating ψ ({μ.val} ∪ Set.range (fun n ↦ (μs n).val)) := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  obtain ⟨hw, hψ_lim⟩ := (tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi hψ hψ1).1 hlim
  intro ε hε
  obtain ⟨N1, hN1⟩ := ((tendsto_tail_psi_zero hψ hψ0 μ.property).eventually
    (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 4)))).exists
  let a₁ : ℝ := max (N1 : ℝ) 1
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha₁_tail : ∫ x in {x | a₁ ≤ ψ x}, ψ x ∂(μ.val : Measure E) < ε / 4 :=
    (setIntegral_mono_set μ.property.integrableOn (Eventually.of_forall hψ0)
      (Eventually.of_forall fun _ (hx : a₁ ≤ ψ _) ↦ (le_max_left _ _).trans hx)).trans_lt hN1
  let gfn : ℕ → E → ℝ := fun k x ↦ ψ x * max 0 (min 1 ((a₁ - ψ x) * ((k : ℝ) + 1)))
  have hg_cont : ∀ k, Continuous (gfn k) := fun k ↦
    hψ.mul (continuous_const.max
      (continuous_const.min ((continuous_const.sub hψ).mul continuous_const)))
  have hg_nn : ∀ k x, 0 ≤ gfn k x := fun k x ↦ mul_nonneg (hψ0 x) (le_max_left _ _)
  have hg_le_ind : ∀ k x, gfn k x ≤ Set.indicator {x | ψ x < a₁} ψ x := fun k x ↦ by
    by_cases hx : ψ x < a₁
    · rw [Set.indicator_of_mem hx]
      exact mul_le_of_le_one_right (hψ0 x) (max_le zero_le_one (min_le_left _ _))
    · have hle : (a₁ - ψ x) * ((k : ℝ) + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hx)) (by positivity)
      rw [Set.indicator_of_notMem hx]
      simp [gfn, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hlt_m : MeasurableSet {x | ψ x < a₁} := (isOpen_lt hψ continuous_const).measurableSet
  have hg_lim : Tendsto (fun k ↦ ∫ x, gfn k x ∂(μ.val : Measure E)) atTop
      (𝓝 (∫ x in {x | ψ x < a₁}, ψ x ∂(μ.val : Measure E))) := by
    rw [← integral_indicator hlt_m]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ψ x)
      (fun k ↦ (hg_cont k).measurable.aestronglyMeasurable) μ.property
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn k x)]
        exact (hg_le_ind k x).trans (by by_cases hx : ψ x < a₁ <;> simp [hx, hψ0 x]))
      (Eventually.of_forall fun x ↦ by
        by_cases hx : ψ x < a₁
        · rw [Set.indicator_of_mem hx]
          obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / (a₁ - ψ x))
          refine tendsto_atTop_of_eventually_const (i₀ := K0) fun k hk ↦ ?_
          have h1 : 1 ≤ (a₁ - ψ x) * ((k : ℝ) + 1) :=
            ((div_lt_iff₀' (sub_pos.2 hx)).1
              (hK0.trans_le ((Nat.cast_le.2 hk).trans (by linarith)))).le
          simp [gfn, min_eq_left h1]
        · rw [Set.indicator_of_notMem hx]
          have hle : ∀ k : ℕ, (a₁ - ψ x) * ((k : ℝ) + 1) ≤ 0 := fun k ↦
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hx)) (by positivity)
          exact tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ by
            simp [gfn, min_eq_right ((hle k).trans zero_le_one), max_eq_left (hle k)])
  obtain ⟨k, hk⟩ := (hg_lim.eventually (lt_mem_nhds (sub_lt_self
    (∫ x in {x | ψ x < a₁}, ψ x ∂(μ.val : Measure E))
    (div_pos hε (by norm_num : (0 : ℝ) < 4))))).exists
  let gk : E →ᵇ ℝ := bcfOfAbsBound (gfn k) (hg_cont k) fun z ↦ by
    rw [abs_of_nonneg (hg_nn k z)]
    by_cases hz : ψ z < a₁
    · exact (hg_le_ind k z).trans (by
        simpa [Set.indicator_of_mem (show z ∈ {x | ψ x < a₁} from hz)] using hz.le)
    · exact (hg_le_ind k z).trans (by
        simpa [Set.indicator_of_notMem (show z ∉ {x | ψ x < a₁} from hz)] using ha₁_pos.le)
  have hgk_near := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw gk).eventually
      (lt_mem_nhds (sub_lt_self (∫ x, gk x ∂(μ.val : Measure E))
        (div_pos hε (by norm_num : (0 : ℝ) < 4))))).and
    (hψ_lim.eventually (gt_mem_nhds (lt_add_of_pos_right
      (∫ x, ψ x ∂(μ.val : Measure E)) (div_pos hε (by norm_num : (0 : ℝ) < 4)))))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hgk_near
  have hfin_tail : ∀ n ∈ Finset.range n0, ∃ b : ℝ, 0 < b ∧
      ∫ x in {x | b ≤ ψ x}, ψ x ∂((μs n).val : Measure E) ≤ ε := fun n _ ↦ by
    obtain ⟨N, hN⟩ :=
        ((tendsto_tail_psi_zero hψ hψ0 (μs n).property).eventually (gt_mem_nhds hε)).exists
    exact ⟨max (N : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      (setIntegral_mono_set (μs n).property.integrableOn (Eventually.of_forall hψ0)
        (Eventually.of_forall fun _ (hx : max (N : ℝ) 1 ≤ ψ _) ↦
          (le_max_left _ _).trans hx)).trans hN.le⟩
  have hfin_tail_all : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      (n < n0 → ∫ x in {x | b ≤ ψ x}, ψ x ∂((μs n).val : Measure E) ≤ ε) := fun n ↦ by
    by_cases hn : n < n0
    · obtain ⟨b, hb0, hble⟩ := hfin_tail n (Finset.mem_range.2 hn)
      exact ⟨b, hb0, fun _ ↦ hble⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hn⟩
  choose bs _ hbs_le using hfin_tail_all
  let a : ℝ := Finset.sup' (Finset.range (n0 + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    (fun n ↦ if n = n0 then a₁ else bs n)
  have ha_ge_a1 : a₁ ≤ a := by
    simpa using Finset.le_sup' (fun n ↦ if n = n0 then a₁ else bs n)
      (Finset.mem_range.2 (Nat.lt_succ_self n0))
  refine ⟨a, ha₁_pos.trans_le ha_ge_a1, ?_⟩
  rintro ν (rfl | ⟨n, rfl⟩)
  · refine ⟨μ.property.integrableOn, ?_⟩
    exact ((setIntegral_mono_set (s :=
        {x | a ≤ ψ x}) μ.property.integrableOn (Eventually.of_forall hψ0)
      (Eventually.of_forall fun _ (hx : a ≤ ψ _) ↦ ha_ge_a1.trans hx)).trans ha₁_tail.le).trans
      (by linarith)
  · refine ⟨(μs n).property.integrableOn, ?_⟩
    by_cases hn : n < n0
    · have ha_ge_bn : bs n ≤ a := by
        simpa [hn.ne] using Finset.le_sup' (fun m ↦ if m = n0 then a₁ else bs m)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))
      have hbs_spec : ∫ x in {x | bs n ≤ ψ x}, ψ x ∂((μs n).val : Measure E) ≤ ε := hbs_le n hn
      exact (setIntegral_mono_set (s := {x | a ≤ ψ x}) (μs n).property.integrableOn
        (Eventually.of_forall hψ0)
        (Eventually.of_forall fun _ (hx : a ≤ ψ _) ↦ ha_ge_bn.trans hx)).trans hbs_spec
    · obtain ⟨hgk_n, hψ_n⟩ := hn0 n (not_lt.1 hn)
      have hs_m : MeasurableSet {x | a₁ ≤ ψ x} := (isClosed_le continuous_const hψ).measurableSet
      have hcompl_eq : {x | a₁ ≤ ψ x}ᶜ = {x | ψ x < a₁} := by ext; simp
      have hdecomp := integral_add_compl hs_m (μs n).property
      have hdecomp_μ := integral_add_compl hs_m μ.property
      rw [hcompl_eq] at hdecomp hdecomp_μ
      have hgk_eq : ∫ x, gk x ∂(μ.val : Measure E) = ∫ x, gfn k x ∂(μ.val : Measure E) := rfl
      have hgk_le_n : ∫ x, gk x ∂((μs n).val : Measure E) ≤
          ∫ x in {x | ψ x < a₁}, ψ x ∂((μs n).val : Measure E) := by
        rw [← integral_indicator hlt_m]
        exact integral_mono (gk.integrable _) ((μs n).property.indicator hlt_m) (hg_le_ind k)
      have htail_n : ∫ x in {x | a₁ ≤ ψ x}, ψ x ∂((μs n).val : Measure E) ≤ ε := by
        linarith [ha₁_tail, hk, hgk_eq, hgk_n, hψ_n, hdecomp, hdecomp_μ, hgk_le_n]
      exact (setIntegral_mono_set (s := {x | a ≤ ψ x}) (μs n).property.integrableOn
        (Eventually.of_forall hψ0)
        (Eventually.of_forall fun _ (hx : a ≤ ψ _) ↦ ha_ge_a1.trans hx)).trans htail_n

end UniformlyPsiIntegrating

end MeasureTheory
