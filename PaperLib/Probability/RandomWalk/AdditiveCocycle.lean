/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.PlanarCocycle
public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Topology.Algebra.Projectivization.Action

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Semigroup Random Walks, Stationary Measures, and Continuous Additive Cocycles

Reusable infrastructure for random walks on topological monoids acting continuously on compact
Hausdorff second-countable spaces, Markov kernel uniform ergodicity, and continuous additive
cocycles under standard Lean axioms. We develop action convolution and induced Markov kernels,
Krylov–Bogoliubov existence and uniform Cesàro convergence on compact state spaces, the
Meyn–Tweedie equivalence between multi-step Doeblin minorization and uniform exponential
total-variation convergence, cohomological centerability via continuous Neumann-series solutions
of the discrete Poisson equation, and pathwise coboundary and projective sharpness witnesses.

## Main declarations

* `ProbabilityTheory.actionConv`, `ProbabilityTheory.IsActionStationary`,
  `ProbabilityTheory.HasUniqueActionStationaryProb`, `ProbabilityTheory.actionKernel`,
  `ProbabilityTheory.exists_isActionStationary_of_compactSpace`,
  `ProbabilityTheory.tendsto_iSup_cesaro_actionKernel_of_hasUniqueActionStationaryProb`,
  `ProbabilityTheory.isDoeblinMinorized_pow_of_exp_tvDist`,
  `ProbabilityTheory.exists_isDoeblinMinorized_pow_iff`.
* `ProbabilityTheory.prefixProd`, `ProbabilityTheory.walkTrajectory`,
  `ProbabilityTheory.IsAdditiveCocycle`, `ProbabilityTheory.cocycleSupNorm`,
  `ProbabilityTheory.cocycleAverage`, `ProbabilityTheory.cocycleLyapunovExponent`.
* `ProbabilityTheory.HasConstantDrift`, `ProbabilityTheory.cocycleCoboundaryShift`,
  `ProbabilityTheory.IsCenterableWith`,
  `ProbabilityTheory.exists_continuous_poisson_of_isDoeblinMinorized`,
  `ProbabilityTheory.IsAdditiveCocycle.isCenterableWith_of_isDoeblinMinorized`.
* `ProbabilityTheory.coboundaryCocycle`, `ProbabilityTheory.tendsto_coboundaryCocycle_zero_div`,
  `ProbabilityTheory.tendsto_coboundaryCocycle_zero_div_sqrt`,
  `ProbabilityTheory.not_hasUniqueActionStationaryProb_dirac_one_projective`,
  `ProbabilityTheory.not_exists_uniform_lyapunov_limit_projective_dirac_one`.

## References

* Constantin Kogler, Tassilo Schwarz, Samuel Kittle, *Optimal Initialization in Depth: Lyapunov
  Initialization and Limit Theorems for Deep Leaky ReLU Networks*, arXiv:2602.10949 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal Topology LinearAlgebra.Projectivization
  MatrixGroups

namespace ProbabilityTheory

/-- Canonical measurable structure on `GL n ℝ` induced from `Units.instMeasurableSpace`. -/
scoped instance instMeasurableSpaceGeneralLinearGroup (n : Type*) [Fintype n] [DecidableEq n] :
    MeasurableSpace (Matrix.GeneralLinearGroup n ℝ) := Units.instMeasurableSpace

/-- For any finite index type `n`, `GL n ℝ` is a `BorelSpace`. -/
scoped instance instBorelSpaceGeneralLinearGroup (n : Type*) [Fintype n] [DecidableEq n] :
    BorelSpace (Matrix.GeneralLinearGroup n ℝ) := by
  refine ⟨?_⟩
  change MeasurableSpace.comap (Units.val : (Matrix n n ℝ)ˣ → Matrix n n ℝ) inferInstance = _
  rw [BorelSpace.measurable_eq (α := Matrix n n ℝ), ← borel_comap,
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix n n ℝ)).isInducing.eq_induced]

/-- For any dimension `d : ℕ`, real projective space `ℙ ℝ (Fin d → ℝ)` is a `BorelSpace`. -/
scoped instance instBorelSpaceProjectivizationFinFun (d : ℕ) : BorelSpace (ℙ ℝ (Fin d → ℝ)) :=
  Projectivization.instBorelSpace

/-! ### 1. Action Convolution, Induced Kernels, Stationarity, and Uniform Ergodicity -/

section ActionStationaryDefs
variable {G : Type*} [MeasurableSpace G]

section FixedStateSpace
variable {X : Type*} [MeasurableSpace X] [SMul G X]

/-- **Action convolution** `μ * ν` of a measure `μ` on `G` and a measure `ν` on `X`, defined as
the pushforward of `μ.prod ν` under `(g, x) ↦ g • x`. -/
def actionConv (μ : Measure G) (ν : Measure X) : Measure X :=
  (μ.prod ν).map (fun p : G × X ↦ p.1 • p.2)

theorem actionConv_def (μ : Measure G) (ν : Measure X) :
    actionConv μ ν = (μ.prod ν).map (fun p : G × X ↦ p.1 • p.2) := rfl

/-- A measure `ν` on `X` is **`μ`-action-stationary** (`IsActionStationary μ ν`) if
`actionConv μ ν = ν`. -/
def IsActionStationary (μ : Measure G) (ν : Measure X) : Prop := actionConv μ ν = ν

theorem isActionStationary_def (μ : Measure G) (ν : Measure X) :
    IsActionStationary μ ν = (actionConv μ ν = ν) := rfl

@[simp, grind =] theorem isActionStationary_iff {μ : Measure G} {ν : Measure X} :
    IsActionStationary μ ν ↔ actionConv μ ν = ν := Iff.rfl

end FixedStateSpace

/-- `(G, X, μ)` **admits a unique `μ`-stationary probability measure**
(`HasUniqueActionStationaryProb μ X`) if there exists a probability measure `ν` on `X` with
`IsActionStationary μ ν` and every `μ`-stationary probability measure `ν'` on `X` equals `ν`. -/
def HasUniqueActionStationaryProb (μ : Measure G) (X : Type*) [MeasurableSpace X] [SMul G X] :
    Prop :=
  ∃ ν : Measure X, IsProbabilityMeasure ν ∧ IsActionStationary μ ν ∧
    ∀ ν' : Measure X, IsProbabilityMeasure ν' → IsActionStationary μ ν' → ν' = ν

theorem hasUniqueActionStationaryProb_def (μ : Measure G) (X : Type*) [MeasurableSpace X]
    [SMul G X] :
    HasUniqueActionStationaryProb μ X =
      (∃ ν : Measure X, IsProbabilityMeasure ν ∧ IsActionStationary μ ν ∧
        ∀ ν' : Measure X, IsProbabilityMeasure ν' → IsActionStationary μ ν' → ν' = ν) := rfl

section UniqueStationaryAPI
variable {X : Type*} [MeasurableSpace X] [SMul G X]

@[simp, grind =] theorem hasUniqueActionStationaryProb_iff {μ : Measure G} :
    HasUniqueActionStationaryProb μ X ↔
      ∃ ν : Measure X, IsProbabilityMeasure ν ∧ IsActionStationary μ ν ∧
        ∀ ν' : Measure X, IsProbabilityMeasure ν' → IsActionStationary μ ν' → ν' = ν := Iff.rfl

/-- Under `HasUniqueActionStationaryProb μ X`, any two `μ`-stationary probability measures on `X`
are equal. -/
theorem HasUniqueActionStationaryProb.eq_of_isActionStationary {μ : Measure G}
    (h : HasUniqueActionStationaryProb μ X) {ν₁ ν₂ : Measure X}
    [h₁ : IsProbabilityMeasure ν₁] [h₂ : IsProbabilityMeasure ν₂]
    (hs₁ : IsActionStationary μ ν₁) (hs₂ : IsActionStationary μ ν₂) : ν₁ = ν₂ := by
  obtain ⟨ν, _, _, hunique⟩ := h
  exact (hunique ν₁ h₁ hs₁).trans (hunique ν₂ h₂ hs₂).symm

end UniqueStationaryAPI
end ActionStationaryDefs

section ActionKernelAndDoeblin
variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [SMul G X] [ContinuousSMul G X]

/-- Joint Borel measurability of `(g, x) ↦ g • x` on `G × X` when `X` is second-countable. -/
@[fun_prop] theorem measurable_action_uncurry : Measurable (fun p : G × X ↦ p.1 • p.2) :=
  continuous_smul.measurable

/-- Borel measurability of the orbit map `g ↦ g • x` for fixed `x : X`. -/
theorem measurable_smul_const (x : X) : Measurable (fun g : G ↦ g • x) :=
  measurable_action_uncurry.comp (measurable_id.prodMk measurable_const)

/-- If `μ` and `ν` are probability measures, `actionConv μ ν` is a probability measure on `X`. -/
instance isProbabilityMeasure_actionConv (μ : Measure G) (ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (actionConv μ ν) :=
  ⟨by rw [actionConv, Measure.map_apply measurable_action_uncurry .univ, preimage_univ,
    measure_univ]⟩

/-- Bochner integral against `actionConv μ ν`. -/
theorem integral_actionConv {μ : Measure G} {ν : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f (actionConv μ ν)) :
    ∫ y, f y ∂(actionConv μ ν) = ∫ p : G × X, f (p.1 • p.2) ∂(μ.prod ν) :=
  integral_map measurable_action_uncurry.aemeasurable hf

/-- **Induced Markov transition kernel** `actionKernel μ : Kernel X X` sending
`x ↦ μ.map (fun g ↦ g • x)`. -/
def actionKernel (μ : Measure G) [SFinite μ] : Kernel X X where
  toFun x := μ.map (fun g ↦ g • x)
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    have hpre : ∀ x : X, μ.map (fun g ↦ g • x) B =
        μ ((fun g : G ↦ (g, x)) ⁻¹' ((fun p : G × X ↦ p.1 • p.2) ⁻¹' B)) := fun x ↦
      Measure.map_apply (measurable_smul_const x) hB
    simp_rw [hpre]
    exact measurable_measure_prodMk_right (measurable_action_uncurry hB)

@[simp, grind =] theorem actionKernel_apply (μ : Measure G) [SFinite μ] (x : X) :
    actionKernel μ x = μ.map (fun g ↦ g • x) := rfl

/-- Eventwise evaluation of `actionKernel μ` on a measurable set `B : Set X`. -/
theorem actionKernel_apply' (μ : Measure G) [SFinite μ] (x : X) {B : Set X}
    (hB : MeasurableSet B) : actionKernel μ x B = μ {g : G | g • x ∈ B} :=
  Measure.map_apply (measurable_smul_const x) hB

/-- For a probability measure `μ` on `G`, `actionKernel μ` is a Markov kernel on `X`. -/
instance isMarkovKernel_actionKernel (μ : Measure G) [IsProbabilityMeasure μ] :
    IsMarkovKernel (actionKernel (X := X) μ) :=
  ⟨fun x ↦ ⟨by rw [actionKernel_apply, Measure.map_apply (measurable_smul_const x) .univ,
    preimage_univ, measure_univ]⟩⟩

/-- Kernel composition `(actionKernel μ) ∘ₘ ν` coincides with `actionConv μ ν`. -/
theorem actionKernel_comp_eq_actionConv (μ : Measure G) [SFinite μ] (ν : Measure X) [SFinite ν] :
    (actionKernel μ) ∘ₘ ν = actionConv μ ν := by
  ext B hB
  rw [Measure.bind_apply hB (actionKernel μ).aemeasurable, actionConv,
    Measure.map_apply measurable_action_uncurry hB,
    Measure.prod_apply_symm (measurable_action_uncurry hB)]
  exact lintegral_congr fun x ↦ actionKernel_apply' μ x hB

/-- Invariance under `actionKernel μ` is equivalent to `IsActionStationary μ ν`. -/
theorem invariant_actionKernel_iff (μ : Measure G) [SFinite μ] (ν : Measure X) [SFinite ν] :
    (actionKernel μ).Invariant ν ↔ IsActionStationary μ ν := by
  unfold Kernel.Invariant
  rw [actionKernel_comp_eq_actionConv, isActionStationary_iff]

/-- Pointwise evaluation of `(actionKernel μ).integralOp f` as an integral over `G`. -/
theorem integralOp_actionKernel_apply (μ : Measure G) [SFinite μ] {f : X → ℝ}
    (hf : Measurable f) (x : X) :
    (actionKernel μ).integralOp f x = ∫ g, f (g • x) ∂μ := by
  rw [Kernel.integralOp_apply, actionKernel_apply,
    integral_map (measurable_smul_const x).aemeasurable hf.aestronglyMeasurable]

/-- **Constant-step stationary collapse**: if `μ.map (fun g ↦ g • x) = ν₀` for every `x : X`,
then `actionConv μ ν = ν₀` for every probability measure `ν` on `X`. -/
theorem actionConv_eq_of_forall_map_eq (μ : Measure G) [SFinite μ] {ν₀ : Measure X}
    (hconst : ∀ x : X, μ.map (fun g ↦ g • x) = ν₀) (ν : Measure X) [IsProbabilityMeasure ν] :
    actionConv μ ν = ν₀ := by
  rw [← actionKernel_comp_eq_actionConv]
  ext B hB
  rw [Measure.bind_apply hB (actionKernel μ).aemeasurable]
  simp_rw [actionKernel_apply, hconst, lintegral_const, measure_univ, mul_one]

/-- If `μ.map (fun g ↦ g • x) = ν₀` for a probability measure `ν₀` and every `x : X`, then `ν₀`
is the unique `μ`-stationary probability measure on `X`. -/
theorem hasUniqueActionStationaryProb_of_const_map (μ : Measure G) [SFinite μ] {ν₀ : Measure X}
    [hν₀ : IsProbabilityMeasure ν₀] (hconst : ∀ x : X, μ.map (fun g ↦ g • x) = ν₀) :
    IsActionStationary μ ν₀ ∧ HasUniqueActionStationaryProb μ X ∧
      ∀ ν' : Measure X, IsProbabilityMeasure ν' → IsActionStationary μ ν' → ν' = ν₀ := by
  have hstat : IsActionStationary μ ν₀ := actionConv_eq_of_forall_map_eq μ hconst ν₀
  have hunique : ∀ ν' : Measure X, IsProbabilityMeasure ν' → IsActionStationary μ ν' → ν' = ν₀ :=
    fun ν' hprob hst ↦ by
      have : IsProbabilityMeasure ν' := hprob
      exact hst.symm.trans (actionConv_eq_of_forall_map_eq μ hconst ν')
  exact ⟨hstat, ⟨ν₀, hν₀, hstat, hunique⟩, hunique⟩

/-- **Doeblin minorization implies unique stationarity and uniform exponential total-variation
convergence** for the induced Markov chain on `X`. -/
theorem existsUnique_stationary_and_exp_tvDist_of_isDoeblinMinorized [Nonempty X]
    {μ : Measure G} [IsProbabilityMeasure μ] {n₀ : ℕ} {ε : ℝ} {ϕ : Measure X}
    (hD : IsDoeblinMinorized (actionKernel μ ^ n₀) ε ϕ) (hn₀ : 0 < n₀) (hε : 0 < ε) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ IsActionStationary μ ν ∧
      (∀ ν' : Measure X, IsProbabilityMeasure ν' → IsActionStationary μ ν' → ν' = ν) ∧
      ∃ C > 0, ∃ α > 0, ∀ (n : ℕ) (x : X),
        tvDist ((actionKernel μ ^ n) x) ν ≤ C * Real.exp (-α * n) := by
  obtain ⟨ν, ⟨hν_prob, hν_inv⟩, hunique⟩ := hD.existsUnique_invariant_pow hn₀ hε
  have : IsProbabilityMeasure ν := hν_prob
  have hν_stat : IsActionStationary μ ν := (invariant_actionKernel_iff μ ν).mp hν_inv
  have hunique' : ∀ ν' : Measure X, IsProbabilityMeasure ν' → IsActionStationary μ ν' → ν' = ν :=
    fun ν' hprob hst ↦ by
      have : IsProbabilityMeasure ν' := hprob
      exact hunique ν' ⟨hprob, (invariant_actionKernel_iff μ ν').mpr hst⟩
  obtain ⟨C, hC, α, hα, htv⟩ := hD.exists_exp_tvDist_pow_apply_invariant_le hn₀ hε hν_inv
  exact ⟨ν, hν_prob, hν_stat, hunique', C, hC, α, hα, htv⟩

/-- Multi-step Doeblin minorization of `actionKernel μ` implies
`HasUniqueActionStationaryProb μ X`. -/
theorem hasUniqueActionStationaryProb_of_isDoeblinMinorized [Nonempty X]
    {μ : Measure G} [IsProbabilityMeasure μ] {n₀ : ℕ} {ε : ℝ} {ϕ : Measure X}
    (hD : IsDoeblinMinorized (actionKernel μ ^ n₀) ε ϕ) (hn₀ : 0 < n₀) (hε : 0 < ε) :
    HasUniqueActionStationaryProb μ X := by
  obtain ⟨ν, hprob, hstat, hunique, _⟩ :=
    existsUnique_stationary_and_exp_tvDist_of_isDoeblinMinorized hD hn₀ hε
  exact ⟨ν, hprob, hstat, hunique⟩

section CompactFellerOperators
variable [CompactSpace X]

/-- If `f : X → ℝ` is continuous on the compact space `X`, then `(actionKernel μ).integralOp f`
is continuous on `X`. -/
@[fun_prop] theorem continuous_integralOp_actionKernel (μ : Measure G) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Continuous ((actionKernel μ).integralOp f) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  rw [funext (integralOp_actionKernel_apply μ hf.measurable)]
  exact MeasureTheory.continuous_of_dominated
    (fun x ↦ (hf.comp (continuous_id.smul continuous_const)).measurable.aestronglyMeasurable)
    (fun x ↦ .of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hM ⟨g • x, rfl⟩)
    (integrable_const M) (.of_forall fun g ↦ hf.comp (continuous_const.smul continuous_id))

/-- By induction on `n : ℕ`, `((actionKernel μ) ^ n).integralOp f` is continuous on `X` for every
continuous `f : X → ℝ`. -/
@[fun_prop]
theorem continuous_integralOp_pow_actionKernel (μ : Measure G) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (((actionKernel μ) ^ n).integralOp f) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  have hf_bdd : ∀ y : X, |f y| ≤ M := fun y ↦ hM ⟨y, rfl⟩
  induction n with
  | zero => rwa [funext ((actionKernel μ).integralOp_pow_zero hf.measurable)]
  | succ n ih =>
    rw [funext ((actionKernel μ).integralOp_pow_succ hf.measurable hf_bdd n)]
    exact continuous_integralOp_actionKernel μ ih

end CompactFellerOperators
end ActionKernelAndDoeblin

section KrylovBogoliubovAndCesaro
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

private def cesaroProb (μ : Measure G) [IsProbabilityMeasure μ] (l : ℕ) (hl : 1 ≤ l) (x : X) :
    ProbabilityMeasure X :=
  ⟨(l : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range l, (actionKernel μ ^ k) x, ⟨by
    have hl0 : (l : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [ENNReal.inv_mul_cancel hl0 (ENNReal.natCast_ne_top l)]⟩⟩

omit [T2Space X] [SecondCountableTopology X] in
private lemma integral_finset_sum_prob {ι : Type*} (s : Finset ι) (m : ι → Measure X)
    [∀ i, IsProbabilityMeasure (m i)] {f : X → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ y, f y ∂(m i) := by
  classical
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  have hint_fin (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.measurable.aestronglyMeasurable M
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM ⟨y, rfl⟩)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfin_t : IsFiniteMeasure (∑ i ∈ t, m i) := ⟨by simp [ENNReal.natCast_lt_top]⟩
    rw [Finset.sum_insert ha, integral_add_measure (hint_fin (m a)) (hint_fin _),
      Finset.sum_insert ha, ih]

omit [T2Space X] in
private lemma integral_cesaroProb (μ : Measure G) [IsProbabilityMeasure μ] (l : ℕ) (hl : 1 ≤ l)
    (x : X) {f : X → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(cesaroProb μ l hl x : Measure X) =
      (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, ((actionKernel μ ^ k).integralOp f x) := by
  change ∫ y, f y ∂((l : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range l, (actionKernel μ ^ k) x) = _
  rw [integral_smul_measure, integral_finset_sum_prob _ _ hf, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  simp_rw [Kernel.integralOp_apply]

private lemma isActionStationary_of_tendsto_cesaroProb (μ : Measure G) [IsProbabilityMeasure μ]
    {l : ℕ → ℕ} (hl1 : ∀ j, 1 ≤ l j) (hl_top : Tendsto l atTop atTop) (x : ℕ → X)
    {ν_lim : ProbabilityMeasure X}
    (htend : Tendsto (fun j ↦ cesaroProb μ (l j) (hl1 j) (x j)) atTop (𝓝 ν_lim)) :
    IsActionStationary μ (ν_lim : Measure X) := by
  rw [isActionStationary_iff]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g_cont : Continuous ((actionKernel μ).integralOp f) :=
    continuous_integralOp_actionKernel μ f.continuous
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨(actionKernel μ).integralOp f, g_cont⟩
  have hf_bdd : ∀ y : X, |f y| ≤ ‖f‖ := fun y ↦ f.norm_coe_le_norm y
  have hshift (k : ℕ) (z : X) :
      ((actionKernel μ ^ k).integralOp g z) = ((actionKernel μ ^ (k + 1)).integralOp f z) := by
    rw [show ((actionKernel μ ^ (k + 1) : Kernel X X)) =
      (actionKernel μ) ∘ₖ (actionKernel μ ^ k) by rw [show k + 1 = 1 + k by omega,
        Kernel.pow_add, pow_one]]
    exact ((actionKernel μ).integralOp_comp (actionKernel μ ^ k) f.continuous.measurable hf_bdd
      z).symm
  have hdiff_le (j : ℕ) :
      ‖∫ y, g y ∂(cesaroProb μ (l j) (hl1 j) (x j) : Measure X) -
        ∫ y, f y ∂(cesaroProb μ (l j) (hl1 j) (x j) : Measure X)‖ ≤
        (2 * ‖f‖) * (l j : ℝ)⁻¹ := by
    rw [integral_cesaroProb μ (l j) (hl1 j) (x j) g.continuous,
      integral_cesaroProb μ (l j) (hl1 j) (x j) f.continuous, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hshift]
    rw [Finset.sum_range_sub (fun k ↦ (actionKernel μ ^ k).integralOp f (x j)) (l j),
      (actionKernel μ).integralOp_pow_zero f.continuous.measurable (x j),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_comm]
    have h1 := Kernel.abs_integralOp_le (actionKernel μ ^ l j) (norm_nonneg f) hf_bdd (x j)
    have h3 : |((actionKernel μ ^ l j).integralOp f (x j)) - f (x j)| ≤ 2 * ‖f‖ := by
      linarith [abs_sub ((actionKernel μ ^ l j).integralOp f (x j)) (f (x j)), hf_bdd (x j)]
    exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hzero : Tendsto (fun j ↦ (2 * ‖f‖) * (l j : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hl_top)).const_mul (2 * ‖f‖))
  have hconv_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) f
  have hconv_g := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) g
  have hlim_eq : ∫ y, g y ∂(ν_lim : Measure X) - ∫ y, f y ∂(ν_lim : Measure X) = 0 :=
    tendsto_nhds_unique (hconv_g.sub hconv_f) (squeeze_zero_norm hdiff_le hzero)
  have hbind : ∫ y, f y ∂(actionConv μ (ν_lim : Measure X)) = ∫ y, g y ∂(ν_lim : Measure X) := by
    rw [← actionKernel_comp_eq_actionConv,
      Measure.integral_bind (actionKernel μ).aemeasurable
        (BoundedContinuousFunction.integrable _ f)]
    simp_rw [g, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      Kernel.integralOp_apply]
  linarith

/-- **Krylov–Bogoliubov existence theorem for topological semigroup actions**: every Borel
probability measure `μ` on a topological monoid `G` acting continuously on a nonempty compact
Hausdorff second-countable Borel space `X` admits at least one `μ`-stationary Borel probability
measure on `X`. -/
theorem exists_isActionStationary_of_compactSpace [Nonempty X] (μ : Measure G)
    [IsProbabilityMeasure μ] :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ IsActionStationary μ ν := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let νs : ℕ → ProbabilityMeasure X := fun n ↦ cesaroProb μ (n + 1) (by omega) x₀
  obtain ⟨ν_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ mem_univ (νs n))
  have hl_top : Tendsto (fun j ↦ φ j + 1) atTop atTop :=
    StrictMono.tendsto_atTop fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1
  exact ⟨(ν_lim : Measure X), ν_lim.prop,
    isActionStationary_of_tendsto_cesaroProb μ (fun _ ↦ by omega) hl_top (fun _ ↦ x₀) hφ_tend⟩

/-- **Uniform Cesàro convergence of Markov iterates under unique stationarity**: if `(G, X, μ)`
admits a unique `μ`-stationary probability measure `ν` on the compact Hausdorff second-countable
space `X`, then for every continuous observable `f : C(X, ℝ)`, the Cesàro averages
`(l : ℝ)⁻¹ * ∑_{k < l} ((actionKernel μ ^ k).integralOp f x)` converge uniformly in `x : X` to
`∫ y, f y ∂ν` as `l → ∞`. -/
theorem tendsto_iSup_cesaro_actionKernel_of_hasUniqueActionStationaryProb
    {μ : Measure G} [IsProbabilityMeasure μ] {ν : Measure X} [IsProbabilityMeasure ν]
    (hunique : HasUniqueActionStationaryProb μ X) (hν : IsActionStationary μ ν) (f : C(X, ℝ)) :
    Tendsto (fun l : ℕ ↦ ⨆ x : X,
      |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, ((actionKernel μ ^ k).integralOp f x)) -
        ∫ y, f y ∂ν|) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let F : ℕ → X → ℝ := fun l x ↦
    |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, ((actionKernel μ ^ k).integralOp f x)) - ∫ y, f y ∂ν|
  have hsum_cont (s : Finset ℕ) :
      Continuous (fun x : X ↦ ∑ k ∈ s, ((actionKernel μ ^ k).integralOp f x)) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k t hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (continuous_integralOp_pow_actionKernel μ f.continuous k).add ih
  have hF_cont (l : ℕ) : Continuous (F l) :=
    ((continuous_const.mul (hsum_cont (Finset.range l))).sub continuous_const).abs
  have hmax (l : ℕ) : ∃ x : X, ∀ y : X, F l y ≤ F l x := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hF_cont l).continuousOn
    exact ⟨x, fun y ↦ hx (mem_univ y)⟩
  choose xmax hxmax using hmax
  have hiSup_eq (l : ℕ) : (⨆ x : X, F l x) = F l (xmax l) :=
    le_antisymm (ciSup_le (hxmax l)) (le_ciSup (isCompact_range (hF_cont l)).bddAbove (xmax l))
  change Tendsto (fun l : ℕ ↦ ⨆ x : X, F l x) atTop (𝓝 0); simp_rw [hiSup_eq]
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε_pos, hbad⟩ := hnot
  let lseq : ℕ → ℕ := fun j ↦ Nat.recOn j (hbad 1).choose fun _ prev ↦ (hbad (prev + 1)).choose
  have hl_step (j : ℕ) : (if j = 0 then 1 else lseq (j - 1) + 1) ≤ lseq j ∧
      ε ≤ dist (F (lseq j) (xmax (lseq j))) 0 := by
    cases j with
    | zero => exact (hbad 1).choose_spec
    | succ j => exact (hbad (lseq j + 1)).choose_spec
  have hl1 (j : ℕ) : 1 ≤ lseq j := by
    induction j with
    | zero => exact (hl_step 0).1
    | succ j _ => have hlt : lseq j + 1 ≤ lseq (j + 1) := (hl_step (j + 1)).1; omega
  have hl_mono : StrictMono lseq := strictMono_nat_of_lt_succ fun j ↦ (hl_step (j + 1)).1
  have hF_ge (j : ℕ) : ε ≤ F (lseq j) (xmax (lseq j)) := by
    have hd := (hl_step j).2; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hd
  let μs : ℕ → ProbabilityMeasure X := fun j ↦ cesaroProb μ (lseq j) (hl1 j) (xmax (lseq j))
  obtain ⟨ν_lim, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.isSeqCompact (fun j ↦ mem_univ (μs j))
  have hstat_lim : IsActionStationary μ (ν_lim : Measure X) :=
    isActionStationary_of_tendsto_cesaroProb μ (fun m ↦ hl1 (ψ m))
      (hl_mono.comp hψ_mono).tendsto_atTop (fun m ↦ xmax (lseq (ψ m))) hψ_tend
  have hν_eq : (ν_lim : Measure X) = ν := hunique.eq_of_isActionStationary hstat_lim hν
  let fbcf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_tend) fbcf
  have hrew_m (m : ℕ) : |∫ y, fbcf y ∂(μs (ψ m) : Measure X) - ∫ y, f y ∂ν| =
      F (lseq (ψ m)) (xmax (lseq (ψ m))) := by
    change |∫ y, f y ∂(cesaroProb μ (lseq (ψ m)) (hl1 (ψ m)) (xmax (lseq (ψ m))) : Measure X) -
      ∫ y, f y ∂ν| = _
    rw [integral_cesaroProb μ (lseq (ψ m)) (hl1 (ψ m)) (xmax (lseq (ψ m))) f.continuous]
  have hlim0 : Tendsto (fun m ↦ F (lseq (ψ m)) (xmax (lseq (ψ m)))) atTop (𝓝 0) := by
    have h1 := (hconv.sub (tendsto_const_nhds (x := ∫ y, f y ∂ν))).abs
    have h2 : |∫ y, fbcf y ∂(ν_lim : Measure X) - ∫ y, f y ∂ν| = 0 := by
      rw [hν_eq]; change |∫ y, f y ∂ν - ∫ y, f y ∂ν| = 0; simp
    rw [h2] at h1; exact h1.congr hrew_m
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε_pos
  have hlt := hM₀ M₀ le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
  linarith [hF_ge (ψ M₀)]

end KrylovBogoliubovAndCesaro

section MeynTweedieDoeblinEquivalence

private lemma rnDeriv_goodSet_measure_ge {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {Q : Kernel E E} [IsMarkovKernel Q]
    {π : Measure E} [IsProbabilityMeasure π] (htv : ∀ x : E, tvDist (Q x) π ≤ 1 / 4) (x : E) :
    ENNReal.ofReal (3 / 4 : ℝ) ≤
      π {y : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ Q.rnDeriv (Kernel.const E π) x y} := by
  let η : Kernel E E := Kernel.const E π; let q : E → E → ℝ≥0∞ := Q.rnDeriv η
  have hq_meas : Measurable (Function.uncurry q) := Q.measurable_rnDeriv η
  have hπ_le_Q {A : Set E} (hA : MeasurableSet A) :
      π A ≤ Q x A + ENNReal.ofReal (1 / 8 : ℝ) := by
    have hetv : etvDist (Q x) π ≤ 2 * ENNReal.ofReal (1 / 8 : ℝ) := by
      have h1 : etvDist (Q x) π ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ofReal_tvDist]; exact ENNReal.ofReal_le_ofReal (htv x)
      have h2 : ENNReal.ofReal (1 / 4 : ℝ) = 2 * ENNReal.ofReal (1 / 8 : ℝ) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      exact h2 ▸ h1
    have hcompl : Q x Aᶜ ≤ π Aᶜ + ENNReal.ofReal (1 / 8 : ℝ) :=
      (etvDist_le_two_mul_iff (by simp)).mp hetv Aᶜ hA.compl
    have hsumQ : Q x A + Q x Aᶜ = 1 := (measure_add_measure_compl hA).trans measure_univ
    have hsumπ : π A + π Aᶜ = 1 := (measure_add_measure_compl hA).trans measure_univ
    have hadd : π A + 1 ≤ (Q x A + ENNReal.ofReal (1 / 8 : ℝ)) + 1 := calc
      π A + 1 = Q x A + (π A + Q x Aᶜ) := by rw [← hsumQ]; ac_rfl
      _ ≤ Q x A + (π A + (π Aᶜ + ENNReal.ofReal (1 / 8 : ℝ))) := by gcongr
      _ = (Q x A + ENNReal.ofReal (1 / 8 : ℝ)) + 1 := by
        rw [show π A + (π Aᶜ + ENNReal.ofReal (1 / 8 : ℝ)) =
          (π A + π Aᶜ) + ENNReal.ofReal (1 / 8 : ℝ) by ac_rfl, hsumπ]; ac_rfl
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hadd
  let Sx : Set E := {y : E | q x y < ENNReal.ofReal (1 / 2 : ℝ)}
  let Nx : Set E := Kernel.mutuallySingularSetSlice Q η x
  have hSx_meas : MeasurableSet Sx :=
    measurableSet_lt (Q.measurable_rnDeriv_right η x) measurable_const
  have hNx_meas : MeasurableSet Nx := Kernel.measurableSet_mutuallySingularSetSlice Q η x
  have hNx_zero : π Nx = 0 := Kernel.measure_mutuallySingularSetSlice Q η x
  let Ax : Set E := Sx \ Nx; have hAx_meas : MeasurableSet Ax := hSx_meas.diff hNx_meas
  have hQ_Ax : Q x Ax ≤ ENNReal.ofReal (1 / 2 : ℝ) * π Sx := by
    have hwd : Kernel.withDensity η q x Ax = Q x Ax :=
      Kernel.withDensity_rnDeriv_of_subset_compl_mutuallySingularSetSlice hAx_meas fun _ hy ↦ hy.2
    rw [← hwd, Kernel.withDensity_apply' η hq_meas x Ax, Kernel.const_apply]
    calc
      ∫⁻ y in Ax, q x y ∂π ≤ ∫⁻ _ in Ax, ENNReal.ofReal (1 / 2 : ℝ) ∂π :=
        setLIntegral_mono' hAx_meas fun _ hy ↦ hy.1.le
      _ = ENNReal.ofReal (1 / 2 : ℝ) * π Ax := by simp
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * π Sx := by gcongr; exact sdiff_subset
  have hπ_Sx_eq : π Sx = π Ax := le_antisymm
    ((measure_mono fun y hy ↦ by by_cases h : y ∈ Nx <;> simp [Ax, hy, h]).trans
      ((measure_union_le Ax Nx).trans_eq (by rw [hNx_zero, add_zero])))
    (measure_mono sdiff_subset)
  have hSx_le : π Sx ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hbound : π Sx ≤ ENNReal.ofReal (1 / 2 : ℝ) * π Sx + ENNReal.ofReal (1 / 8 : ℝ) :=
      hπ_Sx_eq.trans_le ((hπ_le_Q hAx_meas).trans (add_le_add hQ_Ax le_rfl))
    have hc1 : 2 * ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hc2 : 2 * ENNReal.ofReal (1 / 8 : ℝ) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have h2 : π Sx + π Sx ≤ ENNReal.ofReal (1 / 4 : ℝ) + π Sx := calc
      π Sx + π Sx = 2 * π Sx := (two_mul _).symm
      _ ≤ 2 * (ENNReal.ofReal (1 / 2 : ℝ) * π Sx + ENNReal.ofReal (1 / 8 : ℝ)) := by gcongr
      _ = (2 * ENNReal.ofReal (1 / 2 : ℝ)) * π Sx + 2 * ENNReal.ofReal (1 / 8 : ℝ) := by
        rw [mul_add, mul_assoc]
      _ = ENNReal.ofReal (1 / 4 : ℝ) + π Sx := by rw [hc1, one_mul, hc2, add_comm]
    exact (ENNReal.add_le_add_iff_right (measure_ne_top π Sx)).mp h2
  have hcompl_eq : Sxᶜ = {y : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ q x y} := by ext y; simp [Sx]
  rw [← hcompl_eq]
  have h1 : ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) ≤
      π Sxᶜ + ENNReal.ofReal (1 / 4 : ℝ) := by
    have hsum : ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hsum, ← (measure_add_measure_compl hSx_meas (μ := π)).trans measure_univ, add_comm (π Sx)]
    gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1

/-- **Meyn–Tweedie converse to Doeblin's theorem**: on a countably generated measurable space `E`,
if a Markov kernel `κ : Kernel E E` converges in total variation to a probability measure `π` at a
uniform exponential rate `tvDist ((κ ^ n) x) π ≤ C * Real.exp (-α * n)` (`C > 0`, `α > 0`,
`n ≥ 1`), then some positive iterate `κ ^ n₀` (`n₀ ≥ 1`) satisfies global Doeblin minorization
`IsDoeblinMinorized (κ ^ n₀) δ ϕ` with `δ > 0`. -/
theorem isDoeblinMinorized_pow_of_exp_tvDist {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π]
    (hexp : ∃ C > 0, ∃ α > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : E,
      tvDist ((κ ^ n) x) π ≤ C * Real.exp (-α * n)) :
    ∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure E, IsDoeblinMinorized (κ ^ n₀) δ ϕ := by
  obtain ⟨C, hC_pos, α, hα_pos, htv_exp⟩ := hexp
  have htend0 : Tendsto (fun n : ℕ ↦ C * Real.exp (-α * (n : ℝ))) atTop (𝓝 0) := by
    have hpow_eq (n : ℕ) : C * Real.exp (-α * (n : ℝ)) = C * (Real.exp (-α)) ^ n := by
      rw [mul_comm (-α), Real.exp_natCast_mul]
    simp_rw [hpow_eq]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos))).const_mul C
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend0) (1 / 4 : ℝ) (by norm_num)
  let m : ℕ := max M₀ 1; have hm1 : 1 ≤ m := le_max_right M₀ 1
  have htv_m (x : E) : tvDist ((κ ^ m) x) π ≤ 1 / 4 := by
    have hlt := hM₀ m (le_max_left M₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hC_pos (Real.exp_pos _))] at hlt
    exact (htv_exp m hm1 x).trans hlt.le
  let Q : Kernel E E := κ ^ m; let η : Kernel E E := Kernel.const E π
  let q : E → E → ℝ≥0∞ := Q.rnDeriv η
  have hq_meas : Measurable (Function.uncurry q) := Q.measurable_rnDeriv η
  have hG_ge (x : E) :
      ENNReal.ofReal (3 / 4 : ℝ) ≤ π {y : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ q x y} :=
    rnDeriv_goodSet_measure_ge htv_m x
  let Mset : Set (E × E) := {p : E × E | ENNReal.ofReal (1 / 2 : ℝ) ≤ q p.1 p.2}
  have hM_meas : MeasurableSet Mset := measurableSet_le measurable_const hq_meas
  let g : E → ℝ≥0∞ := fun y ↦ π {z : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ q z y}
  have hg_meas : Measurable g := measurable_measure_prodMk_right hM_meas
  have hlint_g : ENNReal.ofReal (3 / 4 : ℝ) ≤ ∫⁻ y, g y ∂π := by
    have hfub : ∫⁻ y, g y ∂π = ∫⁻ z, π {y : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ q z y} ∂π :=
      (Measure.prod_apply_symm hM_meas).symm.trans (Measure.prod_apply hM_meas)
    rw [hfub]; exact (by simp : ENNReal.ofReal (3 / 4 : ℝ) =
      ∫⁻ _ : E, ENNReal.ofReal (3 / 4 : ℝ) ∂π).trans_le (lintegral_mono hG_ge)
  let Cset : Set E := {y : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ g y}
  have hC_meas : MeasurableSet Cset := measurableSet_le measurable_const hg_meas
  have hC_ge : ENNReal.ofReal (1 / 4 : ℝ) ≤ π Cset := by
    have hsplit : ∫⁻ y, g y ∂π ≤ π Cset + ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← lintegral_add_compl g hC_meas]
      have hle1 : ∫⁻ y in Cset, g y ∂π ≤ π Cset :=
        (setLIntegral_mono' hC_meas fun _ _ ↦ prob_le_one).trans_eq (by simp)
      have hle2 : ∫⁻ y in Csetᶜ, g y ∂π ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
        refine (setLIntegral_mono' hC_meas.compl fun _ hy ↦ le_of_not_ge hy).trans ?_
        simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter]
        exact mul_le_of_le_one_right' prob_le_one
      exact add_le_add hle1 hle2
    have hc : ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) =
        ENNReal.ofReal (3 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (hc.trans_le (hlint_g.trans hsplit))
  have hconv_lb (x : E) {y : E} (hy : y ∈ Cset) :
      ENNReal.ofReal (1 / 16 : ℝ) ≤ ∫⁻ z, q x z * q z y ∂π := by
    let Gx : Set E := {z : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ q x z}
    let Hy : Set E := {z : E | ENNReal.ofReal (1 / 2 : ℝ) ≤ q z y}
    have hGx_meas : MeasurableSet Gx :=
      measurableSet_le measurable_const (Q.measurable_rnDeriv_right η x)
    have hHy_meas : MeasurableSet Hy :=
      measurableSet_le measurable_const (hq_meas.comp (measurable_id.prodMk measurable_const))
    have h_inter : ENNReal.ofReal (1 / 4 : ℝ) ≤ π (Gx ∩ Hy) := by
      have hc : (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 4 : ℝ) =
          ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have h54 : (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 4 : ℝ) ≤ 1 + π (Gx ∩ Hy) :=
        hc.trans_le ((add_le_add (hG_ge x) hy).trans
          ((measure_union_add_inter Gx hHy_meas).symm.trans_le (by gcongr; exact prob_le_one)))
      exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h54
    have hmul_c : ENNReal.ofReal (1 / 16 : ℝ) =
        ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hmul_h : ENNReal.ofReal (1 / 4 : ℝ) =
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    calc
      ENNReal.ofReal (1 / 16 : ℝ) ≤ ENNReal.ofReal (1 / 4 : ℝ) * π (Gx ∩ Hy) :=
        hmul_c.trans_le (by gcongr)
      _ = ∫⁻ _ in Gx ∩ Hy, ENNReal.ofReal (1 / 4 : ℝ) ∂π := by simp
      _ ≤ ∫⁻ z in Gx ∩ Hy, q x z * q z y ∂π :=
        setLIntegral_mono' (hGx_meas.inter hHy_meas) fun _ hz ↦
          hmul_h.trans_le (mul_le_mul' hz.1 hz.2)
      _ ≤ ∫⁻ z, q x z * q z y ∂π := setLIntegral_le_lintegral _ _
  have hC_ne0 : π Cset ≠ 0 := ((ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hC_ge).ne'
  have hC_top : π Cset ≠ ∞ := measure_ne_top π Cset
  let ϕ : Measure E := (π Cset)⁻¹ • π.restrict Cset
  have hϕ_prob : IsProbabilityMeasure ϕ :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hC_ne0 hC_top]⟩
  let δ : ℝ := (π Cset).toReal / 16
  have hδ_pos : 0 < δ := div_pos (ENNReal.toReal_pos hC_ne0 hC_top) (by norm_num)
  refine ⟨2 * m, by omega, δ, hδ_pos, ϕ, isDoeblinMinorized_iff.mpr ⟨hδ_pos.le, hϕ_prob, ?_⟩⟩
  intro x B hB; rw [show (κ ^ (2 * m) : Kernel E E) = Q ∘ₖ Q by rw [two_mul, Kernel.pow_add],
    Kernel.comp_apply' Q Q x hB]
  have hstep1 : ∫⁻ z, (∫⁻ y in B, q z y ∂π) ∂(π.withDensity (q x)) ≤ ∫⁻ z, Q z B ∂(Q x) := by
    have hle_x : π.withDensity (q x) ≤ Q x := by
      rw [← Kernel.const_apply π x, ← Kernel.withDensity_apply η hq_meas x]
      exact Kernel.withDensity_rnDeriv_le Q η x
    have hle_z (z : E) : ∫⁻ y in B, q z y ∂π ≤ Q z B := by
      have hz := Kernel.withDensity_rnDeriv_le Q η z B
      rwa [Kernel.withDensity_apply' η hq_meas z B, Kernel.const_apply] at hz
    exact (lintegral_mono hle_z).trans (lintegral_mono' hle_x le_rfl)
  have hstep2 : ∫⁻ z, (∫⁻ y in B, q z y ∂π) ∂(π.withDensity (q x)) =
      ∫⁻ y in B, (∫⁻ z, q x z * q z y ∂π) ∂π := by
    have hqx_meas : Measurable (q x) := Q.measurable_rnDeriv_right η x
    have hinner_meas : Measurable (fun z : E ↦ ∫⁻ y in B, q z y ∂π) :=
      hq_meas.lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ hqx_meas hinner_meas]
    have hmul (z : E) : q x z * (∫⁻ y in B, q z y ∂π) = ∫⁻ y in B, q x z * q z y ∂π :=
      (lintegral_const_mul (q x z) (Q.measurable_rnDeriv_right η z)).symm
    simp_rw [Pi.mul_apply, hmul]
    exact lintegral_lintegral_swap ((hqx_meas.comp measurable_fst).mul hq_meas).aemeasurable
  have hlhs : ENNReal.ofReal δ * ϕ B = ENNReal.ofReal (1 / 16 : ℝ) * π (B ∩ Cset) := by
    rw [show δ = (1 / 16 : ℝ) * (π Cset).toReal by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hC_top, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
      mul_assoc, ← mul_assoc (π Cset), ENNReal.mul_inv_cancel hC_ne0 hC_top, one_mul]
  rw [hlhs]; refine ((by simp : ENNReal.ofReal (1 / 16 : ℝ) * π (B ∩ Cset) =
      ∫⁻ _ in B ∩ Cset, ENNReal.ofReal (1 / 16 : ℝ) ∂π).trans_le ?_).trans (hstep2.symm ▸ hstep1)
  exact (setLIntegral_mono' (hB.inter hC_meas) fun y hy ↦ hconv_lb x hy.2).trans
    (lintegral_mono_set inter_subset_left)

/-- **Meyn–Tweedie uniform ergodicity theorem (biconditional Doeblin equivalence)**: on a
countably generated measurable space `E`, a Markov kernel `κ : Kernel E E` admits a positive
iterate `κ ^ n₀` (`n₀ ≥ 1`) satisfying global Doeblin minorization with positive weight `δ > 0`
if and only if `κ` admits an invariant probability measure `π` toward which `(κ ^ n) x` converges
in total variation at a uniform exponential rate. -/
theorem exists_isDoeblinMinorized_pow_iff {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] (κ : Kernel E E) [IsMarkovKernel κ] :
    (∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure E, IsDoeblinMinorized (κ ^ n₀) δ ϕ) ↔
      ∃ π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π ∧
        ∃ C > 0, ∃ α > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : E,
          tvDist ((κ ^ n) x) π ≤ C * Real.exp (-α * n) := by
  refine ⟨fun ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩ ↦ ?_, fun ⟨π, hπ_prob, _, hexp⟩ ↦ ?_⟩
  · have hϕ_prob : IsProbabilityMeasure ϕ := hD.isProbabilityMeasure
    have : Nonempty E := nonempty_of_isProbabilityMeasure ϕ
    obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, _⟩ := hD.existsUnique_invariant_pow (by omega) hδ
    have : IsProbabilityMeasure π := hπ_prob
    obtain ⟨C, hC, α, hα, htv⟩ :=
      hD.exists_exp_tvDist_pow_apply_invariant_le (by omega) hδ hπ_inv
    exact ⟨π, hπ_prob, hπ_inv, C, hC, α, hα, fun n _ x ↦ htv n x⟩
  · have : IsProbabilityMeasure π := hπ_prob; exact isDoeblinMinorized_pow_of_exp_tvDist hexp

end MeynTweedieDoeblinEquivalence

/-! ### 2. Prefix Products, Walk Trajectories, and Continuous Additive Cocycles -/

section PrefixProductsAndCocycles
variable {G X : Type*}

/-- **Left prefix product** `S_l(ω) = ω_{l-1} ⋯ ω_0` of a sequence `ω : ℕ → G` in a monoid `G`. -/
def prefixProd [Monoid G] (ω : ℕ → G) : ℕ → G
  | 0 => 1
  | l + 1 => ω l * prefixProd ω l

@[simp, grind =] theorem prefixProd_zero [Monoid G] (ω : ℕ → G) : prefixProd ω 0 = 1 := rfl

@[simp, grind =] theorem prefixProd_succ [Monoid G] (ω : ℕ → G) (l : ℕ) :
    prefixProd ω (l + 1) = ω l * prefixProd ω l := rfl

/-- Single-step evaluation `prefixProd ω 1 = ω 0`. -/
theorem prefixProd_one [Monoid G] (ω : ℕ → G) : prefixProd ω 1 = ω 0 := mul_one (ω 0)

/-- **Walk trajectory** `X_l(ω, x₀)` on `X` driven by `ω : ℕ → G` from initial state `x₀ : X`. -/
def walkTrajectory [SMul G X] (ω : ℕ → G) (x₀ : X) : ℕ → X
  | 0 => x₀
  | l + 1 => ω l • walkTrajectory ω x₀ l

@[simp, grind =] theorem walkTrajectory_zero [SMul G X] (ω : ℕ → G) (x₀ : X) :
    walkTrajectory ω x₀ 0 = x₀ := rfl

@[simp, grind =] theorem walkTrajectory_succ [SMul G X] (ω : ℕ → G) (x₀ : X) (l : ℕ) :
    walkTrajectory ω x₀ (l + 1) = ω l • walkTrajectory ω x₀ l := rfl

/-- For a monoid action `MulAction G X`, `walkTrajectory ω x₀ l = prefixProd ω l • x₀`. -/
theorem walkTrajectory_eq_prefixProd_smul [Monoid G] [MulAction G X] (ω : ℕ → G) (x₀ : X)
    (l : ℕ) : walkTrajectory ω x₀ l = prefixProd ω l • x₀ := by
  induction l with
  | zero => simp [one_smul]
  | succ l ih => rw [walkTrajectory_succ, ih, prefixProd_succ, mul_smul]

/-- Cylinder measurability of `ω ↦ walkTrajectory ω x₀ l` when `X` is second-countable. -/
@[fun_prop] theorem measurable_walkTrajectory [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [SMul G X] [ContinuousSMul G X] (x₀ : X) (l : ℕ) :
    Measurable (fun ω : ℕ → G ↦ walkTrajectory ω x₀ l) := by
  induction l with
  | zero => exact measurable_const
  | succ l ih => exact measurable_action_uncurry.comp ((measurable_pi_apply l).prodMk ih)

/-- **Continuous additive cocycle** `c : G → X → ℝ` over a monoid action of `G` on `X`: `c` is
jointly continuous on `G × X` and satisfies `c (g₁ * g₂) x = c g₁ (g₂ • x) + c g₂ x`. -/
structure IsAdditiveCocycle [Mul G] [SMul G X] [TopologicalSpace G] [TopologicalSpace X]
    (c : G → X → ℝ) : Prop where
  /-- Joint continuity of `(g, x) ↦ c g x` on `G × X`. -/
  continuous_uncurry : Continuous (Function.uncurry c)
  /-- Additive cocycle identity `c (g₁ * g₂) x = c g₁ (g₂ • x) + c g₂ x`. -/
  map_mul : ∀ (g₁ g₂ : G) (x : X), c (g₁ * g₂) x = c g₁ (g₂ • x) + c g₂ x

/-- **Cocycle supremum norm** `c_sup(g) = ⨆ x : X, |c g x|`. -/
def cocycleSupNorm (c : G → X → ℝ) (g : G) : ℝ := ⨆ x : X, |c g x|

theorem cocycleSupNorm_def (c : G → X → ℝ) (g : G) : cocycleSupNorm c g = ⨆ x : X, |c g x| := rfl

/-- **One-step cocycle average** `c̄_μ(x) = ∫ g, c g x ∂μ`. -/
def cocycleAverage [MeasurableSpace G] (μ : Measure G) (c : G → X → ℝ) (x : X) : ℝ :=
  ∫ g, c g x ∂μ

theorem cocycleAverage_def [MeasurableSpace G] (μ : Measure G) (c : G → X → ℝ) (x : X) :
    cocycleAverage μ c x = ∫ g, c g x ∂μ := rfl

/-- **Stationary Lyapunov exponent** `λ(μ, ν, c) = ∫ x, (∫ g, c g x ∂μ) ∂ν`. -/
def cocycleLyapunovExponent [MeasurableSpace G] [MeasurableSpace X] (μ : Measure G)
    (ν : Measure X) (c : G → X → ℝ) : ℝ := ∫ x, cocycleAverage μ c x ∂ν

theorem cocycleLyapunovExponent_def [MeasurableSpace G] [MeasurableSpace X] (μ : Measure G)
    (ν : Measure X) (c : G → X → ℝ) :
    cocycleLyapunovExponent μ ν c = ∫ x, cocycleAverage μ c x ∂ν := rfl

namespace IsAdditiveCocycle
section BasicProperties
variable [Monoid G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X] {c : G → X → ℝ}

/-- For a continuous additive cocycle `c`, `x ↦ c g x` is continuous for every `g : G`. -/
theorem continuous_right (hc : IsAdditiveCocycle c) (g : G) : Continuous (c g) :=
  hc.continuous_uncurry.comp (continuous_const.prodMk continuous_id)

/-- For a continuous additive cocycle `c`, `g ↦ c g x` is continuous for every `x : X`. -/
theorem continuous_left (hc : IsAdditiveCocycle c) (x : X) : Continuous (fun g ↦ c g x) :=
  hc.continuous_uncurry.comp (continuous_id.prodMk continuous_const)

/-- Every continuous additive cocycle vanishes at the identity `1 : G`: `c 1 x = 0`. -/
theorem map_one (hc : IsAdditiveCocycle c) (x : X) : c 1 x = 0 := by
  have h := hc.map_mul 1 1 x; rw [one_mul, one_smul] at h; linarith

/-- **Cocycle telescoping identity** along a trajectory:
`c (prefixProd ω l) x₀ = ∑ k ∈ Finset.range l, c (ω k) (walkTrajectory ω x₀ k)`. -/
theorem prefixProd_eq_sum (hc : IsAdditiveCocycle c) (ω : ℕ → G) (x₀ : X) (l : ℕ) :
    c (prefixProd ω l) x₀ = ∑ k ∈ Finset.range l, c (ω k) (walkTrajectory ω x₀ k) := by
  induction l with
  | zero => simp [hc.map_one]
  | succ l ih => rw [prefixProd_succ, hc.map_mul, ← walkTrajectory_eq_prefixProd_smul, ih,
      Finset.sum_range_succ, add_comm]

/-- Joint Borel measurability of `Function.uncurry c` when `X` is second-countable. -/
theorem measurable_uncurry [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (hc : IsAdditiveCocycle c) :
    Measurable (Function.uncurry c) := hc.continuous_uncurry.measurable

/-- Cylinder measurability of `ω ↦ c (prefixProd ω l) x₀` when `X` is second-countable. -/
theorem measurable_comp_prefixProd [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X] (hc : IsAdditiveCocycle c)
    (x₀ : X) (l : ℕ) : Measurable (fun ω : ℕ → G ↦ c (prefixProd ω l) x₀) := by
  simp_rw [hc.prefixProd_eq_sum _ x₀ l]
  exact Finset.measurable_sum _ fun k _ ↦
    hc.measurable_uncurry.comp ((measurable_pi_apply k).prodMk (measurable_walkTrajectory x₀ k))

/-- On a nonempty space `X`, `cocycleSupNorm c 1 = 0`. -/
@[simp] theorem cocycleSupNorm_one [Nonempty X] (hc : IsAdditiveCocycle c) :
    cocycleSupNorm c 1 = 0 := by simp [cocycleSupNorm, hc.map_one]

section CompactStateSpace
variable [CompactSpace X]

/-- On a compact space `X`, `x ↦ |c g x|` is bounded above for every `g : G`. -/
theorem bddAbove_range_abs (hc : IsAdditiveCocycle c) (g : G) :
    BddAbove (range fun x : X ↦ |c g x|) := (isCompact_range (hc.continuous_right g).abs).bddAbove

/-- Pointwise domination `|c g x| ≤ cocycleSupNorm c g` on a compact space `X`. -/
theorem abs_apply_le_cocycleSupNorm (hc : IsAdditiveCocycle c) (g : G) (x : X) :
    |c g x| ≤ cocycleSupNorm c g := le_ciSup (hc.bddAbove_range_abs g) x

/-- Upper bound characterization `cocycleSupNorm c g ≤ M` on a nonempty compact space. -/
theorem cocycleSupNorm_le_iff [Nonempty X] (hc : IsAdditiveCocycle c) {g : G} {M : ℝ} :
    cocycleSupNorm c g ≤ M ↔ ∀ x : X, |c g x| ≤ M :=
  ⟨fun h x ↦ (hc.abs_apply_le_cocycleSupNorm g x).trans h, fun h ↦ ciSup_le h⟩

/-- On a nonempty compact space `X`, `0 ≤ cocycleSupNorm c g`. -/
theorem cocycleSupNorm_nonneg [Nonempty X] (hc : IsAdditiveCocycle c) (g : G) :
    0 ≤ cocycleSupNorm c g := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; exact (abs_nonneg _).trans (hc.abs_apply_le_cocycleSupNorm g x₀)

/-- **Subadditivity of `cocycleSupNorm`**:
`cocycleSupNorm c (g₁ * g₂) ≤ cocycleSupNorm c g₁ + cocycleSupNorm c g₂`. -/
theorem cocycleSupNorm_mul_le [Nonempty X] (hc : IsAdditiveCocycle c) (g₁ g₂ : G) :
    cocycleSupNorm c (g₁ * g₂) ≤ cocycleSupNorm c g₁ + cocycleSupNorm c g₂ :=
  ciSup_le fun x ↦ (hc.map_mul g₁ g₂ x).symm ▸ (abs_add_le _ _).trans (add_le_add
    (hc.abs_apply_le_cocycleSupNorm g₁ (g₂ • x)) (hc.abs_apply_le_cocycleSupNorm g₂ x))

/-- Pointwise bound on `|c (prefixProd ω l) x|` by the sum of `cocycleSupNorm c (ω k)`. -/
theorem abs_prefixProd_le_sum_cocycleSupNorm (hc : IsAdditiveCocycle c) (ω : ℕ → G) (x : X)
    (l : ℕ) : |c (prefixProd ω l) x| ≤ ∑ k ∈ Finset.range l, cocycleSupNorm c (ω k) := by
  rw [hc.prefixProd_eq_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ hc.abs_apply_le_cocycleSupNorm (ω k) (walkTrajectory ω x k))

/-- Integrability of `cocycleSupNorm c` implies integrability of `g ↦ c g x` for all `x : X`. -/
theorem integrable_apply_of_integrable_cocycleSupNorm [MeasurableSpace G] [BorelSpace G]
    (hc : IsAdditiveCocycle c) {μ : Measure G} (hint : Integrable (cocycleSupNorm c) μ) (x : X) :
    Integrable (fun g ↦ c g x) μ :=
  hint.mono' (hc.continuous_left x).measurable.aestronglyMeasurable
    (.of_forall fun g ↦ by simpa only [Real.norm_eq_abs] using hc.abs_apply_le_cocycleSupNorm g x)

/-- Uniform bound `|cocycleAverage μ c x| ≤ ∫ g, cocycleSupNorm c g ∂μ`. -/
theorem abs_cocycleAverage_le [MeasurableSpace G] [BorelSpace G]
    (hc : IsAdditiveCocycle c) {μ : Measure G} (hint : Integrable (cocycleSupNorm c) μ) (x : X) :
    |cocycleAverage μ c x| ≤ ∫ g, cocycleSupNorm c g ∂μ := by
  rw [cocycleAverage]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hc.integrable_apply_of_integrable_cocycleSupNorm hint x).abs hint
      fun g ↦ hc.abs_apply_le_cocycleSupNorm g x)

/-- **Continuity of `cocycleAverage μ c`** on a compact first-countable space `X`. -/
@[fun_prop] theorem continuous_cocycleAverage [MeasurableSpace G] [BorelSpace G]
    [FirstCountableTopology X] (hc : IsAdditiveCocycle c) {μ : Measure G}
    (hint : Integrable (cocycleSupNorm c) μ) : Continuous (cocycleAverage μ c) :=
  MeasureTheory.continuous_of_dominated
    (fun x ↦ (hc.continuous_left x).measurable.aestronglyMeasurable)
    (fun x ↦ .of_forall fun g ↦ by
      simpa only [Real.norm_eq_abs] using hc.abs_apply_le_cocycleSupNorm g x)
    hint (.of_forall fun g ↦ hc.continuous_right g)

end CompactStateSpace
end BasicProperties
end IsAdditiveCocycle
end PrefixProductsAndCocycles

/-! ### 3. Constant Drift, Cohomological Centerability, and Doeblin Poisson Equation -/

section CenterabilityAndPoisson
variable {G X : Type*}

/-- A cocycle `c : G → X → ℝ` **has constant drift `lam` under `μ`** (`HasConstantDrift μ c lam`)
if `cocycleAverage μ c x = lam` for every `x : X`. -/
def HasConstantDrift [MeasurableSpace G] (μ : Measure G) (c : G → X → ℝ) (lam : ℝ) : Prop :=
  ∀ x : X, cocycleAverage μ c x = lam

theorem hasConstantDrift_def [MeasurableSpace G] (μ : Measure G) (c : G → X → ℝ) (lam : ℝ) :
    HasConstantDrift μ c lam = (∀ x : X, cocycleAverage μ c x = lam) := rfl

@[simp, grind =] theorem hasConstantDrift_iff [MeasurableSpace G] {μ : Measure G} {c : G → X → ℝ}
    {lam : ℝ} : HasConstantDrift μ c lam ↔ ∀ x : X, cocycleAverage μ c x = lam := Iff.rfl

/-- Under `HasConstantDrift μ c lam`, `cocycleLyapunovExponent μ ν c = lam`. -/
theorem HasConstantDrift.cocycleLyapunovExponent_eq [MeasurableSpace G] [MeasurableSpace X]
    {μ : Measure G} {c : G → X → ℝ} {lam : ℝ} (h : HasConstantDrift μ c lam)
    (ν : Measure X) [IsProbabilityMeasure ν] : cocycleLyapunovExponent μ ν c = lam := by
  rw [cocycleLyapunovExponent, funext h, integral_const, probReal_univ, one_smul]

/-- **Coboundary shift** `c_ψ(g, x) = c g x - ψ x + ψ (g • x)` of `c` by `ψ : C(X, ℝ)`. -/
def cocycleCoboundaryShift [TopologicalSpace X] [SMul G X] (c : G → X → ℝ) (ψ : C(X, ℝ))
    (g : G) (x : X) : ℝ := c g x - ψ x + ψ (g • x)

@[simp, grind =] theorem cocycleCoboundaryShift_apply [TopologicalSpace X] [SMul G X]
    (c : G → X → ℝ) (ψ : C(X, ℝ)) (g : G) (x : X) :
    cocycleCoboundaryShift c ψ g x = c g x - ψ x + ψ (g • x) := rfl

/-- A continuous additive cocycle `c` is **centerable with average `lam` under `μ`**
(`IsCenterableWith μ c lam`) if there exist a continuous additive cocycle `c₀ : G → X → ℝ` with
constant drift `lam` under `μ` and `ψ : C(X, ℝ)` such that `c g x = c₀ g x + ψ x - ψ (g • x)`. -/
def IsCenterableWith [MeasurableSpace G] [Mul G] [SMul G X] [TopologicalSpace G]
    [TopologicalSpace X] (μ : Measure G) (c : G → X → ℝ) (lam : ℝ) : Prop :=
  ∃ (c₀ : G → X → ℝ) (ψ : C(X, ℝ)),
    IsAdditiveCocycle c₀ ∧ HasConstantDrift μ c₀ lam ∧
      ∀ (g : G) (x : X), c g x = c₀ g x + ψ x - ψ (g • x)

theorem isCenterableWith_def [MeasurableSpace G] [Mul G] [SMul G X] [TopologicalSpace G]
    [TopologicalSpace X] (μ : Measure G) (c : G → X → ℝ) (lam : ℝ) :
    IsCenterableWith μ c lam =
      (∃ (c₀ : G → X → ℝ) (ψ : C(X, ℝ)),
        IsAdditiveCocycle c₀ ∧ HasConstantDrift μ c₀ lam ∧
          ∀ (g : G) (x : X), c g x = c₀ g x + ψ x - ψ (g • x)) := rfl

@[simp, grind =] theorem isCenterableWith_iff [MeasurableSpace G] [Mul G] [SMul G X]
    [TopologicalSpace G] [TopologicalSpace X] {μ : Measure G} {c : G → X → ℝ} {lam : ℝ} :
    IsCenterableWith μ c lam ↔
      ∃ (c₀ : G → X → ℝ) (ψ : C(X, ℝ)),
        IsAdditiveCocycle c₀ ∧ HasConstantDrift μ c₀ lam ∧
          ∀ (g : G) (x : X), c g x = c₀ g x + ψ x - ψ (g • x) := Iff.rfl

/-- Every continuous additive cocycle with constant drift `lam` satisfies `IsCenterableWith`. -/
theorem HasConstantDrift.isCenterableWith [MeasurableSpace G] [Mul G] [SMul G X]
    [TopologicalSpace G] [TopologicalSpace X] {μ : Measure G} {c : G → X → ℝ} {lam : ℝ}
    (hc : IsAdditiveCocycle c) (hdrift : HasConstantDrift μ c lam) :
    IsCenterableWith μ c lam := ⟨c, 0, hc, hdrift, fun _ _ ↦ by simp⟩

/-- Shifting a continuous additive cocycle `c` by `ψ : C(X, ℝ)` yields a continuous additive
cocycle `cocycleCoboundaryShift c ψ`. -/
theorem IsAdditiveCocycle.coboundaryShift [Monoid G] [MulAction G X] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousSMul G X] {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (ψ : C(X, ℝ)) : IsAdditiveCocycle (cocycleCoboundaryShift c ψ) where
  continuous_uncurry :=
    (hc.continuous_uncurry.sub (ψ.continuous.comp continuous_snd)).add
      (ψ.continuous.comp continuous_smul)
  map_mul g₁ g₂ x := by simp only [cocycleCoboundaryShift_apply, hc.map_mul, mul_smul]; ring

/-- Telescoping of `cocycleCoboundaryShift c ψ` along `prefixProd ω l`. -/
theorem cocycleCoboundaryShift_prefixProd [Monoid G] [MulAction G X] [TopologicalSpace X]
    (c : G → X → ℝ) (ψ : C(X, ℝ)) (ω : ℕ → G) (x : X) (l : ℕ) :
    cocycleCoboundaryShift c ψ (prefixProd ω l) x =
      c (prefixProd ω l) x - ψ x + ψ (walkTrajectory ω x l) := by
  rw [cocycleCoboundaryShift_apply, walkTrajectory_eq_prefixProd_smul]

/-- **Cohomological Poisson equation implies centerability**: if `ψ : C(X, ℝ)` solves
`ψ x - ∫ g, ψ (g • x) ∂μ = cocycleAverage μ c x - lam`, then `cocycleCoboundaryShift c ψ` has
constant drift `lam` under `μ` and `IsCenterableWith μ c lam` holds. -/
theorem IsAdditiveCocycle.isCenterableWith_of_poissonEquation [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [ContinuousSMul G X] {c : G → X → ℝ} (hc : IsAdditiveCocycle c) {μ : Measure G}
    [IsProbabilityMeasure μ] (hint : Integrable (cocycleSupNorm c) μ) {lam : ℝ} {ψ : C(X, ℝ)}
    (hpoisson : ∀ x : X, ψ x - ∫ g, ψ (g • x) ∂μ = cocycleAverage μ c x - lam) :
    HasConstantDrift μ (cocycleCoboundaryShift c ψ) lam ∧ IsCenterableWith μ c lam := by
  obtain ⟨M, hM⟩ := (isCompact_range ψ.continuous.abs).bddAbove
  have hψ_int (x : X) : Integrable (fun g : G ↦ ψ (g • x)) μ :=
    Integrable.of_bound
      (ψ.continuous.comp (continuous_id.smul continuous_const)).measurable.aestronglyMeasurable M
      (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hM ⟨g • x, rfl⟩)
  have hdrift : HasConstantDrift μ (cocycleCoboundaryShift c ψ) lam := fun x ↦ by
    rw [cocycleAverage]
    have hc_int := hc.integrable_apply_of_integrable_cocycleSupNorm hint x
    have h1 : Integrable (fun g : G ↦ c g x - ψ x) μ := hc_int.sub (integrable_const (ψ x))
    have h2 : ∫ g, cocycleCoboundaryShift c ψ g x ∂μ =
        (∫ g, c g x ∂μ) - ψ x + ∫ g, ψ (g • x) ∂μ := by
      simp only [cocycleCoboundaryShift_apply]
      rw [integral_add h1 (hψ_int x), integral_sub hc_int (integrable_const (ψ x)),
        integral_const, probReal_univ, one_smul]
    rw [h2, ← cocycleAverage_def]; linarith [hpoisson x]
  refine ⟨hdrift, ⟨cocycleCoboundaryShift c ψ, ψ, hc.coboundaryShift ψ, hdrift, fun g x ↦ ?_⟩⟩
  simp only [cocycleCoboundaryShift_apply]; ring

section ContinuousDoeblinPoisson
variable [Monoid G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Continuous Neumann-series solution of the discrete Poisson equation** on a compact space `X`
under multi-step global Doeblin minorization of `actionKernel μ`. -/
theorem exists_continuous_poisson_of_isDoeblinMinorized
    {μ : Measure G} [IsProbabilityMeasure μ] {n₀ : ℕ} {ε : ℝ} {ϕ ν : Measure X}
    [IsProbabilityMeasure ν] (hD : IsDoeblinMinorized (actionKernel μ ^ n₀) ε ϕ)
    (hn₀ : 0 < n₀) (hε : 0 < ε) (hν : IsActionStationary μ ν) (f : C(X, ℝ)) :
    ∃ ψ : C(X, ℝ), (∀ x : X, ψ x - ∫ g, ψ (g • x) ∂μ = f x - ∫ y, f y ∂ν) ∧
      ∫ x, ψ x ∂ν = 0 := by
  have hν_inv : (actionKernel μ).Invariant ν := (invariant_actionKernel_iff μ ν).mpr hν
  obtain ⟨M, hM⟩ := (isCompact_range f.continuous.abs).bddAbove
  have hf_bdd : ∀ y : X, |f y| ≤ M := fun y ↦ hM ⟨y, rfl⟩
  obtain ⟨C, _, r, hr0, hr1, hgeom⟩ :=
    Kernel.exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hε hν_inv f.continuous.measurable
      hf_bdd
  have hcont_ψ : Continuous ((actionKernel μ).poissonSolution ν f) := by
    rw [Kernel.poissonSolution_def]
    exact continuous_tsum
      (fun n ↦ continuous_integralOp_pow_actionKernel μ (f.continuous.sub continuous_const) n)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
      (fun n x ↦ by simpa only [Real.norm_eq_abs] using hgeom n x)
  let ψ : C(X, ℝ) := ⟨(actionKernel μ).poissonSolution ν f, hcont_ψ⟩
  refine ⟨ψ, fun x ↦ ?_,
    Kernel.integral_poissonSolution_eq_zero hD hn₀ hε hν_inv f.continuous.measurable hf_bdd⟩
  rw [← integralOp_actionKernel_apply μ ψ.continuous.measurable x]
  exact Kernel.poissonSolution_sub_integralOp hD hn₀ hε hν_inv f.continuous.measurable hf_bdd x

/-- **Continuous Poisson equation for `cocycleAverage μ c`** under multi-step Doeblin minorization
of `actionKernel μ`. -/
theorem IsAdditiveCocycle.exists_continuous_poisson_cocycleAverage
    {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    {μ : Measure G} [IsProbabilityMeasure μ] (hint : Integrable (cocycleSupNorm c) μ)
    {n₀ : ℕ} {ε : ℝ} {ϕ ν : Measure X} [IsProbabilityMeasure ν]
    (hD : IsDoeblinMinorized (actionKernel μ ^ n₀) ε ϕ) (hn₀ : 0 < n₀) (hε : 0 < ε)
    (hν : IsActionStationary μ ν) :
    ∃ ψ : C(X, ℝ),
      (∀ x : X, ψ x - ∫ g, ψ (g • x) ∂μ =
        cocycleAverage μ c x - cocycleLyapunovExponent μ ν c) ∧
      ∫ x, ψ x ∂ν = 0 :=
  exists_continuous_poisson_of_isDoeblinMinorized hD hn₀ hε hν
    ⟨cocycleAverage μ c, hc.continuous_cocycleAverage hint⟩

/-- **Doeblin minorization implies cohomological centerability**: if `actionKernel μ` satisfies
multi-step Doeblin minorization and `c` is a continuous additive cocycle with
`Integrable (cocycleSupNorm c) μ`, then `c` is centerable with average
`cocycleLyapunovExponent μ ν c`. -/
theorem IsAdditiveCocycle.isCenterableWith_of_isDoeblinMinorized
    {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    {μ : Measure G} [IsProbabilityMeasure μ] (hint : Integrable (cocycleSupNorm c) μ)
    {n₀ : ℕ} {ε : ℝ} {ϕ ν : Measure X} [IsProbabilityMeasure ν]
    (hD : IsDoeblinMinorized (actionKernel μ ^ n₀) ε ϕ) (hn₀ : 0 < n₀) (hε : 0 < ε)
    (hν : IsActionStationary μ ν) :
    IsCenterableWith μ c (cocycleLyapunovExponent μ ν c) := by
  obtain ⟨ψ, hψ, _⟩ := hc.exists_continuous_poisson_cocycleAverage hint hD hn₀ hε hν
  exact (hc.isCenterableWith_of_poissonEquation hint hψ).2

end ContinuousDoeblinPoisson
end CenterabilityAndPoisson

/-! ### 4. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndSharpness
variable {G X : Type*}

/-- **Coboundary cocycle** `c(g, x) = lam + ψ(x) - ψ(g • x)` associated to a drift `lam : ℝ` and a
continuous potential `ψ : C(X, ℝ)`. -/
def coboundaryCocycle [TopologicalSpace X] [SMul G X] (lam : ℝ) (ψ : C(X, ℝ)) (g : G) (x : X) :
    ℝ := lam + ψ x - ψ (g • x)

@[simp, grind =] theorem coboundaryCocycle_apply [TopologicalSpace X] [SMul G X] (lam : ℝ)
    (ψ : C(X, ℝ)) (g : G) (x : X) : coboundaryCocycle lam ψ g x = lam + ψ x - ψ (g • x) := rfl

/-- When `lam = 0`, `coboundaryCocycle 0 ψ` is a continuous additive cocycle. -/
theorem isAdditiveCocycle_coboundaryCocycle_zero [Monoid G] [MulAction G X] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousSMul G X] (ψ : C(X, ℝ)) :
    IsAdditiveCocycle (coboundaryCocycle (G := G) 0 ψ) where
  continuous_uncurry := by
    change Continuous fun p : G × X ↦ 0 + ψ p.2 - ψ (p.1 • p.2)
    exact (continuous_const.add (ψ.continuous.comp continuous_snd)).sub
      (ψ.continuous.comp continuous_smul)
  map_mul g₁ g₂ x := by simp only [coboundaryCocycle_apply, mul_smul]; ring

/-- Exact evaluation of `coboundaryCocycle 0 ψ (prefixProd ω l) x`. -/
theorem coboundaryCocycle_zero_prefixProd [Monoid G] [MulAction G X] [TopologicalSpace X]
    (ψ : C(X, ℝ)) (ω : ℕ → G) (x : X) (l : ℕ) :
    coboundaryCocycle 0 ψ (prefixProd ω l) x = ψ x - ψ (walkTrajectory ω x l) := by
  rw [coboundaryCocycle_apply, zero_add, walkTrajectory_eq_prefixProd_smul]

private lemma tendsto_scale_coboundaryCocycle_zero [Monoid G] [MulAction G X] [TopologicalSpace X]
    [CompactSpace X] (ψ : C(X, ℝ)) (ω : ℕ → G) (x : X) {a : ℕ → ℝ} (ha_nn : ∀ l, 0 ≤ a l)
    (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun l : ℕ ↦ a l * coboundaryCocycle 0 ψ (prefixProd ω l) x) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_range ψ.continuous.abs).bddAbove
  have hbdd (l : ℕ) : |coboundaryCocycle 0 ψ (prefixProd ω l) x| ≤ 2 * M := by
    rw [coboundaryCocycle_zero_prefixProd]
    linarith [abs_sub (ψ x) (ψ (walkTrajectory ω x l)), hM ⟨x, rfl⟩,
      hM ⟨walkTrajectory ω x l, rfl⟩]
  refine squeeze_zero_norm (fun l ↦ ?_) (by simpa only [mul_zero] using ha0.const_mul (2 * M))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn l), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbdd l) (ha_nn l)

/-- **Unconditional coboundary Law of Large Numbers**: for every continuous potential
`ψ : C(X, ℝ)` on a compact space `X`, trajectory `ω : ℕ → G`, and starting state `x : X`,
`(l : ℝ)⁻¹ * coboundaryCocycle 0 ψ (prefixProd ω l) x → 0` as `l → ∞`. -/
theorem tendsto_coboundaryCocycle_zero_div [Monoid G] [MulAction G X] [TopologicalSpace X]
    [CompactSpace X] (ψ : C(X, ℝ)) (ω : ℕ → G) (x : X) :
    Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * coboundaryCocycle 0 ψ (prefixProd ω l) x) atTop (𝓝 0) :=
  tendsto_scale_coboundaryCocycle_zero ψ ω x (fun l ↦ inv_nonneg.mpr (Nat.cast_nonneg l))
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- **Unconditional coboundary Central Limit Theorem**: for every continuous potential
`ψ : C(X, ℝ)` on a compact space `X`, trajectory `ω : ℕ → G`, and starting state `x : X`,
`coboundaryCocycle 0 ψ (prefixProd ω l) x / √l → 0` as `l → ∞`. -/
theorem tendsto_coboundaryCocycle_zero_div_sqrt [Monoid G] [MulAction G X] [TopologicalSpace X]
    [CompactSpace X] (ψ : C(X, ℝ)) (ω : ℕ → G) (x : X) :
    Tendsto (fun l : ℕ ↦ coboundaryCocycle 0 ψ (prefixProd ω l) x / Real.sqrt l)
      atTop (𝓝 0) := by
  simp_rw [div_eq_mul_inv, mul_comm _ (Real.sqrt _)⁻¹]
  exact tendsto_scale_coboundaryCocycle_zero ψ ω x (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

/-- **Hypothesis-sharpness counterexample (dropping absolute continuity in projective unique
stationarity)**: for `d ≥ 2`, the Dirac measure `μ = Measure.dirac 1` at the identity matrix in
`GL (Fin d) ℝ` fixes every probability measure on `ℙ ℝ (Fin d → ℝ)`, so
`HasUniqueActionStationaryProb (Measure.dirac (1 : GL (Fin d) ℝ)) (ℙ ℝ (Fin d → ℝ))` is false. -/
theorem not_hasUniqueActionStationaryProb_dirac_one_projective {d : ℕ} (hd : 2 ≤ d) :
    ¬ HasUniqueActionStationaryProb
      (Measure.dirac (1 : Matrix.GeneralLinearGroup (Fin d) ℝ)) (ℙ ℝ (Fin d → ℝ)) := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  let v₀ : Fin d → ℝ := Pi.single i₀ (1 : ℝ); let v₁ : Fin d → ℝ := Pi.single i₁ (1 : ℝ)
  have hv₀ : v₀ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v₀] using congrFun h i₀)
  have hv₁ : v₁ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v₁] using congrFun h i₁)
  let p₀ : ℙ ℝ (Fin d → ℝ) := Projectivization.mk ℝ v₀ hv₀
  let p₁ : ℙ ℝ (Fin d → ℝ) := Projectivization.mk ℝ v₁ hv₁
  have hp_ne : p₀ ≠ p₁ := by
    intro heq; rw [Projectivization.mk_eq_mk_iff] at heq; obtain ⟨c, hc⟩ := heq
    have h0 := congrFun hc i₀
    have h1 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
    simp [v₀, v₁, Pi.single_eq_of_ne h1] at h0
  have hstat (p : ℙ ℝ (Fin d → ℝ)) :
      IsActionStationary (Measure.dirac (1 : Matrix.GeneralLinearGroup (Fin d) ℝ))
        (Measure.dirac p) := by
    rw [isActionStationary_iff, actionConv, Measure.dirac_prod_dirac,
      Measure.map_dirac' measurable_action_uncurry, one_smul]
  intro hunique
  have hval := congrArg (· {p₀}) (hunique.eq_of_isActionStationary (hstat p₀) (hstat p₁))
  rw [Measure.dirac_apply' p₀ (measurableSet_singleton p₀),
    Measure.dirac_apply' p₁ (measurableSet_singleton p₀), indicator_of_mem (mem_singleton p₀),
    indicator_of_notMem (by simp [mem_singleton_iff, hp_ne.symm])] at hval
  exact one_ne_zero hval

/-- **Hypothesis-sharpness counterexample (dropping unique stationarity in the cocycle LLN)**:
under `μ = Measure.dirac (1 : GL (Fin 2) ℝ)` acting on `ℙ ℝ (Fin 2 → ℝ)`, an observable taking
distinct values on two projective lines has distinct deterministic Birkhoff limits along the
identity walk, refuting a state-independent Lyapunov limit. -/
theorem not_exists_uniform_lyapunov_limit_projective_dirac_one :
    let μ : Measure (Matrix.GeneralLinearGroup (Fin 2) ℝ) := Measure.dirac 1
    ¬ HasUniqueActionStationaryProb μ (ℙ ℝ (Fin 2 → ℝ)) ∧
      ∃ f : ℙ ℝ (Fin 2 → ℝ) → ℝ,
        ¬ ∃ lam : ℝ, ∀ p : ℙ ℝ (Fin 2 → ℝ),
          Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ *
            ∑ k ∈ Finset.range l, f (walkTrajectory (fun _ : ℕ ↦ (1 : GL (Fin 2) ℝ)) p k))
            atTop (𝓝 lam) := by
  intro μ; refine ⟨not_hasUniqueActionStationaryProb_dirac_one_projective le_rfl, ?_⟩
  let v₀ : Fin 2 → ℝ := Pi.single 0 (1 : ℝ); let v₁ : Fin 2 → ℝ := Pi.single 1 (1 : ℝ)
  have hv₀ : v₀ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v₀] using congrFun h 0)
  have hv₁ : v₁ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v₁] using congrFun h 1)
  let p₀ : ℙ ℝ (Fin 2 → ℝ) := Projectivization.mk ℝ v₀ hv₀
  let p₁ : ℙ ℝ (Fin 2 → ℝ) := Projectivization.mk ℝ v₁ hv₁
  have hp_ne : p₀ ≠ p₁ := by
    intro heq; rw [Projectivization.mk_eq_mk_iff] at heq; obtain ⟨c, hc⟩ := heq
    have h0 := congrFun hc 0; simp [v₀, v₁] at h0
  classical
  let f : ℙ ℝ (Fin 2 → ℝ) → ℝ := fun p ↦ if p = p₀ then 1 else -1
  refine ⟨f, fun ⟨lam, hlam⟩ ↦ ?_⟩
  have htraj (p : ℙ ℝ (Fin 2 → ℝ)) (k : ℕ) :
      walkTrajectory (fun _ : ℕ ↦ (1 : GL (Fin 2) ℝ)) p k = p := by
    induction k with | zero => rfl | succ k ih => rw [walkTrajectory_succ, ih, one_smul]
  have hconv (p : ℙ ℝ (Fin 2 → ℝ)) :
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ *
        ∑ k ∈ Finset.range l, f (walkTrajectory (fun _ : ℕ ↦ (1 : GL (Fin 2) ℝ)) p k))
        atTop (𝓝 (f p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with l hl
    have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
    simp_rw [htraj p, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hl']
  have h0 : lam = 1 := by simpa [f] using tendsto_nhds_unique (hlam p₀) (hconv p₀)
  have h1 : lam = -1 := by simpa [f, hp_ne.symm] using tendsto_nhds_unique (hlam p₁) (hconv p₁)
  linarith

end BaseCasesAndSharpness
end ProbabilityTheory
