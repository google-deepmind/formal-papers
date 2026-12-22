module

public import PaperLib.Dynamics.ThermodynamicFormalism.ZdInvariantMeasures
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Thermodynamic Pressure, Equilibrium States, and Zero-Temperature Limits on $\mathbb{Z}^d$-Shifts

This module develops the variational thermodynamic formalism and ergodic optimization for
continuous potentials $\varphi : A^{\mathbb{Z}^d} \to \mathbb{R}$ on a finite-alphabet full shift
$X = A^{\mathbb{Z}^d}$:

1. **Measures of maximal entropy**: `Dynamics.zdMME`, nonemptiness, weak-$*$ compactness,
   $\mathbb{R}_{\ge 0}$-convexity and face property (for $d \ge 1$), and uniqueness on the full
   shift (`zdMME_fullShift`).
2. **Topological pressure & equilibrium states**: `Dynamics.zdPressure`, `Dynamics.zdPressureFn`,
   `Dynamics.zdEquilibriumStates`, attainment via upper semi-continuity on compact
   `zdInvariantProb A d`, weak-$*$ compactness, face property, zero-potential specialization,
   constant-shift invariance, and monotonicity.
3. **Convex analysis of the pressure function**: convexity (`zdPressureFn_convexOn`), Lipschitz
   continuity (`zdPressureFn_lipschitzWith`, `zdPressureFn_continuous`), antitonicity for
   nonpositive potentials, and the subgradient inequality (`zdPressureFn_subgradient`).
4. **Ergodic optimization & zero-temperature limits**: `Dynamics.zdMaxIntegral`,
   `Dynamics.zdMaximizingMeasures`, `Dynamics.zdResidualEntropy`, and `Dynamics.zdZeroTempAccum`,
   with compactness, attainment, and nonemptiness.

## Main declarations

* `Dynamics.zdMME`, `Dynamics.zdMME_nonempty`, `Dynamics.isClosed_zdMME`,
  `Dynamics.isCompact_zdMME`, `Dynamics.convex_toMeasure_image_zdMME`, `Dynamics.zdMME_isFace`,
  `Dynamics.zdMME_fullShift`.
* `Dynamics.zdPressure`, `Dynamics.zdPressureFn`, `Dynamics.zdEquilibriumStates`,
  `Dynamics.zdEquilibriumStates_nonempty`, `Dynamics.isClosed_zdEquilibriumStates`,
  `Dynamics.isCompact_zdEquilibriumStates`, `Dynamics.zdPressure_zero`,
  `Dynamics.zdEquilibriumStates_zero`.
* `Dynamics.zdPressureFn_convexOn`, `Dynamics.zdPressureFn_lipschitzWith`,
  `Dynamics.zdPressureFn_continuous`, `Dynamics.zdPressureFn_antitone_of_nonpos`,
  `Dynamics.zdPressureFn_subgradient`.
* `Dynamics.zdMaxIntegral`, `Dynamics.zdMaximizingMeasures`, `Dynamics.zdResidualEntropy`,
  `Dynamics.zdZeroTempAccum`, `Dynamics.zdMaximizingMeasures_nonempty`,
  `Dynamics.isCompact_zdMaximizingMeasures`, `Dynamics.zdResidualEntropy_attained`,
  `Dynamics.zdZeroTempAccum_nonempty`.

## References

* J. -R. Chazottes, T. Kucherenko, A. Quas, *Freezing Phase Transitions for Lattice Systems and
  Higher-Dimensional Subshifts*, arXiv:2504.20881 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set SymbolicDynamics SymbolicDynamics.FullShift Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Dynamics

section Helpers

variable {A : Type*} {d : ℕ}

/-- Convert a continuous function on the compact shift space `A^(ℤ^d)` to a bounded continuous
function. -/
private noncomputable def toBCF [Finite A] [TopologicalSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) : ((Fin d → ℤ) → A) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩

/-- Weak-$*$ continuity of `μ ↦ ∫ x, φ x ∂μ` for continuous `φ : A^(ℤ^d) → ℝ`. -/
lemma continuous_integral_of_continuous [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    Continuous (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) :=
  ProbabilityMeasure.continuous_integral (toBCF hφ)

/-- Every continuous function on `A^(ℤ^d)` is integrable against any finite Borel measure. -/
lemma integrable_of_continuous_zd [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (μ : Measure ((Fin d → ℤ) → A)) [IsFiniteMeasure μ] :
    Integrable φ μ :=
  BoundedContinuousFunction.integrable μ (toBCF hφ)

/-- Uniform bound `‖φ x‖ ≤ ‖toBCF hφ‖` for a continuous potential on `A^(ℤ^d)`. -/
private lemma norm_le_norm_toBCF [Finite A] [TopologicalSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) (x : (Fin d → ℤ) → A) :
    ‖φ x‖ ≤ ‖toBCF hφ‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (toBCF hφ) x

/-- Integral bound `|∫ φ ∂μ| ≤ ‖toBCF hφ‖` for any probability measure `μ`. -/
private lemma abs_integral_le_norm_toBCF [Finite A] [TopologicalSpace A]
    [MeasurableSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → A)) :
    |∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))| ≤ ‖toBCF hφ‖ := by
  calc
    |∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))| =
        ‖∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖toBCF hφ‖ * (μ : Measure ((Fin d → ℤ) → A)).real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall (norm_le_norm_toBCF hφ))
    _ = ‖toBCF hφ‖ := by simp

end Helpers

/-! ### 1. Measures of Maximal Entropy -/

section MME

variable {A : Type*} {d : ℕ}

/-- The set of measures of maximal entropy on a $\mathbb{Z}^d$-subshift `X₀`. -/
def zdMME [Fintype A] [TopologicalSpace A] [MeasurableSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    Set (ProbabilityMeasure ((Fin d → ℤ) → A)) :=
  {μ ∈ zdInvariantProbOn X₀ |
    zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = zdTopEntropy X₀}

/-- Definitional unfolding of `zdMME`. -/
lemma zdMME_def [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A (Fin d → ℤ)) :
    zdMME X₀ =
      {μ ∈ zdInvariantProbOn X₀ |
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = zdTopEntropy X₀} := by rfl

/-- Membership characterization of `zdMME`. -/
@[simp, grind =]
lemma mem_zdMME_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} :
    μ ∈ zdMME X₀ ↔
      μ ∈ zdInvariantProbOn X₀ ∧
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = zdTopEntropy X₀ := Iff.rfl

/-- Every nonempty $\mathbb{Z}^d$-subshift has at least one measure of maximal entropy. -/
theorem zdMME_nonempty [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    (zdMME X₀).Nonempty :=
  exists_zdMME_of_nonempty hX₀

/-- Weak-$*$ closedness of `zdMME X₀`. -/
theorem isClosed_zdMME [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    IsClosed (zdMME X₀) := by
  have heq : zdMME X₀ = zdInvariantProbOn X₀ ∩
      (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A))) ⁻¹' Set.Ici (zdTopEntropy X₀) := by
    ext μ
    simp only [mem_zdMME_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.ge⟩, fun ⟨h1, h2⟩ ↦
      ⟨h1, le_antisymm (zdMeasureEntropy_le_zdTopEntropy hX₀
        (mem_zdInvariantProb_iff.mp (mem_zdInvariantProbOn_iff.mp h1).1)
        (mem_zdInvariantProbOn_iff.mp h1).2) h2⟩⟩
  rw [heq]
  exact (isClosed_zdInvariantProbOn X₀).inter
    (upperSemicontinuous_zdMeasureEntropy.isClosed_preimage (zdTopEntropy X₀))

/-- Weak-$*$ compactness of `zdMME X₀`. -/
theorem isCompact_zdMME [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    IsCompact (zdMME X₀) :=
  (isClosed_zdMME hX₀).isCompact

/-- `ℝ≥0`-convexity of `zdMME X₀` for `d ≥ 1`. -/
theorem convex_toMeasure_image_zdMME [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) (X₀ : Subshift A (Fin d → ℤ)) :
    Convex ℝ≥0
      (((↑) : ProbabilityMeasure ((Fin d → ℤ) → A) → Measure ((Fin d → ℤ) → A)) ''
        zdMME X₀) := by
  rintro _ ⟨μ₁, ⟨hμ₁_on, hμ₁_ent⟩, rfl⟩ _ ⟨μ₂, ⟨hμ₂_on, hμ₂_ent⟩, rfl⟩ a b _ _ hab
  obtain ⟨ν, hν_on, hν_eq⟩ :=
    convex_toMeasure_image_zdInvariantProbOn X₀ ⟨μ₁, hμ₁_on, rfl⟩ ⟨μ₂, hμ₂_on, rfl⟩
      zero_le zero_le hab
  refine ⟨ν, ⟨hν_on, ?_⟩, hν_eq⟩
  have h1 : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have ha1 : (a : ℝ) ≤ 1 := by linarith [b.coe_nonneg]
  have hb_eq : (b : ℝ) = 1 - (a : ℝ) := by linarith
  have hmeas : (ν : Measure ((Fin d → ℤ) → A)) =
      ENNReal.ofReal (a : ℝ) • (μ₁ : Measure ((Fin d → ℤ) → A)) +
        ENNReal.ofReal (1 - (a : ℝ)) • (μ₂ : Measure ((Fin d → ℤ) → A)) := by
    ext s _
    simpa [← hb_eq, ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul_apply] using
      congrArg (fun m : Measure ((Fin d → ℤ) → A) ↦ m s) hν_eq
  rw [hmeas, zdMeasureEntropy_convex_comb hd
    (mem_zdInvariantProb_iff.mp (mem_zdInvariantProbOn_iff.mp hμ₁_on).1)
    (mem_zdInvariantProb_iff.mp (mem_zdInvariantProbOn_iff.mp hμ₂_on).1) ha0 ha1,
    hμ₁_ent, hμ₂_ent]
  ring

/-- Face property of `zdMME X₀` inside `zdInvariantProb A d` for `d ≥ 1`. -/
theorem zdMME_isFace [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    {μ μ₁ μ₂ : ProbabilityMeasure ((Fin d → ℤ) → A)} {a b : ℝ≥0}
    (hμ : μ ∈ zdMME X₀) (hμ₁ : μ₁ ∈ zdInvariantProb A d) (hμ₂ : μ₂ ∈ zdInvariantProb A d)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : (μ : Measure ((Fin d → ℤ) → A)) =
      a • (μ₁ : Measure ((Fin d → ℤ) → A)) + b • (μ₂ : Measure ((Fin d → ℤ) → A))) :
    μ₁ ∈ zdMME X₀ := by
  have hsupp : (μ₁ : Measure _) X₀.carrierᶜ = 0 ∧ (μ₂ : Measure _) X₀.carrierᶜ = 0 := by
    have h0 := (mem_zdInvariantProbOn_iff.mp hμ.1).2
    rw [hconv] at h0
    simp only [FunLike.coe_add, Measure.coe_nnreal_smul_apply, Pi.add_apply, add_eq_zero,
      mul_eq_zero, ENNReal.coe_eq_zero] at h0
    exact ⟨h0.1.resolve_left ha.ne', h0.2.resolve_left hb.ne'⟩
  have h1 : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hb_eq : (b : ℝ) = 1 - (a : ℝ) := by linarith
  have hmeas : (μ : Measure ((Fin d → ℤ) → A)) =
      ENNReal.ofReal (a : ℝ) • (μ₁ : Measure ((Fin d → ℤ) → A)) +
        ENNReal.ofReal (1 - (a : ℝ)) • (μ₂ : Measure ((Fin d → ℤ) → A)) := by
    ext s _
    simpa [← hb_eq, ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul_apply] using
      congrArg (fun m : Measure ((Fin d → ℤ) → A) ↦ m s) hconv
  have hent_eq := hμ.2
  rw [hmeas, zdMeasureEntropy_convex_comb hd (mem_zdInvariantProb_iff.mp hμ₁)
    (mem_zdInvariantProb_iff.mp hμ₂) ha_pos.le (by linarith)] at hent_eq
  have hle1 := zdMeasureEntropy_le_zdTopEntropy hX₀ (mem_zdInvariantProb_iff.mp hμ₁) hsupp.1
  have hle2 := zdMeasureEntropy_le_zdTopEntropy hX₀ (mem_zdInvariantProb_iff.mp hμ₂) hsupp.2
  refine ⟨mem_zdInvariantProbOn_iff.mpr ⟨hμ₁, hsupp.1⟩, le_antisymm hle1 ?_⟩
  nlinarith

/-- On the full shift, the unique measure of maximal entropy is `zdUniformProbMeasure A d`. -/
theorem zdMME_fullShift [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (d : ℕ) :
    zdMME (fullShift A (Fin d → ℤ)) = {zdUniformProbMeasure A d} := by
  ext μ
  simp only [mem_zdMME_iff, zdInvariantProbOn_fullShift, zdTopEntropy_fullShift,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hinv, hent⟩
    exact ProbabilityMeasure.toMeasure_injective (by
      rw [coe_zdUniformProbMeasure]
      exact eq_zdUniformMeasure_of_zdMeasureEntropy_eq_log_card
        (mem_zdInvariantProb_iff.mp hinv) hent)
  · rintro rfl
    refine ⟨zdUniformProbMeasure_mem_zdInvariantProb A d, ?_⟩
    rw [coe_zdUniformProbMeasure]
    exact zdMeasureEntropy_zdUniformMeasure A d

end MME

/-! ### 2. Topological Pressure and Equilibrium States -/

section PressureAndES

variable {A : Type*} {d : ℕ}

/-- Variational topological pressure `P(φ) = sup_{μ ∈ zdInvariantProb A d} (h(μ) + ∫ φ dμ)`. -/
noncomputable def zdPressure [Fintype A] [MeasurableSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
    zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
      ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) '' zdInvariantProb A d)

/-- Definitional unfolding of `zdPressure`. -/
lemma zdPressure_def [Fintype A] [MeasurableSpace A] (φ : ((Fin d → ℤ) → A) → ℝ) :
    zdPressure φ = sSup ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) '' zdInvariantProb A d) := by rfl

/-- The inverse-temperature pressure function `p_φ(β) = P(β • φ)`. -/
noncomputable def zdPressureFn [Fintype A] [MeasurableSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) (β : ℝ) : ℝ :=
  zdPressure (fun x ↦ β * φ x)

/-- Definitional unfolding of `zdPressureFn`. -/
lemma zdPressureFn_def [Fintype A] [MeasurableSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) (β : ℝ) :
    zdPressureFn φ β = zdPressure (fun x ↦ β * φ x) := by rfl

/-- The set of equilibrium states `ES(φ)` attaining the variational pressure `zdPressure φ`. -/
def zdEquilibriumStates [Fintype A] [MeasurableSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) : Set (ProbabilityMeasure ((Fin d → ℤ) → A)) :=
  {μ ∈ zdInvariantProb A d |
    zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
      ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) = zdPressure φ}

/-- Definitional unfolding of `zdEquilibriumStates`. -/
lemma zdEquilibriumStates_def [Fintype A] [MeasurableSpace A] (φ : ((Fin d → ℤ) → A) → ℝ) :
    zdEquilibriumStates φ = {μ ∈ zdInvariantProb A d |
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) = zdPressure φ} := by rfl

/-- Membership characterization of `zdEquilibriumStates`. -/
@[simp, grind =]
lemma mem_zdEquilibriumStates_iff [Fintype A] [MeasurableSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} :
    μ ∈ zdEquilibriumStates φ ↔
      μ ∈ zdInvariantProb A d ∧
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
          ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) = zdPressure φ := Iff.rfl

/-- Boundedness above of the variational pressure functional for continuous `φ`. -/
lemma zdPressure_bddAbove [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    BddAbove ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) '' zdInvariantProb A d) := by
  refine ⟨Real.log (Fintype.card A) + ‖toBCF hφ‖, ?_⟩
  rintro _ ⟨μ, -, rfl⟩
  have h1 := zdMeasureEntropy_le_log_card (μ : Measure ((Fin d → ℤ) → A))
  have h2 := (abs_le.mp (abs_integral_le_norm_toBCF hφ μ)).2
  linarith

/-- Variational upper bound: `h(μ) + ∫ φ dμ ≤ P(φ)` for every shift-invariant probability measure
`μ`. -/
lemma le_zdPressure [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} (hμ : μ ∈ zdInvariantProb A d) :
    zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
      ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) ≤ zdPressure φ :=
  le_csSup (zdPressure_bddAbove hφ) ⟨μ, hμ, rfl⟩

/-- **Existence of equilibrium states**: for every continuous potential `φ : A^(ℤ^d) → ℝ`,
`zdEquilibriumStates φ` is nonempty. -/
theorem zdEquilibriumStates_nonempty [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    (zdEquilibriumStates φ).Nonempty := by
  have husc : UpperSemicontinuous (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) :=
    upperSemicontinuous_zdMeasureEntropy.add
      (continuous_integral_of_continuous hφ).upperSemicontinuous
  obtain ⟨μ, hμ_inv, hμ_max⟩ := exists_isMaxOn_of_upperSemicontinuousOn
    isCompact_zdInvariantProb (zdInvariantProb_nonempty A d) (husc.upperSemicontinuousOn _)
  refine ⟨μ, hμ_inv, le_antisymm (le_zdPressure hφ hμ_inv) ?_⟩
  refine csSup_le ((zdInvariantProb_nonempty A d).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩
  exact hμ_max hν

/-- Weak-$*$ closedness of `zdEquilibriumStates φ`. -/
theorem isClosed_zdEquilibriumStates [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    IsClosed (zdEquilibriumStates φ) := by
  have husc : UpperSemicontinuous (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) :=
    upperSemicontinuous_zdMeasureEntropy.add
      (continuous_integral_of_continuous hφ).upperSemicontinuous
  have heq : zdEquilibriumStates φ = zdInvariantProb A d ∩
      (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
          ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) ⁻¹' Set.Ici (zdPressure φ) := by
    ext μ
    simp only [mem_zdEquilibriumStates_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.ge⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_antisymm (le_zdPressure hφ h1) h2⟩⟩
  rw [heq]
  exact isClosed_zdInvariantProb.inter (husc.isClosed_preimage (zdPressure φ))

/-- Weak-$*$ compactness of `zdEquilibriumStates φ`. -/
theorem isCompact_zdEquilibriumStates [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    IsCompact (zdEquilibriumStates φ) :=
  (isClosed_zdEquilibriumStates hφ).isCompact

/-- `ℝ≥0`-convexity of `zdEquilibriumStates φ` for `d ≥ 1`. -/
theorem convex_toMeasure_image_zdEquilibriumStates [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    Convex ℝ≥0
      (((↑) : ProbabilityMeasure ((Fin d → ℤ) → A) → Measure ((Fin d → ℤ) → A)) ''
        zdEquilibriumStates φ) := by
  rintro _ ⟨μ₁, ⟨hμ₁_inv, hμ₁_eq⟩, rfl⟩ _ ⟨μ₂, ⟨hμ₂_inv, hμ₂_eq⟩, rfl⟩ a b _ _ hab
  obtain ⟨ν, hν_inv, hν_eq⟩ :=
    convex_toMeasure_image_zdInvariantProb ⟨μ₁, hμ₁_inv, rfl⟩ ⟨μ₂, hμ₂_inv, rfl⟩
      zero_le zero_le hab
  refine ⟨ν, ⟨hν_inv, ?_⟩, hν_eq⟩
  have h1 : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have ha1 : (a : ℝ) ≤ 1 := by linarith [b.coe_nonneg]
  have hb_eq : (b : ℝ) = 1 - (a : ℝ) := by linarith
  have hmeas : (ν : Measure ((Fin d → ℤ) → A)) =
      ENNReal.ofReal (a : ℝ) • (μ₁ : Measure ((Fin d → ℤ) → A)) +
        ENNReal.ofReal (1 - (a : ℝ)) • (μ₂ : Measure ((Fin d → ℤ) → A)) := by
    ext s _
    simpa [← hb_eq, ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul_apply] using
      congrArg (fun m : Measure ((Fin d → ℤ) → A) ↦ m s) hν_eq
  have hint₁ : Integrable φ (ENNReal.ofReal (a : ℝ) • (μ₁ : Measure ((Fin d → ℤ) → A))) :=
    (integrable_of_continuous_zd hφ _).smul_measure ENNReal.ofReal_ne_top
  have hint₂ : Integrable φ (ENNReal.ofReal (1 - (a : ℝ)) • (μ₂ : Measure ((Fin d → ℤ) → A))) :=
    (integrable_of_continuous_zd hφ _).smul_measure ENNReal.ofReal_ne_top
  rw [hmeas, zdMeasureEntropy_convex_comb hd (mem_zdInvariantProb_iff.mp hμ₁_inv)
    (mem_zdInvariantProb_iff.mp hμ₂_inv) ha0 ha1,
    integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1), smul_eq_mul,
    smul_eq_mul]
  nlinarith

/-- Face property of `zdEquilibriumStates φ` inside `zdInvariantProb A d` for `d ≥ 1`. -/
theorem zdEquilibriumStates_isFace [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {μ μ₁ μ₂ : ProbabilityMeasure ((Fin d → ℤ) → A)} {a b : ℝ≥0}
    (hμ : μ ∈ zdEquilibriumStates φ) (hμ₁ : μ₁ ∈ zdInvariantProb A d)
    (hμ₂ : μ₂ ∈ zdInvariantProb A d) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : (μ : Measure ((Fin d → ℤ) → A)) =
      a • (μ₁ : Measure ((Fin d → ℤ) → A)) + b • (μ₂ : Measure ((Fin d → ℤ) → A))) :
    μ₁ ∈ zdEquilibriumStates φ := by
  have h1 : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hb_eq : (b : ℝ) = 1 - (a : ℝ) := by linarith
  have hmeas : (μ : Measure ((Fin d → ℤ) → A)) =
      ENNReal.ofReal (a : ℝ) • (μ₁ : Measure ((Fin d → ℤ) → A)) +
        ENNReal.ofReal (1 - (a : ℝ)) • (μ₂ : Measure ((Fin d → ℤ) → A)) := by
    ext s _
    simpa [← hb_eq, ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul_apply] using
      congrArg (fun m : Measure ((Fin d → ℤ) → A) ↦ m s) hconv
  have hint₁ : Integrable φ (ENNReal.ofReal (a : ℝ) • (μ₁ : Measure ((Fin d → ℤ) → A))) :=
    (integrable_of_continuous_zd hφ _).smul_measure ENNReal.ofReal_ne_top
  have hint₂ : Integrable φ (ENNReal.ofReal (1 - (a : ℝ)) • (μ₂ : Measure ((Fin d → ℤ) → A))) :=
    (integrable_of_continuous_zd hφ _).smul_measure ENNReal.ofReal_ne_top
  have hμ_eq := hμ.2
  rw [hmeas, zdMeasureEntropy_convex_comb hd (mem_zdInvariantProb_iff.mp hμ₁)
    (mem_zdInvariantProb_iff.mp hμ₂) ha_pos.le (by linarith),
    integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha_pos.le, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    smul_eq_mul] at hμ_eq
  have hle1 := le_zdPressure hφ hμ₁
  have hle2 := le_zdPressure hφ hμ₂
  refine ⟨hμ₁, le_antisymm hle1 ?_⟩
  nlinarith

/-- Pressure of the zero potential equals `log |A|`. -/
@[simp]
theorem zdPressure_zero [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] :
    zdPressure (fun _ : (Fin d → ℤ) → A ↦ (0 : ℝ)) = Real.log (Fintype.card A) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ((zdInvariantProb_nonempty A d).image _) ?_
    rintro _ ⟨μ, -, rfl⟩
    simpa using zdMeasureEntropy_le_log_card (μ : Measure ((Fin d → ℤ) → A))
  · have h1 := le_zdPressure (φ := fun _ : (Fin d → ℤ) → A ↦ (0 : ℝ)) continuous_const
      (zdUniformProbMeasure_mem_zdInvariantProb A d)
    simpa [coe_zdUniformProbMeasure, zdMeasureEntropy_zdUniformMeasure] using h1

/-- The unique equilibrium state of the zero potential is `zdUniformProbMeasure A d`. -/
@[simp]
theorem zdEquilibriumStates_zero [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] :
    zdEquilibriumStates (fun _ : (Fin d → ℤ) → A ↦ (0 : ℝ)) = {zdUniformProbMeasure A d} := by
  ext μ
  simp only [mem_zdEquilibriumStates_iff, integral_zero, add_zero, zdPressure_zero,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hinv, hent⟩
    exact ProbabilityMeasure.toMeasure_injective (by
      rw [coe_zdUniformProbMeasure]
      exact eq_zdUniformMeasure_of_zdMeasureEntropy_eq_log_card
        (mem_zdInvariantProb_iff.mp hinv) hent)
  · rintro rfl
    refine ⟨zdUniformProbMeasure_mem_zdInvariantProb A d, ?_⟩
    rw [coe_zdUniformProbMeasure]
    exact zdMeasureEntropy_zdUniformMeasure A d

/-- Adding a constant `c` shifts `zdPressure` by `c`. -/
theorem zdPressure_const_add [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) (c : ℝ) :
    zdPressure (fun x ↦ φ x + c) = zdPressure φ + c := by
  have hadd : ∀ μ : ProbabilityMeasure ((Fin d → ℤ) → A),
      ∫ x, (φ x + c) ∂(μ : Measure _) = (∫ x, φ x ∂(μ : Measure _)) + c := fun μ ↦ by
    rw [integral_add (integrable_of_continuous_zd hφ _) (integrable_const c), integral_const]
    simp
  refine le_antisymm ?_ ?_
  · refine csSup_le ((zdInvariantProb_nonempty A d).image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [hadd μ, ← add_assoc]
    linarith [le_zdPressure hφ hμ]
  · obtain ⟨μ, hμ_inv, hμ_eq⟩ := zdEquilibriumStates_nonempty hφ
    have hle := le_zdPressure (φ := fun x ↦ φ x + c) (hφ.add continuous_const) hμ_inv
    rw [hadd μ, ← add_assoc, hμ_eq] at hle
    exact hle

/-- Adding a constant `c` preserves `zdEquilibriumStates`. -/
theorem zdEquilibriumStates_const_add [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) (c : ℝ) :
    zdEquilibriumStates (fun x ↦ φ x + c) = zdEquilibriumStates φ := by
  ext μ
  simp only [mem_zdEquilibriumStates_iff, zdPressure_const_add hφ c]
  have hadd : ∫ x, (φ x + c) ∂(μ : Measure _) = (∫ x, φ x ∂(μ : Measure _)) + c := by
    rw [integral_add (integrable_of_continuous_zd hφ _) (integrable_const c), integral_const]
    simp
  rw [hadd, ← add_assoc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- Monotonicity of `zdPressure` with respect to pointwise order of continuous potentials. -/
theorem zdPressure_mono [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ ψ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hle : ∀ x, φ x ≤ ψ x) :
    zdPressure φ ≤ zdPressure ψ := by
  refine csSup_le ((zdInvariantProb_nonempty A d).image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hint : ∫ x, φ x ∂(μ : Measure _) ≤ ∫ x, ψ x ∂(μ : Measure _) :=
    integral_mono (integrable_of_continuous_zd hφ _) (integrable_of_continuous_zd hψ _) hle
  linarith [le_zdPressure hψ hμ]

end PressureAndES

/-! ### 3. Convexity, Lipschitz Continuity, and Subgradients of the Pressure Function -/

section PressureFn

variable {A : Type*} {d : ℕ}

/-- **Subgradient inequality** for the pressure function: every `μ ∈ ES(β₁ φ)` satisfies
`(β₂ - β₁) * ∫ φ dμ ≤ p_φ(β₂) - p_φ(β₁)`. -/
theorem zdPressureFn_subgradient [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) {β₁ β₂ : ℝ}
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)}
    (hμ : μ ∈ zdEquilibriumStates (fun x ↦ β₁ * φ x)) :
    (β₂ - β₁) * ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) ≤
      zdPressureFn φ β₂ - zdPressureFn φ β₁ := by
  have h1 := hμ.2
  have h2 := le_zdPressure (φ := fun x ↦ β₂ * φ x) (continuous_const.mul hφ) hμ.1
  rw [integral_const_mul] at h1 h2
  rw [zdPressureFn_def, zdPressureFn_def]
  nlinarith

/-- **Convexity of the pressure function** `β ↦ p_φ(β)` on `ℝ`. -/
theorem zdPressureFn_convexOn [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    ConvexOn ℝ Set.univ (zdPressureFn φ) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [zdPressureFn_def]
  refine csSup_le ((zdInvariantProb_nonempty A d).image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  have h1 := le_zdPressure (φ := fun x ↦ β₁ * φ x) (continuous_const.mul hφ) hμ
  have h2 := le_zdPressure (φ := fun x ↦ β₂ * φ x) (continuous_const.mul hφ) hμ
  rw [integral_const_mul] at h1 h2 ⊢
  rw [zdPressureFn_def, zdPressureFn_def]
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  have hsum : a * (zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        β₁ * ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) +
      b * (zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        β₂ * ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) =
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
        (a * β₁ + b * β₂) * ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) := by
    calc
      _ = (a + b) * zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
            (a * β₁ + b * β₂) * ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) := by ring
      _ = zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
            (a * β₁ + b * β₂) * ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) := by
        rw [hab, one_mul]
  linarith

/-- **Lipschitz continuity of the pressure function** with constant `‖φ‖_∞`. -/
theorem zdPressureFn_lipschitzWith [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    LipschitzWith ‖BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩‖₊ (zdPressureFn φ) := by
  refine LipschitzWith.of_dist_le_mul fun β₁ β₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  obtain ⟨μ₁, hμ₁⟩ :=
    zdEquilibriumStates_nonempty (φ := fun x ↦ β₁ * φ x) (continuous_const.mul hφ)
  obtain ⟨μ₂, hμ₂⟩ :=
    zdEquilibriumStates_nonempty (φ := fun x ↦ β₂ * φ x) (continuous_const.mul hφ)
  have hs1 := zdPressureFn_subgradient hφ hμ₁ (β₂ := β₂)
  have hs2 := zdPressureFn_subgradient hφ hμ₂ (β₂ := β₁)
  have hb1 := abs_integral_le_norm_toBCF hφ μ₁
  have hb2 := abs_integral_le_norm_toBCF hφ μ₂
  have hc1 : |(β₂ - β₁) * ∫ x, φ x ∂(μ₁ : Measure _)| ≤ ‖toBCF hφ‖ * |β₁ - β₂| := by
    rw [abs_mul, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
  have hc2 : |(β₁ - β₂) * ∫ x, φ x ∂(μ₂ : Measure _)| ≤ ‖toBCF hφ‖ * |β₁ - β₂| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hb2 (abs_nonneg _)
  have hnorm : (‖BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩‖₊ : ℝ) = ‖toBCF hφ‖ := rfl
  rw [hnorm]
  constructor <;> linarith [(abs_le.mp hc1).1, (abs_le.mp hc1).2,
    (abs_le.mp hc2).1, (abs_le.mp hc2).2]

/-- Continuity of the pressure function `β ↦ p_φ(β)` on `ℝ`. -/
theorem zdPressureFn_continuous [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    Continuous (zdPressureFn φ) :=
  (zdPressureFn_lipschitzWith hφ).continuous

/-- If `φ ≤ 0` pointwise, then `β ↦ p_φ(β)` is antitone on `ℝ`. -/
theorem zdPressureFn_antitone_of_nonpos [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) (hnonpos : ∀ x, φ x ≤ 0) :
    Antitone (zdPressureFn φ) := fun β₁ β₂ hle ↦
  zdPressure_mono (continuous_const.mul hφ) (continuous_const.mul hφ) fun x ↦ by
    nlinarith [hnonpos x]

end PressureFn

/-! ### 4. Maximizing Measures, Residual Entropy, and Zero-Temperature Accumulation Points -/

section ErgodicOptimization

variable {A : Type*} {d : ℕ}

/-- The maximum ergodic average `s_φ = sup_{μ ∈ zdInvariantProb A d} ∫ φ dμ`. -/
noncomputable def zdMaxIntegral [MeasurableSpace A] (φ : ((Fin d → ℤ) → A) → ℝ) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
    ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) '' zdInvariantProb A d)

/-- Definitional unfolding of `zdMaxIntegral`. -/
lemma zdMaxIntegral_def [MeasurableSpace A] (φ : ((Fin d → ℤ) → A) → ℝ) :
    zdMaxIntegral φ = sSup ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) '' zdInvariantProb A d) := by rfl

/-- The set `MM(φ)` of maximizing shift-invariant probability measures for `φ`. -/
def zdMaximizingMeasures [MeasurableSpace A] (φ : ((Fin d → ℤ) → A) → ℝ) :
    Set (ProbabilityMeasure ((Fin d → ℤ) → A)) :=
  {μ ∈ zdInvariantProb A d | ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) = zdMaxIntegral φ}

/-- Definitional unfolding of `zdMaximizingMeasures`. -/
lemma zdMaximizingMeasures_def [MeasurableSpace A] (φ : ((Fin d → ℤ) → A) → ℝ) :
    zdMaximizingMeasures φ =
      {μ ∈ zdInvariantProb A d |
        ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) = zdMaxIntegral φ} := by rfl

/-- Membership characterization of `zdMaximizingMeasures`. -/
@[simp, grind =]
lemma mem_zdMaximizingMeasures_iff [MeasurableSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} :
    μ ∈ zdMaximizingMeasures φ ↔
      μ ∈ zdInvariantProb A d ∧
        ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) = zdMaxIntegral φ := Iff.rfl

/-- The residual entropy `h_φ = sup_{μ ∈ MM(φ)} h(μ)`. -/
noncomputable def zdResidualEntropy [Fintype A] [MeasurableSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
    zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A))) '' zdMaximizingMeasures φ)

/-- Definitional unfolding of `zdResidualEntropy`. -/
lemma zdResidualEntropy_def [Fintype A] [MeasurableSpace A] (φ : ((Fin d → ℤ) → A) → ℝ) :
    zdResidualEntropy φ = sSup ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A))) '' zdMaximizingMeasures φ) := by rfl

/-- The set `ZTA(φ)` of zero-temperature accumulation points: weak-$*$ limits of sequences
`μ_n ∈ ES(β_n φ)` along sequences `β_n → +∞`. -/
def zdZeroTempAccum [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)] (φ : ((Fin d → ℤ) → A) → ℝ) :
    Set (ProbabilityMeasure ((Fin d → ℤ) → A)) :=
  {μ | ∃ (β : ℕ → ℝ) (μs : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A)),
    Tendsto β atTop atTop ∧
      (∀ n, μs n ∈ zdEquilibriumStates (fun x ↦ β n * φ x)) ∧
      Tendsto μs atTop (𝓝 μ)}

/-- Definitional unfolding of `zdZeroTempAccum`. -/
lemma zdZeroTempAccum_def [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)] (φ : ((Fin d → ℤ) → A) → ℝ) :
    zdZeroTempAccum φ =
      {μ | ∃ (β : ℕ → ℝ) (μs : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A)),
        Tendsto β atTop atTop ∧
          (∀ n, μs n ∈ zdEquilibriumStates (fun x ↦ β n * φ x)) ∧
          Tendsto μs atTop (𝓝 μ)} := by rfl

/-- Membership characterization of `zdZeroTempAccum`. -/
@[simp, grind =]
lemma mem_zdZeroTempAccum_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {φ : ((Fin d → ℤ) → A) → ℝ} {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} :
    μ ∈ zdZeroTempAccum φ ↔
      ∃ (β : ℕ → ℝ) (μs : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A)),
        Tendsto β atTop atTop ∧
          (∀ n, μs n ∈ zdEquilibriumStates (fun x ↦ β n * φ x)) ∧
          Tendsto μs atTop (𝓝 μ) := Iff.rfl

/-- Boundedness above of `{∫ φ dμ | μ ∈ zdInvariantProb A d}` for continuous `φ`. -/
lemma zdMaxIntegral_bddAbove [Finite A] [TopologicalSpace A]
    [MeasurableSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    BddAbove ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A))) '' zdInvariantProb A d) := by
  refine ⟨‖toBCF hφ‖, ?_⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (abs_le.mp (abs_integral_le_norm_toBCF hφ μ)).2

/-- Upper bound `∫ φ dμ ≤ zdMaxIntegral φ` for all `μ ∈ zdInvariantProb A d`. -/
lemma integral_le_zdMaxIntegral [Finite A] [TopologicalSpace A]
    [MeasurableSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} (hμ : μ ∈ zdInvariantProb A d) :
    ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) ≤ zdMaxIntegral φ :=
  le_csSup (zdMaxIntegral_bddAbove hφ) ⟨μ, hμ, rfl⟩

/-- Nonemptiness of `zdMaximizingMeasures φ` for continuous `φ`. -/
theorem zdMaximizingMeasures_nonempty [Finite A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    (zdMaximizingMeasures φ).Nonempty := by
  obtain ⟨μ, hμ_inv, hμ_max⟩ := isCompact_zdInvariantProb.exists_isMaxOn
    (zdInvariantProb_nonempty A d) (continuous_integral_of_continuous hφ).continuousOn
  refine ⟨μ, hμ_inv, le_antisymm (integral_le_zdMaxIntegral hφ hμ_inv) ?_⟩
  refine csSup_le ((zdInvariantProb_nonempty A d).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩
  exact hμ_max hν

/-- Weak-$*$ closedness of `zdMaximizingMeasures φ`. -/
theorem isClosed_zdMaximizingMeasures [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    IsClosed (zdMaximizingMeasures φ) :=
  isClosed_zdInvariantProb.inter
    (isClosed_eq (continuous_integral_of_continuous hφ) continuous_const)

/-- Weak-$*$ compactness of `zdMaximizingMeasures φ`. -/
theorem isCompact_zdMaximizingMeasures [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    IsCompact (zdMaximizingMeasures φ) :=
  (isClosed_zdMaximizingMeasures hφ).isCompact

/-- **Attainment of residual entropy**: there exists `μ ∈ MM(φ)` with `h(μ) = h_φ`. -/
theorem zdResidualEntropy_attained [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    ∃ μ ∈ zdMaximizingMeasures φ,
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = zdResidualEntropy φ := by
  obtain ⟨μ, hμ_mm, hμ_max⟩ := exists_isMaxOn_of_upperSemicontinuousOn
    (isCompact_zdMaximizingMeasures hφ) (zdMaximizingMeasures_nonempty hφ)
    (upperSemicontinuous_zdMeasureEntropy.upperSemicontinuousOn _)
  refine ⟨μ, hμ_mm, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨Real.log (Fintype.card A), ?_⟩ ⟨μ, hμ_mm, rfl⟩
    rintro _ ⟨ν, -, rfl⟩
    exact zdMeasureEntropy_le_log_card (ν : Measure ((Fin d → ℤ) → A))
  · refine csSup_le ((zdMaximizingMeasures_nonempty hφ).image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact hμ_max hν

/-- Every zero-temperature accumulation point is $\mathbb{Z}^d$-shift-invariant. -/
theorem zdZeroTempAccum_subset_zdInvariantProb [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) :
    zdZeroTempAccum φ ⊆ zdInvariantProb A d := by
  rintro μ ⟨β, μs, -, hμs, hlim⟩
  exact isClosed_zdInvariantProb.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hμs n).1)

/-- **Nonemptiness of `zdZeroTempAccum φ`**: every continuous potential on `A^(ℤ^d)` admits at
least one zero-temperature accumulation point. -/
theorem zdZeroTempAccum_nonempty [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    (zdZeroTempAccum φ).Nonempty := by
  have : TopologicalSpace.MetrizableSpace ((Fin d → ℤ) → A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let _ : MetricSpace ((Fin d → ℤ) → A) :=
    TopologicalSpace.metrizableSpaceMetric ((Fin d → ℤ) → A)
  have hseq : ∀ n : ℕ, ∃ μ, μ ∈ zdEquilibriumStates (fun x ↦ (n : ℝ) * φ x) := fun n ↦
    zdEquilibriumStates_nonempty (continuous_const.mul hφ)
  choose μs hμs using hseq
  obtain ⟨μ, -, k, hk_mono, hk_lim⟩ :=
    isCompact_zdInvariantProb.isSeqCompact (fun n ↦ (hμs n).1)
  refine ⟨μ, fun n ↦ (k n : ℝ), fun n ↦ μs (k n), ?_, fun n ↦ hμs (k n), hk_lim⟩
  exact tendsto_natCast_atTop_atTop.comp hk_mono.tendsto_atTop

end ErgodicOptimization

end Dynamics
