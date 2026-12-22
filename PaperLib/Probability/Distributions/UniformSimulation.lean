module

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Universal Simulation of Borel Probability Laws from a Uniform Variable

Every Borel probability measure $\mu$ on a standard Borel space $\alpha$ (in particular on any
Polish space, such as $[0, 1]^2$ or $\mathbb{R}^d$) can be realized as the pushforward of the
standard uniform law $\mathrm{volume}$ on the unit interval $[0, 1]$ along a Borel measurable map
$T : [0, 1] \to \alpha$, preserving independence from any auxiliary random element.

## Main declarations

* `ProbabilityTheory.quantileUnitInterval`: pushes `volume : Measure unitInterval` forward to any
  real probability measure via `MeasureTheory.Measure.quantile`.
* `ProbabilityTheory.borelSimulator`: explicit Borel measurable map `unitInterval → α` pushing
  `volume` forward to a given probability measure `μ` on a standard Borel space `α`.
* `ProbabilityTheory.map_borelSimulator`, `ProbabilityTheory.hasLaw_borelSimulator`,
  `ProbabilityTheory.indepFun_borelSimulator`: pushforward, `HasLaw`, and `IndepFun` preservation
  for universal simulation from a single uniform seed.
* `ProbabilityTheory.exists_pair_hasLaw_indepFun`,
  `ProbabilityTheory.exists_pair_unitInterval_hasLaw_indepFun`: universal simulation of any
  Borel probability measure on a product `α₁ × α₂` of standard Borel spaces (and in particular on
  `unitInterval × unitInterval`) from a single independent uniform seed.

## References

* Yurui Zheng, Ying Jin, *Prediction Sets for Counterfactual Decisions: Coverage, Optimality,
  and Conformal Prediction*, arXiv:2607.02206 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace ProbabilityTheory

section RealQuantileUnitInterval

/-- Maps a point `u ∈ [0, 1]` to `μ.quantile (u : ℝ)` for a real measure `μ`. -/
noncomputable def quantileUnitInterval (μ : Measure ℝ) (u : unitInterval) : ℝ :=
  μ.quantile (u : ℝ)

/-- Definitional equality for `ProbabilityTheory.quantileUnitInterval`. -/
theorem quantileUnitInterval_def (μ : Measure ℝ) :
    quantileUnitInterval μ = fun u : unitInterval ↦ μ.quantile (u : ℝ) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.quantileUnitInterval`. -/
@[simp, grind =]
theorem quantileUnitInterval_apply (μ : Measure ℝ) (u : unitInterval) :
    quantileUnitInterval μ u = μ.quantile (u : ℝ) := by rfl

/-- `quantileUnitInterval μ` is Borel measurable. -/
@[fun_prop]
theorem measurable_quantileUnitInterval (μ : Measure ℝ) :
    Measurable (quantileUnitInterval μ) :=
  (Measure.measurable_quantile μ).comp measurable_subtypeVal

/-- Pushing `volume : Measure unitInterval` forward along `quantileUnitInterval μ` recovers any
real probability measure `μ`. -/
theorem map_quantileUnitInterval (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume : Measure unitInterval).map (quantileUnitInterval μ) = μ := by
  have hcomp : quantileUnitInterval μ = μ.quantile ∘ (Subtype.val : unitInterval → ℝ) := rfl
  rw [hcomp, ← Measure.map_map (Measure.measurable_quantile μ) measurable_subtypeVal,
    unitInterval.measurePreserving_subtypeVal.map_eq, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo μ]

end RealQuantileUnitInterval

section BorelUniversalSimulation

variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]

/-- Explicit Borel measurable simulator `unitInterval → α` pushing `volume : Measure unitInterval`
forward to a probability measure `μ` on a standard Borel space `α`. -/
noncomputable def borelSimulator (μ : Measure α) [IsProbabilityMeasure μ] :
    unitInterval → α :=
  have : Nonempty α := Measure.nonempty_of_neZero μ
  (measurableEmbedding_embeddingReal α).invFun ∘
    quantileUnitInterval (μ.map (embeddingReal α))

/-- Definitional equality for `ProbabilityTheory.borelSimulator`. -/
theorem borelSimulator_def (μ : Measure α) [IsProbabilityMeasure μ] :
    borelSimulator μ =
      (have : Nonempty α := Measure.nonempty_of_neZero μ
      (measurableEmbedding_embeddingReal α).invFun ∘
        quantileUnitInterval (μ.map (embeddingReal α))) := by rfl

/-- `borelSimulator μ` is Borel measurable. -/
@[fun_prop]
theorem measurable_borelSimulator (μ : Measure α) [IsProbabilityMeasure μ] :
    Measurable (borelSimulator μ) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  exact (measurableEmbedding_embeddingReal α).measurable_invFun.comp
    (measurable_quantileUnitInterval _)

/-- Pushing `volume : Measure unitInterval` forward along `borelSimulator μ` equals `μ`. -/
theorem map_borelSimulator (μ : Measure α) [IsProbabilityMeasure μ] :
    (volume : Measure unitInterval).map (borelSimulator μ) = μ := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  set he := measurableEmbedding_embeddingReal α
  have : IsProbabilityMeasure (μ.map (embeddingReal α)) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr ‹_›
  rw [borelSimulator_def, ← Measure.map_map he.measurable_invFun
    (measurable_quantileUnitInterval _), map_quantileUnitInterval,
    Measure.map_map he.measurable_invFun he.measurable]
  have hid : he.invFun ∘ embeddingReal α = id := funext he.leftInverse_invFun
  rw [hid, Measure.map_id]

/-- Composing a `volume`-distributed `unitInterval` random variable with `borelSimulator μ`
yields a random variable with law `μ`. -/
theorem hasLaw_borelSimulator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure α) [IsProbabilityMeasure μ] {Ξ : Ω → unitInterval}
    (hΞ : HasLaw Ξ (volume : Measure unitInterval) P) :
    HasLaw (borelSimulator μ ∘ Ξ) μ P := by
  refine ⟨(measurable_borelSimulator μ).comp_aemeasurable hΞ.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_borelSimulator μ).aemeasurable
    hΞ.aemeasurable, hΞ.map_eq, map_borelSimulator]

/-- Composing `Ξ` with `borelSimulator μ` preserves independence from any random element `Z`. -/
theorem indepFun_borelSimulator {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} (μ : Measure α) [IsProbabilityMeasure μ]
    {Ξ : Ω → unitInterval} {Z : Ω → β} (hIndep : IndepFun Ξ Z P) :
    IndepFun (borelSimulator μ ∘ Ξ) Z P :=
  hIndep.comp (measurable_borelSimulator μ) measurable_id

end BorelUniversalSimulation

section ProductSimulation

/-- Any Borel probability measure `μ` on a product `α₁ × α₂` of standard Borel spaces can be
simulated by a pair of Borel measurable maps `(T₁, T₂)` applied to a single standard uniform
variable `Ξ`, preserving independence from any auxiliary random element `Z`. -/
theorem exists_pair_hasLaw_indepFun {α₁ α₂ Ω β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [StandardBorelSpace α₁] [StandardBorelSpace α₂]
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} (μ : Measure (α₁ × α₂))
    [IsProbabilityMeasure μ] {Ξ : Ω → unitInterval} {Z : Ω → β}
    (hΞ : HasLaw Ξ (volume : Measure unitInterval) P) (hIndep : IndepFun Ξ Z P) :
    ∃ (T₁ : unitInterval → α₁) (T₂ : unitInterval → α₂),
      Measurable T₁ ∧ Measurable T₂ ∧
      HasLaw (fun ω ↦ (T₁ (Ξ ω), T₂ (Ξ ω))) μ P ∧
      IndepFun (fun ω ↦ (T₁ (Ξ ω), T₂ (Ξ ω))) Z P := by
  refine ⟨Prod.fst ∘ borelSimulator μ, Prod.snd ∘ borelSimulator μ,
    measurable_fst.comp (measurable_borelSimulator μ),
    measurable_snd.comp (measurable_borelSimulator μ), ?_, ?_⟩
  · simpa [Function.comp_def] using hasLaw_borelSimulator μ hΞ
  · simpa [Function.comp_def] using indepFun_borelSimulator μ hIndep

/-- Any Borel probability measure `μ` on `[0, 1]^2` (`unitInterval × unitInterval`) can be
simulated by a pair of Borel measurable maps `(T₁, T₂)` applied to a single standard uniform
variable `Ξ`, preserving independence from any auxiliary random element `Z`. -/
theorem exists_pair_unitInterval_hasLaw_indepFun {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} (μ : Measure (unitInterval × unitInterval))
    [IsProbabilityMeasure μ] {Ξ : Ω → unitInterval} {Z : Ω → β}
    (hΞ : HasLaw Ξ (volume : Measure unitInterval) P) (hIndep : IndepFun Ξ Z P) :
    ∃ T₁ T₂ : unitInterval → unitInterval,
      Measurable T₁ ∧ Measurable T₂ ∧
      HasLaw (fun ω ↦ (T₁ (Ξ ω), T₂ (Ξ ω))) μ P ∧
      IndepFun (fun ω ↦ (T₁ (Ξ ω), T₂ (Ξ ω))) Z P :=
  exists_pair_hasLaw_indepFun μ hΞ hIndep

end ProductSimulation

end ProbabilityTheory
