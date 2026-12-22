module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Basic

import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary Two-State Markov Chains: Transition Powers and Finite-Horizon Entropy

Quantitative probability and information theory for homogeneous two-state Markov chains on `Bool`
with transition probabilities `false ↦ true` equal to `α` and `true ↦ false` equal to `β`
(`α, β : unitInterval`).

## Main declarations

- `ProbabilityTheory.boolPMF`, `ProbabilityTheory.twoStateStepPMF`,
  `ProbabilityTheory.twoStateKernel`: Bernoulli `PMF` on `Bool`, one-step transition PMFs, and
  the associated Markov kernel `twoStateKernel α β`.
- `ProbabilityTheory.twoStateStatProb`, `ProbabilityTheory.twoStateStatPMF`,
  `ProbabilityTheory.isReversible_twoStateKernel`, `ProbabilityTheory.invariant_twoStateKernel`,
  `ProbabilityTheory.measurePreserving_shift_twoStateMarkov`: stationary probability
  `q = α / (α + β)` (for `0 < α + β`), detailed balance, kernel invariance, and shift-invariance
  of the stationary path law `markovChainLaw`.
- `ProbabilityTheory.twoStateKernel_pow_true_false_real`,
  `ProbabilityTheory.twoStateKernel_pow_false_true_real`,
  `ProbabilityTheory.twoStateKernel_pow_true_false_real_le`,
  `ProbabilityTheory.twoStateKernel_pow_sub_real`: exact `m`-step transition probabilities and
  spectral decay `(1 - α - β) ^ m`.
- `ProbabilityTheory.twoStatePrefixPMF`, `ProbabilityTheory.toMeasure_twoStatePrefixPMF`:
  finite-horizon prefix `PMF` on `Fin n → Bool` and equality of its induced measure with the
  length-`n` prefix marginal of `markovChainLaw`.
- `InformationTheory.pmfShannonEntropyReal_boolPMF`,
  `InformationTheory.condEntropyRVReal_twoStateMarkov_last`,
  `InformationTheory.shannonEntropyRVReal_twoStateMarkov`,
  `InformationTheory.pmfShannonEntropyReal_twoStatePrefixPMF`: exact finite-horizon Shannon entropy
  `Real.binEntropy q + n * (q * Real.binEntropy β + (1 - q) * Real.binEntropy α)` of the
  stationary length-`(n + 1)` chain.

## References

* Aditya Narayan Ravi, Ilan Shomorony, *Fundamental Limits of Non-Adaptive Group Testing with
  Markovian Correlation*, arXiv:2501.12588 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Two-state Bernoulli PMF and transition kernel -/

section KernelAndStationarity

/-- Bernoulli probability mass function on `Bool` assigning mass `p` to `true` and `1 - p` to
`false`. -/
def boolPMF (p : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
    (by rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add p.property.1 (sub_nonneg.2 p.property.2)])

/-- Definitional unfolding of `boolPMF`. -/
lemma boolPMF_def (p : unitInterval) :
    boolPMF p =
      PMF.ofFintype
        (fun b : Bool ↦ if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
        (by
          rw [Fintype.sum_bool]
          simp [← ENNReal.ofReal_add p.property.1 (sub_nonneg.2 p.property.2)]) := by
  rfl

/-- Pointwise evaluation of `boolPMF p` on `b : Bool`. -/
@[grind =] theorem boolPMF_apply (p : unitInterval) (b : Bool) :
    boolPMF p b = if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by rfl

/-- Mass assigned to `true` by `boolPMF p`. -/
@[simp] theorem boolPMF_true (p : unitInterval) :
    boolPMF p true = ENNReal.ofReal (p : ℝ) := by rfl

/-- Mass assigned to `false` by `boolPMF p`. -/
@[simp] theorem boolPMF_false (p : unitInterval) :
    boolPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := by rfl

/-- Real-valued mass assigned to `true` by `boolPMF p`. -/
theorem toReal_boolPMF_true (p : unitInterval) : (boolPMF p true).toReal = (p : ℝ) := by
  rw [boolPMF_true, ENNReal.toReal_ofReal p.property.1]

/-- Real-valued mass assigned to `false` by `boolPMF p`. -/
theorem toReal_boolPMF_false (p : unitInterval) : (boolPMF p false).toReal = 1 - (p : ℝ) := by
  rw [boolPMF_false, ENNReal.toReal_ofReal (sub_nonneg.2 p.property.2)]

/-- Real-valued singleton measure of `{true}` under `(boolPMF p).toMeasure`. -/
theorem boolPMF_toMeasure_real_true (p : unitInterval) :
    (boolPMF p).toMeasure.real {true} = (p : ℝ) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
    toReal_boolPMF_true]

/-- Real-valued singleton measure of `{false}` under `(boolPMF p).toMeasure`. -/
theorem boolPMF_toMeasure_real_false (p : unitInterval) :
    (boolPMF p).toMeasure.real {false} = 1 - (p : ℝ) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
    toReal_boolPMF_false]

/-- One-step transition `PMF` for a two-state Markov chain on `Bool` with `false ↦ true` rate
`α` and `true ↦ false` rate `β`. -/
def twoStateStepPMF (α β : unitInterval) (x : Bool) : PMF Bool :=
  if x then boolPMF (unitInterval.symm β) else boolPMF α

/-- Definitional unfolding of `twoStateStepPMF`. -/
lemma twoStateStepPMF_def (α β : unitInterval) (x : Bool) :
    twoStateStepPMF α β x = if x then boolPMF (unitInterval.symm β) else boolPMF α := by rfl

/-- Transition `PMF` from `false` equals `boolPMF α`. -/
@[simp] theorem twoStateStepPMF_false (α β : unitInterval) :
    twoStateStepPMF α β false = boolPMF α := by rfl

/-- Transition `PMF` from `true` equals `boolPMF (unitInterval.symm β)`. -/
@[simp] theorem twoStateStepPMF_true (α β : unitInterval) :
    twoStateStepPMF α β true = boolPMF (unitInterval.symm β) := by rfl

/-- Real-valued one-step transition probability from `false` to `true`. -/
theorem toReal_twoStateStepPMF_false_true (α β : unitInterval) :
    (twoStateStepPMF α β false true).toReal = (α : ℝ) := by
  rw [twoStateStepPMF_false, toReal_boolPMF_true]

/-- Real-valued one-step transition probability from `false` to `false`. -/
theorem toReal_twoStateStepPMF_false_false (α β : unitInterval) :
    (twoStateStepPMF α β false false).toReal = 1 - (α : ℝ) := by
  rw [twoStateStepPMF_false, toReal_boolPMF_false]

/-- Real-valued one-step transition probability from `true` to `false`. -/
theorem toReal_twoStateStepPMF_true_false (α β : unitInterval) :
    (twoStateStepPMF α β true false).toReal = (β : ℝ) := by
  simpa [twoStateStepPMF_true] using toReal_boolPMF_false (unitInterval.symm β)

/-- Real-valued one-step transition probability from `true` to `true`. -/
theorem toReal_twoStateStepPMF_true_true (α β : unitInterval) :
    (twoStateStepPMF α β true true).toReal = 1 - (β : ℝ) := by
  simpa [twoStateStepPMF_true] using toReal_boolPMF_true (unitInterval.symm β)

/-- Homogeneous two-state Markov transition kernel on `Bool` with transition rates `α`
(`false ↦ true`) and `β` (`true ↦ false`). -/
def twoStateKernel (α β : unitInterval) : Kernel Bool Bool := Kernel.ofPMF (twoStateStepPMF α β)

/-- Definitional unfolding of `twoStateKernel`. -/
lemma twoStateKernel_def (α β : unitInterval) :
    twoStateKernel α β = Kernel.ofPMF (twoStateStepPMF α β) := by rfl

/-- `twoStateKernel α β` is a Markov kernel. -/
instance instIsMarkovKernelTwoStateKernel (α β : unitInterval) :
    IsMarkovKernel (twoStateKernel α β) := by
  rw [twoStateKernel_def]
  infer_instance

/-- Row measure of `twoStateKernel α β` at `x : Bool`. -/
theorem twoStateKernel_apply (α β : unitInterval) (x : Bool) :
    twoStateKernel α β x = (twoStateStepPMF α β x).toMeasure := by
  rw [twoStateKernel_def, Kernel.ofPMF_apply]

/-- Singleton transition mass of `twoStateKernel α β`. -/
@[simp] theorem twoStateKernel_apply_singleton (α β : unitInterval) (x y : Bool) :
    twoStateKernel α β x {y} = twoStateStepPMF α β x y := by
  rw [twoStateKernel_def, Kernel.ofPMF_apply_singleton]

/-- Real-valued one-step transition probability `false ↦ true` of `twoStateKernel α β`. -/
@[simp] theorem twoStateKernel_real_false_true (α β : unitInterval) :
    (twoStateKernel α β false).real {true} = (α : ℝ) := by
  rw [Measure.real, twoStateKernel_apply_singleton, toReal_twoStateStepPMF_false_true]

/-- Real-valued one-step transition probability `false ↦ false` of `twoStateKernel α β`. -/
@[simp] theorem twoStateKernel_real_false_false (α β : unitInterval) :
    (twoStateKernel α β false).real {false} = 1 - (α : ℝ) := by
  rw [Measure.real, twoStateKernel_apply_singleton, toReal_twoStateStepPMF_false_false]

/-- Real-valued one-step transition probability `true ↦ false` of `twoStateKernel α β`. -/
@[simp] theorem twoStateKernel_real_true_false (α β : unitInterval) :
    (twoStateKernel α β true).real {false} = (β : ℝ) := by
  rw [Measure.real, twoStateKernel_apply_singleton, toReal_twoStateStepPMF_true_false]

/-- Real-valued one-step transition probability `true ↦ true` of `twoStateKernel α β`. -/
@[simp] theorem twoStateKernel_real_true_true (α β : unitInterval) :
    (twoStateKernel α β true).real {true} = 1 - (β : ℝ) := by
  rw [Measure.real, twoStateKernel_apply_singleton, toReal_twoStateStepPMF_true_true]

/-! ### Stationary distribution and shift-invariance -/

/-- Stationary probability `α / (α + β)` of occupying state `true` in a two-state Markov chain
with rates `α` (`false ↦ true`) and `β` (`true ↦ false`). -/
def twoStateStatProb (α β : ℝ) : ℝ := α / (α + β)

/-- Definitional unfolding of `twoStateStatProb`. -/
lemma twoStateStatProb_def (α β : ℝ) : twoStateStatProb α β = α / (α + β) := by rfl

/-- Nonnegativity of `twoStateStatProb α β` for `0 ≤ α, β`. -/
theorem twoStateStatProb_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ twoStateStatProb α β := by
  rw [twoStateStatProb_def]
  exact div_nonneg hα (add_nonneg hα hβ)

/-- Upper bound `twoStateStatProb α β ≤ 1` for `0 ≤ α, β`. -/
theorem twoStateStatProb_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    twoStateStatProb α β ≤ 1 := by
  rw [twoStateStatProb_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right hβ) (add_nonneg hα hβ)

/-- Complement identity `1 - twoStateStatProb α β = β / (α + β)` whenever `α + β ≠ 0`. -/
theorem one_sub_twoStateStatProb {α β : ℝ} (h : α + β ≠ 0) :
    1 - twoStateStatProb α β = β / (α + β) := by rw [twoStateStatProb_def]; field_simp; ring

/-- Stationary `PMF` on `Bool` for `twoStateKernel α β` when `0 < (α : ℝ) + (β : ℝ)`.
The positivity hypothesis excludes the degenerate identity chain `α = β = 0` (for which every
distribution on `Bool` is stationary) and ensures uniqueness of the stationary law. -/
def twoStateStatPMF (α β : unitInterval) (_h : 0 < (α : ℝ) + (β : ℝ)) : PMF Bool :=
  boolPMF ⟨twoStateStatProb α β, twoStateStatProb_nonneg α.property.1 β.property.1,
    twoStateStatProb_le_one α.property.1 β.property.1⟩

/-- Definitional unfolding of `twoStateStatPMF`. -/
lemma twoStateStatPMF_def (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    twoStateStatPMF α β h = boolPMF ⟨twoStateStatProb α β,
      twoStateStatProb_nonneg α.property.1 β.property.1,
      twoStateStatProb_le_one α.property.1 β.property.1⟩ := by rfl

/-- Stationary mass of `true` under `twoStateStatPMF α β h`. -/
@[simp] theorem twoStateStatPMF_true (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    twoStateStatPMF α β h true = ENNReal.ofReal (twoStateStatProb α β) := by rfl

/-- Stationary mass of `false` under `twoStateStatPMF α β h`. -/
@[simp] theorem twoStateStatPMF_false (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    twoStateStatPMF α β h false = ENNReal.ofReal (1 - twoStateStatProb α β) := by rfl

/-- Real-valued stationary mass of `true` under `twoStateStatPMF α β h`. -/
theorem toReal_twoStateStatPMF_true (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateStatPMF α β h true).toReal = twoStateStatProb α β := by
  rw [twoStateStatPMF_true,
    ENNReal.toReal_ofReal (twoStateStatProb_nonneg α.property.1 β.property.1)]

/-- Real-valued stationary mass of `false` under `twoStateStatPMF α β h`. -/
theorem toReal_twoStateStatPMF_false (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateStatPMF α β h false).toReal = 1 - twoStateStatProb α β := by
  rw [twoStateStatPMF_false,
    ENNReal.toReal_ofReal (sub_nonneg.2 (twoStateStatProb_le_one α.property.1 β.property.1))]

/-- Real-valued singleton measure of `{true}` under `(twoStateStatPMF α β h).toMeasure`. -/
@[simp] theorem twoStateStatPMF_toMeasure_real_true (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateStatPMF α β h).toMeasure.real {true} = twoStateStatProb α β := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
    toReal_twoStateStatPMF_true]

/-- Real-valued singleton measure of `{false}` under `(twoStateStatPMF α β h).toMeasure`. -/
@[simp] theorem twoStateStatPMF_toMeasure_real_false (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateStatPMF α β h).toMeasure.real {false} = 1 - twoStateStatProb α β := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
    toReal_twoStateStatPMF_false]

private lemma stat_flux_eq (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    (1 - twoStateStatProb α β) * (α : ℝ) = twoStateStatProb α β * (β : ℝ) := by
  rw [one_sub_twoStateStatProb h.ne', twoStateStatProb_def]; ring

/-- Detailed balance (reversibility) of `twoStateKernel α β` with respect to
`(twoStateStatPMF α β h).toMeasure`. -/
theorem isReversible_twoStateKernel (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateKernel α β).IsReversible (twoStateStatPMF α β h).toMeasure := by
  rw [twoStateKernel_def, Kernel.isReversible_ofPMF_toMeasure_iff]
  have h1q : 0 ≤ 1 - twoStateStatProb α β :=
    sub_nonneg.2 (twoStateStatProb_le_one α.property.1 β.property.1)
  have hq : 0 ≤ twoStateStatProb α β := twoStateStatProb_nonneg α.property.1 β.property.1
  intro x y
  cases x <;> cases y <;> simp only [twoStateStepPMF_false, twoStateStepPMF_true, boolPMF_false,
    boolPMF_true, twoStateStatPMF_false, twoStateStatPMF_true, unitInterval.coe_symm_eq,
    sub_sub_cancel]
  · rw [← ENNReal.ofReal_mul h1q, ← ENNReal.ofReal_mul hq, stat_flux_eq α β h]
  · rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul h1q, stat_flux_eq α β h]

/-- Stationarity (kernel invariance) of `(twoStateStatPMF α β h).toMeasure` under
`twoStateKernel α β`. -/
theorem invariant_twoStateKernel (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateKernel α β).Invariant (twoStateStatPMF α β h).toMeasure :=
  (isReversible_twoStateKernel α β h).invariant

/-- The one-sided path shift on `ℕ → Bool` preserves the stationary Markov chain law
`markovChainLaw (twoStateStatPMF α β h).toMeasure (twoStateKernel α β)`. -/
theorem measurePreserving_shift_twoStateMarkov (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) :
    MeasurePreserving (shift Bool)
      (markovChainLaw (twoStateStatPMF α β h).toMeasure (twoStateKernel α β))
      (markovChainLaw (twoStateStatPMF α β h).toMeasure (twoStateKernel α β)) :=
  (invariant_twoStateKernel α β h).measurePreserving_shift_markovChainLaw

/-- Every coordinate marginal of the stationary two-state Markov chain equals
`(twoStateStatPMF α β h).toMeasure`. -/
theorem markovChainLaw_stat_map_eval (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) (n : ℕ) :
    (markovChainLaw (twoStateStatPMF α β h).toMeasure (twoStateKernel α β)).map (fun ω ↦ ω n) =
      (twoStateStatPMF α β h).toMeasure := by
  rw [Measure.markovChainLaw_map_eval, (invariant_twoStateKernel α β h).pow_comp n]

end KernelAndStationarity

/-! ### Exact m-step transition probabilities -/

section MultiStepPowers

private lemma kernel_pow_real_bool_add (κ : Kernel Bool Bool) [IsMarkovKernel κ] (m : ℕ)
    (x : Bool) : ((κ ^ m) x).real {true} + ((κ ^ m) x).real {false} = 1 := by
  have huniv : ({true, false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  rw [← measureReal_union (by simp) (measurableSet_singleton false), Set.singleton_union, huniv,
    probReal_univ]

private lemma twoStateKernel_pow_succ_real_true (α β : unitInterval) (m : ℕ) (x : Bool) :
    ((twoStateKernel α β ^ (m + 1)) x).real {true} =
      (α : ℝ) + (1 - (α : ℝ) - (β : ℝ)) * ((twoStateKernel α β ^ m) x).real {true} := by
  have h1 : (twoStateKernel α β ^ (m + 1)) x {true} =
      (twoStateKernel α β ^ m) x {true} * twoStateKernel α β true {true} +
      (twoStateKernel α β ^ m) x {false} * twoStateKernel α β false {true} := by
    rw [Kernel.pow_add_apply_eq_tsum (twoStateKernel α β) m 1 x {true}, pow_one, tsum_fintype,
      Fintype.sum_bool]
  have hnt : ∀ a b : Bool, (twoStateKernel α β ^ m) x {a} * twoStateKernel α β a {b} ≠ ⊤ :=
    fun a b ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hreal : ((twoStateKernel α β ^ (m + 1)) x).real {true} =
      ((twoStateKernel α β ^ m) x).real {true} * (twoStateKernel α β true).real {true} +
      ((twoStateKernel α β ^ m) x).real {false} * (twoStateKernel α β false).real {true} := by
    simp only [Measure.real, h1, ENNReal.toReal_add (hnt true true) (hnt false true),
      ENNReal.toReal_mul]
  have hcomp : ((twoStateKernel α β ^ m) x).real {false} =
      1 - ((twoStateKernel α β ^ m) x).real {true} := by
    linarith [kernel_pow_real_bool_add (twoStateKernel α β) m x]
  rw [hreal, hcomp, twoStateKernel_real_true_true, twoStateKernel_real_false_true]; ring

/-- Exact difference of `m`-step transition probabilities into `true` starting from `true` versus
`false`: `((twoStateKernel α β ^ m) true).real {true} -`
`((twoStateKernel α β ^ m) false).real {true} = (1 - (α : ℝ) - (β : ℝ)) ^ m`. -/
theorem twoStateKernel_pow_sub_real (α β : unitInterval) (m : ℕ) :
    ((twoStateKernel α β ^ m) true).real {true} -
      ((twoStateKernel α β ^ m) false).real {true} = (1 - (α : ℝ) - (β : ℝ)) ^ m := by
  induction m with
  | zero => simp [Kernel.one_def, Kernel.id_apply, Measure.real]
  | succ m ih =>
    rw [twoStateKernel_pow_succ_real_true, twoStateKernel_pow_succ_real_true, pow_succ', ← ih]
    ring

/-- Exact `m`-step transition probability from `true` to `false`:
`((twoStateKernel α β ^ m) true).real {false} =`
`((β : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (1 - (α : ℝ) - (β : ℝ)) ^ m)`. -/
theorem twoStateKernel_pow_true_false_real (α β : unitInterval) (m : ℕ) :
    ((twoStateKernel α β ^ m) true).real {false} =
      ((β : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (1 - (α : ℝ) - (β : ℝ)) ^ m) := by
  have hcomp : ∀ k, ((twoStateKernel α β ^ k) true).real {false} =
      1 - ((twoStateKernel α β ^ k) true).real {true} := fun k ↦ by
    linarith [kernel_pow_real_bool_add (twoStateKernel α β) k true]
  induction m with
  | zero => simp [Kernel.one_def, Kernel.id_apply, Measure.real]
  | succ m ih =>
    rw [hcomp (m + 1), twoStateKernel_pow_succ_real_true]
    rw [show ((twoStateKernel α β ^ m) true).real {true} =
      1 - ((β : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (1 - (α : ℝ) - (β : ℝ)) ^ m) from by
        linarith [hcomp m, ih]]
    by_cases hab : (α : ℝ) + (β : ℝ) = 0
    · have hα0 : (α : ℝ) = 0 := by linarith [α.property.1, β.property.1]
      have hβ0 : (β : ℝ) = 0 := by linarith [α.property.1, β.property.1]
      simp [hα0, hβ0]
    · rw [pow_succ']; field_simp; ring

/-- Stationary-complement form of `twoStateKernel_pow_true_false_real` when `0 < α + β`. -/
theorem twoStateKernel_pow_true_false_real_of_pos (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (m : ℕ) :
    ((twoStateKernel α β ^ m) true).real {false} =
      (1 - twoStateStatProb α β) * (1 - (1 - (α : ℝ) - (β : ℝ)) ^ m) := by
  rw [twoStateKernel_pow_true_false_real, one_sub_twoStateStatProb h.ne']

/-- Stationary upper bound on `((twoStateKernel α β ^ m) true).real {false}` when
`(α : ℝ) + (β : ℝ) ≤ 1`: the `m`-step transition probability from `true` to `false` never exceeds
the stationary probability `β / (α + β)` of `false`. -/
theorem twoStateKernel_pow_true_false_real_le (α β : unitInterval)
    (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) (m : ℕ) :
    ((twoStateKernel α β ^ m) true).real {false} ≤ (β : ℝ) / ((α : ℝ) + (β : ℝ)) := by
  rw [twoStateKernel_pow_true_false_real]
  simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg (by linarith) m))
    (div_nonneg β.property.1 (add_nonneg α.property.1 β.property.1))

/-- Stationary-complement upper bound on `((twoStateKernel α β ^ m) true).real {false}` when
`0 < α + β` and `α + β ≤ 1`. -/
theorem twoStateKernel_pow_true_false_real_le_one_sub (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) (m : ℕ) :
    ((twoStateKernel α β ^ m) true).real {false} ≤ 1 - twoStateStatProb α β := by
  rw [one_sub_twoStateStatProb h.ne']; exact twoStateKernel_pow_true_false_real_le α β hαβ m

/-- Exact `m`-step excess probability `((twoStateKernel α β ^ m) true).real {true} - q =`
`(1 - q) * (1 - α - β) ^ m` when `0 < α + β`. -/
theorem twoStateKernel_pow_true_true_sub_stat (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (m : ℕ) :
    ((twoStateKernel α β ^ m) true).real {true} - twoStateStatProb α β =
      (1 - twoStateStatProb α β) * (1 - (α : ℝ) - (β : ℝ)) ^ m := by
  have hcomp : ((twoStateKernel α β ^ m) true).real {true} =
      1 - ((twoStateKernel α β ^ m) true).real {false} := by
    linarith [kernel_pow_real_bool_add (twoStateKernel α β) m true]
  rw [hcomp, twoStateKernel_pow_true_false_real_of_pos α β h m]; ring

/-- Exact `m`-step transition probability from `false` to `true`:
`((twoStateKernel α β ^ m) false).real {true} =`
`((α : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (1 - (α : ℝ) - (β : ℝ)) ^ m)`. -/
theorem twoStateKernel_pow_false_true_real (α β : unitInterval) (m : ℕ) :
    ((twoStateKernel α β ^ m) false).real {true} =
      ((α : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (1 - (α : ℝ) - (β : ℝ)) ^ m) := by
  have h1 : ((twoStateKernel α β ^ m) false).real {true} =
      1 - ((twoStateKernel α β ^ m) true).real {false} -
        (1 - (α : ℝ) - (β : ℝ)) ^ m := by
    linarith [twoStateKernel_pow_sub_real α β m,
      kernel_pow_real_bool_add (twoStateKernel α β) m true]
  rw [h1, twoStateKernel_pow_true_false_real]
  by_cases hab : (α : ℝ) + (β : ℝ) = 0
  · have hα0 : (α : ℝ) = 0 := by linarith [α.property.1, β.property.1]
    have hβ0 : (β : ℝ) = 0 := by linarith [α.property.1, β.property.1]
    simp [hα0, hβ0]
  · field_simp; ring

/-- Stationary upper bound on `((twoStateKernel α β ^ m) false).real {true}` when
`(α : ℝ) + (β : ℝ) ≤ 1`: the `m`-step transition probability from `false` to `true` never
exceeds the stationary probability `α / (α + β)` of `true`. -/
theorem twoStateKernel_pow_false_true_real_le (α β : unitInterval)
    (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) (m : ℕ) :
    ((twoStateKernel α β ^ m) false).real {true} ≤ (α : ℝ) / ((α : ℝ) + (β : ℝ)) := by
  rw [twoStateKernel_pow_false_true_real]
  simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg (by linarith) m))
    (div_nonneg α.property.1 (add_nonneg α.property.1 β.property.1))

/-- Exact `m`-step excess probability
`((twoStateKernel α β ^ m) false).real {false} - (1 - q) = q * (1 - α - β) ^ m`. -/
theorem twoStateKernel_pow_false_false_sub_stat (α β : unitInterval) (m : ℕ) :
    ((twoStateKernel α β ^ m) false).real {false} - (1 - twoStateStatProb α β) =
      twoStateStatProb α β * (1 - (α : ℝ) - (β : ℝ)) ^ m := by
  have hcomp : ((twoStateKernel α β ^ m) false).real {false} =
      1 - ((twoStateKernel α β ^ m) false).real {true} := by
    linarith [kernel_pow_real_bool_add (twoStateKernel α β) m false]
  rw [hcomp, twoStateKernel_pow_false_true_real, twoStateStatProb_def]; ring

end MultiStepPowers

/-! ### Finite-horizon prefix PMF and path-law marginals -/

section PrefixPMF

private def twoStatePrefixWeight (α β : unitInterval) (μ₀ : PMF Bool) :
    ∀ n : ℕ, (Fin n → Bool) → ℝ≥0∞
  | 0, _ => 1
  | n + 1, w => μ₀ (w 0) * ∏ i : Fin n, twoStateStepPMF α β (w i.castSucc) (w i.succ)

private lemma twoStatePrefixWeight_snoc (α β : unitInterval) (μ₀ : PMF Bool) (m : ℕ)
    (y : Bool) (v : Fin (m + 1) → Bool) :
    twoStatePrefixWeight α β μ₀ (m + 2) (Fin.snoc (α := fun _ ↦ Bool) v y) =
      twoStatePrefixWeight α β μ₀ (m + 1) v * twoStateStepPMF α β (v (Fin.last m)) y := by
  simp only [twoStatePrefixWeight]
  have hprod : (∏ i : Fin (m + 1),
      twoStateStepPMF α β ((Fin.snoc (α := fun _ ↦ Bool) v y) i.castSucc)
        ((Fin.snoc (α := fun _ ↦ Bool) v y) i.succ)) =
      (∏ j : Fin m, twoStateStepPMF α β (v j.castSucc) (v j.succ)) *
        twoStateStepPMF α β (v (Fin.last m)) y := by
    rw [Fin.prod_univ_castSucc]; congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) y v j.castSucc, Fin.succ_castSucc,
          Fin.snoc_castSucc (α := fun _ ↦ Bool) y v j.succ]
    · rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) y v (Fin.last m), Fin.succ_last,
        Fin.snoc_last (α := fun _ ↦ Bool) y v]
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc (α := fun _ ↦ Bool) y v 0, hprod, mul_assoc]

private lemma sum_twoStatePrefixWeight (α β : unitInterval) (μ₀ : PMF Bool) (n : ℕ) :
    ∑ w : Fin n → Bool, twoStatePrefixWeight α β μ₀ n w = 1 := by
  induction n with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    cases n with
    | zero =>
      let e : Bool ≃ (Fin 1 → Bool) := (MeasurableEquiv.funUnique (Fin 1) Bool).symm.toEquiv
      have hterm : ∀ b : Bool, twoStatePrefixWeight α β μ₀ 1 (e b) = μ₀ b :=
        fun b ↦ by simp [twoStatePrefixWeight, e]
      rw [← e.sum_comp]; simp_rw [hterm]
      rw [← tsum_fintype (L := SummationFilter.unconditional Bool), μ₀.tsum_coe]
    | succ m =>
      let e : Bool × (Fin (m + 1) → Bool) ≃ (Fin (m + 2) → Bool) :=
        Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Bool)
      have hterm : ∀ (v : Fin (m + 1) → Bool) (y : Bool),
          twoStatePrefixWeight α β μ₀ (m + 2) (e (y, v)) =
            twoStatePrefixWeight α β μ₀ (m + 1) v * twoStateStepPMF α β (v (Fin.last m)) y :=
        fun v y ↦ twoStatePrefixWeight_snoc α β μ₀ m y v
      have hstep : ∀ v : Fin (m + 1) → Bool,
          (∑ y : Bool, twoStateStepPMF α β (v (Fin.last m)) y) = 1 :=
        fun v ↦ by rw [← tsum_fintype (L := SummationFilter.unconditional Bool), PMF.tsum_coe]
      rw [← e.sum_comp, Fintype.sum_prod_type_right]
      simp_rw [hterm, ← Finset.mul_sum, hstep, mul_one, ih]

/-- Finite-horizon `PMF` on `Fin n → Bool` of the first `n` states of the two-state Markov chain
with initial distribution `μ₀` and transition rates `α` (`false ↦ true`) and `β`
(`true ↦ false`). -/
def twoStatePrefixPMF (α β : unitInterval) (μ₀ : PMF Bool) (n : ℕ) : PMF (Fin n → Bool) :=
  PMF.ofFintype (twoStatePrefixWeight α β μ₀ n) (sum_twoStatePrefixWeight α β μ₀ n)

/-- Mass of the empty prefix under `twoStatePrefixPMF`. -/
@[simp] theorem twoStatePrefixPMF_zero (α β : unitInterval) (μ₀ : PMF Bool) (w : Fin 0 → Bool) :
    twoStatePrefixPMF α β μ₀ 0 w = 1 := by rfl

/-- Mass of a nonempty prefix `w : Fin (n + 1) → Bool` under `twoStatePrefixPMF`. -/
@[simp] theorem twoStatePrefixPMF_succ (α β : unitInterval) (μ₀ : PMF Bool) (n : ℕ)
    (w : Fin (n + 1) → Bool) :
    twoStatePrefixPMF α β μ₀ (n + 1) w =
      μ₀ (w 0) * ∏ i : Fin n, twoStateStepPMF α β (w i.castSucc) (w i.succ) := by rfl

/-- General mass formula for `twoStatePrefixPMF α β μ₀ n w` for any `n : ℕ`. -/
theorem twoStatePrefixPMF_apply (α β : unitInterval) (μ₀ : PMF Bool) (n : ℕ) (w : Fin n → Bool) :
    twoStatePrefixPMF α β μ₀ n w =
      if hn : 0 < n then
        μ₀ (w ⟨0, hn⟩) *
          ∏ i : Fin (n - 1), twoStateStepPMF α β (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
      else 1 := by
  cases n with
  | zero => simp
  | succ m => rw [dite_eq_left (Nat.succ_pos m), twoStatePrefixPMF_succ]; rfl

/-- The measure induced by `twoStatePrefixPMF α β μ₀ n` equals the length-`n` prefix marginal of
`markovChainLaw μ₀.toMeasure (twoStateKernel α β)`. -/
theorem toMeasure_twoStatePrefixPMF (α β : unitInterval) (μ₀ : PMF Bool) (n : ℕ) :
    (twoStatePrefixPMF α β μ₀ n).toMeasure =
      (markovChainLaw μ₀.toMeasure (twoStateKernel α β)).map (fun ω (i : Fin n) ↦ ω i.val) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)]
  cases n with
  | zero =>
    have huniv : ({w} : Set (Fin 0 → Bool)) = Set.univ := by ext v; simp [Subsingleton.elim v w]
    rw [twoStatePrefixPMF_zero, huniv, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  | succ m =>
    rw [markovChainLaw_map_prefix_apply_singleton μ₀.toMeasure (twoStateKernel α β) m w,
      twoStatePrefixPMF_succ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w 0))]
    simp

end PrefixPMF

end ProbabilityTheory

/-! ### Exact finite-horizon Shannon entropy -/

namespace InformationTheory

open ProbabilityTheory

/-- Real-valued Shannon entropy of `boolPMF p` equals the binary entropy `Real.binEntropy p`. -/
@[simp] theorem pmfShannonEntropyReal_boolPMF (p : unitInterval) :
    pmfShannonEntropyReal (boolPMF p) = Real.binEntropy (p : ℝ) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, toReal_boolPMF_true, toReal_boolPMF_false,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- One-step conditional Shannon entropy of `ω (n + 1)` given the prefix `(ω 0, …, ω n)` for a
two-state Markov chain started from any initial `PMF` `μ₀`. -/
theorem condEntropyRVReal_twoStateMarkov_last (α β : unitInterval) (μ₀ : PMF Bool) (n : ℕ) :
    condEntropyRVReal (fun ω : ℕ → Bool ↦ ω (n + 1)) (fun ω (i : Fin (n + 1)) ↦ ω i.val)
      (markovChainLaw μ₀.toMeasure (twoStateKernel α β)) =
      ((markovChainLaw μ₀.toMeasure (twoStateKernel α β)).map (fun ω ↦ ω n)).real {true} *
        Real.binEntropy (β : ℝ) +
      ((markovChainLaw μ₀.toMeasure (twoStateKernel α β)).map (fun ω ↦ ω n)).real {false} *
        Real.binEntropy (α : ℝ) := by
  set Q := markovChainLaw μ₀.toMeasure (twoStateKernel α β)
  set V : (ℕ → Bool) → (Fin (n + 1) → Bool) := fun ω i ↦ ω i.val
  set U : (ℕ → Bool) → Bool := fun ω ↦ ω (n + 1)
  have hprefix : ∀ k, Measurable (fun (ω : ℕ → Bool) (i : Fin k) ↦ ω i.val) :=
    fun k ↦ measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val
  have hV : Measurable V := hprefix (n + 1)
  have hU : Measurable U := measurable_pi_apply (n + 1)
  set ρ := Q.map fun ω ↦ (U ω, V ω)
  have hsnd : ρ.snd = Q.map V := Measure.snd_map_prodMk₀ hU.aemeasurable hV.aemeasurable
  have hjoint : ∀ (y : Bool) (w : Fin (n + 1) → Bool),
      ρ.real {(y, w)} = (Q.map V).real {w} * (twoStateStepPMF α β (w (Fin.last n)) y).toReal := by
    intro y w
    let w' : Fin (n + 2) → Bool := Fin.snoc (α := fun _ ↦ Bool) w y
    have hpre : (fun ω : ℕ → Bool ↦ (U ω, V ω)) ⁻¹' {(y, w)} =
        (fun ω (i : Fin (n + 2)) ↦ ω i.val) ⁻¹' {w'} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff, U, V, w']
      exact ⟨fun ⟨h1, h2⟩ ↦ Fin.lastCases (by rw [Fin.snoc_last (α := fun _ ↦ Bool)]; exact h1)
        (fun j ↦ by rw [Fin.snoc_castSucc (α := fun _ ↦ Bool)]; exact h2 j), fun h ↦
        ⟨by simpa [Fin.snoc_last (α := fun _ ↦ Bool)] using h (Fin.last (n + 1)),
          fun j ↦ by simpa [Fin.snoc_castSucc (α := fun _ ↦ Bool)] using h j.castSucc⟩⟩
    have h1 : ρ {(y, w)} = (Q.map (fun ω (i : Fin (n + 2)) ↦ ω i.val)) {w'} := by
      rw [Measure.map_apply (hU.prodMk hV) (measurableSet_singleton _), hpre,
        Measure.map_apply (hprefix (n + 2)) (measurableSet_singleton w')]
    have h2 : (Q.map (fun ω (i : Fin (n + 2)) ↦ ω i.val)) {w'} =
        (Q.map V) {w} * twoStateStepPMF α β (w (Fin.last n)) y := by
      rw [markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton]
      simp only [w', Fin.prod_univ_castSucc, twoStateKernel_apply_singleton]
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc (α := fun _ ↦ Bool) y w 0,
        Fin.snoc_castSucc (α := fun _ ↦ Bool) y w (Fin.last n), Fin.succ_last,
        Fin.snoc_last (α := fun _ ↦ Bool) y w]
      have hprod : (∏ x : Fin n,
          twoStateStepPMF α β ((Fin.snoc (α := fun _ ↦ Bool) w y) x.castSucc.castSucc)
            ((Fin.snoc (α := fun _ ↦ Bool) w y) x.castSucc.succ)) =
          ∏ x : Fin n, twoStateStepPMF α β (w x.castSucc) (w x.succ) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) y w j.castSucc, Fin.succ_castSucc,
            Fin.snoc_castSucc (α := fun _ ↦ Bool) y w j.succ]
      rw [hprod]; ring
    rw [Measure.real, h1, h2, ENNReal.toReal_mul, Measure.real]
  rw [condEntropyRVReal_def, condEntropyReal_def]
  have hinner : ∀ w : Fin (n + 1) → Bool,
      (∑ y : Bool, ρ.real {(y, w)} * Real.log (ρ.snd.real {w} / ρ.real {(y, w)})) =
        (Q.map V).real {w} *
          (if w (Fin.last n) then Real.binEntropy (β : ℝ) else Real.binEntropy (α : ℝ)) := by
    intro w; rw [hsnd]
    by_cases hw : (Q.map V).real {w} = 0
    · simp [hjoint, hw]
    · have hterm : ∀ y : Bool,
          ((Q.map V).real {w} * (twoStateStepPMF α β (w (Fin.last n)) y).toReal) *
            Real.log ((Q.map V).real {w} /
              ((Q.map V).real {w} * (twoStateStepPMF α β (w (Fin.last n)) y).toReal)) =
            (Q.map V).real {w} *
              Real.negMulLog (twoStateStepPMF α β (w (Fin.last n)) y).toReal := fun y ↦ by
        rw [div_mul_cancel_left₀ hw _, Real.log_inv, Real.negMulLog]; ring
      simp_rw [hjoint, hterm, ← Finset.mul_sum]; congr 1; rw [Fintype.sum_bool]
      cases w (Fin.last n)
      · simp [ENNReal.toReal_ofReal α.property.1, ENNReal.toReal_ofReal (sub_nonneg.2 α.property.2),
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      · simp [ENNReal.toReal_ofReal β.property.1, ENNReal.toReal_ofReal (sub_nonneg.2 β.property.2),
          ← Real.binEntropy_one_sub (β : ℝ),
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  rw [Finset.sum_congr rfl fun w _ ↦ hinner w]
  have hsplit : ∀ w : Fin (n + 1) → Bool, (Q.map V).real {w} *
      (if w (Fin.last n) then Real.binEntropy (β : ℝ) else Real.binEntropy (α : ℝ)) =
      (if w (Fin.last n) = true then (Q.map V).real {w} else 0) * Real.binEntropy (β : ℝ) +
      (if w (Fin.last n) = false then (Q.map V).real {w} else 0) * Real.binEntropy (α : ℝ) :=
    fun w ↦ by cases w (Fin.last n) <;> simp
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hmarg : ∀ b : Bool,
      (∑ w : Fin (n + 1) → Bool, if w (Fin.last n) = b then (Q.map V).real {w} else 0) =
        (Q.map (fun ω ↦ ω n)).real {b} := fun b ↦ by
    have hcomp : (fun ω : ℕ → Bool ↦ ω n) = (fun w : Fin (n + 1) → Bool ↦ w (Fin.last n)) ∘ V :=
      rfl
    have hset : (fun w : Fin (n + 1) → Bool ↦ w (Fin.last n)) ⁻¹' {b} =
        ((Finset.univ.filter fun w : Fin (n + 1) → Bool ↦ w (Fin.last n) = b :
          Finset (Fin (n + 1) → Bool)) : Set (Fin (n + 1) → Bool)) := by
      ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
    have hfin : ∀ S : Finset (Fin (n + 1) → Bool),
        (Q.map V).real (S : Set (Fin (n + 1) → Bool)) = ∑ w ∈ S, (Q.map V).real {w} := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert w S hw ih =>
        rw [Finset.coe_insert, Set.insert_eq, measureReal_union (Set.disjoint_singleton_left.2 hw)
          MeasurableSet.of_discrete, ih, Finset.sum_insert hw]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (Fin.last n)) hV, Measure.real,
      Measure.map_apply (measurable_pi_apply (Fin.last n)) (measurableSet_singleton b),
      hset, ← Measure.real, hfin, Finset.sum_filter]
  rw [hmarg true, hmarg false]

/-- Exact finite-horizon Shannon entropy of the stationary two-state Markov chain path coordinate
process `(ω 0, …, ω n)` of length `n + 1`. -/
theorem shannonEntropyRVReal_twoStateMarkov (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (n : ℕ) :
    shannonEntropyRVReal (fun ω (i : Fin (n + 1)) ↦ ω i.val)
      (markovChainLaw (twoStateStatPMF α β h).toMeasure (twoStateKernel α β)) =
      Real.binEntropy (twoStateStatProb α β) +
        (n : ℝ) * (twoStateStatProb α β * Real.binEntropy (β : ℝ) +
          (1 - twoStateStatProb α β) * Real.binEntropy (α : ℝ)) := by
  set P := markovChainLaw (twoStateStatPMF α β h).toMeasure (twoStateKernel α β)
  have hprefix : ∀ k, Measurable (fun (ω : ℕ → Bool) (i : Fin k) ↦ ω i.val) :=
    fun k ↦ measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val
  induction n with
  | zero =>
    let e : (Fin 1 → Bool) ≃ᵐ Bool := MeasurableEquiv.funUnique (Fin 1) Bool
    have h0 : shannonEntropyRVReal (fun ω (i : Fin 1) ↦ ω i.val) P =
        shannonEntropyRVReal (fun ω : ℕ → Bool ↦ ω 0) P :=
      (shannonEntropyRVReal_comp_equiv e (hprefix 1).aemeasurable).symm
    rw [h0, shannonEntropyRVReal_def, markovChainLaw_map_eval_zero, shannonEntropyReal_toMeasure,
      twoStateStatPMF_def, pmfShannonEntropyReal_boolPMF]; simp
  | succ m ih =>
    let e : (Fin (m + 2) → Bool) ≃ᵐ Bool × (Fin (m + 1) → Bool) :=
      ⟨(Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Bool)).symm,
        Measurable.of_discrete, Measurable.of_discrete⟩
    have heq : (fun ω : ℕ → Bool ↦ (ω (m + 1), fun i : Fin (m + 1) ↦ ω i.val)) =
        e ∘ (fun ω (i : Fin (m + 2)) ↦ ω i.val) := by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]
    rw [← shannonEntropyRVReal_comp_equiv e (hprefix (m + 2)).aemeasurable, ← heq,
      shannonEntropyRVReal_prod_eq_right (measurable_pi_apply (m + 1)).aemeasurable
        (hprefix (m + 1)).aemeasurable,
      ih, condEntropyRVReal_twoStateMarkov_last, markovChainLaw_stat_map_eval α β h m,
      twoStateStatPMF_toMeasure_real_true, twoStateStatPMF_toMeasure_real_false, Nat.cast_succ]
    ring

/-- Exact finite-horizon Shannon entropy of the stationary prefix `PMF`
`twoStatePrefixPMF α β (twoStateStatPMF α β h) (n + 1)`. -/
theorem pmfShannonEntropyReal_twoStatePrefixPMF (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (n : ℕ) :
    pmfShannonEntropyReal (twoStatePrefixPMF α β (twoStateStatPMF α β h) (n + 1)) =
      Real.binEntropy (twoStateStatProb α β) +
        (n : ℝ) * (twoStateStatProb α β * Real.binEntropy (β : ℝ) +
          (1 - twoStateStatProb α β) * Real.binEntropy (α : ℝ)) := by
  rw [← shannonEntropyReal_toMeasure, toMeasure_twoStatePrefixPMF, ← shannonEntropyRVReal_def,
    shannonEntropyRVReal_twoStateMarkov]

end InformationTheory

end
