module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Density-Dominated Contraction for Iterated Random Actions and Markov Chains

This module develops density-bounded domination of measures
(`PaperLib.MeasureTheory.HasDensityBound`), deterministic and shifted iterated actions
(`PaperLib.MeasureTheory.iteratedAction`, `PaperLib.MeasureTheory.iteratedActionFrom`), multi-step
Lyapunov contraction bounds for both mutually independent driving sequences
(`PaperLib.ProbabilityTheory.integral_iteratedAction_le_of_iIndepFun`,
`PaperLib.ProbabilityTheory.integral_iteratedActionFrom_le_of_iIndepFun`) and homogeneous Markov
chains (`PaperLib.ProbabilityTheory.integral_iteratedAction_markovChainLaw_le`,
`PaperLib.ProbabilityTheory.integral_iteratedActionFrom_markovChainLaw_le`), and Cauchy–Schwarz /
Jensen moment bridges (`PaperLib.MeasureTheory.integral_rpow_le_of_integral_sq_le`,
`PaperLib.MeasureTheory.integral_le_rpow_of_pow_le_mul`).

## Main definitions

* `PaperLib.MeasureTheory.HasDensityBound`: domination `ν s ≤ ENNReal.ofReal α * μ s` on measurable
  sets.
* `PaperLib.MeasureTheory.iteratedAction`, `PaperLib.MeasureTheory.iteratedActionFrom`:
  deterministic and time-shifted compositions of a state transition `step : S → X → X` along a
  sequence `u : ℕ → S`.

## Main results

* `PaperLib.MeasureTheory.hasDensityBound_iff_le_smul`,
  `PaperLib.MeasureTheory.lintegral_le_mul_of_hasDensityBound`,
  `PaperLib.MeasureTheory.Integrable.of_hasDensityBound`,
  `PaperLib.MeasureTheory.integral_le_mul_of_hasDensityBound`.
* `PaperLib.MeasureTheory.iteratedAction_add`, `PaperLib.MeasureTheory.iteratedActionFrom_add`,
  `PaperLib.MeasureTheory.measurable_iteratedAction_path`,
  `PaperLib.MeasureTheory.measurable_iteratedAction`,
  `PaperLib.MeasureTheory.measurable_iteratedActionFrom`.
* `PaperLib.MeasureTheory.sq_integral_le_integral_sq`,
  `PaperLib.MeasureTheory.integral_abs_le_sqrt_of_integral_sq_le`,
  `PaperLib.MeasureTheory.integral_rpow_le_of_integral_sq_le`,
  `PaperLib.MeasureTheory.integral_le_rpow_of_pow_le_mul`.
* `PaperLib.ProbabilityTheory.lintegral_iteratedActionFrom_le_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_iteratedActionFrom_le_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_iteratedAction_le_of_iIndepFun`.
* `PaperLib.ProbabilityTheory.lintegral_iteratedActionFrom_markovChainLaw_le`,
  `PaperLib.ProbabilityTheory.integral_iteratedActionFrom_markovChainLaw_le`,
  `PaperLib.ProbabilityTheory.integral_iteratedAction_markovChainLaw_le`,
  `PaperLib.ProbabilityTheory.lintegral_iteratedActionFrom_markovChainLaw_le_of_nonexpansive`,
  `PaperLib.ProbabilityTheory.integral_iteratedAction_markovChainLaw_le_of_nonexpansive`.

## References

* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer-Verlag, London,
  1993. DOI: `10.1007/978-1-4471-3267-7`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
* P. Diaconis and D. Freedman, *Iterated Random Functions*, SIAM Review, 1999.
  DOI: `10.1137/s0036144598338446`.
* W. B. Wu and X. Shao, *Limit theorems for iterated random functions*, Journal of Applied
  Probability, 2004. DOI: `10.1239/jap/1082999076`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

/-! ### 1. Density-bounded domination of measures -/

namespace PaperLib.MeasureTheory

section HasDensityBound

variable {S : Type*} [MeasurableSpace S]

/-- A measure `ν` is **density-bounded** by `α` with respect to a reference measure `μ` if
`ν s ≤ ENNReal.ofReal α * μ s` for every measurable set `s`. -/
def HasDensityBound (μ ν : Measure S) (α : ℝ) : Prop :=
  ∀ s : Set S, MeasurableSet s → ν s ≤ ENNReal.ofReal α * μ s

/-- Definitional expansion of `PaperLib.MeasureTheory.HasDensityBound`. -/
theorem hasDensityBound_def (μ ν : Measure S) (α : ℝ) :
    HasDensityBound μ ν α ↔ ∀ s : Set S, MeasurableSet s → ν s ≤ ENNReal.ofReal α * μ s :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.HasDensityBound` on measurable sets. -/
@[grind =]
theorem hasDensityBound_iff (μ ν : Measure S) (α : ℝ) :
    HasDensityBound μ ν α ↔ ∀ s : Set S, MeasurableSet s → ν s ≤ ENNReal.ofReal α * μ s :=
  Iff.rfl

/-- `HasDensityBound μ ν α` holds if and only if `ν ≤ ENNReal.ofReal α • μ` in the measure order. -/
theorem hasDensityBound_iff_le_smul {μ ν : Measure S} {α : ℝ} :
    HasDensityBound μ ν α ↔ ν ≤ ENNReal.ofReal α • μ := by
  rw [hasDensityBound_iff, Measure.le_iff]
  simp only [smul_apply, smul_eq_mul]

/-- Every measure is density-bounded by `1` with respect to itself. -/
theorem hasDensityBound_refl (μ : Measure S) : HasDensityBound μ μ 1 := by
  intro s _
  simp

/-- Monotonicity of `HasDensityBound` in the constant `α`. -/
theorem HasDensityBound.mono_const {μ ν : Measure S} {α β : ℝ}
    (h : HasDensityBound μ ν α) (hαβ : α ≤ β) : HasDensityBound μ ν β := fun s hs ↦
  (h s hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hαβ) (μ s))

/-- Lebesgue integral domination under `HasDensityBound`: for any `f : S → ℝ≥0∞`,
`∫⁻ u, f u ∂ν ≤ ENNReal.ofReal α * ∫⁻ u, f u ∂μ`. -/
theorem lintegral_le_mul_of_hasDensityBound {μ ν : Measure S} {α : ℝ}
    (h : HasDensityBound μ ν α) (f : S → ℝ≥0∞) :
    ∫⁻ u, f u ∂ν ≤ ENNReal.ofReal α * ∫⁻ u, f u ∂μ := by
  have hle : ν ≤ ENNReal.ofReal α • μ := hasDensityBound_iff_le_smul.mp h
  calc
    ∫⁻ u, f u ∂ν ≤ ∫⁻ u, f u ∂(ENNReal.ofReal α • μ) := lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal α * ∫⁻ u, f u ∂μ := by
      rw [lintegral_smul_measure, smul_eq_mul]

/-- Integrability transfers from `μ` to any measure `ν` satisfying `HasDensityBound μ ν α`. -/
theorem Integrable.of_hasDensityBound {E : Type*} [NormedAddCommGroup E]
    {μ ν : Measure S} {α : ℝ} (h : HasDensityBound μ ν α) {g : S → E} (hg : Integrable g μ) :
    Integrable g ν :=
  (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure (hasDensityBound_iff_le_smul.mp h)

/-- Bochner integral domination under `HasDensityBound`: if `0 ≤ α`, `0 ≤ᵐ[μ] g`, and
`Integrable g μ`, then `∫ u, g u ∂ν ≤ α * ∫ u, g u ∂μ`. -/
theorem integral_le_mul_of_hasDensityBound {μ ν : Measure S} {α : ℝ}
    (h : HasDensityBound μ ν α) (hα : 0 ≤ α) {g : S → ℝ}
    (hg_nn : 0 ≤ᵐ[μ] g) (hg_int : Integrable g μ) :
    ∫ u, g u ∂ν ≤ α * ∫ u, g u ∂μ := by
  have hle : ν ≤ ENNReal.ofReal α • μ := hasDensityBound_iff_le_smul.mp h
  have hnn' : 0 ≤ᵐ[ENNReal.ofReal α • μ] g :=
    (Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal α) le_rfl).ae_le hg_nn
  have hint' : Integrable g (ENNReal.ofReal α • μ) :=
    hg_int.smul_measure ENNReal.ofReal_ne_top
  calc
    ∫ u, g u ∂ν ≤ ∫ u, g u ∂(ENNReal.ofReal α • μ) := integral_mono_measure hle hnn' hint'
    _ = α * ∫ u, g u ∂μ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hα, smul_eq_mul]

/-- Non-vacuity witness on the `[Nontrivial]` space `Bool`: the Dirac mass at `true` is
density-bounded with constant `2` against the uniform probability measure on `Bool`. -/
theorem exists_hasDensityBound_bool :
    ∃ (μ ν : Measure Bool) (α : ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ HasDensityBound μ ν α := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  refine ⟨μ, Measure.dirac true, 2, hμ_prob, inferInstance, fun s _ ↦ ?_⟩
  by_cases htrue : true ∈ s
  · simp only [μ, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s)),
      Set.indicator_of_mem htrue, Pi.one_apply, add_apply, smul_apply, smul_eq_mul, mul_one]
    have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [h2, mul_add]
    calc
      (1 : ℝ≥0∞) = (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) := by
        rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      _ ≤ (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) +
          (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) * s.indicator 1 false) := le_self_add
  · simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s)), htrue]

/-- Non-tautology witness on the `[Nontrivial]` space `Bool`: mutually singular Dirac probability
measures fail `HasDensityBound` for every constant `α : ℝ`. -/
theorem exists_not_hasDensityBound_bool :
    ∃ (μ ν : Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ∀ α : ℝ, ¬ HasDensityBound μ ν α := by
  refine ⟨Measure.dirac false, Measure.dirac true, inferInstance, inferInstance, fun α h ↦ ?_⟩
  have hle := h {true} (measurableSet_singleton true)
  simp at hle

end HasDensityBound

/-! ### 2. Deterministic and time-shifted iterated actions -/

section IteratedAction

variable {S X : Type*}

/-- Deterministic `n`-step iterated action of `step : S → X → X` along a sequence `u : ℕ → S`
starting from `x₀ : X`: `iteratedAction step u x₀ 0 = x₀` and
`iteratedAction step u x₀ (n + 1) = step (u n) (iteratedAction step u x₀ n)`. -/
def iteratedAction (step : S → X → X) (u : ℕ → S) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => step (u n) (iteratedAction step u x₀ n)

/-- Time-shifted `k`-step iterated action starting from time `m`:
`iteratedActionFrom step u m x₀ 0 = x₀` and
`iteratedActionFrom step u m x₀ (k + 1) = step (u (m + k)) (iteratedActionFrom step u m x₀ k)`. -/
def iteratedActionFrom (step : S → X → X) (u : ℕ → S) (m : ℕ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => step (u (m + k)) (iteratedActionFrom step u m x₀ k)

/-- Equation for `iteratedAction` at `0`. -/
@[simp, grind =]
theorem iteratedAction_zero (step : S → X → X) (u : ℕ → S) (x₀ : X) :
    iteratedAction step u x₀ 0 = x₀ := by
  rw [iteratedAction]

/-- Equation for `iteratedAction` at `n + 1`. -/
@[simp, grind =]
theorem iteratedAction_succ (step : S → X → X) (u : ℕ → S) (x₀ : X) (n : ℕ) :
    iteratedAction step u x₀ (n + 1) = step (u n) (iteratedAction step u x₀ n) := by
  rw [iteratedAction]

/-- Equation for `iteratedActionFrom` at `0`. -/
@[simp, grind =]
theorem iteratedActionFrom_zero (step : S → X → X) (u : ℕ → S) (m : ℕ) (x₀ : X) :
    iteratedActionFrom step u m x₀ 0 = x₀ := by
  rw [iteratedActionFrom]

/-- Equation for `iteratedActionFrom` at `k + 1`. -/
@[simp, grind =]
theorem iteratedActionFrom_succ (step : S → X → X) (u : ℕ → S) (m : ℕ) (x₀ : X) (k : ℕ) :
    iteratedActionFrom step u m x₀ (k + 1) =
      step (u (m + k)) (iteratedActionFrom step u m x₀ k) := by
  rw [iteratedActionFrom]

/-- `iteratedActionFrom` equals `iteratedAction` along the shifted sequence `fun k ↦ u (m + k)`. -/
theorem iteratedActionFrom_def (step : S → X → X) (u : ℕ → S) (m : ℕ) (x₀ : X) (k : ℕ) :
    iteratedActionFrom step u m x₀ k = iteratedAction step (fun j ↦ u (m + j)) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- `iteratedActionFrom` at shift `0` agrees with `iteratedAction`. -/
@[simp, grind =]
theorem iteratedActionFrom_zero_shift (step : S → X → X) (u : ℕ → S) (x₀ : X) (k : ℕ) :
    iteratedActionFrom step u 0 x₀ k = iteratedAction step u x₀ k := by
  rw [iteratedActionFrom_def]
  simp

/-- Semigroup splitting of `iteratedAction` across `m + k`. -/
theorem iteratedAction_add (step : S → X → X) (u : ℕ → S) (x₀ : X) (m k : ℕ) :
    iteratedAction step u x₀ (m + k) =
      iteratedActionFrom step u m (iteratedAction step u x₀ m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, iteratedAction_succ, iteratedActionFrom_succ, ih]

/-- Semigroup splitting of `iteratedActionFrom` across `k₁ + k₂`. -/
theorem iteratedActionFrom_add (step : S → X → X) (u : ℕ → S) (m : ℕ) (x₀ : X) (k₁ k₂ : ℕ) :
    iteratedActionFrom step u m x₀ (k₁ + k₂) =
      iteratedActionFrom step u (m + k₁) (iteratedActionFrom step u m x₀ k₁) k₂ := by
  induction k₂ with
  | zero => simp
  | succ k₂ ih =>
    rw [← Nat.add_assoc, iteratedActionFrom_succ, iteratedActionFrom_succ, ih, Nat.add_assoc]

/-- `iteratedAction` depends only on the length-`n` prefix of `u`. -/
theorem iteratedAction_congr {step : S → X → X} {u v : ℕ → S} (x₀ : X) {n : ℕ}
    (huv : ∀ i < n, u i = v i) :
    iteratedAction step u x₀ n = iteratedAction step v x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedAction_succ]
    rw [huv n (Nat.lt_succ_self n), ih (fun i hi ↦ huv i (Nat.lt_succ_of_lt hi))]

/-- Finite-prefix version of `iteratedAction`: evaluates `n` steps from a tuple `w : Fin n → S`. -/
private def iteratedActionFin (step : S → X → X) (x₀ : X) : (n : ℕ) → (Fin n → S) → X
  | 0, _ => x₀
  | n + 1, w => step (w (Fin.last n)) (iteratedActionFin step x₀ n (fun i ↦ w i.castSucc))

private theorem iteratedActionFin_eq_iteratedAction (step : S → X → X) (x₀ : X) (u : ℕ → S)
    (n : ℕ) :
    iteratedActionFin step x₀ n (fun i : Fin n ↦ u i.val) = iteratedAction step u x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedActionFin, Fin.val_last, Fin.val_castSucc, iteratedAction_succ, ih]

private theorem measurable_iteratedActionFin [MeasurableSpace S] [MeasurableSpace X]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step)) (x₀ : X) (n : ℕ) :
    Measurable (iteratedActionFin step x₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    have h2 : Measurable (fun w : Fin (n + 1) → S ↦
        iteratedActionFin step x₀ n (fun i : Fin n ↦ w i.castSucc)) :=
      ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
    exact hstep.comp (h1.prodMk h2)

/-- Measurability of `iteratedAction` as a function of the path `u : ℕ → S`. -/
theorem measurable_iteratedAction_path [MeasurableSpace S] [MeasurableSpace X]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step)) (x₀ : X) (n : ℕ) :
    Measurable (fun u : ℕ → S ↦ iteratedAction step u x₀ n) := by
  have h_eq : (fun u : ℕ → S ↦ iteratedAction step u x₀ n) =
      fun u ↦ iteratedActionFin step x₀ n (fun i : Fin n ↦ u i.val) := by
    funext u
    exact (iteratedActionFin_eq_iteratedAction step x₀ u n).symm
  rw [h_eq]
  exact (measurable_iteratedActionFin hstep x₀ n).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)

/-- Measurability of `iteratedAction` along a sequence of measurable random inputs
`U : ℕ → Ω → S`. -/
theorem measurable_iteratedAction {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] {step : S → X → X} (hstep : Measurable (Function.uncurry step)) (x₀ : X)
    {U : ℕ → Ω → S} (hU : ∀ k, Measurable (U k)) (n : ℕ) :
    Measurable (fun ω ↦ iteratedAction step (fun k ↦ U k ω) x₀ n) :=
  (measurable_iteratedAction_path hstep x₀ n).comp (measurable_pi_iff.mpr hU)

/-- Measurability of `iteratedActionFrom` along a measurable random initial state `Z : Ω → X`
and measurable random inputs `U : ℕ → Ω → S`. -/
theorem measurable_iteratedActionFrom {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {U : ℕ → Ω → S} (hU : ∀ k, Measurable (U k)) {Z : Ω → X} (hZ : Measurable Z) (m k : ℕ) :
    Measurable (fun ω ↦ iteratedActionFrom step (fun j ↦ U j ω) m (Z ω) k) := by
  induction k with
  | zero => simpa using hZ
  | succ k ih =>
    simp only [iteratedActionFrom_succ]
    exact hstep.comp ((hU (m + k)).prodMk ih)

end IteratedAction

/-! ### 3. Cauchy–Schwarz and Jensen moment bridges -/

section MomentBridges

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Cauchy–Schwarz bridge on a probability space: if `f` and `f ^ 2` are integrable,
then `(∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P`. -/
theorem sq_integral_le_integral_sq [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    nlinarith [hab]
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2) Set.univ := (continuous_pow 2).continuousOn
  exact hconv.map_integral_le hcont isClosed_univ (ae_of_all P fun _ ↦ Set.mem_univ _) hf hf2

/-- `L^1`-from-`L^2` bridge on a probability space: if `∫ ω, (f ω) ^ 2 ∂P ≤ M`,
then `∫ ω, |f ω| ∂P ≤ Real.sqrt M`. -/
theorem integral_abs_le_sqrt_of_integral_sq_le [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hM : ∫ ω, f ω ^ 2 ∂P ≤ M) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt M := by
  have hsq_eq : (fun ω ↦ |f ω| ^ 2) = fun ω ↦ f ω ^ 2 := by
    funext ω; exact sq_abs (f ω)
  have hcs : (∫ ω, |f ω| ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
    simpa only [hsq_eq] using sq_integral_le_integral_sq hf.abs (hsq_eq.symm ▸ hf2)
  have hle : (∫ ω, |f ω| ∂P) ^ 2 ≤ M := hcs.trans hM
  have hnn : 0 ≤ ∫ ω, |f ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  calc
    ∫ ω, |f ω| ∂P = Real.sqrt ((∫ ω, |f ω| ∂P) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hle

/-- Real-power moment bridge on a probability space: if `0 < p`, `0 ≤ M`, and
`∫ ω, (f ω) ^ 2 ∂P ≤ M`, then `(∫ ω, |f ω| ∂P) ^ p ≤ M ^ (p / 2)`. -/
theorem integral_rpow_le_of_integral_sq_le [IsProbabilityMeasure P] {f : Ω → ℝ} {M p : ℝ}
    (hp : 0 < p) (hM_nn : 0 ≤ M) (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hM : ∫ ω, f ω ^ 2 ∂P ≤ M) :
    (∫ ω, |f ω| ∂P) ^ p ≤ M ^ (p / 2) := by
  have h1 := integral_abs_le_sqrt_of_integral_sq_le hf hf2 hM
  have hnn : 0 ≤ ∫ ω, |f ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  calc
    (∫ ω, |f ω| ∂P) ^ p ≤ (Real.sqrt M) ^ p := Real.rpow_le_rpow hnn h1 hp.le
    _ = (M ^ ((1 : ℝ) / 2)) ^ p := by rw [Real.sqrt_eq_rpow]
    _ = M ^ (p / 2) := by rw [← Real.rpow_mul hM_nn]; ring_nf

/-- Jensen + Cauchy–Schwarz contraction bridge: on a probability space, if `d ≥ 1`,
`0 ≤ᵐ[P] W`, `W ^ d ≤ z * Z` a.e. with `0 ≤ z`, and `∫ Z ^ 2 ≤ ρ ^ m * C` (`0 ≤ ρ`),
then `∫ W ≤ (z * Real.sqrt C) ^ (1 / d) * (ρ ^ (1 / (2 * d))) ^ m`. -/
theorem integral_le_rpow_of_pow_le_mul [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {z ρ C : ℝ} (hz : 0 ≤ z) (hρ : 0 ≤ ρ) (m : ℕ)
    {W Z : Ω → ℝ} (hW_nn : 0 ≤ᵐ[P] W) (hWZ : ∀ᵐ ω ∂P, W ω ^ d ≤ z * Z ω)
    (hW_int : Integrable W P) (hWd_int : Integrable (fun ω ↦ W ω ^ d) P)
    (hZ_int : Integrable Z P) (hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P)
    (hZ2_le : ∫ ω, Z ω ^ 2 ∂P ≤ ρ ^ m * C) :
    ∫ ω, W ω ∂P ≤ (z * Real.sqrt C) ^ (1 / (d : ℝ)) * (ρ ^ (1 / (2 * (d : ℝ)))) ^ m := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hW_int_nn : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg_of_ae hW_nn
  have hpow_le : (∫ ω, W ω ∂P) ^ d ≤ ∫ ω, W ω ^ d ∂P := by
    exact (convexOn_pow d).map_integral_le (continuous_pow d).continuousOn isClosed_Ici
      hW_nn hW_int hWd_int
  have hZ_int_le : ∫ ω, Z ω ∂P ≤ Real.sqrt (ρ ^ m * C) := by
    calc
      ∫ ω, Z ω ∂P ≤ ∫ ω, |Z ω| ∂P :=
        integral_mono hZ_int hZ_int.abs fun ω ↦ le_abs_self (Z ω)
      _ ≤ Real.sqrt (ρ ^ m * C) :=
        integral_abs_le_sqrt_of_integral_sq_le hZ_int hZ2_int hZ2_le
  have hWd_le : ∫ ω, W ω ^ d ∂P ≤ z * Real.sqrt (ρ ^ m * C) := by
    calc
      ∫ ω, W ω ^ d ∂P ≤ ∫ ω, z * Z ω ∂P :=
        integral_mono_ae hWd_int (hZ_int.const_mul z) hWZ
      _ = z * ∫ ω, Z ω ∂P := integral_const_mul z Z
      _ ≤ z * Real.sqrt (ρ ^ m * C) := mul_le_mul_of_nonneg_left hZ_int_le hz
  have hcomb : (∫ ω, W ω ∂P) ^ d ≤ z * Real.sqrt (ρ ^ m * C) := hpow_le.trans hWd_le
  have hcomb_rpow : ((∫ ω, W ω ∂P) ^ d) ^ (1 / (d : ℝ)) ≤
      (z * Real.sqrt (ρ ^ m * C)) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hW_int_nn d) hcomb (by positivity)
  have hlhs : ((∫ ω, W ω ∂P) ^ d) ^ (1 / (d : ℝ)) = ∫ ω, W ω ∂P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW_int_nn,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  rw [hlhs] at hcomb_rpow
  refine hcomb_rpow.trans_eq ?_
  rw [Real.sqrt_mul (pow_nonneg hρ m), ← mul_assoc,
    mul_right_comm z (Real.sqrt (ρ ^ m)) (Real.sqrt C),
    Real.mul_rpow (mul_nonneg hz (Real.sqrt_nonneg C)) (Real.sqrt_nonneg _)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ, ← Real.rpow_mul hρ,
    ← Real.rpow_natCast (ρ ^ (1 / (2 * (d : ℝ)))) m, ← Real.rpow_mul hρ]
  congr 1
  field_simp

end MomentBridges

end PaperLib.MeasureTheory

/-! ### 4. Multi-step contraction for independent sequences and Markov chains -/

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory

section IndependentContraction

variable {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X]

/-- One-step Lebesgue-integral contraction under independence between the current state `Z` and the
next input `V` whose law satisfies `HasDensityBound σ (P.map V) α`. -/
private theorem lintegral_step_le_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Measure S} {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {Z : Ω → X} (hZ : Measurable Z) {V : Ω → S} (hV : Measurable V)
    (hind : IndepFun Z V P) {α ρ : ℝ}
    (h_dens : HasDensityBound σ (P.map V) α)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ)
    (h_contr : ∀ x : X, ∫⁻ u, φ (step u x) ∂σ ≤ ENNReal.ofReal ρ * φ x) :
    ∫⁻ ω, φ (step (V ω) (Z ω)) ∂P ≤
      ENNReal.ofReal α * ENNReal.ofReal ρ * ∫⁻ ω, φ (Z ω) ∂P := by
  have hcomp : Measurable (fun p : X × S ↦ φ (step p.2 p.1)) :=
    hφ.comp (hstep.comp (measurable_snd.prodMk measurable_fst))
  have hprod : P.map (fun ω ↦ (Z ω, V ω)) = (P.map Z).prod (P.map V) :=
    hind.map_prod_eq_prod_map_map hZ.aemeasurable hV.aemeasurable
  have h1 : ∫⁻ ω, φ (step (V ω) (Z ω)) ∂P =
      ∫⁻ x, ∫⁻ u, φ (step u x) ∂(P.map V) ∂(P.map Z) := by
    rw [← lintegral_map hcomp (hZ.prodMk hV), hprod, lintegral_prod _ hcomp.aemeasurable]
  rw [h1]
  have h2 : ∀ x : X,
      ∫⁻ u, φ (step u x) ∂(P.map V) ≤ ENNReal.ofReal α * ENNReal.ofReal ρ * φ x := fun x ↦ by
    calc
      ∫⁻ u, φ (step u x) ∂(P.map V)
          ≤ ENNReal.ofReal α * ∫⁻ u, φ (step u x) ∂σ :=
            lintegral_le_mul_of_hasDensityBound h_dens _
      _ ≤ ENNReal.ofReal α * (ENNReal.ofReal ρ * φ x) :=
            mul_le_mul_right (h_contr x) _
      _ = ENNReal.ofReal α * ENNReal.ofReal ρ * φ x := by ring
  calc
    ∫⁻ x, ∫⁻ u, φ (step u x) ∂(P.map V) ∂(P.map Z)
        ≤ ∫⁻ x, ENNReal.ofReal α * ENNReal.ofReal ρ * φ x ∂(P.map Z) :=
          lintegral_mono h2
    _ = ENNReal.ofReal α * ENNReal.ofReal ρ * ∫⁻ x, φ x ∂(P.map Z) :=
          lintegral_const_mul _ hφ
    _ = ENNReal.ofReal α * ENNReal.ofReal ρ * ∫⁻ ω, φ (Z ω) ∂P := by
          rw [lintegral_map hφ hZ]

/-- Shifted multi-step Lebesgue-integral contraction for mutually independent driving inputs
`U : ℕ → Ω → S` whose marginals satisfy `HasDensityBound σ (P.map (U k)) α`. -/
theorem lintegral_iteratedActionFrom_le_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Measure S} {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {U : ℕ → Ω → S} (hU : ∀ k, Measurable (U k)) (hind : iIndepFun U P)
    {α ρ : ℝ} (h_dens : ∀ k, HasDensityBound σ (P.map (U k)) α)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ)
    (h_contr : ∀ x : X, ∫⁻ u, φ (step u x) ∂σ ≤ ENNReal.ofReal ρ * φ x)
    (x₀ : X) (m k : ℕ) :
    ∫⁻ ω, φ (iteratedAction step (fun j ↦ U j ω) x₀ (m + k)) ∂P ≤
      (ENNReal.ofReal α * ENNReal.ofReal ρ) ^ k *
        ∫⁻ ω, φ (iteratedAction step (fun j ↦ U j ω) x₀ m) ∂P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hZ_meas : Measurable (fun ω ↦ iteratedAction step (fun j ↦ U j ω) x₀ (m + k)) :=
      measurable_iteratedAction hstep x₀ hU (m + k)
    have hZ_ind : IndepFun (fun ω ↦ iteratedAction step (fun j ↦ U j ω) x₀ (m + k))
        (U (m + k)) P := by
      have hpre := hind.indepFun_prefix hU (m + k)
      have h_eq : (fun ω ↦ iteratedAction step (fun j ↦ U j ω) x₀ (m + k)) =
          (fun w : Fin (m + k) → S ↦ iteratedActionFin step x₀ (m + k) w) ∘
            (fun ω (i : Fin (m + k)) ↦ U i.val ω) := by
        funext ω
        exact (iteratedActionFin_eq_iteratedAction step x₀ (fun j ↦ U j ω) (m + k)).symm
      rw [h_eq]
      exact hpre.comp (measurable_iteratedActionFin hstep x₀ (m + k)) measurable_id
    have hstep_le := lintegral_step_le_of_indepFun hstep hZ_meas (hU (m + k)) hZ_ind
      (h_dens (m + k)) hφ h_contr
    rw [← Nat.add_assoc]
    simp_rw [iteratedAction_succ]
    calc
      ∫⁻ ω, φ (step (U (m + k) ω) (iteratedAction step (fun j ↦ U j ω) x₀ (m + k))) ∂P
          ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
              ∫⁻ ω, φ (iteratedAction step (fun j ↦ U j ω) x₀ (m + k)) ∂P := hstep_le
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
            ((ENNReal.ofReal α * ENNReal.ofReal ρ) ^ k *
              ∫⁻ ω, φ (iteratedAction step (fun j ↦ U j ω) x₀ m) ∂P) :=
            mul_le_mul_right ih _
      _ = (ENNReal.ofReal α * ENNReal.ofReal ρ) ^ (k + 1) *
            ∫⁻ ω, φ (iteratedAction step (fun j ↦ U j ω) x₀ m) ∂P := by
            rw [pow_succ']; ring

omit [MeasurableSpace X] in
private theorem lintegral_contraction_of_integral_contraction
    {σ : Measure S} {step : S → X → X}
    {ρ : ℝ} (hρ : 0 ≤ ρ) {ψ : X → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_int_σ : ∀ x, Integrable (fun u ↦ ψ (step u x)) σ)
    (h_contr : ∀ x : X, ∫ u, ψ (step u x) ∂σ ≤ ρ * ψ x) (x : X) :
    ∫⁻ u, ENNReal.ofReal (ψ (step u x)) ∂σ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (ψ x) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hψ_int_σ x) (ae_of_all σ fun _ ↦ hψ_nn _),
    ← ENNReal.ofReal_mul hρ]
  exact ENNReal.ofReal_le_ofReal (h_contr x)

private theorem integral_le_pow_mul_integral_of_lintegral_le
    {P : Measure Ω} {f f₀ : Ω → ℝ} {c : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (hf_nn : ∀ ω, 0 ≤ f ω) (hf₀_nn : ∀ ω, 0 ≤ f₀ ω)
    (hf_int : Integrable f P) (hf₀_int : Integrable f₀ P)
    (h_lint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤
      ENNReal.ofReal c ^ k * ∫⁻ ω, ENNReal.ofReal (f₀ ω) ∂P) :
    ∫ ω, f ω ∂P ≤ c ^ k * ∫ ω, f₀ ω ∂P := by
  have h_lhs : ENNReal.ofReal (∫ ω, f ω ∂P) = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all P hf_nn)
  have h_rhs0 : ENNReal.ofReal (∫ ω, f₀ ω ∂P) = ∫⁻ ω, ENNReal.ofReal (f₀ ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hf₀_int (ae_of_all P hf₀_nn)
  have h_rhs_nn : 0 ≤ c ^ k * ∫ ω, f₀ ω ∂P :=
    mul_nonneg (pow_nonneg hc k) (integral_nonneg hf₀_nn)
  refine (ENNReal.ofReal_le_ofReal_iff h_rhs_nn).mp ?_
  rw [h_lhs, ENNReal.ofReal_mul (pow_nonneg hc k), ENNReal.ofReal_pow hc k, h_rhs0]
  exact h_lint

/-- Shifted multi-step Bochner-integral contraction for mutually independent driving inputs
`U : ℕ → Ω → S` with density-bounded marginals `HasDensityBound σ (P.map (U k)) α`. -/
theorem integral_iteratedActionFrom_le_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Measure S} {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {U : ℕ → Ω → S} (hU : ∀ k, Measurable (U k)) (hind : iIndepFun U P)
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (h_dens : ∀ k, HasDensityBound σ (P.map (U k)) α)
    {ψ : X → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_int_σ : ∀ x, Integrable (fun u ↦ ψ (step u x)) σ)
    (h_contr : ∀ x : X, ∫ u, ψ (step u x) ∂σ ≤ ρ * ψ x)
    (x₀ : X) (m k : ℕ)
    (h_int_m : Integrable (fun ω ↦ ψ (iteratedAction step (fun j ↦ U j ω) x₀ m)) P)
    (h_int_mk : Integrable (fun ω ↦ ψ (iteratedAction step (fun j ↦ U j ω) x₀ (m + k))) P) :
    ∫ ω, ψ (iteratedAction step (fun j ↦ U j ω) x₀ (m + k)) ∂P ≤
      (α * ρ) ^ k * ∫ ω, ψ (iteratedAction step (fun j ↦ U j ω) x₀ m) ∂P := by
  have h_lint := lintegral_iteratedActionFrom_le_of_iIndepFun hstep hU hind h_dens
    hψ_meas.ennreal_ofReal
    (lintegral_contraction_of_integral_contraction hρ hψ_nn hψ_int_σ h_contr) x₀ m k
  rw [← ENNReal.ofReal_mul hα] at h_lint
  exact integral_le_pow_mul_integral_of_lintegral_le (mul_nonneg hα hρ)
    (fun _ ↦ hψ_nn _) (fun _ ↦ hψ_nn _) h_int_mk h_int_m h_lint

/-- Multi-step Bochner-integral contraction starting from `x₀` for mutually independent driving
inputs `U : ℕ → Ω → S` with density-bounded marginals `HasDensityBound σ (P.map (U k)) α`. -/
theorem integral_iteratedAction_le_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Measure S} {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {U : ℕ → Ω → S} (hU : ∀ k, Measurable (U k)) (hind : iIndepFun U P)
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (h_dens : ∀ k, HasDensityBound σ (P.map (U k)) α)
    {ψ : X → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_int_σ : ∀ x, Integrable (fun u ↦ ψ (step u x)) σ)
    (h_contr : ∀ x : X, ∫ u, ψ (step u x) ∂σ ≤ ρ * ψ x)
    (x₀ : X) (n : ℕ)
    (h_int_n : Integrable (fun ω ↦ ψ (iteratedAction step (fun j ↦ U j ω) x₀ n)) P) :
    ∫ ω, ψ (iteratedAction step (fun j ↦ U j ω) x₀ n) ∂P ≤ (α * ρ) ^ n * ψ x₀ := by
  have h0 := integral_iteratedActionFrom_le_of_iIndepFun hstep hU hind hα hρ h_dens hψ_meas
    hψ_nn hψ_int_σ h_contr x₀ 0 n (by simp) (by simpa using h_int_n)
  simpa using h0

end IndependentContraction

/-! ### 5. Multi-step contraction for homogeneous Markov chains -/

section MarkovChainContraction

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]

/-- One-step Lebesgue-integral contraction along a homogeneous Markov chain `markovChainLaw ν κ`
at step `n + 1`, using the Markov prefix property `markovChainLaw_map_prefix_succ_eq_compProd`. -/
private theorem lintegral_iteratedAction_markovChainLaw_succ_succ_le
    {ν σ : Measure S} [IsProbabilityMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {α ρ : ℝ} (h_kern_dens : ∀ y : S, HasDensityBound σ (κ y) α)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ)
    (h_contr : ∀ x : X, ∫⁻ u, φ (step u x) ∂σ ≤ ENNReal.ofReal ρ * φ x)
    (x₀ : X) (n : ℕ) :
    ∫⁻ u, φ (iteratedAction step u x₀ (n + 2)) ∂(markovChainLaw ν κ) ≤
      ENNReal.ofReal α * ENNReal.ofReal ρ *
        ∫⁻ u, φ (iteratedAction step u x₀ (n + 1)) ∂(markovChainLaw ν κ) := by
  have hF_meas : Measurable (iteratedActionFin step x₀ (n + 1)) :=
    measurable_iteratedActionFin hstep x₀ (n + 1)
  have hpair_meas : Measurable
      (fun u : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ u i.val), u (n + 1))) := by fun_prop
  have hcomp_meas : Measurable
      (fun p : (Fin (n + 1) → S) × S ↦ φ (step p.2 (iteratedActionFin step x₀ (n + 1) p.1))) :=
    hφ.comp (hstep.comp (measurable_snd.prodMk (hF_meas.comp measurable_fst)))
  have h_lhs :
      ∫⁻ u, φ (iteratedAction step u x₀ (n + 2)) ∂(markovChainLaw ν κ) =
        ∫⁻ p, φ (step p.2 (iteratedActionFin step x₀ (n + 1) p.1))
          ∂((markovChainLaw ν κ).map
            (fun u : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ u i.val), u (n + 1)))) := by
    rw [lintegral_map hcomp_meas hpair_meas]
    refine lintegral_congr fun u ↦ ?_
    simp only [iteratedAction_succ, iteratedActionFin_eq_iteratedAction]
  rw [h_lhs, markovChainLaw_map_prefix_succ_eq_compProd ν κ n,
    Measure.lintegral_compProd hcomp_meas]
  have h_inner : ∀ w : Fin (n + 1) → S,
      ∫⁻ y, φ (step y (iteratedActionFin step x₀ (n + 1) w)) ∂
          (κ.comap (fun w' : Fin (n + 1) → S ↦ w' (Fin.last n))
            (measurable_pi_apply (Fin.last n)) w) ≤
        ENNReal.ofReal α * ENNReal.ofReal ρ * φ (iteratedActionFin step x₀ (n + 1) w) := by
    intro w
    rw [Kernel.comap_apply]
    calc
      ∫⁻ y, φ (step y (iteratedActionFin step x₀ (n + 1) w)) ∂(κ (w (Fin.last n)))
          ≤ ENNReal.ofReal α *
              ∫⁻ y, φ (step y (iteratedActionFin step x₀ (n + 1) w)) ∂σ :=
            lintegral_le_mul_of_hasDensityBound (h_kern_dens (w (Fin.last n))) _
      _ ≤ ENNReal.ofReal α * (ENNReal.ofReal ρ * φ (iteratedActionFin step x₀ (n + 1) w)) :=
            mul_le_mul_right (h_contr _) _
      _ = ENNReal.ofReal α * ENNReal.ofReal ρ * φ (iteratedActionFin step x₀ (n + 1) w) := by
            ring
  calc
    ∫⁻ w, ∫⁻ y, φ (step y (iteratedActionFin step x₀ (n + 1) w)) ∂
        (κ.comap (fun w' : Fin (n + 1) → S ↦ w' (Fin.last n))
          (measurable_pi_apply (Fin.last n)) w)
        ∂((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val)
      ≤ ∫⁻ w, ENNReal.ofReal α * ENNReal.ofReal ρ *
          φ (iteratedActionFin step x₀ (n + 1) w)
          ∂((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val) :=
        lintegral_mono h_inner
    _ = ENNReal.ofReal α * ENNReal.ofReal ρ *
        ∫⁻ w, φ (iteratedActionFin step x₀ (n + 1) w)
          ∂((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val) :=
        lintegral_const_mul _ (hφ.comp hF_meas)
    _ = ENNReal.ofReal α * ENNReal.ofReal ρ *
        ∫⁻ u, φ (iteratedAction step u x₀ (n + 1)) ∂(markovChainLaw ν κ) := by
        congr 1
        rw [lintegral_map (f := fun w ↦ φ (iteratedActionFin step x₀ (n + 1) w))
          (hφ.comp hF_meas) (by fun_prop)]
        refine lintegral_congr fun u ↦ ?_
        rw [iteratedActionFin_eq_iteratedAction]

/-- Initial-step Lebesgue-integral contraction at time `1` for `markovChainLaw ν κ`. -/
private theorem lintegral_iteratedAction_markovChainLaw_one_le
    {ν σ : Measure S} {κ : Kernel S S} [IsMarkovKernel κ]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {α ρ : ℝ} (h_init_dens : HasDensityBound σ ν α)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ)
    (h_contr : ∀ x : X, ∫⁻ u, φ (step u x) ∂σ ≤ ENNReal.ofReal ρ * φ x)
    (x₀ : X) :
    ∫⁻ u, φ (iteratedAction step u x₀ 1) ∂(markovChainLaw ν κ) ≤
      ENNReal.ofReal α * ENNReal.ofReal ρ * φ x₀ := by
  have h1 : Measurable (fun s : S ↦ φ (step s x₀)) :=
    hφ.comp (hstep.comp (measurable_id.prodMk measurable_const))
  have h_lhs : ∫⁻ u, φ (iteratedAction step u x₀ 1) ∂(markovChainLaw ν κ) =
      ∫⁻ s, φ (step s x₀) ∂((markovChainLaw ν κ).map (fun u : ℕ → S ↦ u 0)) := by
    rw [lintegral_map h1 (measurable_pi_apply 0)]
    rfl
  rw [h_lhs, markovChainLaw_map_eval_zero]
  calc
    ∫⁻ s, φ (step s x₀) ∂ν ≤ ENNReal.ofReal α * ∫⁻ s, φ (step s x₀) ∂σ :=
      lintegral_le_mul_of_hasDensityBound h_init_dens _
    _ ≤ ENNReal.ofReal α * (ENNReal.ofReal ρ * φ x₀) := mul_le_mul_right (h_contr x₀) _
    _ = ENNReal.ofReal α * ENNReal.ofReal ρ * φ x₀ := by ring

/-- Shifted multi-step Lebesgue-integral contraction for a homogeneous Markov driving chain
`markovChainLaw ν κ` whose initial law `ν` and transition kernel `κ` satisfy
`HasDensityBound σ _ α`. -/
theorem lintegral_iteratedActionFrom_markovChainLaw_le
    {ν σ : Measure S} [IsProbabilityMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {α ρ : ℝ} (h_init_dens : HasDensityBound σ ν α)
    (h_kern_dens : ∀ y : S, HasDensityBound σ (κ y) α)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ)
    (h_contr : ∀ x : X, ∫⁻ u, φ (step u x) ∂σ ≤ ENNReal.ofReal ρ * φ x)
    (x₀ : X) (m k : ℕ) :
    ∫⁻ u, φ (iteratedAction step u x₀ (m + k)) ∂(markovChainLaw ν κ) ≤
      (ENNReal.ofReal α * ENNReal.ofReal ρ) ^ k *
        ∫⁻ u, φ (iteratedAction step u x₀ m) ∂(markovChainLaw ν κ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep_le :
        ∫⁻ u, φ (iteratedAction step u x₀ (m + k + 1)) ∂(markovChainLaw ν κ) ≤
          ENNReal.ofReal α * ENNReal.ofReal ρ *
            ∫⁻ u, φ (iteratedAction step u x₀ (m + k)) ∂(markovChainLaw ν κ) := by
      cases hmk : m + k with
      | zero =>
        have h1 := lintegral_iteratedAction_markovChainLaw_one_le (κ := κ) hstep h_init_dens hφ
          h_contr x₀
        simpa [lintegral_const, measure_univ] using h1
      | succ j =>
        exact lintegral_iteratedAction_markovChainLaw_succ_succ_le hstep h_kern_dens hφ h_contr x₀ j
    rw [← Nat.add_assoc]
    calc
      ∫⁻ u, φ (iteratedAction step u x₀ (m + k + 1)) ∂(markovChainLaw ν κ)
          ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
              ∫⁻ u, φ (iteratedAction step u x₀ (m + k)) ∂(markovChainLaw ν κ) := hstep_le
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
            ((ENNReal.ofReal α * ENNReal.ofReal ρ) ^ k *
              ∫⁻ u, φ (iteratedAction step u x₀ m) ∂(markovChainLaw ν κ)) :=
            mul_le_mul_right ih _
      _ = (ENNReal.ofReal α * ENNReal.ofReal ρ) ^ (k + 1) *
            ∫⁻ u, φ (iteratedAction step u x₀ m) ∂(markovChainLaw ν κ) := by
            rw [pow_succ']; ring

/-- Shifted multi-step Bochner-integral contraction for a homogeneous Markov driving chain
`markovChainLaw ν κ` whose initial law `ν` and transition kernel `κ` are density-bounded by `α`
with respect to `σ`. -/
theorem integral_iteratedActionFrom_markovChainLaw_le
    {ν σ : Measure S} [IsProbabilityMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (h_init_dens : HasDensityBound σ ν α)
    (h_kern_dens : ∀ y : S, HasDensityBound σ (κ y) α)
    {ψ : X → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_int_σ : ∀ x, Integrable (fun u ↦ ψ (step u x)) σ)
    (h_contr : ∀ x : X, ∫ u, ψ (step u x) ∂σ ≤ ρ * ψ x)
    (x₀ : X) (m k : ℕ)
    (h_int_m : Integrable (fun u ↦ ψ (iteratedAction step u x₀ m)) (markovChainLaw ν κ))
    (h_int_mk : Integrable (fun u ↦ ψ (iteratedAction step u x₀ (m + k))) (markovChainLaw ν κ)) :
    ∫ u, ψ (iteratedAction step u x₀ (m + k)) ∂(markovChainLaw ν κ) ≤
      (α * ρ) ^ k * ∫ u, ψ (iteratedAction step u x₀ m) ∂(markovChainLaw ν κ) := by
  have h_lint := lintegral_iteratedActionFrom_markovChainLaw_le hstep h_init_dens h_kern_dens
    hψ_meas.ennreal_ofReal
    (lintegral_contraction_of_integral_contraction hρ hψ_nn hψ_int_σ h_contr) x₀ m k
  rw [← ENNReal.ofReal_mul hα] at h_lint
  exact integral_le_pow_mul_integral_of_lintegral_le (mul_nonneg hα hρ)
    (fun _ ↦ hψ_nn _) (fun _ ↦ hψ_nn _) h_int_mk h_int_m h_lint

/-- Multi-step Bochner-integral contraction starting from `x₀` for a homogeneous Markov driving
chain `markovChainLaw ν κ` whose initial law `ν` and transition kernel `κ` are density-bounded
by `α` with respect to `σ`. -/
theorem integral_iteratedAction_markovChainLaw_le
    {ν σ : Measure S} [IsProbabilityMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (h_init_dens : HasDensityBound σ ν α)
    (h_kern_dens : ∀ y : S, HasDensityBound σ (κ y) α)
    {ψ : X → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_int_σ : ∀ x, Integrable (fun u ↦ ψ (step u x)) σ)
    (h_contr : ∀ x : X, ∫ u, ψ (step u x) ∂σ ≤ ρ * ψ x)
    (x₀ : X) (n : ℕ)
    (h_int_n : Integrable (fun u ↦ ψ (iteratedAction step u x₀ n)) (markovChainLaw ν κ)) :
    ∫ u, ψ (iteratedAction step u x₀ n) ∂(markovChainLaw ν κ) ≤ (α * ρ) ^ n * ψ x₀ := by
  have h0 := integral_iteratedActionFrom_markovChainLaw_le hstep hα hρ h_init_dens h_kern_dens
    hψ_meas hψ_nn hψ_int_σ h_contr x₀ 0 n (by simp) (by simpa using h_int_n)
  simpa using h0

/-- Shifted multi-step Lebesgue-integral contraction for a homogeneous Markov driving chain
`markovChainLaw ν κ` assuming density bounds **only on the transition kernel `κ`** (no assumption on
the initial law `ν`), provided `step` is deterministically non-expansive on `φ`:
- when `m ≥ 1`, all `k` transitions use `h_kern_dens` and yield `(α * ρ) ^ k`;
- when `m = 0` and `k ≥ 1`, step `0` is bounded by non-expansiveness and the remaining `k - 1`
  transitions contract, yielding `(α * ρ) ^ (k - 1)`. -/
theorem lintegral_iteratedActionFrom_markovChainLaw_le_of_nonexpansive
    {ν σ : Measure S} [IsProbabilityMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {α ρ : ℝ} (h_kern_dens : ∀ y : S, HasDensityBound σ (κ y) α)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ)
    (h_nonexp : ∀ s x, φ (step s x) ≤ φ x)
    (h_contr : ∀ x : X, ∫⁻ u, φ (step u x) ∂σ ≤ ENNReal.ofReal ρ * φ x)
    (x₀ : X) (m k : ℕ) :
    ∫⁻ u, φ (iteratedAction step u x₀ (m + k)) ∂(markovChainLaw ν κ) ≤
      (ENNReal.ofReal α * ENNReal.ofReal ρ) ^ (if m = 0 then k - 1 else k) *
        ∫⁻ u, φ (iteratedAction step u x₀ m) ∂(markovChainLaw ν κ) := by
  cases m with
  | zero =>
    simp only [↓reduceIte, zero_add, iteratedAction_zero, lintegral_const, measure_univ, mul_one]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      induction k with
      | zero =>
        simp only [zero_add, pow_zero, one_mul, iteratedAction_succ, iteratedAction_zero]
        calc
          ∫⁻ u, φ (step (u 0) x₀) ∂(markovChainLaw ν κ)
              ≤ ∫⁻ _, φ x₀ ∂(markovChainLaw ν κ) := lintegral_mono fun u ↦ h_nonexp (u 0) x₀
          _ = φ x₀ := by simp [lintegral_const, measure_univ]
      | succ k ih =>
        calc
          ∫⁻ u, φ (iteratedAction step u x₀ (k + 2)) ∂(markovChainLaw ν κ)
              ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
                  ∫⁻ u, φ (iteratedAction step u x₀ (k + 1)) ∂(markovChainLaw ν κ) :=
                lintegral_iteratedAction_markovChainLaw_succ_succ_le hstep h_kern_dens hφ h_contr
                  x₀ k
          _ ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
                ((ENNReal.ofReal α * ENNReal.ofReal ρ) ^ k * φ x₀) :=
                mul_le_mul_right ih _
          _ = (ENNReal.ofReal α * ENNReal.ofReal ρ) ^ (k + 1) * φ x₀ := by
                rw [pow_succ']; ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + 1 + (k + 1) = (m + k) + 2 by omega]
      calc
        ∫⁻ u, φ (iteratedAction step u x₀ ((m + k) + 2)) ∂(markovChainLaw ν κ)
            ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
                ∫⁻ u, φ (iteratedAction step u x₀ ((m + k) + 1)) ∂(markovChainLaw ν κ) :=
              lintegral_iteratedAction_markovChainLaw_succ_succ_le hstep h_kern_dens hφ h_contr
                x₀ (m + k)
        _ = ENNReal.ofReal α * ENNReal.ofReal ρ *
              ∫⁻ u, φ (iteratedAction step u x₀ (m + 1 + k)) ∂(markovChainLaw ν κ) := by
              rw [show m + k + 1 = m + 1 + k by omega]
        _ ≤ ENNReal.ofReal α * ENNReal.ofReal ρ *
              ((ENNReal.ofReal α * ENNReal.ofReal ρ) ^ k *
                ∫⁻ u, φ (iteratedAction step u x₀ (m + 1)) ∂(markovChainLaw ν κ)) :=
              mul_le_mul_right ih _
        _ = (ENNReal.ofReal α * ENNReal.ofReal ρ) ^ (k + 1) *
              ∫⁻ u, φ (iteratedAction step u x₀ (m + 1)) ∂(markovChainLaw ν κ) := by
              rw [pow_succ']; ring

/-- Multi-step Bochner-integral contraction starting from `x₀` for a homogeneous Markov driving
chain `markovChainLaw ν κ` with **arbitrary** initial law `ν` and `α`-density-bounded transition
kernel `κ`, assuming deterministic non-expansiveness `ψ (step s x) ≤ ψ x`. -/
theorem integral_iteratedAction_markovChainLaw_le_of_nonexpansive
    {ν σ : Measure S} [IsProbabilityMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {step : S → X → X} (hstep : Measurable (Function.uncurry step))
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (h_kern_dens : ∀ y : S, HasDensityBound σ (κ y) α)
    {ψ : X → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (h_nonexp : ∀ s x, ψ (step s x) ≤ ψ x)
    (hψ_int_σ : ∀ x, Integrable (fun u ↦ ψ (step u x)) σ)
    (h_contr : ∀ x : X, ∫ u, ψ (step u x) ∂σ ≤ ρ * ψ x)
    (x₀ : X) (n : ℕ)
    (h_int_n : Integrable (fun u ↦ ψ (iteratedAction step u x₀ n)) (markovChainLaw ν κ)) :
    ∫ u, ψ (iteratedAction step u x₀ n) ∂(markovChainLaw ν κ) ≤ (α * ρ) ^ (n - 1) * ψ x₀ := by
  have h_lint := lintegral_iteratedActionFrom_markovChainLaw_le_of_nonexpansive
    (ν := ν) (κ := κ) hstep h_kern_dens hψ_meas.ennreal_ofReal
    (fun s x ↦ ENNReal.ofReal_le_ofReal (h_nonexp s x))
    (lintegral_contraction_of_integral_contraction hρ hψ_nn hψ_int_σ h_contr) x₀ 0 n
  simp only [↓reduceIte, zero_add, iteratedAction_zero, lintegral_const, measure_univ,
    mul_one] at h_lint
  rw [← ENNReal.ofReal_mul hα] at h_lint
  have hres := integral_le_pow_mul_integral_of_lintegral_le (mul_nonneg hα hρ)
    (fun _ ↦ hψ_nn _) (fun _ ↦ hψ_nn x₀) h_int_n (integrable_const _) (by
      simpa [lintegral_const] using h_lint)
  simpa using hres

end MarkovChainContraction

end PaperLib.ProbabilityTheory
