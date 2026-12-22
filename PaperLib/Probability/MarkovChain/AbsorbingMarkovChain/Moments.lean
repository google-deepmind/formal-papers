module

public import PaperLib.Probability.MarkovChain.AbsorbingMarkovChain.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Second Moments and Absorption-Time Variance for Finite Absorbing Markov Chains

This module develops the second-moment and variance theory of first absorption times for finite
absorbing Markov chains:

1. **Tail-sum second-moment identity (`PaperLib.MeasureTheory`)**: using the odd-integer identity
   `n ^ 2 = ∑ k ∈ Finset.range n, (2 * k + 1)` (`PaperLib.MeasureTheory.sq_nat_eq_sum_odd`), we
   express `(ENat.toENNReal t) ^ 2` for `t : WithTop ℕ` as an indicator series
   (`PaperLib.MeasureTheory.enat_toENNReal_sq_eq_tsum_indicator`), deduce the Lebesgue tail-sum
   formula
   `∫⁻ ω, (ENat.toENNReal (τ ω)) ^ 2 ∂μ = ∑' k, (2 * k + 1) * μ {ω | k + 1 ≤ τ ω}`
   (`PaperLib.MeasureTheory.lintegral_toENNReal_sq_eq_tsum_measure_ge_succ`), and prove `L²(μ)`
   membership and `ENNReal.ofReal` integral compatibility whenever the weighted tail series is
   finite (`PaperLib.MeasureTheory.memLp_toReal_toENNReal_two_of_tsum_ne_top`).
2. **Real-valued absorption time and `L²` integrability**: we define the real-valued coordinate
   absorption time `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal` and prove, for every
   absorbing block pair `PaperLib.Matrix.IsAbsorbingBlock Q R`,
   `MemLp (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ) 2` from every starting state
   (`PaperLib.Matrix.IsAbsorbingBlock.memLp_absorptionTimeReal`) via uniform geometric block decay,
   together with exact first-moment formulas from transient and absorbing states
   (`PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_inl`,
   `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_inr`).
3. **First-step Poisson equation, fundamental-matrix variance formula, and uniform bound**: from
   the one-step shift identity and Markov property, we establish the second-moment Poisson
   recurrence (`PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_firstStep`), solve
   it in closed form via the fundamental matrix `N = (1 - Q)⁻¹`
   (`PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_eq`,
   `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_eq_two_mul_sub`,
   `PaperLib.Matrix.IsAbsorbingBlock.variance_absorptionTimeReal_eq`), and deduce the uniform upper
   bound `Var_x(τ) ≤ E_x[τ^2] ≤ 2 B^2` whenever `‖N 1‖_∞ ≤ B`
   (`PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_le_two_mul_sq`,
   `PaperLib.Matrix.IsAbsorbingBlock.variance_absorptionTimeReal_le_two_mul_sq`).
4. **Concrete witness**: exact second moment `20 / 9` and variance `4 / 9` for the 3-state
   absorbing chain (`PaperLib.Matrix.integral_absorptionTimeReal_sq_threeState`,
   `PaperLib.Matrix.variance_absorptionTimeReal_threeState`).

## Main declarations

* `PaperLib.MeasureTheory.sq_nat_eq_sum_odd`,
  `PaperLib.MeasureTheory.enat_toENNReal_sq_eq_tsum_indicator`,
  `PaperLib.MeasureTheory.lintegral_toENNReal_sq_eq_tsum_measure_ge_succ`,
  `PaperLib.MeasureTheory.memLp_toReal_toENNReal_two_of_tsum_ne_top`.
* `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal`,
  `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal_def`,
  `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal_nonneg`,
  `PaperLib.ProbabilityTheory.Kernel.measurable_absorptionTimeReal`,
  `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState.ae_absorptionTimeReal_eq_zero`,
  `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState.memLp_absorptionTimeReal`,
  `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState.integral_absorptionTimeReal_eq_zero`,
  `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState.integral_absorptionTimeReal_sq_eq_zero`,
  `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState.variance_absorptionTimeReal_eq_zero`.
* `PaperLib.Matrix.IsAbsorbingBlock.memLp_absorptionTimeReal`,
  `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_inl`,
  `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_inr`,
  `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_inr`,
  `PaperLib.Matrix.IsAbsorbingBlock.variance_absorptionTimeReal_inr`,
  `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_firstStep`,
  `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_eq`,
  `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_eq_two_mul_sub`,
  `PaperLib.Matrix.IsAbsorbingBlock.variance_absorptionTimeReal_eq`,
  `PaperLib.Matrix.IsAbsorbingBlock.integral_absorptionTimeReal_sq_le_two_mul_sq`,
  `PaperLib.Matrix.IsAbsorbingBlock.variance_absorptionTimeReal_le_two_mul_sq`.
* `PaperLib.Matrix.integral_absorptionTimeReal_threeState`,
  `PaperLib.Matrix.integral_absorptionTimeReal_sq_threeState`,
  `PaperLib.Matrix.variance_absorptionTimeReal_threeState`.

## References

* J. R. Norris, *Markov Chains*, Cambridge Univ. Press, 1997, doi:10.1017/cbo9780511810633.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
* J. N. Darroch and E. Seneta, *On quasi-stationary distributions in absorbing discrete-time
  finite Markov chains*, J. Appl. Probab. 2 (1965), 88–100, doi:10.1017/s0021900200031600.
* J. N. Darroch and E. Seneta, *On quasi-stationary distributions in absorbing continuous-time
  finite Markov chains*, J. Appl. Probab. 4 (1967), 192–196, doi:10.1017/s0021900200025341.
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Springer, 1976.
* Zeyi Chen, *Utilitarian Welfare Optimization in the Generalized Vertex Coloring Games: An
  Implication to Venue Selection in Events Planning*, arXiv:2206.09153 (2022) (source licensed
  under CC BY 4.0).

## Tags

Markov chain, absorbing Markov chain, absorption time, second moment, variance, fundamental matrix
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Part 1: Tail-Sum Second-Moment Formula for `WithTop ℕ`-Valued Random Variables -/

namespace PaperLib.MeasureTheory

private lemma toENNReal_withTop_top : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ :=
  ENat.toENNReal_top

private lemma toENNReal_withTop_zero : ENat.toENNReal (0 : WithTop ℕ) = 0 :=
  ENat.toENNReal_zero

private lemma toENNReal_withTop_coe (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) :=
  ENat.toENNReal_coe n

private lemma toENNReal_withTop_ne_top (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) ≠ ⊤ := by
  rw [toENNReal_withTop_coe]
  exact ENNReal.natCast_ne_top n

/-- Every natural square `n ^ 2` equals the sum of the first `n` odd numbers `2 * k + 1`. -/
theorem sq_nat_eq_sum_odd (n : ℕ) : n ^ 2 = ∑ k ∈ Finset.range n, (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private lemma tsum_odd_ennreal_eq_top :
    (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞)) = ⊤ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
  have hsum : (∑ k ∈ Finset.range n, ((2 * k + 1 : ℕ) : ℝ≥0∞)) = ((n ^ 2 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_sum, ← sq_nat_eq_sum_odd]
  have hle : n ≤ n ^ 2 := by
    rcases n with _ | n
    · simp
    · nlinarith
  have hr_le : (r : ℝ≥0∞) ≤ ((n ^ 2 : ℕ) : ℝ≥0∞) := by
    have h1 : (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn.le
    exact h1.trans (Nat.cast_le.mpr hle)
  exact hr_le.trans
    (hsum ▸ le_iSup (fun m ↦ ∑ k ∈ Finset.range m, ((2 * k + 1 : ℕ) : ℝ≥0∞)) n)

/-- For every `t : WithTop ℕ`, `(ENat.toENNReal t) ^ 2` equals the weighted indicator series
`∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) * {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ t}.indicator 1 k`. -/
theorem enat_toENNReal_sq_eq_tsum_indicator (t : WithTop ℕ) :
    (ENat.toENNReal t) ^ 2 =
      ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ t}.indicator 1 k := by
  induction t using WithTop.recTopCoe with
  | top =>
    have hind : ∀ k : ℕ,
        {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ (⊤ : WithTop ℕ)}.indicator (1 : ℕ → ℝ≥0∞) k = 1 :=
      fun k ↦ Set.indicator_of_mem (le_top : ((k + 1 : ℕ) : WithTop ℕ) ≤ ⊤) _
    simp_rw [hind, mul_one]
    rw [toENNReal_withTop_top, ENNReal.top_pow two_ne_zero, tsum_odd_ennreal_eq_top]
  | coe n =>
    have hcoe : ENat.toENNReal (WithTop.some n) = (n : ℝ≥0∞) := ENat.toENNReal_coe n
    rw [hcoe, ← Nat.cast_pow, sq_nat_eq_sum_odd n, Nat.cast_sum]
    symm
    refine (tsum_eq_sum (s := Finset.range n) fun k hk ↦ ?_).trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · have hnot : k ∉ {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ WithTop.some n} := by
        simp only [Set.mem_ofPred_eq]
        change ¬ (WithTop.some (k + 1) ≤ WithTop.some n)
        rw [WithTop.coe_le_coe]
        have hlt : ¬ k < n := mt Finset.mem_range.mpr hk
        omega
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · have hmem : k ∈ {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ WithTop.some n} := by
        simp only [Set.mem_ofPred_eq]
        change WithTop.some (k + 1) ≤ WithTop.some n
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      rw [Set.indicator_of_mem hmem]
      simp

/-- **Tail-sum second-moment formula.** For any measure `μ` and measurable random variable
`τ : Ω → WithTop ℕ`, the Lebesgue integral of `(ENat.toENNReal ∘ τ) ^ 2` equals
`∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) * μ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω}`. -/
theorem lintegral_toENNReal_sq_eq_tsum_measure_ge_succ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, (ENat.toENNReal (τ ω)) ^ 2 ∂μ =
      ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) * μ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
  simp_rw [enat_toENNReal_sq_eq_tsum_indicator]
  have hmeas (k : ℕ) :
      MeasurableSet {ω : Ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
    (measurableSet_Ici : MeasurableSet (Set.Ici ((k + 1 : ℕ) : WithTop ℕ))).preimage hτ
  let f : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ((2 * k + 1 : ℕ) : ℝ≥0∞) *
    {ω' : Ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator 1 ω
  have hf_meas (k : ℕ) : Measurable (f k) :=
    Measurable.const_mul ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hmeas k)) _
  have hterm :
      (fun ω : Ω ↦ ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω}.indicator 1 k) =
      fun ω : Ω ↦ ∑' k : ℕ, f k ω := by
    ext ω
    refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    by_cases h : ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω
    · have h1 : k ∈ {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := h
      have h2 : ω ∈ {ω' : Ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · have h1 : k ∉ {k : ℕ | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := h
      have h2 : ω ∉ {ω' : Ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := h
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hterm]
  refine (lintegral_tsum fun k ↦ (hf_meas k).aemeasurable).trans (tsum_congr fun k ↦ ?_)
  dsimp only [f]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (2 * k + 1)),
    lintegral_indicator_one (hmeas k)]

/-- **Second-moment `L²` integrability from finite weighted tail sum.** Whenever the odd-weighted
tail series of a measurable `τ : Ω → WithTop ℕ` is finite under `μ`, `τ` is almost surely finite,
`ω ↦ (ENat.toENNReal (τ ω)).toReal` belongs to `MemLp · 2 μ`, and `ENNReal.ofReal` of its Bochner
second moment recovers the Lebesgue second moment. -/
theorem memLp_toReal_toENNReal_two_of_tsum_ne_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (hfin : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
      μ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω}) ≠ ⊤) :
    (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧
      MemLp (fun ω ↦ (ENat.toENNReal (τ ω)).toReal) 2 μ ∧
      ENNReal.ofReal (∫ ω, ((ENat.toENNReal (τ ω)).toReal) ^ 2 ∂μ) =
        ∫⁻ ω, (ENat.toENNReal (τ ω)) ^ 2 ∂μ := by
  have hlin_ne : ∫⁻ ω, (ENat.toENNReal (τ ω)) ^ 2 ∂μ ≠ ⊤ := by
    rw [lintegral_toENNReal_sq_eq_tsum_measure_ge_succ μ hτ]
    exact hfin
  have htoENN : Measurable fun ω ↦ ENat.toENNReal (τ ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ
  have hf_meas : Measurable fun ω ↦ (ENat.toENNReal (τ ω)).toReal :=
    ENNReal.measurable_toReal.comp htoENN
  have hae_ne : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
    filter_upwards [ae_lt_top (htoENN.pow_const 2) hlin_ne] with ω hω htop
    rw [htop, toENNReal_withTop_top, ENNReal.top_pow two_ne_zero] at hω
    exact lt_irrefl ⊤ hω
  have hmem : MemLp (fun ω ↦ (ENat.toENNReal (τ ω)).toReal) 2 μ := by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm one_le_two,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
        ENNReal.ofNat_ne_top hf_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine (lintegral_mono fun ω ↦ ?_).trans_lt hlin_ne.lt_top
    have henorm : ‖(ENat.toENNReal (τ ω)).toReal‖ₑ = ENNReal.ofReal (ENat.toENNReal (τ ω)).toReal :=
      Real.eNorm_of_nonneg ENNReal.toReal_nonneg
    rw [henorm, ENNReal.rpow_two]
    exact pow_le_pow_left₀ zero_le ENNReal.ofReal_toReal_le 2
  have hsq_int : Integrable (fun ω ↦ ((ENat.toENNReal (τ ω)).toReal) ^ 2) μ :=
    hmem.integrable_sq
  have hofReal : ENNReal.ofReal (∫ ω, ((ENat.toENNReal (τ ω)).toReal) ^ 2 ∂μ) =
      ∫⁻ ω, (ENat.toENNReal (τ ω)) ^ 2 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
      hsq_int.aestronglyMeasurable]
    have hae_eq : (fun ω ↦ ENNReal.ofReal (((ENat.toENNReal (τ ω)).toReal) ^ 2)) =ᵐ[μ]
        (fun ω ↦ (ENat.toENNReal (τ ω)) ^ 2) := by
      filter_upwards [hae_ne] with ω hω
      have hne : ENat.toENNReal (τ ω) ≠ ⊤ := by
        induction h : τ ω using WithTop.recTopCoe with
        | top => exact absurd h hω
        | coe n => exact toENNReal_withTop_ne_top n
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
    rw [lintegral_congr_ae hae_eq, ENNReal.ofReal_toReal hlin_ne]
  exact ⟨hae_ne, hmem, hofReal⟩

end PaperLib.MeasureTheory

/-! ### Part 2: Real-Valued Absorption Time and `L²` Integrability -/

namespace PaperLib.ProbabilityTheory.Kernel

section AbsorptionTimeDef

variable {S : Type*} [MeasurableSpace S]

/-- The real-valued first absorption time along a coordinate trajectory `ω : ℕ → S` for a
transition kernel `κ : Kernel S S`, obtained by applying `ENNReal.toReal` to the extended-natural
first entrance time into `{y : S | IsAbsorbingState κ y}`. -/
@[expose]
noncomputable def absorptionTimeReal (κ : Kernel S S) (ω : ℕ → S) : ℝ :=
  (ENat.toENNReal (Function.hittingAfter ω {y : S | IsAbsorbingState κ y} 0)).toReal

/-- Definitional equality for `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal`. -/
theorem absorptionTimeReal_def (κ : Kernel S S) (ω : ℕ → S) :
    absorptionTimeReal κ ω =
      (ENat.toENNReal
        (Function.hittingAfter ω {y : S | IsAbsorbingState κ y} 0)).toReal :=
  rfl

/-- `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal` is pointwise nonnegative. -/
theorem absorptionTimeReal_nonneg (κ : Kernel S S) (ω : ℕ → S) :
    0 ≤ absorptionTimeReal κ ω :=
  ENNReal.toReal_nonneg

/-- On a finite state space with measurable singletons,
`PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal` is measurable on path space. -/
@[fun_prop]
theorem measurable_absorptionTimeReal [Finite S] [MeasurableSingletonClass S]
    (κ : Kernel S S) :
    Measurable (absorptionTimeReal κ) :=
  ENNReal.measurable_toReal.comp
    ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_isAbsorbingState κ)).measurable')

/-- Starting at an absorbing state `x`, `absorptionTimeReal κ` vanishes almost surely. -/
theorem IsAbsorbingState.ae_absorptionTimeReal_eq_zero [Finite S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {x : S} (hx : IsAbsorbingState κ x) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, absorptionTimeReal κ ω = 0 := by
  filter_upwards [κ.ae_eval_zero_mem_of_mem (measurableSet_isAbsorbingState κ) hx] with ω hω
  have h0 : Function.hittingAfter ω {y : S | IsAbsorbingState κ y} 0 = 0 :=
    le_bot_iff.mp (Function.hittingAfter_le_of_mem (f := ω)
      (A := {y : S | IsAbsorbingState κ y}) le_rfl hω)
  have hzero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  rw [absorptionTimeReal_def, h0, hzero, ENNReal.toReal_zero]

/-- Starting at an absorbing state `x`, `absorptionTimeReal κ` belongs to `L²`. -/
theorem IsAbsorbingState.memLp_absorptionTimeReal [Finite S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {x : S} (hx : IsAbsorbingState κ x) :
    MemLp (absorptionTimeReal κ) 2 (markovChainLaw (Measure.dirac x) κ) :=
  (memLp_const (0 : ℝ)).ae_eq (hx.ae_absorptionTimeReal_eq_zero.mono fun _ h ↦ h.symm)

/-- Starting at an absorbing state `x`, the expected real-valued absorption time is `0`. -/
theorem IsAbsorbingState.integral_absorptionTimeReal_eq_zero [Finite S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {x : S} (hx : IsAbsorbingState κ x) :
    ∫ ω, absorptionTimeReal κ ω ∂markovChainLaw (Measure.dirac x) κ = 0 := by
  rw [integral_congr_ae hx.ae_absorptionTimeReal_eq_zero]
  simp

/-- Starting at an absorbing state `x`, the second moment of `absorptionTimeReal κ` is `0`. -/
theorem IsAbsorbingState.integral_absorptionTimeReal_sq_eq_zero [Finite S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {x : S}
    (hx : IsAbsorbingState κ x) :
    ∫ ω, (absorptionTimeReal κ ω) ^ 2 ∂markovChainLaw (Measure.dirac x) κ = 0 := by
  have hae : (fun ω ↦ (absorptionTimeReal κ ω) ^ 2) =ᵐ[markovChainLaw (Measure.dirac x) κ] 0 := by
    filter_upwards [hx.ae_absorptionTimeReal_eq_zero] with ω hω
    simp [hω]
  rw [integral_congr_ae hae]
  simp

/-- Starting at an absorbing state `x`, the variance of `absorptionTimeReal κ` is `0`. -/
theorem IsAbsorbingState.variance_absorptionTimeReal_eq_zero [Finite S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {x : S} (hx : IsAbsorbingState κ x) :
    variance (absorptionTimeReal κ) (markovChainLaw (Measure.dirac x) κ) = 0 :=
  (variance_congr hx.ae_absorptionTimeReal_eq_zero).trans (variance_zero _)

end AbsorptionTimeDef

end PaperLib.ProbabilityTheory.Kernel

/-! ### Part 3: `L²` Integrability, First-Step Poisson Equation, and Variance Formulas -/

namespace PaperLib.Matrix

section AbsorbingBlockMoments

variable {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  [MeasurableSpace (T ⊕ A)] [MeasurableSingletonClass (T ⊕ A)]

private lemma summable_odd_mul_pow_div {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ_lt : ρ < 1) :
    Summable (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * ρ ^ (k / m)) := by
  have hρ_norm : ‖ρ‖ < 1 := by simpa [Real.norm_of_nonneg hρ0] using hρ_lt
  have hsum1 : Summable (fun q : ℕ ↦ (q : ℝ) * ρ ^ q) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hρ_norm
  have hsum0 : Summable (fun q : ℕ ↦ ρ ^ q) := summable_geometric_of_lt_one hρ0 hρ_lt
  let g : ℕ → ℝ := fun q ↦
    (2 * (m : ℝ) ^ 2) * ((q : ℝ) * ρ ^ q) + (m : ℝ) * (2 * (m : ℝ) + 1) * ρ ^ q
  have hg_sum : Summable g := (hsum1.mul_left _).add (hsum0.mul_left _)
  have hg_nn : ∀ q : ℕ, 0 ≤ g q := fun q ↦ by positivity
  have hblock (K : ℕ) :
      ∑ k ∈ Finset.range (K * m), ((2 * k + 1 : ℕ) : ℝ) * ρ ^ (k / m) ≤
        ∑ q ∈ Finset.range K, g q := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ]
      refine add_le_add ih ?_
      have hterm : ∀ r ∈ Finset.range m,
          ((2 * (K * m + r) + 1 : ℕ) : ℝ) * ρ ^ ((K * m + r) / m) ≤
            (2 * (m : ℝ) * (K : ℝ) + (2 * (m : ℝ) + 1)) * ρ ^ K := fun r hr ↦ by
        have hr_lt : r < m := Finset.mem_range.mp hr
        have hdiv : (K * m + r) / m = K := by
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr_lt, add_zero]
        rw [hdiv]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 K)
        have hnat : 2 * (K * m + r) + 1 ≤ 2 * m * K + (2 * m + 1) := by
          have : r ≤ m := hr_lt.le
          nlinarith
        exact_mod_cast hnat
      calc ∑ r ∈ Finset.range m, ((2 * (K * m + r) + 1 : ℕ) : ℝ) * ρ ^ ((K * m + r) / m)
          ≤ ∑ _r ∈ Finset.range m, (2 * (m : ℝ) * (K : ℝ) + (2 * (m : ℝ) + 1)) * ρ ^ K :=
            Finset.sum_le_sum hterm
        _ = (m : ℝ) * ((2 * (m : ℝ) * (K : ℝ) + (2 * (m : ℝ) + 1)) * ρ ^ K) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = g K := by
            dsimp only [g]
            ring
  refine summable_of_sum_range_le (fun k ↦ by positivity) (c := ∑' q : ℕ, g q) fun N ↦ ?_
  have hN_le : N ≤ (N + 1) * m := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) hm)
  calc ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℝ) * ρ ^ (k / m)
      ≤ ∑ k ∈ Finset.range ((N + 1) * m), ((2 * k + 1 : ℕ) : ℝ) * ρ ^ (k / m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le)
          fun k _ _ ↦ by positivity
    _ ≤ ∑ q ∈ Finset.range (N + 1), g q := hblock (N + 1)
    _ ≤ ∑' q : ℕ, g q := hg_sum.sum_le_tsum (Finset.range (N + 1)) fun q _ ↦ hg_nn q

private lemma absorbingSet_eq_range_inr {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    {y : T ⊕ A | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y} = Set.range Sum.inr := by
  dsimp only
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  rw [← isAbsorbingState_iff_toKernel hQR.isStochasticMatrix y]
  exact (hQR.isAbsorbingState_fromBlocks_iff y).trans (exists_congr fun a ↦ eq_comm)

private lemma isAbsorbingState_inr {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (a : A) :
    PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState
      (Matrix.rowStochastic.toKernel
        (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix))
      (Sum.inr a) :=
  (isAbsorbingState_iff_toKernel hQR.isStochasticMatrix (Sum.inr a)).mp
    (by simp [isAbsorbingState_iff])

private lemma markovChainLaw_hittingAfter_ge_succ_inl {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) (k : ℕ) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    markovChainLaw (Measure.dirac (Sum.inl i)) κ
        {ω : ℕ → T ⊕ A | ((k + 1 : ℕ) : WithTop ℕ) ≤
          Function.hittingAfter ω
            {y : T ⊕ A | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y} 0} =
      ENNReal.ofReal (∑ j : T, (Q ^ k) i j) := by
  dsimp only
  let κ : Kernel (T ⊕ A) (T ⊕ A) :=
    Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic (S := T ⊕ A) hQR.isStochasticMatrix)
  let μ := markovChainLaw (Measure.dirac (Sum.inl i)) κ
  let A_set : Set (T ⊕ A) :=
    {y | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y}
  have hA_eq : A_set = Set.range Sum.inr := absorbingSet_eq_range_inr hQR
  have hae_reach : ∀ᵐ ω ∂μ, ∀ m n : ℕ, m ≤ n → κ.Reaches (ω m) (ω n) :=
    κ.ae_forall_reaches (Measure.dirac (Sum.inl i))
  have hcongr :
      {ω : ℕ → T ⊕ A | ((k + 1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω A_set 0} =ᵐ[μ]
        {ω : ℕ → T ⊕ A | ω k ∈ Set.range Sum.inl} := by
    filter_upwards [hae_reach] with ω hω
    constructor
    · intro hge
      have hnot : ω k ∉ A_set := fun hmem ↦ by
        have hle := Function.hittingAfter_le_of_mem (f := ω) (Nat.zero_le k) hmem
        have hk : k + 1 ≤ k := WithTop.coe_le_coe.mp (hge.trans hle)
        omega
      rw [hA_eq] at hnot
      rcases hwk : ω k with j | a
      · exact ⟨j, rfl⟩
      · exact absurd ⟨a, hwk.symm⟩ hnot
    · rintro ⟨j, hj⟩
      by_contra! hlt
      rw [Nat.cast_withTop, Function.hittingAfter_lt_iff] at hlt
      obtain ⟨n, ⟨_, hn_lt⟩, hn_mem⟩ := hlt
      have hn_abs : PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ (ω n) := hn_mem
      have heq : ω k = ω n := hn_abs.eq_of_reaches (hω n k (by omega))
      rw [hA_eq] at hn_mem
      obtain ⟨a, ha⟩ := hn_mem
      exact Sum.inl_ne_inr (hj.trans (heq.trans ha.symm))
  rw [measure_congr hcongr]
  change μ ((fun ω : ℕ → T ⊕ A ↦ ω k) ⁻¹' Set.range Sum.inl) = _
  rw [← Measure.map_apply (measurable_pi_apply k) (Set.toFinite _).measurableSet,
    Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ k).measurable,
    ← Matrix.rowStochastic.toKernel_pow]
  have hrange : Set.range (Sum.inl : T → T ⊕ A) = ⋃ j : T, {Sum.inl j} := by
    ext y; simp [eq_comm]
  rw [hrange, measure_iUnion (fun j₁ j₂ hne ↦ by simp [hne])
    (fun j ↦ measurableSet_singleton (Sum.inl j)), tsum_fintype]
  have hterm (j : T) : (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic
      (S := T ⊕ A) hQR.isStochasticMatrix ^ k)) (Sum.inl i) {Sum.inl j} =
      ENNReal.ofReal ((Q ^ k) i j) := by
    rw [Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
      ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_pow_apply,
      fromBlocks_pow, Matrix.fromBlocks_apply₁₁]
  simp_rw [hterm]
  exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hQR.pow_q_nonneg k i j).symm

private lemma tsum_odd_tail_inl_ne_top {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
      markovChainLaw (Measure.dirac (Sum.inl i)) κ
        {ω : ℕ → T ⊕ A | ((k + 1 : ℕ) : WithTop ℕ) ≤
          Function.hittingAfter ω
            {y : T ⊕ A | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y} 0}) ≠ ⊤ := by
  dsimp only
  obtain ⟨m, hm_pos, ρ, hρ_lt, hρ0, hm⟩ := hQR.exists_uniform_contraction
  have hsum : Summable (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * ρ ^ (k / m)) :=
    summable_odd_mul_pow_div hm_pos hρ0 hρ_lt
  have hle :
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        markovChainLaw (Measure.dirac (Sum.inl i))
          (Matrix.rowStochastic.toKernel
            (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix))
          {ω : ℕ → T ⊕ A | ((k + 1 : ℕ) : WithTop ℕ) ≤
            Function.hittingAfter ω
              {y : T ⊕ A | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState
                (Matrix.rowStochastic.toKernel
                  (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)) y}
              0}) ≤
        ENNReal.ofReal (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * ρ ^ (k / m)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
    refine tsum_le_tsum fun k ↦ ?_
    rw [markovChainLaw_hittingAfter_ge_succ_inl hQR i k, ← ENNReal.ofReal_natCast (2 * k + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact (hQR.pow_q_rowSum_antitone i (Nat.div_mul_le_self k m)).trans
      (hQR.pow_mul_rowSum_le hρ0 hm (k / m) i)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- **Second-order integrability of absorption time.** For every absorbing block pair `(Q, R)`
and every starting state `x : T ⊕ A`, `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ`
belongs to `L²` under `markovChainLaw (Measure.dirac x) κ`. -/
theorem IsAbsorbingBlock.memLp_absorptionTimeReal {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (x : T ⊕ A) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    MemLp (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ) 2
      (markovChainLaw (Measure.dirac x) κ) := by
  dsimp only
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
  rcases x with i | a
  · have hτ : Measurable (fun ω : ℕ → T ⊕ A ↦ Function.hittingAfter ω
        {y : T ⊕ A | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y} 0) :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (PaperLib.ProbabilityTheory.Kernel.measurableSet_isAbsorbingState κ)).measurable'
    exact (PaperLib.MeasureTheory.memLp_toReal_toENNReal_two_of_tsum_ne_top
      (markovChainLaw (Measure.dirac (Sum.inl i)) κ) hτ
      (tsum_odd_tail_inl_ne_top hQR i)).2.1
  · exact (isAbsorbingState_inr hQR a).memLp_absorptionTimeReal

/-- **Exact expected real-valued absorption time from transient states.** Starting at `Sum.inl i`,
the Bochner expectation of `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ` equals
`(absorbingFundamental Q *ᵥ 1) i`. -/
theorem IsAbsorbingBlock.integral_absorptionTimeReal_inl {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    ∫ ω, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω
        ∂markovChainLaw (Measure.dirac (Sum.inl i)) κ =
      (absorbingFundamental Q *ᵥ 1) i := by
  dsimp only
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
  let μ := markovChainLaw (Measure.dirac (Sum.inl i)) κ
  let A_set : Set (T ⊕ A) := {y | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y}
  let τ : (ℕ → T ⊕ A) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω A_set 0
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (PaperLib.ProbabilityTheory.Kernel.measurableSet_isAbsorbingState κ)).measurable'
  obtain ⟨hae_ne, hmem, _⟩ :=
    PaperLib.MeasureTheory.memLp_toReal_toENNReal_two_of_tsum_ne_top μ hτ_meas
      (tsum_odd_tail_inl_ne_top hQR i)
  have hint : Integrable (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ) μ :=
    hmem.integrable one_le_two
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal_nonneg κ ω)
    hint.aestronglyMeasurable]
  have hae_eq : (fun ω ↦ ENNReal.ofReal
      (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω)) =ᵐ[μ]
      fun ω ↦ ENat.toENNReal (τ ω) := by
    filter_upwards [hae_ne] with ω hω
    have hne : ENat.toENNReal (τ ω) ≠ ⊤ := by
      induction h : τ ω using WithTop.recTopCoe with
      | top => exact absurd h hω
      | coe n => exact PaperLib.MeasureTheory.toENNReal_withTop_ne_top n
    exact ENNReal.ofReal_toReal hne
  have hmean := hQR.meanSetHittingTime_inl_eq i
  dsimp only at hmean
  rw [lintegral_congr_ae hae_eq, ← _root_.ProbabilityTheory.Kernel.meanSetHittingTime_def, hmean,
    ← absorbingFundamental_def]
  have hnonneg : 0 ≤ (absorbingFundamental Q *ᵥ 1) i := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ hQR.absorbingFundamental_nonneg i j
  exact ENNReal.toReal_ofReal hnonneg

/-- **Expected real-valued absorption time from absorbing states.** Starting at `Sum.inr a`,
the Bochner expectation of `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ` is `0`. -/
theorem IsAbsorbingBlock.integral_absorptionTimeReal_inr {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (a : A) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    ∫ ω, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω
        ∂markovChainLaw (Measure.dirac (Sum.inr a)) κ = 0 :=
  (isAbsorbingState_inr hQR a).integral_absorptionTimeReal_eq_zero

/-- **Second moment of absorption time from absorbing states.** Starting at `Sum.inr a`,
the second moment of `PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ` is `0`. -/
theorem IsAbsorbingBlock.integral_absorptionTimeReal_sq_inr {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (a : A) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
        ∂markovChainLaw (Measure.dirac (Sum.inr a)) κ = 0 :=
  (isAbsorbingState_inr hQR a).integral_absorptionTimeReal_sq_eq_zero

/-- **Absorption-time variance from absorbing states.** Starting at `Sum.inr a`, the variance of
`PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ` is `0`. -/
theorem IsAbsorbingBlock.variance_absorptionTimeReal_inr {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (a : A) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    variance (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ)
        (markovChainLaw (Measure.dirac (Sum.inr a)) κ) = 0 :=
  (isAbsorbingState_inr hQR a).variance_absorptionTimeReal_eq_zero

private lemma hittingAfter_zero_eq_hittingAfter_one_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (hω : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [Function.hittingAfter_le_iff (t := m), Function.hittingAfter_le_iff (t := m)]
  constructor
  · rintro ⟨j, ⟨_, hjm⟩, hjA⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd hjA hω
    · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩
  · rintro ⟨j, ⟨_, hjm⟩, hjA⟩
    exact ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩

private lemma integrable_markovChainLaw_finite {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν]
    (κ : Kernel S S) [IsMarkovKernel κ] {g : (ℕ → S) → ℝ}
    (hg : ∀ y : S, Integrable g (markovChainLaw (Measure.dirac y) κ)) :
    Integrable g (markovChainLaw ν κ) := by
  cases nonempty_fintype S
  have hdecomp : markovChainLaw ν κ =
      Measure.sum (fun y : S ↦ (ν {y}) • markovChainLaw (Measure.dirac y) κ) := by
    conv_lhs => rw [← Measure.sum_smul_dirac ν]
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_sum _ _ κ.markovChainKernel.aemeasurable]
    refine congrArg Measure.sum (funext fun y ↦ ?_)
    rw [Measure.bind_smul (ν {y}) (Measure.dirac y) κ.markovChainKernel.aemeasurable,
      Measure.dirac_bind κ.markovChainKernel.measurable,
      _root_.ProbabilityTheory.Kernel.markovChainKernel_apply]
  rw [hdecomp]
  exact integrable_sum_measure (fun y ↦ (hg y).smul_measure (measure_ne_top ν {y}))
    (hasSum_fintype _).summable

private lemma integral_markovChainLaw_fintype {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν]
    (κ : Kernel S S) [IsMarkovKernel κ] {g : (ℕ → S) → ℝ}
    (hg : ∀ y : S, Integrable g (markovChainLaw (Measure.dirac y) κ)) :
    ∫ ω, g ω ∂markovChainLaw ν κ =
      ∑ y : S, ν.real {y} * ∫ ω, g ω ∂markovChainLaw (Measure.dirac y) κ := by
  have hdecomp : markovChainLaw ν κ =
      Measure.sum (fun y : S ↦ (ν {y}) • markovChainLaw (Measure.dirac y) κ) := by
    conv_lhs => rw [← Measure.sum_smul_dirac ν]
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_sum _ _ κ.markovChainKernel.aemeasurable]
    refine congrArg Measure.sum (funext fun y ↦ ?_)
    rw [Measure.bind_smul (ν {y}) (Measure.dirac y) κ.markovChainKernel.aemeasurable,
      Measure.dirac_bind κ.markovChainKernel.measurable,
      _root_.ProbabilityTheory.Kernel.markovChainKernel_apply]
  have hint := integrable_markovChainLaw_finite ν κ hg
  rw [hdecomp] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, Measure.real_def]

private lemma toKernel_real_inl_inl {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) :
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
      (Sum.inl i)).real {Sum.inl j} = Q i j := by
  rw [Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_apply hQR.isStochasticMatrix (Sum.inl i) (Sum.inl j),
    Matrix.fromBlocks_apply₁₁]

/-- **First-step Poisson equation for the second moment of absorption time.** For every transient
state `i : T`, `m₂(i) = 1 + 2 (Q n)_i + (Q m₂)_i`, where `n = (1 - Q)⁻¹ 1` is the mean
absorption-time vector and `m₂(j) = E_{inl j}[τ²]`. -/
theorem IsAbsorbingBlock.integral_absorptionTimeReal_sq_firstStep
    {Q : Matrix T T ℝ} {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) (i : T) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
        ∂markovChainLaw (Measure.dirac (Sum.inl i)) κ =
      1 + 2 * (Q *ᵥ (absorbingFundamental Q *ᵥ 1)) i +
        (Q *ᵥ fun j : T ↦
          ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
            ∂markovChainLaw (Measure.dirac (Sum.inl j)) κ) i := by
  dsimp only
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
  let μ := markovChainLaw (Measure.dirac (Sum.inl i)) κ
  let A_set : Set (T ⊕ A) := {y | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y}
  let τ : (ℕ → T ⊕ A) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω A_set 0
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (PaperLib.ProbabilityTheory.Kernel.measurableSet_isAbsorbingState κ)).measurable'
  obtain ⟨hae_ne, _, _⟩ :=
    PaperLib.MeasureTheory.memLp_toReal_toENNReal_two_of_tsum_ne_top μ hτ_meas
      (tsum_odd_tail_inl_ne_top hQR i)
  have hnotMem_inl : (Sum.inl i : T ⊕ A) ∉ A_set := by
    change (Sum.inl i : T ⊕ A) ∉
      {y : T ⊕ A | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y}
    rw [absorbingSet_eq_range_inr hQR]
    rintro ⟨a, ha⟩
    exact Sum.inl_ne_inr ha.symm
  have hae_sq : (fun ω ↦ (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2) =ᵐ[μ]
      fun ω ↦ 1 + 2 * PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω) +
        (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω)) ^ 2 := by
    filter_upwards [κ.ae_eval_zero_eq_self (Sum.inl i), hae_ne] with ω hω0 hω_ne
    have h0_not : ω 0 ∉ A_set := by simpa [hω0] using hnotMem_inl
    have hτ_eq : τ ω = 1 + τ (shift (T ⊕ A) ω) :=
      (hittingAfter_zero_eq_hittingAfter_one_of_notMem h0_not).trans
        (_root_.ProbabilityTheory.Kernel.hittingAfter_one_eq_one_add_shift A_set ω)
    have hshift_ne : τ (shift (T ⊕ A) ω) ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hτ_eq
      exact hω_ne hτ_eq
    have hshift_enn_ne : ENat.toENNReal (τ (shift (T ⊕ A) ω)) ≠ ⊤ := by
      induction h : τ (shift (T ⊕ A) ω) using WithTop.recTopCoe with
      | top => exact absurd h hshift_ne
      | coe k => exact PaperLib.MeasureTheory.toENNReal_withTop_ne_top k
    have hadd : ENat.toENNReal ((1 : WithTop ℕ) + τ (shift (T ⊕ A) ω)) =
        1 + ENat.toENNReal (τ (shift (T ⊕ A) ω)) := by
      induction h : τ (shift (T ⊕ A) ω) using WithTop.recTopCoe with
      | top => exact absurd h hshift_ne
      | coe k =>
        have h1 : ENat.toENNReal (WithTop.some (1 + k)) = ((1 + k : ℕ) : ℝ≥0∞) :=
          ENat.toENNReal_coe (1 + k)
        have h2 : ENat.toENNReal (WithTop.some k) = (k : ℝ≥0∞) :=
          ENat.toENNReal_coe k
        change ENat.toENNReal (WithTop.some (1 + k)) = 1 + ENat.toENNReal (WithTop.some k)
        rw [h1, h2, Nat.cast_add, Nat.cast_one]
    have hreal : PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω =
        1 + PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω) := by
      simp only [PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal_def]
      change (ENat.toENNReal (τ ω)).toReal = 1 + (ENat.toENNReal (τ (shift (T ⊕ A) ω))).toReal
      rw [hτ_eq, hadd, ENNReal.toReal_add ENNReal.one_ne_top hshift_enn_ne, ENNReal.toReal_one]
    rw [hreal]
    ring
  have hmap : μ.map (shift (T ⊕ A)) = markovChainLaw (κ (Sum.inl i)) κ := by
    have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac (Sum.inl i)) κ 1
    simpa [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] using h1
  have hY_int_all : ∀ y : T ⊕ A,
      Integrable (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ)
        (markovChainLaw (Measure.dirac y) κ) :=
    fun y ↦ (hQR.memLp_absorptionTimeReal y).integrable one_le_two
  have hY2_int_all : ∀ y : T ⊕ A,
      Integrable (fun ω ↦ (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2)
        (markovChainLaw (Measure.dirac y) κ) :=
    fun y ↦ (hQR.memLp_absorptionTimeReal y).integrable_sq
  have hY_int_step :
      Integrable (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ)
        (markovChainLaw (κ (Sum.inl i)) κ) :=
    integrable_markovChainLaw_finite (κ (Sum.inl i)) κ hY_int_all
  have hY2_int_step :
      Integrable (fun ω ↦ (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2)
        (markovChainLaw (κ (Sum.inl i)) κ) :=
    integrable_markovChainLaw_finite (κ (Sum.inl i)) κ hY2_int_all
  have hshift_meas : Measurable (shift (T ⊕ A)) := by
    simpa [Function.iterate_one] using measurable_shift_iterate (α := T ⊕ A) 1
  have hY_shift_int :
      Integrable (fun ω ↦ PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω))
        μ := by
    exact (integrable_map_measure (hmap ▸ hY_int_step.aestronglyMeasurable)
      hshift_meas.aemeasurable).mp (hmap ▸ hY_int_step)
  have hY2_shift_int :
      Integrable
        (fun ω ↦ (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω)) ^ 2)
        μ := by
    exact (integrable_map_measure (hmap ▸ hY2_int_step.aestronglyMeasurable)
      hshift_meas.aemeasurable).mp (hmap ▸ hY2_int_step)
  have hint_Y_shift :
      ∫ ω, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω) ∂μ =
        (Q *ᵥ (absorbingFundamental Q *ᵥ 1)) i := by
    have h1 :
        ∫ ω, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω) ∂μ =
          ∫ y, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ y
            ∂(μ.map (shift (T ⊕ A))) :=
      (integral_map hshift_meas.aemeasurable (hmap ▸ hY_int_step.aestronglyMeasurable)).symm
    rw [hmap, integral_markovChainLaw_fintype (κ (Sum.inl i)) κ hY_int_all,
      Fintype.sum_sum_type] at h1
    have hinr_zero : ∑ a : A, (κ (Sum.inl i)).real {Sum.inr a} *
        ∫ ω, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω
          ∂markovChainLaw (Measure.dirac (Sum.inr a)) κ = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have hzero := hQR.integral_absorptionTimeReal_inr a
        dsimp only at hzero
        rw [hzero, mul_zero]
    rw [hinr_zero, add_zero] at h1
    refine h1.trans ?_
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmean := hQR.integral_absorptionTimeReal_inl j
    dsimp only at hmean
    rw [toKernel_real_inl_inl hQR i j, hmean]
  have hint_Y2_shift :
      ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω)) ^ 2 ∂μ =
        (Q *ᵥ fun j : T ↦
          ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
            ∂markovChainLaw (Measure.dirac (Sum.inl j)) κ) i := by
    have h1 :
        ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω)) ^ 2 ∂μ =
          ∫ y, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ y) ^ 2
            ∂(μ.map (shift (T ⊕ A))) :=
      (integral_map hshift_meas.aemeasurable (hmap ▸ hY2_int_step.aestronglyMeasurable)).symm
    rw [hmap, integral_markovChainLaw_fintype (κ (Sum.inl i)) κ hY2_int_all,
      Fintype.sum_sum_type] at h1
    have hinr_zero : ∑ a : A, (κ (Sum.inl i)).real {Sum.inr a} *
        ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
          ∂markovChainLaw (Measure.dirac (Sum.inr a)) κ = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have hzero := hQR.integral_absorptionTimeReal_sq_inr a
        dsimp only at hzero
        rw [hzero, mul_zero]
    rw [hinr_zero, add_zero] at h1
    refine h1.trans ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toKernel_real_inl_inl hQR i j]
  have h12 : Integrable
      (fun ω ↦ 1 + 2 * PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ (shift (T ⊕ A) ω))
      μ :=
    (integrable_const (1 : ℝ)).add (hY_shift_int.const_mul 2)
  rw [integral_congr_ae hae_sq, integral_add h12 hY2_shift_int,
    integral_add (integrable_const (1 : ℝ)) (hY_shift_int.const_mul 2),
    integral_const, MeasureTheory.probReal_univ, one_smul, integral_const_mul,
    hint_Y_shift, hint_Y2_shift]

/-- **Closed-form second moment of absorption time.** Starting from a transient state `Sum.inl i`,
`E_{inl i}[τ²] = ((2 • absorbingFundamental Q - 1) *ᵥ (absorbingFundamental Q *ᵥ 1)) i`. -/
theorem IsAbsorbingBlock.integral_absorptionTimeReal_sq_eq {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
        ∂markovChainLaw (Measure.dirac (Sum.inl i)) κ =
      ((2 • absorbingFundamental Q - 1) *ᵥ (absorbingFundamental Q *ᵥ 1)) i := by
  dsimp only
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
  let N := absorbingFundamental Q
  let n : T → ℝ := N *ᵥ 1
  let m₂ : T → ℝ := fun j ↦
    ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
      ∂markovChainLaw (Measure.dirac (Sum.inl j)) κ
  have hvec : (1 - Q) *ᵥ m₂ = 1 + (2 : ℝ) • (Q *ᵥ n) := by
    ext j
    have hstep := hQR.integral_absorptionTimeReal_sq_firstStep j
    dsimp only at hstep
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.one_apply,
      Pi.smul_apply, smul_eq_mul]
    change m₂ j - (Q *ᵥ m₂) j = 1 + 2 * (Q *ᵥ n) j
    linarith
  have hsol : m₂ = N *ᵥ (1 + (2 : ℝ) • (Q *ᵥ n)) := by
    calc m₂ = (N * (1 - Q)) *ᵥ m₂ := by
          rw [hQR.absorbingFundamental_mul_one_sub, Matrix.one_mulVec]
      _ = N *ᵥ ((1 - Q) *ᵥ m₂) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = N *ᵥ (1 + (2 : ℝ) • (Q *ᵥ n)) := by rw [hvec]
  have hNQ : N * Q = N - 1 := by
    have h := hQR.absorbingFundamental_eq_one_add_mul_right
    change N = 1 + N * Q at h
    exact eq_sub_of_add_eq' h.symm
  have hm₂_eq : m₂ = (2 • N - 1) *ᵥ n := by
    rw [hsol, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hNQ,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, n, two_smul]
    rw [Matrix.add_mulVec, Pi.add_apply]
    ring
  exact congrFun hm₂_eq i

/-- **Expanded closed-form second moment of absorption time.** Starting from a transient state
`Sum.inl i`, `E_{inl i}[τ²] = 2 (N (N 1))_i - (N 1)_i`. -/
theorem IsAbsorbingBlock.integral_absorptionTimeReal_sq_eq_two_mul_sub
    {Q : Matrix T T ℝ} {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) (i : T) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
        ∂markovChainLaw (Measure.dirac (Sum.inl i)) κ =
      2 * (absorbingFundamental Q *ᵥ (absorbingFundamental Q *ᵥ 1)) i -
        (absorbingFundamental Q *ᵥ 1) i := by
  dsimp only
  rw [hQR.integral_absorptionTimeReal_sq_eq i, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, two_smul, Matrix.add_mulVec, Pi.add_apply]
  ring

/-- **Closed-form variance of absorption time.** Starting from a transient state `Sum.inl i`,
`Var_{inl i}(τ) = ((2 • absorbingFundamental Q - 1) *ᵥ (absorbingFundamental Q *ᵥ 1)) i -
((absorbingFundamental Q *ᵥ 1) i) ^ 2`. -/
theorem IsAbsorbingBlock.variance_absorptionTimeReal_eq {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    variance (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ)
        (markovChainLaw (Measure.dirac (Sum.inl i)) κ) =
      ((2 • absorbingFundamental Q - 1) *ᵥ (absorbingFundamental Q *ᵥ 1)) i -
        ((absorbingFundamental Q *ᵥ 1) i) ^ 2 := by
  dsimp only
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
  let μ := markovChainLaw (Measure.dirac (Sum.inl i)) κ
  rw [variance_eq_sub (hQR.memLp_absorptionTimeReal (Sum.inl i))]
  have h1 := hQR.integral_absorptionTimeReal_inl i
  have h2 := hQR.integral_absorptionTimeReal_sq_eq i
  dsimp only at h1 h2
  change (∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2 ∂μ) -
    (∫ ω, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω ∂μ) ^ 2 = _
  rw [h2, h1]

/-- **Uniform upper bound on the second moment of absorption time.** If `0 ≤ B` and every
transient expected absorption time satisfies `(absorbingFundamental Q *ᵥ 1) j ≤ B`, then from
every starting state `x : T ⊕ A`, `E_x[τ²] ≤ 2 * B ^ 2`. -/
theorem IsAbsorbingBlock.integral_absorptionTimeReal_sq_le_two_mul_sq
    {Q : Matrix T T ℝ} {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ j : T, (absorbingFundamental Q *ᵥ 1) j ≤ B) (x : T ⊕ A) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
        ∂markovChainLaw (Measure.dirac x) κ ≤ 2 * B ^ 2 := by
  dsimp only
  rcases x with i | a
  · rw [hQR.integral_absorptionTimeReal_sq_eq_two_mul_sub i]
    let N := absorbingFundamental Q
    let n : T → ℝ := N *ᵥ 1
    have hn_nn : 0 ≤ n i := by
      simp only [n, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ hQR.absorbingFundamental_nonneg i j
    have hNn_le : (N *ᵥ n) i ≤ B ^ 2 := by
      calc (N *ᵥ n) i
          = ∑ j : T, N i j * n j := rfl
        _ ≤ ∑ j : T, N i j * B :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hB j) (hQR.absorbingFundamental_nonneg i j)
        _ = (∑ j : T, N i j) * B := (Finset.sum_mul _ _ _).symm
        _ = n i * B := by simp [n, Matrix.mulVec, dotProduct]
        _ ≤ B * B := mul_le_mul_of_nonneg_right (hB i) hB0
        _ = B ^ 2 := (sq B).symm
    linarith
  · have hzero := hQR.integral_absorptionTimeReal_sq_inr a
    dsimp only at hzero
    rw [hzero]
    positivity

/-- **Uniform upper bound on the variance of absorption time.** If `0 ≤ B` and every transient
expected absorption time satisfies `(absorbingFundamental Q *ᵥ 1) j ≤ B`, then from every
starting state `x : T ⊕ A`, `Var_x(τ) ≤ 2 * B ^ 2`. -/
theorem IsAbsorbingBlock.variance_absorptionTimeReal_le_two_mul_sq
    {Q : Matrix T T ℝ} {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ j : T, (absorbingFundamental Q *ᵥ 1) j ≤ B) (x : T ⊕ A) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    variance (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ)
      (markovChainLaw (Measure.dirac x) κ) ≤ 2 * B ^ 2 := by
  dsimp only
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
  refine (variance_le_expectation_sq
    (PaperLib.ProbabilityTheory.Kernel.measurable_absorptionTimeReal κ).aestronglyMeasurable).trans
    ?_
  exact hQR.integral_absorptionTimeReal_sq_le_two_mul_sq hB0 hB x

end AbsorbingBlockMoments

/-! ### Part 4: Concrete Three-State Witness Computations -/

section WitnessMoments

open scoped PaperLib.Matrix

/-- Exact expected real-valued absorption time `4 / 3` from the transient state of the 3-state
absorbing chain. -/
theorem integral_absorptionTimeReal_threeState :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic isAbsorbingBlock_threeState.isStochasticMatrix)
    ∫ ω, PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω
      ∂markovChainLaw (Measure.dirac (Sum.inl (0 : Fin 1))) κ = 4 / 3 := by
  dsimp only
  exact (isAbsorbingBlock_threeState.integral_absorptionTimeReal_inl 0).trans
    expectedAbsorptionTime_threeState

/-- Exact second moment `20 / 9` of the absorption time from the transient state of the 3-state
absorbing chain. -/
theorem integral_absorptionTimeReal_sq_threeState :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic isAbsorbingBlock_threeState.isStochasticMatrix)
    ∫ ω, (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ ω) ^ 2
      ∂markovChainLaw (Measure.dirac (Sum.inl (0 : Fin 1))) κ = 20 / 9 := by
  dsimp only
  rw [isAbsorbingBlock_threeState.integral_absorptionTimeReal_sq_eq_two_mul_sub 0]
  have hNn : (absorbingFundamental threeStateQ *ᵥ (absorbingFundamental threeStateQ *ᵥ 1)) 0 =
      16 / 9 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, expectedAbsorptionTime_threeState,
      absorbingFundamental_threeStateQ]
    norm_num
  rw [hNn, expectedAbsorptionTime_threeState]
  norm_num

/-- Exact variance `4 / 9` of the absorption time from the transient state of the 3-state
absorbing chain. -/
theorem variance_absorptionTimeReal_threeState :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic isAbsorbingBlock_threeState.isStochasticMatrix)
    variance (PaperLib.ProbabilityTheory.Kernel.absorptionTimeReal κ)
      (markovChainLaw (Measure.dirac (Sum.inl (0 : Fin 1))) κ) = 4 / 9 := by
  dsimp only
  rw [isAbsorbingBlock_threeState.variance_absorptionTimeReal_eq 0]
  have h1 : ((2 • absorbingFundamental threeStateQ - 1) *ᵥ
      (absorbingFundamental threeStateQ *ᵥ 1)) 0 = 20 / 9 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, two_smul, Matrix.add_mulVec,
      Pi.add_apply]
    have hNn : (absorbingFundamental threeStateQ *ᵥ (absorbingFundamental threeStateQ *ᵥ 1)) 0 =
        16 / 9 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, expectedAbsorptionTime_threeState,
        absorbingFundamental_threeStateQ]
      norm_num
    rw [hNn, expectedAbsorptionTime_threeState]
    norm_num
  rw [h1, expectedAbsorptionTime_threeState]
  norm_num

end WitnessMoments

end PaperLib.Matrix
