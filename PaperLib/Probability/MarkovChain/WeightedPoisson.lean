module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Discrete Poisson Equation and Asymptotic Variance under Weighted Ergodicity

Solution of the discrete Poisson equation, martingale-difference / Lindeberg increment properties,
and second-moment variance identities for Markov chains under weighted total-variation geometric
ergodicity `weightedTVDist (1 + W)` and `W ∈ L²(π)`:

1. **Weighted Neumann Poisson solution**: geometric decay of centered Markov iterates
   `|(κ ^ n).markovIntegralOp (f - ∫ f dπ) x| ≤ M * C₀ * (1 + W x) * ρ ^ n`, linear growth
   bound `|κ.weightedPoissonSolution π f x| ≤ C * (1 + W x)` (`C > 0`), measurability, `L²(π)`
   regularity, zero stationary expectation, and the discrete Poisson equation
   `κ.weightedPoissonSolution π f x - κ.markovIntegralOp (κ.weightedPoissonSolution π f) x`
   `= f x - ∫ y, f y ∂π`.
2. **Asymptotic variance, martingale increments, and second-moment limit**: identification of
   `κ.weightedAsymptoticVariance π f` with the one-step martingale increment second moment under
   `markovChainLaw π κ`, square-integrable martingale difference and unconditional Lindeberg
   properties for the Poisson increments, and the limit
   `(n : ℝ)⁻¹ * ∫ ω, (∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π)) ^ 2 ∂P_π → σ²(f)`.

Compatibility aliases `markovIntegralOp`, `weightedPoissonSolution`, and
`weightedAsymptoticVariance` forward to the canonical definitions `integralOp`, `poissonSolution`,
and `asymptoticVariance` in `PaperLib.Probability.MarkovChain.DoeblinCLT`.

## Main declarations

* `ProbabilityTheory.Kernel.markovIntegralOp`
* `ProbabilityTheory.Kernel.weightedPoissonSolution`
* `ProbabilityTheory.Kernel.weightedAsymptoticVariance`
* `ProbabilityTheory.Kernel.exists_abs_poissonSolution_le_of_weightedTVDist`
* `ProbabilityTheory.Kernel.measurable_poissonSolution_of_weightedTVDist`
* `ProbabilityTheory.Kernel.memLp_poissonSolution_of_weightedTVDist`
* `ProbabilityTheory.Kernel.integral_poissonSolution_eq_zero_of_weightedTVDist`
* `ProbabilityTheory.Kernel.poissonSolution_sub_integralOp_of_weightedTVDist`
* `ProbabilityTheory.Kernel.asymptoticVariance_eq_integral_sq_of_weightedTVDist`
* `ProbabilityTheory.Kernel.isMartingaleDiffArray_poissonStep_of_weightedTVDist`
* `ProbabilityTheory.Kernel.isUncondLindebergArray_sub_integralOp`
* `ProbabilityTheory.Kernel.tendsto_inv_mul_integral_sq_of_weightedTVDist`

## References

* Emmanouil-Vasileios Vlatakis-Gkaragkounis, Angeliki Giannou, Yudong Chen, Qiaomin Xie,
  *Stochastic Methods in Variational Inequalities: Ergodicity, Bias and Refinements*,
  arXiv:2306.16502 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Markov Integral Operator, Weighted Poisson Solution, and Asymptotic Variance -/

section Definitions

variable {E : Type*} [MeasurableSpace E]

/-- Compatibility alias for `ProbabilityTheory.Kernel.integralOp`
(`(κ.markovIntegralOp f) x = ∫ y, f y ∂(κ x)`). -/
abbrev markovIntegralOp (κ : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  κ.integralOp f x

/-- Definitional unfolding of `markovIntegralOp`. -/
theorem markovIntegralOp_def (κ : Kernel E E) (f : E → ℝ) :
    κ.markovIntegralOp f = fun x ↦ ∫ y, f y ∂(κ x) :=
  κ.integralOp_def f

@[grind =]
theorem markovIntegralOp_apply (κ : Kernel E E) (f : E → ℝ) (x : E) :
    κ.markovIntegralOp f x = ∫ y, f y ∂(κ x) :=
  κ.integralOp_apply f x

/-- Measurability of `κ.markovIntegralOp f` for any measurable `f : E → ℝ` and kernel `κ`. -/
theorem measurable_markovIntegralOp (κ : Kernel E E) {f : E → ℝ} (hf : Measurable f) :
    Measurable (κ.markovIntegralOp f) :=
  κ.measurable_integralOp hf

/-- Identity `(κ ^ 0).markovIntegralOp f x = f x` for any measurable function `f`. -/
theorem markovIntegralOp_pow_zero (κ : Kernel E E) {f : E → ℝ}
    (hf : Measurable f) (x : E) :
    (κ ^ 0).markovIntegralOp f x = f x :=
  κ.integralOp_pow_zero hf x

/-- Compatibility alias for `ProbabilityTheory.Kernel.poissonSolution`
(`∑' n, (κ ^ n).markovIntegralOp (f - ∫ f dπ) x`). -/
abbrev weightedPoissonSolution (κ : Kernel E E) (π : Measure E) (f : E → ℝ)
    (x : E) : ℝ :=
  κ.poissonSolution π f x

/-- Definitional unfolding of `weightedPoissonSolution`. -/
theorem weightedPoissonSolution_def (κ : Kernel E E) (π : Measure E) (f : E → ℝ) :
    κ.weightedPoissonSolution π f =
      fun x ↦ ∑' n : ℕ, (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x :=
  κ.poissonSolution_def π f

@[grind =]
theorem weightedPoissonSolution_apply (κ : Kernel E E) (π : Measure E) (f : E → ℝ) (x : E) :
    κ.weightedPoissonSolution π f x =
      ∑' n : ℕ, (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x :=
  κ.poissonSolution_apply π f x

/-- Compatibility alias for `ProbabilityTheory.Kernel.asymptoticVariance`
(`∫ x, ∫ y, (g y - κ.markovIntegralOp g x) ^ 2 ∂(κ x) ∂π`). -/
abbrev weightedAsymptoticVariance (κ : Kernel E E) (π : Measure E) (f : E → ℝ) : ℝ :=
  κ.asymptoticVariance π f

/-- Definitional unfolding of `weightedAsymptoticVariance`. -/
theorem weightedAsymptoticVariance_def (κ : Kernel E E) (π : Measure E) (f : E → ℝ) :
    κ.weightedAsymptoticVariance π f =
      ∫ x, ∫ y, (κ.weightedPoissonSolution π f y -
        κ.markovIntegralOp (κ.weightedPoissonSolution π f) x) ^ 2 ∂(κ x) ∂π :=
  κ.asymptoticVariance_def π f

/-- Nonnegativity of `weightedAsymptoticVariance`. -/
theorem weightedAsymptoticVariance_nonneg (κ : Kernel E E) (π : Measure E) (f : E → ℝ) :
    0 ≤ κ.weightedAsymptoticVariance π f :=
  κ.asymptoticVariance_nonneg π f

end Definitions

/-! ### 2. Weighted Integrability and Discrete Poisson Equation -/

section WeightedPoisson

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_one_add {μ : Measure E} [IsFiniteMeasure μ] {W : E → ℝ}
    (hWμ : Integrable W μ) : Integrable (fun x ↦ 1 + W x) μ :=
  (integrable_const 1).add hWμ

private lemma integrable_of_abs_le_mul_one_add {μ : Measure E} [IsFiniteMeasure μ]
    {W : E → ℝ} (hWμ : Integrable W μ) {φ : E → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ C * (1 + W x)) : Integrable φ μ :=
  ((integrable_one_add hWμ).const_mul C).mono' hφ.aestronglyMeasurable (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hφ_bdd x)

private lemma integrable_of_integrable_sq {π : Measure E} [IsFiniteMeasure π] {W : E → ℝ}
    (hW : Measurable W) (hW2 : Integrable (fun x ↦ W x ^ 2) π) : Integrable W π :=
  ((memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mpr hW2).integrable one_le_two

private lemma integral_integralOp_eq_of_invariant_integrable {κ : Kernel E E} {π : Measure E}
    (hπ : κ.Invariant π) {φ : E → ℝ} (hφ : Integrable φ π) :
    ∫ x, κ.markovIntegralOp φ x ∂π = ∫ y, φ y ∂π := by
  have hbind := Measure.integral_bind (μ := π) (K := κ) κ.aemeasurable (by rwa [hπ.def])
  simpa only [hπ.def, markovIntegralOp_apply] using hbind.symm

private lemma integralOp_pow_succ_of_integrable (κ : Kernel E E)
    {φ : E → ℝ} {n : ℕ} {x : E} (hφ : Integrable φ ((κ ^ (n + 1)) x)) :
    (κ ^ (n + 1)).markovIntegralOp φ x = κ.markovIntegralOp ((κ ^ n).markovIntegralOp φ) x := by
  have hpow : (κ ^ (n + 1) : Kernel E E) = (κ ^ n) ∘ₖ κ := by rw [Kernel.pow_add, pow_one]
  simp_rw [markovIntegralOp_apply]
  rw [hpow] at hφ ⊢
  exact Kernel.integral_comp hφ

private lemma abs_integralOp_pow_sub_integral_le {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] {W : E → ℝ}
    (hW1 : Integrable W π) (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ}
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) (n : ℕ) (x : E) :
    |(κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x| ≤ M * C₀ * (1 + W x) * ρ ^ n := by
  have hf_kn := integrable_of_abs_le_mul_one_add (hWk n x) hf hf_bdd
  have hf_π := integrable_of_abs_le_mul_one_add hW1 hf hf_bdd
  have hsub : (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x =
      ∫ y, f y ∂((κ ^ n) x) - ∫ z, f z ∂π := by
    rw [markovIntegralOp_apply, integral_sub hf_kn (integrable_const _)]
    simp [probReal_univ]
  have hW_kn := integrable_one_add (hWk n x)
  have hW_π := integrable_one_add hW1
  rw [hsub]
  calc |∫ y, f y ∂((κ ^ n) x) - ∫ z, f z ∂π|
      ≤ weightedTVDist (fun y ↦ M * (1 + W y)) ((κ ^ n) x) π :=
        abs_integral_sub_le_weightedTVDist (hW_kn.const_mul M) (hW_π.const_mul M) hf hf_bdd
    _ = M * weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π :=
        weightedTVDist_const_mul hM hW_kn hW_π
    _ ≤ M * (C₀ * (1 + W x) * ρ ^ n) := mul_le_mul_of_nonneg_left (hgeom x n) hM
    _ = M * C₀ * (1 + W x) * ρ ^ n := by ring

private lemma summable_integralOp_pow_sub_integral_of_weightedTVDist {κ : Kernel E E}
    [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π] {W : E → ℝ}
    (hW1 : Integrable W π) (hWk : ∀ n x, Integrable W ((κ ^ n) x))
    {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) (x : E) :
    Summable fun n : ℕ ↦ (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (M * C₀ * (1 + W x))) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_integralOp_pow_sub_integral_le hW1 hWk hgeom hf hM hf_bdd n x).trans_eq (by ring)

/-- Linear growth bound `|κ.weightedPoissonSolution π f x| ≤ C * (1 + W x)` (`C > 0`) for the
Neumann Poisson solution under weighted total-variation geometric ergodicity. -/
theorem exists_abs_poissonSolution_le_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] {W : E → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hW1 : Integrable W π) (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) :
    ∃ C > 0, ∀ x, |κ.weightedPoissonSolution π f x| ≤ C * (1 + W x) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine ⟨(M * C₀ + 1) / (1 - ρ), by positivity, fun x ↦ ?_⟩
  have hsum := summable_integralOp_pow_sub_integral_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom
    hf hM hf_bdd x
  have hW1_pos : 0 ≤ 1 + W x := by linarith [hW0 x]
  have hnorm := hsum.norm
  calc |κ.weightedPoissonSolution π f x|
      = ‖∑' n : ℕ, (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x‖ := by
        rw [weightedPoissonSolution_apply, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖(κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (M * C₀ * (1 + W x)) * ρ ^ n :=
        hnorm.tsum_le_tsum (fun n ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_integralOp_pow_sub_integral_le hW1 hWk hgeom hf hM hf_bdd n x).trans_eq
            (by ring))
          ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
    _ = (M * C₀ / (1 - ρ)) * (1 + W x) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring
    _ ≤ ((M * C₀ + 1) / (1 - ρ)) * (1 + W x) := by
        refine mul_le_mul_of_nonneg_right ?_ hW1_pos
        exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hM hC0]) h1ρ.le

/-- Measurability of `κ.weightedPoissonSolution π f` under weighted total-variation geometric
ergodicity. -/
theorem measurable_poissonSolution_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] {W : E → ℝ}
    (hW1 : Integrable W π) (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) :
    Measurable (κ.weightedPoissonSolution π f) := by
  rw [weightedPoissonSolution_def]
  exact measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ n ∈ Finset.range N, (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x)
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦
      (κ ^ n).measurable_markovIntegralOp (hf.sub measurable_const))
    (tendsto_pi_nhds.mpr fun x ↦
      (summable_integralOp_pow_sub_integral_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom hf hM
        hf_bdd x).hasSum.tendsto_sum_nat)

/-- Square-integrability `MemLp (κ.weightedPoissonSolution π f) 2 π` when `W ∈ L²(π)`. -/
theorem memLp_poissonSolution_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] {W : E → ℝ} (hW : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hW2 : Integrable (fun x ↦ W x ^ 2) π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) :
    MemLp (κ.weightedPoissonSolution π f) 2 π := by
  have hW1 := integrable_of_integrable_sq hW hW2
  have hg_meas :=
    measurable_poissonSolution_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom hf hM hf_bdd
  obtain ⟨C, hC, hg_bdd⟩ :=
    exists_abs_poissonSolution_le_of_weightedTVDist hW0 hW1 hWk hρ0 hρ1 hC0 hgeom hf hM hf_bdd
  have hW_mem : MemLp W 2 π := (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mpr hW2
  have h1W_mem : MemLp (fun x ↦ C * (1 + W x)) 2 π :=
    ((memLp_const (1 : ℝ)).add hW_mem).const_mul C
  exact h1W_mem.mono hg_meas.aestronglyMeasurable (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC.le (by linarith [hW0 x]))]
    exact hg_bdd x)

private lemma integral_poissonSolution_eq_tsum_of_weightedTVDist {κ : Kernel E E}
    [IsMarkovKernel κ] {π η : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure η]
    {W : E → ℝ} (hW1 : Integrable W π) (hWη : Integrable W η)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) :
    ∫ x, κ.weightedPoissonSolution π f x ∂η =
      ∑' n : ℕ, ∫ x, (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x ∂η := by
  have hf₀_meas : Measurable (fun y ↦ f y - ∫ z, f z ∂π) := hf.sub measurable_const
  have hint_n (n : ℕ) :
      Integrable (fun x ↦ (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x) η :=
    integrable_of_abs_le_mul_one_add hWη ((κ ^ n).measurable_markovIntegralOp hf₀_meas)
      (C := M * C₀ * ρ ^ n) fun x ↦
        (abs_integralOp_pow_sub_integral_le hW1 hWk hgeom hf hM hf_bdd n x).trans_eq (by ring)
  set K : ℝ := M * C₀ * ∫ x, (1 + W x) ∂η
  have h1W_η := integrable_one_add hWη
  have hsum_int :
      Summable fun n ↦ ∫ x, ‖(κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x‖ ∂η := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left K)
    calc ∫ x, ‖(κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x‖ ∂η
        ≤ ∫ x, (M * C₀ * ρ ^ n) * (1 + W x) ∂η :=
          integral_mono (hint_n n).norm (h1W_η.const_mul _) fun x ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_integralOp_pow_sub_integral_le hW1 hWk hgeom hf hM hf_bdd n x).trans_eq
              (by ring)
      _ = K * ρ ^ n := by rw [integral_const_mul]; dsimp only [K]; ring
  rw [weightedPoissonSolution_def]
  refine integral_tsum (fun n ↦ (hint_n n).aestronglyMeasurable) ?_
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_n _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_int]
  exact ENNReal.ofReal_ne_top

/-- The Poisson solution `κ.weightedPoissonSolution π f` has zero `π`-expectation under weighted
geometric ergodicity. -/
theorem integral_poissonSolution_eq_zero_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {W : E → ℝ}
    (hW1 : Integrable W π) (hWk : ∀ n x, Integrable W ((κ ^ n) x))
    {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) :
    ∫ x, κ.weightedPoissonSolution π f x ∂π = 0 := by
  rw [integral_poissonSolution_eq_tsum_of_weightedTVDist hW1 hW1 hWk hρ0 hρ1 hgeom hf hM hf_bdd]
  have hf_π := integrable_of_abs_le_mul_one_add hW1 hf hf_bdd
  have hf₀_π : Integrable (fun y ↦ f y - ∫ z, f z ∂π) π := hf_π.sub (integrable_const _)
  have hzero (n : ℕ) :
      ∫ x, (κ ^ n).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x ∂π = 0 := by
    rw [integral_integralOp_eq_of_invariant_integrable (hπ.pow n) hf₀_π,
      integral_sub hf_π (integrable_const _)]
    simp [probReal_univ]
  simp_rw [hzero, tsum_zero]

/-- **Discrete Poisson equation** under weighted total-variation geometric ergodicity:
for every state `x : E`,
`κ.weightedPoissonSolution π f x - κ.markovIntegralOp (κ.weightedPoissonSolution π f) x =`
`f x - ∫ y, f y ∂π`. -/
theorem poissonSolution_sub_integralOp_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] {W : E → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hW1 : Integrable W π) (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) (x : E) :
    κ.weightedPoissonSolution π f x - κ.markovIntegralOp (κ.weightedPoissonSolution π f) x =
      f x - ∫ y, f y ∂π := by
  have hWκx : Integrable W (κ x) := by simpa only [pow_one] using hWk 1 x
  have hf₀_meas : Measurable (fun y ↦ f y - ∫ z, f z ∂π) := hf.sub measurable_const
  have hf₀_bdd (y : E) : |f y - ∫ z, f z ∂π| ≤ (M + |∫ z, f z ∂π|) * (1 + W y) := by
    have h1W : 1 ≤ 1 + W y := by linarith [hW0 y]
    calc |f y - ∫ z, f z ∂π| ≤ |f y| + |∫ z, f z ∂π| := abs_sub _ _
      _ ≤ M * (1 + W y) + |∫ z, f z ∂π| * (1 + W y) :=
          add_le_add (hf_bdd y) (le_mul_of_one_le_right (abs_nonneg _) h1W)
      _ = (M + |∫ z, f z ∂π|) * (1 + W y) := by ring
  have hPg : κ.markovIntegralOp (κ.weightedPoissonSolution π f) x =
      ∑' n : ℕ, (κ ^ (n + 1)).markovIntegralOp (fun y ↦ f y - ∫ z, f z ∂π) x := by
    rw [markovIntegralOp_apply,
      integral_poissonSolution_eq_tsum_of_weightedTVDist (η := κ x) hW1 hWκx hWk hρ0 hρ1 hgeom
        hf hM hf_bdd]
    refine tsum_congr fun n ↦ ?_
    have hf₀_int : Integrable (fun y ↦ f y - ∫ z, f z ∂π) ((κ ^ (n + 1)) x) :=
      integrable_of_abs_le_mul_one_add (hWk (n + 1) x) hf₀_meas hf₀_bdd
    rw [← markovIntegralOp_apply κ]
    exact (integralOp_pow_succ_of_integrable κ hf₀_int).symm
  have hsum := summable_integralOp_pow_sub_integral_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom
    hf hM hf_bdd x
  rw [weightedPoissonSolution_apply, hsum.tsum_eq_zero_add, hPg,
    markovIntegralOp_pow_zero κ hf₀_meas x]
  ring

end WeightedPoisson

/-! ### 2. Asymptotic Variance and Second-Moment Limit -/

section WeightedVariance

variable {E : Type*} [MeasurableSpace E]

private lemma memLp_integralOp_of_invariant {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (hπ : κ.Invariant π) {g : E → ℝ}
    (hg_meas : Measurable g) (hg_mem : MemLp g 2 π) : MemLp (κ.markovIntegralOp g) 2 π := by
  have hg_bind : MemLp g 2 (π.bind κ) := by simpa only [hπ.def] using hg_mem
  obtain ⟨hae_mem, hint_sq⟩ :=
    (Measure.memLp_two_bind_iff κ.aemeasurable hg_meas.aestronglyMeasurable).mp hg_bind
  have hbound : ∀ᵐ x ∂π, ‖κ.markovIntegralOp g x ^ 2‖ ≤ ∫ y, ‖g y‖ ^ 2 ∂κ x := by
    filter_upwards [hae_mem] with x hx
    have hg_int : Integrable g (κ x) := hx.integrable one_le_two
    have hgsq_int : Integrable (fun y ↦ g y ^ 2) (κ x) := hx.integrable_sq
    have h_diff : 0 ≤ ∫ y, (g y - κ.markovIntegralOp g x) ^ 2 ∂(κ x) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_int : Integrable (fun y ↦ g y ^ 2 - (2 * κ.markovIntegralOp g x) * g y) (κ x) :=
      hgsq_int.sub (hg_int.const_mul _)
    have hexp : ∫ y, (g y - κ.markovIntegralOp g x) ^ 2 ∂(κ x) =
        (∫ y, g y ^ 2 ∂(κ x)) - κ.markovIntegralOp g x ^ 2 := by
      rw [show (fun y ↦ (g y - κ.markovIntegralOp g x) ^ 2) =
          fun y ↦ (g y ^ 2 - (2 * κ.markovIntegralOp g x) * g y) + κ.markovIntegralOp g x ^ 2 by
        ext y; ring,
        integral_add hsub_int (integrable_const _), integral_sub hgsq_int (hg_int.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul, markovIntegralOp_apply]
      ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp_rw [Real.norm_eq_abs, sq_abs]
    linarith
  have hh_meas : Measurable (κ.markovIntegralOp g) := κ.measurable_markovIntegralOp hg_meas
  refine (memLp_two_iff_integrable_sq hh_meas.aestronglyMeasurable).mpr ?_
  exact hint_sq.mono' (hh_meas.pow_const 2).aestronglyMeasurable hbound

private lemma memLp_eval_of_invariant {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    (hπ : κ.Invariant π) {φ : E → ℝ} (hφ : Measurable φ)
    (hφ_mem : MemLp φ 2 π) (k : ℕ) :
    MemLp (fun ω : ℕ → E ↦ φ (ω k)) 2 (markovChainLaw π κ) := by
  have hmap : (markovChainLaw π κ).map (fun ω : ℕ → E ↦ ω k) = π := by
    rw [Measure.markovChainLaw_map_eval, hπ.pow_comp k]
  refine (memLp_map_measure_iff ?_ (measurable_pi_apply k).aemeasurable).mp ?_
  · rw [hmap]; exact hφ.aestronglyMeasurable
  · rw [hmap]; exact hφ_mem

private lemma memLp_martingaleStep_of_invariant {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (hπ : κ.Invariant π) {g : E → ℝ}
    (hg_meas : Measurable g) (hg_mem : MemLp g 2 π) :
    MemLp (fun ω : ℕ → E ↦ g (ω 1) - κ.markovIntegralOp g (ω 0)) 2 (markovChainLaw π κ) :=
  (memLp_eval_of_invariant hπ hg_meas hg_mem 1).sub
    (memLp_eval_of_invariant hπ (κ.measurable_markovIntegralOp hg_meas)
      (memLp_integralOp_of_invariant hπ hg_meas hg_mem) 0)

/-- **Path-space second-moment formula for `asymptoticVariance`**:
under weighted geometric ergodicity and `W ∈ L²(π)`,
`κ.weightedAsymptoticVariance π f` equals
`∫ ω, (g (ω 1) - κ.markovIntegralOp g (ω 0)) ^ 2 ∂(markovChainLaw π κ)`
where `g = κ.weightedPoissonSolution π f`. -/
theorem asymptoticVariance_eq_integral_sq_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW2 : Integrable (fun x ↦ W x ^ 2) π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) :
    κ.weightedAsymptoticVariance π f =
      ∫ ω, (κ.weightedPoissonSolution π f (ω 1) -
        κ.markovIntegralOp (κ.weightedPoissonSolution π f) (ω 0)) ^ 2 ∂(markovChainLaw π κ) := by
  have hW1 := integrable_of_integrable_sq hW hW2
  set g := κ.weightedPoissonSolution π f
  have hg_meas : Measurable g :=
    measurable_poissonSolution_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom hf hM hf_bdd
  have hg_mem : MemLp g 2 π :=
    memLp_poissonSolution_of_weightedTVDist hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf hM hf_bdd
  have hD_mem := memLp_martingaleStep_of_invariant hπ hg_meas hg_mem
  have hD_sq : Integrable (fun ω : ℕ → E ↦ (g (ω 1) - κ.markovIntegralOp g (ω 0)) ^ 2)
      (markovChainLaw π κ) := hD_mem.integrable_sq
  have hpair : (markovChainLaw π κ).map (fun ω : ℕ → E ↦ (ω 0, ω 1)) = π ⊗ₘ κ := by
    rw [markovChainLaw_map_pair_succ, markovChainLaw_map_eval_zero]
  set F : E × E → ℝ := fun p ↦ (g p.2 - κ.markovIntegralOp g p.1) ^ 2
  have hF_meas : Measurable F :=
    ((hg_meas.comp measurable_snd).sub
      ((κ.measurable_markovIntegralOp hg_meas).comp measurable_fst)).pow_const 2
  have hpair_meas : Measurable (fun ω : ℕ → E ↦ (ω 0, ω 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hF_int : Integrable F (π ⊗ₘ κ) := by
    rw [← hpair]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hpair_meas.aemeasurable).mpr hD_sq
  rw [weightedAsymptoticVariance_def, ← Measure.integral_compProd hF_int, ← hpair,
    integral_map hpair_meas.aemeasurable hF_meas.aestronglyMeasurable]

/-- **Square-integrable martingale difference array for weighted Poisson increments**: for any
scalar scaling `c : ℕ → ℝ`, the array `c n * (g (ω (j + 1)) - κ.markovIntegralOp g (ω j))` forms a
square-integrable martingale difference array under `markovChainLaw π κ` and `Filtration.piLE`. -/
theorem isMartingaleDiffArray_poissonStep_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW2 : Integrable (fun x ↦ W x ^ 2) π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) (c : ℕ → ℝ) :
    IsMartingaleDiffArray
      (fun n j (ω : ℕ → E) ↦
        c n * (κ.weightedPoissonSolution π f (ω (j + 1)) -
          κ.markovIntegralOp (κ.weightedPoissonSolution π f) (ω j)))
      (fun _ ↦ Filtration.piLE) id (fun _ ↦ markovChainLaw π κ) := by
  set P_π := markovChainLaw π κ
  set g := κ.weightedPoissonSolution π f
  set h := κ.markovIntegralOp g
  have hW1 := integrable_of_integrable_sq hW hW2
  have hg_meas : Measurable g :=
    measurable_poissonSolution_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom hf hM hf_bdd
  have hh_meas : Measurable h := κ.measurable_markovIntegralOp hg_meas
  have hg_mem : MemLp g 2 π :=
    memLp_poissonSolution_of_weightedTVDist hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf hM hf_bdd
  have hh_mem : MemLp h 2 π := memLp_integralOp_of_invariant hπ hg_meas hg_mem
  have hD₀_mem : MemLp (fun ω : ℕ → E ↦ g (ω 1) - h (ω 0)) 2 P_π :=
    memLp_martingaleStep_of_invariant hπ hg_meas hg_mem
  rw [isMartingaleDiffArray_iff]
  intro n j _
  have hsm1 : StronglyMeasurable[Filtration.piLE (j + 1)] (fun ω : ℕ → E ↦ g (ω (j + 1))) :=
    hg_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE (j + 1))
  have hsm0 : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → E ↦ h (ω j)) :=
    hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE j)
  have hsm : StronglyMeasurable[Filtration.piLE (j + 1)]
      (fun ω : ℕ → E ↦ c n * (g (ω (j + 1)) - h (ω j))) :=
    stronglyMeasurable_const.mul (hsm1.sub (hsm0.mono (Filtration.piLE.mono (Nat.le_succ j))))
  have hDj_mem : MemLp (fun ω : ℕ → E ↦ g (ω (j + 1)) - h (ω j)) 2 P_π := by
    have hcomp := hD₀_mem.comp_measurePreserving
      ((hπ.measurePreserving_shift_markovChainLaw).iterate j)
    simpa only [Function.comp_def, shift_iterate_apply, Nat.add_comm 1 j, zero_add] using hcomp
  have hmem : MemLp (fun ω : ℕ → E ↦ c n * (g (ω (j + 1)) - h (ω j))) 2 P_π :=
    hDj_mem.const_mul (c n)
  have hg_int_step : Integrable (fun y : ℕ → E ↦ g (y 1))
      (markovChainLaw ((κ ^ j : Kernel E E) ∘ₘ π) κ) := by
    rw [hπ.pow_comp j]
    exact (memLp_eval_of_invariant hπ hg_meas hg_mem 1).integrable one_le_two
  have hce_g_raw := Measure.condExp_shift_iterate_markovChainLaw π κ j hg_int_step
  have hce_g : P_π[fun ω ↦ g (ω (j + 1)) | Filtration.piLE j] =ᵐ[P_π] fun ω ↦ h (ω j) := by
    rw [show (fun x : ℕ → E ↦ g (((shift E)^[j] x) 1)) = fun ω ↦ g (ω (j + 1)) by
      ext ω; rw [shift_iterate_apply, Nat.add_comm]] at hce_g_raw
    refine hce_g_raw.trans (.of_forall fun ω ↦ ?_)
    dsimp only [h]
    have hmap : (markovChainLaw (Measure.dirac (ω j)) κ).map (fun y : ℕ → E ↦ y 1) = κ (ω j) := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
    rw [markovIntegralOp_apply, ← hmap, integral_map (measurable_pi_apply 1).aemeasurable
      hg_meas.aestronglyMeasurable]
  have hint_g : Integrable (fun ω : ℕ → E ↦ g (ω (j + 1))) P_π :=
    (memLp_eval_of_invariant hπ hg_meas hg_mem (j + 1)).integrable one_le_two
  have hint_h : Integrable (fun ω : ℕ → E ↦ h (ω j)) P_π :=
    (memLp_eval_of_invariant hπ hh_meas hh_mem j).integrable one_le_two
  have hce_h : P_π[fun ω ↦ h (ω j) | Filtration.piLE j] =ᵐ[P_π] fun ω ↦ h (ω j) :=
    .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (Filtration.le _ j) hsm0 hint_h) ω
  have hce0 : P_π[fun ω ↦ c n * (g (ω (j + 1)) - h (ω j)) | Filtration.piLE j] =ᵐ[P_π] 0 := by
    have hsmul : P_π[fun ω ↦ c n * (g (ω (j + 1)) - h (ω j)) | Filtration.piLE j] =ᵐ[P_π]
        c n • P_π[fun ω ↦ g (ω (j + 1)) - h (ω j) | Filtration.piLE j] :=
      condExp_smul (c n) (fun ω : ℕ → E ↦ g (ω (j + 1)) - h (ω j)) (Filtration.piLE j)
    filter_upwards [hsmul, condExp_sub hint_g hint_h (Filtration.piLE j), hce_g, hce_h]
      with ω hsmul' hs hg1 hh1
    change P_π[fun ω ↦ g (ω (j + 1)) - h (ω j) | Filtration.piLE j] ω =
      P_π[fun ω ↦ g (ω (j + 1)) | Filtration.piLE j] ω -
        P_π[fun ω ↦ h (ω j) | Filtration.piLE j] ω at hs
    rw [hsmul', Pi.smul_apply, smul_eq_mul, hs, hg1, hh1, sub_self, mul_zero]; rfl
  exact ⟨hsm, hmem, hmem.integrable one_le_two, hce0⟩

/-- **Unconditional Lindeberg condition for stationary `L²(π)` Markov increments**:
for any measurable `g ∈ L²(π)` and `κ`-invariant `π`, the rescaled increment array
`((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - κ.markovIntegralOp g (ω j))` satisfies
`IsUncondLindebergArray`. -/
theorem isUncondLindebergArray_sub_integralOp {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsFiniteMeasure π] (hπ : κ.Invariant π) {g : E → ℝ} (hg_meas : Measurable g)
    (hg_mem : MemLp g 2 π) :
    IsUncondLindebergArray
      (fun n j (ω : ℕ → E) ↦ ((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - κ.markovIntegralOp g (ω j)))
      id (fun _ ↦ markovChainLaw π κ) := by
  set P_π := markovChainLaw π κ
  set h := κ.markovIntegralOp g
  set D₀ : (ℕ → E) → ℝ := fun ω ↦ g (ω 1) - h (ω 0)
  have hh_meas : Measurable h := κ.measurable_markovIntegralOp hg_meas
  have hD₀_mem : MemLp D₀ 2 P_π := memLp_martingaleStep_of_invariant hπ hg_meas hg_mem
  have hD₀_sq : Integrable (fun ω ↦ D₀ ω ^ 2) P_π := hD₀_mem.integrable_sq
  have hD₀_meas : Measurable D₀ :=
    (hg_meas.comp (measurable_pi_apply 1)).sub (hh_meas.comp (measurable_pi_apply 0))
  rw [isUncondLindebergArray_iff]
  intro ε hε
  let F : ℕ → (ℕ → E) → ℝ := fun n ω ↦
    Set.indicator {ω' | Real.sqrt n * ε < |D₀ ω'|} (fun ω' ↦ D₀ ω' ^ 2) ω
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P_π :=
    ((hD₀_meas.pow_const 2).indicator
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp hD₀_meas))).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ ω ∂P_π, ‖F n ω‖ ≤ D₀ ω ^ 2 := .of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) _
  have hF_lim : ∀ᵐ ω ∂P_π, Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 0) := .of_forall fun ω ↦ by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n * ε) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsqrt.eventually_ge_atTop (|D₀ ω|)] with n hn
    simp [F, not_lt.mpr hn]
  have htend := tendsto_integral_of_dominated_convergence (fun ω ↦ D₀ ω ^ 2) hF_meas hD₀_sq
    hF_bound hF_lim
  rw [integral_zero] at htend
  refine htend.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hterm (j : ℕ) :
      ∫ ω in {ω | ε < |((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - h (ω j))|},
        (((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - h (ω j))) ^ 2 ∂P_π =
      (n : ℝ)⁻¹ * ∫ ω, F n ω ∂P_π := by
    have hmp := (hπ.measurePreserving_shift_markovChainLaw).iterate j
    have heq : (fun ω : ℕ → E ↦ Set.indicator
        {ω' | ε < |((n : ℝ)⁻¹).sqrt * (g (ω' (j + 1)) - h (ω' j))|}
        (fun ω' ↦ (((n : ℝ)⁻¹).sqrt * (g (ω' (j + 1)) - h (ω' j))) ^ 2) ω) =
        fun ω ↦ (n : ℝ)⁻¹ * F n ((shift E)^[j] ω) := by
      ext ω
      have hid1 : g (ω (j + 1)) - h (ω j) = D₀ ((shift E)^[j] ω) := by
        simp [D₀, shift_iterate_apply, Nat.add_comm]
      have hcond : ε < |((n : ℝ)⁻¹).sqrt * D₀ ((shift E)^[j] ω)| ↔
          Real.sqrt n * ε < |D₀ ((shift E)^[j] ω)| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_inv,
          lt_inv_mul_iff₀ hsqrt_pos, mul_comm]
      have hsq : (((n : ℝ)⁻¹).sqrt * D₀ ((shift E)^[j] ω)) ^ 2 =
          (n : ℝ)⁻¹ * D₀ ((shift E)^[j] ω) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hn_pos.le)]
      simp only [F, hid1, Set.indicator_apply, Set.mem_ofPred_eq, hcond, hsq, mul_ite, mul_zero]
    have hF_ind_meas : Measurable (fun w : ℕ → E ↦ (n : ℝ)⁻¹ * F n w) :=
      measurable_const.mul ((hD₀_meas.pow_const 2).indicator
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp hD₀_meas)))
    have hdiff_abs_meas : Measurable (fun ω : ℕ → E ↦
        |((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - h (ω j))|) :=
      continuous_abs.measurable.comp
        (measurable_const.mul ((hg_meas.comp (measurable_pi_apply (j + 1))).sub
          (hh_meas.comp (measurable_pi_apply j))))
    rw [← integral_indicator (measurableSet_lt measurable_const hdiff_abs_meas), heq,
      ← integral_map hmp.measurable.aemeasurable hF_ind_meas.aestronglyMeasurable, hmp.map_eq,
      integral_const_mul]
  simp_rw [id_eq, hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hn_pos.ne', one_mul]

/-- **Asymptotic second-moment limit**: under weighted geometric ergodicity and `W ∈ L²(π)`,
`(n : ℝ)⁻¹ * ∫ ω, (∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π)) ^ 2 ∂(markovChainLaw π κ)`
converges to `κ.weightedAsymptoticVariance π f` as `n → ∞`. -/
theorem tendsto_inv_mul_integral_sq_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW2 : Integrable (fun x ↦ W x ^ 2) π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∫ ω, (∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π)) ^ 2 ∂(markovChainLaw π κ))
      atTop (𝓝 (κ.weightedAsymptoticVariance π f)) := by
  set P_π := markovChainLaw π κ
  set g := κ.weightedPoissonSolution π f
  set h := κ.markovIntegralOp g
  have hW1 := integrable_of_integrable_sq hW hW2
  have hg_meas : Measurable g :=
    measurable_poissonSolution_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom hf hM hf_bdd
  have hh_meas : Measurable h := κ.measurable_markovIntegralOp hg_meas
  have hg_mem : MemLp g 2 π :=
    memLp_poissonSolution_of_weightedTVDist hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf hM hf_bdd
  have hh_mem : MemLp h 2 π := memLp_integralOp_of_invariant hπ hg_meas hg_mem
  have hmda := isMartingaleDiffArray_poissonStep_of_weightedTVDist hπ hW hW0 hW2 hWk hρ0 hρ1 hC0
    hgeom hf hM hf_bdd (fun _ ↦ 1)
  have hvar := asymptoticVariance_eq_integral_sq_of_weightedTVDist hπ hW hW0 hW2 hWk hρ0 hρ1 hC0
    hgeom hf hM hf_bdd
  set v := κ.weightedAsymptoticVariance π f
  have hM_sq (n : ℕ) (hn : 0 < n) :
      (n : ℝ)⁻¹ * ∫ ω, (∑ j ∈ Finset.range n, (g (ω (j + 1)) - h (ω j))) ^ 2 ∂P_π = v := by
    have hsum := hmda.integral_sum_sq_eq n
    simp only [id_eq, one_mul] at hsum
    have hterm (j : ℕ) : ∫ ω, (g (ω (j + 1)) - h (ω j)) ^ 2 ∂P_π = v := by
      rw [hvar]
      have hmp : MeasurePreserving (shift E)^[j] P_π P_π :=
        (hπ.measurePreserving_shift_markovChainLaw).iterate j
      have hφ_meas : Measurable (fun w : ℕ → E ↦ (g (w 1) - h (w 0)) ^ 2) :=
        ((hg_meas.comp (measurable_pi_apply 1)).sub
          (hh_meas.comp (measurable_pi_apply 0))).pow_const 2
      have hid : (fun ω : ℕ → E ↦ (g (ω (j + 1)) - h (ω j)) ^ 2) =
          fun ω : ℕ → E ↦ (g (((shift E)^[j] ω) 1) - h (((shift E)^[j] ω) 0)) ^ 2 := by
        ext ω; simp [shift_iterate_apply, Nat.add_comm]
      rw [hid, ← integral_map hmp.measurable.aemeasurable hφ_meas.aestronglyMeasurable, hmp.map_eq]
    rw [hsum]
    simp_rw [rowPredictableQuadVar_def, id_eq]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
    have hsum_eq : ∑ j ∈ Finset.range n,
        ∫ ω, ((markovChainLaw π κ)[fun ω' ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2 |
          Filtration.piLE j]) ω ∂P_π = ∑ _ ∈ Finset.range n, v := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∫ ω, (P_π[fun ω' ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2 |
        Filtration.piLE j]) ω ∂P_π = v
      rw [integral_condExp (Filtration.le Filtration.piLE j), hterm j]
    rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  set C_h : ℝ := 4 * ∫ x, h x ^ 2 ∂π
  have hCh_nn : 0 ≤ C_h := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hR_le (n : ℕ) : ∫ ω, (h (ω 0) - h (ω n)) ^ 2 ∂P_π ≤ C_h := by
    have h0_mem := memLp_eval_of_invariant hπ hh_meas hh_mem 0
    have hn_mem := memLp_eval_of_invariant hπ hh_meas hh_mem n
    have h0_sq : Integrable (fun ω : ℕ → E ↦ h (ω 0) ^ 2) P_π := h0_mem.integrable_sq
    have hn_sq : Integrable (fun ω : ℕ → E ↦ h (ω n) ^ 2) P_π := hn_mem.integrable_sq
    have h0_eq : ∫ ω, h (ω 0) ^ 2 ∂P_π = ∫ x, h x ^ 2 ∂π := by
      have hmap : P_π.map (fun ω : ℕ → E ↦ ω 0) = π := markovChainLaw_map_eval_zero π κ
      rw [← hmap, integral_map (measurable_pi_apply 0).aemeasurable
        (hh_meas.pow_const 2).aestronglyMeasurable]
    have hn_eq : ∫ ω, h (ω n) ^ 2 ∂P_π = ∫ x, h x ^ 2 ∂π := by
      have hmap : P_π.map (fun ω : ℕ → E ↦ ω n) = π := by
        rw [Measure.markovChainLaw_map_eval, hπ.pow_comp n]
      rw [← hmap, integral_map (measurable_pi_apply n).aemeasurable
        (hh_meas.pow_const 2).aestronglyMeasurable]
    calc ∫ ω, (h (ω 0) - h (ω n)) ^ 2 ∂P_π
        ≤ ∫ ω, 2 * (h (ω 0) ^ 2 + h (ω n) ^ 2) ∂P_π :=
          integral_mono (h0_mem.sub hn_mem).integrable_sq ((h0_sq.add hn_sq).const_mul 2)
            fun ω ↦ by nlinarith [sq_nonneg (h (ω 0) + h (ω n))]
      _ = 2 * (∫ ω, h (ω 0) ^ 2 ∂P_π + ∫ ω, h (ω n) ^ 2 ∂P_π) := by
          rw [integral_const_mul, integral_add h0_sq hn_sq]
      _ = C_h := by rw [h0_eq, hn_eq]; dsimp only [C_h]; ring
  have htele_Icc (n : ℕ) (ω : ℕ → E) :
      ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π) =
        (∑ j ∈ Finset.range n, (g (ω (j + 1)) - h (ω j))) + (h (ω 0) - h (ω n)) := by
    have htele : ∑ j ∈ Finset.range n, (h (ω j) - h (ω (j + 1))) = h (ω 0) - h (ω n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hshift_sum : ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π) =
        ∑ j ∈ Finset.range n, (f (ω (j + 1)) - ∫ y, f y ∂π) :=
      (Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hshift_sum, ← htele, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp := poissonSolution_sub_integralOp_of_weightedTVDist hW0 hW1 hWk hρ0 hρ1 hgeom hf hM
      hf_bdd (ω (j + 1))
    dsimp only [g, h] at hp ⊢; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set t : ℝ := ε / (2 * (v + 1))
  have ht : 0 < t := div_pos hε (by linarith [κ.weightedAsymptoticVariance_nonneg π f])
  have ht_inv : 0 < 1 + t⁻¹ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + t⁻¹) * C_h / (ε / 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hn)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set Mn : (ℕ → E) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, (g (ω (j + 1)) - h (ω j))
  set Rn : (ℕ → E) → ℝ := fun ω ↦ h (ω 0) - h (ω n)
  have hMn_mem : MemLp Mn 2 P_π := memLp_finsetSum _ fun j hj ↦ by
    simpa only [id_eq, one_mul] using hmda.memLp n (Finset.mem_range.mp hj)
  have hRn_mem : MemLp Rn 2 P_π :=
    (memLp_eval_of_invariant hπ hh_meas hh_mem 0).sub
      (memLp_eval_of_invariant hπ hh_meas hh_mem n)
  have hMn_sq : Integrable (fun ω ↦ Mn ω ^ 2) P_π := hMn_mem.integrable_sq
  have hRn_sq : Integrable (fun ω ↦ Rn ω ^ 2) P_π := hRn_mem.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * (Mn ω * Rn ω)) P_π :=
    (hMn_mem.integrable_mul hRn_mem).const_mul 2
  have hpt (ω : ℕ → E) : |(Mn ω + Rn ω) ^ 2 - Mn ω ^ 2| ≤
      t * Mn ω ^ 2 + (1 + t⁻¹) * Rn ω ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt t * |Mn ω| - (Real.sqrt t)⁻¹ * |Rn ω|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht.le, inv_pow, Real.sq_sqrt ht.le,
      sq_abs, sq_abs] at hsq
    have hsc : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
    have hyoung : 2 * |Mn ω * Rn ω| ≤ t * Mn ω ^ 2 + t⁻¹ * Rn ω ^ 2 := by
      rw [abs_mul]
      calc 2 * (|Mn ω| * |Rn ω|) = 2 * (Real.sqrt t * |Mn ω|) * ((Real.sqrt t)⁻¹ * |Rn ω|) := by
            rw [show 2 * (Real.sqrt t * |Mn ω|) * ((Real.sqrt t)⁻¹ * |Rn ω|) =
              2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (|Mn ω| * |Rn ω|) by ring, hsc, mul_one]
        _ ≤ t * Mn ω ^ 2 + t⁻¹ * Rn ω ^ 2 := by linarith
    have hid : (Mn ω + Rn ω) ^ 2 - Mn ω ^ 2 = Rn ω ^ 2 + 2 * (Mn ω * Rn ω) := by ring
    calc |(Mn ω + Rn ω) ^ 2 - Mn ω ^ 2|
        ≤ |Rn ω ^ 2| + |2 * (Mn ω * Rn ω)| := hid ▸ abs_add_le _ _
      _ = Rn ω ^ 2 + 2 * |Mn ω * Rn ω| := by rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ ≤ t * Mn ω ^ 2 + (1 + t⁻¹) * Rn ω ^ 2 := by linarith
  have hsum_eq : (fun ω : ℕ → E ↦ (∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π)) ^ 2) =
      fun ω ↦ (Mn ω + Rn ω) ^ 2 := by ext ω; rw [htele_Icc n ω]
  have hdiff_int : Integrable (fun ω ↦ (Mn ω + Rn ω) ^ 2 - Mn ω ^ 2) P_π :=
    (hRn_sq.add hcross_int).congr (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
  have hbound : |(n : ℝ)⁻¹ * ∫ ω, (Mn ω + Rn ω) ^ 2 ∂P_π - v| ≤
      t * v + (1 + t⁻¹) * (C_h / (n : ℝ)) := by
    have hM_eq := hM_sq n hn_pos
    change (n : ℝ)⁻¹ * ∫ ω, Mn ω ^ 2 ∂P_π = v at hM_eq
    have hMnRn_sq : Integrable (fun ω ↦ (Mn ω + Rn ω) ^ 2) P_π :=
      (hMn_mem.add hRn_mem).integrable_sq
    nth_rw 1 [← hM_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le),
      ← integral_sub hMnRn_sq hMn_sq]
    calc (n : ℝ)⁻¹ * |∫ ω, ((Mn ω + Rn ω) ^ 2 - Mn ω ^ 2) ∂P_π|
        ≤ (n : ℝ)⁻¹ * ∫ ω, |(Mn ω + Rn ω) ^ 2 - Mn ω ^ 2| ∂P_π :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hnR.le)
      _ ≤ (n : ℝ)⁻¹ * ∫ ω, (t * Mn ω ^ 2 + (1 + t⁻¹) * Rn ω ^ 2) ∂P_π :=
          mul_le_mul_of_nonneg_left (integral_mono hdiff_int.abs
            ((hMn_sq.const_mul t).add (hRn_sq.const_mul (1 + t⁻¹))) hpt)
            (inv_nonneg.mpr hnR.le)
      _ = t * ((n : ℝ)⁻¹ * ∫ ω, Mn ω ^ 2 ∂P_π) +
            (1 + t⁻¹) * ((n : ℝ)⁻¹ * ∫ ω, Rn ω ^ 2 ∂P_π) := by
          rw [integral_add (hMn_sq.const_mul t) (hRn_sq.const_mul (1 + t⁻¹)),
            integral_const_mul, integral_const_mul]; ring
      _ ≤ t * v + (1 + t⁻¹) * (C_h / (n : ℝ)) := by
          rw [hM_eq, div_eq_mul_inv, mul_comm C_h]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hR_le n) (inv_nonneg.mpr hnR.le)) ht_inv.le)
  have htv : t * v < ε / 2 := by
    have hv_nn : 0 ≤ v := κ.weightedAsymptoticVariance_nonneg π f
    calc t * v = ε * (v / (2 * (v + 1))) := by dsimp only [t]; ring
      _ < ε * (1 / 2) := by
          refine mul_lt_mul_of_pos_left ?_ hε
          rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
      _ = ε / 2 := by ring
  have hRn_lt : (1 + t⁻¹) * (C_h / (n : ℝ)) < ε / 2 := by
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have hlt := (div_lt_iff₀ (half_pos hε)).mp hN
    calc (1 + t⁻¹) * (C_h / (n : ℝ)) = (1 + t⁻¹) * C_h / (n : ℝ) := by ring
      _ < ε / 2 := (div_lt_iff₀ hnR).mpr (by nlinarith [half_pos hε])
  rw [Real.dist_eq, hsum_eq]; linarith

end WeightedVariance

end ProbabilityTheory.Kernel
