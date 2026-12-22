/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.MeasureTheory.Function.Holder

/-!
# Stochastic Gradient Oracles and Momentum Iterations

Filtered stochastic gradient oracles with affine conditional variance bounds
$\mathbb{E}[\|g_n - \nabla f(x_n)\|^2 \mid \mathcal{F}_n] \le \rho \|\nabla f(x_n)\|^2 + \sigma^2$,
conditional inner-product and second-moment bounds, and canonical stochastic gradient descent
(SGD) and heavy-ball / Polyak momentum recursions on real inner product spaces.

## Main declarations

* `ProbabilityTheory.IsStochasticGradOracle`, `ProbabilityTheory.isStochasticGradOracle_def`,
  `ProbabilityTheory.isStochasticGradOracle_iff`: unbiased conditional stochastic gradient oracle
  with affine conditional second-moment noise bound.
* `ProbabilityTheory.IsStochasticGradOracle.of_deterministic`: deterministic gradient oracle
  instantiation with $(\rho, \sigma) = (0, 0)$.
* `ProbabilityTheory.IsStochasticGradOracle.condExp_inner_left_ae_eq`,
  `ProbabilityTheory.IsStochasticGradOracle.condExp_inner_right_ae_eq`,
  `ProbabilityTheory.IsStochasticGradOracle.condExp_norm_sq_ae_le`,
  `ProbabilityTheory.IsStochasticGradOracle.integral_inner_left_eq`,
  `ProbabilityTheory.IsStochasticGradOracle.integral_norm_sq_le`: conditional and unconditional
  inner-product identities and second-moment upper bounds.
* `ProbabilityTheory.sgdIter`, `ProbabilityTheory.sgdMomentumVel`,
  `ProbabilityTheory.sgdMomentumIter`: canonical SGD and momentum-SGD iterate processes with
  measurability and $L^2$ propagation lemmas.
* `ProbabilityTheory.exists_nontrivial_isStochasticGradOracle_bool`,
  `ProbabilityTheory.not_isStochasticGradOracle_biased_bool`: non-vacuity and sharpness witnesses
  on the fair-coin probability space over `Bool`.

## References

* Xiaoyu Wang, Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum
  Variants*, arXiv:2201.10245 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

section OracleDef

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A stochastic gradient oracle `g : ℕ → Ω → E` for a deterministic vector field `gradf : E → E`
along an iterate process `x : ℕ → Ω → E` adapted to `(ℱ, μ)` with variance parameters `ρ ≥ 0` and
`σ ≥ 0`: each `g n` is strongly `ℱ (n + 1)`-measurable and square-integrable, `gradf ∘ x n` is
strongly `ℱ n`-measurable and square-integrable, `μ[g n | ℱ n] =ᵐ[μ] gradf ∘ x n`, and
`μ[‖g n - gradf (x n)‖^2 | ℱ n] ≤ᵐ[μ] ρ * ‖gradf (x n)‖^2 + σ^2`. -/
def IsStochasticGradOracle (gradf : E → E) (x g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (ρ σ : ℝ) : Prop :=
  0 ≤ ρ ∧ 0 ≤ σ ∧
    (∀ n, StronglyMeasurable[ℱ (n + 1)] (g n)) ∧
    (∀ n, MemLp (g n) 2 μ) ∧
    (∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x n ω))) ∧
    (∀ n, MemLp (fun ω ↦ gradf (x n ω)) 2 μ) ∧
    (∀ n, μ[g n | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x n ω)) ∧
    (∀ n, μ[fun ω ↦ ‖g n ω - gradf (x n ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ ρ * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2)

/-- Defining condition for `ProbabilityTheory.IsStochasticGradOracle`. -/
theorem isStochasticGradOracle_def (gradf : E → E) (x g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (ρ σ : ℝ) :
    IsStochasticGradOracle gradf x g ℱ μ ρ σ =
      (0 ≤ ρ ∧ 0 ≤ σ ∧
        (∀ n, StronglyMeasurable[ℱ (n + 1)] (g n)) ∧
        (∀ n, MemLp (g n) 2 μ) ∧
        (∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x n ω))) ∧
        (∀ n, MemLp (fun ω ↦ gradf (x n ω)) 2 μ) ∧
        (∀ n, μ[g n | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x n ω)) ∧
        (∀ n, μ[fun ω ↦ ‖g n ω - gradf (x n ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ]
          fun ω ↦ ρ * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2)) := rfl

/-- Characterization of `ProbabilityTheory.IsStochasticGradOracle`. -/
@[simp, grind =]
theorem isStochasticGradOracle_iff {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ} :
    IsStochasticGradOracle gradf x g ℱ μ ρ σ ↔
      0 ≤ ρ ∧ 0 ≤ σ ∧
        (∀ n, StronglyMeasurable[ℱ (n + 1)] (g n)) ∧
        (∀ n, MemLp (g n) 2 μ) ∧
        (∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x n ω))) ∧
        (∀ n, MemLp (fun ω ↦ gradf (x n ω)) 2 μ) ∧
        (∀ n, μ[g n | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x n ω)) ∧
        (∀ n, μ[fun ω ↦ ‖g n ω - gradf (x n ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ]
          fun ω ↦ ρ * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2) := Iff.rfl

/-- Nonnegativity of the multiplicative variance factor `ρ`. -/
theorem IsStochasticGradOracle.nonneg_ρ {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) : 0 ≤ ρ := h.1

/-- Nonnegativity of the additive noise scale `σ`. -/
theorem IsStochasticGradOracle.nonneg_σ {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) : 0 ≤ σ := h.2.1

/-- Each stochastic gradient `g n` is strongly `ℱ (n + 1)`-measurable. -/
theorem IsStochasticGradOracle.stronglyMeasurable_g {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    StronglyMeasurable[ℱ (n + 1)] (g n) := h.2.2.1 n

/-- Each stochastic gradient `g n` belongs to `L^2(μ; E)`. -/
theorem IsStochasticGradOracle.memLp_g {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    MemLp (g n) 2 μ := h.2.2.2.1 n

/-- Each true gradient `gradf ∘ x n` is strongly `ℱ n`-measurable. -/
theorem IsStochasticGradOracle.stronglyMeasurable_grad {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x n ω)) := h.2.2.2.2.1 n

/-- Each true gradient `gradf ∘ x n` belongs to `L^2(μ; E)`. -/
theorem IsStochasticGradOracle.memLp_grad {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    MemLp (fun ω ↦ gradf (x n ω)) 2 μ := h.2.2.2.2.2.1 n

/-- Conditional unbiasedness `μ[g n | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x n ω)`. -/
theorem IsStochasticGradOracle.condExp_g_ae_eq {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    μ[g n | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x n ω) := h.2.2.2.2.2.2.1 n

/-- Conditional error variance bound
`μ[fun ω ↦ ‖g n ω - gradf (x n ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ ρ * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2`. -/
theorem IsStochasticGradOracle.condExp_sq_error_ae_le {gradf : E → E} {x g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    μ[fun ω ↦ ‖g n ω - gradf (x n ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ ρ * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2 := h.2.2.2.2.2.2.2 n

/-- The exact deterministic gradient oracle `g n ω = gradf (x n ω)` satisfies
`ProbabilityTheory.IsStochasticGradOracle` with zero variance `(ρ, σ) = (0, 0)`. -/
theorem IsStochasticGradOracle.of_deterministic {gradf : E → E}
    {x : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmeas : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x n ω)))
    (hL2 : ∀ n, MemLp (fun ω ↦ gradf (x n ω)) 2 μ) :
    IsStochasticGradOracle gradf x (fun n ω ↦ gradf (x n ω)) ℱ μ 0 0 := by
  refine ⟨le_rfl, le_rfl, fun n ↦ (hmeas n).mono (ℱ.mono (Nat.le_succ n)), hL2, hmeas, hL2,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (condExp_of_stronglyMeasurable (ℱ.le n) (hmeas n)
      ((hL2 n).integrable one_le_two)).eventuallyEq
  · have hzero : (fun ω ↦ ‖gradf (x n ω) - gradf (x n ω)‖ ^ 2) = (0 : Ω → ℝ) := by
      ext ω; simp
    rw [hzero, condExp_zero]
    exact EventuallyEq.le (EventuallyEq.of_eq (by ext ω; simp))

/-- The centered noise sequence `d n ω = g n ω - gradf (x n ω)` is a martingale-difference
sequence with respect to `(ℱ, μ)`. -/
theorem IsStochasticGradOracle.isMartingaleDifference_noise [CompleteSpace E]
    {gradf : E → E} {x g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) :
    IsMartingaleDifference (fun n ω ↦ g n ω - gradf (x n ω)) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ (h.stronglyMeasurable_g n).sub
      ((h.stronglyMeasurable_grad n).mono (ℱ.mono (Nat.le_succ n))),
    fun n ↦ ((h.memLp_g n).sub (h.memLp_grad n)).integrable one_le_two, fun n ↦ ?_⟩
  have h1 := condExp_sub ((h.memLp_g n).integrable one_le_two)
    ((h.memLp_grad n).integrable one_le_two) (ℱ n)
  have h2 := condExp_of_stronglyMeasurable (ℱ.le n) (h.stronglyMeasurable_grad n)
    ((h.memLp_grad n).integrable one_le_two)
  have hfun : (fun ω ↦ g n ω - gradf (x n ω)) = g n - fun ω ↦ gradf (x n ω) := rfl
  rw [hfun]
  filter_upwards [h1, h.condExp_g_ae_eq n] with ω hsub hg
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub hg ⊢
  rw [hsub, hg, congrFun h2 ω, sub_self]

end OracleDef

section ConditionalMoments

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional inner-product identity for any strongly `ℱ n`-measurable `U ∈ L^2(μ; E)`:
`μ[fun ω ↦ ⟪U ω, g n ω⟫_ℝ | ℱ n] =ᵐ[μ] fun ω ↦ ⟪U ω, gradf (x n ω)⟫_ℝ`. -/
theorem IsStochasticGradOracle.condExp_inner_left_ae_eq
    {gradf : E → E} {x g : ℕ → Ω → E} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) {U : Ω → E} {n : ℕ}
    (hU_meas : StronglyMeasurable[ℱ n] U) (hU_L2 : MemLp U 2 μ) :
    μ[fun ω ↦ ⟪U ω, g n ω⟫_ℝ | ℱ n] =ᵐ[μ] fun ω ↦ ⟪U ω, gradf (x n ω)⟫_ℝ := by
  have hint : Integrable (fun ω ↦ ⟪U ω, g n ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2 (h.memLp_g n))
  have hpull : μ[fun ω ↦ ⟪U ω, g n ω⟫_ℝ | ℱ n] =ᵐ[μ] fun ω ↦ ⟪U ω, μ[g n | ℱ n] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hU_meas hint
      ((h.memLp_g n).integrable one_le_two)
  filter_upwards [hpull, h.condExp_g_ae_eq n] with ω hp hg
  rw [hp, hg]

/-- Symmetric conditional inner-product identity:
`μ[fun ω ↦ ⟪g n ω, U ω⟫_ℝ | ℱ n] =ᵐ[μ] fun ω ↦ ⟪gradf (x n ω), U ω⟫_ℝ`. -/
theorem IsStochasticGradOracle.condExp_inner_right_ae_eq
    {gradf : E → E} {x g : ℕ → Ω → E} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) {U : Ω → E} {n : ℕ}
    (hU_meas : StronglyMeasurable[ℱ n] U) (hU_L2 : MemLp U 2 μ) :
    μ[fun ω ↦ ⟪g n ω, U ω⟫_ℝ | ℱ n] =ᵐ[μ] fun ω ↦ ⟪gradf (x n ω), U ω⟫_ℝ := by
  rw [show (fun ω ↦ ⟪g n ω, U ω⟫_ℝ) = fun ω ↦ ⟪U ω, g n ω⟫_ℝ from
    funext fun ω ↦ real_inner_comm (U ω) (g n ω)]
  filter_upwards [h.condExp_inner_left_ae_eq hU_meas hU_L2] with ω hω
  rw [hω, real_inner_comm]

/-- Conditional second-moment bound for the stochastic gradient:
`μ[fun ω ↦ ‖g n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + ρ) * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2`. -/
theorem IsStochasticGradOracle.condExp_norm_sq_ae_le
    {gradf : E → E} {x g : ℕ → Ω → E} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    μ[fun ω ↦ ‖g n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ (1 + ρ) * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2 := by
  let d : ℕ → Ω → E := fun k ω ↦ g k ω - gradf (x k ω)
  have hd : IsMartingaleDifference d ℱ μ := h.isMartingaleDifference_noise
  have hd_L2 : MemLp (d n) 2 μ := (h.memLp_g n).sub (h.memLp_grad n)
  have hgrad_L2 : MemLp (fun ω ↦ gradf (x n ω)) 2 μ := h.memLp_grad n
  have hgrad_meas : StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x n ω)) :=
    h.stronglyMeasurable_grad n
  have hd_sq : Integrable (fun ω ↦ ‖d n ω‖ ^ 2) μ := hd_L2.integrable_norm_pow (by norm_num)
  have hgrad_sq : Integrable (fun ω ↦ ‖gradf (x n ω)‖ ^ 2) μ :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have h2inner : Integrable (fun ω ↦ 2 * ⟪gradf (x n ω), d n ω⟫_ℝ) μ :=
    (hd.integrable_inner_left hgrad_L2 hd_L2).const_mul 2
  have hdecomp : (fun ω ↦ ‖g n ω‖ ^ 2) =
      ((fun ω ↦ ‖gradf (x n ω)‖ ^ 2) + fun ω ↦ 2 * ⟪gradf (x n ω), d n ω⟫_ℝ) +
        fun ω ↦ ‖d n ω‖ ^ 2 := by
    ext ω
    have hg : g n ω = gradf (x n ω) + d n ω := by simp [d]
    rw [hg, norm_add_sq_real]
    simp only [Pi.add_apply]
  have hcond_add := (condExp_add (hgrad_sq.add h2inner) hd_sq (ℱ n)).trans
    ((condExp_add hgrad_sq h2inner (ℱ n)).add EventuallyEq.rfl)
  have hcond_grad : μ[fun ω ↦ ‖gradf (x n ω)‖ ^ 2 | ℱ n] =
      fun ω ↦ ‖gradf (x n ω)‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hgrad_meas.norm.pow 2) hgrad_sq
  have hcond_cross : μ[fun ω ↦ 2 * ⟪gradf (x n ω), d n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    rw [show (fun ω ↦ 2 * ⟪gradf (x n ω), d n ω⟫_ℝ) =
      (2 : ℝ) • fun ω ↦ ⟪gradf (x n ω), d n ω⟫_ℝ by ext ω; simp [smul_eq_mul]]
    filter_upwards [condExp_smul (2 : ℝ) (fun ω ↦ ⟪gradf (x n ω), d n ω⟫_ℝ) (ℱ n),
      hd.condExp_inner_left_ae_eq_zero hgrad_meas hgrad_L2 hd_L2] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, smul_zero]
  rw [hdecomp]
  filter_upwards [hcond_add, hcond_cross, h.condExp_sq_error_ae_le n] with ω ha hc he
  rw [hcond_grad] at ha
  simp only [Pi.add_apply, Pi.zero_apply] at ha hc he ⊢
  linarith

/-- Unconditional expectation inner-product identity for strongly `ℱ n`-measurable
`U ∈ L^2(μ; E)`. -/
theorem IsStochasticGradOracle.integral_inner_left_eq
    {gradf : E → E} {x g : ℕ → Ω → E} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) {U : Ω → E} {n : ℕ}
    (hU_meas : StronglyMeasurable[ℱ n] U) (hU_L2 : MemLp U 2 μ) :
    ∫ ω, ⟪U ω, g n ω⟫_ℝ ∂μ = ∫ ω, ⟪U ω, gradf (x n ω)⟫_ℝ ∂μ := by
  rw [← integral_condExp (ℱ.le n), integral_congr_ae (h.condExp_inner_left_ae_eq hU_meas hU_L2)]

/-- Unconditional second-moment bound for the stochastic gradient on a probability space:
`∫ ω, ‖g n ω‖ ^ 2 ∂μ ≤ (1 + ρ) * ∫ ω, ‖gradf (x n ω)‖ ^ 2 ∂μ + σ ^ 2`. -/
theorem IsStochasticGradOracle.integral_norm_sq_le
    {gradf : E → E} {x g : ℕ → Ω → E} {ρ σ : ℝ}
    (h : IsStochasticGradOracle gradf x g ℱ μ ρ σ) (n : ℕ) :
    ∫ ω, ‖g n ω‖ ^ 2 ∂μ ≤ (1 + ρ) * (∫ ω, ‖gradf (x n ω)‖ ^ 2 ∂μ) + σ ^ 2 := by
  have hint_lhs : Integrable (μ[fun ω ↦ ‖g n ω‖ ^ 2 | ℱ n]) μ := integrable_condExp
  have hgrad_sq : Integrable (fun ω ↦ ‖gradf (x n ω)‖ ^ 2) μ :=
    (h.memLp_grad n).integrable_norm_pow (by norm_num)
  have hint_rhs : Integrable (fun ω ↦ (1 + ρ) * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2) μ :=
    (hgrad_sq.const_mul (1 + ρ)).add (integrable_const _)
  rw [← integral_condExp (ℱ.le n)]
  calc ∫ ω, μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω ∂μ
      ≤ ∫ ω, ((1 + ρ) * ‖gradf (x n ω)‖ ^ 2 + σ ^ 2) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs (h.condExp_norm_sq_ae_le n)
    _ = (1 + ρ) * (∫ ω, ‖gradf (x n ω)‖ ^ 2 ∂μ) + σ ^ 2 := by
        rw [integral_add (hgrad_sq.const_mul (1 + ρ)) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]

end ConditionalMoments

section Recursions

variable {Ω E : Type*}

/-- Stochastic gradient descent (SGD) iterate process `x_{n+1} = x_n - η_n • g_n` starting from
`x 0 = x₀`. -/
def sgdIter [Sub E] [SMul ℝ E] (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) : ℕ → Ω → E
  | 0 => x₀
  | n + 1 => fun ω ↦ sgdIter x₀ g η n ω - η n • g n ω

/-- Defining recurrence for `ProbabilityTheory.sgdIter`. -/
theorem sgdIter_def [Sub E] [SMul ℝ E] (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (n : ℕ) :
    sgdIter x₀ g η n = match n with
      | 0 => x₀
      | k + 1 => fun ω ↦ sgdIter x₀ g η k ω - η k • g k ω := by
  cases n <;> rfl

/-- Initial value of `ProbabilityTheory.sgdIter`. -/
@[simp, grind =]
theorem sgdIter_zero [Sub E] [SMul ℝ E] (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (ω : Ω) :
    sgdIter x₀ g η 0 ω = x₀ ω := rfl

/-- One-step update of `ProbabilityTheory.sgdIter`. -/
@[simp, grind =]
theorem sgdIter_succ [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    sgdIter x₀ g η (n + 1) ω = sgdIter x₀ g η n ω - η n • g n ω := rfl

/-- Heavy-ball / Polyak momentum buffer `v_{n+1} = β • v_n + (1 - β) • g_n` initialized at
`v 0 = 0`. -/
def sgdMomentumVel [Zero E] [Add E] [SMul ℝ E] (g : ℕ → Ω → E) (β : ℝ) : ℕ → Ω → E
  | 0 => fun _ ↦ 0
  | n + 1 => fun ω ↦ β • sgdMomentumVel g β n ω + (1 - β) • g n ω

/-- Defining recurrence for `ProbabilityTheory.sgdMomentumVel`. -/
theorem sgdMomentumVel_def [Zero E] [Add E] [SMul ℝ E] (g : ℕ → Ω → E) (β : ℝ) (n : ℕ) :
    sgdMomentumVel g β n = match n with
      | 0 => fun _ ↦ 0
      | k + 1 => fun ω ↦ β • sgdMomentumVel g β k ω + (1 - β) • g k ω := by
  cases n <;> rfl

/-- Initial velocity of `ProbabilityTheory.sgdMomentumVel`. -/
@[simp, grind =]
theorem sgdMomentumVel_zero [Zero E] [Add E] [SMul ℝ E] (g : ℕ → Ω → E) (β : ℝ) (ω : Ω) :
    sgdMomentumVel g β 0 ω = 0 := rfl

/-- One-step update of `ProbabilityTheory.sgdMomentumVel`. -/
@[simp, grind =]
theorem sgdMomentumVel_succ [Zero E] [Add E] [SMul ℝ E]
    (g : ℕ → Ω → E) (β : ℝ) (n : ℕ) (ω : Ω) :
    sgdMomentumVel g β (n + 1) ω = β • sgdMomentumVel g β n ω + (1 - β) • g n ω := rfl

/-- Momentum SGD iterate process `x_{n+1} = x_n - η_n • v_{n+1}` starting from `x 0 = x₀`. -/
def sgdMomentumIter [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) : ℕ → Ω → E
  | 0 => x₀
  | n + 1 => fun ω ↦ sgdMomentumIter x₀ g η β n ω - η n • sgdMomentumVel g β (n + 1) ω

/-- Defining recurrence for `ProbabilityTheory.sgdMomentumIter`. -/
theorem sgdMomentumIter_def [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    sgdMomentumIter x₀ g η β n = match n with
      | 0 => x₀
      | k + 1 => fun ω ↦ sgdMomentumIter x₀ g η β k ω - η k • sgdMomentumVel g β (k + 1) ω := by
  cases n <;> rfl

/-- Initial iterate of `ProbabilityTheory.sgdMomentumIter`. -/
@[simp, grind =]
theorem sgdMomentumIter_zero [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (ω : Ω) :
    sgdMomentumIter x₀ g η β 0 ω = x₀ ω := rfl

/-- One-step update of `ProbabilityTheory.sgdMomentumIter`. -/
@[simp, grind =]
theorem sgdMomentumIter_succ [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    sgdMomentumIter x₀ g η β (n + 1) ω =
      sgdMomentumIter x₀ g η β n ω - η n • sgdMomentumVel g β (n + 1) ω := rfl

section AdaptedLp

variable {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `sgdIter` is strongly adapted to `ℱ` when `x₀` is `ℱ 0`-measurable and each `g k` is
`ℱ (k + 1)`-measurable. -/
theorem sgdIter_stronglyAdapted {ℱ : Filtration ℕ mΩ} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) :
    StronglyAdapted ℱ (sgdIter x₀ g η) := by
  intro n
  induction n with
  | zero => exact hx₀
  | succ k ih =>
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub ((hg k).const_smul (η k))

/-- `sgdIter` preserves `L^p(μ; E)` membership. -/
theorem sgdIter_memLp {μ : Measure Ω} {p : ℝ≥0∞} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hx₀ : MemLp x₀ p μ) (hg : ∀ k, MemLp (g k) p μ) (n : ℕ) :
    MemLp (sgdIter x₀ g η n) p μ := by
  induction n with
  | zero => exact hx₀
  | succ k ih => exact ih.sub ((hg k).const_smul (η k))

/-- `sgdMomentumVel` is strongly adapted to `ℱ` when each `g k` is `ℱ (k + 1)`-measurable. -/
theorem sgdMomentumVel_stronglyAdapted {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → E} {β : ℝ}
    (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) :
    StronglyAdapted ℱ (sgdMomentumVel g β) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_zero
  | succ k ih =>
    exact ((ih.mono (ℱ.mono (Nat.le_succ k))).const_smul β).add ((hg k).const_smul (1 - β))

/-- `sgdMomentumVel` preserves `L^p(μ; E)` membership on finite measure spaces. -/
theorem sgdMomentumVel_memLp {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞} {g : ℕ → Ω → E}
    {β : ℝ} (hg : ∀ k, MemLp (g k) p μ) (n : ℕ) :
    MemLp (sgdMomentumVel g β n) p μ := by
  induction n with
  | zero => exact memLp_const (0 : E)
  | succ k ih => exact (ih.const_smul β).add ((hg k).const_smul (1 - β))

/-- `sgdMomentumIter` is strongly adapted to `ℱ` when `x₀` is `ℱ 0`-measurable and each `g k` is
`ℱ (k + 1)`-measurable. -/
theorem sgdMomentumIter_stronglyAdapted {ℱ : Filtration ℕ mΩ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {β : ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) :
    StronglyAdapted ℱ (sgdMomentumIter x₀ g η β) := by
  intro n
  induction n with
  | zero => exact hx₀
  | succ k ih =>
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub
      ((sgdMomentumVel_stronglyAdapted hg (k + 1)).const_smul (η k))

/-- `sgdMomentumIter` preserves `L^p(μ; E)` membership on finite measure spaces. -/
theorem sgdMomentumIter_memLp {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞} {x₀ : Ω → E}
    {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ} (hx₀ : MemLp x₀ p μ) (hg : ∀ k, MemLp (g k) p μ)
    (n : ℕ) :
    MemLp (sgdMomentumIter x₀ g η β n) p μ := by
  induction n with
  | zero => exact hx₀
  | succ k ih => exact ih.sub ((sgdMomentumVel_memLp hg (k + 1)).const_smul (η k))

end AdaptedLp

end Recursions

section Witnesses

/-- Non-vacuity witness on the fair-coin probability space over `Bool`: Rademacher additive noise
`d` around `gradf = id` yields a nontrivial `IsStochasticGradOracle` with `(ρ, σ) = (0, 1)`. -/
theorem exists_nontrivial_isStochasticGradOracle_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (x g : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsStochasticGradOracle id x g ℱ μ 0 1 ∧
      g 0 true ≠ id (x 0 true) := by
  obtain ⟨μ, ℱ, d, hμ, hd, hd0, hd1, hd_succ, _⟩ :=
    exists_nontrivial_isMartingaleDifference_bool
  let x : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let g : ℕ → Bool → ℝ := fun n b ↦ id (x n b) + d n b
  refine ⟨μ, ℱ, x, g, hμ, ?_, ?_⟩
  · have hx_meas : ∀ n, StronglyMeasurable[ℱ n] (fun b ↦ id (x n b)) := fun _ ↦ by
      simp only [id_eq]; exact stronglyMeasurable_const
    have hx_L2 : ∀ n, MemLp (fun b ↦ id (x n b)) 2 μ := fun _ ↦ by
      simp [x]
    have hd_le1 : ∀ n b, ‖d n b‖ ≤ 1 := fun n b ↦ by
      cases n with
      | zero => cases b <;> simp [hd0, hd1]
      | succ m => rw [hd_succ m b]; simp
    have hd_L2 : ∀ n, MemLp (d n) 2 μ := fun n ↦
      (memLp_const (1 : ℝ)).mono' (hd.integrable n).aestronglyMeasurable
        (ae_of_all _ fun b ↦ hd_le1 n b)
    refine ⟨le_rfl, zero_le_one,
      fun n ↦ ((hx_meas n).mono (ℱ.mono (Nat.le_succ n))).add (hd.stronglyMeasurable_succ n),
      fun n ↦ (hx_L2 n).add (hd_L2 n), hx_meas, hx_L2, fun n ↦ ?_, fun n ↦ ?_⟩
    · have hfn : g n = (fun b ↦ id (x n b)) + d n := rfl
      rw [hfn]
      have hadd := condExp_add ((hx_L2 n).integrable one_le_two) (hd.integrable n) (ℱ n)
      have hx_ce := condExp_of_stronglyMeasurable (ℱ.le n) (hx_meas n)
        ((hx_L2 n).integrable one_le_two)
      filter_upwards [hadd, hd.condExp_ae_eq_zero n] with b ha h0
      simp only [Pi.add_apply, Pi.zero_apply] at ha h0 ⊢
      rw [ha, hx_ce, h0, add_zero]
    · have hdiff : (fun b ↦ ‖g n b - id (x n b)‖ ^ 2) = fun b ↦ ‖d n b‖ ^ 2 := by
        ext b; simp [g]
      rw [hdiff]
      have hsq_le : (fun b ↦ ‖d n b‖ ^ 2) ≤ᵐ[μ] (fun _ : Bool ↦ (1 : ℝ)) :=
        Eventually.of_forall fun b ↦ by
          have := hd_le1 n b
          nlinarith [norm_nonneg (d n b)]
      have hmono := condExp_mono ((hd_L2 n).integrable_norm_pow (by norm_num))
        (integrable_const (1 : ℝ)) hsq_le (μ := μ) (m := ℱ n)
      rw [condExp_const (ℱ.le n) (1 : ℝ)] at hmono
      filter_upwards [hmono] with b hb
      simpa [x] using hb
  · simp [g, x, hd1]

/-- Sharpness witness: a biased oracle `g n b = 1` around `x n b = 0` on `Bool` fails
`IsStochasticGradOracle` for all `(ρ, σ)`. -/
theorem not_isStochasticGradOracle_biased_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (x g : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      ∀ ρ σ : ℝ, ¬ IsStochasticGradOracle id x g ℱ μ ρ σ := by
  obtain ⟨μ, ℱ, hμ, _, _⟩ := exists_isMartingaleDifference_and_not_isMartingaleDifference
  let x : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let g : ℕ → Bool → ℝ := fun _ _ ↦ 1
  refine ⟨μ, ℱ, x, g, hμ, fun ρ σ h ↦ ?_⟩
  have hce := h.condExp_g_ae_eq 0
  have h1 : μ[g 0 | ℱ 0] = fun _ : Bool ↦ (1 : ℝ) := condExp_const (ℱ.le 0) (1 : ℝ)
  have h0 : (fun b ↦ id (x 0 b)) = fun _ : Bool ↦ (0 : ℝ) := by ext b; simp [x]
  rw [h1, h0] at hce
  obtain ⟨b, hb⟩ := hce.exists
  exact one_ne_zero hb

end Witnesses

end ProbabilityTheory
