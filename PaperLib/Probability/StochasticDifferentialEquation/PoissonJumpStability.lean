module

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpLyapunov
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpContinuity
import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpDynkin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral

/-!
# Lyapunov Exponential Stability for Poisson Jump-Driven SDEs

This module develops global practical uniform exponential stability in mean square (GPUESMS) for
multi-channel and single-channel Poisson jump-driven stochastic differential equations on real
Banach spaces:

1. **Stability predicates and first-moment Jensen bound** (`ProbabilityTheory.IsGPUESMSWith`,
   `ProbabilityTheory.IsGPUESMS`, `ProbabilityTheory.IsGPUESMSWith.mono`,
   `ProbabilityTheory.IsGPUESMSWith.integral_norm_sub_le`):
   quantifies $\mathbb{E}[\|X(t_0, x_0, t) - x^*\|^2] \le \alpha \|x_0 - x^*\|^2
   e^{-\beta(t - t_0)} + \gamma$ uniformly over $0 \le t_0 \le t$ and initial states $x_0 \in E$,
   and deduces the $L^1(P)$ bound $\mathbb{E}[\|X(t_0, x_0, t) - x^*\|] \le \sqrt{\alpha}
   \|x_0 - x^*\| e^{-(\beta/2)(t - t_0)} + \sqrt{\gamma}$.
2. **Lyapunov stability theorems** (`ProbabilityTheory.isGPUESMS_multi_of_lyapunov`,
   `ProbabilityTheory.isGPUESMS_multi_of_lyapunov_unit`,
   `ProbabilityTheory.isGPUESMS_multi_of_lyapunov_zero`,
   `ProbabilityTheory.isGPUESMS_of_lyapunov`, `ProbabilityTheory.isGPUESMS_of_lyapunov_unit`,
   `ProbabilityTheory.isGPUESMS_of_lyapunov_zero`):
   combining Dynkin expectation differentiability with quadratic sandwich bounds
   $c_1 \|x - x^*\|^2 \le V(x) \le c_2 \|x - x^*\|^2$ and the generator drift-jump condition
   $(\mathcal{L}V)(s, x) \le -c_3 \|x - x^*\|^2 + \gamma'$ yields GPUESMS with explicit constants
   $\alpha = c_2 / c_1$, $\beta = c_3 / c_2$, and $\gamma = (c_2 \gamma') / (c_1 c_3)$.
3. **Concrete exponential-decay witnesses**
   (`ProbabilityTheory.gpuesMS_poisson_jump_decay_witness`,
   `ProbabilityTheory.gpuesMS_anisotropic_lyapunov_witness`):
   verifies mean-square exponential decay on `ProbabilityTheory.piUnitExpSeqLaw Unit` for a
   scalar linear jump SDE and an anisotropic two-dimensional linear jump SDE.

All results hold under the standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsGPUESMSWith`, `ProbabilityTheory.isGPUESMSWith_def`,
  `ProbabilityTheory.isGPUESMSWith_iff`, `ProbabilityTheory.IsGPUESMSWith.mono`,
  `ProbabilityTheory.IsGPUESMS`, `ProbabilityTheory.isGPUESMS_iff`,
  `ProbabilityTheory.IsGPUESMSWith.isGPUESMS`,
  `ProbabilityTheory.IsGPUESMSWith.integral_norm_sub_le`.
* `ProbabilityTheory.isGPUESMS_multi_of_lyapunov`,
  `ProbabilityTheory.isGPUESMS_multi_of_lyapunov_unit`,
  `ProbabilityTheory.isGPUESMS_multi_of_lyapunov_zero`.
* `ProbabilityTheory.isGPUESMS_of_lyapunov`,
  `ProbabilityTheory.isGPUESMS_of_lyapunov_unit`,
  `ProbabilityTheory.isGPUESMS_of_lyapunov_zero`.
* `ProbabilityTheory.gpuesMS_poisson_jump_decay_witness`,
  `ProbabilityTheory.gpuesMS_anisotropic_lyapunov_witness`.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function Metric
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Mean-square exponential stability definitions and basic properties -/

section Definitions

/-- Global practical uniform exponential stability in mean square (GPUESMS) with explicit
constants `α > 0`, decay rate `β > 0`, and ultimate residual bound `γ ≥ 0` around `xStar`:
for all `0 ≤ t₀ ≤ t` and `x₀ ∈ E`,
$\mathbb{E}[\|X(t_0, x_0, t) - x^*\|^2] \le \alpha \|x_0 - x^*\|^2 e^{-\beta(t - t_0)}
+ \gamma$. -/
def IsGPUESMSWith {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) (α β γ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 ≤ γ ∧
    ∀ (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0), t₀ ≤ t →
      (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤
        α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ

/-- Definitional expansion of `ProbabilityTheory.IsGPUESMSWith`. -/
theorem isGPUESMSWith_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) (α β γ : ℝ) :
    IsGPUESMSWith P X xStar α β γ =
      (0 < α ∧ 0 < β ∧ 0 ≤ γ ∧
        ∀ (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0), t₀ ≤ t →
          (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤
            α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ) := by
  unfold IsGPUESMSWith
  rfl

/-- Unfolding characterization of `ProbabilityTheory.IsGPUESMSWith`. -/
@[simp, grind =]
theorem isGPUESMSWith_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) (α β γ : ℝ) :
    IsGPUESMSWith P X xStar α β γ ↔
      0 < α ∧ 0 < β ∧ 0 ≤ γ ∧
        ∀ (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0), t₀ ≤ t →
          (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤
            α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ := by
  unfold IsGPUESMSWith
  exact Iff.rfl

/-- Monotonicity of `ProbabilityTheory.IsGPUESMSWith` in the overshoot constant `α`, decay rate
`β`, and ultimate bound `γ`. -/
theorem IsGPUESMSWith.mono {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E} {α β γ α' β' γ' : ℝ}
    (h : IsGPUESMSWith P X xStar α β γ) (hα : α ≤ α') (hβ_pos : 0 < β') (hβ : β' ≤ β)
    (hγ : γ ≤ γ') :
    IsGPUESMSWith P X xStar α' β' γ' := by
  rw [isGPUESMSWith_iff] at h ⊢
  obtain ⟨hα0, _, hγ0, hbd⟩ := h
  refine ⟨lt_of_lt_of_le hα0 hα, hβ_pos, le_trans hγ0 hγ, fun t₀ x₀ t ht₀t ↦ ?_⟩
  have hdt : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀t)
  have hexp : Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) ≤ Real.exp (-β' * ((t : ℝ) - (t₀ : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) hdt)
  have hmul : α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) ≤
      α' * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β' * ((t : ℝ) - (t₀ : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hα (sq_nonneg _)) hexp (Real.exp_pos _).le
      (mul_nonneg (lt_of_lt_of_le hα0 hα).le (sq_nonneg _))
  exact (hbd t₀ x₀ t ht₀t).trans (add_le_add hmul hγ)

/-- Existence of constants `(α, β, γ)` witnessing global practical uniform exponential
stability in mean square (`ProbabilityTheory.IsGPUESMSWith`) for `X` around `xStar`. -/
def IsGPUESMS {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) : Prop :=
  ∃ α β γ, IsGPUESMSWith P X xStar α β γ

/-- Unfolding characterization of `ProbabilityTheory.IsGPUESMS`. -/
@[simp, grind =]
theorem isGPUESMS_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) :
    IsGPUESMS P X xStar ↔ ∃ α β γ, IsGPUESMSWith P X xStar α β γ := by
  unfold IsGPUESMS
  exact Iff.rfl

/-- Converting explicit GPUESMS constants into `ProbabilityTheory.IsGPUESMS`. -/
theorem IsGPUESMSWith.isGPUESMS {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E} {α β γ : ℝ}
    (h : IsGPUESMSWith P X xStar α β γ) :
    IsGPUESMS P X xStar :=
  ⟨α, β, γ, h⟩

/-- First-moment exponential bound deduced from mean-square stability via Jensen's inequality. -/
theorem IsGPUESMSWith.integral_norm_sub_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E} {α β γ : ℝ}
    (h : IsGPUESMSWith P X xStar α β γ) {t₀ : ℝ≥0} {x₀ : E} {t : ℝ≥0}
    (hasm : AEStronglyMeasurable (fun ω ↦ X t₀ x₀ t ω) P)
    (hint : Integrable (fun ω ↦ ‖X t₀ x₀ t ω - xStar‖ ^ 2) P) (ht₀t : t₀ ≤ t) :
    ∫ ω, ‖X t₀ x₀ t ω - xStar‖ ∂P ≤
      Real.sqrt α * ‖x₀ - xStar‖ * Real.exp (-(β / 2) * ((t : ℝ) - (t₀ : ℝ))) + Real.sqrt γ := by
  have hasm_sub : AEStronglyMeasurable (fun ω ↦ X t₀ x₀ t ω - xStar) P :=
    hasm.sub aestronglyMeasurable_const
  have hmem : MemLp (fun ω ↦ X t₀ x₀ t ω - xStar) 2 P :=
    (memLp_two_iff_integrable_sq_norm hasm_sub).mpr hint
  have hint_norm : Integrable (fun ω ↦ ‖X t₀ x₀ t ω - xStar‖) P :=
    (hmem.integrable one_le_two).norm
  have hjensen :
      (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ∂P) ^ 2 ≤ ∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P :=
    (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all P fun ω ↦ norm_nonneg _) hint_norm hint
  have h_unfold := (isGPUESMSWith_iff P X xStar α β γ).mp h
  have hα_nn : 0 ≤ α := h_unfold.1.le
  have hγ_nn : 0 ≤ γ := h_unfold.2.2.1
  have hbd := h_unfold.2.2.2 t₀ x₀ t ht₀t
  have hsq_le : (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ∂P) ^ 2 ≤
      α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ :=
    hjensen.trans hbd
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  have hint_nn : 0 ≤ ∫ ω, ‖X t₀ x₀ t ω - xStar‖ ∂P :=
    integral_nonneg fun ω ↦ norm_nonneg _
  rw [Real.sqrt_sq hint_nn] at hsqrt
  let A : ℝ := α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ)))
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hadd : Real.sqrt (A + γ) ≤ Real.sqrt A + Real.sqrt γ := by
    have hsq_sum : A + γ ≤ (Real.sqrt A + Real.sqrt γ) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hγ_nn]
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg γ)]
    exact (Real.sqrt_le_sqrt hsq_sum).trans_eq (Real.sqrt_sq (by positivity))
  have hprod : Real.sqrt A =
      Real.sqrt α * ‖x₀ - xStar‖ * Real.exp (-(β / 2) * ((t : ℝ) - (t₀ : ℝ))) := by
    have hexp_sqrt :
        Real.sqrt (Real.exp (-β * ((t : ℝ) - (t₀ : ℝ)))) =
          Real.exp (-(β / 2) * ((t : ℝ) - (t₀ : ℝ))) := by
      have hhalf : -β * ((t : ℝ) - (t₀ : ℝ)) =
          -(β / 2) * ((t : ℝ) - (t₀ : ℝ)) + -(β / 2) * ((t : ℝ) - (t₀ : ℝ)) := by ring
      rw [hhalf, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
    dsimp [A]
    rw [Real.sqrt_mul (mul_nonneg hα_nn (sq_nonneg _)), Real.sqrt_mul hα_nn,
      Real.sqrt_sq (norm_nonneg _), hexp_sqrt]
  exact hsqrt.trans (hadd.trans_eq (by rw [hprod]))

end Definitions

/-! ### Lyapunov stability theorems for multi-channel and single-channel jump SDEs -/

section LyapunovStability

/-- Multi-channel non-autonomous Lyapunov theorem establishing global practical uniform
exponential stability in mean square for `ProbabilityTheory.multiPoissonJumpSDEFlow`. -/
theorem isGPUESMS_multi_of_lyapunov {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₁ c₂ c₃ γ' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hγ' : 0 ≤ γ')
    (hV_lower : ∀ x, c₁ * ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hGen : ∀ (s : ℝ) (x : E), 0 ≤ s →
      multiPoissonJumpGenerator f g r V s x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ') :
    IsGPUESMSWith P (multiPoissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂)
      ((c₂ * γ') / (c₁ * c₃)) := by
  let KV : ℝ≥0 := Real.toNNReal (c₂ * (2 + 2 * ‖xStar‖ ^ 2))
  have hKV_coe : (KV : ℝ) = c₂ * (2 + 2 * ‖xStar‖ ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have hV_quad : ∀ x : E, |V x| ≤ KV * (1 + ‖x‖ ^ 2) := by
    intro x
    have hV_nn : 0 ≤ V x := le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hV_lower x)
    have hnorm_sq : ‖x - xStar‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖xStar‖ ^ 2) := by
      have h1 : ‖x - xStar‖ ≤ ‖x‖ + ‖xStar‖ := norm_sub_le x xStar
      have h2 : ‖x - xStar‖ ^ 2 ≤ (‖x‖ + ‖xStar‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      nlinarith [sq_nonneg (‖x‖ - ‖xStar‖)]
    have hpoly : 2 * (‖x‖ ^ 2 + ‖xStar‖ ^ 2) ≤ (2 + 2 * ‖xStar‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖xStar‖]
    rw [abs_of_nonneg hV_nn, hKV_coe]
    calc V x ≤ c₂ * ‖x - xStar‖ ^ 2 := hV_upper x
      _ ≤ c₂ * (2 * (‖x‖ ^ 2 + ‖xStar‖ ^ 2)) := mul_le_mul_of_nonneg_left hnorm_sq hc₂.le
      _ ≤ c₂ * ((2 + 2 * ‖xStar‖ ^ 2) * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left hpoly hc₂.le
      _ = c₂ * (2 + 2 * ‖xStar‖ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
  let β : ℝ := c₃ / c₂
  have hβ : 0 < β := div_pos hc₃ hc₂
  rw [isGPUESMSWith_iff]
  refine ⟨div_pos hc₂ hc₁, hβ, div_nonneg (mul_nonneg hc₂.le hγ') (mul_nonneg hc₁.le hc₃.le),
    fun t₀ x₀ t ht₀t ↦ ?_⟩
  let φ : ℝ → ℝ := fun u ↦
    ∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P
  let G : ℝ → ℝ := fun u ↦
    ∫ ω, multiPoissonJumpGenerator f g r V u
      (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (β * (u - (t₀ : ℝ))) * (φ u - γ' / β)
  let ψ' : ℝ → ℝ := fun u ↦
    β * Real.exp (β * (u - (t₀ : ℝ))) * (φ u - γ' / β) + Real.exp (β * (u - (t₀ : ℝ))) * G u
  have hφ_cont : ContinuousOn φ (Set.Icc (t₀ : ℝ) (t : ℝ)) := by
    intro u hu
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u :=
      Real.coe_toNNReal u (le_trans t₀.val_nonneg hu.1)
    rcases eq_or_lt_of_le hu.1 with hu_eq | ht₀u
    · rw [← hu_eq]
      exact (hasDerivWithinAt_expectation_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero
        hN t₀ x₀ V hV hV_quad hV_grad le_rfl).continuousWithinAt.mono Set.Icc_subset_Ici_self
    · have hc := continuousAt_expectation_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero
        hN t₀ x₀ V hV hV_quad (NNReal.coe_lt_coe.mp (hu_coe.symm ▸ ht₀u))
      rw [hu_coe] at hc
      exact hc.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.Icc (t₀ : ℝ) (t : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn).mul
      (hφ_cont.sub continuousOn_const)
  have hψ_deriv : ∀ u ∈ interior (Set.Icc (t₀ : ℝ) (t : ℝ)),
      HasDerivWithinAt ψ (ψ' u) (interior (Set.Icc (t₀ : ℝ) (t : ℝ))) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu_nn : 0 ≤ u := le_trans t₀.val_nonneg hu.1.le
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu_nn
    have ht₀u : t₀ < Real.toNNReal u := NNReal.coe_lt_coe.mp (hu_coe.symm ▸ hu.1)
    have hφd := hasDerivAt_expectation_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
      t₀ x₀ V hV hV_quad hV_grad ht₀u
    rw [hu_coe] at hφd
    have hexpd : HasDerivAt (fun s : ℝ ↦ Real.exp (β * (s - (t₀ : ℝ))))
        (β * Real.exp (β * (u - (t₀ : ℝ)))) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ β * (s - (t₀ : ℝ))) β u := by
        simpa using ((hasDerivAt_id u).sub_const (t₀ : ℝ)).const_mul β
      simpa [mul_comm] using h1.exp
    exact (hexpd.mul (hφd.sub_const (γ' / β))).hasDerivWithinAt
  have hψ_nonpos : ∀ u ∈ interior (Set.Icc (t₀ : ℝ) (t : ℝ)), ψ' u ≤ 0 := by
    intro u hu
    rw [interior_Icc] at hu
    have hu_nn : 0 ≤ u := le_trans t₀.val_nonneg hu.1.le
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu_nn
    let unn : ℝ≥0 := Real.toNNReal u
    have hint_gen : Integrable (fun ω ↦ multiPoissonJumpGenerator f g r V u
        (multiPoissonJumpSDEFlow f g N t₀ x₀ unn ω)) P := by
      have hg0 := integrable_generator_at_time hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
        t₀ x₀ V hV hV_quad hV_grad unn
      rwa [hu_coe] at hg0
    have hint_lyap : Integrable (fun ω ↦
        V (multiPoissonJumpSDEFlow f g N t₀ x₀ unn ω)) P :=
      integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
        t₀ x₀ V hV hV_quad unn
    have hint_rhs : Integrable (fun ω ↦
        -β * V (multiPoissonJumpSDEFlow f g N t₀ x₀ unn ω) + γ') P :=
      (hint_lyap.const_mul (-β)).add (integrable_const γ')
    have hpt : ∀ ω, multiPoissonJumpGenerator f g r V u
        (multiPoissonJumpSDEFlow f g N t₀ x₀ unn ω) ≤
        -β * V (multiPoissonJumpSDEFlow f g N t₀ x₀ unn ω) + γ' := by
      intro ω
      let x := multiPoissonJumpSDEFlow f g N t₀ x₀ unn ω
      have h1 : multiPoissonJumpGenerator f g r V u x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ' :=
        hGen u x hu_nn
      have h2 : β * V x ≤ c₃ * ‖x - xStar‖ ^ 2 := by
        calc β * V x ≤ β * (c₂ * ‖x - xStar‖ ^ 2) := mul_le_mul_of_nonneg_left (hV_upper x) hβ.le
          _ = c₃ * ‖x - xStar‖ ^ 2 := by dsimp [β]; field_simp [hc₂.ne']
      linarith
    have hGu : G u ≤ -β * φ u + γ' := by
      have hmono := integral_mono hint_gen hint_rhs hpt
      have hrhs : (∫ ω, (-β * V (multiPoissonJumpSDEFlow f g N t₀ x₀ unn ω) + γ') ∂P) =
          -β * φ u + γ' := by
        rw [integral_add (hint_lyap.const_mul (-β)) (integrable_const γ'),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact hmono.trans_eq hrhs
    have hfact : ψ' u = Real.exp (β * (u - (t₀ : ℝ))) * (β * φ u - γ' + G u) := by
      dsimp [ψ']
      field_simp [hβ.ne']
    rw [hfact]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti : AntitoneOn ψ (Set.Icc (t₀ : ℝ) (t : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hψ_cont hψ_deriv hψ_nonpos
  have hcoe_le : (t₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht₀t
  have hψ_le : ψ (t : ℝ) ≤ ψ (t₀ : ℝ) :=
    hanti ⟨le_rfl, hcoe_le⟩ ⟨hcoe_le, le_rfl⟩ hcoe_le
  have hφ_t₀ : φ (t₀ : ℝ) = V x₀ := by
    dsimp [φ]
    simp_rw [Real.toNNReal_coe, multiPoissonJumpSDEFlow_self]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hψ_t₀ : ψ (t₀ : ℝ) = V x₀ - γ' / β := by
    dsimp [ψ]
    rw [sub_self, mul_zero, Real.exp_zero, one_mul, hφ_t₀]
  have hφ_t : φ (t : ℝ) ≤
      c₂ * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ' / β := by
    have h1 := mul_le_mul_of_nonneg_left (hψ_le.trans_eq hψ_t₀)
      (Real.exp_pos (-β * ((t : ℝ) - (t₀ : ℝ)))).le
    have hcancel : Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) * ψ (t : ℝ) = φ (t : ℝ) - γ' / β := by
      dsimp [ψ]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at h1
    have hneg : -(γ' / β) * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) ≤ 0 := by
      have : 0 ≤ (γ' / β) * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) :=
        mul_nonneg (div_nonneg hγ' hβ.le) (Real.exp_pos _).le
      linarith
    have hV0 : Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) * V x₀ ≤
        c₂ * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hV_upper x₀) (Real.exp_pos _).le
    linarith [show Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) * (V x₀ - γ' / β) =
      Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) * V x₀ -
        (γ' / β) * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) by ring]
  have hasm :=
    aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ t
  have hmem :=
    memLp_two_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀ t
  have hsq_int : Integrable (fun ω ↦ ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hasm.sub aestronglyMeasurable_const)).mp
      (hmem.sub (memLp_const xStar))
  have hint_V := integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
    t₀ x₀ V hV hV_quad t
  have hlow_int : c₁ * (∫ ω, ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤
      φ (t : ℝ) := by
    dsimp [φ]
    rw [Real.toNNReal_coe, ← integral_const_mul]
    exact integral_mono (hsq_int.const_mul c₁) hint_V fun ω ↦ hV_lower _
  have hdiv : (∫ ω, ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤ φ (t : ℝ) / c₁ :=
    (le_div_iff₀' hc₁).mpr hlow_int
  refine hdiv.trans ((div_le_div_of_nonneg_right hφ_t hc₁.le).trans_eq ?_)
  dsimp [β]
  field_simp [hc₁.ne', hc₂.ne', hc₃.ne']

/-- Multi-channel Lyapunov theorem with unit quadratic weights `c₁ = c₂ = 1`. -/
theorem isGPUESMS_multi_of_lyapunov_unit {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₃ γ' : ℝ} (hc₃ : 0 < c₃) (hγ' : 0 ≤ γ')
    (hV_lower : ∀ x, ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ ‖x - xStar‖ ^ 2)
    (hGen : ∀ (s : ℝ) (x : E), 0 ≤ s →
      multiPoissonJumpGenerator f g r V s x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ') :
    IsGPUESMSWith P (multiPoissonJumpSDEFlow f g N) xStar 1 c₃ (γ' / c₃) := by
  simpa using isGPUESMS_multi_of_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN xStar V
    hV hV_grad one_pos one_pos hc₃ hγ' (fun x ↦ by simpa using hV_lower x)
    (fun x ↦ by simpa using hV_upper x) hGen

/-- Multi-channel Lyapunov theorem for pure exponential stability (`γ' = 0`). -/
theorem isGPUESMS_multi_of_lyapunov_zero {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hV_lower : ∀ x, c₁ * ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hGen : ∀ (s : ℝ) (x : E), 0 ≤ s →
      multiPoissonJumpGenerator f g r V s x ≤ -c₃ * ‖x - xStar‖ ^ 2) :
    IsGPUESMSWith P (multiPoissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂) 0 := by
  simpa using isGPUESMS_multi_of_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN xStar V
    hV hV_grad hc₁ hc₂ hc₃ le_rfl hV_lower hV_upper (fun s x hs ↦ by simpa using hGen s x hs)

/-- Single-channel autonomous Lyapunov theorem establishing global practical uniform exponential
stability in mean square for `ProbabilityTheory.poissonJumpSDEFlow`. -/
theorem isGPUESMS_of_lyapunov {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₁ c₂ c₃ γ' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hγ' : 0 ≤ γ')
    (hV_lower : ∀ x, c₁ * ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hGen : ∀ x : E, poissonJumpGenerator f g r V x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ') :
    IsGPUESMSWith P (poissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂)
      ((c₂ * γ') / (c₁ * c₃)) := by
  have heq : poissonJumpSDEFlow f g N =
      multiPoissonJumpSDEFlow (fun _ x ↦ f x) (fun (_ : Unit) _ x ↦ g x) (fun _ : Unit ↦ N) := by
    ext t₀ x₀ t ω
    exact poissonJumpSDEFlow_def f g N t₀ x₀ t ω
  rw [heq]
  refine isGPUESMS_multi_of_lyapunov (f := fun _ x ↦ f x) (g := fun (_ : Unit) _ x ↦ g x)
    (N := fun _ : Unit ↦ N) (r := fun _ : Unit ↦ r) (hf_cont.comp continuous_snd)
    (fun _ x y ↦ hf_lip x y) (Bf := ‖f 0‖₊) (fun _ ↦ le_rfl)
    (fun _ ↦ hg_cont.comp continuous_snd) (fun _ _ x y ↦ hg_lip x y) (Bg := ‖g 0‖₊)
    (fun _ _ ↦ le_rfl) hN.isFilteredIndepPoisson xStar V hV hV_grad hc₁ hc₂ hc₃ hγ'
    hV_lower hV_upper fun s x _ ↦ ?_
  simpa [poissonJumpGenerator_def, multiPoissonJumpGenerator_def] using hGen x

/-- Single-channel autonomous Lyapunov theorem with unit quadratic weights `c₁ = c₂ = 1`. -/
theorem isGPUESMS_of_lyapunov_unit {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₃ γ' : ℝ} (hc₃ : 0 < c₃) (hγ' : 0 ≤ γ')
    (hV_lower : ∀ x, ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ ‖x - xStar‖ ^ 2)
    (hGen : ∀ x : E, poissonJumpGenerator f g r V x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ') :
    IsGPUESMSWith P (poissonJumpSDEFlow f g N) xStar 1 c₃ (γ' / c₃) := by
  simpa using isGPUESMS_of_lyapunov hf_cont hf_lip hg_cont hg_lip hN xStar V hV hV_grad
    one_pos one_pos hc₃ hγ' (fun x ↦ by simpa using hV_lower x)
    (fun x ↦ by simpa using hV_upper x) hGen

/-- Single-channel autonomous Lyapunov theorem for pure exponential stability (`γ' = 0`). -/
theorem isGPUESMS_of_lyapunov_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hV_lower : ∀ x, c₁ * ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hGen : ∀ x : E, poissonJumpGenerator f g r V x ≤ -c₃ * ‖x - xStar‖ ^ 2) :
    IsGPUESMSWith P (poissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂) 0 := by
  simpa using isGPUESMS_of_lyapunov hf_cont hf_lip hg_cont hg_lip hN xStar V hV hV_grad
    hc₁ hc₂ hc₃ le_rfl hV_lower hV_upper (fun x ↦ by simpa using hGen x)

end LyapunovStability

/-! ### Concrete exponential-decay witnesses on the canonical Poisson probability space -/

section Witnesses

/-- Concrete scalar exponential-decay witness on `ProbabilityTheory.piUnitExpSeqLaw Unit`:
for $f(x) = -2 x$, $g(x) = -x / 2$, and jump rate $r = 1$, the quadratic Lyapunov function
$V(x) = x^2$ yields $(\mathcal{L}V)(x) = -(19/4) x^2$, hence mean-square exponential stability
with $(\alpha, \beta, \gamma) = (1, 19/4, 0)$. -/
theorem gpuesMS_poisson_jump_decay_witness :
    IsGPUESMSWith (piUnitExpSeqLaw Unit)
      (poissonJumpSDEFlow (fun x : ℝ ↦ -2 * x) (fun x : ℝ ↦ -x / 2)
        (piPoissonCountingProcess (fun _ : Unit ↦ (1 : ℝ≥0)) ()))
      0 1 (19 / 4) 0 := by
  let f : ℝ → ℝ := fun x ↦ -2 * x
  let g : ℝ → ℝ := fun x ↦ -x / 2
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  let rFun : Unit → ℝ≥0 := fun _ ↦ 1
  let N := piPoissonCountingProcess rFun ()
  have hf_cont : Continuous f := by fun_prop
  have hf_lip : ∀ x y : ℝ, ‖f x - f y‖ ≤ (2 : ℝ≥0) * ‖x - y‖ := by
    intro x y
    dsimp [f]
    change |-2 * x - -2 * y| ≤ ((2 : ℝ≥0) : ℝ) * |x - y|
    rw [show -2 * x - -2 * y = (-2 : ℝ) * (x - y) by ring, abs_mul, NNReal.coe_ofNat]
    norm_num
  have hg_cont : Continuous g := by fun_prop
  have hg_lip : ∀ x y : ℝ, ‖g x - g y‖ ≤ (1 : ℝ≥0) * ‖x - y‖ := by
    intro x y
    dsimp [g]
    change |-x / 2 - -y / 2| ≤ ((1 : ℝ≥0) : ℝ) * |x - y|
    rw [show -x / 2 - -y / 2 = (-1 / 2 : ℝ) * (x - y) by ring, abs_mul, NNReal.coe_one,
      one_mul]
    norm_num
    linarith [abs_nonneg (x - y)]
  have hN : IsFilteredPoissonProcess (piPoissonFiltration rFun) (piUnitExpSeqLaw Unit) N 1 :=
    (isFilteredIndepPoisson_piPoissonCountingProcess rFun).coord ()
  have hV : ContDiff ℝ 1 V := contDiff_id.pow 2
  have hfderiv : ∀ x : ℝ, fderiv ℝ V x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * x) :=
    fun x ↦ ((hasDerivAt_pow 2 x).congr_deriv (by ring)).hasFDerivAt.fderiv
  have hV_grad : ∀ x : ℝ, ‖fderiv ℝ V x‖ ≤ (2 : ℝ≥0) * (1 + ‖x‖) := by
    intro x
    rw [hfderiv x]
    have hnorm : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * x)‖ ≤ 2 * ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, norm_mul,
        Real.norm_eq_abs, abs_two]
      exact (by ring : |v| * (2 * |x|) = 2 * |x| * |v|).le
    rw [NNReal.coe_ofNat]
    exact hnorm.trans (by linarith [norm_nonneg x])
  have hV_lower : ∀ x : ℝ, ‖x - 0‖ ^ 2 ≤ V x := fun x ↦ by
    simp [V, sub_zero, sq_abs]
  have hV_upper : ∀ x : ℝ, V x ≤ ‖x - 0‖ ^ 2 := fun x ↦ by
    simp [V, sub_zero, sq_abs]
  have hGen : ∀ x : ℝ, poissonJumpGenerator f g 1 V x ≤ -(19 / 4) * ‖x - 0‖ ^ 2 := by
    intro x
    rw [poissonJumpGenerator_def, hfderiv x]
    simp only [V, f, g, sub_zero, Real.norm_eq_abs, sq_abs, NNReal.coe_one, one_mul,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    nlinarith
  have hres := isGPUESMS_of_lyapunov_unit hf_cont hf_lip hg_cont hg_lip hN 0 V hV hV_grad
    (by norm_num : (0 : ℝ) < 19 / 4) le_rfl hV_lower hV_upper
    (fun x ↦ by rw [add_zero]; exact hGen x)
  rwa [zero_div] at hres

/-- Concrete anisotropic two-dimensional witness on `ProbabilityTheory.piUnitExpSeqLaw Unit`:
on `EuclideanSpace ℝ (Fin 2)` with drift $f(x_0, x_1) = (-2 x_0, -2 x_1)$, jump map
$g(x_0, x_1) = (x_1 / 2 - x_0, -x_1)$, rate $r = 1$, and anisotropic Lyapunov function
$V(x) = x_0^2 + 4 x_1^2$ ($c_1 = 1$, $c_2 = 4$), the generator satisfies
$(\mathcal{L}V)(x) \le -4 \|x\|^2$, yielding genuine overshoot $\alpha = c_2 / c_1 = 4$ and decay
rate $\beta = c_3 / c_2 = 1$. -/
theorem gpuesMS_anisotropic_lyapunov_witness :
    IsGPUESMSWith (piUnitExpSeqLaw Unit)
      (poissonJumpSDEFlow
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-2 * x 0, -2 * x 1])
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 1 / 2 - x 0, -x 1])
        (piPoissonCountingProcess (fun _ : Unit ↦ (1 : ℝ≥0)) ()))
      0 4 1 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E := fun x ↦ WithLp.toLp 2 ![-2 * x 0, -2 * x 1]
  let g : E → E := fun x ↦ WithLp.toLp 2 ![x 1 / 2 - x 0, -x 1]
  let p0 : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let V : E → ℝ := fun x ↦ (x 0) ^ 2 + 4 * (x 1) ^ 2
  let rFun : Unit → ℝ≥0 := fun _ ↦ 1
  let N := piPoissonCountingProcess rFun ()
  have hnorm_sq : ∀ x : E, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hf_eq : ∀ x : E, f x = (-2 : ℝ) • x := fun x ↦ by
    ext i
    fin_cases i
    · change -2 * x 0 = (-2 : ℝ) * x 0; rfl
    · change -2 * x 1 = (-2 : ℝ) * x 1; rfl
  have hf_lip : ∀ x y : E, ‖f x - f y‖ ≤ (2 : ℝ≥0) * ‖x - y‖ := fun x y ↦ by
    rw [hf_eq x, hf_eq y, ← smul_sub, norm_smul, Real.norm_eq_abs]
    norm_num
  have hf_cont : Continuous f :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm] using hf_lip x y).continuous
  have hg_lip : ∀ x y : E, ‖g x - g y‖ ≤ (2 : ℝ≥0) * ‖x - y‖ := fun x y ↦ by
    have hsq : ‖g x - g y‖ ^ 2 ≤ ((2 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [hnorm_sq (g x - g y), mul_pow, hnorm_sq (x - y)]
      have h0 : (g x - g y) 0 = (x 1 - y 1) / 2 - (x 0 - y 0) := by
        change (x 1 / 2 - x 0) - (y 1 / 2 - y 0) = (x 1 - y 1) / 2 - (x 0 - y 0)
        ring
      have h1 : (g x - g y) 1 = -(x 1 - y 1) := by
        change (-x 1) - (-y 1) = -(x 1 - y 1)
        ring
      have hx0 : (x - y) 0 = x 0 - y 0 := rfl
      have hx1 : (x - y) 1 = x 1 - y 1 := rfl
      rw [h0, h1, hx0, hx1]
      nlinarith [sq_nonneg ((x 0 - y 0) + (x 1 - y 1))]
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hle
    simpa using hle
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm] using hg_lip x y).continuous
  have hN : IsFilteredPoissonProcess (piPoissonFiltration rFun) (piUnitExpSeqLaw Unit) N 1 :=
    (isFilteredIndepPoisson_piPoissonCountingProcess rFun).coord ()
  have hV_eq : V = fun x ↦ (p0 x) ^ 2 + 4 * (p1 x) ^ 2 := rfl
  have hV : ContDiff ℝ 1 V := by
    rw [hV_eq]
    exact ((p0.contDiff.pow 2).add (contDiff_const.mul (p1.contDiff.pow 2))).of_le le_top
  have hfderiv_at : ∀ x : E,
      HasFDerivAt V ((2 * x 0) • p0 + (8 * x 1) • p1) x := by
    intro x
    have h0 : HasFDerivAt (fun y : E ↦ (y 0) ^ 2) ((2 * x 0) • p0) x := by
      have hp := (hasDerivAt_pow 2 (x 0)).hasFDerivAt.comp x p0.hasFDerivAt
      refine hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h1 : HasFDerivAt (fun y : E ↦ 4 * (y 1) ^ 2) ((8 * x 1) • p1) x := by
      have hp := ((hasDerivAt_pow 2 (x 1)).hasFDerivAt.comp x p1.hasFDerivAt).const_mul 4
      refine hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]
      ring
    exact h0.add h1
  have hV_grad : ∀ x : E, ‖fderiv ℝ V x‖ ≤ (10 : ℝ≥0) * (1 + ‖x‖) := by
    intro x
    rw [(hfderiv_at x).fderiv]
    have hp0_norm : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change |v 0| ≤ 1 * ‖v‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le v (0 : Fin 2)
    have hp1_norm : ‖p1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change |v 1| ≤ 1 * ‖v‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le v (1 : Fin 2)
    have hx0_le : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have hx1_le : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
    calc ‖(2 * x 0) • p0 + (8 * x 1) • p1‖
        ≤ ‖(2 * x 0) • p0‖ + ‖(8 * x 1) • p1‖ := norm_add_le _ _
      _ = |2 * x 0| * ‖p0‖ + |8 * x 1| * ‖p1‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 * |x 0| * 1 + 8 * |x 1| * 1 := by
          gcongr
          · rw [abs_mul, abs_of_pos two_pos]
          · rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 10 * ‖x‖ := by linarith
      _ ≤ (10 : ℝ≥0) * (1 + ‖x‖) := by rw [NNReal.coe_ofNat]; linarith [norm_nonneg x]
  have hV_lower : ∀ x : E, 1 * ‖x - 0‖ ^ 2 ≤ V x := fun x ↦ by
    rw [sub_zero, hnorm_sq x, one_mul]
    dsimp [V]
    nlinarith [sq_nonneg (x 1)]
  have hV_upper : ∀ x : E, V x ≤ 4 * ‖x - 0‖ ^ 2 := fun x ↦ by
    rw [sub_zero, hnorm_sq x]
    dsimp [V]
    nlinarith [sq_nonneg (x 0)]
  have hGen : ∀ x : E, poissonJumpGenerator f g 1 V x ≤ -4 * ‖x - 0‖ ^ 2 := by
    intro x
    rw [poissonJumpGenerator_def, (hfderiv_at x).fderiv, sub_zero, hnorm_sq x, NNReal.coe_one,
      one_mul]
    have hf0 : f x 0 = -2 * x 0 := rfl
    have hf1 : f x 1 = -2 * x 1 := rfl
    have hxg0 : (x + g x) 0 = x 1 / 2 := by
      change x 0 + (x 1 / 2 - x 0) = x 1 / 2
      ring
    have hxg1 : (x + g x) 1 = 0 := by
      change x 1 + (-x 1) = 0
      ring
    have hdrv : ((2 * x 0) • p0 + (8 * x 1) • p1) (f x) =
        -4 * (x 0) ^ 2 - 16 * (x 1) ^ 2 := by
      change (2 * x 0) * f x 0 + (8 * x 1) * f x 1 = -4 * (x 0) ^ 2 - 16 * (x 1) ^ 2
      rw [hf0, hf1]
      ring
    have hjmp : V (x + g x) - V x = -(x 0) ^ 2 - (15 / 4) * (x 1) ^ 2 := by
      dsimp [V]
      rw [hxg0, hxg1]
      ring
    rw [hdrv, hjmp]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hres := isGPUESMS_of_lyapunov_zero hf_cont hf_lip hg_cont hg_lip hN 0 V hV hV_grad
    one_pos (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4) hV_lower hV_upper hGen
  have hcoef1 : (4 : ℝ) / 1 = 4 := div_one 4
  have hcoef2 : (4 : ℝ) / 4 = 1 := div_self four_ne_zero
  rwa [hcoef1, hcoef2] at hres

end Witnesses

end ProbabilityTheory
