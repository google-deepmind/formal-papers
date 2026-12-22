module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Optimization.FirstOrder.SmoothedNormalizedDescent

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.Concentration.MiniBatch
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smoothed Mini-Batch Normalized SGD under Heavy-Tailed Oracles

This module develops the reusable, domain-agnostic convergence theory of Smoothed Mini-Batch
Normalized Stochastic Gradient Descent (NSGD) under heavy-tailed $p$-th bounded central moment
($p$-BCM, $p \in (1, 2]$) stochastic first-order oracles on real Hilbert spaces `H` for locally
$(L_0, L_1)$-smooth objectives:

1. **$p$-BCM Stochastic First-Order Oracles & Mini-Batch Rollout**:
   `Optimization.IsPBCMOracle p σ D f g` packages $p \in (1, 2]$, $\sigma \ge 0$, joint Borel
   measurability of `Function.uncurry g`, integrability of `z ↦ ‖g x z - gradient f x‖ ^ p`,
   unbiasedness `∫ z, g x z ∂D = gradient f x`, and `∫ z, ‖g x z - gradient f x‖ ^ p ∂D ≤ σ ^ p`,
   together with monotonicity in $\sigma$, the noiseless exact-gradient instance whenever
   `Continuous (gradient f)`, and the mini-batch rollout (`Optimization.miniBatchGrad`,
   `Optimization.smoothedMiniBatchNSGDStep`, `Optimization.smoothedMiniBatchNSGDIter`).
2. **Ball Confinement, Integrability, Telescoping Descent & Calibrated $\varepsilon$-Stationarity**:
   Deterministic closed-ball confinement `‖x_j - x₀‖ ≤ j * η`, Borel measurability of the rollout,
   Bochner integrability of objective values and gradient norms without finite dimensionality,
   adaptedness to past mini-batches, decoupled mini-batch deviation bounds with rates
   $2 \sigma / b^{1 - 1/p}$ and $2 \sqrt{2} \sigma / b^{1 - 1/p}$, expected telescoping
   average-gradient bounds, and calibrated parameters (`Optimization.nsgdStepsize`,
   `Optimization.nsgdBatchSize`, `Optimization.nsgdHorizon`) achieving expected uniform-iterate
   $\frac{6}{7} \varepsilon$-stationarity with explicit sample-complexity upper bounds on `b * T`.
3. **Non-Vacuity & Sharpness Witnesses**:
   `Optimization.exists_nontrivial_smoothedMiniBatchNSGD_witness` exhibits a concrete
   non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` with fair-coin Rademacher noise on `Bool`
   jointly satisfying all calibrated convergence hypotheses, while
   `Optimization.exists_biased_oracle_violates_nsgd_stationarity` proves sharpness of unbiasedness.

## Main declarations

- **$p$-BCM oracle & mini-batch rollout**:
  `Optimization.IsPBCMOracle`, `Optimization.isPBCMOracle_def`, `Optimization.isPBCMOracle_iff`,
  `Optimization.IsPBCMOracle.mono_sigma`, `Optimization.isPBCMOracle_const_gradient`,
  `Optimization.IsLocalL0L1Smooth.isPBCMOracle_const_gradient`,
  `Optimization.miniBatchGrad`, `Optimization.miniBatchGrad_def`,
  `Optimization.miniBatchGrad_apply`, `Optimization.measurable_miniBatchGrad`,
  `Optimization.smoothedMiniBatchNSGDStep`, `Optimization.smoothedMiniBatchNSGDStep_def`,
  `Optimization.smoothedMiniBatchNSGDStep_apply`, `Optimization.smoothedMiniBatchNSGDIter`,
  `Optimization.smoothedMiniBatchNSGDIter_def`, `Optimization.smoothedMiniBatchNSGDIter_zero`,
  `Optimization.smoothedMiniBatchNSGDIter_succ`.
- **Confinement, integrability, telescoping descent & calibrated complexity**:
  `Optimization.norm_smoothedMiniBatchNSGDIter_sub_le`,
  `Optimization.measurable_smoothedMiniBatchNSGDIter`,
  `Optimization.IsLocalL0L1Smooth.integrable_apply_smoothedMiniBatchNSGDIter`,
  `Optimization.IsLocalL0L1Smooth.integrable_norm_gradient_smoothedMiniBatchNSGDIter`,
  `Optimization.smoothedMiniBatchNSGDIter_castSucc_update_self`,
  `Optimization.integral_norm_miniBatchGrad_iter_sub_le`,
  `Optimization.integral_norm_miniBatchGrad_iter_sub_le_two_sqrt_two`,
  `Optimization.avg_integral_norm_gradient_smoothedMiniBatchNSGD_le_four_sigma`,
  `Optimization.avg_integral_norm_gradient_smoothedMiniBatchNSGD_le`,
  `Optimization.nsgdStepsize`, `Optimization.nsgdStepsize_def`,
  `Optimization.nsgdBatchSize`, `Optimization.nsgdBatchSize_def`,
  `Optimization.one_le_nsgdBatchSize`, `Optimization.nsgdHorizon`, `Optimization.nsgdHorizon_def`,
  `Optimization.one_le_nsgdHorizon`,
  `Optimization.integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le_six_sevenths`,
  `Optimization.integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le`,
  `Optimization.nsgdBatchSize_mul_nsgdHorizon_le`,
  `Optimization.nsgdBatchSize_mul_nsgdHorizon_le_dominant`.
- **Non-vacuity & sharpness witnesses**:
  `Optimization.exists_nontrivial_smoothedMiniBatchNSGD_witness`,
  `Optimization.exists_biased_oracle_violates_nsgd_stationarity`.

## References

* Yanpeng Liang, Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0,
  L_1)$-Smooth Nonconvex Optimization*, arXiv:2610.21692 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Gradient NNReal ProbabilityTheory RealInnerProductSpace

namespace Optimization

/-! ### 1. $p$-BCM stochastic first-order oracles and mini-batch rollout -/

section PBCMOracle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H]

/-- **$p$-th bounded central moment ($p$-BCM) stochastic first-order oracle.** On a real Hilbert
space `H`, `g : H → Z → H` is a `(p, σ)`-BCM oracle for `f : H → ℝ` under measure `D` on `Z` if
`1 < p ≤ 2`, `0 ≤ σ`, `Function.uncurry g` is measurable, and at every `x : H` the centered
deviation `z ↦ ‖g x z - gradient f x‖ ^ p` is `D`-integrable, `∫ z, g x z ∂D = gradient f x`, and
`∫ z, ‖g x z - gradient f x‖ ^ p ∂D ≤ σ ^ p`. -/
def IsPBCMOracle (p σ : ℝ) {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    (f : H → ℝ) (g : H → Z → H) : Prop :=
  1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧ Measurable (Function.uncurry g) ∧
    (∀ x : H, Integrable (fun z ↦ ‖g x z - gradient f x‖ ^ p) D) ∧
    (∀ x : H, ∫ z, g x z ∂D = gradient f x) ∧
    ∀ x : H, ∫ z, ‖g x z - gradient f x‖ ^ p ∂D ≤ σ ^ p

/-- Definitional unfolding of `Optimization.IsPBCMOracle`. -/
theorem isPBCMOracle_def (p σ : ℝ) {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    (f : H → ℝ) (g : H → Z → H) :
    IsPBCMOracle p σ D f g =
      (1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧ Measurable (Function.uncurry g) ∧
        (∀ x : H, Integrable (fun z ↦ ‖g x z - gradient f x‖ ^ p) D) ∧
        (∀ x : H, ∫ z, g x z ∂D = gradient f x) ∧
        ∀ x : H, ∫ z, ‖g x z - gradient f x‖ ^ p ∂D ≤ σ ^ p) := rfl

@[simp, grind =]
theorem isPBCMOracle_iff (p σ : ℝ) {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    (f : H → ℝ) (g : H → Z → H) :
    IsPBCMOracle p σ D f g ↔
      1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧ Measurable (Function.uncurry g) ∧
        (∀ x : H, Integrable (fun z ↦ ‖g x z - gradient f x‖ ^ p) D) ∧
        (∀ x : H, ∫ z, g x z ∂D = gradient f x) ∧
        ∀ x : H, ∫ z, ‖g x z - gradient f x‖ ^ p ∂D ≤ σ ^ p := Iff.rfl

namespace IsPBCMOracle

/-- Strict lower bound `1 < p` on the moment exponent of `IsPBCMOracle`. -/
theorem one_lt_p {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) : 1 < p := h.1

/-- Upper bound `p ≤ 2` on the moment exponent of `IsPBCMOracle`. -/
theorem p_le_two {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) : p ≤ 2 := h.2.1

/-- Nonnegativity `0 ≤ σ` of the dispersion parameter of `IsPBCMOracle`. -/
theorem sigma_nonneg {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) : 0 ≤ σ := h.2.2.1

/-- Joint measurability of `Function.uncurry g` for `IsPBCMOracle`. -/
theorem measurable_uncurry {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) :
    Measurable (Function.uncurry g) := h.2.2.2.1

/-- Measurability of `z ↦ g x z` at each fixed `x : H` for `IsPBCMOracle`. -/
theorem measurable_right {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) (x : H) :
    Measurable (g x) :=
  h.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Integrability of `z ↦ ‖g x z - gradient f x‖ ^ p` at each `x : H` for `IsPBCMOracle`. -/
theorem integrable_norm_sub_rpow {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) (x : H) :
    Integrable (fun z ↦ ‖g x z - gradient f x‖ ^ p) D :=
  h.2.2.2.2.1 x

/-- Unbiasedness `∫ z, g x z ∂D = gradient f x` at each `x : H` for `IsPBCMOracle`. -/
theorem integral_eq_gradient {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) (x : H) :
    ∫ z, g x z ∂D = gradient f x :=
  h.2.2.2.2.2.1 x

/-- Central $p$-th moment bound `∫ z, ‖g x z - gradient f x‖ ^ p ∂D ≤ σ ^ p` at each `x : H`. -/
theorem integral_norm_sub_rpow_le {p σ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) (x : H) :
    ∫ z, ‖g x z - gradient f x‖ ^ p ∂D ≤ σ ^ p :=
  h.2.2.2.2.2.2 x

/-- Monotonicity of `IsPBCMOracle` in the dispersion parameter `σ ≤ σ'`. -/
theorem mono_sigma {p σ σ' : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {f : H → ℝ} {g : H → Z → H} (h : IsPBCMOracle p σ D f g) (hσσ' : σ ≤ σ') :
    IsPBCMOracle p σ' D f g :=
  ⟨h.one_lt_p, h.p_le_two, h.sigma_nonneg.trans hσσ', h.measurable_uncurry,
    h.integrable_norm_sub_rpow, h.integral_eq_gradient, fun x ↦
      (h.integral_norm_sub_rpow_le x).trans
        (Real.rpow_le_rpow h.sigma_nonneg hσσ' (zero_lt_one.trans h.one_lt_p).le)⟩

end IsPBCMOracle

/-- **Noiseless exact-gradient oracle.** On any probability space `(Z, D)` and Borel Hilbert space
`H`, if `gradient f` is continuous, then `g x _ = gradient f x` satisfies
`IsPBCMOracle p σ D f (fun x _ ↦ gradient f x)` for every `p ∈ (1, 2]` and `0 ≤ σ`. -/
theorem isPBCMOracle_const_gradient [BorelSpace H] {p σ : ℝ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {f : H → ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) (hcont : Continuous (gradient f)) :
    IsPBCMOracle p σ D f (fun x _ ↦ gradient f x) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp₁).ne'
  refine ⟨hp₁, hp₂, hσ, hcont.measurable.comp measurable_fst, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [Real.zero_rpow hp₀]
  · simp [integral_const, probReal_univ]
  · simp [Real.zero_rpow hp₀, Real.rpow_nonneg hσ p]

/-- Every locally `(L₀, L₁)`-smooth function on a Borel Hilbert space admits the noiseless
exact-gradient `(p, σ)`-BCM oracle on any probability space `(Z, D)` for `p ∈ (1, 2]` and
`0 ≤ σ`. -/
theorem IsLocalL0L1Smooth.isPBCMOracle_const_gradient [BorelSpace H] {L₀ L₁ p σ : ℝ} {Z : Type*}
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] {f : H → ℝ}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ) :
    IsPBCMOracle p σ D f (fun x _ ↦ gradient f x) :=
  Optimization.isPBCMOracle_const_gradient D hp₁ hp₂ hσ hf.continuous_gradient

end PBCMOracle

section MiniBatchEstimator

/-- **Mini-batch stochastic gradient estimator** `b⁻¹ • ∑ i : Fin b, g x (batch i)`. -/
noncomputable def miniBatchGrad {H Z : Type*} [AddCommMonoid H] [Module ℝ H] {b : ℕ}
    (g : H → Z → H) (x : H) (batch : Fin b → Z) : H :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, g x (batch i)

/-- Definitional unfolding of `Optimization.miniBatchGrad`. -/
theorem miniBatchGrad_def {H Z : Type*} [AddCommMonoid H] [Module ℝ H] {b : ℕ}
    (g : H → Z → H) {x : H} {batch : Fin b → Z} :
    miniBatchGrad g x batch = (b : ℝ)⁻¹ • ∑ i : Fin b, g x (batch i) := rfl

@[simp, grind =]
theorem miniBatchGrad_apply {H Z : Type*} [AddCommMonoid H] [Module ℝ H] {b : ℕ}
    (g : H → Z → H) (x : H) (batch : Fin b → Z) :
    miniBatchGrad g x batch = (b : ℝ)⁻¹ • ∑ i : Fin b, g x (batch i) := rfl

/-- Joint Borel measurability of `a ↦ miniBatchGrad g (φ a) (ψ a)` when `Function.uncurry g` is
measurable and the ambient space has second-countable Borel topology. -/
theorem measurable_miniBatchGrad {H α Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace α] [MeasurableSpace Z] {b : ℕ}
    {g : H → Z → H} (hg : Measurable (Function.uncurry g))
    {φ : α → H} (hφ : Measurable φ) {ψ : α → Fin b → Z} (hψ : Measurable ψ) :
    Measurable (fun a ↦ miniBatchGrad g (φ a) (ψ a)) := by
  simp only [miniBatchGrad_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    hg.comp (hφ.prodMk ((measurable_pi_apply i).comp hψ))).const_smul (b : ℝ)⁻¹

end MiniBatchEstimator

section NSGDRollout

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Single-step Smoothed Mini-Batch Normalized SGD update**
`x - η • smoothedNormalize γ (miniBatchGrad g x batch)`. -/
noncomputable def smoothedMiniBatchNSGDStep {Z : Type*} {b : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x : H) (batch : Fin b → Z) : H :=
  x - η • smoothedNormalize γ (miniBatchGrad g x batch)

/-- Definitional unfolding of `Optimization.smoothedMiniBatchNSGDStep`. -/
theorem smoothedMiniBatchNSGDStep_def {Z : Type*} {b : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x : H) (batch : Fin b → Z) :
    smoothedMiniBatchNSGDStep g η γ x batch =
      x - η • smoothedNormalize γ (miniBatchGrad g x batch) := rfl

@[simp, grind =]
theorem smoothedMiniBatchNSGDStep_apply {Z : Type*} {b : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x : H) (batch : Fin b → Z) :
    smoothedMiniBatchNSGDStep g η γ x batch =
      x - η • smoothedNormalize γ (miniBatchGrad g x batch) := rfl

/-- **$T$-step Smoothed Mini-Batch Normalized SGD trajectory** rolled out from initial point `x₀`
along mini-batch sample path `ω : Fin T → Fin b → Z`. -/
noncomputable def smoothedMiniBatchNSGDIter {Z : Type*} {b T : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x₀ : H) (ω : Fin T → Fin b → Z) : Fin (T + 1) → H :=
  Fin.induction x₀ (fun i x ↦ smoothedMiniBatchNSGDStep g η γ x (ω i))

/-- Definitional unfolding of `Optimization.smoothedMiniBatchNSGDIter`. -/
theorem smoothedMiniBatchNSGDIter_def {Z : Type*} {b T : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x₀ : H) (ω : Fin T → Fin b → Z) :
    smoothedMiniBatchNSGDIter g η γ x₀ ω =
      Fin.induction x₀ (fun i x ↦ smoothedMiniBatchNSGDStep g η γ x (ω i)) := rfl

@[simp, grind =]
theorem smoothedMiniBatchNSGDIter_zero {Z : Type*} {b T : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x₀ : H) (ω : Fin T → Fin b → Z) :
    smoothedMiniBatchNSGDIter g η γ x₀ ω 0 = x₀ :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem smoothedMiniBatchNSGDIter_succ {Z : Type*} {b T : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x₀ : H) (ω : Fin T → Fin b → Z) (i : Fin T) :
    smoothedMiniBatchNSGDIter g η γ x₀ ω i.succ =
      smoothedMiniBatchNSGDStep g η γ (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) :=
  Fin.induction_succ _ _ i

end NSGDRollout

/-! ### 2. Ball confinement, integrability, telescoping descent, and $\varepsilon$-stationarity -/

section BallConfinementAndAdaptedness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Deterministic closed-ball confinement of Smoothed Mini-Batch Normalized SGD.** For stepsize
`0 ≤ η` and smoothing parameter `0 ≤ γ`, every iterate `j : Fin (T + 1)` satisfies
`‖smoothedMiniBatchNSGDIter g η γ x₀ ω j - x₀‖ ≤ (j.val : ℝ) * η`. -/
theorem norm_smoothedMiniBatchNSGDIter_sub_le {Z : Type*} {b T : ℕ}
    (g : H → Z → H) {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) (x₀ : H)
    (ω : Fin T → Fin b → Z) (j : Fin (T + 1)) :
    ‖smoothedMiniBatchNSGDIter g η γ x₀ ω j - x₀‖ ≤ (j.val : ℝ) * η := by
  refine Fin.induction ?_ ?_ j
  · simp
  · intro i ih
    rw [smoothedMiniBatchNSGDIter_succ, smoothedMiniBatchNSGDStep_def]
    set u := smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc
    set d := smoothedNormalize γ (miniBatchGrad g u (ω i))
    have hd : ‖d‖ ≤ 1 := norm_smoothedNormalize_le_one hγ _
    have hstep : ‖(u - η • d) - x₀‖ ≤ ‖u - x₀‖ + η := by
      calc ‖(u - η • d) - x₀‖ = ‖(u - x₀) - η • d‖ := by rw [sub_right_comm]
        _ ≤ ‖u - x₀‖ + ‖η • d‖ := norm_sub_le _ _
        _ = ‖u - x₀‖ + η * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hη]
        _ ≤ ‖u - x₀‖ + η := by linarith [mul_le_of_le_one_right hη hd]
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [Fin.val_castSucc] at ih
    linarith

/-- If two sample paths `ω, ω' : Fin T → Fin b → Z` agree on all coordinates `< j.val`, then the
`j`-th Smoothed Mini-Batch Normalized SGD iterates along `ω` and `ω'` coincide. -/
theorem smoothedMiniBatchNSGDIter_congr_lt {Z : Type*} {b T : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x₀ : H) {ω ω' : Fin T → Fin b → Z} {j : Fin (T + 1)}
    (h : ∀ k : Fin T, k.val < j.val → ω k = ω' k) :
    smoothedMiniBatchNSGDIter g η γ x₀ ω j = smoothedMiniBatchNSGDIter g η γ x₀ ω' j := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [smoothedMiniBatchNSGDIter_succ, smoothedMiniBatchNSGDIter_succ,
      ih fun k hk ↦ h k (by rw [Fin.val_castSucc] at hk; rw [Fin.val_succ]; omega),
      h i (by simp [Fin.val_succ])]

/-- **Adaptedness of iterate `i.castSucc` to past mini-batches.** Updating the `i`-th mini-batch
of `ω` leaves `smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc` unchanged. -/
@[simp, grind =]
theorem smoothedMiniBatchNSGDIter_castSucc_update_self {Z : Type*} {b T : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x₀ : H) (ω : Fin T → Fin b → Z) (i : Fin T)
    (batch : Fin b → Z) :
    smoothedMiniBatchNSGDIter g η γ x₀ (Function.update ω i batch) i.castSucc =
      smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc := by
  refine smoothedMiniBatchNSGDIter_congr_lt g η γ x₀ fun k hk ↦ ?_
  rw [Fin.val_castSucc, ← Fin.lt_def] at hk
  exact Function.update_of_ne hk.ne batch ω

private lemma iter_castSucc_piFinSuccAbove_symm_eq {Z : Type*} [MeasurableSpace Z] {b n : ℕ}
    (g : H → Z → H) (η γ : ℝ) (x₀ : H) (i : Fin (n + 1)) (b₀ : Fin b → Z)
    (q : (Fin b → Z) × (Fin n → Fin b → Z)) :
    smoothedMiniBatchNSGDIter g η γ x₀
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin b → Z) i).symm q) i.castSucc =
      smoothedMiniBatchNSGDIter g η γ x₀
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin b → Z) i).symm (b₀, q.2))
        i.castSucc := by
  refine smoothedMiniBatchNSGDIter_congr_lt g η γ x₀ fun k hk ↦ ?_
  rw [Fin.val_castSucc, ← Fin.lt_def] at hk
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.ne
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

end BallConfinementAndAdaptedness

section RolloutMeasurabilityAndIntegrability

/-- **Measurability of the Smoothed Mini-Batch Normalized SGD rollout.** On a real separable
normed Borel space `H`, if `Function.uncurry g` is measurable, then for every `j : Fin (T + 1)` and
batch size `b : ℕ`, `ω ↦ smoothedMiniBatchNSGDIter g η γ x₀ ω j` is Borel measurable. -/
theorem measurable_smoothedMiniBatchNSGDIter {H Z : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace Z] {T : ℕ} {g : H → Z → H}
    (hg : Measurable (Function.uncurry g)) (b : ℕ) (η γ : ℝ) (x₀ : H) (j : Fin (T + 1)) :
    Measurable (fun ω : Fin T → Fin b → Z ↦ smoothedMiniBatchNSGDIter g η γ x₀ ω j) := by
  induction j using Fin.induction with
  | zero => simpa only [smoothedMiniBatchNSGDIter_zero] using measurable_const
  | succ i ih =>
    simp only [smoothedMiniBatchNSGDIter_succ, smoothedMiniBatchNSGDStep_def]
    exact ih.sub (((measurable_smoothedNormalize γ).comp
      (measurable_miniBatchGrad hg ih (measurable_pi_apply i))).const_smul η)

section IntegrabilityAndMiniBatchRollout

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Bochner integrability of objective values along the NSGD rollout.** For a locally
`(L₀, L₁)`-smooth objective `f : H → ℝ` on a separable Borel Hilbert space `H`, if
`Function.uncurry g` is measurable, `0 ≤ η`, and `0 ≤ γ`, then
`ω ↦ f (smoothedMiniBatchNSGDIter g η γ x₀ ω j)` is integrable under the trajectory product
probability measure. -/
theorem IsLocalL0L1Smooth.integrable_apply_smoothedMiniBatchNSGDIter {L₀ L₁ η γ : ℝ}
    {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] {b T : ℕ}
    {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f) {g : H → Z → H}
    (hg : Measurable (Function.uncurry g)) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (x₀ : H) (j : Fin (T + 1)) :
    Integrable (fun ω : Fin T → Fin b → Z ↦ f (smoothedMiniBatchNSGDIter g η γ x₀ ω j))
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) := by
  obtain ⟨M, _, hM⟩ := hf.exists_abs_le_on_closedBall x₀ ((j.val : ℝ) * η)
  have hmeas : Measurable (fun ω : Fin T → Fin b → Z ↦
      f (smoothedMiniBatchNSGDIter g η γ x₀ ω j)) :=
    hf.differentiable.continuous.measurable.comp
      (measurable_smoothedMiniBatchNSGDIter hg b η γ x₀ j)
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine hM _ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_smoothedMiniBatchNSGDIter_sub_le g hη hγ x₀ ω j

/-- **Bochner integrability of gradient norms along the NSGD rollout.** For a locally
`(L₀, L₁)`-smooth objective `f : H → ℝ` on a separable Borel Hilbert space `H`, if
`Function.uncurry g` is measurable, `0 ≤ η`, and `0 ≤ γ`, then
`ω ↦ ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω j)‖` is integrable under the trajectory
product probability measure. -/
theorem IsLocalL0L1Smooth.integrable_norm_gradient_smoothedMiniBatchNSGDIter {L₀ L₁ η γ : ℝ}
    {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] {b T : ℕ}
    {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f) {g : H → Z → H}
    (hg : Measurable (Function.uncurry g)) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (x₀ : H) (j : Fin (T + 1)) :
    Integrable (fun ω : Fin T → Fin b → Z ↦
        ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω j)‖)
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) := by
  obtain ⟨G, _, hG⟩ := hf.exists_norm_gradient_le_on_closedBall x₀ ((j.val : ℝ) * η)
  have hmeas : Measurable (fun ω : Fin T → Fin b → Z ↦
      ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω j)‖) :=
    continuous_norm.measurable.comp
      (hf.continuous_gradient.measurable.comp
        (measurable_smoothedMiniBatchNSGDIter hg b η γ x₀ j))
  refine (integrable_const G).mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine hG _ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_smoothedMiniBatchNSGDIter_sub_le g hη hγ x₀ ω j

private lemma integrable_comp_measurePreserving_nsgd {α β F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] {μa : Measure α} {μb : Measure β} {e : α → β}
    (he : MeasurePreserving e μa μb) {φ : β → F} (hφ : Integrable φ μb) :
    Integrable (fun a ↦ φ (e a)) μa := by
  have hφ_map : Integrable φ (μa.map e) := by rwa [he.map_eq]
  exact (integrable_map_measure hφ_map.aestronglyMeasurable he.measurable.aemeasurable).mp hφ_map

private lemma integral_comp_measurePreserving_nsgd {α β F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μa : Measure α} {μb : Measure β} {e : α → β}
    (he : MeasurePreserving e μa μb) {φ : β → F} (hφ : Integrable φ μb) :
    ∫ a, φ (e a) ∂μa = ∫ b, φ b ∂μb := by
  have hφ_map : Integrable φ (μa.map e) := by rwa [he.map_eq]
  exact (integral_map he.measurable.aemeasurable hφ_map.aestronglyMeasurable).symm.trans
    (by rw [he.map_eq])

private lemma integrable_norm_miniBatch_fixed {Z : Type*} [MeasurableSpace Z]
    {D : Measure Z} [IsProbabilityMeasure D] {p : ℝ} {f : H → ℝ} {g : H → Z → H}
    (hp₁ : 1 ≤ p) (hg_meas : ∀ x, Measurable (g x))
    (hg_int : ∀ x, Integrable (fun z ↦ ‖g x z - gradient f x‖ ^ p) D)
    {b : ℕ} (hb : 1 ≤ b) (x : H) :
    Integrable (fun batch : Fin b → Z ↦ ‖miniBatchGrad g x batch - gradient f x‖)
      (Measure.pi fun _ : Fin b ↦ D) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let δ : Z → H := fun z ↦ g x z - gradient f x
  have hδ_meas : Measurable δ := (continuous_sub_right (gradient f x)).measurable.comp (hg_meas x)
  have hδ_L1 : Integrable δ D :=
    ((integrable_const (1 : ℝ)).add (hg_int x)).mono' hδ_meas.aestronglyMeasurable
      (.of_forall fun z ↦ by
        simp only [Pi.add_apply, δ]
        rcases le_or_gt ‖g x z - gradient f x‖ 1 with hu1 | hu1
        · linarith [Real.rpow_nonneg (norm_nonneg (g x z - gradient f x)) p]
        · linarith [show ‖g x z - gradient f x‖ ≤ ‖g x z - gradient f x‖ ^ p by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1.le hp₁])
  have hsum_L1 : Integrable (fun batch : Fin b → Z ↦ ∑ j : Fin b, δ (batch j))
      (Measure.pi fun _ : Fin b ↦ D) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_comp_measurePreserving_nsgd
        (measurePreserving_eval (fun _ : Fin b ↦ D) j) hδ_L1
  refine (hsum_L1.smul (b : ℝ)⁻¹).norm.congr (.of_forall fun batch ↦ ?_)
  dsimp only; congr 1; rw [miniBatchGrad_def]
  simp only [Pi.smul_apply, δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]

/-- Integrability of the `i`-th mini-batch gradient estimation error along the NSGD rollout on the
trajectory product measure. -/
theorem integrable_norm_miniBatchGrad_iter_sub {p σ η γ : ℝ} {Z : Type*} [MeasurableSpace Z]
    {D : Measure Z} [IsProbabilityMeasure D] {b T : ℕ} {f : H → ℝ} {g : H → Z → H}
    (horacle : IsPBCMOracle p σ D f g) (hb : 1 ≤ b) (x₀ : H) (i : Fin T) :
    Integrable (fun ω : Fin T → Fin b → Z ↦
        ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖)
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) := by
  by_cases hne : Nonempty Z
  · obtain ⟨z₀⟩ := hne
    cases T with
    | zero => exact i.elim0
    | succ n =>
      set μb : Measure (Fin b → Z) := Measure.pi fun _ : Fin b ↦ D
      set μfam : Fin (n + 1) → Measure (Fin b → Z) := fun _ ↦ μb
      set μrest : Measure (Fin n → Fin b → Z) := Measure.pi fun _ : Fin n ↦ μb
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin b → Z) i
      have he : MeasurePreserving e (Measure.pi μfam) (μb.prod μrest) :=
        measurePreserving_piFinSuccAbove μfam i
      let b₀ : Fin b → Z := fun _ ↦ z₀
      let x_rest : (Fin n → Fin b → Z) → H := fun ω_rest ↦
        smoothedMiniBatchNSGDIter g η γ x₀ (e.symm (b₀, ω_rest)) i.castSucc
      let Φ : (Fin (n + 1) → Fin b → Z) → ℝ := fun ω ↦
        ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
      have hΦ_meas : Measurable Φ := by
        have hiter := measurable_smoothedMiniBatchNSGDIter horacle.measurable_uncurry b η γ x₀
          i.castSucc
        have hmb :=
          measurable_miniBatchGrad horacle.measurable_uncurry hiter (measurable_pi_apply i)
        exact continuous_norm.measurable.comp
          (hmb.sub ((TauCeti.measurable_gradient f).comp hiter))
      let Ψ : (Fin b → Z) × (Fin n → Fin b → Z) → ℝ := fun q ↦ Φ (e.symm q)
      have hΨ_eq : ∀ q : (Fin b → Z) × (Fin n → Fin b → Z),
          Ψ q = ‖miniBatchGrad g (x_rest q.2) q.1 - gradient f (x_rest q.2)‖ := fun q ↦ by
        dsimp only [Ψ, Φ, x_rest]
        have hi_eq : e.symm q i = q.1 := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [iter_castSucc_piFinSuccAbove_symm_eq g η γ x₀ i b₀ q, hi_eq]
      let Ψ' : (Fin n → Fin b → Z) × (Fin b → Z) → ℝ := fun r ↦ Ψ r.swap
      have hΨ'_meas : Measurable Ψ' := (hΦ_meas.comp e.symm.measurable).comp measurable_swap
      have hΨ'_int : Integrable Ψ' (μrest.prod μb) := by
        rw [integrable_prod_iff hΨ'_meas.aestronglyMeasurable]
        refine ⟨.of_forall fun ω_rest ↦ ?_, ?_⟩
        · simp_rw [Ψ', Prod.swap_prod_mk, hΨ_eq]
          exact integrable_norm_miniBatch_fixed horacle.one_lt_p.le horacle.measurable_right
            horacle.integrable_norm_sub_rpow hb (x_rest ω_rest)
        · have hslice_meas : Measurable (fun ω_rest ↦ ∫ batch, ‖Ψ' (ω_rest, batch)‖ ∂μb) :=
            hΨ'_meas.norm.stronglyMeasurable.integral_prod_right'.measurable
          refine (integrable_const (2 * σ / (b : ℝ) ^ (1 - 1 / p))).mono'
            hslice_meas.aestronglyMeasurable (.of_forall fun ω_rest ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hcongr : (fun batch ↦ ‖Ψ' (ω_rest, batch)‖) =
              fun batch ↦ ‖(b : ℝ)⁻¹ • (∑ j : Fin b, g (x_rest ω_rest) (batch j)) -
                gradient f (x_rest ω_rest)‖ := by
            ext batch
            simp only [Ψ', Prod.swap_prod_mk, hΨ_eq, Real.norm_of_nonneg (norm_nonneg _),
              miniBatchGrad_def]
          rw [hcongr]
          exact ProbabilityTheory.integral_norm_minibatch_sub_le hb horacle.one_lt_p
            horacle.p_le_two horacle.sigma_nonneg (horacle.measurable_right _)
            (horacle.integrable_norm_sub_rpow _) (horacle.integral_eq_gradient _)
            (horacle.integral_norm_sub_rpow_le _)
      have hΨ_int : Integrable Ψ (μb.prod μrest) :=
        integrable_comp_measurePreserving_nsgd
          (Measure.measurePreserving_swap (μ := μb) (ν := μrest)) hΨ'_int
      exact (integrable_comp_measurePreserving_nsgd he hΨ_int).congr
        (.of_forall fun ω ↦ by dsimp only [Ψ]; rw [e.symm_apply_apply])
  · have hZ : IsEmpty Z := not_nonempty_iff.mp hne
    have hbatch : IsEmpty (Fin b → Z) := ⟨fun batch ↦ hZ.false (batch ⟨0, by omega⟩)⟩
    have hω : IsEmpty (Fin T → Fin b → Z) := ⟨fun ω ↦ hbatch.false (ω i)⟩
    exact Integrable.of_finite

/-- **Decoupled mini-batch deviation bound along the NSGD rollout (sharp constant $2$).** Under a
`(p, σ)`-BCM oracle on `(Z, D)` (`[IsProbabilityMeasure D]`) and mini-batch size `1 ≤ b`, at every
step `i : Fin T`,
`∫ ω, ‖miniBatchGrad g (iter ω i.castSucc) (ω i) - gradient f (iter ω i.castSucc)‖ ∂P_T ≤
  2 * σ / (b : ℝ) ^ (1 - 1 / p)`. -/
theorem integral_norm_miniBatchGrad_iter_sub_le {p σ η γ : ℝ} {Z : Type*} [MeasurableSpace Z]
    {D : Measure Z} [IsProbabilityMeasure D] {b T : ℕ} {f : H → ℝ} {g : H → Z → H}
    (horacle : IsPBCMOracle p σ D f g) (hb : 1 ≤ b) (x₀ : H) (i : Fin T) :
    ∫ ω : Fin T → Fin b → Z,
        ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
        ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
      2 * σ / (b : ℝ) ^ (1 - 1 / p) := by
  have hb_rpow_pos : (0 : ℝ) < (b : ℝ) ^ (1 - 1 / p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hb) (1 - 1 / p)
  have hrhs_nn : 0 ≤ 2 * σ / (b : ℝ) ^ (1 - 1 / p) :=
    div_nonneg (mul_nonneg zero_le_two horacle.sigma_nonneg) hb_rpow_pos.le
  by_cases hne : Nonempty Z
  · obtain ⟨z₀⟩ := hne
    cases T with
    | zero => exact i.elim0
    | succ n =>
      set μb : Measure (Fin b → Z) := Measure.pi fun _ : Fin b ↦ D
      set μfam : Fin (n + 1) → Measure (Fin b → Z) := fun _ ↦ μb
      set μrest : Measure (Fin n → Fin b → Z) := Measure.pi fun _ : Fin n ↦ μb
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin b → Z) i
      have he : MeasurePreserving e (Measure.pi μfam) (μb.prod μrest) :=
        measurePreserving_piFinSuccAbove μfam i
      let b₀ : Fin b → Z := fun _ ↦ z₀
      let x_rest : (Fin n → Fin b → Z) → H := fun ω_rest ↦
        smoothedMiniBatchNSGDIter g η γ x₀ (e.symm (b₀, ω_rest)) i.castSucc
      let Φ : (Fin (n + 1) → Fin b → Z) → ℝ := fun ω ↦
        ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
      have hΦ_int : Integrable Φ (Measure.pi μfam) :=
        integrable_norm_miniBatchGrad_iter_sub horacle hb x₀ i
      let Ψ : (Fin b → Z) × (Fin n → Fin b → Z) → ℝ := fun q ↦ Φ (e.symm q)
      have hΨ_int : Integrable Ψ (μb.prod μrest) :=
        integrable_comp_measurePreserving_nsgd he.symm hΦ_int
      have hΨ_eq : ∀ q : (Fin b → Z) × (Fin n → Fin b → Z),
          Ψ q = ‖miniBatchGrad g (x_rest q.2) q.1 - gradient f (x_rest q.2)‖ := fun q ↦ by
        dsimp only [Ψ, Φ, x_rest]
        have hi_eq : e.symm q i = q.1 := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [iter_castSucc_piFinSuccAbove_symm_eq g η γ x₀ i b₀ q, hi_eq]
      have hint_eq : ∫ ω, Φ ω ∂(Measure.pi μfam) = ∫ q, Ψ q ∂(μb.prod μrest) :=
        (integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only [Ψ]; rw [e.symm_apply_apply])).trans
          (integral_comp_measurePreserving_nsgd he hΨ_int)
      change ∫ ω, Φ ω ∂(Measure.pi μfam) ≤ 2 * σ / (b : ℝ) ^ (1 - 1 / p)
      rw [hint_eq, integral_prod_symm _ hΨ_int]
      calc ∫ ω_rest, (∫ batch, Ψ (batch, ω_rest) ∂μb) ∂μrest
          ≤ ∫ _ω_rest, (2 * σ / (b : ℝ) ^ (1 - 1 / p)) ∂μrest := by
            refine integral_mono hΨ_int.integral_prod_right (integrable_const _) fun ω_rest ↦ ?_
            simp_rw [hΨ_eq, miniBatchGrad_def]
            exact ProbabilityTheory.integral_norm_minibatch_sub_le hb horacle.one_lt_p
              horacle.p_le_two horacle.sigma_nonneg (horacle.measurable_right _)
              (horacle.integrable_norm_sub_rpow _) (horacle.integral_eq_gradient _)
              (horacle.integral_norm_sub_rpow_le _)
        _ = 2 * σ / (b : ℝ) ^ (1 - 1 / p) := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  · have hZ : IsEmpty Z := not_nonempty_iff.mp hne
    have hbatch : IsEmpty (Fin b → Z) := ⟨fun batch ↦ hZ.false (batch ⟨0, by omega⟩)⟩
    have hω : IsEmpty (Fin T → Fin b → Z) := ⟨fun ω ↦ hbatch.false (ω i)⟩
    simpa [integral_of_isEmpty] using hrhs_nn

/-- **Decoupled mini-batch deviation bound along the NSGD rollout ($2 \sqrt{2}$ constant).**
Variant of `Optimization.integral_norm_miniBatchGrad_iter_sub_le` with constant $2 \sqrt{2}$. -/
theorem integral_norm_miniBatchGrad_iter_sub_le_two_sqrt_two {p σ η γ : ℝ} {Z : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D] {b T : ℕ}
    {f : H → ℝ} {g : H → Z → H}
    (horacle : IsPBCMOracle p σ D f g) (hb : 1 ≤ b) (x₀ : H) (i : Fin T) :
    ∫ ω : Fin T → Fin b → Z,
        ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
        ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
      2 * Real.sqrt 2 * σ / (b : ℝ) ^ (1 - 1 / p) := by
  refine (integral_norm_miniBatchGrad_iter_sub_le horacle hb x₀ i).trans ?_
  have hb_rpow_pos : (0 : ℝ) < (b : ℝ) ^ (1 - 1 / p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hb) (1 - 1 / p)
  refine div_le_div_of_nonneg_right ?_ hb_rpow_pos.le
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith [horacle.sigma_nonneg]

private lemma fin_sum_sub_castSucc_succ {T : ℕ} (u : Fin (T + 1) → ℝ) :
    ∑ i : Fin T, (u i.castSucc - u i.succ) = u 0 - u (Fin.last T) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j ↦ u j.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hprev
    rw [hprev, Fin.succ_last]
    ring

/-- **Expected telescoping average-gradient bound for Smoothed Mini-Batch Normalized SGD (sharp
$4 \sigma$ constant).** For a locally `(L₀, L₁)`-smooth objective `f : H → ℝ` bounded below with
`f x₀ - sInf (Set.range f) ≤ Δ`, a `(p, σ)`-BCM oracle `g` on `(Z, D)` (`[IsProbabilityMeasure D]`),
`1 ≤ b`, `1 ≤ T`, `0 < η` with `L₁ * η ≤ 1`, and `0 ≤ γ`,
`T⁻¹ * ∑ i : Fin T, ∫ ω, ‖gradient f (iter ω i.castSucc)‖ ∂P_T ≤
  (Δ / (η * T) + γ + 4 * σ / b ^ ((p - 1) / p) + η * L₀ / 2) / (1 - η * L₁ / 2)`. -/
theorem avg_integral_norm_gradient_smoothedMiniBatchNSGD_le_four_sigma {L₀ L₁ Δ p σ η γ : ℝ}
    {Z : Type*} [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D] {b T : ℕ}
    {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f) (hbdd : BddBelow (Set.range f)) {x₀ : H}
    (hgap : f x₀ - sInf (Set.range f) ≤ Δ) {g : H → Z → H} (horacle : IsPBCMOracle p σ D f g)
    (hb : 1 ≤ b) (hT : 1 ≤ T) (hη : 0 < η) (hL₁η : L₁ * η ≤ 1) (hγ : 0 ≤ γ) :
    (T : ℝ)⁻¹ * ∑ i : Fin T,
        ∫ ω : Fin T → Fin b → Z,
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
          ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
      (Δ / (η * (T : ℝ)) + γ + 4 * σ / (b : ℝ) ^ ((p - 1) / p) + η * L₀ / 2) /
        (1 - η * L₁ / 2) := by
  set P_T : Measure (Fin T → Fin b → Z) := Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hηT_pos : 0 < η * (T : ℝ) := mul_pos hη hT_pos
  have hdenom_pos : 0 < 1 - η * L₁ / 2 := by linarith
  have hexp_eq : (1 - 1 / p : ℝ) = (p - 1) / p := by
    field_simp [(zero_lt_one.trans horacle.one_lt_p).ne']
  have hf_int : ∀ j : Fin (T + 1),
      Integrable (fun ω ↦ f (smoothedMiniBatchNSGDIter g η γ x₀ ω j)) P_T :=
    fun j ↦ hf.integrable_apply_smoothedMiniBatchNSGDIter D horacle.measurable_uncurry hη.le hγ x₀ j
  have hg_int : ∀ i : Fin T,
      Integrable (fun ω ↦ ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖) P_T :=
    fun i ↦ hf.integrable_norm_gradient_smoothedMiniBatchNSGDIter D horacle.measurable_uncurry
      hη.le hγ x₀ i.castSucc
  have herr_int : ∀ i : Fin T,
      Integrable (fun ω ↦
        ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖) P_T :=
    fun i ↦ integrable_norm_miniBatchGrad_iter_sub horacle hb x₀ i
  have hstep_int : ∀ i : Fin T,
      η * (1 - η * L₁ / 2) *
          ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖ ∂P_T ≤
        (∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) ∂P_T -
          ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.succ) ∂P_T) +
          2 * η * (2 * σ / (b : ℝ) ^ ((p - 1) / p)) + η * γ + η ^ 2 * L₀ / 2 := fun i ↦ by
    let φdiff : (Fin T → Fin b → Z) → ℝ := fun ω ↦
      f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) -
        f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.succ)
    let φerr : (Fin T → Fin b → Z) → ℝ := fun ω ↦
      2 * η * ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
        gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
    let φconst : (Fin T → Fin b → Z) → ℝ := fun _ ↦ η * γ + η ^ 2 * L₀ / 2
    have hpt : ∀ ω, η * (1 - η * L₁ / 2) *
        ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖ ≤
        φdiff ω + φerr ω + φconst ω := fun ω ↦ by
      have hdesc := hf.apply_sub_smul_smoothedNormalize_le hη.le hL₁η hγ
        (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)
        (miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i))
      dsimp only [φdiff, φerr, φconst]
      rw [smoothedMiniBatchNSGDIter_succ, smoothedMiniBatchNSGDStep_def]
      linarith
    have hint_fdiff : Integrable φdiff P_T := (hf_int i.castSucc).sub (hf_int i.succ)
    have hint_err : Integrable φerr P_T := (herr_int i).const_mul (2 * η)
    have hint_const : Integrable φconst P_T := integrable_const _
    have hint_sum1 : Integrable (fun ω ↦ φdiff ω + φerr ω) P_T := hint_fdiff.add hint_err
    have hmono : ∫ ω, η * (1 - η * L₁ / 2) *
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖ ∂P_T ≤
        ∫ ω, (φdiff ω + φerr ω + φconst ω) ∂P_T :=
      integral_mono ((hg_int i).const_mul _) (hint_sum1.add hint_const) hpt
    have hrhs_int_eq : ∫ ω, (φdiff ω + φerr ω + φconst ω) ∂P_T =
        (∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) ∂P_T -
          ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.succ) ∂P_T) +
        2 * η * ∫ ω, ‖miniBatchGrad g (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) (ω i) -
          gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖ ∂P_T +
        (η * γ + η ^ 2 * L₀ / 2) := by
      rw [integral_add hint_sum1 hint_const, integral_add hint_fdiff hint_err]
      dsimp only [φdiff, φerr, φconst]
      rw [integral_sub (hf_int i.castSucc) (hf_int i.succ), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    rw [integral_const_mul, hrhs_int_eq] at hmono
    have herr_bd := integral_norm_miniBatchGrad_iter_sub_le (η := η) (γ := γ) horacle hb x₀ i
    rw [hexp_eq] at herr_bd
    linarith [mul_le_mul_of_nonneg_left herr_bd (by positivity : 0 ≤ 2 * η)]
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep_int i
  rw [← Finset.mul_sum] at hsum_ineq
  have htel : ∑ i : Fin T,
      (∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) ∂P_T -
        ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.succ) ∂P_T) ≤ Δ := by
    rw [fin_sum_sub_castSucc_succ (fun j ↦ ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω j) ∂P_T)]
    have h0 : ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω 0) ∂P_T = f x₀ := by
      simp_rw [smoothedMiniBatchNSGDIter_zero]; simp [integral_const, probReal_univ]
    have hlast : sInf (Set.range f) ≤
        ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω (Fin.last T)) ∂P_T := by
      simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const (sInf (Set.range f))) (hf_int (Fin.last T)) fun ω ↦
          csInf_le hbdd (Set.mem_range_self _)
    linarith
  have hrhs_sum : ∑ i : Fin T,
      ((∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) ∂P_T -
        ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.succ) ∂P_T) +
        2 * η * (2 * σ / (b : ℝ) ^ ((p - 1) / p)) + η * γ + η ^ 2 * L₀ / 2) =
      (∑ i : Fin T, (∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc) ∂P_T -
        ∫ ω, f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.succ) ∂P_T)) +
        (T : ℝ) * (4 * η * σ / (b : ℝ) ^ ((p - 1) / p) + η * γ + η ^ 2 * L₀ / 2) := by
    simp only [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hrhs_sum] at hsum_ineq
  have htot : η * (1 - η * L₁ / 2) *
      ∑ i : Fin T, ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖ ∂P_T ≤
      Δ + (T : ℝ) * (4 * η * σ / (b : ℝ) ^ ((p - 1) / p) + η * γ + η ^ 2 * L₀ / 2) := by linarith
  rw [le_div_iff₀ hdenom_pos]
  have hdiv := div_le_div_of_nonneg_right htot hηT_pos.le
  have hlhs_eq : (η * (1 - η * L₁ / 2) *
      ∑ i : Fin T, ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖ ∂P_T) /
      (η * (T : ℝ)) =
      ((T : ℝ)⁻¹ *
        ∑ i : Fin T, ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖ ∂P_T) *
      (1 - η * L₁ / 2) := by field_simp [hη.ne', hT_pos.ne']
  have hrhs_eq : (Δ + (T : ℝ) * (4 * η * σ / (b : ℝ) ^ ((p - 1) / p) + η * γ + η ^ 2 * L₀ / 2)) /
      (η * (T : ℝ)) =
      Δ / (η * (T : ℝ)) + γ + 4 * σ / (b : ℝ) ^ ((p - 1) / p) + η * L₀ / 2 := by
    field_simp [hη.ne', hT_pos.ne']; ring
  rwa [hlhs_eq, hrhs_eq] at hdiv

/-- **Expected telescoping average-gradient bound for Smoothed Mini-Batch Normalized SGD
($4 \sqrt{2} \sigma$ constant).** For a locally `(L₀, L₁)`-smooth objective `f : H → ℝ` bounded
below with `f x₀ - sInf (Set.range f) ≤ Δ`, a `(p, σ)`-BCM oracle `g` on `(Z, D)`
(`[IsProbabilityMeasure D]`), `1 ≤ b`, `1 ≤ T`, `0 < η` with `L₁ * η ≤ 1`, and `0 ≤ γ`,
`T⁻¹ * ∑ i : Fin T, ∫ ω, ‖gradient f (iter ω i.castSucc)‖ ∂P_T ≤
  (Δ / (η * T) + γ + 4 * √2 * σ / b ^ ((p - 1) / p) + η * L₀ / 2) / (1 - η * L₁ / 2)`. -/
theorem avg_integral_norm_gradient_smoothedMiniBatchNSGD_le {L₀ L₁ Δ p σ η γ : ℝ}
    {Z : Type*} [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D] {b T : ℕ}
    {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f) (hbdd : BddBelow (Set.range f)) {x₀ : H}
    (hgap : f x₀ - sInf (Set.range f) ≤ Δ) {g : H → Z → H} (horacle : IsPBCMOracle p σ D f g)
    (hb : 1 ≤ b) (hT : 1 ≤ T) (hη : 0 < η) (hL₁η : L₁ * η ≤ 1) (hγ : 0 ≤ γ) :
    (T : ℝ)⁻¹ * ∑ i : Fin T,
        ∫ ω : Fin T → Fin b → Z,
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
          ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
      (Δ / (η * (T : ℝ)) + γ + 4 * Real.sqrt 2 * σ / (b : ℝ) ^ ((p - 1) / p) + η * L₀ / 2) /
        (1 - η * L₁ / 2) := by
  refine (avg_integral_norm_gradient_smoothedMiniBatchNSGD_le_four_sigma hf hbdd hgap horacle
    hb hT hη hL₁η hγ).trans ?_
  have hdenom_pos : 0 < 1 - η * L₁ / 2 := by linarith
  refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
  have hb_rpow_pos : (0 : ℝ) < (b : ℝ) ^ ((p - 1) / p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hb) ((p - 1) / p)
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hσ := horacle.sigma_nonneg
  linarith [div_le_div_of_nonneg_right (by nlinarith : 4 * σ ≤ 4 * Real.sqrt 2 * σ) hb_rpow_pos.le]

end IntegrabilityAndMiniBatchRollout
end RolloutMeasurabilityAndIntegrability

section CalibratedParametersAndComplexity

/-- **Calibrated NSGD stepsize** `ε / (4 * (L₀ + L₁ * ε))`. -/
noncomputable def nsgdStepsize (L₀ L₁ ε : ℝ) : ℝ :=
  ε / (4 * (L₀ + L₁ * ε))

/-- Definitional unfolding of `Optimization.nsgdStepsize`. -/
theorem nsgdStepsize_def (L₀ L₁ ε : ℝ) :
    nsgdStepsize L₀ L₁ ε = ε / (4 * (L₀ + L₁ * ε)) := rfl

/-- **Calibrated NSGD mini-batch size** `⌈(32 * √2 * σ / ε) ^ (p / (p - 1)) + 1⌉₊`. -/
noncomputable def nsgdBatchSize (p σ ε : ℝ) : ℕ :=
  Nat.ceil ((32 * Real.sqrt 2 * σ / ε) ^ (p / (p - 1)) + 1)

/-- Definitional unfolding of `Optimization.nsgdBatchSize`. -/
theorem nsgdBatchSize_def (p σ ε : ℝ) :
    nsgdBatchSize p σ ε = Nat.ceil ((32 * Real.sqrt 2 * σ / ε) ^ (p / (p - 1)) + 1) := rfl

/-- Positivity `1 ≤ nsgdBatchSize p σ ε` for any `p : ℝ`, `0 ≤ σ`, and `0 < ε`. -/
theorem one_le_nsgdBatchSize (p : ℝ) {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) :
    1 ≤ nsgdBatchSize p σ ε := by
  rw [nsgdBatchSize_def]
  exact Nat.ceil_pos.mpr (by linarith [Real.rpow_nonneg (by positivity :
    0 ≤ 32 * Real.sqrt 2 * σ / ε) (p / (p - 1))])

/-- **Calibrated NSGD iteration horizon** `⌈4 * Δ / (η * ε)⌉₊`. -/
noncomputable def nsgdHorizon (Δ η ε : ℝ) : ℕ :=
  Nat.ceil (4 * Δ / (η * ε))

/-- Definitional unfolding of `Optimization.nsgdHorizon`. -/
theorem nsgdHorizon_def (Δ η ε : ℝ) :
    nsgdHorizon Δ η ε = Nat.ceil (4 * Δ / (η * ε)) := rfl

/-- Strict positivity of `nsgdStepsize L₀ L₁ ε` when `0 ≤ L₀`, `0 ≤ L₁`, `0 < L₀ + L₁`, and
`0 < ε`. -/
theorem nsgdStepsize_pos {L₀ L₁ ε : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁)
    (hε : 0 < ε) :
    0 < nsgdStepsize L₀ L₁ ε := by
  rw [nsgdStepsize_def]
  have hden : 0 < L₀ + L₁ * ε := by
    rcases lt_or_eq_of_le hL₀ with hL₀_pos | rfl
    · positivity
    · have hL₁_pos : 0 < L₁ := by linarith
      positivity
  positivity

/-- Positivity `1 ≤ nsgdHorizon Δ (nsgdStepsize L₀ L₁ ε) ε` when `0 < Δ`, `0 < ε`, `0 ≤ L₀`,
`0 ≤ L₁`, and `0 < L₀ + L₁`. -/
theorem one_le_nsgdHorizon {Δ L₀ L₁ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁) :
    1 ≤ nsgdHorizon Δ (nsgdStepsize L₀ L₁ ε) ε := by
  rw [nsgdHorizon_def]
  have hη : 0 < nsgdStepsize L₀ L₁ ε := nsgdStepsize_pos hL₀ hL₁ hL hε
  exact Nat.ceil_pos.mpr (by positivity)

section CalibratedConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Sharp calibrated $\frac{6}{7} \varepsilon$-stationarity of Smoothed Mini-Batch Normalized
SGD.** Under `IsLocalL0L1Smooth L₀ L₁ f` bounded below with `f x₀ - sInf (Set.range f) ≤ Δ`, a
`(p, σ)`-BCM oracle `g` on `(Z, D)` (`[IsProbabilityMeasure D]`), `0 < Δ`, `0 < ε`,
`0 < L₀ + L₁`, and `0 ≤ γ ≤ ε / 4`, the calibrated parameters `η = nsgdStepsize L₀ L₁ ε`,
`b = nsgdBatchSize p σ ε`, and `T = nsgdHorizon Δ η ε` satisfy
`T⁻¹ * ∑ i : Fin T, ∫ ω, ‖gradient f (iter ω i.castSucc)‖ ∂P_T ≤ (6 / 7) * ε`. -/
theorem integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le_six_sevenths
    {L₀ L₁ Δ p σ ε γ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hbdd : BddBelow (Set.range f)) {x₀ : H} (hgap : f x₀ - sInf (Set.range f) ≤ Δ)
    {g : H → Z → H} (horacle : IsPBCMOracle p σ D f g)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hL : 0 < L₀ + L₁) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 4) :
    let η := nsgdStepsize L₀ L₁ ε
    let b := nsgdBatchSize p σ ε
    let T := nsgdHorizon Δ η ε
    (T : ℝ)⁻¹ * ∑ i : Fin T,
        ∫ ω : Fin T → Fin b → Z,
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
          ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
      (6 / 7 : ℝ) * ε := by
  dsimp only
  set η := nsgdStepsize L₀ L₁ ε
  set b := nsgdBatchSize p σ ε
  set T := nsgdHorizon Δ η ε
  have hL₀ := hf.nonneg_left
  have hL₁ := hf.nonneg_right
  have hp₁ := horacle.one_lt_p
  have hσ := horacle.sigma_nonneg
  have hden_pos : 0 < L₀ + L₁ * ε := by
    rcases lt_or_eq_of_le hL₀ with hL₀_pos | rfl
    · positivity
    · have hL₁_pos : 0 < L₁ := by linarith
      positivity
  have hη_pos : 0 < η := nsgdStepsize_pos hL₀ hL₁ hL hε
  have hb_ge : 1 ≤ b := one_le_nsgdBatchSize p hσ hε
  have hT_ge : 1 ≤ T := one_le_nsgdHorizon hΔ hε hL₀ hL₁ hL
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_ge
  have hL₁η_quarter : L₁ * η ≤ 1 / 4 := by
    rw [show η = ε / (4 * (L₀ + L₁ * ε)) from rfl, mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine (avg_integral_norm_gradient_smoothedMiniBatchNSGD_le hf hbdd hgap horacle
    hb_ge hT_ge hη_pos (hL₁η_quarter.trans (by norm_num)) hγ₀).trans ?_
  have ht1 : Δ / (η * (T : ℝ)) ≤ ε / 4 := by
    have hceil : 4 * Δ / (η * ε) ≤ (T : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (mul_pos hη_pos hε)] at hceil
    rw [div_le_div_iff₀ (mul_pos hη_pos hT_pos) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have ht3 : 4 * Real.sqrt 2 * σ / (b : ℝ) ^ ((p - 1) / p) ≤ ε / 8 := by
    have hp_pos : 0 < p := zero_lt_one.trans hp₁
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp₁
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_ge
    have hb_rpow_pos : (0 : ℝ) < (b : ℝ) ^ ((p - 1) / p) := Real.rpow_pos_of_pos hb_pos _
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · simp only [mul_zero, zero_div]; positivity
    · set A : ℝ := 32 * Real.sqrt 2 * σ / ε
      have hA_pos : 0 < A := by positivity
      have hb_ge_A : A ^ (p / (p - 1)) ≤ (b : ℝ) := by
        have hceil : A ^ (p / (p - 1)) + 1 ≤ (b : ℝ) := Nat.le_ceil _
        linarith
      have hA_le_brpow : A ≤ (b : ℝ) ^ ((p - 1) / p) := by
        calc A = (A ^ (p / (p - 1))) ^ ((p - 1) / p) := by
              rw [← Real.rpow_mul hA_pos.le, div_mul_div_cancel₀ hp1_pos.ne',
                div_self hp_pos.ne', Real.rpow_one]
          _ ≤ (b : ℝ) ^ ((p - 1) / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hb_ge_A (by positivity)
      rw [div_le_div_iff₀ hb_rpow_pos (by norm_num : (0 : ℝ) < 8)]
      have hmul := mul_le_mul_of_nonneg_left hA_le_brpow hε.le
      have hεA : ε * A = 32 * Real.sqrt 2 * σ := by dsimp only [A]; field_simp [hε.ne']
      linarith
  have ht4 : η * L₀ / 2 ≤ ε / 8 := by
    rw [show η = ε / (4 * (L₀ + L₁ * ε)) from rfl]
    have hnum : ε / (4 * (L₀ + L₁ * ε)) * L₀ / 2 = ε * L₀ / (8 * (L₀ + L₁ * ε)) := by
      field_simp [hden_pos.ne']; ring
    rw [hnum, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    nlinarith [mul_nonneg hL₁ (sq_nonneg ε)]
  have hdenom_ge : (7 / 8 : ℝ) ≤ 1 - η * L₁ / 2 := by linarith
  rw [div_le_iff₀ (by linarith : 0 < 1 - η * L₁ / 2)]
  linarith [mul_le_mul_of_nonneg_left hdenom_ge (by positivity : 0 ≤ (6 / 7 : ℝ) * ε)]

/-- **Calibrated $\varepsilon$-stationarity of Smoothed Mini-Batch Normalized SGD.** Under
`IsLocalL0L1Smooth L₀ L₁ f` bounded below with `f x₀ - sInf (Set.range f) ≤ Δ`, a `(p, σ)`-BCM
oracle `g` on `(Z, D)` (`[IsProbabilityMeasure D]`), `0 < Δ`, `0 < ε`, `0 < L₀ + L₁`, and
`0 ≤ γ ≤ ε / 4`, the calibrated parameters `η = nsgdStepsize L₀ L₁ ε`,
`b = nsgdBatchSize p σ ε`, and `T = nsgdHorizon Δ η ε` achieve
`T⁻¹ * ∑ i : Fin T, ∫ ω, ‖gradient f (iter ω i.castSucc)‖ ∂P_T ≤ ε`. -/
theorem integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le
    {L₀ L₁ Δ p σ ε γ : ℝ} {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hbdd : BddBelow (Set.range f)) {x₀ : H} (hgap : f x₀ - sInf (Set.range f) ≤ Δ)
    {g : H → Z → H} (horacle : IsPBCMOracle p σ D f g)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hL : 0 < L₀ + L₁) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 4) :
    let η := nsgdStepsize L₀ L₁ ε
    let b := nsgdBatchSize p σ ε
    let T := nsgdHorizon Δ η ε
    (T : ℝ)⁻¹ * ∑ i : Fin T,
        ∫ ω : Fin T → Fin b → Z,
          ‖gradient f (smoothedMiniBatchNSGDIter g η γ x₀ ω i.castSucc)‖
          ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤ ε :=
  (integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le_six_sevenths hf hbdd hgap horacle
    hΔ hε hL hγ₀ hγ).trans (by linarith)

end CalibratedConvergence

/-- **Explicit oracle-call complexity bound for calibrated Smoothed Mini-Batch Normalized SGD.**
For any `p : ℝ`, `0 ≤ σ`, `0 < Δ`, `0 < ε`, `0 ≤ L₀`, `0 ≤ L₁`, and `0 < L₀ + L₁`, with
`η = nsgdStepsize L₀ L₁ ε`, the total oracle-call count `nsgdBatchSize p σ ε * nsgdHorizon Δ η ε`
satisfies
`(nsgdBatchSize p σ ε * nsgdHorizon Δ η ε : ℝ) ≤
  ((32 * √2) ^ (p / (p - 1)) * (σ / ε) ^ (p / (p - 1)) + 2) *
    (16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) + 1)`. -/
theorem nsgdBatchSize_mul_nsgdHorizon_le (p : ℝ) {σ Δ L₀ L₁ ε : ℝ}
    (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁) :
    let η := nsgdStepsize L₀ L₁ ε
    ((nsgdBatchSize p σ ε * nsgdHorizon Δ η ε : ℕ) : ℝ) ≤
      ((32 * Real.sqrt 2) ^ (p / (p - 1)) * (σ / ε) ^ (p / (p - 1)) + 2) *
        (16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) + 1) := by
  dsimp only
  set q := p / (p - 1)
  set η := nsgdStepsize L₀ L₁ ε
  have hη_pos : 0 < η := nsgdStepsize_pos hL₀ hL₁ hL hε
  have hA_nn : 0 ≤ (32 * Real.sqrt 2 * σ / ε) ^ q + 1 :=
    add_nonneg (Real.rpow_nonneg (by positivity) q) zero_le_one
  have hb_le : (nsgdBatchSize p σ ε : ℝ) ≤ (32 * Real.sqrt 2) ^ q * (σ / ε) ^ q + 2 := by
    rw [nsgdBatchSize_def]
    have hmul_eq : (32 * Real.sqrt 2 * σ / ε) ^ q = (32 * Real.sqrt 2) ^ q * (σ / ε) ^ q := by
      rw [show 32 * Real.sqrt 2 * σ / ε = (32 * Real.sqrt 2) * (σ / ε) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    linarith [(Nat.ceil_lt_add_one hA_nn).le]
  have hT_le : (nsgdHorizon Δ η ε : ℝ) ≤ 16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) + 1 := by
    rw [nsgdHorizon_def]
    have hB_eq : 4 * Δ / (η * ε) = 16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) := by
      have hden_pos : 0 < L₀ + L₁ * ε := by
        rcases lt_or_eq_of_le hL₀ with hL₀_pos | rfl
        · positivity
        · have hL₁_pos : 0 < L₁ := by linarith
          positivity
      rw [show η = ε / (4 * (L₀ + L₁ * ε)) from rfl]
      field_simp [hε.ne', hden_pos.ne']; ring
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Δ / (η * ε))).le]
  rw [Nat.cast_mul]
  exact mul_le_mul hb_le hT_le (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) q)
      (Real.rpow_nonneg (by positivity) q)) zero_le_two)

/-- **Dominant-term sample-complexity bound for calibrated Smoothed Mini-Batch Normalized SGD.**
Whenever `1 ≤ 16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)`, the total oracle-call count satisfies
`(nsgdBatchSize p σ ε * nsgdHorizon Δ η ε : ℝ) ≤
  (32 * (32 * √2) ^ (p / (p - 1)) + 64) *
    ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε))`. -/
theorem nsgdBatchSize_mul_nsgdHorizon_le_dominant (p : ℝ) {σ Δ L₀ L₁ ε : ℝ}
    (hσ : 0 ≤ σ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL : 0 < L₀ + L₁)
    (hdom : 1 ≤ 16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) :
    let η := nsgdStepsize L₀ L₁ ε
    ((nsgdBatchSize p σ ε * nsgdHorizon Δ η ε : ℕ) : ℝ) ≤
      (32 * (32 * Real.sqrt 2) ^ (p / (p - 1)) + 64) *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
          (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) := by
  dsimp only
  refine (nsgdBatchSize_mul_nsgdHorizon_le p hσ hΔ hε hL₀ hL₁ hL).trans ?_
  set q := p / (p - 1)
  set K := (32 * Real.sqrt 2) ^ q
  set R := σ ^ q / ε ^ q
  set M := L₀ * Δ / ε ^ 2 + L₁ * Δ / ε
  have hK_nn : 0 ≤ K := Real.rpow_nonneg (by positivity) q
  have hR_nn : 0 ≤ R := by positivity
  have hM_nn : 0 ≤ M := by positivity
  rw [Real.div_rpow hσ hε.le q]
  have h2 : (K * R + 2) * (16 * M + 1) ≤ (K * R + 2) * (32 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact h2.trans (by nlinarith [mul_nonneg hK_nn hM_nn, mul_nonneg hR_nn hM_nn])

end CalibratedParametersAndComplexity

/-! ### 3. Non-vacuity and unbiasedness-sharpness witnesses -/

section Witnesses

private noncomputable def nsgdFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_nsgdFairCoinMeasure :
    IsProbabilityMeasure nsgdFairCoinMeasure where
  measure_univ := by
    simp only [nsgdFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_nsgdFairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ z, φ z ∂nsgdFairCoinMeasure = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  rw [nsgdFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private lemma gradient_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    gradient (fun y : H ↦ ‖y‖ ^ 2 / 2) x = x := by
  have hfun_eq : (fun y : H ↦ ‖y‖ ^ 2 / 2) = fun y : H ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; ring
  rw [hfun_eq, TauCeti.gradient_mul_norm_sq_add, one_smul]

private lemma isLocalL0L1Smooth_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsLocalL0L1Smooth (1 : ℝ) (0 : ℝ) (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
  have hfun_eq : (fun x : H ↦ ‖x‖ ^ 2 / 2) = fun x : H ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 + 0 := by
    ext x; ring
  rw [isLocalL0L1Smooth_zero_right_iff]
  refine ⟨zero_le_one, fun x ↦ by
    rw [hfun_eq]; exact (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x).differentiableAt,
    fun x y ↦ ?_⟩
  rw [gradient_half_norm_sq x, gradient_half_norm_sq y, one_mul]

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with fair-coin Rademacher gradient
noise.** The quadratic objective `f x = ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 2)`, nonzero initial
iterate `x₀ = (2, 0)`, and unbiased Rademacher gradient oracle `g x z = x ± e₀` under the fair-coin
measure on `Bool` jointly satisfy all hypotheses of
`Optimization.integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le` for every `p ∈ (1, 2]` and
achieve the calibrated `(6 / 7) * ε` average-gradient guarantee. -/
theorem exists_nontrivial_smoothedMiniBatchNSGD_witness :
    ∃ (D : Measure Bool) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure D ∧
      x₀ ≠ 0 ∧
      f = (fun x ↦ ‖x‖ ^ 2 / 2) ∧
      IsLocalL0L1Smooth 1 1 f ∧
      BddBelow (Set.range f) ∧
      f x₀ - sInf (Set.range f) ≤ 2 ∧
      (∀ z, g x₀ z ≠ gradient f x₀) ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        IsPBCMOracle p 1 D f g ∧
        let η := nsgdStepsize 1 1 (1 / 2)
        let b := nsgdBatchSize p 1 (1 / 2)
        let T := nsgdHorizon 2 η (1 / 2)
        (T : ℝ)⁻¹ * ∑ i : Fin T,
          ∫ ω : Fin T → Fin b → Bool,
            ‖gradient f (smoothedMiniBatchNSGDIter g η (1 / 8) x₀ ω i.castSucc)‖
            ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) ≤
          (6 / 7 : ℝ) * (1 / 2) := by
  let : IsProbabilityMeasure nsgdFairCoinMeasure := isProbabilityMeasure_nsgdFairCoinMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun x z ↦ x + if z then e₀ else -e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖x₀‖ = 0 := by rw [h0, norm_zero]
    rw [show ‖x₀‖ = 2 * ‖e₀‖ by simp [x₀, norm_smul], he₀_norm] at hn; norm_num at hn
  have hf_smooth : IsLocalL0L1Smooth 1 1 f :=
    isLocalL0L1Smooth_half_norm_sq.of_zero_right zero_le_one
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  have hsInf_nonneg : 0 ≤ sInf (Set.range f) :=
    le_csInf ⟨f 0, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; positivity)
  have hfx₀ : f x₀ = 2 := by
    dsimp only [f]; rw [show ‖x₀‖ = 2 * ‖e₀‖ by simp [x₀, norm_smul], he₀_norm]; norm_num
  have hgap : f x₀ - sInf (Set.range f) ≤ 2 := by linarith
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_fst.add (Measurable.ite (measurable_snd (MeasurableSet.singleton true))
      measurable_const measurable_const)
  have hg_ne : ∀ z : Bool, g x₀ z ≠ gradient f x₀ := fun z hEq ↦ by
    rw [gradient_half_norm_sq x₀] at hEq
    have hsub : (if z then e₀ else -e₀) = 0 := by simpa [g] using sub_eq_zero.mpr hEq
    have hn : ‖if z then e₀ else -e₀‖ = 0 := by rw [hsub, norm_zero]
    cases z <;> simp [he₀_norm] at hn
  refine ⟨nsgdFairCoinMeasure, f, g, x₀, isProbabilityMeasure_nsgdFairCoinMeasure,
    hx₀_ne, rfl, hf_smooth, hbdd, hgap, hg_ne, fun p hp₁ hp₂ ↦ ?_⟩
  have horacle : IsPBCMOracle p 1 nsgdFairCoinMeasure f g := by
    refine ⟨hp₁, hp₂, zero_le_one, hg_meas, fun _ ↦ Integrable.of_finite, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [integral_nsgdFairCoinMeasure, gradient_half_norm_sq]
      simp only [g, ↓reduceIte, Bool.false_eq_true]
      module
    · have hpt : ∀ z : Bool, ‖g x z - gradient f x‖ ^ p = 1 := fun z ↦ by
        rw [gradient_half_norm_sq]; cases z <;> simp [g, he₀_norm]
      simp_rw [hpt]; rw [integral_nsgdFairCoinMeasure, Real.one_rpow]; norm_num
  exact ⟨horacle, integral_uniform_norm_gradient_smoothedMiniBatchNSGD_le_six_sevenths
    hf_smooth hbdd hgap horacle (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩

/-- **Sharpness of the unbiasedness hypothesis `∫ z, g x z ∂D = gradient f x`.** If unbiasedness
is omitted while keeping `IsLocalL0L1Smooth`, `BddBelow`, joint measurability, and a bounded
second moment `∫ z, ‖g x z - gradient f x‖ ^ 2 ∂D ≤ σ ^ 2`, Smoothed Mini-Batch Normalized SGD
under its calibrated parameters can be driven away from the stationary point and fail `≤ ε`. -/
theorem exists_biased_oracle_violates_nsgd_stationarity :
    ∃ (D : Measure Bool) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure D ∧
      IsLocalL0L1Smooth 1 0 f ∧
      BddBelow (Set.range f) ∧
      f x₀ - sInf (Set.range f) ≤ 2 ∧
      Measurable (Function.uncurry g) ∧
      (∀ x, Integrable (fun z ↦ ‖g x z - gradient f x‖ ^ (2 : ℝ)) D) ∧
      (∀ x, ∫ z, ‖g x z - gradient f x‖ ^ (2 : ℝ) ∂D ≤ (4 : ℝ) ^ (2 : ℝ)) ∧
      (∃ x, ∫ z, g x z ∂D ≠ gradient f x) ∧
      let ε : ℝ := 1
      let η := nsgdStepsize 1 0 ε
      let b := nsgdBatchSize 2 4 ε
      let T := nsgdHorizon 2 η ε
      ε < (T : ℝ)⁻¹ * ∑ i : Fin T,
        ∫ ω : Fin T → Fin b → Bool,
          ‖gradient f (smoothedMiniBatchNSGDIter g η 0 x₀ ω i.castSucc)‖
          ∂(Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ D) := by
  let : IsProbabilityMeasure nsgdFairCoinMeasure := isProbabilityMeasure_nsgdFairCoinMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let drift : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • e₀
  let g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun x _ ↦ x - drift
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hf_smooth : IsLocalL0L1Smooth 1 0 f := isLocalL0L1Smooth_half_norm_sq
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  have hsInf_nonneg : 0 ≤ sInf (Set.range f) :=
    le_csInf ⟨f 0, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; positivity)
  have hfx₀ : f x₀ = 2 := by
    dsimp only [f]; rw [show ‖x₀‖ = 2 * ‖e₀‖ by simp [x₀, norm_smul], he₀_norm]; norm_num
  have hgap : f x₀ - sInf (Set.range f) ≤ 2 := by linarith
  have hg_meas : Measurable (Function.uncurry g) := measurable_fst.sub measurable_const
  have hmom : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ z, ‖g x z - gradient f x‖ ^ (2 : ℝ) ∂nsgdFairCoinMeasure ≤ (4 : ℝ) ^ (2 : ℝ) := fun x ↦ by
    have hpt : ∀ z : Bool, ‖g x z - gradient f x‖ ^ (2 : ℝ) = 16 := fun _ ↦ by
      rw [gradient_half_norm_sq, show x - drift - x = -drift by abel, norm_neg]
      simp [drift, norm_smul, he₀_norm]; norm_num
    simp_rw [hpt]; rw [integral_nsgdFairCoinMeasure]; norm_num
  have hbiased : ∃ x, ∫ z, g x z ∂nsgdFairCoinMeasure ≠ gradient f x := by
    refine ⟨0, fun hEq ↦ ?_⟩
    rw [integral_nsgdFairCoinMeasure, gradient_half_norm_sq] at hEq
    have hn : ‖(1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 2)) - drift) +
        (1 / 2 : ℝ) • (0 - drift)‖ = 0 := by rw [hEq, norm_zero]
    have hsimp : (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 2)) - drift) +
        (1 / 2 : ℝ) • (0 - drift) = (-4 : ℝ) • e₀ := by dsimp only [drift]; module
    rw [hsimp, norm_smul, he₀_norm] at hn; norm_num at hn
  refine ⟨nsgdFairCoinMeasure, f, g, x₀, isProbabilityMeasure_nsgdFairCoinMeasure,
    hf_smooth, hbdd, hgap, hg_meas, fun _ ↦ Integrable.of_finite, hmom, hbiased, ?_⟩
  dsimp only
  set η := nsgdStepsize 1 0 1
  set b := nsgdBatchSize 2 4 1
  set T := nsgdHorizon 2 η 1
  have hη_eq : η = 1 / 4 := by
    rw [show η = nsgdStepsize 1 0 1 from rfl, nsgdStepsize_def]; norm_num
  have hb_pos : 1 ≤ b := one_le_nsgdBatchSize 2 (by norm_num) (by norm_num)
  have hT_eq : T = 32 := by
    rw [show T = nsgdHorizon 2 η 1 from rfl, nsgdHorizon_def, hη_eq]; norm_num
  have hiter_ge : ∀ (ω : Fin T → Fin b → Bool) (j : Fin (T + 1)),
      ∃ c : ℝ, 2 ≤ c ∧ smoothedMiniBatchNSGDIter g η 0 x₀ ω j = c • e₀ := by
    intro ω j
    induction j using Fin.induction with
    | zero => exact ⟨2, le_rfl, by simp [x₀]⟩
    | succ i ih =>
      obtain ⟨c, hc2, hci⟩ := ih
      rw [smoothedMiniBatchNSGDIter_succ, hci, smoothedMiniBatchNSGDStep_def]
      have hmb : miniBatchGrad g (c • e₀) (ω i) = (c - 4) • e₀ := by
        have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
        rw [miniBatchGrad_def]
        have hsum : (∑ _k : Fin b, g (c • e₀) (ω i _k)) = (b : ℝ) • ((c - 4) • e₀) := by
          have hg_c : ∀ z, g (c • e₀) z = (c - 4) • e₀ := fun _ ↦ by dsimp only [g, drift]; module
          simp_rw [hg_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Nat.cast_smul_eq_nsmul]
        rw [hsum, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
      rw [hmb]
      rcases lt_trichotomy c 4 with hlt | rfl | hgt
      · have hnorm_mb : ‖(c - 4) • e₀‖ = 4 - c := by
          rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_of_neg (by linarith)]; ring
        have hsn : smoothedNormalize 0 ((c - 4) • e₀) = (-1 : ℝ) • e₀ := by
          rw [smoothedNormalize_def, hnorm_mb, add_zero, smul_smul]
          congr 1; field_simp [(by linarith : (4 - c : ℝ) ≠ 0)]; ring
        exact ⟨c + η, by linarith, by rw [hsn]; module⟩
      · exact ⟨4, by norm_num, by simp⟩
      · have hnorm_mb : ‖(c - 4) • e₀‖ = c - 4 := by
          rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_of_pos (by linarith)]
        have hsn : smoothedNormalize 0 ((c - 4) • e₀) = e₀ := by
          rw [smoothedNormalize_def, hnorm_mb, add_zero, smul_smul,
            inv_mul_cancel₀ (by linarith), one_smul]
        exact ⟨c - η, by linarith, by rw [hsn]; module⟩
  have hnorm_ge_two : ∀ (i : Fin T) (ω : Fin T → Fin b → Bool),
      (2 : ℝ) ≤ ‖gradient f (smoothedMiniBatchNSGDIter g η 0 x₀ ω i.castSucc)‖ := fun i ω ↦ by
    obtain ⟨c, hc2, hci⟩ := hiter_ge ω i.castSucc
    rw [gradient_half_norm_sq, hci, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
      abs_of_nonneg (by linarith)]
    exact hc2
  set P_T : Measure (Fin T → Fin b → Bool) :=
    Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin b ↦ nsgdFairCoinMeasure
  have hint_ge_two : ∀ i : Fin T,
      (2 : ℝ) ≤ ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η 0 x₀ ω i.castSucc)‖ ∂P_T :=
    fun i ↦ by
      have hg_int := hf_smooth.integrable_norm_gradient_smoothedMiniBatchNSGDIter
        nsgdFairCoinMeasure hg_meas (by linarith) le_rfl x₀ i.castSucc (b := b)
      calc (2 : ℝ) = ∫ _ω, (2 : ℝ) ∂P_T := by simp [integral_const, probReal_univ]
        _ ≤ ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η 0 x₀ ω i.castSucc)‖ ∂P_T :=
            integral_mono (integrable_const 2) hg_int (hnorm_ge_two i)
  have hsum_ge : (2 : ℝ) * (T : ℝ) ≤
      ∑ i : Fin T, ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η 0 x₀ ω i.castSucc)‖ ∂P_T := by
    calc (2 : ℝ) * (T : ℝ) = ∑ _i : Fin T, (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin T,
            ∫ ω, ‖gradient f (smoothedMiniBatchNSGDIter g η 0 x₀ ω i.castSucc)‖ ∂P_T :=
          Finset.sum_le_sum fun i _ ↦ hint_ge_two i
  have hT_pos : (0 : ℝ) < (T : ℝ) := by rw [hT_eq]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hT_pos.le)
  have hlhs : (T : ℝ)⁻¹ * (2 * (T : ℝ)) = 2 := by field_simp [hT_pos.ne']
  rw [hlhs] at hmul
  linarith

end Witnesses

end Optimization
