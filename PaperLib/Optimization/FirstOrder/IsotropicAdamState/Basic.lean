module

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isotropic Adam, Second-Order Memory Kernels, and Continuous Causal Moments

Foundations for isotropic (scalar second-moment) Adaptive Moment Estimation
(Adam) on real normed and Hilbert spaces, the three-regime second-order damped causal memory
kernel, first- and second-order causal moment convolutions, and continuous-time bias-corrected
adaptive forces.

## Main declarations

- **Isotropic discrete Adam**: `Optimization.IsotropicAdamState`,
  `Optimization.IsotropicAdamState.init`, `Optimization.isotropicFirstMomentHat`,
  `Optimization.isotropicSecondMomentHat`, `Optimization.isotropicAdamStep`,
  `Optimization.isotropicAdamRollout`, and basic invariants
  (`Optimization.isotropicAdamRollout_step`,
  `Optimization.isotropicAdamStep_secondMoment_nonneg`,
  `Optimization.isotropicSecondMomentHat_nonneg`,
  `Optimization.isotropicSecondMomentHat_adamStep_nonneg`,
  `Optimization.isotropicAdamRollout_secondMoment_nonneg`,
  `Optimization.isotropicSecondMomentHat_rollout_nonneg`,
  `Optimization.sqrt_isotropicSecondMomentHat_add_eps_pos`,
  `Optimization.isotropicAdamRollout_of_gradient_zero`,
  `Optimization.isotropicFirstMomentHat_step_init`,
  `Optimization.isotropicSecondMomentHat_step_init`,
  `Optimization.isotropicAdamStep_init_params`,
  `Optimization.norm_isotropicAdamStep_params_sub_eq`,
  `Optimization.norm_isotropicAdamStep_init_params_sub`,
  `Optimization.norm_isotropicAdamStep_init_params_sub_lt`).
- **Damping regimes & second-order kernels**: `Optimization.overdampedKappa`,
  `Optimization.underdampedRho`, `Optimization.underdampedDecayFactor`,
  `Optimization.adamKernel`, `Optimization.adamKernel_nonneg_of_half_le`,
  `Optimization.adamKernelPos`, `Optimization.adamKernelNeg`,
  `Optimization.adamKernelPos_sub_adamKernelNeg`, `Optimization.adamKernelPosInt`,
  `Optimization.adamKernelNegInt`.
- **Kernel densities & continuous causal moments**: `Optimization.momentRate`,
  `Optimization.momentRate_pos`, `Optimization.firstOrderKernel`,
  `Optimization.secondOrderKernel`, `Optimization.adamMoment1`, `Optimization.adamMoment2`,
  `Optimization.firstOrderMoment1`, `Optimization.firstOrderMoment2`, and convolution
  change-of-variables bridges (`Optimization.adamMoment1_eq_sub_conv`,
  `Optimization.adamMoment2_eq_sub_conv`, `Optimization.firstOrderMoment1_eq_sub_conv`,
  `Optimization.firstOrderMoment2_eq_sub_conv`).
- **Continuous bias-correction & adaptive drift**: `Optimization.adamEta`,
  `Optimization.adamEps`, `Optimization.adamNormalizedForce`,
  `Optimization.firstOrderNormalizedForce`, `Optimization.effectiveStep`,
  `Optimization.firstOrderDrift`, `Optimization.firstOrderDrift_eq_neg_eta_smul`.

## References

* Carlos Heredia, *From Adam to Adam-Like Lagrangians: Second-Order Nonlocal Dynamics*,
  arXiv:2602.09101 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Optimization

open MeasureTheory Real

/-! ### 1. Isotropic Discrete Adam State and Iteration -/

/-- State of the isotropic (scalar second-moment) discrete Adam optimizer on a vector space `E`,
tracking step index `k`, parameter vector `θ_k ∈ E`, first-moment vector `m_k ∈ E`, and scalar
global second-moment accumulator `v_k ∈ ℝ`. -/
@[ext]
structure IsotropicAdamState (E : Type*) where
  /-- Number of completed update steps `k ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `θ_k ∈ E`. -/
  params : E
  /-- Exponential moving average `m_k ∈ E` of past gradients. -/
  firstMoment : E
  /-- Scalar exponential moving average `v_k ∈ ℝ` of past squared gradient norms `‖g_k‖^2`. -/
  secondMoment : ℝ

/-- Initial isotropic Adam state at `k = 0` with parameter `θ₀` and zero moment accumulators. -/
@[expose] def IsotropicAdamState.init {E : Type*} [Zero E] (θ₀ : E) : IsotropicAdamState E :=
  ⟨0, θ₀, 0, 0⟩

/-- Unfolding equation for `IsotropicAdamState.init`. -/
theorem IsotropicAdamState.init_def {E : Type*} [Zero E] (θ₀ : E) :
    IsotropicAdamState.init θ₀ = ⟨0, θ₀, 0, 0⟩ := rfl

@[simp, grind =] theorem IsotropicAdamState.init_step {E : Type*} [Zero E] (θ₀ : E) :
    (IsotropicAdamState.init θ₀).step = 0 := rfl

@[simp, grind =] theorem IsotropicAdamState.init_params {E : Type*} [Zero E] (θ₀ : E) :
    (IsotropicAdamState.init θ₀).params = θ₀ := rfl

@[simp, grind =]
theorem IsotropicAdamState.init_firstMoment {E : Type*} [Zero E] (θ₀ : E) :
    (IsotropicAdamState.init θ₀).firstMoment = 0 := rfl

@[simp, grind =]
theorem IsotropicAdamState.init_secondMoment {E : Type*} [Zero E] (θ₀ : E) :
    (IsotropicAdamState.init θ₀).secondMoment = 0 := rfl

/-- Bias-corrected first moment `m̂_k = (1 - β₁^k)⁻¹ • m_k` for isotropic Adam. Meaningful for
`1 ≤ st.step` and `cfg.beta1 ∈ [0, 1)`; at `st.step = 0`, totalized inverse yields `0`. -/
def isotropicFirstMomentHat {E : Type*} [SMul ℝ E] (cfg : AdamParams)
    (st : IsotropicAdamState E) : E :=
  (1 - cfg.beta1 ^ st.step)⁻¹ • st.firstMoment

/-- Unfolding equation for `isotropicFirstMomentHat`. -/
theorem isotropicFirstMomentHat_def {E : Type*} [SMul ℝ E] (cfg : AdamParams)
    (st : IsotropicAdamState E) :
    isotropicFirstMomentHat cfg st = (1 - cfg.beta1 ^ st.step)⁻¹ • st.firstMoment := by rfl

/-- Bias-corrected scalar second moment `v̂_k = v_k / (1 - β₂^k)` for isotropic Adam. Meaningful
for `1 ≤ st.step` and `cfg.beta2 ∈ [0, 1)`; at `st.step = 0`, totalized division yields `0`. -/
def isotropicSecondMomentHat {E : Type*} (cfg : AdamParams) (st : IsotropicAdamState E) : ℝ :=
  st.secondMoment / (1 - cfg.beta2 ^ st.step)

/-- Unfolding equation for `isotropicSecondMomentHat`. -/
theorem isotropicSecondMomentHat_def {E : Type*} (cfg : AdamParams)
    (st : IsotropicAdamState E) :
    isotropicSecondMomentHat cfg st = st.secondMoment / (1 - cfg.beta2 ^ st.step) := by rfl

/-- Single isotropic Adam step on a real normed space `E` under gradient `g_k`: updates
`m_k = β₁ m_{k-1} + (1 - β₁) g_k`, `v_k = β₂ v_{k-1} + (1 - β₂) ‖g_k‖^2`, and
`θ_k = θ_{k-1} - (α / (√v̂_k + ε)) • m̂_k`. -/
def isotropicAdamStep {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (st : IsotropicAdamState E) (g : E) : IsotropicAdamState E :=
  let k := st.step + 1
  let m := cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g
  let v := cfg.beta2 * st.secondMoment + (1 - cfg.beta2) * ‖g‖ ^ 2
  let mHat := (1 - cfg.beta1 ^ k)⁻¹ • m
  let vHat := v / (1 - cfg.beta2 ^ k)
  { step := k
    params := st.params - (cfg.lr / (Real.sqrt vHat + cfg.eps)) • mHat
    firstMoment := m
    secondMoment := v }

/-- Unfolding equation for `isotropicAdamStep`. -/
theorem isotropicAdamStep_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (st : IsotropicAdamState E) (g : E) :
    isotropicAdamStep cfg st g =
      { step := st.step + 1
        params := st.params -
          (cfg.lr / (Real.sqrt ((cfg.beta2 * st.secondMoment + (1 - cfg.beta2) * ‖g‖ ^ 2) /
              (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps)) •
            ((1 - cfg.beta1 ^ (st.step + 1))⁻¹ •
              (cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g))
        firstMoment := cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g
        secondMoment := cfg.beta2 * st.secondMoment + (1 - cfg.beta2) * ‖g‖ ^ 2 } := by rfl

@[simp, grind =]
theorem isotropicAdamStep_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (st : IsotropicAdamState E) (g : E) :
    (isotropicAdamStep cfg st g).step = st.step + 1 := by rfl

@[simp, grind =]
theorem isotropicAdamStep_firstMoment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (st : IsotropicAdamState E) (g : E) :
    (isotropicAdamStep cfg st g).firstMoment =
      cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g := by rfl

@[simp, grind =]
theorem isotropicAdamStep_secondMoment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (st : IsotropicAdamState E) (g : E) :
    (isotropicAdamStep cfg st g).secondMoment =
      cfg.beta2 * st.secondMoment + (1 - cfg.beta2) * ‖g‖ ^ 2 := by rfl

@[simp, grind =]
theorem isotropicAdamStep_params {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (st : IsotropicAdamState E) (g : E) :
    (isotropicAdamStep cfg st g).params =
      st.params -
        (cfg.lr / (Real.sqrt ((cfg.beta2 * st.secondMoment + (1 - cfg.beta2) * ‖g‖ ^ 2) /
            (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps)) •
          ((1 - cfg.beta1 ^ (st.step + 1))⁻¹ •
            (cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g)) := by rfl

/-- Parameter update of `isotropicAdamStep` expressed via `isotropicFirstMomentHat` and
`isotropicSecondMomentHat` of the post-step state. -/
theorem isotropicAdamStep_params_eq_hat {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (st : IsotropicAdamState E) (g : E) :
    (isotropicAdamStep cfg st g).params =
      st.params -
        (cfg.lr / (Real.sqrt (isotropicSecondMomentHat cfg (isotropicAdamStep cfg st g)) +
            cfg.eps)) •
          isotropicFirstMomentHat cfg (isotropicAdamStep cfg st g) := by rfl

/-- Closed-loop isotropic Adam rollout minimizing `f : E → ℝ` on a real Hilbert space `E` via
`g_{k+1} = gradient f θ_k`. -/
@[expose] def isotropicAdamRollout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ₀ : E) : ℕ → IsotropicAdamState E
  | 0 => IsotropicAdamState.init θ₀
  | k + 1 =>
    let st := isotropicAdamRollout cfg f θ₀ k
    isotropicAdamStep cfg st (gradient f st.params)

@[simp, grind =]
theorem isotropicAdamRollout_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ₀ : E) :
    isotropicAdamRollout cfg f θ₀ 0 = IsotropicAdamState.init θ₀ := rfl

@[simp, grind =]
theorem isotropicAdamRollout_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ₀ : E) (k : ℕ) :
    isotropicAdamRollout cfg f θ₀ (k + 1) =
      isotropicAdamStep cfg (isotropicAdamRollout cfg f θ₀ k)
        (gradient f (isotropicAdamRollout cfg f θ₀ k).params) := rfl

@[simp, grind =]
theorem isotropicAdamRollout_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ₀ : E) (k : ℕ) :
    (isotropicAdamRollout cfg f θ₀ k).step = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-! ### 2. Discrete Isotropic Adam Invariants and First-Step Exactness -/

/-- Single-step preservation of scalar second-moment nonnegativity when `β₂ ∈ [0, 1]`. -/
theorem isotropicAdamStep_secondMoment_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (cfg : AdamParams) (st : IsotropicAdamState E) (g : E)
    (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment) :
    0 ≤ (isotropicAdamStep cfg st g).secondMoment := by
  rw [isotropicAdamStep_secondMoment]
  exact add_nonneg (mul_nonneg hβ0 hv) (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg _))

/-- Nonnegativity of `v̂` when `β₂ ∈ [0, 1)`, `st.step ≠ 0`, and `0 ≤ st.secondMoment`. -/
theorem isotropicSecondMomentHat_nonneg {E : Type*} (cfg : AdamParams)
    (st : IsotropicAdamState E) (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 < 1)
    (hk : st.step ≠ 0) (hv : 0 ≤ st.secondMoment) :
    0 ≤ isotropicSecondMomentHat cfg st := by
  rw [isotropicSecondMomentHat_def]
  exact div_nonneg hv (sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 hk)).le

/-- Nonnegativity of `v̂` after `isotropicAdamStep` when `β₂ ∈ [0, 1)` and `0 ≤ st.secondMoment`. -/
theorem isotropicSecondMomentHat_adamStep_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (cfg : AdamParams) (st : IsotropicAdamState E) (g : E)
    (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 < 1) (hv : 0 ≤ st.secondMoment) :
    0 ≤ isotropicSecondMomentHat cfg (isotropicAdamStep cfg st g) :=
  isotropicSecondMomentHat_nonneg cfg _ hβ0 hβ1 (Nat.succ_ne_zero _)
    (isotropicAdamStep_secondMoment_nonneg cfg st g hβ0 hβ1.le hv)

/-- Every isotropic Adam rollout iterate has nonnegative second moment when `β₂ ∈ [0, 1]`. -/
theorem isotropicAdamRollout_secondMoment_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {cfg : AdamParams} (f : E → ℝ) (θ₀ : E) (k : ℕ)
    (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 ≤ 1) :
    0 ≤ (isotropicAdamRollout cfg f θ₀ k).secondMoment := by
  induction k with
  | zero => simp
  | succ k ih => exact isotropicAdamStep_secondMoment_nonneg cfg _ _ hβ0 hβ1 ih

/-- Nonnegativity of `isotropicSecondMomentHat` along an isotropic Adam rollout for `k ≠ 0`. -/
theorem isotropicSecondMomentHat_rollout_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {cfg : AdamParams} (f : E → ℝ) (θ₀ : E) {k : ℕ}
    (hcfg : cfg.IsAdmissible) (hk : k ≠ 0) :
    0 ≤ isotropicSecondMomentHat cfg (isotropicAdamRollout cfg f θ₀ k) := by
  rw [isotropicSecondMomentHat_def, isotropicAdamRollout_step]
  exact div_nonneg
    (isotropicAdamRollout_secondMoment_nonneg f θ₀ k hcfg.beta2_nonneg hcfg.beta2_lt_one.le)
    (one_sub_beta2_pow_pos hcfg hk).le

/-- Strict positivity of `√v̂ + ε` whenever `0 < ε`. -/
theorem sqrt_isotropicSecondMomentHat_add_eps_pos {E : Type*} (cfg : AdamParams)
    (st : IsotropicAdamState E) (heps : 0 < cfg.eps) :
    0 < Real.sqrt (isotropicSecondMomentHat cfg st) + cfg.eps :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps

/-- Stationarity of the closed-loop isotropic Adam rollout at a critical point `gradient f θ₀ = 0`.
-/
theorem isotropicAdamRollout_of_gradient_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ₀ : E)
    (hg : gradient f θ₀ = 0) (k : ℕ) :
    isotropicAdamRollout cfg f θ₀ k = ⟨k, θ₀, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [isotropicAdamRollout_succ, ih]; ext <;> simp [isotropicAdamStep_def, hg]

/-- Exact first-step cancellation of bias correction for the isotropic first moment (`β₁ ≠ 1`). -/
theorem isotropicFirstMomentHat_step_init {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (θ₀ g : E) (hβ1 : cfg.beta1 ≠ 1) :
    isotropicFirstMomentHat cfg (isotropicAdamStep cfg (IsotropicAdamState.init θ₀) g) = g := by
  have hne : 1 - cfg.beta1 ≠ 0 := sub_ne_zero.mpr hβ1.symm
  simp only [isotropicFirstMomentHat_def, isotropicAdamStep_firstMoment, isotropicAdamStep_step,
    IsotropicAdamState.init_step, IsotropicAdamState.init_firstMoment, smul_zero, zero_add,
    pow_one, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Exact first-step cancellation of bias correction for the isotropic second moment (`β₂ ≠ 1`). -/
theorem isotropicSecondMomentHat_step_init {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (θ₀ g : E) (hβ2 : cfg.beta2 ≠ 1) :
    isotropicSecondMomentHat cfg (isotropicAdamStep cfg (IsotropicAdamState.init θ₀) g) =
      ‖g‖ ^ 2 := by
  have hne : 1 - cfg.beta2 ≠ 0 := sub_ne_zero.mpr hβ2.symm
  simp only [isotropicSecondMomentHat_def, isotropicAdamStep_secondMoment, isotropicAdamStep_step,
    IsotropicAdamState.init_step, IsotropicAdamState.init_secondMoment, mul_zero, zero_add,
    pow_one]
  field_simp [hne]

/-- Exact first-step parameter update from `IsotropicAdamState.init θ₀` (`β₁ ≠ 1`, `β₂ ≠ 1`). -/
theorem isotropicAdamStep_init_params {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : AdamParams) (θ₀ g : E) (hβ1 : cfg.beta1 ≠ 1) (hβ2 : cfg.beta2 ≠ 1) :
    (isotropicAdamStep cfg (IsotropicAdamState.init θ₀) g).params =
      θ₀ - (cfg.lr / (‖g‖ + cfg.eps)) • g := by
  rw [isotropicAdamStep_params_eq_hat, IsotropicAdamState.init_params,
    isotropicFirstMomentHat_step_init cfg θ₀ g hβ1,
    isotropicSecondMomentHat_step_init cfg θ₀ g hβ2, Real.sqrt_sq (norm_nonneg g)]

/-- Exact norm of a single isotropic Adam parameter update when `0 ≤ α` and `0 < ε`. -/
theorem norm_isotropicAdamStep_params_sub_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (cfg : AdamParams) (st : IsotropicAdamState E) (g : E)
    (hlr : 0 ≤ cfg.lr) (heps : 0 < cfg.eps) :
    ‖(isotropicAdamStep cfg st g).params - st.params‖ =
      cfg.lr * ‖isotropicFirstMomentHat cfg (isotropicAdamStep cfg st g)‖ /
        (Real.sqrt (isotropicSecondMomentHat cfg (isotropicAdamStep cfg st g)) + cfg.eps) := by
  have hden := sqrt_isotropicSecondMomentHat_add_eps_pos cfg (isotropicAdamStep cfg st g) heps
  rw [isotropicAdamStep_params_eq_hat, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hlr hden.le), div_mul_eq_mul_div]

/-- Exact first-step displacement norm `‖θ₁ - θ₀‖ = α * ‖g‖ / (‖g‖ + ε)` under admissibility. -/
theorem norm_isotropicAdamStep_init_params_sub {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (cfg : AdamParams) (θ₀ g : E) (hcfg : cfg.IsAdmissible) :
    ‖(isotropicAdamStep cfg (IsotropicAdamState.init θ₀) g).params - θ₀‖ =
      cfg.lr * ‖g‖ / (‖g‖ + cfg.eps) := by
  have hden : 0 < ‖g‖ + cfg.eps := add_pos_of_nonneg_of_pos (norm_nonneg g) hcfg.eps_pos
  rw [isotropicAdamStep_init_params cfg θ₀ g hcfg.beta1_lt_one.ne hcfg.beta2_lt_one.ne,
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hcfg.lr_pos.le hden.le), div_mul_eq_mul_div]

/-- Strict first-step displacement norm bound `‖θ₁ - θ₀‖ < α` under admissibility. -/
theorem norm_isotropicAdamStep_init_params_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (cfg : AdamParams) (θ₀ g : E) (hcfg : cfg.IsAdmissible) :
    ‖(isotropicAdamStep cfg (IsotropicAdamState.init θ₀) g).params - θ₀‖ < cfg.lr := by
  rw [norm_isotropicAdamStep_init_params_sub cfg θ₀ g hcfg,
    div_lt_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg g) hcfg.eps_pos)]
  nlinarith [hcfg.lr_pos, hcfg.eps_pos]

/-! ### 3. Damping Regimes and Second-Order Memory Kernels -/

/-- Overdamped radical parameter `κ_β = √(2β - 1)` for `β > 1/2`. -/
@[expose] def overdampedKappa (β : ℝ) : ℝ :=
  Real.sqrt (2 * β - 1)

/-- Unfolding equation for `overdampedKappa`. -/
theorem overdampedKappa_def (β : ℝ) : overdampedKappa β = Real.sqrt (2 * β - 1) := rfl

/-- Underdamped oscillation parameter `ρ_β = √(1 - 2β)` for `β < 1/2`. -/
@[expose] def underdampedRho (β : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * β)

/-- Unfolding equation for `underdampedRho`. -/
theorem underdampedRho_def (β : ℝ) : underdampedRho β = Real.sqrt (1 - 2 * β) := rfl

/-- Half-period exponential decay factor `q_β = exp(-π / ρ_β)` in the underdamped regime
`β < 1 / 2`. -/
@[expose] def underdampedDecayFactor (β : ℝ) : ℝ :=
  Real.exp (-Real.pi / underdampedRho β)

/-- Unfolding equation for `underdampedDecayFactor`. -/
theorem underdampedDecayFactor_def (β : ℝ) :
    underdampedDecayFactor β = Real.exp (-Real.pi / underdampedRho β) := rfl

/-- Second-order damped memory kernel `K_β(s)` with step scale `α > 0` and decay parameter `β`:
- Critically damped (`β = 1/2`): `(2 * s / α) * exp(-s / α)`
- Overdamped (`β > 1/2`): `(2 / κ_β) * exp(-s / α) * sinh(κ_β * s / α)`
- Underdamped (`β < 1/2`): `(2 / ρ_β) * exp(-s / α) * sin(ρ_β * s / α)`. -/
def adamKernel (α β s : ℝ) : ℝ :=
  if β = 1 / 2 then
    (2 * s / α) * Real.exp (-s / α)
  else if 1 / 2 < β then
    (2 / overdampedKappa β) * Real.exp (-s / α) * Real.sinh (overdampedKappa β * s / α)
  else
    (2 / underdampedRho β) * Real.exp (-s / α) * Real.sin (underdampedRho β * s / α)

/-- Unfolding equation for `adamKernel`. -/
theorem adamKernel_def (α β s : ℝ) :
    adamKernel α β s =
      if β = 1 / 2 then
        (2 * s / α) * Real.exp (-s / α)
      else if 1 / 2 < β then
        (2 / overdampedKappa β) * Real.exp (-s / α) * Real.sinh (overdampedKappa β * s / α)
      else
        (2 / underdampedRho β) * Real.exp (-s / α) * Real.sin (underdampedRho β * s / α) := by rfl

/-- Critically damped formula `K_{2⁻¹}(s) = (2 * s / α) * exp(-s / α)` (`simp` normal form). -/
@[simp, grind =]
theorem adamKernel_inv_two (α s : ℝ) :
    adamKernel α (2⁻¹ : ℝ) s = (2 * s / α) * Real.exp (-s / α) := by
  rw [adamKernel_def]
  split_ifs with h
  · rfl
  · norm_num at h
  · norm_num at h

/-- Critically damped formula `K_{1/2}(s) = (2 * s / α) * exp(-s / α)`. -/
theorem adamKernel_one_half (α s : ℝ) :
    adamKernel α (1 / 2) s = (2 * s / α) * Real.exp (-s / α) := by
  simp

/-- Overdamped formula `K_β(s) = (2 / κ_β) * exp(-s / α) * sinh(κ_β * s / α)` for `1/2 < β`. -/
theorem adamKernel_of_gt_half {α β : ℝ} (hβ : 1 / 2 < β) (s : ℝ) :
    adamKernel α β s =
      (2 / overdampedKappa β) * Real.exp (-s / α) * Real.sinh (overdampedKappa β * s / α) := by
  rw [adamKernel_def]
  split_ifs with h1
  · linarith
  · rfl

/-- Underdamped formula `K_β(s) = (2 / ρ_β) * exp(-s / α) * sin(ρ_β * s / α)` for `β < 1/2`. -/
theorem adamKernel_of_lt_half {α β : ℝ} (hβ : β < 1 / 2) (s : ℝ) :
    adamKernel α β s =
      (2 / underdampedRho β) * Real.exp (-s / α) * Real.sin (underdampedRho β * s / α) := by
  rw [adamKernel_def]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

@[simp, grind =]
theorem adamKernel_zero (α β : ℝ) : adamKernel α β 0 = 0 := by
  rw [adamKernel_def]
  split_ifs <;> simp

/-- Nonnegativity of `adamKernel α β s` on `s ≥ 0` in the critically damped and overdamped regimes
(`1 / 2 ≤ β`, `0 < α`). -/
theorem adamKernel_nonneg_of_half_le {α β s : ℝ} (hα : 0 < α) (hβ : 1 / 2 ≤ β) (hs : 0 ≤ s) :
    0 ≤ adamKernel α β s := by
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · rw [adamKernel_one_half]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs) hα.le) (Real.exp_pos _).le
  · rw [adamKernel_of_gt_half hgt]
    have hκ : 0 < overdampedKappa β := Real.sqrt_pos.mpr (by linarith)
    have harg : 0 ≤ overdampedKappa β * s / α := div_nonneg (mul_nonneg hκ.le hs) hα.le
    have hsinh : 0 ≤ Real.sinh (overdampedKappa β * s / α) := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-(overdampedKappa β * s / α)) ≤ Real.exp (overdampedKappa β * s / α) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hκ.le) (Real.exp_pos _).le) hsinh

/-- Positive part `K_+(s) = max(K_β(s), 0)` of the second-order memory kernel. -/
def adamKernelPos (α β s : ℝ) : ℝ :=
  max (adamKernel α β s) 0

/-- Unfolding equation for `adamKernelPos`. -/
theorem adamKernelPos_def (α β s : ℝ) : adamKernelPos α β s = max (adamKernel α β s) 0 := by rfl

/-- Negative part `K_-(s) = max(-K_β(s), 0)` of the second-order memory kernel. -/
def adamKernelNeg (α β s : ℝ) : ℝ :=
  max (-adamKernel α β s) 0

/-- Unfolding equation for `adamKernelNeg`. -/
theorem adamKernelNeg_def (α β s : ℝ) : adamKernelNeg α β s = max (-adamKernel α β s) 0 := by rfl

/-- Pointwise nonnegativity of `K_+(s)`. -/
theorem adamKernelPos_nonneg (α β s : ℝ) : 0 ≤ adamKernelPos α β s := by
  rw [adamKernelPos_def]; exact le_max_right _ _

/-- Pointwise nonnegativity of `K_-(s)`. -/
theorem adamKernelNeg_nonneg (α β s : ℝ) : 0 ≤ adamKernelNeg α β s := by
  rw [adamKernelNeg_def]; exact le_max_right _ _

/-- Signed decomposition `K_+(s) - K_-(s) = K_β(s)`. -/
theorem adamKernelPos_sub_adamKernelNeg (α β s : ℝ) :
    adamKernelPos α β s - adamKernelNeg α β s = adamKernel α β s := by
  rw [adamKernelPos_def, adamKernelNeg_def]
  rcases le_total 0 (adamKernel α β s) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Truncated positive kernel integral `A_+(t) = ∫ s in 0..t, K_+(s)`. -/
def adamKernelPosInt (α β t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, adamKernelPos α β s

/-- Unfolding equation for `adamKernelPosInt`. -/
theorem adamKernelPosInt_def (α β t : ℝ) :
    adamKernelPosInt α β t = ∫ s in (0 : ℝ)..t, adamKernelPos α β s := by rfl

/-- Truncated negative kernel integral `A_-(t) = ∫ s in 0..t, K_-(s)`. -/
def adamKernelNegInt (α β t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, adamKernelNeg α β s

/-- Unfolding equation for `adamKernelNegInt`. -/
theorem adamKernelNegInt_def (α β t : ℝ) :
    adamKernelNegInt α β t = ∫ s in (0 : ℝ)..t, adamKernelNeg α β s := by rfl

/-! ### 4. Continuous Kernel Densities and Causal Moment Convolutions -/

/-- Exponential relaxation rate `λ = (1 - β) / α` associated with decay factor `β` and step size
`α`. -/
@[expose] def momentRate (α β : ℝ) : ℝ :=
  (1 - β) / α

/-- Unfolding equation for `momentRate`. -/
theorem momentRate_def (α β : ℝ) : momentRate α β = (1 - β) / α := rfl

/-- Strict positivity of `momentRate α β` when `0 < α` and `β < 1`. -/
theorem momentRate_pos {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : 0 < momentRate α β :=
  div_pos (sub_pos.mpr hβ) hα

/-- First-order nonlocal exponential kernel density `H^{(1)}(τ) = ((1 - β) / α) * exp(-λ τ)`. -/
@[expose] def firstOrderKernel (α β τ : ℝ) : ℝ :=
  momentRate α β * Real.exp (-momentRate α β * τ)

/-- Unfolding equation for `firstOrderKernel`. -/
theorem firstOrderKernel_def (α β τ : ℝ) :
    firstOrderKernel α β τ = momentRate α β * Real.exp (-momentRate α β * τ) := rfl

/-- Second-order nonlocal kernel density `H^{(2)}(τ) = ((1 - β) / α) * K_β(τ)`. -/
@[expose] def secondOrderKernel (α β τ : ℝ) : ℝ :=
  momentRate α β * adamKernel α β τ

/-- Unfolding equation for `secondOrderKernel`. -/
theorem secondOrderKernel_def (α β τ : ℝ) :
    secondOrderKernel α β τ = momentRate α β * adamKernel α β τ := rfl

/-- Continuous second-order first moment
`m(θ, t) = ((1 - β₁) / α) ∫_0^t K_{β₁}(t - τ) ∇f(θ(τ)) dτ` on a real Hilbert space `E`. -/
def adamMoment1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : E :=
  momentRate cfg.lr cfg.beta1 •
    ∫ τ in (0 : ℝ)..t, adamKernel cfg.lr cfg.beta1 (t - τ) • gradient f (θ τ)

/-- Unfolding equation for `adamMoment1`. -/
theorem adamMoment1_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    adamMoment1 cfg f θ t =
      momentRate cfg.lr cfg.beta1 •
        ∫ τ in (0 : ℝ)..t, adamKernel cfg.lr cfg.beta1 (t - τ) • gradient f (θ τ) := by rfl

/-- Continuous second-order scalar second moment
`v(θ, t) = ((1 - β₂) / α) ∫_0^t K_{β₂}(t - τ) ‖∇f(θ(τ))‖^2 dτ` on a real Hilbert space `E`. -/
def adamMoment2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : ℝ :=
  momentRate cfg.lr cfg.beta2 *
    ∫ τ in (0 : ℝ)..t, adamKernel cfg.lr cfg.beta2 (t - τ) * ‖gradient f (θ τ)‖ ^ 2

/-- Unfolding equation for `adamMoment2`. -/
theorem adamMoment2_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    adamMoment2 cfg f θ t =
      momentRate cfg.lr cfg.beta2 *
        ∫ τ in (0 : ℝ)..t, adamKernel cfg.lr cfg.beta2 (t - τ) * ‖gradient f (θ τ)‖ ^ 2 := by rfl

/-- First-order nonlocal first moment `M₁(t) = ∫_0^t H^{(1)}_1(t - τ) ∇f(θ(τ)) dτ` on `E`. -/
def firstOrderMoment1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : E :=
  ∫ τ in (0 : ℝ)..t, firstOrderKernel cfg.lr cfg.beta1 (t - τ) • gradient f (θ τ)

/-- Unfolding equation for `firstOrderMoment1`. -/
theorem firstOrderMoment1_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    firstOrderMoment1 cfg f θ t =
      ∫ τ in (0 : ℝ)..t, firstOrderKernel cfg.lr cfg.beta1 (t - τ) • gradient f (θ τ) := by rfl

/-- First-order nonlocal second moment `M₂(t) = ∫_0^t H^{(1)}_2(t - τ) ‖∇f(θ(τ))‖^2 dτ` on `E`.
-/
def firstOrderMoment2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, firstOrderKernel cfg.lr cfg.beta2 (t - τ) * ‖gradient f (θ τ)‖ ^ 2

/-- Unfolding equation for `firstOrderMoment2`. -/
theorem firstOrderMoment2_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    firstOrderMoment2 cfg f θ t =
      ∫ τ in (0 : ℝ)..t, firstOrderKernel cfg.lr cfg.beta2 (t - τ) * ‖gradient f (θ τ)‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem adamMoment1_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) :
    adamMoment1 cfg f θ 0 = 0 := by
  simp [adamMoment1_def]

@[simp, grind =]
theorem adamMoment2_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) :
    adamMoment2 cfg f θ 0 = 0 := by
  simp [adamMoment2_def]

@[simp, grind =]
theorem firstOrderMoment1_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) :
    firstOrderMoment1 cfg f θ 0 = 0 := by
  simp [firstOrderMoment1_def]

@[simp, grind =]
theorem firstOrderMoment2_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) :
    firstOrderMoment2 cfg f θ 0 = 0 := by
  simp [firstOrderMoment2_def]

/-- Change-of-variables identity `m^{(2)}(t) = ∫_0^t H^{(2)}_1(τ) ∇f(θ(t - τ)) dτ` for
`adamMoment1`. -/
theorem adamMoment1_eq_sub_conv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    adamMoment1 cfg f θ t =
      ∫ τ in (0 : ℝ)..t, secondOrderKernel cfg.lr cfg.beta1 τ • gradient f (θ (t - τ)) := by
  rw [adamMoment1_def, ← intervalIntegral.integral_smul]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u ↦ secondOrderKernel cfg.lr cfg.beta1 (t - u) • gradient f (θ u)) t
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  rw [h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [secondOrderKernel_def, mul_smul]

/-- Change-of-variables identity `v^{(2)}(t) = ∫_0^t H^{(2)}_2(τ) ‖∇f(θ(t - τ))‖^2 dτ` for
`adamMoment2`. -/
theorem adamMoment2_eq_sub_conv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    adamMoment2 cfg f θ t =
      ∫ τ in (0 : ℝ)..t, secondOrderKernel cfg.lr cfg.beta2 τ * ‖gradient f (θ (t - τ))‖ ^ 2 := by
  rw [adamMoment2_def, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u ↦ secondOrderKernel cfg.lr cfg.beta2 (t - u) * ‖gradient f (θ u)‖ ^ 2) t
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  rw [h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [secondOrderKernel_def, mul_assoc]

/-- Change-of-variables identity `M₁(t) = ∫_0^t H^{(1)}_1(τ) ∇f(θ(t - τ)) dτ` for
`firstOrderMoment1`. -/
theorem firstOrderMoment1_eq_sub_conv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    firstOrderMoment1 cfg f θ t =
      ∫ τ in (0 : ℝ)..t, firstOrderKernel cfg.lr cfg.beta1 τ • gradient f (θ (t - τ)) := by
  rw [firstOrderMoment1_def]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u ↦ firstOrderKernel cfg.lr cfg.beta1 (t - u) • gradient f (θ u)) t
  simpa only [sub_zero, sub_self, sub_sub_cancel] using h.symm

/-- Change-of-variables identity `M₂(t) = ∫_0^t H^{(1)}_2(τ) ‖∇f(θ(t - τ))‖^2 dτ` for
`firstOrderMoment2`. -/
theorem firstOrderMoment2_eq_sub_conv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    firstOrderMoment2 cfg f θ t =
      ∫ τ in (0 : ℝ)..t, firstOrderKernel cfg.lr cfg.beta2 τ * ‖gradient f (θ (t - τ))‖ ^ 2 := by
  rw [firstOrderMoment2_def]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u ↦ firstOrderKernel cfg.lr cfg.beta2 (t - u) * ‖gradient f (θ u)‖ ^ 2) t
  simpa only [sub_zero, sub_self, sub_sub_cancel] using h.symm

/-! ### 5. Continuous Bias-Correction, Normalized Adaptive Forces, and First-Order Drift -/

/-- Continuous bias-correction factor `η(t) = √(1 - β₂^{t/α}) / (1 - β₁^{t/α})` for `t > 0`. -/
@[expose] def adamEta (cfg : AdamParams) (t : ℝ) : ℝ :=
  Real.sqrt (1 - cfg.beta2 ^ (t / cfg.lr)) / (1 - cfg.beta1 ^ (t / cfg.lr))

/-- Unfolding equation for `adamEta`. -/
theorem adamEta_def (cfg : AdamParams) (t : ℝ) :
    adamEta cfg t =
      Real.sqrt (1 - cfg.beta2 ^ (t / cfg.lr)) / (1 - cfg.beta1 ^ (t / cfg.lr)) := rfl

/-- Continuous stabilizer `ε(t) = ε * √(1 - β₂^{t/α})`. -/
@[expose] def adamEps (cfg : AdamParams) (t : ℝ) : ℝ :=
  cfg.eps * Real.sqrt (1 - cfg.beta2 ^ (t / cfg.lr))

/-- Unfolding equation for `adamEps`. -/
theorem adamEps_def (cfg : AdamParams) (t : ℝ) :
    adamEps cfg t = cfg.eps * Real.sqrt (1 - cfg.beta2 ^ (t / cfg.lr)) := rfl

/-- Second-order normalized moment vector `T(θ, t) = m(θ, t) / (√v(θ, t) + ε(t))`. -/
def adamNormalizedForce {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : E :=
  (Real.sqrt (adamMoment2 cfg f θ t) + adamEps cfg t)⁻¹ • adamMoment1 cfg f θ t

/-- Unfolding equation for `adamNormalizedForce`. -/
theorem adamNormalizedForce_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    adamNormalizedForce cfg f θ t =
      (Real.sqrt (adamMoment2 cfg f θ t) + adamEps cfg t)⁻¹ • adamMoment1 cfg f θ t := by rfl

/-- First-order normalized moment vector `M₁(t) / (√M₂(t) + ε(t))`. -/
def firstOrderNormalizedForce {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : E :=
  (Real.sqrt (firstOrderMoment2 cfg f θ t) + adamEps cfg t)⁻¹ • firstOrderMoment1 cfg f θ t

/-- Unfolding equation for `firstOrderNormalizedForce`. -/
theorem firstOrderNormalizedForce_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    firstOrderNormalizedForce cfg f θ t =
      (Real.sqrt (firstOrderMoment2 cfg f θ t) + adamEps cfg t)⁻¹ •
        firstOrderMoment1 cfg f θ t := by rfl

/-- Effective adaptive scalar step `μ(t) = η(t) / (√M₂(t) + ε(t))`. -/
def effectiveStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : ℝ :=
  adamEta cfg t / (Real.sqrt (firstOrderMoment2 cfg f θ t) + adamEps cfg t)

/-- Unfolding equation for `effectiveStep`. -/
theorem effectiveStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    effectiveStep cfg f θ t =
      adamEta cfg t / (Real.sqrt (firstOrderMoment2 cfg f θ t) + adamEps cfg t) := by rfl

/-- First-order nonlocal Adam drift `F(t) = -μ(t) • M₁(t)`. -/
def firstOrderDrift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) : E :=
  -(effectiveStep cfg f θ t • firstOrderMoment1 cfg f θ t)

/-- Unfolding equation for `firstOrderDrift`. -/
theorem firstOrderDrift_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    firstOrderDrift cfg f θ t = -(effectiveStep cfg f θ t • firstOrderMoment1 cfg f θ t) := by rfl

/-- Equivalence between `firstOrderDrift` and `-η(t) • firstOrderNormalizedForce`. -/
theorem firstOrderDrift_eq_neg_eta_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (cfg : AdamParams) (f : E → ℝ) (θ : ℝ → E) (t : ℝ) :
    firstOrderDrift cfg f θ t = -(adamEta cfg t • firstOrderNormalizedForce cfg f θ t) := by
  rw [firstOrderDrift_def, effectiveStep_def, firstOrderNormalizedForce_def, smul_smul,
    div_eq_mul_inv]

end Optimization
