module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Adaptive Moment Estimation (Adam)

Deterministic formalization of the Kingma–Ba (2015) Adaptive Moment Estimation (Adam) first-order
optimization algorithm on an arbitrary coordinate index type `ι : Type*`. Updates, bias-corrected
moments, and trajectories act directly on `ι → ℝ` with no wrapper types or finiteness assumptions.

## Main declarations

- **Hyperparameters & state**: `Optimization.AdamParams`, `Optimization.AdamParams.IsAdmissible`,
  `Optimization.adamDefaultParams`, `Optimization.adamDefaultParams_isAdmissible`,
  `Optimization.AdamState`, `Optimization.AdamState.init`.
- **Single step & rollouts**: `Optimization.adamFirstMomentHat`,
  `Optimization.adamSecondMomentHat`, `Optimization.adamStep`,
  `Optimization.adamStep_params_eq_hat`, `Optimization.adamRollout`,
  `Optimization.adamRollout_step`, `Optimization.adamRollout_add`, `Optimization.adamFeedback`,
  `Optimization.adamFeedback_step`.
- **Positivity & nonnegativity invariants**: `Optimization.one_sub_beta1_pow_pos`,
  `Optimization.one_sub_beta2_pow_pos`, `Optimization.one_sub_beta1_pow_succ_pos`,
  `Optimization.one_sub_beta2_pow_succ_pos`, `Optimization.adamStep_secondMoment_nonneg`,
  `Optimization.adamSecondMomentHat_nonneg`, `Optimization.adamSecondMomentHat_adamStep_nonneg`,
  `Optimization.adamRollout_secondMoment_nonneg`,
  `Optimization.adamRollout_init_secondMoment_nonneg`,
  `Optimization.adamSecondMomentHat_rollout_init_nonneg`,
  `Optimization.adamFeedback_secondMoment_nonneg`,
  `Optimization.sqrt_adamSecondMomentHat_add_eps_pos`.
- **Stationarity & constant-gradient exactness**: `Optimization.adamStep_firstMoment_of_zero`,
  `Optimization.adamStep_secondMoment_of_zero`, `Optimization.adamStep_params_of_zero`,
  `Optimization.adamFeedback_of_grad_zero`, `Optimization.adamRollout_init_firstMoment_const`,
  `Optimization.adamRollout_init_secondMoment_const`,
  `Optimization.adamFirstMomentHat_rollout_init_const`,
  `Optimization.adamSecondMomentHat_rollout_init_const`.
- **Step bounds, bounded-gradient envelope & first-step exactness**:
  `Optimization.abs_adamStep_params_sub_eq`, `Optimization.abs_adamStep_params_sub_le`,
  `Optimization.abs_adamRollout_init_firstMoment_le`,
  `Optimization.abs_adamFirstMomentHat_rollout_init_le`,
  `Optimization.abs_adamRollout_init_step_le_of_bounded`,
  `Optimization.adamFirstMomentHat_step_init`, `Optimization.adamSecondMomentHat_step_init`,
  `Optimization.adamStep_init_params`, `Optimization.abs_adamStep_init_params_sub`,
  `Optimization.abs_adamStep_init_params_sub_lt`.
- **Equal-decay (`β₁ = β₂`) Cauchy–Schwarz invariant & drift**:
  `Optimization.adamStep_firstMoment_sq_le_of_beta_eq`,
  `Optimization.adamRollout_init_firstMoment_sq_le_of_beta_eq`,
  `Optimization.adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq`,
  `Optimization.abs_adamFirstMomentHat_le_sqrt_secondMomentHat_of_beta_eq`,
  `Optimization.abs_adamRollout_init_step_lt_lr_of_beta_eq`,
  `Optimization.abs_adamRollout_init_params_sub_le_of_beta_eq`,
  `Optimization.abs_adamRollout_init_params_sub_lt_of_beta_eq`.
- **Witnesses (`Fin 2 → ℝ`)**: `Optimization.exists_adamParams_isAdmissible`,
  `Optimization.not_isAdmissible_lr_zero`, `Optimization.not_isAdmissible_beta1_one`,
  `Optimization.exists_adamParams_not_isAdmissible`,
  `Optimization.adamStep_default_fin2_nontrivial`,
  `Optimization.exists_adamRollout_step_gt_lr_of_beta_ne`.

## References

* Mingxing Weng, Zhiping Mao, Jie Shen, *Deep collocation method: A framework for solving PDEs
  using neural networks with error control*, arXiv:2502.17203 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Hyperparameters and admissibility -/

/-- Hyperparameters of the Adam optimizer: learning rate `lr` (`α`), exponential decay rates
`beta1` (`β₁`) and `beta2` (`β₂`), and denominator stabilization constant `eps` (`ε`). -/
@[ext]
structure AdamParams where
  /-- Step size (learning rate) `α`. -/
  lr : ℝ
  /-- Exponential decay rate `β₁` for the first moment estimate. -/
  beta1 : ℝ
  /-- Exponential decay rate `β₂` for the second moment estimate. -/
  beta2 : ℝ
  /-- Denominator stabilization offset `ε`. -/
  eps : ℝ

/-- Admissibility condition for Adam hyperparameters: `α > 0`, `β₁, β₂ ∈ [0, 1)`, and `ε > 0`.
Guarantees strict positivity of `1 - β₁ ^ t`, `1 - β₂ ^ t` (`t ≥ 1`), and `√v̂ + ε`. -/
def AdamParams.IsAdmissible (cfg : AdamParams) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧ 0 < cfg.eps

@[simp, grind =]
theorem AdamParams.isAdmissible_iff (cfg : AdamParams) :
    cfg.IsAdmissible ↔
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧ 0 < cfg.eps :=
  Iff.rfl

/-- Strict positivity of `lr` for admissible Adam parameters. -/
theorem AdamParams.IsAdmissible.lr_pos {cfg : AdamParams} (h : cfg.IsAdmissible) :
    0 < cfg.lr := h.1

/-- Nonnegativity of `beta1` for admissible Adam parameters. -/
theorem AdamParams.IsAdmissible.beta1_nonneg {cfg : AdamParams} (h : cfg.IsAdmissible) :
    0 ≤ cfg.beta1 := h.2.1

/-- Strict upper bound `beta1 < 1` for admissible Adam parameters. -/
theorem AdamParams.IsAdmissible.beta1_lt_one {cfg : AdamParams} (h : cfg.IsAdmissible) :
    cfg.beta1 < 1 := h.2.2.1

/-- Nonnegativity of `beta2` for admissible Adam parameters. -/
theorem AdamParams.IsAdmissible.beta2_nonneg {cfg : AdamParams} (h : cfg.IsAdmissible) :
    0 ≤ cfg.beta2 := h.2.2.2.1

/-- Strict upper bound `beta2 < 1` for admissible Adam parameters. -/
theorem AdamParams.IsAdmissible.beta2_lt_one {cfg : AdamParams} (h : cfg.IsAdmissible) :
    cfg.beta2 < 1 := h.2.2.2.2.1

/-- Strict positivity of `eps` for admissible Adam parameters. -/
theorem AdamParams.IsAdmissible.eps_pos {cfg : AdamParams} (h : cfg.IsAdmissible) :
    0 < cfg.eps := h.2.2.2.2.2

/-- Canonical Kingma–Ba (2015) default hyperparameters:
`α = 10⁻³`, `β₁ = 0.9`, `β₂ = 0.999`, `ε = 10⁻⁸`. -/
noncomputable def adamDefaultParams : AdamParams where
  lr := 1 / 1000
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := 1 / 100000000

/-- Definitional unfolding of `adamDefaultParams`. -/
theorem adamDefaultParams_def :
    adamDefaultParams =
      { lr := 1 / 1000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 } := rfl

@[simp, grind =] theorem adamDefaultParams_lr : adamDefaultParams.lr = 1 / 1000 := rfl

@[simp, grind =] theorem adamDefaultParams_beta1 : adamDefaultParams.beta1 = 9 / 10 := rfl

@[simp, grind =] theorem adamDefaultParams_beta2 : adamDefaultParams.beta2 = 999 / 1000 := rfl

@[simp, grind =] theorem adamDefaultParams_eps : adamDefaultParams.eps = 1 / 100000000 := rfl

/-- The canonical Kingma–Ba default hyperparameters are admissible. -/
theorem adamDefaultParams_isAdmissible : adamDefaultParams.IsAdmissible := by
  rw [AdamParams.isAdmissible_iff]; norm_num

/-! ### Optimizer state and initialization -/

/-- State of the Adam optimizer over an arbitrary coordinate index type `ι`. -/
@[ext]
structure AdamState (ι : Type*) where
  /-- Number of completed update steps `t ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `θ_t : ι → ℝ`. -/
  params : ι → ℝ
  /-- Exponential moving average `m_t : ι → ℝ` of past gradients. -/
  firstMoment : ι → ℝ
  /-- Exponential moving average `v_t : ι → ℝ` of past squared gradients. -/
  secondMoment : ι → ℝ

/-- Initial Adam state at step `0` with parameter vector `θ₀` and zero moment accumulators. -/
def AdamState.init {ι : Type*} (θ₀ : ι → ℝ) : AdamState ι := ⟨0, θ₀, 0, 0⟩

/-- Definitional unfolding of `AdamState.init`. -/
theorem AdamState.init_def {ι : Type*} (θ₀ : ι → ℝ) :
    AdamState.init θ₀ = ⟨0, θ₀, 0, 0⟩ := rfl

@[simp, grind =] theorem AdamState.init_step {ι : Type*} (θ₀ : ι → ℝ) :
    (AdamState.init θ₀).step = 0 := rfl

@[simp, grind =] theorem AdamState.init_params {ι : Type*} (θ₀ : ι → ℝ) :
    (AdamState.init θ₀).params = θ₀ := rfl

@[simp, grind =] theorem AdamState.init_firstMoment {ι : Type*} (θ₀ : ι → ℝ) :
    (AdamState.init θ₀).firstMoment = 0 := rfl

@[simp, grind =] theorem AdamState.init_secondMoment {ι : Type*} (θ₀ : ι → ℝ) :
    (AdamState.init θ₀).secondMoment = 0 := rfl

section General

variable {ι : Type*}

/-! ### Bias-corrected moments and single Adam update -/

/-- Bias-corrected first moment `m̂_t(i) = m_t(i) / (1 - β₁ ^ t)`. Meaningful for `1 ≤ st.step`
and `cfg.beta1 ∈ [0, 1)`; at `st.step = 0`, Lean's totalized division returns `0`. -/
noncomputable def adamFirstMomentHat (cfg : AdamParams) (st : AdamState ι) (i : ι) : ℝ :=
  st.firstMoment i / (1 - cfg.beta1 ^ st.step)

/-- Definitional unfolding of `adamFirstMomentHat`. -/
theorem adamFirstMomentHat_def (cfg : AdamParams) (st : AdamState ι) (i : ι) :
    adamFirstMomentHat cfg st i = st.firstMoment i / (1 - cfg.beta1 ^ st.step) := rfl

/-- Bias-corrected second moment `v̂_t(i) = v_t(i) / (1 - β₂ ^ t)`. Meaningful for `1 ≤ st.step`
and `cfg.beta2 ∈ [0, 1)`; at `st.step = 0`, Lean's totalized division returns `0`. -/
noncomputable def adamSecondMomentHat (cfg : AdamParams) (st : AdamState ι) (i : ι) : ℝ :=
  st.secondMoment i / (1 - cfg.beta2 ^ st.step)

/-- Definitional unfolding of `adamSecondMomentHat`. -/
theorem adamSecondMomentHat_def (cfg : AdamParams) (st : AdamState ι) (i : ι) :
    adamSecondMomentHat cfg st i = st.secondMoment i / (1 - cfg.beta2 ^ st.step) := rfl

/-- Single Adam transition from `st` under gradient `g : ι → ℝ`: increments `step` to `t + 1`,
updates moment EMAs `m, v`, forms bias-corrected moments `m̂, v̂`, and applies
`θ' i = θ i - α * (m̂ i / (√(v̂ i) + ε))`. -/
noncomputable def adamStep (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) : AdamState ι :=
  let t := st.step + 1
  let m : ι → ℝ := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i
  let v : ι → ℝ := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2
  let mHat : ι → ℝ := fun i ↦ m i / (1 - cfg.beta1 ^ t)
  let vHat : ι → ℝ := fun i ↦ v i / (1 - cfg.beta2 ^ t)
  { step := t
    params := fun i ↦ st.params i - cfg.lr * (mHat i / (Real.sqrt (vHat i) + cfg.eps))
    firstMoment := m
    secondMoment := v }

/-- Definitional unfolding of `adamStep`. -/
theorem adamStep_def (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) :
    adamStep cfg st g =
      { step := st.step + 1
        params := fun i ↦ st.params i - cfg.lr *
          (((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
              (1 - cfg.beta1 ^ (st.step + 1))) /
            (Real.sqrt ((cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2) /
              (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps))
        firstMoment := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i
        secondMoment := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 } :=
  rfl

@[simp, grind =] theorem adamStep_step (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) :
    (adamStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =] theorem adamStep_firstMoment (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ)
    (i : ι) :
    (adamStep cfg st g).firstMoment i = cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i :=
  rfl

@[simp, grind =] theorem adamStep_secondMoment (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ)
    (i : ι) :
    (adamStep cfg st g).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 := rfl

@[simp, grind =] theorem adamStep_params (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ)
    (i : ι) :
    (adamStep cfg st g).params i = st.params i - cfg.lr *
      (((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
          (1 - cfg.beta1 ^ (st.step + 1))) /
        (Real.sqrt ((cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2) /
          (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps)) := rfl

/-- Parameter update of `adamStep` expressed via `adamFirstMomentHat` and
`adamSecondMomentHat` of the post-step state. -/
theorem adamStep_params_eq_hat (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι) :
    (adamStep cfg st g).params i = st.params i - cfg.lr *
      (adamFirstMomentHat cfg (adamStep cfg st g) i /
        (Real.sqrt (adamSecondMomentHat cfg (adamStep cfg st g) i) + cfg.eps)) := rfl

/-! ### Iterated rollout and closed-loop feedback -/

/-- `n`-step Adam rollout under a time-varying gradient oracle `grad : ℕ → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def adamRollout (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) :
    ℕ → AdamState ι → AdamState ι
  | 0, st => st
  | n + 1, st =>
    let s := adamRollout cfg grad n st
    adamStep cfg s (grad s.step s.params)

section RolloutAPI

variable (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))

@[simp, grind =] theorem adamRollout_zero (st : AdamState ι) :
    adamRollout cfg grad 0 st = st := rfl

@[simp, grind =] theorem adamRollout_succ (n : ℕ) (st : AdamState ι) :
    adamRollout cfg grad (n + 1) st =
      adamStep cfg (adamRollout cfg grad n st)
        (grad (adamRollout cfg grad n st).step (adamRollout cfg grad n st).params) := rfl

@[simp, grind =] theorem adamRollout_step (n : ℕ) (st : AdamState ι) :
    (adamRollout cfg grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [adamRollout_succ, adamStep_step, ih]; omega

/-- Semigroup composition law for `adamRollout`. -/
theorem adamRollout_add (m n : ℕ) (st : AdamState ι) :
    adamRollout cfg grad (m + n) st = adamRollout cfg grad n (adamRollout cfg grad m st) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, adamRollout_succ, adamRollout_succ, ih]

end RolloutAPI

/-- Closed-loop autonomous Adam trajectory running `n` iterations of a time-independent gradient
`grad : (ι → ℝ) → (ι → ℝ)` from `AdamState.init θ₀`. -/
noncomputable def adamFeedback (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (n : ℕ)
    (θ₀ : ι → ℝ) : AdamState ι :=
  adamRollout cfg (fun _ ↦ grad) n (AdamState.init θ₀)

section FeedbackAPI

variable (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))

/-- Definitional unfolding of `adamFeedback`. -/
theorem adamFeedback_def (n : ℕ) (θ₀ : ι → ℝ) :
    adamFeedback cfg grad n θ₀ = adamRollout cfg (fun _ ↦ grad) n (AdamState.init θ₀) := rfl

@[simp, grind =] theorem adamFeedback_zero (θ₀ : ι → ℝ) :
    adamFeedback cfg grad 0 θ₀ = AdamState.init θ₀ := rfl

@[simp, grind =] theorem adamFeedback_succ (n : ℕ) (θ₀ : ι → ℝ) :
    adamFeedback cfg grad (n + 1) θ₀ =
      adamStep cfg (adamFeedback cfg grad n θ₀) (grad (adamFeedback cfg grad n θ₀).params) := rfl

@[simp, grind =] theorem adamFeedback_step (n : ℕ) (θ₀ : ι → ℝ) :
    (adamFeedback cfg grad n θ₀).step = n := by
  simp [adamFeedback_def]

end FeedbackAPI

/-! ### Denominator positivity and second-moment nonnegativity -/

private lemma one_sub_pow_pos_of_nonneg_of_lt_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {t : ℕ}
    (ht : t ≠ 0) : 0 < 1 - β ^ t := by
  linarith [pow_lt_one₀ h0 h1 ht]

/-- Strict positivity of `1 - β₁ ^ t` for `t ≠ 0` under admissible hyperparameters. -/
theorem one_sub_beta1_pow_pos {cfg : AdamParams} (hcfg : cfg.IsAdmissible) {t : ℕ} (ht : t ≠ 0) :
    0 < 1 - cfg.beta1 ^ t :=
  one_sub_pow_pos_of_nonneg_of_lt_one hcfg.beta1_nonneg hcfg.beta1_lt_one ht

/-- Strict positivity of `1 - β₂ ^ t` for `t ≠ 0` under admissible hyperparameters. -/
theorem one_sub_beta2_pow_pos {cfg : AdamParams} (hcfg : cfg.IsAdmissible) {t : ℕ} (ht : t ≠ 0) :
    0 < 1 - cfg.beta2 ^ t :=
  one_sub_pow_pos_of_nonneg_of_lt_one hcfg.beta2_nonneg hcfg.beta2_lt_one ht

/-- Strict positivity of `1 - β₁ ^ (t + 1)` under admissible hyperparameters. -/
theorem one_sub_beta1_pow_succ_pos {cfg : AdamParams} (hcfg : cfg.IsAdmissible) (t : ℕ) :
    0 < 1 - cfg.beta1 ^ (t + 1) :=
  one_sub_beta1_pow_pos hcfg (Nat.succ_ne_zero t)

/-- Strict positivity of `1 - β₂ ^ (t + 1)` under admissible hyperparameters. -/
theorem one_sub_beta2_pow_succ_pos {cfg : AdamParams} (hcfg : cfg.IsAdmissible) (t : ℕ) :
    0 < 1 - cfg.beta2 ^ (t + 1) :=
  one_sub_beta2_pow_pos hcfg (Nat.succ_ne_zero t)

/-- Single-step nonnegativity preservation of the second moment when `β₂ ∈ [0, 1]`. -/
theorem adamStep_secondMoment_nonneg (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment i) :
    0 ≤ (adamStep cfg st g).secondMoment i :=
  add_nonneg (mul_nonneg hβ2_0 hv) (mul_nonneg (sub_nonneg.mpr hβ2_1) (sq_nonneg _))

/-- Nonnegativity of `v̂` when `β₂ ∈ [0, 1)`, `st.step ≠ 0`, and `0 ≤ st.secondMoment i`. -/
theorem adamSecondMomentHat_nonneg (cfg : AdamParams) (st : AdamState ι) (i : ι)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1) (ht : st.step ≠ 0)
    (hv : 0 ≤ st.secondMoment i) :
    0 ≤ adamSecondMomentHat cfg st i :=
  div_nonneg hv (one_sub_pow_pos_of_nonneg_of_lt_one hβ2_0 hβ2_1 ht).le

/-- Nonnegativity of `v̂` after `adamStep` when `β₂ ∈ [0, 1)` and `0 ≤ st.secondMoment i`. -/
theorem adamSecondMomentHat_adamStep_nonneg (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ)
    (i : ι) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1) (hv : 0 ≤ st.secondMoment i) :
    0 ≤ adamSecondMomentHat cfg (adamStep cfg st g) i :=
  adamSecondMomentHat_nonneg cfg _ i hβ2_0 hβ2_1 (Nat.succ_ne_zero _)
    (adamStep_secondMoment_nonneg cfg st g i hβ2_0 hβ2_1.le hv)

/-- Rollout invariance of coordinatewise second-moment nonnegativity when `β₂ ∈ [0, 1]`. -/
theorem adamRollout_secondMoment_nonneg (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ)
    (st : AdamState ι) (i : ι) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1)
    (hv : 0 ≤ st.secondMoment i) :
    0 ≤ (adamRollout cfg grad n st).secondMoment i := by
  induction n with
  | zero => exact hv
  | succ n ih => exact adamStep_secondMoment_nonneg cfg _ _ i hβ2_0 hβ2_1 ih

/-- Every `adamRollout` iterate from `AdamState.init θ₀` has nonnegative second moment
when `β₂ ∈ [0, 1]`. -/
theorem adamRollout_init_secondMoment_nonneg (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) :
    0 ≤ (adamRollout cfg grad n (AdamState.init θ₀)).secondMoment i :=
  adamRollout_secondMoment_nonneg cfg grad n (AdamState.init θ₀) i hβ2_0 hβ2_1 (by simp)

/-- Nonnegativity of `v̂` along `adamRollout` from `AdamState.init θ₀` for `n ≠ 0` and
`β₂ ∈ [0, 1)`. -/
theorem adamSecondMomentHat_rollout_init_nonneg (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1) (hn : n ≠ 0) :
    0 ≤ adamSecondMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i :=
  adamSecondMomentHat_nonneg cfg _ i hβ2_0 hβ2_1 (by simpa using hn)
    (adamRollout_init_secondMoment_nonneg cfg grad n θ₀ i hβ2_0 hβ2_1.le)

/-- Every closed-loop `adamFeedback` iterate has nonnegative second moment when `β₂ ∈ [0, 1]`. -/
theorem adamFeedback_secondMoment_nonneg (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (n : ℕ)
    (θ₀ : ι → ℝ) (i : ι) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) :
    0 ≤ (adamFeedback cfg grad n θ₀).secondMoment i :=
  adamRollout_init_secondMoment_nonneg cfg (fun _ ↦ grad) n θ₀ i hβ2_0 hβ2_1

/-- Strict positivity of `√(v̂ i) + ε` whenever `0 < ε`. Together with
`adamSecondMomentHat_adamStep_nonneg`, under admissibility `Real.sqrt` receives a nonnegative
radicand. -/
theorem sqrt_adamSecondMomentHat_add_eps_pos (cfg : AdamParams) (st : AdamState ι) (i : ι)
    (heps : 0 < cfg.eps) :
    0 < Real.sqrt (adamSecondMomentHat cfg st i) + cfg.eps :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps

/-! ### Zero-gradient stationarity and constant-gradient exactness -/

/-- Zero first moment and zero gradient preserve zero first moment at coordinate `i`. -/
theorem adamStep_firstMoment_of_zero (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι)
    (hm : st.firstMoment i = 0) (hg : g i = 0) :
    (adamStep cfg st g).firstMoment i = 0 := by simp [hm, hg]

/-- Zero second moment and zero gradient preserve zero second moment at coordinate `i`. -/
theorem adamStep_secondMoment_of_zero (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι)
    (hv : st.secondMoment i = 0) (hg : g i = 0) :
    (adamStep cfg st g).secondMoment i = 0 := by simp [hv, hg]

/-- Coordinatewise zero-gradient stationarity: if `st.firstMoment i = 0` and `g i = 0`, then
`adamStep` leaves coordinate `i` of `params` fixed. Under `cfg.IsAdmissible`, the denominators
are strictly positive by `one_sub_beta1_pow_pos` and `sqrt_adamSecondMomentHat_add_eps_pos`. -/
theorem adamStep_params_of_zero (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι)
    (hm : st.firstMoment i = 0) (hg : g i = 0) :
    (adamStep cfg st g).params i = st.params i := by simp [hm, hg]

/-- Global stationarity of closed-loop Adam feedback at a critical point `grad θ₀ = 0`:
`params = θ₀`, `firstMoment = 0`, `secondMoment = 0`, and `step = n` for all `n : ℕ`. -/
theorem adamFeedback_of_grad_zero (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ)
    (hg : grad θ₀ = 0) (n : ℕ) :
    adamFeedback cfg grad n θ₀ =
      { step := n, params := θ₀, firstMoment := 0, secondMoment := 0 } := by
  induction n with
  | zero => rfl
  | succ n ih => rw [adamFeedback_succ, ih]; ext i <;> simp [hg]

section RolloutTheorems

variable (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))

/-- Closed-form first moment along a constant gradient `c` at coordinate `i`. -/
theorem adamRollout_init_firstMoment_const (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (c : ℝ)
    (hc : ∀ k θ, grad k θ i = c) :
    (adamRollout cfg grad n (AdamState.init θ₀)).firstMoment i = (1 - cfg.beta1 ^ n) * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [adamRollout_succ, adamStep_firstMoment, ih, hc]; ring

/-- Closed-form second moment along a constant gradient `c` at coordinate `i`. -/
theorem adamRollout_init_secondMoment_const (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (c : ℝ)
    (hc : ∀ k θ, grad k θ i = c) :
    (adamRollout cfg grad n (AdamState.init θ₀)).secondMoment i =
      (1 - cfg.beta2 ^ n) * c ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [adamRollout_succ, adamStep_secondMoment, ih, hc]; ring

/-- Exactness of first-moment bias correction on a constant gradient `c` (`n ≠ 0`). -/
theorem adamFirstMomentHat_rollout_init_const (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (c : ℝ)
    (hcfg : cfg.IsAdmissible) (hn : n ≠ 0) (hc : ∀ k θ, grad k θ i = c) :
    adamFirstMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i = c := by
  rw [adamFirstMomentHat_def, adamRollout_step, AdamState.init_step, Nat.zero_add,
    adamRollout_init_firstMoment_const cfg grad n θ₀ i c hc]
  have hden : 1 - cfg.beta1 ^ n ≠ 0 := (one_sub_beta1_pow_pos hcfg hn).ne'
  field_simp [hden]

/-- Exactness of second-moment bias correction on a constant gradient `c` (`n ≠ 0`). -/
theorem adamSecondMomentHat_rollout_init_const (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (c : ℝ)
    (hcfg : cfg.IsAdmissible) (hn : n ≠ 0) (hc : ∀ k θ, grad k θ i = c) :
    adamSecondMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i = c ^ 2 := by
  rw [adamSecondMomentHat_def, adamRollout_step, AdamState.init_step, Nat.zero_add,
    adamRollout_init_secondMoment_const cfg grad n θ₀ i c hc]
  have hden : 1 - cfg.beta2 ^ n ≠ 0 := (one_sub_beta2_pow_pos hcfg hn).ne'
  field_simp [hden]

/-! ### Step bounds, bounded-gradient envelope, and first-step exactness -/

/-- Exact magnitude of a single Adam coordinate update when `0 ≤ α` and `0 < ε`. -/
theorem abs_adamStep_params_sub_eq (st : AdamState ι) (g : ι → ℝ) (i : ι)
    (hlr : 0 ≤ cfg.lr) (heps : 0 < cfg.eps) :
    |(adamStep cfg st g).params i - st.params i| =
      cfg.lr * |adamFirstMomentHat cfg (adamStep cfg st g) i| /
        (Real.sqrt (adamSecondMomentHat cfg (adamStep cfg st g) i) + cfg.eps) := by
  have hden := sqrt_adamSecondMomentHat_add_eps_pos cfg (adamStep cfg st g) i heps
  rw [adamStep_params_eq_hat, sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
    abs_of_nonneg hlr, abs_of_pos hden, mul_div_assoc]

/-- Per-coordinate step bound `|θ'(i) - θ(i)| ≤ α * |m̂(i)| / ε` under admissibility. -/
theorem abs_adamStep_params_sub_le (st : AdamState ι) (g : ι → ℝ) (i : ι)
    (hcfg : cfg.IsAdmissible) :
    |(adamStep cfg st g).params i - st.params i| ≤
      cfg.lr * |adamFirstMomentHat cfg (adamStep cfg st g) i| / cfg.eps := by
  rw [abs_adamStep_params_sub_eq cfg st g i hcfg.lr_pos.le hcfg.eps_pos]
  exact div_le_div_of_nonneg_left (mul_nonneg hcfg.lr_pos.le (abs_nonneg _)) hcfg.eps_pos
    (by linarith [Real.sqrt_nonneg (adamSecondMomentHat cfg (adamStep cfg st g) i)])

/-- First-moment envelope along a rollout with gradients bounded by `G` on the first `n` steps. -/
theorem abs_adamRollout_init_firstMoment_le (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (G : ℝ)
    (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 ≤ 1)
    (hG : ∀ k < n, |grad k (adamRollout cfg grad k (AdamState.init θ₀)).params i| ≤ G) :
    |(adamRollout cfg grad n (AdamState.init θ₀)).firstMoment i| ≤ (1 - cfg.beta1 ^ n) * G := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [adamRollout_succ, adamStep_firstMoment, adamRollout_step, AdamState.init_step, Nat.zero_add]
    have hih := ih (fun k hk ↦ hG k (Nat.lt_succ_of_lt hk))
    have hstep := hG n (Nat.lt_succ_self n)
    have h1 : 0 ≤ 1 - cfg.beta1 := by linarith
    calc
      |cfg.beta1 * (adamRollout cfg grad n (AdamState.init θ₀)).firstMoment i +
          (1 - cfg.beta1) * grad n (adamRollout cfg grad n (AdamState.init θ₀)).params i|
        ≤ |cfg.beta1 * (adamRollout cfg grad n (AdamState.init θ₀)).firstMoment i| +
            |(1 - cfg.beta1) * grad n (adamRollout cfg grad n (AdamState.init θ₀)).params i| :=
          abs_add_le _ _
      _ = cfg.beta1 * |(adamRollout cfg grad n (AdamState.init θ₀)).firstMoment i| +
            (1 - cfg.beta1) * |grad n (adamRollout cfg grad n (AdamState.init θ₀)).params i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hβ1_0, abs_of_nonneg h1]
      _ ≤ cfg.beta1 * ((1 - cfg.beta1 ^ n) * G) + (1 - cfg.beta1) * G := by gcongr
      _ = (1 - cfg.beta1 ^ (n + 1)) * G := by ring

/-- Bias-corrected first-moment envelope: `|m̂_n(i)| ≤ G` when `|g_k(i)| ≤ G` for `k < n`. -/
theorem abs_adamFirstMomentHat_rollout_init_le (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (G : ℝ)
    (hcfg : cfg.IsAdmissible) (hn : n ≠ 0)
    (hG : ∀ k < n, |grad k (adamRollout cfg grad k (AdamState.init θ₀)).params i| ≤ G) :
    |adamFirstMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i| ≤ G := by
  have hden := one_sub_beta1_pow_pos hcfg hn
  rw [adamFirstMomentHat_def, adamRollout_step, AdamState.init_step, Nat.zero_add, abs_div,
    abs_of_pos hden, div_le_iff₀ hden, mul_comm G]
  exact abs_adamRollout_init_firstMoment_le cfg grad n θ₀ i G hcfg.beta1_nonneg
    hcfg.beta1_lt_one.le hG

/-- Uniform step bound `|θ_{n+1}(i) - θ_n(i)| ≤ α * G / ε` for bounded gradients
`|g_k(i)| ≤ G`. -/
theorem abs_adamRollout_init_step_le_of_bounded (n : ℕ) (θ₀ : ι → ℝ) (i : ι) (G : ℝ)
    (hcfg : cfg.IsAdmissible)
    (hG : ∀ k ≤ n, |grad k (adamRollout cfg grad k (AdamState.init θ₀)).params i| ≤ G) :
    |(adamRollout cfg grad (n + 1) (AdamState.init θ₀)).params i -
        (adamRollout cfg grad n (AdamState.init θ₀)).params i| ≤
      cfg.lr * G / cfg.eps := by
  have hmHat := abs_adamFirstMomentHat_rollout_init_le cfg grad (n + 1) θ₀ i G hcfg
    (Nat.succ_ne_zero n) (fun k hk ↦ hG k (Nat.lt_succ_iff.mp hk))
  rw [adamRollout_succ] at hmHat ⊢
  refine le_trans (abs_adamStep_params_sub_le cfg _ _ i hcfg) ?_
  have hlr : 0 ≤ cfg.lr := hcfg.lr_pos.le
  have heps : 0 ≤ cfg.eps := hcfg.eps_pos.le
  gcongr

/-- Exact first-step cancellation of bias correction for the first moment (`β₁ ≠ 1`). -/
theorem adamFirstMomentHat_step_init (θ₀ g : ι → ℝ) (i : ι) (hβ1 : cfg.beta1 ≠ 1) :
    adamFirstMomentHat cfg (adamStep cfg (AdamState.init θ₀) g) i = g i := by
  have hne : 1 - cfg.beta1 ≠ 0 := sub_ne_zero.mpr hβ1.symm
  simp only [adamFirstMomentHat_def, adamStep_firstMoment, adamStep_step, AdamState.init_step,
    AdamState.init_firstMoment, Pi.zero_apply, mul_zero, zero_add, pow_one]
  field_simp [hne]

/-- Exact first-step cancellation of bias correction for the second moment (`β₂ ≠ 1`). -/
theorem adamSecondMomentHat_step_init (θ₀ g : ι → ℝ) (i : ι) (hβ2 : cfg.beta2 ≠ 1) :
    adamSecondMomentHat cfg (adamStep cfg (AdamState.init θ₀) g) i = (g i) ^ 2 := by
  have hne : 1 - cfg.beta2 ≠ 0 := sub_ne_zero.mpr hβ2.symm
  simp only [adamSecondMomentHat_def, adamStep_secondMoment, adamStep_step, AdamState.init_step,
    AdamState.init_secondMoment, Pi.zero_apply, mul_zero, zero_add, pow_one]
  field_simp [hne]

/-- Exact first-step parameter update from `AdamState.init θ₀` when `β₁ ≠ 1` and `β₂ ≠ 1`. -/
theorem adamStep_init_params (θ₀ g : ι → ℝ) (i : ι) (hβ1 : cfg.beta1 ≠ 1) (hβ2 : cfg.beta2 ≠ 1) :
    (adamStep cfg (AdamState.init θ₀) g).params i =
      θ₀ i - cfg.lr * (g i / (|g i| + cfg.eps)) := by
  rw [adamStep_params_eq_hat, AdamState.init_params,
    adamFirstMomentHat_step_init cfg θ₀ g i hβ1, adamSecondMomentHat_step_init cfg θ₀ g i hβ2,
    Real.sqrt_sq_eq_abs]

/-- Exact first-step displacement magnitude `|θ₁(i) - θ₀(i)| = α * |g(i)| / (|g(i)| + ε)`. -/
theorem abs_adamStep_init_params_sub (θ₀ g : ι → ℝ) (i : ι) (hcfg : cfg.IsAdmissible) :
    |(adamStep cfg (AdamState.init θ₀) g).params i - θ₀ i| =
      cfg.lr * |g i| / (|g i| + cfg.eps) := by
  rw [adamStep_init_params cfg θ₀ g i hcfg.beta1_lt_one.ne hcfg.beta2_lt_one.ne,
    sub_sub_cancel_left, abs_neg, abs_mul, abs_div, abs_of_pos hcfg.lr_pos,
    abs_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hcfg.eps_pos), mul_div_assoc]

/-- Strict first-step displacement bound `|θ₁(i) - θ₀(i)| < α` under admissibility. -/
theorem abs_adamStep_init_params_sub_lt (θ₀ g : ι → ℝ) (i : ι) (hcfg : cfg.IsAdmissible) :
    |(adamStep cfg (AdamState.init θ₀) g).params i - θ₀ i| < cfg.lr := by
  rw [abs_adamStep_init_params_sub cfg θ₀ g i hcfg,
    div_lt_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) hcfg.eps_pos)]
  nlinarith [hcfg.lr_pos, hcfg.eps_pos]

/-! ### Equal-decay (`β₁ = β₂`) Cauchy–Schwarz invariant and uniform step bound -/

/-- Single-step preservation of `m_t(i) ^ 2 ≤ (1 - β₁ ^ t) * v_t(i)` when `β₁ = β₂ ∈ [0, 1)`. -/
theorem adamStep_firstMoment_sq_le_of_beta_eq (st : AdamState ι) (g : ι → ℝ) (i : ι)
    (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 < 1) (hβ : cfg.beta1 = cfg.beta2)
    (hv : 0 ≤ st.secondMoment i)
    (hcs : (st.firstMoment i) ^ 2 ≤ (1 - cfg.beta1 ^ st.step) * st.secondMoment i) :
    ((adamStep cfg st g).firstMoment i) ^ 2 ≤
      (1 - cfg.beta1 ^ (st.step + 1)) * (adamStep cfg st g).secondMoment i := by
  rw [adamStep_firstMoment, adamStep_secondMoment, ← hβ]
  set β := cfg.beta1
  set w := 1 - β ^ st.step
  set m := st.firstMoment i
  set v := st.secondMoment i
  set x := g i
  have h1β : 0 ≤ 1 - β := by linarith
  have hcs' : 0 ≤ w * v - m ^ 2 := by linarith
  have hquad : 0 ≤ w * x ^ 2 - 2 * m * x + v := by
    by_cases ht : st.step = 0
    · have hw0 : w = 0 := by simp [w, ht]
      have hm0 : m = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa [w, hw0] using hcs)
        (sq_nonneg m))
      simp [hw0, hm0, hv]
    · have hw_pos : 0 < w := one_sub_pow_pos_of_nonneg_of_lt_one hβ1_0 hβ1_1 ht
      have hprod : 0 ≤ w * (w * x ^ 2 - 2 * m * x + v) := by
        rw [show w * (w * x ^ 2 - 2 * m * x + v) = (w * x - m) ^ 2 + (w * v - m ^ 2) by ring]
        exact add_nonneg (sq_nonneg _) hcs'
      exact nonneg_of_mul_nonneg_right hprod hw_pos
  have hdiff :
      (1 - β ^ (st.step + 1)) * (β * v + (1 - β) * x ^ 2) - (β * m + (1 - β) * x) ^ 2 =
        β ^ 2 * (w * v - m ^ 2) + β * (1 - β) * (w * x ^ 2 - 2 * m * x + v) := by
    simp only [w, pow_succ]; ring
  have hnonneg : 0 ≤ β ^ 2 * (w * v - m ^ 2) + β * (1 - β) * (w * x ^ 2 - 2 * m * x + v) :=
    add_nonneg (mul_nonneg (sq_nonneg _) hcs') (mul_nonneg (mul_nonneg hβ1_0 h1β) hquad)
  linarith

/-- Equal-decay unnormalized Cauchy–Schwarz invariant `m_n(i) ^ 2 ≤ (1 - β₁ ^ n) * v_n(i)` for
every `n : ℕ` along `adamRollout` starting from `AdamState.init θ₀`. -/
theorem adamRollout_init_firstMoment_sq_le_of_beta_eq (n : ℕ) (θ₀ : ι → ℝ) (i : ι)
    (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 < 1) (hβ : cfg.beta1 = cfg.beta2) :
    ((adamRollout cfg grad n (AdamState.init θ₀)).firstMoment i) ^ 2 ≤
      (1 - cfg.beta1 ^ n) * (adamRollout cfg grad n (AdamState.init θ₀)).secondMoment i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [adamRollout_succ]
    have hv := adamRollout_init_secondMoment_nonneg cfg grad n θ₀ i (hβ ▸ hβ1_0) (hβ ▸ hβ1_1.le)
    have hstep_eq : (adamRollout cfg grad n (AdamState.init θ₀)).step = n := by simp
    simpa [hstep_eq] using
      adamStep_firstMoment_sq_le_of_beta_eq cfg _ _ i hβ1_0 hβ1_1 hβ hv
        (by simpa [hstep_eq] using ih)

/-- Equal-decay bias-corrected Cauchy–Schwarz inequality `(m̂_n(i)) ^ 2 ≤ v̂_n(i)` (`n ≠ 0`). -/
theorem adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq (n : ℕ) (θ₀ : ι → ℝ) (i : ι)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) (hn : n ≠ 0) :
    (adamFirstMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i) ^ 2 ≤
      adamSecondMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i := by
  have hden := one_sub_beta1_pow_pos hcfg hn
  have hinv := adamRollout_init_firstMoment_sq_le_of_beta_eq cfg grad n θ₀ i
    hcfg.beta1_nonneg hcfg.beta1_lt_one hβ
  rw [adamFirstMomentHat_def, adamSecondMomentHat_def, adamRollout_step, AdamState.init_step,
    Nat.zero_add, ← hβ, div_pow, div_le_div_iff₀ (sq_pos_of_pos hden) hden]
  nlinarith [hden]

/-- Square-root form of the equal-decay Cauchy–Schwarz inequality: `|m̂_n(i)| ≤ √(v̂_n(i))`. -/
theorem abs_adamFirstMomentHat_le_sqrt_secondMomentHat_of_beta_eq (n : ℕ) (θ₀ : ι → ℝ) (i : ι)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) (hn : n ≠ 0) :
    |adamFirstMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i| ≤
      Real.sqrt (adamSecondMomentHat cfg (adamRollout cfg grad n (AdamState.init θ₀)) i) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq cfg grad n θ₀ i hcfg hβ hn)

/-- Under equal decay `β₁ = β₂` and admissible hyperparameters, every Adam coordinate step from
`AdamState.init θ₀` strictly obeys `|θ_{n+1}(i) - θ_n(i)| < α` for all `n : ℕ`. -/
theorem abs_adamRollout_init_step_lt_lr_of_beta_eq (n : ℕ) (θ₀ : ι → ℝ) (i : ι)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) :
    |(adamRollout cfg grad (n + 1) (AdamState.init θ₀)).params i -
        (adamRollout cfg grad n (AdamState.init θ₀)).params i| < cfg.lr := by
  have hhat := abs_adamFirstMomentHat_le_sqrt_secondMomentHat_of_beta_eq cfg grad (n + 1) θ₀ i
    hcfg hβ (Nat.succ_ne_zero n)
  rw [adamRollout_succ] at hhat ⊢
  rw [abs_adamStep_params_sub_eq cfg _ _ i hcfg.lr_pos.le hcfg.eps_pos,
    div_lt_iff₀ (sqrt_adamSecondMomentHat_add_eps_pos cfg _ i hcfg.eps_pos)]
  nlinarith [hcfg.lr_pos, hcfg.eps_pos]

/-- Cumulative drift bound under equal decay `β₁ = β₂`: `|θ_n(i) - θ₀(i)| ≤ n * α`. -/
theorem abs_adamRollout_init_params_sub_le_of_beta_eq (n : ℕ) (θ₀ : ι → ℝ) (i : ι)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) :
    |(adamRollout cfg grad n (AdamState.init θ₀)).params i - θ₀ i| ≤ (n : ℝ) * cfg.lr := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (abs_adamRollout_init_step_lt_lr_of_beta_eq cfg grad n θ₀ i hcfg hβ).le
    have htri := abs_sub_le ((adamRollout cfg grad (n + 1) (AdamState.init θ₀)).params i)
      ((adamRollout cfg grad n (AdamState.init θ₀)).params i) (θ₀ i)
    push_cast; linarith

/-- Strict cumulative drift bound under equal decay `β₁ = β₂`: `|θ_n(i) - θ₀(i)| < n * α`
for every `n ≠ 0`. -/
theorem abs_adamRollout_init_params_sub_lt_of_beta_eq (n : ℕ) (θ₀ : ι → ℝ) (i : ι)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) (hn : n ≠ 0) :
    |(adamRollout cfg grad n (AdamState.init θ₀)).params i - θ₀ i| < (n : ℝ) * cfg.lr := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hstep := abs_adamRollout_init_step_lt_lr_of_beta_eq cfg grad m θ₀ i hcfg hβ
  have hprev := abs_adamRollout_init_params_sub_le_of_beta_eq cfg grad m θ₀ i hcfg hβ
  have htri := abs_sub_le ((adamRollout cfg grad (m + 1) (AdamState.init θ₀)).params i)
    ((adamRollout cfg grad m (AdamState.init θ₀)).params i) (θ₀ i)
  push_cast; linarith

end RolloutTheorems

end General

/-! ### Positive, negative, nontrivial-motion, and sharpness witnesses -/

/-- Non-vacuity witness for `AdamParams.IsAdmissible`. -/
theorem exists_adamParams_isAdmissible : ∃ cfg : AdamParams, cfg.IsAdmissible :=
  ⟨adamDefaultParams, adamDefaultParams_isAdmissible⟩

/-- Negative witness: `lr = 0` violates `AdamParams.IsAdmissible`. -/
theorem not_isAdmissible_lr_zero :
    ¬ ({ lr := 0, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 } :
        AdamParams).IsAdmissible := by
  rw [AdamParams.isAdmissible_iff]; norm_num

/-- Negative witness: `beta1 = 1` violates `AdamParams.IsAdmissible`. -/
theorem not_isAdmissible_beta1_one :
    ¬ ({ lr := 1 / 1000, beta1 := 1, beta2 := 999 / 1000, eps := 1 / 100000000 } :
        AdamParams).IsAdmissible := by
  rw [AdamParams.isAdmissible_iff]; norm_num

/-- Non-tautology witness for `AdamParams.IsAdmissible`. -/
theorem exists_adamParams_not_isAdmissible : ∃ cfg : AdamParams, ¬ cfg.IsAdmissible :=
  ⟨{ lr := 0, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 },
    not_isAdmissible_lr_zero⟩

/-- Nontrivial step witness on `Fin 2 → ℝ` under `adamDefaultParams` with gradient `![1, -2]`
from the origin: coordinate `0` decreases, coordinate `1` increases, and both steps stay strictly
below `adamDefaultParams.lr`. -/
theorem adamStep_default_fin2_nontrivial :
    let st₁ := adamStep adamDefaultParams (AdamState.init (0 : Fin 2 → ℝ)) ![1, -2]
    st₁.params 0 < 0 ∧ 0 < st₁.params 1 ∧ st₁.params ≠ 0 ∧
      |st₁.params 0| < adamDefaultParams.lr ∧ |st₁.params 1| < adamDefaultParams.lr := by
  dsimp only
  have h0 : (adamStep adamDefaultParams (AdamState.init (0 : Fin 2 → ℝ)) ![1, -2]).params 0 =
      -(1 / 1000 * (1 / (1 + 1 / 100000000))) := by
    rw [adamStep_init_params adamDefaultParams 0 ![1, -2] 0 (by norm_num) (by norm_num)]; norm_num
  have h1 : (adamStep adamDefaultParams (AdamState.init (0 : Fin 2 → ℝ)) ![1, -2]).params 1 =
      1 / 1000 * (2 / (2 + 1 / 100000000)) := by
    rw [adamStep_init_params adamDefaultParams 0 ![1, -2] 1 (by norm_num) (by norm_num)]; norm_num
  have hne : (adamStep adamDefaultParams (AdamState.init (0 : Fin 2 → ℝ)) ![1, -2]).params ≠ 0 := by
    intro h; have := congrFun h 0; rw [h0] at this; norm_num at this
  refine ⟨by rw [h0]; norm_num, by rw [h1]; norm_num, hne,
    by rw [h0, adamDefaultParams_lr]; norm_num, by rw [h1, adamDefaultParams_lr]; norm_num⟩

/-- Sharpness counterexample showing `β₁ = β₂` cannot be dropped from
`abs_adamRollout_init_step_lt_lr_of_beta_eq`: on `Fin 2 → ℝ` with admissible
`(α, β₁, β₂, ε) = (1, 1/2, 0, 1/10)` and `g_0 = (1, 1)`, `g_t = (0, 0)` (`t ≥ 1`), the second step
moves every coordinate by `10 / 3 > 1 = α`. -/
theorem exists_adamRollout_step_gt_lr_of_beta_ne :
    ∃ (cfg : AdamParams) (grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      cfg.IsAdmissible ∧ cfg.beta1 ≠ cfg.beta2 ∧
        ∀ i : Fin 2,
          cfg.lr <
            |(adamRollout cfg grad 2 (AdamState.init (0 : Fin 2 → ℝ))).params i -
                (adamRollout cfg grad 1 (AdamState.init (0 : Fin 2 → ℝ))).params i| := by
  let cfg : AdamParams := { lr := 1, beta1 := 1 / 2, beta2 := 0, eps := 1 / 10 }
  let grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun k _ ↦ if k = 0 then ![1, 1] else 0
  refine ⟨cfg, grad, by rw [AdamParams.isAdmissible_iff]; norm_num [cfg], by norm_num [cfg], ?_⟩
  intro i
  have hi : (![1, 1] : Fin 2 → ℝ) i = 1 := match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hstep :
      (adamRollout cfg grad 2 (AdamState.init (0 : Fin 2 → ℝ))).params i -
          (adamRollout cfg grad 1 (AdamState.init (0 : Fin 2 → ℝ))).params i =
        -(10 / 3 : ℝ) := by
    simp only [adamRollout_succ, adamRollout_zero, adamStep_params, adamStep_firstMoment,
      adamStep_secondMoment, adamStep_step, AdamState.init_step, AdamState.init_firstMoment,
      AdamState.init_secondMoment, Pi.zero_apply, grad, ite_true, show (1 : ℕ) ≠ 0 by omega,
      ite_false, hi, cfg]
    norm_num
  rw [hstep]; norm_num [cfg]

end Optimization
