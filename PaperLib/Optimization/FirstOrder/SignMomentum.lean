module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Convex.Differentiability

/-!
# Sign-Momentum First-Order Updates, Exponential Moving Averages, and Static Regret

Foundational theory for sign-based first-order optimization with momentum (Signum and Lion-style
sign-momentum updates), coordinatewise exponential moving averages, and online convex optimization
static regret bounds on `EuclideanSpace ℝ (Fin d)`:

1. **Scalar sign identities and quadratic bounds**: unit magnitude `|Real.sign x| ≤ 1`,
   polar decomposition `|x| * Real.sign x = x` and `Real.sign x * x = |x|`, positive-denominator
   sign invariance `Real.sign (x / c) = Real.sign x` (`0 < c`), and the interpolated sign-momentum
   quadratic bound `(s₁ + γ * s₂) ^ 2 ≤ (1 + |γ|) ^ 2`.
2. **Coordinatewise exponential moving averages**: `Optimization.emaStep` and 1-based rollout
   `Optimization.emaRollout` over an arbitrary index type `ι : Type*`, constant-input and
   bias-corrected formulas (`Optimization.emaRollout_const`, `Optimization.emaHat_const`),
   geometric-series expansion (`Optimization.emaRollout_const_decay_eq_sum`), and bounded-gradient
   envelopes (`Optimization.abs_emaRollout_le`).
3. **Signum first-order optimizer**: hyperparameter bundle `Optimization.SignumParams` with
   admissibility `Optimization.SignumParams.IsAdmissible` (`0 < lr`, `0 ≤ beta1 < 1`) and
   decoupled weight decay, optimizer state `Optimization.SignumState`, bias-corrected moment
   `Optimization.signumFirstMomentHat`, transition `Optimization.signumStep`, rollout
   `Optimization.signumRollout`, bias-correction sign invariance
   (`Optimization.sign_signumFirstMomentHat_eq`), zero-gradient stationarity
   (`Optimization.signumStep_params_of_zero`), and coordinate step bounds
   (`Optimization.abs_signumStep_params_sub_le`).
4. **Online convex optimization static regret and summation by parts**:
   `Optimization.staticRegret`, Euclidean coordinatewise convexity and linearized regret bounds
   (`Optimization.sub_le_sum_gradient_mul`, `Optimization.staticRegret_le_sum_gradient_mul`) via
   `TauCeti.Analysis.Convex.Differentiability`'s `ConvexOn.inner_gradient_sub_le`, harmonic
   inverse-square-root, square-root, and geometric tail bounds (`Optimization.sum_inv_sqrt_le`,
   `Optimization.sum_sqrt_Icc_le`, `Optimization.sum_pow_Icc_le`), and exact summation-by-parts
   identities and upper bounds for weighted squared-distance telescoping under both monotone and
   non-monotone weights (`Optimization.sum_weighted_sq_sub_eq`,
   `Optimization.sum_weighted_sq_sub_le_of_nonneg`,
   `Optimization.sum_weighted_sq_sub_le_of_monotone`,
   `Optimization.sum_weighted_sq_sub_le_variation`).
5. **Positive, negative, and sharpness witnesses**: admissibility witnesses, EMA blowup when
   `1 < β t`, nonconvex violation of the coordinatewise gradient inequality, and failure of
   telescoping when preconditioning weights are non-monotone.

## Main declarations

- **Scalar sign lemmas**: `Optimization.abs_sign_le_one`, `Optimization.abs_mul_sign_self`,
  `Optimization.sign_mul_self_eq_abs`, `Optimization.sign_div_pos`,
  `Optimization.sign_add_mul_sign_sq_le`.
- **Exponential moving averages**: `Optimization.emaStep`, `Optimization.emaStep_def`,
  `Optimization.emaStep_apply`, `Optimization.emaRollout`, `Optimization.emaRollout_def`,
  `Optimization.emaRollout_zero`, `Optimization.emaRollout_succ`, `Optimization.emaRollout_const`,
  `Optimization.emaHat_const`, `Optimization.emaRollout_const_decay_eq_sum`,
  `Optimization.abs_emaRollout_le`.
- **Signum optimizer**: `Optimization.SignumParams`, `Optimization.SignumParams.IsAdmissible`,
  `Optimization.SignumParams.isAdmissible_iff`, `Optimization.SignumParams.IsAdmissible.lr_pos`,
  `Optimization.SignumParams.IsAdmissible.beta1_nonneg`,
  `Optimization.SignumParams.IsAdmissible.beta1_lt_one`, `Optimization.signumDefaultParams`,
  `Optimization.signumDefaultParams_def`, `Optimization.signumDefaultParams_isAdmissible`,
  `Optimization.SignumState`, `Optimization.SignumState.init`, `Optimization.SignumState.init_def`,
  `Optimization.signumFirstMomentHat`, `Optimization.signumFirstMomentHat_def`,
  `Optimization.signumStep`, `Optimization.signumStep_def`,
  `Optimization.signumStep_params_eq_hat`, `Optimization.signumRollout`,
  `Optimization.signumRollout_add`, `Optimization.sign_signumFirstMomentHat_eq`,
  `Optimization.sign_signumFirstMomentHat_signumStep_eq`,
  `Optimization.signumStep_params_of_zero`,
  `Optimization.signumStep_params_of_zero_of_weightDecay_zero`,
  `Optimization.abs_signumStep_params_sub_le`,
  `Optimization.signumRollout_init_firstMoment_eq_emaRollout`.
- **Static regret & summation by parts**: `Optimization.staticRegret`,
  `Optimization.staticRegret_def`, `Optimization.staticRegret_zero`,
  `Optimization.staticRegret_succ`, `Optimization.sub_le_sum_gradient_mul`,
  `Optimization.staticRegret_le_sum_gradient_mul`, `Optimization.sum_inv_sqrt_le`,
  `Optimization.sum_sqrt_Icc_le`, `Optimization.sum_pow_Icc_le`,
  `Optimization.sum_weighted_sq_sub_eq`, `Optimization.sum_weighted_sq_sub_le_of_nonneg`,
  `Optimization.sum_weighted_sq_sub_le_of_monotone`,
  `Optimization.sum_weighted_sq_sub_le_variation`.
- **Witnesses**: `Optimization.exists_signumParams_isAdmissible`,
  `Optimization.not_signumParams_isAdmissible_lr_zero`,
  `Optimization.exists_emaRollout_exceeds_of_beta_gt_one`,
  `Optimization.exists_nonconvex_violates_gradient_ineq`,
  `Optimization.exists_nonmonotone_weights_exceeds_telescoping`.

## References

* Yizhou Liu, Ziming Liu, Jeff Gore, *FOCUS: First Order Concentrated Updating Scheme*,
  arXiv:2501.12243 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Scalar sign identities and quadratic bounds -/

section ScalarSign

/-- The real sign function takes values in `{-1, 0, 1}`, hence has absolute value at most `1`. -/
theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- Polar identity `|x| * Real.sign x = x` for all `x : ℝ`. -/
theorem abs_mul_sign_self (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx]
    ring
  · simp
  · rw [abs_of_pos hx, Real.sign_of_pos hx]
    ring

/-- Polar identity `Real.sign x * x = |x|` for all `x : ℝ`. -/
theorem sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]
    ring

/-- Dividing by a strictly positive scalar `c > 0` preserves `Real.sign`. -/
theorem sign_div_pos {x c : ℝ} (hc : 0 < c) : Real.sign (x / c) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos hx hc), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (div_pos hx hc), Real.sign_of_pos hx]

/-- Quadratic step bound `(s₁ + γ * s₂) ^ 2 ≤ (1 + |γ|) ^ 2` whenever `|s₁| ≤ 1` and
`|s₂| ≤ 1`. -/
theorem sign_add_mul_sign_sq_le (s₁ s₂ γ : ℝ) (hs₁ : |s₁| ≤ 1) (hs₂ : |s₂| ≤ 1) :
    (s₁ + γ * s₂) ^ 2 ≤ (1 + |γ|) ^ 2 := by
  have htri : |s₁ + γ * s₂| ≤ 1 + |γ| := by
    calc
      |s₁ + γ * s₂| ≤ |s₁| + |γ * s₂| := abs_add_le s₁ (γ * s₂)
      _ = |s₁| + |γ| * |s₂| := by rw [abs_mul]
      _ ≤ 1 + |γ| * 1 := by gcongr
      _ = 1 + |γ| := by ring
  rw [← sq_abs (s₁ + γ * s₂)]
  nlinarith [abs_nonneg (s₁ + γ * s₂), abs_nonneg γ]

end ScalarSign

/-! ### Coordinatewise exponential moving averages -/

section EMA

variable {ι : Type*}

/-- One-step coordinatewise exponential moving average
`emaStep β m g i = β * m i + (1 - β) * g i`. -/
def emaStep (β : ℝ) (m g : ι → ℝ) : ι → ℝ :=
  fun i ↦ β * m i + (1 - β) * g i

/-- Definitional unfolding of `emaStep`. -/
theorem emaStep_def (β : ℝ) (m g : ι → ℝ) :
    emaStep β m g = fun i ↦ β * m i + (1 - β) * g i := rfl

@[simp, grind =]
theorem emaStep_apply (β : ℝ) (m g : ι → ℝ) (i : ι) :
    emaStep β m g i = β * m i + (1 - β) * g i := rfl

/-- 1-based exponential moving average rollout `emaRollout β g`: initialized at `0` at step `0`,
and updating `emaRollout β g (t + 1) = emaStep (β (t + 1)) (emaRollout β g t) (g (t + 1))`. -/
def emaRollout (β : ℕ → ℝ) (g : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => emaStep (β (t + 1)) (emaRollout β g t) (g (t + 1))

/-- Definitional equation for `emaRollout`. -/
theorem emaRollout_def (β : ℕ → ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    emaRollout β g t = match t with
      | 0 => 0
      | k + 1 => emaStep (β (k + 1)) (emaRollout β g k) (g (k + 1)) := by
  cases t <;> rfl

@[simp, grind =]
theorem emaRollout_zero (β : ℕ → ℝ) (g : ℕ → ι → ℝ) :
    emaRollout β g 0 = 0 := rfl

@[simp, grind =]
theorem emaRollout_succ (β : ℕ → ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    emaRollout β g (t + 1) =
      emaStep (β (t + 1)) (emaRollout β g t) (g (t + 1)) := rfl

private lemma one_sub_pow_pos_of_nonneg_of_lt_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {t : ℕ}
    (ht : t ≠ 0) : 0 < 1 - β ^ t := by
  linarith [pow_lt_one₀ h0 h1 ht]

/-- Closed-form exponential moving average rollout under constant decay `β` and constant input
`g₀ : ι → ℝ`. -/
theorem emaRollout_const (β : ℝ) (g₀ : ι → ℝ) (t : ℕ) (i : ι) :
    emaRollout (fun _ ↦ β) (fun _ ↦ g₀) t i = (1 - β ^ t) * g₀ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [emaRollout_succ, emaStep_apply, ih]
    ring

/-- Exact bias-correction cancellation for a constant-decay, constant-input exponential moving
average rollout when `0 ≤ β < 1` and `t ≠ 0`. -/
theorem emaHat_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (g₀ : ι → ℝ)
    {t : ℕ} (ht : t ≠ 0) (i : ι) :
    emaRollout (fun _ ↦ β) (fun _ ↦ g₀) t i / (1 - β ^ t) = g₀ i := by
  rw [emaRollout_const]
  have hden : 1 - β ^ t ≠ 0 := (one_sub_pow_pos_of_nonneg_of_lt_one hβ0 hβ1 ht).ne'
  field_simp [hden]

/-- Explicit geometric-series expansion of `emaRollout` with constant decay rate `β`:
`emaRollout (fun _ ↦ β) g t i = ∑ s ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - s) * g s i`. -/
theorem emaRollout_const_decay_eq_sum (β : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    emaRollout (fun _ ↦ β) g t i =
      ∑ s ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - s) * g s i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [emaRollout_succ, emaStep_apply, ih, Finset.sum_Icc_succ_top (by omega)]
    have hsum :
        ∑ s ∈ Finset.Icc 1 t, β * ((1 - β) * β ^ (t - s) * g s i) =
          ∑ s ∈ Finset.Icc 1 t, (1 - β) * β ^ (t + 1 - s) * g s i := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
      rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ]
      ring
    rw [Finset.mul_sum, hsum, Nat.sub_self, pow_zero]
    ring

/-- Bounded-gradient envelope for `emaRollout`: if `0 ≤ G`, `β t ∈ [0, 1]` for `1 ≤ t ≤ T`,
and `|g t i| ≤ G` for `1 ≤ t ≤ T`, then `|emaRollout β g t i| ≤ G` for all `t ≤ T`. -/
theorem abs_emaRollout_le {ι : Type*} {β : ℕ → ℝ} {g : ℕ → ι → ℝ} {T : ℕ} {G : ℝ}
    (hG : 0 ≤ G) (hβ0 : ∀ t ∈ Finset.Icc 1 T, 0 ≤ β t)
    (hβ1 : ∀ t ∈ Finset.Icc 1 T, β t ≤ 1)
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i, |g t i| ≤ G) :
    ∀ t ≤ T, ∀ i, |emaRollout β g t i| ≤ G := by
  intro t ht i
  induction t with
  | zero => simpa using hG
  | succ t ih =>
    have htT : t ≤ T := Nat.le_of_succ_le ht
    have hmem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩
    have h0 : 0 ≤ β (t + 1) := hβ0 (t + 1) hmem
    have h1 : 0 ≤ 1 - β (t + 1) := sub_nonneg.mpr (hβ1 (t + 1) hmem)
    have hih : |emaRollout β g t i| ≤ G := ih htT
    have hg' : |g (t + 1) i| ≤ G := hg (t + 1) hmem i
    rw [emaRollout_succ, emaStep_apply]
    calc
      |β (t + 1) * emaRollout β g t i + (1 - β (t + 1)) * g (t + 1) i|
        ≤ |β (t + 1) * emaRollout β g t i| + |(1 - β (t + 1)) * g (t + 1) i| :=
            abs_add_le _ _
      _ = β (t + 1) * |emaRollout β g t i| + (1 - β (t + 1)) * |g (t + 1) i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
      _ ≤ β (t + 1) * G + (1 - β (t + 1)) * G := by gcongr
      _ = G := by ring

end EMA

/-! ### Signum first-order optimizer -/

section Signum

/-- Hyperparameters of the Signum optimizer with decoupled weight decay: learning rate `lr` (`α`),
first-moment exponential decay rate `beta1` (`β₁`), and decoupled weight-decay coefficient
`weightDecay` (`λ`). -/
@[ext]
structure SignumParams where
  /-- Step size (learning rate) `α`. -/
  lr : ℝ
  /-- Exponential decay rate `β₁` for the first moment estimate. -/
  beta1 : ℝ
  /-- Decoupled weight-decay coefficient `λ`. -/
  weightDecay : ℝ

/-- Admissibility condition for Signum hyperparameters:
`0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1`. -/
def SignumParams.IsAdmissible (cfg : SignumParams) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1

@[simp, grind =]
theorem SignumParams.isAdmissible_iff (cfg : SignumParams) :
    cfg.IsAdmissible ↔ 0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 :=
  Iff.rfl

/-- Strict positivity of `lr` for admissible Signum parameters. -/
theorem SignumParams.IsAdmissible.lr_pos {cfg : SignumParams} (h : cfg.IsAdmissible) :
    0 < cfg.lr := h.1

/-- Nonnegativity of `beta1` for admissible Signum parameters. -/
theorem SignumParams.IsAdmissible.beta1_nonneg {cfg : SignumParams} (h : cfg.IsAdmissible) :
    0 ≤ cfg.beta1 := h.2.1

/-- Strict upper bound `beta1 < 1` for admissible Signum parameters. -/
theorem SignumParams.IsAdmissible.beta1_lt_one {cfg : SignumParams} (h : cfg.IsAdmissible) :
    cfg.beta1 < 1 := h.2.2

/-- Canonical default hyperparameters for Signum: `α = 10⁻³`, `β₁ = 0.9`, `λ = 0.01`. -/
noncomputable def signumDefaultParams : SignumParams where
  lr := 1 / 1000
  beta1 := 9 / 10
  weightDecay := 1 / 100

/-- Definitional unfolding of `signumDefaultParams`. -/
theorem signumDefaultParams_def :
    signumDefaultParams = { lr := 1 / 1000, beta1 := 9 / 10, weightDecay := 1 / 100 } := rfl

@[simp, grind =] theorem signumDefaultParams_lr : signumDefaultParams.lr = 1 / 1000 := rfl

@[simp, grind =] theorem signumDefaultParams_beta1 : signumDefaultParams.beta1 = 9 / 10 := rfl

@[simp, grind =] theorem signumDefaultParams_weightDecay :
    signumDefaultParams.weightDecay = 1 / 100 := rfl

/-- The canonical default Signum hyperparameters are admissible. -/
theorem signumDefaultParams_isAdmissible : signumDefaultParams.IsAdmissible := by
  rw [SignumParams.isAdmissible_iff]; norm_num

/-- State of the Signum optimizer over an arbitrary coordinate index type `ι`. -/
@[ext]
structure SignumState (ι : Type*) where
  /-- Number of completed update steps `t ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `θ_t : ι → ℝ`. -/
  params : ι → ℝ
  /-- Exponential moving average `m_t : ι → ℝ` of past gradients. -/
  firstMoment : ι → ℝ

/-- Initial Signum state at step `0` with parameter vector `θ₀` and zero first moment. -/
def SignumState.init {ι : Type*} (θ₀ : ι → ℝ) : SignumState ι := ⟨0, θ₀, 0⟩

/-- Definitional unfolding of `SignumState.init`. -/
theorem SignumState.init_def {ι : Type*} (θ₀ : ι → ℝ) :
    SignumState.init θ₀ = ⟨0, θ₀, 0⟩ := rfl

@[simp, grind =] theorem SignumState.init_step {ι : Type*} (θ₀ : ι → ℝ) :
    (SignumState.init θ₀).step = 0 := rfl

@[simp, grind =] theorem SignumState.init_params {ι : Type*} (θ₀ : ι → ℝ) :
    (SignumState.init θ₀).params = θ₀ := rfl

@[simp, grind =] theorem SignumState.init_firstMoment {ι : Type*} (θ₀ : ι → ℝ) :
    (SignumState.init θ₀).firstMoment = 0 := rfl

section SignumOps

variable {ι : Type*}

/-- Bias-corrected first moment `m̂_t(i) = m_t(i) / (1 - β₁ ^ t)`. Meaningful for `1 ≤ st.step`
and `cfg.beta1 ∈ [0, 1)`; at `st.step = 0`, Lean's totalized division returns `0`. -/
noncomputable def signumFirstMomentHat (cfg : SignumParams) (st : SignumState ι) (i : ι) : ℝ :=
  st.firstMoment i / (1 - cfg.beta1 ^ st.step)

/-- Definitional unfolding of `signumFirstMomentHat`. -/
theorem signumFirstMomentHat_def (cfg : SignumParams) (st : SignumState ι) (i : ι) :
    signumFirstMomentHat cfg st i = st.firstMoment i / (1 - cfg.beta1 ^ st.step) := rfl

/-- Single Signum transition from `st` under gradient `g : ι → ℝ`: increments `step` to `t + 1`,
updates the first-moment EMA `m`, forms `m̂_i = m_i / (1 - β₁ ^ (t + 1))`, and applies
`θ'_i = θ_i - α * (Real.sign (m̂_i) + λ * θ_i)`. -/
noncomputable def signumStep (cfg : SignumParams) (st : SignumState ι) (g : ι → ℝ) :
    SignumState ι :=
  let t := st.step + 1
  let m : ι → ℝ := emaStep cfg.beta1 st.firstMoment g
  let mHat : ι → ℝ := fun i ↦ m i / (1 - cfg.beta1 ^ t)
  { step := t
    params := fun i ↦ st.params i - cfg.lr * (Real.sign (mHat i) + cfg.weightDecay * st.params i)
    firstMoment := m }

/-- Definitional unfolding of `signumStep`. -/
theorem signumStep_def (cfg : SignumParams) (st : SignumState ι) (g : ι → ℝ) :
    signumStep cfg st g =
      { step := st.step + 1
        params := fun i ↦ st.params i - cfg.lr *
          (Real.sign ((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
            (1 - cfg.beta1 ^ (st.step + 1))) + cfg.weightDecay * st.params i)
        firstMoment := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i } :=
  rfl

@[simp, grind =] theorem signumStep_step (cfg : SignumParams) (st : SignumState ι) (g : ι → ℝ) :
    (signumStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =] theorem signumStep_firstMoment (cfg : SignumParams) (st : SignumState ι)
    (g : ι → ℝ) (i : ι) :
    (signumStep cfg st g).firstMoment i =
      cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i := rfl

@[simp, grind =] theorem signumStep_params (cfg : SignumParams) (st : SignumState ι) (g : ι → ℝ)
    (i : ι) :
    (signumStep cfg st g).params i = st.params i - cfg.lr *
      (Real.sign ((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
        (1 - cfg.beta1 ^ (st.step + 1))) + cfg.weightDecay * st.params i) := rfl

/-- Parameter update of `signumStep` expressed via `signumFirstMomentHat` of the post-step
state. -/
theorem signumStep_params_eq_hat (cfg : SignumParams) (st : SignumState ι) (g : ι → ℝ) (i : ι) :
    (signumStep cfg st g).params i = st.params i - cfg.lr *
      (Real.sign (signumFirstMomentHat cfg (signumStep cfg st g) i) +
        cfg.weightDecay * st.params i) := rfl

/-- `n`-step Signum rollout under a time-varying gradient oracle
`grad : ℕ → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def signumRollout (cfg : SignumParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) :
    ℕ → SignumState ι → SignumState ι
  | 0, st => st
  | n + 1, st =>
    let s := signumRollout cfg grad n st
    signumStep cfg s (grad s.step s.params)

@[simp, grind =] theorem signumRollout_zero (cfg : SignumParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (st : SignumState ι) :
    signumRollout cfg grad 0 st = st := rfl

@[simp, grind =] theorem signumRollout_succ (cfg : SignumParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (st : SignumState ι) :
    signumRollout cfg grad (n + 1) st =
      signumStep cfg (signumRollout cfg grad n st)
        (grad (signumRollout cfg grad n st).step (signumRollout cfg grad n st).params) := rfl

@[simp, grind =] theorem signumRollout_step (cfg : SignumParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (st : SignumState ι) :
    (signumRollout cfg grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [signumRollout_succ, signumStep_step, ih]; omega

/-- Semigroup composition law for `signumRollout`. -/
theorem signumRollout_add (cfg : SignumParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (m n : ℕ) (st : SignumState ι) :
    signumRollout cfg grad (m + n) st =
      signumRollout cfg grad n (signumRollout cfg grad m st) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, signumRollout_succ, signumRollout_succ, ih]

/-- Under admissible hyperparameters and `st.step ≠ 0`, the bias-corrected moment
`signumFirstMomentHat cfg st i` has the exact same sign as `st.firstMoment i`. -/
theorem sign_signumFirstMomentHat_eq (cfg : SignumParams) (st : SignumState ι) (i : ι)
    (hcfg : cfg.IsAdmissible) (ht : st.step ≠ 0) :
    Real.sign (signumFirstMomentHat cfg st i) = Real.sign (st.firstMoment i) := by
  rw [signumFirstMomentHat_def]
  exact sign_div_pos (one_sub_pow_pos_of_nonneg_of_lt_one hcfg.beta1_nonneg hcfg.beta1_lt_one ht)

/-- Post-step bias-correction sign invariance: after any `signumStep` under admissible parameters,
`Real.sign (signumFirstMomentHat cfg (signumStep cfg st g) i) =
Real.sign ((signumStep cfg st g).firstMoment i)`. -/
theorem sign_signumFirstMomentHat_signumStep_eq (cfg : SignumParams) (st : SignumState ι)
    (g : ι → ℝ) (i : ι) (hcfg : cfg.IsAdmissible) :
    Real.sign (signumFirstMomentHat cfg (signumStep cfg st g) i) =
      Real.sign ((signumStep cfg st g).firstMoment i) :=
  sign_signumFirstMomentHat_eq cfg (signumStep cfg st g) i hcfg (Nat.succ_ne_zero _)

/-- When both `st.firstMoment i = 0` and `g i = 0`, the sign update vanishes and `signumStep`
shrinks coordinate `i` purely by the weight-decay factor `(1 - cfg.lr * cfg.weightDecay)`. -/
theorem signumStep_params_of_zero (cfg : SignumParams) (st : SignumState ι) (g : ι → ℝ) (i : ι)
    (hm : st.firstMoment i = 0) (hg : g i = 0) :
    (signumStep cfg st g).params i = (1 - cfg.lr * cfg.weightDecay) * st.params i := by
  simp only [signumStep_params, hm, hg, mul_zero, add_zero, zero_div, Real.sign_zero, zero_add]
  ring

/-- When `st.firstMoment i = 0`, `g i = 0`, and `cfg.weightDecay = 0`, `signumStep` leaves
coordinate `i` fixed. -/
theorem signumStep_params_of_zero_of_weightDecay_zero (cfg : SignumParams) (st : SignumState ι)
    (g : ι → ℝ) (i : ι) (hm : st.firstMoment i = 0) (hg : g i = 0)
    (hwd : cfg.weightDecay = 0) :
    (signumStep cfg st g).params i = st.params i := by
  rw [signumStep_params_of_zero cfg st g i hm hg, hwd]
  ring

/-- Per-coordinate step magnitude bound under admissible hyperparameters:
`|(signumStep cfg st g).params i - st.params i| ≤
  cfg.lr * (1 + |cfg.weightDecay| * |st.params i|)`. -/
theorem abs_signumStep_params_sub_le (cfg : SignumParams) (st : SignumState ι)
    (g : ι → ℝ) (i : ι) (hcfg : cfg.IsAdmissible) :
    |(signumStep cfg st g).params i - st.params i| ≤
      cfg.lr * (1 + |cfg.weightDecay| * |st.params i|) := by
  rw [signumStep_params_eq_hat, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hcfg.lr_pos]
  have htri : |Real.sign (signumFirstMomentHat cfg (signumStep cfg st g) i) +
      cfg.weightDecay * st.params i| ≤ 1 + |cfg.weightDecay| * |st.params i| := by
    calc
      |Real.sign (signumFirstMomentHat cfg (signumStep cfg st g) i) +
          cfg.weightDecay * st.params i|
        ≤ |Real.sign (signumFirstMomentHat cfg (signumStep cfg st g) i)| +
            |cfg.weightDecay * st.params i| := abs_add_le _ _
      _ = |Real.sign (signumFirstMomentHat cfg (signumStep cfg st g) i)| +
            |cfg.weightDecay| * |st.params i| := by rw [abs_mul]
      _ ≤ 1 + |cfg.weightDecay| * |st.params i| := by
            linarith [abs_sign_le_one (signumFirstMomentHat cfg (signumStep cfg st g) i)]
  exact mul_le_mul_of_nonneg_left htri hcfg.lr_pos.le

/-- Along any rollout initialized at `SignumState.init θ₀`, the first-moment trajectory equals
`emaRollout` with constant decay `cfg.beta1` driven by the realized 1-based gradient sequence. -/
theorem signumRollout_init_firstMoment_eq_emaRollout (cfg : SignumParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ) (n : ℕ) :
    (signumRollout cfg grad n (SignumState.init θ₀)).firstMoment =
      emaRollout (fun _ ↦ cfg.beta1)
        (fun k ↦ grad (k - 1) (signumRollout cfg grad (k - 1) (SignumState.init θ₀)).params)
        n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext i
    rw [signumRollout_succ, signumStep_firstMoment, signumRollout_step, SignumState.init_step,
      Nat.zero_add, emaRollout_succ, emaStep_apply, ih]
    simp

end SignumOps

end Signum

/-! ### Online convex optimization static regret and summation by parts -/

section StaticRegret

/-- Online convex optimization static regret over rounds `1, ..., T` against comparator
`θStar : E`:
`staticRegret L θ θStar T = ∑ t ∈ Finset.Icc 1 T, (L t (θ t) - L t θStar)`. -/
def staticRegret {E : Type*} (L : ℕ → E → ℝ) (θ : ℕ → E) (θStar : E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (L t (θ t) - L t θStar)

/-- Definitional unfolding of `staticRegret`. -/
theorem staticRegret_def {E : Type*} (L : ℕ → E → ℝ) (θ : ℕ → E) (θStar : E) (T : ℕ) :
    staticRegret L θ θStar T = ∑ t ∈ Finset.Icc 1 T, (L t (θ t) - L t θStar) := rfl

@[simp, grind =]
theorem staticRegret_zero {E : Type*} (L : ℕ → E → ℝ) (θ : ℕ → E) (θStar : E) :
    staticRegret L θ θStar 0 = 0 := by
  simp [staticRegret_def]

/-- One-step recursion for `staticRegret`. -/
theorem staticRegret_succ {E : Type*} (L : ℕ → E → ℝ) (θ : ℕ → E) (θStar : E) (T : ℕ) :
    staticRegret L θ θStar (T + 1) =
      staticRegret L θ θStar T + (L (T + 1) (θ (T + 1)) - L (T + 1) θStar) := by
  rw [staticRegret_def, staticRegret_def, Finset.sum_Icc_succ_top (by omega)]

/-- Coordinatewise first-order convexity inequality on `EuclideanSpace ℝ (Fin d)`: if `f` is
convex on `Set.univ` and differentiable at `x`, then
`f x - f y ≤ ∑ i : Fin d, gradient f x i * (x i - y i)`. -/
theorem sub_le_sum_gradient_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ f x)
    (y : EuclideanSpace ℝ (Fin d)) :
    f x - f y ≤ ∑ i : Fin d, gradient f x i * (x i - y i) := by
  have hinner := ConvexOn.inner_gradient_sub_le hf hd y
  have hneg : inner ℝ (gradient f x) (x - y) = -inner ℝ (gradient f x) (y - x) := by
    rw [← inner_neg_right, neg_sub]
  have hsum : inner ℝ (gradient f x) (x - y) =
      ∑ i : Fin d, gradient f x i * (x i - y i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  linarith

/-- Linearized static regret bound on `EuclideanSpace ℝ (Fin d)` for differentiable convex
losses:
`staticRegret L θ θStar T ≤
  ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, gradient (L t) (θ t) i * (θ t i - θStar i)`. -/
theorem staticRegret_le_sum_gradient_mul {d : ℕ} {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin d)} {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ (L t) (θ t)) :
    staticRegret L θ θStar T ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, gradient (L t) (θ t) i * (θ t i - θStar i) := by
  rw [staticRegret_def]
  exact Finset.sum_le_sum fun t ht ↦
    sub_le_sum_gradient_mul (hconv t ht) (hdiff t ht) θStar

/-- Harmonic inverse-square-root sum bound:
`∑ t ∈ Finset.Icc 1 T, (Real.sqrt t)⁻¹ ≤ 2 * Real.sqrt T`. -/
theorem sum_inv_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (Real.sqrt t)⁻¹ ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : 0 < Real.sqrt ((T + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (T : ℝ) ≤ Real.sqrt ((T + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ T)
    have ha2 : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
    have hb2 : Real.sqrt ((T + 1 : ℕ) : ℝ) ^ 2 = (T : ℝ) + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg (T + 1))]; push_cast; ring
    have hstep : 2 * Real.sqrt (T : ℝ) + (Real.sqrt ((T + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * Real.sqrt ((T + 1 : ℕ) : ℝ) := by
      rw [← sub_nonneg]
      have hsq : 0 ≤ (Real.sqrt ((T + 1 : ℕ) : ℝ) - Real.sqrt (T : ℝ)) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ Real.sqrt ((T + 1 : ℕ) : ℝ) *
          (2 * Real.sqrt ((T + 1 : ℕ) : ℝ) -
            (2 * Real.sqrt (T : ℝ) + (Real.sqrt ((T + 1 : ℕ) : ℝ))⁻¹)) := by
        have hid :
            Real.sqrt ((T + 1 : ℕ) : ℝ) *
              (2 * Real.sqrt ((T + 1 : ℕ) : ℝ) -
                (2 * Real.sqrt (T : ℝ) + (Real.sqrt ((T + 1 : ℕ) : ℝ))⁻¹)) =
              2 * Real.sqrt ((T + 1 : ℕ) : ℝ) ^ 2 -
                2 * Real.sqrt ((T + 1 : ℕ) : ℝ) * Real.sqrt (T : ℝ) - 1 := by
          field_simp [hpos.ne']
          ring
        rw [hid]
        nlinarith
      exact nonneg_of_mul_nonneg_right hmul hpos
    linarith

/-- Square-root tail sum bound on `Finset.Icc 2 T`:
`∑ t ∈ Finset.Icc 2 T, Real.sqrt t ≤ ((T - 1 : ℕ) : ℝ) * Real.sqrt T`. -/
theorem sum_sqrt_Icc_le (T : ℕ) :
    ∑ t ∈ Finset.Icc 2 T, Real.sqrt t ≤ ((T - 1 : ℕ) : ℝ) * Real.sqrt T := by
  calc
    ∑ t ∈ Finset.Icc 2 T, Real.sqrt t
      ≤ ∑ _t ∈ Finset.Icc 2 T, Real.sqrt T := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2)
    _ = ((Finset.Icc 2 T).card : ℝ) * Real.sqrt T := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((T - 1 : ℕ) : ℝ) * Real.sqrt T := by
          rw [Nat.card_Icc]
          have hcard : T + 1 - 2 = T - 1 := by omega
          rw [hcard]

/-- Geometric tail sum bound on `Finset.Icc 1 T`: for `0 ≤ r < 1`,
`∑ t ∈ Finset.Icc 1 T, r ^ t ≤ r / (1 - r)`. -/
theorem sum_pow_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, r ^ t ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hid : (∑ t ∈ Finset.Icc 1 T, r ^ t) * (1 - r) = r - r ^ (T + 1) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
      ring
  rw [hid]
  linarith [pow_nonneg hr0 (T + 1)]

/-- Exact summation-by-parts identity for weighted forward differences over `Finset.Icc 1 (n + 1)`:
`∑ t ∈ Finset.Icc 1 (n + 1), w t * (Δ t - Δ (t + 1)) =
  w 1 * Δ 1 + (∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) * Δ t) -
    w (n + 1) * Δ (n + 2)`. -/
theorem sum_weighted_sq_sub_eq (w Δ : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 (n + 1), w t * (Δ t - Δ (t + 1)) =
      w 1 * Δ 1 + (∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) * Δ t) -
        w (n + 1) * Δ (n + 2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    conv_rhs => rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_succ_sub_one, Nat.add_zero]
    ring

/-- Unconditional summation-by-parts upper bound for nonnegative (not necessarily monotone)
weights `w : ℕ → ℝ`:
`∑ t ∈ Finset.Icc 1 T, w t * ((x t - xStar) ^ 2 - (x (t + 1) - xStar) ^ 2) ≤
  w 1 * (x 1 - xStar) ^ 2 + dInfSq * ∑ t ∈ Finset.Icc 2 T, w t`. -/
theorem sum_weighted_sq_sub_le_of_nonneg
    {w x : ℕ → ℝ} {xStar : ℝ} {T : ℕ} {dInfSq : ℝ}
    (hw1 : 0 ≤ w 1)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hx : ∀ t ∈ Finset.Icc 2 T, (x t - xStar) ^ 2 ≤ dInfSq) :
    ∑ t ∈ Finset.Icc 1 T, w t * ((x t - xStar) ^ 2 - (x (t + 1) - xStar) ^ 2) ≤
      w 1 * (x 1 - xStar) ^ 2 + dInfSq * ∑ t ∈ Finset.Icc 2 T, w t := by
  cases T with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.Icc_eq_empty_of_lt (by omega),
      Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero]
    positivity
  | succ n =>
    let Δ : ℕ → ℝ := fun t ↦ (x t - xStar) ^ 2
    change ∑ t ∈ Finset.Icc 1 (n + 1), w t * (Δ t - Δ (t + 1)) ≤
      w 1 * Δ 1 + dInfSq * ∑ t ∈ Finset.Icc 2 (n + 1), w t
    rw [sum_weighted_sq_sub_eq w Δ n]
    have hlast : 0 ≤ w (n + 1) * Δ (n + 2) :=
      mul_nonneg (hw (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)) (sq_nonneg _)
    have hmid : ∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) * Δ t ≤
        dInfSq * ∑ t ∈ Finset.Icc 2 (n + 1), w t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_bounds := Finset.mem_Icc.mp ht
      have hwt : 0 ≤ w t := hw t (Finset.mem_Icc.mpr ⟨by omega, ht_bounds.2⟩)
      have hwtm : 0 ≤ w (t - 1) := hw (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hstep1 : (w t - w (t - 1)) * Δ t ≤ w t * Δ t :=
        mul_le_mul_of_nonneg_right (sub_le_self _ hwtm) (sq_nonneg _)
      have hstep2 : w t * Δ t ≤ w t * dInfSq :=
        mul_le_mul_of_nonneg_left (hx t ht) hwt
      linarith
    linarith

/-- Positive-variation summation-by-parts bound for nonnegative weights `w : ℕ → ℝ`:
`∑ t ∈ Finset.Icc 1 T, w t * ((x t - xStar) ^ 2 - (x (t + 1) - xStar) ^ 2) ≤
  w 1 * (x 1 - xStar) ^ 2 + dInfSq * ∑ t ∈ Finset.Icc 2 T, max (w t - w (t - 1)) 0`. -/
theorem sum_weighted_sq_sub_le_variation
    {w x : ℕ → ℝ} {xStar : ℝ} {T : ℕ} {dInfSq : ℝ}
    (hw1 : 0 ≤ w 1)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hx : ∀ t ∈ Finset.Icc 2 T, (x t - xStar) ^ 2 ≤ dInfSq) :
    ∑ t ∈ Finset.Icc 1 T, w t * ((x t - xStar) ^ 2 - (x (t + 1) - xStar) ^ 2) ≤
      w 1 * (x 1 - xStar) ^ 2 + dInfSq * ∑ t ∈ Finset.Icc 2 T, max (w t - w (t - 1)) 0 := by
  cases T with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.Icc_eq_empty_of_lt (by omega),
      Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero]
    positivity
  | succ n =>
    let Δ : ℕ → ℝ := fun t ↦ (x t - xStar) ^ 2
    change ∑ t ∈ Finset.Icc 1 (n + 1), w t * (Δ t - Δ (t + 1)) ≤
      w 1 * Δ 1 + dInfSq * ∑ t ∈ Finset.Icc 2 (n + 1), max (w t - w (t - 1)) 0
    rw [sum_weighted_sq_sub_eq w Δ n]
    have hlast : 0 ≤ w (n + 1) * Δ (n + 2) :=
      mul_nonneg (hw (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)) (sq_nonneg _)
    have hmid : ∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) * Δ t ≤
        dInfSq * ∑ t ∈ Finset.Icc 2 (n + 1), max (w t - w (t - 1)) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hpos_var : 0 ≤ max (w t - w (t - 1)) 0 := le_max_right _ _
      have hstep1 : (w t - w (t - 1)) * Δ t ≤ max (w t - w (t - 1)) 0 * Δ t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have hstep2 : max (w t - w (t - 1)) 0 * Δ t ≤ max (w t - w (t - 1)) 0 * dInfSq :=
        mul_le_mul_of_nonneg_left (hx t ht) hpos_var
      linarith
    linarith

private lemma sum_Icc_sub_prev_eq (w : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) = w (n + 1) - w 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_succ_sub_one, Nat.add_zero]
    ring

/-- Monotone-weight telescoping summation-by-parts bound: if `0 ≤ w 1` and
`w (t - 1) ≤ w t` for all `2 ≤ t ≤ T`, then
`∑ t ∈ Finset.Icc 1 T, w t * ((x t - xStar) ^ 2 - (x (t + 1) - xStar) ^ 2) ≤
  w 1 * (x 1 - xStar) ^ 2 + (w (max 1 T) - w 1) * dInfSq`. -/
theorem sum_weighted_sq_sub_le_of_monotone
    {w x : ℕ → ℝ} {xStar : ℝ} {T : ℕ} {dInfSq : ℝ}
    (hw1 : 0 ≤ w 1)
    (hwMono : ∀ t ∈ Finset.Icc 2 T, w (t - 1) ≤ w t)
    (hx : ∀ t ∈ Finset.Icc 2 T, (x t - xStar) ^ 2 ≤ dInfSq) :
    ∑ t ∈ Finset.Icc 1 T, w t * ((x t - xStar) ^ 2 - (x (t + 1) - xStar) ^ 2) ≤
      w 1 * (x 1 - xStar) ^ 2 + (w (max 1 T) - w 1) * dInfSq := by
  cases T with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    simp only [Nat.max_zero, sub_self, zero_mul, add_zero]
    positivity
  | succ n =>
    have hmax : max 1 (n + 1) = n + 1 := Nat.max_eq_right (Nat.succ_pos n)
    rw [hmax]
    let Δ : ℕ → ℝ := fun t ↦ (x t - xStar) ^ 2
    change ∑ t ∈ Finset.Icc 1 (n + 1), w t * (Δ t - Δ (t + 1)) ≤
      w 1 * Δ 1 + (w (n + 1) - w 1) * dInfSq
    have hw_nonneg : ∀ t ∈ Finset.Icc 1 (n + 1), 0 ≤ w t := by
      intro t ht
      obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
      induction t with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le ht1 with h1k | hk
        · rw [← h1k]
          exact hw1
        · have hk1 : 1 ≤ k := by omega
          have hkn : k ≤ n + 1 := Nat.le_of_succ_le htn
          exact (ih (Finset.mem_Icc.mpr ⟨hk1, hkn⟩) hk1 hkn).trans
            (hwMono (k + 1) (Finset.mem_Icc.mpr ⟨by omega, htn⟩))
    rw [sum_weighted_sq_sub_eq w Δ n]
    have hlast : 0 ≤ w (n + 1) * Δ (n + 2) :=
      mul_nonneg (hw_nonneg (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)) (sq_nonneg _)
    have hmid : ∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) * Δ t ≤
        (w (n + 1) - w 1) * dInfSq := by
      calc
        ∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) * Δ t
          ≤ ∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1)) * dInfSq := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              exact mul_le_mul_of_nonneg_left (hx t ht) (sub_nonneg.mpr (hwMono t ht))
        _ = (∑ t ∈ Finset.Icc 2 (n + 1), (w t - w (t - 1))) * dInfSq := by
              rw [← Finset.sum_mul]
        _ = (w (n + 1) - w 1) * dInfSq := by rw [sum_Icc_sub_prev_eq]
    linarith

end StaticRegret

/-! ### Positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `SignumParams.IsAdmissible`. -/
theorem exists_signumParams_isAdmissible : ∃ cfg : SignumParams, cfg.IsAdmissible :=
  ⟨signumDefaultParams, signumDefaultParams_isAdmissible⟩

/-- Negative witness: `lr = 0` violates `SignumParams.IsAdmissible`. -/
theorem not_signumParams_isAdmissible_lr_zero :
    ¬ ({ lr := 0, beta1 := 9 / 10, weightDecay := 1 / 100 } : SignumParams).IsAdmissible := by
  rw [SignumParams.isAdmissible_iff]
  norm_num

/-- Sharpness witness for `abs_emaRollout_le`: when `1 < β t` on `1 ≤ t ≤ 2`, the EMA rollout
magnitude can exceed the uniform input bound `G`. -/
theorem exists_emaRollout_exceeds_of_beta_gt_one :
    ∃ (β : ℕ → ℝ) (g : ℕ → Unit → ℝ) (T : ℕ) (G : ℝ),
      0 ≤ G ∧ (∀ t ∈ Finset.Icc 1 T, 0 ≤ β t) ∧
        (∀ t ∈ Finset.Icc 1 T, 1 < β t) ∧
        (∀ t ∈ Finset.Icc 1 T, ∀ i, |g t i| ≤ G) ∧
        ∃ t ≤ T, ∃ i, G < |emaRollout β g t i| := by
  refine ⟨fun _ ↦ 2, fun _ _ ↦ 1, 2, 1, by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, 2, le_rfl, (), ?_⟩
  rw [emaRollout_succ, emaStep_apply, emaRollout_succ, emaStep_apply, emaRollout_zero,
    Pi.zero_apply]
  norm_num

/-- Sharpness witness for `sub_le_sum_gradient_mul`: for the smooth nonconvex function
`f x = - (x 0) ^ 2` on `EuclideanSpace ℝ (Fin 1)`, the coordinatewise tangent-plane inequality
fails strictly at `x = 0` and `y 0 = 1`. -/
theorem exists_nonconvex_violates_gradient_ineq :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x y : EuclideanSpace ℝ (Fin 1)),
      DifferentiableAt ℝ f x ∧ ¬ ConvexOn ℝ Set.univ f ∧
        ∑ i : Fin 1, gradient f x i * (x i - y i) < f x - f y := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ -(z 0) ^ 2
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hderiv0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x := by
    have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have hneg := (hL.pow 2).neg
    have hder : -((2 • x 0 ^ (2 - 1)) •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) = 0 := by
      have hx0 : x 0 = 0 := rfl
      rw [hx0]
      simp
    rwa [hder] at hneg
  have hdiff : DifferentiableAt ℝ f x := hderiv0.differentiableAt
  have hgrad0 : gradient f x = 0 := by
    rw [hderiv0.hasGradientAt.gradient, map_zero]
  have hineq : ∑ i : Fin 1, gradient f x i * (x i - y i) < f x - f y := by
    rw [hgrad0]
    simp [f, x, y]
  have hnonconv : ¬ ConvexOn ℝ Set.univ f := by
    intro hconv
    have hle := sub_le_sum_gradient_mul hconv hdiff y
    linarith
  exact ⟨f, x, y, hdiff, hnonconv, hineq⟩

/-- Sharpness witness for `sum_weighted_sq_sub_le_of_monotone`: when the nonnegative weight
sequence `w` is not nondecreasing (`w 1 = 1, w 2 = 0, w 3 = 2`), the telescoping bound
`w 1 * (x 1 - xStar) ^ 2 + (w 3 - w 1) * dInfSq` fails strictly (`3 > 2`). -/
theorem exists_nonmonotone_weights_exceeds_telescoping :
    ∃ (w x : ℕ → ℝ) (xStar dInfSq : ℝ),
      0 ≤ w 1 ∧ (∀ t ∈ Finset.Icc 1 3, 0 ≤ w t) ∧
        (∀ t ∈ Finset.Icc 2 3, (x t - xStar) ^ 2 ≤ dInfSq) ∧
        w 1 * (x 1 - xStar) ^ 2 + (w (max 1 3) - w 1) * dInfSq <
          ∑ t ∈ Finset.Icc 1 3, w t * ((x t - xStar) ^ 2 - (x (t + 1) - xStar) ^ 2) := by
  let w : ℕ → ℝ := fun t ↦ if t = 1 then 1 else if t = 3 then 2 else 0
  let x : ℕ → ℝ := fun t ↦ if t = 1 ∨ t = 3 then 1 else 0
  refine ⟨w, x, 0, 1, ?_, ?_, ?_, ?_⟩
  · simp [w]
  · intro t _
    dsimp [w]
    split_ifs <;> norm_num
  · intro t _
    dsimp [x]
    split_ifs <;> norm_num
  · have hmax : max 1 3 = 3 := rfl
    rw [hmax]
    have hsum : (∑ t ∈ Finset.Icc 1 3, w t * ((x t - 0) ^ 2 - (x (t + 1) - 0) ^ 2)) =
        w 1 * ((x 1 - 0) ^ 2 - (x 2 - 0) ^ 2) +
          w 2 * ((x 2 - 0) ^ 2 - (x 3 - 0) ^ 2) +
          w 3 * ((x 3 - 0) ^ 2 - (x 4 - 0) ^ 2) := by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      simp
    rw [hsum]
    norm_num [w, x]

end Witnesses

end Optimization

end
