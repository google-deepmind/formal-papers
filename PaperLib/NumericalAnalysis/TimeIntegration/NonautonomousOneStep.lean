module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Non-Autonomous One-Step Numerical Methods: Stability and Convergence

Discrete Grönwall stability and convergence theory for non-autonomous step-indexed one-step
time integrators `y_{m+1} = Φ m h (y_m)` on normed real vector spaces (Gautschi's theorems on
stability and consistency-implies-convergence, generalized with an additive coupled-system
perturbation rate `η`), together with explicit non-autonomous Euler specialization, autonomous
iteration bridges, and concrete non-vacuity and sharpness witnesses.

## Main declarations

- `NumericalAnalysis.nonautonomousRollout`, `NumericalAnalysis.nonautonomousRollout_congr`,
  `NumericalAnalysis.nonautonomousRollout_const_eq_iterate`: step-indexed non-autonomous rollout
  `Nat.rec y₀ (fun m y ↦ Φ m h y)`, congruence, and autonomous `Function.iterate` bridge.
- `NumericalAnalysis.nonautonomousIncrement`, `NumericalAnalysis.nonautonomousIncrement_const`,
  `NumericalAnalysis.eq_add_smul_nonautonomousIncrement`,
  `NumericalAnalysis.HasStepLipschitzIncrement`,
  `NumericalAnalysis.hasStepLipschitzIncrement_const`,
  `NumericalAnalysis.HasStepLipschitzIncrement.norm_sub_le`: step-indexed increment map, step
  reconstruction, uniform step-index Lipschitz increment predicate over `[0, N)`, and induced
  one-step `(1 + h * Λ)` Lipschitz bound.
- `NumericalAnalysis.norm_nonautonomousRollout_sub_le_geom_sum`,
  `NumericalAnalysis.norm_nonautonomousRollout_sub_le_gronwallEnvelope`,
  `NumericalAnalysis.norm_nonautonomousRollout_sub_perturbed_le_geom_sum`,
  `NumericalAnalysis.norm_nonautonomousRollout_sub_perturbed_le_gronwallEnvelope`,
  `NumericalAnalysis.norm_nonautonomous_stepPerturbed_sub_le_geom_sum`,
  `NumericalAnalysis.norm_nonautonomous_stepPerturbed_sub_le_gronwallEnvelope`,
  `NumericalAnalysis.norm_nonautonomousRollout_sub_rollout_le_gronwallEnvelope`: Gautschi
  stability theorems in finite geometric-sum and `gronwallEnvelope` forms for additive
  perturbations `δ m` and step-map perturbations `Φ₁` vs `Φ₂`.
- `NumericalAnalysis.norm_nonautonomousRollout_sub_exact_le_geom_sum`,
  `NumericalAnalysis.norm_nonautonomousRollout_sub_exact_le_gronwallEnvelope`,
  `NumericalAnalysis.norm_nonautonomousRollout_sub_exact_le_gronwallEnvelope_of_hasStepLipschitz`,
  `NumericalAnalysis.nonautonomousEulerStep`,
  `NumericalAnalysis.norm_nonautonomousEulerStep_sub_le_abs`,
  `NumericalAnalysis.norm_nonautonomousEulerStep_sub_le`,
  `NumericalAnalysis.hasStepLipschitzIncrement_nonautonomousEulerStep`,
  `NumericalAnalysis.norm_nonautonomousEulerStep_rollout_sub_exact_le_gronwallEnvelope`:
  consistency-plus-stability global convergence with local defect bound
  `C_loc * h ^ (p + 1) + h * η` and first-order specialization to non-autonomous explicit Euler.
- `NumericalAnalysis.hasStepLipschitzIncrement_eulerLinear`,
  `NumericalAnalysis.not_hasStepLipschitzIncrement_eulerLinear_zero`,
  `NumericalAnalysis.exists_hasStepLipschitzIncrement_and_not`,
  `NumericalAnalysis.norm_nonautonomousRollout_eulerScaling_sub_eq`: increment-Lipschitz sharpness
  witnesses on `[Nontrivial E]` and exact exponential growth scaling identity.

## References

* Ryan H. Vogt, Sarah Strikwerda, *Solving Bang-Bang Problems Using The Immersed Interface
  Method and Integer Programming*, arXiv:2104.08649 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Non-Autonomous Rollouts, Increment Maps, and Bridges -/

section RolloutAlgebraic
variable {E : Type*}

/-- Non-autonomous step-indexed one-step rollout advancing `y₀ : E` via
`y_{m+1} = Φ m h (y_m)` at step size `h : ℝ`. -/
@[expose] def nonautonomousRollout (Φ : ℕ → ℝ → E → E) (h : ℝ) (y₀ : E) : ℕ → E :=
  Nat.rec y₀ (fun m y ↦ Φ m h y)

/-- Definitional unfolding of `nonautonomousRollout`. -/
lemma nonautonomousRollout_def (Φ : ℕ → ℝ → E → E) (h : ℝ) (y₀ : E) :
    nonautonomousRollout Φ h y₀ = Nat.rec y₀ (fun m y ↦ Φ m h y) := rfl

/-- Base step `n = 0` of `nonautonomousRollout` equals `y₀`. -/
@[simp, grind =] lemma nonautonomousRollout_zero (Φ : ℕ → ℝ → E → E) (h : ℝ) (y₀ : E) :
    nonautonomousRollout Φ h y₀ 0 = y₀ := rfl

/-- Recursive step `m + 1` of `nonautonomousRollout` applies `Φ m h`. -/
@[simp, grind =] lemma nonautonomousRollout_succ (Φ : ℕ → ℝ → E → E) (h : ℝ) (y₀ : E) (m : ℕ) :
    nonautonomousRollout Φ h y₀ (m + 1) = Φ m h (nonautonomousRollout Φ h y₀ m) := rfl

/-- Congruence of `nonautonomousRollout` at step `n` when the step maps `Φ₁ m h` and `Φ₂ m h`
agree pointwise for every `m < n`. -/
theorem nonautonomousRollout_congr {Φ₁ Φ₂ : ℕ → ℝ → E → E} {h : ℝ} {y₀ : E} {n : ℕ}
    (hΦ : ∀ m < n, ∀ y : E, Φ₁ m h y = Φ₂ m h y) :
    nonautonomousRollout Φ₁ h y₀ n = nonautonomousRollout Φ₂ h y₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [nonautonomousRollout_succ, nonautonomousRollout_succ,
      ih (fun k hk ↦ hΦ k (Nat.lt_succ_of_lt hk)), hΦ m (Nat.lt_succ_self m)]

/-- Bridge to autonomous iteration: a step-independent family `fun _ ↦ Φ` rolled out for `n`
steps coincides with `(Φ h)^[n] y₀`. -/
theorem nonautonomousRollout_const_eq_iterate (Φ : ℝ → E → E) (h : ℝ) (y₀ : E) (n : ℕ) :
    nonautonomousRollout (fun _ ↦ Φ) h y₀ n = (Φ h)^[n] y₀ := by
  induction n with
  | zero => rfl
  | succ m ih => rw [nonautonomousRollout_succ, Function.iterate_succ_apply', ih]

end RolloutAlgebraic

section IncrementModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Step-indexed increment map `h⁻¹ • (Φ m h y - y)` for `h ≠ 0`, and `0` at `h = 0`. -/
@[expose] noncomputable def nonautonomousIncrement (Φ : ℕ → ℝ → E → E) (m : ℕ) (h : ℝ) (y : E) :
    E :=
  if h = 0 then 0 else h⁻¹ • (Φ m h y - y)

/-- Definitional unfolding of `nonautonomousIncrement`. -/
lemma nonautonomousIncrement_def (Φ : ℕ → ℝ → E → E) (m : ℕ) (h : ℝ) (y : E) :
    nonautonomousIncrement Φ m h y = if h = 0 then 0 else h⁻¹ • (Φ m h y - y) := rfl

/-- Totalized value of `nonautonomousIncrement` at step size `h = 0`. -/
@[simp, grind =] lemma nonautonomousIncrement_zero (Φ : ℕ → ℝ → E → E) (m : ℕ) (y : E) :
    nonautonomousIncrement Φ m 0 y = 0 := by simp [nonautonomousIncrement]

/-- Evaluation of `nonautonomousIncrement` at nonzero step size `h ≠ 0`. -/
@[simp, grind =] lemma nonautonomousIncrement_of_ne_zero (Φ : ℕ → ℝ → E → E) (m : ℕ)
    {h : ℝ} (hh : h ≠ 0) (y : E) :
    nonautonomousIncrement Φ m h y = h⁻¹ • (Φ m h y - y) := by simp [nonautonomousIncrement, hh]

/-- For a step-independent family `fun _ ↦ Φ`, `nonautonomousIncrement` reduces to
`oneStepIncrement Φ h y`. -/
theorem nonautonomousIncrement_const (Φ : ℝ → E → E) (m : ℕ) (h : ℝ) (y : E) :
    nonautonomousIncrement (fun _ ↦ Φ) m h y = oneStepIncrement Φ h y := by
  by_cases hh : h = 0
  · subst hh; simp
  · rw [nonautonomousIncrement_of_ne_zero _ m hh, oneStepIncrement_of_ne_zero _ hh]

/-- For `h ≠ 0`, a non-autonomous one-step map reconstructs as
`Φ m h y = y + h • nonautonomousIncrement Φ m h y`. -/
theorem eq_add_smul_nonautonomousIncrement (Φ : ℕ → ℝ → E → E) (m : ℕ) {h : ℝ} (hh : h ≠ 0)
    (y : E) : Φ m h y = y + h • nonautonomousIncrement Φ m h y := by
  rw [nonautonomousIncrement_of_ne_zero Φ m hh y, smul_smul, mul_inv_cancel₀ hh, one_smul,
    add_sub_cancel]

end IncrementModule

section IncrementLipschitz
variable {E : Type*} [NormedAddCommGroup E]

section ModulePredicate
variable [Module ℝ E]

/-- A non-autonomous step family `Φ : ℕ → ℝ → E → E` has step-index Lipschitz increment constant
`Λ` over steps `m < N` at step size `h` if every increment `nonautonomousIncrement Φ m h` (`m < N`)
is `Λ`-Lipschitz. -/
@[expose] def HasStepLipschitzIncrement (Φ : ℕ → ℝ → E → E) (N : ℕ) (h Λ : ℝ) : Prop :=
  ∀ m < N, ∀ u v : E,
    ‖nonautonomousIncrement Φ m h u - nonautonomousIncrement Φ m h v‖ ≤ Λ * ‖u - v‖

/-- Definitional equality unfolding `HasStepLipschitzIncrement`. -/
lemma hasStepLipschitzIncrement_def (Φ : ℕ → ℝ → E → E) (N : ℕ) (h Λ : ℝ) :
    HasStepLipschitzIncrement Φ N h Λ =
      (∀ m < N, ∀ u v : E,
        ‖nonautonomousIncrement Φ m h u - nonautonomousIncrement Φ m h v‖ ≤ Λ * ‖u - v‖) := rfl

/-- Characterization of `HasStepLipschitzIncrement` via step-uniform Lipschitz bounds on
`nonautonomousIncrement Φ m h` for `m < N`. -/
@[grind =] lemma hasStepLipschitzIncrement_iff {Φ : ℕ → ℝ → E → E} {N : ℕ} {h Λ : ℝ} :
    HasStepLipschitzIncrement Φ N h Λ ↔
      ∀ m < N, ∀ u v : E,
        ‖nonautonomousIncrement Φ m h u - nonautonomousIncrement Φ m h v‖ ≤ Λ * ‖u - v‖ :=
  Iff.rfl

/-- Horizon monotonicity of `HasStepLipschitzIncrement`: restricting `N` to `M ≤ N` preserves the
Lipschitz increment constant `Λ`. -/
theorem HasStepLipschitzIncrement.mono {Φ : ℕ → ℝ → E → E} {M N : ℕ} {h Λ : ℝ}
    (hΦ : HasStepLipschitzIncrement Φ N h Λ) (hMN : M ≤ N) :
    HasStepLipschitzIncrement Φ M h Λ :=
  fun m hm ↦ hΦ m (lt_of_lt_of_le hm hMN)

end ModulePredicate

section NormedSpaceStep
variable [NormedSpace ℝ E]

/-- Autonomous bridge: if `Φ : ℝ → E → E` satisfies `HasLipschitzIncrement Φ h₀ Λ` and
`h ∈ (0, h₀]`, then `fun _ ↦ Φ` satisfies `HasStepLipschitzIncrement (fun _ ↦ Φ) N h Λ` for
every horizon `N`. -/
theorem hasStepLipschitzIncrement_const {Φ : ℝ → E → E} {h₀ Λ h : ℝ}
    (hΦ : HasLipschitzIncrement Φ h₀ Λ) (hh : h ∈ Set.Ioc 0 h₀) (N : ℕ) :
    HasStepLipschitzIncrement (fun _ ↦ Φ) N h Λ := fun m _ u v ↦ by
  rw [nonautonomousIncrement_const, nonautonomousIncrement_const]
  exact hΦ h hh u v

/-- If `Φ` satisfies `HasStepLipschitzIncrement Φ N h Λ` and `0 < h`, then for every `m < N`,
`Φ m h` is `(1 + h * Λ)`-Lipschitz. -/
theorem HasStepLipschitzIncrement.norm_sub_le {Φ : ℕ → ℝ → E → E} {N : ℕ} {h Λ : ℝ}
    (hΦ : HasStepLipschitzIncrement Φ N h Λ) {m : ℕ} (hm : m < N) (hh : 0 < h) (u v : E) :
    ‖Φ m h u - Φ m h v‖ ≤ (1 + h * Λ) * ‖u - v‖ := by
  rw [eq_add_smul_nonautonomousIncrement Φ m hh.ne' u,
    eq_add_smul_nonautonomousIncrement Φ m hh.ne' v]
  have hsplit : u + h • nonautonomousIncrement Φ m h u - (v + h • nonautonomousIncrement Φ m h v) =
      (u - v) + h • (nonautonomousIncrement Φ m h u - nonautonomousIncrement Φ m h v) := by
    rw [smul_sub]
    abel
  have hnorm := hsplit ▸ norm_add_le (u - v)
    (h • (nonautonomousIncrement Φ m h u - nonautonomousIncrement Φ m h v))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hnorm
  linarith [mul_le_mul_of_nonneg_left (hΦ m hm u v) hh.le]

end NormedSpaceStep
end IncrementLipschitz

/-! ### Gautschi Stability of Non-Autonomous One-Step Methods -/

section NormedGroupStability
variable {E : Type*} [NormedAddCommGroup E]

/-- **Gautschi Stability Theorem (Finite Geometric-Sum Form)**: if `u` satisfies
`u (m + 1) = Φ m h (u m)` from `u 0 = u₀`, `v` follows `v (m + 1) = Φ m h (v m) + δ m` for `m < n`,
each `Φ m h` is `(1 + h * Λ)`-Lipschitz (`0 ≤ h`, `0 ≤ Λ`), and `‖δ m‖ ≤ Δ` for `m < n`, then
`‖u n - v n‖ ≤ (1 + h * Λ) ^ n * ‖u₀ - v 0‖ + Δ * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j`. -/
theorem norm_nonautonomousRollout_sub_le_geom_sum {Φ : ℕ → ℝ → E → E} {u v δ : ℕ → E}
    {h Λ Δ : ℝ} {n : ℕ} {u₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hu₀ : u 0 = u₀)
    (hu : ∀ m < n, u (m + 1) = Φ m h (u m))
    (hv : ∀ m < n, v (m + 1) = Φ m h (v m) + δ m)
    (hstab : ∀ m < n, ∀ x y : E, ‖Φ m h x - Φ m h y‖ ≤ (1 + h * Λ) * ‖x - y‖)
    (hδ : ∀ m < n, ‖δ m‖ ≤ Δ) :
    ‖u n - v n‖ ≤ (1 + h * Λ) ^ n * ‖u₀ - v 0‖ + Δ * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
  induction n with
  | zero => simp [hu₀]
  | succ m ih =>
    have hm_ih := ih (fun k hk ↦ hu k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hv k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstab k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hδ k (Nat.lt_succ_of_lt hk))
    rw [hu m (Nat.lt_succ_self m), hv m (Nat.lt_succ_self m)]
    have hsplit : Φ m h (u m) - (Φ m h (v m) + δ m) = (Φ m h (u m) - Φ m h (v m)) - δ m := by
      abel
    calc
      ‖Φ m h (u m) - (Φ m h (v m) + δ m)‖
          ≤ ‖Φ m h (u m) - Φ m h (v m)‖ + ‖δ m‖ := hsplit ▸ norm_sub_le _ _
      _ ≤ (1 + h * Λ) * ‖u m - v m‖ + Δ :=
        add_le_add (hstab m (Nat.lt_succ_self m) (u m) (v m)) (hδ m (Nat.lt_succ_self m))
      _ ≤ (1 + h * Λ) * ((1 + h * Λ) ^ m * ‖u₀ - v 0‖ +
            Δ * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) + Δ :=
        add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
      _ = (1 + h * Λ) ^ (m + 1) * ‖u₀ - v 0‖ +
            Δ * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
        rw [Finset.sum_range_succ']
        simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
        ring

/-- **Gautschi Stability Theorem (Exponential `gronwallEnvelope` Form)**: under the hypotheses of
`norm_nonautonomousRollout_sub_le_geom_sum` with `‖δ m‖ ≤ h * C_err` (`0 ≤ C_err`),
`‖u n - v n‖ ≤ Real.exp (Λ * (n * h)) * ‖u₀ - v 0‖ + C_err * gronwallEnvelope Λ (n * h)`. -/
theorem norm_nonautonomousRollout_sub_le_gronwallEnvelope {Φ : ℕ → ℝ → E → E} {u v δ : ℕ → E}
    {h Λ C_err : ℝ} {n : ℕ} {u₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_err)
    (hu₀ : u 0 = u₀)
    (hu : ∀ m < n, u (m + 1) = Φ m h (u m))
    (hv : ∀ m < n, v (m + 1) = Φ m h (v m) + δ m)
    (hstab : ∀ m < n, ∀ x y : E, ‖Φ m h x - Φ m h y‖ ≤ (1 + h * Λ) * ‖x - y‖)
    (hδ : ∀ m < n, ‖δ m‖ ≤ h * C_err) :
    ‖u n - v n‖ ≤ Real.exp (Λ * (n * h)) * ‖u₀ - v 0‖ + C_err * gronwallEnvelope Λ (n * h) := by
  have hgeom := norm_nonautonomousRollout_sub_le_geom_sum hh hΛ hu₀ hu hv hstab hδ
  have hpow := PaperLib.NumericalAnalysis.pow_one_add_mul_le_exp hh hΛ n
  calc
    ‖u n - v n‖
        ≤ (1 + h * Λ) ^ n * ‖u₀ - v 0‖ +
            C_err * (h * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) :=
          hgeom.trans_eq (by ring)
    _ ≤ Real.exp (Λ * (n * h)) * ‖u₀ - v 0‖ + C_err * gronwallEnvelope Λ (n * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          (PaperLib.NumericalAnalysis.mul_geom_sum_le_gronwallEnvelope hh hΛ n) hC)

/-- Direct `nonautonomousRollout` specialization of `norm_nonautonomousRollout_sub_le_geom_sum`
for an exact rollout compared against an additively perturbed sequence `v`. -/
theorem norm_nonautonomousRollout_sub_perturbed_le_geom_sum {Φ : ℕ → ℝ → E → E} {v δ : ℕ → E}
    {h Λ Δ : ℝ} {n : ℕ} {u₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hv : ∀ m < n, v (m + 1) = Φ m h (v m) + δ m)
    (hstab : ∀ m < n, ∀ x y : E, ‖Φ m h x - Φ m h y‖ ≤ (1 + h * Λ) * ‖x - y‖)
    (hδ : ∀ m < n, ‖δ m‖ ≤ Δ) :
    ‖nonautonomousRollout Φ h u₀ n - v n‖ ≤
      (1 + h * Λ) ^ n * ‖u₀ - v 0‖ + Δ * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j :=
  norm_nonautonomousRollout_sub_le_geom_sum hh hΛ rfl
    (fun m _ ↦ nonautonomousRollout_succ Φ h u₀ m) hv hstab hδ

/-- Direct `nonautonomousRollout` specialization of
`norm_nonautonomousRollout_sub_le_gronwallEnvelope` for an exact rollout vs. `v`. -/
theorem norm_nonautonomousRollout_sub_perturbed_le_gronwallEnvelope {Φ : ℕ → ℝ → E → E}
    {v δ : ℕ → E} {h Λ C_err : ℝ} {n : ℕ} {u₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_err)
    (hv : ∀ m < n, v (m + 1) = Φ m h (v m) + δ m)
    (hstab : ∀ m < n, ∀ x y : E, ‖Φ m h x - Φ m h y‖ ≤ (1 + h * Λ) * ‖x - y‖)
    (hδ : ∀ m < n, ‖δ m‖ ≤ h * C_err) :
    ‖nonautonomousRollout Φ h u₀ n - v n‖ ≤
      Real.exp (Λ * (n * h)) * ‖u₀ - v 0‖ + C_err * gronwallEnvelope Λ (n * h) :=
  norm_nonautonomousRollout_sub_le_gronwallEnvelope hh hΛ hC rfl
    (fun m _ ↦ nonautonomousRollout_succ Φ h u₀ m) hv hstab hδ

/-- Stability under step-map perturbation (finite geometric-sum form): if `u` advances by `Φ₁`,
`v` advances by `Φ₂`, each `Φ₁ m h` is `(1 + h * Λ)`-Lipschitz, and the step discrepancy along
`v` satisfies `‖Φ₁ m h (v m) - Φ₂ m h (v m)‖ ≤ Δ` for `m < n`, then
`‖u n - v n‖ ≤ (1 + h * Λ) ^ n * ‖u₀ - v 0‖ + Δ * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j`. -/
theorem norm_nonautonomous_stepPerturbed_sub_le_geom_sum {Φ₁ Φ₂ : ℕ → ℝ → E → E} {u v : ℕ → E}
    {h Λ Δ : ℝ} {n : ℕ} {u₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hu₀ : u 0 = u₀)
    (hu : ∀ m < n, u (m + 1) = Φ₁ m h (u m))
    (hv : ∀ m < n, v (m + 1) = Φ₂ m h (v m))
    (hstab : ∀ m < n, ∀ x y : E, ‖Φ₁ m h x - Φ₁ m h y‖ ≤ (1 + h * Λ) * ‖x - y‖)
    (hpert : ∀ m < n, ‖Φ₁ m h (v m) - Φ₂ m h (v m)‖ ≤ Δ) :
    ‖u n - v n‖ ≤ (1 + h * Λ) ^ n * ‖u₀ - v 0‖ + Δ * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
  refine norm_nonautonomousRollout_sub_le_geom_sum
    (δ := fun m ↦ Φ₂ m h (v m) - Φ₁ m h (v m)) hh hΛ hu₀ hu (fun m hm ↦ ?_) hstab (fun m hm ↦ ?_)
  · rw [hv m hm, add_sub_cancel]
  · rw [norm_sub_rev]; exact hpert m hm

/-- Stability under step-map perturbation (`gronwallEnvelope` form): if `u` advances by `Φ₁`,
`v` advances by `Φ₂`, each `Φ₁ m h` is `(1 + h * Λ)`-Lipschitz, and
`‖Φ₁ m h (v m) - Φ₂ m h (v m)‖ ≤ h * C_err` (`0 ≤ C_err`) for `m < n`, then
`‖u n - v n‖ ≤ Real.exp (Λ * (n * h)) * ‖u₀ - v 0‖ + C_err * gronwallEnvelope Λ (n * h)`. -/
theorem norm_nonautonomous_stepPerturbed_sub_le_gronwallEnvelope {Φ₁ Φ₂ : ℕ → ℝ → E → E}
    {u v : ℕ → E} {h Λ C_err : ℝ} {n : ℕ} {u₀ : E}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_err)
    (hu₀ : u 0 = u₀)
    (hu : ∀ m < n, u (m + 1) = Φ₁ m h (u m))
    (hv : ∀ m < n, v (m + 1) = Φ₂ m h (v m))
    (hstab : ∀ m < n, ∀ x y : E, ‖Φ₁ m h x - Φ₁ m h y‖ ≤ (1 + h * Λ) * ‖x - y‖)
    (hpert : ∀ m < n, ‖Φ₁ m h (v m) - Φ₂ m h (v m)‖ ≤ h * C_err) :
    ‖u n - v n‖ ≤ Real.exp (Λ * (n * h)) * ‖u₀ - v 0‖ + C_err * gronwallEnvelope Λ (n * h) := by
  refine norm_nonautonomousRollout_sub_le_gronwallEnvelope
    (δ := fun m ↦ Φ₂ m h (v m) - Φ₁ m h (v m)) hh hΛ hC hu₀ hu (fun m hm ↦ ?_) hstab
    (fun m hm ↦ ?_)
  · rw [hv m hm, add_sub_cancel]
  · rw [norm_sub_rev]; exact hpert m hm

/-- Rollout-to-rollout stability under step-map perturbation: if `Φ₁ m h` is `(1 + h * Λ)`-Lipschitz
and `‖Φ₁ m h (v_m) - Φ₂ m h (v_m)‖ ≤ h * C_err` along `v_m = nonautonomousRollout Φ₂ h v₀ m`, then
`‖nonautonomousRollout Φ₁ h u₀ n - nonautonomousRollout Φ₂ h v₀ n‖` obeys the exponential
Grönwall stability bound. -/
theorem norm_nonautonomousRollout_sub_rollout_le_gronwallEnvelope {Φ₁ Φ₂ : ℕ → ℝ → E → E}
    {h Λ C_err : ℝ} {n : ℕ} {u₀ v₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_err)
    (hstab : ∀ m < n, ∀ x y : E, ‖Φ₁ m h x - Φ₁ m h y‖ ≤ (1 + h * Λ) * ‖x - y‖)
    (hpert : ∀ m < n,
      ‖Φ₁ m h (nonautonomousRollout Φ₂ h v₀ m) - Φ₂ m h (nonautonomousRollout Φ₂ h v₀ m)‖ ≤
        h * C_err) :
    ‖nonautonomousRollout Φ₁ h u₀ n - nonautonomousRollout Φ₂ h v₀ n‖ ≤
      Real.exp (Λ * (n * h)) * ‖u₀ - v₀‖ + C_err * gronwallEnvelope Λ (n * h) :=
  norm_nonautonomous_stepPerturbed_sub_le_gronwallEnvelope hh hΛ hC rfl
    (fun m _ ↦ nonautonomousRollout_succ Φ₁ h u₀ m)
    (fun m _ ↦ nonautonomousRollout_succ Φ₂ h v₀ m) hstab hpert

/-! ### Gautschi Convergence (Consistency + Stability, with Coupled Perturbation `η`) -/

/-- **Gautschi Convergence Theorem (Finite Geometric-Sum Form)**: if each `Φ m h` is
`(1 + h * Λ)`-Lipschitz (`0 ≤ h`, `0 ≤ Λ`) and the local defect of `Φ` along `y` satisfies
`‖Φ m h (y m) - y (m + 1)‖ ≤ C_loc * h ^ (p + 1) + h * η` for `m < n`, then
`‖nonautonomousRollout Φ h y₀ n - y n‖ ≤`
`(1 + h * Λ) ^ n * ‖y₀ - y 0‖ + (C_loc * h ^ (p + 1) + h * η) * ∑ j < n, (1 + h * Λ) ^ j`. -/
theorem norm_nonautonomousRollout_sub_exact_le_geom_sum {Φ : ℕ → ℝ → E → E} {y : ℕ → E}
    {h Λ C_loc η : ℝ} {p n : ℕ} {y₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hstab : ∀ m < n, ∀ u v : E, ‖Φ m h u - Φ m h v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (hloc : ∀ m < n, ‖Φ m h (y m) - y (m + 1)‖ ≤ C_loc * h ^ (p + 1) + h * η) :
    ‖nonautonomousRollout Φ h y₀ n - y n‖ ≤
      (1 + h * Λ) ^ n * ‖y₀ - y 0‖ +
        (C_loc * h ^ (p + 1) + h * η) * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
  refine norm_nonautonomousRollout_sub_perturbed_le_geom_sum
    (δ := fun m ↦ y (m + 1) - Φ m h (y m)) hh hΛ (fun _ _ ↦ (add_sub_cancel _ _).symm) hstab
    (fun m hm ↦ ?_)
  rw [norm_sub_rev]
  exact hloc m hm

/-- **Gautschi Convergence Theorem (Exponential `gronwallEnvelope` Form)**: if each `Φ m h` is
`(1 + h * Λ)`-Lipschitz (`0 ≤ h`, `0 ≤ Λ`) and the local defect of `Φ` along `y` satisfies
`‖Φ m h (y m) - y (m + 1)‖ ≤ C_loc * h ^ (p + 1) + h * η` (`0 ≤ C_loc`, `0 ≤ η`) for `m < n`, then
`‖nonautonomousRollout Φ h y₀ n - y n‖ ≤`
`Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + (C_loc * h ^ p + η) * gronwallEnvelope Λ (n * h)`. -/
theorem norm_nonautonomousRollout_sub_exact_le_gronwallEnvelope {Φ : ℕ → ℝ → E → E} {y : ℕ → E}
    {h Λ C_loc η : ℝ} {p n : ℕ} {y₀ : E} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hη : 0 ≤ η)
    (hstab : ∀ m < n, ∀ u v : E, ‖Φ m h u - Φ m h v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (hloc : ∀ m < n, ‖Φ m h (y m) - y (m + 1)‖ ≤ C_loc * h ^ (p + 1) + h * η) :
    ‖nonautonomousRollout Φ h y₀ n - y n‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + (C_loc * h ^ p + η) * gronwallEnvelope Λ (n * h) := by
  refine norm_nonautonomousRollout_sub_perturbed_le_gronwallEnvelope
    (δ := fun m ↦ y (m + 1) - Φ m h (y m)) hh hΛ (by positivity)
    (fun _ _ ↦ (add_sub_cancel _ _).symm) hstab (fun m hm ↦ ?_)
  rw [norm_sub_rev]
  exact (hloc m hm).trans_eq (by rw [pow_succ']; ring)

end NormedGroupStability

section ConvergenceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gautschi Convergence Theorem from `HasStepLipschitzIncrement`**: for `0 < h`, `0 ≤ Λ`,
`0 ≤ C_loc`, `0 ≤ η`, combining `HasStepLipschitzIncrement Φ n h Λ` with local defect bound
`C_loc * h ^ (p + 1) + h * η` gives the global `gronwallEnvelope` error bound. -/
theorem norm_nonautonomousRollout_sub_exact_le_gronwallEnvelope_of_hasStepLipschitz
    {Φ : ℕ → ℝ → E → E} {y : ℕ → E} {h Λ C_loc η : ℝ} {p n : ℕ} {y₀ : E}
    (hh : 0 < h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hη : 0 ≤ η)
    (hΦ : HasStepLipschitzIncrement Φ n h Λ)
    (hloc : ∀ m < n, ‖Φ m h (y m) - y (m + 1)‖ ≤ C_loc * h ^ (p + 1) + h * η) :
    ‖nonautonomousRollout Φ h y₀ n - y n‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + (C_loc * h ^ p + η) * gronwallEnvelope Λ (n * h) :=
  norm_nonautonomousRollout_sub_exact_le_gronwallEnvelope hh.le hΛ hC hη
    (fun _ hm ↦ hΦ.norm_sub_le hm hh) hloc

end ConvergenceNormedSpace

/-! ### Non-Autonomous Explicit Euler Specialization -/

section EulerStepMonoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Step-indexed explicit Euler one-step map `y + h • Ψ m y` for a step-indexed vector field
family `Ψ : ℕ → E → E`. -/
@[expose] def nonautonomousEulerStep (Ψ : ℕ → E → E) (m : ℕ) (h : ℝ) (y : E) : E :=
  forwardEulerStep (Ψ m) h y

/-- Definitional unfolding of `nonautonomousEulerStep`. -/
lemma nonautonomousEulerStep_def (Ψ : ℕ → E → E) (m : ℕ) (h : ℝ) :
    nonautonomousEulerStep Ψ m h = fun y ↦ y + h • Ψ m y := rfl

/-- Evaluation formula for `nonautonomousEulerStep`. -/
@[simp, grind =] lemma nonautonomousEulerStep_apply (Ψ : ℕ → E → E) (m : ℕ) (h : ℝ) (y : E) :
    nonautonomousEulerStep Ψ m h y = y + h • Ψ m y := rfl

/-- At zero step size `h = 0`, `nonautonomousEulerStep` reduces to the identity. -/
theorem nonautonomousEulerStep_zero (Ψ : ℕ → E → E) (m : ℕ) (y : E) :
    nonautonomousEulerStep Ψ m 0 y = y := by simp

end EulerStepMonoid

section EulerStepGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For `h ≠ 0`, `nonautonomousIncrement (nonautonomousEulerStep Ψ) m h y` equals `Ψ m y`. -/
theorem nonautonomousIncrement_nonautonomousEulerStep (Ψ : ℕ → E → E) (m : ℕ)
    {h : ℝ} (hh : h ≠ 0) (y : E) :
    nonautonomousIncrement (nonautonomousEulerStep Ψ) m h y = Ψ m y := by
  rw [nonautonomousIncrement_of_ne_zero _ m hh, nonautonomousEulerStep_apply, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hh, one_smul]

end EulerStepGroup

section EulerNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step Lipschitz stability of `nonautonomousEulerStep` at arbitrary step size `h : ℝ`. -/
theorem norm_nonautonomousEulerStep_sub_le_abs {Ψ : ℕ → E → E} {m : ℕ} {Λ : ℝ}
    (hΨ : ∀ u v : E, ‖Ψ m u - Ψ m v‖ ≤ Λ * ‖u - v‖) (h : ℝ) (u v : E) :
    ‖nonautonomousEulerStep Ψ m h u - nonautonomousEulerStep Ψ m h v‖ ≤
      (1 + |h| * Λ) * ‖u - v‖ := by
  have hsplit : nonautonomousEulerStep Ψ m h u - nonautonomousEulerStep Ψ m h v =
      (u - v) + h • (Ψ m u - Ψ m v) := by
    rw [nonautonomousEulerStep_apply, nonautonomousEulerStep_apply, smul_sub]
    abel
  have hnorm := hsplit ▸ norm_add_le (u - v) (h • (Ψ m u - Ψ m v))
  rw [norm_smul, Real.norm_eq_abs] at hnorm
  linarith [mul_le_mul_of_nonneg_left (hΨ u v) (abs_nonneg h)]

/-- Single-step Lipschitz stability of `nonautonomousEulerStep` for `0 ≤ h`. -/
theorem norm_nonautonomousEulerStep_sub_le {Ψ : ℕ → E → E} {m : ℕ} {h Λ : ℝ}
    (hΨ : ∀ u v : E, ‖Ψ m u - Ψ m v‖ ≤ Λ * ‖u - v‖) (hh : 0 ≤ h) (u v : E) :
    ‖nonautonomousEulerStep Ψ m h u - nonautonomousEulerStep Ψ m h v‖ ≤
      (1 + h * Λ) * ‖u - v‖ := by
  simpa [abs_of_nonneg hh] using norm_nonautonomousEulerStep_sub_le_abs hΨ h u v

/-- A `Λ`-Lipschitz family `Ψ` (`0 ≤ Λ`) induces `HasStepLipschitzIncrement` with constant `Λ`
for `nonautonomousEulerStep Ψ` at every step size `h : ℝ`. -/
theorem hasStepLipschitzIncrement_nonautonomousEulerStep {Ψ : ℕ → E → E} {N : ℕ} {h Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hΨ : ∀ m < N, ∀ u v : E, ‖Ψ m u - Ψ m v‖ ≤ Λ * ‖u - v‖) :
    HasStepLipschitzIncrement (nonautonomousEulerStep Ψ) N h Λ := by
  intro m hm u v
  by_cases hh : h = 0
  · subst hh
    simp only [nonautonomousIncrement_zero, sub_self, norm_zero]
    exact mul_nonneg hΛ (norm_nonneg _)
  · rw [nonautonomousIncrement_nonautonomousEulerStep Ψ m hh u,
      nonautonomousIncrement_nonautonomousEulerStep Ψ m hh v]
    exact hΨ m hm u v

/-- **First-Order Global Convergence of Non-Autonomous Explicit Euler**: if each `Ψ m` is
`Λ`-Lipschitz (`m < n`, `0 ≤ Λ`) and the Euler local defect along `y` satisfies
`‖y m + h • Ψ m (y m) - y (m + 1)‖ ≤ C_loc * h ^ 2 + h * η` (`0 ≤ h`, `0 ≤ C_loc`, `0 ≤ η`),
then `‖nonautonomousRollout (nonautonomousEulerStep Ψ) h y₀ n - y n‖ ≤`
`Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + (C_loc * h + η) * gronwallEnvelope Λ (n * h)`. -/
theorem norm_nonautonomousEulerStep_rollout_sub_exact_le_gronwallEnvelope
    {Ψ : ℕ → E → E} {y : ℕ → E} {h Λ C_loc η : ℝ} {n : ℕ} {y₀ : E}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hη : 0 ≤ η)
    (hΨ : ∀ m < n, ∀ u v : E, ‖Ψ m u - Ψ m v‖ ≤ Λ * ‖u - v‖)
    (hloc : ∀ m < n, ‖y m + h • Ψ m (y m) - y (m + 1)‖ ≤ C_loc * h ^ 2 + h * η) :
    ‖nonautonomousRollout (nonautonomousEulerStep Ψ) h y₀ n - y n‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + (C_loc * h + η) * gronwallEnvelope Λ (n * h) := by
  have hconv := norm_nonautonomousRollout_sub_exact_le_gronwallEnvelope (p := 1)
    (Φ := nonautonomousEulerStep Ψ) (y := y) (y₀ := y₀) hh hΛ hC hη
    (fun m hm ↦ norm_nonautonomousEulerStep_sub_le (hΨ m hm) hh)
    (fun m hm ↦ by simpa [nonautonomousEulerStep_apply] using hloc m hm)
  simpa only [pow_one] using hconv

end EulerNormedSpace

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive time-varying ODE witness on `ℝ`: for the non-autonomous explicit Euler discretization
of `y'(t) = y(t) + t`, `y(0) = 0` with `Ψ m y = y + m * h` and exact solution
`y(t) = Real.exp t - t - 1`, `nonautonomousEulerStep Ψ` satisfies `HasStepLipschitzIncrement`
with `Λ = 1` on any horizon `N`, and for every `h ∈ (0, 1]` and `(n : ℝ) * h ≤ 1`,
`‖nonautonomousRollout (nonautonomousEulerStep Ψ) h 0 n - (Real.exp (n * h) - n * h - 1)‖ ≤`
`Real.exp 1 * h * gronwallEnvelope 1 (n * h)`. -/
private theorem nonautonomousEuler_linear_timeVarying_witness {h : ℝ} (hh : h ∈ Set.Ioc 0 1)
    (N : ℕ) {n : ℕ} (hn : (n : ℝ) * h ≤ 1) :
    let Ψ : ℕ → ℝ → ℝ := fun m y ↦ y + (m : ℝ) * h
    HasStepLipschitzIncrement (nonautonomousEulerStep Ψ) N h 1 ∧
      ‖nonautonomousRollout (nonautonomousEulerStep Ψ) h 0 n -
          (Real.exp ((n : ℝ) * h) - (n : ℝ) * h - 1)‖ ≤
        Real.exp 1 * h * gronwallEnvelope 1 ((n : ℝ) * h) := by
  intro Ψ
  refine ⟨hasStepLipschitzIncrement_nonautonomousEulerStep zero_le_one fun m _ u v ↦ ?_, ?_⟩
  · simp [Ψ]
  · let y : ℕ → ℝ := fun m ↦ Real.exp ((m : ℝ) * h) - (m : ℝ) * h - 1
    have hy0 : y 0 = 0 := by simp [y]
    have hlip : ∀ m < n, ∀ u v : ℝ, ‖Ψ m u - Ψ m v‖ ≤ 1 * ‖u - v‖ := fun m _ u v ↦ by
      simp [Ψ]
    have hloc : ∀ m < n, ‖y m + h • Ψ m (y m) - y (m + 1)‖ ≤ Real.exp 1 * h ^ 2 + h * 0 := by
      intro m hm
      have hm_le : (m : ℝ) * h ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hh.1.le).trans hn
      have hdiff : y m + h • Ψ m (y m) - y (m + 1) =
          Real.exp ((m : ℝ) * h) * (1 + h - Real.exp h) := by
        simp only [y, Ψ, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [show ((m : ℝ) + 1) * h = (m : ℝ) * h + h by ring, Real.exp_add]
        ring
      have hexp_mh : ‖Real.exp ((m : ℝ) * h)‖ ≤ Real.exp 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hm_le
      have hexp_h : |1 + h - Real.exp h| ≤ h ^ 2 := by
        rw [show 1 + h - Real.exp h = -(Real.exp h - 1 - h) by ring, abs_neg]
        exact Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_pos hh.1]; exact hh.2)
      rw [hdiff, norm_mul, Real.norm_eq_abs (1 + h - Real.exp h)]
      simpa only [mul_zero, add_zero] using
        mul_le_mul hexp_mh hexp_h (abs_nonneg _) (Real.exp_pos 1).le
    have hconv := norm_nonautonomousEulerStep_rollout_sub_exact_le_gronwallEnvelope
      (y := y) (y₀ := (0 : ℝ)) hh.1.le zero_le_one (Real.exp_pos 1).le le_rfl hlip hloc
    simpa [y, hy0] using hconv

/-- Positive witness: on any normed real vector space, `fun _ h y ↦ y + h • y` has
step-Lipschitz increment constant `1` for every horizon `N` and step size `h`. -/
theorem hasStepLipschitzIncrement_eulerLinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : ℕ) (h : ℝ) :
    HasStepLipschitzIncrement (fun _ h (y : E) ↦ y + h • y) N h 1 := by
  change HasStepLipschitzIncrement (nonautonomousEulerStep (fun _ (y : E) ↦ y)) N h 1
  exact hasStepLipschitzIncrement_nonautonomousEulerStep zero_le_one fun _ _ u v ↦ by simp

/-- Exact amplification identity: for `Φ = nonautonomousEulerStep (fun _ y ↦ Λ • y)` with
`0 ≤ h` and `0 ≤ Λ`, `nonautonomousRollout Φ h u₀ n - nonautonomousRollout Φ h v₀ n` attains
the discrete geometric growth factor `(1 + h * Λ) ^ n * ‖u₀ - v₀‖` with equality. -/
theorem norm_nonautonomousRollout_eulerScaling_sub_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (u₀ v₀ : E) (n : ℕ) :
    let Φ := nonautonomousEulerStep (fun _ (y : E) ↦ Λ • y)
    ‖nonautonomousRollout Φ h u₀ n - nonautonomousRollout Φ h v₀ n‖ =
      (1 + h * Λ) ^ n * ‖u₀ - v₀‖ := by
  intro Φ
  have hclosed : ∀ w : E, ∀ k : ℕ, nonautonomousRollout Φ h w k = (1 + h * Λ) ^ k • w := by
    intro w k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [nonautonomousRollout_succ, ih]
      simp only [Φ, nonautonomousEulerStep_apply, smul_smul]
      rw [← add_smul]
      congr 1
      ring
  rw [hclosed u₀ n, hclosed v₀ n, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

section NontrivialWitnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Sharpness witness: on any `[Nontrivial E]`, `fun _ h (y : E) ↦ y + h • y` violates
`HasStepLipschitzIncrement ... 1 1 0`. -/
theorem not_hasStepLipschitzIncrement_eulerLinear_zero :
    ¬ HasStepLipschitzIncrement (fun _ h (y : E) ↦ y + h • y) 1 1 0 := fun hlip ↦ by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hbound := hlip 0 zero_lt_one u 0
  simp only [nonautonomousIncrement_of_ne_zero _ 0 one_ne_zero, inv_one, one_smul,
    add_sub_cancel_left, smul_zero, add_zero, sub_zero, zero_mul, norm_le_zero_iff] at hbound
  exact hu hbound

/-- Existential separation witness for `HasStepLipschitzIncrement` on `[Nontrivial E]`. -/
theorem exists_hasStepLipschitzIncrement_and_not :
    (∃ Φ : ℕ → ℝ → E → E, HasStepLipschitzIncrement Φ 1 1 1) ∧
      (∃ Φ : ℕ → ℝ → E → E, ¬ HasStepLipschitzIncrement Φ 1 1 0) :=
  ⟨⟨_, hasStepLipschitzIncrement_eulerLinear 1 1⟩,
    ⟨_, not_hasStepLipschitzIncrement_eulerLinear_zero⟩⟩

/-- Exponential growth sharpness witness when `Λ > 0`: for every `Λ > 0`, `T > 0`, and
`c < Real.exp (Λ * T)`, there exist `n ≥ 1`, step size `h = T / n > 0`, and distinct states
`u₀ ≠ 0` such that the `HasStepLipschitzIncrement`-regular rollout exceeds `c * ‖u₀‖` at
`n * h = T`. -/
private theorem exists_nonautonomousRollout_exp_growth_witness {Λ T c : ℝ} (hΛ : 0 < Λ) (hT : 0 < T)
    (hc : c < Real.exp (Λ * T)) :
    ∃ (n : ℕ) (h : ℝ) (u₀ : E), 0 < n ∧ 0 < h ∧ (n : ℝ) * h = T ∧ u₀ ≠ 0 ∧
      HasStepLipschitzIncrement (nonautonomousEulerStep (fun _ (y : E) ↦ Λ • y)) n h Λ ∧
      c * ‖u₀‖ <
        ‖nonautonomousRollout (nonautonomousEulerStep (fun _ (y : E) ↦ Λ • y)) h u₀ n -
          nonautonomousRollout (nonautonomousEulerStep (fun _ (y : E) ↦ Λ • y)) h 0 n‖ := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 + (Λ * T) / (n : ℝ)) ^ n)
      Filter.atTop (nhds (Real.exp (Λ * T))) :=
    Real.tendsto_one_add_div_pow_exp (Λ * T)
  have hevent := htend.eventually (lt_mem_nhds hc)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  let n : ℕ := max N 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hn_ge : N ≤ n := le_max_left N 1
  let h : ℝ := T / (n : ℝ)
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hn_pos)
  have hnh : (n : ℝ) * h = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn_pos.ne')
  refine ⟨n, h, u₀, hn_pos, hh_pos, hnh, hu₀, ?_, ?_⟩
  · exact hasStepLipschitzIncrement_nonautonomousEulerStep hΛ.le fun _ _ u v ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hΛ]
  · rw [norm_nonautonomousRollout_eulerScaling_sub_eq hh_pos.le hΛ.le u₀ 0 n, sub_zero]
    have hgt : c < (1 + h * Λ) ^ n := by
      have hN' := hN n hn_ge
      rwa [show (Λ * T) / (n : ℝ) = h * Λ by dsimp only [h]; ring] at hN'
    exact mul_lt_mul_of_pos_right hgt (norm_pos_iff.mpr hu₀)

/-- Unbounded exponential growth witness when `Λ > 0`: at any fixed step size `h > 0` and
`u₀ ≠ 0`, the rollout discrepancy for `Ψ m y = Λ • y` exceeds any prescribed bound `M : ℝ` for
sufficiently large `n`. -/
private theorem exists_nonautonomousRollout_unbounded_growth_witness {Λ h M : ℝ} (hΛ : 0 < Λ)
    (hh : 0 < h) :
    ∃ (u₀ : E) (n : ℕ), u₀ ≠ 0 ∧
      M < ‖nonautonomousRollout (nonautonomousEulerStep (fun _ (y : E) ↦ Λ • y)) h u₀ n -
        nonautonomousRollout (nonautonomousEulerStep (fun _ (y : E) ↦ Λ • y)) h 0 n‖ := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have hbase : 1 < 1 + h * Λ := by linarith [mul_pos hh hΛ]
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 + h * Λ) ^ n * ‖u₀‖) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hbase).atTop_mul_const (norm_pos_iff.mpr hu₀)
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend (M + 1)).exists
  refine ⟨u₀, n, hu₀, ?_⟩
  rw [norm_nonautonomousRollout_eulerScaling_sub_eq hh.le hΛ.le u₀ 0 n, sub_zero]
  linarith

end NontrivialWitnesses

end Witnesses

end NumericalAnalysis
