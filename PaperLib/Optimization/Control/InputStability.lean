module

public import PaperLib.Dynamics.DiscreteStability.InputStateStability

/-!
# Regional Discrete-Time ISS Power Bounds, Zero-Disturbance Convergence, and MPC Witnesses

Regional discrete-time input-to-state stability (ISS) extensions for constrained optimal control
and model predictive control, extending `Dynamics.IsDiscreteISSOn`,
`Dynamics.IsDiscreteISSLyapunovOn`, `Dynamics.isDiscreteISSOn_of_lyapunov`,
`Dynamics.discreteDisturbanceTraj`, and `Dynamics.disturbanceSup`:

1. **Global homogeneous power upper bounds on bounded domains (`namespace PaperLib.Dynamics`)**:
   extension of a local degree-`n` power bound `V x ≤ c_loc * ‖x‖ ^ n` on `{x ∈ Ω | ‖x‖ ≤ δ}` and
   a uniform upper bound `V x ≤ M` across `Ω` to the global bound
   `V x ≤ max c_loc (M / δ ^ n) * ‖x‖ ^ n`
   (`PaperLib.Dynamics.pow_upper_bound_of_local_and_bddAbove`,
   `PaperLib.Dynamics.exists_pow_upper_bound_of_local_and_bddAbove`).
2. **Zero-disturbance convergence and power-bounded ISS criteria (`namespace PaperLib.Dynamics`)**:
   RPI projection `PaperLib.Dynamics.IsDiscreteISSLyapunovOn.isRobustPositiveInvariantSet`,
   zero-disturbance asymptotic convergence
   `PaperLib.Dynamics.IsDiscreteISSOn.tendsto_norm_zero_of_zero_disturbance` and
   `PaperLib.Dynamics.IsDiscreteISSOn.tendsto_zero_of_zero_disturbance`, and homogeneous
   degree-`n` Lyapunov/ISS constructors `PaperLib.Dynamics.isDiscreteISSLyapunovOn_of_pow_bounds`
   and `PaperLib.Dynamics.isDiscreteISSOn_of_pow_bounds`.
3. **Nonlinear two-dimensional witness and decay-rate sharpness (`namespace PaperLib.Dynamics`)**:
   a nonlinear contracting witness on `Fin 2 → ℝ` (`PaperLib.Dynamics.planarNonlinearISSStep`)
   with explicit nonlinearity (`PaperLib.Dynamics.not_isLinearMap_planarNonlinearISSStep_zero`)
   admitting a quadratic ISS-Lyapunov function on the compact closed unit ball, and a general
   neutral-decay sharpness counterexample (`PaperLib.Dynamics.not_isDiscreteISSOn_fst`,
   `PaperLib.Dynamics.exists_isRobustPositiveInvariantSet_not_isDiscreteISSOn`) showing that
   non-strict dissipation `V (g x w) - V x ≤ 0` on a robust positive invariant ball fails
   `Dynamics.IsDiscreteISSOn` on any nontrivial normed additive group.

## Main declarations

- `PaperLib.Dynamics.pow_upper_bound_of_local_and_bddAbove`,
  `PaperLib.Dynamics.exists_pow_upper_bound_of_local_and_bddAbove`.
- `PaperLib.Dynamics.IsDiscreteISSLyapunovOn.isRobustPositiveInvariantSet`,
  `PaperLib.Dynamics.IsDiscreteISSOn.tendsto_norm_zero_of_zero_disturbance`,
  `PaperLib.Dynamics.IsDiscreteISSOn.tendsto_zero_of_zero_disturbance`,
  `PaperLib.Dynamics.isDiscreteISSLyapunovOn_of_pow_bounds`,
  `PaperLib.Dynamics.isDiscreteISSOn_of_pow_bounds`.
- `PaperLib.Dynamics.planarNonlinearISSStep`,
  `PaperLib.Dynamics.not_isLinearMap_planarNonlinearISSStep_zero`,
  `PaperLib.Dynamics.isRobustPositiveInvariantSet_planarNonlinearISSStep`,
  `PaperLib.Dynamics.isDiscreteISSLyapunovOn_planarNonlinearISSStep`,
  `PaperLib.Dynamics.isDiscreteISSOn_planarNonlinearISSStep`,
  `PaperLib.Dynamics.exists_nonlinear_isDiscreteISSLyapunovOn_fin_two`,
  `PaperLib.Dynamics.not_isDiscreteISSOn_fst`,
  `PaperLib.Dynamics.exists_isRobustPositiveInvariantSet_not_isDiscreteISSOn`.

Following J. B. Rawlings, D. Q. Mayne, and M. Diehl (*Model Predictive Control: Theory,
Computation, and Design*, 2nd ed., 2017, Proposition 2.16) and D. Limon et al. (*Nonlinear Model
Predictive Control*, LNCIS 384, Springer, 2009, 1--26):
-:
  `PaperLib.Dynamics.pow_upper_bound_of_local_and_bddAbove`,
  `PaperLib.Dynamics.exists_pow_upper_bound_of_local_and_bddAbove`.
-
:
  `PaperLib.Dynamics.IsDiscreteISSLyapunovOn.isRobustPositiveInvariantSet`,
  `PaperLib.Dynamics.IsDiscreteISSOn.tendsto_norm_zero_of_zero_disturbance`,
  `PaperLib.Dynamics.IsDiscreteISSOn.tendsto_zero_of_zero_disturbance`,
  `PaperLib.Dynamics.isDiscreteISSLyapunovOn_of_pow_bounds`,
  `PaperLib.Dynamics.isDiscreteISSOn_of_pow_bounds`.
-:
  `PaperLib.Dynamics.planarNonlinearISSStep`,
  `PaperLib.Dynamics.not_isLinearMap_planarNonlinearISSStep_zero`,
  `PaperLib.Dynamics.isRobustPositiveInvariantSet_planarNonlinearISSStep`,
  `PaperLib.Dynamics.isDiscreteISSLyapunovOn_planarNonlinearISSStep`,
  `PaperLib.Dynamics.isDiscreteISSOn_planarNonlinearISSStep`,
  `PaperLib.Dynamics.exists_nonlinear_isDiscreteISSLyapunovOn_fin_two`,
  `PaperLib.Dynamics.not_isDiscreteISSOn_fst`,
  `PaperLib.Dynamics.exists_isRobustPositiveInvariantSet_not_isDiscreteISSOn`.

## References

* Antoine P. Leeman, Johannes Köhler, Melanie N. Zeilinger, *Guaranteed Robust Nonlinear MPC via
  Disturbance Feedback*, arXiv:2509.18760 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open Dynamics

namespace PaperLib.Dynamics

/-! ## 1. Global Homogeneous Power Upper-Bound Extension on Bounded Domains -/

section PowerUpperBound

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Global homogeneous power upper-bound extension** (explicit constant): if `V : E → ℝ`
satisfies a local power bound `V x ≤ c_loc * ‖x‖ ^ n` on `{x ∈ Ω | ‖x‖ ≤ δ}` (`0 < δ`) and a
uniform upper bound `V x ≤ M` (`0 ≤ M`) across `Ω`, then
`V x ≤ max c_loc (M / δ ^ n) * ‖x‖ ^ n` for all `x ∈ Ω`. -/
theorem pow_upper_bound_of_local_and_bddAbove {Ω : Set E} {V : E → ℝ} {n : ℕ}
    {δ c_loc M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hloc : ∀ x ∈ Ω, ‖x‖ ≤ δ → V x ≤ c_loc * ‖x‖ ^ n)
    (hbdd : ∀ x ∈ Ω, V x ≤ M) {x : E} (hx : x ∈ Ω) :
    V x ≤ max c_loc (M / δ ^ n) * ‖x‖ ^ n := by
  by_cases hle : ‖x‖ ≤ δ
  · exact (hloc x hx hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg x) n))
  · have hδn_pos : 0 < δ ^ n := pow_pos hδ n
    have hδn_le : δ ^ n ≤ ‖x‖ ^ n := pow_le_pow_left₀ hδ.le (not_le.mp hle).le n
    have hM_le : M ≤ (M / δ ^ n) * ‖x‖ ^ n := by
      calc M = (M / δ ^ n) * δ ^ n := (div_mul_cancel₀ M hδn_pos.ne').symm
        _ ≤ (M / δ ^ n) * ‖x‖ ^ n :=
          mul_le_mul_of_nonneg_left hδn_le (div_nonneg hM hδn_pos.le)
    exact (hbdd x hx).trans
      (hM_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg x) n)))

/-- **Global homogeneous power upper-bound extension** (existential class-$\mathcal{K}_\infty$
form): a local degree-`n` power bound near the origin (`n ≠ 0`, `0 < δ`, `0 < c_loc`) plus a
uniform upper bound `V x ≤ M` (`0 ≤ M`) on `Ω` yields a constant `C > 0` with `r ↦ C * r ^ n` in
`ODE.IsClassKInf` such that `V x ≤ C * ‖x‖ ^ n` across all of `Ω`. -/
theorem exists_pow_upper_bound_of_local_and_bddAbove {Ω : Set E} {V : E → ℝ} {n : ℕ}
    (hn : n ≠ 0) {δ c_loc M : ℝ} (hδ : 0 < δ) (hc : 0 < c_loc) (hM : 0 ≤ M)
    (hloc : ∀ x ∈ Ω, ‖x‖ ≤ δ → V x ≤ c_loc * ‖x‖ ^ n)
    (hbdd : ∀ x ∈ Ω, V x ≤ M) :
    ∃ C > (0 : ℝ), ODE.IsClassKInf (fun r ↦ C * r ^ n) ∧ ∀ x ∈ Ω, V x ≤ C * ‖x‖ ^ n := by
  let C : ℝ := max c_loc (M / δ ^ n)
  have hC : 0 < C := hc.trans_le (le_max_left _ _)
  exact ⟨C, hC, (ODE.isClassKInf_pow hn).const_mul hC,
    fun _ hx ↦ pow_upper_bound_of_local_and_bddAbove hδ hM hloc hbdd hx⟩

end PowerUpperBound

/-! ## 2. Zero-Disturbance Convergence and Power-Bounded Regional ISS Criteria -/

section DiscreteISSCriteria

variable {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]

/-- Extract robust positive invariance of `X` under `(f, 𝕎)` from
`Dynamics.IsDiscreteISSLyapunovOn`. -/
theorem IsDiscreteISSLyapunovOn.isRobustPositiveInvariantSet
    {f : E → W → E} {X : Set E} {𝕎 : Set W} {V : E → ℝ}
    (h : IsDiscreteISSLyapunovOn f X 𝕎 V) : IsRobustPositiveInvariantSet f Set.univ 𝕎 X :=
  h.1

/-- Under regional discrete-time ISS with `0 ∈ 𝕎`, the zero-disturbance state norms converge to `0`
from every `x₀ ∈ X`. -/
theorem IsDiscreteISSOn.tendsto_norm_zero_of_zero_disturbance
    {f : E → W → E} {X : Set E} {𝕎 : Set W} (hiss : IsDiscreteISSOn f X 𝕎)
    (h0 : (0 : W) ∈ 𝕎) {x₀ : E} (hx₀ : x₀ ∈ X) :
    Tendsto (fun k : ℕ ↦ ‖discreteDisturbanceTraj f x₀ 0 k‖) atTop (𝓝 0) := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := hiss
  have hw : ∀ k : ℕ, (0 : ℕ → W) k ∈ 𝕎 := fun _ ↦ h0
  have hdecay : Tendsto (fun k : ℕ ↦ β ‖x₀‖ (k : ℝ)) atTop (𝓝 0) :=
    (hβ.tendsto_right (norm_nonneg x₀)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hdecay
  have hsup0 : disturbanceSup (0 : ℕ → W) k = 0 :=
    le_antisymm (disturbanceSup_le _ le_rfl fun _ _ ↦ by simp) (disturbanceSup_nonneg _ k)
  have hk := hbound x₀ 0 hx₀ hw k
  rwa [hsup0, hγ.map_zero, add_zero] at hk

/-- Convenience constructor for `Dynamics.IsDiscreteISSLyapunovOn` from homogeneous degree-`n`
state sandwich and decay bounds (`n ≠ 0`, `0 < c₁`, `0 < c₂`, `0 < c₃`) and linear disturbance gain
`0 ≤ c_w` (allowing `c_w = 0`). -/
theorem isDiscreteISSLyapunovOn_of_pow_bounds
    {f : E → W → E} {X : Set E} {𝕎 : Set W} {V : E → ℝ} {n : ℕ}
    {c₁ c₂ c₃ c_w : ℝ} (hn : n ≠ 0)
    (hinv : IsRobustPositiveInvariantSet f Set.univ 𝕎 X)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hcw : 0 ≤ c_w)
    (hlow : ∀ x ∈ X, c₁ * ‖x‖ ^ n ≤ V x) (hhigh : ∀ x ∈ X, V x ≤ c₂ * ‖x‖ ^ n)
    (hstep : ∀ x ∈ X, ∀ w ∈ 𝕎, V (f x w) - V x ≤ -c₃ * ‖x‖ ^ n + c_w * ‖w‖) :
    IsDiscreteISSLyapunovOn f X 𝕎 V := by
  refine ⟨hinv, fun r ↦ c₁ * r ^ n, fun r ↦ c₂ * r ^ n, fun r ↦ c₃ * r ^ n,
    fun r ↦ (c_w + 1) * r,
    (ODE.isClassKInf_pow hn).const_mul hc₁, (ODE.isClassKInf_pow hn).const_mul hc₂,
    (ODE.isClassKInf_pow hn).const_mul hc₃, ODE.isClassK_mul_left (by linarith),
    fun x hx ↦ ⟨hlow x hx, hhigh x hx⟩, fun x hx w hw ↦ ?_⟩
  linarith [hstep x hx w hw, norm_nonneg w]

/-- Direct regional discrete-time ISS criterion from homogeneous degree-`n` power bounds and linear
disturbance gain (`0 ≤ c_w`). -/
theorem isDiscreteISSOn_of_pow_bounds
    {f : E → W → E} {X : Set E} {𝕎 : Set W} {V : E → ℝ} {n : ℕ}
    {c₁ c₂ c₃ c_w : ℝ} (hn : n ≠ 0)
    (hinv : IsRobustPositiveInvariantSet f Set.univ 𝕎 X)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hcw : 0 ≤ c_w)
    (hlow : ∀ x ∈ X, c₁ * ‖x‖ ^ n ≤ V x) (hhigh : ∀ x ∈ X, V x ≤ c₂ * ‖x‖ ^ n)
    (hstep : ∀ x ∈ X, ∀ w ∈ 𝕎, V (f x w) - V x ≤ -c₃ * ‖x‖ ^ n + c_w * ‖w‖) :
    IsDiscreteISSOn f X 𝕎 :=
  isDiscreteISSOn_of_lyapunov
    (isDiscreteISSLyapunovOn_of_pow_bounds hn hinv hc₁ hc₂ hc₃ hcw hlow hhigh hstep)

end DiscreteISSCriteria

section DiscreteISSNormed

variable {E W : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup W]

/-- Under regional discrete-time ISS on a normed additive group with `0 ∈ 𝕎`, the zero-disturbance
state trajectory converges to `0` from every `x₀ ∈ X`. -/
theorem IsDiscreteISSOn.tendsto_zero_of_zero_disturbance
    {f : E → W → E} {X : Set E} {𝕎 : Set W} (hiss : IsDiscreteISSOn f X 𝕎)
    (h0 : (0 : W) ∈ 𝕎) {x₀ : E} (hx₀ : x₀ ∈ X) :
    Tendsto (discreteDisturbanceTraj f x₀ 0) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (IsDiscreteISSOn.tendsto_norm_zero_of_zero_disturbance hiss h0 hx₀)

end DiscreteISSNormed

/-! ## 3. Nonlinear Two-Dimensional Witness and Decay-Rate Sharpness -/

section Witnesses

/-- Concrete nonlinear two-dimensional uncertain transition map
`g(x, w) = (1 / (2 * (1 + ‖x‖ ^ 2))) • x + (1 / 4) • w` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def planarNonlinearISSStep (x w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 / (2 * (1 + ‖x‖ ^ 2))) • x + (1 / 4 : ℝ) • w

private lemma norm_planarNonlinearISSStep_le (x w : Fin 2 → ℝ) :
    ‖planarNonlinearISSStep x w‖ ≤ (1 / 2) * ‖x‖ + (1 / 4) * ‖w‖ := by
  have hden : 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]
  have hgain_nonneg : 0 ≤ 1 / (2 * (1 + ‖x‖ ^ 2)) := by positivity
  have hgain_le : 1 / (2 * (1 + ‖x‖ ^ 2)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  calc ‖planarNonlinearISSStep x w‖
      ≤ ‖(1 / (2 * (1 + ‖x‖ ^ 2))) • x‖ + ‖(1 / 4 : ℝ) • w‖ := norm_add_le _ _
    _ = (1 / (2 * (1 + ‖x‖ ^ 2))) * ‖x‖ + (1 / 4) * ‖w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hgain_nonneg,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    _ ≤ (1 / 2) * ‖x‖ + (1 / 4) * ‖w‖ := by
        linarith [mul_le_mul_of_nonneg_right hgain_le (norm_nonneg x)]

private lemma norm_const_one_fin_two : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = 1 := by
  rw [Pi.norm_def]
  simp [Finset.sup_const Finset.univ_nonempty]

/-- The zero-disturbance slice `x ↦ planarNonlinearISSStep x 0` is genuinely nonlinear over `ℝ`. -/
theorem not_isLinearMap_planarNonlinearISSStep_zero :
    ¬ IsLinearMap ℝ (fun x : Fin 2 → ℝ ↦ planarNonlinearISSStep x 0) := by
  intro hlin
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hx₀ : ‖x₀‖ = 1 := norm_const_one_fin_two
  have h2x₀ : ‖(2 : ℝ) • x₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx₀, mul_one]
  have hsmul := congr_fun (hlin.map_smul (2 : ℝ) x₀) 0
  simp only [planarNonlinearISSStep, smul_zero, add_zero, hx₀, h2x₀, Pi.smul_apply,
    smul_eq_mul, x₀] at hsmul
  norm_num at hsmul

/-- The closed unit ball in `Fin 2 → ℝ` is robust positive invariant for
`PaperLib.Dynamics.planarNonlinearISSStep` under unit-ball disturbances. -/
theorem isRobustPositiveInvariantSet_planarNonlinearISSStep :
    IsRobustPositiveInvariantSet planarNonlinearISSStep Set.univ
      (Metric.closedBall (0 : Fin 2 → ℝ) 1) (Metric.closedBall (0 : Fin 2 → ℝ) 1) := by
  refine ⟨Set.subset_univ _, fun x hx w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hw ⊢
  linarith [norm_planarNonlinearISSStep_le x w]

/-- The quadratic function `V x = ‖x‖ ^ 2` is a regional discrete-time ISS-Lyapunov function for
`PaperLib.Dynamics.planarNonlinearISSStep` on the closed unit ball of `Fin 2 → ℝ`. -/
theorem isDiscreteISSLyapunovOn_planarNonlinearISSStep :
    IsDiscreteISSLyapunovOn planarNonlinearISSStep
      (Metric.closedBall (0 : Fin 2 → ℝ) 1) (Metric.closedBall (0 : Fin 2 → ℝ) 1)
      (fun x ↦ ‖x‖ ^ 2) := by
  refine isDiscreteISSLyapunovOn_of_pow_bounds (n := 2) two_ne_zero
    isRobustPositiveInvariantSet_planarNonlinearISSStep
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (fun x _ ↦ by linarith) (fun x _ ↦ by linarith) fun x _ w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hsq : ‖planarNonlinearISSStep x w‖ ^ 2 ≤ ((1 / 2) * ‖x‖ + (1 / 4) * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_planarNonlinearISSStep_le x w) 2
  have hyoung : ((1 / 2) * ‖x‖ + (1 / 4) * ‖w‖) ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 + (1 / 8) * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2) * ‖x‖ - (1 / 4) * ‖w‖)]
  have hw_sq : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  linarith

/-- `PaperLib.Dynamics.planarNonlinearISSStep` is input-to-state stable on the closed unit ball of
`Fin 2 → ℝ` under unit-ball disturbances, and its zero-disturbance trajectories converge to `0`. -/
theorem isDiscreteISSOn_planarNonlinearISSStep :
    IsDiscreteISSOn planarNonlinearISSStep
      (Metric.closedBall (0 : Fin 2 → ℝ) 1) (Metric.closedBall (0 : Fin 2 → ℝ) 1) ∧
      ∀ x₀ ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1,
        Tendsto (discreteDisturbanceTraj planarNonlinearISSStep x₀ 0) atTop (𝓝 0) := by
  have hiss := isDiscreteISSOn_of_lyapunov isDiscreteISSLyapunovOn_planarNonlinearISSStep
  exact ⟨hiss, fun x₀ hx₀ ↦
    IsDiscreteISSOn.tendsto_zero_of_zero_disturbance hiss (by simp) hx₀⟩

/-- Non-vacuity witness on `Fin 2 → ℝ`: there exist a genuinely nonlinear transition map, compact
state and disturbance regions containing nonzero elements (with `0 ∈ 𝕎`), and the quadratic
ISS-Lyapunov function `V x = ‖x‖ ^ 2` certifying `Dynamics.IsDiscreteISSOn`. -/
theorem exists_nonlinear_isDiscreteISSLyapunovOn_fin_two :
    ∃ (g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (X 𝕎 : Set (Fin 2 → ℝ))
      (x₀ w₀ : Fin 2 → ℝ),
      ¬ IsLinearMap ℝ (fun x ↦ g x 0) ∧
      IsCompact X ∧ IsCompact 𝕎 ∧
      x₀ ∈ X ∧ x₀ ≠ 0 ∧ (0 : Fin 2 → ℝ) ∈ 𝕎 ∧ w₀ ∈ 𝕎 ∧ w₀ ≠ 0 ∧
      IsDiscreteISSLyapunovOn g X 𝕎 (fun x ↦ ‖x‖ ^ 2) ∧
      IsDiscreteISSOn g X 𝕎 := by
  let X : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hx₀_mem : x₀ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_const_one_fin_two.le
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  have hX_compact : IsCompact X := isCompact_closedBall 0 1
  exact ⟨planarNonlinearISSStep, X, X, x₀, x₀,
    not_isLinearMap_planarNonlinearISSStep_zero,
    hX_compact, hX_compact,
    hx₀_mem, hx₀_ne, by simp [X], hx₀_mem, hx₀_ne,
    isDiscreteISSLyapunovOn_planarNonlinearISSStep,
    isDiscreteISSOn_of_lyapunov isDiscreteISSLyapunovOn_planarNonlinearISSStep⟩

/-- The neutral transition `g x w = x` fails `Dynamics.IsDiscreteISSOn` on any region `X`
containing a nonzero state whenever `0 ∈ 𝕎`. -/
theorem not_isDiscreteISSOn_fst {E W : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup W]
    {X : Set E} {𝕎 : Set W} {x₀ : E} (hx₀ : x₀ ∈ X) (hx₀_ne : x₀ ≠ 0) (h0 : (0 : W) ∈ 𝕎) :
    ¬ IsDiscreteISSOn (fun x (_ : W) ↦ x) X 𝕎 := by
  intro hiss
  have hconst : ∀ k : ℕ, discreteDisturbanceTraj (fun x (_ : W) ↦ x) x₀ 0 k = x₀ := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simp [ih]
  have htend := IsDiscreteISSOn.tendsto_norm_zero_of_zero_disturbance hiss h0 hx₀
  simp only [hconst] at htend
  exact hx₀_ne (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend))

/-- **Sharpness counterexample** on any nontrivial normed additive group `E`: without
positive-definite state dissipation (`α₃ ∈ ODE.IsClassKInf`), a robust positive invariant ball
admitting a quadratic function `V` with non-strict difference `V (g x w) - V x ≤ 0` (`g x w = x`)
can fail `Dynamics.IsDiscreteISSOn`. -/
theorem exists_isRobustPositiveInvariantSet_not_isDiscreteISSOn
    (E W : Type*) [NormedAddCommGroup E] [Nontrivial E] [SeminormedAddCommGroup W] :
    ∃ (g : E → W → E) (X : Set E) (𝕎 : Set W) (V : E → ℝ),
      IsRobustPositiveInvariantSet g Set.univ 𝕎 X ∧
        (∀ x ∈ X, ‖x‖ ^ 2 ≤ V x ∧ V x ≤ ‖x‖ ^ 2) ∧
        (∀ x ∈ X, ∀ w ∈ 𝕎, V (g x w) - V x ≤ 0) ∧
        ¬ IsDiscreteISSOn g X 𝕎 := by
  obtain ⟨x₀, hx₀_ne⟩ := exists_ne (0 : E)
  let X : Set E := Metric.closedBall 0 ‖x₀‖
  let 𝕎 : Set W := Metric.closedBall 0 1
  have hx₀_mem : x₀ ∈ X := by simp [X]
  have h0_mem : (0 : W) ∈ 𝕎 := by simp [𝕎]
  exact ⟨fun x _ ↦ x, X, 𝕎, fun x ↦ ‖x‖ ^ 2,
    ⟨Set.subset_univ _, fun _ hx _ _ ↦ hx⟩,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ _ _ _ ↦ by simp,
    not_isDiscreteISSOn_fst hx₀_mem hx₀_ne h0_mem⟩

end Witnesses

end PaperLib.Dynamics
