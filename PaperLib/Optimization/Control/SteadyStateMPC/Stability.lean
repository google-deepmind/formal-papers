module

public import PaperLib.Optimization.Control.SteadyStateMPC.Defs
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Recursive Feasibility and Closed-Loop Stability for Steady-State-Aware MPC

Recursive feasibility, Bellman cost decrease, existence of global minimizers, and closed-loop
asymptotic tracking stability for discrete-time linear-quadratic steady-state-aware Model
Predictive Control (MPC) on canonical `Matrix` carriers over $\mathbb{R}$:

1. **Shifted finite-horizon control sequence and rollout identities**:
   `SteadyStateMPC.shiftControl` (appending a terminal feedback action at step $N - 1$) and exact
   horizon-shift trajectory identities `SteadyStateMPC.predState_shiftControl_of_lt` and
   `SteadyStateMPC.predState_shiftControl_last`.
2. **Recursive feasibility**: one-step preservation of input and terminal constraints
   `SteadyStateMPC.isFeasible_shiftControl`, infinite-horizon closed-loop feasibility predicate
   `SteadyStateMPC.IsClosedLoopFeasibleSeq`, and existence of feasible closed-loop trajectories
   from any initially feasible plan `SteadyStateMPC.exists_closedLoopFeasibleSeq_of_init`.
3. **Exact shifted cost identity and Bellman cost decrease**: exact Riccati telescoping cost
   difference `SteadyStateMPC.cost_shiftControl_eq`, shifted cost inequality
   `SteadyStateMPC.cost_shiftControl_le`, closed-loop optimal value decrease
   `SteadyStateMPC.optimal_cost_decrease`, and monotonicity `SteadyStateMPC.optimal_cost_antitone`.
4. **Existence of global optimal MPC solutions**: joint continuity of the MPC objective
   `SteadyStateMPC.continuous_cost` and existence of global minimizers under coercivity and
   closedness `SteadyStateMPC.exists_isOptimal_of_isFeasible`.
5. **Closed-loop asymptotic stability**: convergence of the closed-loop state to $x_{\mathrm{des}}$,
   applied control input to $0$, and plant output to $r$ (`tendsto_closedLoop_of_isOptimal`).

## Main declarations

- `SteadyStateMPC.shiftControl`, `SteadyStateMPC.shiftControl_def`,
  `SteadyStateMPC.shiftControl_of_lt`, `SteadyStateMPC.shiftControl_last`,
  `SteadyStateMPC.predState_shiftControl_of_lt`, `SteadyStateMPC.predState_shiftControl_last`.
- `SteadyStateMPC.isFeasible_shiftControl`, `SteadyStateMPC.IsClosedLoopFeasibleSeq`,
  `SteadyStateMPC.isClosedLoopFeasibleSeq_def`, `SteadyStateMPC.isClosedLoopFeasibleSeq_iff`,
  `SteadyStateMPC.exists_closedLoopFeasibleSeq_of_init`.
- `SteadyStateMPC.cost_shiftControl_eq`, `SteadyStateMPC.cost_shiftControl_le`,
  `SteadyStateMPC.optimal_cost_decrease`, `SteadyStateMPC.optimal_cost_antitone`.
- `SteadyStateMPC.continuous_cost`, `SteadyStateMPC.exists_isOptimal_of_isFeasible`.
- `SteadyStateMPC.tendsto_closedLoop_of_isOptimal`.

## References

* Mohsen Amiri, Mehdi Hosseinzadeh, *Closed-Loop Model Identification and MPC-based Navigation
  of Quadcopters: A Case Study of Parrot Bebop 2*, arXiv:2404.07267 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace SteadyStateMPC

/-! ### 1. Shifted finite-horizon control sequence and rollout identity -/

section ShiftControl

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

/-- Shifted finite-horizon control sequence obtained by advancing `u : Fin N → (n_u → ℝ)` by one
step and appending `v : n_u → ℝ` at the final index `N - 1`. -/
def shiftControl {n_u : Type*} {N : ℕ} (u : Fin N → (n_u → ℝ)) (v : n_u → ℝ) :
    Fin N → (n_u → ℝ) :=
  fun s ↦ if h : s.val + 1 < N then u ⟨s.val + 1, h⟩ else v

/-- Definitional formula for `SteadyStateMPC.shiftControl`. -/
theorem shiftControl_def {n_u : Type*} {N : ℕ} (u : Fin N → (n_u → ℝ)) (v : n_u → ℝ) :
    shiftControl u v = fun s ↦ if h : s.val + 1 < N then u ⟨s.val + 1, h⟩ else v := rfl

/-- For indices `s` with `s.1 + 1 < N`, `shiftControl u v s` equals `u ⟨s.1 + 1, h⟩`. -/
@[simp, grind =]
lemma shiftControl_of_lt {n_u : Type*} {N : ℕ} (u : Fin N → (n_u → ℝ)) (v : n_u → ℝ)
    {s : Fin N} (h : s.val + 1 < N) :
    shiftControl u v s = u ⟨s.val + 1, h⟩ := by
  simp [shiftControl, h]

/-- At the final index `N - 1` (for `0 < N`), `shiftControl u v` evaluates to `v`. -/
@[simp, grind =]
lemma shiftControl_last {n_u : Type*} {N : ℕ} (hN : 0 < N) (u : Fin N → (n_u → ℝ))
    (v : n_u → ℝ) :
    shiftControl u v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = v := by
  have hnot : ¬ (N - 1 + 1 < N) := by omega
  simp [shiftControl, hnot]

/-- Predicted state along `shiftControl u v` from `x' = A x + B u 0` agrees with `predState sys x u`
shifted forward by one step for all `s ≤ sys.N - 1`. -/
theorem predState_shiftControl_of_lt (sys : TrackingPlant n_x n_u n_y n_θ)
    (hN : 0 < sys.N) {x x' : n_x → ℝ} (u : Fin sys.N → (n_u → ℝ)) (v : n_u → ℝ)
    (hx' : x' = sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩)
    {s : ℕ} (hs : s ≤ sys.N - 1) :
    predState sys x' (shiftControl u v) s = predState sys x u (s + 1) := by
  induction s with
  | zero =>
    rw [predState_zero, predState_succ_of_lt sys x u hN, predState_zero, hx']
  | succ s ih =>
    have hsN : s < sys.N := by omega
    have hs1N : s + 1 < sys.N := by omega
    rw [predState_succ_of_lt sys x' (shiftControl u v) hsN,
      predState_succ_of_lt sys x u hs1N,
      ih (Nat.le_of_succ_le hs),
      shiftControl_of_lt u v hs1N]

/-- Terminal predicted state along `shiftControl u v` from `x' = A x + B u 0` equals
`A *ᵥ predState sys x u sys.N + B *ᵥ v`. -/
theorem predState_shiftControl_last (sys : TrackingPlant n_x n_u n_y n_θ)
    (hN : 0 < sys.N) {x x' : n_x → ℝ} (u : Fin sys.N → (n_u → ℝ)) (v : n_u → ℝ)
    (hx' : x' = sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩) :
    predState sys x' (shiftControl u v) sys.N =
      sys.A *ᵥ predState sys x u sys.N + sys.B *ᵥ v := by
  have hNm1_lt : sys.N - 1 < sys.N := Nat.sub_lt hN Nat.one_pos
  have hN_eq : sys.N - 1 + 1 = sys.N := Nat.sub_add_cancel hN
  rw (occs := .pos [2]) [← hN_eq]
  rw [predState_succ_of_lt sys x' (shiftControl u v) hNm1_lt,
    predState_shiftControl_of_lt sys hN u v hx' le_rfl,
    hN_eq, shiftControl_last hN u v]

end ShiftControl

/-! ### 2. Recursive feasibility -/

section RecursiveFeasibility

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

/-- **One-step recursive feasibility**: if `(θ, u)` is feasible at `x`, `terminalControl` maps
`sys.Omega` into `sys.U`, and `sys.Omega` is positively invariant under `terminalStep sys`, then
`(θ, shiftControl u (terminalControl sys (predState sys x u sys.N) θ))` is feasible at
`sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩`. -/
theorem isFeasible_shiftControl [DecidableEq n_u] {sys : TrackingPlant n_x n_u n_y n_θ}
    (hN : 0 < sys.N) {x : n_x → ℝ} {θ : n_θ → ℝ} {u : Fin sys.N → (n_u → ℝ)}
    (hfeas : IsFeasible sys x θ u)
    (hOmU : ∀ p ∈ sys.Omega, terminalControl sys p.1 p.2 ∈ sys.U)
    (hOminv : Dynamics.IsPositiveInvariantSet (terminalStep sys) Set.univ sys.Omega) :
    IsFeasible sys (sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩) θ
      (shiftControl u (terminalControl sys (predState sys x u sys.N) θ)) := by
  let xN := predState sys x u sys.N
  let v := terminalControl sys xN θ
  refine (isFeasible_iff).mpr ⟨fun s ↦ ?_, ?_⟩
  · by_cases hs : s.val + 1 < sys.N
    · rw [shiftControl_of_lt u v hs]
      exact hfeas.control_mem ⟨s.val + 1, hs⟩
    · have hs_lt := s.isLt
      have hs_eq : s = ⟨sys.N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
        ext
        simp
        omega
      rw [hs_eq, shiftControl_last hN u v]
      exact hOmU (xN, θ) hfeas.terminal_mem
  · rw [predState_shiftControl_last sys hN u v rfl]
    exact hOminv.mapsTo hfeas.terminal_mem

/-- Closed-loop feasibility predicate for infinite-horizon trajectories `(x, θ, u)` evolving under
`x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k ⟨0, hN⟩` with `IsFeasible sys (x k) (θ k) (u k)` at every
step `k`. -/
def IsClosedLoopFeasibleSeq (sys : TrackingPlant n_x n_u n_y n_θ) (hN : 0 < sys.N)
    (x : ℕ → n_x → ℝ) (θ : ℕ → n_θ → ℝ) (u : ℕ → Fin sys.N → (n_u → ℝ)) : Prop :=
  (∀ k, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k ⟨0, hN⟩) ∧
    (∀ k, IsFeasible sys (x k) (θ k) (u k))

/-- Definitional unfolding of `SteadyStateMPC.IsClosedLoopFeasibleSeq`. -/
theorem isClosedLoopFeasibleSeq_def (sys : TrackingPlant n_x n_u n_y n_θ) (hN : 0 < sys.N)
    (x : ℕ → n_x → ℝ) (θ : ℕ → n_θ → ℝ) (u : ℕ → Fin sys.N → (n_u → ℝ)) :
    IsClosedLoopFeasibleSeq sys hN x θ u =
      ((∀ k, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k ⟨0, hN⟩) ∧
        (∀ k, IsFeasible sys (x k) (θ k) (u k))) := rfl

/-- Characterization of `SteadyStateMPC.IsClosedLoopFeasibleSeq`. -/
@[simp, grind =]
lemma isClosedLoopFeasibleSeq_iff {sys : TrackingPlant n_x n_u n_y n_θ} {hN : 0 < sys.N}
    {x : ℕ → n_x → ℝ} {θ : ℕ → n_θ → ℝ} {u : ℕ → Fin sys.N → (n_u → ℝ)} :
    IsClosedLoopFeasibleSeq sys hN x θ u ↔
      (∀ k, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k ⟨0, hN⟩) ∧
        (∀ k, IsFeasible sys (x k) (θ k) (u k)) := Iff.rfl

/-- **Infinite-horizon recursive feasibility**: starting from any initially feasible plan
`(x₀, θ₀, u₀)`, there exists a closed-loop feasible trajectory `(x, θ, u)` with `x 0 = x₀`. -/
theorem exists_closedLoopFeasibleSeq_of_init [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hN : 0 < sys.N)
    {x₀ : n_x → ℝ} {θ₀ : n_θ → ℝ} {u₀ : Fin sys.N → (n_u → ℝ)}
    (hfeas : IsFeasible sys x₀ θ₀ u₀)
    (hOmU : ∀ p ∈ sys.Omega, terminalControl sys p.1 p.2 ∈ sys.U)
    (hOminv : Dynamics.IsPositiveInvariantSet (terminalStep sys) Set.univ sys.Omega) :
    ∃ (x : ℕ → n_x → ℝ) (θ : ℕ → n_θ → ℝ) (u : ℕ → Fin sys.N → (n_u → ℝ)),
      x 0 = x₀ ∧ IsClosedLoopFeasibleSeq sys hN x θ u := by
  let step : (n_x → ℝ) × (Fin sys.N → (n_u → ℝ)) →
      (n_x → ℝ) × (Fin sys.N → (n_u → ℝ)) := fun p ↦
    (sys.A *ᵥ p.1 + sys.B *ᵥ p.2 ⟨0, hN⟩,
      shiftControl p.2 (terminalControl sys (predState sys p.1 p.2 sys.N) θ₀))
  let traj : ℕ → (n_x → ℝ) × (Fin sys.N → (n_u → ℝ)) := fun k ↦ step^[k] (x₀, u₀)
  refine ⟨fun k ↦ (traj k).1, fun _ ↦ θ₀, fun k ↦ (traj k).2, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · change (step^[k + 1] (x₀, u₀)).1 = _
    rw [Function.iterate_succ_apply']
  · induction k with
    | zero => exact hfeas
    | succ k ih =>
      change IsFeasible sys (step^[k + 1] (x₀, u₀)).1 θ₀ (step^[k + 1] (x₀, u₀)).2
      rw [Function.iterate_succ_apply']
      exact isFeasible_shiftControl hN ih hOmU hOminv

end RecursiveFeasibility

/-! ### 3. Exact shifted cost identity and Bellman cost decrease -/

section CostDecrease

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

private lemma sum_fin_eq_of_add_one {M : ℕ} {N : ℕ} (hN : M + 1 = N) (f : Fin N → ℝ) :
    (∑ s : Fin N, f s) = ∑ i : Fin (M + 1), f ⟨i.val, hN ▸ i.isLt⟩ := by
  subst hN
  rfl

/-- **Exact shifted cost identity**: under `sys.IsWellPosed`, evaluating the MPC cost along the
one-step shifted plan `(θ, shiftControl u (terminalControl sys (predState sys x u sys.N) θ))` from
`x' = A x + B u 0` reduces the objective by exactly
`quadForm sys.Qx (x - sys.M *ᵥ θ) + quadForm sys.Qu (u ⟨0, hwp.N_pos⟩ - sys.W *ᵥ θ)`. -/
theorem cost_shiftControl_eq [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hwp : sys.IsWellPosed)
    (r : n_y → ℝ) (x_des : n_x → ℝ) (u_des : n_u → ℝ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (u : Fin sys.N → (n_u → ℝ)) :
    let xN := predState sys x u sys.N
    let v := terminalControl sys xN θ
    let x' := sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hwp.N_pos⟩
    cost sys r x_des u_des x' θ (shiftControl u v) - cost sys r x_des u_des x θ u =
      - quadForm sys.Qx (x - sys.M *ᵥ θ) - quadForm sys.Qu (u ⟨0, hwp.N_pos⟩ - sys.W *ᵥ θ) := by
  intro xN v x'
  have hN : 0 < sys.N := hwp.N_pos
  set M := sys.N - 1
  have hM : M + 1 = sys.N := Nat.sub_add_cancel hN
  have hsum_x' :
      (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x' (shiftControl u v) s - sys.M *ᵥ θ)) =
        (∑ i : Fin M, quadForm sys.Qx (predState sys x u (i.val + 1) - sys.M *ᵥ θ)) +
          quadForm sys.Qx (xN - sys.M *ᵥ θ) := by
    rw [sum_fin_eq_of_add_one hM, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Fin.castSucc i).val ≤ sys.N - 1 := by simp; omega
      rw [predState_shiftControl_of_lt sys hN u v rfl hi, Fin.val_castSucc]
    · rw [Fin.val_last, predState_shiftControl_of_lt sys hN u v rfl le_rfl, hM]
  have hsum_x :
      (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x u s - sys.M *ᵥ θ)) =
        quadForm sys.Qx (x - sys.M *ᵥ θ) +
          ∑ i : Fin M, quadForm sys.Qx (predState sys x u (i.val + 1) - sys.M *ᵥ θ) := by
    rw [sum_fin_eq_of_add_one hM, Fin.sum_univ_succ]
    congr 1
  have hsum_u' :
      (∑ s : Fin sys.N, quadForm sys.Qu (shiftControl u v s - sys.W *ᵥ θ)) =
        (∑ i : Fin M, quadForm sys.Qu (u ⟨i.val + 1, by omega⟩ - sys.W *ᵥ θ)) +
          quadForm sys.Qu (v - sys.W *ᵥ θ) := by
    rw [sum_fin_eq_of_add_one hM, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Fin.castSucc i).val + 1 < sys.N := by simp; omega
      rw [shiftControl_of_lt u v hi]
      simp [Fin.val_castSucc]
    · have hlast : (⟨(Fin.last M).val, hM ▸ (Fin.last M).isLt⟩ : Fin sys.N) =
          ⟨sys.N - 1, Nat.sub_lt hN Nat.one_pos⟩ := rfl
      rw [hlast, shiftControl_last hN u v]
  have hsum_u :
      (∑ s : Fin sys.N, quadForm sys.Qu (u s - sys.W *ᵥ θ)) =
        quadForm sys.Qu (u ⟨0, hN⟩ - sys.W *ᵥ θ) +
          ∑ i : Fin M, quadForm sys.Qu (u ⟨i.val + 1, by omega⟩ - sys.W *ᵥ θ) := by
    rw [sum_fin_eq_of_add_one hM, Fin.sum_univ_succ]
    rfl
  have hterm :
      quadForm sys.Qx (xN - sys.M *ᵥ θ) + quadForm sys.Qu (v - sys.W *ᵥ θ) +
          quadForm sys.QN (predState sys x' (shiftControl u v) sys.N - sys.M *ᵥ θ) =
        quadForm sys.QN (xN - sys.M *ᵥ θ) := by
    have hMθ : sys.M *ᵥ θ = sys.A *ᵥ (sys.M *ᵥ θ) + sys.B *ᵥ (sys.W *ᵥ θ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hwp.steady_state_eq]
    have hstate :
        predState sys x' (shiftControl u v) sys.N - sys.M *ᵥ θ =
          sys.A *ᵥ (xN - sys.M *ᵥ θ) + sys.B *ᵥ (v - sys.W *ᵥ θ) := by
      rw [predState_shiftControl_last sys hN u v rfl]
      conv_lhs => rw [hMθ]
      simp only [Matrix.mulVec_sub]
      abel
    have hctrl : v - sys.W *ᵥ θ =
        -(Matrix.lqrGain sys.A sys.B sys.Qu sys.QN *ᵥ (xN - sys.M *ᵥ θ)) := by
      dsimp only [v]
      rw [terminalControl_apply, terminalGain_def, Matrix.neg_mulVec, add_sub_cancel_left]
    have hricc := (Matrix.lqr_step_cost_eq_iff sys.A sys.B sys.Qx hwp.posDef_Qu hwp.posSemidef_QN
      (xN - sys.M *ᵥ θ) (v - sys.W *ᵥ θ)).mpr hctrl
    rw [hwp.dare_eq] at hricc
    simpa only [quadForm_apply, hstate] using hricc
  rw [cost_def, cost_def, hsum_x', hsum_x, hsum_u', hsum_u]
  linear_combination hterm

/-- **Shifted cost decrease inequality**: under `sys.IsWellPosed`, the shifted feasible plan
satisfies
`J(θ, shiftControl u (κ(x_N, θ)) | x') ≤ J(θ, u | x) - ‖x - Mθ‖_{Qx}^2 - ‖u_0 - Wθ‖_{Qu}^2`. -/
theorem cost_shiftControl_le [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hwp : sys.IsWellPosed)
    (r : n_y → ℝ) (x_des : n_x → ℝ) (u_des : n_u → ℝ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (u : Fin sys.N → (n_u → ℝ)) :
    let xN := predState sys x u sys.N
    let v := terminalControl sys xN θ
    let x' := sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hwp.N_pos⟩
    cost sys r x_des u_des x' θ (shiftControl u v) ≤
      cost sys r x_des u_des x θ u -
        quadForm sys.Qx (x - sys.M *ᵥ θ) - quadForm sys.Qu (u ⟨0, hwp.N_pos⟩ - sys.W *ᵥ θ) := by
  linarith [cost_shiftControl_eq hwp r x_des u_des x θ u]

/-- **Closed-loop optimal Bellman cost decrease**: along any sequence of global MPC minimizers
`(x k, θ k, u k)` with `x (k + 1) = A x k + B u k 0`, the optimal value function decreases by
at least `‖x k - M θ k‖_{Qx}^2 + ‖u k 0 - W θ k‖_{Qu}^2` at each step. -/
theorem optimal_cost_decrease [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hwp : sys.IsWellPosed)
    {r : n_y → ℝ} {x_des : n_x → ℝ} {u_des : n_u → ℝ}
    (hOmU : ∀ p ∈ sys.Omega, terminalControl sys p.1 p.2 ∈ sys.U)
    (hOminv : Dynamics.IsPositiveInvariantSet (terminalStep sys) Set.univ sys.Omega)
    {x : ℕ → n_x → ℝ} {θ : ℕ → n_θ → ℝ} {u : ℕ → Fin sys.N → (n_u → ℝ)}
    (hopt : ∀ k, IsOptimal sys r x_des u_des (x k) (θ k) (u k))
    (hdyn : ∀ k, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k ⟨0, hwp.N_pos⟩) (k : ℕ) :
    cost sys r x_des u_des (x (k + 1)) (θ (k + 1)) (u (k + 1)) ≤
      cost sys r x_des u_des (x k) (θ k) (u k) -
        quadForm sys.Qx (x k - sys.M *ᵥ θ k) -
        quadForm sys.Qu (u k ⟨0, hwp.N_pos⟩ - sys.W *ᵥ θ k) := by
  have hfeas_shift := isFeasible_shiftControl hwp.N_pos (hopt k).isFeasible hOmU hOminv
  rw [← hdyn k] at hfeas_shift
  have hle_opt := (hopt (k + 1)).cost_le hfeas_shift
  have hle_shift := cost_shiftControl_le hwp r x_des u_des (x k) (θ k) (u k)
  rw [← hdyn k] at hle_shift
  exact hle_opt.trans hle_shift

/-- **Monotonicity of the closed-loop optimal MPC value function**: along any closed-loop optimal
MPC trajectory, `k ↦ cost sys r x_des u_des (x k) (θ k) (u k)` is antitone. -/
theorem optimal_cost_antitone [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hwp : sys.IsWellPosed)
    {r : n_y → ℝ} {x_des : n_x → ℝ} {u_des : n_u → ℝ}
    (hOmU : ∀ p ∈ sys.Omega, terminalControl sys p.1 p.2 ∈ sys.U)
    (hOminv : Dynamics.IsPositiveInvariantSet (terminalStep sys) Set.univ sys.Omega)
    {x : ℕ → n_x → ℝ} {θ : ℕ → n_θ → ℝ} {u : ℕ → Fin sys.N → (n_u → ℝ)}
    (hopt : ∀ k, IsOptimal sys r x_des u_des (x k) (θ k) (u k))
    (hdyn : ∀ k, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k ⟨0, hwp.N_pos⟩) :
    Antitone (fun k ↦ cost sys r x_des u_des (x k) (θ k) (u k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := optimal_cost_decrease hwp hOmU hOminv hopt hdyn k
  have hqx := quadForm_nonneg hwp.posSemidef_Qx (x k - sys.M *ᵥ θ k)
  have hqu := quadForm_nonneg hwp.posDef_Qu.posSemidef (u k ⟨0, hwp.N_pos⟩ - sys.W *ᵥ θ k)
  linarith

end CostDecrease

/-! ### 4. Existence of global optimal MPC solutions -/

section ExistenceOfOptimal

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

private lemma continuous_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_quadForm {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    Continuous (quadForm Q) := by
  have hfun : quadForm Q = fun v ↦ ∑ i : n, v i * ∑ j : n, Q i j * v j := by
    ext v
    simp [dotProduct, Matrix.mulVec]
  rw [hfun]
  refine continuous_sum Finset.univ _ fun i _ ↦ (continuous_apply i).mul ?_
  exact continuous_sum Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma continuous_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous (fun v : n → ℝ ↦ A *ᵥ v) := by
  refine continuous_pi fun i ↦ continuous_sum Finset.univ _ fun j _ ↦ ?_
  exact continuous_const.mul (continuous_apply j)

private lemma continuous_predState_joint (sys : TrackingPlant n_x n_u n_y n_θ) (s : ℕ) :
    Continuous
      (fun p : (n_x → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦ predState sys p.1 p.2 s) := by
  induction s with
  | zero => simpa only [predState_zero] using continuous_fst
  | succ s ih =>
    by_cases hs : s < sys.N
    · have hfun :
          (fun p : (n_x → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦ predState sys p.1 p.2 (s + 1)) =
            fun p ↦ sys.A *ᵥ predState sys p.1 p.2 s + sys.B *ᵥ p.2 ⟨s, hs⟩ :=
        funext fun p ↦ predState_succ_of_lt sys p.1 p.2 hs
      rw [hfun]
      exact ((continuous_mulVec sys.A).comp ih).add
        ((continuous_mulVec sys.B).comp
          ((continuous_apply (⟨s, hs⟩ : Fin sys.N)).comp continuous_snd))
    · have hfun :
          (fun p : (n_x → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦ predState sys p.1 p.2 (s + 1)) =
            fun p ↦ sys.A *ᵥ predState sys p.1 p.2 s :=
        funext fun p ↦ by
          rw [predState_succ, extendControl_of_le _ (not_lt.mp hs), Matrix.mulVec_zero, add_zero]
      rw [hfun]
      exact (continuous_mulVec sys.A).comp ih

/-- Joint continuity of the steady-state-aware MPC cost `cost sys r x_des u_des x θ u` in the
decision pair `(θ, u)`. -/
theorem continuous_cost (sys : TrackingPlant n_x n_u n_y n_θ) (r : n_y → ℝ)
    (x_des : n_x → ℝ) (u_des : n_u → ℝ) (x : n_x → ℝ) :
    Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
      cost sys r x_des u_des x p.1 p.2) := by
  have hfun :
      (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
        cost sys r x_des u_des x p.1 p.2) =
      fun p ↦
        (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x p.2 s - sys.M *ᵥ p.1)) +
          (∑ s : Fin sys.N, quadForm sys.Qu (p.2 s - sys.W *ᵥ p.1)) +
          quadForm sys.QN (predState sys x p.2 sys.N - sys.M *ᵥ p.1) +
          quadForm sys.Qr (r - sys.L *ᵥ p.1) +
          quadForm sys.Qfx (sys.M *ᵥ p.1 - x_des) +
          quadForm sys.Qfu (sys.W *ᵥ p.1 - u_des) :=
    funext fun p ↦ cost_def sys r x_des u_des x p.1 p.2
  rw [hfun]
  have hθ : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦ p.1) :=
    continuous_fst
  have hu : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦ p.2) :=
    continuous_snd
  have hx_const : Continuous (fun _ : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦ x) :=
    continuous_const
  have hMθ := (continuous_mulVec sys.M).comp hθ
  have hWθ := (continuous_mulVec sys.W).comp hθ
  have hLθ := (continuous_mulVec sys.L).comp hθ
  have h1 : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
      ∑ s : Fin sys.N, quadForm sys.Qx (predState sys x p.2 s - sys.M *ᵥ p.1)) :=
    continuous_sum Finset.univ _ fun s _ ↦ (continuous_quadForm sys.Qx).comp
      (((continuous_predState_joint sys s.val).comp (hx_const.prodMk hu)).sub hMθ)
  have h2 : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
      ∑ s : Fin sys.N, quadForm sys.Qu (p.2 s - sys.W *ᵥ p.1)) :=
    continuous_sum Finset.univ _ fun s _ ↦
      (continuous_quadForm sys.Qu).comp (((continuous_apply s).comp hu).sub hWθ)
  have h3 : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
      quadForm sys.QN (predState sys x p.2 sys.N - sys.M *ᵥ p.1)) :=
    (continuous_quadForm sys.QN).comp
      (((continuous_predState_joint sys sys.N).comp (hx_const.prodMk hu)).sub hMθ)
  have h4 : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
      quadForm sys.Qr (r - sys.L *ᵥ p.1)) :=
    (continuous_quadForm sys.Qr).comp (continuous_const.sub hLθ)
  have h5 : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
      quadForm sys.Qfx (sys.M *ᵥ p.1 - x_des)) :=
    (continuous_quadForm sys.Qfx).comp (hMθ.sub continuous_const)
  have h6 : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
      quadForm sys.Qfu (sys.W *ᵥ p.1 - u_des)) :=
    (continuous_quadForm sys.Qfu).comp (hWθ.sub continuous_const)
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

private lemma norm_le_of_quadForm_le {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {C : ℝ} (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v : n → ℝ, quadForm Q v ≤ C → ‖v‖ ≤ R := by
  obtain ⟨μ, hμ, hquad⟩ := exists_pos_mul_dotProduct_le_quadForm hQ
  refine ⟨√(C / μ), Real.sqrt_nonneg _, fun v hv ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hcoord : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  have hsq : (v i) ^ 2 ≤ (√(C / μ)) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hC hμ.le), sq, le_div_iff₀' hμ]
    exact (mul_le_mul_of_nonneg_left hcoord hμ.le).trans ((hquad v).trans hv)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))

private lemma exists_norm_le_mul_norm_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : n → ℝ, ‖v‖ ≤ C * ‖A *ᵥ v‖ := by
  let e := LinearEquiv.ofInjective A.mulVecLin hA
  obtain ⟨C, hC, hbound⟩ := e.symm.toContinuousLinearMap.bound
  refine ⟨C, hC.le, fun v ↦ ?_⟩
  have hle := hbound ⟨A *ᵥ v, ⟨v, rfl⟩⟩
  have hcoe : (e.symm.toContinuousLinearMap) ⟨A *ᵥ v, ⟨v, rfl⟩⟩ = v := e.symm_apply_apply v
  have hnorm : ‖(⟨A *ᵥ v, ⟨v, rfl⟩⟩ : LinearMap.range A.mulVecLin)‖ = ‖A *ᵥ v‖ := rfl
  rwa [hcoe, hnorm] at hle

/-- **Existence of global optimal MPC solutions**: if `sys` is well-posed, `sys.L.mulVec` is
injective, `sys.U` and `sys.Omega` are closed, and there exists at least one feasible pair `(θ, u)`
at `x`, then the MPC optimization problem attains a global minimum at `x`. -/
theorem exists_isOptimal_of_isFeasible [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hwp : sys.IsWellPosed)
    (hL : Function.Injective sys.L.mulVec)
    (hU : IsClosed sys.U) (hOm : IsClosed sys.Omega)
    {r : n_y → ℝ} {x_des : n_x → ℝ} {u_des : n_u → ℝ} {x : n_x → ℝ}
    (hfeas : ∃ θ u, IsFeasible sys x θ u) :
    ∃ θ u, IsOptimal sys r x_des u_des x θ u := by
  obtain ⟨θ₀, u₀, hfeas₀⟩ := hfeas
  let J : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) → ℝ :=
    fun p ↦ cost sys r x_des u_des x p.1 p.2
  let S : Set ((n_θ → ℝ) × (Fin sys.N → (n_u → ℝ))) :=
    {p | IsFeasible sys x p.1 p.2}
  let C₀ : ℝ := J (θ₀, u₀)
  let K : Set ((n_θ → ℝ) × (Fin sys.N → (n_u → ℝ))) := S ∩ {p | J p ≤ C₀}
  have hS_closed : IsClosed S := by
    have hSeq : S = (⋂ s : Fin sys.N, {p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) |
        p.2 s ∈ sys.U}) ∩ {p | (predState sys x p.2 sys.N, p.1) ∈ sys.Omega} := by
      ext p
      simp [S, isFeasible_iff]
    have hpred_cont : Continuous (fun p : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦
        (predState sys x p.2 sys.N, p.1)) :=
      ((continuous_predState_joint sys sys.N).comp
        ((continuous_const :
          Continuous (fun _ : (n_θ → ℝ) × (Fin sys.N → (n_u → ℝ)) ↦ x)).prodMk
          continuous_snd)).prodMk continuous_fst
    rw [hSeq]
    exact (isClosed_iInter fun s ↦ hU.preimage ((continuous_apply s).comp continuous_snd)).inter
      (hOm.preimage hpred_cont)
  have hJ_cont : Continuous J := continuous_cost sys r x_des u_des x
  have hK_closed : IsClosed K := hS_closed.inter (isClosed_le hJ_cont continuous_const)
  have hC₀_nonneg : 0 ≤ C₀ := hwp.cost_nonneg r x_des u_des x θ₀ u₀
  obtain ⟨R_r, hR_r, hQr_bnd⟩ := norm_le_of_quadForm_le hwp.posDef_Qr hC₀_nonneg
  obtain ⟨R_u, hR_u, hQu_bnd⟩ := norm_le_of_quadForm_le hwp.posDef_Qu hC₀_nonneg
  obtain ⟨C_L, hC_L, hL_bnd⟩ := exists_norm_le_mul_norm_mulVec hL
  let C_W : ℝ := ‖sys.W.mulVecLin.toContinuousLinearMap‖
  have hC_W : 0 ≤ C_W := norm_nonneg _
  let R_θ : ℝ := C_L * (R_r + ‖r‖)
  have hR_θ : 0 ≤ R_θ := mul_nonneg hC_L (add_nonneg hR_r (norm_nonneg r))
  let R_ctrl : ℝ := R_u + C_W * R_θ
  have hR_ctrl : 0 ≤ R_ctrl := add_nonneg hR_u (mul_nonneg hC_W hR_θ)
  let R : ℝ := max R_θ R_ctrl
  have hK_bdd : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun p hp ↦ ?_⟩
    rcases p with ⟨θ, u⟩
    have hJp : J (θ, u) ≤ C₀ := hp.2
    have hsum_x_nn : 0 ≤ ∑ s : Fin sys.N, quadForm sys.Qx (predState sys x u s - sys.M *ᵥ θ) :=
      Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hwp.posSemidef_Qx _
    have hsum_u_nn : 0 ≤ ∑ s : Fin sys.N, quadForm sys.Qu (u s - sys.W *ᵥ θ) :=
      Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hwp.posDef_Qu.posSemidef _
    have hQN_nn := quadForm_nonneg hwp.posSemidef_QN (predState sys x u sys.N - sys.M *ᵥ θ)
    have hQr_nn := quadForm_nonneg hwp.posDef_Qr.posSemidef (r - sys.L *ᵥ θ)
    have hQfx_nn := quadForm_nonneg hwp.posSemidef_Qfx (sys.M *ᵥ θ - x_des)
    have hQfu_nn := quadForm_nonneg hwp.posSemidef_Qfu (sys.W *ᵥ θ - u_des)
    have hQr_le : quadForm sys.Qr (r - sys.L *ᵥ θ) ≤ C₀ := by
      calc quadForm sys.Qr (r - sys.L *ᵥ θ)
        _ ≤ (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x u s - sys.M *ᵥ θ)) +
              (∑ s : Fin sys.N, quadForm sys.Qu (u s - sys.W *ᵥ θ)) +
              quadForm sys.QN (predState sys x u sys.N - sys.M *ᵥ θ) +
              quadForm sys.Qr (r - sys.L *ᵥ θ) +
              quadForm sys.Qfx (sys.M *ᵥ θ - x_des) +
              quadForm sys.Qfu (sys.W *ᵥ θ - u_des) := by linarith
        _ = J (θ, u) := (cost_def sys r x_des u_des x θ u).symm
        _ ≤ C₀ := hJp
    have hnorm_rL : ‖r - sys.L *ᵥ θ‖ ≤ R_r := hQr_bnd _ hQr_le
    have hnorm_Lθ : ‖sys.L *ᵥ θ‖ ≤ R_r + ‖r‖ := by
      have htri := norm_sub_le r (r - sys.L *ᵥ θ)
      rw [sub_sub_cancel] at htri
      linarith
    have hnorm_θ : ‖θ‖ ≤ R_θ :=
      (hL_bnd θ).trans (mul_le_mul_of_nonneg_left hnorm_Lθ hC_L)
    have hnorm_u : ‖u‖ ≤ R_ctrl := by
      rw [pi_norm_le_iff_of_nonneg hR_ctrl]
      intro s
      have hQu_s : quadForm sys.Qu (u s - sys.W *ᵥ θ) ≤ C₀ := by
        have hle_sum : quadForm sys.Qu (u s - sys.W *ᵥ θ) ≤
            ∑ t : Fin sys.N, quadForm sys.Qu (u t - sys.W *ᵥ θ) :=
          Finset.single_le_sum (f := fun t : Fin sys.N ↦ quadForm sys.Qu (u t - sys.W *ᵥ θ))
            (fun t _ ↦ quadForm_nonneg hwp.posDef_Qu.posSemidef _) (Finset.mem_univ s)
        calc quadForm sys.Qu (u s - sys.W *ᵥ θ)
          _ ≤ ∑ t : Fin sys.N, quadForm sys.Qu (u t - sys.W *ᵥ θ) := hle_sum
          _ ≤ (∑ t : Fin sys.N, quadForm sys.Qx (predState sys x u t - sys.M *ᵥ θ)) +
                (∑ t : Fin sys.N, quadForm sys.Qu (u t - sys.W *ᵥ θ)) +
                quadForm sys.QN (predState sys x u sys.N - sys.M *ᵥ θ) +
                quadForm sys.Qr (r - sys.L *ᵥ θ) +
                quadForm sys.Qfx (sys.M *ᵥ θ - x_des) +
                quadForm sys.Qfu (sys.W *ᵥ θ - u_des) := by linarith
          _ = J (θ, u) := (cost_def sys r x_des u_des x θ u).symm
          _ ≤ C₀ := hJp
      have hnorm_usW : ‖u s - sys.W *ᵥ θ‖ ≤ R_u := hQu_bnd _ hQu_s
      have hnorm_Wθ : ‖sys.W *ᵥ θ‖ ≤ C_W * R_θ := by
        have hle := sys.W.mulVecLin.toContinuousLinearMap.le_opNorm θ
        exact hle.trans (mul_le_mul_of_nonneg_left hnorm_θ hC_W)
      have htri := norm_add_le (u s - sys.W *ᵥ θ) (sys.W *ᵥ θ)
      rw [sub_add_cancel] at htri
      linarith
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hnorm_θ.trans (le_max_left _ _), hnorm_u.trans (le_max_right _ _)⟩
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨(θ₀, u₀), ⟨hfeas₀, (le_rfl : J (θ₀, u₀) ≤ C₀)⟩⟩
  obtain ⟨⟨θ_opt, u_opt⟩, hmem_K, hmin⟩ := hK_compact.exists_isMinOn hK_ne hJ_cont.continuousOn
  refine ⟨θ_opt, u_opt, hmem_K.1, fun θ' u' hfeas' ↦ ?_⟩
  change J (θ_opt, u_opt) ≤ J (θ', u')
  by_cases hle : J (θ', u') ≤ C₀
  · exact hmin ⟨hfeas', hle⟩
  · exact hmem_K.2.trans (le_of_not_ge hle)

end ExistenceOfOptimal

/-! ### 5. Closed-loop asymptotic stability -/

section AsymptoticStability

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

private lemma tendsto_zero_of_tendsto_quadForm_zero {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {v : ℕ → n → ℝ}
    (hv : Tendsto (fun k ↦ quadForm Q (v k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  obtain ⟨μ, hμ, hquad⟩ := exists_pos_mul_dotProduct_le_quadForm hQ
  rw [tendsto_pi_nhds]
  intro i
  have hsq_lim : Tendsto (fun k ↦ (v k i) ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ μ⁻¹ * quadForm Q (v k)) atTop (𝓝 (μ⁻¹ * 0)) :=
      tendsto_const_nhds.mul hv
    rw [mul_zero] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun k ↦ sq_nonneg (v k i)) (fun k ↦ ?_)
    have hcoord : v k i * v k i ≤ v k ⬝ᵥ v k :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v k j)) (Finset.mem_univ i)
    rw [sq, ← div_eq_inv_mul, le_div_iff₀' hμ]
    exact (mul_le_mul_of_nonneg_left hcoord hμ.le).trans (hquad (v k))
  have hsqrt : Tendsto (fun k ↦ √((v k i) ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  have habs_lim : Tendsto (fun k ↦ |v k i|) atTop (𝓝 0) :=
    hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs (v k i)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_lim

private lemma tendsto_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (c : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_predState_joint (sys : TrackingPlant n_x n_u n_y n_θ) (s : ℕ)
    {α : Type*} {l : Filter α} {fx : α → n_x → ℝ} {fu : α → Fin sys.N → (n_u → ℝ)}
    {x₀ : n_x → ℝ} {u₀ : Fin sys.N → (n_u → ℝ)}
    (hx : Tendsto fx l (𝓝 x₀)) (hu : Tendsto fu l (𝓝 u₀)) :
    Tendsto (fun a ↦ predState sys (fx a) (fu a) s) l (𝓝 (predState sys x₀ u₀ s)) := by
  induction s with
  | zero => simpa only [predState_zero] using hx
  | succ s ih =>
    by_cases hs : s < sys.N
    · simp_rw [predState_succ_of_lt sys _ _ hs]
      have hA : Tendsto (fun a ↦ sys.A *ᵥ predState sys (fx a) (fu a) s) l
          (𝓝 (sys.A *ᵥ predState sys x₀ u₀ s)) :=
        ((continuous_mulVec sys.A).tendsto _).comp ih
      have hB : Tendsto (fun a ↦ sys.B *ᵥ fu a ⟨s, hs⟩) l (𝓝 (sys.B *ᵥ u₀ ⟨s, hs⟩)) :=
        ((continuous_mulVec sys.B).tendsto _).comp (tendsto_pi_nhds.mp hu ⟨s, hs⟩)
      exact (hA.add hB).congr fun _ ↦ rfl
    · simp_rw [predState_succ, extendControl_of_le _ (not_lt.mp hs), Matrix.mulVec_zero, add_zero]
      exact ((continuous_mulVec sys.A).tendsto _).comp ih

private lemma tendsto_cost_joint (sys : TrackingPlant n_x n_u n_y n_θ) (r : n_y → ℝ)
    (x_des : n_x → ℝ) (u_des : n_u → ℝ)
    {α : Type*} {l : Filter α} {fx : α → n_x → ℝ} {fθ : α → n_θ → ℝ}
    {fu : α → Fin sys.N → (n_u → ℝ)} {x₀ : n_x → ℝ} {θ₀ : n_θ → ℝ}
    {u₀ : Fin sys.N → (n_u → ℝ)}
    (hx : Tendsto fx l (𝓝 x₀)) (hθ : Tendsto fθ l (𝓝 θ₀)) (hu : Tendsto fu l (𝓝 u₀)) :
    Tendsto (fun a ↦ cost sys r x_des u_des (fx a) (fθ a) (fu a)) l
      (𝓝 (cost sys r x_des u_des x₀ θ₀ u₀)) := by
  simp_rw [cost_def]
  have hMθ : Tendsto (fun a ↦ sys.M *ᵥ fθ a) l (𝓝 (sys.M *ᵥ θ₀)) :=
    ((continuous_mulVec sys.M).tendsto _).comp hθ
  have hWθ : Tendsto (fun a ↦ sys.W *ᵥ fθ a) l (𝓝 (sys.W *ᵥ θ₀)) :=
    ((continuous_mulVec sys.W).tendsto _).comp hθ
  have hLθ : Tendsto (fun a ↦ sys.L *ᵥ fθ a) l (𝓝 (sys.L *ᵥ θ₀)) :=
    ((continuous_mulVec sys.L).tendsto _).comp hθ
  have h1 : Tendsto (fun a ↦ ∑ s : Fin sys.N,
      quadForm sys.Qx (predState sys (fx a) (fu a) s - sys.M *ᵥ fθ a)) l
      (𝓝 (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x₀ u₀ s - sys.M *ᵥ θ₀))) :=
    tendsto_sum Finset.univ _ _ fun s _ ↦
      ((continuous_quadForm sys.Qx).tendsto _).comp
        ((tendsto_predState_joint sys s.val hx hu).sub hMθ)
  have h2 : Tendsto (fun a ↦ ∑ s : Fin sys.N,
      quadForm sys.Qu (fu a s - sys.W *ᵥ fθ a)) l
      (𝓝 (∑ s : Fin sys.N, quadForm sys.Qu (u₀ s - sys.W *ᵥ θ₀))) :=
    tendsto_sum Finset.univ _ _ fun s _ ↦
      ((continuous_quadForm sys.Qu).tendsto _).comp
        ((tendsto_pi_nhds.mp hu s).sub hWθ)
  have h3 : Tendsto (fun a ↦
      quadForm sys.QN (predState sys (fx a) (fu a) sys.N - sys.M *ᵥ fθ a)) l
      (𝓝 (quadForm sys.QN (predState sys x₀ u₀ sys.N - sys.M *ᵥ θ₀))) :=
    ((continuous_quadForm sys.QN).tendsto _).comp
      ((tendsto_predState_joint sys sys.N hx hu).sub hMθ)
  have h4 : Tendsto (fun a ↦ quadForm sys.Qr (r - sys.L *ᵥ fθ a)) l
      (𝓝 (quadForm sys.Qr (r - sys.L *ᵥ θ₀))) :=
    ((continuous_quadForm sys.Qr).tendsto _).comp (tendsto_const_nhds.sub hLθ)
  have h5 : Tendsto (fun a ↦ quadForm sys.Qfx (sys.M *ᵥ fθ a - x_des)) l
      (𝓝 (quadForm sys.Qfx (sys.M *ᵥ θ₀ - x_des))) :=
    ((continuous_quadForm sys.Qfx).tendsto _).comp (hMθ.sub tendsto_const_nhds)
  have h6 : Tendsto (fun a ↦ quadForm sys.Qfu (sys.W *ᵥ fθ a - u_des)) l
      (𝓝 (quadForm sys.Qfu (sys.W *ᵥ θ₀ - u_des))) :=
    ((continuous_quadForm sys.Qfu).tendsto _).comp (hWθ.sub tendsto_const_nhds)
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

/-- **Closed-loop asymptotic tracking stability**: for a well-posed steady-state-aware MPC plant
with `sys.Qx.PosDef`, injective `sys.L.mulVec`, `sys.W = 0`, `u_des = 0`, reachable target
`r = sys.L *ᵥ θ_des` and `x_des = sys.M *ᵥ θ_des`, `0 ∈ interior sys.U`, positively invariant
`sys.Omega` under `terminalStep sys` with `terminalControl` mapping `sys.Omega` into `sys.U`, and
`(sys.M *ᵥ θ, θ) ∈ interior sys.Omega` for all `θ`, any closed-loop optimal MPC trajectory
converges asymptotically: `x k → x_des`, `u k ⟨0, hwp.N_pos⟩ → 0`, and `sys.C *ᵥ x k → r`. -/
theorem tendsto_closedLoop_of_isOptimal [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hwp : sys.IsWellPosed)
    (hQx : sys.Qx.PosDef) (hL : Function.Injective sys.L.mulVec)
    (hW : sys.W = 0) {r : n_y → ℝ} {x_des : n_x → ℝ} {u_des : n_u → ℝ}
    (hu_des : u_des = 0)
    (hr_des : ∃ θ_des, r = sys.L *ᵥ θ_des ∧ x_des = sys.M *ᵥ θ_des)
    (hU_int : (0 : n_u → ℝ) ∈ interior sys.U)
    (hOmU : ∀ p ∈ sys.Omega, terminalControl sys p.1 p.2 ∈ sys.U)
    (hOminv : Dynamics.IsPositiveInvariantSet (terminalStep sys) Set.univ sys.Omega)
    (hOm_int : ∀ θ : n_θ → ℝ, (sys.M *ᵥ θ, θ) ∈ interior sys.Omega)
    {x : ℕ → n_x → ℝ} {θ : ℕ → n_θ → ℝ} {u : ℕ → Fin sys.N → (n_u → ℝ)}
    (hopt : ∀ k, IsOptimal sys r x_des u_des (x k) (θ k) (u k))
    (hdyn : ∀ k, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k ⟨0, hwp.N_pos⟩) :
    Tendsto x atTop (𝓝 x_des) ∧
      Tendsto (fun k ↦ u k ⟨0, hwp.N_pos⟩) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ sys.C *ᵥ x k) atTop (𝓝 r) := by
  obtain ⟨θ_des, hr_eq, hx_des_eq⟩ := hr_des
  let J : ℕ → ℝ := fun k ↦ cost sys r x_des u_des (x k) (θ k) (u k)
  have hJ_anti : Antitone J := optimal_cost_antitone hwp hOmU hOminv hopt hdyn
  have hJ_bdd : BddBelow (Set.range J) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hwp.cost_nonneg r x_des u_des (x k) (θ k) (u k)⟩
  let J_inf : ℝ := ⨅ k, J k
  have hJ_lim : Tendsto J atTop (𝓝 J_inf) := tendsto_atTop_ciInf hJ_anti hJ_bdd
  have hJ_diff : Tendsto (fun k ↦ J k - J (k + 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ J k - J (k + 1)) atTop (𝓝 (J_inf - J_inf)) :=
      (hJ_lim.sub (hJ_lim.comp (tendsto_add_atTop_nat 1))).congr fun _ ↦ rfl
    rwa [sub_self] at hsub
  have hQx_lim : Tendsto (fun k ↦ quadForm sys.Qx (x k - sys.M *ᵥ θ k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ_diff
      (fun k ↦ quadForm_nonneg hQx.posSemidef _) (fun k ↦ ?_)
    have hdec := optimal_cost_decrease hwp hOmU hOminv hopt hdyn k
    have hqu := quadForm_nonneg hwp.posDef_Qu.posSemidef (u k ⟨0, hwp.N_pos⟩ - sys.W *ᵥ θ k)
    change J (k + 1) ≤ J k - _ - _ at hdec
    linarith
  have hQu_lim : Tendsto (fun k ↦ quadForm sys.Qu (u k ⟨0, hwp.N_pos⟩)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ_diff
      (fun k ↦ quadForm_nonneg hwp.posDef_Qu.posSemidef _) (fun k ↦ ?_)
    have hdec := optimal_cost_decrease hwp hOmU hOminv hopt hdyn k
    have hqx := quadForm_nonneg hQx.posSemidef (x k - sys.M *ᵥ θ k)
    change J (k + 1) ≤ J k - _ - _ at hdec
    simp only [hW, Matrix.zero_mulVec, sub_zero] at hdec
    linarith
  have hxMθ_lim : Tendsto (fun k ↦ x k - sys.M *ᵥ θ k) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_quadForm_zero hQx hQx_lim
  have hu0_lim : Tendsto (fun k ↦ u k ⟨0, hwp.N_pos⟩) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_quadForm_zero hwp.posDef_Qu hQu_lim
  have hθ_bdd : Bornology.IsBounded (Set.range θ) := by
    have hJ0_nn : 0 ≤ J 0 := hwp.cost_nonneg r x_des u_des (x 0) (θ 0) (u 0)
    obtain ⟨R_r, hR_r, hQr_bnd⟩ := norm_le_of_quadForm_le hwp.posDef_Qr hJ0_nn
    obtain ⟨C_L, hC_L, hL_bnd⟩ := exists_norm_le_mul_norm_mulVec hL
    refine isBounded_iff_forall_norm_le.mpr ⟨C_L * (R_r + ‖r‖), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hQr_le : quadForm sys.Qr (r - sys.L *ᵥ θ k) ≤ J 0 := by
      have hJk_le : J k ≤ J 0 := hJ_anti (Nat.zero_le k)
      have hsum_x_nn :
          0 ≤ ∑ s : Fin sys.N, quadForm sys.Qx (predState sys (x k) (u k) s - sys.M *ᵥ θ k) :=
        Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hQx.posSemidef _
      have hsum_u_nn :
          0 ≤ ∑ s : Fin sys.N, quadForm sys.Qu (u k s - sys.W *ᵥ θ k) :=
        Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hwp.posDef_Qu.posSemidef _
      have hQN_nn := quadForm_nonneg hwp.posSemidef_QN
        (predState sys (x k) (u k) sys.N - sys.M *ᵥ θ k)
      have hQfx_nn := quadForm_nonneg hwp.posSemidef_Qfx (sys.M *ᵥ θ k - x_des)
      have hQfu_nn := quadForm_nonneg hwp.posSemidef_Qfu (sys.W *ᵥ θ k - u_des)
      calc quadForm sys.Qr (r - sys.L *ᵥ θ k)
        _ ≤ (∑ s : Fin sys.N, quadForm sys.Qx (predState sys (x k) (u k) s - sys.M *ᵥ θ k)) +
              (∑ s : Fin sys.N, quadForm sys.Qu (u k s - sys.W *ᵥ θ k)) +
              quadForm sys.QN (predState sys (x k) (u k) sys.N - sys.M *ᵥ θ k) +
              quadForm sys.Qr (r - sys.L *ᵥ θ k) +
              quadForm sys.Qfx (sys.M *ᵥ θ k - x_des) +
              quadForm sys.Qfu (sys.W *ᵥ θ k - u_des) := by linarith
        _ = J k := (cost_def sys r x_des u_des (x k) (θ k) (u k)).symm
        _ ≤ J 0 := hJk_le
    have hnorm_rL : ‖r - sys.L *ᵥ θ k‖ ≤ R_r := hQr_bnd _ hQr_le
    have hnorm_Lθ : ‖sys.L *ᵥ θ k‖ ≤ R_r + ‖r‖ := by
      have htri := norm_sub_le r (r - sys.L *ᵥ θ k)
      rw [sub_sub_cancel] at htri
      linarith
    exact (hL_bnd (θ k)).trans (mul_le_mul_of_nonneg_left hnorm_Lθ hC_L)
  have hθ_lim : Tendsto θ atTop (𝓝 θ_des) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
    have hθ_comp : IsCompact (closure (Set.range θ)) := hθ_bdd.isCompact_closure
    obtain ⟨θ_bar, _, ψ, hψ_mono, hψ_lim⟩ :=
      hθ_comp.tendsto_subseq fun m ↦ subset_closure ⟨φ m, rfl⟩
    let η : ℕ → ℕ := φ ∘ ψ
    have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
    have hη_top : Tendsto η atTop atTop := hη_mono.tendsto_atTop
    have hθη_lim : Tendsto (fun m ↦ θ (η m)) atTop (𝓝 θ_bar) := hψ_lim
    have hdist_bar : δ ≤ dist θ_bar θ_des :=
      ge_of_tendsto (hθη_lim.dist tendsto_const_nhds)
        (Eventually.of_forall fun m ↦ hφ_dist (ψ m))
    have hθ_ne : θ_bar ≠ θ_des := dist_ne_zero.mp (ne_of_gt (lt_of_lt_of_le hδ hdist_bar))
    have hxη_lim : Tendsto (fun m ↦ x (η m)) atTop (𝓝 (sys.M *ᵥ θ_bar)) := by
      have hadd : Tendsto (fun m ↦ (x (η m) - sys.M *ᵥ θ (η m)) + sys.M *ᵥ θ (η m))
          atTop (𝓝 (0 + sys.M *ᵥ θ_bar)) :=
        ((hxMθ_lim.comp hη_top).add
          (((continuous_mulVec sys.M).tendsto θ_bar).comp hθη_lim)).congr fun _ ↦ rfl
      rw [zero_add] at hadd
      exact hadd.congr fun m ↦ by simp
    let V : ℝ :=
      quadForm sys.Qr (r - sys.L *ᵥ θ_bar) + quadForm sys.Qfx (sys.M *ᵥ θ_bar - x_des)
    have hV_pos : 0 < V := by
      have hLr_ne : r - sys.L *ᵥ θ_bar ≠ 0 := by
        rw [hr_eq, ← Matrix.mulVec_sub]
        intro hzero
        apply hθ_ne
        have hsub : θ_des - θ_bar = 0 := hL (by simpa using hzero)
        exact (sub_eq_zero.mp hsub).symm
      have hQr_pos := quadForm_pos hwp.posDef_Qr hLr_ne
      have hQfx_nn := quadForm_nonneg hwp.posSemidef_Qfx (sys.M *ᵥ θ_bar - x_des)
      linarith
    have hV_le : ∀ m, V ≤ J (η m) := by
      intro m
      have hV_le_inf : V ≤ J_inf := by
        have hV1 : Tendsto (fun n ↦ quadForm sys.Qr (r - sys.L *ᵥ θ (η n)))
            atTop (𝓝 (quadForm sys.Qr (r - sys.L *ᵥ θ_bar))) :=
          (((continuous_quadForm sys.Qr).comp
            (continuous_const.sub (continuous_mulVec sys.L))).tendsto θ_bar).comp hθη_lim
        have hV2 : Tendsto (fun n ↦ quadForm sys.Qfx (sys.M *ᵥ θ (η n) - x_des))
            atTop (𝓝 (quadForm sys.Qfx (sys.M *ᵥ θ_bar - x_des))) :=
          (((continuous_quadForm sys.Qfx).comp
            ((continuous_mulVec sys.M).sub continuous_const)).tendsto θ_bar).comp hθη_lim
        have hV_lim : Tendsto (fun n ↦
            quadForm sys.Qr (r - sys.L *ᵥ θ (η n)) +
              quadForm sys.Qfx (sys.M *ᵥ θ (η n) - x_des)) atTop (𝓝 V) :=
          (hV1.add hV2).congr fun _ ↦ rfl
        have hJη_lim : Tendsto (fun n ↦ J (η n)) atTop (𝓝 J_inf) := hJ_lim.comp hη_top
        refine le_of_tendsto_of_tendsto' hV_lim hJη_lim fun n ↦ ?_
        have hsum_x_nn : 0 ≤ ∑ s : Fin sys.N,
            quadForm sys.Qx (predState sys (x (η n)) (u (η n)) s - sys.M *ᵥ θ (η n)) :=
          Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hQx.posSemidef _
        have hsum_u_nn : 0 ≤ ∑ s : Fin sys.N,
            quadForm sys.Qu (u (η n) s - sys.W *ᵥ θ (η n)) :=
          Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hwp.posDef_Qu.posSemidef _
        have hQN_nn := quadForm_nonneg hwp.posSemidef_QN
          (predState sys (x (η n)) (u (η n)) sys.N - sys.M *ᵥ θ (η n))
        have hQfu_nn := quadForm_nonneg hwp.posSemidef_Qfu (sys.W *ᵥ θ (η n) - u_des)
        calc quadForm sys.Qr (r - sys.L *ᵥ θ (η n)) +
              quadForm sys.Qfx (sys.M *ᵥ θ (η n) - x_des)
          _ ≤ (∑ s : Fin sys.N,
                quadForm sys.Qx (predState sys (x (η n)) (u (η n)) s - sys.M *ᵥ θ (η n))) +
                (∑ s : Fin sys.N, quadForm sys.Qu (u (η n) s - sys.W *ᵥ θ (η n))) +
                quadForm sys.QN (predState sys (x (η n)) (u (η n)) sys.N - sys.M *ᵥ θ (η n)) +
                quadForm sys.Qr (r - sys.L *ᵥ θ (η n)) +
                quadForm sys.Qfx (sys.M *ᵥ θ (η n) - x_des) +
                quadForm sys.Qfu (sys.W *ᵥ θ (η n) - u_des) := by linarith
          _ = J (η n) := (cost_def sys r x_des u_des (x (η n)) (θ (η n)) (u (η n))).symm
      have hinf_le : J_inf ≤ J (η m) :=
        le_of_tendsto hJ_lim (eventually_atTop.mpr ⟨η m, fun k hk ↦ hJ_anti hk⟩)
      exact hV_le_inf.trans hinf_le
    let W_err : ℝ :=
      (∑ _ : Fin sys.N, quadForm sys.Qx (sys.M *ᵥ θ_bar - x_des)) +
        quadForm sys.QN (sys.M *ᵥ θ_bar - x_des)
    have hW_nn : 0 ≤ W_err :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ quadForm_nonneg hQx.posSemidef _)
        (quadForm_nonneg hwp.posSemidef_QN _)
    let g : ℝ → (n_x → ℝ) × (n_θ → ℝ) :=
      fun ε ↦ (sys.M *ᵥ θ_bar, (1 - ε) • θ_bar + ε • θ_des)
    have hg_cont : Continuous g :=
      continuous_const.prodMk
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hg0 : g 0 ∈ interior sys.Omega := by
      simpa [g] using hOm_int θ_bar
    obtain ⟨δ_Om, hδ_Om, hOm_ball⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.preimage hg_cont) 0 hg0
    let ε : ℝ := min (1 / 2) (min (V / (V + W_err)) (δ_Om / 2))
    have hVW_pos : 0 < V + W_err := add_pos_of_pos_of_nonneg hV_pos hW_nn
    have hε_pos : 0 < ε :=
      lt_min (by norm_num) (lt_min (div_pos hV_pos hVW_pos) (half_pos hδ_Om))
    have hε_Om : g ε ∈ interior sys.Omega := by
      apply hOm_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_Om))
    have hε_cost_lt : (1 - ε) ^ 2 * V + ε ^ 2 * W_err < V := by
      have hle_div : ε ≤ V / (V + W_err) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hmul_le : ε * (V + W_err) ≤ V := (le_div_iff₀ hVW_pos).mp hle_div
      have hdiff_neg : ε * (ε * (V + W_err) - 2 * V) < 0 :=
        mul_neg_of_pos_of_neg hε_pos (by linarith)
      linarith
    let θ_cand : ℕ → n_θ → ℝ := fun m ↦ (1 - ε) • θ (η m) + ε • θ_des
    let u_cand : Fin sys.N → (n_u → ℝ) := 0
    let θ_ε : n_θ → ℝ := (1 - ε) • θ_bar + ε • θ_des
    have hθ_cand_lim : Tendsto θ_cand atTop (𝓝 θ_ε) :=
      ((tendsto_const_nhds.smul hθη_lim).add tendsto_const_nhds).congr fun _ ↦ rfl
    have hpred_steady : ∀ s ≤ sys.N,
        predState sys (sys.M *ᵥ θ_bar) u_cand s = sys.M *ᵥ θ_bar := by
      intro s hs
      have hu_eq : u_cand = fun _ ↦ sys.W *ᵥ θ_bar := by
        ext t i
        simp [u_cand, hW]
      rw [hu_eq]
      exact predState_steady_state hwp.steady_state_eq θ_bar hs
    have hterm_lim : Tendsto
        (fun m ↦ (predState sys (x (η m)) u_cand sys.N, θ_cand m)) atTop (𝓝 (g ε)) := by
      have hpred_lim : Tendsto (fun m ↦ predState sys (x (η m)) u_cand sys.N)
          atTop (𝓝 (sys.M *ᵥ θ_bar)) := by
        rw [← hpred_steady sys.N le_rfl]
        exact tendsto_predState_joint sys sys.N hxη_lim tendsto_const_nhds
      rw [nhds_prod_eq]
      exact hpred_lim.prodMk hθ_cand_lim
    have hfeas_ev : ∀ᶠ m in atTop, IsFeasible sys (x (η m)) (θ_cand m) u_cand := by
      have hOm_ev : ∀ᶠ m in atTop,
          (predState sys (x (η m)) u_cand sys.N, θ_cand m) ∈ interior sys.Omega :=
        hterm_lim.eventually (isOpen_interior.mem_nhds hε_Om)
      refine hOm_ev.mono fun m hm ↦ ⟨fun _ ↦ interior_subset hU_int, interior_subset hm⟩
    have hcost_eq :
        cost sys r x_des u_des (sys.M *ᵥ θ_bar) θ_ε u_cand =
          (1 - ε) ^ 2 * V + ε ^ 2 * W_err := by
      have hM_diff : sys.M *ᵥ θ_bar - sys.M *ᵥ θ_ε = ε • (sys.M *ᵥ θ_bar - x_des) := by
        rw [hx_des_eq, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
        congr 1
        dsimp only [θ_ε]
        module
      have hL_diff : r - sys.L *ᵥ θ_ε = (1 - ε) • (r - sys.L *ᵥ θ_bar) := by
        rw [hr_eq, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
        congr 1
        dsimp only [θ_ε]
        module
      have hM_diff' : sys.M *ᵥ θ_ε - x_des = (1 - ε) • (sys.M *ᵥ θ_bar - x_des) := by
        rw [hx_des_eq, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
        congr 1
        dsimp only [θ_ε]
        module
      rw [cost_def, hpred_steady sys.N le_rfl, hM_diff, hL_diff, hM_diff']
      have hsum_x_eq :
          (∑ s : Fin sys.N,
              quadForm sys.Qx (predState sys (sys.M *ᵥ θ_bar) u_cand s - sys.M *ᵥ θ_ε)) =
            ∑ _ : Fin sys.N, ε ^ 2 * quadForm sys.Qx (sys.M *ᵥ θ_bar - x_des) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hpred_steady s.val s.isLt.le, hM_diff, quadForm_smul]
      have hsum_u_eq :
          (∑ s : Fin sys.N, quadForm sys.Qu (u_cand s - sys.W *ᵥ θ_ε)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [u_cand, hW]
      rw [hsum_x_eq, hsum_u_eq, ← Finset.mul_sum]
      simp only [hW, hu_des, Matrix.zero_mulVec, sub_zero, quadForm_zero_right, quadForm_smul,
        add_zero]
      dsimp only [V, W_err]
      ring
    have hcost_lim : Tendsto
        (fun m ↦ cost sys r x_des u_des (x (η m)) (θ_cand m) u_cand) atTop
        (𝓝 ((1 - ε) ^ 2 * V + ε ^ 2 * W_err)) := by
      rw [← hcost_eq]
      exact tendsto_cost_joint sys r x_des u_des hxη_lim hθ_cand_lim tendsto_const_nhds
    have hcost_ev : ∀ᶠ m in atTop,
        cost sys r x_des u_des (x (η m)) (θ_cand m) u_cand < V :=
      hcost_lim.eventually (Iio_mem_nhds hε_cost_lt)
    obtain ⟨m, hm_feas, hm_cost⟩ := (hfeas_ev.and hcost_ev).exists
    have hm_opt := (hopt (η m)).cost_le hm_feas
    have hm_V := hV_le m
    change J (η m) ≤ _ at hm_opt
    linarith
  have hx_lim : Tendsto x atTop (𝓝 x_des) := by
    have hadd : Tendsto (fun k ↦ (x k - sys.M *ᵥ θ k) + sys.M *ᵥ θ k)
        atTop (𝓝 (0 + sys.M *ᵥ θ_des)) :=
      (hxMθ_lim.add (((continuous_mulVec sys.M).tendsto θ_des).comp hθ_lim)).congr fun _ ↦ rfl
    rw [zero_add, ← hx_des_eq] at hadd
    exact hadd.congr fun k ↦ by simp
  have hy_lim : Tendsto (fun k ↦ sys.C *ᵥ x k) atTop (𝓝 r) := by
    have hy_eq : sys.C *ᵥ x_des = r := by
      rw [hx_des_eq, Matrix.mulVec_mulVec, hwp.steady_output_eq, hr_eq]
    rw [← hy_eq]
    exact (((continuous_mulVec sys.C).tendsto x_des).comp hx_lim).congr fun _ ↦ rfl
  exact ⟨hx_lim, hu0_lim, hy_lim⟩

end AsymptoticStability

end SteadyStateMPC
