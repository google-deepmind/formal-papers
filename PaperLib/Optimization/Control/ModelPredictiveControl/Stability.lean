/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.ModelPredictiveControl.SetLyapunov

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact

/-!
# Finite-Horizon Nonlinear Model Predictive Control, Recursive Feasibility, and Set Stability

Reusable finite-horizon constrained nonlinear model predictive control (MPC) theory on topological
and pseudometric spaces, establishing Weierstrass optimal attainment, terminal-control recursive
feasibility, dynamic-programming value decrease, Rawlings–Mayne–Diehl asymptotic set stability,
infinite-horizon closed-loop performance bounds, and constrained scalar active and sharpness
witnesses under standard Lean axioms:

1. **Finite-horizon nonlinear MPC problem (`namespace PaperLib.Dynamics`)**:
   - `PaperLib.Dynamics.mpcRollout`: predicted trajectory `k ↦ mpcRollout f x u k` rolled out
     from `x : E` under `f : E → F → E` and `u : Fin N → F` without any `Inhabited F` assumption,
     with `mpcRollout_def`, `mpcRollout_zero`, `mpcRollout_succ_of_lt`, `mpcRollout_congr`,
     time-shift `mpcRollout_succ_eq`, and exact bridge `mpcRollout_eq_stateRollout` to
     `PaperLib.Dynamics.stateRollout`.
   - `PaperLib.Dynamics.mpcCost`, `PaperLib.Dynamics.mpcFeasibleControls`,
     `PaperLib.Dynamics.mpcFeasibleRegion`, `PaperLib.Dynamics.IsMPCOptimalSeq`,
     `PaperLib.Dynamics.mpcOptimalValue`, and `PaperLib.Dynamics.IsMPCFeedbackLaw`, with `_def`,
     `@[simp, grind =]`, and `@[grind =]` characterization lemmas, Bellman dynamic-programming
     expansion `mpcCost_succ`, nonnegativity and stage-zero lower bounds, and
     `IsLeast` / `IsMinOn` / `sInf` bridges.
2. **Weierstrass compactness and optimal attainment**:
   - `PaperLib.Dynamics.isCompact_mpcFeasibleControls`, `PaperLib.Dynamics.continuousOn_mpcRollout`,
     `PaperLib.Dynamics.continuousOn_mpcCost`, `PaperLib.Dynamics.exists_isMPCOptimalSeq`, and
     `PaperLib.Dynamics.exists_isMPCFeedbackLaw` on general topological spaces under compact input
     set `U`, closed `Z` and `Xf`, and `ContinuousOn` transition/cost maps (plus Hausdorff
     compact-terminal specialization).
3. **Recursive feasibility and one-step value decrease via terminal control**:
   - `PaperLib.Dynamics.mpcShiftSeq` shifting `u` left and appending terminal control `uf`, shifted
     rollout identities `PaperLib.Dynamics.mpcRollout_mpcShiftSeq_eq` and
     `PaperLib.Dynamics.mpcRollout_mpcShiftSeq_horizon`, exact cost difference identity
     `PaperLib.Dynamics.mpcCost_mpcShiftSeq_sub`, recursive feasibility
     `PaperLib.Dynamics.mpcShiftSeq_mem_mpcFeasibleControls` and
     `PaperLib.Dynamics.step_mem_mpcFeasibleRegion`, one-step optimal value decrease
     `PaperLib.Dynamics.IsMPCOptimalSeq.mpcOptimalValue_step_sub_le`, and closed-loop invariance
     and dissipation for any `PaperLib.Dynamics.IsMPCFeedbackLaw`.
4. **Rawlings–Mayne–Diehl set asymptotic stability and infinite-horizon performance bounds**:
   - `PaperLib.Dynamics.mpc_isDiscreteSetLyapunovOn` and
     `PaperLib.Dynamics.mpc_isDiscreteSetAsympStableOn` proving that `mpcOptimalValue` is a strict
     discrete-time set Lyapunov function certifying asymptotic stability of `Xstar` on
     `mpcFeasibleRegion` (with compact-terminal specialization on metric spaces).
   - `PaperLib.Dynamics.mpcAdmissibleInfControls`, `PaperLib.Dynamics.mpcAdmissibleInfCosts`,
     `PaperLib.Dynamics.mpcInfOptimalValue`,
     `PaperLib.Dynamics.IsMPCFeedbackLaw.summable_stage_seq`,
     `PaperLib.Dynamics.IsMPCFeedbackLaw.tsum_stage_seq_le`, and
     `PaperLib.Dynamics.IsMPCFeedbackLaw.mpcInfOptimalValue_le_tsum_and_le_mpcOptimalValue`.
5. **Constrained scalar benchmark and terminal-dissipation sharpness** (in Lean with standard
   axioms):
   - Active constrained nonlinear scalar MPC benchmark (`f(x, u) = max 0 (x / 2 - u)` on `[0, 1]`
     with `U = [0, 1 / 2]`, `Vf(x) = 2 * x`, `N = 1`) satisfying all Rawlings–Mayne–Diehl hypotheses
     with unique optimal control `u = 1 / 2` at `x₀ = 1` and tight infinite-horizon cost
     `1 = V₁⁰(1)` (strictly beating zero-control cost `2`).
   - Sharpness counterexamples on `f₀(x, u) = x / 2`, `U = {0}`, `N = 1` demonstrating that omitting
     terminal dissipation (`Vf = 0`) causes `mpcOptimalValue` to strictly underestimate the
     infinite-horizon stage cost (`1 < 2`), while conservative terminal penalties (`Vf(x) = 3 * x`)
     yield a strict gap (`2 < 5 / 2`).

## Main declarations

- `PaperLib.Dynamics.mpcRollout`, `PaperLib.Dynamics.mpcRollout_succ_eq`,
  `PaperLib.Dynamics.mpcRollout_eq_stateRollout`, `PaperLib.Dynamics.mpcCost`,
  `PaperLib.Dynamics.mpcCost_succ`, `PaperLib.Dynamics.mpcFeasibleControls`,
  `PaperLib.Dynamics.mpcFeasibleRegion`, `PaperLib.Dynamics.IsMPCOptimalSeq`,
  `PaperLib.Dynamics.mpcOptimalValue`, `PaperLib.Dynamics.IsMPCFeedbackLaw`.
- `PaperLib.Dynamics.isCompact_mpcFeasibleControls`, `PaperLib.Dynamics.continuousOn_mpcRollout`,
  `PaperLib.Dynamics.continuousOn_mpcCost`, `PaperLib.Dynamics.exists_isMPCOptimalSeq`,
  `PaperLib.Dynamics.exists_isMPCFeedbackLaw`.
- `PaperLib.Dynamics.mpcShiftSeq`, `PaperLib.Dynamics.mpcRollout_mpcShiftSeq_eq`,
  `PaperLib.Dynamics.mpcRollout_mpcShiftSeq_horizon`, `PaperLib.Dynamics.mpcCost_mpcShiftSeq_sub`,
  `PaperLib.Dynamics.mpcShiftSeq_mem_mpcFeasibleControls`,
  `PaperLib.Dynamics.step_mem_mpcFeasibleRegion`, `PaperLib.Dynamics.mpcCost_mpcShiftSeq_le`,
  `PaperLib.Dynamics.mpcOptimalValue_step_le_of_mem`,
  `PaperLib.Dynamics.IsMPCOptimalSeq.mpcOptimalValue_step_sub_le`,
  `PaperLib.Dynamics.IsMPCFeedbackLaw.mapsTo_mpcFeasibleRegion`,
  `PaperLib.Dynamics.IsMPCFeedbackLaw.mpcOptimalValue_step_sub_le`.
- `PaperLib.Dynamics.mpc_isDiscreteSetLyapunovOn`,
  `PaperLib.Dynamics.mpc_isDiscreteSetAsympStableOn`,
  `PaperLib.Dynamics.mpc_isDiscreteSetAsympStableOn_of_isCompact`,
  `PaperLib.Dynamics.mpcAdmissibleInfControls`, `PaperLib.Dynamics.mpcAdmissibleInfCosts`,
  `PaperLib.Dynamics.mpcInfOptimalValue`,
  `PaperLib.Dynamics.IsMPCFeedbackLaw.summable_stage_seq`,
  `PaperLib.Dynamics.IsMPCFeedbackLaw.tsum_stage_seq_le`,
  `PaperLib.Dynamics.IsMPCFeedbackLaw.mpcInfOptimalValue_le_tsum_and_le_mpcOptimalValue`.
- `PaperLib.Dynamics.mpcScalarDyn`, `PaperLib.Dynamics.mpcScalarStage`,
  `PaperLib.Dynamics.mpcScalarTermCost`, `PaperLib.Dynamics.mpcScalarJointSet`,
  `PaperLib.Dynamics.mpcScalarFeedback`, `PaperLib.Dynamics.mpcFeasibleRegion_mpcScalar_eq`,
  `PaperLib.Dynamics.mpcOptimalValue_mpcScalar_eq`,
  `PaperLib.Dynamics.isDiscreteSetAsympStableOn_mpcScalar`,
  `PaperLib.Dynamics.isMPCOptimalSeq_mpcScalar_one_iff`,
  `PaperLib.Dynamics.tsum_mpcScalar_feedback_one`,
  `PaperLib.Dynamics.tsum_mpcScalar_zeroControl_one`, `PaperLib.Dynamics.mpcLinearHalfDyn`,
  `PaperLib.Dynamics.mpcOptimalValue_lt_tsum_mpcLinearHalf_zeroTerm`,
  `PaperLib.Dynamics.tsum_lt_mpcOptimalValue_mpcLinearHalf_threeTerm`.

## References

- D. Q. Mayne, J. B. Rawlings, C. V. Rao, and P. O. M. Scokaert, *Constrained model predictive
  control: Stability and optimality*, Automatica 36 (2000), 789–814,
  doi:10.1016/s0005-1098(99)00214-9.
- L. Grüne and J. Pannek, *Nonlinear Model Predictive Control*, Springer-Verlag, London, 2011,
  doi:10.1007/978-0-85729-501-9.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
* Candy Sonveaux, Morgane Dumont, Mirko Fiacchini, Mohamad Ajami, *An Age-Structured Vaccination
  Strategy for Epidemic Containment: A Model Predictive Control Approach*, arXiv:2602.14758
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open _root_.ODE (IsClassKInf isClassKInf_id isClassKInf_mul_left)

namespace PaperLib.Dynamics

/-! ## 1. Finite-Horizon Nonlinear MPC Rollout, Objective, Feasibility, and Optimality -/

section MPCProblemDefs

variable {E F : Type*}

/-- Finite-horizon predicted state trajectory `k ↦ mpcRollout f x u k` rolled out from initial
state `x : E` under time-invariant transition map `f : E → F → E` and control sequence
`u : Fin N → F`: `0 ↦ x`, `k + 1 ↦ f (mpcRollout f x u k) (u ⟨k, hk⟩)` when `k < N`, and
stationary for `k ≥ N` (requiring no `Inhabited F` assumption). -/
def mpcRollout (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) : ℕ → E
  | 0 => x
  | k + 1 =>
    if hk : k < N then f (mpcRollout f x u k) (u ⟨k, hk⟩) else mpcRollout f x u k

/-- Structural `Nat.rec` characterization of `PaperLib.Dynamics.mpcRollout`. -/
theorem mpcRollout_def (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) :
    mpcRollout f x u =
      Nat.rec x (fun k xk ↦ if hk : k < N then f xk (u ⟨k, hk⟩) else xk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [mpcRollout, ih]

/-- At step `0`, `PaperLib.Dynamics.mpcRollout f x u 0` equals the initial state `x`. -/
@[simp, grind =]
theorem mpcRollout_zero (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) :
    mpcRollout f x u 0 = x := by rfl

/-- One-step recursion formula for `PaperLib.Dynamics.mpcRollout`. -/
theorem mpcRollout_succ (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) (k : ℕ) :
    mpcRollout f x u (k + 1) =
      if hk : k < N then f (mpcRollout f x u k) (u ⟨k, hk⟩) else mpcRollout f x u k := by rfl

/-- Within the prediction horizon (`k < N`), `PaperLib.Dynamics.mpcRollout` advances via `f` and
`u ⟨k, hk⟩`. -/
theorem mpcRollout_succ_of_lt (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) {k : ℕ}
    (hk : k < N) :
    mpcRollout f x u (k + 1) = f (mpcRollout f x u k) (u ⟨k, hk⟩) := by
  simp [mpcRollout, hk]

/-- Beyond the prediction horizon (`N ≤ k`), `PaperLib.Dynamics.mpcRollout` remains stationary. -/
theorem mpcRollout_succ_of_ge (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) {k : ℕ}
    (hk : N ≤ k) :
    mpcRollout f x u (k + 1) = mpcRollout f x u k := by
  have hnot : ¬ k < N := not_lt.mpr hk
  simp [mpcRollout, hnot]

/-- For every `k ≥ N`, `PaperLib.Dynamics.mpcRollout f x u k` equals the terminal state
`mpcRollout f x u N`. -/
theorem mpcRollout_eq_of_ge (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) {k : ℕ}
    (hk : N ≤ k) :
    mpcRollout f x u k = mpcRollout f x u N := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [mpcRollout_succ_of_ge f x u hm, ih]

/-- At step `1` on a positive horizon `1 ≤ N`, `mpcRollout f x u 1 = f x (u ⟨0, hN⟩)`. -/
theorem mpcRollout_one_of_pos (f : E → F → E) (x : E) {N : ℕ} (u : Fin N → F) (hN : 1 ≤ N) :
    mpcRollout f x u 1 = f x (u ⟨0, hN⟩) := by
  simpa using mpcRollout_succ_of_lt f x u hN

/-- **Strict causality** of `PaperLib.Dynamics.mpcRollout`: step `k` depends only on `f` and
controls `u i` at indices `i.1 < k`. -/
theorem mpcRollout_congr {f₁ f₂ : E → F → E} {x : E} {N : ℕ} {u₁ u₂ : Fin N → F} {k : ℕ}
    (hf : f₁ = f₂) (hu : ∀ i : Fin N, i.val < k → u₁ i = u₂ i) :
    mpcRollout f₁ x u₁ k = mpcRollout f₂ x u₂ k := by
  subst hf
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < N
    · rw [mpcRollout_succ_of_lt _ _ _ hk, mpcRollout_succ_of_lt _ _ _ hk,
        ih (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)), hu ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · have hge : N ≤ k := not_lt.mp hk
      rw [mpcRollout_succ_of_ge _ _ _ hge, mpcRollout_succ_of_ge _ _ _ hge,
        ih (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi))]

/-- **Time-shift property** of `PaperLib.Dynamics.mpcRollout` on `Fin (N + 1)`: step `k + 1` from
`x` under `u` coincides with step `k` from `f x (u 0)` under `i ↦ u i.succ`. -/
theorem mpcRollout_succ_eq (f : E → F → E) (x : E) {N : ℕ} (u : Fin (N + 1) → F) (k : ℕ) :
    mpcRollout f x u (k + 1) =
      mpcRollout f (f x (u 0)) (fun i : Fin N ↦ u i.succ) k := by
  induction k with
  | zero =>
    rw [mpcRollout_zero, mpcRollout_succ_of_lt _ _ _ (Nat.zero_lt_succ N), mpcRollout_zero]
    rfl
  | succ k ih =>
    by_cases hk : k < N
    · have hk' : k + 1 < N + 1 := Nat.succ_lt_succ hk
      rw [mpcRollout_succ_of_lt _ _ _ hk', mpcRollout_succ_of_lt _ _ _ hk, ih]
      rfl
    · have hge : N ≤ k := not_lt.mp hk
      have hge' : N + 1 ≤ k + 1 := Nat.succ_le_succ hge
      rw [mpcRollout_succ_of_ge _ _ _ hge', mpcRollout_succ_of_ge _ _ _ hge, ih]

/-- **Bridge to `PaperLib.Dynamics.stateRollout`**: for every infinite control sequence `u : ℕ → F`
and step `k ≤ N`, `PaperLib.Dynamics.mpcRollout` on the `Fin N` truncation agrees with
`PaperLib.Dynamics.stateRollout`. -/
theorem mpcRollout_eq_stateRollout (f : E → F → E) (x : E) (N : ℕ) (u : ℕ → F) {k : ℕ}
    (hk : k ≤ N) :
    mpcRollout f x (fun i : Fin N ↦ u i.val) k = stateRollout (fun _ ↦ f) x u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < N := hk
    rw [mpcRollout_succ_of_lt _ _ _ hk_lt, stateRollout_succ, ih (le_of_lt hk_lt)]

/-- Finite-horizon MPC objective functional
`V_N(x, u) = (∑ k : Fin N, ℓ (mpcRollout f x u k.1) (u k)) + Vf (mpcRollout f x u N)`. -/
def mpcCost (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (N : ℕ) (x : E) (u : Fin N → F) : ℝ :=
  (∑ k : Fin N, ℓ (mpcRollout f x u k.val) (u k)) + Vf (mpcRollout f x u N)

/-- Definitional equality for `PaperLib.Dynamics.mpcCost`. -/
theorem mpcCost_def (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (N : ℕ) (x : E)
    (u : Fin N → F) :
    mpcCost f ℓ Vf N x u =
      (∑ k : Fin N, ℓ (mpcRollout f x u k.val) (u k)) + Vf (mpcRollout f x u N) := by rfl

/-- On horizon `N = 0`, `PaperLib.Dynamics.mpcCost` reduces to the terminal penalty `Vf x`. -/
@[simp, grind =]
theorem mpcCost_zero (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (x : E) (u : Fin 0 → F) :
    mpcCost f ℓ Vf 0 x u = Vf x := by
  simp [mpcCost]

/-- **Dynamic-programming expansion** of `PaperLib.Dynamics.mpcCost` on horizon `N + 1`:
`V_{N+1}(x, u) = ℓ(x, u 0) + V_N(f(x, u 0), i ↦ u i.succ)`. -/
theorem mpcCost_succ (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (N : ℕ) (x : E)
    (u : Fin (N + 1) → F) :
    mpcCost f ℓ Vf (N + 1) x u =
      ℓ x (u 0) + mpcCost f ℓ Vf N (f x (u 0)) (fun i : Fin N ↦ u i.succ) := by
  simp only [mpcCost, Fin.sum_univ_succ, Fin.val_zero, mpcRollout_zero, Fin.val_succ,
    mpcRollout_succ_eq]
  ring

/-- One-step horizon formula `mpcCost f ℓ Vf 1 x u = ℓ x (u 0) + Vf (f x (u 0))`. -/
theorem mpcCost_one (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (x : E) (u : Fin 1 → F) :
    mpcCost f ℓ Vf 1 x u = ℓ x (u 0) + Vf (f x (u 0)) := by
  rw [mpcCost_succ, mpcCost_zero]

/-- Set of feasible finite-horizon control sequences `u : Fin N → F` at initial state `x : E`
satisfying `(mpcRollout f x u k.1, u k) ∈ Z` for all `k : Fin N` and `mpcRollout f x u N ∈ Xf`. -/
def mpcFeasibleControls (f : E → F → E) (Z : Set (E × F)) (Xf : Set E) (N : ℕ) (x : E) :
    Set (Fin N → F) :=
  {u | (∀ k : Fin N, (mpcRollout f x u k.val, u k) ∈ Z) ∧ mpcRollout f x u N ∈ Xf}

/-- Definitional equality for `PaperLib.Dynamics.mpcFeasibleControls`. -/
theorem mpcFeasibleControls_def (f : E → F → E) (Z : Set (E × F)) (Xf : Set E) (N : ℕ) (x : E) :
    mpcFeasibleControls f Z Xf N x =
      {u | (∀ k : Fin N, (mpcRollout f x u k.val, u k) ∈ Z) ∧ mpcRollout f x u N ∈ Xf} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.mpcFeasibleControls`. -/
@[grind =]
theorem mem_mpcFeasibleControls_iff {f : E → F → E} {Z : Set (E × F)} {Xf : Set E} {N : ℕ}
    {x : E} {u : Fin N → F} :
    u ∈ mpcFeasibleControls f Z Xf N x ↔
      (∀ k : Fin N, (mpcRollout f x u k.val, u k) ∈ Z) ∧ mpcRollout f x u N ∈ Xf := Iff.rfl

/-- Nonnegativity of `PaperLib.Dynamics.mpcCost` on `PaperLib.Dynamics.mpcFeasibleControls` when
`ℓ ≥ 0` on `Z` and `Vf ≥ 0` on `Xf`. -/
theorem mpcCost_nonneg_of_mem {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {Z : Set (E × F)}
    {Xf : Set E} {N : ℕ} {x : E} {u : Fin N → F}
    (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hu : u ∈ mpcFeasibleControls f Z Xf N x) :
    0 ≤ mpcCost f ℓ Vf N x u :=
  add_nonneg (Finset.sum_nonneg fun k _ ↦ hℓ _ (hu.1 k)) (hVf _ hu.2)

/-- When `1 ≤ N`, `ℓ ≥ 0` on `Z`, and `Vf ≥ 0` on `Xf`, the initial stage cost `ℓ x (u ⟨0, hN⟩)`
lower-bounds `PaperLib.Dynamics.mpcCost f ℓ Vf N x u` for every feasible `u`. -/
theorem stage_zero_le_mpcCost_of_mem {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {x : E} {u : Fin N → F}
    (hN : 1 ≤ N) (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hu : u ∈ mpcFeasibleControls f Z Xf N x) :
    ℓ x (u ⟨0, hN⟩) ≤ mpcCost f ℓ Vf N x u := by
  have h0 : ℓ (mpcRollout f x u (⟨0, hN⟩ : Fin N).val) (u ⟨0, hN⟩) ≤
      ∑ k : Fin N, ℓ (mpcRollout f x u k.val) (u k) :=
    Finset.single_le_sum (fun k _ ↦ hℓ _ (hu.1 k)) (Finset.mem_univ ⟨0, hN⟩)
  have hterm : 0 ≤ Vf (mpcRollout f x u N) := hVf _ hu.2
  simp only [mpcRollout_zero] at h0
  rw [mpcCost_def]
  linarith

/-- `N`-step MPC feasibility region inside `X`: states `x ∈ X` admitting at least one feasible
control sequence in `PaperLib.Dynamics.mpcFeasibleControls f Z Xf N x`. -/
def mpcFeasibleRegion (f : E → F → E) (X : Set E) (Z : Set (E × F)) (Xf : Set E) (N : ℕ) :
    Set E :=
  {x ∈ X | (mpcFeasibleControls f Z Xf N x).Nonempty}

/-- Definitional equality for `PaperLib.Dynamics.mpcFeasibleRegion`. -/
theorem mpcFeasibleRegion_def (f : E → F → E) (X : Set E) (Z : Set (E × F)) (Xf : Set E)
    (N : ℕ) :
    mpcFeasibleRegion f X Z Xf N = {x ∈ X | (mpcFeasibleControls f Z Xf N x).Nonempty} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.mpcFeasibleRegion`. -/
@[grind =]
theorem mem_mpcFeasibleRegion_iff {f : E → F → E} {X : Set E} {Z : Set (E × F)} {Xf : Set E}
    {N : ℕ} {x : E} :
    x ∈ mpcFeasibleRegion f X Z Xf N ↔
      x ∈ X ∧ (mpcFeasibleControls f Z Xf N x).Nonempty := Iff.rfl

/-- Every state in `PaperLib.Dynamics.mpcFeasibleRegion f X Z Xf N` belongs to `X`. -/
theorem mpcFeasibleRegion_subset {f : E → F → E} {X : Set E} {Z : Set (E × F)} {Xf : Set E}
    {N : ℕ} :
    mpcFeasibleRegion f X Z Xf N ⊆ X :=
  fun _ hx ↦ hx.1

/-- Control sequence `u₀ : Fin N → F` is *MPC-optimal at `x`* if `u₀` is feasible at `x` and
minimizes `PaperLib.Dynamics.mpcCost f ℓ Vf N x` over
`PaperLib.Dynamics.mpcFeasibleControls f Z Xf N x`. -/
def IsMPCOptimalSeq (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (Z : Set (E × F)) (Xf : Set E)
    (N : ℕ) (x : E) (u₀ : Fin N → F) : Prop :=
  u₀ ∈ mpcFeasibleControls f Z Xf N x ∧
    ∀ u ∈ mpcFeasibleControls f Z Xf N x, mpcCost f ℓ Vf N x u₀ ≤ mpcCost f ℓ Vf N x u

/-- Definitional equality for `PaperLib.Dynamics.IsMPCOptimalSeq`. -/
theorem isMPCOptimalSeq_def (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (Z : Set (E × F))
    (Xf : Set E) (N : ℕ) (x : E) (u₀ : Fin N → F) :
    IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ =
      (u₀ ∈ mpcFeasibleControls f Z Xf N x ∧
        ∀ u ∈ mpcFeasibleControls f Z Xf N x,
          mpcCost f ℓ Vf N x u₀ ≤ mpcCost f ℓ Vf N x u) := by rfl

/-- Characterization of `PaperLib.Dynamics.IsMPCOptimalSeq`. -/
@[grind =]
theorem isMPCOptimalSeq_iff {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {Z : Set (E × F)}
    {Xf : Set E} {N : ℕ} {x : E} {u₀ : Fin N → F} :
    IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ↔
      u₀ ∈ mpcFeasibleControls f Z Xf N x ∧
        ∀ u ∈ mpcFeasibleControls f Z Xf N x,
          mpcCost f ℓ Vf N x u₀ ≤ mpcCost f ℓ Vf N x u := Iff.rfl

/-- Equivalence between `PaperLib.Dynamics.IsMPCOptimalSeq` and `IsMinOn` on
`mpcFeasibleControls`. -/
theorem isMPCOptimalSeq_iff_isMinOn {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {x : E} {u₀ : Fin N → F} :
    IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ↔
      u₀ ∈ mpcFeasibleControls f Z Xf N x ∧
        IsMinOn (mpcCost f ℓ Vf N x) (mpcFeasibleControls f Z Xf N x) u₀ := Iff.rfl

/-- An MPC-optimal control sequence attains the least element `IsLeast` of the feasible cost
image. -/
theorem IsMPCOptimalSeq.isLeast_image {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {x : E} {u₀ : Fin N → F}
    (h : IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀) :
    IsLeast (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x) (mpcCost f ℓ Vf N x u₀) :=
  ⟨⟨u₀, h.1, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact h.2 u hu⟩

/-- Characterization of `PaperLib.Dynamics.IsMPCOptimalSeq` via `IsLeast` on the feasible cost
image. -/
theorem isMPCOptimalSeq_iff_isLeast_image {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {x : E} {u₀ : Fin N → F} :
    IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ↔
      u₀ ∈ mpcFeasibleControls f Z Xf N x ∧
        IsLeast (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x)
          (mpcCost f ℓ Vf N x u₀) :=
  ⟨fun h ↦ ⟨h.1, h.isLeast_image⟩, fun ⟨hu₀, hleast⟩ ↦ ⟨hu₀, fun u hu ↦ hleast.2 ⟨u, hu, rfl⟩⟩⟩

/-- Finite-horizon MPC optimal value function
`V_N^0(x) = sInf (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x)`. -/
noncomputable def mpcOptimalValue (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (Z : Set (E × F))
    (Xf : Set E) (N : ℕ) (x : E) : ℝ :=
  sInf (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x)

/-- Definitional equality for `PaperLib.Dynamics.mpcOptimalValue`. -/
theorem mpcOptimalValue_def (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (Z : Set (E × F))
    (Xf : Set E) (N : ℕ) (x : E) :
    mpcOptimalValue f ℓ Vf Z Xf N x =
      sInf (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x) := by rfl

/-- When the feasible cost image is bounded below, `PaperLib.Dynamics.mpcOptimalValue` lower-bounds
every feasible control sequence's cost. -/
theorem mpcOptimalValue_le_of_mem {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {Z : Set (E × F)}
    {Xf : Set E} {N : ℕ} {x : E} {u : Fin N → F}
    (hbdd : BddBelow (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x))
    (hu : u ∈ mpcFeasibleControls f Z Xf N x) :
    mpcOptimalValue f ℓ Vf Z Xf N x ≤ mpcCost f ℓ Vf N x u :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- Nonnegative `ℓ` on `Z` and `Vf` on `Xf` guarantee `BddBelow` of the feasible cost image by `0`
at every state `x`. -/
theorem bddBelow_mpcCost_image_of_nonneg {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ}
    (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z) (x : E) :
    BddBelow (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x) :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact mpcCost_nonneg_of_mem hℓ hVf hu⟩

/-- Under nonnegative stage and terminal costs, `0 ≤ mpcOptimalValue f ℓ Vf Z Xf N x` for all
`x : E`. -/
theorem mpcOptimalValue_nonneg {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {Z : Set (E × F)}
    {Xf : Set E} {N : ℕ} (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z) (x : E) :
    0 ≤ mpcOptimalValue f ℓ Vf Z Xf N x := by
  by_cases hne : (mpcFeasibleControls f Z Xf N x).Nonempty
  · exact le_csInf (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact mpcCost_nonneg_of_mem hℓ hVf hu)
  · rw [mpcOptimalValue_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]

/-- Every MPC-optimal sequence `u₀` at `x` achieves
`mpcCost f ℓ Vf N x u₀ = mpcOptimalValue f ℓ Vf Z Xf N x`. -/
theorem IsMPCOptimalSeq.mpcCost_eq_mpcOptimalValue {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {x : E} {u₀ : Fin N → F}
    (h : IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀) :
    mpcCost f ℓ Vf N x u₀ = mpcOptimalValue f ℓ Vf Z Xf N x :=
  h.isLeast_image.csInf_eq.symm

/-- Greatest-lower-bound characterization `c ≤ mpcOptimalValue ... x` on a nonempty, bounded-below
feasible set. -/
theorem le_mpcOptimalValue_iff {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {Z : Set (E × F)}
    {Xf : Set E} {N : ℕ} {x : E} {c : ℝ}
    (hbdd : BddBelow (mpcCost f ℓ Vf N x '' mpcFeasibleControls f Z Xf N x))
    (hne : (mpcFeasibleControls f Z Xf N x).Nonempty) :
    c ≤ mpcOptimalValue f ℓ Vf Z Xf N x ↔
      ∀ u ∈ mpcFeasibleControls f Z Xf N x, c ≤ mpcCost f ℓ Vf N x u := by
  rw [mpcOptimalValue_def, le_csInf_iff hbdd (hne.image _)]
  exact ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩, by rintro h _ ⟨u, hu, rfl⟩; exact h u hu⟩

/-- For prediction horizon `1 ≤ N`, state-feedback map `κ : E → F` is an *MPC receding-horizon
feedback law* on `PaperLib.Dynamics.mpcFeasibleRegion f X Z Xf N` if for every feasible state `x`
there exists an MPC-optimal control sequence `u₀` at `x` with initial control
`κ x = u₀ ⟨0, hN⟩`. -/
def IsMPCFeedbackLaw (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (X : Set E) (Z : Set (E × F))
    (Xf : Set E) (N : ℕ) (hN : 1 ≤ N) (κ : E → F) : Prop :=
  ∀ x ∈ mpcFeasibleRegion f X Z Xf N,
    ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧ κ x = u₀ ⟨0, hN⟩

/-- Definitional equality for `PaperLib.Dynamics.IsMPCFeedbackLaw`. -/
theorem isMPCFeedbackLaw_def (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (X : Set E)
    (Z : Set (E × F)) (Xf : Set E) (N : ℕ) (hN : 1 ≤ N) (κ : E → F) :
    IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ =
      (∀ x ∈ mpcFeasibleRegion f X Z Xf N,
        ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧ κ x = u₀ ⟨0, hN⟩) := by rfl

/-- Characterization of `PaperLib.Dynamics.IsMPCFeedbackLaw`. -/
@[grind =]
theorem isMPCFeedbackLaw_iff {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {X : Set E}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {hN : 1 ≤ N} {κ : E → F} :
    IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ ↔
      ∀ x ∈ mpcFeasibleRegion f X Z Xf N,
        ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧ κ x = u₀ ⟨0, hN⟩ := Iff.rfl

/-- Every MPC receding-horizon feedback law satisfies `(x, κ x) ∈ Z` on `mpcFeasibleRegion`. -/
theorem IsMPCFeedbackLaw.pair_mem {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {X : Set E}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {hN : 1 ≤ N} {κ : E → F}
    (hκ : IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ) {x : E}
    (hx : x ∈ mpcFeasibleRegion f X Z Xf N) :
    (x, κ x) ∈ Z := by
  obtain ⟨u₀, hu₀, hκx⟩ := hκ x hx
  rw [hκx]
  simpa using hu₀.1.1 ⟨0, hN⟩

end MPCProblemDefs

/-! ## 2. Compactness of Feasible Control Sequences and Weierstrass Attainment -/

section WeierstrassAttainment

private lemma isCompact_inter_preimage_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {K : Set α} {g : α → β} {C : Set β}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hC : IsClosed C) :
    IsCompact (K ∩ g ⁻¹' C) := by
  rcases continuousOn_iff_isClosed.mp hg C hC with ⟨u, hu_closed, hu_eq⟩
  rw [inter_comm, hu_eq, inter_comm]
  exact hK.inter_right hu_closed

private def mpcTruncFeasible {E F : Type*} (f : E → F → E) (U : Set F) (Z : Set (E × F))
    (N : ℕ) (x : E) (m : ℕ) : Set (Fin N → F) :=
  {u | (∀ i : Fin N, u i ∈ U) ∧ ∀ k : Fin N, k.val < m → (mpcRollout f x u k.val, u k) ∈ Z}

private lemma isCompact_and_continuousOn_mpcTruncFeasible {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {f : E → F → E} {U : Set F} {Z : Set (E × F)}
    (hU : IsCompact U) (hZ_closed : IsClosed Z) (hf : ContinuousOn (Function.uncurry f) Z)
    (N : ℕ) (x : E) (m : ℕ) :
    IsCompact (mpcTruncFeasible f U Z N x m) ∧
      ContinuousOn (fun u : Fin N → F ↦ mpcRollout f x u m) (mpcTruncFeasible f U Z N x m) := by
  induction m with
  | zero =>
    have h0 : mpcTruncFeasible f U Z N x 0 = Set.univ.pi (fun _ : Fin N ↦ U) := by
      ext u; simp [mpcTruncFeasible]
    rw [h0]
    exact ⟨isCompact_univ_pi fun _ ↦ hU, continuousOn_const⟩
  | succ m ih =>
    obtain ⟨hK_m, hcont_m⟩ := ih
    by_cases hm : m < N
    · let idx : Fin N := ⟨m, hm⟩
      let Ψ : (Fin N → F) → E × F := fun u ↦ (mpcRollout f x u m, u idx)
      have hΨ_cont : ContinuousOn Ψ (mpcTruncFeasible f U Z N x m) :=
        hcont_m.prodMk (continuous_apply idx).continuousOn
      have hset_eq : mpcTruncFeasible f U Z N x (m + 1) =
          mpcTruncFeasible f U Z N x m ∩ Ψ ⁻¹' Z := by
        ext u
        simp only [mpcTruncFeasible, mem_ofPred_eq, mem_inter_iff, mem_preimage, Ψ, idx]
        refine ⟨fun ⟨huU, hk⟩ ↦ ⟨⟨huU, fun k hlt ↦ hk k (Nat.lt_succ_of_lt hlt)⟩,
            hk ⟨m, hm⟩ (Nat.lt_succ_self m)⟩,
          fun ⟨⟨huU, hk⟩, hmZ⟩ ↦ ⟨huU, fun k hlt ↦ ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact hk k hlt'
        · have hfin : k = ⟨m, hm⟩ := Fin.ext heq
          simpa [hfin] using hmZ
      rw [hset_eq]
      refine ⟨isCompact_inter_preimage_of_continuousOn hK_m hΨ_cont hZ_closed, ?_⟩
      have hmaps : Set.MapsTo Ψ (mpcTruncFeasible f U Z N x m ∩ Ψ ⁻¹' Z) Z :=
        fun _ hu ↦ hu.2
      have hcomp : ContinuousOn ((Function.uncurry f) ∘ Ψ)
          (mpcTruncFeasible f U Z N x m ∩ Ψ ⁻¹' Z) :=
        hf.comp (hΨ_cont.mono inter_subset_left) hmaps
      exact hcomp.congr fun u _ ↦ mpcRollout_succ_of_lt f x u hm
    · have hge : N ≤ m := not_lt.mp hm
      have hset_eq : mpcTruncFeasible f U Z N x (m + 1) = mpcTruncFeasible f U Z N x m := by
        ext u
        simp only [mpcTruncFeasible, mem_ofPred_eq]
        exact ⟨fun ⟨huU, hk⟩ ↦ ⟨huU, fun k hlt ↦ hk k (Nat.lt_succ_of_lt hlt)⟩,
          fun ⟨huU, hk⟩ ↦ ⟨huU, fun k _ ↦ hk k (lt_of_lt_of_le k.isLt hge)⟩⟩
      rw [hset_eq]
      exact ⟨hK_m, hcont_m.congr fun u _ ↦ mpcRollout_succ_of_ge f x u hge⟩

private lemma mpcFeasibleControls_subset_mpcTruncFeasible {E F : Type*} {f : E → F → E}
    {U : Set F} {Z : Set (E × F)} {Xf : Set E} (hZU : ∀ p ∈ Z, p.2 ∈ U) (N : ℕ) (x : E)
    (m : ℕ) :
    mpcFeasibleControls f Z Xf N x ⊆ mpcTruncFeasible f U Z N x m :=
  fun _ hu ↦ ⟨fun i ↦ hZU _ (hu.1 i), fun k _ ↦ hu.1 k⟩

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- **Compactness of feasible MPC control sequences**: when `U ⊆ F` is compact, `Z ⊆ E × F` is
closed with `∀ p ∈ Z, p.2 ∈ U`, `Xf ⊆ E` is closed, and `f` is continuous on `Z`, the feasible set
`PaperLib.Dynamics.mpcFeasibleControls f Z Xf N x` is compact in `Fin N → F`. -/
theorem isCompact_mpcFeasibleControls {f : E → F → E} {U : Set F} {Z : Set (E × F)} {Xf : Set E}
    (hU : IsCompact U) (hZ_closed : IsClosed Z) (hZU : ∀ p ∈ Z, p.2 ∈ U)
    (hXf_closed : IsClosed Xf) (hf : ContinuousOn (Function.uncurry f) Z) (N : ℕ) (x : E) :
    IsCompact (mpcFeasibleControls f Z Xf N x) := by
  obtain ⟨hK_N, hcont_N⟩ := isCompact_and_continuousOn_mpcTruncFeasible hU hZ_closed hf N x N
  have heq : mpcFeasibleControls f Z Xf N x =
      mpcTruncFeasible f U Z N x N ∩ (fun u : Fin N → F ↦ mpcRollout f x u N) ⁻¹' Xf := by
    ext u
    simp only [mem_mpcFeasibleControls_iff, mpcTruncFeasible, mem_inter_iff, mem_ofPred_eq,
      mem_preimage]
    exact ⟨fun ⟨hZ, hXf⟩ ↦ ⟨⟨fun i ↦ hZU _ (hZ i), fun k _ ↦ hZ k⟩, hXf⟩,
      fun ⟨⟨_, hZ⟩, hXf⟩ ↦ ⟨fun k ↦ hZ k k.isLt, hXf⟩⟩
  rw [heq]
  exact isCompact_inter_preimage_of_continuousOn hK_N hcont_N hXf_closed

/-- Compact-terminal specialization of `PaperLib.Dynamics.isCompact_mpcFeasibleControls` in a
`T2Space` state space `E`. -/
theorem isCompact_mpcFeasibleControls_of_isCompact [T2Space E] {f : E → F → E} {U : Set F}
    {Z : Set (E × F)} {Xf : Set E} (hU : IsCompact U) (hZ_closed : IsClosed Z)
    (hZU : ∀ p ∈ Z, p.2 ∈ U) (hXf : IsCompact Xf) (hf : ContinuousOn (Function.uncurry f) Z)
    (N : ℕ) (x : E) :
    IsCompact (mpcFeasibleControls f Z Xf N x) :=
  isCompact_mpcFeasibleControls hU hZ_closed hZU hXf.isClosed hf N x

/-- **Continuity of predicted rollout on feasible controls**: when `U` is compact, `Z` is closed
with `∀ p ∈ Z, p.2 ∈ U`, and `f` is continuous on `Z`, each map `u ↦ mpcRollout f x u k` is
continuous on `PaperLib.Dynamics.mpcFeasibleControls f Z Xf N x`. -/
theorem continuousOn_mpcRollout {f : E → F → E} {U : Set F} {Z : Set (E × F)} {Xf : Set E}
    (hU : IsCompact U) (hZ_closed : IsClosed Z) (hZU : ∀ p ∈ Z, p.2 ∈ U)
    (hf : ContinuousOn (Function.uncurry f) Z) (N : ℕ) (x : E) (k : ℕ) :
    ContinuousOn (fun u : Fin N → F ↦ mpcRollout f x u k) (mpcFeasibleControls f Z Xf N x) :=
  (isCompact_and_continuousOn_mpcTruncFeasible hU hZ_closed hf N x k).2.mono
    (mpcFeasibleControls_subset_mpcTruncFeasible hZU N x k)

/-- **Continuity of the MPC objective functional** `u ↦ mpcCost f ℓ Vf N x u` on
`PaperLib.Dynamics.mpcFeasibleControls f Z Xf N x`. -/
theorem continuousOn_mpcCost {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {U : Set F}
    {Z : Set (E × F)} {Xf : Set E} (hU : IsCompact U) (hZ_closed : IsClosed Z)
    (hZU : ∀ p ∈ Z, p.2 ∈ U) (hf : ContinuousOn (Function.uncurry f) Z)
    (hℓ : ContinuousOn (Function.uncurry ℓ) Z) (hVf : ContinuousOn Vf Xf) (N : ℕ) (x : E) :
    ContinuousOn (mpcCost f ℓ Vf N x) (mpcFeasibleControls f Z Xf N x) := by
  classical
  have hstage : ∀ k : Fin N, ContinuousOn (fun u : Fin N → F ↦ ℓ (mpcRollout f x u k.val) (u k))
      (mpcFeasibleControls f Z Xf N x) := fun k ↦ by
    have hpair : ContinuousOn (fun u : Fin N → F ↦ (mpcRollout f x u k.val, u k))
        (mpcFeasibleControls f Z Xf N x) :=
      (continuousOn_mpcRollout hU hZ_closed hZU hf N x k.val).prodMk
        (continuous_apply k).continuousOn
    exact hℓ.comp hpair fun u hu ↦ hu.1 k
  have hsum : ∀ s : Finset (Fin N),
      ContinuousOn (fun u : Fin N → F ↦ ∑ k ∈ s, ℓ (mpcRollout f x u k.val) (u k))
        (mpcFeasibleControls f Z Xf N x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      exact ((hstage a).add ih).congr fun _ _ ↦ Finset.sum_insert ha
  have hterm : ContinuousOn (fun u : Fin N → F ↦ Vf (mpcRollout f x u N))
      (mpcFeasibleControls f Z Xf N x) :=
    hVf.comp (continuousOn_mpcRollout hU hZ_closed hZU hf N x N) fun u hu ↦ hu.2
  exact (hsum Finset.univ).add hterm

/-- **Weierstrass optimal control attainment for nonlinear MPC**: under compact `U`, closed `Z` and
`Xf`, `∀ p ∈ Z, p.2 ∈ U`, and continuous `f`, `ℓ`, `Vf` on `Z`, `Z`, `Xf`, every state `x` with
nonempty `mpcFeasibleControls f Z Xf N x` admits an MPC-optimal control sequence `u₀` attaining
`mpcOptimalValue f ℓ Vf Z Xf N x`. -/
theorem exists_isMPCOptimalSeq {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {U : Set F}
    {Z : Set (E × F)} {Xf : Set E} (hU : IsCompact U) (hZ_closed : IsClosed Z)
    (hZU : ∀ p ∈ Z, p.2 ∈ U) (hXf_closed : IsClosed Xf)
    (hf : ContinuousOn (Function.uncurry f) Z) (hℓ : ContinuousOn (Function.uncurry ℓ) Z)
    (hVf : ContinuousOn Vf Xf) {N : ℕ} {x : E}
    (hne : (mpcFeasibleControls f Z Xf N x).Nonempty) :
    ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧
      mpcCost f ℓ Vf N x u₀ = mpcOptimalValue f ℓ Vf Z Xf N x := by
  have hK := isCompact_mpcFeasibleControls hU hZ_closed hZU hXf_closed hf N x
  have hcont := continuousOn_mpcCost hU hZ_closed hZU hf hℓ hVf N x
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hK.exists_isMinOn hne hcont
  have hopt : IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ := ⟨hu₀_mem, hu₀_min⟩
  exact ⟨u₀, hopt, hopt.mpcCost_eq_mpcOptimalValue⟩

/-- **Existence of an MPC receding-horizon feedback law**: under the Weierstrass attainment
hypotheses with `1 ≤ N` and `[Nonempty F]`, there exists a receding-horizon feedback law
`κ : E → F` satisfying `PaperLib.Dynamics.IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ`. -/
theorem exists_isMPCFeedbackLaw [Nonempty F] {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {X : Set E} {U : Set F} {Z : Set (E × F)} {Xf : Set E}
    (hU : IsCompact U) (hZ_closed : IsClosed Z) (hZU : ∀ p ∈ Z, p.2 ∈ U)
    (hXf_closed : IsClosed Xf) (hf : ContinuousOn (Function.uncurry f) Z)
    (hℓ : ContinuousOn (Function.uncurry ℓ) Z) (hVf : ContinuousOn Vf Xf) {N : ℕ} (hN : 1 ≤ N) :
    ∃ κ : E → F, IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ := by
  classical
  let d : F := Classical.choice ‹Nonempty F›
  have hex : ∀ x ∈ mpcFeasibleRegion f X Z Xf N,
      ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧
        mpcCost f ℓ Vf N x u₀ = mpcOptimalValue f ℓ Vf Z Xf N x :=
    fun _ hx ↦ exists_isMPCOptimalSeq hU hZ_closed hZU hXf_closed hf hℓ hVf hx.2
  refine ⟨fun x ↦ if hx : x ∈ mpcFeasibleRegion f X Z Xf N
      then (Classical.choose (hex x hx)) ⟨0, hN⟩ else d,
    fun x hx ↦ ⟨Classical.choose (hex x hx), (Classical.choose_spec (hex x hx)).1, ?_⟩⟩
  simp [hx]

end WeierstrassAttainment

/-! ## 3. Recursive Feasibility and One-Step Value Decrease via Terminal Control -/

section RecursiveFeasibility

variable {E F : Type*}

/-- Shifted-and-appended finite-horizon control sequence `ũ : Fin N → F` obtained by shifting
`u : Fin N → F` left by one step (`k ↦ u ⟨k.1 + 1, hk⟩` for `k.1 + 1 < N`) and appending terminal
control `uf : F` at the final stage `N - 1`. -/
def mpcShiftSeq {N : ℕ} (u : Fin N → F) (uf : F) (k : Fin N) : F :=
  if hk : k.val + 1 < N then u ⟨k.val + 1, hk⟩ else uf

/-- Definitional equality for `PaperLib.Dynamics.mpcShiftSeq`. -/
theorem mpcShiftSeq_def {N : ℕ} (u : Fin N → F) (uf : F) (k : Fin N) :
    mpcShiftSeq u uf k = if hk : k.val + 1 < N then u ⟨k.val + 1, hk⟩ else uf := by rfl

/-- On interior stages `k.1 + 1 < N`, `PaperLib.Dynamics.mpcShiftSeq u uf k` equals
`u ⟨k.1 + 1, hk⟩`. -/
theorem mpcShiftSeq_of_succ_lt {N : ℕ} (u : Fin N → F) (uf : F) {k : Fin N}
    (hk : k.val + 1 < N) :
    mpcShiftSeq u uf k = u ⟨k.val + 1, hk⟩ := by
  simp [mpcShiftSeq, hk]

/-- When `N ≤ k.1 + 1` (i.e. `k.1 = N - 1`), `PaperLib.Dynamics.mpcShiftSeq u uf k` equals `uf`. -/
theorem mpcShiftSeq_of_ge {N : ℕ} (u : Fin N → F) (uf : F) {k : Fin N} (hk : N ≤ k.val + 1) :
    mpcShiftSeq u uf k = uf := by
  have hnot : ¬ k.val + 1 < N := not_lt.mpr hk
  simp [mpcShiftSeq, hnot]

/-- At the final stage `Fin.last M`, `PaperLib.Dynamics.mpcShiftSeq u uf (Fin.last M) = uf`. -/
@[simp, grind =]
theorem mpcShiftSeq_last {M : ℕ} (u : Fin (M + 1) → F) (uf : F) :
    mpcShiftSeq u uf (Fin.last M) = uf :=
  mpcShiftSeq_of_ge u uf le_rfl

/-- **Shifted rollout agreement**: for `1 ≤ N` and every `k` with `k + 1 ≤ N`, rolling out
`mpcShiftSeq u₀ uf` from `f x (u₀ ⟨0, hN⟩)` agrees at step `k` with `mpcRollout f x u₀ (k + 1)`. -/
theorem mpcRollout_mpcShiftSeq_eq (f : E → F → E) (x : E) {N : ℕ} (hN : 1 ≤ N) (u₀ : Fin N → F)
    (uf : F) {k : ℕ} (hk : k + 1 ≤ N) :
    mpcRollout f (f x (u₀ ⟨0, hN⟩)) (mpcShiftSeq u₀ uf) k = mpcRollout f x u₀ (k + 1) := by
  induction k with
  | zero => symm; exact mpcRollout_one_of_pos f x u₀ hN
  | succ k ih =>
    have hk_succ : k + 1 < N := hk
    have hk_lt : k < N := Nat.lt_of_succ_lt hk_succ
    rw [mpcRollout_succ_of_lt _ _ _ hk_lt, ih (le_of_lt hk_succ),
      mpcShiftSeq_of_succ_lt u₀ uf hk_succ, mpcRollout_succ_of_lt _ _ _ hk_succ]

/-- **Terminal state of shifted rollout**: for `1 ≤ N`, step `N` of `mpcShiftSeq u₀ uf` from
`f x (u₀ ⟨0, hN⟩)` equals `f (mpcRollout f x u₀ N) uf`. -/
theorem mpcRollout_mpcShiftSeq_horizon (f : E → F → E) (x : E) {N : ℕ} (hN : 1 ≤ N)
    (u₀ : Fin N → F) (uf : F) :
    mpcRollout f (f x (u₀ ⟨0, hN⟩)) (mpcShiftSeq u₀ uf) N = f (mpcRollout f x u₀ N) uf := by
  cases N with
  | zero => omega
  | succ M =>
    rw [mpcRollout_succ_of_lt _ _ _ (Nat.lt_succ_self M),
      mpcRollout_mpcShiftSeq_eq f x hN u₀ uf le_rfl]
    congr 1
    exact mpcShiftSeq_last u₀ uf

/-- **Exact cost-difference identity for `PaperLib.Dynamics.mpcShiftSeq`**: for `1 ≤ N`,
`V_N(f(x, u₀ 0), ũ) - V_N(x, u₀) = -ℓ(x, u₀ 0) + ℓ(z, uf) + Vf(f(z, uf)) - Vf(z)` where
`z = mpcRollout f x u₀ N`. -/
theorem mpcCost_mpcShiftSeq_sub (f : E → F → E) (ℓ : E → F → ℝ) (Vf : E → ℝ) (x : E) {N : ℕ}
    (hN : 1 ≤ N) (u₀ : Fin N → F) (uf : F) :
    mpcCost f ℓ Vf N (f x (u₀ ⟨0, hN⟩)) (mpcShiftSeq u₀ uf) - mpcCost f ℓ Vf N x u₀ =
      -ℓ x (u₀ ⟨0, hN⟩) + ℓ (mpcRollout f x u₀ N) uf +
        Vf (f (mpcRollout f x u₀ N) uf) - Vf (mpcRollout f x u₀ N) := by
  cases N with
  | zero => omega
  | succ M =>
    have hterm := mpcRollout_mpcShiftSeq_horizon f x hN u₀ uf
    have hlast_state :
        mpcRollout f (f x (u₀ ⟨0, hN⟩)) (mpcShiftSeq u₀ uf) M = mpcRollout f x u₀ (M + 1) :=
      mpcRollout_mpcShiftSeq_eq f x hN u₀ uf le_rfl
    have hsum_eq :
        (∑ i : Fin M, ℓ (mpcRollout f (f x (u₀ ⟨0, hN⟩)) (mpcShiftSeq u₀ uf) i.castSucc.val)
          (mpcShiftSeq u₀ uf i.castSucc)) =
        ∑ i : Fin M, ℓ (mpcRollout f x u₀ i.succ.val) (u₀ i.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_succ : i.castSucc.val + 1 < M + 1 := by
        rw [Fin.val_castSucc]
        exact Nat.succ_lt_succ i.isLt
      rw [Fin.val_castSucc, Fin.val_succ,
        mpcRollout_mpcShiftSeq_eq f x hN u₀ uf (Nat.succ_le_succ (le_of_lt i.isLt)),
        mpcShiftSeq_of_succ_lt u₀ uf hi_succ]
      rfl
    rw [mpcCost_def, mpcCost_def, hterm, Fin.sum_univ_castSucc, Fin.sum_univ_succ, hsum_eq,
      Fin.val_last, hlast_state, mpcShiftSeq_last, Fin.val_zero, mpcRollout_zero]
    have h0 : (⟨0, hN⟩ : Fin (M + 1)) = 0 := rfl
    rw [h0]
    ring

/-- **Shifted sequence feasibility**: if `u₀` is feasible at `x` (`1 ≤ N`) and `uf` satisfies
`(z, uf) ∈ Z` and `f z uf ∈ Xf` at `z = mpcRollout f x u₀ N`, then `mpcShiftSeq u₀ uf` is feasible
at `f x (u₀ ⟨0, hN⟩)`. -/
theorem mpcShiftSeq_mem_mpcFeasibleControls {f : E → F → E} {Z : Set (E × F)} {Xf : Set E}
    {N : ℕ} (hN : 1 ≤ N) {x : E} {u₀ : Fin N → F} {uf : F}
    (hu₀ : u₀ ∈ mpcFeasibleControls f Z Xf N x)
    (hZ_uf : (mpcRollout f x u₀ N, uf) ∈ Z) (hXf_uf : f (mpcRollout f x u₀ N) uf ∈ Xf) :
    mpcShiftSeq u₀ uf ∈ mpcFeasibleControls f Z Xf N (f x (u₀ ⟨0, hN⟩)) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [mpcRollout_mpcShiftSeq_eq f x hN u₀ uf k.isLt]
    by_cases hk : k.val + 1 < N
    · rw [mpcShiftSeq_of_succ_lt u₀ uf hk]
      exact hu₀.1 ⟨k.val + 1, hk⟩
    · have heq : k.val + 1 = N := by omega
      rw [mpcShiftSeq_of_ge u₀ uf (not_lt.mp hk), heq]
      exact hZ_uf
  · rw [mpcRollout_mpcShiftSeq_horizon f x hN u₀ uf]
    exact hXf_uf

/-- One-step state constraint satisfaction `f x (u₀ ⟨0, hN⟩) ∈ X` for any feasible sequence `u₀`
when `Z` projects into `X` and `Xf ⊆ X`. -/
theorem step_mem_state_of_mem_mpcFeasibleControls {f : E → F → E} {X : Set E} {Z : Set (E × F)}
    {Xf : Set E} {N : ℕ} (hN : 1 ≤ N) (hZX : ∀ p ∈ Z, p.1 ∈ X) (hXfX : Xf ⊆ X) {x : E}
    {u₀ : Fin N → F} (hu₀ : u₀ ∈ mpcFeasibleControls f Z Xf N x) :
    f x (u₀ ⟨0, hN⟩) ∈ X := by
  rw [← mpcRollout_one_of_pos f x u₀ hN]
  by_cases hN1 : N = 1
  · subst hN1
    exact hXfX hu₀.2
  · have h1 : 1 < N := by omega
    exact hZX _ (hu₀.1 ⟨1, h1⟩)

/-- **Recursive feasibility**: under `1 ≤ N`, `∀ p ∈ Z, p.1 ∈ X`, and the terminal control
invariance condition `∀ z ∈ Xf, ∃ uf, (z, uf) ∈ Z ∧ f z uf ∈ Xf`, every feasible sequence `u₀` at
`x` steps to `f x (u₀ ⟨0, hN⟩) ∈ mpcFeasibleRegion f X Z Xf N`. -/
theorem step_mem_mpcFeasibleRegion {f : E → F → E} {X : Set E} {Z : Set (E × F)} {Xf : Set E}
    {N : ℕ} (hN : 1 ≤ N) (hZX : ∀ p ∈ Z, p.1 ∈ X)
    (hInv : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf)
    {x : E} {u₀ : Fin N → F} (hu₀ : u₀ ∈ mpcFeasibleControls f Z Xf N x) :
    f x (u₀ ⟨0, hN⟩) ∈ mpcFeasibleRegion f X Z Xf N := by
  obtain ⟨uf, hZ_uf, hXf_uf⟩ := hInv (mpcRollout f x u₀ N) hu₀.2
  have hmem := mpcShiftSeq_mem_mpcFeasibleControls hN hu₀ hZ_uf hXf_uf
  exact ⟨hZX _ (hmem.1 ⟨0, hN⟩), ⟨mpcShiftSeq u₀ uf, hmem⟩⟩

/-- **Shifted sequence cost-decrease bound**: when `uf` satisfies the terminal dissipation bound
`Vf (f z uf) - Vf z ≤ -ℓ z uf` at `z = mpcRollout f x u₀ N`,
`mpcCost f ℓ Vf N (f x (u₀ ⟨0, hN⟩)) (mpcShiftSeq u₀ uf) ≤`
`mpcCost f ℓ Vf N x u₀ - ℓ x (u₀ ⟨0, hN⟩)`. -/
theorem mpcCost_mpcShiftSeq_le {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {x : E} {N : ℕ}
    (hN : 1 ≤ N) {u₀ : Fin N → F} {uf : F}
    (hdiss : Vf (f (mpcRollout f x u₀ N) uf) - Vf (mpcRollout f x u₀ N) ≤
      -ℓ (mpcRollout f x u₀ N) uf) :
    mpcCost f ℓ Vf N (f x (u₀ ⟨0, hN⟩)) (mpcShiftSeq u₀ uf) ≤
      mpcCost f ℓ Vf N x u₀ - ℓ x (u₀ ⟨0, hN⟩) := by
  linarith [mpcCost_mpcShiftSeq_sub f ℓ Vf x hN u₀ uf]

/-- **One-step optimal value upper bound along any feasible sequence**: under nonnegative `ℓ`, `Vf`
and the terminal control-Lyapunov condition, any feasible sequence `u₀` at `x` satisfies
`mpcOptimalValue f ℓ Vf Z Xf N (f x (u₀ ⟨0, hN⟩)) ≤ mpcCost f ℓ Vf N x u₀ - ℓ x (u₀ ⟨0, hN⟩)`. -/
theorem mpcOptimalValue_step_le_of_mem {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} (hN : 1 ≤ N)
    (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {x : E} {u₀ : Fin N → F} (hu₀ : u₀ ∈ mpcFeasibleControls f Z Xf N x) :
    mpcOptimalValue f ℓ Vf Z Xf N (f x (u₀ ⟨0, hN⟩)) ≤
      mpcCost f ℓ Vf N x u₀ - ℓ x (u₀ ⟨0, hN⟩) := by
  obtain ⟨uf, hZ_uf, hXf_uf, hdiss⟩ := hCLF (mpcRollout f x u₀ N) hu₀.2
  have hmem := mpcShiftSeq_mem_mpcFeasibleControls hN hu₀ hZ_uf hXf_uf
  exact (mpcOptimalValue_le_of_mem (bddBelow_mpcCost_image_of_nonneg hℓ hVf _) hmem).trans
    (mpcCost_mpcShiftSeq_le hN hdiss)

/-- **One-step optimal value decrease along an MPC-optimal sequence**:
`V_N^0(f(x, u₀ 0)) - V_N^0(x) ≤ -ℓ(x, u₀ 0)`. -/
theorem IsMPCOptimalSeq.mpcOptimalValue_step_sub_le {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {Z : Set (E × F)} {Xf : Set E} {N : ℕ} (hN : 1 ≤ N)
    (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {x : E} {u₀ : Fin N → F} (hopt : IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀) :
    mpcOptimalValue f ℓ Vf Z Xf N (f x (u₀ ⟨0, hN⟩)) - mpcOptimalValue f ℓ Vf Z Xf N x ≤
      -ℓ x (u₀ ⟨0, hN⟩) := by
  have hstep := mpcOptimalValue_step_le_of_mem hN hℓ hVf hCLF hopt.1
  rw [hopt.mpcCost_eq_mpcOptimalValue] at hstep
  linarith

/-- **Closed-loop positive invariance of `mpcFeasibleRegion`** under any MPC receding-horizon
feedback law `κ`. -/
theorem IsMPCFeedbackLaw.mapsTo_mpcFeasibleRegion {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {X : Set E} {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {hN : 1 ≤ N} {κ : E → F}
    (hκ : IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ) (hZX : ∀ p ∈ Z, p.1 ∈ X)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf) :
    Set.MapsTo (fun x ↦ f x (κ x)) (mpcFeasibleRegion f X Z Xf N)
      (mpcFeasibleRegion f X Z Xf N) := by
  intro x hx
  obtain ⟨u₀, hu₀, hκx⟩ := hκ x hx
  dsimp only
  rw [hκx]
  exact step_mem_mpcFeasibleRegion hN hZX (fun z hz ↦
    let ⟨uf, h1, h2, _⟩ := hCLF z hz; ⟨uf, h1, h2⟩) hu₀.1

/-- **Closed-loop dynamic-programming dissipation inequality** for any MPC receding-horizon feedback
law `κ`: `V_N^0(f(x, κ x)) - V_N^0(x) ≤ -ℓ(x, κ x)` on `mpcFeasibleRegion`. -/
theorem IsMPCFeedbackLaw.mpcOptimalValue_step_sub_le {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ}
    {X : Set E} {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {hN : 1 ≤ N} {κ : E → F}
    (hκ : IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ)
    (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {x : E} (hx : x ∈ mpcFeasibleRegion f X Z Xf N) :
    mpcOptimalValue f ℓ Vf Z Xf N (f x (κ x)) - mpcOptimalValue f ℓ Vf Z Xf N x ≤
      -ℓ x (κ x) := by
  obtain ⟨u₀, hu₀, hκx⟩ := hκ x hx
  rw [hκx]
  exact hu₀.mpcOptimalValue_step_sub_le hN hℓ hVf hCLF

end RecursiveFeasibility

/-! ## 4. Rawlings–Mayne–Diehl Set Asymptotic Stability and Infinite-Horizon Cost Bounds -/

section SetAsymptoticStabilityAndCostBounds

/-- **Rawlings–Mayne–Diehl optimal attainment on `mpcFeasibleRegion`**: under compact `U`, closed
`Z ⊆ X ×ˢ U` and `Xf`, and continuous `f`, `ℓ`, `Vf`, every state in `mpcFeasibleRegion` admits an
MPC-optimal sequence. -/
theorem mpc_exists_optimal_on_feasibleRegion {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {X : Set E} {U : Set F} {Z : Set (E × F)}
    {Xf : Set E} (hU : IsCompact U) (hZ_closed : IsClosed Z) (hZXU : Z ⊆ X ×ˢ U)
    (hXf_closed : IsClosed Xf) (hf : ContinuousOn (Function.uncurry f) Z)
    (hℓ : ContinuousOn (Function.uncurry ℓ) Z) (hVf : ContinuousOn Vf Xf) {N : ℕ} {x : E}
    (hx : x ∈ mpcFeasibleRegion f X Z Xf N) :
    ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧
      mpcCost f ℓ Vf N x u₀ = mpcOptimalValue f ℓ Vf Z Xf N x :=
  exists_isMPCOptimalSeq hU hZ_closed (fun _ hp ↦ (hZXU hp).2) hXf_closed hf hℓ hVf hx.2

/-- **Rawlings–Mayne–Diehl MPC value-function set Lyapunov theorem**: under nonnegative stage and
terminal costs, terminal control-Lyapunov dissipation, stage-cost coercivity
`α₁ (infDist x Xstar) ≤ ℓ x u` on `Z`, and value upper bound `V_N^0(x) ≤ α (infDist x Xstar)` on
`mpcFeasibleRegion`, `PaperLib.Dynamics.mpcOptimalValue` is a strict discrete-time set Lyapunov
function on `mpcFeasibleRegion` with respect to `Xstar` under any MPC feedback law `κ`. -/
theorem mpc_isDiscreteSetLyapunovOn {E F : Type*} [PseudoMetricSpace E] {f : E → F → E}
    {ℓ : E → F → ℝ} {Vf : E → ℝ} {X : Set E} {Z : Set (E × F)} {Xf Xstar : Set E} {N : ℕ}
    (hN : 1 ≤ N) (hZX : ∀ p ∈ Z, p.1 ∈ X)
    (hℓ_nonneg : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf_nonneg : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {α₁ α : ℝ → ℝ} (hα₁ : IsClassKInf α₁) (hα : IsClassKInf α)
    (hℓ_low : ∀ x ∈ mpcFeasibleRegion f X Z Xf N, ∀ u : F, (x, u) ∈ Z →
      α₁ (Metric.infDist x Xstar) ≤ ℓ x u)
    (hV_up : ∀ x ∈ mpcFeasibleRegion f X Z Xf N,
      mpcOptimalValue f ℓ Vf Z Xf N x ≤ α (Metric.infDist x Xstar))
    {κ : E → F} (hκ : IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ) :
    IsDiscreteSetLyapunovOn (fun x ↦ f x (κ x)) (mpcFeasibleRegion f X Z Xf N) Xstar
      (mpcOptimalValue f ℓ Vf Z Xf N) := by
  refine IsDiscreteSetLyapunovOn.of_same_lower_decay
    (hκ.mapsTo_mpcFeasibleRegion hZX hCLF) hα₁ hα ?_ hV_up ?_
  · intro x hx
    obtain ⟨u₀, hu₀, hκx⟩ := hκ x hx
    calc α₁ (Metric.infDist x Xstar)
        ≤ ℓ x (κ x) := hℓ_low x hx (κ x) (hκ.pair_mem hx)
      _ = ℓ x (u₀ ⟨0, hN⟩) := by rw [hκx]
      _ ≤ mpcCost f ℓ Vf N x u₀ := stage_zero_le_mpcCost_of_mem hN hℓ_nonneg hVf_nonneg hu₀.1
      _ = mpcOptimalValue f ℓ Vf Z Xf N x := hu₀.mpcCost_eq_mpcOptimalValue
  · intro x hx
    have hstep := hκ.mpcOptimalValue_step_sub_le hℓ_nonneg hVf_nonneg hCLF hx
    have hlow := hℓ_low x hx (κ x) (hκ.pair_mem hx)
    linarith

/-- **Rawlings–Mayne–Diehl set asymptotic stability of nonlinear MPC**: under the stabilizing
stage, terminal, and value-function bounds, `Xstar` is asymptotically stable on `mpcFeasibleRegion`
under the closed-loop dynamics `x ↦ f x (κ x)` of every MPC receding-horizon feedback law `κ`, and
optimal sequences are attained throughout `mpcFeasibleRegion`. -/
theorem mpc_isDiscreteSetAsympStableOn {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {X : Set E} {U : Set F} {Z : Set (E × F)}
    {Xf Xstar : Set E} {N : ℕ} (hN : 1 ≤ N) (hU : IsCompact U) (hZ_closed : IsClosed Z)
    (hZXU : Z ⊆ X ×ˢ U) (hXf_closed : IsClosed Xf)
    (hf : ContinuousOn (Function.uncurry f) Z) (hℓ_cont : ContinuousOn (Function.uncurry ℓ) Z)
    (hVf_cont : ContinuousOn Vf Xf)
    (hℓ_nonneg : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf_nonneg : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {α₁ α : ℝ → ℝ} (hα₁ : IsClassKInf α₁) (hα : IsClassKInf α)
    (hℓ_low : ∀ x ∈ mpcFeasibleRegion f X Z Xf N, ∀ u : F, (x, u) ∈ Z →
      α₁ (Metric.infDist x Xstar) ≤ ℓ x u)
    (hV_up : ∀ x ∈ mpcFeasibleRegion f X Z Xf N,
      mpcOptimalValue f ℓ Vf Z Xf N x ≤ α (Metric.infDist x Xstar)) :
    (∀ x ∈ mpcFeasibleRegion f X Z Xf N,
      ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧
        mpcCost f ℓ Vf N x u₀ = mpcOptimalValue f ℓ Vf Z Xf N x) ∧
    ∀ κ : E → F, IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ →
      IsDiscreteSetLyapunovOn (fun x ↦ f x (κ x)) (mpcFeasibleRegion f X Z Xf N) Xstar
        (mpcOptimalValue f ℓ Vf Z Xf N) ∧
      IsDiscreteSetAsympStableOn (fun x ↦ f x (κ x)) (mpcFeasibleRegion f X Z Xf N) Xstar :=
  ⟨fun _ hx ↦ mpc_exists_optimal_on_feasibleRegion hU hZ_closed hZXU hXf_closed hf hℓ_cont
      hVf_cont hx,
    fun _ hκ ↦
      let hLyap := mpc_isDiscreteSetLyapunovOn hN (fun _ hp ↦ (hZXU hp).1) hℓ_nonneg hVf_nonneg
        hCLF hα₁ hα hℓ_low hV_up hκ
      ⟨hLyap, hLyap.isDiscreteSetAsympStableOn⟩⟩

/-- Metric-space compact-terminal specialization of
`PaperLib.Dynamics.mpc_isDiscreteSetAsympStableOn`. -/
theorem mpc_isDiscreteSetAsympStableOn_of_isCompact {E F : Type*} [MetricSpace E]
    [TopologicalSpace F] {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {X : Set E} {U : Set F}
    {Z : Set (E × F)} {Xf Xstar : Set E} {N : ℕ} (hN : 1 ≤ N) (hU : IsCompact U)
    (hZ_closed : IsClosed Z) (hZXU : Z ⊆ X ×ˢ U) (hXf : IsCompact Xf)
    (hf : ContinuousOn (Function.uncurry f) Z) (hℓ_cont : ContinuousOn (Function.uncurry ℓ) Z)
    (hVf_cont : ContinuousOn Vf Xf)
    (hℓ_nonneg : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf_nonneg : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {α₁ α : ℝ → ℝ} (hα₁ : IsClassKInf α₁) (hα : IsClassKInf α)
    (hℓ_low : ∀ x ∈ mpcFeasibleRegion f X Z Xf N, ∀ u : F, (x, u) ∈ Z →
      α₁ (Metric.infDist x Xstar) ≤ ℓ x u)
    (hV_up : ∀ x ∈ mpcFeasibleRegion f X Z Xf N,
      mpcOptimalValue f ℓ Vf Z Xf N x ≤ α (Metric.infDist x Xstar)) :
    (∀ x ∈ mpcFeasibleRegion f X Z Xf N,
      ∃ u₀ : Fin N → F, IsMPCOptimalSeq f ℓ Vf Z Xf N x u₀ ∧
        mpcCost f ℓ Vf N x u₀ = mpcOptimalValue f ℓ Vf Z Xf N x) ∧
    ∀ κ : E → F, IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ →
      IsDiscreteSetLyapunovOn (fun x ↦ f x (κ x)) (mpcFeasibleRegion f X Z Xf N) Xstar
        (mpcOptimalValue f ℓ Vf Z Xf N) ∧
      IsDiscreteSetAsympStableOn (fun x ↦ f x (κ x)) (mpcFeasibleRegion f X Z Xf N) Xstar :=
  mpc_isDiscreteSetAsympStableOn hN hU hZ_closed hZXU hXf.isClosed hf hℓ_cont hVf_cont hℓ_nonneg
    hVf_nonneg hCLF hα₁ hα hℓ_low hV_up

/-! ### Infinite-horizon admissible controls and closed-loop performance bounds -/

/-- Infinite-horizon admissible control sequences `u : ℕ → F` from `x₀ : E` satisfying
`(stateRollout (fun _ ↦ f) x₀ u n, u n) ∈ Z` for all `n : ℕ` and summable stage cost. -/
def mpcAdmissibleInfControls {E F : Type*} (f : E → F → E) (ℓ : E → F → ℝ) (Z : Set (E × F))
    (x₀ : E) : Set (ℕ → F) :=
  {u | (∀ n : ℕ, (stateRollout (fun _ ↦ f) x₀ u n, u n) ∈ Z) ∧
    Summable (fun n : ℕ ↦ ℓ (stateRollout (fun _ ↦ f) x₀ u n) (u n))}

/-- Definitional equality for `PaperLib.Dynamics.mpcAdmissibleInfControls`. -/
theorem mpcAdmissibleInfControls_def {E F : Type*} (f : E → F → E) (ℓ : E → F → ℝ)
    (Z : Set (E × F)) (x₀ : E) :
    mpcAdmissibleInfControls f ℓ Z x₀ =
      {u | (∀ n : ℕ, (stateRollout (fun _ ↦ f) x₀ u n, u n) ∈ Z) ∧
        Summable (fun n : ℕ ↦ ℓ (stateRollout (fun _ ↦ f) x₀ u n) (u n))} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.mpcAdmissibleInfControls`. -/
@[grind =]
theorem mem_mpcAdmissibleInfControls_iff {E F : Type*} {f : E → F → E} {ℓ : E → F → ℝ}
    {Z : Set (E × F)} {x₀ : E} {u : ℕ → F} :
    u ∈ mpcAdmissibleInfControls f ℓ Z x₀ ↔
      (∀ n : ℕ, (stateRollout (fun _ ↦ f) x₀ u n, u n) ∈ Z) ∧
        Summable (fun n : ℕ ↦ ℓ (stateRollout (fun _ ↦ f) x₀ u n) (u n)) := Iff.rfl

/-- Set of cumulative stage costs `∑' n, ℓ (stateRollout (fun _ ↦ f) x₀ u n) (u n)` over all
infinite-horizon admissible control sequences `u ∈ mpcAdmissibleInfControls f ℓ Z x₀`. -/
noncomputable def mpcAdmissibleInfCosts {E F : Type*} (f : E → F → E) (ℓ : E → F → ℝ)
    (Z : Set (E × F)) (x₀ : E) : Set ℝ :=
  (fun u : ℕ → F ↦ ∑' n : ℕ, ℓ (stateRollout (fun _ ↦ f) x₀ u n) (u n)) ''
    mpcAdmissibleInfControls f ℓ Z x₀

/-- Definitional equality for `PaperLib.Dynamics.mpcAdmissibleInfCosts`. -/
theorem mpcAdmissibleInfCosts_def {E F : Type*} (f : E → F → E) (ℓ : E → F → ℝ) (Z : Set (E × F))
    (x₀ : E) :
    mpcAdmissibleInfCosts f ℓ Z x₀ =
      (fun u : ℕ → F ↦ ∑' n : ℕ, ℓ (stateRollout (fun _ ↦ f) x₀ u n) (u n)) ''
        mpcAdmissibleInfControls f ℓ Z x₀ := by rfl

/-- Infinite-horizon optimal value `V_∞^0(x₀) = sInf (mpcAdmissibleInfCosts f ℓ Z x₀)`. -/
noncomputable def mpcInfOptimalValue {E F : Type*} (f : E → F → E) (ℓ : E → F → ℝ)
    (Z : Set (E × F)) (x₀ : E) : ℝ :=
  sInf (mpcAdmissibleInfCosts f ℓ Z x₀)

/-- Definitional equality for `PaperLib.Dynamics.mpcInfOptimalValue`. -/
theorem mpcInfOptimalValue_def {E F : Type*} (f : E → F → E) (ℓ : E → F → ℝ) (Z : Set (E × F))
    (x₀ : E) :
    mpcInfOptimalValue f ℓ Z x₀ = sInf (mpcAdmissibleInfCosts f ℓ Z x₀) := by rfl

/-- When `ℓ ≥ 0` on `Z`, `PaperLib.Dynamics.mpcAdmissibleInfCosts f ℓ Z x₀` is bounded below by
`0`. -/
theorem bddBelow_mpcAdmissibleInfCosts_of_nonneg {E F : Type*} {f : E → F → E} {ℓ : E → F → ℝ}
    {Z : Set (E × F)} (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (x₀ : E) :
    BddBelow (mpcAdmissibleInfCosts f ℓ Z x₀) :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact tsum_nonneg fun n ↦ hℓ _ (hu.1 n)⟩

/-- **Summability of closed-loop MPC stage costs**: along any trajectory `x 0 = x₀`,
`x (n + 1) = f (x n) (κ (x n))` starting at `x₀ ∈ mpcFeasibleRegion`, `n ↦ ℓ (x n) (κ (x n))` is
summable. -/
theorem IsMPCFeedbackLaw.summable_stage_seq {E F : Type*} {f : E → F → E} {ℓ : E → F → ℝ}
    {Vf : E → ℝ} {X : Set E} {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {hN : 1 ≤ N} {κ : E → F}
    (hκ : IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ) (hZX : ∀ p ∈ Z, p.1 ∈ X)
    (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {x₀ : E} (hx₀ : x₀ ∈ mpcFeasibleRegion f X Z Xf N) {x : ℕ → E} (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = f (x n) (κ (x n))) :
    Summable (fun n : ℕ ↦ ℓ (x n) (κ (x n))) :=
  summable_seq_of_dissipation (V := mpcOptimalValue f ℓ Vf Z Xf N)
    (hκ.mapsTo_mpcFeasibleRegion hZX hCLF)
    (fun z _ ↦ mpcOptimalValue_nonneg hℓ hVf z)
    (fun _ hz ↦ hℓ _ (hκ.pair_mem hz))
    (fun _ hz ↦ hκ.mpcOptimalValue_step_sub_le hℓ hVf hCLF hz) hx₀ h0 hstep

/-- **Infinite-horizon closed-loop performance upper bound**: along any closed-loop trajectory
`x 0 = x₀`, `x (n + 1) = f (x n) (κ (x n))` starting at `x₀ ∈ mpcFeasibleRegion`,
`(∑' n : ℕ, ℓ (x n) (κ (x n))) ≤ mpcOptimalValue f ℓ Vf Z Xf N x₀`. -/
theorem IsMPCFeedbackLaw.tsum_stage_seq_le {E F : Type*} {f : E → F → E} {ℓ : E → F → ℝ}
    {Vf : E → ℝ} {X : Set E} {Z : Set (E × F)} {Xf : Set E} {N : ℕ} {hN : 1 ≤ N} {κ : E → F}
    (hκ : IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ) (hZX : ∀ p ∈ Z, p.1 ∈ X)
    (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {x₀ : E} (hx₀ : x₀ ∈ mpcFeasibleRegion f X Z Xf N) {x : ℕ → E} (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = f (x n) (κ (x n))) :
    (∑' n : ℕ, ℓ (x n) (κ (x n))) ≤ mpcOptimalValue f ℓ Vf Z Xf N x₀ :=
  tsum_seq_le_of_dissipation (hκ.mapsTo_mpcFeasibleRegion hZX hCLF)
    (fun z _ ↦ mpcOptimalValue_nonneg hℓ hVf z)
    (fun _ hz ↦ hℓ _ (hκ.pair_mem hz))
    (fun _ hz ↦ hκ.mpcOptimalValue_step_sub_le hℓ hVf hCLF hz) hx₀ h0 hstep

/-- **Two-sided infinite-horizon MPC performance sandwich**: for every `x₀ ∈ mpcFeasibleRegion` and
closed-loop trajectory `x 0 = x₀`, `x (n + 1) = f (x n) (κ (x n))`, the admissible cost set
`mpcAdmissibleInfCosts f ℓ Z x₀` is nonempty and
`mpcInfOptimalValue f ℓ Z x₀ ≤ (∑' n, ℓ (x n) (κ (x n))) ≤ mpcOptimalValue f ℓ Vf Z Xf N x₀`. -/
theorem IsMPCFeedbackLaw.mpcInfOptimalValue_le_tsum_and_le_mpcOptimalValue {E F : Type*}
    {f : E → F → E} {ℓ : E → F → ℝ} {Vf : E → ℝ} {X : Set E} {Z : Set (E × F)} {Xf : Set E}
    {N : ℕ} {hN : 1 ≤ N} {κ : E → F} (hκ : IsMPCFeedbackLaw f ℓ Vf X Z Xf N hN κ)
    (hZX : ∀ p ∈ Z, p.1 ∈ X) (hℓ : ∀ p ∈ Z, 0 ≤ ℓ p.1 p.2) (hVf : ∀ z ∈ Xf, 0 ≤ Vf z)
    (hCLF : ∀ z ∈ Xf, ∃ uf : F, (z, uf) ∈ Z ∧ f z uf ∈ Xf ∧ Vf (f z uf) - Vf z ≤ -ℓ z uf)
    {x₀ : E} (hx₀ : x₀ ∈ mpcFeasibleRegion f X Z Xf N) {x : ℕ → E} (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = f (x n) (κ (x n))) :
    (mpcAdmissibleInfCosts f ℓ Z x₀).Nonempty ∧
      mpcInfOptimalValue f ℓ Z x₀ ≤ (∑' n : ℕ, ℓ (x n) (κ (x n))) ∧
      (∑' n : ℕ, ℓ (x n) (κ (x n))) ≤ mpcOptimalValue f ℓ Vf Z Xf N x₀ := by
  have hroll : stateRollout (fun _ ↦ f) x₀ (fun n ↦ κ (x n)) = x := by
    funext n
    induction n with
    | zero => exact h0.symm
    | succ n ih => rw [stateRollout_succ, ih, hstep n]
  have hD := hκ.mapsTo_mpcFeasibleRegion hZX hCLF
  have hadm : (fun n : ℕ ↦ κ (x n)) ∈ mpcAdmissibleInfControls f ℓ Z x₀ := by
    rw [mem_mpcAdmissibleInfControls_iff, hroll]
    exact ⟨fun n ↦ hκ.pair_mem (mem_of_forall_succ_of_mapsTo hD hx₀ h0 hstep n),
      hκ.summable_stage_seq hZX hℓ hVf hCLF hx₀ h0 hstep⟩
  have hmem_cost : (∑' n : ℕ, ℓ (x n) (κ (x n))) ∈ mpcAdmissibleInfCosts f ℓ Z x₀ :=
    ⟨fun n ↦ κ (x n), hadm, by simp [hroll]⟩
  exact ⟨⟨_, hmem_cost⟩,
    csInf_le (bddBelow_mpcAdmissibleInfCosts_of_nonneg hℓ x₀) hmem_cost,
    hκ.tsum_stage_seq_le hZX hℓ hVf hCLF hx₀ h0 hstep⟩

end SetAsymptoticStabilityAndCostBounds

/-! ## 5. Constrained Scalar Benchmark and Terminal-Dissipation Sharpness -/

section ScalarBenchmarks

/-- Constrained nonlinear scalar benchmark transition `f(x, u) = max 0 (x / 2 - u)`. -/
@[expose] noncomputable def mpcScalarDyn (x u : ℝ) : ℝ := max 0 (x / 2 - u)

/-- Scalar linear stage cost `ℓ(x, u) = x`. -/
@[expose] def mpcScalarStage (x _u : ℝ) : ℝ := x

/-- Stabilizing terminal cost `Vf(x) = 2 * x` for `PaperLib.Dynamics.mpcScalarDyn`. -/
@[expose] noncomputable def mpcScalarTermCost (x : ℝ) : ℝ := 2 * x

/-- Joint state-input constraint box `[0, 1] × [0, 1 / 2]` for the scalar MPC benchmark. -/
@[expose] noncomputable def mpcScalarJointSet : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)

/-- Explicit receding-horizon optimal feedback policy `κ₁(x) = min (x / 2) (1 / 2)` for `N = 1`. -/
@[expose] noncomputable def mpcScalarFeedback (x : ℝ) : ℝ := min (x / 2) (1 / 2)

/-- For every `x ∈ [0, 1]`, the constant `1`-step control `fun _ ↦ mpcScalarFeedback x` is
MPC-optimal with cost `x`. -/
theorem isMPCOptimalSeq_mpcScalar {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IsMPCOptimalSeq mpcScalarDyn mpcScalarStage mpcScalarTermCost mpcScalarJointSet (Icc 0 1) 1 x
      (fun _ ↦ mpcScalarFeedback x) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hfb : mpcScalarFeedback x = x / 2 := min_eq_left (by linarith)
  refine ⟨⟨fun k ↦ ?_, ?_⟩, fun u _ ↦ ?_⟩
  · fin_cases k
    simp only [mpcRollout_zero, mpcScalarJointSet, mem_prod, hfb, mem_Icc]
    exact ⟨hx, by linarith, by linarith⟩
  · simp [mpcRollout_one_of_pos, mpcScalarDyn, hfb]
  · simp only [mpcCost_one, mpcScalarStage, mpcScalarTermCost, mpcScalarDyn, hfb, sub_self,
      max_self, mul_zero, add_zero]
    have hmax : 0 ≤ max 0 (x / 2 - u 0) := le_max_left 0 _
    linarith

/-- Exact `1`-step feasibility region `mpcFeasibleRegion = [0, 1]` for the scalar MPC benchmark. -/
theorem mpcFeasibleRegion_mpcScalar_eq :
    mpcFeasibleRegion mpcScalarDyn (Icc 0 1) mpcScalarJointSet (Icc 0 1) 1 = Icc (0 : ℝ) 1 :=
  Subset.antisymm mpcFeasibleRegion_subset fun x hx ↦
    ⟨hx, ⟨fun _ ↦ mpcScalarFeedback x, (isMPCOptimalSeq_mpcScalar hx).1⟩⟩

/-- Exact `1`-step optimal value `V₁⁰(x) = x` on `[0, 1]` for the scalar MPC benchmark. -/
theorem mpcOptimalValue_mpcScalar_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    mpcOptimalValue mpcScalarDyn mpcScalarStage mpcScalarTermCost mpcScalarJointSet (Icc 0 1) 1 x =
      x := by
  rw [← (isMPCOptimalSeq_mpcScalar hx).mpcCost_eq_mpcOptimalValue]
  simp only [mpcCost_one, mpcScalarStage, mpcScalarTermCost, mpcScalarDyn, mpcScalarFeedback,
    min_eq_left (by linarith [hx.2] : x / 2 ≤ 1 / 2), sub_self, max_self, mul_zero, add_zero]

/-- `PaperLib.Dynamics.mpcScalarFeedback` is a genuine `N = 1` MPC receding-horizon feedback law on
`[0, 1]`. -/
theorem isMPCFeedbackLaw_mpcScalarFeedback :
    IsMPCFeedbackLaw mpcScalarDyn mpcScalarStage mpcScalarTermCost (Icc 0 1) mpcScalarJointSet
      (Icc 0 1) 1 le_rfl mpcScalarFeedback :=
  fun _ hx ↦ ⟨fun _ ↦ mpcScalarFeedback _, isMPCOptimalSeq_mpcScalar hx.1, rfl⟩

/-- **Active nonlinear MPC stability witness**: `{0}` is asymptotically stable on `[0, 1]` under
`x ↦ mpcScalarDyn x (mpcScalarFeedback x)` via
`PaperLib.Dynamics.mpc_isDiscreteSetAsympStableOn`. -/
theorem isDiscreteSetAsympStableOn_mpcScalar :
    IsDiscreteSetLyapunovOn (fun x ↦ mpcScalarDyn x (mpcScalarFeedback x)) (Icc 0 1) {(0 : ℝ)}
      (mpcOptimalValue mpcScalarDyn mpcScalarStage mpcScalarTermCost mpcScalarJointSet (Icc 0 1) 1)
    ∧ IsDiscreteSetAsympStableOn (fun x ↦ mpcScalarDyn x (mpcScalarFeedback x)) (Icc 0 1)
        {(0 : ℝ)} := by
  have hmain := mpc_isDiscreteSetAsympStableOn (f := mpcScalarDyn) (ℓ := mpcScalarStage)
    (Vf := mpcScalarTermCost) (X := Icc (0 : ℝ) 1) (U := Icc (0 : ℝ) (1 / 2))
    (Z := mpcScalarJointSet) (Xf := Icc (0 : ℝ) 1) (Xstar := {(0 : ℝ)}) (N := 1) le_rfl
    isCompact_Icc (isClosed_Icc.prod isClosed_Icc) Subset.rfl isClosed_Icc
    (continuous_const.max (continuous_fst.div_const (2 : ℝ) |>.sub continuous_snd)).continuousOn
    continuous_fst.continuousOn (continuous_const.mul continuous_id).continuousOn
    (fun _ hp ↦ hp.1.1) (fun _ hz ↦ mul_nonneg zero_le_two hz.1)
    (fun z hz ↦ ⟨0, ⟨hz, le_rfl, by norm_num⟩,
      ⟨le_max_left 0 _, max_le (by norm_num) (by linarith [hz.2])⟩, by
        have hdyn : mpcScalarDyn z 0 = z / 2 := by
          simp [mpcScalarDyn, max_eq_right (by linarith [hz.1] : 0 ≤ z / 2)]
        rw [hdyn]
        simp only [mpcScalarTermCost, mpcScalarStage]
        linarith⟩)
    isClassKInf_id (isClassKInf_mul_left zero_lt_two)
    (fun x hx _ _ ↦ by
      simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg hx.1.1, id_eq,
        mpcScalarStage, le_rfl])
    (fun x hx ↦ by
      rw [mpcOptimalValue_mpcScalar_eq hx.1, Metric.infDist_singleton, Real.dist_eq, sub_zero,
        abs_of_nonneg hx.1.1]
      linarith [hx.1.1])
  simpa only [mpcFeasibleRegion_mpcScalar_eq] using
    hmain.2 mpcScalarFeedback isMPCFeedbackLaw_mpcScalarFeedback

/-- At `x₀ = 1`, `u = fun _ ↦ 1 / 2` is the **unique** `1`-step MPC-optimal control sequence for
the constrained scalar benchmark. -/
theorem isMPCOptimalSeq_mpcScalar_one_iff (u : Fin 1 → ℝ) :
    IsMPCOptimalSeq mpcScalarDyn mpcScalarStage mpcScalarTermCost mpcScalarJointSet (Icc 0 1) 1 1 u
      ↔ u = fun _ ↦ (1 / 2 : ℝ) := by
  constructor
  · intro hopt
    have hu_upper : u 0 ≤ 1 / 2 := (hopt.1.1 0).2.2
    have hle := hopt.2 (fun _ ↦ mpcScalarFeedback 1)
      (isMPCOptimalSeq_mpcScalar (by norm_num : (1 : ℝ) ∈ Icc 0 1)).1
    have hfb1 : mpcScalarFeedback 1 = 1 / 2 := by norm_num [mpcScalarFeedback]
    simp only [mpcCost_one, mpcScalarStage, mpcScalarTermCost, mpcScalarDyn, hfb1, sub_self,
      max_self, mul_zero, add_zero] at hle
    have hmax_le : max 0 ((1 : ℝ) / 2 - u 0) ≤ 0 := by linarith
    have hu_lower : 1 / 2 ≤ u 0 := by linarith [(le_max_right 0 ((1 : ℝ) / 2 - u 0)).trans hmax_le]
    funext i
    fin_cases i
    exact le_antisymm hu_upper hu_lower
  · rintro rfl
    have hfb1 : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) = fun _ ↦ mpcScalarFeedback 1 := by
      funext _; norm_num [mpcScalarFeedback]
    rw [hfb1]
    exact isMPCOptimalSeq_mpcScalar (by norm_num)

/-- Starting at `x₀ = 1`, the closed-loop trajectory under `PaperLib.Dynamics.mpcScalarFeedback`
reaches `0` in one step and achieves infinite-horizon cumulative stage cost `1 = V₁⁰(1)`. -/
theorem tsum_mpcScalar_feedback_one :
    (∑' n : ℕ, mpcScalarStage ((fun x ↦ mpcScalarDyn x (mpcScalarFeedback x))^[n] (1 : ℝ))
      (mpcScalarFeedback ((fun x ↦ mpcScalarDyn x (mpcScalarFeedback x))^[n] (1 : ℝ)))) = 1 ∧
    mpcOptimalValue mpcScalarDyn mpcScalarStage mpcScalarTermCost mpcScalarJointSet (Icc 0 1) 1 1 =
      1 := by
  have hiter : ∀ n : ℕ, n ≠ 0 →
      (fun x ↦ mpcScalarDyn x (mpcScalarFeedback x))^[n] (1 : ℝ) = 0 := by
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      induction m with
      | zero => norm_num [mpcScalarDyn, mpcScalarFeedback]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (Nat.succ_ne_zero m)]
        norm_num [mpcScalarDyn, mpcScalarFeedback]
  refine ⟨?_, mpcOptimalValue_mpcScalar_eq (by norm_num)⟩
  rw [tsum_eq_single 0]
  · simp [mpcScalarStage]
  · intro n hn
    simp [mpcScalarStage, hiter n hn]

/-- Under open-loop zero control `u = 0` from `x₀ = 1`, the cumulative stage cost equals `2 > 1`. -/
theorem tsum_mpcScalar_zeroControl_one :
    (∑' n : ℕ, mpcScalarStage ((fun x ↦ mpcScalarDyn x 0)^[n] (1 : ℝ)) 0) = 2 ∧
    mpcCost mpcScalarDyn mpcScalarStage mpcScalarTermCost 1 1 (fun _ ↦ 0) = 2 := by
  have hiter : ∀ n : ℕ, (fun x ↦ mpcScalarDyn x 0)^[n] (1 : ℝ) = (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mpcScalarDyn, sub_zero,
        max_eq_right (by positivity), pow_succ]
      ring
  refine ⟨?_, by norm_num [mpcCost_one, mpcScalarStage, mpcScalarTermCost, mpcScalarDyn]⟩
  simp_rw [mpcScalarStage, hiter]
  norm_num [tsum_geometric_of_lt_one]

/-! ### Autonomous linear contraction sharpness counterexamples -/

/-- Autonomous contractive scalar plant `f₀(x, u) = x / 2` used for terminal-dissipation
sharpness. -/
@[expose] noncomputable def mpcLinearHalfDyn (x _u : ℝ) : ℝ := x / 2

private lemma mpcFeasibleControls_mpcLinearHalf_one :
    mpcFeasibleControls mpcLinearHalfDyn (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 (1 : ℝ) =
      {fun _ ↦ 0} := by
  ext u
  simp only [mem_mpcFeasibleControls_iff, mem_singleton_iff]
  constructor
  · intro hu
    have hu0 : u 0 = 0 := (hu.1 0).2
    funext i; fin_cases i; exact hu0
  · rintro rfl
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      norm_num [mpcRollout_zero]
    · rw [mpcRollout_one_of_pos _ _ _ le_rfl]
      norm_num [mpcLinearHalfDyn]

private lemma mpcOptimalValue_mpcLinearHalf_one (Vf : ℝ → ℝ) :
    mpcOptimalValue mpcLinearHalfDyn mpcScalarStage Vf (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 1 =
      1 + Vf (1 / 2) := by
  rw [mpcOptimalValue_def, mpcFeasibleControls_mpcLinearHalf_one, image_singleton, csInf_singleton,
    mpcCost_one, mpcScalarStage, mpcLinearHalfDyn]

private lemma tsum_mpcLinearHalf_one :
    (∑' n : ℕ, mpcScalarStage ((fun x ↦ mpcLinearHalfDyn x 0)^[n] (1 : ℝ)) 0) = 2 := by
  have hiter : ∀ n : ℕ, (fun x ↦ mpcLinearHalfDyn x 0)^[n] (1 : ℝ) = (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mpcLinearHalfDyn, pow_succ]
      ring
  simp_rw [mpcScalarStage, hiter]
  norm_num [tsum_geometric_of_lt_one]

/-- **Sharpness of terminal dissipation (`Vf = 0`)**: omitting the terminal control-Lyapunov
dissipation condition yields `V₁⁰(1) = 1 < 2 = ∑' n, ℓ (x n) (κ₁ (x n))`, strictly violating the
infinite-horizon cost upper bound. -/
theorem mpcOptimalValue_lt_tsum_mpcLinearHalf_zeroTerm :
    IsMPCFeedbackLaw mpcLinearHalfDyn mpcScalarStage (fun _ ↦ 0) (Icc 0 1)
      (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 le_rfl (fun _ ↦ 0) ∧
    mpcOptimalValue mpcLinearHalfDyn mpcScalarStage (fun _ ↦ 0)
      (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 1 = 1 ∧
    (∑' n : ℕ, mpcScalarStage ((fun x ↦ mpcLinearHalfDyn x 0)^[n] (1 : ℝ)) 0) = 2 ∧
    mpcOptimalValue mpcLinearHalfDyn mpcScalarStage (fun _ ↦ 0)
      (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 1 <
      (∑' n : ℕ, mpcScalarStage ((fun x ↦ mpcLinearHalfDyn x 0)^[n] (1 : ℝ)) 0) := by
  refine ⟨fun x hx ↦ ⟨fun _ ↦ 0, ⟨⟨fun k ↦ ?_, ?_⟩, fun u hu ↦ ?_⟩, rfl⟩, ?_,
    tsum_mpcLinearHalf_one, ?_⟩
  · fin_cases k
    exact ⟨hx.1, rfl⟩
  · rw [mpcRollout_one_of_pos _ _ _ le_rfl]
    simp only [mpcLinearHalfDyn, mem_Icc]
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  · have hu0 : u 0 = 0 := (hu.1 0).2
    simp [mpcCost_one, hu0]
  · rw [mpcOptimalValue_mpcLinearHalf_one]
    ring
  · rw [mpcOptimalValue_mpcLinearHalf_one, tsum_mpcLinearHalf_one]
    norm_num

/-- **Strictness of the infinite-horizon MPC upper bound (`Vf x = 3 * x`)**: even when all
terminal control-Lyapunov dissipation hypotheses hold, `V₁⁰(1) = 5 / 2 > 2` strictly exceeds the
closed-loop infinite-horizon stage cost. -/
theorem tsum_lt_mpcOptimalValue_mpcLinearHalf_threeTerm :
    (∀ z ∈ Icc (0 : ℝ) 1, ∃ uf : ℝ, (z, uf) ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ∧
      mpcLinearHalfDyn z uf ∈ Icc (0 : ℝ) 1 ∧
      3 * mpcLinearHalfDyn z uf - 3 * z ≤ -mpcScalarStage z uf) ∧
    IsMPCFeedbackLaw mpcLinearHalfDyn mpcScalarStage (fun x ↦ 3 * x) (Icc 0 1)
      (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 le_rfl (fun _ ↦ 0) ∧
    mpcOptimalValue mpcLinearHalfDyn mpcScalarStage (fun x ↦ 3 * x)
      (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 1 = 5 / 2 ∧
    (∑' n : ℕ, mpcScalarStage ((fun x ↦ mpcLinearHalfDyn x 0)^[n] (1 : ℝ)) 0) = 2 ∧
    (∑' n : ℕ, mpcScalarStage ((fun x ↦ mpcLinearHalfDyn x 0)^[n] (1 : ℝ)) 0) <
      mpcOptimalValue mpcLinearHalfDyn mpcScalarStage (fun x ↦ 3 * x)
        (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc 0 1) 1 1 := by
  refine ⟨fun z hz ↦ ⟨0, ⟨hz, rfl⟩,
      ⟨by simp [mpcLinearHalfDyn]; linarith [hz.1],
        by simp [mpcLinearHalfDyn]; linarith [hz.2]⟩,
      by simp [mpcLinearHalfDyn, mpcScalarStage]; linarith [hz.1]⟩,
    fun x hx ↦ ⟨fun _ ↦ 0, ⟨⟨fun k ↦ ?_, ?_⟩, fun u hu ↦ ?_⟩, rfl⟩,
    ?_, tsum_mpcLinearHalf_one, ?_⟩
  · fin_cases k
    exact ⟨hx.1, rfl⟩
  · rw [mpcRollout_one_of_pos _ _ _ le_rfl]
    simp only [mpcLinearHalfDyn, mem_Icc]
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  · have hu0 : u 0 = 0 := (hu.1 0).2
    simp [mpcCost_one, hu0]
  · rw [mpcOptimalValue_mpcLinearHalf_one]
    ring
  · rw [mpcOptimalValue_mpcLinearHalf_one, tsum_mpcLinearHalf_one]
    norm_num

/-- **Combined terminal-dissipation sharpness summary**: on a single contractive plant with compact
constraints and nonnegative continuous stage/terminal costs, zero terminal cost violates the
infinite-horizon upper bound (`V₁⁰(x₀) < ∑' n, ...`) while valid terminal dissipation permits strict
inequality (`∑' n, ... < V₁⁰(x₀)`). -/
private theorem exists_mpc_terminal_dissipation_sharpness_witness :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (X U : Set ℝ) (Z : Set (ℝ × ℝ)) (x₀ : ℝ) (κ : ℝ → ℝ),
      IsCompact U ∧ IsClosed Z ∧ Z ⊆ X ×ˢ U ∧ IsClosed X ∧
      x₀ ∈ mpcFeasibleRegion f X Z X 1 ∧
      IsMPCFeedbackLaw f ℓ (fun _ ↦ 0) X Z X 1 le_rfl κ ∧
      mpcOptimalValue f ℓ (fun _ ↦ 0) Z X 1 x₀ <
        (∑' n : ℕ, ℓ ((fun x ↦ f x (κ x))^[n] x₀) (κ ((fun x ↦ f x (κ x))^[n] x₀))) ∧
      IsMPCFeedbackLaw f ℓ (fun x ↦ 3 * x) X Z X 1 le_rfl κ ∧
      (∑' n : ℕ, ℓ ((fun x ↦ f x (κ x))^[n] x₀) (κ ((fun x ↦ f x (κ x))^[n] x₀))) <
        mpcOptimalValue f ℓ (fun x ↦ 3 * x) Z X 1 x₀ := by
  refine ⟨mpcLinearHalfDyn, mpcScalarStage, Icc 0 1, {0}, Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, 1,
    fun _ ↦ 0, isCompact_singleton, isClosed_Icc.prod isClosed_singleton, Subset.rfl, isClosed_Icc,
    ⟨by norm_num, ⟨fun _ ↦ 0, ?_⟩⟩,
    mpcOptimalValue_lt_tsum_mpcLinearHalf_zeroTerm.1,
    mpcOptimalValue_lt_tsum_mpcLinearHalf_zeroTerm.2.2.2,
    tsum_lt_mpcOptimalValue_mpcLinearHalf_threeTerm.2.1,
    tsum_lt_mpcOptimalValue_mpcLinearHalf_threeTerm.2.2.2.2⟩
  rw [mpcFeasibleControls_mpcLinearHalf_one]
  exact rfl

end ScalarBenchmarks

end PaperLib.Dynamics
