/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Parameterized State Rollout Sensitivity and Recursive Fréchet Chain Rules

Fréchet sensitivity calculus and discrete sensitivity propagators (backpropagation through time)
for parameterized discrete-time state rollouts and stage decisions over general real normed spaces,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parameterized state rollouts and stage decisions** (`Dynamics.paramStateRollout`,
   `Dynamics.paramStageDecision`): trajectories from `s₀ : S` under stage input maps
   `m : ℕ → W → U`, decision layers `layer : ℕ → S × U → X`, and state projection `proj : X → S`,
   built directly on `PaperLib.Dynamics.stateRollout` with strict causality congruence and
   `PaperLib.Dynamics.rolledOutOutput` identification.
2. **Discrete sensitivity propagator and state-path adjustment** (`Dynamics.rolloutPropagator`,
   `Dynamics.statePathAdjustment`): continuous linear propagator operators across stages, cocycle
   composition, stage-interval congruence, recursive state-path sensitivity accumulation,
   vanishing under zero state Jacobians, and direct-plus-state-path sum splitting.
3. **Stage-0 and recursive Fréchet chain rules**: exact one-step Fréchet derivative formulas for
   parameterized stage decisions and state transitions in both `HasFDerivAt` and `fderiv` forms,
   together with inductive differentiability along rollouts.

## Main definitions

- `Dynamics.paramStateRollout`: parameterized discrete-time state rollout `s_k(w)` starting at
  `s₀` under transition `(j, s, u) ↦ proj (layer j (s, u))`.
- `Dynamics.paramStageDecision`: parameterized stage-`k` decision `layer k (s_k(w), m k w)`.
- `Dynamics.rolloutPropagator`: discrete sensitivity propagator transporting stage-`j` decision
  perturbations forward to stage `k`.
- `Dynamics.statePathAdjustment`: cumulative state-path sensitivity adjustment summing indirect
  parameter effects from strictly earlier stages `j < k`.

## Main results

- `Dynamics.paramStateRollout_congr`, `Dynamics.paramStateRollout_congr_control`,
  `Dynamics.paramStageDecision_congr`, `Dynamics.paramStageDecision_eq_rolledOutOutput`: causal
  congruence and `PaperLib.Dynamics.rolledOutOutput` bridge.
- `Dynamics.rolloutPropagator_comp`, `Dynamics.rolloutPropagator_congr`,
  `Dynamics.rolloutPropagator_zero_of_lt`, `Dynamics.statePathAdjustment_succ`,
  `Dynamics.statePathAdjustment_eq_zero_of_Js_zero`,
  `Dynamics.sum_rolloutPropagator_eq_direct_add_statePath`: cocycle composition, recursive
  sensitivity accumulation, vanishing criteria, and direct-plus-state-path splitting.
- `Dynamics.hasFDerivAt_paramStateRollout_zero`, `Dynamics.hasFDerivAt_paramStageDecision_step`,
  `Dynamics.hasFDerivAt_paramStageDecision_zero`, `Dynamics.fderiv_paramStageDecision_zero`,
  `Dynamics.hasFDerivAt_paramStateRollout_succ`, `Dynamics.fderiv_paramStageDecision_eq`,
  `Dynamics.fderiv_paramStateRollout_succ`, `Dynamics.differentiableAt_paramStateRollout`,
  `Dynamics.differentiableAt_paramStageDecision`: stage-0 and recursive Fréchet chain rules and
  inductive differentiability.

## References

- F. Clarke, *Functional Analysis, Calculus of Variations and Optimal Control*, Springer, 2013,
  `doi:10.1007/978-1-4471-4820-3`, ISBN 9781447148197.
- J. T. Betts, *Practical Methods for Optimal Control and Estimation Using Nonlinear Programming*,
  SIAM, 2010, `doi:10.1137/1.9780898718577`, ISBN 9780898716887.
- W. W. Hager, *Lipschitz Continuity for Constrained Processes*, SIAM J. Control Optim. (1979),
  `doi:10.1137/0317026`.
- F. H. Clarke and R. B. Vinter, *The Relationship between the Maximum Principle and Dynamic
  Programming*, SIAM J. Control Optim. 25 (1987), 1291–1311, `doi:10.1137/0325071`.
* Egon Peršak, Miguel F. Anjos, *Decision-Focused Forecasting: A Differentiable Multistage
  Optimisation Architecture*, arXiv:2405.14719 (2024) (source licensed under CC BY 4.0).

## Tags

optimal control, discrete-time rollout, sensitivity analysis, backpropagation through time,
Fréchet derivative
-/

public section

namespace Dynamics

open PaperLib.Dynamics (rolledOutOutput rolledOutOutput_apply stateRollout stateRollout_congr
  stateRollout_succ stateRollout_zero)

/-! ### 1. Parameterized state rollouts and stage decisions -/

section ParamStateRollout

variable {W S U X : Type*}

/-- Parameterized discrete-time state rollout `w ↦ paramStateRollout proj layer s₀ m k w` at step
`k : ℕ`, starting at `s₀ : S` and advancing via `s_{j+1}(w) = proj (layer j (s_j(w), m j w))`. -/
@[expose]
def paramStateRollout (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S) (m : ℕ → W → U)
    (k : ℕ) (w : W) : S :=
  stateRollout (fun j s u ↦ proj (layer j (s, u))) s₀ (fun j ↦ m j w) k

/-- Definitional bridge from `Dynamics.paramStateRollout` to `PaperLib.Dynamics.stateRollout`. -/
theorem paramStateRollout_def (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (k : ℕ) (w : W) :
    paramStateRollout proj layer s₀ m k w =
      stateRollout (fun j s u ↦ proj (layer j (s, u))) s₀ (fun j ↦ m j w) k := rfl

/-- At stage `0`, `Dynamics.paramStateRollout` is constantly equal to the initial state `s₀`. -/
@[simp, grind =]
lemma paramStateRollout_zero (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (w : W) :
    paramStateRollout proj layer s₀ m 0 w = s₀ :=
  stateRollout_zero _ s₀ _

/-- One-step transition identity for `Dynamics.paramStateRollout`. -/
@[simp, grind =]
lemma paramStateRollout_succ (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (k : ℕ) (w : W) :
    paramStateRollout proj layer s₀ m (k + 1) w =
      proj (layer k (paramStateRollout proj layer s₀ m k w, m k w)) :=
  stateRollout_succ _ s₀ _ k

/-- **Strict causality congruence** of `Dynamics.paramStateRollout`: the state at step `k` depends
only on the stage layers `layer t` and parameter-dependent inputs `m t w` at times `t < k`. -/
theorem paramStateRollout_congr {proj : X → S} {layer₁ layer₂ : ℕ → S × U → X} {s₀ : S}
    {m₁ m₂ : ℕ → W → U} {k : ℕ} {w : W}
    (hlayer : ∀ t < k, layer₁ t = layer₂ t) (hm : ∀ t < k, m₁ t w = m₂ t w) :
    paramStateRollout proj layer₁ s₀ m₁ k w = paramStateRollout proj layer₂ s₀ m₂ k w := by
  refine stateRollout_congr (fun t ht ↦ ?_) hm
  funext s u
  rw [hlayer t ht]

/-- Input-map strict causality congruence of `Dynamics.paramStateRollout` for fixed `proj` and
`layer`. -/
theorem paramStateRollout_congr_control {proj : X → S} {layer : ℕ → S × U → X} {s₀ : S}
    {m₁ m₂ : ℕ → W → U} {k : ℕ} {w : W} (hm : ∀ t < k, m₁ t w = m₂ t w) :
    paramStateRollout proj layer s₀ m₁ k w = paramStateRollout proj layer s₀ m₂ k w :=
  paramStateRollout_congr (fun _ _ ↦ rfl) hm

/-- Parameterized stage-`k` decision `w ↦ layer k (paramStateRollout proj layer s₀ m k w, m k w)`
evaluated along the rolled-out state trajectory and current stage input `m k w`. -/
@[expose]
def paramStageDecision (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S) (m : ℕ → W → U)
    (k : ℕ) (w : W) : X :=
  layer k (paramStateRollout proj layer s₀ m k w, m k w)

/-- Definitional unfolding of `Dynamics.paramStageDecision` at stage `k` and parameter `w`. -/
theorem paramStageDecision_def (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (k : ℕ) (w : W) :
    paramStageDecision proj layer s₀ m k w =
      layer k (paramStateRollout proj layer s₀ m k w, m k w) := rfl

/-- Stage-`0` evaluation of `Dynamics.paramStageDecision`: since `s_0(w) = s₀`, stage `0` depends
on `w` exclusively through `m 0 w`. -/
@[simp, grind =]
lemma paramStageDecision_zero (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (w : W) :
    paramStageDecision proj layer s₀ m 0 w = layer 0 (s₀, m 0 w) := by
  rw [paramStageDecision_def, paramStateRollout_zero]

/-- Next-state projection identity `s_{k+1}(w) = proj (x_k(w))` linking `Dynamics.paramStateRollout`
at step `k + 1` to `Dynamics.paramStageDecision` at step `k`. -/
lemma paramStateRollout_succ_eq_proj (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (k : ℕ) (w : W) :
    paramStateRollout proj layer s₀ m (k + 1) w =
      proj (paramStageDecision proj layer s₀ m k w) :=
  paramStateRollout_succ proj layer s₀ m k w

/-- Stage-to-stage recurrence `x_{k+1}(w) = layer (k + 1) (proj (x_k(w)), m (k + 1) w)` for
`Dynamics.paramStageDecision`. -/
lemma paramStageDecision_succ (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (k : ℕ) (w : W) :
    paramStageDecision proj layer s₀ m (k + 1) w =
      layer (k + 1) (proj (paramStageDecision proj layer s₀ m k w), m (k + 1) w) := by
  rw [paramStageDecision_def, paramStateRollout_succ_eq_proj]

/-- Causal congruence of `Dynamics.paramStageDecision`: the stage-`k` decision depends only on
`layer t` and `m t w` for `t ≤ k`. -/
theorem paramStageDecision_congr {proj : X → S} {layer₁ layer₂ : ℕ → S × U → X} {s₀ : S}
    {m₁ m₂ : ℕ → W → U} {k : ℕ} {w : W}
    (hlayer : ∀ t ≤ k, layer₁ t = layer₂ t) (hm : ∀ t ≤ k, m₁ t w = m₂ t w) :
    paramStageDecision proj layer₁ s₀ m₁ k w = paramStageDecision proj layer₂ s₀ m₂ k w := by
  rw [paramStageDecision_def, paramStageDecision_def,
    paramStateRollout_congr (fun t ht ↦ hlayer t ht.le) (fun t ht ↦ hm t ht.le),
    hlayer k le_rfl, hm k le_rfl]

/-- Bridge expressing `Dynamics.paramStageDecision` as an instance of
`PaperLib.Dynamics.rolledOutOutput`. -/
theorem paramStageDecision_eq_rolledOutOutput (proj : X → S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (k : ℕ) (w : W) :
    paramStageDecision proj layer s₀ m k w =
      rolledOutOutput (fun j s u ↦ layer j (s, u))
        (fun j s u ↦ proj (layer j (s, u))) s₀ (fun j ↦ m j w) k := by
  rw [rolledOutOutput_apply, paramStageDecision_def, paramStateRollout_def]

end ParamStateRollout

/-! ### 2. Discrete sensitivity propagator and state-path adjustment -/

section RolloutPropagator

variable {S X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Discrete sensitivity propagator `rolloutPropagator P Js k j : X →L[ℝ] X` transporting stage-`j`
decision perturbations forward to stage `k` through `P : X →L[ℝ] S` and `Js : ℕ → S →L[ℝ] X`:
identity for `k = j`, zero for `k < j`, and `(Js (k + 1)) ∘L P ∘L rolloutPropagator P Js k j`
for `j ≤ k`. -/
@[expose]
def rolloutPropagator (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) : ℕ → ℕ → (X →L[ℝ] X)
  | 0, 0 => ContinuousLinearMap.id ℝ X
  | 0, _ + 1 => 0
  | k + 1, j =>
    if k + 1 = j then ContinuousLinearMap.id ℝ X
    else if k + 1 < j then 0
    else (Js (k + 1)).comp (P.comp (rolloutPropagator P Js k j))

/-- Structural `Nat.rec` characterization of `Dynamics.rolloutPropagator`. -/
theorem rolloutPropagator_def (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) :
    rolloutPropagator P Js =
      Nat.rec (fun j ↦ match j with | 0 => ContinuousLinearMap.id ℝ X | _ + 1 => 0)
        (fun k Φ j ↦
          if k + 1 = j then ContinuousLinearMap.id ℝ X
          else if k + 1 < j then 0
          else (Js (k + 1)).comp (P.comp (Φ j))) := by
  funext k j
  induction k generalizing j with
  | zero => cases j <;> rfl
  | succ k ih => simp only [rolloutPropagator, ih]

/-- On the diagonal `j = k`, `Dynamics.rolloutPropagator` is the continuous linear identity
on `X`. -/
@[simp, grind =] lemma rolloutPropagator_self (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) (k : ℕ) :
    rolloutPropagator P Js k k = ContinuousLinearMap.id ℝ X := by
  cases k <;> simp [rolloutPropagator]

/-- Strict causality of `Dynamics.rolloutPropagator`: for future stages `k < j`, the propagator
vanishes identically. -/
@[simp, grind =]
lemma rolloutPropagator_of_lt {P : X →L[ℝ] S} {Js : ℕ → S →L[ℝ] X} {k j : ℕ} (h : k < j) :
    rolloutPropagator P Js k j = 0 := by
  cases k with
  | zero => cases j with | zero => exact absurd h (Nat.lt_irrefl 0) | succ _ => rfl
  | succ k => simp [rolloutPropagator, ne_of_lt h, h]

/-- One-step forward recursion of `Dynamics.rolloutPropagator` for `j ≤ k`. -/
@[simp, grind =]
lemma rolloutPropagator_succ_of_le {P : X →L[ℝ] S} {Js : ℕ → S →L[ℝ] X} {k j : ℕ} (h : j ≤ k) :
    rolloutPropagator P Js (k + 1) j =
      (Js (k + 1)).comp (P.comp (rolloutPropagator P Js k j)) := by
  simp [rolloutPropagator, Nat.ne_of_gt (Nat.lt_succ_of_le h),
    not_lt_of_ge (Nat.le_succ_of_le h)]

/-- **Discrete cocycle / semigroup property** of `Dynamics.rolloutPropagator`: for `j ≤ m ≤ k`,
propagating from `j` to `m` and then from `m` to `k` equals propagating directly from `j` to `k`. -/
theorem rolloutPropagator_comp {P : X →L[ℝ] S} {Js : ℕ → S →L[ℝ] X} {j m k : ℕ}
    (hjm : j ≤ m) (hmk : m ≤ k) :
    (rolloutPropagator P Js k m).comp (rolloutPropagator P Js m j) =
      rolloutPropagator P Js k j := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm
    simp
  | succ k ih =>
    rcases Nat.of_le_succ hmk with hmk' | rfl
    · rw [rolloutPropagator_succ_of_le hmk', rolloutPropagator_succ_of_le (le_trans hjm hmk'),
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ← ih hmk']
    · simp

/-- Stage-interval congruence of `Dynamics.rolloutPropagator`: `rolloutPropagator P Js k j` depends
on `Js i` only for intermediate indices `j < i ≤ k`. -/
theorem rolloutPropagator_congr {P : X →L[ℝ] S} {Js₁ Js₂ : ℕ → S →L[ℝ] X} {k j : ℕ}
    (hJs : ∀ i, j < i → i ≤ k → Js₁ i = Js₂ i) :
    rolloutPropagator P Js₁ k j = rolloutPropagator P Js₂ k j := by
  induction k with
  | zero => cases j <;> rfl
  | succ k ih =>
    rcases lt_trichotomy (k + 1) j with hlt | rfl | hgt
    · rw [rolloutPropagator_of_lt hlt, rolloutPropagator_of_lt hlt]
    · simp
    · have hjk : j ≤ k := Nat.le_of_lt_succ hgt
      rw [rolloutPropagator_succ_of_le hjk, rolloutPropagator_succ_of_le hjk,
        hJs (k + 1) hgt le_rfl, ih (fun i hji hik ↦ hJs i hji (Nat.le_succ_of_le hik))]

/-- Whenever all state Jacobians `Js` vanish and `j < k`, the strict off-diagonal propagator
`rolloutPropagator P Js k j` vanishes. -/
theorem rolloutPropagator_zero_of_lt {P : X →L[ℝ] S} {Js : ℕ → S →L[ℝ] X} {k j : ℕ}
    (hjk : j < k) (hJs : ∀ i, Js i = 0) :
    rolloutPropagator P Js k j = 0 := by
  cases k with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ k =>
    rw [rolloutPropagator_succ_of_le (Nat.le_of_lt_succ hjk), hJs (k + 1),
      ContinuousLinearMap.zero_comp]

end RolloutPropagator

section StatePathAdjustment

variable {W S U X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Cumulative state-path sensitivity adjustment at stage `k`: sums the indirect parameter effects
from strictly earlier stages `j < k` propagated forward via `Dynamics.rolloutPropagator`. -/
@[expose]
def statePathAdjustment (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) (Ju : ℕ → U →L[ℝ] X)
    (Dm : ℕ → W →L[ℝ] U) (k : ℕ) : W →L[ℝ] X :=
  ∑ j : Fin k, (rolloutPropagator P Js k j.val).comp ((Ju j.val).comp (Dm j.val))

/-- Definitional unfolding of `Dynamics.statePathAdjustment` as a sum over `Fin k`. -/
theorem statePathAdjustment_def (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) (Ju : ℕ → U →L[ℝ] X)
    (Dm : ℕ → W →L[ℝ] U) (k : ℕ) :
    statePathAdjustment P Js Ju Dm k =
      ∑ j : Fin k, (rolloutPropagator P Js k j.val).comp ((Ju j.val).comp (Dm j.val)) := rfl

/-- At stage `0`, no strictly earlier stages exist, so `Dynamics.statePathAdjustment` is `0`. -/
@[simp, grind =]
lemma statePathAdjustment_zero (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) (Ju : ℕ → U →L[ℝ] X)
    (Dm : ℕ → W →L[ℝ] U) :
    statePathAdjustment P Js Ju Dm 0 = 0 := by
  simp [statePathAdjustment]

/-- **Recursive sensitivity accumulation** for `Dynamics.statePathAdjustment`: advancing from stage
`k` to `k + 1` pushes the total stage-`k` sensitivity `(Ju k) ∘L (Dm k) + statePathAdjustment ... k`
through `P` and `Js (k + 1)`. -/
theorem statePathAdjustment_succ (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) (Ju : ℕ → U →L[ℝ] X)
    (Dm : ℕ → W →L[ℝ] U) (k : ℕ) :
    statePathAdjustment P Js Ju Dm (k + 1) =
      (Js (k + 1)).comp (P.comp ((Ju k).comp (Dm k) + statePathAdjustment P Js Ju Dm k)) := by
  rw [statePathAdjustment_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hcast :
      ∑ j : Fin k, (rolloutPropagator P Js (k + 1) j.val).comp ((Ju j.val).comp (Dm j.val)) =
        (Js (k + 1)).comp (P.comp (statePathAdjustment P Js Ju Dm k)) := by
    rw [statePathAdjustment_def]
    ext w
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rolloutPropagator_succ_of_le j.isLt.le, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
  have hlast :
      (rolloutPropagator P Js (k + 1) k).comp ((Ju k).comp (Dm k)) =
        (Js (k + 1)).comp (P.comp ((Ju k).comp (Dm k))) := by
    rw [rolloutPropagator_succ_of_le le_rfl, rolloutPropagator_self]
    rfl
  rw [hcast, hlast, add_comm, ← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_add]

/-- Stage-`1` evaluation of `Dynamics.statePathAdjustment`. -/
lemma statePathAdjustment_one (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X) (Ju : ℕ → U →L[ℝ] X)
    (Dm : ℕ → W →L[ℝ] U) :
    statePathAdjustment P Js Ju Dm 1 = (Js 1).comp (P.comp ((Ju 0).comp (Dm 0))) := by
  rw [statePathAdjustment_succ, statePathAdjustment_zero, add_zero]

/-- When all positive-stage state Jacobians `Js i` (`0 < i ≤ k`) vanish, the state-path adjustment
at stage `k` vanishes identically. -/
theorem statePathAdjustment_eq_zero_of_Js_zero {P : X →L[ℝ] S} {Js : ℕ → S →L[ℝ] X}
    {Ju : ℕ → U →L[ℝ] X} {Dm : ℕ → W →L[ℝ] U} {k : ℕ}
    (hJs : ∀ i, 0 < i → i ≤ k → Js i = 0) :
    statePathAdjustment P Js Ju Dm k = 0 := by
  cases k with
  | zero => exact statePathAdjustment_zero P Js Ju Dm
  | succ k =>
    rw [statePathAdjustment_succ, hJs (k + 1) (Nat.succ_pos k) le_rfl,
      ContinuousLinearMap.zero_comp]

/-- Splitting the full unrolled propagator sum over `j : Fin (k + 1)` separates the direct current
stage term `(Ju k) ∘L (Dm k)` from `Dynamics.statePathAdjustment` over `j < k`. -/
theorem sum_rolloutPropagator_eq_direct_add_statePath (P : X →L[ℝ] S) (Js : ℕ → S →L[ℝ] X)
    (Ju : ℕ → U →L[ℝ] X) (Dm : ℕ → W →L[ℝ] U) (k : ℕ) :
    (∑ j : Fin (k + 1), (rolloutPropagator P Js k j.val).comp ((Ju j.val).comp (Dm j.val))) =
      (Ju k).comp (Dm k) + statePathAdjustment P Js Ju Dm k := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, rolloutPropagator_self, ContinuousLinearMap.id_comp]
  exact add_comm (statePathAdjustment P Js Ju Dm k) ((Ju k).comp (Dm k))

end StatePathAdjustment

/-! ### 3. Stage-0 and recursive Fréchet chain rules -/

section StageZeroState

variable {W S U X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At stage `0`, the rolled-out state `w ↦ paramStateRollout P layer s₀ m 0 w` is constant with
zero Fréchet derivative. -/
theorem hasFDerivAt_paramStateRollout_zero (P : X →L[ℝ] S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (w : W) :
    HasFDerivAt (paramStateRollout P layer s₀ m 0) (0 : W →L[ℝ] S) w :=
  hasFDerivAt_const s₀ w

/-- Differentiability of `Dynamics.paramStateRollout` at stage `0`. -/
theorem differentiableAt_paramStateRollout_zero (P : X →L[ℝ] S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (w : W) :
    DifferentiableAt ℝ (paramStateRollout P layer s₀ m 0) w :=
  (hasFDerivAt_paramStateRollout_zero P layer s₀ m w).differentiableAt

/-- At stage `0`, `fderiv ℝ (paramStateRollout P layer s₀ m 0) w = 0`. -/
@[simp] lemma fderiv_paramStateRollout_zero (P : X →L[ℝ] S) (layer : ℕ → S × U → X) (s₀ : S)
    (m : ℕ → W → U) (w : W) :
    fderiv ℝ (paramStateRollout P layer s₀ m 0) w = 0 :=
  (hasFDerivAt_paramStateRollout_zero P layer s₀ m w).fderiv

end StageZeroState

section RecursiveChainRule

variable {W S U X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma clm_prod_decomp (L : S × U →L[ℝ] X) :
    (L.comp (ContinuousLinearMap.inl ℝ S U)).comp (ContinuousLinearMap.fst ℝ S U) +
        (L.comp (ContinuousLinearMap.inr ℝ S U)).comp (ContinuousLinearMap.snd ℝ S U) = L :=
  ContinuousLinearMap.ext fun p ↦ L.comp_inl_add_comp_inr p

private lemma hasFDerivAt_layer_decomp {f : S × U → X} {z : S × U} (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt f
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ S U)).comp (ContinuousLinearMap.fst ℝ S U) +
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ S U)).comp (ContinuousLinearMap.snd ℝ S U))
      z := by
  rw [clm_prod_decomp]; exact hf.hasFDerivAt

/-- **Recursive Fréchet chain rule for stage decisions**: given the state sensitivity `Ds` of `s_k`
at `w`, the stage-input derivative `Dmk` of `m k` at `w`, and the block Fréchet derivative
`Jsk ∘L fst + Juk ∘L snd` of `layer k` at `(s_k(w), m_k(w))`, the stage-`k` decision has Fréchet
derivative `Juk ∘L Dmk + Jsk ∘L Ds` at `w`. -/
theorem hasFDerivAt_paramStageDecision_step {P : X →L[ℝ] S} {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {Ds : W →L[ℝ] S} {Dmk : W →L[ℝ] U}
    {Jsk : S →L[ℝ] X} {Juk : U →L[ℝ] X} {k : ℕ} {w : W}
    (hs : HasFDerivAt (paramStateRollout P layer s₀ m k) Ds w)
    (hm : HasFDerivAt (m k) Dmk w)
    (hlayer : HasFDerivAt (layer k)
      (Jsk.comp (ContinuousLinearMap.fst ℝ S U) + Juk.comp (ContinuousLinearMap.snd ℝ S U))
      (paramStateRollout P layer s₀ m k w, m k w)) :
    HasFDerivAt (paramStageDecision P layer s₀ m k) (Juk.comp Dmk + Jsk.comp Ds) w := by
  have hcomp := hlayer.comp w (hs.prodMk hm)
  have heq : (Jsk.comp (ContinuousLinearMap.fst ℝ S U) +
      Juk.comp (ContinuousLinearMap.snd ℝ S U)).comp (Ds.prod Dmk) =
      Juk.comp Dmk + Jsk.comp Ds := by ext v; simp [add_comm]
  exact heq ▸ hcomp

/-- **Stage-0 Fréchet chain rule**: because `s_0(w) = s₀` has zero derivative, the stage-`0`
decision sensitivity reduces purely to the direct control-channel term `Ju₀ ∘L Dm₀`. -/
theorem hasFDerivAt_paramStageDecision_zero (P : X →L[ℝ] S) {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {Dm₀ : W →L[ℝ] U} {Js₀ : S →L[ℝ] X} {Ju₀ : U →L[ℝ] X}
    {w : W} (hm₀ : HasFDerivAt (m 0) Dm₀ w)
    (hlayer₀ : HasFDerivAt (layer 0)
      (Js₀.comp (ContinuousLinearMap.fst ℝ S U) + Ju₀.comp (ContinuousLinearMap.snd ℝ S U))
      (s₀, m 0 w)) :
    HasFDerivAt (paramStageDecision P layer s₀ m 0) (Ju₀.comp Dm₀) w := by
  have hlayer₀' : HasFDerivAt (layer 0)
      (Js₀.comp (ContinuousLinearMap.fst ℝ S U) + Ju₀.comp (ContinuousLinearMap.snd ℝ S U))
      (paramStateRollout P layer s₀ m 0 w, m 0 w) := by rwa [paramStateRollout_zero]
  simpa using hasFDerivAt_paramStageDecision_step
    (hasFDerivAt_paramStateRollout_zero P layer s₀ m w) hm₀ hlayer₀'

/-- Stage-`0` `fderiv` formula in terms of the partial control derivative
`(fderiv ℝ (layer 0) (s₀, m 0 w)) ∘L inr` and `fderiv ℝ (m 0) w`. -/
theorem fderiv_paramStageDecision_zero (P : X →L[ℝ] S) {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {w : W}
    (hm₀ : DifferentiableAt ℝ (m 0) w)
    (hlayer₀ : DifferentiableAt ℝ (layer 0) (s₀, m 0 w)) :
    fderiv ℝ (paramStageDecision P layer s₀ m 0) w =
      ((fderiv ℝ (layer 0) (s₀, m 0 w)).comp (ContinuousLinearMap.inr ℝ S U)).comp
        (fderiv ℝ (m 0) w) :=
  (hasFDerivAt_paramStageDecision_zero P hm₀.hasFDerivAt
    (hasFDerivAt_layer_decomp hlayer₀)).fderiv

/-- **Recursive Fréchet chain rule for next-step state rollout**: projecting the stage-`k` decision
derivative through `P : X →L[ℝ] S` yields the Fréchet derivative of `s_{k+1}` at `w`. -/
theorem hasFDerivAt_paramStateRollout_succ {P : X →L[ℝ] S} {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {Ds : W →L[ℝ] S} {Dmk : W →L[ℝ] U}
    {Jsk : S →L[ℝ] X} {Juk : U →L[ℝ] X} {k : ℕ} {w : W}
    (hs : HasFDerivAt (paramStateRollout P layer s₀ m k) Ds w)
    (hm : HasFDerivAt (m k) Dmk w)
    (hlayer : HasFDerivAt (layer k)
      (Jsk.comp (ContinuousLinearMap.fst ℝ S U) + Juk.comp (ContinuousLinearMap.snd ℝ S U))
      (paramStateRollout P layer s₀ m k w, m k w)) :
    HasFDerivAt (paramStateRollout P layer s₀ m (k + 1))
      (P.comp (Juk.comp Dmk + Jsk.comp Ds)) w := by
  have hproj : paramStateRollout P layer s₀ m (k + 1) =
      fun w' ↦ P (paramStageDecision P layer s₀ m k w') :=
    funext fun w' ↦ paramStateRollout_succ_eq_proj P layer s₀ m k w'
  rw [hproj]
  exact P.hasFDerivAt.comp w (hasFDerivAt_paramStageDecision_step hs hm hlayer)

/-- Recursive `fderiv` decomposition of `Dynamics.paramStageDecision` at stage `k` into partial
control and state derivatives under `DifferentiableAt ℝ` hypotheses. -/
theorem fderiv_paramStageDecision_eq {P : X →L[ℝ] S} {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {k : ℕ} {w : W}
    (hs : DifferentiableAt ℝ (paramStateRollout P layer s₀ m k) w)
    (hm : DifferentiableAt ℝ (m k) w)
    (hlayer : DifferentiableAt ℝ (layer k) (paramStateRollout P layer s₀ m k w, m k w)) :
    fderiv ℝ (paramStageDecision P layer s₀ m k) w =
      ((fderiv ℝ (layer k) (paramStateRollout P layer s₀ m k w, m k w)).comp
          (ContinuousLinearMap.inr ℝ S U)).comp (fderiv ℝ (m k) w) +
        ((fderiv ℝ (layer k) (paramStateRollout P layer s₀ m k w, m k w)).comp
          (ContinuousLinearMap.inl ℝ S U)).comp
          (fderiv ℝ (paramStateRollout P layer s₀ m k) w) :=
  (hasFDerivAt_paramStageDecision_step hs.hasFDerivAt hm.hasFDerivAt
    (hasFDerivAt_layer_decomp hlayer)).fderiv

/-- Next-step `fderiv` projection identity `fderiv s_{k+1} w = P ∘L fderiv x_k w` under stage-`k`
differentiability. -/
theorem fderiv_paramStateRollout_succ {P : X →L[ℝ] S} {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {k : ℕ} {w : W}
    (hs : DifferentiableAt ℝ (paramStateRollout P layer s₀ m k) w)
    (hm : DifferentiableAt ℝ (m k) w)
    (hlayer : DifferentiableAt ℝ (layer k) (paramStateRollout P layer s₀ m k w, m k w)) :
    fderiv ℝ (paramStateRollout P layer s₀ m (k + 1)) w =
      P.comp (fderiv ℝ (paramStageDecision P layer s₀ m k) w) := by
  rw [fderiv_paramStageDecision_eq hs hm hlayer]
  exact (hasFDerivAt_paramStateRollout_succ hs.hasFDerivAt hm.hasFDerivAt
    (hasFDerivAt_layer_decomp hlayer)).fderiv

/-- Differentiability of `Dynamics.paramStateRollout` at step `k` when all strictly earlier input
maps `m i` and decision layers `layer i` (`i < k`) are differentiable along the rollout. -/
theorem differentiableAt_paramStateRollout {P : X →L[ℝ] S} {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {k : ℕ} {w : W}
    (hm : ∀ i < k, DifferentiableAt ℝ (m i) w)
    (hlayer : ∀ i < k, DifferentiableAt ℝ (layer i) (paramStateRollout P layer s₀ m i w, m i w)) :
    DifferentiableAt ℝ (paramStateRollout P layer s₀ m k) w := by
  induction k with
  | zero => exact differentiableAt_paramStateRollout_zero P layer s₀ m w
  | succ k ih =>
    have hs := ih (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hlayer i (Nat.lt_succ_of_lt hi))
    exact (hasFDerivAt_paramStateRollout_succ hs.hasFDerivAt
      (hm k (Nat.lt_succ_self k)).hasFDerivAt
      (hasFDerivAt_layer_decomp (hlayer k (Nat.lt_succ_self k)))).differentiableAt

/-- Differentiability of `Dynamics.paramStageDecision` at step `k` when all input maps `m i` and
decision layers `layer i` up to stage `k` (`i ≤ k`) are differentiable along the rollout. -/
theorem differentiableAt_paramStageDecision {P : X →L[ℝ] S} {layer : ℕ → S × U → X}
    {s₀ : S} {m : ℕ → W → U} {k : ℕ} {w : W}
    (hm : ∀ i ≤ k, DifferentiableAt ℝ (m i) w)
    (hlayer : ∀ i ≤ k, DifferentiableAt ℝ (layer i) (paramStateRollout P layer s₀ m i w, m i w)) :
    DifferentiableAt ℝ (paramStageDecision P layer s₀ m k) w := by
  have hs := differentiableAt_paramStateRollout (fun i hi ↦ hm i hi.le)
    (fun i hi ↦ hlayer i hi.le)
  exact (hasFDerivAt_paramStageDecision_step hs.hasFDerivAt (hm k le_rfl).hasFDerivAt
    (hasFDerivAt_layer_decomp (hlayer k le_rfl))).differentiableAt

end RecursiveChainRule

end Dynamics
