/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.SteadyStateMPC.Defs
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Convex.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Terminal Constraint Sets and Gilbert–Tan Finite Determination

Structural, topological, positive-invariance, and finite-determination properties of the
finite-horizon admissible terminal constraint set $\Omega_{\omega^\star}$ for discrete-time
steady-state-aware Model Predictive Control (`SteadyStateMPC.terminalSet`). All results in this
module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SteadyStateMPC.terminalRolloutLinear`: closed-loop terminal rollout at horizon step `ω` as an
  `ℝ`-linear map in `(x, θ)`.
* `SteadyStateMPC.terminalPredControlLinear`: predicted terminal control input at horizon step
  `ω` as an `ℝ`-linear map in `(x, θ)`.
* `SteadyStateMPC.observableExamplePlant`: concrete two-state, single-input observable tracking
  plant witnessing finite determination.

## Main results

* `SteadyStateMPC.continuous_terminalPredControl`, `SteadyStateMPC.terminalSet_eq_biInter`,
  `SteadyStateMPC.convex_terminalSet`, `SteadyStateMPC.isClosed_terminalSet`: joint continuity,
  finite-intersection representation, convexity, and closedness of `SteadyStateMPC.terminalSet`.
* `SteadyStateMPC.terminalControl_mem_of_mem_terminalSet`,
  `SteadyStateMPC.terminalRollout_terminalStep`, `SteadyStateMPC.terminalPredControl_terminalStep`,
  `SteadyStateMPC.mem_terminalSet_terminalStep_iff`: step-`0` admissibility and one-step time-shift
  identities under `SteadyStateMPC.terminalStep`.
* `SteadyStateMPC.isPositiveInvariantSet_terminalSet_iff`,
  `SteadyStateMPC.isPositiveInvariantSet_terminalSet_of_succ_eq`,
  `SteadyStateMPC.steady_state_mem_interior_terminalSet`: Gilbert–Tan positive invariance
  criterion and interior steady-state membership.
* `SteadyStateMPC.terminalPredControl_eq_mulVec_sub_of_W_eq_zero`,
  `SteadyStateMPC.exists_pos_terminalSet_succ_eq`: constructive Gilbert–Tan finite determination
  from Schur stability, Kalman observability, input boundedness, and interior origin membership.
* `SteadyStateMPC.convex_exampleTrackingPlant_terminalSet`,
  `SteadyStateMPC.isPositiveInvariantSet_exampleTrackingPlant_terminalSet`,
  `SteadyStateMPC.exists_pos_terminalSet_succ_eq_observable_witness`: benchmark witnesses on
  `SteadyStateMPC.exampleTrackingPlant` and `SteadyStateMPC.observableExamplePlant`.

## References

* E. G. Gilbert and K. T. Tan, "Linear systems with state and control constraints: The theory and
  application of maximal output admissible sets," *IEEE Transactions on Automatic Control*,
  36(9):1008–1020, 1991, `doi:10.1109/9.83532`.
* D. Chmielewski and V. Manousiouthakis, "On constrained infinite-time linear quadratic optimal
  control," *Systems & Control Letters*, 29(3):121–129, 1996,
  `doi:10.1016/s0167-6911(96)00057-6`.
* D. Q. Mayne, J. B. Rawlings, C. V. Rao, and P. O. M. Scokaert, "Constrained model predictive
  control: Stability and optimality," *Automatica*, 36(6):789–814, 2000,
  `doi:10.1016/s0005-1098(99)00214-9`.
* A. Bemporad, M. Morari, V. Dua, and E. N. Pistikopoulos, "The explicit linear quadratic
  regulator for constrained systems," *Automatica*, 38(1):3–20, 2002,
  `doi:10.1016/s0005-1098(01)00174-1`.
* Mohsen Amiri, Mehdi Hosseinzadeh, *Closed-Loop Model Identification and MPC-based Navigation
  of Quadcopters: A Case Study of Parrot Bebop 2*, arXiv:2404.07267 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix

namespace SteadyStateMPC

/-! ### 1. Linearity, continuity, convexity, and closedness of `terminalSet` -/

section LinearityAndTopology

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

/-- Joint additivity of `SteadyStateMPC.terminalControl` in `(x, θ)`. -/
theorem terminalControl_add [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x₁ x₂ : n_x → ℝ) (θ₁ θ₂ : n_θ → ℝ) :
    terminalControl sys (x₁ + x₂) (θ₁ + θ₂) =
      terminalControl sys x₁ θ₁ + terminalControl sys x₂ θ₂ := by
  simp only [terminalControl_apply, Matrix.mulVec_add, add_sub_add_comm]
  abel

/-- Joint scalar homogeneity of `SteadyStateMPC.terminalControl` in `(x, θ)`. -/
theorem terminalControl_smul [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (c : ℝ) (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalControl sys (c • x) (c • θ) = c • terminalControl sys x θ := by
  simp only [terminalControl_apply, Matrix.mulVec_smul, ← smul_sub, smul_add]

/-- Joint additivity of `SteadyStateMPC.terminalRollout` in `(x, θ)`. -/
theorem terminalRollout_add [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x₁ x₂ : n_x → ℝ) (θ₁ θ₂ : n_θ → ℝ) (ω : ℕ) :
    terminalRollout sys (x₁ + x₂) (θ₁ + θ₂) ω =
      terminalRollout sys x₁ θ₁ ω + terminalRollout sys x₂ θ₂ ω := by
  induction ω with
  | zero => simp
  | succ ω ih =>
    simp only [terminalRollout_succ, ih, terminalControl_add, Matrix.mulVec_add]
    abel

/-- Joint scalar homogeneity of `SteadyStateMPC.terminalRollout` in `(x, θ)`. -/
theorem terminalRollout_smul [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (c : ℝ) (x : n_x → ℝ) (θ : n_θ → ℝ) (ω : ℕ) :
    terminalRollout sys (c • x) (c • θ) ω = c • terminalRollout sys x θ ω := by
  induction ω with
  | zero => simp
  | succ ω ih =>
    simp only [terminalRollout_succ, ih, terminalControl_smul, Matrix.mulVec_smul, smul_add]

/-- Closed-loop terminal rollout at horizon step `ω` as an `ℝ`-linear map in `(x, θ)`. -/
@[expose] noncomputable def terminalRolloutLinear [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) :
    ((n_x → ℝ) × (n_θ → ℝ)) →ₗ[ℝ] (n_x → ℝ) where
  toFun p := terminalRollout sys p.1 p.2 ω
  map_add' p q := terminalRollout_add sys p.1 q.1 p.2 q.2 ω
  map_smul' c p := terminalRollout_smul sys c p.1 p.2 ω

/-- Underlying function characterization of `SteadyStateMPC.terminalRolloutLinear`. -/
theorem terminalRolloutLinear_def [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) :
    (terminalRolloutLinear sys ω : ((n_x → ℝ) × (n_θ → ℝ)) → (n_x → ℝ)) =
      fun p ↦ terminalRollout sys p.1 p.2 ω := rfl

/-- Pointwise evaluation of `SteadyStateMPC.terminalRolloutLinear`. -/
@[simp, grind =]
lemma terminalRolloutLinear_apply [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) (p : (n_x → ℝ) × (n_θ → ℝ)) :
    terminalRolloutLinear sys ω p = terminalRollout sys p.1 p.2 ω := rfl

/-- Predicted terminal control input at horizon step `ω` as an `ℝ`-linear map in `(x, θ)`. -/
@[expose] noncomputable def terminalPredControlLinear [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) :
    ((n_x → ℝ) × (n_θ → ℝ)) →ₗ[ℝ] (n_u → ℝ) where
  toFun p := terminalPredControl sys ω p.1 p.2
  map_add' p q := by
    change terminalPredControl sys ω (p.1 + q.1) (p.2 + q.2) =
      terminalPredControl sys ω p.1 p.2 + terminalPredControl sys ω q.1 q.2
    rw [terminalPredControl_apply, terminalRollout_add, terminalControl_add,
      ← terminalPredControl_apply, ← terminalPredControl_apply]
  map_smul' c p := by
    change terminalPredControl sys ω (c • p.1) (c • p.2) =
      c • terminalPredControl sys ω p.1 p.2
    rw [terminalPredControl_apply, terminalRollout_smul, terminalControl_smul,
      ← terminalPredControl_apply]

/-- Underlying function characterization of `SteadyStateMPC.terminalPredControlLinear`. -/
theorem terminalPredControlLinear_def [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) :
    (terminalPredControlLinear sys ω : ((n_x → ℝ) × (n_θ → ℝ)) → (n_u → ℝ)) =
      fun p ↦ terminalPredControl sys ω p.1 p.2 := rfl

/-- Pointwise evaluation of `SteadyStateMPC.terminalPredControlLinear`. -/
@[simp, grind =]
lemma terminalPredControlLinear_apply [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) (p : (n_x → ℝ) × (n_θ → ℝ)) :
    terminalPredControlLinear sys ω p = terminalPredControl sys ω p.1 p.2 := rfl

/-- Continuity of the predicted terminal control map `(x, θ) ↦ terminalPredControl sys ω x θ`. -/
theorem continuous_terminalPredControl [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) :
    Continuous (fun p : (n_x → ℝ) × (n_θ → ℝ) ↦ terminalPredControl sys ω p.1 p.2) :=
  LinearMap.continuous_of_finiteDimensional (terminalPredControlLinear sys ω)

/-- Finite-intersection representation of `SteadyStateMPC.terminalSet`:
$\Omega_{\omega^\star} = \bigcap_{\omega \in \{0, \dots, \omega^\star\}}
\hat{u}(\omega \mid \cdot)^{-1}(\mathcal{U})$. -/
theorem terminalSet_eq_biInter [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (ω_star : ℕ) :
    terminalSet sys ω_star =
      ⋂ ω ∈ Finset.range (ω_star + 1),
        (fun p : (n_x → ℝ) × (n_θ → ℝ) ↦ terminalPredControl sys ω p.1 p.2) ⁻¹' sys.U := by
  ext p
  simp [mem_terminalSet_iff]

private lemma terminalSet_eq_biInter_linear [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω_star : ℕ) :
    terminalSet sys ω_star =
      ⋂ ω ∈ Finset.range (ω_star + 1), (terminalPredControlLinear sys ω) ⁻¹' sys.U := by
  ext p
  simp [mem_terminalSet_iff]

/-- Convexity of `SteadyStateMPC.terminalSet sys ω_star` whenever `sys.U` is convex. -/
theorem convex_terminalSet [DecidableEq n_u] {sys : TrackingPlant n_x n_u n_y n_θ}
    (hU : Convex ℝ sys.U) (ω_star : ℕ) :
    Convex ℝ (terminalSet sys ω_star) := by
  rw [terminalSet_eq_biInter_linear]
  exact convex_iInter fun ω ↦ convex_iInter fun _ ↦
    hU.linear_preimage (terminalPredControlLinear sys ω)

/-- Closedness of `SteadyStateMPC.terminalSet sys ω_star` whenever `sys.U` is closed. -/
theorem isClosed_terminalSet [DecidableEq n_u] {sys : TrackingPlant n_x n_u n_y n_θ}
    (hU : IsClosed sys.U) (ω_star : ℕ) :
    IsClosed (terminalSet sys ω_star) := by
  rw [terminalSet_eq_biInter]
  exact isClosed_biInter fun ω _ ↦ hU.preimage (continuous_terminalPredControl sys ω)

end LinearityAndTopology

/-! ### 2. First-step control membership, positive invariance, and interior steady states -/

section InvarianceAndInterior

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

/-- Every member `(x, θ) ∈ terminalSet sys ω_star` satisfies the step-`0` input constraint
`terminalControl sys x θ ∈ sys.U`. -/
theorem terminalControl_mem_of_mem_terminalSet [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} {ω_star : ℕ} {p : (n_x → ℝ) × (n_θ → ℝ)}
    (hp : p ∈ terminalSet sys ω_star) :
    terminalControl sys p.1 p.2 ∈ sys.U := by
  have h0 := mem_terminalSet_iff.mp hp 0 (Nat.zero_le ω_star)
  rwa [terminalPredControl_apply, terminalRollout_zero] at h0

/-- One-step time-shift identity for `SteadyStateMPC.terminalRollout` under `terminalStep`. -/
theorem terminalRollout_terminalStep [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (p : (n_x → ℝ) × (n_θ → ℝ)) (ω : ℕ) :
    terminalRollout sys (terminalStep sys p).1 (terminalStep sys p).2 ω =
      terminalRollout sys p.1 p.2 (ω + 1) := by
  induction ω with
  | zero =>
    rw [terminalRollout_zero, terminalStep_apply, terminalRollout_succ, terminalRollout_zero]
  | succ ω ih =>
    rw [terminalRollout_succ, ih, terminalStep_apply]
    rfl

/-- One-step time-shift identity for `SteadyStateMPC.terminalPredControl` under `terminalStep`. -/
theorem terminalPredControl_terminalStep [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω : ℕ) (p : (n_x → ℝ) × (n_θ → ℝ)) :
    terminalPredControl sys ω (terminalStep sys p).1 (terminalStep sys p).2 =
      terminalPredControl sys (ω + 1) p.1 p.2 := by
  rw [terminalPredControl_apply, terminalRollout_terminalStep, terminalStep_apply,
    terminalPredControl_apply]

/-- Membership characterization for `terminalStep sys p ∈ terminalSet sys ω_star`. -/
theorem mem_terminalSet_terminalStep_iff [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω_star : ℕ) (p : (n_x → ℝ) × (n_θ → ℝ)) :
    terminalStep sys p ∈ terminalSet sys ω_star ↔
      ∀ ω ≤ ω_star, terminalPredControl sys (ω + 1) p.1 p.2 ∈ sys.U := by
  simp only [mem_terminalSet_iff, terminalPredControl_terminalStep]

/-- **Gilbert–Tan positive invariance criterion**: `terminalSet sys ω_star` is positively
invariant under `terminalStep sys` if and only if `terminalSet sys (ω_star + 1) =
terminalSet sys ω_star`. -/
theorem isPositiveInvariantSet_terminalSet_iff [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) (ω_star : ℕ) :
    Dynamics.IsPositiveInvariantSet (terminalStep sys) Set.univ (terminalSet sys ω_star) ↔
      terminalSet sys (ω_star + 1) = terminalSet sys ω_star := by
  rw [Dynamics.isPositiveInvariantSet_iff, and_iff_right (Set.subset_univ _)]
  refine ⟨fun hinv ↦ Set.Subset.antisymm (terminalSet_antitone sys (Nat.le_succ ω_star))
    fun p hp k hk ↦ ?_, fun heq p hp ↦ ?_⟩
  · cases k with
    | zero => exact mem_terminalSet_iff.mp hp 0 (Nat.zero_le ω_star)
    | succ ω =>
      exact (mem_terminalSet_terminalStep_iff sys ω_star p).mp (hinv p hp) ω
        (Nat.succ_le_succ_iff.mp hk)
  · rw [mem_terminalSet_terminalStep_iff]
    intro ω hω
    exact mem_terminalSet_iff.mp (heq.symm ▸ hp) (ω + 1) (Nat.succ_le_succ hω)

/-- Sufficient condition for positive invariance of `terminalSet sys ω_star`: equality of
consecutive terminal sets `terminalSet sys (ω_star + 1) = terminalSet sys ω_star`. -/
theorem isPositiveInvariantSet_terminalSet_of_succ_eq [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} {ω_star : ℕ}
    (h : terminalSet sys (ω_star + 1) = terminalSet sys ω_star) :
    Dynamics.IsPositiveInvariantSet (terminalStep sys) Set.univ (terminalSet sys ω_star) :=
  (isPositiveInvariantSet_terminalSet_iff sys ω_star).mpr h

private lemma terminalPredControl_steady_state [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hss : sys.A * sys.M + sys.B * sys.W = sys.M)
    (ω : ℕ) (θ : n_θ → ℝ) :
    terminalPredControl sys ω (sys.M *ᵥ θ) θ = sys.W *ᵥ θ := by
  have hroll : ∀ k : ℕ, terminalRollout sys (sys.M *ᵥ θ) θ k = sys.M *ᵥ θ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [terminalRollout_succ, ih, terminalControl_steady_state, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hss]
  rw [terminalPredControl_apply, hroll ω, terminalControl_steady_state]

/-- When `sys.W = 0`, `sys.A * sys.M = sys.M`, and `0 ∈ interior sys.U`, every steady-state pair
`(sys.M *ᵥ θ, θ)` lies in the topological interior of `terminalSet sys ω_star` for all
`ω_star : ℕ`. -/
theorem steady_state_mem_interior_terminalSet [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hW : sys.W = 0) (hss : sys.A * sys.M = sys.M)
    (hU : (0 : n_u → ℝ) ∈ interior sys.U)
    (θ : n_θ → ℝ) (ω_star : ℕ) :
    (sys.M *ᵥ θ, θ) ∈ interior (terminalSet sys ω_star) := by
  have hsteady : sys.A * sys.M + sys.B * sys.W = sys.M := by simp [hW, hss]
  have hset : terminalSet sys ω_star =
      ⋂ ω ∈ (Finset.range (ω_star + 1) : Set ℕ),
        (fun p : (n_x → ℝ) × (n_θ → ℝ) ↦ terminalPredControl sys ω p.1 p.2) ⁻¹' sys.U := by
    simpa [Finset.mem_coe] using terminalSet_eq_biInter sys ω_star
  rw [hset, (Finset.finite_toSet (Finset.range (ω_star + 1))).interior_biInter]
  simp only [Set.mem_iInter, Finset.mem_coe, Finset.mem_range]
  intro ω _
  refine preimage_interior_subset_interior_preimage (continuous_terminalPredControl sys ω) ?_
  rw [Set.mem_preimage, terminalPredControl_steady_state hsteady ω θ, hW, Matrix.zero_mulVec]
  exact hU

end InvarianceAndInterior

/-! ### 3. Gilbert–Tan finite determination and concrete benchmark witnesses -/

section FiniteDetermination

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

/-- Under `sys.W = 0` and `sys.A * sys.M = sys.M`, `terminalPredControl sys ω x θ` acts linearly
on `x - sys.M *ᵥ θ` via `terminalGain sys * terminalClosedLoopMat sys ^ ω`. -/
theorem terminalPredControl_eq_mulVec_sub_of_W_eq_zero [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hW : sys.W = 0) (hAM : sys.A * sys.M = sys.M)
    (ω : ℕ) (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalPredControl sys ω x θ =
      (terminalGain sys * terminalClosedLoopMat sys ^ ω) *ᵥ (x - sys.M *ᵥ θ) := by
  have hss : sys.A * sys.M + sys.B * sys.W = sys.M := by simp [hW, hAM]
  rw [terminalPredControl_eq hss, hW, Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec]

private lemma exists_nonneg_dotProduct_le_of_isBounded {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hS : Bornology.IsBounded S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ S, u ⬝ᵥ u ≤ B := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  let R₀ : ℝ := max R 0
  refine ⟨(Fintype.card n : ℝ) * R₀ ^ 2, by positivity, fun u hu ↦ ?_⟩
  have hu_le : ‖u‖ ≤ R₀ := (hR u hu).trans (le_max_left R 0)
  calc u ⬝ᵥ u
      = ∑ i : n, u i * u i := rfl
    _ ≤ ∑ _i : n, R₀ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |u i| ≤ R₀ := (norm_le_pi_norm u i).trans hu_le
        rw [← sq, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (u i)]) hi
    _ = (Fintype.card n : ℝ) * R₀ ^ 2 := by simp

private lemma abs_mulVec_apply_le_sum_abs_mul_sqrt {n m : Type*} [Fintype n] [Fintype m]
    (K : Matrix m n ℝ) (y : n → ℝ) (i : m) :
    |(K *ᵥ y) i| ≤ (∑ a : m, ∑ j : n, |K a j|) * √(y ⬝ᵥ y) := by
  have hy_le : ∀ j : n, |y j| ≤ √(y ⬝ᵥ y) := fun j ↦ by
    have hsq : y j * y j ≤ y ⬝ᵥ y :=
      Finset.single_le_sum (fun a _ ↦ mul_self_nonneg (y a)) (Finset.mem_univ j)
    rw [← Real.sqrt_mul_self_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  calc |(K *ᵥ y) i|
      = |∑ j : n, K i j * y j| := rfl
    _ ≤ ∑ j : n, |K i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |K i j| * |y j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : n, |K i j| * √(y ⬝ᵥ y) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_le j) (abs_nonneg _)
    _ = (∑ j : n, |K i j|) * √(y ⬝ᵥ y) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ a : m, ∑ j : n, |K a j|) * √(y ⬝ᵥ y) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (K a j)) (Finset.mem_univ i)

private lemma sqrt_dotProduct_sub_steady_le_of_mem_terminalSet [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hW : sys.W = 0) (hAM : sys.A * sys.M = sys.M)
    {B_U μ : ℝ} (hμ_pos : 0 < μ)
    (hBU : ∀ u ∈ sys.U, u ⬝ᵥ u ≤ B_U)
    (hμ_le : ∀ v : n_x → ℝ, μ * (v ⬝ᵥ v) ≤
      quadForm (Matrix.observabilityGramian (terminalClosedLoopMat sys) (terminalGain sys)
        (Fintype.card n_x)) v)
    {ω_star : ℕ} (hd : Fintype.card n_x ≤ ω_star) {p : (n_x → ℝ) × (n_θ → ℝ)}
    (hp : p ∈ terminalSet sys ω_star) :
    √((p.1 - sys.M *ᵥ p.2) ⬝ᵥ (p.1 - sys.M *ᵥ p.2)) ≤
      √((Fintype.card n_x : ℝ) * B_U / μ) := by
  let Acl : Matrix n_x n_x ℝ := terminalClosedLoopMat sys
  let K : Matrix n_u n_x ℝ := terminalGain sys
  let d : ℕ := Fintype.card n_x
  let e : n_x → ℝ := p.1 - sys.M *ᵥ p.2
  have h1 : μ * (e ⬝ᵥ e) ≤
      ∑ k ∈ Finset.range d, ((K * Acl ^ k) *ᵥ e) ⬝ᵥ ((K * Acl ^ k) *ᵥ e) := by
    have hq := hμ_le e
    rwa [quadForm_apply, Matrix.dotProduct_observabilityGramian_mulVec] at hq
  have h2 : (∑ k ∈ Finset.range d, ((K * Acl ^ k) *ᵥ e) ⬝ᵥ ((K * Acl ^ k) *ᵥ e)) ≤
      (d : ℝ) * B_U := by
    calc (∑ k ∈ Finset.range d, ((K * Acl ^ k) *ᵥ e) ⬝ᵥ ((K * Acl ^ k) *ᵥ e))
        ≤ ∑ _k ∈ Finset.range d, B_U := by
          refine Finset.sum_le_sum fun k hk ↦ hBU _ ?_
          have hk_le : k ≤ ω_star := (Finset.mem_range.mp hk).le.trans hd
          have hmem := mem_terminalSet_iff.mp hp k hk_le
          rwa [terminalPredControl_eq_mulVec_sub_of_W_eq_zero hW hAM] at hmem
      _ = (d : ℝ) * B_U := by simp
  exact Real.sqrt_le_sqrt ((le_div_iff₀' hμ_pos).mpr (h1.trans h2))

/-- **Gilbert–Tan Finite-Determination Theorem**: if `sys.W = 0`, `sys.A * sys.M = sys.M`,
`terminalClosedLoopMat sys` is Schur stable, `(terminalClosedLoopMat sys, terminalGain sys)` is
observable, `sys.U` is bounded, and `0 ∈ interior sys.U`, then there exists a positive finite
horizon `ω_star > 0` such that `terminalSet sys (ω_star + 1) = terminalSet sys ω_star` (and
hence `terminalSet sys ω_star` is positively invariant under `terminalStep sys`). -/
theorem exists_pos_terminalSet_succ_eq [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hW : sys.W = 0) (hAM : sys.A * sys.M = sys.M)
    (hstab : (terminalClosedLoopMat sys).IsSchurStable)
    (hobs : Matrix.IsObservable (terminalClosedLoopMat sys) (terminalGain sys))
    (hU_bdd : Bornology.IsBounded sys.U)
    (hU_int : (0 : n_u → ℝ) ∈ interior sys.U) :
    ∃ ω_star : ℕ, 0 < ω_star ∧ terminalSet sys (ω_star + 1) = terminalSet sys ω_star := by
  let Acl : Matrix n_x n_x ℝ := terminalClosedLoopMat sys
  let K : Matrix n_u n_x ℝ := terminalGain sys
  let d : ℕ := Fintype.card n_x
  -- Step 1: Bound `‖x - M θ‖₂` on `terminalSet sys ω_star` (`ω_star ≥ d`) via observability.
  obtain ⟨B_U, _, hBU⟩ := exists_nonneg_dotProduct_le_of_isBounded hU_bdd
  have hWo : (Matrix.observabilityGramian Acl K d).PosDef :=
    Matrix.isObservable_iff_posDef_observabilityGramian_card.mp hobs
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_quadForm hWo
  let M_e : ℝ := √((d : ℝ) * B_U / μ)
  -- Step 2: Obtain exponential decay of `Acl ^ k` from Schur stability and choose `ω_star`.
  obtain ⟨M_s, hMs_pos, γ, hγ_mem, hpow_bound⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_sqrt_bound.mp hstab
  let C_K : ℝ := ∑ a : n_u, ∑ j : n_x, |K a j|
  have hCK_nonneg : 0 ≤ C_K :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hU_int
  have htend : Tendsto (fun k : ℕ ↦ (C_K * M_s * M_e) * γ ^ (k + 1)) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun k : ℕ ↦ γ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2).comp (tendsto_add_atTop_nat 1)
    simpa using hpow_lim.const_mul (C_K * M_s * M_e)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε_pos))
  let ω_star : ℕ := max (max d 1) k₀
  have hω_pos : 0 < ω_star := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right d 1).trans (le_max_left (max d 1) k₀))
  have hd_le : d ≤ ω_star := (le_max_left d 1).trans (le_max_left (max d 1) k₀)
  have hk₀_le : k₀ ≤ ω_star := le_max_right (max d 1) k₀
  -- Step 3: Show `terminalSet sys (ω_star + 1) = terminalSet sys ω_star`.
  refine ⟨ω_star, hω_pos, Set.Subset.antisymm (terminalSet_antitone sys (Nat.le_succ ω_star))
    fun p hp k hk ↦ ?_⟩
  rcases Nat.le_succ_iff.mp hk with hk_le | rfl
  · exact mem_terminalSet_iff.mp hp k hk_le
  · -- Step 4: Verify `terminalPredControl sys (ω_star + 1) p.1 p.2 ∈ ball 0 ε ⊆ sys.U`.
    refine interior_subset (hball ?_)
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε_pos]
    intro i
    let e : n_x → ℝ := p.1 - sys.M *ᵥ p.2
    rw [terminalPredControl_eq_mulVec_sub_of_W_eq_zero hW hAM, ← Matrix.mulVec_mulVec,
      Real.norm_eq_abs]
    have h1 : |(K *ᵥ ((Acl ^ (ω_star + 1)) *ᵥ e)) i| ≤
        C_K * √(((Acl ^ (ω_star + 1)) *ᵥ e) ⬝ᵥ ((Acl ^ (ω_star + 1)) *ᵥ e)) :=
      abs_mulVec_apply_le_sum_abs_mul_sqrt K ((Acl ^ (ω_star + 1)) *ᵥ e) i
    have h2 : √(((Acl ^ (ω_star + 1)) *ᵥ e) ⬝ᵥ ((Acl ^ (ω_star + 1)) *ᵥ e)) ≤
        M_s * γ ^ (ω_star + 1) * √(e ⬝ᵥ e) :=
      hpow_bound (ω_star + 1) e
    have h3 : √(e ⬝ᵥ e) ≤ M_e :=
      sqrt_dotProduct_sub_steady_le_of_mem_terminalSet hW hAM hμ_pos hBU hμ_le hd_le hp
    have h4 : C_K * √(((Acl ^ (ω_star + 1)) *ᵥ e) ⬝ᵥ ((Acl ^ (ω_star + 1)) *ᵥ e)) ≤
        (C_K * M_s * M_e) * γ ^ (ω_star + 1) := by
      calc C_K * √(((Acl ^ (ω_star + 1)) *ᵥ e) ⬝ᵥ ((Acl ^ (ω_star + 1)) *ᵥ e))
          ≤ C_K * (M_s * γ ^ (ω_star + 1) * √(e ⬝ᵥ e)) :=
              mul_le_mul_of_nonneg_left h2 hCK_nonneg
        _ ≤ C_K * (M_s * γ ^ (ω_star + 1) * M_e) := by
              have hγ0 : 0 ≤ γ ^ (ω_star + 1) := pow_nonneg hγ_mem.1.le (ω_star + 1)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h3 (mul_nonneg hMs_pos.le hγ0)) hCK_nonneg
        _ = (C_K * M_s * M_e) * γ ^ (ω_star + 1) := by ring
    exact (h1.trans h4).trans_lt (hk₀ ω_star hk₀_le)

end FiniteDetermination

/-! ### 4. Concrete benchmark witnesses -/

section BenchmarkWitnesses

private lemma exampleTrackingPlant_A :
    exampleTrackingPlant.A = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := rfl

private lemma exampleTrackingPlant_B :
    exampleTrackingPlant.B = Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := rfl

private lemma exampleTrackingPlant_M :
    exampleTrackingPlant.M = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := rfl

private lemma exampleTrackingPlant_W :
    exampleTrackingPlant.W = (0 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

private lemma exampleTrackingPlant_Qu :
    exampleTrackingPlant.Qu = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

private lemma exampleTrackingPlant_QN :
    exampleTrackingPlant.QN = Matrix.of fun i j ↦ if i = j then (3 : ℝ) else 2 := rfl

private lemma exampleTrackingPlant_U :
    exampleTrackingPlant.U = {u : Fin 1 → ℝ | |u 0| ≤ 1} := rfl

private lemma convex_unitBox_finOne :
    Convex ℝ ({u : Fin 1 → ℝ | |u 0| ≤ 1}) := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
  calc |a * u 0 + b * v 0|
      ≤ |a * u 0| + |b * v 0| := abs_add_le _ _
    _ = a * |u 0| + b * |v 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

/-- Benchmark witness on `SteadyStateMPC.exampleTrackingPlant`: `terminalSet exampleTrackingPlant 1`
is convex. -/
theorem convex_exampleTrackingPlant_terminalSet :
    Convex ℝ (terminalSet exampleTrackingPlant 1) :=
  convex_terminalSet (exampleTrackingPlant_U ▸ convex_unitBox_finOne) 1

/-- Benchmark witness on `SteadyStateMPC.exampleTrackingPlant`: `terminalSet exampleTrackingPlant 1`
is positively invariant under `terminalStep exampleTrackingPlant`. -/
theorem isPositiveInvariantSet_exampleTrackingPlant_terminalSet :
    Dynamics.IsPositiveInvariantSet (terminalStep exampleTrackingPlant) Set.univ
      (terminalSet exampleTrackingPlant 1) := by
  let K_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (-1 / 2 : ℝ)
  let Acl_ex : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1 / 2
  have hK_ex : terminalGain exampleTrackingPlant = K_ex := by
    rw [terminalGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
    ext i j
    fin_cases i
    fin_cases j <;>
      simp [exampleTrackingPlant_A, exampleTrackingPlant_B, exampleTrackingPlant_Qu,
        exampleTrackingPlant_QN, K_ex, Matrix.mul_apply] <;>
      norm_num
  have hAcl_ex : terminalClosedLoopMat exampleTrackingPlant = Acl_ex := by
    rw [terminalClosedLoopMat_def, hK_ex]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleTrackingPlant_A, exampleTrackingPlant_B, K_ex, Acl_ex, Matrix.mul_apply]
  have hKAcl_one : K_ex * Acl_ex = (1 / 2 : ℝ) • K_ex := by
    ext i j
    fin_cases i
    fin_cases j <;>
      simp [K_ex, Acl_ex, Matrix.mul_apply] <;>
      norm_num
  have hKAcl_pow : ∀ ω : ℕ, K_ex * Acl_ex ^ ω = (1 / 2 : ℝ) ^ ω • K_ex := by
    intro ω
    induction ω with
    | zero => simp
    | succ ω ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, hKAcl_one, smul_smul, ← pow_succ]
  have hAM : exampleTrackingPlant.A * exampleTrackingPlant.M = exampleTrackingPlant.M := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [exampleTrackingPlant_A, exampleTrackingPlant_M, Matrix.mul_apply]
    · simp [exampleTrackingPlant_A, exampleTrackingPlant_M, Matrix.mul_apply]
  have heq : terminalSet exampleTrackingPlant (1 + 1) = terminalSet exampleTrackingPlant 1 := by
    refine Set.Subset.antisymm (terminalSet_antitone exampleTrackingPlant (Nat.le_succ 1))
      fun p hp k hk ↦ ?_
    rcases Nat.le_succ_iff.mp hk with hk_le | rfl
    · exact mem_terminalSet_iff.mp hp k hk_le
    · have hp1 := mem_terminalSet_iff.mp hp 1 le_rfl
      have hpred2 :
          terminalPredControl exampleTrackingPlant 2 p.1 p.2 =
            (1 / 2 : ℝ) • terminalPredControl exampleTrackingPlant 1 p.1 p.2 := by
        rw [terminalPredControl_eq_mulVec_sub_of_W_eq_zero exampleTrackingPlant_W hAM 2,
          terminalPredControl_eq_mulVec_sub_of_W_eq_zero exampleTrackingPlant_W hAM 1,
          hK_ex, hAcl_ex, hKAcl_pow 2, hKAcl_pow 1, Matrix.smul_mulVec, Matrix.smul_mulVec,
          smul_smul]
        norm_num
      rw [exampleTrackingPlant_U, Set.mem_ofPred_eq] at hp1 ⊢
      rw [hpred2, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num)]
      linarith
  exact isPositiveInvariantSet_terminalSet_of_succ_eq heq

/-- Two-state, single-input observable tracking plant with
$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$,
$M = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $W = 0$, $Q_u = 1$, and
$Q_N = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, yielding Schur-stable and observable
closed-loop pair $(A_{\mathrm{cl}}, K)$. -/
@[expose] def observableExamplePlant : TrackingPlant (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  A := Matrix.of fun i j ↦ if i ≤ j then (1 : ℝ) else 0
  B := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
  C := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  M := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  L := 1
  W := 0
  N := 1
  Qx := 1
  Qu := 1
  QN := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  Qr := 1
  Qfx := 1
  Qfu := 1
  U := {u : Fin 1 → ℝ | |u 0| ≤ 1}
  Omega := {p : (Fin 2 → ℝ) × (Fin 1 → ℝ) | |p.2 0| ≤ 1}

private lemma observableExamplePlant_A :
    observableExamplePlant.A = Matrix.of fun i j ↦ if i ≤ j then (1 : ℝ) else 0 := rfl

private lemma observableExamplePlant_B :
    observableExamplePlant.B = Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := rfl

private lemma observableExamplePlant_M :
    observableExamplePlant.M = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := rfl

private lemma observableExamplePlant_W :
    observableExamplePlant.W = (0 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

private lemma observableExamplePlant_Qu :
    observableExamplePlant.Qu = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

private lemma observableExamplePlant_QN :
    observableExamplePlant.QN = Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1 := rfl

private lemma observableExamplePlant_U :
    observableExamplePlant.U = {u : Fin 1 → ℝ | |u 0| ≤ 1} := rfl

private noncomputable def observableExampleGain : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (-1 / 3 : ℝ) else -1

private noncomputable def observableExampleAcl : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (1 : ℝ) else if j = 0 then -1 / 3 else 0

private lemma observableExamplePlant_gain_eq :
    terminalGain observableExamplePlant = observableExampleGain := by
  rw [terminalGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [observableExamplePlant_A, observableExamplePlant_B, observableExamplePlant_Qu,
      observableExamplePlant_QN, observableExampleGain, Matrix.mul_apply, Function.swap] <;>
    norm_num

private lemma observableExamplePlant_closedLoopMat_eq :
    terminalClosedLoopMat observableExamplePlant = observableExampleAcl := by
  rw [terminalClosedLoopMat_def, observableExamplePlant_gain_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [observableExamplePlant_A, observableExamplePlant_B, observableExampleGain,
      observableExampleAcl, Matrix.mul_apply]

private lemma isSchurStable_observableExamplePlant :
    (terminalClosedLoopMat observableExamplePlant).IsSchurStable := by
  have hAcl_six : observableExampleAcl ^ 6 = (-1 / 27 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [observableExampleAcl, pow_succ, Matrix.mul_apply] <;>
      norm_num
  rw [observableExamplePlant_closedLoopMat_eq, Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hpow_eq : ∀ k : ℕ,
      observableExampleAcl ^ k = (-1 / 27 : ℝ) ^ (k / 6) • observableExampleAcl ^ (k % 6) :=
    fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k 6]
      rw [pow_add, pow_mul, hAcl_six, smul_pow, Algebra.smul_mul_assoc, one_pow, Matrix.one_mul]
  have hbound : ∀ k : ℕ,
      ‖(observableExampleAcl ^ k) i j‖ ≤ (1 : ℝ) * (1 / 27 : ℝ) ^ (k / 6) := fun k ↦ by
    rw [hpow_eq k, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
      show |(-1 / 27 : ℝ)| = 1 / 27 by norm_num, one_mul]
    have hr : |(observableExampleAcl ^ (k % 6)) i j| ≤ 1 := by
      have hk6 : k % 6 < 6 := Nat.mod_lt k (by norm_num)
      interval_cases k % 6 <;> fin_cases i <;> fin_cases j <;>
        simp [observableExampleAcl, pow_succ, Matrix.mul_apply] <;> norm_num
    exact mul_le_of_le_one_right (by positivity) hr
  have htend_div : Tendsto (fun k : ℕ ↦ (1 : ℝ) * (1 / 27 : ℝ) ^ (k / 6)) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun q : ℕ ↦ (1 / 27 : ℝ) ^ q) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun k : ℕ ↦ k / 6) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨6 * b, fun k hk ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr
          (by simpa [mul_comm] using hk)⟩
    simpa [Function.comp_def] using hgeom.comp hdiv
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend_div)

private lemma isObservable_observableExamplePlant :
    Matrix.IsObservable (terminalClosedLoopMat observableExamplePlant)
      (terminalGain observableExamplePlant) := by
  rw [observableExamplePlant_closedLoopMat_eq, observableExamplePlant_gain_eq,
    Matrix.isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]
  intro x hx
  rw [Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
  have h0 := congr_fun (hx 0 (by norm_num)) 0
  have h1 := congr_fun (hx 1 (by norm_num)) 0
  simp [observableExampleGain, observableExampleAcl, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.mul_apply] at h0 h1
  ext i
  fin_cases i <;> simp <;> linarith

/-- Non-vacuity witness for `SteadyStateMPC.exists_pos_terminalSet_succ_eq` on
`SteadyStateMPC.observableExamplePlant`. -/
theorem exists_pos_terminalSet_succ_eq_observable_witness :
    ∃ ω_star : ℕ,
      0 < ω_star ∧
        terminalSet observableExamplePlant (ω_star + 1) =
          terminalSet observableExamplePlant ω_star := by
  have hAM : observableExamplePlant.A * observableExamplePlant.M = observableExamplePlant.M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [observableExamplePlant_A, observableExamplePlant_M, Matrix.mul_apply]
  have hU_bdd : Bornology.IsBounded observableExamplePlant.U := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mpr ⟨1, fun u hu ↦ ?_⟩
    rw [observableExamplePlant_U, Set.mem_ofPred_eq] at hu
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    simpa [Real.norm_eq_abs] using hu
  have hU_int : (0 : Fin 1 → ℝ) ∈ interior observableExamplePlant.U := by
    refine mem_interior.mpr ⟨Metric.ball (0 : Fin 1 → ℝ) 1, fun u hu ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hu
    rw [observableExamplePlant_U, Set.mem_ofPred_eq]
    exact (Real.norm_eq_abs (u 0) ▸ hu 0).le
  exact exists_pos_terminalSet_succ_eq observableExamplePlant_W hAM
    isSchurStable_observableExamplePlant isObservable_observableExamplePlant hU_bdd hU_int

end BenchmarkWitnesses

end SteadyStateMPC
