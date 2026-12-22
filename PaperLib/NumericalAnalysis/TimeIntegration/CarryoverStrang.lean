module

public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Carryover Strang Splitting, Linear Invariants, and Bilinear Commutator Defects

Under standard Lean axioms, abstract theory for linear invariant preservation across forward
Euler, explicit two-stage
Heun RK2, general convex-combination Shu–Osher SSP Runge–Kutta stages (specialized to the optimal
3-stage order-3 Shu–Osher scheme), and Strang operator splitting (`strangSplitStep`), together with
exact step-level invariant drift for stage-filtered updates and algebraic second-order versus
first-order commutator expansions for non-commuting linear operators $A_h, A_v$ under both
symmetric Strang splitting and explicit-then-implicit (trapezoidal) carryover Strang splitting.

## Main declarations

- `forwardEulerStep_preserves_linear`, `heunStep_preserves_linear`,
  `shuOsherStages_preserves_linear`, `shuOsherRK3_preserves_linear`,
  `strangSplitStep_preserves_invariant`:
  preservation of any linear functional invariant `I` (such as total mass or total energy) across
  forward Euler, two-stage Heun RK2, arbitrary convex-combination Shu–Osher SSP-RK schemes,
  3-stage order-3 Shu–Osher SSP-RK3, and `strangSplitStep`.
- `filteredStageStep`, `filteredStageStep_def`, `filteredStageStep_invariant_drift`,
  `filteredStageStep_iterate_drift_of_const`:
  exact single-step and `k`-step linear invariant drift formulas for a stage-filtered explicit
  update, showing why nonlinear stage filters break exact conservation while leaving the unfiltered
  scheme conservative.
- `linearSplitExactTaylor2`, `linearStrangApprox`, `linearTwoStageHeunSplit`,
  `linearFrozenHorizTwoStage`, `linearCarryoverStrangRepairedLHS`,
  `linearCarryoverStrangFrozenLHS`:
  exact second-order Taylor propagator and algebraic linear splitting propagators.
- `linearTwoStageHeunSplit_eq_exactTaylor2`, `linearStrangApprox_sub_exactTaylor2`,
  `linearFrozenHorizTwoStage_sub_exactTaylor2`,
  `linearCarryoverStrangRepairedLHS_sub_implicitExactTaylor2`,
  `linearCarryoverStrangFrozenLHS_sub_implicitExactTaylor2`,
  `exists_linearFrozenHoriz_defect_witness`, `exists_linearCarryoverStrangFrozen_defect_witness`:
  exact algebraic comparison of symmetric Strang splitting and repaired explicit-then-implicit
  carryover Strang splitting ($O(\Delta t^3)$ local error for arbitrary non-commuting $A_h, A_v$,
  including $A_v^2 \ne 0$) against frozen-state two-stage horizontal schemes ($O(\Delta t^2)$
  defect proportional to $-\frac{1}{2}\Delta t^2 A_h(A_h + A_v)$ or
  $-\frac{1}{4}\Delta t^2 A_h A_v$), with explicit $2 \times 2$ non-commuting separation witnesses.
-/

@[expose] public section

open scoped Matrix

/-! ### Linear Invariant Preservation Across Explicit RK and Strang Splitting Schemes -/

section LinearInvariants

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward Euler preserves every linear functional `I : E →ₗ[ℝ] ℝ` annihilating the vector
field `f`. -/
theorem forwardEulerStep_preserves_linear (I : E →ₗ[ℝ] ℝ) (f : E → E)
    (hf : ∀ u : E, I (f u) = 0) (dt : ℝ) (u : E) :
    I (forwardEulerStep f dt u) = I u := by
  rw [forwardEulerStep_apply, map_add, map_smul, hf, smul_zero, add_zero]

/-- Explicit two-stage Heun (RK2) preserves every linear functional `I : E →ₗ[ℝ] ℝ` annihilating
the vector field `f`. -/
theorem heunStep_preserves_linear (I : E →ₗ[ℝ] ℝ) (f : E → E)
    (hf : ∀ u : E, I (f u) = 0) (dt : ℝ) (u : E) :
    I (heunStep f dt u) = I u := by
  rw [heunStep_apply, map_add, map_smul, map_add, hf, hf, add_zero, smul_zero, add_zero]

/-- Every Shu–Osher Runge–Kutta stage `u^{(i)}` (`i ≤ s`) with unit row-sum weights
`∑ k : Fin i, α i k = 1` preserves every linear functional `I : E →ₗ[ℝ] ℝ` annihilating `f`. -/
theorem shuOsherStages_preserves_linear (I : E →ₗ[ℝ] ℝ) {α β : ℕ → ℕ → ℝ} (f : E → E)
    (hf : ∀ u : E, I (f u) = 0) {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (dt : ℝ) (u₀ : E) :
    ∀ i ≤ s, I (shuOsherStages α β f dt u₀ i) = I u₀ := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [shuOsherStages_zero]
    | succ m =>
      rw [shuOsherStages_succ, map_sum]
      have hterm : ∀ k : Fin (m + 1),
          I (α (m + 1) k • shuOsherStages α β f dt u₀ k +
              (dt * β (m + 1) k) • f (shuOsherStages α β f dt u₀ k)) =
            α (m + 1) k * I u₀ := fun k ↦ by
        rw [map_add, map_smul, map_smul, hf, smul_zero, add_zero, smul_eq_mul,
          ih k k.isLt ((Nat.le_of_lt_succ k.isLt).trans (Nat.le_of_succ_le hi))]
      simp_rw [hterm, ← Finset.sum_mul, hα_sum (m + 1) (Nat.succ_pos m) hi, one_mul]

/-- The optimal 3-stage, 3rd-order Shu–Osher SSP-RK3 scheme (`shuOsherStages shuOsherRK3Alpha
shuOsherRK3Beta ... 3`) preserves every linear functional `I : E →ₗ[ℝ] ℝ` annihilating `f`. -/
theorem shuOsherRK3_preserves_linear (I : E →ₗ[ℝ] ℝ) (f : E → E)
    (hf : ∀ u : E, I (f u) = 0) (dt : ℝ) (u : E) :
    I (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta f dt u 3) = I u := by
  refine shuOsherStages_preserves_linear I f hf ?_ dt u 3 le_rfl
  intro i hi1 hi3
  interval_cases i
  · rw [Fin.sum_univ_one]; rfl
  · rw [Fin.sum_univ_two]; change (3 / 4 : ℝ) + 1 / 4 = 1; norm_num
  · rw [Fin.sum_univ_three]; change (1 / 3 : ℝ) + 0 + 2 / 3 = 1; norm_num

/-- Strang / carryover Strang splitting `strangSplitStep` preserves any invariant `I` preserved by
both the half-step propagator `φD (dt / 2)` and the core propagator `φR dt`. -/
theorem strangSplitStep_preserves_invariant {X Y : Type*} (I : X → Y)
    (φD φR : ℝ → X → X) (dt : ℝ)
    (h_half : ∀ u : X, I (φD (dt / 2) u) = I u)
    (h_core : ∀ u : X, I (φR dt u) = I u) (u : X) :
    I (strangSplitStep φD φR dt u) = I u := by
  rw [strangSplitStep_apply, h_half, h_core, h_half]

/-- Stage-filtered explicit step `u ↦ F (u + dt • f u)` applying a nonlinear filter `F : E → E`
after a forward Euler stage. -/
def filteredStageStep (F : E → E) (f : E → E) (dt : ℝ) (u : E) : E :=
  F (forwardEulerStep f dt u)

/-- Definitional unfolding of `filteredStageStep`. -/
lemma filteredStageStep_def (F : E → E) (f : E → E) (dt : ℝ) (u : E) :
    filteredStageStep F f dt u = F (forwardEulerStep f dt u) := rfl

/-- Zero-step evaluation of `filteredStageStep`: at `dt = 0`, it reduces to `F u`. -/
@[simp] lemma filteredStageStep_zero (F : E → E) (f : E → E) (u : E) :
    filteredStageStep F f 0 u = F u := by
  rw [filteredStageStep_def, forwardEulerStep_apply, zero_smul, add_zero]

/-- Exact invariant drift of a stage-filtered explicit step: when `I (f u) = 0`, the change in
`I` equals precisely the filter's invariant defect `I (F v) - I v` at `v = u + dt • f u`. -/
theorem filteredStageStep_invariant_drift (I : E →ₗ[ℝ] ℝ) (F : E → E) (f : E → E)
    (hf : ∀ u : E, I (f u) = 0) (dt : ℝ) (u : E) :
    I (filteredStageStep F f dt u) - I u =
      I (F (forwardEulerStep f dt u)) - I (forwardEulerStep f dt u) := by
  rw [filteredStageStep_def, forwardEulerStep_preserves_linear I f hf]

/-- Multi-step linear-in-step invariant drift of a stage-filtered explicit update: when
`I (f u) = 0` and the stage filter incurs constant defect `I (F v) - I v = δ` at every state,
`k` steps of `filteredStageStep` accumulate exact drift `k * δ`. -/
theorem filteredStageStep_iterate_drift_of_const (I : E →ₗ[ℝ] ℝ) (F : E → E) (f : E → E)
    (hf : ∀ u : E, I (f u) = 0) {δ : ℝ} (hF : ∀ v : E, I (F v) - I v = δ)
    (dt : ℝ) (u₀ : E) (k : ℕ) :
    I ((filteredStageStep F f dt)^[k] u₀) - I u₀ = (k : ℝ) * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := filteredStageStep_invariant_drift I F f hf dt ((filteredStageStep F f dt)^[k] u₀)
    rw [hF] at hstep
    push_cast
    linarith

end LinearInvariants

/-! ### Linear Operator Splitting: Symmetric Strang & Explicit–Implicit Carryover Strang -/

section LinearOperatorOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact second-order Taylor polynomial of `exp(dt * (A_h + A_v))`:
`I + dt (A_h + A_v) + (dt^2 / 2) (A_h + A_v)^2`. -/
noncomputable def linearSplitExactTaylor2 (A_h A_v : Matrix n n ℝ) (dt : ℝ) : Matrix n n ℝ :=
  1 + dt • (A_h + A_v) + (dt ^ 2 / 2) • ((A_h + A_v) * (A_h + A_v))

/-- Definitional unfolding of `linearSplitExactTaylor2`. -/
lemma linearSplitExactTaylor2_def (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearSplitExactTaylor2 A_h A_v dt =
      1 + dt • (A_h + A_v) + (dt ^ 2 / 2) • ((A_h + A_v) * (A_h + A_v)) := rfl

/-- Zero-step evaluation of `linearSplitExactTaylor2`. -/
@[simp] lemma linearSplitExactTaylor2_zero (A_h A_v : Matrix n n ℝ) :
    linearSplitExactTaylor2 A_h A_v 0 = 1 := by
  simp [linearSplitExactTaylor2_def]

/-- Second-order Taylor expansion of symmetric Strang splitting with RK2 horizontal half-steps
and second-order vertical core step:
`(I + (dt/2) A_h + (dt^2/8) A_h^2) (I + dt A_v + (dt^2/2) A_v^2) (I + (dt/2) A_h + (dt^2/8) A_h^2)`.
Through `O(dt^2)` this matches `linearSplitExactTaylor2` identically. -/
noncomputable def linearStrangApprox (A_h A_v : Matrix n n ℝ) (dt : ℝ) : Matrix n n ℝ :=
  let H := (1 : Matrix n n ℝ) + (dt / 2) • A_h + (dt ^ 2 / 8) • (A_h * A_h)
  let V := (1 : Matrix n n ℝ) + dt • A_v + (dt ^ 2 / 2) • (A_v * A_v)
  H * V * H

/-- Definitional unfolding of `linearStrangApprox`. -/
lemma linearStrangApprox_def (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearStrangApprox A_h A_v dt =
      ((1 : Matrix n n ℝ) + (dt / 2) • A_h + (dt ^ 2 / 8) • (A_h * A_h)) *
      ((1 : Matrix n n ℝ) + dt • A_v + (dt ^ 2 / 2) • (A_v * A_v)) *
      ((1 : Matrix n n ℝ) + (dt / 2) • A_h + (dt ^ 2 / 8) • (A_h * A_h)) := rfl

/-- Zero-step evaluation of `linearStrangApprox`. -/
@[simp] lemma linearStrangApprox_zero (A_h A_v : Matrix n n ℝ) :
    linearStrangApprox A_h A_v 0 = 1 := by
  simp [linearStrangApprox_def]

/-- Standard two-stage Heun split operator advancing both `A_h` and `A_v` at the predicted state
`P = I + dt (A_h + A_v)`:
`I + (dt / 2) (A_h + A_h P) + (dt / 2) (A_v + A_v P)`. -/
noncomputable def linearTwoStageHeunSplit (A_h A_v : Matrix n n ℝ) (dt : ℝ) : Matrix n n ℝ :=
  let P := (1 : Matrix n n ℝ) + dt • (A_h + A_v)
  1 + (dt / 2) • (A_h + A_h * P) + (dt / 2) • (A_v + A_v * P)

/-- Definitional unfolding of `linearTwoStageHeunSplit`. -/
lemma linearTwoStageHeunSplit_def (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearTwoStageHeunSplit A_h A_v dt =
      1 + (dt / 2) • (A_h + A_h * ((1 : Matrix n n ℝ) + dt • (A_h + A_v))) +
        (dt / 2) • (A_v + A_v * ((1 : Matrix n n ℝ) + dt • (A_h + A_v))) := rfl

/-- Zero-step evaluation of `linearTwoStageHeunSplit`. -/
@[simp] lemma linearTwoStageHeunSplit_zero (A_h A_v : Matrix n n ℝ) :
    linearTwoStageHeunSplit A_h A_v 0 = 1 := by
  simp [linearTwoStageHeunSplit_def]

/-- Frozen-horizontal two-stage variant evaluating `A_h` at `b^n` in both stages while advancing
`A_v` at `P = I + dt (A_h + A_v)`:
`I + (dt / 2) (A_h + A_h) + (dt / 2) (A_v + A_v P)`. -/
noncomputable def linearFrozenHorizTwoStage (A_h A_v : Matrix n n ℝ) (dt : ℝ) : Matrix n n ℝ :=
  let P := (1 : Matrix n n ℝ) + dt • (A_h + A_v)
  1 + (dt / 2) • (A_h + A_h) + (dt / 2) • (A_v + A_v * P)

/-- Definitional unfolding of `linearFrozenHorizTwoStage`. -/
lemma linearFrozenHorizTwoStage_def (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearFrozenHorizTwoStage A_h A_v dt =
      1 + (dt / 2) • (A_h + A_h) +
        (dt / 2) • (A_v + A_v * ((1 : Matrix n n ℝ) + dt • (A_h + A_v))) := rfl

/-- Zero-step evaluation of `linearFrozenHorizTwoStage`. -/
@[simp] lemma linearFrozenHorizTwoStage_zero (A_h A_v : Matrix n n ℝ) :
    linearFrozenHorizTwoStage A_h A_v 0 = 1 := by
  simp [linearFrozenHorizTwoStage_def]

/-- Explicit-then-implicit carryover Strang operator (repaired two-stage Heun evaluated at the
post-vertical-half-step state `b' = (I + (dt/2) A_v) b^n`), written in inverse-free form for the
implicit closing half-step `(I - (dt/2) A_v) b^{n+1} = M_rep b^n`:
`M_rep = (I + dt A_h + (dt^2 / 2) A_h^2) (I + (dt/2) A_v)`. -/
noncomputable def linearCarryoverStrangRepairedLHS (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    Matrix n n ℝ :=
  (1 + dt • A_h + (dt ^ 2 / 2) • (A_h * A_h)) * (1 + (dt / 2) • A_v)

/-- Definitional unfolding of `linearCarryoverStrangRepairedLHS`. -/
lemma linearCarryoverStrangRepairedLHS_def (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearCarryoverStrangRepairedLHS A_h A_v dt =
      (1 + dt • A_h + (dt ^ 2 / 2) • (A_h * A_h)) * (1 + (dt / 2) • A_v) := rfl

/-- Zero-step evaluation of `linearCarryoverStrangRepairedLHS`. -/
@[simp] lemma linearCarryoverStrangRepairedLHS_zero (A_h A_v : Matrix n n ℝ) :
    linearCarryoverStrangRepairedLHS A_h A_v 0 = 1 := by
  simp [linearCarryoverStrangRepairedLHS_def]

/-- Explicit-then-implicit carryover Strang operator with the frozen-horizontal two-stage update
`b^{(1)} = b' + dt A_h b^n`, `b'' = b' + (dt/2)(A_h b^n + A_h b^{(1)})` (evaluating the first
stage `A_h` at `b^n` instead of `b'`), written in inverse-free form for
`(I - (dt/2) A_v) b^{n+1} = M_froz b^n`. -/
noncomputable def linearCarryoverStrangFrozenLHS (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    Matrix n n ℝ :=
  let vExp := (1 : Matrix n n ℝ) + (dt / 2) • A_v
  let b1 := vExp + dt • A_h
  vExp + (dt / 2) • (A_h + A_h * b1)

/-- Definitional unfolding of `linearCarryoverStrangFrozenLHS`. -/
lemma linearCarryoverStrangFrozenLHS_def (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearCarryoverStrangFrozenLHS A_h A_v dt =
      ((1 : Matrix n n ℝ) + (dt / 2) • A_v) +
        (dt / 2) • (A_h + A_h * ((1 : Matrix n n ℝ) + (dt / 2) • A_v + dt • A_h)) := rfl

/-- Zero-step evaluation of `linearCarryoverStrangFrozenLHS`. -/
@[simp] lemma linearCarryoverStrangFrozenLHS_zero (A_h A_v : Matrix n n ℝ) :
    linearCarryoverStrangFrozenLHS A_h A_v 0 = 1 := by
  simp [linearCarryoverStrangFrozenLHS_def]

/-- Exact identity: the standard two-stage Heun split operator matches the exact second-order
Taylor expansion `linearSplitExactTaylor2` identically. -/
theorem linearTwoStageHeunSplit_eq_exactTaylor2 (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearTwoStageHeunSplit A_h A_v dt = linearSplitExactTaylor2 A_h A_v dt := by
  simp only [linearTwoStageHeunSplit, linearSplitExactTaylor2, mul_add, add_mul, mul_one,
    mul_smul_comm, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact second-order defect of the frozen-horizontal two-stage scheme:
`linearFrozenHorizTwoStage - linearSplitExactTaylor2 = -(dt^2 / 2) • (A_h * (A_h + A_v))`. -/
theorem linearFrozenHorizTwoStage_sub_exactTaylor2 (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearFrozenHorizTwoStage A_h A_v dt - linearSplitExactTaylor2 A_h A_v dt =
      -(dt ^ 2 / 2) • (A_h * (A_h + A_v)) := by
  rw [← linearTwoStageHeunSplit_eq_exactTaylor2]
  simp only [linearFrozenHorizTwoStage, linearTwoStageHeunSplit, mul_add, mul_one,
    mul_smul_comm, smul_add, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact algebraic residual of symmetric Strang splitting `linearStrangApprox` relative to
`linearSplitExactTaylor2`: all `O(1)`, `O(dt)`, and `O(dt^2)` terms cancel identically, leaving
purely `O(dt^3)` and higher-order terms. -/
theorem linearStrangApprox_sub_exactTaylor2 (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearStrangApprox A_h A_v dt - linearSplitExactTaylor2 A_h A_v dt =
      dt ^ 3 • (
        (1 / 4 : ℝ) • (A_h * A_v * A_h)
        + (1 / 8 : ℝ) • (A_h * A_h * A_v + A_v * A_h * A_h)
        + (1 / 4 : ℝ) • (A_h * A_v * A_v + A_v * A_v * A_h)
        + (1 / 8 : ℝ) • (A_h * A_h * A_h)
        + dt • (
          (1 / 8 : ℝ) • (A_h * A_v * A_v * A_h)
          + (1 / 16 : ℝ) • (A_h * A_h * A_v * A_v + A_v * A_v * A_h * A_h)
          + (1 / 16 : ℝ) • (A_h * A_h * A_v * A_h + A_h * A_v * A_h * A_h)
          + (1 / 64 : ℝ) • (A_h * A_h * A_h * A_h))
        + dt ^ 2 • (
          (1 / 32 : ℝ) • (A_h * A_h * A_v * A_v * A_h + A_h * A_v * A_v * A_h * A_h)
          + (1 / 64 : ℝ) • (A_h * A_h * A_v * A_h * A_h))
        + dt ^ 3 • ((1 / 128 : ℝ) • (A_h * A_h * A_v * A_v * A_h * A_h))) := by
  simp only [linearStrangApprox, linearSplitExactTaylor2, mul_add, add_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact second-order accuracy of explicit-then-implicit carryover Strang splitting**:
for arbitrary non-commuting matrices `A_h, A_v` (with NO restriction on `A_v^2`), evaluating the
two-stage Heun horizontal update at the post-vertical half-step state `b' = (I + (dt/2) A_v) b^n`
followed by the implicit backward-Euler vertical half-step `(I - (dt/2) A_v) b^{n+1} = b''`
cancels all `O(1)`, `O(dt)`, and `O(dt^2)` terms relative to `(I - (dt/2) A_v) T_2(dt)`, leaving
a purely `O(dt^3)` remainder. -/
theorem linearCarryoverStrangRepairedLHS_sub_implicitExactTaylor2
    (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearCarryoverStrangRepairedLHS A_h A_v dt -
        (1 - (dt / 2) • A_v) * linearSplitExactTaylor2 A_h A_v dt =
      dt ^ 3 • ((1 / 4 : ℝ) • (A_h * A_h * A_v + A_v * ((A_h + A_v) * (A_h + A_v)))) := by
  simp only [linearCarryoverStrangRepairedLHS, linearSplitExactTaylor2, sub_mul, mul_add, add_mul,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact `O(dt^2)` order-1 defect of frozen-`b^n` explicit-then-implicit carryover Strang**:
evaluating the first horizontal stage at the pre-vertical state `b^n` instead of `b'` drops half
of the `(dt^2 / 2) A_h A_v` cross-term, leaving the exact second-order local truncation error
`-(dt^2 / 4) • (A_h * A_v)` plus `O(dt^3)` for arbitrary non-commuting `A_h, A_v`. -/
theorem linearCarryoverStrangFrozenLHS_sub_implicitExactTaylor2
    (A_h A_v : Matrix n n ℝ) (dt : ℝ) :
    linearCarryoverStrangFrozenLHS A_h A_v dt -
        (1 - (dt / 2) • A_v) * linearSplitExactTaylor2 A_h A_v dt =
      -(dt ^ 2 / 4) • (A_h * A_v) +
        dt ^ 3 • ((1 / 4 : ℝ) • (A_v * ((A_h + A_v) * (A_h + A_v)))) := by
  simp only [linearCarryoverStrangFrozenLHS, linearSplitExactTaylor2, sub_mul, mul_add, add_mul,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Non-vacuity and sharpness witness on `2 × 2` matrices for `linearFrozenHorizTwoStage`:
for `A_h = Matrix.of (0,1; 0,0)` and `A_v = Matrix.of (0,0; 1,0)` at any `dt ≠ 0`, the
frozen-horizontal scheme has nonzero `O(dt^2)` defect `-(dt^2 / 2)` in entry `(0, 0)`. -/
theorem exists_linearFrozenHoriz_defect_witness (dt : ℝ) (hdt : dt ≠ 0) :
    ∃ A_h A_v : Matrix (Fin 2) (Fin 2) ℝ,
      linearFrozenHorizTwoStage A_h A_v dt ≠ linearSplitExactTaylor2 A_h A_v dt ∧
      (linearFrozenHorizTwoStage A_h A_v dt - linearSplitExactTaylor2 A_h A_v dt) 0 0 =
        -(dt ^ 2 / 2) := by
  let A_h : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let A_v : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h00 : (A_h * (A_h + A_v)) 0 0 = 1 := by
    simp [A_h, A_v, Matrix.mul_apply]
  refine ⟨A_h, A_v, ?_, ?_⟩
  · intro heq
    have hsub := linearFrozenHorizTwoStage_sub_exactTaylor2 A_h A_v dt
    rw [heq, sub_self] at hsub
    have hval : (0 : ℝ) = -(dt ^ 2 / 2) := by
      have h := congrFun (congrFun hsub 0) 0
      simpa [Matrix.zero_apply, Matrix.smul_apply, h00] using h
    have hsq : dt ^ 2 = 0 := by linarith
    exact hdt (sq_eq_zero_iff.mp hsq)
  · rw [linearFrozenHorizTwoStage_sub_exactTaylor2]
    simp [Matrix.smul_apply, h00]

/-- Non-vacuity and sharpness witness on `2 × 2` matrices (with `A_v^2 ≠ 0`) separating the repaired
and frozen explicit-then-implicit carryover Strang operators: for `A_h = Matrix.of (0,1; 0,0)` and
`A_v = Matrix.of (1,0; 1,1)` (`A_v^2 ≠ 0`), `A_h * A_v` has `(0, 0)` entry `1`, while the repaired
operator matches `(I - (dt/2) A_v) T_2(dt)` through `O(dt^2)` with purely `O(dt^3)` remainder and
the frozen operator incurs the exact `-(dt^2 / 4)` second-order defect. -/
theorem exists_linearCarryoverStrangFrozen_defect_witness (dt : ℝ) (hdt : dt ≠ 0) :
    ∃ A_h A_v : Matrix (Fin 2) (Fin 2) ℝ,
      A_v * A_v ≠ 0 ∧
      (linearCarryoverStrangRepairedLHS A_h A_v dt -
          (1 - (dt / 2) • A_v) * linearSplitExactTaylor2 A_h A_v dt) 0 0 =
        dt ^ 3 / 2 ∧
      (linearCarryoverStrangFrozenLHS A_h A_v dt -
          (1 - (dt / 2) • A_v) * linearSplitExactTaylor2 A_h A_v dt) 0 0 =
        -(dt ^ 2 / 4) + dt ^ 3 / 2 ∧
      linearCarryoverStrangFrozenLHS A_h A_v dt ≠
        linearCarryoverStrangRepairedLHS A_h A_v dt := by
  let A_h : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let A_v : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
  have hAv2 : (A_v * A_v) 0 0 = 1 := by
    simp [A_v, Matrix.mul_apply, Fin.sum_univ_two]
  have hRep00 :
      (linearCarryoverStrangRepairedLHS A_h A_v dt -
        (1 - (dt / 2) • A_v) * linearSplitExactTaylor2 A_h A_v dt) 0 0 = dt ^ 3 / 2 := by
    rw [linearCarryoverStrangRepairedLHS_sub_implicitExactTaylor2]
    simp [A_h, A_v, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hFroz00 :
      (linearCarryoverStrangFrozenLHS A_h A_v dt -
        (1 - (dt / 2) • A_v) * linearSplitExactTaylor2 A_h A_v dt) 0 0 =
        -(dt ^ 2 / 4) + dt ^ 3 / 2 := by
    rw [linearCarryoverStrangFrozenLHS_sub_implicitExactTaylor2]
    simp [A_h, A_v, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨A_h, A_v, ?_, hRep00, hFroz00, ?_⟩
  · intro h0
    have := congrFun (congrFun h0 0) 0
    simp [hAv2] at this
  · intro heq
    have hdiff : -(dt ^ 2 / 4) + dt ^ 3 / 2 = dt ^ 3 / 2 := by
      rw [← hFroz00, heq, hRep00]
    have hsq : dt ^ 2 = 0 := by linarith
    exact hdt (sq_eq_zero_iff.mp hsq)

end LinearOperatorOrder
