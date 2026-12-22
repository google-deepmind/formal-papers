/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import PaperLib.Optimization.FirstOrder.Panoc.LBFGS
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Limited-Memory BFGS (L-BFGS), Two-Loop Recursion, and Safeguarded Global Convergence

Operator-theoretic foundations and global convergence theory for curvature-guarded limited-memory
BFGS (`L-BFGS`) with Nocedal–Wright two-loop recursion and gradient-norm-safeguarded descent
directions on real inner product and Hilbert spaces (for safeguarded modified `L-BFGS` without $C^2$
or strong-convexity assumptions), building on `PaperLib.Optimization.invBfgsStepOp` and
`PaperLib.Optimization.lbfgsOp` from `PaperLib.Optimization.FirstOrder.Panoc.LBFGS`.

## Main declarations

* **Curvature-guarded inverse BFGS & Nocedal–Wright two-loop recursion**:
  `Optimization.guardedInvBfgsStepOp`, `Optimization.guardedLbfgsTwoLoopApply`,
  `Optimization.guardedLbfgsOp`, with `_def`, `_of_pos`, `_of_nonpos`, `_apply_of_pos`,
  `_apply_of_nonpos`, `Optimization.guardedInvBfgsStepOp_apply_secant`,
  `Optimization.isSymmetric_guardedInvBfgsStepOp`, `Optimization.inner_guardedInvBfgsStepOp_self`,
  `Optimization.inner_guardedInvBfgsStepOp_nonneg`,
  `Optimization.isSelfAdjoint_guardedInvBfgsStepOp`, `Optimization.isSPD_guardedInvBfgsStepOp`,
  `Optimization.guardedLbfgsOp_nil`, `Optimization.guardedLbfgsOp_cons`,
  `Optimization.guardedLbfgsOp_eq_lbfgsOp_filter`,
  `Optimization.guardedLbfgsOp_apply_eq_guardedLbfgsTwoLoopApply`,
  `Optimization.isSymmetric_guardedLbfgsOp`, `Optimization.inner_guardedLbfgsOp_nonneg`,
  `Optimization.isSelfAdjoint_guardedLbfgsOp`, `Optimization.isSPD_guardedLbfgsOp`.
* **Safeguarded modified L-BFGS direction & Armijo trajectory**:
  `Optimization.lbfgsBeta`, `Optimization.lbfgsSafeguardDir`,
  `Optimization.inner_lbfgsSafeguardDir_le`, `Optimization.inner_lbfgsSafeguardDir_lt_zero`,
  `Optimization.mul_norm_rpow_le_norm_lbfgsSafeguardDir`, `Optimization.norm_lbfgsSafeguardDir_le`,
  `Optimization.lbfgsArmijoExp`, `Optimization.exists_lbfgsArmijo`,
  `Optimization.lbfgsArmijoExp_spec`, `Optimization.lbfgsArmijoExp_min`,
  `Optimization.IsModifiedLbfgsSeq`, `Optimization.modifiedLbfgsState`,
  `Optimization.modifiedLbfgsIter`, `Optimization.isModifiedLbfgsSeq_modifiedLbfgsIter`.
* **Armijo well-definedness, monotonicity, and finite-dimensional global convergence**:
  `Optimization.armijo_spec_of_isModifiedLbfgsSeq`, `Optimization.armijo_lt_of_isModifiedLbfgsSeq`,
  `Optimization.f_succ_le_of_isModifiedLbfgsSeq`,
  `Optimization.antitone_comp_of_isModifiedLbfgsSeq`,
  `Optimization.mem_sublevel_of_isModifiedLbfgsSeq`,
  `Optimization.exists_subseq_of_isModifiedLbfgsSeq`,
  `Optimization.grad_eq_zero_of_subseq_isModifiedLbfgsSeq`,
  `Optimization.isMinOn_of_subseq_isModifiedLbfgsSeq`,
  `Optimization.tendsto_grad_norm_zero_of_isModifiedLbfgsSeq`,
  `Optimization.tendsto_obj_of_convexOn_of_isModifiedLbfgsSeq`,
  `Optimization.tendsto_obj_isMinOn_of_convexOn_of_isModifiedLbfgsSeq`.
* **Non-vacuity and sharpness witnesses**:
  `Optimization.anisotropic_quadratic_lbfgs_witness`,
  `Optimization.not_isCompact_sublevel_and_no_subseq_exp_witness`,
  `Optimization.stalls_of_zero_tau1_witness`.

## References

* Heng Yang, Ling Liang, Luca Carlone, Kim-Chuan Toh, *An inexact projected gradient method with
  rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of
  polynomial optimization*, arXiv:2105.14033 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace
open PaperLib.Optimization

namespace Optimization

/-! ### Curvature-Guarded Inverse BFGS Update and Nocedal–Wright Two-Loop Recursion -/

section OperatorInvBFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Curvature-guarded operator-level inverse BFGS quasi-Newton update on a real inner product
space: if `0 < ⟪y, s⟫`, applies `PaperLib.Optimization.invBfgsStepOp s y Q`; otherwise skips the
nonpositive-curvature pair and returns `Q`. -/
noncomputable def guardedInvBfgsStepOp (Q : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  if 0 < ⟪y, s⟫ then invBfgsStepOp s y Q else Q

/-- Definitional unfolding of `Optimization.guardedInvBfgsStepOp`. -/
theorem guardedInvBfgsStepOp_def (Q : E →L[ℝ] E) (s y : E) :
    guardedInvBfgsStepOp Q s y = if 0 < ⟪y, s⟫ then invBfgsStepOp s y Q else Q := rfl

/-- Positive-curvature branch of `Optimization.guardedInvBfgsStepOp`. -/
theorem guardedInvBfgsStepOp_of_pos {Q : E →L[ℝ] E} {s y : E} (hys : 0 < ⟪y, s⟫) :
    guardedInvBfgsStepOp Q s y = invBfgsStepOp s y Q := by
  simp only [guardedInvBfgsStepOp_def, hys, ↓reduceIte]

/-- Rank-one operator expansion of `Optimization.guardedInvBfgsStepOp` when `0 < ⟪y, s⟫`. -/
theorem guardedInvBfgsStepOp_of_pos_eq_rankOne {Q : E →L[ℝ] E} {s y : E} (hys : 0 < ⟪y, s⟫) :
    guardedInvBfgsStepOp Q s y =
      let ρ : ℝ := 1 / ⟪y, s⟫
      (ContinuousLinearMap.id ℝ E - ρ • (innerSL ℝ y).smulRight s).comp
        (Q.comp (ContinuousLinearMap.id ℝ E - ρ • (innerSL ℝ s).smulRight y)) +
        ρ • (innerSL ℝ s).smulRight s := by
  rw [guardedInvBfgsStepOp_of_pos hys]
  ext v
  simp only [invBfgsStepOp_apply, invBfgsAdjFactorOp_apply, invBfgsFactorOp_apply,
    add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_comm s y, one_div, smul_smul]

/-- Nonpositive-curvature branch of `Optimization.guardedInvBfgsStepOp` (skips the pair). -/
@[simp, grind =]
theorem guardedInvBfgsStepOp_of_nonpos {Q : E →L[ℝ] E} {s y : E} (hys : ⟪y, s⟫ ≤ 0) :
    guardedInvBfgsStepOp Q s y = Q := by
  simp only [guardedInvBfgsStepOp_def, not_lt.mpr hys, ↓reduceIte]

/-- Pointwise evaluation of `Optimization.guardedInvBfgsStepOp` on a positive-curvature pair. -/
theorem guardedInvBfgsStepOp_apply_of_pos {Q : E →L[ℝ] E} {s y : E} (hys : 0 < ⟪y, s⟫) (v : E) :
    guardedInvBfgsStepOp Q s y v =
      Q (v - (1 / ⟪y, s⟫ * ⟪s, v⟫) • y) -
        (1 / ⟪y, s⟫ * ⟪y, Q (v - (1 / ⟪y, s⟫ * ⟪s, v⟫) • y)⟫) • s +
        (1 / ⟪y, s⟫ * ⟪s, v⟫) • s := by
  rw [guardedInvBfgsStepOp_of_pos hys]
  simp only [invBfgsStepOp_apply, invBfgsAdjFactorOp_apply, invBfgsFactorOp_apply,
    real_inner_comm s y, one_div]

/-- Pointwise evaluation of `Optimization.guardedInvBfgsStepOp` on a nonpositive-curvature pair. -/
theorem guardedInvBfgsStepOp_apply_of_nonpos {Q : E →L[ℝ] E} {s y : E} (hys : ⟪y, s⟫ ≤ 0) (v : E) :
    guardedInvBfgsStepOp Q s y v = Q v := by
  rw [guardedInvBfgsStepOp_of_nonpos hys]

/-- **Inverse BFGS secant equation**: `guardedInvBfgsStepOp Q s y y = s` whenever `0 < ⟪y, s⟫`. -/
theorem guardedInvBfgsStepOp_apply_secant (Q : E →L[ℝ] E) {s y : E} (hys : 0 < ⟪y, s⟫) :
    guardedInvBfgsStepOp Q s y y = s := by
  rw [guardedInvBfgsStepOp_of_pos hys]
  exact invBfgsStepOp_apply_right Q (real_inner_comm y s ▸ hys.ne')

/-- Symmetry preservation of `Optimization.guardedInvBfgsStepOp` on any real inner product
space. -/
theorem isSymmetric_guardedInvBfgsStepOp {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (s y : E) :
    ((guardedInvBfgsStepOp Q s y : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  rcases le_or_gt ⟪y, s⟫ 0 with hys | hys
  · simpa [guardedInvBfgsStepOp_of_nonpos hys] using hQ
  · rw [guardedInvBfgsStepOp_of_pos hys]
    exact isSymmetric_invBfgsStepOp hQ

/-- Exact quadratic-form decomposition for `Optimization.guardedInvBfgsStepOp` when
`0 < ⟪y, s⟫`. -/
theorem inner_guardedInvBfgsStepOp_self (Q : E →L[ℝ] E) {s y : E} (hys : 0 < ⟪y, s⟫) (v : E) :
    ⟪v, guardedInvBfgsStepOp Q s y v⟫ =
      ⟪v - (1 / ⟪y, s⟫ * ⟪s, v⟫) • y, Q (v - (1 / ⟪y, s⟫ * ⟪s, v⟫) • y)⟫ +
        (1 / ⟪y, s⟫) * ⟪s, v⟫ ^ 2 := by
  rw [guardedInvBfgsStepOp_of_pos hys]
  conv_lhs => rw [real_inner_comm]
  rw [inner_invBfgsStepOp_self]
  simp only [invBfgsFactorOp_apply, real_inner_comm s y, one_div, real_inner_comm (Q _) _]

/-- Nonnegativity of `v ↦ ⟪v, guardedInvBfgsStepOp Q s y v⟫` whenever `Q` has nonnegative
quadratic form. -/
theorem inner_guardedInvBfgsStepOp_nonneg {Q : E →L[ℝ] E} (hQ : ∀ v, 0 ≤ ⟪v, Q v⟫) (s y v : E) :
    0 ≤ ⟪v, guardedInvBfgsStepOp Q s y v⟫ := by
  rcases le_or_gt ⟪y, s⟫ 0 with hys | hys
  · rw [guardedInvBfgsStepOp_apply_of_nonpos hys]; exact hQ v
  · rw [inner_guardedInvBfgsStepOp_self Q hys v]
    exact add_nonneg (hQ _) (mul_nonneg (one_div_pos.mpr hys).le (sq_nonneg _))

/-- Nocedal–Wright Algorithm 7.4 explicit forward–backward two-loop recursion for curvature-guarded
inverse L-BFGS Hessian-vector application `Q_k q`, skipping any `(s, y)` with `⟪y, s⟫ ≤ 0`. -/
noncomputable def guardedLbfgsTwoLoopApply (Q₀ : E →L[ℝ] E) (pairs : List (E × E)) (q : E) : E :=
  let res := pairs.foldl
    (fun (acc : E × List (E × E × ℝ × ℝ)) (p : E × E) ↦
      let c := ⟪p.2, p.1⟫
      if 0 < c then
        let ρ := 1 / c
        let α := ρ * ⟪p.1, acc.1⟫
        (acc.1 - α • p.2, (p.1, p.2, ρ, α) :: acc.2)
      else acc)
    (q, [])
  res.2.foldl
    (fun rCur (item : E × E × ℝ × ℝ) ↦
      let β := item.2.2.1 * ⟪item.2.1, rCur⟫
      rCur + (item.2.2.2 - β) • item.1)
    (Q₀ res.1)

/-- Definitional unfolding of `Optimization.guardedLbfgsTwoLoopApply`. -/
theorem guardedLbfgsTwoLoopApply_def (Q₀ : E →L[ℝ] E) (pairs : List (E × E)) (q : E) :
    guardedLbfgsTwoLoopApply Q₀ pairs q =
      let res := pairs.foldl
        (fun (acc : E × List (E × E × ℝ × ℝ)) (p : E × E) ↦
          let c := ⟪p.2, p.1⟫
          if 0 < c then
            let ρ := 1 / c
            let α := ρ * ⟪p.1, acc.1⟫
            (acc.1 - α • p.2, (p.1, p.2, ρ, α) :: acc.2)
          else acc)
        (q, [])
      res.2.foldl
        (fun rCur (item : E × E × ℝ × ℝ) ↦
          let β := item.2.2.1 * ⟪item.2.1, rCur⟫
          rCur + (item.2.2.2 - β) • item.1)
        (Q₀ res.1) := rfl

/-- Curvature-guarded inverse L-BFGS operator obtained by folding
`Optimization.guardedInvBfgsStepOp` from oldest to newest curvature pair in `pairs`
(`List.head` = most recent pair). -/
noncomputable def guardedLbfgsOp (Q₀ : E →L[ℝ] E) (pairs : List (E × E)) : E →L[ℝ] E :=
  pairs.foldr (fun p Q ↦ guardedInvBfgsStepOp Q p.1 p.2) Q₀

/-- Definitional unfolding of `Optimization.guardedLbfgsOp`. -/
theorem guardedLbfgsOp_def (Q₀ : E →L[ℝ] E) (pairs : List (E × E)) :
    guardedLbfgsOp Q₀ pairs = pairs.foldr (fun p Q ↦ guardedInvBfgsStepOp Q p.1 p.2) Q₀ := rfl

/-- Base case `pairs = []` of `Optimization.guardedLbfgsOp`. -/
@[simp, grind =]
theorem guardedLbfgsOp_nil (Q₀ : E →L[ℝ] E) : guardedLbfgsOp Q₀ [] = Q₀ := rfl

/-- Cons step of `Optimization.guardedLbfgsOp` (prepending the newest curvature pair `p`). -/
@[simp, grind =]
theorem guardedLbfgsOp_cons (Q₀ : E →L[ℝ] E) (p : E × E) (pairs : List (E × E)) :
    guardedLbfgsOp Q₀ (p :: pairs) = guardedInvBfgsStepOp (guardedLbfgsOp Q₀ pairs) p.1 p.2 := rfl

/-- Exact identification with `PaperLib.Optimization.lbfgsOp` restricted to the positive-curvature
pairs of `pairs`. -/
theorem guardedLbfgsOp_eq_lbfgsOp_filter (Q₀ : E →L[ℝ] E) (pairs : List (E × E)) :
    guardedLbfgsOp Q₀ pairs =
      lbfgsOp Q₀ (pairs.filter fun p ↦ decide (0 < ⟪p.2, p.1⟫)) := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
      rcases p with ⟨s, y⟩
      rw [guardedLbfgsOp_cons, List.filter_cons]
      by_cases hys : 0 < ⟪y, s⟫
      · simp [hys, guardedInvBfgsStepOp_of_pos hys, ih, lbfgsOp_cons]
      · simp [hys, guardedInvBfgsStepOp_of_nonpos (not_lt.mp hys), ih]

private lemma guardedLbfgsTwoLoop_fwd_append (pairs : List (E × E)) (q : E)
    (init : List (E × E × ℝ × ℝ)) :
    let step : E × List (E × E × ℝ × ℝ) → E × E → E × List (E × E × ℝ × ℝ) := fun acc p ↦
      if 0 < ⟪p.2, p.1⟫ then
        (acc.1 - (1 / ⟪p.2, p.1⟫ * ⟪p.1, acc.1⟫) • p.2,
          (p.1, p.2, 1 / ⟪p.2, p.1⟫, 1 / ⟪p.2, p.1⟫ * ⟪p.1, acc.1⟫) :: acc.2)
      else acc
    pairs.foldl step (q, init) =
      ((pairs.foldl step (q, [])).1, (pairs.foldl step (q, [])).2 ++ init) := by
  intro step
  induction pairs generalizing q init with
  | nil => simp
  | cons p ps ih =>
      dsimp only [List.foldl_cons]
      by_cases hc : 0 < ⟪p.2, p.1⟫
      · have h1 : step (q, init) p =
            (q - (1 / ⟪p.2, p.1⟫ * ⟪p.1, q⟫) • p.2,
              (p.1, p.2, 1 / ⟪p.2, p.1⟫, 1 / ⟪p.2, p.1⟫ * ⟪p.1, q⟫) :: init) := by
          simp [step, hc]
        have h2 : step (q, []) p =
            (q - (1 / ⟪p.2, p.1⟫ * ⟪p.1, q⟫) • p.2,
              [(p.1, p.2, 1 / ⟪p.2, p.1⟫, 1 / ⟪p.2, p.1⟫ * ⟪p.1, q⟫)]) := by
          simp [step, hc]
        rw [h1, h2]
        rw [ih _ ((p.1, p.2, 1 / ⟪p.2, p.1⟫, 1 / ⟪p.2, p.1⟫ * ⟪p.1, q⟫) :: init)]
        rw [ih _ [(p.1, p.2, 1 / ⟪p.2, p.1⟫, 1 / ⟪p.2, p.1⟫ * ⟪p.1, q⟫)]]
        simp [List.append_assoc]
      · have h1 : step (q, init) p = (q, init) := by simp [step, hc]
        have h2 : step (q, []) p = (q, []) := by simp [step, hc]
        rw [h1, h2]
        exact ih q init

/-- **Exact equivalence between the Nocedal–Wright two-loop recursion and the curvature-guarded
folded inverse BFGS operator**:
`guardedLbfgsOp Q₀ pairs q = guardedLbfgsTwoLoopApply Q₀ pairs q`. -/
theorem guardedLbfgsOp_apply_eq_guardedLbfgsTwoLoopApply (Q₀ : E →L[ℝ] E) (pairs : List (E × E))
    (q : E) : guardedLbfgsOp Q₀ pairs q = guardedLbfgsTwoLoopApply Q₀ pairs q := by
  induction pairs generalizing q with
  | nil => simp [guardedLbfgsTwoLoopApply_def]
  | cons p ps ih =>
      rcases p with ⟨s, y⟩
      rw [guardedLbfgsOp_cons]
      dsimp only [guardedLbfgsTwoLoopApply_def]
      by_cases hys : 0 < ⟪y, s⟫
      · set ρ : ℝ := 1 / ⟪y, s⟫
        set α : ℝ := ρ * ⟪s, q⟫
        set q₁ : E := q - α • y
        have hfwd : List.foldl
            (fun (acc : E × List (E × E × ℝ × ℝ)) (p : E × E) ↦
              let c := ⟪p.2, p.1⟫
              if 0 < c then
                let ρ := 1 / c
                let α := ρ * ⟪p.1, acc.1⟫
                (acc.1 - α • p.2, (p.1, p.2, ρ, α) :: acc.2)
              else acc) (q, []) ((s, y) :: ps) =
            let res₁ := List.foldl
              (fun (acc : E × List (E × E × ℝ × ℝ)) (p : E × E) ↦
                let c := ⟪p.2, p.1⟫
                if 0 < c then
                  let ρ := 1 / c
                  let α := ρ * ⟪p.1, acc.1⟫
                  (acc.1 - α • p.2, (p.1, p.2, ρ, α) :: acc.2)
                else acc) (q₁, []) ps
            (res₁.1, res₁.2 ++ [(s, y, ρ, α)]) := by
          dsimp only [List.foldl_cons]
          split_ifs
          exact guardedLbfgsTwoLoop_fwd_append ps q₁ [(s, y, ρ, α)]
        rw [hfwd]
        dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hih : guardedLbfgsOp Q₀ ps q₁ = guardedLbfgsTwoLoopApply Q₀ ps q₁ := ih q₁
        dsimp only [guardedLbfgsTwoLoopApply_def] at hih
        rw [← hih, guardedInvBfgsStepOp_apply_of_pos hys]
        simp only [ρ, α, q₁, sub_smul]
        abel
      · have hfwd : List.foldl
            (fun (acc : E × List (E × E × ℝ × ℝ)) (p : E × E) ↦
              let c := ⟪p.2, p.1⟫
              if 0 < c then
                let ρ := 1 / c
                let α := ρ * ⟪p.1, acc.1⟫
                (acc.1 - α • p.2, (p.1, p.2, ρ, α) :: acc.2)
              else acc) (q, []) ((s, y) :: ps) =
            List.foldl
              (fun (acc : E × List (E × E × ℝ × ℝ)) (p : E × E) ↦
                let c := ⟪p.2, p.1⟫
                if 0 < c then
                  let ρ := 1 / c
                  let α := ρ * ⟪p.1, acc.1⟫
                  (acc.1 - α • p.2, (p.1, p.2, ρ, α) :: acc.2)
                else acc) (q, []) ps := by
          dsimp only [List.foldl_cons]
          split_ifs
          rfl
        rw [hfwd, guardedInvBfgsStepOp_apply_of_nonpos (not_lt.mp hys)]
        exact ih q

/-- Bridge to `PaperLib.Optimization.lbfgsTwoLoopOp` from
`PaperLib.Optimization.FirstOrder.Panoc.LBFGS` on positive-curvature pairs. -/
theorem guardedLbfgsTwoLoopApply_eq_lbfgsTwoLoopOp_filter (Q₀ : E →L[ℝ] E)
    (pairs : List (E × E)) (q : E) :
    guardedLbfgsTwoLoopApply Q₀ pairs q =
      lbfgsTwoLoopOp Q₀ (pairs.filter fun p ↦ decide (0 < ⟪p.2, p.1⟫)) q := by
  rw [← guardedLbfgsOp_apply_eq_guardedLbfgsTwoLoopApply, guardedLbfgsOp_eq_lbfgsOp_filter,
    lbfgsTwoLoopOp_eq_lbfgsOp]

/-- Base case `pairs = []` of `Optimization.guardedLbfgsTwoLoopApply`. -/
@[simp, grind =]
theorem guardedLbfgsTwoLoopApply_nil (Q₀ : E →L[ℝ] E) (q : E) :
    guardedLbfgsTwoLoopApply Q₀ [] q = Q₀ q := by
  rw [← guardedLbfgsOp_apply_eq_guardedLbfgsTwoLoopApply, guardedLbfgsOp_nil]

/-- Secant equation for `Optimization.guardedLbfgsOp` on the most recent valid curvature pair. -/
theorem guardedLbfgsOp_cons_apply_secant (Q₀ : E →L[ℝ] E) {s y : E} (hys : 0 < ⟪y, s⟫)
    (pairs : List (E × E)) : guardedLbfgsOp Q₀ ((s, y) :: pairs) y = s := by
  rw [guardedLbfgsOp_cons]; exact guardedInvBfgsStepOp_apply_secant _ hys

/-- Secant equation for `Optimization.guardedLbfgsTwoLoopApply` on the most recent valid pair. -/
theorem guardedLbfgsTwoLoopApply_cons_secant (Q₀ : E →L[ℝ] E) {s y : E} (hys : 0 < ⟪y, s⟫)
    (pairs : List (E × E)) : guardedLbfgsTwoLoopApply Q₀ ((s, y) :: pairs) y = s := by
  rw [← guardedLbfgsOp_apply_eq_guardedLbfgsTwoLoopApply]
  exact guardedLbfgsOp_cons_apply_secant Q₀ hys _

/-- Symmetry preservation of `Optimization.guardedLbfgsOp` on any real inner product space. -/
theorem isSymmetric_guardedLbfgsOp {Q₀ : E →L[ℝ] E} (hQ₀ : (Q₀ : E →ₗ[ℝ] E).IsSymmetric)
    (pairs : List (E × E)) :
    ((guardedLbfgsOp Q₀ pairs : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  rw [guardedLbfgsOp_eq_lbfgsOp_filter]
  exact isSymmetric_lbfgsOp hQ₀ _

/-- Nonnegativity of `v ↦ ⟪v, guardedLbfgsOp Q₀ pairs v⟫` whenever `Q₀` has nonnegative
quadratic form. -/
theorem inner_guardedLbfgsOp_nonneg {Q₀ : E →L[ℝ] E} (hQ₀ : ∀ v, 0 ≤ ⟪v, Q₀ v⟫)
    (pairs : List (E × E)) (v : E) : 0 ≤ ⟪v, guardedLbfgsOp Q₀ pairs v⟫ := by
  induction pairs generalizing v with
  | nil => simpa using hQ₀ v
  | cons p ps ih =>
      rw [guardedLbfgsOp_cons]; exact inner_guardedInvBfgsStepOp_nonneg ih p.1 p.2 v

/-- Nonnegativity of `v ↦ ⟪v, guardedLbfgsTwoLoopApply Q₀ pairs v⟫` whenever `Q₀` has nonnegative
quadratic form. -/
theorem inner_guardedLbfgsTwoLoopApply_nonneg {Q₀ : E →L[ℝ] E} (hQ₀ : ∀ v, 0 ≤ ⟪v, Q₀ v⟫)
    (pairs : List (E × E)) (v : E) : 0 ≤ ⟪v, guardedLbfgsTwoLoopApply Q₀ pairs v⟫ := by
  rw [← guardedLbfgsOp_apply_eq_guardedLbfgsTwoLoopApply]
  exact inner_guardedLbfgsOp_nonneg hQ₀ pairs v

end OperatorInvBFGS

section HilbertOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Self-adjointness preservation of `Optimization.guardedInvBfgsStepOp` on a real Hilbert
space. -/
theorem isSelfAdjoint_guardedInvBfgsStepOp {Q : E →L[ℝ] E} (hQ : IsSelfAdjoint Q) (s y : E) :
    IsSelfAdjoint (guardedInvBfgsStepOp Q s y) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_guardedInvBfgsStepOp
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ) s y)

/-- Hereditary SPD preservation of `Optimization.guardedInvBfgsStepOp` on a real Hilbert space. -/
theorem isSPD_guardedInvBfgsStepOp {Q : E →L[ℝ] E} (hQ : IsSPD Q) (s y : E) :
    IsSPD (guardedInvBfgsStepOp Q s y) := by
  refine ⟨isSelfAdjoint_guardedInvBfgsStepOp hQ.isSelfAdjoint s y, fun v hv ↦ ?_⟩
  rcases le_or_gt ⟪y, s⟫ 0 with hys | hys
  · rw [guardedInvBfgsStepOp_apply_of_nonpos hys]; exact hQ.inner_pos hv
  · rw [guardedInvBfgsStepOp_of_pos hys, real_inner_comm]
    exact posDef_invBfgsStepOp (fun u hu ↦ by rw [real_inner_comm]; exact hQ.inner_pos hu)
      (real_inner_comm y s ▸ hys) hv

/-- Self-adjointness preservation of `Optimization.guardedLbfgsOp` on a real Hilbert space. -/
theorem isSelfAdjoint_guardedLbfgsOp {Q₀ : E →L[ℝ] E} (hQ₀ : IsSelfAdjoint Q₀)
    (pairs : List (E × E)) : IsSelfAdjoint (guardedLbfgsOp Q₀ pairs) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_guardedLbfgsOp (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ₀) pairs)

/-- Hereditary SPD preservation of `Optimization.guardedLbfgsOp` on a real Hilbert space. -/
theorem isSPD_guardedLbfgsOp {Q₀ : E →L[ℝ] E} (hQ₀ : IsSPD Q₀) (pairs : List (E × E)) :
    IsSPD (guardedLbfgsOp Q₀ pairs) := by
  induction pairs with
  | nil => simpa using hQ₀
  | cons p ps ih => rw [guardedLbfgsOp_cons]; exact isSPD_guardedInvBfgsStepOp ih p.1 p.2

end HilbertOperators

/-! ### Safeguarded Modified L-BFGS Direction and Armijo Trajectory -/

section BetaWeight

variable {E : Type*} [NormedAddCommGroup E]

/-- Gradient-norm-dependent regularization scalar `β = τ₁ * ‖g‖ ^ τ₂` in the safeguarded
modified L-BFGS direction. -/
noncomputable def lbfgsBeta (τ₁ τ₂ : ℝ) (g : E) : ℝ :=
  τ₁ * ‖g‖ ^ τ₂

/-- Definitional unfolding of `Optimization.lbfgsBeta`. -/
theorem lbfgsBeta_def (τ₁ τ₂ : ℝ) (g : E) : lbfgsBeta τ₁ τ₂ g = τ₁ * ‖g‖ ^ τ₂ := rfl

/-- Vanishing of `Optimization.lbfgsBeta` at `g = 0` when `τ₂ ≠ 0`. -/
@[simp, grind =]
theorem lbfgsBeta_zero (τ₁ : ℝ) {τ₂ : ℝ} (hτ₂ : τ₂ ≠ 0) : lbfgsBeta τ₁ τ₂ (0 : E) = 0 := by
  simp [lbfgsBeta_def, Real.zero_rpow hτ₂]

/-- Nonnegativity of `Optimization.lbfgsBeta` when `0 ≤ τ₁`. -/
theorem lbfgsBeta_nonneg {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁) (τ₂ : ℝ) (g : E) :
    0 ≤ lbfgsBeta τ₁ τ₂ g :=
  mul_nonneg hτ₁ (Real.rpow_nonneg (norm_nonneg g) τ₂)

/-- Strict positivity of `Optimization.lbfgsBeta` when `0 < τ₁` and `g ≠ 0`. -/
theorem lbfgsBeta_pos {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (τ₂ : ℝ) {g : E} (hg : g ≠ 0) :
    0 < lbfgsBeta τ₁ τ₂ g :=
  mul_pos hτ₁ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) τ₂)

end BetaWeight

section SafeguardDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Safeguarded modified L-BFGS search direction: let `d₀ = -(β g + Q g)` where
`β = lbfgsBeta τ₁ τ₂ g`; accept `d₀` if `‖d₀‖ < K`, otherwise fall back to `-(β • g)`. -/
noncomputable def lbfgsSafeguardDir (Q : E →L[ℝ] E) (K τ₁ τ₂ : ℝ) (g : E) : E :=
  let d₀ := -(lbfgsBeta τ₁ τ₂ g • g + Q g)
  if ‖d₀‖ < K then d₀ else -(lbfgsBeta τ₁ τ₂ g • g)

/-- Definitional unfolding of `Optimization.lbfgsSafeguardDir`. -/
theorem lbfgsSafeguardDir_def (Q : E →L[ℝ] E) (K τ₁ τ₂ : ℝ) (g : E) :
    lbfgsSafeguardDir Q K τ₁ τ₂ g =
      let d₀ := -(lbfgsBeta τ₁ τ₂ g • g + Q g)
      if ‖d₀‖ < K then d₀ else -(lbfgsBeta τ₁ τ₂ g • g) := rfl

/-- At `g = 0`, `Optimization.lbfgsSafeguardDir` unconditionally vanishes. -/
@[simp, grind =]
theorem lbfgsSafeguardDir_zero (Q : E →L[ℝ] E) (K τ₁ τ₂ : ℝ) :
    lbfgsSafeguardDir Q K τ₁ τ₂ (0 : E) = 0 := by
  dsimp only [lbfgsSafeguardDir_def]
  simp only [smul_zero, map_zero, add_zero, neg_zero]
  split_ifs <;> rfl

/-- Quantitative gradient descent inequality for `Optimization.lbfgsSafeguardDir`:
`⟪g, d⟫ ≤ -(τ₁ * ‖g‖ ^ (2 + τ₂))` whenever `0 ≤ τ₂` and `0 ≤ ⟪g, Q g⟫`. -/
theorem inner_lbfgsSafeguardDir_le {Q : E →L[ℝ] E} {K τ₁ τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂)
    (hQ : ∀ v, 0 ≤ ⟪v, Q v⟫) (g : E) :
    ⟪g, lbfgsSafeguardDir Q K τ₁ τ₂ g⟫ ≤ -(τ₁ * ‖g‖ ^ (2 + τ₂)) := by
  have hpow : ‖g‖ ^ τ₂ * ‖g‖ ^ (2 : ℕ) = ‖g‖ ^ (2 + τ₂) := by
    rcases (norm_nonneg g).eq_or_lt with h0 | hpos
    · have h2 : (2 : ℝ) + τ₂ ≠ 0 := by linarith
      rw [← h0, zero_pow two_ne_zero, mul_zero, Real.zero_rpow h2]
    · rw [← Real.rpow_natCast ‖g‖ 2, Nat.cast_ofNat, ← Real.rpow_add hpos, add_comm]
  have hβ : lbfgsBeta τ₁ τ₂ g * ‖g‖ ^ 2 = τ₁ * ‖g‖ ^ (2 + τ₂) := by
    rw [lbfgsBeta_def, mul_assoc, hpow]
  dsimp only [lbfgsSafeguardDir_def]
  split_ifs
  · rw [inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hβ]
    linarith [hQ g]
  · rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hβ]

/-- Strict descent property of `Optimization.lbfgsSafeguardDir` whenever `0 < τ₁`, `0 ≤ τ₂`,
`∀ v, 0 ≤ ⟪v, Q v⟫`, and `g ≠ 0`. -/
theorem inner_lbfgsSafeguardDir_lt_zero {Q : E →L[ℝ] E} {K τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 ≤ τ₂) (hQ : ∀ v, 0 ≤ ⟪v, Q v⟫) {g : E} (hg : g ≠ 0) :
    ⟪g, lbfgsSafeguardDir Q K τ₁ τ₂ g⟫ < 0 := by
  have hle := inner_lbfgsSafeguardDir_le (K := K) (τ₁ := τ₁) hτ₂ hQ g
  have hpos : 0 < τ₁ * ‖g‖ ^ (2 + τ₂) :=
    mul_pos hτ₁ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) _)
  linarith

/-- Lower norm bound `τ₁ * ‖g‖ ^ (1 + τ₂) ≤ ‖lbfgsSafeguardDir Q K τ₁ τ₂ g‖` proved directly via
Cauchy–Schwarz without inverting `β I + Q`. -/
theorem mul_norm_rpow_le_norm_lbfgsSafeguardDir {Q : E →L[ℝ] E} {K τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hτ₂ : 0 ≤ τ₂) (hQ : ∀ v, 0 ≤ ⟪v, Q v⟫) (g : E) :
    τ₁ * ‖g‖ ^ (1 + τ₂) ≤ ‖lbfgsSafeguardDir Q K τ₁ τ₂ g‖ := by
  rcases eq_or_ne g 0 with rfl | hg
  · have h1 : (1 : ℝ) + τ₂ ≠ 0 := by linarith
    simp [Real.zero_rpow h1]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hdesc := inner_lbfgsSafeguardDir_le (K := K) (τ₁ := τ₁) hτ₂ hQ g
    have hcs : -⟪g, lbfgsSafeguardDir Q K τ₁ τ₂ g⟫ ≤
        ‖g‖ * ‖lbfgsSafeguardDir Q K τ₁ τ₂ g‖ := by
      rw [← inner_neg_right]
      exact (real_inner_le_norm g _).trans_eq (by rw [norm_neg])
    have hpow : ‖g‖ ^ (2 + τ₂) = ‖g‖ * ‖g‖ ^ (1 + τ₂) := by
      rw [show (2 : ℝ) + τ₂ = 1 + (1 + τ₂) by ring, Real.rpow_add hgn, Real.rpow_one]
    have hmul : ‖g‖ * (τ₁ * ‖g‖ ^ (1 + τ₂)) ≤ ‖g‖ * ‖lbfgsSafeguardDir Q K τ₁ τ₂ g‖ := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hgn

/-- Upper norm bound `‖lbfgsSafeguardDir Q K τ₁ τ₂ g‖ ≤ max K (τ₁ * ‖g‖ ^ (1 + τ₂))` when
`0 ≤ τ₁` and `0 ≤ τ₂`. -/
theorem norm_lbfgsSafeguardDir_le {Q : E →L[ℝ] E} {K τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hτ₂ : 0 ≤ τ₂) (g : E) :
    ‖lbfgsSafeguardDir Q K τ₁ τ₂ g‖ ≤ max K (τ₁ * ‖g‖ ^ (1 + τ₂)) := by
  dsimp only [lbfgsSafeguardDir_def]
  split_ifs with hlt
  · exact hlt.le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right K _)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (lbfgsBeta_nonneg hτ₁ τ₂ g), lbfgsBeta_def,
      mul_assoc]
    rcases (norm_nonneg g).eq_or_lt with h0 | hpos
    · have h1 : (1 : ℝ) + τ₂ ≠ 0 := by linarith
      rw [← h0, mul_zero, mul_zero, Real.zero_rpow h1, mul_zero]
    · have hmul : ‖g‖ ^ τ₂ * ‖g‖ = ‖g‖ ^ (1 + τ₂) := by
        calc ‖g‖ ^ τ₂ * ‖g‖ = ‖g‖ ^ τ₂ * ‖g‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖g‖ ^ (1 + τ₂) := by rw [← Real.rpow_add hpos, add_comm]
      rw [hmul]

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {v x : H} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
    ext y; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [h]

private lemma isMinOn_iff_gradient_eq_zero_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : H) :
    IsMinOn f Set.univ x ↔ g x = 0 := by
  constructor
  · intro hmin
    have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)
    have h0 : innerSL ℝ (g x) = 0 := by
      rw [← hfd.fderiv]
      exact (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    have hself : ⟪g x, g x⟫ = 0 := by
      simpa only [innerSL_apply_apply, zero_apply] using
        congrArg (fun L : H →L[ℝ] ℝ ↦ L (g x)) h0
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  · intro hgx y _
    have hle := hf.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)) y
    rw [hgx, inner_zero_left, add_zero] at hle
    exact hle

/-- Smallest nonnegative integer `m` satisfying the Armijo decrease condition
`f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫` (defaulting to `0` if none exists). -/
noncomputable def lbfgsArmijoExp (f : E → ℝ) (g : E → E) (δ μ : ℝ) (x d : E) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫
    then Nat.find h else 0

/-- Definitional unfolding of `Optimization.lbfgsArmijoExp`. -/
theorem lbfgsArmijoExp_def (f : E → ℝ) (g : E → E) (δ μ : ℝ) (x d : E) :
    lbfgsArmijoExp f g δ μ x d = by
      classical
      exact if h : ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫
        then Nat.find h else 0 := rfl

/-- Existence of an Armijo backtracking exponent whenever `f` is Fréchet differentiable at `x`
with gradient `g x`, `0 < δ < 1`, `μ < 1`, and `d` is a strict descent direction
`⟪g x, d⟫ < 0`. -/
theorem exists_lbfgsArmijo {f : E → ℝ} {g : E → E} {δ μ : ℝ} {x d : E}
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ1 : μ < 1)
    (hdesc : ⟪g x, d⟫ < 0) :
    ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫ := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g x, d⟫ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply] using
      (by simpa using hf : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • d)).comp_hasDerivAt 0
        hpath
  have hdir := hderiv.tendsto_slope_zero_right
  have hpow : Tendsto (fun m : ℕ ↦ δ ^ m) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1,
      .of_forall fun m ↦ pow_pos hδ0 m⟩
  have hlim : Tendsto (fun m : ℕ ↦ (δ ^ m)⁻¹ * (f (x + δ ^ m • d) - f x)) atTop
      (𝓝 ⟪g x, d⟫) := by
    simpa [Function.comp_def, zero_add, smul_eq_mul] using hdir.comp hpow
  have hlt : ⟪g x, d⟫ < μ * ⟪g x, d⟫ := by nlinarith
  obtain ⟨m, hm⟩ := (hlim.eventually (Iio_mem_nhds hlt)).exists
  refine ⟨m, ?_⟩
  have hpos : 0 < δ ^ m := pow_pos hδ0 m
  have hmul := mul_le_mul_of_nonneg_left hm.le hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  linarith

/-- Armijo decrease inequality at `Optimization.lbfgsArmijoExp`. -/
theorem lbfgsArmijoExp_spec {f : E → ℝ} {g : E → E} {δ μ : ℝ} {x d : E}
    (h : ∃ m : ℕ, f (x + δ ^ m • d) ≤ f x + μ * δ ^ m * ⟪g x, d⟫) :
    f (x + δ ^ (lbfgsArmijoExp f g δ μ x d) • d) ≤
      f x + μ * δ ^ (lbfgsArmijoExp f g δ μ x d) * ⟪g x, d⟫ := by
  classical
  simp only [lbfgsArmijoExp_def, h, ↓reduceDIte]
  exact Nat.find_spec h

/-- Minimality of `Optimization.lbfgsArmijoExp`. -/
theorem lbfgsArmijoExp_min {f : E → ℝ} {g : E → E} {δ μ : ℝ} {x d : E} {m : ℕ}
    (hm : m < lbfgsArmijoExp f g δ μ x d) :
    f x + μ * δ ^ m * ⟪g x, d⟫ < f (x + δ ^ m • d) := by
  classical
  by_cases h : ∃ k : ℕ, f (x + δ ^ k • d) ≤ f x + μ * δ ^ k * ⟪g x, d⟫
  · simp only [lbfgsArmijoExp_def, h, ↓reduceDIte] at hm
    exact not_le.1 (Nat.find_min h hm)
  · simp only [lbfgsArmijoExp_def, h, ↓reduceDIte] at hm
    exact absurd hm (Nat.not_lt_zero m)

/-- Canonical sliding-window state `(x_k, pairs_k)` for modified L-BFGS with memory size `mem`,
keeping at most the `mem` most recent `(x_{j+1} - x_j, g (x_{j+1}) - g (x_j))` curvature pairs. -/
noncomputable def modifiedLbfgsState (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) : ℕ → E × List (E × E)
  | 0 => (x₀, [])
  | k + 1 =>
      let st := modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k
      let Qk := guardedLbfgsOp Q₀ st.2
      let d := lbfgsSafeguardDir Qk K τ₁ τ₂ (g st.1)
      let xNext := st.1 + ρ ^ lbfgsArmijoExp f g ρ μ st.1 d • d
      (xNext, ((xNext - st.1, g xNext - g st.1) :: st.2).take mem)

/-- Initial state `k = 0` of `Optimization.modifiedLbfgsState`. -/
@[simp, grind =]
theorem modifiedLbfgsState_zero (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) :
    modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ 0 = (x₀, []) := rfl

/-- Step recurrence of `Optimization.modifiedLbfgsState`. -/
theorem modifiedLbfgsState_succ (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) (k : ℕ) :
    modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ (k + 1) =
      let st := modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k
      let Qk := guardedLbfgsOp Q₀ st.2
      let d := lbfgsSafeguardDir Qk K τ₁ τ₂ (g st.1)
      let xNext := st.1 + ρ ^ lbfgsArmijoExp f g ρ μ st.1 d • d
      (xNext, ((xNext - st.1, g xNext - g st.1) :: st.2).take mem) := rfl

/-- Iterate projection `(modifiedLbfgsState ... k).1` of the canonical modified L-BFGS
trajectory. -/
noncomputable def modifiedLbfgsIter (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) (k : ℕ) : E :=
  (modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k).1

/-- Definitional unfolding of `Optimization.modifiedLbfgsIter`. -/
theorem modifiedLbfgsIter_def (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) (k : ℕ) :
    modifiedLbfgsIter f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k =
      (modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k).1 := rfl

/-- Initial iterate `modifiedLbfgsIter ... 0 = x₀`. -/
@[simp, grind =]
theorem modifiedLbfgsIter_zero (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) :
    modifiedLbfgsIter f g Q₀ mem K τ₁ τ₂ ρ μ x₀ 0 = x₀ := rfl

/-- Step recurrence of `Optimization.modifiedLbfgsIter`. -/
theorem modifiedLbfgsIter_succ (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) (k : ℕ) :
    let st := modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k
    let d := lbfgsSafeguardDir (guardedLbfgsOp Q₀ st.2) K τ₁ τ₂ (g st.1)
    modifiedLbfgsIter f g Q₀ mem K τ₁ τ₂ ρ μ x₀ (k + 1) =
      st.1 + ρ ^ lbfgsArmijoExp f g ρ μ st.1 d • d := rfl

/-- The stored curvature history in `Optimization.modifiedLbfgsState` never exceeds `mem` pairs. -/
theorem modifiedLbfgsState_pairs_length_le (f : E → ℝ) (g : E → E) (Q₀ : E →L[ℝ] E) (mem : ℕ)
    (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) (k : ℕ) :
    (modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k).2.length ≤ mem := by
  cases k with
  | zero => simp
  | succ k => simp [modifiedLbfgsState_succ, List.length_take]

end SafeguardDirection

section HilbertTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Predicate characterizing a safeguarded modified L-BFGS trajectory `(x, Q)` for objective `f`
and gradient `g`: every `Q k` is self-adjoint positive semidefinite, and each step moves from `x k`
along `lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))` with Armijo backtracking exponent
`lbfgsArmijoExp f g ρ μ (x k) d`. -/
def IsModifiedLbfgsSeq (f : E → ℝ) (g : E → E) (K τ₁ τ₂ ρ μ : ℝ)
    (x : ℕ → E) (Q : ℕ → E →L[ℝ] E) : Prop :=
  (∀ k, IsSelfAdjoint (Q k) ∧ ∀ v, 0 ≤ ⟪v, Q k v⟫) ∧
    ∀ k, let d := lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))
         x (k + 1) = x k + ρ ^ lbfgsArmijoExp f g ρ μ (x k) d • d

/-- Definitional unfolding of `Optimization.IsModifiedLbfgsSeq`. -/
theorem isModifiedLbfgsSeq_def (f : E → ℝ) (g : E → E) (K τ₁ τ₂ ρ μ : ℝ)
    (x : ℕ → E) (Q : ℕ → E →L[ℝ] E) :
    IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q =
      ((∀ k, IsSelfAdjoint (Q k) ∧ ∀ v, 0 ≤ ⟪v, Q k v⟫) ∧
        ∀ k, let d := lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))
             x (k + 1) = x k + ρ ^ lbfgsArmijoExp f g ρ μ (x k) d • d) := rfl

/-- Characterization of `Optimization.IsModifiedLbfgsSeq`. -/
@[simp, grind =]
theorem isModifiedLbfgsSeq_iff {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E} :
    IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q ↔
      (∀ k, IsSelfAdjoint (Q k) ∧ ∀ v, 0 ≤ ⟪v, Q k v⟫) ∧
        ∀ k, let d := lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))
             x (k + 1) = x k + ρ ^ lbfgsArmijoExp f g ρ μ (x k) d • d := Iff.rfl

/-- The canonical sliding-window trajectory `Optimization.modifiedLbfgsIter` satisfies
`Optimization.IsModifiedLbfgsSeq` whenever the seed operator `Q₀` is self-adjoint PSD. -/
theorem isModifiedLbfgsSeq_modifiedLbfgsIter (f : E → ℝ) (g : E → E) {Q₀ : E →L[ℝ] E}
    (hQ₀_sa : IsSelfAdjoint Q₀) (hQ₀_nn : ∀ v, 0 ≤ ⟪v, Q₀ v⟫) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ)
    (x₀ : E) :
    IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ
      (modifiedLbfgsIter f g Q₀ mem K τ₁ τ₂ ρ μ x₀)
      (fun k ↦ guardedLbfgsOp Q₀ (modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k).2) :=
  ⟨fun _ ↦ ⟨isSelfAdjoint_guardedLbfgsOp hQ₀_sa _, inner_guardedLbfgsOp_nonneg hQ₀_nn _⟩,
    fun _ ↦ rfl⟩

/-- When `Q₀` is SPD, every inverse Hessian approximation along `Optimization.modifiedLbfgsState`
is SPD. -/
theorem isSPD_guardedLbfgsOp_modifiedLbfgsState (f : E → ℝ) (g : E → E) {Q₀ : E →L[ℝ] E}
    (hQ₀ : IsSPD Q₀) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (x₀ : E) (k : ℕ) :
    IsSPD (guardedLbfgsOp Q₀ (modifiedLbfgsState f g Q₀ mem K τ₁ τ₂ ρ μ x₀ k).2) :=
  isSPD_guardedLbfgsOp hQ₀ _

/-- Exact Armijo sufficient-decrease inequality at a nonstationary iterate `g (x k) ≠ 0` along
any `Optimization.IsModifiedLbfgsSeq`. -/
theorem armijo_spec_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E} {k : ℕ}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hk : HasGradientAt f (g (x k)) (x k))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ1 : μ < 1) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hgk : g (x k) ≠ 0) :
    let d := lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))
    f (x (k + 1)) ≤ f (x k) + μ * ρ ^ lbfgsArmijoExp f g ρ μ (x k) d * ⟪g (x k), d⟫ := by
  dsimp only
  set d := lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))
  have hdesc := inner_lbfgsSafeguardDir_lt_zero (K := K) hτ₁ hτ₂ (hseq.1 k).2 hgk
  have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp hk
  have harm := lbfgsArmijoExp_spec (exists_lbfgsArmijo hfd hρ0 hρ1 hμ1 hdesc)
  simpa [hseq.2 k] using harm

/-- Strict objective decrease `f (x (k + 1)) < f (x k)` at any nonstationary iterate along
`Optimization.IsModifiedLbfgsSeq`. -/
theorem armijo_lt_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E} {k : ℕ}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hk : HasGradientAt f (g (x k)) (x k))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hgk : g (x k) ≠ 0) :
    f (x (k + 1)) < f (x k) := by
  have harm := armijo_spec_of_isModifiedLbfgsSeq hseq hk hρ0 hρ1 hμ1 hτ₁ hτ₂ hgk
  dsimp only at harm
  have hdesc := inner_lbfgsSafeguardDir_lt_zero (K := K) hτ₁ hτ₂ (hseq.1 k).2 hgk
  have hpow : 0 <
      ρ ^ lbfgsArmijoExp f g ρ μ (x k) (lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))) :=
    pow_pos hρ0 _
  have hprod :
      μ * ρ ^ lbfgsArmijoExp f g ρ μ (x k) (lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))) *
          ⟪g (x k), lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))⟫ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hμ0 hpow) hdesc
  linarith

/-- One-step nonincrease `f (x (k + 1)) ≤ f (x k)` along `Optimization.IsModifiedLbfgsSeq`,
holding unconditionally whether `g (x k)` vanishes or not. -/
theorem f_succ_le_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E} {k : ℕ}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hk : HasGradientAt f (g (x k)) (x k))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂) :
    f (x (k + 1)) ≤ f (x k) := by
  by_cases hgk : g (x k) = 0
  · have hx1 : x (k + 1) = x k := by
      have hstep := hseq.2 k
      dsimp only at hstep
      rw [hgk, lbfgsSafeguardDir_zero, smul_zero, add_zero] at hstep
      exact hstep
    rw [hx1]
  · have harm := armijo_spec_of_isModifiedLbfgsSeq hseq hk hρ0 hρ1 hμ1 hτ₁ hτ₂ hgk
    have hdesc := inner_lbfgsSafeguardDir_lt_zero (K := K) hτ₁ hτ₂ (hseq.1 k).2 hgk
    have hnn : 0 ≤
        μ * ρ ^ lbfgsArmijoExp f g ρ μ (x k) (lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))) :=
      mul_nonneg hμ0 (pow_pos hρ0 _).le
    nlinarith

/-- Objective monotonicity `Antitone (fun k ↦ f (x k))` along `Optimization.IsModifiedLbfgsSeq`. -/
theorem antitone_comp_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hg : ∀ k, HasGradientAt f (g (x k)) (x k))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le fun k ↦
    f_succ_le_of_isModifiedLbfgsSeq hseq (hg k) hρ0 hρ1 hμ0 hμ1 hτ₁ hτ₂

/-- Every iterate of `Optimization.IsModifiedLbfgsSeq` remains in the initial sublevel set
`{y : E | f y ≤ f (x 0)}`. -/
theorem mem_sublevel_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hg : ∀ k, HasGradientAt f (g (x k)) (x k))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (k : ℕ) : x k ∈ {y : E | f y ≤ f (x 0)} :=
  antitone_comp_of_isModifiedLbfgsSeq hseq hg hρ0 hρ1 hμ0 hμ1 hτ₁ hτ₂ (Nat.zero_le k)

end HilbertTrajectory

/-! ### Finite-Dimensional Global Convergence Without `C²` Assumptions -/

section FiniteDimensionalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma tendsto_of_antitone_subseq {a : ℕ → ℝ} (ha : Antitone a) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {L : ℝ} (hsub : Tendsto (fun j ↦ a (φ j)) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  have hge : ∀ n : ℕ, L ≤ a n := fun n ↦
    le_of_tendsto hsub ((hφ.eventually_ge_atTop n).mono fun _ hj ↦ ha hj)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := (hsub.eventually (Iio_mem_nhds (lt_add_of_pos_right L hε))).exists
  refine ⟨φ j, fun k hk ↦ ?_⟩
  have h1 : L ≤ a k := hge k
  have h2 : a k ≤ a (φ j) := ha hk
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- Under sublevel compactness, any `Optimization.IsModifiedLbfgsSeq` stays in `{y | f y ≤ f (x 0)}`
and admits a convergent subsequence to an accumulation point in the sublevel set. -/
theorem exists_subseq_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hg : ∀ k, HasGradientAt f (g (x k)) (x k))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hcomp : IsCompact {y : E | f y ≤ f (x 0)}) :
    ∃ xHat ∈ {y : E | f y ≤ f (x 0)},
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xHat) :=
  hcomp.tendsto_subseq fun k ↦
    mem_sublevel_of_isModifiedLbfgsSeq hseq hg hρ0 hρ1 hμ0 hμ1 hτ₁ hτ₂ k

/-- **Stationarity of every accumulation point** of `Optimization.IsModifiedLbfgsSeq` without `C²`,
convexity, or global Lipschitz-gradient assumptions: assuming `0 < τ₁`, `0 ≤ τ₂`, `0 < ρ < 1`,
`0 < μ < 1`, `∀ y, HasGradientAt f (g y) y`, and `Continuous g`, every accumulation point `xHat`
of `x` satisfies `g xHat = 0`. -/
theorem grad_eq_zero_of_subseq_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hg : ∀ y, HasGradientAt f (g y) y)
    (hg_cont : Continuous g) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {xHat : E}
    (hx : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xHat)) :
    g xHat = 0 := by
  let d : ℕ → E := fun k ↦ lbfgsSafeguardDir (Q k) K τ₁ τ₂ (g (x k))
  let m : ℕ → ℕ := fun k ↦ lbfgsArmijoExp f g ρ μ (x k) (d k)
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hg y).hasFDerivAt.continuousAt
  have hf_antitone : Antitone (fun k ↦ f (x k)) :=
    antitone_comp_of_isModifiedLbfgsSeq hseq (fun k ↦ hg (x k)) hρ0 hρ1 hμ0.le hμ1 hτ₁ hτ₂
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xHat)) :=
    tendsto_of_antitone_subseq hf_antitone hφ ((hf_cont.tendsto xHat).comp hx)
  by_contra hg_ne
  have hg_lim : Tendsto (fun j ↦ g (x (φ j))) atTop (𝓝 (g xHat)) :=
    (hg_cont.tendsto xHat).comp hx
  obtain ⟨J₀, hJ₀⟩ :=
    eventually_atTop.1 (hg_lim.norm.eventually (Iic_mem_nhds (lt_add_one ‖g xHat‖)))
  let M₂ : ℝ := max K (τ₁ * (‖g xHat‖ + 1) ^ (1 + τ₂))
  let φ₁ : ℕ → ℕ := fun j ↦ φ (j + J₀)
  have hφ₁ : Tendsto φ₁ atTop atTop := hφ.comp (tendsto_add_atTop_nat J₀)
  have hx₁ : Tendsto (fun j ↦ x (φ₁ j)) atTop (𝓝 xHat) :=
    hx.comp (tendsto_add_atTop_nat J₀)
  have hd_mem : ∀ j : ℕ, d (φ₁ j) ∈ Metric.closedBall (0 : E) M₂ := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hgn_le : ‖g (x (φ₁ j))‖ ≤ ‖g xHat‖ + 1 := hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
    have hrpow : ‖g (x (φ₁ j))‖ ^ (1 + τ₂) ≤ (‖g xHat‖ + 1) ^ (1 + τ₂) :=
      Real.rpow_le_rpow (norm_nonneg _) hgn_le (by linarith)
    exact (norm_lbfgsSafeguardDir_le hτ₁.le hτ₂ (g (x (φ₁ j)))).trans
      (max_le_max le_rfl (mul_le_mul_of_nonneg_left hrpow hτ₁.le))
  obtain ⟨dHat, _, ψ, hψ, hd_lim⟩ := (isCompact_closedBall (0 : E) M₂).tendsto_subseq hd_mem
  let θ : ℕ → ℕ := φ₁ ∘ ψ
  have hθ : Tendsto θ atTop atTop := hφ₁.comp hψ.tendsto_atTop
  have hα_mem : ∀ i : ℕ, ρ ^ m (θ i) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨(pow_pos hρ0 _).le, pow_le_one₀ hρ0.le hρ1.le⟩
  obtain ⟨αHat, hα_Icc, χ, hχ, hα_lim⟩ := isCompact_Icc.tendsto_subseq hα_mem
  let κ : ℕ → ℕ := θ ∘ χ
  have hκ : Tendsto κ atTop atTop := hθ.comp hχ.tendsto_atTop
  have hx_κ : Tendsto (fun n ↦ x (κ n)) atTop (𝓝 xHat) :=
    (hx₁.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop
  have hg_κ : Tendsto (fun n ↦ g (x (κ n))) atTop (𝓝 (g xHat)) :=
    (hg_cont.tendsto xHat).comp hx_κ
  have hd_κ : Tendsto (fun n ↦ d (κ n)) atTop (𝓝 dHat) := hd_lim.comp hχ.tendsto_atTop
  have hinner_neg : ⟪g xHat, dHat⟫ ≤ -(τ₁ * ‖g xHat‖ ^ (2 + τ₂)) := by
    have h1 : Tendsto (fun n ↦ ⟪g (x (κ n)), d (κ n)⟫) atTop (𝓝 ⟪g xHat, dHat⟫) :=
      hg_κ.inner hd_κ
    have h2 : Tendsto (fun n ↦ -(τ₁ * ‖g (x (κ n))‖ ^ (2 + τ₂))) atTop
        (𝓝 (-(τ₁ * ‖g xHat‖ ^ (2 + τ₂)))) :=
      (((hg_κ.norm.rpow_const (Or.inr (by linarith))).const_mul τ₁).neg)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦
      inner_lbfgsSafeguardDir_le (K := K) (τ₁ := τ₁) hτ₂ (hseq.1 (κ n)).2 (g (x (κ n)))
  have hinner_lt : ⟪g xHat, dHat⟫ < 0 := by
    have hpos : 0 < τ₁ * ‖g xHat‖ ^ (2 + τ₂) :=
      mul_pos hτ₁ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg_ne) _)
    linarith
  have hg_ne_ev : ∀ᶠ n in atTop, g (x (κ n)) ≠ 0 :=
    hg_κ.eventually (isOpen_ne.mem_nhds hg_ne)
  rcases hα_Icc.1.eq_or_lt with hα0 | hα_pos
  · have hm_pos : ∀ᶠ n in atTop, 1 ≤ m (κ n) := by
      have hlt1 : ∀ᶠ n in atTop, ρ ^ m (κ n) < 1 := by
        rw [← hα0] at hα_lim; exact hα_lim.eventually (Iio_mem_nhds one_pos)
      refine hlt1.mono fun n hn ↦ ?_
      by_contra h0
      have hm0 : m (κ n) = 0 := Nat.eq_zero_of_not_pos (by omega)
      rw [hm0, pow_zero] at hn
      exact lt_irrefl 1 hn
    have hdesc_ev : ∀ᶠ n in atTop, ⟪g (x (κ n)), d (κ n)⟫ < 0 :=
      hg_ne_ev.mono fun n hgn ↦
        inner_lbfgsSafeguardDir_lt_zero (K := K) hτ₁ hτ₂ (hseq.1 (κ n)).2 hgn
    have hex_t : ∀ᶠ n in atTop, ∃ t ∈ Set.Ioo (0 : ℝ) (ρ ^ (m (κ n) - 1)),
        μ * ⟪g (x (κ n)), d (κ n)⟫ < ⟪g (x (κ n) + t • d (κ n)), d (κ n)⟫ := by
      filter_upwards [hm_pos, hdesc_ev] with n hmn hdesc
      set m' := m (κ n) - 1
      have hm_lt : m' < m (κ n) := Nat.sub_lt hmn zero_lt_one
      have harm := lbfgsArmijoExp_min (f := f) (g := g) (δ := ρ) (μ := μ)
        (x := x (κ n)) (d := d (κ n)) hm_lt
      let φn : ℝ → ℝ := fun t ↦ f (x (κ n) + t • d (κ n))
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (ρ ^ m'),
          HasDerivAt φn ⟪g (x (κ n) + t • d (κ n)), d (κ n)⟫ t := fun t _ ↦ by
        have hpath : HasDerivAt (fun s : ℝ ↦ x (κ n) + s • d (κ n)) (d (κ n)) t := by
          simpa using ((hasDerivAt_id t).smul_const (d (κ n))).const_add (x (κ n))
        have hfd : HasFDerivAt f (innerSL ℝ (g (x (κ n) + t • d (κ n))))
            (x (κ n) + t • d (κ n)) :=
          hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg (x (κ n) + t • d (κ n)))
        simpa [φn, Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt t hpath
      have hmvt := exists_hasDerivAt_eq_slope φn
        (fun t ↦ ⟪g (x (κ n) + t • d (κ n)), d (κ n)⟫) (pow_pos hρ0 m')
        (hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
        (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
      obtain ⟨t, ht_mem, ht_eq⟩ := hmvt
      refine ⟨t, ht_mem, ?_⟩
      have hh : 0 < ρ ^ m' := pow_pos hρ0 m'
      have hnum : μ * ρ ^ m' * ⟪g (x (κ n)), d (κ n)⟫ < φn (ρ ^ m') - φn 0 := by
        simpa [φn] using sub_lt_sub_right harm (f (x (κ n)))
      have hdiv : μ * ⟪g (x (κ n)), d (κ n)⟫ < (φn (ρ ^ m') - φn 0) / (ρ ^ m' - 0) := by
        rw [sub_zero, lt_div_iff₀ hh]; linarith
      rw [ht_eq]
      exact hdiv
    classical
    let tSeq : ℕ → ℝ := fun n ↦
      if h : ∃ t ∈ Set.Ioo (0 : ℝ) (ρ ^ (m (κ n) - 1)),
          μ * ⟪g (x (κ n)), d (κ n)⟫ < ⟪g (x (κ n) + t • d (κ n)), d (κ n)⟫
      then Classical.choose h else 0
    have ht_spec : ∀ᶠ n in atTop,
        0 < tSeq n ∧ tSeq n < ρ ^ (m (κ n) - 1) ∧
          μ * ⟪g (x (κ n)), d (κ n)⟫ < ⟪g (x (κ n) + tSeq n • d (κ n)), d (κ n)⟫ :=
      hex_t.mono fun n hn ↦ by
        dsimp only [tSeq]
        split_ifs
        have hch := Classical.choose_spec hn
        exact ⟨hch.1.1, hch.1.2, hch.2⟩
    have hpow_prev : Tendsto (fun n ↦ ρ ^ (m (κ n) - 1)) atTop (𝓝 0) := by
      have hdiv_tend : Tendsto (fun n ↦ ρ ^ m (κ n) / ρ) atTop (𝓝 0) := by
        rw [← hα0] at hα_lim
        simpa [κ, zero_div] using hα_lim.div_const ρ
      refine hdiv_tend.congr' (hm_pos.mono fun n hmn ↦ ?_)
      dsimp only
      have hpow_split : ρ ^ m (κ n) = ρ ^ (m (κ n) - 1) * ρ := by
        conv_lhs => rw [← Nat.sub_add_cancel hmn, pow_succ]
      rw [hpow_split, mul_div_cancel_right₀ _ hρ0.ne']
    have ht_tend : Tendsto tSeq atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_prev
        (ht_spec.mono fun _ h ↦ h.1.le) (ht_spec.mono fun _ h ↦ h.2.1.le)
    have hxg_tend : Tendsto (fun n ↦ g (x (κ n) + tSeq n • d (κ n))) atTop (𝓝 (g xHat)) := by
      have hx_pert : Tendsto (fun n ↦ x (κ n) + tSeq n • d (κ n)) atTop (𝓝 xHat) := by
        simpa using hx_κ.add (ht_tend.smul hd_κ)
      exact (hg_cont.tendsto xHat).comp hx_pert
    have hlim_le : μ * ⟪g xHat, dHat⟫ ≤ ⟪g xHat, dHat⟫ :=
      le_of_tendsto_of_tendsto ((hg_κ.inner hd_κ).const_mul μ) (hxg_tend.inner hd_κ)
        (ht_spec.mono fun _ h ↦ h.2.2.le)
    nlinarith
  · have harm_ev : ∀ᶠ n in atTop,
        f (x (κ n + 1)) - f (x (κ n)) ≤ μ * ρ ^ m (κ n) * ⟪g (x (κ n)), d (κ n)⟫ :=
      hg_ne_ev.mono fun n hgn ↦ by
        have h := armijo_spec_of_isModifiedLbfgsSeq hseq (hg (x (κ n))) hρ0 hρ1 hμ1 hτ₁ hτ₂ hgn
        dsimp only at h
        change f (x (κ n + 1)) ≤ f (x (κ n)) + μ * ρ ^ m (κ n) * ⟪g (x (κ n)), d (κ n)⟫ at h
        linarith
    have hκ_succ : Tendsto (fun n ↦ κ n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_succ (κ n)) hκ
    have hlhs : Tendsto (fun n ↦ f (x (κ n + 1)) - f (x (κ n))) atTop (𝓝 0) := by
      simpa [sub_self] using (hf_lim.comp hκ_succ).sub (hf_lim.comp hκ)
    have hrhs : Tendsto (fun n ↦ μ * ρ ^ m (κ n) * ⟪g (x (κ n)), d (κ n)⟫) atTop
        (𝓝 (μ * αHat * ⟪g xHat, dHat⟫)) :=
      ((hα_lim.const_mul μ).mul (hg_κ.inner hd_κ))
    have hle : 0 ≤ μ * αHat * ⟪g xHat, dHat⟫ :=
      le_of_tendsto_of_tendsto hlhs hrhs harm_ev
    have hneg : μ * αHat * ⟪g xHat, dHat⟫ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hμ0 hα_pos) hinner_lt
    linarith

/-- For a globally convex objective `f`, every accumulation point `xHat` of
`Optimization.IsModifiedLbfgsSeq` is a global minimizer of `f`. -/
theorem isMinOn_of_subseq_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hf_conv : ConvexOn ℝ Set.univ f)
    (hg : ∀ y, HasGradientAt f (g y) y) (hg_cont : Continuous g)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {xHat : E}
    (hx : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xHat)) :
    IsMinOn f Set.univ xHat :=
  (isMinOn_iff_gradient_eq_zero_of_convexOn hf_conv hg xHat).mpr
    (grad_eq_zero_of_subseq_isModifiedLbfgsSeq hseq hg hg_cont hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1 hφ hx)

/-- **Full gradient-norm convergence** `‖g (x k)‖ → 0` under sublevel compactness, without `C²`
or convexity assumptions. -/
theorem tendsto_grad_norm_zero_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hg : ∀ y, HasGradientAt f (g y) y)
    (hg_cont : Continuous g) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hcomp : IsCompact {y : E | f y ≤ f (x 0)}) :
    Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hinf : ∀ N : ℕ, ∃ k > N, ε ≤ ‖g (x k)‖ := fun N ↦ by
    obtain ⟨k, hk, hge⟩ := hnot (N + 1)
    refine ⟨k, by omega, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hge
  obtain ⟨φ, hφ, hge⟩ := Nat.exists_strictMono_subsequence hinf
  have hmem : ∀ j : ℕ, x (φ j) ∈ {y : E | f y ≤ f (x 0)} := fun j ↦
    mem_sublevel_of_isModifiedLbfgsSeq hseq (fun k ↦ hg (x k)) hρ0 hρ1 hμ0.le hμ1 hτ₁ hτ₂ (φ j)
  obtain ⟨xHat, _, ψ, hψ, hx_lim⟩ := hcomp.tendsto_subseq hmem
  have hg0 : g xHat = 0 :=
    grad_eq_zero_of_subseq_isModifiedLbfgsSeq hseq hg hg_cont hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1
      (hφ.comp hψ).tendsto_atTop hx_lim
  have hg_norm : Tendsto (fun i ↦ ‖g (x (φ (ψ i)))‖) atTop (𝓝 0) := by
    simpa [hg0] using ((hg_cont.tendsto xHat).comp hx_lim).norm
  obtain ⟨i, hi⟩ := (hg_norm.eventually (Iio_mem_nhds hε)).exists
  exact (lt_irrefl ε) ((hge (ψ i)).trans_lt hi)

/-- **Global objective convergence for convex objectives with compact initial sublevel**:
`x` admits a global minimizer `xStar` such that `f (x k) → f xStar`. -/
theorem tendsto_obj_of_convexOn_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E} {K τ₁ τ₂ ρ μ : ℝ}
    {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hf_conv : ConvexOn ℝ Set.univ f)
    (hg : ∀ y, HasGradientAt f (g y) y) (hg_cont : Continuous g)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hcomp : IsCompact {y : E | f y ≤ f (x 0)}) :
    ∃ xStar : E, IsMinOn f Set.univ xStar ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) := by
  obtain ⟨xHat, _, φ, hφ, hx_lim⟩ := exists_subseq_of_isModifiedLbfgsSeq hseq
    (fun k ↦ hg (x k)) hρ0 hρ1 hμ0.le hμ1 hτ₁ hτ₂ hcomp
  have hmin : IsMinOn f Set.univ xHat :=
    isMinOn_of_subseq_isModifiedLbfgsSeq hseq hf_conv hg hg_cont hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1
      hφ.tendsto_atTop hx_lim
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hg y).hasFDerivAt.continuousAt
  have hf_antitone : Antitone (fun k ↦ f (x k)) :=
    antitone_comp_of_isModifiedLbfgsSeq hseq (fun k ↦ hg (x k)) hρ0 hρ1 hμ0.le hμ1 hτ₁ hτ₂
  exact ⟨xHat, hmin,
    tendsto_of_antitone_subseq hf_antitone hφ.tendsto_atTop ((hf_cont.tendsto xHat).comp hx_lim)⟩

/-- For any global minimizer `xStar` of a convex objective `f` with compact initial sublevel,
`f (x k) → f xStar`. -/
theorem tendsto_obj_isMinOn_of_convexOn_of_isModifiedLbfgsSeq {f : E → ℝ} {g : E → E}
    {K τ₁ τ₂ ρ μ : ℝ} {x : ℕ → E} {Q : ℕ → E →L[ℝ] E}
    (hseq : IsModifiedLbfgsSeq f g K τ₁ τ₂ ρ μ x Q) (hf_conv : ConvexOn ℝ Set.univ f)
    (hg : ∀ y, HasGradientAt f (g y) y) (hg_cont : Continuous g)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hcomp : IsCompact {y : E | f y ≤ f (x 0)})
    {xStar : E} (hxStar : IsMinOn f Set.univ xStar) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) := by
  obtain ⟨xHat, hmin, hlim⟩ := tendsto_obj_of_convexOn_of_isModifiedLbfgsSeq hseq hf_conv hg hg_cont
    hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1 hcomp
  have heq : f xHat = f xStar := le_antisymm (hmin (mem_univ xStar)) (hxStar (mem_univ xHat))
  rwa [← heq]

end FiniteDimensionalConvergence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive `EuclideanSpace ℝ (Fin 2)` anisotropic quadratic witness**:
for `f x = (1 / 2) * (x 0 ^ 2 + 4 * x 1 ^ 2)` with gradient `g x = (x 0, 4 * x 1)`:
1. `f` is `1`-strongly convex with globally continuous gradient `g` and compact sublevels;
2. the active pair `s = (1, 1)`, `y = (1, 4)` satisfies `0 < ⟪y, s⟫` and produces an SPD inverse
   BFGS operator `Q₁ = guardedInvBfgsStepOp Q₀ s y = guardedLbfgsOp Q₀ [(s, y)]` obeying
   the exact secant equation `Q₁ y = s` and `guardedLbfgsTwoLoopApply Q₀ [(s, y)] y = s`;
3. `lbfgsSafeguardDir Q₁ K 1 1 (g y_pt)` at `y_pt = (1, 1)` takes the unsafeguarded quasi-Newton
   branch for `K = 100` and the safeguarded gradient-descent fallback branch for `K = 1`;
4. the sliding-window trajectory `modifiedLbfgsIter` starting at `(1, 1)` satisfies `‖g (x k)‖ → 0`
   and `f (x k) → f 0 = 0`. -/
theorem anisotropic_quadratic_lbfgs_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 4 * x 1 ^ 2)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, 4 * x 1]
    let Q₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ _
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 4]
    let Q₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      guardedLbfgsOp Q₀ [(s, y)]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      modifiedLbfgsIter f g Q₀ 5 100 1 1 (1 / 2) (1 / 4) s
    StrongConvexOn Set.univ 1 f ∧
      (∀ z, HasGradientAt f (g z) z) ∧
      0 < ⟪y, s⟫ ∧
      IsSPD Q₁ ∧
      Q₁ y = s ∧
      guardedLbfgsTwoLoopApply Q₀ [(s, y)] y = s ∧
      lbfgsSafeguardDir Q₁ 100 1 1 (g s) = -(lbfgsBeta 1 1 (g s) • g s + Q₁ (g s)) ∧
      lbfgsSafeguardDir Q₁ 1 1 1 (g s) = -(lbfgsBeta 1 1 (g s) • g s) ∧
      Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f 0)) := by
  intro f g Q₀ s y Q₁ x
  have hg : ∀ z, HasGradientAt f (g z) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2) ((2 * z 0) • p₀) z := by
      convert p₀.hasFDerivAt.mul p₀.hasFDerivAt using 1
      · ext w; simp [p₀, sq]
      · ext v; simp [p₀]; ring
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 4 * w 1 ^ 2) ((8 * z 1) • p₁) z := by
      have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2) ((2 * z 1) • p₁) z := by
        convert p₁.hasFDerivAt.mul p₁.hasFDerivAt using 1
        · ext w; simp [p₁, sq]
        · ext v; simp [p₁]; ring
      convert hp.const_mul 4 using 1
      rw [smul_smul]; ring_nf
    have hsum := (h0.add h1).const_mul (1 / 2 : ℝ)
    convert hsum using 1
    ext v
    simp only [smul_apply, add_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      p₀, p₁, PiLp.proj_apply]
    ring
  have hg_cont : Continuous g := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact continuous_const.mul (PiLp.continuous_apply 2 _ 1)
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, Fin.sum_univ_two]
    have hid :
        a * ((1 / 2 : ℝ) * (u 0 ^ 2 + 4 * u 1 ^ 2)) +
          b * ((1 / 2 : ℝ) * (v 0 ^ 2 + 4 * v 1 ^ 2)) -
          (1 / 2 : ℝ) * a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) -
          (1 / 2 : ℝ) * ((a * u 0 + b * v 0) ^ 2 + 4 * (a * u 1 + b * v 1) ^ 2) =
        (3 / 2 : ℝ) * a * b * (u 1 - v 1) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    have hnn : 0 ≤ (3 / 2 : ℝ) * a * b * (u 1 - v 1) ^ 2 := by positivity
    linarith
  have hys : 0 < ⟪y, s⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, s, y,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hQ₁_spd : IsSPD Q₁ := isSPD_guardedLbfgsOp isSPD_id [(s, y)]
  have hQ₁_sec : Q₁ y = s := guardedLbfgsOp_cons_apply_secant Q₀ hys []
  have h2l_sec : guardedLbfgsTwoLoopApply Q₀ [(s, y)] y = s :=
    guardedLbfgsTwoLoopApply_cons_secant Q₀ hys []
  have hgs_eq : g s = y := by
    ext i; fin_cases i <;> simp [g, s, y]
  have hQ₁gs : Q₁ (g s) = s := by rw [hgs_eq, hQ₁_sec]
  have hgs_norm_sq : ‖g s‖ ^ 2 = 17 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, g, s]
    norm_num
  have hgs_norm : ‖g s‖ = √17 := by
    rw [← Real.sqrt_sq (norm_nonneg (g s)), hgs_norm_sq]
  have hβ : lbfgsBeta 1 1 (g s) = √17 := by
    simp [lbfgsBeta_def, hgs_norm]
  have hd0_norm_sq : ‖-(lbfgsBeta 1 1 (g s) • g s + Q₁ (g s))‖ ^ 2 =
      17 * ‖g s‖ ^ 2 + 2 * √17 * ⟪g s, s⟫ + ‖s‖ ^ 2 := by
    rw [norm_neg, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg (lbfgsBeta_nonneg zero_le_one 1 _),
      hβ, hQ₁gs, real_inner_smul_left, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hgs_s : ⟪g s, s⟫ = 5 := by
    rw [hgs_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, s, y,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hs_norm_sq : ‖s‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two, s]; norm_num
  have hsqrt17_gt4 : (4 : ℝ) < √17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt17_lt5 : √17 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd0_gt1 : 1 < ‖-(lbfgsBeta 1 1 (g s) • g s + Q₁ (g s))‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), Real.lt_sqrt (by norm_num)]
    rw [hd0_norm_sq, hgs_norm_sq, hgs_s, hs_norm_sq]
    nlinarith
  have hd0_lt100 : ‖-(lbfgsBeta 1 1 (g s) • g s + Q₁ (g s))‖ < 100 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by norm_num)]
    rw [hd0_norm_sq, hgs_norm_sq, hgs_s, hs_norm_sq]
    nlinarith
  have hunsaf : lbfgsSafeguardDir Q₁ 100 1 1 (g s) = -(lbfgsBeta 1 1 (g s) • g s + Q₁ (g s)) := by
    dsimp only [lbfgsSafeguardDir_def]
    split_ifs with h
    · rfl
    · exact absurd hd0_lt100 h
  have hsaf : lbfgsSafeguardDir Q₁ 1 1 1 (g s) = -(lbfgsBeta 1 1 (g s) • g s) := by
    dsimp only [lbfgsSafeguardDir_def]
    split_ifs with h
    · exact absurd h hd0_gt1.not_gt
    · rfl
  have hseq : IsModifiedLbfgsSeq f g 100 1 1 (1 / 2) (1 / 4) x
      (fun k ↦ guardedLbfgsOp Q₀
        (modifiedLbfgsState f g Q₀ 5 100 1 1 (1 / 2) (1 / 4) s k).2) :=
    isModifiedLbfgsSeq_modifiedLbfgsIter f g isSPD_id.isSelfAdjoint isSPD_id.inner_nonneg
      5 100 1 1 (1 / 2) (1 / 4) s
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun z ↦ (hg z).hasFDerivAt.continuousAt
  have hcomp : IsCompact {z : EuclideanSpace ℝ (Fin 2) | f z ≤ f s} := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (√(max (2 * f s) 0))).of_isClosed_subset (isClosed_le hf_cont continuous_const) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg z)]
    refine Real.sqrt_le_sqrt (le_max_of_le_left ?_)
    have hnorm : ‖z‖ ^ 2 ≤ 2 * f z := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change z 0 ^ 2 + z 1 ^ 2 ≤ 2 * ((1 / 2 : ℝ) * (z 0 ^ 2 + 4 * z 1 ^ 2))
      nlinarith [sq_nonneg (z 1)]
    change f z ≤ f s at hz
    exact hnorm.trans (by linarith)
  have hgrad_conv : Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) :=
    tendsto_grad_norm_zero_of_isModifiedLbfgsSeq hseq hg hg_cont one_pos zero_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcomp
  have hmin0 : IsMinOn f Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro z _
    change (1 / 2 : ℝ) * (0 ^ 2 + 4 * 0 ^ 2) ≤ (1 / 2 : ℝ) * (z 0 ^ 2 + 4 * z 1 ^ 2)
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hobj_conv : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f 0)) :=
    tendsto_obj_isMinOn_of_convexOn_of_isModifiedLbfgsSeq hseq
      (hf_sc.convexOn (fun _ ↦ by positivity)) hg hg_cont
      one_pos zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcomp hmin0
  exact ⟨hf_sc, hg, hys, hQ₁_spd, hQ₁_sec, h2l_sec, hunsaf, hsaf, hgrad_conv, hobj_conv⟩

/-- **Sharpness counterexample (non-compact sublevel)**: on `ℝ`, `f = Real.exp` satisfies
every regularity and algorithm hypothesis (`HasGradientAt Real.exp (Real.exp y) y`,
`Continuous Real.exp`, `ConvexOn ℝ Set.univ Real.exp`, `IsModifiedLbfgsSeq`) EXCEPT sublevel
compactness; consequently the initial sublevel is non-compact, no stationary point exists, and the
modified L-BFGS sequence has no accumulation point at all. -/
theorem not_isCompact_sublevel_and_no_subseq_exp_witness
    (Q₀ : ℝ →L[ℝ] ℝ) (hQ₀_sa : IsSelfAdjoint Q₀) (hQ₀_nn : ∀ v, 0 ≤ ⟪v, Q₀ v⟫)
    (mem : ℕ) (K : ℝ) {τ₁ τ₂ ρ μ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) (x₀ : ℝ) :
    let x := modifiedLbfgsIter Real.exp Real.exp Q₀ mem K τ₁ τ₂ ρ μ x₀
    IsModifiedLbfgsSeq Real.exp Real.exp K τ₁ τ₂ ρ μ x
      (fun k ↦ guardedLbfgsOp Q₀
        (modifiedLbfgsState Real.exp Real.exp Q₀ mem K τ₁ τ₂ ρ μ x₀ k).2) ∧
      ¬ IsCompact {y : ℝ | Real.exp y ≤ Real.exp x₀} ∧
      (∀ y : ℝ, Real.exp y ≠ 0) ∧
      ¬ ∃ (xHat : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xHat) := by
  intro x
  have hseq := isModifiedLbfgsSeq_modifiedLbfgsIter Real.exp Real.exp hQ₀_sa hQ₀_nn
    mem K τ₁ τ₂ ρ μ x₀
  have hnot_comp : ¬ IsCompact {y : ℝ | Real.exp y ≤ Real.exp x₀} := by
    intro hcomp
    obtain ⟨B, hB⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    have hmem : min x₀ (-|B| - 1) ∈ {y : ℝ | Real.exp y ≤ Real.exp x₀} :=
      Real.exp_le_exp.mpr (min_le_left _ _)
    have hball := hB hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hball
    have hle : min x₀ (-|B| - 1) ≤ -|B| - 1 := min_le_right _ _
    linarith [le_abs_self B, hball.1, hle]
  have hno_sub : ¬ ∃ (xHat : ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xHat) := by
    rintro ⟨xHat, φ, hφ, hlim⟩
    have hg0 : Real.exp xHat = 0 :=
      grad_eq_zero_of_subseq_isModifiedLbfgsSeq hseq
        (fun y ↦ (Real.hasDerivAt_exp y).hasGradientAt') Real.continuous_exp
        hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1 hφ.tendsto_atTop hlim
    exact (Real.exp_pos xHat).ne' hg0
  exact ⟨hseq, hnot_comp, fun y ↦ (Real.exp_pos y).ne', hno_sub⟩

/-- **Sharpness counterexample (`τ₁ = 0` fails descent and stalls at non-stationary points)**:
on `EuclideanSpace ℝ (Fin 2)` with strongly convex quadratic `f x = (1 / 2) * ‖x‖ ^ 2`
(`g x = x`), taking `τ₁ = 0` and `Q k = 0` produces a valid sequence satisfying the Armijo update
with compact sublevels from `x₀ = (1, 0)`, yet `x k = x₀` for all `k` with `g x₀ ≠ 0` and
`¬ Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0)`. -/
theorem stalls_of_zero_tau1_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀
    let Q : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    StrongConvexOn Set.univ 1 f ∧
      (∀ y, HasGradientAt f (g y) y) ∧
      IsCompact {y : EuclideanSpace ℝ (Fin 2) | f y ≤ f x₀} ∧
      IsModifiedLbfgsSeq f g 1 0 1 (1 / 2) (1 / 4) x Q ∧
      Tendsto x atTop (𝓝 x₀) ∧
      g x₀ ≠ 0 ∧
      ¬ Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
  intro f g x₀ x Q
  have hg : ∀ y, HasGradientAt f (g y) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hhalf := hnorm.const_mul (1 / 2 : ℝ)
    convert hhalf using 1
    ext v
    simp [g, innerSL_apply_apply]
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [f, smul_eq_mul, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, Fin.sum_univ_two]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    exact le_of_eq (by ring)
  have hcomp : IsCompact {y : EuclideanSpace ℝ (Fin 2) | f y ≤ f x₀} := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (√(max (2 * f x₀) 0))).of_isClosed_subset
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg y)]
    refine Real.sqrt_le_sqrt (le_max_of_le_left ?_)
    change (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ f x₀ at hy
    linarith
  have hseq : IsModifiedLbfgsSeq f g 1 0 1 (1 / 2) (1 / 4) x Q := by
    refine ⟨fun _ ↦ ⟨IsSelfAdjoint.zero _, fun _ ↦ by simp [Q]⟩, fun k ↦ ?_⟩
    have hd0 : lbfgsSafeguardDir (Q k) 1 0 1 (g (x k)) = 0 := by
      simp [lbfgsSafeguardDir_def, lbfgsBeta_def, Q]
    simp [hd0, x]
  have hx0_ne : g x₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [g, x₀] at hval
  have hnorm_x0 : ‖g x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [g, x₀, Fin.sum_univ_two]
  have hnot_tend : ¬ Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
    intro ht
    have h1 : Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 1) := by
      simp only [x, hnorm_x0]
      exact tendsto_const_nhds
    have hlim : (1 : ℝ) = 0 := tendsto_nhds_unique h1 ht
    norm_num at hlim
  exact ⟨hf_sc, hg, hcomp, hseq, tendsto_const_nhds, hx0_ne, hnot_tend⟩

end Witnesses

end Optimization
