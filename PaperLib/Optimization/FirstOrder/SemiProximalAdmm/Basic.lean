/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Two-Block Semi-Proximal ADMM: Subproblems, Existence, and KKT Optimality

This module develops the foundational structure of the two-block semi-proximal alternating
direction method of multipliers (`spADMM`) for solving the linearly constrained nonsmooth convex
optimization problem `min_{x ∈ X, y ∈ Y} f(x) + g(y)` subject to `A x + B y = c`, where `f` and
`g` are proper, lower semicontinuous convex functionals on real Hilbert spaces, `A : X →L[ℝ] Z`
and `B : Y →L[ℝ] Z` are bounded linear operators, and `S : X →L[ℝ] X`, `T : Y →L[ℝ] Y` are
self-adjoint proximal operators satisfying strict positive definiteness of `S + β A† A` and
`T + β B† B` (Fazel, Pong, Sun, and Tseng, *SIAM J. Matrix Anal. Appl.* 34(3), 946–977, 2013,
Appendix B):

1. **Augmented Lagrangian & KKT Optimality (`Optimization.spAdmmAugLag`,
   `Optimization.IsSpAdmmKKT`)**: augmented Lagrangian `ℒ_β(x, y; z)`, KKT system
   `A x* + B y* = c`, `A† z* ∈ ∂f(x*)`, `B† z* ∈ ∂g(y*)`, saddle-point dominance, and primal
   optimality on `A x + B y = c`.
2. **Semi-Proximal Subproblems, Existence/Uniqueness, and Iteration**: subproblem objectives
   `spAdmmXObj` and `spAdmmYObj`, full equivalence between global subproblem minimality and
   subdifferential optimality on Hilbert spaces, finite-dimensional existence and uniqueness of
   minimizers, canonical step functions `spAdmmStepX`, `spAdmmStepY`, `spAdmmStepZ`,
   `spAdmmStep`, `spAdmmIter`, relational run predicate `IsSpAdmmRun`, and fixed-point KKT
   equivalence.

## Main declarations

- **Augmented Lagrangian & KKT**: `Optimization.spAdmmAugLag`, `Optimization.spAdmmAugLag_def`,
  `Optimization.spAdmmAugLag_of_eq`, `Optimization.IsSpAdmmKKT`, `Optimization.isSpAdmmKKT_def`,
  `Optimization.isSpAdmmKKT_iff`, `Optimization.IsSpAdmmKKT.add_le_of_eq`,
  `Optimization.IsSpAdmmKKT.le_spAdmmAugLag`.
- **Subproblems & iteration**: `Optimization.spAdmmXObj`, `Optimization.spAdmmXObj_def`,
  `Optimization.spAdmmYObj`, `Optimization.spAdmmYObj_def`,
  `Optimization.spAdmmYObj_eq_spAdmmXObj`,
  `Optimization.isMinOn_spAdmmXObj_iff_mem_subdifferential`,
  `Optimization.isMinOn_spAdmmYObj_iff_mem_subdifferential`,
  `Optimization.existsUnique_isMinOn_spAdmmXObj`,
  `Optimization.existsUnique_isMinOn_spAdmmYObj`, `Optimization.spAdmmStepX`,
  `Optimization.spAdmmStepX_def`, `Optimization.spAdmmStepY`, `Optimization.spAdmmStepY_def`,
  `Optimization.spAdmmStepY_eq_spAdmmStepX`, `Optimization.spAdmmStepZ`,
  `Optimization.spAdmmStepZ_def`, `Optimization.spAdmmStep`, `Optimization.spAdmmStep_def`,
  `Optimization.spAdmmIter`, `Optimization.spAdmmIter_def`, `Optimization.spAdmmIter_zero`,
  `Optimization.spAdmmIter_succ`, `Optimization.isMinOn_spAdmmStepX`,
  `Optimization.mem_subdifferential_spAdmmStepX`, `Optimization.eq_spAdmmStepX_iff_isMinOn`,
  `Optimization.eq_spAdmmStepX_iff_mem_subdifferential`, `Optimization.isMinOn_spAdmmStepY`,
  `Optimization.mem_subdifferential_spAdmmStepY`, `Optimization.eq_spAdmmStepY_iff_isMinOn`,
  `Optimization.eq_spAdmmStepY_iff_mem_subdifferential`,
  `Optimization.spAdmmStep_eq_self_iff_isSpAdmmKKT`, `Optimization.IsSpAdmmRun`,
  `Optimization.isSpAdmmRun_def`, `Optimization.isSpAdmmRun_iff`,
  `Optimization.isSpAdmmRun_spAdmmIter`, `Optimization.IsSpAdmmRun.eq_spAdmmIter`.

## References

* Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun, *A double iteratively reweighted algorithm for
  solving group sparse nonconvex optimization models*, arXiv:2511.19163 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Optimization

/-! ### 1. Augmented Lagrangian and KKT optimality -/

section AugLagKKT

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Augmented Lagrangian `ℒ_β(x, y; z)` for the two-block linearly constrained problem
`min_{x, y} f(x) + g(y)` subject to `A x + B y = c`. -/
def spAdmmAugLag (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β : ℝ) (x : X) (y : Y) (z : Z) : EReal :=
  f x + g y + (((-⟪z, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2) : ℝ) : EReal)

/-- Definitional unfolding of `spAdmmAugLag`. -/
theorem spAdmmAugLag_def (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β : ℝ) (x : X) (y : Y) (z : Z) :
    spAdmmAugLag f g A B c β x y z =
      f x + g y + (((-⟪z, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2) : ℝ) : EReal) :=
  rfl

/-- On primal-feasible pairs `A x + B y = c`, `spAdmmAugLag` reduces to `f x + g y`. -/
@[simp, grind =]
theorem spAdmmAugLag_of_eq (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β : ℝ) {x : X} {y : Y} (hfeas : A x + B y = c) (z : Z) :
    spAdmmAugLag f g A B c β x y z = f x + g y := by
  simp [spAdmmAugLag_def, sub_eq_zero.mpr hfeas]

/-- KKT optimality system for two-block semi-proximal ADMM:
`A x* + B y* = c`, `A† z* ∈ ∂f(x*)`, and `B† z* ∈ ∂g(y*)`. -/
def IsSpAdmmKKT [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (xStar : X) (yStar : Y) (zStar : Z) : Prop :=
  A xStar + B yStar = c ∧
    A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ X) f xStar ∧
    B.adjoint zStar ∈ TauCeti.subdifferential (innerₗ Y) g yStar

/-- Definitional unfolding of `IsSpAdmmKKT`. -/
theorem isSpAdmmKKT_def [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (xStar : X) (yStar : Y) (zStar : Z) :
    IsSpAdmmKKT f g A B c xStar yStar zStar ↔
      A xStar + B yStar = c ∧
        A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ X) f xStar ∧
        B.adjoint zStar ∈ TauCeti.subdifferential (innerₗ Y) g yStar :=
  Iff.rfl

/-- Simp characterization of `IsSpAdmmKKT`. -/
@[simp, grind =]
theorem isSpAdmmKKT_iff [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z}
    {xStar : X} {yStar : Y} {zStar : Z} :
    IsSpAdmmKKT f g A B c xStar yStar zStar ↔
      A xStar + B yStar = c ∧
        A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ X) f xStar ∧
        B.adjoint zStar ∈ TauCeti.subdifferential (innerₗ Y) g yStar :=
  Iff.rfl

/-- Augmented-Lagrangian saddle-point lower bound at a KKT triple `(xStar, yStar, zStar)` for
any `β ≥ 0`. -/
theorem IsSpAdmmKKT.le_spAdmmAugLag [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z}
    {xStar : X} {yStar : Y} {zStar : Z}
    (hkkt : IsSpAdmmKKT f g A B c xStar yStar zStar)
    {β : ℝ} (hβ : 0 ≤ β) (x : X) (y : Y) :
    f xStar + g yStar ≤ spAdmmAugLag f g A B c β x y zStar := by
  obtain ⟨hfeas, hsubf, hsubg⟩ := hkkt
  have hfx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hsubf
  have hfx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hsubf
  have hgy_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hsubg
  have hgy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hsubg
  rw [spAdmmAugLag_def]
  induction hfx : f x using EReal.rec with
  | bot => exact (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hsubf x hfx).elim
  | top =>
    have hgy_ne_bot : g y ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ Y) hsubg y
    rw [EReal.top_add_of_ne_bot hgy_ne_bot, EReal.top_add_coe]; exact le_top
  | coe fxr =>
    induction hgy : g y using EReal.rec with
    | bot => exact (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ Y) hsubg y hgy).elim
    | top => rw [EReal.coe_add_top, EReal.top_add_coe]; exact le_top
    | coe gyr =>
      have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ X) hsubf x
      have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ Y) hsubg y
      have hfxS : f xStar = ((f xStar).toReal : EReal) := (EReal.coe_toReal hfx_top hfx_bot).symm
      have hgyS : g yStar = ((g yStar).toReal : EReal) := (EReal.coe_toReal hgy_top hgy_bot).symm
      rw [hfxS, hfx, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [hgyS, hgy, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      rw [hfxS, hgyS, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hadj : ⟪x - xStar, A.adjoint zStar⟫_ℝ + ⟪y - yStar, B.adjoint zStar⟫_ℝ =
          ⟪zStar, A x + B y - c⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm zStar (A (x - xStar)), real_inner_comm zStar (B (y - yStar)),
          ← inner_add_right, map_sub, map_sub,
          show (A x - A xStar) + (B y - B yStar) = A x + B y - (A xStar + B yStar) by abel, hfeas]
      have hpen : 0 ≤ (β / 2) * ‖A x + B y - c‖ ^ 2 := by positivity
      linarith

/-- **Primal optimality from KKT**: any KKT point `(xStar, yStar, zStar)` minimizes `f x + g y`
over all primal-feasible pairs `A x + B y = c`. -/
theorem IsSpAdmmKKT.add_le_of_eq [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z}
    {xStar : X} {yStar : Y} {zStar : Z}
    (hkkt : IsSpAdmmKKT f g A B c xStar yStar zStar)
    {x : X} {y : Y} (hfeas : A x + B y = c) :
    f xStar + g yStar ≤ f x + g y := by
  simpa only [spAdmmAugLag_of_eq f g A B c 0 hfeas zStar] using
    hkkt.le_spAdmmAugLag le_rfl x y

end AugLagKKT

/-! ### 2. Semi-proximal subproblems, existence/uniqueness, and KKT fixed-point equivalence -/

section Subproblems

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Semi-proximal `x`-subproblem objective
`f x - ⟪z, A x + B y - c⟫ + (β / 2) ‖A x + B y - c‖² + (1 / 2) ⟪x - xPrev, S (x - xPrev)⟫`. -/
def spAdmmXObj (f : X → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (S : X →L[ℝ] X) (y : Y) (z : Z) (xPrev x : X) : EReal :=
  f x + (((-⟪z, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2 +
    (1 / 2) * ⟪x - xPrev, S (x - xPrev)⟫_ℝ) : ℝ) : EReal)

/-- Definitional unfolding of `spAdmmXObj`. -/
theorem spAdmmXObj_def (f : X → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (S : X →L[ℝ] X) (y : Y) (z : Z) (xPrev x : X) :
    spAdmmXObj f A B c β S y z xPrev x =
      f x + (((-⟪z, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2 +
        (1 / 2) * ⟪x - xPrev, S (x - xPrev)⟫_ℝ) : ℝ) : EReal) :=
  rfl

/-- Semi-proximal `y`-subproblem objective
`g y - ⟪z, A xNext + B y - c⟫ + (β / 2) ‖A xNext + B y - c‖²`
`+ (1 / 2) ⟪y - yPrev, T (y - yPrev)⟫`. -/
def spAdmmYObj (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (T : Y →L[ℝ] Y) (xNext : X) (z : Z) (yPrev y : Y) : EReal :=
  g y + (((-⟪z, A xNext + B y - c⟫_ℝ + (β / 2) * ‖A xNext + B y - c‖ ^ 2 +
    (1 / 2) * ⟪y - yPrev, T (y - yPrev)⟫_ℝ) : ℝ) : EReal)

/-- Definitional unfolding of `spAdmmYObj`. -/
theorem spAdmmYObj_def (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (T : Y →L[ℝ] Y) (xNext : X) (z : Z) (yPrev y : Y) :
    spAdmmYObj g A B c β T xNext z yPrev y =
      g y + (((-⟪z, A xNext + B y - c⟫_ℝ + (β / 2) * ‖A xNext + B y - c‖ ^ 2 +
        (1 / 2) * ⟪y - yPrev, T (y - yPrev)⟫_ℝ) : ℝ) : EReal) :=
  rfl

/-- Symmetry rewriting `spAdmmYObj` as an instance of `spAdmmXObj`. -/
theorem spAdmmYObj_eq_spAdmmXObj (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (T : Y →L[ℝ] Y) (xNext : X) (z : Z) (yPrev y : Y) :
    spAdmmYObj g A B c β T xNext z yPrev y =
      spAdmmXObj g B A c β T xNext z yPrev y := by
  simp only [spAdmmYObj_def, spAdmmXObj_def, add_comm (A xNext) (B y)]

private lemma spAdmmYObj_fun_eq (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (T : Y →L[ℝ] Y) (xNext : X) (z : Z) (yPrev : Y) :
    spAdmmYObj g A B c β T xNext z yPrev = spAdmmXObj g B A c β T xNext z yPrev :=
  funext (spAdmmYObj_eq_spAdmmXObj g A B c β T xNext z yPrev)

private lemma spAdmm_quad_diff [CompleteSpace X] [CompleteSpace Z]
    (A : X →L[ℝ] Z) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S) (r₀ : Z) (z : Z) (β : ℝ)
    (xPrev x₀ x : X) :
    (-⟪z, r₀ + A (x - x₀)⟫_ℝ + (β / 2) * ‖r₀ + A (x - x₀)‖ ^ 2 +
        (1 / 2) * ⟪x - xPrev, S (x - xPrev)⟫_ℝ) -
      (-⟪z, r₀⟫_ℝ + (β / 2) * ‖r₀‖ ^ 2 + (1 / 2) * ⟪x₀ - xPrev, S (x₀ - xPrev)⟫_ℝ) =
      -⟪x - x₀, A.adjoint z - β • A.adjoint r₀ - S (x₀ - xPrev)⟫_ℝ +
        (1 / 2) * ⟪x - x₀, (S + β • (A.adjoint.comp A)) (x - x₀)⟫_ℝ := by
  set d := x - x₀
  have hS_symm : ⟪x₀ - xPrev, S d⟫_ℝ = ⟪d, S (x₀ - xPrev)⟫_ℝ := by
    rw [real_inner_comm (S d) (x₀ - xPrev), ← ContinuousLinearMap.adjoint_inner_right,
      hS.adjoint_eq]
  have hx_eq : x - xPrev = (x₀ - xPrev) + d := by dsimp only [d]; abel
  have hS_exp : ⟪x - xPrev, S (x - xPrev)⟫_ℝ - ⟪x₀ - xPrev, S (x₀ - xPrev)⟫_ℝ =
      2 * ⟪d, S (x₀ - xPrev)⟫_ℝ + ⟪d, S d⟫_ℝ := by
    rw [hx_eq, map_add, inner_add_left, inner_add_right, inner_add_right, hS_symm]; ring
  have hA_exp : ‖r₀ + A d‖ ^ 2 - ‖r₀‖ ^ 2 =
      2 * ⟪d, A.adjoint r₀⟫_ℝ + ⟪d, (A.adjoint.comp A) d⟫_ℝ := by
    simp only [norm_add_sq_real, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      real_inner_comm r₀ (A d)]
    ring
  have hlin : ⟪z, A d⟫_ℝ = ⟪d, A.adjoint z⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm z (A d)]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, add_apply, smul_apply]
  linear_combination (1 / 2) * hS_exp + (β / 2) * hA_exp - hlin

/-- Strong quadratic minimality inequality for `spAdmmXObj` whenever `ξ ∈ ∂f(x₀)`. -/
private theorem spAdmmXObj_add_quad_le [CompleteSpace X] [CompleteSpace Z]
    {f : X → EReal} {A : X →L[ℝ] Z} (B : Y →L[ℝ] Z) (c : Z) (β : ℝ) {S : X →L[ℝ] X}
    (hS : IsSelfAdjoint S) {y : Y} {z : Z} {xPrev x₀ : X}
    (hsub : A.adjoint z - β • A.adjoint (A x₀ + B y - c) - S (x₀ - xPrev) ∈
      TauCeti.subdifferential (innerₗ X) f x₀) (x : X) :
    spAdmmXObj f A B c β S y z xPrev x₀ +
        (((1 / 2 : ℝ) * ⟪x - x₀, (S + β • (A.adjoint.comp A)) (x - x₀)⟫_ℝ : ℝ) : EReal) ≤
      spAdmmXObj f A B c β S y z xPrev x := by
  rw [spAdmmXObj_def, spAdmmXObj_def]
  induction hfx : f x using EReal.rec with
  | bot => exact (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hsub x hfx).elim
  | top => rw [EReal.top_add_coe]; exact le_top
  | coe fxr =>
    have hfx₀_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hsub
    have hfx₀_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hsub
    have hfx₀ : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal hfx₀_top hfx₀_bot).symm
    have hsg := TauCeti.add_le_of_mem_subdifferential (innerₗ X) hsub x
    rw [hfx₀, hfx, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsg
    rw [hfx₀, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hq := spAdmm_quad_diff A hS (A x₀ + B y - c) z β xPrev x₀ x
    have hA_shift : A x₀ + B y - c + A (x - x₀) = A x + B y - c := by rw [map_sub]; abel
    rw [hA_shift] at hq
    linarith only [hsg, hq]

/-- **Subdifferential characterization of `x`-subproblem minimizers**: on Hilbert spaces, for
proper convex `f` and self-adjoint `S` with `S + β A† A succeq 0`, `xNext` globally minimizes
`spAdmmXObj` iff `A† z - β A† (A xNext + B y - c) - S (xNext - xPrev) ∈ ∂f(xNext)`. -/
theorem isMinOn_spAdmmXObj_iff_mem_subdifferential [CompleteSpace X] [CompleteSpace Z]
    {f : X → EReal} (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    {A : X →L[ℝ] Z} (B : Y →L[ℝ] Z) (c : Z) (β : ℝ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ_psd : ∀ d, 0 ≤ ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    (y : Y) (z : Z) (xPrev xNext : X) :
    IsMinOn (spAdmmXObj f A B c β S y z xPrev) Set.univ xNext ↔
      A.adjoint z - β • A.adjoint (A xNext + B y - c) - S (xNext - xPrev) ∈
        TauCeti.subdifferential (innerₗ X) f xNext := by
  constructor
  · intro hmin
    rw [isMinOn_univ_iff] at hmin
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    have hfx_top : f xNext ≠ ⊤ := by
      intro htop
      have hle := hmin x₀
      rw [spAdmmXObj_def, spAdmmXObj_def, htop, EReal.top_add_coe] at hle
      have hx₀_ne : spAdmmXObj f A B c β S y z xPrev x₀ ≠ ⊤ := by
        rw [spAdmmXObj_def]; exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
      exact hx₀_ne (top_le_iff.mp (hle.trans_eq (by rw [spAdmmXObj_def])))
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ X) hf.ne_bot
      hfx_top).2 fun x hx_top ↦ ?_
    rw [innerₗ_apply_apply]
    by_contra! hgt
    set ξ := A.adjoint z - β • A.adjoint (A xNext + B y - c) - S (xNext - xPrev)
    set δ := (f xNext).toReal + ⟪x - xNext, ξ⟫_ℝ - (f x).toReal
    have hδ : 0 < δ := sub_pos.2 hgt
    set C : ℝ := (1 / 2) * ⟪x - xNext, (S + β • (A.adjoint.comp A)) (x - xNext)⟫_ℝ
    have hC : 0 ≤ C := mul_nonneg (by positivity) (hQ_psd _)
    set t := min (2⁻¹ : ℝ) (δ / (2 * (C + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
    set w := (1 - t) • xNext + t • x
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hconv hfx_top hx_top h1t ht_pos.le (by ring)
    have hmin_w := hmin w
    rw [spAdmmXObj_def, spAdmmXObj_def, ← EReal.coe_toReal hfx_top (hf.ne_bot xNext),
      ← EReal.coe_add] at hmin_w
    have hchain : (((f xNext).toReal + (-⟪z, A xNext + B y - c⟫_ℝ +
        (β / 2) * ‖A xNext + B y - c‖ ^ 2 +
        (1 / 2) * ⟪xNext - xPrev, S (xNext - xPrev)⟫_ℝ) : ℝ) : EReal) ≤
        (((1 - t) * (f xNext).toReal + t * (f x).toReal + (-⟪z, A w + B y - c⟫_ℝ +
          (β / 2) * ‖A w + B y - c‖ ^ 2 +
          (1 / 2) * ⟪w - xPrev, S (w - xPrev)⟫_ℝ) : ℝ) : EReal) :=
      hmin_w.trans (by rw [EReal.coe_add]; exact add_le_add_left hw_epi _)
    rw [EReal.coe_le_coe_iff] at hchain
    have hw_sub : w - xNext = t • (x - xNext) := by dsimp only [w]; module
    have hAw : A w + B y - c = (A xNext + B y - c) + A (w - xNext) := by rw [map_sub]; abel
    have hq := spAdmm_quad_diff A hS (A xNext + B y - c) z β xPrev xNext w
    rw [← hAw] at hq
    rw [hw_sub, real_inner_smul_left, ContinuousLinearMap.map_smul, real_inner_smul_left,
      real_inner_smul_right] at hq
    have hq' : (-⟪z, A w + B y - c⟫_ℝ + (β / 2) * ‖A w + B y - c‖ ^ 2 +
          (1 / 2) * ⟪w - xPrev, S (w - xPrev)⟫_ℝ) -
        (-⟪z, A xNext + B y - c⟫_ℝ + (β / 2) * ‖A xNext + B y - c‖ ^ 2 +
          (1 / 2) * ⟪xNext - xPrev, S (xNext - xPrev)⟫_ℝ) =
        -t * ⟪x - xNext, ξ⟫_ℝ + t ^ 2 * C := by
      dsimp only [ξ, C]; linarith only [hq]
    have hδ_le : δ ≤ t * C := le_of_mul_le_mul_left (by dsimp only [δ]; linarith only [hchain, hq'])
      ht_pos
    have ht_bound : t * (2 * (C + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith only [ht_pos, hC, hδ_le, ht_bound]
  · intro hsub
    rw [isMinOn_univ_iff]
    intro x
    exact (le_add_of_nonneg_right (EReal.coe_nonneg.2
      (mul_nonneg (by positivity) (hQ_psd _)))).trans
      (spAdmmXObj_add_quad_le B c β hS hsub x)

/-- **Subdifferential characterization of `y`-subproblem minimizers**: on Hilbert spaces, for
proper convex `g` and self-adjoint `T` with `T + β B† B succeq 0`, `yNext` globally minimizes
`spAdmmYObj` iff `B† z - β B† (A xNext + B yNext - c) - T (yNext - yPrev) ∈ ∂g(yNext)`. -/
theorem isMinOn_spAdmmYObj_iff_mem_subdifferential [CompleteSpace Y] [CompleteSpace Z]
    {g : Y → EReal} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (A : X →L[ℝ] Z) {B : Y →L[ℝ] Z} (c : Z) (β : ℝ) {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ_psd : ∀ d, 0 ≤ ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (xNext : X) (z : Z) (yPrev yNext : Y) :
    IsMinOn (spAdmmYObj g A B c β T xNext z yPrev) Set.univ yNext ↔
      B.adjoint z - β • B.adjoint (A xNext + B yNext - c) - T (yNext - yPrev) ∈
        TauCeti.subdifferential (innerₗ Y) g yNext := by
  rw [spAdmmYObj_fun_eq, add_comm (A xNext) (B yNext)]
  exact isMinOn_spAdmmXObj_iff_mem_subdifferential hg hconv A c β hT hQ_psd xNext z yPrev yNext

private lemma psd_of_spd {Q : X →L[ℝ] X} (hQ_pos : ∀ d : X, d ≠ 0 → 0 < ⟪d, Q d⟫_ℝ) (d : X) :
    0 ≤ ⟪d, Q d⟫_ℝ := by
  by_cases hd : d = 0
  · simp [hd]
  · exact (hQ_pos d hd).le

private lemma ereal_add_coe_ne_bot {a : EReal} (ha : a ≠ ⊥) (r : ℝ) : a + (r : EReal) ≠ ⊥ := by
  induction a using EReal.rec with
  | bot => exact (ha rfl).elim
  | top => rw [EReal.top_add_coe]; exact top_ne_bot
  | coe ar => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma exists_coercive_of_spd [FiniteDimensional ℝ X] {Q : X →L[ℝ] X}
    (hQ_pos : ∀ d : X, d ≠ 0 → 0 < ⟪d, Q d⟫_ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ d : X, μ * ‖d‖ ^ 2 ≤ ⟪d, Q d⟫_ℝ := by
  by_cases hnt : Nontrivial X
  · have hne : (Metric.sphere (0 : X) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous (fun d : X ↦ ⟪d, Q d⟫_ℝ) := continuous_id.inner Q.continuous
    obtain ⟨d₀, hd₀, hmin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn hne hcont.continuousOn
    have hd₀_ne : d₀ ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hd₀; norm_num at hd₀
    refine ⟨⟪d₀, Q d₀⟫_ℝ, hQ_pos d₀ hd₀_ne, fun d ↦ ?_⟩
    by_cases hd : d = 0
    · simp [hd]
    · have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
      have hu : (‖d‖⁻¹ • d) ∈ Metric.sphere (0 : X) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm.ne']
      have hle : ⟪d₀, Q d₀⟫_ℝ ≤ ⟪‖d‖⁻¹ • d, Q (‖d‖⁻¹ • d)⟫_ℝ := hmin hu
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖d‖)
      have hsimp : ‖d‖⁻¹ * (‖d‖⁻¹ * ⟪d, Q d⟫_ℝ) * ‖d‖ ^ 2 = ⟪d, Q d⟫_ℝ := by
        field_simp [hnorm.ne']
      rwa [hsimp] at hmul
  · refine ⟨1, zero_lt_one, fun d ↦ ?_⟩
    rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim d 0]; simp

/-- **Finite-dimensional existence and uniqueness for the `x`-subproblem**: when `X` is
finite-dimensional, `f` is proper, lsc, and convex, `S` is self-adjoint, and
`S + β A† A` is strictly positive definite, `spAdmmXObj` attains a unique global minimum. -/
theorem existsUnique_isMinOn_spAdmmXObj [FiniteDimensional ℝ X] [CompleteSpace Z]
    {f : X → EReal} (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f)
    {A : X →L[ℝ] Z} (B : Y →L[ℝ] Z) (c : Z) (β : ℝ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ_pos : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    (y : Y) (z : Z) (xPrev : X) :
    ∃! xNext : X, IsMinOn (spAdmmXObj f A B c β S y z xPrev) Set.univ xNext := by
  have hQ_nn := psd_of_spd hQ_pos
  obtain ⟨μ, hμ, hcoerc⟩ := exists_coercive_of_spd hQ_pos
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  have hfx₀_bot := hf.ne_bot x₀
  have ht : (((f x₀).toReal - 1 : ℝ) : EReal) < f x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ hfx₀_bot)
  obtain ⟨ℓ, c₀, haff, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hf.ne_bot ht
  set v₀ : X := (InnerProductSpace.toDual ℝ X).symm ℓ
  have hv₀ (x : X) : ℓ x = ⟪v₀, x⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
  set ξ₀ : X := A.adjoint z - β • A.adjoint (A x₀ + B y - c) - S (x₀ - xPrev)
  set q₀ : ℝ := -⟪z, A x₀ + B y - c⟫_ℝ + (β / 2) * ‖A x₀ + B y - c‖ ^ 2 +
    (1 / 2) * ⟪x₀ - xPrev, S (x₀ - xPrev)⟫_ℝ
  set m₀ : ℝ := (f x₀).toReal + q₀
  set L : ℝ := ‖v₀‖ + ‖ξ₀‖
  set R : ℝ := max 1 ((2 * (L + 1) + 2 * |(f x₀).toReal - (⟪v₀, x₀⟫_ℝ + c₀)|) / μ)
  have hR_pos : 0 < R := lt_max_of_lt_left one_pos
  have hK_ne : (Metric.closedBall x₀ R).Nonempty := ⟨x₀, Metric.mem_closedBall_self hR_pos.le⟩
  have hK_cpct : IsCompact (Metric.closedBall x₀ R) := isCompact_closedBall x₀ R
  let qFun : X → ℝ := fun x ↦ -⟪z, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2 +
    (1 / 2) * ⟪x - xPrev, S (x - xPrev)⟫_ℝ
  have hqFun_cont : Continuous qFun := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact (continuous_const.inner ((A.continuous.add continuous_const).sub continuous_const)).neg
    · exact continuous_const.mul
        (((A.continuous.add continuous_const).sub continuous_const).norm.pow 2)
    · exact continuous_const.mul ((continuous_id.sub continuous_const).inner
        (S.continuous.comp (continuous_id.sub continuous_const)))
  have hObj_lsc : LowerSemicontinuous (spAdmmXObj f A B c β S y z xPrev) := by
    intro x a ha
    change a < spAdmmXObj f A B c β S y z xPrev x at ha
    rw [spAdmmXObj_def] at ha
    induction a using EReal.rec with
    | top => exact (not_top_lt ha).elim
    | bot =>
      refine Filter.Eventually.of_forall fun w ↦ ?_
      change ⊥ < spAdmmXObj f A B c β S y z xPrev w
      rw [spAdmmXObj_def, bot_lt_iff_ne_bot]
      exact ereal_add_coe_ne_bot (hf.ne_bot w) _
    | coe ar =>
      induction hfx : f x using EReal.rec with
      | bot => exact (hf.ne_bot x hfx).elim
      | top =>
        have h1 := hlsc x ((ar - qFun x + 1 : ℝ) : EReal)
          (show ((ar - qFun x + 1 : ℝ) : EReal) < f x by rw [hfx]; exact EReal.coe_lt_top _)
        have h2 : ∀ᶠ w in 𝓝 x, qFun x - 1 < qFun w :=
          hqFun_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (sub_lt_self _ one_pos))
        filter_upwards [h1, h2] with w hw1 hw2
        change (ar : EReal) < spAdmmXObj f A B c β S y z xPrev w
        rw [spAdmmXObj_def]
        induction hfw : f w using EReal.rec with
        | bot => exact (hf.ne_bot w hfw).elim
        | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top ar
        | coe fwr =>
          have hw1' : ((ar - qFun x + 1 : ℝ) : EReal) < f w := hw1
          rw [hfw, EReal.coe_lt_coe_iff] at hw1'
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
          change ar < fwr + qFun w
          linarith only [hw1', hw2]
      | coe fxr =>
        have hsum : (ar : EReal) < (fxr : EReal) + (qFun x : EReal) := by rwa [hfx] at ha
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hsum
        set δ : ℝ := (fxr + qFun x - ar) / 2
        have hδ : 0 < δ := div_pos (sub_pos.2 hsum) two_pos
        have h1 := hlsc x ((fxr - δ : ℝ) : EReal)
          (show ((fxr - δ : ℝ) : EReal) < f x by rw [hfx, EReal.coe_lt_coe_iff]; linarith only [hδ])
        have h2 : ∀ᶠ w in 𝓝 x, qFun x - δ < qFun w :=
          hqFun_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (sub_lt_self _ hδ))
        filter_upwards [h1, h2] with w hw1 hw2
        change (ar : EReal) < spAdmmXObj f A B c β S y z xPrev w
        rw [spAdmmXObj_def]
        induction hfw : f w using EReal.rec with
        | bot => exact (hf.ne_bot w hfw).elim
        | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top ar
        | coe fwr =>
          have hw1' : ((fxr - δ : ℝ) : EReal) < f w := hw1
          rw [hfw, EReal.coe_lt_coe_iff] at hw1'
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
          change ar < fwr + qFun w
          dsimp only [δ] at hw1' hw2
          linarith only [hw1', hw2]
  obtain ⟨xStar, -, hxStar_min⟩ := LowerSemicontinuousOn.exists_isMinOn hK_ne hK_cpct
    (hObj_lsc.lowerSemicontinuousOn (Metric.closedBall x₀ R))
  have houtside : ∀ x : X, x ∉ Metric.closedBall x₀ R →
      spAdmmXObj f A B c β S y z xPrev x₀ ≤ spAdmmXObj f A B c β S y z xPrev x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    have haff_x : ((⟪v₀, x⟫_ℝ + c₀ : ℝ) : EReal) ≤ f x := by rw [← hv₀ x]; exact haff x
    have hObj₀ : spAdmmXObj f A B c β S y z xPrev x₀ = (m₀ : EReal) := by
      rw [spAdmmXObj_def, ← EReal.coe_toReal hx₀ hfx₀_bot, ← EReal.coe_add]
    rw [hObj₀, spAdmmXObj_def]
    refine le_trans ?_ (add_le_add haff_x le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hq_diff := spAdmm_quad_diff A hS (A x₀ + B y - c) z β xPrev x₀ x
    have hA_shift : A x₀ + B y - c + A (x - x₀) = A x + B y - c := by rw [map_sub]; abel
    rw [hA_shift] at hq_diff
    have hcs1 : -‖v₀‖ * ‖x - x₀‖ ≤ ⟪v₀, x - x₀⟫_ℝ := by
      linarith [abs_real_inner_le_norm v₀ (x - x₀), neg_abs_le ⟪v₀, x - x₀⟫_ℝ]
    have hcs2 : -‖ξ₀‖ * ‖x - x₀‖ ≤ -⟪x - x₀, ξ₀⟫_ℝ := by
      have h := abs_real_inner_le_norm ξ₀ (x - x₀)
      rw [real_inner_comm (x - x₀) ξ₀] at h
      linarith [le_abs_self ⟪x - x₀, ξ₀⟫_ℝ]
    have hv_split : ⟪v₀, x⟫_ℝ = ⟪v₀, x₀⟫_ℝ + ⟪v₀, x - x₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have hquad_est : (1 / 2) * μ * ‖x - x₀‖ ^ 2 - L * ‖x - x₀‖ + (⟪v₀, x₀⟫_ℝ + c₀ + q₀) ≤
        (⟪v₀, x⟫_ℝ + c₀) + qFun x := by
      have hco := mul_le_mul_of_nonneg_left (hcoerc (x - x₀)) (by positivity : (0 : ℝ) ≤ 1 / 2)
      have hqq : qFun x - q₀ = -⟪x - x₀, ξ₀⟫_ℝ +
          (1 / 2) * ⟪x - x₀, (S + β • (A.adjoint.comp A)) (x - x₀)⟫_ℝ := hq_diff
      dsimp only [L]; linarith only [hv_split, hcs1, hcs2, hco, hqq]
    have hR_ge : (2 * (L + 1) + 2 * |(f x₀).toReal - (⟪v₀, x₀⟫_ℝ + c₀)|) / μ ≤ R :=
      le_max_right _ _
    have hμR : 2 * (L + 1) + 2 * |(f x₀).toReal - (⟪v₀, x₀⟫_ℝ + c₀)| ≤ μ * R := by
      linarith [(div_le_iff₀ hμ).1 hR_ge]
    have hnorm_pos : 0 < ‖x - x₀‖ := lt_trans hR_pos hx
    have hμ_sq : μ * R * ‖x - x₀‖ ≤ μ * ‖x - x₀‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le hμ.le) hnorm_pos.le
    have hμR_x : 2 * (L * ‖x - x₀‖) + 2 * ‖x - x₀‖ +
        2 * (|(f x₀).toReal - (⟪v₀, x₀⟫_ℝ + c₀)| * ‖x - x₀‖) ≤ μ * R * ‖x - x₀‖ := by
      linarith only [mul_le_mul_of_nonneg_right hμR hnorm_pos.le]
    have h1le : 1 ≤ ‖x - x₀‖ := (le_max_left _ _).trans hx.le
    have habs_x : (f x₀).toReal - (⟪v₀, x₀⟫_ℝ + c₀) ≤
        |(f x₀).toReal - (⟪v₀, x₀⟫_ℝ + c₀)| * ‖x - x₀‖ :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1le)
    have hdom : m₀ ≤ (1 / 2) * μ * ‖x - x₀‖ ^ 2 - L * ‖x - x₀‖ + (⟪v₀, x₀⟫_ℝ + c₀ + q₀) := by
      dsimp only [m₀]; linarith only [hμ_sq, hμR_x, habs_x, h1le]
    exact hdom.trans hquad_est
  have hxStar_glob : IsMinOn (spAdmmXObj f A B c β S y z xPrev) Set.univ xStar := by
    rw [isMinOn_univ_iff]
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ R
    · exact hxStar_min hx
    · exact (hxStar_min (Metric.mem_closedBall_self hR_pos.le)).trans (houtside x hx)
  refine ⟨xStar, hxStar_glob, fun x' hx' ↦ ?_⟩
  have hsub1 : A.adjoint z - β • A.adjoint (A xStar + B y - c) - S (xStar - xPrev) ∈
      TauCeti.subdifferential (innerₗ X) f xStar :=
    (isMinOn_spAdmmXObj_iff_mem_subdifferential hf hconv B c β hS hQ_nn y z xPrev xStar).1
      hxStar_glob
  have hle := spAdmmXObj_add_quad_le B c β hS hsub1 x'
  have hmin' : spAdmmXObj f A B c β S y z xPrev x' ≤ spAdmmXObj f A B c β S y z xPrev xStar :=
    (isMinOn_univ_iff.1 hx') xStar
  have hbot1 : spAdmmXObj f A B c β S y z xPrev xStar ≠ ⊥ := by
    rw [spAdmmXObj_def]
    exact ereal_add_coe_ne_bot (TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hsub1) _
  have htop1 : spAdmmXObj f A B c β S y z xPrev xStar ≠ ⊤ := by
    rw [spAdmmXObj_def]
    exact EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hsub1)
      (EReal.coe_ne_top _)
  have hreal1 : spAdmmXObj f A B c β S y z xPrev xStar =
      ((spAdmmXObj f A B c β S y z xPrev xStar).toReal : EReal) :=
    (EReal.coe_toReal htop1 hbot1).symm
  have hquad_le : (1 / 2 : ℝ) *
      ⟪x' - xStar, (S + β • (A.adjoint.comp A)) (x' - xStar)⟫_ℝ ≤ 0 := by
    have hadd := hle.trans hmin'
    rw [hreal1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hadd
    linarith only [hadd]
  by_contra hne
  have hpos := hQ_pos (x' - xStar) (sub_ne_zero.mpr hne)
  linarith only [hpos, hquad_le]

/-- **Finite-dimensional existence and uniqueness for the `y`-subproblem**: when `Y` is
finite-dimensional, `g` is proper, lsc, and convex, `T` is self-adjoint, and
`T + β B† B` is strictly positive definite, `spAdmmYObj` attains a unique global minimum. -/
theorem existsUnique_isMinOn_spAdmmYObj [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {g : Y → EReal} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g)
    (A : X →L[ℝ] Z) {B : Y →L[ℝ] Z} (c : Z) (β : ℝ) {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ_pos : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (xNext : X) (z : Z) (yPrev : Y) :
    ∃! yNext : Y, IsMinOn (spAdmmYObj g A B c β T xNext z yPrev) Set.univ yNext := by
  rw [spAdmmYObj_fun_eq]
  exact existsUnique_isMinOn_spAdmmXObj hg hconv hlsc A c β hT hQ_pos xNext z yPrev

/-- Canonical `x`-subproblem update: chooses a global minimizer of `spAdmmXObj` when one exists,
and defaults to `xPrev` otherwise. -/
def spAdmmStepX (f : X → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (S : X →L[ℝ] X) (y : Y) (z : Z) (xPrev : X) : X := by
  classical exact if h : ∃ xNext, IsMinOn (spAdmmXObj f A B c β S y z xPrev) Set.univ xNext then
    h.choose else xPrev

/-- Definitional unfolding of `spAdmmStepX`. -/
theorem spAdmmStepX_def (f : X → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (S : X →L[ℝ] X) (y : Y) (z : Z) (xPrev : X) :
    spAdmmStepX f A B c β S y z xPrev =
      @dite X (∃ xNext, IsMinOn (spAdmmXObj f A B c β S y z xPrev) Set.univ xNext)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ xPrev) :=
  rfl

/-- Canonical `y`-subproblem update: chooses a global minimizer of `spAdmmYObj` when one exists,
and defaults to `yPrev` otherwise. -/
def spAdmmStepY (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (T : Y →L[ℝ] Y) (xNext : X) (z : Z) (yPrev : Y) : Y := by
  classical exact if h : ∃ yNext, IsMinOn (spAdmmYObj g A B c β T xNext z yPrev) Set.univ yNext then
    h.choose else yPrev

/-- Definitional unfolding of `spAdmmStepY`. -/
theorem spAdmmStepY_def (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (T : Y →L[ℝ] Y) (xNext : X) (z : Z) (yPrev : Y) :
    spAdmmStepY g A B c β T xNext z yPrev =
      @dite Y (∃ yNext, IsMinOn (spAdmmYObj g A B c β T xNext z yPrev) Set.univ yNext)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ yPrev) :=
  rfl

/-- Symmetry rewriting `spAdmmStepY` as `spAdmmStepX` with `(A, B)` swapped. -/
theorem spAdmmStepY_eq_spAdmmStepX (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β : ℝ)
    (T : Y →L[ℝ] Y) (xNext : X) (z : Z) (yPrev : Y) :
    spAdmmStepY g A B c β T xNext z yPrev =
      spAdmmStepX g B A c β T xNext z yPrev := by
  rw [spAdmmStepY_def, spAdmmStepX_def, spAdmmYObj_fun_eq]

/-- Dual multiplier update `z⁺ = z - (τ * β) • (A xNext + B yNext - c)`. -/
def spAdmmStepZ (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β τ : ℝ)
    (xNext : X) (yNext : Y) (z : Z) : Z :=
  z - (τ * β) • (A xNext + B yNext - c)

/-- Definitional unfolding of `spAdmmStepZ`. -/
theorem spAdmmStepZ_def (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β τ : ℝ)
    (xNext : X) (yNext : Y) (z : Z) :
    spAdmmStepZ A B c β τ xNext yNext z = z - (τ * β) • (A xNext + B yNext - c) :=
  rfl

/-- One full iteration of two-block semi-proximal ADMM on state `(x, y, z) : X × Y × Z`. -/
def spAdmmStep (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (s : X × Y × Z) : X × Y × Z :=
  let xNext := spAdmmStepX f A B c β S s.2.1 s.2.2 s.1
  let yNext := spAdmmStepY g A B c β T xNext s.2.2 s.2.1
  let zNext := spAdmmStepZ A B c β τ xNext yNext s.2.2
  (xNext, yNext, zNext)

/-- Definitional unfolding of `spAdmmStep`. -/
theorem spAdmmStep_def (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (s : X × Y × Z) :
    spAdmmStep f g A B c β τ S T s =
      let xNext := spAdmmStepX f A B c β S s.2.1 s.2.2 s.1
      let yNext := spAdmmStepY g A B c β T xNext s.2.2 s.2.1
      let zNext := spAdmmStepZ A B c β τ xNext yNext s.2.2
      (xNext, yNext, zNext) :=
  rfl

/-- Canonical iterate sequence of two-block semi-proximal ADMM starting from `s₀ : X × Y × Z`. -/
def spAdmmIter (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (s₀ : X × Y × Z) (l : ℕ) : X × Y × Z :=
  (spAdmmStep f g A B c β τ S T)^[l] s₀

/-- Definitional unfolding of `spAdmmIter`. -/
theorem spAdmmIter_def (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (s₀ : X × Y × Z) (l : ℕ) :
    spAdmmIter f g A B c β τ S T s₀ l = (spAdmmStep f g A B c β τ S T)^[l] s₀ :=
  rfl

/-- Base case `l = 0` of `spAdmmIter`. -/
@[simp, grind =]
theorem spAdmmIter_zero (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (s₀ : X × Y × Z) :
    spAdmmIter f g A B c β τ S T s₀ 0 = s₀ :=
  rfl

/-- Recursive step `l + 1` of `spAdmmIter`. -/
@[simp, grind =]
theorem spAdmmIter_succ (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (s₀ : X × Y × Z) (l : ℕ) :
    spAdmmIter f g A B c β τ S T s₀ (l + 1) =
      spAdmmStep f g A B c β τ S T (spAdmmIter f g A B c β τ S T s₀ l) :=
  Function.iterate_succ_apply' _ l s₀

/-- Global minimality of `spAdmmStepX` for `spAdmmXObj`. -/
theorem isMinOn_spAdmmStepX [FiniteDimensional ℝ X] [CompleteSpace Z]
    {f : X → EReal} (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f)
    {A : X →L[ℝ] Z} (B : Y →L[ℝ] Z) (c : Z) (β : ℝ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ_pos : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    (y : Y) (z : Z) (xPrev : X) :
    IsMinOn (spAdmmXObj f A B c β S y z xPrev) Set.univ (spAdmmStepX f A B c β S y z xPrev) := by
  have hex := (existsUnique_isMinOn_spAdmmXObj hf hconv hlsc B c β hS hQ_pos y z xPrev).exists
  rw [spAdmmStepX_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec

/-- Subdifferential optimality of `spAdmmStepX`. -/
theorem mem_subdifferential_spAdmmStepX [FiniteDimensional ℝ X] [CompleteSpace Z]
    {f : X → EReal} (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f)
    {A : X →L[ℝ] Z} (B : Y →L[ℝ] Z) (c : Z) (β : ℝ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ_pos : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    (y : Y) (z : Z) (xPrev : X) :
    A.adjoint z - β • A.adjoint (A (spAdmmStepX f A B c β S y z xPrev) + B y - c) -
        S (spAdmmStepX f A B c β S y z xPrev - xPrev) ∈
      TauCeti.subdifferential (innerₗ X) f (spAdmmStepX f A B c β S y z xPrev) :=
  (isMinOn_spAdmmXObj_iff_mem_subdifferential hf hconv B c β hS (psd_of_spd hQ_pos)
    y z xPrev _).1 (isMinOn_spAdmmStepX hf hconv hlsc B c β hS hQ_pos y z xPrev)

/-- Uniqueness bridge: `xNext = spAdmmStepX ...` iff `xNext` globally minimizes `spAdmmXObj`. -/
theorem eq_spAdmmStepX_iff_isMinOn [FiniteDimensional ℝ X] [CompleteSpace Z]
    {f : X → EReal} (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f)
    {A : X →L[ℝ] Z} (B : Y →L[ℝ] Z) (c : Z) (β : ℝ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ_pos : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    {y : Y} {z : Z} {xPrev xNext : X} :
    xNext = spAdmmStepX f A B c β S y z xPrev ↔
      IsMinOn (spAdmmXObj f A B c β S y z xPrev) Set.univ xNext := by
  have hu := existsUnique_isMinOn_spAdmmXObj hf hconv hlsc B c β hS hQ_pos y z xPrev
  have hstep := isMinOn_spAdmmStepX hf hconv hlsc B c β hS hQ_pos y z xPrev
  exact ⟨fun h ↦ h ▸ hstep, fun h ↦ hu.unique h hstep⟩

/-- Subdifferential bridge: `xNext = spAdmmStepX ...` iff `xNext` satisfies the subdifferential
optimality condition for `spAdmmXObj`. -/
theorem eq_spAdmmStepX_iff_mem_subdifferential [FiniteDimensional ℝ X] [CompleteSpace Z]
    {f : X → EReal} (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f)
    {A : X →L[ℝ] Z} (B : Y →L[ℝ] Z) (c : Z) (β : ℝ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ_pos : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    {y : Y} {z : Z} {xPrev xNext : X} :
    xNext = spAdmmStepX f A B c β S y z xPrev ↔
      A.adjoint z - β • A.adjoint (A xNext + B y - c) - S (xNext - xPrev) ∈
        TauCeti.subdifferential (innerₗ X) f xNext := by
  rw [eq_spAdmmStepX_iff_isMinOn hf hconv hlsc B c β hS hQ_pos,
    isMinOn_spAdmmXObj_iff_mem_subdifferential hf hconv B c β hS (psd_of_spd hQ_pos)]

/-- Global minimality of `spAdmmStepY` for `spAdmmYObj`. -/
theorem isMinOn_spAdmmStepY [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {g : Y → EReal} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g)
    (A : X →L[ℝ] Z) {B : Y →L[ℝ] Z} (c : Z) (β : ℝ) {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ_pos : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (xNext : X) (z : Z) (yPrev : Y) :
    IsMinOn (spAdmmYObj g A B c β T xNext z yPrev) Set.univ
      (spAdmmStepY g A B c β T xNext z yPrev) := by
  rw [spAdmmYObj_fun_eq, spAdmmStepY_eq_spAdmmStepX]
  exact isMinOn_spAdmmStepX hg hconv hlsc A c β hT hQ_pos xNext z yPrev

/-- Subdifferential optimality of `spAdmmStepY`. -/
theorem mem_subdifferential_spAdmmStepY [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {g : Y → EReal} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g)
    (A : X →L[ℝ] Z) {B : Y →L[ℝ] Z} (c : Z) (β : ℝ) {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ_pos : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (xNext : X) (z : Z) (yPrev : Y) :
    B.adjoint z - β • B.adjoint (A xNext + B (spAdmmStepY g A B c β T xNext z yPrev) - c) -
        T (spAdmmStepY g A B c β T xNext z yPrev - yPrev) ∈
      TauCeti.subdifferential (innerₗ Y) g (spAdmmStepY g A B c β T xNext z yPrev) := by
  rw [spAdmmStepY_eq_spAdmmStepX, add_comm (A xNext) _]
  exact mem_subdifferential_spAdmmStepX hg hconv hlsc A c β hT hQ_pos xNext z yPrev

/-- Uniqueness bridge: `yNext = spAdmmStepY ...` iff `yNext` globally minimizes `spAdmmYObj`. -/
theorem eq_spAdmmStepY_iff_isMinOn [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {g : Y → EReal} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g)
    (A : X →L[ℝ] Z) {B : Y →L[ℝ] Z} (c : Z) (β : ℝ) {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ_pos : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    {xNext : X} {z : Z} {yPrev yNext : Y} :
    yNext = spAdmmStepY g A B c β T xNext z yPrev ↔
      IsMinOn (spAdmmYObj g A B c β T xNext z yPrev) Set.univ yNext := by
  rw [spAdmmYObj_fun_eq, spAdmmStepY_eq_spAdmmStepX]
  exact eq_spAdmmStepX_iff_isMinOn hg hconv hlsc A c β hT hQ_pos

/-- Subdifferential bridge: `yNext = spAdmmStepY ...` iff `yNext` satisfies the subdifferential
optimality condition for `spAdmmYObj`. -/
theorem eq_spAdmmStepY_iff_mem_subdifferential [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {g : Y → EReal} (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g)
    (A : X →L[ℝ] Z) {B : Y →L[ℝ] Z} (c : Z) (β : ℝ) {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ_pos : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    {xNext : X} {z : Z} {yPrev yNext : Y} :
    yNext = spAdmmStepY g A B c β T xNext z yPrev ↔
      B.adjoint z - β • B.adjoint (A xNext + B yNext - c) - T (yNext - yPrev) ∈
        TauCeti.subdifferential (innerₗ Y) g yNext := by
  simp_rw [spAdmmStepY_eq_spAdmmStepX, add_comm (A xNext) (B yNext)]
  exact eq_spAdmmStepX_iff_mem_subdifferential hg hconv hlsc A c β hT hQ_pos

/-- Fixed points of `spAdmmStep` coincide exactly with KKT triples `IsSpAdmmKKT`. -/
theorem spAdmmStep_eq_self_iff_isSpAdmmKKT [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [CompleteSpace Z]
    {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ} (hβ : β ≠ 0) (hτ : τ ≠ 0)
    {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (s : X × Y × Z) :
    spAdmmStep f g A B c β τ S T s = s ↔ IsSpAdmmKKT f g A B c s.1 s.2.1 s.2.2 := by
  rcases s with ⟨x, y, z⟩
  constructor
  · intro hfix
    have hx : spAdmmStepX f A B c β S y z x = x := congr_arg Prod.fst hfix
    have hy : spAdmmStepY g A B c β T x z y = y := by
      have h := congr_arg (fun t ↦ t.2.1) hfix; simpa only [spAdmmStep_def, hx] using h
    have hz : spAdmmStepZ A B c β τ x y z = z := by
      have h := congr_arg (fun t ↦ t.2.2) hfix; simpa only [spAdmmStep_def, hx, hy] using h
    have hfeas : A x + B y = c := by
      rw [spAdmmStepZ_def, sub_eq_self] at hz
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (mul_ne_zero hτ hβ))
    have hsubf := mem_subdifferential_spAdmmStepX hf hf_conv hf_lsc B c β hS hQ₁ y z x
    rw [hx, hfeas, sub_self, map_zero, smul_zero, sub_zero, sub_self, map_zero, sub_zero] at hsubf
    have hsubg := mem_subdifferential_spAdmmStepY hg hg_conv hg_lsc A c β hT hQ₂ x z y
    rw [hy, hfeas, sub_self, map_zero, smul_zero, sub_zero, sub_self, map_zero, sub_zero] at hsubg
    exact ⟨hfeas, hsubf, hsubg⟩
  · rintro ⟨hfeas, hsubf, hsubg⟩
    have hx : spAdmmStepX f A B c β S y z x = x := by
      symm
      rw [eq_spAdmmStepX_iff_mem_subdifferential hf hf_conv hf_lsc B c β hS hQ₁,
        hfeas, sub_self, map_zero, smul_zero, sub_zero, sub_self, map_zero, sub_zero]
      exact hsubf
    have hy : spAdmmStepY g A B c β T x z y = y := by
      symm
      rw [eq_spAdmmStepY_iff_mem_subdifferential hg hg_conv hg_lsc A c β hT hQ₂,
        hfeas, sub_self, map_zero, smul_zero, sub_zero, sub_self, map_zero, sub_zero]
      exact hsubg
    have hz : spAdmmStepZ A B c β τ x y z = z := by
      rw [spAdmmStepZ_def, hfeas, sub_self, smul_zero, sub_zero]
    rw [spAdmmStep_def]; dsimp only
    rw [hx, hy]; exact Prod.ext rfl (Prod.ext rfl hz)

/-- Relational characterization of any sequence `(xSeq, ySeq, zSeq)` generated by minimizing the
`x`- and `y`-subproblems of semi-proximal ADMM followed by the dual update. -/
def IsSpAdmmRun (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (xSeq : ℕ → X) (ySeq : ℕ → Y) (zSeq : ℕ → Z) : Prop :=
  ∀ l : ℕ,
    IsMinOn (spAdmmXObj f A B c β S (ySeq l) (zSeq l) (xSeq l)) Set.univ (xSeq (l + 1)) ∧
    IsMinOn (spAdmmYObj g A B c β T (xSeq (l + 1)) (zSeq l) (ySeq l)) Set.univ (ySeq (l + 1)) ∧
    zSeq (l + 1) = spAdmmStepZ A B c β τ (xSeq (l + 1)) (ySeq (l + 1)) (zSeq l)

/-- Definitional unfolding of `IsSpAdmmRun`. -/
theorem isSpAdmmRun_def (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z)
    (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (xSeq : ℕ → X) (ySeq : ℕ → Y) (zSeq : ℕ → Z) :
    IsSpAdmmRun f g A B c β τ S T xSeq ySeq zSeq ↔
      ∀ l : ℕ,
        IsMinOn (spAdmmXObj f A B c β S (ySeq l) (zSeq l) (xSeq l)) Set.univ (xSeq (l + 1)) ∧
        IsMinOn (spAdmmYObj g A B c β T (xSeq (l + 1)) (zSeq l) (ySeq l)) Set.univ (ySeq (l + 1)) ∧
        zSeq (l + 1) = spAdmmStepZ A B c β τ (xSeq (l + 1)) (ySeq (l + 1)) (zSeq l) :=
  Iff.rfl

/-- Simp characterization of `IsSpAdmmRun`. -/
@[simp, grind =]
theorem isSpAdmmRun_iff {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z}
    {β τ : ℝ} {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    {xSeq : ℕ → X} {ySeq : ℕ → Y} {zSeq : ℕ → Z} :
    IsSpAdmmRun f g A B c β τ S T xSeq ySeq zSeq ↔
      ∀ l : ℕ,
        IsMinOn (spAdmmXObj f A B c β S (ySeq l) (zSeq l) (xSeq l)) Set.univ (xSeq (l + 1)) ∧
        IsMinOn (spAdmmYObj g A B c β T (xSeq (l + 1)) (zSeq l) (ySeq l)) Set.univ (ySeq (l + 1)) ∧
        zSeq (l + 1) = spAdmmStepZ A B c β τ (xSeq (l + 1)) (ySeq (l + 1)) (zSeq l) :=
  Iff.rfl

/-- The canonical iterate sequence `spAdmmIter` satisfies `IsSpAdmmRun`. -/
theorem isSpAdmmRun_spAdmmIter [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β τ : ℝ)
    {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (s₀ : X × Y × Z) :
    IsSpAdmmRun f g A B c β τ S T
      (fun l ↦ (spAdmmIter f g A B c β τ S T s₀ l).1)
      (fun l ↦ (spAdmmIter f g A B c β τ S T s₀ l).2.1)
      (fun l ↦ (spAdmmIter f g A B c β τ S T s₀ l).2.2) := fun l ↦ by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [spAdmmIter_succ, spAdmmStep_def] using
      isMinOn_spAdmmStepX hf hf_conv hf_lsc B c β hS hQ₁ _ _ _
  · simpa only [spAdmmIter_succ, spAdmmStep_def] using
      isMinOn_spAdmmStepY hg hg_conv hg_lsc A c β hT hQ₂ _ _ _
  · simp only [spAdmmIter_succ, spAdmmStep_def]

/-- Under strict positive definiteness of `S + β A† A` and `T + β B† B`, any `IsSpAdmmRun`
coincides termwise with `spAdmmIter` starting from `(xSeq 0, ySeq 0, zSeq 0)`. -/
theorem IsSpAdmmRun.eq_spAdmmIter [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {xSeq : ℕ → X} {ySeq : ℕ → Y} {zSeq : ℕ → Z}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hS : IsSelfAdjoint S)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    (hT : IsSelfAdjoint T)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (hrun : IsSpAdmmRun f g A B c β τ S T xSeq ySeq zSeq) (l : ℕ) :
    (xSeq l, ySeq l, zSeq l) =
      spAdmmIter f g A B c β τ S T (xSeq 0, ySeq 0, zSeq 0) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    obtain ⟨hx_min, hy_min, hz_eq⟩ := hrun l
    have hx_eq : xSeq (l + 1) = spAdmmStepX f A B c β S (ySeq l) (zSeq l) (xSeq l) :=
      (eq_spAdmmStepX_iff_isMinOn hf hf_conv hf_lsc B c β hS hQ₁).2 hx_min
    have hy_eq : ySeq (l + 1) = spAdmmStepY g A B c β T (xSeq (l + 1)) (zSeq l) (ySeq l) :=
      (eq_spAdmmStepY_iff_isMinOn hg hg_conv hg_lsc A c β hT hQ₂).2 hy_min
    have hstep : (xSeq (l + 1), ySeq (l + 1), zSeq (l + 1)) =
        spAdmmStep f g A B c β τ S T (xSeq l, ySeq l, zSeq l) := by
      rw [spAdmmStep_def]; dsimp only
      rw [← hx_eq, ← hy_eq, ← hz_eq]
    rw [hstep, ih, spAdmmIter_succ]

end Subproblems

end Optimization
