/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Bilevel.Classical
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Steepest-Descent Subproblems for Bilevel Programming

Reusable theory of the Savard–Gauvin auxiliary linear-quadratic bilevel subproblem around a
lower-level KKT triple `(x, y, λ)` under standard Lean axioms:

1. **Active lower-level Lagrangian and Savard–Gauvin subproblem**: `activeLagrangian`,
   `SavardGauvinSubproblem`, directional-derivative upper objective `upperObj`, second-order
   Lagrangian lower objective `quadObj`, unit-box direction predicate `IsUnitBoxDir`, lower
   linearized feasibility `IsLowerFeasible`, lower optimality `IsLowerOptimal`, and canonical
   bilevel program embedding `toBilevelProgram`.
2. **Linearized complementarity, tangent validity, and first-order strict descent**:
   equivalence between the Savard–Gauvin equality constraint and linearized complementarity
   (`eq_constraint_iff_linearized_compl`, `eq_constraint_iff_termwise_compl`), tangent
   feasibility along right-differentiable lower-KKT paths (`isLowerFeasible_along_path`), and
   first-order strict decrease of `F` along negative-directional-derivative paths
   (`strict_decrease_along_path_of_savardGauvin`).
3. **Lower-level QP optimality and uniqueness along right-differentiable KKT paths**:
   symmetric second derivatives (`contDiffAt_activeLagrangian`,
   `isSymmSndFDerivAt_activeLagrangian`, `quadObj_sub_quadObj_of_isSymmSndFDerivAt`),
   first-principles quadratic optimality along right-differentiable lower-KKT paths under
   second-order nonnegativity on the strongly active subspace
   (`isLowerOptimal_of_isSymmSndFDerivAt`, `isLowerOptimal_along_kkt_path`), and uniqueness under
   strict second-order positivity (`unique_isLowerOptimal_of_pos_def`,
   `eq_of_isLowerOptimal_of_strict_sosc`).

## Main declarations

- `Optimization.Bilevel.activeLagrangian`,
  `Optimization.Bilevel.SavardGauvinSubproblem`,
  `SavardGauvinSubproblem.upperObj`, `SavardGauvinSubproblem.quadObj`,
  `SavardGauvinSubproblem.IsUnitBoxDir`, `SavardGauvinSubproblem.IsLowerFeasible`,
  `SavardGauvinSubproblem.IsLowerOptimal`, `SavardGauvinSubproblem.toBilevelProgram`.
- `Optimization.Bilevel.SavardGauvinSubproblem.toBilevelProgram_lowerFeasibleSet_iff`,
  `SavardGauvinSubproblem.mem_toBilevelProgram_reactionSet_iff`,
  `SavardGauvinSubproblem.mem_toBilevelProgram_inducibleRegion_iff`,
  `SavardGauvinSubproblem.toBilevelProgram_isOptimisticOptimum_iff`.
- `Optimization.Bilevel.SavardGauvinSubproblem.eq_constraint_iff_linearized_compl`,
  `SavardGauvinSubproblem.eq_constraint_iff_termwise_compl`,
  `SavardGauvinSubproblem.isLowerFeasible_along_path`,
  `SavardGauvinSubproblem.strict_decrease_along_path_of_savardGauvin`.
- `Optimization.Bilevel.SavardGauvinSubproblem.isLowerOptimal_of_isSymmSndFDerivAt`,
  `SavardGauvinSubproblem.isLowerOptimal_along_kkt_path`,
  `SavardGauvinSubproblem.unique_isLowerOptimal_of_pos_def`,
  `SavardGauvinSubproblem.eq_of_isLowerOptimal_of_strict_sosc`.

## References

* Dhaval Pujara, Ankur Sinha, *A Review of Bilevel Optimization: Methods, Emerging Applications,
  and Recent Advancements*, arXiv:2511.03448 (2025) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology BigOperators

namespace Optimization.Bilevel

public section

/-- Active lower-level Lagrangian `L_ℐ(x, y, λ) = f(x, y) + ∑ q ∈ ℐ, λ_q g_q(x, y)` on a finite
active constraint set `ℐ : Finset ιL`. -/
noncomputable def activeLagrangian {n : ℕ} {L ιU ιL : Type*}
    (P : BilevelProgram (Fin n → ℝ) L ιU ιL) (activeIdx : Finset ιL) (x : Fin n → ℝ) (y : L)
    (lam : ιL → ℝ) : ℝ :=
  P.lowerObj x y + ∑ q ∈ activeIdx, lam q * P.lowerCon q x y

theorem activeLagrangian_def {n : ℕ} {L ιU ιL : Type*}
    (P : BilevelProgram (Fin n → ℝ) L ιU ιL) (activeIdx : Finset ιL) (x : Fin n → ℝ) (y : L)
    (lam : ιL → ℝ) :
    activeLagrangian P activeIdx x y lam =
      P.lowerObj x y + ∑ q ∈ activeIdx, lam q * P.lowerCon q x y := by rfl

lemma activeLagrangian_apply {n : ℕ} {L ιU ιL : Type*}
    (P : BilevelProgram (Fin n → ℝ) L ιU ιL) (activeIdx : Finset ιL) (x : Fin n → ℝ) (y : L)
    (lam : ιL → ℝ) :
    activeLagrangian P activeIdx x y lam =
      P.lowerObj x y + ∑ q ∈ activeIdx, lam q * P.lowerCon q x y := by rfl

/-- The Savard–Gauvin auxiliary linear-quadratic bilevel subproblem at `(x, y, λ)` relative to
active index set `activeIdx : Finset ιL`. -/
structure SavardGauvinSubproblem (ιU ιL L : Type*) {n : ℕ}
    [NormedAddCommGroup L] [NormedSpace ℝ L] where
  /-- Underlying bilevel program on `(Fin n → ℝ) × L`. -/
  prog : BilevelProgram (Fin n → ℝ) L ιU ιL
  /-- Base upper-level decision point `x`. -/
  baseX : Fin n → ℝ
  /-- Base lower-level decision point `y`. -/
  baseY : L
  /-- Active lower constraint indices `ℐ(x) = {q | g_q(x, y) = 0}`. -/
  activeIdx : Finset ιL
  /-- Lower-level Lagrange multipliers `λ`. -/
  multipliers : ιL → ℝ

namespace SavardGauvinSubproblem

section Descent

variable {n : ℕ} {L ιU ιL : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  (S : SavardGauvinSubproblem ιU ιL L (n := n))

/-- Upper-level linear directional derivative objective `D F(x, y)(z, w)`. -/
noncomputable def upperObj (z : Fin n → ℝ) (w : L) : ℝ :=
  fderiv ℝ (Function.uncurry S.prog.upperObj) (S.baseX, S.baseY) (z, w)

theorem upperObj_def (z : Fin n → ℝ) (w : L) :
    S.upperObj z w =
      fderiv ℝ (Function.uncurry S.prog.upperObj) (S.baseX, S.baseY) (z, w) := by rfl

lemma upperObj_apply (z : Fin n → ℝ) (w : L) :
    S.upperObj z w =
      fderiv ℝ (Function.uncurry S.prog.upperObj) (S.baseX, S.baseY) (z, w) := by rfl

/-- Quadratic lower-level objective `Q(z, w) = D² L_ℐ(x, y, λ)((z, w), (z, w))`. -/
noncomputable def quadObj (z : Fin n → ℝ) (w : L) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
    activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
    (S.baseX, S.baseY) (z, w) (z, w)

theorem quadObj_def (z : Fin n → ℝ) (w : L) :
    S.quadObj z w = fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
      (S.baseX, S.baseY) (z, w) (z, w) := by rfl

lemma quadObj_apply (z : Fin n → ℝ) (w : L) :
    S.quadObj z w = fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
      (S.baseX, S.baseY) (z, w) (z, w) := by rfl

/-- Unit-box constraint `-1 ≤ z_i ≤ 1` for upper direction `z`. -/
def IsUnitBoxDir (z : Fin n → ℝ) : Prop := ∀ i, -1 ≤ z i ∧ z i ≤ 1

theorem isUnitBoxDir_def (z : Fin n → ℝ) :
    IsUnitBoxDir (n := n) z = (∀ i, -1 ≤ z i ∧ z i ≤ 1) := by rfl

lemma isUnitBoxDir_iff {z : Fin n → ℝ} :
    IsUnitBoxDir (n := n) z ↔ ∀ i, -1 ≤ z i ∧ z i ≤ 1 := by rfl

/-- Lower-level feasibility of `(z, w)` in the Savard–Gauvin auxiliary subproblem:
`D_y g_q(x, y) w ≤ -D_x g_q(x, y) z` (`q ∈ ℐ`) and
`D_y f(x, y) w = -D_x f(x, y) z + D_x L_ℐ(x, y, λ) z`. -/
def IsLowerFeasible (z : Fin n → ℝ) (w : L) : Prop :=
  (∀ q ∈ S.activeIdx,
    fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY w ≤
      -(fderiv ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX z)) ∧
    fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w =
      -(fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z) +
        fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
          S.baseX z

theorem isLowerFeasible_def (z : Fin n → ℝ) (w : L) :
    S.IsLowerFeasible z w =
      ((∀ q ∈ S.activeIdx,
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY w ≤
          -(fderiv ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX z)) ∧
        fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w =
          -(fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z) +
            fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
              S.baseX z) := by rfl

lemma isLowerFeasible_iff {z : Fin n → ℝ} {w : L} :
    S.IsLowerFeasible z w ↔
      (∀ q ∈ S.activeIdx,
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY w ≤
          -(fderiv ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX z)) ∧
        fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w =
          -(fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z) +
            fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
              S.baseX z := by rfl

/-- Lower-level optimality of `w` for fixed `z` in the Savard–Gauvin auxiliary subproblem. -/
def IsLowerOptimal (z : Fin n → ℝ) (w : L) : Prop :=
  S.IsLowerFeasible z w ∧ ∀ w', S.IsLowerFeasible z w' → S.quadObj z w ≤ S.quadObj z w'

theorem isLowerOptimal_def (z : Fin n → ℝ) (w : L) :
    S.IsLowerOptimal z w =
      (S.IsLowerFeasible z w ∧
        ∀ w', S.IsLowerFeasible z w' → S.quadObj z w ≤ S.quadObj z w') := by
  rfl

lemma isLowerOptimal_iff {z : Fin n → ℝ} {w : L} :
    S.IsLowerOptimal z w ↔
      S.IsLowerFeasible z w ∧ ∀ w', S.IsLowerFeasible z w' → S.quadObj z w ≤ S.quadObj z w' := by
  rfl

private lemma hasFDerivAt_inl_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (y : F) :
    HasFDerivAt (fun x' : E ↦ (x', y)) (ContinuousLinearMap.inl ℝ E F) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)

private lemma hasFDerivAt_const_inr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (y : F) :
    HasFDerivAt (fun y' : F ↦ (x, y')) (ContinuousLinearMap.inr ℝ E F) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)

private lemma fderiv_uncurry_eq_partial_add (ϕ : (Fin n → ℝ) → L → ℝ)
    (hϕ : DifferentiableAt ℝ (Function.uncurry ϕ) (S.baseX, S.baseY)) (z : Fin n → ℝ) (w : L) :
    fderiv ℝ (Function.uncurry ϕ) (S.baseX, S.baseY) (z, w) =
      fderiv ℝ (fun x' ↦ ϕ x' S.baseY) S.baseX z +
        fderiv ℝ (fun y' ↦ ϕ S.baseX y') S.baseY w := by
  have h1 : HasFDerivAt (fun x' ↦ ϕ x' S.baseY)
      ((fderiv ℝ (Function.uncurry ϕ) (S.baseX, S.baseY)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) L)) S.baseX := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hϕ.hasFDerivAt.comp S.baseX (hasFDerivAt_inl_const S.baseX S.baseY)
  have h2 : HasFDerivAt (fun y' ↦ ϕ S.baseX y')
      ((fderiv ℝ (Function.uncurry ϕ) (S.baseX, S.baseY)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) L)) S.baseY := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hϕ.hasFDerivAt.comp S.baseY (hasFDerivAt_const_inr S.baseX S.baseY)
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← map_add]
  congr 1
  ext i <;> simp

/-- Under lower Lagrangian stationarity `D_y L_ℐ(x, y, λ) = 0`, the Savard–Gauvin equality
constraint is equivalent to linearized complementarity
`∑ q ∈ ℐ, λ_q D g_q(x, y)(z, w) = 0`. -/
theorem eq_constraint_iff_linearized_compl
    (hf : DifferentiableAt ℝ (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg : ∀ q ∈ S.activeIdx,
      DifferentiableAt ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    (hstat : fderiv ℝ (fun y' ↦
      activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) S.baseY = 0)
    (z : Fin n → ℝ) (w : L) :
    fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w =
      -(fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z) +
        fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
          S.baseX z ↔
      ∑ q ∈ S.activeIdx, S.multipliers q *
        fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w) = 0 := by
  have hf_x : DifferentiableAt ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hf.hasFDerivAt.comp S.baseX (hasFDerivAt_inl_const S.baseX S.baseY)).differentiableAt
  have hf_y : DifferentiableAt ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hf.hasFDerivAt.comp S.baseY (hasFDerivAt_const_inr S.baseX S.baseY)).differentiableAt
  have hg_x : ∀ q ∈ S.activeIdx,
      DifferentiableAt ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX := fun q hq ↦ by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      ((hg q hq).hasFDerivAt.comp S.baseX
        (hasFDerivAt_inl_const S.baseX S.baseY)).differentiableAt
  have hg_y : ∀ q ∈ S.activeIdx,
      DifferentiableAt ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY := fun q hq ↦ by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      ((hg q hq).hasFDerivAt.comp S.baseY
        (hasFDerivAt_const_inr S.baseX S.baseY)).differentiableAt
  have hLx_fd : HasFDerivAt
      (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
      (fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX +
        ∑ q ∈ S.activeIdx,
          S.multipliers q • fderiv ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX)
      S.baseX := by
    simp only [activeLagrangian_apply]
    refine hf_x.hasFDerivAt.add (HasFDerivAt.fun_sum fun q hq ↦ ?_)
    exact (hg_x q hq).hasFDerivAt.const_mul (S.multipliers q)
  have hLy_fd : HasFDerivAt
      (fun y' ↦ activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers)
      (fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY +
        ∑ q ∈ S.activeIdx,
          S.multipliers q • fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY)
      S.baseY := by
    simp only [activeLagrangian_apply]
    refine hf_y.hasFDerivAt.add (HasFDerivAt.fun_sum fun q hq ↦ ?_)
    exact (hg_y q hq).hasFDerivAt.const_mul (S.multipliers q)
  have hLx_z :
      fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers) S.baseX z =
        fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z +
          ∑ q ∈ S.activeIdx,
            S.multipliers q * fderiv ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX z := by
    rw [hLx_fd.fderiv]; simp
  have hLy_w :
      fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w +
        ∑ q ∈ S.activeIdx,
          S.multipliers q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY w = 0 := by
    have h0 := congr_arg (fun T : StrongDual ℝ L ↦ T w) hstat
    rw [hLy_fd.fderiv] at h0
    simpa using h0
  have hsum_eq : ∑ q ∈ S.activeIdx, S.multipliers q *
      fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w) =
      (∑ q ∈ S.activeIdx, S.multipliers q *
        fderiv ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX z) +
      (∑ q ∈ S.activeIdx, S.multipliers q *
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [S.fderiv_uncurry_eq_partial_add (S.prog.lowerCon q) (hg q hq) z w, mul_add]
  rw [hLx_z, hsum_eq]
  constructor <;> (intro heq; linarith)

/-- When `λ_q ≥ 0` and `D g_q(x, y)(z, w) ≤ 0` for all `q ∈ ℐ`, the Savard–Gauvin equality
constraint holds iff `λ_q D g_q(x, y)(z, w) = 0` termwise for all `q ∈ ℐ`. -/
theorem eq_constraint_iff_termwise_compl
    (hf : DifferentiableAt ℝ (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg : ∀ q ∈ S.activeIdx,
      DifferentiableAt ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    (hstat : fderiv ℝ (fun y' ↦
      activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) S.baseY = 0)
    {z : Fin n → ℝ} {w : L}
    (hlam : ∀ q ∈ S.activeIdx, 0 ≤ S.multipliers q)
    (hineq : ∀ q ∈ S.activeIdx,
      fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w) ≤ 0) :
    fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w =
      -(fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z) +
        fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
          S.baseX z ↔
      ∀ q ∈ S.activeIdx, S.multipliers q *
        fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w) = 0 := by
  rw [S.eq_constraint_iff_linearized_compl hf hg hstat z w]
  have hnonneg : ∀ q ∈ S.activeIdx, 0 ≤ -(S.multipliers q *
      fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w)) := fun q hq ↦ by
    have := mul_nonpos_of_nonneg_of_nonpos (hlam q hq) (hineq q hq)
    linarith
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp only [neg_eq_zero]

/-- **Path tangent validity for Savard–Gauvin**: along a right-differentiable feasible path
`t ↦ (x(t), y(t))` with multipliers `λ(t) → λ` satisfying complementarity near `0⁺`, the right
tangent `(z, w)` is lower-level feasible in the auxiliary subproblem. -/
theorem isLowerFeasible_along_path
    (hf : DifferentiableAt ℝ (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg : ∀ q ∈ S.activeIdx,
      DifferentiableAt ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    (hact : ∀ q ∈ S.activeIdx, S.prog.lowerCon q S.baseX S.baseY = 0)
    (hstat : fderiv ℝ (fun y' ↦
      activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) S.baseY = 0)
    (hlam_nn : ∀ q ∈ S.activeIdx, 0 ≤ S.multipliers q)
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → L} {z : Fin n → ℝ} {w : L}
    (hx0 : xPath 0 = S.baseX) (hy0 : yPath 0 = S.baseY)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hfeas_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), yPath t ∈ S.prog.lowerFeasibleSet (xPath t))
    {lamPath : ℝ → ιL → ℝ}
    (hlam_lim : Tendsto lamPath (𝓝[>] (0 : ℝ)) (𝓝 S.multipliers))
    (hcomp_ev : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath t q * S.prog.lowerCon q (xPath t) (yPath t) = 0) :
    S.IsLowerFeasible z w := by
  have hxy_deriv : HasDerivWithinAt (fun t ↦ (xPath t, yPath t)) (z, w) (Set.Ici 0) 0 :=
    hx_deriv.prodMk hy_deriv
  have hDg_le : ∀ q ∈ S.activeIdx,
      fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w) ≤ 0 := by
    intro q hq
    have hcomp_deriv : HasDerivWithinAt (fun t ↦ S.prog.lowerCon q (xPath t) (yPath t))
        (fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w))
        (Set.Ici 0) 0 := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (hg q hq).hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hxy_deriv
          (Prod.ext hx0.symm hy0.symm)
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hcomp_deriv).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩))
    have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        slope (fun t ↦ S.prog.lowerCon q (xPath t) (yPath t)) 0 t ≤ 0 := by
      filter_upwards [hfeas_ev, self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
      rw [slope_def_field, hx0, hy0, hact q hq, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg
        (S.prog.mem_lowerFeasibleSet_iff.mp ht q) ht_pos.le
    exact le_of_tendsto hslope hle_ev
  rw [isLowerFeasible_iff]
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · have hsum := S.fderiv_uncurry_eq_partial_add (S.prog.lowerCon q) (hg q hq) z w
    linarith [hDg_le q hq]
  · rw [S.eq_constraint_iff_termwise_compl hf hg hstat hlam_nn hDg_le]
    intro q hq
    by_cases hq_pos : S.multipliers q = 0
    · simp [hq_pos]
    · have hlam_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), lamPath t q ≠ 0 :=
        ((continuous_apply q).tendsto _ |>.comp hlam_lim).eventually (isOpen_ne.mem_nhds hq_pos)
      have hzero_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), S.prog.lowerCon q (xPath t) (yPath t) = 0 := by
        filter_upwards [hlam_ev, hcomp_ev q hq] with t ht_ne ht_mul
        exact (mul_eq_zero.mp ht_mul).resolve_left ht_ne
      have hcomp_deriv : HasDerivWithinAt (fun t ↦ S.prog.lowerCon q (xPath t) (yPath t))
          (fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w))
          (Set.Ici 0) 0 := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using
          (hg q hq).hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hxy_deriv
            (Prod.ext hx0.symm hy0.symm)
      have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hcomp_deriv).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩))
      have hzero_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          slope (fun t ↦ S.prog.lowerCon q (xPath t) (yPath t)) 0 t = 0 := by
        filter_upwards [hzero_ev] with t ht
        rw [slope_def_field, hx0, hy0, ht, hact q hq, sub_self, zero_div]
      have hderiv_zero :
          fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w) = 0 :=
        tendsto_nhds_unique hslope (tendsto_const_nhds.congr' (hzero_slope.mono fun _ h ↦ h.symm))
      rw [hderiv_zero, mul_zero]

/-- **First-order strict decrease along a feasible path**: if `D F(x, y)(z, w) < 0`, then
`F(x(t), y(t)) < F(x, y)` for all sufficiently small `t > 0`. -/
theorem strict_decrease_along_path_of_savardGauvin
    (hF : DifferentiableAt ℝ (Function.uncurry S.prog.upperObj) (S.baseX, S.baseY))
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → L} {z : Fin n → ℝ} {w : L}
    (hx0 : xPath 0 = S.baseX) (hy0 : yPath 0 = S.baseY)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hdesc : S.upperObj z w < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      S.prog.upperObj (xPath t) (yPath t) < S.prog.upperObj S.baseX S.baseY := by
  have hxy_deriv : HasDerivWithinAt (fun t ↦ (xPath t, yPath t)) (z, w) (Set.Ici 0) 0 :=
    hx_deriv.prodMk hy_deriv
  have hF_deriv : HasDerivWithinAt (fun t ↦ S.prog.upperObj (xPath t) (yPath t))
      (S.upperObj z w) (Set.Ici 0) 0 := by
    rw [upperObj_apply]
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hF.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hxy_deriv (Prod.ext hx0.symm hy0.symm)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hF_deriv).mono_left
    (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩))
  filter_upwards [hslope.eventually (Iio_mem_nhds hdesc), self_mem_nhdsWithin] with
    t ht (ht_pos : 0 < t)
  rw [slope_def_field, hx0, hy0, sub_zero] at ht
  have hmul := mul_neg_of_neg_of_pos ht ht_pos
  rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
  linarith

/-! ### Canonical `BilevelProgram` Embedding -/

/-- Canonical `BilevelProgram` embedding of the Savard–Gauvin auxiliary linear-quadratic
subproblem on `(Fin n → ℝ) × L`, encoding unit-box upper bounds `-1 ≤ z_i ≤ 1` via
`Fin n ⊕ Fin n` and active linearized inequalities plus the equality constraint via
`{q // q ∈ S.activeIdx} ⊕ Bool`. -/
noncomputable def toBilevelProgram :
    BilevelProgram (Fin n → ℝ) L (Fin n ⊕ Fin n) ({q // q ∈ S.activeIdx} ⊕ Bool) where
  upperObj := S.upperObj
  lowerObj := S.quadObj
  upperCon
    | .inl i, z, _ => -1 - z i
    | .inr i, z, _ => z i - 1
  lowerCon
    | .inl q, z, w =>
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q.val S.baseX y') S.baseY w +
          fderiv ℝ (fun x' ↦ S.prog.lowerCon q.val x' S.baseY) S.baseX z
    | .inr false, z, w =>
        fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w +
          fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z -
          fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
            S.baseX z
    | .inr true, z, w =>
        -(fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w +
          fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z -
          fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
            S.baseX z)

@[simp, grind =]
lemma toBilevelProgram_upperObj (z : Fin n → ℝ) (w : L) :
    S.toBilevelProgram.upperObj z w = S.upperObj z w := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerObj (z : Fin n → ℝ) (w : L) :
    S.toBilevelProgram.lowerObj z w = S.quadObj z w := by rfl

@[simp, grind =]
lemma toBilevelProgram_upperCon_inl (i : Fin n) (z : Fin n → ℝ) (w : L) :
    S.toBilevelProgram.upperCon (.inl i) z w = -1 - z i := by rfl

@[simp, grind =]
lemma toBilevelProgram_upperCon_inr (i : Fin n) (z : Fin n → ℝ) (w : L) :
    S.toBilevelProgram.upperCon (.inr i) z w = z i - 1 := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerCon_inl (q : {q // q ∈ S.activeIdx}) (z : Fin n → ℝ) (w : L) :
    S.toBilevelProgram.lowerCon (.inl q) z w =
      fderiv ℝ (fun y' ↦ S.prog.lowerCon q.val S.baseX y') S.baseY w +
        fderiv ℝ (fun x' ↦ S.prog.lowerCon q.val x' S.baseY) S.baseX z := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerCon_inr_false (z : Fin n → ℝ) (w : L) :
    S.toBilevelProgram.lowerCon (.inr false) z w =
      fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w +
        fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z -
        fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
          S.baseX z := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerCon_inr_true (z : Fin n → ℝ) (w : L) :
    S.toBilevelProgram.lowerCon (.inr true) z w =
      -(fderiv ℝ (fun y' ↦ S.prog.lowerObj S.baseX y') S.baseY w +
        fderiv ℝ (fun x' ↦ S.prog.lowerObj x' S.baseY) S.baseX z -
        fderiv ℝ (fun x' ↦ activeLagrangian S.prog S.activeIdx x' S.baseY S.multipliers)
          S.baseX z) := by rfl

/-- Upper-level feasibility in `S.toBilevelProgram` is equivalent to `IsUnitBoxDir z`. -/
theorem toBilevelProgram_upperFeas_iff {z : Fin n → ℝ} {w : L} :
    (∀ p, S.toBilevelProgram.upperCon p z w ≤ 0) ↔ IsUnitBoxDir z := by
  rw [isUnitBoxDir_iff]
  constructor
  · intro h i
    have h1 := h (.inl i)
    have h2 := h (.inr i)
    simp only [toBilevelProgram_upperCon_inl, toBilevelProgram_upperCon_inr] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro h (i | i)
    · simp only [toBilevelProgram_upperCon_inl]; linarith [(h i).1]
    · simp only [toBilevelProgram_upperCon_inr]; linarith [(h i).2]

/-- Lower-level feasibility in `S.toBilevelProgram` coincides with `S.IsLowerFeasible z w`. -/
theorem toBilevelProgram_lowerFeasibleSet_iff {z : Fin n → ℝ} {w : L} :
    w ∈ S.toBilevelProgram.lowerFeasibleSet z ↔ S.IsLowerFeasible z w := by
  rw [BilevelProgram.mem_lowerFeasibleSet_iff, isLowerFeasible_iff]
  constructor
  · intro h
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · have hq0 := h (.inl ⟨q, hq⟩)
      simp only [toBilevelProgram_lowerCon_inl] at hq0
      linarith
    · have hf := h (.inr false)
      have ht := h (.inr true)
      simp only [toBilevelProgram_lowerCon_inr_false, toBilevelProgram_lowerCon_inr_true] at hf ht
      linarith
  · rintro ⟨hineq, heq⟩ idx
    rcases idx with ⟨q, hq⟩ | (_ | _)
    · simp only [toBilevelProgram_lowerCon_inl]; linarith [hineq q hq]
    · simp only [toBilevelProgram_lowerCon_inr_false]; linarith
    · simp only [toBilevelProgram_lowerCon_inr_true]; linarith

/-- Reaction-set membership in `S.toBilevelProgram` coincides with `S.IsLowerOptimal z w`. -/
theorem mem_toBilevelProgram_reactionSet_iff {z : Fin n → ℝ} {w : L} :
    w ∈ S.toBilevelProgram.reactionSet z ↔ S.IsLowerOptimal z w := by
  simp only [BilevelProgram.mem_reactionSet_iff, S.toBilevelProgram_lowerFeasibleSet_iff,
    toBilevelProgram_lowerObj, isLowerOptimal_iff]

/-- Inducible-region membership in `S.toBilevelProgram` coincides with `IsUnitBoxDir z` and
`S.IsLowerOptimal z w`. -/
theorem mem_toBilevelProgram_inducibleRegion_iff {z : Fin n → ℝ} {w : L} :
    (z, w) ∈ S.toBilevelProgram.inducibleRegion ↔ IsUnitBoxDir z ∧ S.IsLowerOptimal z w := by
  rw [BilevelProgram.mem_inducibleRegion_iff, BilevelProgram.mem_constraintSet_iff,
    S.mem_toBilevelProgram_reactionSet_iff, S.toBilevelProgram_upperFeas_iff]
  have hfeas : (∀ q, S.toBilevelProgram.lowerCon q z w ≤ 0) ↔ S.IsLowerFeasible z w := by
    rw [← BilevelProgram.mem_lowerFeasibleSet_iff, S.toBilevelProgram_lowerFeasibleSet_iff]
  rw [hfeas, isLowerOptimal_iff]
  tauto

/-- Optimistic optimality in `S.toBilevelProgram` coincides with minimizing `S.upperObj` over
unit-box directions `z` and lower-optimal shifts `w`. -/
theorem toBilevelProgram_isOptimisticOptimum_iff {z : Fin n → ℝ} {w : L} :
    S.toBilevelProgram.IsOptimisticOptimum (z, w) ↔
      (IsUnitBoxDir z ∧ S.IsLowerOptimal z w) ∧
        ∀ z' w', IsUnitBoxDir z' → S.IsLowerOptimal z' w' →
          S.upperObj z w ≤ S.upperObj z' w' := by
  rw [BilevelProgram.isOptimisticOptimum_iff, S.mem_toBilevelProgram_inducibleRegion_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z' w' hz' hw' ↦ ?_, fun h p hp ↦ ?_⟩
  · simpa only [toBilevelProgram_upperObj] using
      h (z', w') (S.mem_toBilevelProgram_inducibleRegion_iff.mpr ⟨hz', hw'⟩)
  · rcases p with ⟨z', w'⟩
    rcases S.mem_toBilevelProgram_inducibleRegion_iff.mp hp with ⟨hz', hw'⟩
    simpa only [toBilevelProgram_upperObj] using h z' w' hz' hw'

/-! ### Lower-Level QP Optimality and Uniqueness Along Right-Differentiable KKT Paths -/

/-- `C^2` regularity of `f` and active `g_q` at `(x, y)` implies `C^2` regularity of the active
Lagrangian `(x', y') ↦ L_ℐ(x', y', λ)` at `(x, y)`. -/
theorem contDiffAt_activeLagrangian
    (hf : ContDiffAt ℝ 2 (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg : ∀ q ∈ S.activeIdx,
      ContDiffAt ℝ 2 (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY)) :
    ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers) (S.baseX, S.baseY) := by
  have hfun : (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers) =
    fun p ↦ Function.uncurry S.prog.lowerObj p +
      ∑ q ∈ S.activeIdx, S.multipliers q • Function.uncurry (S.prog.lowerCon q) p := by
    ext ⟨x', y'⟩; simp [activeLagrangian_apply]
  rw [hfun]
  exact hf.add (ContDiffAt.sum fun q hq ↦ (hg q hq).const_smul (S.multipliers q))

/-- `C^2` regularity of the active Lagrangian at `(x, y)` implies symmetry of its second Fréchet
derivative `IsSymmSndFDerivAt` at `(x, y)`. -/
theorem isSymmSndFDerivAt_activeLagrangian
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers) (S.baseX, S.baseY)) :
    IsSymmSndFDerivAt ℝ (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers) (S.baseX, S.baseY) :=
  hL.isSymmSndFDerivAt (by simp)

/-- Quadratic increment identity for `S.quadObj z` under symmetry of the second Fréchet
derivative of the active Lagrangian at `(x, y)`. -/
theorem quadObj_sub_quadObj_of_isSymmSndFDerivAt
    (hL_symm : IsSymmSndFDerivAt ℝ (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers) (S.baseX, S.baseY))
    (z : Fin n → ℝ) (w w' : L) :
    S.quadObj z w' - S.quadObj z w =
      2 * fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
          activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
          (S.baseX, S.baseY) (z, w) (0, w' - w) +
        fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
          activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
          (S.baseX, S.baseY) (0, w' - w) (0, w' - w) := by
  set B := fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
    activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers)) (S.baseX, S.baseY)
  have hpair : (z, w') = (z, w) + ((0 : Fin n → ℝ), w' - w) :=
    Prod.ext (add_zero z).symm (add_sub_cancel w w').symm
  have hsym : B (0, w' - w) (z, w) = B (z, w) (0, w' - w) :=
    hL_symm.eq (0, w' - w) (z, w)
  rw [quadObj_apply, quadObj_apply, hpair]
  simp only [map_add, add_apply]
  linarith

/-- **Uniqueness of lower-level optimal shifts under vertical positive definiteness**: if
`D² L_ℐ(x, y, λ)((0, δ), (0, δ)) > 0` for every nonzero `δ : L`, then `S.IsLowerOptimal z`
admits at most one solution for each `z`. -/
theorem unique_isLowerOptimal_of_pos_def
    (hpos : ∀ δ : L, δ ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
        activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
        (S.baseX, S.baseY) (0, δ) (0, δ))
    {z : Fin n → ℝ} {w₁ w₂ : L}
    (hw₁ : S.IsLowerOptimal z w₁) (hw₂ : S.IsLowerOptimal z w₂) : w₁ = w₂ := by
  let m : L := (2⁻¹ : ℝ) • (w₁ + w₂)
  have hm_feas : S.IsLowerFeasible z m := by
    rcases S.isLowerFeasible_iff.mp hw₁.1 with ⟨h1_ineq, h1_eq⟩
    rcases S.isLowerFeasible_iff.mp hw₂.1 with ⟨h2_ineq, h2_eq⟩
    refine S.isLowerFeasible_iff.mpr ⟨fun q hq ↦ ?_, ?_⟩
    · simp only [m, map_smul, map_add, smul_eq_mul]
      linarith [h1_ineq q hq, h2_ineq q hq]
    · simp only [m, map_smul, map_add, smul_eq_mul]
      linarith
  have hm₁ : S.quadObj z w₁ ≤ S.quadObj z m := hw₁.2 m hm_feas
  have hm₂ : S.quadObj z w₂ ≤ S.quadObj z m := hw₂.2 m hm_feas
  set B := fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
    activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers)) (S.baseX, S.baseY)
  let a : (Fin n → ℝ) × L := (z, m)
  let d : (Fin n → ℝ) × L := (2⁻¹ : ℝ) • ((0 : Fin n → ℝ), w₂ - w₁)
  have hu₁ : (z, w₁) = a - d := by
    refine Prod.ext (by simp [a, d]) ?_
    dsimp [a, d, m]
    rw [smul_add, smul_sub, add_comm ((2⁻¹ : ℝ) • w₁), sub_sub_eq_add_sub, add_assoc,
      add_sub_cancel_left, ← add_smul]
    norm_num
  have hu₂ : (z, w₂) = a + d := by
    refine Prod.ext (by simp [a, d]) ?_
    dsimp [a, d, m]
    rw [smul_add, smul_sub, add_comm ((2⁻¹ : ℝ) • w₁), add_add_sub_cancel, ← add_smul]
    norm_num
  have hpar : S.quadObj z w₁ + S.quadObj z w₂ =
      2 * S.quadObj z m + (2⁻¹ : ℝ) * B (0, w₂ - w₁) (0, w₂ - w₁) := by
    rw [quadObj_apply, quadObj_apply, quadObj_apply, hu₁, hu₂]
    change B (a - d) (a - d) + B (a + d) (a + d) = 2 * B a a + 2⁻¹ * B (0, w₂ - w₁) (0, w₂ - w₁)
    simp only [d, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hnonpos : B (0, w₂ - w₁) (0, w₂ - w₁) ≤ 0 := by linarith
  by_contra hne
  have hlt := hpos (w₂ - w₁) (sub_ne_zero.mpr (Ne.symm hne))
  linarith

private lemma kkt_bilinear_nonneg_of_isLowerFeasible
    (hf : DifferentiableAt ℝ (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg : ∀ q ∈ S.activeIdx,
      DifferentiableAt ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    (hact : ∀ q ∈ S.activeIdx, S.prog.lowerCon q S.baseX S.baseY = 0)
    (hstat : fderiv ℝ (fun y' ↦
      activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) S.baseY = 0)
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → L} {lamPath : ℝ → ιL → ℝ}
    {z : Fin n → ℝ} {w : L} {mu : ιL → ℝ}
    (hx0 : xPath 0 = S.baseX) (hy0 : yPath 0 = S.baseY)
    (hlam0 : ∀ q ∈ S.activeIdx, lamPath 0 q = S.multipliers q)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hlam_deriv : ∀ q ∈ S.activeIdx,
      HasDerivWithinAt (fun t ↦ lamPath t q) (mu q) (Set.Ici 0) 0)
    (hfeas_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), yPath t ∈ S.prog.lowerFeasibleSet (xPath t))
    (hlam_ev_nn : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ lamPath t q)
    (hcomp_ev : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath t q * S.prog.lowerCon q (xPath t) (yPath t) = 0)
    (hstat_deriv : ∀ δ : L,
      fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
        activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
        (S.baseX, S.baseY) (z, w) (0, δ) +
      ∑ q ∈ S.activeIdx,
        mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ = 0) :
    S.IsLowerFeasible z w ∧
      ∀ w', S.IsLowerFeasible z w' →
        (∀ q ∈ S.activeIdx, S.multipliers q ≠ 0 →
          fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY (w' - w) = 0) ∧
        0 ≤ fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
          activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
          (S.baseX, S.baseY) (z, w) (0, w' - w) := by
  classical
  have hIoi_sub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 := fun _ ht ↦ le_of_lt ht
  have hlam_tend : ∀ q ∈ S.activeIdx,
      Tendsto (fun t ↦ lamPath t q) (𝓝[>] (0 : ℝ)) (𝓝 (S.multipliers q)) := fun q hq ↦ by
    rw [← hlam0 q hq]
    exact (hlam_deriv q hq).continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0 hIoi_sub)
  have hlam_nn : ∀ q ∈ S.activeIdx, 0 ≤ S.multipliers q := fun q hq ↦
    ge_of_tendsto (hlam_tend q hq) (hlam_ev_nn q hq)
  let lamPath' : ℝ → ιL → ℝ :=
    fun t q ↦ if q ∈ S.activeIdx then lamPath t q else S.multipliers q
  have hlam'_lim : Tendsto lamPath' (𝓝[>] (0 : ℝ)) (𝓝 S.multipliers) := by
    rw [tendsto_pi_nhds]
    intro q
    by_cases hq : q ∈ S.activeIdx
    · simpa [lamPath', hq] using hlam_tend q hq
    · simp [lamPath', hq]
  have hcomp'_ev : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath' t q * S.prog.lowerCon q (xPath t) (yPath t) = 0 := fun q hq ↦ by
    simpa [lamPath', hq] using hcomp_ev q hq
  have hw_feas : S.IsLowerFeasible z w :=
    S.isLowerFeasible_along_path hf hg hact hstat hlam_nn hx0 hy0 hx_deriv hy_deriv hfeas_ev
      hlam'_lim hcomp'_ev
  have hstrong_eq : ∀ u, S.IsLowerFeasible z u → ∀ q ∈ S.activeIdx, S.multipliers q ≠ 0 →
      fderiv ℝ (fun x' ↦ S.prog.lowerCon q x' S.baseY) S.baseX z +
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY u = 0 := by
    intro u hu q hq hq_ne
    rcases S.isLowerFeasible_iff.mp hu with ⟨hu_ineq, hu_eq⟩
    have hDg_u : ∀ r ∈ S.activeIdx,
        fderiv ℝ (Function.uncurry (S.prog.lowerCon r)) (S.baseX, S.baseY) (z, u) ≤ 0 :=
      fun r hr ↦ by
        rw [S.fderiv_uncurry_eq_partial_add (S.prog.lowerCon r) (hg r hr) z u]
        linarith [hu_ineq r hr]
    have hterm := (S.eq_constraint_iff_termwise_compl hf hg hstat hlam_nn hDg_u).mp hu_eq q hq
    have hzero := (mul_eq_zero.mp hterm).resolve_left hq_ne
    rwa [S.fderiv_uncurry_eq_partial_add (S.prog.lowerCon q) (hg q hq) z u] at hzero
  refine ⟨hw_feas, fun w' hw'_feas ↦ ?_⟩
  have hcrit : ∀ q ∈ S.activeIdx, S.multipliers q ≠ 0 →
      fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY (w' - w) = 0 := by
    intro q hq hq_ne
    have hw1 := hstrong_eq w hw_feas q hq hq_ne
    have hw2 := hstrong_eq w' hw'_feas q hq hq_ne
    rw [map_sub]
    linarith
  have hterm_nonpos : ∀ q ∈ S.activeIdx,
      mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY (w' - w) ≤ 0 := by
    intro q hq
    by_cases hq_ne : S.multipliers q ≠ 0
    · rw [hcrit q hq hq_ne, mul_zero]
    · push Not at hq_ne
      have hslope_lim := (hasDerivWithinAt_iff_tendsto_slope.mp (hlam_deriv q hq)).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩))
      have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun t ↦ lamPath t q) 0 t := by
        filter_upwards [hlam_ev_nn q hq, self_mem_nhdsWithin] with t ht_nn (ht_pos : 0 < t)
        rw [slope_def_field, hlam0 q hq, hq_ne, sub_zero, sub_zero]
        exact div_nonneg ht_nn ht_pos.le
      have hmu_nn : 0 ≤ mu q := ge_of_tendsto hslope_lim hslope_nn
      by_cases hmu0 : mu q = 0
      · rw [hmu0, zero_mul]
      · have hmu_pos : 0 < mu q := lt_of_le_of_ne hmu_nn (Ne.symm hmu0)
        have hlam_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), lamPath t q ≠ 0 := by
          filter_upwards [hslope_lim.eventually (Ioi_mem_nhds hmu_pos), self_mem_nhdsWithin] with
            t ht_sl (ht_pos : 0 < t)
          rw [slope_def_field, hlam0 q hq, hq_ne, sub_zero, sub_zero] at ht_sl
          have hpos := mul_pos ht_sl ht_pos
          rw [div_mul_cancel₀ _ ht_pos.ne'] at hpos
          exact hpos.ne'
        have hzero_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            S.prog.lowerCon q (xPath t) (yPath t) = 0 := by
          filter_upwards [hlam_pos, hcomp_ev q hq] with t ht_ne ht_mul
          exact (mul_eq_zero.mp ht_mul).resolve_left ht_ne
        have hxy_deriv : HasDerivWithinAt (fun t ↦ (xPath t, yPath t)) (z, w) (Set.Ici 0) 0 :=
          hx_deriv.prodMk hy_deriv
        have hcomp_d : HasDerivWithinAt (fun t ↦ S.prog.lowerCon q (xPath t) (yPath t))
            (fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w))
            (Set.Ici 0) 0 := by
          simpa only [Function.comp_def, Function.uncurry_apply_pair] using
            (hg q hq).hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hxy_deriv
              (Prod.ext hx0.symm hy0.symm)
        have hsl_g := (hasDerivWithinAt_iff_tendsto_slope.mp hcomp_d).mono_left
          (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩))
        have hsl_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            slope (fun t ↦ S.prog.lowerCon q (xPath t) (yPath t)) 0 t = 0 := by
          filter_upwards [hzero_ev] with t ht
          rw [slope_def_field, hx0, hy0, ht, hact q hq, sub_self, zero_div]
        have hDg_w :
            fderiv ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY) (z, w) = 0 :=
          tendsto_nhds_unique hsl_g (tendsto_const_nhds.congr' (hsl_zero.mono fun _ h ↦ h.symm))
        rw [S.fderiv_uncurry_eq_partial_add (S.prog.lowerCon q) (hg q hq) z w] at hDg_w
        have hw'_ineq := (S.isLowerFeasible_iff.mp hw'_feas).1 q hq
        have hδ_le :
            fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY (w' - w) ≤ 0 := by
          rw [map_sub]; linarith
        exact mul_nonpos_of_nonneg_of_nonpos hmu_nn hδ_le
  have hsum_nonpos : ∑ q ∈ S.activeIdx,
      mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY (w' - w) ≤ 0 :=
    Finset.sum_nonpos hterm_nonpos
  exact ⟨hcrit, by linarith [hstat_deriv (w' - w)]⟩

/-- **Savard–Gauvin lower-level QP optimality under symmetric second derivative and differentiated
KKT stationarity**: along a right-differentiable lower-KKT path `(x(t), y(t), λ(t))` satisfying
second-order nonnegativity on the strongly active subspace, the tangent `w` solves the quadratic
lower-level subproblem for `z`. -/
theorem isLowerOptimal_of_isSymmSndFDerivAt
    (hf : DifferentiableAt ℝ (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg : ∀ q ∈ S.activeIdx,
      DifferentiableAt ℝ (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    (hact : ∀ q ∈ S.activeIdx, S.prog.lowerCon q S.baseX S.baseY = 0)
    (hstat : fderiv ℝ (fun y' ↦
      activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) S.baseY = 0)
    (hL_symm : IsSymmSndFDerivAt ℝ (fun p : (Fin n → ℝ) × L ↦
      activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers) (S.baseX, S.baseY))
    (hsosc : ∀ δ : L,
      (∀ q ∈ S.activeIdx, S.multipliers q ≠ 0 →
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ = 0) →
      0 ≤ fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
        activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
        (S.baseX, S.baseY) (0, δ) (0, δ))
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → L} {lamPath : ℝ → ιL → ℝ}
    {z : Fin n → ℝ} {w : L} {mu : ιL → ℝ}
    (hx0 : xPath 0 = S.baseX) (hy0 : yPath 0 = S.baseY)
    (hlam0 : ∀ q ∈ S.activeIdx, lamPath 0 q = S.multipliers q)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hlam_deriv : ∀ q ∈ S.activeIdx,
      HasDerivWithinAt (fun t ↦ lamPath t q) (mu q) (Set.Ici 0) 0)
    (hfeas_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), yPath t ∈ S.prog.lowerFeasibleSet (xPath t))
    (hlam_ev_nn : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ lamPath t q)
    (hcomp_ev : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath t q * S.prog.lowerCon q (xPath t) (yPath t) = 0)
    (hstat_deriv : ∀ δ : L,
      fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
        activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
        (S.baseX, S.baseY) (z, w) (0, δ) +
      ∑ q ∈ S.activeIdx,
        mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ = 0) :
    S.IsLowerOptimal z w := by
  obtain ⟨hw_feas, hbilin⟩ := S.kkt_bilinear_nonneg_of_isLowerFeasible hf hg hact hstat
    hx0 hy0 hlam0 hx_deriv hy_deriv hlam_deriv hfeas_ev hlam_ev_nn hcomp_ev hstat_deriv
  refine S.isLowerOptimal_iff.mpr ⟨hw_feas, fun w' hw'_feas ↦ ?_⟩
  rcases hbilin w' hw'_feas with ⟨hcrit, hB_zw⟩
  have hB_δδ := hsosc (w' - w) hcrit
  have hdiff := S.quadObj_sub_quadObj_of_isSymmSndFDerivAt hL_symm z w w'
  linarith

private lemma kkt_stationarity_deriv_along_c2_path
    (hf_c2 : ContDiffAt ℝ 2 (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg_c2 : ∀ q ∈ S.activeIdx,
      ContDiffAt ℝ 2 (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → L} {lamPath : ℝ → ιL → ℝ}
    {z : Fin n → ℝ} {w : L} {mu : ιL → ℝ}
    (hx0 : xPath 0 = S.baseX) (hy0 : yPath 0 = S.baseY)
    (hlam0 : ∀ q ∈ S.activeIdx, lamPath 0 q = S.multipliers q)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hlam_deriv : ∀ q ∈ S.activeIdx,
      HasDerivWithinAt (fun t ↦ lamPath t q) (mu q) (Set.Ici 0) 0)
    (hstat_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      fderiv ℝ (fun y' ↦
        activeLagrangian S.prog S.activeIdx (xPath t) y' (lamPath t)) (yPath t) = 0) :
    fderiv ℝ (fun y' ↦
        activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) S.baseY = 0 ∧
      ∀ δ : L,
        fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
          activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
          (S.baseX, S.baseY) (z, w) (0, δ) +
        ∑ q ∈ S.activeIdx,
          mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ = 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hstat0_raw : fderiv ℝ (fun y' ↦
      activeLagrangian S.prog S.activeIdx (xPath 0) y' (lamPath 0)) (yPath 0) = 0 :=
    hstat_ev.self_of_nhdsWithin h0_mem
  have hL0_eq : (fun y' ↦ activeLagrangian S.prog S.activeIdx (xPath 0) y' (lamPath 0)) =
      (fun y' ↦ activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) := by
    ext y'
    simp only [activeLagrangian_apply, hx0]
    congr 1
    exact Finset.sum_congr rfl fun q hq ↦ by rw [hlam0 q hq]
  have hstat0 : fderiv ℝ (fun y' ↦
      activeLagrangian S.prog S.activeIdx S.baseX y' S.multipliers) S.baseY = 0 := by
    rwa [hL0_eq, hy0] at hstat0_raw
  refine ⟨hstat0, fun δ ↦ ?_⟩
  let p₀ : (Fin n → ℝ) × L := (S.baseX, S.baseY)
  let f := Function.uncurry S.prog.lowerObj
  let g : ιL → (Fin n → ℝ) × L → ℝ := fun q ↦ Function.uncurry (S.prog.lowerCon q)
  let L_act : (Fin n → ℝ) × L → ℝ :=
    fun p ↦ activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers
  let ev : (((Fin n → ℝ) × L) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, δ)
  have hf_ev_diff : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ f p :=
    (hf_c2.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hg_ev_diff : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ S.activeIdx, DifferentiableAt ℝ (g q) p := by
    rw [Finset.eventually_all]
    exact fun q hq ↦
      ((hg_c2 q hq).eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hLact_fderiv_ev : fderiv ℝ L_act =ᶠ[𝓝 p₀]
      fun p ↦ fderiv ℝ f p + ∑ q ∈ S.activeIdx, S.multipliers q • fderiv ℝ (g q) p := by
    filter_upwards [hf_ev_diff, hg_ev_diff] with p hfp hgp
    have hLact_eq : L_act = fun p' ↦ f p' + ∑ q ∈ S.activeIdx, S.multipliers q * g q p' := by
      ext ⟨x', y'⟩; simp [L_act, activeLagrangian_apply, f, g]
    have hfd : HasFDerivAt L_act
        (fderiv ℝ f p + ∑ q ∈ S.activeIdx, S.multipliers q • fderiv ℝ (g q) p) p := by
      rw [hLact_eq]
      exact hfp.hasFDerivAt.add
        (HasFDerivAt.fun_sum fun q hq ↦ (hgp q hq).hasFDerivAt.const_mul (S.multipliers q))
    exact hfd.fderiv
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) p₀ :=
    hf_c2.fderiv_right_succ.differentiableAt one_ne_zero
  have hg'_diff : ∀ q ∈ S.activeIdx, DifferentiableAt ℝ (fderiv ℝ (g q)) p₀ := fun q hq ↦
    (hg_c2 q hq).fderiv_right_succ.differentiableAt one_ne_zero
  have hLact_snd : HasFDerivAt (fderiv ℝ L_act)
      (fderiv ℝ (fderiv ℝ f) p₀ +
        ∑ q ∈ S.activeIdx, S.multipliers q • fderiv ℝ (fderiv ℝ (g q)) p₀) p₀ := by
    refine (hf'_diff.hasFDerivAt.add ?_).congr_of_eventuallyEq hLact_fderiv_ev
    exact HasFDerivAt.fun_sum fun q hq ↦ (hg'_diff q hq).hasFDerivAt.const_smul (S.multipliers q)
  have hB_decomp : fderiv ℝ (fderiv ℝ L_act) p₀ (z, w) (0, δ) =
      fderiv ℝ (fderiv ℝ f) p₀ (z, w) (0, δ) +
        ∑ q ∈ S.activeIdx, S.multipliers q * fderiv ℝ (fderiv ℝ (g q)) p₀ (z, w) (0, δ) := by
    rw [hLact_snd.fderiv]
    simp
  have hxy_deriv : HasDerivWithinAt (fun t ↦ (xPath t, yPath t)) (z, w) (Set.Ici 0) 0 :=
    hx_deriv.prodMk hy_deriv
  have hxy0 : (xPath 0, yPath 0) = p₀ := Prod.ext hx0 hy0
  have hf_path_d : HasDerivWithinAt (fun t ↦ fderiv ℝ f (xPath t, yPath t) (0, δ))
      (fderiv ℝ (fderiv ℝ f) p₀ (z, w) (0, δ)) (Set.Ici 0) 0 := by
    have hcomp : HasFDerivAt (fun p ↦ fderiv ℝ f p (0, δ))
        (ev.comp (fderiv ℝ (fderiv ℝ f) p₀)) p₀ :=
      ev.hasFDerivAt.comp p₀ hf'_diff.hasFDerivAt
    simpa only [Function.comp_def, ev, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using
      hcomp.comp_hasDerivWithinAt_of_eq 0 hxy_deriv hxy0.symm
  have hg_path_d : ∀ q ∈ S.activeIdx,
      HasDerivWithinAt
        (((fun t ↦ lamPath t q) • fun t ↦ fderiv ℝ (g q) (xPath t, yPath t) (0, δ)))
        (S.multipliers q • fderiv ℝ (fderiv ℝ (g q)) p₀ (z, w) (0, δ) +
          mu q • fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ)
        (Set.Ici 0) 0 := by
    intro q hq
    have hcomp : HasFDerivAt (fun p ↦ fderiv ℝ (g q) p (0, δ))
        (ev.comp (fderiv ℝ (fderiv ℝ (g q)) p₀)) p₀ :=
      ev.hasFDerivAt.comp p₀ (hg'_diff q hq).hasFDerivAt
    have hg_d : HasDerivWithinAt (fun t ↦ fderiv ℝ (g q) (xPath t, yPath t) (0, δ))
        (fderiv ℝ (fderiv ℝ (g q)) p₀ (z, w) (0, δ)) (Set.Ici 0) 0 := by
      simpa only [Function.comp_def, ev, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using
        hcomp.comp_hasDerivWithinAt_of_eq 0 hxy_deriv hxy0.symm
    have hg0_y : fderiv ℝ (g q) p₀ (0, δ) =
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ := by
      have hg_diff0 := (hg_c2 q hq).differentiableAt two_ne_zero
      have hinr : HasFDerivAt (fun y' ↦ S.prog.lowerCon q S.baseX y')
          ((fderiv ℝ (g q) p₀).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) L)) S.baseY := by
        simpa only [Function.comp_def, g, Function.uncurry_apply_pair, p₀] using
          hg_diff0.hasFDerivAt.comp S.baseY (hasFDerivAt_const_inr S.baseX S.baseY)
      rw [hinr.fderiv]; simp
    have hsmul := (hlam_deriv q hq).smul hg_d
    rwa [hxy0, hlam0 q hq, hg0_y] at hsmul
  have htotal_d : HasDerivWithinAt
      ((fun t ↦ fderiv ℝ f (xPath t, yPath t) (0, δ)) +
        ∑ q ∈ S.activeIdx,
          ((fun t ↦ lamPath t q) • fun t ↦ fderiv ℝ (g q) (xPath t, yPath t) (0, δ)))
      (fderiv ℝ (fderiv ℝ L_act) p₀ (z, w) (0, δ) +
        ∑ q ∈ S.activeIdx,
          mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ)
      (Set.Ici 0) 0 := by
    have hadd := hf_path_d.add (HasDerivWithinAt.sum hg_path_d)
    have hval : fderiv ℝ (fderiv ℝ f) p₀ (z, w) (0, δ) +
        ∑ q ∈ S.activeIdx,
          (S.multipliers q • fderiv ℝ (fderiv ℝ (g q)) p₀ (z, w) (0, δ) +
            mu q • fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ) =
        fderiv ℝ (fderiv ℝ L_act) p₀ (z, w) (0, δ) +
          ∑ q ∈ S.activeIdx,
            mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ := by
      simp only [smul_eq_mul, Finset.sum_add_distrib, hB_decomp]
      ring
    rwa [hval] at hadd
  have hxy_lim : Tendsto (fun t ↦ (xPath t, yPath t)) (𝓝[≥] (0 : ℝ)) (𝓝 p₀) := by
    rw [← hxy0]
    exact hxy_deriv.continuousWithinAt.tendsto
  have hzero_ev :
      ((fun t ↦ fderiv ℝ f (xPath t, yPath t) (0, δ)) +
        ∑ q ∈ S.activeIdx,
          ((fun t ↦ lamPath t q) • fun t ↦ fderiv ℝ (g q) (xPath t, yPath t) (0, δ))) =ᶠ[𝓝[≥] 0]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hxy_lim.eventually hf_ev_diff, hxy_lim.eventually hg_ev_diff, hstat_ev] with
      t hft hgt hst
    have hf_yt : HasFDerivAt (fun y' ↦ S.prog.lowerObj (xPath t) y')
        ((fderiv ℝ f (xPath t, yPath t)).comp
          (ContinuousLinearMap.inr ℝ (Fin n → ℝ) L)) (yPath t) := by
      simpa only [Function.comp_def, f, Function.uncurry_apply_pair] using
        hft.hasFDerivAt.comp (yPath t) (hasFDerivAt_const_inr (xPath t) (yPath t))
    have hg_yt : ∀ q ∈ S.activeIdx, HasFDerivAt (fun y' ↦ S.prog.lowerCon q (xPath t) y')
        ((fderiv ℝ (g q) (xPath t, yPath t)).comp
          (ContinuousLinearMap.inr ℝ (Fin n → ℝ) L)) (yPath t) := fun q hq ↦ by
      simpa only [Function.comp_def, g, Function.uncurry_apply_pair] using
        (hgt q hq).hasFDerivAt.comp (yPath t) (hasFDerivAt_const_inr (xPath t) (yPath t))
    have hLt : HasFDerivAt
        (fun y' ↦ activeLagrangian S.prog S.activeIdx (xPath t) y' (lamPath t))
        (((fderiv ℝ f (xPath t, yPath t)).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) L)) +
          ∑ q ∈ S.activeIdx, lamPath t q •
            ((fderiv ℝ (g q) (xPath t, yPath t)).comp
              (ContinuousLinearMap.inr ℝ (Fin n → ℝ) L)))
        (yPath t) := by
      simp only [activeLagrangian_apply]
      exact hf_yt.add (HasFDerivAt.fun_sum fun q hq ↦ (hg_yt q hq).const_mul (lamPath t q))
    have h0 := congr_arg (fun T : StrongDual ℝ L ↦ T δ) hst
    rw [hLt.fderiv] at h0
    simpa [Finset.sum_apply] using h0
  have hconst_d : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
      (fderiv ℝ (fderiv ℝ L_act) p₀ (z, w) (0, δ) +
        ∑ q ∈ S.activeIdx,
          mu q * fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ)
      (Set.Ici 0) 0 :=
    htotal_d.congr_of_eventuallyEq hzero_ev.symm (hzero_ev.self_of_nhdsWithin h0_mem).symm
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0) hconst_d
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ))

/-- **Savard–Gauvin lower-level QP optimality along a `C^2` right-differentiable KKT path**:
if `f` and active `g_q` are `C^2` at `(x, y)`, second-order nonnegativity holds on the strongly
active subspace, and `(x(t), y(t), λ(t))` is a right-differentiable lower-KKT path near `0⁺`
with tangent `(z, w, μ)`, then `w` solves `S.IsLowerOptimal z w`. -/
theorem isLowerOptimal_along_kkt_path
    (hf_c2 : ContDiffAt ℝ 2 (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg_c2 : ∀ q ∈ S.activeIdx,
      ContDiffAt ℝ 2 (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    (hact : ∀ q ∈ S.activeIdx, S.prog.lowerCon q S.baseX S.baseY = 0)
    (hsosc : ∀ δ : L,
      (∀ q ∈ S.activeIdx, S.multipliers q ≠ 0 →
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ = 0) →
      0 ≤ fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
        activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
        (S.baseX, S.baseY) (0, δ) (0, δ))
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → L} {lamPath : ℝ → ιL → ℝ}
    {z : Fin n → ℝ} {w : L} {mu : ιL → ℝ}
    (hx0 : xPath 0 = S.baseX) (hy0 : yPath 0 = S.baseY)
    (hlam0 : ∀ q ∈ S.activeIdx, lamPath 0 q = S.multipliers q)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hlam_deriv : ∀ q ∈ S.activeIdx,
      HasDerivWithinAt (fun t ↦ lamPath t q) (mu q) (Set.Ici 0) 0)
    (hfeas_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), yPath t ∈ S.prog.lowerFeasibleSet (xPath t))
    (hlam_ev_nn : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ lamPath t q)
    (hcomp_ev : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath t q * S.prog.lowerCon q (xPath t) (yPath t) = 0)
    (hstat_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      fderiv ℝ (fun y' ↦
        activeLagrangian S.prog S.activeIdx (xPath t) y' (lamPath t)) (yPath t) = 0) :
    S.IsLowerOptimal z w := by
  obtain ⟨hstat0, hstat_deriv⟩ := S.kkt_stationarity_deriv_along_c2_path hf_c2 hg_c2
    hx0 hy0 hlam0 hx_deriv hy_deriv hlam_deriv hstat_ev
  exact S.isLowerOptimal_of_isSymmSndFDerivAt
    (hf_c2.differentiableAt two_ne_zero)
    (fun q hq ↦ (hg_c2 q hq).differentiableAt two_ne_zero)
    hact hstat0
    (S.isSymmSndFDerivAt_activeLagrangian (S.contDiffAt_activeLagrangian hf_c2 hg_c2))
    hsosc hx0 hy0 hlam0 hx_deriv hy_deriv hlam_deriv hfeas_ev hlam_ev_nn hcomp_ev hstat_deriv

/-- **Uniqueness of `IsLowerOptimal` along a KKT path under strict SOSC on the strongly active
subspace**: if `D² L_ℐ(x, y, λ)((0, δ), (0, δ)) > 0` for every nonzero `δ` annihilating strongly
active linearized constraints, then any `w'` satisfying `S.IsLowerOptimal z w'` equals the KKT
path tangent `w`. -/
theorem eq_of_isLowerOptimal_of_strict_sosc
    (hf_c2 : ContDiffAt ℝ 2 (Function.uncurry S.prog.lowerObj) (S.baseX, S.baseY))
    (hg_c2 : ∀ q ∈ S.activeIdx,
      ContDiffAt ℝ 2 (Function.uncurry (S.prog.lowerCon q)) (S.baseX, S.baseY))
    (hact : ∀ q ∈ S.activeIdx, S.prog.lowerCon q S.baseX S.baseY = 0)
    (hsosc_strict : ∀ δ : L, δ ≠ 0 →
      (∀ q ∈ S.activeIdx, S.multipliers q ≠ 0 →
        fderiv ℝ (fun y' ↦ S.prog.lowerCon q S.baseX y') S.baseY δ = 0) →
      0 < fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × L ↦
        activeLagrangian S.prog S.activeIdx p.1 p.2 S.multipliers))
        (S.baseX, S.baseY) (0, δ) (0, δ))
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → L} {lamPath : ℝ → ιL → ℝ}
    {z : Fin n → ℝ} {w : L} {mu : ιL → ℝ}
    (hx0 : xPath 0 = S.baseX) (hy0 : yPath 0 = S.baseY)
    (hlam0 : ∀ q ∈ S.activeIdx, lamPath 0 q = S.multipliers q)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hlam_deriv : ∀ q ∈ S.activeIdx,
      HasDerivWithinAt (fun t ↦ lamPath t q) (mu q) (Set.Ici 0) 0)
    (hfeas_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), yPath t ∈ S.prog.lowerFeasibleSet (xPath t))
    (hlam_ev_nn : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ lamPath t q)
    (hcomp_ev : ∀ q ∈ S.activeIdx, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath t q * S.prog.lowerCon q (xPath t) (yPath t) = 0)
    (hstat_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      fderiv ℝ (fun y' ↦
        activeLagrangian S.prog S.activeIdx (xPath t) y' (lamPath t)) (yPath t) = 0)
    {w' : L} (hw' : S.IsLowerOptimal z w') : w' = w := by
  obtain ⟨hstat0, hstat_deriv⟩ := S.kkt_stationarity_deriv_along_c2_path hf_c2 hg_c2
    hx0 hy0 hlam0 hx_deriv hy_deriv hlam_deriv hstat_ev
  obtain ⟨hw_feas, hbilin⟩ := S.kkt_bilinear_nonneg_of_isLowerFeasible
    (hf_c2.differentiableAt two_ne_zero)
    (fun q hq ↦ (hg_c2 q hq).differentiableAt two_ne_zero)
    hact hstat0 hx0 hy0 hlam0 hx_deriv hy_deriv hlam_deriv hfeas_ev hlam_ev_nn hcomp_ev
    hstat_deriv
  rcases hbilin w' hw'.1 with ⟨hcrit, hB_zw⟩
  have hL_symm := S.isSymmSndFDerivAt_activeLagrangian (S.contDiffAt_activeLagrangian hf_c2 hg_c2)
  have hdiff := S.quadObj_sub_quadObj_of_isSymmSndFDerivAt hL_symm z w w'
  have hle : S.quadObj z w' ≤ S.quadObj z w := hw'.2 w hw_feas
  by_contra hne
  have hpos := hsosc_strict (w' - w) (sub_ne_zero.mpr hne) hcrit
  linarith

end Descent

end SavardGauvinSubproblem

end

end Optimization.Bilevel
