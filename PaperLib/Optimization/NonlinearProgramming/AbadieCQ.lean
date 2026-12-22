/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.NonlinearProgramming.MFCQ

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Abadie Constraint Qualification and Variational Inequality KKT Equivalence

Abadie Constraint Qualification (ACQ) for smooth constrained optimization and variational
inequalities $\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$ and upper-bound systems
$g_i(x) \le 0,\ h_j(x) = 0$:

1. **Abadie Constraint Qualification (`Optimization.NonlinearProgram.HasACQ`)**: equality between
   the Bouligand contingent tangent cone `tangentConeAt ℝ≥0 P.feasibleSet x` and the linearized
   feasible direction cone `P.linearizedFeasibleCone x`, together with implications `HasMFCQ.hasACQ`
   and `HasLICQ.hasACQ` (and $C^1$ specializations).
2. **KKT necessity, Fréchet normal cones, and variational inequality equivalence**:
   first-order cone optimality (`fderiv_obj_nonneg_of_isLocalMinOn_hasACQ`), KKT multiplier
   existence (`exists_isKKTPoint_of_isLocalMinOn_hasACQ`), polar characterization of
   `VariationalAnalysis.frechetNormalCone P.feasibleSet x`
   (`mem_frechetNormalCone_feasibleSet_iff_of_hasACQ`), and variational inequality KKT equivalence
   on convex feasible sets (`isVariationalInequalitySol_iff_exists_kkt_of_hasACQ`).
3. **Upper-bound inequality variational inequality KKT equivalence**:
   `Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_hasACQ` (and
   `isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ`) for constraints `g i x ≤ 0`
   and `h j x = 0` via the sign-flipped nonlinear program `⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩`.
4. **Affine constraint qualification**: unconditional satisfaction of Abadie CQ for affine
   constraint systems (`NonlinearProgram.hasACQ_of_affine`, `Optimization.hasACQ_upper_of_affine`,
   `Optimization.hasACQ_upper_of_exists_affine`, and
   `Optimization.convex_upperConstraintSet_of_affine`).
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: positive witness separating ACQ from MFCQ
   (`exists_hasACQ_not_hasMFCQ_fin2`) and polynomial cusp witness where ACQ fails and KKT fails at
   a global minimizer (`exists_not_hasACQ_cusp_fin2`).

## Main definitions

* `Optimization.NonlinearProgram.HasACQ`: Abadie constraint qualification at `x`
  (`tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x`).

## Main results

* `Optimization.NonlinearProgram.hasACQ_def`, `Optimization.NonlinearProgram.hasACQ_iff`:
  definitional and logical characterizations of `HasACQ`.
* `Optimization.NonlinearProgram.HasMFCQ.hasACQ`,
  `Optimization.NonlinearProgram.HasMFCQ.hasACQ_of_contDiffAt`,
  `Optimization.NonlinearProgram.HasLICQ.hasACQ`,
  `Optimization.NonlinearProgram.HasLICQ.hasACQ_of_contDiffAt`: MFCQ and LICQ imply ACQ.
* `Optimization.NonlinearProgram.fderiv_obj_nonneg_of_isLocalMinOn_hasACQ`,
  `Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_hasACQ`,
  `Optimization.NonlinearProgram.mem_frechetNormalCone_feasibleSet_iff_of_hasACQ`,
  `Optimization.NonlinearProgram.isVariationalInequalitySol_iff_exists_kkt_of_hasACQ`:
  KKT necessity, Fréchet normal cone characterization, and VI KKT equivalence under ACQ.
* `Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_hasACQ`,
  `Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ`:
  upper-bound inequality VI KKT equivalences.
* `Optimization.NonlinearProgram.hasACQ_of_affine`, `Optimization.hasACQ_upper_of_exists_affine`,
  `Optimization.hasACQ_upper_of_affine`, `Optimization.convex_upperConstraintSet_of_affine`:
  unconditional ACQ and convexity for affine constraint systems.
* `Optimization.exists_hasACQ_not_hasMFCQ_fin2`, `Optimization.exists_not_hasACQ_cusp_fin2`:
  two-dimensional separation and polynomial cusp witnesses.

## References

* J. Abadie, *On the Kuhn–Tucker theorem*, in *Nonlinear Programming* (J. Abadie, ed.),
  North-Holland, Amsterdam, 1967, pp. 21–36.
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming: Theory and Algorithms*,
  3rd ed., Wiley, Hoboken, NJ, 2006.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, vol. 317, Springer-Verlag, Berlin, 1998.
* Vu Trung Hieu, *Dimension in Polynomial Variational Inequalities*, arXiv:2001.09435 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Optimization

namespace NonlinearProgram

/-! ### 1. Abadie Constraint Qualification (`HasACQ`) and CQ Implications -/

section ACQDefs
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Abadie Constraint Qualification (ACQ)** at `x`: the Bouligand contingent tangent cone
`tangentConeAt ℝ≥0 P.feasibleSet x` equals `P.linearizedFeasibleCone x`. -/
@[expose] def HasACQ (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x

/-- Definitional unfolding of `NonlinearProgram.HasACQ`. -/
theorem hasACQ_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasACQ x = (tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x) := rfl

/-- Membership/equality characterization of `NonlinearProgram.HasACQ`. -/
@[simp, grind =] theorem hasACQ_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasACQ x ↔ tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x := Iff.rfl

end ACQDefs

section ACQFromMFCQAndLICQ
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Finite ιEq] [Finite ιIneq]

/-- **MFCQ implies Abadie CQ**: on a Banach space with finitely many constraints, at a feasible
point `x` where equality constraints are strictly differentiable and inequality constraints are
differentiable, `P.HasMFCQ x` implies `P.HasACQ x`. -/
theorem HasMFCQ.hasACQ {P : NonlinearProgram E ιEq ιIneq} {x : E} (hmfcq : P.HasMFCQ x)
    (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) : P.HasACQ x :=
  P.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ hx hEq hIneq hmfcq

/-- $C^1$ specialization of `HasMFCQ.hasACQ`. -/
theorem HasMFCQ.hasACQ_of_contDiffAt {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hmfcq : P.HasMFCQ x) (hx : P.IsFeasible x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) : P.HasACQ x :=
  hmfcq.hasACQ hx (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).differentiableAt one_ne_zero)

/-- **LICQ implies Abadie CQ**: on a Banach space with finitely many constraints, at a feasible
point `x` where equality constraints are strictly differentiable and inequality constraints are
differentiable, `P.HasLICQ x` implies `P.HasACQ x`. -/
theorem HasLICQ.hasACQ {P : NonlinearProgram E ιEq ιIneq} {x : E} (hlicq : P.HasLICQ x)
    (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) : P.HasACQ x :=
  hlicq.hasMFCQ.hasACQ hx hEq hIneq

/-- $C^1$ specialization of `HasLICQ.hasACQ`. -/
theorem HasLICQ.hasACQ_of_contDiffAt {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hlicq : P.HasLICQ x) (hx : P.IsFeasible x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) : P.HasACQ x :=
  hlicq.hasMFCQ.hasACQ_of_contDiffAt hx hEq hIneq

end ACQFromMFCQAndLICQ

/-! ### 2. KKT Necessity, Fréchet Normal Cones, and VI Equivalence under Abadie CQ -/

section AbadieKKTAndVI
variable {E ιEq ιIneq : Type*}

private lemma exists_multipliers_of_forall_linearized_nonneg_acq
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (ψ : StrongDual ℝ E)
    (hψ : ∀ v ∈ P.linearizedFeasibleCone x, 0 ≤ ψ v) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = ψ := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  obtain ⟨lamA, hlamA_nn, μ, hsum⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun j : A ↦ -(fderiv ℝ (P.ineqCon j.val) x).toLinearMap)
      (fun i : ιEq ↦ -(fderiv ℝ (P.eqCon i) x).toLinearMap)
      (-ψ.toLinearMap)).1 fun d hIneq hEq ↦ by
        have hd : d ∈ P.linearizedFeasibleCone x :=
          ⟨fun i ↦ by simpa using hEq i,
            fun j hj ↦ by simpa using hIneq ⟨j, hj⟩⟩
        simpa using hψ d hd
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then lamA ⟨j, h⟩ else 0
  have hsum_lam : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : A, lamA j • fderiv ℝ (P.ineqCon j.val) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0),
        lam j • fderiv ℝ (P.ineqCon j) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2]
    rw [hinact, add_zero]
    refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.1 hj).2⟩ : A))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.property⟩, rfl⟩)
      (fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2])
  refine ⟨μ, lam, fun j ↦ by
      dsimp only [lam]; split_ifs with h
      · exact hlamA_nn ⟨j, h⟩
      · exact le_rfl,
    fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h], ?_⟩
  rw [hsum_lam]
  ext d
  have hd := congr_arg (fun L : Module.Dual ℝ E ↦ -L d) hsum
  simpa [add_comm] using hd

/-- First-order necessary optimality condition on `P.linearizedFeasibleCone x` under Abadie CQ:
at a local minimizer `x` on `P.feasibleSet` with differentiable objective and `P.HasACQ x`,
`0 ≤ fderiv ℝ P.obj x v` for every `v ∈ P.linearizedFeasibleCone x`. -/
theorem fderiv_obj_nonneg_of_isLocalMinOn_hasACQ [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hacq : P.HasACQ x) {v : E} (hv : v ∈ P.linearizedFeasibleCone x) :
    0 ≤ fderiv ℝ P.obj x v := by
  have hnorm := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin
    hObj.hasFDerivAt
  have hv_tan : v ∈ tangentConeAt ℝ≥0 P.feasibleSet x := by
    rw [hasACQ_iff] at hacq; rw [hacq]; exact hv
  simpa using VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    hnorm hv_tan

/-- **Karush–Kuhn–Tucker first-order necessity under Abadie CQ**: at a local minimizer `x` on
`P.feasibleSet` with differentiable objective and `P.HasACQ x`, there exist KKT multipliers
`(μ, lam)`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_hasACQ [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hacq : P.HasACQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  obtain ⟨μ, lam, hnn, hcomp, hsplit⟩ := exists_multipliers_of_forall_linearized_nonneg_acq P
    (fderiv ℝ P.obj x) fun _ hv ↦ P.fderiv_obj_nonneg_of_isLocalMinOn_hasACQ hx hmin hObj hacq hv
  exact ⟨μ, lam, hx, hnn, hcomp, by rw [sub_sub, hsplit, sub_self]⟩

private lemma mem_frechetNormalCone_feasibleSet_of_multipliers
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hcomp : ∀ j, lam j * P.ineqCon j x = 0) :
    -((∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)) ∈
      VariationalAnalysis.frechetNormalCone P.feasibleSet x := by
  classical
  refine ⟨hx, fun ε hε ↦ ?_⟩
  let M : ℝ := (∑ i : ιEq, |μ i|) + (∑ j : ιIneq, lam j) + 1
  have hM_pos : 0 < M := by
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (μ i)
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hlam_nn j
    linarith
  have hεM : 0 < ε / M := div_pos hε hM_pos
  have hEq_o := Filter.eventually_all.2 fun i ↦ ((hEq i).hasFDerivAt.isLittleO).bound hεM
  have hIneq_o := Filter.eventually_all.2 fun j ↦ ((hIneq j).hasFDerivAt.isLittleO).bound hεM
  filter_upwards [nhdsWithin_le_nhds hEq_o, nhdsWithin_le_nhds hIneq_o,
    self_mem_nhdsWithin (s := P.feasibleSet)] with y hyEq hyIneq hyFeas
  have hEq_bound : -∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x (y - x) ≤
      (∑ i : ιEq, |μ i|) * ((ε / M) * ‖y - x‖) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hyEq i
    rw [hyFeas.1 i, hx.1 i, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at hi
    calc -(μ i * fderiv ℝ (P.eqCon i) x (y - x))
        ≤ |μ i| * |fderiv ℝ (P.eqCon i) x (y - x)| := by
          simpa [abs_neg, abs_mul] using le_abs_self (-(μ i * fderiv ℝ (P.eqCon i) x (y - x)))
      _ ≤ |μ i| * ((ε / M) * ‖y - x‖) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hIneq_bound : -∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x (y - x) ≤
      (∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ P.activeSet x
    · have hj' := hyIneq j
      rw [show P.ineqCon j x = 0 from hj, sub_zero, Real.norm_eq_abs] at hj'
      have hneg : -fderiv ℝ (P.ineqCon j) x (y - x) ≤ (ε / M) * ‖y - x‖ := by
        linarith [(le_abs_self _).trans hj', hyFeas.2 j]
      calc -(lam j * fderiv ℝ (P.ineqCon j) x (y - x))
          = lam j * (-fderiv ℝ (P.ineqCon j) x (y - x)) := by ring
        _ ≤ lam j * ((ε / M) * ‖y - x‖) := mul_le_mul_of_nonneg_left hneg (hlam_nn j)
    · rw [(mul_eq_zero.1 (hcomp j)).resolve_right hj]; simp
  have hval : (-((∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x) +
      (∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x))) (y - x) =
      (-∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x (y - x)) +
      (-∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x (y - x)) := by simp [add_comm]
  have hcoeff : ((∑ i : ιEq, |μ i|) + ∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖) ≤
      ε * ‖y - x‖ := calc
    ((∑ i : ιEq, |μ i|) + ∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖)
        ≤ M * ((ε / M) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
            (mul_nonneg hεM.le (norm_nonneg _))
    _ = ε * ‖y - x‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hM_pos.ne']
  rw [hval]
  linarith

/-- **Fréchet normal cone representation under Abadie CQ**: at a feasible point `x` where all
constraints are Fréchet differentiable at `x` and `P.HasACQ x` holds,
`w ∈ VariationalAnalysis.frechetNormalCone P.feasibleSet x` iff
`w = -(∑ i, μ i • fderiv ℝ (P.eqCon i) x + ∑ j, lam j • fderiv ℝ (P.ineqCon j) x)` for
complementary nonnegative multipliers `(μ, lam)`. -/
theorem mem_frechetNormalCone_feasibleSet_iff_of_hasACQ
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (hacq : P.HasACQ x)
    (w : StrongDual ℝ E) :
    w ∈ VariationalAnalysis.frechetNormalCone P.feasibleSet x ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
        w = -((∑ i, μ i • fderiv ℝ (P.eqCon i) x) +
          (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)) := by
  constructor
  · intro hw
    obtain ⟨μ, lam, hnn, hcomp, hsplit⟩ := exists_multipliers_of_forall_linearized_nonneg_acq P
      (-w) fun v hv ↦ by
        have hv_tan : v ∈ tangentConeAt ℝ≥0 P.feasibleSet x := by
          rw [hasACQ_iff] at hacq; rw [hacq]; exact hv
        simpa using VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
          hw hv_tan
    exact ⟨μ, lam, hnn, hcomp, by rw [hsplit, neg_neg]⟩
  · rintro ⟨μ, lam, hlam_nn, hcomp, rfl⟩
    exact mem_frechetNormalCone_feasibleSet_of_multipliers P hx hEq hIneq hlam_nn hcomp

/-- **Variational inequality KKT equivalence under Abadie CQ on convex feasible sets**: on a
complete real inner product space, when `P.feasibleSet` is convex, `x ∈ P.feasibleSet`,
constraints are differentiable at `x`, and `P.HasACQ x` holds, `x` solves `VI(P.feasibleSet, G)`
iff there exist complementary nonnegative multipliers `(μ, lam)` representing `G x`. -/
theorem isVariationalInequalitySol_iff_exists_kkt_of_hasACQ
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {G : E → E} {x : E}
    (hconv : Convex ℝ P.feasibleSet) (hx : P.IsFeasible x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) (hacq : P.HasACQ x) :
    GameTheory.IsVariationalInequalitySol P.feasibleSet G x ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
        G x = (∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x) := by
  have hvi_iff_nc : GameTheory.IsVariationalInequalitySol P.feasibleSet G x ↔
      -(InnerProductSpace.toDual ℝ E (G x)) ∈
        VariationalAnalysis.frechetNormalCone P.feasibleSet x := by
    rw [GameTheory.isVariationalInequalitySol_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hx]
    exact ⟨fun ⟨_, h⟩ y hy ↦ by
        simpa [InnerProductSpace.toDual_apply_apply] using neg_nonpos.2 (h y hy),
      fun h ↦ ⟨hx, fun y hy ↦ by
        simpa [InnerProductSpace.toDual_apply_apply] using neg_nonpos.1 (h y hy)⟩⟩
  rw [hvi_iff_nc, P.mem_frechetNormalCone_feasibleSet_iff_of_hasACQ hx hEq hIneq hacq]
  refine exists_congr fun μ ↦ exists_congr fun lam ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x)) =
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) := by
    simp [map_add, map_sum, map_smul]
  rw [neg_inj, ← hmap]; exact (InnerProductSpace.toDual ℝ E).injective.eq_iff

end AbadieKKTAndVI

end NonlinearProgram

/-! ### 3. Upper-Bound Inequality Variational Inequality KKT Equivalence -/

section UpperBoundVIKKT

/-- **Upper-bound inequality variational inequality KKT equivalence under Abadie CQ**: for
upper-bound inequality constraints `g i x ≤ 0` and equality constraints `h j x = 0` defining a
convex feasible set `K = {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)}`, when `x ∈ K`, `g` and `h` are
differentiable at `x`, and Abadie CQ holds for `P := ⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩`,
`x` solves `VI(K, G)` iff there exist multipliers `lam ≥ 0` and `mu` with complementary slackness
`lam i * g i x = 0` and `G x + ∑ i, lam i • ∇ (g i) x + ∑ j, mu j • ∇ (h j) x = 0`. -/
theorem isVariationalInequalitySol_iff_exists_kkt_upper_of_hasACQ
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq]
    (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) {G : E → E} {x : E}
    (hconv : Convex ℝ {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)})
    (hx : x ∈ {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)})
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, DifferentiableAt ℝ (h j) x)
    (hacq : (⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩ : NonlinearProgram E ιEq ιIneq).HasACQ x) :
    GameTheory.IsVariationalInequalitySol {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)} G x ↔
      ∃ (lam : ιIneq → ℝ) (mu : ιEq → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
        G x + (∑ i, lam i • ∇ (g i) x) + (∑ j, mu j • ∇ (h j) x) = 0 := by
  let P : NonlinearProgram E ιEq ιIneq := ⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩
  have hfeas_eq : P.feasibleSet = {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)} := by
    ext y; simp [P, and_comm]
  have hconvP : Convex ℝ P.feasibleSet := hfeas_eq ▸ hconv
  have hxP : P.IsFeasible x := ⟨hx.2, fun i ↦ neg_nonneg.2 (hx.1 i)⟩
  have hIneqP : ∀ i, DifferentiableAt ℝ (P.ineqCon i) x := fun i ↦ (hg i).neg
  have hgrad_neg : ∀ i, ∇ (fun y ↦ -g i y) x = -∇ (g i) x := fun i ↦ by
    have h1 : HasFDerivAt (fun y ↦ -g i y) (-(InnerProductSpace.toDual ℝ E (∇ (g i) x))) x :=
      (hasGradientAt_iff_hasFDerivAt.1 (hg i).hasGradientAt).fun_neg
    rw [← map_neg] at h1
    exact (hasGradientAt_iff_hasFDerivAt.2 h1).gradient
  rw [← hfeas_eq, P.isVariationalInequalitySol_iff_exists_kkt_of_hasACQ hconvP hxP hh hIneqP hacq]
  constructor
  · rintro ⟨mu, lam, hnn, hcomp, hstat⟩
    refine ⟨lam, -mu, hnn, fun i ↦ by simpa [P] using hcomp i, ?_⟩
    have hstat' : G x = (∑ j, mu j • ∇ (h j) x) - (∑ i, lam i • ∇ (g i) x) := by
      simpa [P, hgrad_neg, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using hstat
    rw [hstat']
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    abel
  · rintro ⟨lam, mu, hnn, hcomp, hstat⟩
    refine ⟨-mu, lam, hnn, fun i ↦ by simp [P, hcomp i], ?_⟩
    have hG : G x = -((∑ i, lam i • ∇ (g i) x) + (∑ j, mu j • ∇ (h j) x)) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hstat)
    rw [hG]
    simp only [P, hgrad_neg, Pi.neg_apply, neg_smul, smul_neg, Finset.sum_neg_distrib]
    abel

/-- Set-equality variant of `Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_hasACQ`
for a named constraint set `K` with `hK : K = {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)}`. -/
theorem isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq]
    (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) {K : Set E}
    (hK : K = {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)})
    {G : E → E} {x : E}
    (hconv : Convex ℝ K) (hx : x ∈ K)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, DifferentiableAt ℝ (h j) x)
    (hacq : (⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩ : NonlinearProgram E ιEq ιIneq).HasACQ x) :
    GameTheory.IsVariationalInequalitySol K G x ↔
      ∃ (lam : ιIneq → ℝ) (mu : ιEq → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
        G x + (∑ i, lam i • ∇ (g i) x) + (∑ j, mu j • ∇ (h j) x) = 0 := by
  subst hK
  exact isVariationalInequalitySol_iff_exists_kkt_upper_of_hasACQ g h hconv hx hg hh hacq

end UpperBoundVIKKT

/-! ### 4. Abadie Constraint Qualification for Affine Systems -/

section AffineACQ

private lemma hasFDerivAt_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : StrongDual ℝ E} {c : ℝ} (hf : ∀ y, f y = L y + c) (x : E) :
    HasFDerivAt f L x := by
  have heq : f = fun z ↦ L z + c := funext hf
  rw [heq]
  exact L.hasFDerivAt.add_const c

private lemma affine_convexCombo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : StrongDual ℝ E} {c : ℝ} (hf : ∀ y, f y = L y + c)
    {y₁ y₂ : E} {a b : ℝ} (hab : a + b = 1) :
    f (a • y₁ + b • y₂) = a * f y₁ + b * f y₂ := by
  rw [hf (a • y₁ + b • y₂), hf y₁, hf y₂, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc a * L y₁ + b * L y₂ + c
      = a * L y₁ + b * L y₂ + (a + b) * c := by rw [hab, one_mul]
    _ = a * (L y₁ + c) + b * (L y₂ + c) := by ring

/-- **Abadie CQ holds unconditionally for affine constraints**: if every `P.eqCon i` and
`P.ineqCon j` is affine (`y ↦ L y + c` with `L : StrongDual ℝ E` and `c : ℝ`), and `ιIneq` is
finite, then `P.HasACQ x` holds at every feasible point `x : E`. -/
theorem NonlinearProgram.hasACQ_of_affine
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq)
    (hEq : ∀ i, ∃ (L : StrongDual ℝ E) (c : ℝ), ∀ y, P.eqCon i y = L y + c)
    (hIneq : ∀ j, ∃ (L : StrongDual ℝ E) (c : ℝ), ∀ y, P.ineqCon j y = L y + c)
    {x : E} (hx : P.IsFeasible x) : P.HasACQ x := by
  classical
  choose LEq cEq hEq_spec using hEq
  choose LIneq cIneq hIneq_spec using hIneq
  have hEq_fderiv : ∀ i y, fderiv ℝ (P.eqCon i) y = LEq i := fun i y ↦
    (hasFDerivAt_affine (hEq_spec i) y).fderiv
  have hIneq_fderiv : ∀ j y, fderiv ℝ (P.ineqCon j) y = LIneq j := fun j y ↦
    (hasFDerivAt_affine (hIneq_spec j) y).fderiv
  have hEq_diff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x := fun i ↦
    (hasFDerivAt_affine (hEq_spec i) x).differentiableAt
  have hIneq_diff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x := fun j ↦
    (hasFDerivAt_affine (hIneq_spec j) x).differentiableAt
  refine Subset.antisymm
    (P.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone hx hEq_diff hIneq_diff) ?_
  intro d hd
  have hEq_line : ∀ t : ℝ, ∀ i : ιEq, P.eqCon i (x + t • d) = 0 := fun t i ↦ by
    have hdi : LEq i d = 0 := by simpa [hEq_fderiv i x] using hd.1 i
    calc P.eqCon i (x + t • d)
        = LEq i (x + t • d) + cEq i := hEq_spec i (x + t • d)
      _ = (LEq i x + cEq i) + t * LEq i d := by rw [map_add, map_smul, smul_eq_mul]; ring
      _ = P.eqCon i x + t * 0 := by rw [← hEq_spec i x, hdi]
      _ = 0 := by rw [hx.1 i, mul_zero, add_zero]
  have hIneq_ev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), ∀ j : ιIneq, 0 ≤ P.ineqCon j (x + t • d) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet x
      · filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ))] with t (ht : 0 ≤ t)
        have hdj : 0 ≤ LIneq j d := by simpa [hIneq_fderiv j x] using hd.2 j hj
        calc (0 : ℝ) ≤ t * LIneq j d := mul_nonneg ht hdj
          _ = P.ineqCon j x + t * LIneq j d := by rw [show P.ineqCon j x = 0 from hj, zero_add]
          _ = (LIneq j x + cIneq j) + t * LIneq j d := by rw [← hIneq_spec j x]
          _ = LIneq j (x + t • d) + cIneq j := by rw [map_add, map_smul, smul_eq_mul]; ring
          _ = P.ineqCon j (x + t • d) := (hIneq_spec j (x + t • d)).symm
      · have hpos : 0 < P.ineqCon j x := hx.ineqCon_pos_of_not_mem_activeSet hj
        have hcont : Continuous (fun t : ℝ ↦ P.ineqCon j (x + t • d)) := by
          have heq : (fun t : ℝ ↦ P.ineqCon j (x + t • d)) =
              fun t : ℝ ↦ LIneq j x + t * LIneq j d + cIneq j := funext fun t ↦ by
            rw [hIneq_spec j (x + t • d), map_add, map_smul, smul_eq_mul]
          rw [heq]
          exact ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const)
        have h0 : 0 < P.ineqCon j (x + (0 : ℝ) • d) := by simpa using hpos
        exact nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (Ioi_mem_nhds h0) |>.mono
          fun _ h ↦ h.le)
  have hfeas_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ P.feasibleSet := by
    filter_upwards [hIneq_ev.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)] with t htI
    exact ⟨hEq_line t, htI⟩
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ))
    (fun t ↦ (⟨(max 0 t)⁻¹, inv_nonneg.2 (le_max_left 0 t)⟩ : ℝ≥0)) (fun t ↦ t • d) ?_ hfeas_ev ?_
  · have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.smul_const d
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
    change d = ((max 0 t)⁻¹ : ℝ) • (t • d)
    rw [max_eq_right ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- **Abadie CQ for upper-bound affine constraint systems (existential form)**: if every `g i` and
`h j` is affine and `ιIneq` is finite, Abadie CQ holds at every point satisfying `g i x ≤ 0` and
`h j x = 0`. -/
theorem hasACQ_upper_of_exists_affine
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ιIneq]
    (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ)
    (hg : ∀ i, ∃ (L : StrongDual ℝ E) (c : ℝ), ∀ y, g i y = L y + c)
    (hh : ∀ j, ∃ (L : StrongDual ℝ E) (c : ℝ), ∀ y, h j y = L y + c)
    {x : E} (hx : x ∈ {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)}) :
    (⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩ : NonlinearProgram E ιEq ιIneq).HasACQ x := by
  refine NonlinearProgram.hasACQ_of_affine ⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩ hh
    (fun i ↦ ?_) ⟨hx.2, fun i ↦ neg_nonneg.2 (hx.1 i)⟩
  obtain ⟨L, c, hgi⟩ := hg i
  exact ⟨-L, -c, fun y ↦ by simp [hgi y, add_comm]⟩

/-- **Abadie CQ for upper-bound affine constraint systems**: for `g i y = L₁ i y + c₁ i` and
`h j y = L₂ j y + c₂ j` with `L₁ i, L₂ j : StrongDual ℝ E` and `ιIneq` finite, Abadie CQ holds at
every point `x` satisfying `g i x ≤ 0` and `h j x = 0`. -/
theorem hasACQ_upper_of_affine
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ιIneq]
    (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ)
    {L₁ : ιIneq → StrongDual ℝ E} {c₁ : ιIneq → ℝ}
    {L₂ : ιEq → StrongDual ℝ E} {c₂ : ιEq → ℝ}
    (hg : ∀ i y, g i y = L₁ i y + c₁ i) (hh : ∀ j y, h j y = L₂ j y + c₂ j)
    {x : E} (hx : x ∈ {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)}) :
    (⟨fun _ ↦ 0, h, fun i y ↦ -g i y⟩ : NonlinearProgram E ιEq ιIneq).HasACQ x :=
  hasACQ_upper_of_exists_affine g h (fun i ↦ ⟨L₁ i, c₁ i, hg i⟩) (fun j ↦ ⟨L₂ j, c₂ j, hh j⟩) hx

/-- Convexity of upper-bound affine constraint sets `{y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)}`. -/
theorem convex_upperConstraintSet_of_affine
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ)
    {L₁ : ιIneq → StrongDual ℝ E} {c₁ : ιIneq → ℝ}
    {L₂ : ιEq → StrongDual ℝ E} {c₂ : ιEq → ℝ}
    (hg : ∀ i y, g i y = L₁ i y + c₁ i) (hh : ∀ j y, h j y = L₂ j y + c₂ j) :
    Convex ℝ {y | (∀ i, g i y ≤ 0) ∧ (∀ j, h j y = 0)} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [affine_convexCombo (hg i) hab]
    nlinarith [hy₁.1 i, hy₂.1 i]
  · rw [affine_convexCombo (hh j) hab, hy₁.2 j, hy₂.2 j, mul_zero, mul_zero, add_zero]

end AffineACQ

/-! ### 5. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ACQWitnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

/-- Positive witness separating Abadie CQ from MFCQ on `EuclideanSpace ℝ (Fin 2)`: two opposite
linear inequalities `y 0 ≥ 0` and `-y 0 ≥ 0` at `0` satisfy Abadie CQ (`P.HasACQ 0`) while failing
MFCQ (`¬ P.HasMFCQ 0`). -/
theorem exists_hasACQ_not_hasMFCQ_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ P.HasACQ x ∧ ¬ P.HasMFCQ x := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0, fun i ↦ Fin.elim0 i, fun j y ↦ if j = 0 then y 0 else -y 0⟩
  have hfeas : P.IsFeasible 0 := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P]⟩
  have hacq : P.HasACQ 0 := P.hasACQ_of_affine (fun i ↦ Fin.elim0 i) (fun j ↦ by
    fin_cases j
    · exact ⟨proj2 0, 0, fun y ↦ by simp [P]⟩
    · exact ⟨-proj2 0, 0, fun y ↦ by simp [P]⟩) hfeas
  have hderiv0 : fderiv ℝ (P.ineqCon 0) 0 = proj2 0 := (proj2 0).hasFDerivAt.fderiv
  have hderiv1 : fderiv ℝ (P.ineqCon 1) 0 = -proj2 0 := (proj2 0).hasFDerivAt.neg.fderiv
  have hnotmfcq : ¬ P.HasMFCQ 0 := by
    rintro ⟨-, d, -, hd⟩
    have h0 : 0 < d 0 := by simpa [hderiv0, proj2_apply] using hd 0 (by simp [P])
    have h1 : 0 < -d 0 := by simpa [hderiv1, proj2_apply] using hd 1 (by simp [P])
    linarith
  exact ⟨P, 0, hfeas, hacq, hnotmfcq⟩

/-- Negative cusp witness on `EuclideanSpace ℝ (Fin 2)` where Abadie CQ fails: for constraints
`y 1 - y 0 ^ 3 ≥ 0` and `-y 1 ≥ 0` at `0`, `(1, 0)` belongs to `P.linearizedFeasibleCone 0`
whereas every feasible point has `y 0 ≤ 0` so `(1, 0) ∉ tangentConeAt ℝ≥0 P.feasibleSet 0`; in
particular, `0` is a global minimizer of `y ↦ -y 0` on `P.feasibleSet` with no KKT multipliers. -/
theorem exists_not_hasACQ_cusp_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x ∧ ¬ P.HasACQ x ∧
        ¬ ∃ (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ), P.IsKKTPoint x μ lam := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ -y 0, fun i ↦ Fin.elim0 i, fun j y ↦ if j = 0 then y 1 - y 0 ^ 3 else -y 1⟩
  have hfeas : P.IsFeasible 0 := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P]⟩
  have hfeas_nonpos : ∀ y ∈ P.feasibleSet, y 0 ≤ 0 := fun y hy ↦ by
    have h0 : 0 ≤ y 1 - y 0 ^ 3 := by simpa [P] using hy.2 0
    have h1 : 0 ≤ -y 1 := by simpa [P] using hy.2 1
    by_contra! hpos
    linarith [pow_pos hpos 3]
  have hmin : IsMinOn P.obj P.feasibleSet 0 := fun y hy ↦ by
    change -((0 : R2) 0) ≤ -y 0
    have hy0 := hfeas_nonpos y hy
    simp only [PiLp.zero_apply, neg_zero]
    linarith
  have hderiv_obj : fderiv ℝ P.obj 0 = -proj2 0 := (proj2 0).hasFDerivAt.neg.fderiv
  have hderiv0 : fderiv ℝ (P.ineqCon 0) 0 = proj2 1 := by
    have hcube : HasFDerivAt (fun y : R2 ↦ y 0 ^ 3) (0 : StrongDual ℝ R2) 0 := by
      simpa using (HasFDerivAt.pow (proj2 0).hasFDerivAt 3 :
        HasFDerivAt (fun y : R2 ↦ (proj2 0 y) ^ 3) _ 0)
    have hsub := (proj2 1).hasFDerivAt.fun_sub hcube
    simpa [P] using hsub.fderiv
  have hderiv1 : fderiv ℝ (P.ineqCon 1) 0 = -proj2 1 := (proj2 1).hasFDerivAt.neg.fderiv
  have he0_lin : e0 ∈ P.linearizedFeasibleCone 0 :=
    ⟨fun i ↦ Fin.elim0 i, fun j _ ↦ by
      fin_cases j <;> simp [hderiv0, hderiv1, e0]⟩
  have he0_not_tan : e0 ∉ tangentConeAt ℝ≥0 P.feasibleSet 0 := by
    intro he0_tan
    rcases exists_fun_of_mem_tangentConeAt he0_tan with ⟨α, l, hl, c, d, -, hds, hcd⟩
    have hcoord_le : ∀ᶠ n in l, ((c n : ℝ) • d n) 0 ≤ 0 :=
      hds.mono fun n hn ↦ by
        have hdn : (d n) 0 ≤ 0 := hfeas_nonpos (d n) (by simpa using hn)
        simpa [Pi.smul_apply, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos (c n).coe_nonneg hdn
    have hlim : Tendsto (fun n ↦ ((c n : ℝ) • d n) 0) l (𝓝 (e0 0)) :=
      ((proj2 0).continuous.tendsto e0).comp hcd
    have hle : e0 0 ≤ 0 := le_of_tendsto hlim hcoord_le
    norm_num [e0] at hle
  have hnotacq : ¬ P.HasACQ 0 := fun hacq ↦
    he0_not_tan (hacq.symm ▸ he0_lin)
  have hnokkt : ¬ ∃ (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ), P.IsKKTPoint 0 μ lam := by
    rintro ⟨μ, lam, hkkt⟩
    have hst := hkkt.stationarity
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_two, Fin.isValue,
      hderiv_obj, hderiv0, hderiv1] at hst
    have h0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hst
    norm_num [proj2_apply, e0] at h0
  exact ⟨P, 0, hfeas, hmin, hnotacq, hnokkt⟩

end ACQWitnesses

end Optimization
