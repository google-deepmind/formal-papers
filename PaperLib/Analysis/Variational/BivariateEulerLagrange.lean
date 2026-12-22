module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bivariate Fifth-Order Euler–Lagrange Calculus and Null Lagrangians

Bivariate $(x, t)$ total differential operators, finite-dimensional jet coordinate partial
derivatives, the fifth-order bivariate Euler–Lagrange variational derivative operator, and the
null-Lagrangian theorem showing that the Euler–Lagrange operator identically annihilates every
smooth total spacetime divergence $D_x P + D_t Q$. All results are proved under standard Lean
axioms.

## Main declarations

- `Variational.jetCoordPartial`, `Variational.bivariateTotalFst`, `Variational.bivariateTotalSnd`,
  `Variational.bivariateTotalFst_bivariateTotalSnd_comm`.
- `Variational.bivariateJet5Eval`, `Variational.bivariateJet4Eval`,
  `Variational.bivariateJet2tEval`, `Variational.bivariateEulerOp5`,
  `Variational.bivariateEulerOp5_const`, `Variational.bivariateEulerOp5_smul`,
  `Variational.bivariateEulerOp5_add`.
- `Variational.bivariateDivLagrangian`, `Variational.bivariateDivLagrangian_eval`,
  `Variational.bivariateEulerOp5_bivariateDivLagrangian_eq_zero`.
- `Variational.exists_nontrivial_divLagrangian_witness`,
  `Variational.bivariateEulerOp5_half_sq_eq`, `Variational.exists_nonnull_lagrangian_witness`.

## References

* Sradharam Swain, Bikash Sahoo, Manjit Singh, *Group invariant solutions and Conservation laws
  of the nonlinear Gardner-Kawahara equation*, arXiv:2104.01427 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace Variational

open Finset Set
open scoped ContDiff Topology

/-! ### 1. Jet Coordinate Partial Derivatives and Bivariate Total Derivatives -/

/-- Coordinate partial derivative $\partial_{z_i} F(z) = \mathrm{D}F(z)(e_i)$ on `Fin n → ℝ`. -/
def jetCoordPartial {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  fderiv ℝ F z (Pi.single i 1)

/-- Definitional formula for `Variational.jetCoordPartial`. -/
theorem jetCoordPartial_def {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) :
    jetCoordPartial i F = fun z ↦ fderiv ℝ F z (Pi.single i 1) := by rfl

/-- Pointwise evaluation of `Variational.jetCoordPartial`. -/
@[simp, grind =]
theorem jetCoordPartial_apply {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    jetCoordPartial i F z = fderiv ℝ F z (Pi.single i 1) := by rfl

/-- Coordinate partial derivative of a constant function vanishes. -/
theorem jetCoordPartial_const {n : ℕ} (i : Fin n) (c : ℝ) (z : Fin n → ℝ) :
    jetCoordPartial i (fun _ ↦ c) z = 0 := by simp [jetCoordPartial_apply]

/-- Coordinate partial derivative of a coordinate projection `w ↦ w k`. -/
theorem jetCoordPartial_coord {n : ℕ} (i k : Fin n) (z : Fin n → ℝ) :
    jetCoordPartial i (fun w : Fin n → ℝ ↦ w k) z = if k = i then 1 else 0 := by
  have hd : HasFDerivAt (fun w : Fin n → ℝ ↦ w k) (ContinuousLinearMap.proj k) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt
  rw [jetCoordPartial_apply, hd.fderiv, ContinuousLinearMap.proj_apply]
  by_cases hki : k = i <;> simp [hki]

/-- Pointwise additivity of `Variational.jetCoordPartial`. -/
theorem jetCoordPartial_add {n : ℕ} (i : Fin n) {F G : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    jetCoordPartial i (fun w ↦ F w + G w) z = jetCoordPartial i F z + jetCoordPartial i G z := by
  rw [jetCoordPartial_apply, (hF.hasFDerivAt.fun_add hG.hasFDerivAt).fderiv, add_apply,
    jetCoordPartial_apply, jetCoordPartial_apply]

/-- Scalar homogeneity of `Variational.jetCoordPartial`. -/
theorem jetCoordPartial_smul {n : ℕ} (i : Fin n) (c : ℝ) {F : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) :
    jetCoordPartial i (fun w ↦ c * F w) z = c * jetCoordPartial i F z := by
  rw [jetCoordPartial_apply, (hF.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul,
    jetCoordPartial_apply]

/-- Leibniz product rule for `Variational.jetCoordPartial`. -/
theorem jetCoordPartial_mul {n : ℕ} (i : Fin n) {F G : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    jetCoordPartial i (fun w ↦ F w * G w) z =
      jetCoordPartial i F z * G z + F z * jetCoordPartial i G z := by
  rw [jetCoordPartial_apply, (hF.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, jetCoordPartial_apply,
    jetCoordPartial_apply]; ring

/-- Schwarz symmetry for coordinate partial derivatives of a `C^2` function. -/
theorem jetCoordPartial_comm {n : ℕ} (i j : Fin n) {F : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 F z) :
    jetCoordPartial i (jetCoordPartial j F) z = jetCoordPartial j (jetCoordPartial i F) z := by
  have hd (k : Fin n) : HasFDerivAt (fun w ↦ fderiv ℝ F w (Pi.single k 1))
      ((fderiv ℝ (fderiv ℝ F) z).flip (Pi.single k 1)) z :=
    ((hF.fderiv_right_succ.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const _ _)).congr_fderiv (by simp)
  rw [jetCoordPartial_apply, jetCoordPartial_apply]
  change fderiv ℝ (fun w ↦ fderiv ℝ F w (Pi.single j 1)) z (Pi.single i 1) =
    fderiv ℝ (fun w ↦ fderiv ℝ F w (Pi.single i 1)) z (Pi.single j 1)
  rw [(hd j).fderiv, (hd i).fderiv]
  exact hF.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- Bivariate total derivative $D_x F(x, t)$ along the first independent variable. -/
def bivariateTotalFst (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ F (y, p.2)) p.1

/-- Definitional formula for `Variational.bivariateTotalFst`. -/
theorem bivariateTotalFst_def (F : ℝ × ℝ → ℝ) :
    bivariateTotalFst F = fun p ↦ deriv (fun y ↦ F (y, p.2)) p.1 := by rfl

/-- Pointwise evaluation of `Variational.bivariateTotalFst`. -/
@[simp, grind =]
theorem bivariateTotalFst_apply (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateTotalFst F p = deriv (fun y ↦ F (y, p.2)) p.1 := by rfl

/-- Bivariate total derivative $D_t F(x, t)$ along the second independent variable. -/
def bivariateTotalSnd (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s ↦ F (p.1, s)) p.2

/-- Definitional formula for `Variational.bivariateTotalSnd`. -/
theorem bivariateTotalSnd_def (F : ℝ × ℝ → ℝ) :
    bivariateTotalSnd F = fun p ↦ deriv (fun s ↦ F (p.1, s)) p.2 := by rfl

/-- Pointwise evaluation of `Variational.bivariateTotalSnd`. -/
@[simp, grind =]
theorem bivariateTotalSnd_apply (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateTotalSnd F p = deriv (fun s ↦ F (p.1, s)) p.2 := by rfl

/-- Iterating `Variational.bivariateTotalFst` `k` times matches `iteratedDeriv k` in `x`. -/
theorem bivariateTotalFst_iterate_apply (k : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (bivariateTotalFst^[k] F) p = iteratedDeriv k (fun y ↦ F (y, p.2)) p.1 := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, bivariateTotalFst_def]
    exact congrFun (iteratedDeriv_succ' (f := fun y ↦ F (y, p.2)) (n := k)).symm p.1

/-- Iterating `Variational.bivariateTotalSnd` `k` times matches `iteratedDeriv k` in `t`. -/
theorem bivariateTotalSnd_iterate_apply (k : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (bivariateTotalSnd^[k] F) p = iteratedDeriv k (fun s ↦ F (p.1, s)) p.2 := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, bivariateTotalSnd_def]
    exact congrFun (iteratedDeriv_succ' (f := fun s ↦ F (p.1, s)) (n := k)).symm p.2

/-- `Variational.bivariateTotalFst` annihilates constants. -/
theorem bivariateTotalFst_const (c : ℝ) (p : ℝ × ℝ) :
    bivariateTotalFst (fun _ ↦ c) p = 0 := by simp [bivariateTotalFst_apply]

/-- `Variational.bivariateTotalSnd` annihilates constants. -/
theorem bivariateTotalSnd_const (c : ℝ) (p : ℝ × ℝ) :
    bivariateTotalSnd (fun _ ↦ c) p = 0 := by simp [bivariateTotalSnd_apply]

/-- Pointwise additivity of `Variational.bivariateTotalFst`. -/
theorem bivariateTotalFst_add {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F (y, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun y ↦ G (y, p.2)) p.1) :
    bivariateTotalFst (fun q ↦ F q + G q) p =
      bivariateTotalFst F p + bivariateTotalFst G p := deriv_add hF hG

/-- Pointwise additivity of `Variational.bivariateTotalSnd`. -/
theorem bivariateTotalSnd_add {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun s ↦ F (p.1, s)) p.2)
    (hG : DifferentiableAt ℝ (fun s ↦ G (p.1, s)) p.2) :
    bivariateTotalSnd (fun q ↦ F q + G q) p =
      bivariateTotalSnd F p + bivariateTotalSnd G p := deriv_add hF hG

/-- Scalar homogeneity of `Variational.bivariateTotalFst`. -/
theorem bivariateTotalFst_smul (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateTotalFst (fun q ↦ c * F q) p = c * bivariateTotalFst F p := by
  simp only [bivariateTotalFst_apply, deriv_const_mul_field]

/-- Scalar homogeneity of `Variational.bivariateTotalSnd`. -/
theorem bivariateTotalSnd_smul (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateTotalSnd (fun q ↦ c * F q) p = c * bivariateTotalSnd F p := by
  simp only [bivariateTotalSnd_apply, deriv_const_mul_field]

/-- Schwarz symmetry $D_x D_t F = D_t D_x F$ for `C^2` bivariate functions. -/
theorem bivariateTotalFst_bivariateTotalSnd_comm {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (p : ℝ × ℝ) :
    bivariateTotalFst (bivariateTotalSnd F) p = bivariateTotalSnd (bivariateTotalFst F) p :=
  partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ hF.contDiffOn (mem_univ p)

private lemma contDiff_totalFst {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (bivariateTotalFst F) :=
  contDiffOn_univ.mp ((by simpa using hF : ContDiff ℝ (∞ + 1) F).contDiffOn.partialFst isOpen_univ)

private lemma contDiff_totalSnd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (bivariateTotalSnd F) :=
  contDiffOn_univ.mp ((by simpa using hF : ContDiff ℝ (∞ + 1) F).contDiffOn.partialSnd isOpen_univ)

/-- Iterated first-variable total differentiation preserves `C^∞` smoothness. -/
theorem contDiff_bivariateTotalFst_iterate (k : ℕ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (bivariateTotalFst^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_totalFst ih

/-- Iterated second-variable total differentiation preserves `C^∞` smoothness. -/
theorem contDiff_bivariateTotalSnd_iterate (k : ℕ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (bivariateTotalSnd^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_totalSnd ih

/-! ### 2. Bivariate Jet Coordinates and Fifth-Order Euler–Lagrange Operator -/

/-- Fifth-order jet `(x, t, u, u_x, u_t, u_{xx}, u_{xt}, u_{tt}, u_{xxx}, u_{xxxx}, u_{xxxxx})`. -/
def bivariateJet5Eval (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 11 → ℝ :=
  ![p.1, p.2, u p, bivariateTotalFst u p, bivariateTotalSnd u p, (bivariateTotalFst^[2] u) p,
    bivariateTotalFst (bivariateTotalSnd u) p, (bivariateTotalSnd^[2] u) p,
    (bivariateTotalFst^[3] u) p, (bivariateTotalFst^[4] u) p, (bivariateTotalFst^[5] u) p]

/-- Definitional formula for `Variational.bivariateJet5Eval`. -/
theorem bivariateJet5Eval_def (u : ℝ × ℝ → ℝ) :
    bivariateJet5Eval u = fun p ↦ ![p.1, p.2, u p, bivariateTotalFst u p, bivariateTotalSnd u p,
      (bivariateTotalFst^[2] u) p, bivariateTotalFst (bivariateTotalSnd u) p,
      (bivariateTotalSnd^[2] u) p, (bivariateTotalFst^[3] u) p, (bivariateTotalFst^[4] u) p,
      (bivariateTotalFst^[5] u) p] := by rfl

/-- Pointwise evaluation of `Variational.bivariateJet5Eval`. -/
@[simp, grind =]
theorem bivariateJet5Eval_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateJet5Eval u p = ![p.1, p.2, u p, bivariateTotalFst u p, bivariateTotalSnd u p,
      (bivariateTotalFst^[2] u) p, bivariateTotalFst (bivariateTotalSnd u) p,
      (bivariateTotalSnd^[2] u) p, (bivariateTotalFst^[3] u) p, (bivariateTotalFst^[4] u) p,
      (bivariateTotalFst^[5] u) p] := by rfl

/-- Fourth-order spatial jet `(x, t, u, u_x, u_{xx}, u_{xxx}, u_{xxxx})`. -/
def bivariateJet4Eval (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 7 → ℝ :=
  ![p.1, p.2, u p, bivariateTotalFst u p, (bivariateTotalFst^[2] u) p,
    (bivariateTotalFst^[3] u) p, (bivariateTotalFst^[4] u) p]

/-- Definitional formula for `Variational.bivariateJet4Eval`. -/
theorem bivariateJet4Eval_def (u : ℝ × ℝ → ℝ) :
    bivariateJet4Eval u = fun p ↦ ![p.1, p.2, u p, bivariateTotalFst u p,
      (bivariateTotalFst^[2] u) p, (bivariateTotalFst^[3] u) p,
      (bivariateTotalFst^[4] u) p] := by rfl

/-- Pointwise evaluation of `Variational.bivariateJet4Eval`. -/
@[simp, grind =]
theorem bivariateJet4Eval_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateJet4Eval u p = ![p.1, p.2, u p, bivariateTotalFst u p,
      (bivariateTotalFst^[2] u) p, (bivariateTotalFst^[3] u) p,
      (bivariateTotalFst^[4] u) p] := by rfl

/-- First-order bivariate jet `(x, t, u, u_x, u_t)`. -/
def bivariateJet2tEval (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 5 → ℝ :=
  ![p.1, p.2, u p, bivariateTotalFst u p, bivariateTotalSnd u p]

/-- Definitional formula for `Variational.bivariateJet2tEval`. -/
theorem bivariateJet2tEval_def (u : ℝ × ℝ → ℝ) :
    bivariateJet2tEval u = fun p ↦
      ![p.1, p.2, u p, bivariateTotalFst u p, bivariateTotalSnd u p] := by rfl

/-- Pointwise evaluation of `Variational.bivariateJet2tEval`. -/
@[simp, grind =]
theorem bivariateJet2tEval_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateJet2tEval u p =
      ![p.1, p.2, u p, bivariateTotalFst u p, bivariateTotalSnd u p] := by rfl

/-- Fifth-order bivariate Euler–Lagrange operator $\mathcal{E}_u(L)$. -/
def bivariateEulerOp5 (L : (Fin 11 → ℝ) → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  jetCoordPartial 2 L (bivariateJet5Eval u p) -
    bivariateTotalFst (fun q ↦ jetCoordPartial 3 L (bivariateJet5Eval u q)) p -
    bivariateTotalSnd (fun q ↦ jetCoordPartial 4 L (bivariateJet5Eval u q)) p +
    (bivariateTotalFst^[2] (fun q ↦ jetCoordPartial 5 L (bivariateJet5Eval u q))) p +
    bivariateTotalFst (bivariateTotalSnd (fun q ↦ jetCoordPartial 6 L (bivariateJet5Eval u q))) p +
    (bivariateTotalSnd^[2] (fun q ↦ jetCoordPartial 7 L (bivariateJet5Eval u q))) p -
    (bivariateTotalFst^[3] (fun q ↦ jetCoordPartial 8 L (bivariateJet5Eval u q))) p +
    (bivariateTotalFst^[4] (fun q ↦ jetCoordPartial 9 L (bivariateJet5Eval u q))) p -
    (bivariateTotalFst^[5] (fun q ↦ jetCoordPartial 10 L (bivariateJet5Eval u q))) p

/-- Definitional formula for `Variational.bivariateEulerOp5`. -/
theorem bivariateEulerOp5_def (L : (Fin 11 → ℝ) → ℝ) (u : ℝ × ℝ → ℝ) :
    bivariateEulerOp5 L u = fun p ↦
      jetCoordPartial 2 L (bivariateJet5Eval u p) -
        bivariateTotalFst (fun q ↦ jetCoordPartial 3 L (bivariateJet5Eval u q)) p -
        bivariateTotalSnd (fun q ↦ jetCoordPartial 4 L (bivariateJet5Eval u q)) p +
        (bivariateTotalFst^[2] (fun q ↦ jetCoordPartial 5 L (bivariateJet5Eval u q))) p +
        bivariateTotalFst
          (bivariateTotalSnd (fun q ↦ jetCoordPartial 6 L (bivariateJet5Eval u q))) p +
        (bivariateTotalSnd^[2] (fun q ↦ jetCoordPartial 7 L (bivariateJet5Eval u q))) p -
        (bivariateTotalFst^[3] (fun q ↦ jetCoordPartial 8 L (bivariateJet5Eval u q))) p +
        (bivariateTotalFst^[4] (fun q ↦ jetCoordPartial 9 L (bivariateJet5Eval u q))) p -
        (bivariateTotalFst^[5] (fun q ↦ jetCoordPartial 10 L (bivariateJet5Eval u q))) p := by rfl

/-- Pointwise evaluation of `Variational.bivariateEulerOp5`. -/
@[simp, grind =]
theorem bivariateEulerOp5_apply (L : (Fin 11 → ℝ) → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateEulerOp5 L u p =
      jetCoordPartial 2 L (bivariateJet5Eval u p) -
        bivariateTotalFst (fun q ↦ jetCoordPartial 3 L (bivariateJet5Eval u q)) p -
        bivariateTotalSnd (fun q ↦ jetCoordPartial 4 L (bivariateJet5Eval u q)) p +
        (bivariateTotalFst^[2] (fun q ↦ jetCoordPartial 5 L (bivariateJet5Eval u q))) p +
        bivariateTotalFst
          (bivariateTotalSnd (fun q ↦ jetCoordPartial 6 L (bivariateJet5Eval u q))) p +
        (bivariateTotalSnd^[2] (fun q ↦ jetCoordPartial 7 L (bivariateJet5Eval u q))) p -
        (bivariateTotalFst^[3] (fun q ↦ jetCoordPartial 8 L (bivariateJet5Eval u q))) p +
        (bivariateTotalFst^[4] (fun q ↦ jetCoordPartial 9 L (bivariateJet5Eval u q))) p -
        (bivariateTotalFst^[5] (fun q ↦ jetCoordPartial 10 L (bivariateJet5Eval u q))) p := by rfl

private lemma totalFst_iter_zero (k : ℕ) :
    bivariateTotalFst^[k] (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact funext (bivariateTotalFst_const 0)

private lemma totalSnd_iter_zero (k : ℕ) :
    bivariateTotalSnd^[k] (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact funext (bivariateTotalSnd_const 0)

private lemma totalFst_iter_smul (k : ℕ) (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (bivariateTotalFst^[k] (fun q ↦ c * F q)) p = c * (bivariateTotalFst^[k] F) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih,
      bivariateTotalFst_smul]

private lemma totalSnd_iter_smul (k : ℕ) (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (bivariateTotalSnd^[k] (fun q ↦ c * F q)) p = c * (bivariateTotalSnd^[k] F) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih,
      bivariateTotalSnd_smul]

private lemma contDiff_jetCoordPartial {n : ℕ} (i : Fin n) {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (jetCoordPartial i F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_jet5 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (bivariateJet5Eval u) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> first
    | exact contDiff_fst.of_le le_top | exact contDiff_snd.of_le le_top | exact hu
    | exact contDiff_totalFst hu | exact contDiff_totalSnd hu
    | exact contDiff_bivariateTotalFst_iterate _ hu | exact contDiff_bivariateTotalSnd_iterate _ hu
    | exact contDiff_totalFst (contDiff_totalSnd hu)

private lemma contDiff_jet4 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (bivariateJet4Eval u) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> first
    | exact contDiff_fst.of_le le_top | exact contDiff_snd.of_le le_top | exact hu
    | exact contDiff_totalFst hu | exact contDiff_bivariateTotalFst_iterate _ hu

private lemma contDiff_jet2t {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (bivariateJet2tEval u) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> first
    | exact contDiff_fst.of_le le_top | exact contDiff_snd.of_le le_top | exact hu
    | exact contDiff_totalFst hu | exact contDiff_totalSnd hu

private lemma totalFst_add_fn {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    bivariateTotalFst (fun q ↦ F q + G q) =
      fun q ↦ bivariateTotalFst F q + bivariateTotalFst G q := funext fun q ↦
  bivariateTotalFst_add
    ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1)
    ((hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1)

private lemma totalSnd_add_fn {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    bivariateTotalSnd (fun q ↦ F q + G q) =
      fun q ↦ bivariateTotalSnd F q + bivariateTotalSnd G q := funext fun q ↦
  bivariateTotalSnd_add
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2)
    ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2)

private lemma totalFst_iter_add (k : ℕ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    bivariateTotalFst^[k] (fun q ↦ F q + G q) =
      fun q ↦ (bivariateTotalFst^[k] F) q + (bivariateTotalFst^[k] G) q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, totalFst_add_fn (contDiff_bivariateTotalFst_iterate k hF)
        (contDiff_bivariateTotalFst_iterate k hG)]

private lemma totalSnd_iter_add (k : ℕ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    bivariateTotalSnd^[k] (fun q ↦ F q + G q) =
      fun q ↦ (bivariateTotalSnd^[k] F) q + (bivariateTotalSnd^[k] G) q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, totalSnd_add_fn (contDiff_bivariateTotalSnd_iterate k hF)
        (contDiff_bivariateTotalSnd_iterate k hG)]

/-- `Variational.bivariateEulerOp5` annihilates every constant Lagrangian. -/
theorem bivariateEulerOp5_const (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateEulerOp5 (fun _ ↦ c) u p = 0 := by
  have hdt0 : bivariateTotalSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext (bivariateTotalSnd_const 0)
  simp only [bivariateEulerOp5_apply, jetCoordPartial_const, hdt0, bivariateTotalFst_const,
    bivariateTotalSnd_const, totalFst_iter_zero, totalSnd_iter_zero]
  ring

/-- Scalar homogeneity of `Variational.bivariateEulerOp5`. -/
theorem bivariateEulerOp5_smul (c : ℝ) {L : (Fin 11 → ℝ) → ℝ} (hL : Differentiable ℝ L)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateEulerOp5 (fun z ↦ c * L z) u p = c * bivariateEulerOp5 L u p := by
  have hp (i : Fin 11) : (fun q ↦ jetCoordPartial i (fun z ↦ c * L z) (bivariateJet5Eval u q)) =
      fun q ↦ c * jetCoordPartial i L (bivariateJet5Eval u q) :=
    funext fun q ↦ jetCoordPartial_smul i c (hL _)
  have h6 : bivariateTotalSnd (fun q ↦ c * jetCoordPartial 6 L (bivariateJet5Eval u q)) =
      fun q ↦ c * bivariateTotalSnd (fun r ↦ jetCoordPartial 6 L (bivariateJet5Eval u r)) q :=
    funext fun q ↦ bivariateTotalSnd_smul c _ q
  rw [bivariateEulerOp5_apply, bivariateEulerOp5_apply, congrFun (hp 2) p, hp 3, hp 4, hp 5,
    hp 6, hp 7, hp 8, hp 9, hp 10, h6]
  simp only [bivariateTotalFst_smul, bivariateTotalSnd_smul, totalFst_iter_smul,
    totalSnd_iter_smul]
  ring

/-- Additivity of `Variational.bivariateEulerOp5` on smooth Lagrangians and smooth fields. -/
theorem bivariateEulerOp5_add {L₁ L₂ : (Fin 11 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hL₁ : ContDiff ℝ ∞ L₁) (hL₂ : ContDiff ℝ ∞ L₂) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    bivariateEulerOp5 (fun z ↦ L₁ z + L₂ z) u p =
      bivariateEulerOp5 L₁ u p + bivariateEulerOp5 L₂ u p := by
  have hd₁ := hL₁.differentiable (by simp)
  have hd₂ := hL₂.differentiable (by simp)
  have hp (i : Fin 11) :
      (fun q ↦ jetCoordPartial i (fun z ↦ L₁ z + L₂ z) (bivariateJet5Eval u q)) =
        fun q ↦ jetCoordPartial i L₁ (bivariateJet5Eval u q) +
          jetCoordPartial i L₂ (bivariateJet5Eval u q) :=
    funext fun q ↦ jetCoordPartial_add i (hd₁ _) (hd₂ _)
  have hc₁ (i : Fin 11) : ContDiff ℝ ∞ (fun q ↦ jetCoordPartial i L₁ (bivariateJet5Eval u q)) :=
    (contDiff_jetCoordPartial i hL₁).comp (contDiff_jet5 hu)
  have hc₂ (i : Fin 11) : ContDiff ℝ ∞ (fun q ↦ jetCoordPartial i L₂ (bivariateJet5Eval u q)) :=
    (contDiff_jetCoordPartial i hL₂).comp (contDiff_jet5 hu)
  rw [bivariateEulerOp5_apply, bivariateEulerOp5_apply, bivariateEulerOp5_apply,
    congrFun (hp 2) p, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hp 10,
    totalFst_add_fn (hc₁ 3) (hc₂ 3), totalSnd_add_fn (hc₁ 4) (hc₂ 4),
    totalFst_iter_add 2 (hc₁ 5) (hc₂ 5), totalSnd_add_fn (hc₁ 6) (hc₂ 6),
    totalFst_add_fn (contDiff_totalSnd (hc₁ 6)) (contDiff_totalSnd (hc₂ 6)),
    totalSnd_iter_add 2 (hc₁ 7) (hc₂ 7), totalFst_iter_add 3 (hc₁ 8) (hc₂ 8),
    totalFst_iter_add 4 (hc₁ 9) (hc₂ 9), totalFst_iter_add 5 (hc₁ 10) (hc₂ 10)]
  ring

/-! ### 3. Total Divergence Lagrangians and the Null-Lagrangian Theorem -/

/-- Bivariate total-divergence Lagrangian $D_x P + D_t Q$ in fifth-order jet coordinates. -/
def bivariateDivLagrangian (P : (Fin 7 → ℝ) → ℝ) (Q : (Fin 5 → ℝ) → ℝ) (z : Fin 11 → ℝ) : ℝ :=
  let w₁ : Fin 7 → ℝ := ![z 0, z 1, z 2, z 3, z 5, z 8, z 9]
  let w₂ : Fin 5 → ℝ := ![z 0, z 1, z 2, z 3, z 4]
  (jetCoordPartial 0 P w₁ + z 3 * jetCoordPartial 2 P w₁ + z 5 * jetCoordPartial 3 P w₁ +
    z 8 * jetCoordPartial 4 P w₁ + z 9 * jetCoordPartial 5 P w₁ + z 10 * jetCoordPartial 6 P w₁) +
  (jetCoordPartial 1 Q w₂ + z 4 * jetCoordPartial 2 Q w₂ + z 6 * jetCoordPartial 3 Q w₂ +
    z 7 * jetCoordPartial 4 Q w₂)

/-- Definitional formula for `Variational.bivariateDivLagrangian`. -/
theorem bivariateDivLagrangian_def (P : (Fin 7 → ℝ) → ℝ) (Q : (Fin 5 → ℝ) → ℝ) :
    bivariateDivLagrangian P Q = fun z ↦
      let w₁ : Fin 7 → ℝ := ![z 0, z 1, z 2, z 3, z 5, z 8, z 9]
      let w₂ : Fin 5 → ℝ := ![z 0, z 1, z 2, z 3, z 4]
      (jetCoordPartial 0 P w₁ + z 3 * jetCoordPartial 2 P w₁ + z 5 * jetCoordPartial 3 P w₁ +
        z 8 * jetCoordPartial 4 P w₁ + z 9 * jetCoordPartial 5 P w₁ +
        z 10 * jetCoordPartial 6 P w₁) +
      (jetCoordPartial 1 Q w₂ + z 4 * jetCoordPartial 2 Q w₂ + z 6 * jetCoordPartial 3 Q w₂ +
        z 7 * jetCoordPartial 4 Q w₂) := by rfl

/-- Pointwise evaluation of `Variational.bivariateDivLagrangian`. -/
@[simp, grind =]
theorem bivariateDivLagrangian_apply (P : (Fin 7 → ℝ) → ℝ) (Q : (Fin 5 → ℝ) → ℝ)
    (z : Fin 11 → ℝ) :
    bivariateDivLagrangian P Q z =
      let w₁ : Fin 7 → ℝ := ![z 0, z 1, z 2, z 3, z 5, z 8, z 9]
      let w₂ : Fin 5 → ℝ := ![z 0, z 1, z 2, z 3, z 4]
      (jetCoordPartial 0 P w₁ + z 3 * jetCoordPartial 2 P w₁ + z 5 * jetCoordPartial 3 P w₁ +
        z 8 * jetCoordPartial 4 P w₁ + z 9 * jetCoordPartial 5 P w₁ +
        z 10 * jetCoordPartial 6 P w₁) +
      (jetCoordPartial 1 Q w₂ + z 4 * jetCoordPartial 2 Q w₂ + z 6 * jetCoordPartial 3 Q w₂ +
        z 7 * jetCoordPartial 4 Q w₂) := by rfl

private def projJet4 : (Fin 11 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin 7 ↦
    ContinuousLinearMap.proj (![(0 : Fin 11), 1, 2, 3, 5, 8, 9] j)

private def projJet2t : (Fin 11 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin 5 ↦ ContinuousLinearMap.proj (![(0 : Fin 11), 1, 2, 3, 4] j)

private lemma projJet4_apply (z : Fin 11 → ℝ) :
    projJet4 z = ![z 0, z 1, z 2, z 3, z 5, z 8, z 9] := by ext j; fin_cases j <;> rfl

private lemma projJet2t_apply (z : Fin 11 → ℝ) :
    projJet2t z = ![z 0, z 1, z 2, z 3, z 4] := by ext j; fin_cases j <;> rfl

private lemma projJet4_jet5 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    projJet4 (bivariateJet5Eval u p) = bivariateJet4Eval u p := by ext j; fin_cases j <;> rfl

private lemma projJet2t_jet5 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    projJet2t (bivariateJet5Eval u p) = bivariateJet2tEval u p := by ext j; fin_cases j <;> rfl

private def divFst (P : (Fin 7 → ℝ) → ℝ) (z : Fin 11 → ℝ) : ℝ :=
  jetCoordPartial 0 P (projJet4 z) + z 3 * jetCoordPartial 2 P (projJet4 z) +
    z 5 * jetCoordPartial 3 P (projJet4 z) + z 8 * jetCoordPartial 4 P (projJet4 z) +
    z 9 * jetCoordPartial 5 P (projJet4 z) + z 10 * jetCoordPartial 6 P (projJet4 z)

private def divSnd (Q : (Fin 5 → ℝ) → ℝ) (z : Fin 11 → ℝ) : ℝ :=
  jetCoordPartial 1 Q (projJet2t z) + z 4 * jetCoordPartial 2 Q (projJet2t z) +
    z 6 * jetCoordPartial 3 Q (projJet2t z) + z 7 * jetCoordPartial 4 Q (projJet2t z)

private lemma single_eq_smul_one {n : ℕ} (j : Fin n) (c : ℝ) :
    (Pi.single j c : Fin n → ℝ) = c • Pi.single j 1 := by
  ext k; by_cases h : k = j <;> simp [h]

private lemma deriv_comp_pi {n : ℕ} {F : (Fin n → ℝ) → ℝ} {γ : ℝ → (Fin n → ℝ)}
    (hF : ContDiff ℝ ∞ F) (hγ : ContDiff ℝ 1 γ) (s : ℝ) :
    deriv (fun t ↦ F (γ t)) s =
      ∑ j : Fin n, deriv (fun t ↦ γ t j) s * jetCoordPartial j F (γ s) := by
  have hd : HasDerivAt γ (fun j : Fin n ↦ deriv (fun t ↦ γ t j) s) s :=
    hasDerivAt_pi.mpr fun j ↦ ((contDiff_pi.mp hγ j).differentiable one_ne_zero s).hasDerivAt
  have hcomp := (hF.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s hd
  change deriv (F ∘ γ) s = _; rw [hcomp.deriv]
  conv_lhs => rw [← Finset.univ_sum_single (fun j : Fin n ↦ deriv (fun t ↦ γ t j) s)]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [single_eq_smul_one, map_smul, smul_eq_mul, jetCoordPartial_apply]

private lemma totalFst_jet4_comp {G : (Fin 7 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    bivariateTotalFst (fun q ↦ G (bivariateJet4Eval u q)) p =
      jetCoordPartial 0 G (bivariateJet4Eval u p) +
        bivariateTotalFst u p * jetCoordPartial 2 G (bivariateJet4Eval u p) +
        (bivariateTotalFst^[2] u) p * jetCoordPartial 3 G (bivariateJet4Eval u p) +
        (bivariateTotalFst^[3] u) p * jetCoordPartial 4 G (bivariateJet4Eval u p) +
        (bivariateTotalFst^[4] u) p * jetCoordPartial 5 G (bivariateJet4Eval u p) +
        (bivariateTotalFst^[5] u) p * jetCoordPartial 6 G (bivariateJet4Eval u p) := by
  have hc : bivariateTotalFst (fun q ↦ G (bivariateJet4Eval u q)) p =
      ∑ j : Fin 7, deriv (fun y ↦ bivariateJet4Eval u (y, p.2) j) p.1 *
        jetCoordPartial j G (bivariateJet4Eval u p) := by
    simpa [bivariateTotalFst_apply, Function.comp_def] using deriv_comp_pi hG
      (((contDiff_jet4 hu).of_le (by simp)).comp (contDiff_id.prodMk (contDiff_const (c := p.2))))
      p.1
  rw [hc, Fin.sum_univ_seven,
    show deriv (fun y ↦ bivariateJet4Eval u (y, p.2) 0) p.1 = 1 by simp [bivariateJet4Eval_apply],
    show deriv (fun y ↦ bivariateJet4Eval u (y, p.2) 1) p.1 = 0 by simp [bivariateJet4Eval_apply]]
  change 1 * jetCoordPartial 0 G (bivariateJet4Eval u p) +
    0 * jetCoordPartial 1 G (bivariateJet4Eval u p) +
    bivariateTotalFst u p * jetCoordPartial 2 G (bivariateJet4Eval u p) +
    (bivariateTotalFst^[2] u) p * jetCoordPartial 3 G (bivariateJet4Eval u p) +
    (bivariateTotalFst^[3] u) p * jetCoordPartial 4 G (bivariateJet4Eval u p) +
    (bivariateTotalFst^[4] u) p * jetCoordPartial 5 G (bivariateJet4Eval u p) +
    (bivariateTotalFst^[5] u) p * jetCoordPartial 6 G (bivariateJet4Eval u p) = _
  ring

private lemma totalSnd_jet2t_comp {G : (Fin 5 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    bivariateTotalSnd (fun q ↦ G (bivariateJet2tEval u q)) p =
      jetCoordPartial 1 G (bivariateJet2tEval u p) +
        bivariateTotalSnd u p * jetCoordPartial 2 G (bivariateJet2tEval u p) +
        bivariateTotalFst (bivariateTotalSnd u) p * jetCoordPartial 3 G (bivariateJet2tEval u p) +
        (bivariateTotalSnd^[2] u) p * jetCoordPartial 4 G (bivariateJet2tEval u p) := by
  have hc : bivariateTotalSnd (fun q ↦ G (bivariateJet2tEval u q)) p =
      ∑ j : Fin 5, deriv (fun s ↦ bivariateJet2tEval u (p.1, s) j) p.2 *
        jetCoordPartial j G (bivariateJet2tEval u p) := by
    simpa [bivariateTotalSnd_apply, Function.comp_def] using deriv_comp_pi hG
      (((contDiff_jet2t hu).of_le (by simp)).comp
        ((contDiff_const (c := p.1)).prodMk contDiff_id)) p.2
  rw [hc, Fin.sum_univ_five,
    show deriv (fun s ↦ bivariateJet2tEval u (p.1, s) 0) p.2 = 0 by simp [bivariateJet2tEval_apply],
    show deriv (fun s ↦ bivariateJet2tEval u (p.1, s) 1) p.2 = 1 by simp [bivariateJet2tEval_apply],
    show deriv (fun s ↦ bivariateJet2tEval u (p.1, s) 3) p.2 =
      bivariateTotalFst (bivariateTotalSnd u) p from
      (bivariateTotalFst_bivariateTotalSnd_comm (hu.of_le (by simp)) p).symm]
  change 0 * jetCoordPartial 0 G (bivariateJet2tEval u p) +
    1 * jetCoordPartial 1 G (bivariateJet2tEval u p) +
    bivariateTotalSnd u p * jetCoordPartial 2 G (bivariateJet2tEval u p) +
    bivariateTotalFst (bivariateTotalSnd u) p * jetCoordPartial 3 G (bivariateJet2tEval u p) +
    (bivariateTotalSnd^[2] u) p * jetCoordPartial 4 G (bivariateJet2tEval u p) = _
  ring

/-- Along any smooth field `u`, `Variational.bivariateDivLagrangian P Q` evaluates to
$D_x P + D_t Q$. -/
theorem bivariateDivLagrangian_eval {P : (Fin 7 → ℝ) → ℝ} {Q : (Fin 5 → ℝ) → ℝ}
    {u : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) :
    bivariateDivLagrangian P Q (bivariateJet5Eval u p) =
      bivariateTotalFst (fun q ↦ P (bivariateJet4Eval u q)) p +
        bivariateTotalSnd (fun q ↦ Q (bivariateJet2tEval u q)) p := by
  rw [totalFst_jet4_comp hP hu p, totalSnd_jet2t_comp hQ hu p]
  simp [bivariateDivLagrangian_apply, bivariateJet5Eval_apply, bivariateJet4Eval_apply,
    bivariateJet2tEval_apply]

private lemma jetCoordPartial_comp_clm {n m : ℕ} (i : Fin n)
    (T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (z : Fin n → ℝ) :
    jetCoordPartial i (fun w ↦ G (T w)) z =
      ∑ j : Fin m, T (Pi.single i 1) j * jetCoordPartial j G (T z) := by
  have hc : HasFDerivAt (fun w ↦ G (T w)) ((fderiv ℝ G (T z)).comp T) z :=
    (hG.differentiable (by simp) (T z)).hasFDerivAt.comp z T.hasFDerivAt
  rw [jetCoordPartial_apply, hc.fderiv, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← Finset.univ_sum_single (T (Pi.single i 1))]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [single_eq_smul_one, map_smul, smul_eq_mul, jetCoordPartial_apply]

private lemma jetCoordPartial_mul_clm {n m : ℕ} (i k : Fin n)
    (T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (z : Fin n → ℝ) :
    jetCoordPartial i (fun w : Fin n → ℝ ↦ w k * G (T w)) z =
      (if k = i then 1 else 0) * G (T z) +
        z k * ∑ j : Fin m, T (Pi.single i 1) j * jetCoordPartial j G (T z) := by
  rw [jetCoordPartial_mul (F := fun w : Fin n → ℝ ↦ w k) (G := fun w : Fin n → ℝ ↦ G (T w)) i
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).differentiableAt
    (((hG.differentiable (by simp)).comp T.differentiable) z),
    jetCoordPartial_coord i k z, jetCoordPartial_comp_clm i T hG z]

private lemma jetCoordPartial_divFst (i : Fin 11) {P : (Fin 7 → ℝ) → ℝ}
    (hP : ContDiff ℝ ∞ P) (z : Fin 11 → ℝ) :
    jetCoordPartial i (divFst P) z =
      (if (3 : Fin 11) = i then jetCoordPartial 2 P (projJet4 z) else 0) +
      (if (5 : Fin 11) = i then jetCoordPartial 3 P (projJet4 z) else 0) +
      (if (8 : Fin 11) = i then jetCoordPartial 4 P (projJet4 z) else 0) +
      (if (9 : Fin 11) = i then jetCoordPartial 5 P (projJet4 z) else 0) +
      (if (10 : Fin 11) = i then jetCoordPartial 6 P (projJet4 z) else 0) +
      ∑ j : Fin 7, projJet4 (Pi.single i 1) j *
        (jetCoordPartial j (jetCoordPartial 0 P) (projJet4 z) +
          z 3 * jetCoordPartial j (jetCoordPartial 2 P) (projJet4 z) +
          z 5 * jetCoordPartial j (jetCoordPartial 3 P) (projJet4 z) +
          z 8 * jetCoordPartial j (jetCoordPartial 4 P) (projJet4 z) +
          z 9 * jetCoordPartial j (jetCoordPartial 5 P) (projJet4 z) +
          z 10 * jetCoordPartial j (jetCoordPartial 6 P) (projJet4 z)) := by
  have hd (k : Fin 7) :=
    (((contDiff_jetCoordPartial k hP).differentiable (by simp)).comp projJet4.differentiable) z
  have hc (m : Fin 11) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) m).differentiableAt (x := z)
  unfold divFst; repeat rw [jetCoordPartial_add]
  any_goals repeat apply DifferentiableAt.add
  all_goals try first | exact hd _ | exact (hc _).mul (hd _)
  rw [jetCoordPartial_comp_clm i projJet4 (contDiff_jetCoordPartial 0 hP) z,
    jetCoordPartial_mul_clm i 3 projJet4 (contDiff_jetCoordPartial 2 hP) z,
    jetCoordPartial_mul_clm i 5 projJet4 (contDiff_jetCoordPartial 3 hP) z,
    jetCoordPartial_mul_clm i 8 projJet4 (contDiff_jetCoordPartial 4 hP) z,
    jetCoordPartial_mul_clm i 9 projJet4 (contDiff_jetCoordPartial 5 hP) z,
    jetCoordPartial_mul_clm i 10 projJet4 (contDiff_jetCoordPartial 6 hP) z]
  have hlc (a : ℝ) (f g : Fin 7 → ℝ) :
      ∑ j : Fin 7, a * (f j * g j) = ∑ j : Fin 7, f j * (a * g j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, hlc]
  ring

private lemma jetCoordPartial_divSnd (i : Fin 11) {Q : (Fin 5 → ℝ) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (z : Fin 11 → ℝ) :
    jetCoordPartial i (divSnd Q) z =
      (if (4 : Fin 11) = i then jetCoordPartial 2 Q (projJet2t z) else 0) +
      (if (6 : Fin 11) = i then jetCoordPartial 3 Q (projJet2t z) else 0) +
      (if (7 : Fin 11) = i then jetCoordPartial 4 Q (projJet2t z) else 0) +
      ∑ j : Fin 5, projJet2t (Pi.single i 1) j *
        (jetCoordPartial j (jetCoordPartial 1 Q) (projJet2t z) +
          z 4 * jetCoordPartial j (jetCoordPartial 2 Q) (projJet2t z) +
          z 6 * jetCoordPartial j (jetCoordPartial 3 Q) (projJet2t z) +
          z 7 * jetCoordPartial j (jetCoordPartial 4 Q) (projJet2t z)) := by
  have hd (k : Fin 5) :=
    (((contDiff_jetCoordPartial k hQ).differentiable (by simp)).comp projJet2t.differentiable) z
  have hc (m : Fin 11) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) m).differentiableAt (x := z)
  unfold divSnd; repeat rw [jetCoordPartial_add]
  any_goals repeat apply DifferentiableAt.add
  all_goals try first | exact hd _ | exact (hc _).mul (hd _)
  rw [jetCoordPartial_comp_clm i projJet2t (contDiff_jetCoordPartial 1 hQ) z,
    jetCoordPartial_mul_clm i 4 projJet2t (contDiff_jetCoordPartial 2 hQ) z,
    jetCoordPartial_mul_clm i 6 projJet2t (contDiff_jetCoordPartial 3 hQ) z,
    jetCoordPartial_mul_clm i 7 projJet2t (contDiff_jetCoordPartial 4 hQ) z]
  have hlc (a : ℝ) (f g : Fin 5 → ℝ) :
      ∑ j : Fin 5, a * (f j * g j) = ∑ j : Fin 5, f j * (a * g j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, hlc]
  ring

private lemma bivariateEulerOp5_divFst_eq_zero {P : (Fin 7 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    bivariateEulerOp5 (divFst P) u p = 0 := by
  have hP2 (w) : ContDiffAt ℝ 2 P w := (hP.of_le (by simp)).contDiffAt
  have hp4 (k : Fin 7) : ContDiff ℝ ∞ (fun q ↦ jetCoordPartial k P (bivariateJet4Eval u q)) :=
    (contDiff_jetCoordPartial k hP).comp (contDiff_jet4 hu)
  have hproj (i : Fin 11) (k : Fin 7) (hp : projJet4 (Pi.single i 1) = Pi.single k 1) :
      (fun q ↦ jetCoordPartial i (divFst P) (bivariateJet5Eval u q)) = fun q ↦
        (if (3 : Fin 11) = i then jetCoordPartial 2 P (bivariateJet4Eval u q) else 0) +
        (if (5 : Fin 11) = i then jetCoordPartial 3 P (bivariateJet4Eval u q) else 0) +
        (if (8 : Fin 11) = i then jetCoordPartial 4 P (bivariateJet4Eval u q) else 0) +
        (if (9 : Fin 11) = i then jetCoordPartial 5 P (bivariateJet4Eval u q) else 0) +
        (if (10 : Fin 11) = i then jetCoordPartial 6 P (bivariateJet4Eval u q) else 0) +
        bivariateTotalFst (fun r ↦ jetCoordPartial k P (bivariateJet4Eval u r)) q := by
    ext q
    rw [jetCoordPartial_divFst i hP, hp, projJet4_jet5,
      totalFst_jet4_comp (contDiff_jetCoordPartial k hP) hu q]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, bivariateJet5Eval_apply, Matrix.cons_val, Fin.isValue]
    rw [jetCoordPartial_comm k 0 (hP2 _), jetCoordPartial_comm k 2 (hP2 _),
      jetCoordPartial_comm k 3 (hP2 _), jetCoordPartial_comm k 4 (hP2 _),
      jetCoordPartial_comm k 5 (hP2 _), jetCoordPartial_comm k 6 (hP2 _)]
  have hzero (i : Fin 11) (hp : projJet4 (Pi.single i 1) = 0) :
      (fun q ↦ jetCoordPartial i (divFst P) (bivariateJet5Eval u q)) = fun q ↦
        (if (3 : Fin 11) = i then jetCoordPartial 2 P (bivariateJet4Eval u q) else 0) +
        (if (5 : Fin 11) = i then jetCoordPartial 3 P (bivariateJet4Eval u q) else 0) +
        (if (8 : Fin 11) = i then jetCoordPartial 4 P (bivariateJet4Eval u q) else 0) +
        (if (9 : Fin 11) = i then jetCoordPartial 5 P (bivariateJet4Eval u q) else 0) +
        (if (10 : Fin 11) = i then jetCoordPartial 6 P (bivariateJet4Eval u q) else 0) := by
    ext q; rw [jetCoordPartial_divFst i hP, hp, projJet4_jet5]; simp
  have h2 := hproj 2 2 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h3 := hproj 3 3 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h4 := hzero 4 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h5 := hproj 5 4 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h6 := hzero 6 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h7 := hzero 7 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h8 := hproj 8 5 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h9 := hproj 9 6 (by ext j; fin_cases j <;> simp [projJet4_apply])
  have h10 := hzero 10 (by ext j; fin_cases j <;> simp [projJet4_apply])
  simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hdt0 : bivariateTotalSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext (bivariateTotalSnd_const 0)
  rw [bivariateEulerOp5_apply, congrFun h2 p, h3, h4, h5, h6, h7, h8, h9, h10,
    totalFst_add_fn (hp4 2) (contDiff_totalFst (hp4 3)),
    totalFst_iter_add 2 (hp4 3) (contDiff_totalFst (hp4 4)),
    totalFst_iter_add 3 (hp4 4) (contDiff_totalFst (hp4 5)),
    totalFst_iter_add 4 (hp4 5) (contDiff_totalFst (hp4 6)),
    hdt0, bivariateTotalFst_const, totalSnd_iter_zero]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring

private lemma bivariateEulerOp5_divSnd_eq_zero {Q : (Fin 5 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    bivariateEulerOp5 (divSnd Q) u p = 0 := by
  have hQ2 (w) : ContDiffAt ℝ 2 Q w := (hQ.of_le (by simp)).contDiffAt
  have hp2 (k : Fin 5) : ContDiff ℝ ∞ (fun q ↦ jetCoordPartial k Q (bivariateJet2tEval u q)) :=
    (contDiff_jetCoordPartial k hQ).comp (contDiff_jet2t hu)
  have hproj (i : Fin 11) (k : Fin 5) (hp : projJet2t (Pi.single i 1) = Pi.single k 1) :
      (fun q ↦ jetCoordPartial i (divSnd Q) (bivariateJet5Eval u q)) = fun q ↦
        (if (4 : Fin 11) = i then jetCoordPartial 2 Q (bivariateJet2tEval u q) else 0) +
        (if (6 : Fin 11) = i then jetCoordPartial 3 Q (bivariateJet2tEval u q) else 0) +
        (if (7 : Fin 11) = i then jetCoordPartial 4 Q (bivariateJet2tEval u q) else 0) +
        bivariateTotalSnd (fun r ↦ jetCoordPartial k Q (bivariateJet2tEval u r)) q := by
    ext q
    rw [jetCoordPartial_divSnd i hQ, hp, projJet2t_jet5,
      totalSnd_jet2t_comp (contDiff_jetCoordPartial k hQ) hu q]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, bivariateJet5Eval_apply, Matrix.cons_val, Fin.isValue]
    rw [jetCoordPartial_comm k 1 (hQ2 _), jetCoordPartial_comm k 2 (hQ2 _),
      jetCoordPartial_comm k 3 (hQ2 _), jetCoordPartial_comm k 4 (hQ2 _)]
  have hzero (i : Fin 11) (hp : projJet2t (Pi.single i 1) = 0) :
      (fun q ↦ jetCoordPartial i (divSnd Q) (bivariateJet5Eval u q)) = fun q ↦
        (if (4 : Fin 11) = i then jetCoordPartial 2 Q (bivariateJet2tEval u q) else 0) +
        (if (6 : Fin 11) = i then jetCoordPartial 3 Q (bivariateJet2tEval u q) else 0) +
        (if (7 : Fin 11) = i then jetCoordPartial 4 Q (bivariateJet2tEval u q) else 0) := by
    ext q; rw [jetCoordPartial_divSnd i hQ, hp, projJet2t_jet5]; simp
  have h2 := hproj 2 2 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h3 := hproj 3 3 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h4 := hproj 4 4 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h5 := hzero 5 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h6 := hzero 6 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h7 := hzero 7 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h8 := hzero 8 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h9 := hzero 9 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  have h10 := hzero 10 (by ext j; fin_cases j <;> simp [projJet2t_apply])
  simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [bivariateEulerOp5_apply, congrFun h2 p, h3, h4, h5, h6, h7, h8, h9, h10,
    totalSnd_add_fn (hp2 2) (contDiff_totalSnd (hp2 4)),
    totalFst_iter_zero, totalFst_iter_zero, totalFst_iter_zero, totalFst_iter_zero]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [bivariateTotalFst_bivariateTotalSnd_comm ((hp2 3).of_le (by simp))]; ring

/-- **Bivariate fifth-order null-Lagrangian theorem**: for any smooth flux pair
$P(x, t, u, u_x, u_{xx}, u_{xxx}, u_{xxxx})$ and $Q(x, t, u, u_x, u_t)$, the fifth-order
Euler–Lagrange operator $\mathcal{E}_u$ identically annihilates $D_x P + D_t Q$. -/
theorem bivariateEulerOp5_bivariateDivLagrangian_eq_zero {P : (Fin 7 → ℝ) → ℝ}
    {Q : (Fin 5 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    bivariateEulerOp5 (bivariateDivLagrangian P Q) u p = 0 := by
  have hc (m : Fin 11) : ContDiff ℝ ∞ (fun w : Fin 11 → ℝ ↦ w m) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) m).contDiff.of_le le_top
  have hp4 (k : Fin 7) := (contDiff_jetCoordPartial k hP).comp (projJet4.contDiff.of_le le_top)
  have hp2 (k : Fin 5) := (contDiff_jetCoordPartial k hQ).comp (projJet2t.contDiff.of_le le_top)
  have hcd1 : ContDiff ℝ ∞ (divFst P) :=
    (((((hp4 0).add ((hc 3).mul (hp4 2))).add ((hc 5).mul (hp4 3))).add
      ((hc 8).mul (hp4 4))).add ((hc 9).mul (hp4 5))).add ((hc 10).mul (hp4 6))
  have hcd2 : ContDiff ℝ ∞ (divSnd Q) :=
    (((hp2 1).add ((hc 4).mul (hp2 2))).add ((hc 6).mul (hp2 3))).add ((hc 7).mul (hp2 4))
  have hsplit : bivariateDivLagrangian P Q = fun z ↦ divFst P z + divSnd Q z := funext fun z ↦ by
    simp [bivariateDivLagrangian_apply, divFst, divSnd, projJet4_apply, projJet2t_apply]
  rw [hsplit, bivariateEulerOp5_add hcd1 hcd2 hu p,
    bivariateEulerOp5_divFst_eq_zero hP hu p, bivariateEulerOp5_divSnd_eq_zero hQ hu p, add_zero]

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

/-- Positive non-trivial divergence witness: $P = u\,u_{xx}$ and $Q = \frac{1}{2} u^2$ are both
nonzero with $D_x P + D_t Q \neq 0$, yet $\mathcal{E}_u(D_x P + D_t Q)(u) = 0$ identically. -/
theorem exists_nontrivial_divLagrangian_witness :
    ∃ (P : (Fin 7 → ℝ) → ℝ) (Q : (Fin 5 → ℝ) → ℝ),
      ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Q ∧
      P ≠ 0 ∧ Q ≠ 0 ∧ bivariateDivLagrangian P Q ≠ 0 ∧
      ∀ (u : ℝ × ℝ → ℝ), ContDiff ℝ ∞ u → ∀ p : ℝ × ℝ,
        bivariateEulerOp5 (bivariateDivLagrangian P Q) u p = 0 := by
  let P : (Fin 7 → ℝ) → ℝ := fun w ↦ w 2 * w 4
  let Q : (Fin 5 → ℝ) → ℝ := fun w ↦ (1 / 2 : ℝ) * (w 2 * w 2)
  have hproj7 (k : Fin 7) : ContDiff ℝ ∞ (fun w : Fin 7 → ℝ ↦ w k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).contDiff.of_le le_top
  have hproj5 (k : Fin 5) : ContDiff ℝ ∞ (fun w : Fin 5 → ℝ ↦ w k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).contDiff.of_le le_top
  have hP : ContDiff ℝ ∞ P := (hproj7 2).mul (hproj7 4)
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.mul ((hproj5 2).mul (hproj5 2))
  have hdiv_ne : bivariateDivLagrangian P Q ≠ 0 := by
    intro h0; have h1 := congrFun h0 (fun _ ↦ 1)
    have hPp (i : Fin 7) (w : Fin 7 → ℝ) : jetCoordPartial i P w =
        (if (2 : Fin 7) = i then 1 else 0) * w 4 + w 2 * (if (4 : Fin 7) = i then 1 else 0) := by
      rw [show P = fun v ↦ v 2 * v 4 from rfl,
        jetCoordPartial_mul i ((hproj7 2).differentiable (by simp) w)
          ((hproj7 4).differentiable (by simp) w),
        jetCoordPartial_coord i 2 w, jetCoordPartial_coord i 4 w]
    have hQp (i : Fin 5) (w : Fin 5 → ℝ) : jetCoordPartial i Q w =
        (1 / 2 : ℝ) * ((if (2 : Fin 5) = i then 1 else 0) * w 2 +
          w 2 * (if (2 : Fin 5) = i then 1 else 0)) := by
      have hd := (hproj5 2).differentiable (by simp) w
      rw [show Q = fun v ↦ (1 / 2 : ℝ) * (v 2 * v 2) from rfl,
        jetCoordPartial_smul i (1 / 2 : ℝ) (hd.fun_mul hd),
        jetCoordPartial_mul i hd hd, jetCoordPartial_coord i 2 w]
    simp only [bivariateDivLagrangian_apply, hPp, hQp, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Pi.zero_apply] at h1
    norm_num at h1
  exact ⟨P, Q, hP, hQ,
    fun h0 ↦ by have := congrFun h0 (fun _ ↦ 1); norm_num [P] at this,
    fun h0 ↦ by have := congrFun h0 (fun _ ↦ 1); norm_num [Q] at this, hdiv_ne,
    fun u hu p ↦ bivariateEulerOp5_bivariateDivLagrangian_eq_zero hP hQ hu p⟩

/-- Exact Euler–Lagrange derivative of $L(z) = \frac{1}{2} u^2$: $\mathcal{E}_u(L)(u) = u$. -/
theorem bivariateEulerOp5_half_sq_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateEulerOp5 (fun z : Fin 11 → ℝ ↦ (1 / 2 : ℝ) * (z 2 * z 2)) u p = u p := by
  have hp (i : Fin 11) (z : Fin 11 → ℝ) :
      jetCoordPartial i (fun w : Fin 11 → ℝ ↦ (1 / 2 : ℝ) * (w 2 * w 2)) z =
        if (2 : Fin 11) = i then z 2 else 0 := by
    have hd : DifferentiableAt ℝ (fun w : Fin 11 → ℝ ↦ w 2) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2).differentiableAt
    rw [jetCoordPartial_smul i (1 / 2 : ℝ) (hd.fun_mul hd), jetCoordPartial_mul i hd hd,
      jetCoordPartial_coord i 2 z]; split_ifs <;> ring
  have hdt0 : bivariateTotalSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext (bivariateTotalSnd_const 0)
  simp only [bivariateEulerOp5_apply, hp, Fin.reduceEq, ↓reduceIte, bivariateJet5Eval_apply,
    Matrix.cons_val, Fin.isValue, hdt0, bivariateTotalFst_const, bivariateTotalSnd_const,
    totalFst_iter_zero, totalSnd_iter_zero]
  ring

/-- Negative (non-null) Lagrangian witness: $L = \frac{1}{2} u^2$ has nonzero Euler–Lagrange
derivative along $u(x, t) = x^2 + t + 1$ at $(1, 0)$. -/
theorem exists_nonnull_lagrangian_witness :
    ∃ (L : (Fin 11 → ℝ) → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ u ∧ bivariateEulerOp5 L u p ≠ 0 := by
  have hproj : ContDiff ℝ ∞ (fun z : Fin 11 → ℝ ↦ z 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2).contDiff.of_le le_top
  refine ⟨fun z ↦ (1 / 2 : ℝ) * (z 2 * z 2), fun p ↦ p.1 ^ 2 + p.2 + 1, (1, 0),
    contDiff_const.mul (hproj.mul hproj),
    (((contDiff_fst.pow 2).add contDiff_snd).add contDiff_const).of_le le_top, ?_⟩
  rw [bivariateEulerOp5_half_sq_eq]; norm_num

end Variational

end
