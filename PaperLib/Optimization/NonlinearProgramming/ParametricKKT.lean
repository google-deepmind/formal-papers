module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# Parametric Karush–Kuhn–Tucker Conditions and Explicit Block Jacobians

Parametric smooth nonlinear programming in standard upper-bound inequality form
$$\min_{x \in E} \; f(x, \theta) \quad \text{subject to} \quad
  h_j(x, \theta) = 0 \;\; (j \in \iota_{\mathrm{Eq}}), \qquad
  g_i(x, \theta) \le 0 \;\; (i \in \iota_{\mathrm{Ineq}})$$
and its explicit Karush–Kuhn–Tucker residual calculus (Fiacco 1976; Dontchev and Rockafellar 2009):

1. **Formulation & slice bridge**: `ParametricNLP`, `toNonlinearProgram` (`g ≤ 0` to `0 ≤ -g` and
   `ν` to `-ν`), `IsFeasible`, `feasibleSet`, `activeSet`, and `lagrangian`.
2. **Regularity, optimality, LICQ, strict complementarity, critical cone & SOSC**: `HasC2Regularity`
   (with single-open-neighborhood `ContDiffOn ℝ 2` equivalence), `IsKKT`, `HasLICQ`,
   `HasStrictComplementarity`, `criticalCone`, and `HasSOSC`, plus active-kernel collapse,
   `HasSSOSC` equivalence, strict/isolated local optimality, and `Matrix.PosDef` sufficiency.
3. **KKT residual system & explicit block Jacobians**: `primalDualVecEquiv`, `eqJacX`, `ineqJacX`,
   `kktResidualMap`, `kktJacobianMatrix`, `kktParamJacobianMatrix`, joint $C^1$ regularity on an
   open neighborhood, and exact partial Fréchet derivative formulas.

## Main declarations

- `Optimization.ParametricNLP`, `Optimization.ParametricNLP.toNonlinearProgram`,
  `Optimization.ParametricNLP.IsFeasible`, `Optimization.ParametricNLP.feasibleSet`,
  `Optimization.ParametricNLP.activeSet`, `Optimization.ParametricNLP.lagrangian`.
- `Optimization.ParametricNLP.HasC2Regularity`,
  `Optimization.ParametricNLP.hasC2Regularity_iff_exists_isOpen_contDiffOn`,
  `Optimization.ParametricNLP.IsKKT`, `Optimization.ParametricNLP.HasLICQ`,
  `Optimization.ParametricNLP.HasStrictComplementarity`,
  `Optimization.ParametricNLP.criticalCone`, `Optimization.ParametricNLP.HasSOSC`.
- `Optimization.primalDualVecEquiv`, `Optimization.ParametricNLP.eqJacX`,
  `Optimization.ParametricNLP.ineqJacX`, `Optimization.ParametricNLP.kktResidualMap`,
  `Optimization.ParametricNLP.kktJacobianMatrix`,
  `Optimization.ParametricNLP.kktParamJacobianMatrix`,
  `Optimization.ParametricNLP.exists_isOpen_contDiffOn_kktResidualMap`,
  `Optimization.ParametricNLP.hasFDerivAt_kktResidualMap_z`,
  `Optimization.ParametricNLP.hasFDerivAt_kktResidualMap_param`.

## References

* Lucas Fuentes Valenzuela, Robin Brown, Marco Pavone, *Decentralized Implicit Differentiation*,
  arXiv:2403.01260 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization

/-! ### 1. Parametric Nonlinear Programs and Nonparametric Slice Bridge -/

/-- A parametric nonlinear program over decision space `E` and parameter space `P` with equality
constraints `eqCon j x θ = 0` (`j : ιEq`) and upper-bounded inequality constraints
`ineqCon i x θ ≤ 0` (`i : ιIneq`). -/
@[ext]
structure ParametricNLP (E P ιEq ιIneq : Type*) where
  /-- Parametric objective function `f(x, θ)` to be minimized over `x`. -/
  obj : E → P → ℝ
  /-- Parametric equality constraint functions `h_j(x, θ) = 0`. -/
  eqCon : ιEq → E → P → ℝ
  /-- Parametric inequality constraint functions `g_i(x, θ) ≤ 0`. -/
  ineqCon : ιIneq → E → P → ℝ

namespace ParametricNLP

section Basic
variable {E P ιEq ιIneq : Type*}

/-- Associated nonparametric slice `NonlinearProgram` at fixed parameter `θ`, negating `ineqCon` so
that `0 ≤ -ineqCon i x θ` encodes `ineqCon i x θ ≤ 0`. -/
def toNonlinearProgram (Q : ParametricNLP E P ιEq ιIneq) (θ : P) :
    NonlinearProgram E ιEq ιIneq where
  obj x := Q.obj x θ
  eqCon j x := Q.eqCon j x θ
  ineqCon i x := -Q.ineqCon i x θ

theorem toNonlinearProgram_def (Q : ParametricNLP E P ιEq ιIneq) (θ : P) :
    Q.toNonlinearProgram θ = {
      obj := fun x ↦ Q.obj x θ
      eqCon := fun j x ↦ Q.eqCon j x θ
      ineqCon := fun i x ↦ -Q.ineqCon i x θ } := rfl

@[simp, grind =] theorem toNonlinearProgram_obj (Q : ParametricNLP E P ιEq ιIneq) (θ : P) (x : E) :
    (Q.toNonlinearProgram θ).obj x = Q.obj x θ := rfl

@[simp, grind =] theorem toNonlinearProgram_eqCon (Q : ParametricNLP E P ιEq ιIneq) (θ : P)
    (j : ιEq) (x : E) : (Q.toNonlinearProgram θ).eqCon j x = Q.eqCon j x θ := rfl

@[simp, grind =] theorem toNonlinearProgram_ineqCon (Q : ParametricNLP E P ιEq ιIneq) (θ : P)
    (i : ιIneq) (x : E) : (Q.toNonlinearProgram θ).ineqCon i x = -Q.ineqCon i x θ := rfl

/-- Primal feasibility of `x` at parameter `θ`: equalities vanish and inequalities are `≤ 0`. -/
def IsFeasible (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) : Prop :=
  (∀ j, Q.eqCon j x θ = 0) ∧ (∀ i, Q.ineqCon i x θ ≤ 0)

theorem isFeasible_def (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) :
    Q.IsFeasible x θ = ((∀ j, Q.eqCon j x θ = 0) ∧ (∀ i, Q.ineqCon i x θ ≤ 0)) := rfl

@[simp, grind =] theorem isFeasible_iff (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) :
    Q.IsFeasible x θ ↔ (∀ j, Q.eqCon j x θ = 0) ∧ (∀ i, Q.ineqCon i x θ ≤ 0) := Iff.rfl

/-- Feasibility for `Q` at `θ` agrees with feasibility for `Q.toNonlinearProgram θ`. -/
theorem isFeasible_iff_toNonlinearProgram (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) :
    Q.IsFeasible x θ ↔ (Q.toNonlinearProgram θ).IsFeasible x := by
  simp [IsFeasible, NonlinearProgram.isFeasible_iff]

/-- The feasible set `{x | Q.IsFeasible x θ}` at parameter `θ`. -/
def feasibleSet (Q : ParametricNLP E P ιEq ιIneq) (θ : P) : Set E := {x | Q.IsFeasible x θ}

theorem feasibleSet_def (Q : ParametricNLP E P ιEq ιIneq) (θ : P) :
    Q.feasibleSet θ = {x | Q.IsFeasible x θ} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (Q : ParametricNLP E P ιEq ιIneq) {x : E} {θ : P} :
    x ∈ Q.feasibleSet θ ↔ Q.IsFeasible x θ := Iff.rfl

/-- Equality of `Q.feasibleSet θ` with `(Q.toNonlinearProgram θ).feasibleSet`. -/
theorem feasibleSet_eq_toNonlinearProgram (Q : ParametricNLP E P ιEq ιIneq) (θ : P) :
    Q.feasibleSet θ = (Q.toNonlinearProgram θ).feasibleSet :=
  Set.ext fun x ↦ Q.isFeasible_iff_toNonlinearProgram x θ

/-- Active inequality index set `{i | Q.ineqCon i x θ = 0}` at `(x, θ)`. -/
def activeSet (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) : Set ιIneq :=
  {i | Q.ineqCon i x θ = 0}

theorem activeSet_def (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) :
    Q.activeSet x θ = {i | Q.ineqCon i x θ = 0} := rfl

@[simp, grind =] theorem mem_activeSet_iff (Q : ParametricNLP E P ιEq ιIneq) {x : E} {θ : P}
    {i : ιIneq} : i ∈ Q.activeSet x θ ↔ Q.ineqCon i x θ = 0 := Iff.rfl

@[simp, grind =] theorem activeSet_toNonlinearProgram (Q : ParametricNLP E P ιEq ιIneq) (x : E)
    (θ : P) : (Q.toNonlinearProgram θ).activeSet x = Q.activeSet x θ := by
  ext i; simp [NonlinearProgram.mem_activeSet_iff, activeSet]

/-- Parametric Lagrangian `f(x, θ) + ∑ j, ν j * h_j(x, θ) + ∑ i, lam i * g_i(x, θ)`. -/
def lagrangian [Fintype ιEq] [Fintype ιIneq] (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) : ℝ :=
  Q.obj x θ + (∑ j, ν j * Q.eqCon j x θ) + (∑ i, lam i * Q.ineqCon i x θ)

theorem lagrangian_def [Fintype ιEq] [Fintype ιIneq] (Q : ParametricNLP E P ιEq ιIneq) :
    Q.lagrangian = fun x θ ν lam ↦
      Q.obj x θ + (∑ j, ν j * Q.eqCon j x θ) + (∑ i, lam i * Q.ineqCon i x θ) := rfl

@[simp, grind =] theorem lagrangian_apply [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.lagrangian x θ ν lam =
      Q.obj x θ + (∑ j, ν j * Q.eqCon j x θ) + (∑ i, lam i * Q.ineqCon i x θ) := rfl

/-- Sign bridge `Q.lagrangian x θ ν lam = (Q.toNonlinearProgram θ).lagrangian x (-ν) lam`. -/
theorem lagrangian_eq_toNonlinearProgram [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.lagrangian x θ ν lam = (Q.toNonlinearProgram θ).lagrangian x (-ν) lam := by
  simp only [lagrangian_apply, NonlinearProgram.lagrangian_apply, toNonlinearProgram_obj,
    toNonlinearProgram_eqCon, toNonlinearProgram_ineqCon, Pi.neg_apply, neg_mul, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add]

end Basic

/-! ### 2. Regularity, Optimality, LICQ, Strict Complementarity, Critical Cone, and SOSC -/

section Regularity
variable {E P ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint $C^2$ regularity of `Q` at `(x₀, θ₀)`: uncurried `obj`, `eqCon j`, and `ineqCon i` are
`ContDiffAt ℝ 2` at `(x₀, θ₀)`. -/
def HasC2Regularity (Q : ParametricNLP E P ιEq ιIneq) (x₀ : E) (θ₀ : P) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry Q.obj) (x₀, θ₀) ∧
    (∀ j, ContDiffAt ℝ 2 (Function.uncurry (Q.eqCon j)) (x₀, θ₀)) ∧
    (∀ i, ContDiffAt ℝ 2 (Function.uncurry (Q.ineqCon i)) (x₀, θ₀))

theorem hasC2Regularity_def (Q : ParametricNLP E P ιEq ιIneq) (x₀ : E) (θ₀ : P) :
    Q.HasC2Regularity x₀ θ₀ = (ContDiffAt ℝ 2 (Function.uncurry Q.obj) (x₀, θ₀) ∧
      (∀ j, ContDiffAt ℝ 2 (Function.uncurry (Q.eqCon j)) (x₀, θ₀)) ∧
      (∀ i, ContDiffAt ℝ 2 (Function.uncurry (Q.ineqCon i)) (x₀, θ₀))) := rfl

@[simp, grind =] theorem hasC2Regularity_iff (Q : ParametricNLP E P ιEq ιIneq) (x₀ : E) (θ₀ : P) :
    Q.HasC2Regularity x₀ θ₀ ↔ ContDiffAt ℝ 2 (Function.uncurry Q.obj) (x₀, θ₀) ∧
      (∀ j, ContDiffAt ℝ 2 (Function.uncurry (Q.eqCon j)) (x₀, θ₀)) ∧
      (∀ i, ContDiffAt ℝ 2 (Function.uncurry (Q.ineqCon i)) (x₀, θ₀)) := Iff.rfl

theorem HasC2Regularity.contDiffAt_obj {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P}
    (h : Q.HasC2Regularity x₀ θ₀) : ContDiffAt ℝ 2 (Function.uncurry Q.obj) (x₀, θ₀) := h.1

theorem HasC2Regularity.contDiffAt_eqCon {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P}
    (h : Q.HasC2Regularity x₀ θ₀) (j : ιEq) :
    ContDiffAt ℝ 2 (Function.uncurry (Q.eqCon j)) (x₀, θ₀) := h.2.1 j

theorem HasC2Regularity.contDiffAt_ineqCon {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P}
    (h : Q.HasC2Regularity x₀ θ₀) (i : ιIneq) :
    ContDiffAt ℝ 2 (Function.uncurry (Q.ineqCon i)) (x₀, θ₀) := h.2.2 i

/-- For finitely many constraints, pointwise `HasC2Regularity` at `(x₀, θ₀)` is equivalent to the
existence of a single open neighborhood `W` of `(x₀, θ₀)` on which uncurried `obj`, `eqCon j`, and
`ineqCon i` are all `ContDiffOn ℝ 2`. -/
theorem hasC2Regularity_iff_exists_isOpen_contDiffOn [Finite ιEq] [Finite ιIneq]
    (Q : ParametricNLP E P ιEq ιIneq) (x₀ : E) (θ₀ : P) :
    Q.HasC2Regularity x₀ θ₀ ↔ ∃ W : Set (E × P), IsOpen W ∧ (x₀, θ₀) ∈ W ∧
      ContDiffOn ℝ 2 (Function.uncurry Q.obj) W ∧
      (∀ j, ContDiffOn ℝ 2 (Function.uncurry (Q.eqCon j)) W) ∧
      (∀ i, ContDiffOn ℝ 2 (Function.uncurry (Q.ineqCon i)) W) := by
  refine ⟨fun h ↦ ?_, fun ⟨W, hW, hmem, hf, heq, hineq⟩ ↦
    ⟨hf.contDiffAt (hW.mem_nhds hmem), fun j ↦ (heq j).contDiffAt (hW.mem_nhds hmem),
      fun i ↦ (hineq i).contDiffAt (hW.mem_nhds hmem)⟩⟩
  have hev := (h.1.eventually (by norm_num)).and <|
    (Filter.eventually_all.2 fun j ↦ (h.2.1 j).eventually (by norm_num)).and
      (Filter.eventually_all.2 fun i ↦ (h.2.2 i).eventually (by norm_num))
  obtain ⟨W, hsub, hW, hmem⟩ := eventually_nhds_iff.1 hev
  exact ⟨W, hW, hmem, fun u hu ↦ (hsub u hu).1.contDiffWithinAt,
    fun j u hu ↦ ((hsub u hu).2.1 j).contDiffWithinAt,
    fun i u hu ↦ ((hsub u hu).2.2 i).contDiffWithinAt⟩

theorem HasC2Regularity.contDiffAt_obj_x {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P}
    (h : Q.HasC2Regularity x₀ θ₀) : ContDiffAt ℝ 2 (fun x ↦ Q.obj x θ₀) x₀ :=
  h.1.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)

theorem HasC2Regularity.contDiffAt_eqCon_x {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P}
    (h : Q.HasC2Regularity x₀ θ₀) (j : ιEq) : ContDiffAt ℝ 2 (fun x ↦ Q.eqCon j x θ₀) x₀ :=
  (h.2.1 j).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)

theorem HasC2Regularity.contDiffAt_ineqCon_x {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P}
    (h : Q.HasC2Regularity x₀ θ₀) (i : ιIneq) : ContDiffAt ℝ 2 (fun x ↦ Q.ineqCon i x θ₀) x₀ :=
  (h.2.2 i).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)

theorem HasC2Regularity.contDiffAt_lagrangian_x [Fintype ιEq] [Fintype ιIneq]
    {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P} (h : Q.HasC2Regularity x₀ θ₀)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) : ContDiffAt ℝ 2 (fun x ↦ Q.lagrangian x θ₀ ν lam) x₀ :=
  (h.contDiffAt_obj_x.add (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (h.contDiffAt_eqCon_x j)))
    |>.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (h.contDiffAt_ineqCon_x i))

end Regularity

section KKTAndLICQ
variable {E P ιEq ιIneq : Type*}

/-- Primal-dual Karush–Kuhn–Tucker conditions for `Q` at `(x, θ, ν, lam)`: equality and inequality
feasibility, dual nonnegativity `0 ≤ lam i`, complementary slackness `lam i * g_i(x, θ) = 0`, and
primal stationarity `fderiv ℝ (fun y ↦ Q.lagrangian y θ ν lam) x = 0`. -/
def IsKKT [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) : Prop :=
  (∀ j, Q.eqCon j x θ = 0) ∧ (∀ i, Q.ineqCon i x θ ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧
    (∀ i, lam i * Q.ineqCon i x θ = 0) ∧ fderiv ℝ (fun y ↦ Q.lagrangian y θ ν lam) x = 0

theorem isKKT_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.IsKKT x θ ν lam = ((∀ j, Q.eqCon j x θ = 0) ∧ (∀ i, Q.ineqCon i x θ ≤ 0) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * Q.ineqCon i x θ = 0) ∧
      fderiv ℝ (fun y ↦ Q.lagrangian y θ ν lam) x = 0) := rfl

@[simp, grind =] theorem isKKT_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    [Fintype ιIneq] (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ)
    (lam : ιIneq → ℝ) : Q.IsKKT x θ ν lam ↔ (∀ j, Q.eqCon j x θ = 0) ∧
      (∀ i, Q.ineqCon i x θ ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * Q.ineqCon i x θ = 0) ∧
      fderiv ℝ (fun y ↦ Q.lagrangian y θ ν lam) x = 0 := Iff.rfl

section IsKKTProj
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
  {Q : ParametricNLP E P ιEq ιIneq} {x : E} {θ : P} {ν : ιEq → ℝ} {lam : ιIneq → ℝ}
theorem IsKKT.isFeasible (h : Q.IsKKT x θ ν lam) : Q.IsFeasible x θ := ⟨h.1, h.2.1⟩

theorem IsKKT.eqCon_eq_zero (h : Q.IsKKT x θ ν lam) (j : ιEq) : Q.eqCon j x θ = 0 := h.1 j

theorem IsKKT.ineqCon_nonpos (h : Q.IsKKT x θ ν lam) (i : ιIneq) : Q.ineqCon i x θ ≤ 0 := h.2.1 i

theorem IsKKT.lam_nonneg (h : Q.IsKKT x θ ν lam) (i : ιIneq) : 0 ≤ lam i := h.2.2.1 i

theorem IsKKT.compl_slackness (h : Q.IsKKT x θ ν lam) (i : ιIneq) :
    lam i * Q.ineqCon i x θ = 0 := h.2.2.2.1 i

theorem IsKKT.stationarity (h : Q.IsKKT x θ ν lam) :
    fderiv ℝ (fun y ↦ Q.lagrangian y θ ν lam) x = 0 := h.2.2.2.2

theorem IsKKT.lam_eq_zero_of_ineqCon_ne_zero (h : Q.IsKKT x θ ν lam) {i : ιIneq}
    (hi : Q.ineqCon i x θ ≠ 0) : lam i = 0 := (mul_eq_zero.1 (h.compl_slackness i)).resolve_right hi

theorem IsKKT.ineqCon_eq_zero_of_lam_pos (h : Q.IsKKT x θ ν lam) {i : ιIneq} (hi : 0 < lam i) :
    Q.ineqCon i x θ = 0 := (mul_eq_zero.1 (h.compl_slackness i)).resolve_left hi.ne'
end IsKKTProj

/-- Under primal differentiability at `x`, `Q.IsKKT x θ ν lam` is equivalent to
`(Q.toNonlinearProgram θ).IsKKTPoint x (-ν) lam`. -/
theorem isKKT_iff_toNonlinearProgram [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    [Fintype ιIneq] (Q : ParametricNLP E P ιEq ιIneq) {x : E} {θ : P} (ν : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ (fun y ↦ Q.obj y θ) x)
    (hEq : ∀ j, DifferentiableAt ℝ (fun y ↦ Q.eqCon j y θ) x)
    (hIneq : ∀ i, DifferentiableAt ℝ (fun y ↦ Q.ineqCon i y θ) x) :
    Q.IsKKT x θ ν lam ↔ (Q.toNonlinearProgram θ).IsKKTPoint x (-ν) lam := by
  have hIn : ∀ i, DifferentiableAt ℝ ((Q.toNonlinearProgram θ).ineqCon i) x :=
    fun i ↦ (hIneq i).neg
  rw [(Q.toNonlinearProgram θ).isKKTPoint_iff_fderiv_lagrangian (-ν) lam hf hEq hIn,
    ← Q.isFeasible_iff_toNonlinearProgram x θ, isKKT_iff, isFeasible_iff,
    show (fun y ↦ Q.lagrangian y θ ν lam) =
      fun y ↦ (Q.toNonlinearProgram θ).lagrangian y (-ν) lam from
      funext fun y ↦ Q.lagrangian_eq_toNonlinearProgram y θ ν lam]
  simp only [toNonlinearProgram_ineqCon, mul_neg, neg_eq_zero, and_assoc]

/-- Under `HasC2Regularity Q x₀ θ₀`, `Q.IsKKT x₀ θ₀ ν₀ lam₀` is equivalent to
`(Q.toNonlinearProgram θ₀).IsKKTPoint x₀ (-ν₀) lam₀`. -/
theorem HasC2Regularity.isKKT_iff_toNonlinearProgram [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιIneq]
    {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P} (h : Q.HasC2Regularity x₀ θ₀)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    Q.IsKKT x₀ θ₀ ν₀ lam₀ ↔ (Q.toNonlinearProgram θ₀).IsKKTPoint x₀ (-ν₀) lam₀ :=
  Q.isKKT_iff_toNonlinearProgram ν₀ lam₀ (h.contDiffAt_obj_x.differentiableAt (by norm_num))
    (fun j ↦ (h.contDiffAt_eqCon_x j).differentiableAt (by norm_num))
    (fun i ↦ (h.contDiffAt_ineqCon_x i).differentiableAt (by norm_num))

/-- Linear independence constraint qualification (LICQ) at `(x, θ)`: linear independence of the
equality and active inequality primal Fréchet derivatives. -/
def HasLICQ [SeminormedAddCommGroup E] [NormedSpace ℝ E] (Q : ParametricNLP E P ιEq ιIneq)
    (x : E) (θ : P) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun j : ιEq ↦ fderiv ℝ (fun y ↦ Q.eqCon j y θ) x)
    (fun i : Q.activeSet x θ ↦ fderiv ℝ (fun y ↦ Q.ineqCon i.val y θ) x))

theorem hasLICQ_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] (Q : ParametricNLP E P ιEq ιIneq)
    (x : E) (θ : P) :
    Q.HasLICQ x θ = LinearIndependent ℝ (Sum.elim (fun j : ιEq ↦ fderiv ℝ (fun y ↦ Q.eqCon j y θ) x)
      (fun i : Q.activeSet x θ ↦ fderiv ℝ (fun y ↦ Q.ineqCon i.val y θ) x)) := rfl

@[simp, grind =] theorem hasLICQ_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) :
    Q.HasLICQ x θ ↔ LinearIndependent ℝ (Sum.elim (fun j : ιEq ↦ fderiv ℝ (fun y ↦ Q.eqCon j y θ) x)
      (fun i : Q.activeSet x θ ↦ fderiv ℝ (fun y ↦ Q.ineqCon i.val y θ) x)) := Iff.rfl

private lemma linearIndependent_sum_elim_neg_right {κ₁ κ₂ V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : κ₁ → V) (g : κ₂ → V) :
    LinearIndependent ℝ (Sum.elim f g) ↔ LinearIndependent ℝ (Sum.elim f (-g)) := by
  have haux : ∀ (a : κ₁ → V) (b : κ₂ → V),
      LinearIndependent ℝ (Sum.elim a b) → LinearIndependent ℝ (Sum.elim a (-b)) := fun a b h ↦ by
    rw [linearIndependent_iff'] at h ⊢; intro s c hsum k hk
    have hs : (∑ m ∈ s, (Sum.elim (c ∘ Sum.inl) (-c ∘ Sum.inr) m) • Sum.elim a b m) = 0 := by
      rw [← hsum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; cases m <;> simp
    have hck := h s _ hs k hk; cases k <;> [exact hck; exact neg_eq_zero.1 hck]
  exact ⟨haux f g, fun h ↦ by simpa only [neg_neg] using haux f (-g) h⟩

/-- Unconditional equivalence `Q.HasLICQ x θ ↔ (Q.toNonlinearProgram θ).HasLICQ x`. -/
theorem hasLICQ_iff_toNonlinearProgram [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) :
    Q.HasLICQ x θ ↔ (Q.toNonlinearProgram θ).HasLICQ x := by
  let eIdx : Q.activeSet x θ ≃ {i : ιIneq // (Q.toNonlinearProgram θ).ineqCon i x = 0} :=
    ⟨fun i ↦ ⟨i.val, neg_eq_zero.2 i.property⟩, fun i ↦ ⟨i.val, neg_eq_zero.1 i.property⟩, fun _ ↦
        rfl, fun _ ↦ rfl⟩
  rw [hasLICQ_iff, linearIndependent_sum_elim_neg_right, NonlinearProgram.hasLICQ_iff,
    ← linearIndependent_equiv (Equiv.sumCongr (Equiv.refl ιEq) eIdx)]
  have heq : (Sum.elim (fun i ↦ fderiv ℝ ((Q.toNonlinearProgram θ).eqCon i) x)
      (fun j : {i // (Q.toNonlinearProgram θ).ineqCon i x = 0} ↦
        fderiv ℝ ((Q.toNonlinearProgram θ).ineqCon j.val) x) ∘
      Equiv.sumCongr (Equiv.refl ιEq) eIdx) =
      Sum.elim (fun j : ιEq ↦ fderiv ℝ (fun y ↦ Q.eqCon j y θ) x)
        (-(fun i : Q.activeSet x θ ↦ fderiv ℝ (fun y ↦ Q.ineqCon i.val y θ) x)) := by
    funext m; rcases m with j | i
    · rfl
    · change fderiv ℝ (fun y ↦ -Q.ineqCon i.val y θ) x = -fderiv ℝ (fun y ↦ Q.ineqCon i.val y θ) x
      exact fderiv_fun_neg
  rw [heq]

/-- Finite-sum characterization of `ParametricNLP.HasLICQ`. -/
theorem hasLICQ_iff_forall_sum_eq_zero [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    [Fintype ιIneq] (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) :
    Q.HasLICQ x θ ↔ ∀ (v : ιEq → ℝ) (w : ιIneq → ℝ), (∀ i, Q.ineqCon i x θ ≠ 0 → w i = 0) →
      (∑ j, v j • fderiv ℝ (fun y ↦ Q.eqCon j y θ) x) +
        (∑ i, w i • fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x) = 0 → v = 0 ∧ w = 0 := by
  rw [Q.hasLICQ_iff_toNonlinearProgram x θ,
    (Q.toNonlinearProgram θ).hasLICQ_iff_forall_sum_eq_zero x]
  have hterm : ∀ (w : ιIneq → ℝ) (i : ιIneq),
      (-w) i • fderiv ℝ ((Q.toNonlinearProgram θ).ineqCon i) x =
        w i • fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x := fun w i ↦ by
    change (-w) i • fderiv ℝ (fun y ↦ -Q.ineqCon i y θ) x = _
    rw [fderiv_fun_neg, Pi.neg_apply, neg_smul, smul_neg, neg_neg]
  refine ⟨fun h v w hw hsum ↦ ?_, fun h v w hw hsum ↦ ?_⟩
  · obtain ⟨hv, hnw⟩ := h v (-w)
      (fun i hi ↦ by rw [Q.activeSet_toNonlinearProgram, Q.mem_activeSet_iff] at hi; simp [hw i hi])
      (by simp_rw [hterm]; exact hsum)
    exact ⟨hv, neg_eq_zero.1 hnw⟩
  · obtain ⟨hv, hnw⟩ := h v (-w)
      (fun i hi ↦ by
        have hi' : i ∉ (Q.toNonlinearProgram θ).activeSet x := by
          rwa [Q.activeSet_toNonlinearProgram, Q.mem_activeSet_iff]
        simp [hw i hi'])
      (by simp_rw [← hterm (-w), neg_neg]; exact hsum)
    exact ⟨hv, neg_eq_zero.1 hnw⟩

/-- Strict complementarity: every active inequality constraint has strictly positive multiplier. -/
def HasStrictComplementarity (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P)
    (lam : ιIneq → ℝ) : Prop := ∀ i, Q.ineqCon i x θ = 0 → 0 < lam i

theorem hasStrictComplementarity_def (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P)
    (lam : ιIneq → ℝ) :
    Q.HasStrictComplementarity x θ lam = (∀ i, Q.ineqCon i x θ = 0 → 0 < lam i) := rfl

@[simp, grind =] theorem hasStrictComplementarity_iff (Q : ParametricNLP E P ιEq ιIneq) (x : E)
    (θ : P) (lam : ιIneq → ℝ) :
    Q.HasStrictComplementarity x θ lam ↔ ∀ i, Q.ineqCon i x θ = 0 → 0 < lam i := Iff.rfl

/-- Equivalence of `HasStrictComplementarity` with `Q.toNonlinearProgram θ`. -/
theorem hasStrictComplementarity_iff_toNonlinearProgram (Q : ParametricNLP E P ιEq ιIneq) (x : E)
    (θ : P) (lam : ιIneq → ℝ) :
    Q.HasStrictComplementarity x θ lam ↔
      (Q.toNonlinearProgram θ).HasStrictComplementarity x lam := by
  simp [HasStrictComplementarity]

/-- Critical cone at `(x, θ, lam)`: tangent directions satisfying linearized active inequalities,
annihilating constraints with strictly positive multipliers, and annihilating all equalities. -/
def criticalCone [SeminormedAddCommGroup E] [NormedSpace ℝ E] (Q : ParametricNLP E P ιEq ιIneq)
    (x : E) (θ : P) (lam : ιIneq → ℝ) : Set E :=
  {u : E | (∀ i, Q.ineqCon i x θ = 0 → fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u ≤ 0) ∧
    (∀ i, 0 < lam i → fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u = 0) ∧
    (∀ j, fderiv ℝ (fun y ↦ Q.eqCon j y θ) x u = 0)}

theorem criticalCone_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (lam : ιIneq → ℝ) :
    Q.criticalCone x θ lam =
      {u : E | (∀ i, Q.ineqCon i x θ = 0 → fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u ≤ 0) ∧
        (∀ i, 0 < lam i → fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u = 0) ∧
        (∀ j, fderiv ℝ (fun y ↦ Q.eqCon j y θ) x u = 0)} := rfl

@[simp, grind =] theorem mem_criticalCone_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ParametricNLP E P ιEq ιIneq) {x : E} {θ : P} {lam : ιIneq → ℝ} {u : E} :
    u ∈ Q.criticalCone x θ lam ↔
      (∀ i, Q.ineqCon i x θ = 0 → fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u ≤ 0) ∧
        (∀ i, 0 < lam i → fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u = 0) ∧
        (∀ j, fderiv ℝ (fun y ↦ Q.eqCon j y θ) x u = 0) := Iff.rfl

theorem zero_mem_criticalCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (lam : ιIneq → ℝ) :
    (0 : E) ∈ Q.criticalCone x θ lam := by simp [mem_criticalCone_iff]

/-- Under `IsKKT` and `HasStrictComplementarity`, `criticalCone` collapses to the subspace of
directions annihilating all equality and active inequality derivatives. -/
theorem mem_criticalCone_iff_of_isKKT_of_hasStrictComplementarity [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq] {Q : ParametricNLP E P ιEq ιIneq} {x : E}
    {θ : P} {ν : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : Q.IsKKT x θ ν lam)
    (hsc : Q.HasStrictComplementarity x θ lam) {u : E} :
    u ∈ Q.criticalCone x θ lam ↔
      (∀ j, fderiv ℝ (fun y ↦ Q.eqCon j y θ) x u = 0) ∧
        (∀ i ∈ Q.activeSet x θ, fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u = 0) := by
  rw [mem_criticalCone_iff]
  exact ⟨fun ⟨_, hpos, heq⟩ ↦ ⟨heq, fun i hi ↦ hpos i (hsc i hi)⟩,
    fun ⟨heq, hact⟩ ↦ ⟨fun i hi ↦ (hact i hi).le,
      fun i hi ↦ hact i (hkkt.ineqCon_eq_zero_of_lam_pos hi), heq⟩⟩

/-- Under `IsKKT` and `HasStrictComplementarity`, `Q.criticalCone x θ lam` equals the carrier of
`(Q.toNonlinearProgram θ).activeKernel x`. -/
theorem criticalCone_eq_activeKernel_toNonlinearProgram [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {Q : ParametricNLP E P ιEq ιIneq} {x : E} {θ : P}
    {ν : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : Q.IsKKT x θ ν lam)
    (hsc : Q.HasStrictComplementarity x θ lam) :
    Q.criticalCone x θ lam = ((Q.toNonlinearProgram θ).activeKernel x : Set E) := by
  ext u
  rw [Q.mem_criticalCone_iff_of_isKKT_of_hasStrictComplementarity hkkt hsc, SetLike.mem_coe,
    NonlinearProgram.mem_activeKernel_iff, Q.activeSet_toNonlinearProgram x θ]
  refine and_congr Iff.rfl (forall₂_congr fun i _ ↦ ?_)
  change (fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x) u = 0 ↔
    (fderiv ℝ (fun y ↦ -Q.ineqCon i y θ) x) u = 0
  rw [fderiv_fun_neg, neg_apply, neg_eq_zero]

/-- Second-order sufficient optimality condition (SOSC): strict positivity of the primal second
Fréchet derivative of `Q.lagrangian` on nonzero directions in `Q.criticalCone x θ lam`. -/
def HasSOSC [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) : Prop :=
  ∀ u ∈ Q.criticalCone x θ lam, u ≠ 0 →
    0 < fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Q.lagrangian z θ ν lam) y) x u u

theorem hasSOSC_def [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.HasSOSC x θ ν lam = (∀ u ∈ Q.criticalCone x θ lam, u ≠ 0 →
      0 < fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Q.lagrangian z θ ν lam) y) x u u) := rfl

@[simp, grind =] theorem hasSOSC_iff [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    [Fintype ιIneq] (Q : ParametricNLP E P ιEq ιIneq) (x : E) (θ : P) (ν : ιEq → ℝ)
    (lam : ιIneq → ℝ) :
    Q.HasSOSC x θ ν lam ↔ ∀ u ∈ Q.criticalCone x θ lam, u ≠ 0 →
      0 < fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Q.lagrangian z θ ν lam) y) x u u := Iff.rfl

/-- Under `IsKKT` and `HasStrictComplementarity`, `Q.HasSOSC x θ ν lam` coincides with
`(Q.toNonlinearProgram θ).HasSSOSC x (-ν) lam`. -/
theorem hasSOSC_iff_hasSSOSC_toNonlinearProgram [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {Q : ParametricNLP E P ιEq ιIneq} {x : E} {θ : P}
    {ν : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : Q.IsKKT x θ ν lam)
    (hsc : Q.HasStrictComplementarity x θ lam) :
    Q.HasSOSC x θ ν lam ↔ (Q.toNonlinearProgram θ).HasSSOSC x (-ν) lam := by
  have hL : (fun z ↦ Q.lagrangian z θ ν lam) =
      fun z ↦ (Q.toNonlinearProgram θ).lagrangian z (-ν) lam :=
    funext fun z ↦ Q.lagrangian_eq_toNonlinearProgram z θ ν lam
  rw [hasSOSC_iff, NonlinearProgram.hasSSOSC_iff,
    Q.criticalCone_eq_activeKernel_toNonlinearProgram hkkt hsc, hL]; rfl

/-- Euclidean Hessian quadratic-form characterization of `ParametricNLP.HasSOSC`. -/
theorem hasSOSC_iff_hessianMatrix {ιX : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιEq]
    [Fintype ιIneq] (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.HasSOSC x θ ν lam ↔ ∀ u ∈ Q.criticalCone x θ lam, u ≠ 0 →
      0 < u.ofLp ⬝ᵥ (hessianMatrix (fun z ↦ Q.lagrangian z θ ν lam) x *ᵥ u.ofLp) := by
  simp_rw [hasSOSC_iff, fderiv_fderiv_eq_dotProduct_mulVec (fun z ↦ Q.lagrangian z θ ν lam) x]

/-- Global positive definiteness of the primal Lagrangian Hessian matrix implies `HasSOSC`. -/
theorem hasSOSC_of_posDef_hessianMatrix {ιX : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιEq]
    [Fintype ιIneq] {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x : EuclideanSpace ℝ ιX} {θ : P} {ν : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hpos : (hessianMatrix (fun z ↦ Q.lagrangian z θ ν lam) x).PosDef) :
    Q.HasSOSC x θ ν lam := by
  rw [hasSOSC_iff_hessianMatrix]; intro u _ hne
  exact by simpa using hpos.re_dotProduct_pos (fun h0 ↦ hne (by ext k; exact congr_fun h0 k))

/-- In finite dimensions, `HasC2Regularity`, `IsKKT`, `HasStrictComplementarity`, and `HasSOSC`
imply strict local minimality of `x ↦ Q.obj x θ₀` on `Q.feasibleSet θ₀` (without needing LICQ). -/
theorem isStrictLocalMinOn_of_hasSOSC [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιIneq]
    {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀) (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀) :
    IsStrictLocalMinOn (fun x ↦ Q.obj x θ₀) (Q.feasibleSet θ₀) x₀ := by
  rw [Q.feasibleSet_eq_toNonlinearProgram θ₀]
  exact (Q.toNonlinearProgram θ₀).isStrictLocalMinOn_of_ssosc
    hC2.contDiffAt_obj_x hC2.contDiffAt_eqCon_x (fun i ↦ (hC2.contDiffAt_ineqCon_x i).neg)
    ((hC2.isKKT_iff_toNonlinearProgram ν₀ lam₀).1 hkkt)
    ((Q.hasStrictComplementarity_iff_toNonlinearProgram x₀ θ₀ lam₀).1 hsc)
    ((Q.hasSOSC_iff_hasSSOSC_toNonlinearProgram hkkt hsc).1 hsosc)

/-- In finite dimensions, `HasC2Regularity`, `IsKKT`, `HasLICQ`, `HasStrictComplementarity`, and
`HasSOSC` imply isolated local minimality of `x ↦ Q.obj x θ₀` on `Q.feasibleSet θ₀`. -/
theorem isIsolatedLocalMinOn_of_hasSOSC [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ιEq] [Fintype ιIneq]
    {Q : ParametricNLP E P ιEq ιIneq} {x₀ : E} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hlicq : Q.HasLICQ x₀ θ₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀) :
    IsIsolatedLocalMinOn (fun x ↦ Q.obj x θ₀) (Q.feasibleSet θ₀) x₀ := by
  rw [Q.feasibleSet_eq_toNonlinearProgram θ₀]
  exact (Q.toNonlinearProgram θ₀).isIsolatedLocalMinOn_of_ssosc
    hC2.contDiffAt_obj_x hC2.contDiffAt_eqCon_x (fun i ↦ (hC2.contDiffAt_ineqCon_x i).neg)
    ((Q.hasLICQ_iff_toNonlinearProgram x₀ θ₀).1 hlicq)
    ((hC2.isKKT_iff_toNonlinearProgram ν₀ lam₀).1 hkkt)
    ((Q.hasStrictComplementarity_iff_toNonlinearProgram x₀ θ₀ lam₀).1 hsc)
    ((Q.hasSOSC_iff_hasSSOSC_toNonlinearProgram hkkt hsc).1 hsosc)

end KKTAndLICQ

end ParametricNLP

/-! ### 3. KKT Residual Map and Explicit KKT Jacobian Matrices -/

section PrimalDualEquiv
variable {ιX ιEq ιIneq : Type*}

/-- Canonical continuous linear equivalence flattening a primal-dual triple
`(x, ν, lam) : EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)` into `(ιX ⊕ ιEq ⊕ ιIneq) → ℝ`. -/
def primalDualVecEquiv (ιX ιEq ιIneq : Type*) :
    (EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)) ≃L[ℝ] ((ιX ⊕ ιEq ⊕ ιIneq) → ℝ) where
  toFun z := Sum.elim z.1.ofLp (Sum.elim z.2.1 z.2.2)
  invFun w := (WithLp.toLp 2 (w ∘ Sum.inl), w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)
  map_add' _ _ := by ext (k | j | i) <;> rfl
  map_smul' _ _ := by ext (k | j | i) <;> rfl
  left_inv z := by rcases z with ⟨x, ν, lam⟩; ext k <;> rfl
  right_inv _ := by ext (k | j | i) <;> rfl
  continuous_toFun := by
    refine continuous_pi fun r ↦ ?_
    rcases r with k | j | i
    · exact (PiLp.continuous_apply 2 _ k).comp continuous_fst
    · exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    exact ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k ↦ continuous_apply (Sum.inl k))).prodMk
      ((continuous_pi fun j ↦ continuous_apply (Sum.inr (Sum.inl j))).prodMk
        (continuous_pi fun i ↦ continuous_apply (Sum.inr (Sum.inr i))))

@[simp, grind =] theorem primalDualVecEquiv_apply_inl
    (z : EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)) (k : ιX) :
    primalDualVecEquiv ιX ιEq ιIneq z (Sum.inl k) = z.1.ofLp k := rfl

@[simp, grind =] theorem primalDualVecEquiv_apply_inr_inl
    (z : EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)) (j : ιEq) :
    primalDualVecEquiv ιX ιEq ιIneq z (Sum.inr (Sum.inl j)) = z.2.1 j := rfl

@[simp, grind =] theorem primalDualVecEquiv_apply_inr_inr
    (z : EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)) (i : ιIneq) :
    primalDualVecEquiv ιX ιEq ιIneq z (Sum.inr (Sum.inr i)) = z.2.2 i := rfl

@[simp, grind =] theorem primalDualVecEquiv_symm_apply
    (w : (ιX ⊕ ιEq ⊕ ιIneq) → ℝ) :
    (primalDualVecEquiv ιX ιEq ιIneq).symm w =
      (WithLp.toLp 2 (w ∘ Sum.inl), w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) := rfl

end PrimalDualEquiv

namespace ParametricNLP

section EuclideanJacobiansDefs
variable {ιX P ιEq ιIneq : Type*} [DecidableEq ιX]

/-- Primal equality Jacobian matrix `J_h(x, θ) : Matrix ιEq ιX ℝ` (`∂_{x_k} h_j(x, θ)`). -/
noncomputable def eqJacX (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) : Matrix ιEq ιX ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ (fun y ↦ Q.eqCon j y θ) x (EuclideanSpace.single k (1 : ℝ))

theorem eqJacX_def (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) : Q.eqJacX x θ = Matrix.of fun j k ↦
      fderiv ℝ (fun y ↦ Q.eqCon j y θ) x (EuclideanSpace.single k (1 : ℝ)) := rfl

@[simp, grind =] theorem eqJacX_apply (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) (j : ιEq) (k : ιX) :
    Q.eqJacX x θ j k = fderiv ℝ (fun y ↦ Q.eqCon j y θ) x (EuclideanSpace.single k (1 : ℝ)) := rfl

/-- Primal inequality Jacobian matrix `J_g(x, θ) : Matrix ιIneq ιX ℝ` (`∂_{x_k} g_i(x, θ)`). -/
noncomputable def ineqJacX (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) : Matrix ιIneq ιX ℝ :=
  Matrix.of fun i k ↦ fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x (EuclideanSpace.single k (1 : ℝ))

theorem ineqJacX_def (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) : Q.ineqJacX x θ = Matrix.of fun i k ↦
      fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x (EuclideanSpace.single k (1 : ℝ)) := rfl

@[simp, grind =] theorem ineqJacX_apply (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) (i : ιIneq) (k : ιX) :
    Q.ineqJacX x θ i k =
      fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x (EuclideanSpace.single k (1 : ℝ)) := rfl

end EuclideanJacobiansDefs

section EuclideanJacobiansFintype
variable {ιX P ιEq ιIneq : Type*} [Fintype ιX] [DecidableEq ιX]

private lemma sum_ofLp_smul_single_id (u : EuclideanSpace ℝ ιX) :
    ∑ k : ιX, u.ofLp k • EuclideanSpace.single k (1 : ℝ) = u := by
  ext k; simp [Pi.single_apply]

private lemma gradient_ofLp_eq_fderiv_single (φ : EuclideanSpace ℝ ιX → ℝ)
    (x : EuclideanSpace ℝ ιX) (k : ιX) :
    (∇ φ x).ofLp k = fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ)) := by
  have h1 : (∇ φ x).ofLp k = ⟪∇ φ x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1]; exact InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single k 1)

/-- Evaluation identity `(Q.eqJacX x θ *ᵥ u.ofLp) j = fderiv ℝ (fun y ↦ Q.eqCon j y θ) x u`. -/
theorem eqJacX_mulVec (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x u : EuclideanSpace ℝ ιX) (θ : P) (j : ιEq) :
    (Q.eqJacX x θ *ᵥ u.ofLp) j = fderiv ℝ (fun y ↦ Q.eqCon j y θ) x u := by
  conv_rhs => rw [← sum_ofLp_smul_single_id u]
  simp [mulVec, dotProduct, map_sum, map_smul, mul_comm]

/-- Evaluation identity `(Q.ineqJacX x θ *ᵥ u.ofLp) i = fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u`. -/
theorem ineqJacX_mulVec (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x u : EuclideanSpace ℝ ιX) (θ : P) (i : ιIneq) :
    (Q.ineqJacX x θ *ᵥ u.ofLp) i = fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x u := by
  conv_rhs => rw [← sum_ofLp_smul_single_id u]
  simp [mulVec, dotProduct, map_sum, map_smul, mul_comm]

/-- Euclidean Jacobian-transpose characterization of `HasLICQ`: the columns of `(eqJacX)ᵀ` and
active columns of `(ineqJacX)ᵀ` have trivial nullspace. -/
theorem hasLICQ_iff_transpose_mulVec_eq_zero [Fintype ιEq] [Fintype ιIneq]
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P) :
    Q.HasLICQ x θ ↔ ∀ (v : ιEq → ℝ) (w : ιIneq → ℝ), (∀ i, Q.ineqCon i x θ ≠ 0 → w i = 0) →
      (Q.eqJacX x θ)ᵀ *ᵥ v + (Q.ineqJacX x θ)ᵀ *ᵥ w = 0 → v = 0 ∧ w = 0 := by
  rw [Q.hasLICQ_iff_forall_sum_eq_zero x θ]
  refine forall₂_congr fun v w ↦ imp_congr_right fun _ ↦ ?_
  suffices hiff : ((∑ j, v j • fderiv ℝ (fun y ↦ Q.eqCon j y θ) x) +
      (∑ i, w i • fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x) = 0) ↔
      (Q.eqJacX x θ)ᵀ *ᵥ v + (Q.ineqJacX x θ)ᵀ *ᵥ w = 0 by rw [hiff]
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ ?_⟩
  · simpa [Pi.add_apply, mulVec, dotProduct, transpose_apply, mul_comm] using
      congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ ιX) ↦ L (EuclideanSpace.single k 1)) h
  · ext u; conv_lhs => rw [← sum_ofLp_smul_single_id u]
    rw [map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := congr_fun h k
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hk
    rw [map_smul, smul_eq_mul]
    have hval : ((∑ j, v j • fderiv ℝ (fun y ↦ Q.eqCon j y θ) x) +
        (∑ i, w i • fderiv ℝ (fun y ↦ Q.ineqCon i y θ) x)) (EuclideanSpace.single k 1) =
        (∑ j, Q.eqJacX x θ j k * v j) + (∑ i, Q.ineqJacX x θ i k * w i) := by simp [mul_comm]
    rw [hval, hk, mul_zero]

end EuclideanJacobiansFintype

section KKTResidual
variable {ιX P ιEq ιIneq : Type*} [Fintype ιX] [Fintype ιEq] [Fintype ιIneq]

/-- Primal-dual KKT residual map `F_Q((x, ν, lam), θ)` on
`EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)`: stationarity gradient `∇_x L`, equality residuals
`h_j(x, θ)`, and complementary slackness residuals `lam i * g_i(x, θ)`. -/
noncomputable def kktResidualMap (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (z : EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)) (θ : P) :
    EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ) :=
  (∇ (fun y ↦ Q.lagrangian y θ z.2.1 z.2.2) z.1,
    fun j ↦ Q.eqCon j z.1 θ, fun i ↦ z.2.2 i * Q.ineqCon i z.1 θ)

theorem kktResidualMap_def (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (z : EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)) (θ : P) :
    Q.kktResidualMap z θ = (∇ (fun y ↦ Q.lagrangian y θ z.2.1 z.2.2) z.1,
      fun j ↦ Q.eqCon j z.1 θ, fun i ↦ z.2.2 i * Q.ineqCon i z.1 θ) := rfl

@[simp, grind =] theorem kktResidualMap_apply (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (θ : P) :
    Q.kktResidualMap (x, ν, lam) θ =
      (∇ (fun y ↦ Q.lagrangian y θ ν lam) x, fun j ↦ Q.eqCon j x θ,
        fun i ↦ lam i * Q.ineqCon i x θ) := rfl

/-- Characterization of zeros of `kktResidualMap`. -/
theorem kktResidualMap_eq_zero_iff (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (θ : P) :
    Q.kktResidualMap (x, ν, lam) θ = 0 ↔
      fderiv ℝ (fun y ↦ Q.lagrangian y θ ν lam) x = 0 ∧
        (∀ j, Q.eqCon j x θ = 0) ∧ (∀ i, lam i * Q.ineqCon i x θ = 0) := by
  rw [kktResidualMap_apply, Prod.mk_eq_zero, Prod.mk_eq_zero, funext_iff, funext_iff]
  have hgrad : ∇ (fun y ↦ Q.lagrangian y θ ν lam) x = 0 ↔
      fderiv ℝ (fun y ↦ Q.lagrangian y θ ν lam) x = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ιX)).symm.map_eq_zero_iff
  rw [hgrad]; rfl

/-- `Q.IsKKT x θ ν lam` holds iff `Q.kktResidualMap (x, ν, lam) θ = 0` with primal/dual signs. -/
theorem isKKT_iff_kktResidualMap_eq_zero (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.IsKKT x θ ν lam ↔
      Q.kktResidualMap (x, ν, lam) θ = 0 ∧ (∀ i, Q.ineqCon i x θ ≤ 0) ∧ (∀ i, 0 ≤ lam i) := by
  rw [isKKT_iff, kktResidualMap_eq_zero_iff]; tauto

end KKTResidual

section JacobianMatrixDefs
variable {ιX P ιEq ιIneq : Type*} [DecidableEq ιX] [Fintype ιEq] [Fintype ιIneq]
  [DecidableEq ιIneq]

/-- Explicit square KKT Jacobian matrix on `ιX ⊕ ιEq ⊕ ιIneq`:
`[[H, eqJacXᵀ, ineqJacXᵀ], [eqJacX, 0, 0], [diag(lam) * ineqJacX, 0, diag(g)]]`. -/
noncomputable def kktJacobianMatrix (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Matrix (ιX ⊕ ιEq ⊕ ιIneq) (ιX ⊕ ιEq ⊕ ιIneq) ℝ :=
  Matrix.fromBlocks
    (hessianMatrix (fun y ↦ Q.lagrangian y θ ν lam) x)
    (Matrix.of fun k s ↦ match s with
      | Sum.inl j => (Q.eqJacX x θ)ᵀ k j | Sum.inr i => (Q.ineqJacX x θ)ᵀ k i)
    (Matrix.of fun r k ↦ match r with
      | Sum.inl j => Q.eqJacX x θ j k | Sum.inr i => lam i * Q.ineqJacX x θ i k)
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal fun i ↦ Q.ineqCon i x θ))

theorem kktJacobianMatrix_def (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : P) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.kktJacobianMatrix x θ ν lam = Matrix.fromBlocks
      (hessianMatrix (fun y ↦ Q.lagrangian y θ ν lam) x)
      (Matrix.of fun k s ↦ match s with
        | Sum.inl j => (Q.eqJacX x θ)ᵀ k j | Sum.inr i => (Q.ineqJacX x θ)ᵀ k i)
      (Matrix.of fun r k ↦ match r with
        | Sum.inl j => Q.eqJacX x θ j k | Sum.inr i => lam i * Q.ineqJacX x θ i k)
      (Matrix.fromBlocks 0 0 0 (Matrix.diagonal fun i ↦ Q.ineqCon i x θ)) := rfl

@[simp, grind =] theorem kktJacobianMatrix_inl_inl
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (k₁ k₂ : ιX) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inl k₁) (Sum.inl k₂) =
      hessianMatrix (fun y ↦ Q.lagrangian y θ ν lam) x k₁ k₂ := rfl

@[simp, grind =] theorem kktJacobianMatrix_inl_inr_inl
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (k : ιX) (j : ιEq) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inl k) (Sum.inr (Sum.inl j)) = (Q.eqJacX x θ)ᵀ k j := rfl

@[simp, grind =] theorem kktJacobianMatrix_inl_inr_inr
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (k : ιX) (i : ιIneq) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inl k) (Sum.inr (Sum.inr i)) = (Q.ineqJacX x θ)ᵀ k i := rfl

@[simp, grind =] theorem kktJacobianMatrix_inr_inl_inl
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (j : ιEq) (k : ιX) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inr (Sum.inl j)) (Sum.inl k) = Q.eqJacX x θ j k := rfl

@[simp, grind =] theorem kktJacobianMatrix_inr_inl_inr
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (j : ιEq) (s : ιEq ⊕ ιIneq) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inr (Sum.inl j)) (Sum.inr s) = 0 := by cases s <;> rfl

@[simp, grind =] theorem kktJacobianMatrix_inr_inr_inl
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (i : ιIneq) (k : ιX) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inr (Sum.inr i)) (Sum.inl k) =
      lam i * Q.ineqJacX x θ i k := rfl

@[simp, grind =] theorem kktJacobianMatrix_inr_inr_inr_inl
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (i : ιIneq) (j : ιEq) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0 := rfl

@[simp, grind =] theorem kktJacobianMatrix_inr_inr_inr_inr
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (i₁ i₂ : ιIneq) :
    Q.kktJacobianMatrix x θ ν lam (Sum.inr (Sum.inr i₁)) (Sum.inr (Sum.inr i₂)) =
      Matrix.diagonal (fun i ↦ Q.ineqCon i x θ) i₁ i₂ := rfl

/-- Explicit block action of `Q.kktJacobianMatrix x θ ν lam` on `Sum.elim u (Sum.elim v w)`. -/
theorem kktJacobianMatrix_mulVec [Fintype ιX]
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x : EuclideanSpace ℝ ιX) (θ : P)
    (ν : ιEq → ℝ) (lam : ιIneq → ℝ) (u : ιX → ℝ) (v : ιEq → ℝ) (w : ιIneq → ℝ) :
    Q.kktJacobianMatrix x θ ν lam *ᵥ Sum.elim u (Sum.elim v w) =
      Sum.elim
        (hessianMatrix (fun y ↦ Q.lagrangian y θ ν lam) x *ᵥ u +
          (Q.eqJacX x θ)ᵀ *ᵥ v + (Q.ineqJacX x θ)ᵀ *ᵥ w)
        (Sum.elim (Q.eqJacX x θ *ᵥ u)
          (fun i ↦ lam i * (Q.ineqJacX x θ *ᵥ u) i + Q.ineqCon i x θ * w i)) := by
  ext (k | j | i)
  · simp [kktJacobianMatrix, mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  · simp [kktJacobianMatrix, mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [kktJacobianMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.diagonal_apply, Finset.mul_sum, mul_assoc]

end JacobianMatrixDefs

section ParamJacobianMatrixDefs
variable {ιX ιΘ ιEq ιIneq : Type*} [DecidableEq ιX] [DecidableEq ιΘ] [Fintype ιEq] [Fintype ιIneq]

/-- Explicit parameter Jacobian matrix `kktParamJacobianMatrix : Matrix (ιX ⊕ ιEq ⊕ ιIneq) ιΘ ℝ`
recording the partial derivatives of `kktResidualMap` with respect to `θ`. -/
noncomputable def kktParamJacobianMatrix
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : EuclideanSpace ℝ ιΘ) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Matrix (ιX ⊕ ιEq ⊕ ιIneq) ιΘ ℝ :=
  Matrix.of fun r s ↦ match r with
    | Sum.inl k => fderiv ℝ (fun θ' ↦ fderiv ℝ (fun y ↦ Q.lagrangian y θ' ν lam) x
        (EuclideanSpace.single k (1 : ℝ))) θ (EuclideanSpace.single s (1 : ℝ))
    | Sum.inr (Sum.inl j) => fderiv ℝ (fun θ' ↦ Q.eqCon j x θ') θ (EuclideanSpace.single s (1 : ℝ))
    | Sum.inr (Sum.inr i) =>
        lam i * fderiv ℝ (fun θ' ↦ Q.ineqCon i x θ') θ (EuclideanSpace.single s (1 : ℝ))

theorem kktParamJacobianMatrix_def
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : EuclideanSpace ℝ ιΘ) (ν : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.kktParamJacobianMatrix x θ ν lam = Matrix.of fun r s ↦ match r with
      | Sum.inl k => fderiv ℝ (fun θ' ↦ fderiv ℝ (fun y ↦ Q.lagrangian y θ' ν lam) x
          (EuclideanSpace.single k (1 : ℝ))) θ (EuclideanSpace.single s (1 : ℝ))
      | Sum.inr (Sum.inl j) =>
          fderiv ℝ (fun θ' ↦ Q.eqCon j x θ') θ (EuclideanSpace.single s (1 : ℝ))
      | Sum.inr (Sum.inr i) =>
          lam i * fderiv ℝ (fun θ' ↦ Q.ineqCon i x θ') θ (EuclideanSpace.single s (1 : ℝ)) := rfl

@[simp, grind =] theorem kktParamJacobianMatrix_inl
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : EuclideanSpace ℝ ιΘ) (ν : ιEq → ℝ) (lam : ιIneq → ℝ)
    (k : ιX) (s : ιΘ) :
    Q.kktParamJacobianMatrix x θ ν lam (Sum.inl k) s =
      fderiv ℝ (fun θ' ↦ fderiv ℝ (fun y ↦ Q.lagrangian y θ' ν lam) x
        (EuclideanSpace.single k (1 : ℝ))) θ (EuclideanSpace.single s (1 : ℝ)) := rfl

@[simp, grind =] theorem kktParamJacobianMatrix_inr_inl
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : EuclideanSpace ℝ ιΘ) (ν : ιEq → ℝ) (lam : ιIneq → ℝ)
    (j : ιEq) (s : ιΘ) :
    Q.kktParamJacobianMatrix x θ ν lam (Sum.inr (Sum.inl j)) s =
      fderiv ℝ (fun θ' ↦ Q.eqCon j x θ') θ (EuclideanSpace.single s (1 : ℝ)) := rfl

@[simp, grind =] theorem kktParamJacobianMatrix_inr_inr
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq)
    (x : EuclideanSpace ℝ ιX) (θ : EuclideanSpace ℝ ιΘ) (ν : ιEq → ℝ) (lam : ιIneq → ℝ)
    (i : ιIneq) (s : ιΘ) :
    Q.kktParamJacobianMatrix x θ ν lam (Sum.inr (Sum.inr i)) s =
      lam i * fderiv ℝ (fun θ' ↦ Q.ineqCon i x θ') θ (EuclideanSpace.single s (1 : ℝ)) := rfl

end ParamJacobianMatrixDefs

section KKTResidualCalculus
variable {ιX ιΘ ιEq ιIneq : Type*} [Fintype ιX] [Fintype ιΘ] [Fintype ιEq] [Fintype ιIneq]

/-- Under `HasC2Regularity Q x₀ θ₀`, `Function.uncurry Q.kktResidualMap` is `ContDiffOn ℝ 1` on an
open neighborhood of `((x₀, ν₀, lam₀), θ₀)`. -/
theorem exists_isOpen_contDiffOn_kktResidualMap
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : EuclideanSpace ℝ ιΘ} (hC2 : Q.HasC2Regularity x₀ θ₀)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    ∃ S : Set ((EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)) × EuclideanSpace ℝ ιΘ),
      IsOpen S ∧ ((x₀, ν₀, lam₀), θ₀) ∈ S ∧
      ContDiffOn ℝ 1 (Function.uncurry Q.kktResidualMap) S := by
  let E := EuclideanSpace ℝ ιX; let P := EuclideanSpace ℝ ιΘ
  let Z := E × (ιEq → ℝ) × (ιIneq → ℝ)
  obtain ⟨W, hW, hmemW, hfW, heqW, hineqW⟩ :=
    (Q.hasC2Regularity_iff_exists_isOpen_contDiffOn x₀ θ₀).1 hC2
  let π : Z × P → E × P := fun p ↦ (p.1.1, p.2)
  have hπ_cd : ContDiff ℝ 1 π := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  let S : Set (Z × P) := π ⁻¹' W
  let toDualInv := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  let compInl : StrongDual ℝ (E × P) →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.inl ℝ E P).precomp ℝ
  let model : Z × P → Z := fun p ↦
    (toDualInv (compInl (fderiv ℝ (Function.uncurry Q.obj) (π p)) +
      (∑ j, p.1.2.1 j • compInl (fderiv ℝ (Function.uncurry (Q.eqCon j)) (π p))) +
      (∑ i, p.1.2.2 i • compInl (fderiv ℝ (Function.uncurry (Q.ineqCon i)) (π p)))),
      fun j ↦ Function.uncurry (Q.eqCon j) (π p),
      fun i ↦ p.1.2.2 i * Function.uncurry (Q.ineqCon i) (π p))
  have hcd_term : ∀ {g : E × P → ℝ} {p : Z × P}, ContDiffOn ℝ 2 g W → π p ∈ W →
      ContDiffAt ℝ 1 (fun q : Z × P ↦ compInl (fderiv ℝ g (π q))) p := fun hg hu ↦
    compInl.contDiff.contDiffAt.comp _ <|
      ((hg.contDiffAt (hW.mem_nhds hu)).fderiv_right (m := 1) (by norm_num)).comp _ hπ_cd.contDiffAt
  have hν_cd : ∀ j : ιEq, ContDiff ℝ 1 (fun q : Z × P ↦ q.1.2.1 j) :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) j).contDiff).comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hlam_cd : ∀ i : ιIneq, ContDiff ℝ 1 (fun q : Z × P ↦ q.1.2.2 i) :=
    fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ↦ ℝ) i).contDiff).comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hmodel : ContDiffOn ℝ 1 model S := fun p hp ↦ by
    have h1a : ContDiffAt ℝ 1 (fun q : Z × P ↦ compInl (fderiv ℝ (Function.uncurry Q.obj) (π q)) +
        ∑ j, q.1.2.1 j • compInl (fderiv ℝ (Function.uncurry (Q.eqCon j)) (π q))) p :=
      (hcd_term hfW hp).add <| ContDiffAt.sum fun j _ ↦
        (hν_cd j).contDiffAt.smul (hcd_term (heqW j) hp)
    have h1b : ContDiffAt ℝ 1 (fun q : Z × P ↦
        ∑ i, q.1.2.2 i • compInl (fderiv ℝ (Function.uncurry (Q.ineqCon i)) (π q))) p :=
      ContDiffAt.sum fun i _ ↦ (hlam_cd i).contDiffAt.smul (hcd_term (hineqW i) hp)
    have h1 : ContDiffAt ℝ 1 (fun q : Z × P ↦ (model q).1) p :=
      toDualInv.contDiff.contDiffAt.comp p (h1a.add h1b)
    have h2 : ContDiffAt ℝ 1 (fun q : Z × P ↦ (model q).2.1) p :=
      contDiffAt_pi.2 fun j ↦
        (((heqW j).contDiffAt (hW.mem_nhds hp)).of_le (by norm_num)).comp p hπ_cd.contDiffAt
    have h3 : ContDiffAt ℝ 1 (fun q : Z × P ↦ (model q).2.2) p :=
      contDiffAt_pi.2 fun i ↦ (hlam_cd i).contDiffAt.mul <|
        (((hineqW i).contDiffAt (hW.mem_nhds hp)).of_le (by norm_num)).comp p hπ_cd.contDiffAt
    exact (h1.prodMk (h2.prodMk h3)).contDiffWithinAt
  refine ⟨S, hW.preimage hπ_cd.continuous, hmemW, hmodel.congr fun p hp ↦ ?_⟩
  have hx_deriv : ∀ {g : E → P → ℝ}, ContDiffOn ℝ 2 (Function.uncurry g) W →
      HasFDerivAt (fun y ↦ g y p.2) (compInl (fderiv ℝ (Function.uncurry g) (π p))) p.1.1 :=
    fun {g} hg ↦ by
      have h1 : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (π p))
          (p.1.1, p.2) :=
        ((hg.contDiffAt (hW.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
      exact h1.comp p.1.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1.1 p.2)
  have hL := (((hx_deriv hfW).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hx_deriv (heqW j)).const_mul (p.1.2.1 j))).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hx_deriv (hineqW i)).const_mul (p.1.2.2 i))).fderiv
  change (toDualInv (fderiv ℝ (((fun y ↦ Q.obj y p.2) +
      fun a ↦ ∑ j, p.1.2.1 j * Q.eqCon j a p.2) +
      fun a ↦ ∑ i, p.1.2.2 i * Q.ineqCon i a p.2) p.1.1),
    fun j ↦ Q.eqCon j p.1.1 p.2, fun i ↦ p.1.2.2 i * Q.ineqCon i p.1.1 p.2) = model p
  rw [hL]; rfl

/-- Pointwise `ContDiffAt ℝ 1` of `Function.uncurry Q.kktResidualMap` at `((x₀, ν₀, lam₀), θ₀)`. -/
theorem contDiffAt_kktResidualMap
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : EuclideanSpace ℝ ιΘ} (hC2 : Q.HasC2Regularity x₀ θ₀)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry Q.kktResidualMap) ((x₀, ν₀, lam₀), θ₀) := by
  obtain ⟨S, hS, hmem, hOn⟩ := Q.exists_isOpen_contDiffOn_kktResidualMap hC2 ν₀ lam₀
  exact hOn.contDiffAt (hS.mem_nhds hmem)

/-- Partial Fréchet derivative of `Q.kktResidualMap` with respect to `z = (x, ν, lam)` at
`(x₀, ν₀, lam₀, θ₀)` matches `Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀`. -/
theorem hasFDerivAt_kktResidualMap_z [DecidableEq ιX] [DecidableEq ιIneq]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : EuclideanSpace ℝ ιΘ} (hC2 : Q.HasC2Regularity x₀ θ₀)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    let e := primalDualVecEquiv ιX ιEq ιIneq
    let Kclm := (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀).mulVecLin.toContinuousLinearMap
    HasFDerivAt (fun z ↦ Q.kktResidualMap z θ₀)
      (e.symm.toContinuousLinearMap ∘L Kclm ∘L e.toContinuousLinearMap) (x₀, ν₀, lam₀) := by
  intro e Kclm
  let E := EuclideanSpace ℝ ιX; let Z := E × (ιEq → ℝ) × (ιIneq → ℝ)
  let z₀ : Z := (x₀, ν₀, lam₀)
  let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (ιIneq → ℝ))
  let snd1Z := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (ιIneq → ℝ)))
  let snd2Z := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (ιIneq → ℝ)))
  suffices hpi : HasFDerivAt (fun z : Z ↦ e (Q.kktResidualMap z θ₀))
      (Kclm ∘L e.toContinuousLinearMap) z₀ by
    exact (e.symm.hasFDerivAt.comp z₀ hpi).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (e.symm_apply_apply _).symm)
  have hpi_eq : Kclm ∘L e.toContinuousLinearMap = ContinuousLinearMap.pi
      (fun r ↦ (ContinuousLinearMap.proj r).comp (Kclm ∘L e.toContinuousLinearMap)) := by
    apply ContinuousLinearMap.ext; intro z; rfl
  rw [hpi_eq, hasFDerivAt_pi]; intro r; rcases r with k | j | i
  · let ek : E := EuclideanSpace.single k (1 : ℝ)
    let evalEk : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ek
    have hf2 := hC2.contDiffAt_obj_x
    have heq2 := hC2.contDiffAt_eqCon_x
    have hineq2 := hC2.contDiffAt_ineqCon_x
    have hx_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (fun y ↦ Q.obj y θ₀) x ∧
        (∀ j, DifferentiableAt ℝ (fun y ↦ Q.eqCon j y θ₀) x) ∧
        (∀ i, DifferentiableAt ℝ (fun y ↦ Q.ineqCon i y θ₀) x) :=
      ((hf2.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)).and <|
        (Filter.eventually_all.2 fun j ↦
          ((heq2 j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)).and
        (Filter.eventually_all.2 fun i ↦
          ((hineq2 i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
    have hev : (fun z : Z ↦ e (Q.kktResidualMap z θ₀) (Sum.inl k)) =ᶠ[𝓝 z₀]
        fun z : Z ↦ evalEk (fderiv ℝ (fun y ↦ Q.obj y θ₀) z.1) +
          (∑ j, z.2.1 j * evalEk (fderiv ℝ (fun y ↦ Q.eqCon j y θ₀) z.1)) +
          (∑ i, z.2.2 i * evalEk (fderiv ℝ (fun y ↦ Q.ineqCon i y θ₀) z.1)) := by
      filter_upwards [continuous_fst.continuousAt (x := z₀) |>.eventually hx_ev] with z
        ⟨hdf, hdeq, hdineq⟩
      change (∇ (fun y ↦ Q.lagrangian y θ₀ z.2.1 z.2.2) z.1).ofLp k = _
      rw [gradient_ofLp_eq_fderiv_single]
      have hL := (((hdf.hasFDerivAt.add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          (hdeq j).hasFDerivAt.const_mul (z.2.1 j))).add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          (hdineq i).hasFDerivAt.const_mul (z.2.2 i)))).fderiv
      change fderiv ℝ (((fun y ↦ Q.obj y θ₀) + fun a ↦ ∑ c, z.2.1 c * Q.eqCon c a θ₀) +
        fun a ↦ ∑ c, z.2.2 c * Q.ineqCon c a θ₀) z.1 ek = _
      rw [hL]; simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, evalEk, ek,
        ContinuousLinearMap.apply_apply]; rfl
    have hbase : ∀ {g : E → ℝ}, ContDiffAt ℝ 2 g x₀ →
        HasFDerivAt (fun z : Z ↦ evalEk (fderiv ℝ g z.1))
          (evalEk.comp ((fderiv ℝ (fderiv ℝ g) x₀).comp fstZ)) z₀ := fun hg ↦
      evalEk.hasFDerivAt.comp z₀ <|
        (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp
          z₀ fstZ.hasFDerivAt
    have hmul_d : ∀ {g : E → ℝ} (projZ : Z →L[ℝ] ℝ), ContDiffAt ℝ 2 g x₀ →
        HasFDerivAt (fun z : Z ↦ projZ z * evalEk (fderiv ℝ g z.1))
          (projZ z₀ • (evalEk.comp ((fderiv ℝ (fderiv ℝ g) x₀).comp fstZ)) +
            fderiv ℝ g x₀ ek • projZ) z₀ := fun projZ hg ↦ by
      exact (projZ.hasFDerivAt.mul (hbase hg)).congr_fderiv (by
        apply ContinuousLinearMap.ext; intro v
        simp [evalEk, z₀, add_comm])
    have hcomb := (((hbase hf2).add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      hmul_d ((ContinuousLinearMap.proj j).comp snd1Z) (heq2 j))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        hmul_d ((ContinuousLinearMap.proj i).comp snd2Z) (hineq2 i))).congr_of_eventuallyEq hev
    refine hcomb.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨u, v, w⟩
    have hfst : fstZ (u, v, w) = u := rfl
    have hsnd1_0 : snd1Z z₀ = ν₀ := rfl
    have hsnd2_0 : snd2Z z₀ = lam₀ := rfl
    have hsnd1 : snd1Z (u, v, w) = v := rfl
    have hsnd2 : snd2Z (u, v, w) = w := rfl
    have hL2 : fderiv ℝ (fderiv ℝ (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀)) x₀ u ek =
        fderiv ℝ (fderiv ℝ (fun y ↦ Q.obj y θ₀)) x₀ u ek +
        (∑ j, ν₀ j * fderiv ℝ (fderiv ℝ (fun y ↦ Q.eqCon j y θ₀)) x₀ u ek) +
        (∑ i, lam₀ i * fderiv ℝ (fderiv ℝ (fun y ↦ Q.ineqCon i y θ₀)) x₀ u ek) := by
      have heq_f : (fun y ↦ fderiv ℝ (fun z ↦ Q.lagrangian z θ₀ ν₀ lam₀) y) =ᶠ[𝓝 x₀]
          fun y ↦ fderiv ℝ (fun z ↦ Q.obj z θ₀) y +
            (∑ j, ν₀ j • fderiv ℝ (fun z ↦ Q.eqCon j z θ₀) y) +
            (∑ i, lam₀ i • fderiv ℝ (fun z ↦ Q.ineqCon i z θ₀) y) :=
        hx_ev.mono fun y ⟨hyf, hyeq, hyineq⟩ ↦ (((hyf.hasFDerivAt.add
          (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
            (hyeq j).hasFDerivAt.const_mul (ν₀ j))).add
          (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
            (hyineq i).hasFDerivAt.const_mul (lam₀ i)))).fderiv
      rw [heq_f.fderiv_eq]
      have hd2 := (((((hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt).add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          ((((heq2 j).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt).const_smul (ν₀ j))).add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          ((((hineq2 i).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt).const_smul (lam₀ i))).fderiv
      change fderiv ℝ (((fderiv ℝ fun x ↦ Q.obj x θ₀) +
        fun a ↦ ∑ c, (ν₀ c • fderiv ℝ fun x ↦ Q.eqCon c x θ₀) a) +
        fun a ↦ ∑ c, (lam₀ c • fderiv ℝ fun x ↦ Q.ineqCon c x θ₀) a) x₀ u ek = _
      rw [hd2]; simp
    have hsymm : fderiv ℝ (fderiv ℝ (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀)) x₀ u ek =
        (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ u.ofLp) k := by
      rw [(hC2.contDiffAt_lagrangian_x ν₀ lam₀).isSymmSndFDerivAt (by norm_num) u ek]
      conv_lhs => rw [← sum_ofLp_smul_single_id u]
      simp [hessianMatrix_apply, mulVec, dotProduct, map_sum, map_smul, mul_comm, ek]
    have hk_rhs : (Kclm (e (u, v, w))) (Sum.inl k) =
        (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ u.ofLp) k +
        ((Q.eqJacX x₀ θ₀)ᵀ *ᵥ v) k + ((Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w) k := by
      simpa [Kclm, e, primalDualVecEquiv] using
        congr_fun (Q.kktJacobianMatrix_mulVec x₀ θ₀ ν₀ lam₀ u.ofLp v w) (Sum.inl k)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [hk_rhs, ← hsymm, hL2]
    simp [evalEk, hfst, hsnd1_0, hsnd2_0, hsnd1, hsnd2, mulVec, dotProduct, transpose_apply,
      eqJacX_apply, ineqJacX_apply, ek, Finset.sum_add_distrib]
    ring
  · refine (((hC2.contDiffAt_eqCon_x j).differentiableAt (by norm_num)).hasFDerivAt.comp z₀
      fstZ.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u, v, w⟩
    have hfst : fstZ (u, v, w) = u := rfl
    simpa [Kclm, e, primalDualVecEquiv, hfst, Q.eqJacX_mulVec x₀ u θ₀ j] using
      (congr_fun (Q.kktJacobianMatrix_mulVec x₀ θ₀ ν₀ lam₀ u.ofLp v w) (Sum.inr (Sum.inl j))).symm
  · have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ↦ ℝ) i).comp
      snd2Z).hasFDerivAt (x := z₀)
    have h2 := ((hC2.contDiffAt_ineqCon_x i).differentiableAt (by norm_num)).hasFDerivAt.comp z₀
      fstZ.hasFDerivAt
    refine (h1.mul h2).congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨u, v, w⟩
    have hm : (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀ *ᵥ e (u, v, w)) (Sum.inr (Sum.inr i)) =
        lam₀ i * (Q.ineqJacX x₀ θ₀ *ᵥ u.ofLp) i + Q.ineqCon i x₀ θ₀ * w i := by
      simpa [e, primalDualVecEquiv] using
        congr_fun (Q.kktJacobianMatrix_mulVec x₀ θ₀ ν₀ lam₀ u.ofLp v w) (Sum.inr (Sum.inr i))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, Kclm, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
      fstZ, snd2Z, z₀, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [← Q.ineqJacX_mulVec x₀ u θ₀ i, hm]

/-- Formula for `fderiv ℝ (fun z ↦ Q.kktResidualMap z θ₀) (x₀, ν₀, lam₀)`. -/
theorem fderiv_kktResidualMap_z [DecidableEq ιX] [DecidableEq ιIneq]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : EuclideanSpace ℝ ιΘ} (hC2 : Q.HasC2Regularity x₀ θ₀)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    let e := primalDualVecEquiv ιX ιEq ιIneq
    fderiv ℝ (fun z ↦ Q.kktResidualMap z θ₀) (x₀, ν₀, lam₀) =
      e.symm.toContinuousLinearMap ∘L
        (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀).mulVecLin.toContinuousLinearMap ∘L
        e.toContinuousLinearMap :=
  (Q.hasFDerivAt_kktResidualMap_z hC2 ν₀ lam₀).fderiv

/-- Partial Fréchet derivative of `Q.kktResidualMap` with respect to `θ` at `(x₀, ν₀, lam₀, θ₀)`
matches `Q.kktParamJacobianMatrix x₀ θ₀ ν₀ lam₀`. -/
theorem hasFDerivAt_kktResidualMap_param [DecidableEq ιX] [DecidableEq ιΘ]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : EuclideanSpace ℝ ιΘ} (hC2 : Q.HasC2Regularity x₀ θ₀)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    let e := primalDualVecEquiv ιX ιEq ιIneq
    let θEquiv := (EuclideanSpace.equiv ιΘ ℝ).toContinuousLinearMap
    let Bclm := (Q.kktParamJacobianMatrix x₀ θ₀ ν₀ lam₀).mulVecLin.toContinuousLinearMap
    HasFDerivAt (fun θ ↦ Q.kktResidualMap (x₀, ν₀, lam₀) θ)
      (e.symm.toContinuousLinearMap ∘L Bclm ∘L θEquiv) θ₀ := by
  intro e θEquiv Bclm
  let z₀ : EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ) := (x₀, ν₀, lam₀)
  have hslice_diff : DifferentiableAt ℝ (fun θ ↦ e (Q.kktResidualMap z₀ θ)) θ₀ :=
    (e.contDiff.contDiffAt.comp θ₀ ((Q.contDiffAt_kktResidualMap hC2 ν₀ lam₀).comp θ₀
      (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt one_ne_zero
  suffices hpi : HasFDerivAt (fun θ ↦ e (Q.kktResidualMap z₀ θ)) (Bclm ∘L θEquiv) θ₀ by
    exact (e.symm.hasFDerivAt.comp θ₀ hpi).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ (e.symm_apply_apply _).symm)
  have hpi_eq : Bclm ∘L θEquiv =
      ContinuousLinearMap.pi (fun r ↦ (ContinuousLinearMap.proj r).comp (Bclm ∘L θEquiv)) := by
    apply ContinuousLinearMap.ext; intro dθ; rfl
  rw [hpi_eq, hasFDerivAt_pi]; intro r
  refine ((differentiableAt_pi.1 hslice_diff) r).hasFDerivAt.congr_fderiv ?_
  ext dθ
  have hdθ : dθ = ∑ s : ιΘ, dθ.ofLp s • EuclideanSpace.single s (1 : ℝ) :=
    (sum_ofLp_smul_single_id dθ).symm
  rcases r with k | j | i
  · rw [show (fun θ ↦ e (Q.kktResidualMap z₀ θ) (Sum.inl k)) =
      fun θ ↦ fderiv ℝ (fun y ↦ Q.lagrangian y θ ν₀ lam₀) x₀ (EuclideanSpace.single k 1) from
      funext fun θ ↦ gradient_ofLp_eq_fderiv_single _ x₀ k]
    conv_lhs => rw [hdθ]
    simp [Bclm, θEquiv, mulVec, dotProduct, map_sum, map_smul, mul_comm]
  · conv_lhs => rw [hdθ]
    change fderiv ℝ (fun θ ↦ Q.eqCon j x₀ θ) θ₀ (∑ s, dθ.ofLp s • EuclideanSpace.single s 1) = _
    simp [Bclm, θEquiv, mulVec, dotProduct, map_sum, map_smul, mul_comm]
  · have hi_diff : DifferentiableAt ℝ (fun θ ↦ Q.ineqCon i x₀ θ) θ₀ :=
      (((hC2.contDiffAt_ineqCon i).comp θ₀
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num))
    change fderiv ℝ (fun θ ↦ lam₀ i * Q.ineqCon i x₀ θ) θ₀ dθ = _
    rw [(hi_diff.hasFDerivAt.const_mul (lam₀ i)).fderiv]
    conv_lhs => rw [hdθ]
    simp [Bclm, θEquiv, mulVec, dotProduct, map_sum, map_smul, mul_comm]

/-- Formula for `fderiv ℝ (fun θ ↦ Q.kktResidualMap (x₀, ν₀, lam₀) θ) θ₀`. -/
theorem fderiv_kktResidualMap_param [DecidableEq ιX] [DecidableEq ιΘ]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : EuclideanSpace ℝ ιΘ} (hC2 : Q.HasC2Regularity x₀ θ₀)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    let e := primalDualVecEquiv ιX ιEq ιIneq
    let θEquiv := (EuclideanSpace.equiv ιΘ ℝ).toContinuousLinearMap
    fderiv ℝ (fun θ ↦ Q.kktResidualMap (x₀, ν₀, lam₀) θ) θ₀ =
      e.symm.toContinuousLinearMap ∘L
        (Q.kktParamJacobianMatrix x₀ θ₀ ν₀ lam₀).mulVecLin.toContinuousLinearMap ∘L θEquiv :=
  (Q.hasFDerivAt_kktResidualMap_param hC2 ν₀ lam₀).fderiv

end KKTResidualCalculus

end ParametricNLP

end Optimization
