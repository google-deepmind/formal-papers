module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Implicit
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Karush–Kuhn–Tucker First-Order Optimality Conditions and LICQ

Smooth nonlinear programming $\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$ in Banach spaces
and complete real inner product spaces:

1. **Programs & active sets**: `NonlinearProgram`, `IsFeasible`, `feasibleSet`, `activeSet`,
   `eventually_activeSet_subset`.
2. **Lagrangian calculus**: `lagrangian`, `HasFDerivAt`/`fderiv`, `ContDiffAt`, and
   `HasGradientAt`/`gradient` rules.
3. **LICQ & openness**: `HasLICQ`, finite-sum/gradient/surjectivity characterizations, and local
   persistence (`eventually_of_continuousAt_fderiv`, `eventually_of_contDiffAt`).
4. **KKT points & uniqueness**: `IsKKTPoint`, equivalences via `fderiv`/`gradient` of the
   Lagrangian, and `IsKKTPoint.unique_multipliers_of_hasLICQ`.
5. **First-order KKT necessity under LICQ**: `linearizedFeasibleCone`, implicit-function tangent
   curves, and KKT existence/uniqueness via Farkas' lemma (plus $C^1$ specializations).
6. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: positive LICQ + KKT + global minimum,
   feasible non-stationary point, dependent active constraints, and a $C^2$ KKT non-minimizer.

## Main declarations

- `Optimization.NonlinearProgram`, `IsFeasible`, `feasibleSet`, `activeSet`,
  `eventually_activeSet_subset`, `lagrangian`, `hasFDerivAt_lagrangian`, `fderiv_lagrangian`,
  `contDiffAt_lagrangian`, `hasGradientAt_lagrangian`, `gradient_lagrangian`.
- `HasLICQ`, `hasLICQ_iff_forall_sum_eq_zero`, `hasLICQ_iff_gradient`, `hasLICQ_iff_range_eq_top`,
  `HasLICQ.eventually_of_continuousAt_fderiv`, `HasLICQ.eventually_of_contDiffAt`.
- `IsKKTPoint`, `isKKTPoint_iff_fderiv_lagrangian`, `isKKTPoint_iff_gradient`,
  `isKKTPoint_iff_gradient_lagrangian`, `IsKKTPoint.unique_multipliers_of_hasLICQ`.
- `linearizedFeasibleCone`, `exists_feasible_curve_of_hasLICQ`,
  `fderiv_obj_nonneg_of_isLocalMinOn_hasLICQ`, `exists_isKKTPoint_of_isLocalMinOn_hasLICQ`,
  `existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ`,
  `exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ`,
  `existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ`.
- `Optimization.exists_hasLICQ_isKKTPoint_fin2`,
  `Optimization.exists_feasible_not_isKKTPoint_fin2`, `Optimization.exists_not_hasLICQ_fin2`,
  `Optimization.exists_contDiff_kkt_not_isLocalMinOn_fin2`.

## References

* Anugrah Jo Joshy, John T. Hwang, *OpenSQP: A Reconfigurable Open-Source SQP Algorithm in
  Python for Nonlinear Optimization*, arXiv:2512.05392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization

/-! ### 1. Nonlinear Programs, Feasibility, and Active Sets -/

/-- A nonlinear programming problem over `E` with equality constraints `eqCon i x = 0` (`i : ιEq`)
and lower-bounded inequality constraints `0 ≤ ineqCon j x` (`j : ιIneq`). -/
@[ext]
structure NonlinearProgram (E ιEq ιIneq : Type*) where
  /-- Objective function to be minimized. -/
  obj : E → ℝ
  /-- Equality constraint functions (`eqCon i x = 0`). -/
  eqCon : ιEq → E → ℝ
  /-- Inequality constraint functions (`0 ≤ ineqCon j x`). -/
  ineqCon : ιIneq → E → ℝ

namespace NonlinearProgram

section Basic
variable {E ιEq ιIneq : Type*}

/-- Feasibility predicate: all equalities vanish and all inequalities are nonnegative. -/
def IsFeasible (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  (∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x)

/-- Definitional unfolding of `NonlinearProgram.IsFeasible`. -/
theorem isFeasible_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.IsFeasible x = ((∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x)) := rfl

@[simp, grind =] theorem isFeasible_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.IsFeasible x ↔ (∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) := Iff.rfl

/-- The feasible set `{x | P.IsFeasible x}` of `P`. -/
def feasibleSet (P : NonlinearProgram E ιEq ιIneq) : Set E := {x | P.IsFeasible x}

/-- Definitional unfolding of `NonlinearProgram.feasibleSet`. -/
theorem feasibleSet_def (P : NonlinearProgram E ιEq ιIneq) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : NonlinearProgram E ιEq ιIneq) {x : E} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- The set of active inequality indices `{j | P.ineqCon j x = 0}` at `x`. -/
def activeSet (P : NonlinearProgram E ιEq ιIneq) (x : E) : Set ιIneq := {j | P.ineqCon j x = 0}

/-- Definitional unfolding of `NonlinearProgram.activeSet`. -/
theorem activeSet_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.activeSet x = {j | P.ineqCon j x = 0} := rfl

@[simp, grind =] theorem mem_activeSet_iff (P : NonlinearProgram E ιEq ιIneq) {x : E} {j : ιIneq} :
    j ∈ P.activeSet x ↔ P.ineqCon j x = 0 := Iff.rfl

/-- At a feasible point `x`, every inactive inequality constraint is strictly positive. -/
theorem IsFeasible.ineqCon_pos_of_not_mem_activeSet {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hx : P.IsFeasible x) {j : ιIneq} (hj : j ∉ P.activeSet x) : 0 < P.ineqCon j x :=
  lt_of_le_of_ne (hx.2 j) (Ne.symm hj)

/-- For finitely many continuous inequality constraints, the active set is locally non-expanding. -/
theorem eventually_activeSet_subset [TopologicalSpace E] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hcont : ∀ j, ContinuousAt (P.ineqCon j) x) :
    ∀ᶠ y in 𝓝 x, P.activeSet y ⊆ P.activeSet x := by
  have hevt : ∀ᶠ y in 𝓝 x, ∀ j : ιIneq, P.ineqCon j y = 0 → P.ineqCon j x = 0 :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : P.ineqCon j x = 0
      · exact Eventually.of_forall fun _ _ ↦ hj
      · filter_upwards [(hcont j).eventually (isOpen_ne.mem_nhds hj)] with y hy hz
        exact absurd hz hy
  filter_upwards [hevt] with y hy j hj using hy j hj

private lemma sum_active_eq_sum {M : Type*} [AddCommMonoid M] [Module ℝ M] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) [DecidablePred fun j : ιIneq ↦ P.ineqCon j x = 0]
    (lam : ιIneq → ℝ) (v : ιIneq → M) (hzero : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    (∑ j : {j : ιIneq // P.ineqCon j x = 0}, lam j.val • v j.val) = ∑ j : ιIneq, lam j • v j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
  have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0), lam j • v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero j (by simpa [mem_activeSet_iff] using (Finset.mem_filter.1 hj).2), zero_smul]
  rw [hinact, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ P.ineqCon j x = 0))
    (p := fun j : ιIneq ↦ P.ineqCon j x = 0) (fun _ ↦ by simp) (fun j ↦ lam j • v j)).symm
end Basic

/-! ### 2. Lagrangian and Calculus Rules -/

section Lagrangian
variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- The Lagrangian `L(x, μ, λ) = obj x - ∑ i, μ i * eqCon i x - ∑ j, lam j * ineqCon j x`. -/
def lagrangian (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : ℝ :=
  P.obj x - (∑ i, μ i * P.eqCon i x) - (∑ j, lam j * P.ineqCon j x)

/-- Definitional unfolding of `NonlinearProgram.lagrangian`. -/
theorem lagrangian_def (P : NonlinearProgram E ιEq ιIneq) :
    P.lagrangian = fun x μ lam ↦
      P.obj x - (∑ i, μ i * P.eqCon i x) - (∑ j, lam j * P.ineqCon j x) := rfl

@[simp, grind =] theorem lagrangian_apply (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.lagrangian x μ lam = P.obj x - (∑ i, μ i * P.eqCon i x) - (∑ j, lam j * P.ineqCon j x) :=
  rfl
end Lagrangian

section LagrangianCalculus
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Fréchet derivative rule for the Lagrangian with respect to `x`. -/
theorem hasFDerivAt_lagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} {f' : StrongDual ℝ E} {h' : ιEq → StrongDual ℝ E}
    {g' : ιIneq → StrongDual ℝ E} (hf : HasFDerivAt P.obj f' x)
    (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x) :
    HasFDerivAt (fun y ↦ P.lagrangian y μ lam)
      (f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j)) x :=
  (hf.fun_sub (HasFDerivAt.fun_sum fun i _ ↦ (hEq i).const_mul (μ i))).fun_sub
    (HasFDerivAt.fun_sum fun j _ ↦ (hIneq j).const_mul (lam j))

/-- Formula for `fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x`. -/
theorem fderiv_lagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x =
      fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) :=
  (P.hasFDerivAt_lagrangian hf.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt)).fderiv

/-- `C^n` regularity of the Lagrangian at `x`. -/
theorem contDiffAt_lagrangian {n : WithTop ℕ∞} (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : ContDiffAt ℝ n P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ n (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ n (P.ineqCon j) x) :
    ContDiffAt ℝ n (fun y ↦ P.lagrangian y μ lam) x :=
  (hf.sub (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hEq i))).sub
    (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hIneq j))
end LagrangianCalculus

section LagrangianGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Gradient formula (`HasGradientAt`) for the Lagrangian on a complete inner product space. -/
theorem hasGradientAt_lagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} {f' : E} {h' : ιEq → E} {g' : ιIneq → E} (hf : HasGradientAt P.obj f' x)
    (hEq : ∀ i, HasGradientAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasGradientAt (P.ineqCon j) (g' j) x) :
    HasGradientAt (fun y ↦ P.lagrangian y μ lam)
      (f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_sub, map_sum, map_sum]
  simpa only [map_smul] using P.hasFDerivAt_lagrangian (hasGradientAt_iff_hasFDerivAt.1 hf)
    (fun i ↦ hasGradientAt_iff_hasFDerivAt.1 (hEq i))
    (fun j ↦ hasGradientAt_iff_hasFDerivAt.1 (hIneq j))

/-- Formula for `gradient (fun y ↦ P.lagrangian y μ lam) x`. -/
theorem gradient_lagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    ∇ (fun y ↦ P.lagrangian y μ lam) x =
      ∇ P.obj x - (∑ i, μ i • ∇ (P.eqCon i) x) - (∑ j, lam j • ∇ (P.ineqCon j) x) :=
  (P.hasGradientAt_lagrangian hf.hasGradientAt (fun i ↦ (hEq i).hasGradientAt)
    (fun j ↦ (hIneq j).hasGradientAt)).gradient
end LagrangianGradient

/-! ### 3. Linear Independence Constraint Qualification (LICQ) -/

section LICQ
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear independence constraint qualification (LICQ) at `x`: Fréchet derivatives of all
equality constraints and active inequality constraints are linearly independent in `StrongDual`. -/
def HasLICQ (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
    (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.val) x))

/-- Definitional unfolding of `NonlinearProgram.HasLICQ`. -/
theorem hasLICQ_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasLICQ x = LinearIndependent ℝ (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.val) x)) := rfl

@[simp, grind =] theorem hasLICQ_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasLICQ x ↔ LinearIndependent ℝ (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.val) x)) := Iff.rfl

/-- Finite-sum characterization of LICQ: `P.HasLICQ x` holds iff the only multipliers `(μ, lam)`
vanishing off `P.activeSet x` with zero linear combination of derivatives are `(0, 0)`. -/
theorem hasLICQ_iff_forall_sum_eq_zero [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasLICQ x ↔ ∀ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, j ∉ P.activeSet x → lam j = 0) →
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0 →
      μ = 0 ∧ lam = 0 := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  rw [hasLICQ_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hlicq μ lam hzero hsum ↦ ?_, fun hall c hcsum ↦ ?_⟩
  · have hc := hlicq (Sum.elim μ fun j : A ↦ lam j.val) (by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
      rwa [P.sum_active_eq_sum x lam (fun j ↦ fderiv ℝ (P.ineqCon j) x) hzero])
    exact ⟨funext fun i ↦ hc (Sum.inl i), funext fun j ↦
      if hj : P.ineqCon j x = 0 then hc (Sum.inr ⟨j, hj⟩) else hzero j hj⟩
  · let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then c (Sum.inr ⟨j, h⟩) else 0
    have hzero : ∀ j, j ∉ P.activeSet x → lam j = 0 := fun j hj ↦ by
      simp [lam, show ¬ P.ineqCon j x = 0 from hj]
    have hsumA : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
        ∑ j : A, c (Sum.inr j) • fderiv ℝ (P.ineqCon j.val) x := by
      rw [← P.sum_active_eq_sum x lam (fun j ↦ fderiv ℝ (P.ineqCon j) x) hzero]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [lam, j.property]
    obtain ⟨hμ, hlam⟩ := hall (fun i ↦ c (Sum.inl i)) lam hzero
      (by rw [hsumA]; rw [Fintype.sum_sum_type] at hcsum; simpa using hcsum)
    rintro (i | j) <;> [exact congr_fun hμ i; simpa [lam, j.property] using congr_fun hlam j.val]

private theorem linearIndependent_iff_range_pi_eq_top {κ : Type*} [Finite κ]
    (f : κ → StrongDual ℝ E) : LinearIndependent ℝ f ↔ (ContinuousLinearMap.pi f).range = ⊤ := by
  classical
  cases nonempty_fintype κ
  refine ⟨fun hf ↦ by_contra fun hne ↦ ?_,
    fun htop ↦ Fintype.linearIndependent_iff.2 fun c hc k ↦ ?_⟩
  · obtain ⟨Λ, hΛ0, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top (ContinuousLinearMap.pi f).range (lt_top_iff_ne_top.2 hne)
    obtain ⟨c, rfl⟩ := (LinearEquiv.piRing ℝ ℝ κ ℝ).symm.surjective Λ
    have hc_sum : ∑ k : κ, c k • f k = 0 := by
      ext v
      simpa [FunLike.coe_sum, Finset.sum_apply, mul_comm] using
        (LinearMap.mem_ker.1 (hker ⟨v, rfl⟩))
    exact hΛ0 (by simp [show c = 0 from funext ((Fintype.linearIndependent_iff.1 hf) c hc_sum)])
  · obtain ⟨v, hv⟩ : (Pi.single k (1 : ℝ) : κ → ℝ) ∈ (ContinuousLinearMap.pi f).range := by
      rw [htop]; trivial
    have hval : (∑ j : κ, c j • f j) v = c k := calc
      (∑ j : κ, c j • f j) v = ∑ j : κ, c j * f j v := by simp
      _ = ∑ j : κ, c j * (Pi.single k (1 : ℝ) : κ → ℝ) j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [show f j v = _ from congr_fun hv j]
      _ = c k := by simp [Pi.single_apply]
    linarith [show (∑ j : κ, c j • f j) v = 0 by rw [hc]; rfl]

/-- On any real seminormed space with finitely many constraints, LICQ holds at `x` iff the active
constraint Fréchet derivative map (`ContinuousLinearMap.pi`) is surjective. -/
theorem hasLICQ_iff_range_eq_top [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasLICQ x ↔ (ContinuousLinearMap.pi (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.val) x))).range = ⊤ :=
  linearIndependent_iff_range_pi_eq_top _
end LICQ

section LICQNormedAndGradient
variable {E ιEq ιIneq : Type*}

/-- Equivalent gradient formulation of LICQ on a complete real inner product space via
`InnerProductSpace.toDual`. -/
theorem hasLICQ_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasLICQ x ↔ LinearIndependent ℝ (Sum.elim (fun i : ιEq ↦ ∇ (P.eqCon i) x)
      (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ ∇ (P.ineqCon j.val) x)) := by
  let e : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  have hcomp : Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.val) x) =
      e.toLinearMap ∘ Sum.elim (fun i : ιEq ↦ ∇ (P.eqCon i) x)
        (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ ∇ (P.ineqCon j.val) x) := by
    funext k; cases k <;> simp [e]
  rw [hasLICQ_iff, hcomp]
  exact ⟨fun h ↦ h.of_comp e.toLinearMap, fun h ↦ h.map' e.toLinearMap e.ker⟩

/-- **Openness of LICQ**: if `ιEq` and `ιIneq` are finite, the inequality constraints and all
constraint Fréchet derivatives are continuous at `x`, and LICQ holds at `x`, then LICQ holds on a
neighborhood of `x`. -/
theorem HasLICQ.eventually_of_continuousAt_fderiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E} (hlicq : P.HasLICQ x)
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x) : ∀ᶠ y in 𝓝 x, P.HasLICQ y := by
  let A := {j : ιIneq // P.ineqCon j x = 0}
  let Φ : E → ιEq ⊕ A → StrongDual ℝ E := fun y ↦
    Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y) (fun j : A ↦ fderiv ℝ (P.ineqCon j.val) y)
  have hΦ_cont : ContinuousAt Φ x :=
    continuousAt_pi.2 fun k ↦ match k with | Sum.inl i => hEqDeriv i | Sum.inr j => hIneqDeriv j.val
  have hΦx : LinearIndependent ℝ (Φ x) := hlicq
  filter_upwards [P.eventually_activeSet_subset hIneqCont, hΦ_cont.eventually hΦx.eventually]
    with y hsub hindep
  let e : ιEq ⊕ {j : ιIneq // P.ineqCon j y = 0} → ιEq ⊕ A :=
    Sum.map id fun j ↦ ⟨j.val, hsub j.property⟩
  have hcomp : Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y)
      (fun j : {j : ιIneq // P.ineqCon j y = 0} ↦ fderiv ℝ (P.ineqCon j.val) y) = Φ y ∘ e := by
    funext k; cases k <;> rfl
  rw [hasLICQ_iff, hcomp]
  exact hindep.comp e (Function.injective_id.sumMap fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))

/-- **Openness of LICQ for $C^1$ constraints**: if `ιEq` and `ιIneq` are finite, every constraint
is $C^1$ at `x`, and LICQ holds at `x`, then LICQ holds on a neighborhood of `x`. -/
theorem HasLICQ.eventually_of_contDiffAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hlicq : P.HasLICQ x) (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) : ∀ᶠ y in 𝓝 x, P.HasLICQ y :=
  hlicq.eventually_of_continuousAt_fderiv (fun j ↦ (hIneq j).continuousAt)
    (fun i ↦ (hEq i).continuousAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).continuousAt_fderiv one_ne_zero)
end LICQNormedAndGradient

/-! ### 4. KKT Points and Multiplier Uniqueness -/

section KKT
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Primal-dual Karush–Kuhn–Tucker conditions at `(x, μ, lam)`: primal feasibility, dual
feasibility `0 ≤ lam`, complementary slackness `lam j * ineqCon j x = 0`, and stationarity. -/
def IsKKTPoint (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Prop :=
  P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
  fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
    (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0

/-- Definitional unfolding of `NonlinearProgram.IsKKTPoint`. -/
theorem isKKTPoint_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) : P.IsKKTPoint x μ lam = (P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧ fderiv ℝ P.obj x -
        (∑ i, μ i • fderiv ℝ (P.eqCon i) x) - (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0) := rfl

@[simp, grind =] theorem isKKTPoint_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) : P.IsKKTPoint x μ lam ↔ P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧ fderiv ℝ P.obj x -
        (∑ i, μ i • fderiv ℝ (P.eqCon i) x) - (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0 :=
  Iff.rfl

theorem IsKKTPoint.compl_slackness {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (h : P.IsKKTPoint x μ lam) (j : ιIneq) : lam j * P.ineqCon j x = 0 :=
  h.2.2.1 j

theorem IsKKTPoint.stationarity {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (h : P.IsKKTPoint x μ lam) :
    fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0 := h.2.2.2

theorem IsKKTPoint.lam_eq_zero_of_not_mem_activeSet {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : P.IsKKTPoint x μ lam) {j : ιIneq}
    (hj : j ∉ P.activeSet x) : lam j = 0 := (mul_eq_zero.1 (h.compl_slackness j)).resolve_right hj

/-- Under LICQ, the KKT multipliers `(μ, lam)` at a point `x` are uniquely determined. -/
theorem IsKKTPoint.unique_multipliers_of_hasLICQ {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ₁ μ₂ : ιEq → ℝ} {lam₁ lam₂ : ιIneq → ℝ} (hlicq : P.HasLICQ x)
    (h₁ : P.IsKKTPoint x μ₁ lam₁) (h₂ : P.IsKKTPoint x μ₂ lam₂) : μ₁ = μ₂ ∧ lam₁ = lam₂ := by
  have hzero : ∀ j, j ∉ P.activeSet x → (lam₁ - lam₂) j = 0 := fun j hj ↦ by
    simp [h₁.lam_eq_zero_of_not_mem_activeSet hj, h₂.lam_eq_zero_of_not_mem_activeSet hj]
  have hsum : (∑ i, (μ₁ - μ₂) i • fderiv ℝ (P.eqCon i) x) +
      (∑ j, (lam₁ - lam₂) j • fderiv ℝ (P.ineqCon j) x) = 0 := by
    have hdiff := congr_arg₂ (· - ·) h₂.stationarity h₁.stationarity
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_self] at hdiff ⊢
    abel_nf at hdiff ⊢; exact hdiff
  obtain ⟨hμ, hlam⟩ :=
    (P.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq (μ₁ - μ₂) (lam₁ - lam₂) hzero hsum
  exact ⟨sub_eq_zero.1 hμ, sub_eq_zero.1 hlam⟩
end KKT

section KKTNormed
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Equivalent formulation of `IsKKTPoint` using `fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x = 0`
when the objective and constraints are differentiable at `x`. -/
theorem isKKTPoint_iff_fderiv_lagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.IsKKTPoint x μ lam ↔ P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧ fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x = 0 := by
  rw [isKKTPoint_iff, P.fderiv_lagrangian μ lam hf hEq hIneq]
end KKTNormed

section KKTGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Equivalent gradient formulation of `IsKKTPoint` on a complete real inner product space. -/
theorem isKKTPoint_iff_gradient (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) :
    P.IsKKTPoint x μ lam ↔ P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧
      ∇ P.obj x - (∑ i, μ i • ∇ (P.eqCon i) x) - (∑ j, lam j • ∇ (P.ineqCon j) x) = 0 := by
  rw [isKKTPoint_iff]
  have hmap : InnerProductSpace.toDual ℝ E
      (∇ P.obj x - (∑ i, μ i • ∇ (P.eqCon i) x) - (∑ j, lam j • ∇ (P.ineqCon j) x)) =
      fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) := by simp [map_sub, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

/-- Equivalent Lagrangian-gradient formulation of `IsKKTPoint` when differentiable at `x`. -/
theorem isKKTPoint_iff_gradient_lagrangian (P : NonlinearProgram E ιEq ιIneq) {x : E} (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.IsKKTPoint x μ lam ↔ P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧ ∇ (fun y ↦ P.lagrangian y μ lam) x = 0 := by
  rw [isKKTPoint_iff_gradient, P.gradient_lagrangian μ lam hf hEq hIneq]
end KKTGradient

/-! ### 5. Linearized Feasible Cone, Farkas Lemma, and KKT Necessity under LICQ -/

section LinearizedCone
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linearized feasible direction cone of `P` at `x`: directions `d` satisfying
`fderiv (eqCon i) x d = 0` and `0 ≤ fderiv (ineqCon j) x d` for all active `j`. -/
def linearizedFeasibleCone (P : NonlinearProgram E ιEq ιIneq) (x : E) : Set E :=
  {d | (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
    (∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x d)}

/-- Definitional unfolding of `NonlinearProgram.linearizedFeasibleCone`. -/
theorem linearizedFeasibleCone_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.linearizedFeasibleCone x = {d | (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
      (∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x d)} := rfl

@[simp, grind =] theorem mem_linearizedFeasibleCone_iff (P : NonlinearProgram E ιEq ιIneq)
    {x d : E} : d ∈ P.linearizedFeasibleCone x ↔ (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
      (∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x d) := Iff.rfl

theorem zero_mem_linearizedFeasibleCone (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    (0 : E) ∈ P.linearizedFeasibleCone x := by simp [mem_linearizedFeasibleCone_iff]

theorem smul_mem_linearizedFeasibleCone (P : NonlinearProgram E ιEq ιIneq) {x d : E} {t : ℝ}
    (ht : 0 ≤ t) (hd : d ∈ P.linearizedFeasibleCone x) : t • d ∈ P.linearizedFeasibleCone x :=
  ⟨fun i ↦ by rw [map_smul, hd.1 i, smul_zero],
   fun j hj ↦ by rw [map_smul, smul_eq_mul]; exact mul_nonneg ht (hd.2 j hj)⟩
end LinearizedCone

section TangentCurve
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Finite ιEq] [Finite ιIneq]

/-- Under LICQ and strict differentiability of the constraints at a feasible point `x`, every
direction `d ∈ P.linearizedFeasibleCone x` is tangent at `0` to a curve `γ : ℝ → E` remaining in
`P.feasibleSet` for all sufficiently small `t ≥ 0`. -/
theorem exists_feasible_curve_of_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x d : E}
    (hx : P.IsFeasible x) (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) (hd : d ∈ P.linearizedFeasibleCone x) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ P.feasibleSet := by
  classical
  cases nonempty_fintype ιEq; cases nonempty_fintype ιIneq
  let A := {j : ιIneq // P.ineqCon j x = 0}
  let F : E → (ιEq ⊕ A → ℝ) := fun y k ↦
    match k with | Sum.inl i => P.eqCon i y | Sum.inr j => P.ineqCon j.val y
  let DF : E →L[ℝ] (ιEq ⊕ A → ℝ) := ContinuousLinearMap.pi
    (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) (fun j : A ↦ fderiv ℝ (P.ineqCon j.val) x))
  have hF : HasStrictFDerivAt F DF x :=
    hasStrictFDerivAt_pi.2 fun k ↦ match k with | Sum.inl i => hEq i | Sum.inr j => hIneq j.val
  have hFx : F x = 0 := by
    funext k; cases k with | inl i => exact hx.1 i | inr j => exact j.property
  obtain ⟨Pker, hPker⟩ := DF.ker_closedComplemented_of_finiteDimensional_range
  let L : E ≃L[ℝ] (ιEq ⊕ A → ℝ) × DF.ker := DF.equivProdOfSurjectiveOfIsCompl Pker
    ((P.hasLICQ_iff_range_eq_top x).1 hlicq) (LinearMap.range_eq_of_proj hPker)
    (LinearMap.isCompl_of_proj hPker)
  let prodFun : E → (ιEq ⊕ A → ℝ) × DF.ker := fun u ↦ (F u, Pker (u - x))
  have hProd : HasStrictFDerivAt prodFun (L : E →L[ℝ] (ιEq ⊕ A → ℝ) × DF.ker) x :=
    hF.prodMk (Pker.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x))
  let inv := hProd.localInverse prodFun L x
  let line : ℝ → (ιEq ⊕ A → ℝ) × DF.ker := fun t ↦ prodFun x + t • L d
  let γ : ℝ → E := fun t ↦ inv (line t)
  have hline0 : line 0 = prodFun x := by simp [line]
  have hγ0 : γ 0 = x := by
    change inv (line 0) = x; rw [hline0]; exact hProd.localInverse_apply_image
  have hline_deriv : HasDerivAt line (L d) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (L d)
    rw [one_smul] at h1; exact h1.const_add (prodFun x)
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hinv : HasFDerivAt inv (L.symm : (ιEq ⊕ A → ℝ) × DF.ker →L[ℝ] E) (line 0) := by
      rw [hline0]; exact hProd.to_localInverse.hasFDerivAt
    simpa [γ, Function.comp_def, L.symm_apply_apply d] using hinv.comp_hasDerivAt 0 hline_deriv
  have hFγ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), F (γ t) = t • DF d := by
    have htend : Tendsto line (𝓝 (0 : ℝ)) (𝓝 (prodFun x)) := by
      simpa [hline0] using hline_deriv.continuousAt.tendsto
    filter_upwards [htend.eventually hProd.eventually_right_inverse] with t ht
    have hfst : F (γ t) = F x + t • (L d).1 := congr_arg Prod.fst ht
    rw [hFx, zero_add, show (L d).1 = DF d from rfl] at hfst; exact hfst
  have hinact : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : ιIneq, j ∉ P.activeSet x → 0 ≤ P.ineqCon j (γ t) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet x
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hc : Tendsto (fun t ↦ P.ineqCon j (γ t)) (𝓝 (0 : ℝ)) (𝓝 (P.ineqCon j x)) :=
          (hIneq j).continuousAt.tendsto.comp (by simpa [hγ0] using hγ_deriv.continuousAt.tendsto)
        filter_upwards [hc.eventually (Ioi_mem_nhds (hx.ineqCon_pos_of_not_mem_activeSet hj))]
          with t ht _ using ht.le
  refine ⟨γ, hγ0, hγ_deriv, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hFγ, nhdsWithin_le_nhds hinact,
    self_mem_nhdsWithin (s := Ici (0 : ℝ))] with t htF htin ht0
  refine ⟨fun i ↦ by rw [show P.eqCon i (γ t) = t * fderiv ℝ (P.eqCon i) x d from
      congr_fun htF (Sum.inl i), hd.1 i, mul_zero], fun j ↦ ?_⟩
  by_cases hj : j ∈ P.activeSet x
  · rw [show P.ineqCon j (γ t) = t * fderiv ℝ (P.ineqCon j) x d from
      congr_fun htF (Sum.inr ⟨j, hj⟩)]
    exact mul_nonneg ht0 (hd.2 j hj)
  · exact htin j hj

/-- First-order necessary optimality condition on `linearizedFeasibleCone` under LICQ:
`0 ≤ fderiv ℝ P.obj x d` for every `d ∈ P.linearizedFeasibleCone x`. -/
theorem fderiv_obj_nonneg_of_isLocalMinOn_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) {d : E} (hd : d ∈ P.linearizedFeasibleCone x) :
    0 ≤ fderiv ℝ P.obj x d := by
  obtain ⟨γ, hγ0, hγ_deriv, hfeas⟩ := P.exists_feasible_curve_of_hasLICQ hx hEq hIneq hlicq hd
  have hcomp_deriv : HasDerivAt (P.obj ∘ γ) (fderiv ℝ P.obj x d) 0 :=
    (by rw [hγ0]; exact hObj.hasFDerivAt : HasFDerivAt P.obj _ (γ 0)).comp_hasDerivAt 0 hγ_deriv
  have hslope : Tendsto (fun t : ℝ ↦ (P.obj (γ t) - P.obj x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ P.obj x d)) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hcomp_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field, hγ0]
  have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by simpa [hγ0] using hγ_deriv.continuousAt.tendsto
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[P.feasibleSet] x) := tendsto_nhdsWithin_iff.2
    ⟨hcont.mono_left nhdsWithin_le_nhds, hfeas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)⟩
  refine ge_of_tendsto hslope ?_
  filter_upwards [htend.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
  exact div_nonneg (sub_nonneg.2 ht) ht0.le
end TangentCurve

section Necessity
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Karush–Kuhn–Tucker first-order necessity theorem under LICQ (Banach spaces)**:
a local minimizer `x` on `P.feasibleSet` with differentiable objective, strictly differentiable
constraints, and `P.HasLICQ x` admits KKT multipliers `(μ, lam)`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) : ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  obtain ⟨lamA, hlamA_nonneg, μ, hlin⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun j : A ↦ -(fderiv ℝ (P.ineqCon j.val) x).toLinearMap)
      (fun i : ιEq ↦ -(fderiv ℝ (P.eqCon i) x).toLinearMap)
      (-(fderiv ℝ P.obj x).toLinearMap)).1 fun d hineq heq ↦
    neg_nonpos.2 <| P.fderiv_obj_nonneg_of_isLocalMinOn_hasLICQ hx hmin hObj hEq hIneq hlicq
      ⟨fun i ↦ neg_eq_zero.1 (heq i), fun j hj ↦ neg_nonpos.1 (hineq ⟨j, hj⟩)⟩
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then lamA ⟨j, h⟩ else 0
  have hsum_lam : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : A, lamA j • fderiv ℝ (P.ineqCon j.val) x := by
    rw [← P.sum_active_eq_sum x lam (fun j ↦ fderiv ℝ (P.ineqCon j) x)
      fun j hj ↦ by simp [lam, show ¬ P.ineqCon j x = 0 from hj]]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [lam, j.property]
  refine ⟨μ, lam, hx, fun j ↦ ?_, fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h], ?_⟩
  · dsimp only [lam]
    split_ifs with h
    · exact hlamA_nonneg ⟨j, h⟩
    · exact le_rfl
  · ext d
    have hd := congr_arg (fun L : Module.Dual ℝ E ↦ L d) hlin
    have hlamd := congr_arg (fun L : StrongDual ℝ E ↦ L d) hsum_lam
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, zero_apply,
      smul_eq_mul] at hlamd ⊢
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib] at hd
    linarith

/-- **Unique KKT multipliers under LICQ**: combines existence and uniqueness into `∃!` on
`(μ, lam)`. -/
theorem existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) : ∃! p : (ιEq → ℝ) × (ιIneq → ℝ), P.IsKKTPoint x p.1 p.2 := by
  obtain ⟨μ, lam, hkkt⟩ :=
    P.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hx hmin hObj hEq hIneq hlicq
  exact ⟨(μ, lam), hkkt, fun q hq ↦
    let hu := hq.unique_multipliers_of_hasLICQ hlicq hkkt; Prod.ext hu.1 hu.2⟩

/-- $C^1$ specialization of `exists_isKKTPoint_of_isLocalMinOn_hasLICQ`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x) (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) (hlicq : P.HasLICQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam :=
  P.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hx hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).hasStrictFDerivAt_fderiv one_ne_zero) hlicq

/-- $C^1$ specialization of `existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ`. -/
theorem existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) : ∃! p : (ιEq → ℝ) × (ιIneq → ℝ), P.IsKKTPoint x p.1 p.2 :=
  P.existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ hx hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).hasStrictFDerivAt_fderiv one_ne_zero) hlicq
end Necessity

end NonlinearProgram

/-! ### 6. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_coord (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

private lemma fderiv_affine_obj (x : R2) :
    fderiv ℝ (fun y : R2 ↦ 2 * y 0 + y 1) x = (2 : ℝ) • proj2 0 + proj2 1 :=
  (((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).add (proj2 1).hasFDerivAt).fderiv

private lemma fderiv_affine_eq (x : R2) :
    fderiv ℝ (fun y : R2 ↦ y 0 + y 1 - 1) x = proj2 0 + proj2 1 :=
  (((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).sub_const (1 : ℝ)).fderiv

private def affineNLP : NonlinearProgram R2 (Fin 1) (Fin 1) :=
  ⟨fun y ↦ 2 * y 0 + y 1, fun _ y ↦ y 0 + y 1 - 1, fun _ y ↦ y 0⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: $\min \{2 x_0 + x_1 \mid x_0 + x_1 = 1,\
x_0 \ge 0\}$ at $x^* = (0, 1)$ has an active inequality, satisfies LICQ, is a KKT point with
$\mu_0 = 1$, $\lambda_0 = 1 > 0$, and attains the global minimum. -/
theorem exists_hasLICQ_isKKTPoint_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (μ lam : Fin 1 → ℝ),
      P.IsFeasible x ∧ (0 : Fin 1) ∈ P.activeSet x ∧ P.HasLICQ x ∧
        P.IsKKTPoint x μ lam ∧ 0 < lam 0 ∧ IsMinOn P.obj P.feasibleSet x := by
  have hfeas : affineNLP.IsFeasible e1 := ⟨fun _ ↦ by simp [affineNLP], fun _ ↦ by simp [affineNLP]⟩
  have hlicq : affineNLP.HasLICQ e1 := by
    rw [affineNLP.hasLICQ_iff_forall_sum_eq_zero e1]; intro μ lam _ hsum
    have hsum' : μ 0 • (proj2 0 + proj2 1) + lam 0 • proj2 0 = 0 := by
      simpa [affineNLP, fderiv_affine_eq, fderiv_coord] using hsum
    have hμ0 : μ 0 = 0 := by simpa [proj2_apply, e1] using congr_arg (fun L ↦ L e1) hsum'
    have hlam0 : lam 0 = 0 := by
      have he0 : μ 0 + lam 0 = 0 := by simpa [proj2_apply, e0] using congr_arg (fun L ↦ L e0) hsum'
      linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hkkt : affineNLP.IsKKTPoint e1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    ⟨hfeas, fun _ ↦ zero_le_one, fun _ ↦ by simp [affineNLP],
      by ext v; simp [affineNLP, fderiv_affine_obj, fderiv_affine_eq, fderiv_coord]; ring⟩
  exact ⟨affineNLP, e1, fun _ ↦ 1, fun _ ↦ 1, hfeas, by simp [affineNLP], hlicq, hkkt,
    zero_lt_one, fun y hy ↦ by
      have heq : y 0 + y 1 - 1 = 0 := hy.1 0; have hineq : 0 ≤ y 0 := hy.2 0
      change 2 * e1 0 + e1 1 ≤ 2 * y 0 + y 1; norm_num [e1]; linarith⟩

/-- Negative KKT witness on `EuclideanSpace ℝ (Fin 2)`: a feasible point of the affine program
where the inequality constraint is inactive and no multipliers satisfy the KKT conditions. -/
theorem exists_feasible_not_isKKTPoint_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)), P.IsFeasible x ∧ ¬ ∃ μ lam, P.IsKKTPoint x μ lam := by
  refine ⟨affineNLP, e0, ⟨fun _ ↦ by simp [affineNLP], fun _ ↦ by simp [affineNLP]⟩, ?_⟩
  rintro ⟨μ, lam, hkkt⟩
  have hlam0 : lam 0 = 0 := by
    linarith [show lam 0 * 1 = 0 by simpa [affineNLP] using hkkt.compl_slackness 0]
  have he0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hkkt.stationarity
  have he1 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hkkt.stationarity
  simp only [affineNLP, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    fderiv_affine_obj, fderiv_affine_eq, fderiv_coord, hlam0, zero_smul, sub_zero, sub_apply,
    add_apply, smul_apply, proj2_apply, zero_apply, smul_eq_mul] at he0 he1
  change 2 * 1 + 0 - μ 0 * (1 + 0) = 0 at he0; change 2 * 0 + 1 - μ 0 * (0 + 1) = 0 at he1
  linarith

/-- Negative LICQ witness on `EuclideanSpace ℝ (Fin 2)`: dependent active constraint derivatives
at $x = (1, -1)$ for $h_0(y) = y_0 + y_1$ and $g_0(y) = 2(y_0 + y_1)$. -/
theorem exists_not_hasLICQ_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ (0 : Fin 1) ∈ P.activeSet x ∧ ¬ P.HasLICQ x := by
  let P : NonlinearProgram R2 (Fin 1) (Fin 1) :=
    ⟨fun y ↦ y 0, fun _ y ↦ y 0 + y 1, fun _ y ↦ 2 * (y 0 + y 1)⟩
  let x : R2 := WithLp.toLp 2 ![1, -1]
  have hx0 : x 0 = 1 := rfl; have hx1 : x 1 = -1 := rfl
  have hact : (0 : Fin 1) ∈ P.activeSet x := by
    change 2 * (x 0 + x 1) = 0; rw [hx0, hx1]; norm_num
  refine ⟨P, x, ⟨fun _ ↦ by change x 0 + x 1 = 0; rw [hx0, hx1]; norm_num,
    fun _ ↦ by change 0 ≤ 2 * (x 0 + x 1); rw [hx0, hx1]; norm_num⟩, hact, fun hlicq ↦ ?_⟩
  have hdeq : fderiv ℝ (fun y : R2 ↦ y 0 + y 1) x = proj2 0 + proj2 1 :=
    ((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).fderiv
  have hdineq : fderiv ℝ (fun y : R2 ↦ 2 * (y 0 + y 1)) x = (2 : ℝ) • (proj2 0 + proj2 1) :=
    (((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).const_mul (2 : ℝ)).fderiv
  have hres := (P.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq (fun _ ↦ 2) (fun _ ↦ -1)
    (fun j hj ↦ by fin_cases j; exact absurd hact hj) (by ext v; simp [P, hdeq, hdineq]; ring)
  have h20 : (2 : ℝ) = 0 := congr_fun hres.1 0; norm_num at h20

/-- Non-sufficiency of first-order KKT conditions: the $C^2$ program
$\min \{ -x_0^2 + x_1 \mid x_1 \ge 0 \}$ on `EuclideanSpace ℝ (Fin 2)` at $x = (0, 0)$ satisfies
LICQ and KKT with $\lambda_0 = 1 > 0$, yet is not a local minimizer because $-t^2 < 0$ along
$(t, 0)$. -/
theorem exists_contDiff_kkt_not_isLocalMinOn_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      ContDiff ℝ 2 P.obj ∧ (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧
      P.IsFeasible x ∧ P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧
      0 < lam 0 ∧ ¬ IsLocalMinOn P.obj P.feasibleSet x := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ -(y 0) ^ 2 + y 1, isEmptyElim, fun _ y ↦ y 1⟩
  let x : R2 := 0
  have hobj_deriv : fderiv ℝ P.obj x = proj2 1 := by
    have hsq : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) ((2 * x 0) • proj2 0) x := by
      simpa [pow_one, mul_comm] using (proj2 0).hasFDerivAt.pow 2
    have hsq0 : HasFDerivAt (fun y : R2 ↦ -(y 0) ^ 2) (0 : StrongDual ℝ R2) x := by
      have hx0 : x 0 = 0 := rfl; simpa [hx0] using hsq.fun_neg
    simpa [P] using (hsq0.fun_add (proj2 1).hasFDerivAt).fderiv
  have hfeas : P.IsFeasible x := ⟨isEmptyElim, fun _ ↦ by simp [P, x]⟩
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]; intro _ lam _ hsum
    have hlam' : lam 0 • proj2 1 = 0 := by simpa [P, fderiv_coord] using hsum
    have hlam0 : lam 0 = 0 := by simpa [proj2_apply, e1] using congr_arg (fun L ↦ L e1) hlam'
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hkkt : P.IsKKTPoint x isEmptyElim (fun _ ↦ 1) :=
    ⟨hfeas, fun _ ↦ zero_le_one, fun _ ↦ by simp [P, x], by simp [P, hobj_deriv, fderiv_coord]⟩
  refine ⟨P, x, fun _ ↦ 1, ((proj2 0).contDiff.pow 2).neg.add (proj2 1).contDiff,
    fun _ ↦ (proj2 1).contDiff, hfeas, hlicq, hkkt, zero_lt_one, fun hmin ↦ ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨r, hr, hball⟩ := hmin
  let y : R2 := WithLp.toLp 2 ![r / 2, 0]
  have hnorm : ‖y‖ = r / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_two, Real.sqrt_sq (half_pos hr).le]
  have hle := hball (by rw [dist_zero_right, hnorm]; exact half_lt_self hr)
    ⟨isEmptyElim, fun _ ↦ by simp [P, y]⟩
  have hobjx : P.obj x = 0 := by simp [P, x]
  have hobjy : P.obj y = -((r / 2) ^ 2) := by change -(y 0) ^ 2 + y 1 = -((r / 2) ^ 2); simp [y]
  rw [hobjx, hobjy] at hle; linarith [sq_pos_of_pos (half_pos hr)]

end Witnesses

end Optimization
