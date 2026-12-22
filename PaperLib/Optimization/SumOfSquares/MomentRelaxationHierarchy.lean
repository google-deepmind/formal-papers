module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Optimization.SumOfSquares.LasserreHierarchy
public import PaperLib.Optimization.SumOfSquares.MomentCone

import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Lasserre's Dense Moment Relaxation Hierarchy for Polynomial Optimization

This module develops Lasserre's dense truncated moment hierarchy for constrained multivariate
polynomial optimization problems `SemialgebraicPOP σ ιEq ιIneq` over `MvPolynomial σ ℝ` under
standard Lean axioms:

1. **Global minimizers and Archimedean compactness**: `SemialgebraicPOP.IsGlobalMinimizer`,
   empty-feasible infimum `popInf_eq_top_of_popFeasibleSet_eq_empty`, and Putinar's Archimedean
   condition `SemialgebraicPOP.IsArchimedean` implying compactness of `popFeasibleSet` and
   attainment of global minimizers.
2. **Order-`κ` Lasserre moment relaxation**: minimum relaxation order `minOrder`, moment
   feasibility `IsLasserreMomentFeasible`, objective functional `lasserreObjective`, optimal
   relaxation value `lasserreOptVal`, optimal moment vectors `IsLasserreOptimal`, point-evaluation
   moments `pointEvalMoments`, lower-bound validity `lasserreOptVal_le_popInf`, and order
   monotonicity `lasserreOptVal_mono`.
3. **Asymptotic convergence**: under `P.IsArchimedean`, `P.lasserreOptVal` converges to `P.popInf`
   along `Filter.atTop` (`tendsto_lasserreOptVal_atTop`), with eventual real finiteness and
   real-valued convergence when `P.popFeasibleSet.Nonempty`.
4. **Finite-order exactness and rank-one optimality**: lifting global minimizers to rank-one
   optimal moment solutions when `P.lasserreOptVal κ = P.popInf`, rank-one optimality certification
   (`lasserreOptVal_eq_of_rank_eq_one`), and unique global-minimizer correspondence
   (`existsUnique_minimizer_of_rank_eq_one`).
5. **Concrete `Fin 2` benchmarks**: order-`1` exactness on the closed unit disk
   (`unitDiskProblem`) and failure of asymptotic convergence without `IsArchimedean` for
   unconstrained minimization of Motzkin's sextic (`motzkinProblem`).

## Main declarations

- `Optimization.SumOfSquares.SemialgebraicPOP.popInf_eq_top_of_popFeasibleSet_eq_empty`,
  `SemialgebraicPOP.IsGlobalMinimizer`, `SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq`,
  `SemialgebraicPOP.IsArchimedean`, `SemialgebraicPOP.IsArchimedean.isCompact_popFeasibleSet`,
  `SemialgebraicPOP.IsArchimedean.exists_isGlobalMinimizer`.
- `SemialgebraicPOP.minOrder`, `SemialgebraicPOP.IsLasserreMomentFeasible`,
  `SemialgebraicPOP.IsLasserreMomentFeasible.isMomentSDPRelaxFeasible`,
  `SemialgebraicPOP.lasserreObjective`, `SemialgebraicPOP.lasserreOptVal`,
  `SemialgebraicPOP.lasserreInf_le_lasserreOptVal`,
  `SemialgebraicPOP.IsLasserreOptimal`, `Optimization.SumOfSquares.pointEvalMoments`,
  `SemialgebraicPOP.lasserreOptVal_le_popInf`, `SemialgebraicPOP.lasserreOptVal_mono`.
- `SemialgebraicPOP.eventually_nonneg_of_mem_popQuadraticModule`,
  `SemialgebraicPOP.tendsto_lasserreOptVal_atTop`,
  `SemialgebraicPOP.eventually_lasserreOptVal_ne_bot_ne_top`,
  `SemialgebraicPOP.tendsto_toReal_lasserreOptVal_atTop`.
- `Optimization.SumOfSquares.eq_pointEvalMoments_of_rank_le_one`,
  `SemialgebraicPOP.isLasserreOptimal_pointEvalMoments`,
  `SemialgebraicPOP.lasserreOptVal_eq_of_rank_eq_one`,
  `SemialgebraicPOP.existsUnique_minimizer_of_rank_eq_one`.
- `Optimization.SumOfSquares.unitDiskProblem`, `isArchimedean_unitDiskProblem`,
  `lasserreOptVal_unitDiskProblem_one`, `Optimization.SumOfSquares.motzkinSextic`,
  `Optimization.SumOfSquares.motzkinProblem`, `not_isArchimedean_motzkinProblem`,
  `lasserreOptVal_motzkinProblem_not_tendsto`.

## References

* Heng Yang, Luca Carlone, *Certifiably Optimal Outlier-Robust Geometric Perception:
  Semidefinite Relaxations and Scalable Global Optimization*, arXiv:2109.03349 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MvPolynomial
open scoped Matrix Topology

namespace Optimization.SumOfSquares

/-! ### Global minimizers and Archimedean compactness -/

section Problem

variable {σ ιEq ιIneq : Type*}

namespace SemialgebraicPOP

/-- When the feasible set is empty, the extended-real infimum equals `⊤`. -/
@[simp]
theorem popInf_eq_top_of_popFeasibleSet_eq_empty {P : SemialgebraicPOP σ ιEq ιIneq}
    (h : P.popFeasibleSet = ∅) : P.popInf = ⊤ := by
  rw [P.popInf_def, h, Set.image_empty, sInf_empty]

/-- A point `x : σ → ℝ` is a global minimizer of `P` if it is feasible and minimizes `P.obj` over
`P.popFeasibleSet`. -/
def IsGlobalMinimizer (P : SemialgebraicPOP σ ιEq ιIneq) (x : σ → ℝ) : Prop :=
  x ∈ P.popFeasibleSet ∧ ∀ x' ∈ P.popFeasibleSet, eval x P.obj ≤ eval x' P.obj

theorem isGlobalMinimizer_def (P : SemialgebraicPOP σ ιEq ιIneq) (x : σ → ℝ) :
    P.IsGlobalMinimizer x =
      (x ∈ P.popFeasibleSet ∧ ∀ x' ∈ P.popFeasibleSet, eval x P.obj ≤ eval x' P.obj) := by rfl

@[simp, grind =]
theorem isGlobalMinimizer_iff {P : SemialgebraicPOP σ ιEq ιIneq} {x : σ → ℝ} :
    P.IsGlobalMinimizer x ↔
      x ∈ P.popFeasibleSet ∧ ∀ x' ∈ P.popFeasibleSet, eval x P.obj ≤ eval x' P.obj := by rfl

/-- Characterization of global minimizers via equality with `P.popInf`. -/
theorem isGlobalMinimizer_iff_popInf_eq {P : SemialgebraicPOP σ ιEq ιIneq} {x : σ → ℝ} :
    P.IsGlobalMinimizer x ↔
      x ∈ P.popFeasibleSet ∧ P.popInf = ((eval x P.obj : ℝ) : EReal) := by
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (P.popInf_le_of_mem hx) ?_⟩, fun ⟨hx, heq⟩ ↦ ⟨hx, ?_⟩⟩
  · exact P.le_popInf_iff.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx')
  · intro x' hx'
    exact EReal.coe_le_coe_iff.mp (heq ▸ P.popInf_le_of_mem hx')

/-- Putinar's Archimedean condition on the quadratic module of `P`. -/
def IsArchimedean (P : SemialgebraicPOP σ ιEq ιIneq) : Prop :=
  P.popQuadraticModule.IsArchimedeanQuadraticModule

theorem isArchimedean_def (P : SemialgebraicPOP σ ιEq ιIneq) :
    P.IsArchimedean = P.popQuadraticModule.IsArchimedeanQuadraticModule := by rfl

@[simp, grind =]
theorem isArchimedean_iff {P : SemialgebraicPOP σ ιEq ιIneq} :
    P.IsArchimedean ↔ P.popQuadraticModule.IsArchimedeanQuadraticModule := by rfl

/-- Under Putinar's Archimedean condition, `P.popFeasibleSet` is compact. -/
theorem IsArchimedean.isCompact_popFeasibleSet {P : SemialgebraicPOP σ ιEq ιIneq}
    (hA : P.IsArchimedean) : IsCompact P.popFeasibleSet := by
  rw [← P.basicClosedSet_popQuadraticModule]
  exact hA.isCompact_basicClosedSet

/-- Under Putinar's Archimedean condition, every nonempty feasible polynomial optimization problem
attains a global minimizer. -/
theorem IsArchimedean.exists_isGlobalMinimizer {P : SemialgebraicPOP σ ιEq ιIneq}
    (hA : P.IsArchimedean) (hne : P.popFeasibleSet.Nonempty) :
    ∃ xStar : σ → ℝ, P.IsGlobalMinimizer xStar := by
  have hcont : Continuous (fun x : σ → ℝ ↦ eval x P.obj) :=
    MvPolynomial.continuous_eval (p := P.obj)
  obtain ⟨xStar, hxStar, hmin⟩ := hA.isCompact_popFeasibleSet.exists_isMinOn hne hcont.continuousOn
  exact ⟨xStar, hxStar, fun x' hx' ↦ hmin hx'⟩

end SemialgebraicPOP

end Problem

/-! ### Minimum relaxation order and Lasserre's truncated moment hierarchy -/

section Relaxation

variable {σ ιEq ιIneq : Type*}

namespace SemialgebraicPOP

/-- Minimum Lasserre relaxation order `κ_min ≥ 1` bounding `polyHalfDegree` of `obj`,
`eqCon`, and `ineqCon`. -/
def minOrder [Fintype ιEq] [Fintype ιIneq] (P : SemialgebraicPOP σ ιEq ιIneq) : ℕ :=
  max (max 1 (polyHalfDegree P.obj))
    (max (Finset.univ.sup fun i ↦ polyHalfDegree (P.eqCon i))
      (Finset.univ.sup fun j ↦ polyHalfDegree (P.ineqCon j)))

theorem minOrder_def [Fintype ιEq] [Fintype ιIneq] (P : SemialgebraicPOP σ ιEq ιIneq) :
    P.minOrder =
      max (max 1 (polyHalfDegree P.obj))
        (max (Finset.univ.sup fun i ↦ polyHalfDegree (P.eqCon i))
          (Finset.univ.sup fun j ↦ polyHalfDegree (P.ineqCon j))) := by rfl

/-- The minimum relaxation order is at least `1`. -/
theorem one_le_minOrder [Fintype ιEq] [Fintype ιIneq] (P : SemialgebraicPOP σ ιEq ιIneq) :
    1 ≤ P.minOrder := by
  rw [P.minOrder_def]
  exact (le_max_left 1 _).trans (le_max_left _ _)

/-- For `P.minOrder ≤ κ`, `polyHalfDegree P.obj ≤ κ`. -/
theorem polyHalfDegree_obj_le [Fintype ιEq] [Fintype ιIneq] {P : SemialgebraicPOP σ ιEq ιIneq}
    {κ : ℕ} (hκ : P.minOrder ≤ κ) : polyHalfDegree P.obj ≤ κ := by
  rw [P.minOrder_def] at hκ
  exact ((le_max_right 1 _).trans (le_max_left _ _)).trans hκ

/-- For `P.minOrder ≤ κ`, `P.obj.totalDegree ≤ 2 * κ`. -/
theorem obj_totalDegree_le_two_mul [Fintype ιEq] [Fintype ιIneq] {P : SemialgebraicPOP σ ιEq ιIneq}
    {κ : ℕ} (hκ : P.minOrder ≤ κ) : P.obj.totalDegree ≤ 2 * κ :=
  polyHalfDegree_le_iff.mp (P.polyHalfDegree_obj_le hκ)

/-- For `P.minOrder ≤ κ`, each equality constraint has `polyHalfDegree ≤ κ`. -/
theorem polyHalfDegree_eqCon_le [Fintype ιEq] [Fintype ιIneq] {P : SemialgebraicPOP σ ιEq ιIneq}
    {κ : ℕ} (hκ : P.minOrder ≤ κ) (i : ιEq) : polyHalfDegree (P.eqCon i) ≤ κ := by
  rw [P.minOrder_def] at hκ
  exact ((Finset.le_sup (f := fun i ↦ polyHalfDegree (P.eqCon i)) (Finset.mem_univ i)).trans
    ((le_max_left _ _).trans (le_max_right _ _))).trans hκ

/-- For `P.minOrder ≤ κ`, each equality constraint satisfies `totalDegree ≤ 2 * κ`. -/
theorem eqCon_totalDegree_le_two_mul [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ) (i : ιEq) :
    (P.eqCon i).totalDegree ≤ 2 * κ :=
  polyHalfDegree_le_iff.mp (P.polyHalfDegree_eqCon_le hκ i)

/-- For `P.minOrder ≤ κ`, each inequality constraint has `polyHalfDegree ≤ κ`. -/
theorem polyHalfDegree_ineqCon_le [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ) (j : ιIneq) :
    polyHalfDegree (P.ineqCon j) ≤ κ := by
  rw [P.minOrder_def] at hκ
  exact ((Finset.le_sup (f := fun j ↦ polyHalfDegree (P.ineqCon j))
    (Finset.mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hκ

/-- For `P.minOrder ≤ κ`, each inequality constraint satisfies `totalDegree ≤ 2 * κ`. -/
theorem ineqCon_totalDegree_le_two_mul [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ) (j : ιIneq) :
    (P.ineqCon j).totalDegree ≤ 2 * κ :=
  polyHalfDegree_le_iff.mp (P.polyHalfDegree_ineqCon_le hκ j)

/-- Feasibility of `y : BoundedDegreeIndex σ (2 * κ) → ℝ` in Lasserre's order-`κ` moment
relaxation. -/
def IsLasserreMomentFeasible [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (y : BoundedDegreeIndex σ (2 * κ) → ℝ) : Prop :=
  y ⟨0, by simp⟩ = 1 ∧
    (momentMatrix κ (truncatedRieszMap κ y)).PosSemidef ∧
    (∀ i : ιEq, ∀ α : BoundedDegreeIndex σ (2 * κ - (P.eqCon i).totalDegree),
      truncatedRieszMap κ y (P.eqCon i * monomial α.val 1) = 0) ∧
    (∀ j : ιIneq,
      (localizingMatrix (κ - polyHalfDegree (P.ineqCon j)) (P.ineqCon j)
        (truncatedRieszMap κ y)).PosSemidef)

theorem isLasserreMomentFeasible_def [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (y : BoundedDegreeIndex σ (2 * κ) → ℝ) :
    P.IsLasserreMomentFeasible κ y =
      (y ⟨0, by simp⟩ = 1 ∧
        (momentMatrix κ (truncatedRieszMap κ y)).PosSemidef ∧
        (∀ i : ιEq, ∀ α : BoundedDegreeIndex σ (2 * κ - (P.eqCon i).totalDegree),
          truncatedRieszMap κ y (P.eqCon i * monomial α.val 1) = 0) ∧
        (∀ j : ιIneq,
          (localizingMatrix (κ - polyHalfDegree (P.ineqCon j)) (P.ineqCon j)
            (truncatedRieszMap κ y)).PosSemidef)) := by rfl

@[simp, grind =]
theorem isLasserreMomentFeasible_iff [Fintype σ] {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ}
    {y : BoundedDegreeIndex σ (2 * κ) → ℝ} :
    P.IsLasserreMomentFeasible κ y ↔
      y ⟨0, by simp⟩ = 1 ∧
        (momentMatrix κ (truncatedRieszMap κ y)).PosSemidef ∧
        (∀ i : ιEq, ∀ α : BoundedDegreeIndex σ (2 * κ - (P.eqCon i).totalDegree),
          truncatedRieszMap κ y (P.eqCon i * monomial α.val 1) = 0) ∧
        (∀ j : ιIneq,
          (localizingMatrix (κ - polyHalfDegree (P.ineqCon j)) (P.ineqCon j)
            (truncatedRieszMap κ y)).PosSemidef) := by rfl

/-- Every order-`κ` `IsLasserreMomentFeasible` moment vector induces an order-`κ`
`IsMomentSDPRelaxFeasible` truncated Riesz linear functional. -/
theorem IsLasserreMomentFeasible.isMomentSDPRelaxFeasible [Fintype σ]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} {y : BoundedDegreeIndex σ (2 * κ) → ℝ}
    (hy : P.IsLasserreMomentFeasible κ y) :
    P.IsMomentSDPRelaxFeasible κ (truncatedRieszMap κ y) := by
  rw [isMomentSDPRelaxFeasible_iff]
  refine ⟨(truncatedRieszMap_one κ y).trans hy.1, hy.2.1, hy.2.2.2, fun i q hq ↦ ?_⟩
  refine forall_mul_eq_zero_iff_monomial.mpr (hy.2.2.1 i) q (hq.trans ?_)
  have := totalDegree_le_two_mul_polyHalfDegree (P.eqCon i)
  omega

/-- Linear objective functional `L_y(P.obj)` of Lasserre's order-`κ` moment relaxation. -/
def lasserreObjective [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (y : BoundedDegreeIndex σ (2 * κ) → ℝ) : ℝ :=
  truncatedRieszMap κ y P.obj

theorem lasserreObjective_def [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ) :
    P.lasserreObjective κ = fun y ↦ truncatedRieszMap κ y P.obj := by rfl

@[simp, grind =]
theorem lasserreObjective_apply [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (y : BoundedDegreeIndex σ (2 * κ) → ℝ) :
    P.lasserreObjective κ y = truncatedRieszMap κ y P.obj := by rfl

/-- Optimal value in `EReal` of Lasserre's order-`κ` moment relaxation. -/
def lasserreOptVal [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ) : EReal :=
  sInf ((fun y ↦ (P.lasserreObjective κ y : EReal)) '' {y | P.IsLasserreMomentFeasible κ y})

theorem lasserreOptVal_def [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ) :
    P.lasserreOptVal κ =
      sInf ((fun y ↦ (P.lasserreObjective κ y : EReal)) ''
        {y | P.IsLasserreMomentFeasible κ y}) := by rfl

/-- Every order-`κ` moment relaxation bound `P.lasserreOptVal κ` is at least the canonical
moment-SDP relaxation bound `P.lasserreInf κ`. -/
theorem lasserreInf_le_lasserreOptVal [Fintype σ]
    (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ) :
    P.lasserreInf κ ≤ P.lasserreOptVal κ := by
  rw [P.lasserreOptVal_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact P.lasserreInf_le_of_feasible hy.isMomentSDPRelaxFeasible

/-- Every Lasserre-feasible moment vector yields an upper bound on `P.lasserreOptVal κ`. -/
theorem lasserreOptVal_le_lasserreObjective [Fintype σ] {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ}
    {y : BoundedDegreeIndex σ (2 * κ) → ℝ} (hy : P.IsLasserreMomentFeasible κ y) :
    P.lasserreOptVal κ ≤ (P.lasserreObjective κ y : EReal) := by
  rw [P.lasserreOptVal_def]
  exact sInf_le ⟨y, hy, rfl⟩

/-- Optimality of a truncated moment vector `y` for Lasserre's order-`κ` relaxation. -/
def IsLasserreOptimal [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (y : BoundedDegreeIndex σ (2 * κ) → ℝ) : Prop :=
  P.IsLasserreMomentFeasible κ y ∧
    ∀ y', P.IsLasserreMomentFeasible κ y' → P.lasserreObjective κ y ≤ P.lasserreObjective κ y'

theorem isLasserreOptimal_def [Fintype σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (y : BoundedDegreeIndex σ (2 * κ) → ℝ) :
    P.IsLasserreOptimal κ y =
      (P.IsLasserreMomentFeasible κ y ∧
        ∀ y', P.IsLasserreMomentFeasible κ y' →
          P.lasserreObjective κ y ≤ P.lasserreObjective κ y') := by rfl

@[simp, grind =]
theorem isLasserreOptimal_iff [Fintype σ] {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ}
    {y : BoundedDegreeIndex σ (2 * κ) → ℝ} :
    P.IsLasserreOptimal κ y ↔
      P.IsLasserreMomentFeasible κ y ∧
        ∀ y', P.IsLasserreMomentFeasible κ y' →
          P.lasserreObjective κ y ≤ P.lasserreObjective κ y' := by rfl

/-- Characterization of Lasserre optimality via equality with `P.lasserreOptVal κ`. -/
theorem isLasserreOptimal_iff_lasserreOptVal_eq [Fintype σ] {P : SemialgebraicPOP σ ιEq ιIneq}
    {κ : ℕ} {y : BoundedDegreeIndex σ (2 * κ) → ℝ} :
    P.IsLasserreOptimal κ y ↔
      P.IsLasserreMomentFeasible κ y ∧
        P.lasserreOptVal κ = (P.lasserreObjective κ y : EReal) := by
  refine ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm (P.lasserreOptVal_le_lasserreObjective hy) ?_⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, ?_⟩⟩
  · rw [P.lasserreOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨y', hy', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hle y' hy')
  · intro y' hy'
    exact EReal.coe_le_coe_iff.mp (heq ▸ P.lasserreOptVal_le_lasserreObjective hy')

end SemialgebraicPOP

/-- The order-`2κ` Dirac point-evaluation moment vector `(x^α)_{|α| ≤ 2κ}` at `x : σ → ℝ`. -/
def pointEvalMoments [Fintype σ] (κ : ℕ) (x : σ → ℝ) : BoundedDegreeIndex σ (2 * κ) → ℝ :=
  monomialVec (2 * κ) x

theorem pointEvalMoments_def [Fintype σ] (κ : ℕ) (x : σ → ℝ) :
    pointEvalMoments κ x = monomialVec (2 * κ) x := by rfl

@[simp, grind =]
theorem pointEvalMoments_apply [Fintype σ] (κ : ℕ) (x : σ → ℝ)
    (α : BoundedDegreeIndex σ (2 * κ)) :
    pointEvalMoments κ x α = ∏ i : σ, x i ^ α.val i := by
  rw [pointEvalMoments_def, monomialVec_apply]

private lemma degree_le_of_mem_support {p : MvPolynomial σ ℝ} {s : σ →₀ ℕ} {n : ℕ}
    (hs : s ∈ p.support) (hp : p.totalDegree ≤ n) : s.degree ≤ n :=
  (MvPolynomial.le_totalDegree hs).trans hp

private lemma truncatedRieszMap_eq_sum_support [Fintype σ] {d : ℕ}
    (y : BoundedDegreeIndex σ (2 * d) → ℝ) {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2 * d) :
    truncatedRieszMap d y p =
      ∑ s ∈ p.support.attach, p.coeff s.val * y ⟨s.val, degree_le_of_mem_support s.property hp⟩ :=
          by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, ← Finset.sum_attach p.support]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmon : monomial s.val (p.coeff s.val) = p.coeff s.val • monomial s.val (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, smul_eq_mul]
  exact congrArg (p.coeff s.val * ·)
    (truncatedRieszMap_monomial d y ⟨s.val, degree_le_of_mem_support s.property hp⟩)

/-- Evaluating `truncatedRieszMap κ (pointEvalMoments κ x)` on any polynomial of total degree at
most `2 * κ` recovers `eval x p`. -/
theorem truncatedRieszMap_pointEvalMoments_eq_eval [Fintype σ] {κ : ℕ} (x : σ → ℝ)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2 * κ) :
    truncatedRieszMap κ (pointEvalMoments κ x) p = eval x p := by
  classical
  rw [truncatedRieszMap_eq_sum_support (pointEvalMoments κ x) hp]
  conv_rhs => rw [p.as_sum, map_sum, ← Finset.sum_attach p.support]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let idx : BoundedDegreeIndex σ (2 * κ) := ⟨s.val, degree_le_of_mem_support s.property hp⟩
  have hmon : monomial s.val (p.coeff s.val) = C (p.coeff s.val) * monomial idx.val (1 : ℝ) := by
    rw [C_mul_monomial, mul_one]
  rw [hmon, map_mul, eval_C, eval_monomial_eq_monomialVec, pointEvalMoments_def]

/-- The order-`κ` moment matrix of `pointEvalMoments κ x` equals `pointEvalMatrix κ x`. -/
@[simp]
theorem momentMatrix_pointEvalMoments_eq_pointEvalMatrix [Fintype σ] (κ : ℕ) (x : σ → ℝ) :
    momentMatrix κ (truncatedRieszMap κ (pointEvalMoments κ x)) = pointEvalMatrix κ x := by
  ext α β
  rw [momentMatrix_apply, pointEvalMatrix_apply]
  refine truncatedRieszMap_pointEvalMoments_eq_eval x ?_
  calc (monomial (α.val + β.val) (1 : ℝ)).totalDegree
      ≤ (α.val + β.val).degree := totalDegree_monomial_le _ _
    _ = α.val.degree + β.val.degree := map_add _ _ _
    _ ≤ 2 * κ := by have := α.property; have := β.property; omega

namespace SemialgebraicPOP

/-- For any feasible point `x ∈ P.popFeasibleSet` and order `κ ≥ P.minOrder`,
`pointEvalMoments κ x` is feasible for Lasserre's order-`κ` moment relaxation. -/
theorem isLasserreMomentFeasible_pointEvalMoments [Fintype σ] [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ) {x : σ → ℝ}
    (hx : x ∈ P.popFeasibleSet) : P.IsLasserreMomentFeasible κ (pointEvalMoments κ x) := by
  rw [mem_popFeasibleSet_iff] at hx
  refine ⟨by simp [pointEvalMoments_apply], ?_, ?_, ?_⟩
  · rw [momentMatrix_pointEvalMoments_eq_pointEvalMatrix]
    exact posSemidef_pointEvalMatrix κ x
  · intro i α
    have hdeg_i := P.eqCon_totalDegree_le_two_mul hκ i
    have hdeg : (P.eqCon i * monomial α.val 1).totalDegree ≤ 2 * κ := by
      calc (P.eqCon i * monomial α.val 1).totalDegree
          ≤ (P.eqCon i).totalDegree + α.val.degree :=
            (totalDegree_mul _ _).trans (Nat.add_le_add_left (totalDegree_monomial_le _ _) _)
        _ ≤ 2 * κ := by have := α.property; omega
    rw [truncatedRieszMap_pointEvalMoments_eq_eval x hdeg, map_mul, hx.1 i, zero_mul]
  · intro j
    rw [posSemidef_localizingMatrix_iff]
    intro q hq
    have hhalf := P.polyHalfDegree_ineqCon_le hκ j
    have hdeg : (P.ineqCon j * q).totalDegree ≤ 2 * κ := by
      calc (P.ineqCon j * q).totalDegree
          ≤ (P.ineqCon j).totalDegree + q.totalDegree := totalDegree_mul _ _
        _ ≤ 2 * polyHalfDegree (P.ineqCon j) +
              2 * (κ - polyHalfDegree (P.ineqCon j)) :=
            Nat.add_le_add (totalDegree_le_two_mul_polyHalfDegree _) hq.totalDegree_le
        _ = 2 * κ := by omega
    rw [truncatedRieszMap_pointEvalMoments_eq_eval x hdeg, map_mul]
    exact mul_nonneg (hx.2 j) (hq.eval_nonneg x)

/-- **Lasserre Lower-Bound Validity**: at every order `κ ≥ P.minOrder`, `P.lasserreOptVal κ` is a
lower bound on `P.popInf`. -/
theorem lasserreOptVal_le_popInf [Fintype σ] [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ) :
    P.lasserreOptVal κ ≤ P.popInf := by
  refine P.le_popInf_iff.mpr fun x hx ↦ ?_
  have hfeas := P.isLasserreMomentFeasible_pointEvalMoments hκ hx
  have hobj : P.lasserreObjective κ (pointEvalMoments κ x) = eval x P.obj :=
    truncatedRieszMap_pointEvalMoments_eq_eval x (P.obj_totalDegree_le_two_mul hκ)
  exact (P.lasserreOptVal_le_lasserreObjective hfeas).trans_eq
    (congrArg (fun r : ℝ ↦ (r : EReal)) hobj)

private lemma truncatedRieszMap_restrict_eq [Fintype σ] {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (y : BoundedDegreeIndex σ (2 * κ₂) → ℝ) {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2 * κ₁) :
    truncatedRieszMap κ₁ (fun α ↦ y ⟨α.val, α.property.trans (Nat.mul_le_mul_left 2 hκ)⟩) p =
      truncatedRieszMap κ₂ y p := by
  rw [truncatedRieszMap_eq_sum_support _ hp,
    truncatedRieszMap_eq_sum_support y (hp.trans (Nat.mul_le_mul_left 2 hκ))]

/-- **Monotonicity of Lasserre's Hierarchy**: for `P.minOrder ≤ κ₁ ≤ κ₂`, increasing the
relaxation order from `κ₁` to `κ₂` tightens the lower bound. -/
theorem lasserreOptVal_mono [Fintype σ] [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ₁ κ₂ : ℕ} (hmin : P.minOrder ≤ κ₁) (hκ : κ₁ ≤ κ₂) :
    P.lasserreOptVal κ₁ ≤ P.lasserreOptVal κ₂ := by
  rw [P.lasserreOptVal_def κ₂]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  let y₁ : BoundedDegreeIndex σ (2 * κ₁) → ℝ :=
    fun α ↦ y ⟨α.val, α.property.trans (Nat.mul_le_mul_left 2 hκ)⟩
  have hy₁ : P.IsLasserreMomentFeasible κ₁ y₁ := by
    refine ⟨hy.1, ?_, ?_, ?_⟩
    · rw [posSemidef_momentMatrix_iff]
      intro q hq
      rw [truncatedRieszMap_restrict_eq hκ y hq.totalDegree_le]
      exact posSemidef_momentMatrix_iff.mp hy.2.1 q (hq.mono hκ)
    · intro i α
      have hdeg_i := P.eqCon_totalDegree_le_two_mul hmin i
      have hdeg : (P.eqCon i * monomial α.val 1).totalDegree ≤ 2 * κ₁ := by
        calc (P.eqCon i * monomial α.val 1).totalDegree
            ≤ (P.eqCon i).totalDegree + α.val.degree :=
              (totalDegree_mul _ _).trans (Nat.add_le_add_left (totalDegree_monomial_le _ _) _)
          _ ≤ 2 * κ₁ := by have := α.property; omega
      rw [truncatedRieszMap_restrict_eq hκ y hdeg]
      exact hy.2.2.1 i ⟨α.val, by have := α.property; omega⟩
    · intro j
      rw [posSemidef_localizingMatrix_iff]
      intro q hq
      have hhalf := P.polyHalfDegree_ineqCon_le hmin j
      have hdeg : (P.ineqCon j * q).totalDegree ≤ 2 * κ₁ := by
        calc (P.ineqCon j * q).totalDegree
            ≤ (P.ineqCon j).totalDegree + q.totalDegree := totalDegree_mul _ _
          _ ≤ 2 * polyHalfDegree (P.ineqCon j) +
                2 * (κ₁ - polyHalfDegree (P.ineqCon j)) :=
              Nat.add_le_add (totalDegree_le_two_mul_polyHalfDegree _) hq.totalDegree_le
          _ = 2 * κ₁ := by omega
      rw [truncatedRieszMap_restrict_eq hκ y hdeg]
      exact posSemidef_localizingMatrix_iff.mp (hy.2.2.2 j) q
        (hq.mono (Nat.sub_le_sub_right hκ _))
  have hobj : P.lasserreObjective κ₁ y₁ = P.lasserreObjective κ₂ y :=
    truncatedRieszMap_restrict_eq hκ y (P.obj_totalDegree_le_two_mul hmin)
  exact (P.lasserreOptVal_le_lasserreObjective hy₁).trans_eq
    (congrArg (fun r : ℝ ↦ (r : EReal)) hobj)

end SemialgebraicPOP

end Relaxation

/-! ### Putinar quadratic-module positivity and asymptotic convergence -/

section Convergence

variable {σ ιEq ιIneq : Type*}

namespace SemialgebraicPOP

/-- Every polynomial `q ∈ P.popQuadraticModule` is evaluated nonnegatively by all order-`κ`
Lasserre-feasible truncated Riesz maps once `κ` exceeds a threshold `K₀` depending on `q`. -/
theorem eventually_nonneg_of_mem_popQuadraticModule [Fintype σ]
    {P : SemialgebraicPOP σ ιEq ιIneq} {q : MvPolynomial σ ℝ} (hq : q ∈ P.popQuadraticModule) :
    ∃ K₀ : ℕ, ∀ ⦃κ : ℕ⦄, K₀ ≤ κ → ∀ ⦃y : BoundedDegreeIndex σ (2 * κ) → ℝ⦄,
      P.IsLasserreMomentFeasible κ y → 0 ≤ truncatedRieszMap κ y q := by
  obtain ⟨κ₀, hκ₀⟩ := P.exists_order_forall_eval_nonneg_of_mem_popQuadraticModule hq
  exact ⟨κ₀, fun κ hκ y hy ↦
    hκ₀ κ hκ (truncatedRieszMap κ y) hy.isMomentSDPRelaxFeasible⟩

private lemma eventually_le_lasserreOptVal_of_lt_popInf [Fintype σ]
    {P : SemialgebraicPOP σ ιEq ιIneq} (hA : P.IsArchimedean) {γ : ℝ} (hγ : (γ : EReal) < P.popInf)
      :
    ∃ K₀ : ℕ, ∀ ⦃κ : ℕ⦄, K₀ ≤ κ → (γ : EReal) ≤ P.lasserreOptVal κ := by
  have hpos : ∀ x ∈ MvPolynomial.basicClosedSet (P.popQuadraticModule : Set (MvPolynomial σ ℝ)),
      0 < eval x (P.obj - C γ) := by
    rw [P.basicClosedSet_popQuadraticModule]
    intro x hx
    have hlt : γ < eval x P.obj := EReal.coe_lt_coe_iff.mp (hγ.trans_le (P.popInf_le_of_mem hx))
    rw [map_sub, eval_C]
    linarith
  obtain ⟨K₀, hK₀⟩ := P.eventually_nonneg_of_mem_popQuadraticModule
    (MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hA hpos)
  refine ⟨K₀, fun κ hκ ↦ ?_⟩
  rw [P.lasserreOptVal_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  have hnn := hK₀ hκ hy
  rw [show (C γ : MvPolynomial σ ℝ) = γ • 1 by rw [Algebra.smul_def, mul_one]; rfl,
    map_sub, map_smul, smul_eq_mul, truncatedRieszMap_one, hy.1, mul_one] at hnn
  exact EReal.coe_le_coe_iff.mpr (by rw [lasserreObjective_apply]; linarith)

/-- **Lasserre's Asymptotic Convergence Theorem**: if `P.IsArchimedean` holds on finite variable
and constraint index sets, then `P.lasserreOptVal κ` converges to `P.popInf` as `κ → ∞`. -/
theorem tendsto_lasserreOptVal_atTop [Fintype σ] [Finite ιEq] [Finite ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} (hA : P.IsArchimedean) :
    Filter.Tendsto P.lasserreOptVal Filter.atTop (𝓝 P.popInf) := by
  cases nonempty_fintype ιEq
  cases nonempty_fintype ιIneq
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨γ, haγ, hγopt⟩ := EReal.exists_between_coe_real ha
    obtain ⟨K₀, hK₀⟩ := eventually_le_lasserreOptVal_of_lt_popInf hA hγopt
    exact Filter.eventually_atTop.mpr ⟨K₀, fun κ hκ ↦ haγ.trans_le (hK₀ hκ)⟩
  · exact Filter.eventually_atTop.mpr
      ⟨P.minOrder, fun κ hκ ↦ (P.lasserreOptVal_le_popInf hκ).trans_lt ha⟩

/-- Under `P.IsArchimedean` and `P.popFeasibleSet.Nonempty`, `P.lasserreOptVal κ` is eventually a
finite real number (`≠ ⊥` and `≠ ⊤`). -/
theorem eventually_lasserreOptVal_ne_bot_ne_top [Fintype σ] [Finite ιEq] [Finite ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} (hA : P.IsArchimedean) (hne : P.popFeasibleSet.Nonempty) :
    ∀ᶠ κ in Filter.atTop, P.lasserreOptVal κ ≠ ⊥ ∧ P.lasserreOptVal κ ≠ ⊤ := by
  cases nonempty_fintype ιEq
  cases nonempty_fintype ιIneq
  obtain ⟨xStar, hxStar⟩ := hA.exists_isGlobalMinimizer hne
  have hopt := (P.isGlobalMinimizer_iff_popInf_eq.mp hxStar).2
  have hlt : ((eval xStar P.obj - 1 : ℝ) : EReal) < P.popInf := by
    rw [hopt]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨K₀, hK₀⟩ := eventually_le_lasserreOptVal_of_lt_popInf hA hlt
  refine Filter.eventually_atTop.mpr ⟨max K₀ P.minOrder, fun κ hκ ↦ ?_⟩
  have hlow := hK₀ ((le_max_left _ _).trans hκ)
  have hhigh : P.lasserreOptVal κ ≤ ((eval xStar P.obj : ℝ) : EReal) :=
    hopt ▸ P.lasserreOptVal_le_popInf ((le_max_right _ _).trans hκ)
  exact ⟨((EReal.bot_lt_coe _).trans_le hlow).ne', (hhigh.trans_lt (EReal.coe_lt_top _)).ne⟩

/-- Under `P.IsArchimedean` and `P.popFeasibleSet.Nonempty`, `(P.lasserreOptVal κ).toReal` converges
to `P.popInf.toReal`. -/
theorem tendsto_toReal_lasserreOptVal_atTop [Fintype σ] [Finite ιEq] [Finite ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} (hA : P.IsArchimedean) (hne : P.popFeasibleSet.Nonempty) :
    Filter.Tendsto (fun κ ↦ (P.lasserreOptVal κ).toReal) Filter.atTop (𝓝 P.popInf.toReal) := by
  obtain ⟨xStar, hxStar⟩ := hA.exists_isGlobalMinimizer hne
  have hopt := (P.isGlobalMinimizer_iff_popInf_eq.mp hxStar).2
  rw [← EReal.tendsto_coe]
  have hcoe : (fun κ ↦ ((P.lasserreOptVal κ).toReal : EReal)) =ᶠ[Filter.atTop] P.lasserreOptVal :=
    (P.eventually_lasserreOptVal_ne_bot_ne_top hA hne).mono fun _ ⟨hb, ht⟩ ↦ EReal.coe_toReal ht hb
  have hlim : ((P.popInf.toReal : ℝ) : EReal) = P.popInf := by rw [hopt, EReal.toReal_coe]
  rw [hlim]
  exact (P.tendsto_lasserreOptVal_atTop hA).congr' hcoe.symm

end SemialgebraicPOP

end Convergence

/-! ### Finite-order exactness, rank-one optimality correspondence, and certificate -/

section RankOne

variable {σ ιEq ιIneq : Type*}

private lemma exists_add_boundedDegreeIndex {d : ℕ} (γ : BoundedDegreeIndex σ (2 * d)) :
    ∃ α β : BoundedDegreeIndex σ d, α.val + β.val = γ.val := by
  suffices ∀ n : ℕ, n ≤ 2 * d → ∀ c : σ →₀ ℕ, c.degree = n →
      ∃ α β : BoundedDegreeIndex σ d, α.val + β.val = c from
    this γ.val.degree γ.property γ.val rfl
  intro n
  induction n with
  | zero =>
    intro _ c hc
    have hc0 : c = 0 := by
      ext i; rw [zero_apply]; by_contra hne
      have hle : c i ≤ c.degree := Finset.single_le_sum (f := fun j ↦ c j)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      omega
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp [hc0]⟩
  | succ m ih =>
    intro hm c hc
    classical
    obtain ⟨i, hi⟩ : c.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      rw [h, map_zero] at hc; omega
    have hpos : 0 < c i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let c' : σ →₀ ℕ := c - Finsupp.single i 1
    have hsplit : c' + Finsupp.single i 1 = c := by
      ext j
      simp only [c', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    have hc'_deg : c'.degree = m := by
      have hsum : c'.degree + (Finsupp.single i 1).degree = m + 1 := by
        rw [← map_add, hsplit, hc]
      simp only [Finsupp.degree_single] at hsum; omega
    obtain ⟨α', β', hαβ⟩ := ih (by omega) c' hc'_deg
    have hdeg_sum : α'.val.degree + β'.val.degree = m := by rw [← map_add, hαβ, hc'_deg]
    by_cases hα : α'.val.degree < d
    · refine ⟨⟨α'.val + Finsupp.single i 1, by rw [map_add, Finsupp.degree_single]; omega⟩, β', ?_⟩
      rw [add_right_comm, hαβ, hsplit]
    · refine ⟨α', ⟨β'.val + Finsupp.single i 1, by rw [map_add, Finsupp.degree_single]; omega⟩, ?_⟩
      rw [← add_assoc, hαβ, hsplit]

/-- **Rank-One Truncated Moment Vector Rigidity**: if `1 ≤ κ` and
`y : BoundedDegreeIndex σ (2 * κ) → ℝ` has `y ⟨0, _⟩ = 1`, positive semidefinite moment matrix
`M_κ(L_y)`, and `rank(M_κ(L_y)) ≤ 1`, then
`y = pointEvalMoments κ (fun i ↦ truncatedRieszMap κ y (X i))`. -/
theorem eq_pointEvalMoments_of_rank_le_one [Fintype σ] {κ : ℕ} (hκ : 1 ≤ κ)
    {y : BoundedDegreeIndex σ (2 * κ) → ℝ} (hy0 : y ⟨0, by simp⟩ = 1)
    (hpsd : (momentMatrix κ (truncatedRieszMap κ y)).PosSemidef)
    (hr : (momentMatrix κ (truncatedRieszMap κ y)).rank ≤ 1) :
    y = pointEvalMoments κ (fun i ↦ truncatedRieszMap κ y (X i)) := by
  let xStar : σ → ℝ := fun i ↦ truncatedRieszMap κ y (X i)
  have h00 : momentMatrix κ (truncatedRieszMap κ y) ⟨0, by simp⟩ ⟨0, by simp⟩ = 1 := by
    rw [momentMatrix_truncatedRieszMap_apply]
    simpa only [add_zero] using hy0
  have hM : momentMatrix κ (truncatedRieszMap κ y) = pointEvalMatrix κ xStar :=
    eq_pointEvalMatrix_firstMoment_of_rank_le_one hκ hpsd h00 hr
  ext γ
  obtain ⟨α, β, hαβ⟩ := exists_add_boundedDegreeIndex γ
  let δ : BoundedDegreeIndex σ (2 * κ) := ⟨α.val + β.val, by rw [hαβ]; exact γ.property⟩
  have hγ_eq : γ = δ := Subtype.ext hαβ.symm
  have hm := momentMatrix_truncatedRieszMap_apply κ y α β
  have hev := eval_monomial_eq_monomialVec xStar δ
  rw [hγ_eq, show y δ = momentMatrix κ (truncatedRieszMap κ y) α β from hm.symm, hM,
    pointEvalMatrix_apply, show eval xStar (monomial (α.val + β.val) 1) =
        monomialVec (2 * κ) xStar δ
      from hev, pointEvalMoments_def]

namespace SemialgebraicPOP

/-- Every Lasserre-feasible moment vector has moment matrix of rank at least `1`. -/
theorem one_le_rank_momentMatrix_of_isLasserreMomentFeasible [Fintype σ]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} {y : BoundedDegreeIndex σ (2 * κ) → ℝ}
    (hy : P.IsLasserreMomentFeasible κ y) :
    1 ≤ (momentMatrix κ (truncatedRieszMap κ y)).rank :=
  one_le_rank_momentMatrix_of_map_one (by rw [truncatedRieszMap_one, hy.1])

/-- **Lifting Global Minimizers under Finite-Order Exactness**: when `P.lasserreOptVal κ = P.popInf`
at order `κ ≥ P.minOrder`, every global minimizer `xStar` of `P` lifts to an optimal order-`κ`
Lasserre moment solution `pointEvalMoments κ xStar` with rank-one moment matrix
`pointEvalMatrix κ xStar`. -/
theorem isLasserreOptimal_pointEvalMoments [Fintype σ] [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ)
    (hexact : P.lasserreOptVal κ = P.popInf) {xStar : σ → ℝ} (hx : P.IsGlobalMinimizer xStar) :
    P.IsLasserreOptimal κ (pointEvalMoments κ xStar) ∧
      momentMatrix κ (truncatedRieszMap κ (pointEvalMoments κ xStar)) =
        pointEvalMatrix κ xStar ∧
      (momentMatrix κ (truncatedRieszMap κ (pointEvalMoments κ xStar))).rank = 1 := by
  have hfeas := P.isLasserreMomentFeasible_pointEvalMoments hκ hx.1
  have hobj : P.lasserreObjective κ (pointEvalMoments κ xStar) = eval xStar P.obj :=
    truncatedRieszMap_pointEvalMoments_eq_eval xStar (P.obj_totalDegree_le_two_mul hκ)
  have hopt_eq : P.lasserreOptVal κ = (P.lasserreObjective κ (pointEvalMoments κ xStar) : EReal) :=
    hexact.trans ((P.isGlobalMinimizer_iff_popInf_eq.mp hx).2.trans (congrArg _ hobj.symm))
  refine ⟨P.isLasserreOptimal_iff_lasserreOptVal_eq.mpr ⟨hfeas, hopt_eq⟩,
    momentMatrix_pointEvalMoments_eq_pointEvalMatrix κ xStar, ?_⟩
  rw [momentMatrix_pointEvalMoments_eq_pointEvalMatrix, rank_pointEvalMatrix]

private lemma feasible_firstMoment_of_rank_le_one [Fintype σ] [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ)
    {y : BoundedDegreeIndex σ (2 * κ) → ℝ} (hy : P.IsLasserreMomentFeasible κ y)
    (hr : (momentMatrix κ (truncatedRieszMap κ y)).rank ≤ 1) :
    y = pointEvalMoments κ (fun i ↦ truncatedRieszMap κ y (X i)) ∧
      (fun i ↦ truncatedRieszMap κ y (X i)) ∈ P.popFeasibleSet ∧
      P.lasserreObjective κ y = eval (fun i ↦ truncatedRieszMap κ y (X i)) P.obj := by
  set xStar : σ → ℝ := fun i ↦ truncatedRieszMap κ y (X i)
  have hy_eq : y = pointEvalMoments κ xStar :=
    eq_pointEvalMoments_of_rank_le_one (P.one_le_minOrder.trans hκ) hy.1 hy.2.1 hr
  refine ⟨hy_eq, mem_popFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · have h0 := hy.2.2.1 i ⟨0, by simp⟩
    rw [monomial_zero', C_1, mul_one, hy_eq,
      truncatedRieszMap_pointEvalMoments_eq_eval xStar
        (P.eqCon_totalDegree_le_two_mul hκ i)] at h0
    exact h0
  · have hnn := posSemidef_localizingMatrix_iff.mp (hy.2.2.2 j) 1 (isBoundedDegreeSOS_one _)
    rw [mul_one, hy_eq,
      truncatedRieszMap_pointEvalMoments_eq_eval xStar
        (P.ineqCon_totalDegree_le_two_mul hκ j)] at hnn
    exact hnn
  · conv_lhs => rw [lasserreObjective_apply, hy_eq]
    exact truncatedRieszMap_pointEvalMoments_eq_eval xStar (P.obj_totalDegree_le_two_mul hκ)

/-- **Rank-One Optimality Certificate**: if an optimal Lasserre moment solution `y` at order
`κ ≥ P.minOrder` has `rank(M_κ(L_y)) = 1`, then `P.lasserreOptVal κ = P.popInf` and the
first-moment vector `xStar i = L_y(X i)` is a global minimizer with
`y = pointEvalMoments κ xStar`. -/
theorem lasserreOptVal_eq_of_rank_eq_one [Fintype σ] [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ)
    {y : BoundedDegreeIndex σ (2 * κ) → ℝ} (hy : P.IsLasserreOptimal κ y)
    (hr : (momentMatrix κ (truncatedRieszMap κ y)).rank = 1) :
    P.lasserreOptVal κ = P.popInf ∧
      P.IsGlobalMinimizer (fun i ↦ truncatedRieszMap κ y (X i)) ∧
      y = pointEvalMoments κ (fun i ↦ truncatedRieszMap κ y (X i)) := by
  obtain ⟨hy_eq, hx_feas, hobj⟩ := feasible_firstMoment_of_rank_le_one hκ hy.1 hr.le
  have hval_y := (P.isLasserreOptimal_iff_lasserreOptVal_eq.mp hy).2
  have hexact : P.lasserreOptVal κ = P.popInf :=
    le_antisymm (P.lasserreOptVal_le_popInf hκ)
      (by rw [hval_y, hobj]; exact P.popInf_le_of_mem hx_feas)
  have hmin : P.IsGlobalMinimizer (fun i ↦ truncatedRieszMap κ y (X i)) :=
    P.isGlobalMinimizer_iff_popInf_eq.mpr ⟨hx_feas, by rw [← hexact, hval_y, hobj]⟩
  exact ⟨hexact, hmin, hy_eq⟩

/-- **Rank-One Unique Global Minimizer Correspondence**: for any optimal Lasserre moment solution
`y` at order `κ ≥ P.minOrder` with `rank(M_κ(L_y)) = 1`, there exists a unique global minimizer
`xStar` of `P` such that `momentMatrix κ (truncatedRieszMap κ y) = pointEvalMatrix κ xStar`. -/
theorem existsUnique_minimizer_of_rank_eq_one [Fintype σ] [Fintype ιEq] [Fintype ιIneq]
    {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} (hκ : P.minOrder ≤ κ)
    {y : BoundedDegreeIndex σ (2 * κ) → ℝ} (hy : P.IsLasserreOptimal κ y)
    (hr : (momentMatrix κ (truncatedRieszMap κ y)).rank = 1) :
    ∃! xStar : σ → ℝ,
      P.IsGlobalMinimizer xStar ∧
        momentMatrix κ (truncatedRieszMap κ y) = pointEvalMatrix κ xStar := by
  obtain ⟨-, hmin, hy_eq⟩ := P.lasserreOptVal_eq_of_rank_eq_one hκ hy hr
  let x₀ : σ → ℝ := fun i ↦ truncatedRieszMap κ y (X i)
  have hM : momentMatrix κ (truncatedRieszMap κ y) = pointEvalMatrix κ x₀ := by
    conv_lhs => rw [hy_eq]
    exact momentMatrix_pointEvalMoments_eq_pointEvalMatrix κ x₀
  exact ⟨x₀, ⟨hmin, hM⟩, fun _ ⟨_, hx'⟩ ↦
    pointEvalMatrix_injective (Or.inl (P.one_le_minOrder.trans hκ)) (hx'.symm.trans hM)⟩

end SemialgebraicPOP

end RankOne

/-! ### Concrete `Fin 2` benchmarks: order-`1` exactness and non-Archimedean sharpness -/

section Benchmarks

/-- Benchmark polynomial optimization problem minimizing `X 0` over the closed unit disk
`1 - X 0 ^ 2 - X 1 ^ 2 ≥ 0` in `ℝ²`. -/
def unitDiskProblem : SemialgebraicPOP (Fin 2) Empty (Fin 1) where
  obj := X 0
  eqCon := Empty.elim
  ineqCon := fun _ ↦ 1 - X 0 ^ 2 - X 1 ^ 2

theorem unitDiskProblem_def :
    unitDiskProblem =
      { obj := X 0
        eqCon := Empty.elim
        ineqCon := fun _ ↦ 1 - X 0 ^ 2 - X 1 ^ 2 } := by rfl

/-- The closed unit-disk optimization problem `unitDiskProblem` satisfies `IsArchimedean`. -/
theorem isArchimedean_unitDiskProblem : unitDiskProblem.IsArchimedean := by
  rw [SemialgebraicPOP.isArchimedean_iff, SemialgebraicPOP.popQuadraticModule_def,
    AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
  refine ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, 1, ?_⟩
  push_cast
  rw [Fin.sum_univ_two, ← sub_sub]
  exact AddSubmonoid.subset_quadraticModuleClosure _ (Or.inl (Or.inl ⟨0, rfl⟩))

/-- **Order-`1` Exactness on the Unit Disk**: `unitDiskProblem` has `minOrder = 1`, global
minimizer `![-1, 0]` with `popInf = -1`, and achieves `lasserreOptVal 1 = popInf` at `κ = 1`. -/
theorem lasserreOptVal_unitDiskProblem_one :
    unitDiskProblem.minOrder = 1 ∧
      unitDiskProblem.IsGlobalMinimizer ![-1, 0] ∧
      unitDiskProblem.popInf = ((-1 : ℝ) : EReal) ∧
      unitDiskProblem.lasserreOptVal 1 = unitDiskProblem.popInf ∧
      unitDiskProblem.IsLasserreOptimal 1 (pointEvalMoments 1 ![-1, 0]) := by
  have hmin_ord : unitDiskProblem.minOrder = 1 := by
    refine le_antisymm ?_ unitDiskProblem.one_le_minOrder
    rw [unitDiskProblem.minOrder_def]
    refine max_le (max_le le_rfl ?_) (max_le (by simp) (Finset.sup_le fun _ _ ↦ ?_))
    · rw [polyHalfDegree_le_iff, unitDiskProblem_def]
      exact (totalDegree_X 0).le.trans (by decide)
    · rw [polyHalfDegree_le_iff, unitDiskProblem_def]
      have h1 : (1 - X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          ((totalDegree_pow _ _).trans (by simp [totalDegree_X])))
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h1
        ((totalDegree_pow _ _).trans (by simp [totalDegree_X])))
  have hfeas_pt : (![-1, 0] : Fin 2 → ℝ) ∈ unitDiskProblem.popFeasibleSet :=
    SemialgebraicPOP.mem_popFeasibleSet_iff.mpr ⟨fun i ↦ i.elim,
      fun _ ↦ by simp [unitDiskProblem_def]⟩
  have hgmin : unitDiskProblem.IsGlobalMinimizer ![-1, 0] := by
    refine ⟨hfeas_pt, fun x hx ↦ ?_⟩
    have hineq := (SemialgebraicPOP.mem_popFeasibleSet_iff.mp hx).2 0
    simp only [unitDiskProblem_def, map_sub, map_one, eval_pow, eval_X,
      Matrix.cons_val_zero] at hineq ⊢
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + 1)]
  have hopt : unitDiskProblem.popInf = ((-1 : ℝ) : EReal) := by
    rw [(unitDiskProblem.isGlobalMinimizer_iff_popInf_eq.mp hgmin).2]
    simp [unitDiskProblem_def]
  have hexact : unitDiskProblem.lasserreOptVal 1 = unitDiskProblem.popInf := by
    refine le_antisymm (unitDiskProblem.lasserreOptVal_le_popInf hmin_ord.le) ?_
    rw [hopt, unitDiskProblem.lasserreOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    let L := truncatedRieszMap 1 y
    have hs1 : 0 ≤ L ((X 0 + 1) ^ 2) := posSemidef_momentMatrix_iff.mp hy.2.1 _ <|
      isBoundedDegreeSOS_sq ((totalDegree_add _ _).trans (max_le (totalDegree_X 0).le (by simp)))
    have hs2 : 0 ≤ L (X 1 ^ 2) := posSemidef_momentMatrix_iff.mp hy.2.1 _ <|
      isBoundedDegreeSOS_sq (totalDegree_X 1).le
    have hs3 : 0 ≤ L ((1 - X 0 ^ 2 - X 1 ^ 2) * 1) :=
      posSemidef_localizingMatrix_iff.mp (hy.2.2.2 0) 1 (isBoundedDegreeSOS_one _)
    have hid : ((2 : ℝ) • (X 0 + 1) : MvPolynomial (Fin 2) ℝ) =
        (X 0 + 1) ^ 2 + X 1 ^ 2 + (1 - X 0 ^ 2 - X 1 ^ 2) * 1 := by
      rw [Algebra.smul_def, map_ofNat]
      ring
    have hL : 0 ≤ L ((2 : ℝ) • (X 0 + 1)) := by rw [hid, map_add, map_add]; linarith
    rw [map_smul, map_add, smul_eq_mul, truncatedRieszMap_one, hy.1] at hL
    exact EReal.coe_le_coe_iff.mpr
      (by rw [SemialgebraicPOP.lasserreObjective_apply, unitDiskProblem_def]; linarith)
  exact ⟨hmin_ord, hgmin, hopt, hexact,
    (unitDiskProblem.isLasserreOptimal_pointEvalMoments hmin_ord.le hexact hgmin).1⟩

/-- Motzkin's nonnegative bivariate sextic
`1 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2`. -/
def motzkinSextic : MvPolynomial (Fin 2) ℝ :=
  1 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2

theorem motzkinSextic_def :
    motzkinSextic = 1 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 := by rfl

/-- Unconstrained polynomial optimization problem minimizing `motzkinSextic` over `ℝ²`. -/
def motzkinProblem : SemialgebraicPOP (Fin 2) Empty Empty where
  obj := motzkinSextic
  eqCon := Empty.elim
  ineqCon := Empty.elim

theorem motzkinProblem_def :
    motzkinProblem =
      { obj := motzkinSextic
        eqCon := Empty.elim
        ineqCon := Empty.elim } := by rfl

/-- The unconstrained optimization problem `motzkinProblem` is not Archimedean. -/
theorem not_isArchimedean_motzkinProblem : ¬ motzkinProblem.IsArchimedean := by
  rw [SemialgebraicPOP.isArchimedean_iff, SemialgebraicPOP.popQuadraticModule_def]
  have hgen : Set.range motzkinProblem.ineqCon ∪ Set.range motzkinProblem.eqCon ∪
      Set.range (fun i ↦ -motzkinProblem.eqCon i) = ∅ := by
    ext p; simp [motzkinProblem_def]
  have hsumSq : AddSubmonoid.quadraticModuleClosure (∅ : Set (MvPolynomial (Fin 2) ℝ)) =
      AddSubmonoid.sumSq (MvPolynomial (Fin 2) ℝ) :=
    le_antisymm
      ((AddSubmonoid.quadraticModuleClosure_le_iff AddSubmonoid.isQuadraticModule_sumSq).mpr
        (Set.empty_subset _))
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).sumSq_le
  rw [hgen, hsumSq]
  exact AddSubmonoid.not_isArchimedeanQuadraticModule_sumSq

private lemma gramPoly_eq_zero_of_posSemidef {σ : Type*} [Fintype σ] {κ : ℕ}
    {Q : Matrix (BoundedDegreeIndex σ κ) (BoundedDegreeIndex σ κ) ℝ} (hQ : Q.PosSemidef)
    (hgram : gramPoly Q = 0) : Q = 0 := by
  have hker : ∀ x : σ → ℝ, Q *ᵥ monomialVec κ x = 0 := fun x ↦ by
    rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, hQ.mem_ker_mulVecLin_iff_dotProduct_eq_zero,
      ← eval_gramPoly, hgram, map_zero]
  ext α β
  have hzero_poly : (∑ γ : BoundedDegreeIndex σ κ, C (Q α γ) * monomial γ.val (1 : ℝ)) = 0 := by
    rw [MvPolynomial.funext_iff]
    intro x
    have hx := congrFun (hker x) α
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hx
    rw [map_sum, map_zero]
    refine (Finset.sum_congr rfl fun γ _ ↦ ?_).trans hx
    rw [map_mul, eval_C, eval_monomial_eq_monomialVec]
  have hcoeff : (∑ γ : BoundedDegreeIndex σ κ, C (Q α γ) * monomial γ.val (1 : ℝ)).coeff β.val =
      (0 : MvPolynomial σ ℝ).coeff β.val :=
    congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff β.val) hzero_poly
  have hz : (0 : MvPolynomial σ ℝ).coeff β.val = 0 := by simp
  rw [coeff_sum, hz] at hcoeff
  rw [Matrix.zero_apply]
  have hterm : (∑ γ : BoundedDegreeIndex σ κ,
      (C (Q α γ) * monomial γ.val (1 : ℝ)).coeff β.val) = Q α β := by
    classical
    trans ∑ γ : BoundedDegreeIndex σ κ, if γ = β then Q α γ else 0
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [C_mul_monomial, mul_one, coeff_monomial]
      by_cases h : γ = β
      · subst h; simp
      · have hval : β.val ≠ γ.val := fun heq ↦ h (Subtype.ext heq.symm)
        simp [h, hval]
    · simp
  exact hterm.symm.trans hcoeff

private lemma isClosed_sosCoeffSet {σ : Type*} [Finite σ] (κ : ℕ) :
    IsClosed {c : BoundedDegreeIndex σ (2 * κ) → ℝ |
      ∃ p : MvPolynomial σ ℝ, IsBoundedDegreeSOS κ p ∧ ∀ γ, p.coeff γ.val = c γ} := by
  cases nonempty_fintype σ
  let Idx := BoundedDegreeIndex σ κ
  let Idx2 := BoundedDegreeIndex σ (2 * κ)
  let K := ProperCone.psdCone Idx
  let Φ : Matrix.SymmFrobenius Idx →ₗ[ℝ] (Idx2 → ℝ) :=
    { toFun := fun Q γ ↦ (gramPoly Q.toMatrix).coeff γ.val
      map_add' := fun Q₁ Q₂ ↦ by
        ext γ
        change (gramPoly (Q₁.toMatrix + Q₂.toMatrix)).coeff γ.val = _
        rw [gramPoly_add]
        simp
      map_smul' := fun r Q ↦ by
        ext γ
        change (gramPoly (r • Q.toMatrix)).coeff γ.val = _
        rw [gramPoly_smul]
        simp }
  have hset : {c : Idx2 → ℝ | ∃ p : MvPolynomial σ ℝ,
      IsBoundedDegreeSOS κ p ∧ ∀ γ, p.coeff γ.val = c γ} = Φ '' (K : Set _) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, isBoundedDegreeSOS_iff_exists_mem_psdCone]
    refine ⟨fun ⟨p, ⟨Q, hQ, hp⟩, hc⟩ ↦ ⟨Q, hQ, funext fun γ ↦ ?_⟩,
      fun ⟨Q, hQ, hc⟩ ↦ ⟨gramPoly Q.toMatrix, ⟨Q, hQ, rfl⟩, fun γ ↦ congrFun hc γ⟩⟩
    change (gramPoly Q.toMatrix).coeff γ.val = c γ
    rw [hp, hc γ]
  rw [hset, ← isSeqClosed_iff_isClosed]
  have hΦ_cont : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hΦ_inj_K : ∀ Q ∈ K, Φ Q = 0 → Q = 0 := fun Q hQ h0 ↦ by
    have hgp : gramPoly Q.toMatrix = 0 := by
      ext m
      have hz : (0 : MvPolynomial σ ℝ).coeff m = 0 := by simp
      rw [hz]
      by_cases hm : m.degree ≤ 2 * κ
      · exact congrFun h0 ⟨m, hm⟩
      · contrapose! hm
        exact (MvPolynomial.le_totalDegree (mem_support_iff.mpr hm)).trans
          (gramPoly_totalDegree_le Q.toMatrix)
    ext α β
    exact congrFun (congrFun (gramPoly_eq_zero_of_posSemidef
      (ProperCone.mem_psdCone_iff.mp hQ) hgp) α) β
  let S : Set (Matrix.SymmFrobenius Idx) := Metric.sphere 0 1 ∩ (K : Set _)
  have hcoercive : ∃ δ > 0, ∀ Q ∈ K, δ * ‖Q‖ ≤ ‖Φ Q‖ := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1, zero_lt_one, fun Q hQ ↦ ?_⟩
      rcases eq_or_ne Q 0 with rfl | hQ0
      · simp
      · have hn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
        have hmem : ‖Q‖⁻¹ • Q ∈ S := ⟨by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
            inv_mul_cancel₀ hn.ne'], K.smul_mem hQ (by positivity)⟩
        rw [hS] at hmem; exact False.elim hmem
    · obtain ⟨Q₀, hQ₀, hmin⟩ := ((isCompact_sphere 0 1).inter_right K.isClosed).exists_isMinOn
        hS hΦ_cont.norm.continuousOn
      have hQ₀_ne : Q₀ ≠ 0 := fun h ↦ by have := hQ₀.1; simp [h] at this
      refine ⟨‖Φ Q₀‖, norm_pos_iff.mpr fun h0 ↦ hQ₀_ne (hΦ_inj_K Q₀ hQ₀.2 h0), fun Q hQ ↦ ?_⟩
      rcases eq_or_ne Q 0 with rfl | hQ0
      · simp
      · have hn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
        have hle : ‖Φ Q₀‖ ≤ ‖Φ (‖Q‖⁻¹ • Q)‖ := hmin ⟨by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
            inv_mul_cancel₀ hn.ne'], K.smul_mem hQ (by positivity)⟩
        rwa [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀' hn] at hle
  obtain ⟨δ, hδ, hbound⟩ := hcoercive
  intro u c hu huc
  choose Q hQK hQΦ using hu
  obtain ⟨M, hM⟩ := huc.norm.bddAbove_range
  have hB : ∀ n, ‖Q n‖ ≤ M / δ := fun n ↦ (le_div_iff₀' hδ).mpr
    ((hbound (Q n) (hQK n)).trans (by rw [hQΦ n]; exact hM ⟨n, rfl⟩))
  obtain ⟨Q_lim, -, φ, hφ, hQ_conv⟩ :=
    (isCompact_closedBall (0 : Matrix.SymmFrobenius Idx) (M / δ)).tendsto_subseq fun n ↦
      mem_closedBall_zero_iff.mpr (hB n)
  have hQ_mem : Q_lim ∈ K := K.isClosed.mem_of_tendsto hQ_conv
    (Filter.Eventually.of_forall fun n ↦ hQK (φ n))
  have hΦ_conv : Filter.Tendsto (fun n ↦ u (φ n)) Filter.atTop (𝓝 (Φ Q_lim)) := by
    have hcomp := (hΦ_cont.tendsto Q_lim).comp hQ_conv
    exact hcomp.congr fun n ↦ hQΦ (φ n)
  exact ⟨Q_lim, hQ_mem, tendsto_nhds_unique hΦ_conv (huc.comp hφ.tendsto_atTop)⟩

private def pairExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma eq_pairExp (α : Fin 2 →₀ ℕ) : α = pairExp (α 0) (α 1) := by
  ext i; fin_cases i <;> simp [pairExp]

private lemma sum_sq_coeff_double_eq {m : ℕ} (h : Fin m → MvPolynomial (Fin 2) ℝ)
    (α : Fin 2 →₀ ℕ)
    (honly : ∀ j, ∀ p ∈ Finset.antidiagonal (α + α),
      p ≠ (α, α) → (h j).coeff p.1 = 0 ∨ (h j).coeff p.2 = 0) :
    (∑ j, h j ^ 2).coeff (α + α) = ∑ j, ((h j).coeff α) ^ 2 := by
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, coeff_mul, Finset.sum_eq_single (α, α) ?_
    (fun habs ↦ False.elim (habs (Finset.mem_antidiagonal.mpr rfl))), sq]
  intro p hp hne
  rcases honly j p hp hne with h0 | h0 <;> simp [h0]

private lemma motzkinSextic_coeff_pairExp (a b : ℕ) :
    motzkinSextic.coeff (pairExp a b) =
      if (a, b) = (0, 0) then 1
      else if (a, b) = (4, 2) then 1
      else if (a, b) = (2, 4) then 1
      else if (a, b) = (2, 2) then -3 else 0 := by
  have hmon : ∀ u v : ℕ, (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ u * X 1 ^ v =
      monomial (pairExp u v) 1 := fun u v ↦ by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, pairExp]
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) = monomial (pairExp 0 0) 1 := by simp [pairExp]
  have h3 : (3 : MvPolynomial (Fin 2) ℝ) * X 0 ^ 2 * X 1 ^ 2 = monomial (pairExp 2 2) 3 := by
    have hc3 : (3 : MvPolynomial (Fin 2) ℝ) = C 3 := (map_ofNat C 3).symm
    rw [mul_assoc, hmon 2 2, hc3, C_mul_monomial, mul_one]
  have hinj : ∀ u v : ℕ, pairExp a b = pairExp u v ↔ (a, b) = (u, v) := fun u v ↦ by
    refine ⟨fun h ↦ Prod.ext ?_ ?_, fun h ↦ by cases h; rfl⟩
    · simpa [pairExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    · simpa [pairExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  have hadd (p q : MvPolynomial (Fin 2) ℝ) :
      (p + q).coeff (pairExp a b) = p.coeff (pairExp a b) + q.coeff (pairExp a b) := by simp
  rw [motzkinSextic_def, hmon 4 2, hmon 2 4, h3]
  conv_lhs => enter [1, 1, 1]; rw [h1]
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, hadd, hadd]
  simp only [coeff_monomial, hinj, Prod.mk.injEq]
  split_ifs <;> norm_num <;> omega

private lemma motzkinSextic_totalDegree_eq : motzkinSextic.totalDegree = 6 := by
  refine le_antisymm ?_ ?_
  · rw [motzkinSextic_def]
    have hterm (u v : ℕ) (hu : u + v ≤ 6) :
        ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ u * X 1 ^ v).totalDegree ≤ 6 :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_pow _ _)
        (totalDegree_pow _ _)).trans (by simp [totalDegree_X]; omega))
    have hc3 : (3 : MvPolynomial (Fin 2) ℝ) = C 3 := (map_ofNat C 3).symm
    have h3 : ((3 : MvPolynomial (Fin 2) ℝ) * X 0 ^ 2 * X 1 ^ 2).totalDegree ≤ 6 := by
      rw [mul_assoc, hc3]
      exact (totalDegree_mul _ _).trans (by simp [hterm 2 2 (by omega)])
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (by simp) (hterm 4 2 (by omega))))
      (hterm 2 4 (by omega)))) h3)
  · have hm : pairExp 4 2 ∈ motzkinSextic.support := by
      rw [mem_support_iff, motzkinSextic_coeff_pairExp]; norm_num
    have hle := MvPolynomial.le_totalDegree hm
    have hd : ((pairExp 4 2).sum fun _ e ↦ e) = 6 := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; simp [pairExp]
    omega

private lemma motzkinSextic_sub_C_not_isSumSq (γ : ℝ) : ¬ IsSumSq (motzkinSextic - C γ) := by
  intro hs
  have hdeg_sub : (motzkinSextic - C γ).totalDegree ≤ 2 * 3 :=
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (by rw [motzkinSextic_totalDegree_eq])
  obtain ⟨m, h, hdeg, heq⟩ := isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hs hdeg_sub
  have hsupp_deg : ∀ j, ∀ β : Fin 2 →₀ ℕ, 3 < β 0 + β 1 → (h j).coeff β = 0 := fun j β hgt ↦ by
    by_contra hne
    have hle : ((β.sum fun _ e ↦ e) : ℕ) ≤ 3 :=
      (MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)).trans (hdeg j)
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle; omega
  have hmc : ∀ a b : ℕ, (a, b) ≠ (0, 0) →
      (∑ j, h j ^ 2).coeff (pairExp a b) = motzkinSextic.coeff (pairExp a b) := fun a b hne ↦ by
    rw [← heq, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C]
    have h0 : pairExp a b ≠ 0 := fun hz ↦ hne <| Prod.ext
      (by simpa [pairExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hz)
      (by simpa [pairExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hz)
    simp [h0]
  have hkill (a b : ℕ) (hne0 : (2 * a, 2 * b) ≠ (0, 0))
      (hmotz : motzkinSextic.coeff (pairExp (2 * a) (2 * b)) = 0)
      (honly : ∀ j, ∀ p ∈ Finset.antidiagonal (pairExp a b + pairExp a b),
        p ≠ (pairExp a b, pairExp a b) → (h j).coeff p.1 = 0 ∨ (h j).coeff p.2 = 0) :
      ∀ j, (h j).coeff (pairExp a b) = 0 := by
    have h2 : pairExp a b + pairExp a b = pairExp (2 * a) (2 * b) := by
      ext i; fin_cases i <;> simp [pairExp, two_mul]
    have hc : ∑ j, ((h j).coeff (pairExp a b)) ^ 2 = 0 := by
      rw [← sum_sq_coeff_double_eq h (pairExp a b) honly, h2, hmc _ _ hne0, hmotz]
    exact fun j ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hc j (Finset.mem_univ j))
  have hp_coords {a b : ℕ} {p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)}
      (hp : p ∈ Finset.antidiagonal (pairExp a b + pairExp a b)) :
      p.1 0 + p.2 0 = 2 * a ∧ p.1 1 + p.2 1 = 2 * b := by
    rw [Finset.mem_antidiagonal] at hp
    exact ⟨by simpa [pairExp, two_mul] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hp,
      by simpa [pairExp, two_mul] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hp⟩
  have hne_pair {a b : ℕ} {p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)}
      (hne : p ≠ (pairExp a b, pairExp a b))
      (h1 : p.1 0 = a ∧ p.1 1 = b) (h2 : p.2 0 = a ∧ p.2 1 = b) : False :=
    hne (Prod.ext (by rw [eq_pairExp p.1, h1.1, h1.2]) (by rw [eq_pairExp p.2, h2.1, h2.2]))
  have hmc0 (a b : ℕ) (h : motzkinSextic.coeff (pairExp (2 * a) (2 * b)) = 0 := by
      rw [motzkinSextic_coeff_pairExp]; norm_num) := h
  have h30 := hkill 3 0 (by decide) (hmc0 3 0) fun j p hp hne ↦ by
    obtain ⟨s0, s1⟩ := hp_coords hp
    by_cases hd1 : 3 < p.1 0 + p.1 1; · exact Or.inl (hsupp_deg j p.1 hd1)
    by_cases hd2 : 3 < p.2 0 + p.2 1; · exact Or.inr (hsupp_deg j p.2 hd2)
    exact False.elim (hne_pair hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have h03 := hkill 0 3 (by decide) (hmc0 0 3) fun j p hp hne ↦ by
    obtain ⟨s0, s1⟩ := hp_coords hp
    by_cases hd1 : 3 < p.1 0 + p.1 1; · exact Or.inl (hsupp_deg j p.1 hd1)
    by_cases hd2 : 3 < p.2 0 + p.2 1; · exact Or.inr (hsupp_deg j p.2 hd2)
    exact False.elim (hne_pair hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have h20 := hkill 2 0 (by decide) (hmc0 2 0) fun j p hp hne ↦ by
    obtain ⟨s0, s1⟩ := hp_coords hp
    by_cases hd1 : 3 < p.1 0 + p.1 1; · exact Or.inl (hsupp_deg j p.1 hd1)
    by_cases hd2 : 3 < p.2 0 + p.2 1; · exact Or.inr (hsupp_deg j p.2 hd2)
    by_cases hp1 : p.1 0 = 3
    · rw [eq_pairExp p.1, hp1, show p.1 1 = 0 by omega]; exact Or.inl (h30 j)
    by_cases hp2 : p.2 0 = 3
    · rw [eq_pairExp p.2, hp2, show p.2 1 = 0 by omega]; exact Or.inr (h30 j)
    exact False.elim (hne_pair hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have h02 := hkill 0 2 (by decide) (hmc0 0 2) fun j p hp hne ↦ by
    obtain ⟨s0, s1⟩ := hp_coords hp
    by_cases hd1 : 3 < p.1 0 + p.1 1; · exact Or.inl (hsupp_deg j p.1 hd1)
    by_cases hd2 : 3 < p.2 0 + p.2 1; · exact Or.inr (hsupp_deg j p.2 hd2)
    by_cases hp1 : p.1 1 = 3
    · rw [eq_pairExp p.1, show p.1 0 = 0 by omega, hp1]; exact Or.inl (h03 j)
    by_cases hp2 : p.2 1 = 3
    · rw [eq_pairExp p.2, show p.2 0 = 0 by omega, hp2]; exact Or.inr (h03 j)
    exact False.elim (hne_pair hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have h10 := hkill 1 0 (by decide) (hmc0 1 0) fun j p hp hne ↦ by
    obtain ⟨s0, s1⟩ := hp_coords hp
    by_cases hp1 : p.1 0 = 2
    · rw [eq_pairExp p.1, hp1, show p.1 1 = 0 by omega]; exact Or.inl (h20 j)
    by_cases hp2 : p.2 0 = 2
    · rw [eq_pairExp p.2, hp2, show p.2 1 = 0 by omega]; exact Or.inr (h20 j)
    exact False.elim (hne_pair hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have h01 := hkill 0 1 (by decide) (hmc0 0 1) fun j p hp hne ↦ by
    obtain ⟨s0, s1⟩ := hp_coords hp
    by_cases hp1 : p.1 1 = 2
    · rw [eq_pairExp p.1, show p.1 0 = 0 by omega, hp1]; exact Or.inl (h02 j)
    by_cases hp2 : p.2 1 = 2
    · rw [eq_pairExp p.2, show p.2 0 = 0 by omega, hp2]; exact Or.inr (h02 j)
    exact False.elim (hne_pair hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have hc22 := sum_sq_coeff_double_eq h (pairExp 1 1) fun j p hp hne ↦ by
    obtain ⟨s0, s1⟩ := hp_coords hp
    by_cases hd1 : 3 < p.1 0 + p.1 1; · exact Or.inl (hsupp_deg j p.1 hd1)
    by_cases hd2 : 3 < p.2 0 + p.2 1; · exact Or.inr (hsupp_deg j p.2 hd2)
    have hcases : (p.1 0 = 2 ∧ p.1 1 = 0) ∨ (p.2 0 = 2 ∧ p.2 1 = 0) ∨
        (p.1 0 = 0 ∧ p.1 1 = 2) ∨ (p.2 0 = 0 ∧ p.2 1 = 2) ∨
        (p.1 0 = 1 ∧ p.1 1 = 0) ∨ (p.2 0 = 1 ∧ p.2 1 = 0) ∨
        (p.1 0 = 0 ∧ p.1 1 = 1) ∨ (p.2 0 = 0 ∧ p.2 1 = 1) := by
      by_contra! hall
      exact hne_pair hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    rcases hcases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rw [eq_pairExp p.1, a, b]; exact Or.inl (h20 j)
    · rw [eq_pairExp p.2, a, b]; exact Or.inr (h20 j)
    · rw [eq_pairExp p.1, a, b]; exact Or.inl (h02 j)
    · rw [eq_pairExp p.2, a, b]; exact Or.inr (h02 j)
    · rw [eq_pairExp p.1, a, b]; exact Or.inl (h10 j)
    · rw [eq_pairExp p.2, a, b]; exact Or.inr (h10 j)
    · rw [eq_pairExp p.1, a, b]; exact Or.inl (h01 j)
    · rw [eq_pairExp p.2, a, b]; exact Or.inr (h01 j)
  have h22_eq : pairExp 1 1 + pairExp 1 1 = pairExp 2 2 := by
    ext i; fin_cases i <;> simp [pairExp]
  rw [h22_eq, hmc 2 2 (by decide), motzkinSextic_coeff_pairExp] at hc22
  have hnn : 0 ≤ ∑ j, ((h j).coeff (pairExp 1 1)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  norm_num at hc22
  linarith

/-- **Non-Archimedean Sharpness Benchmark (Motzkin's Polynomial)**: `motzkinProblem` has nonempty
feasible set `Set.univ`, global minimizer `![1, 1]` with `popInf = 0`, yet fails `IsArchimedean`,
has `lasserreOptVal κ = ⊥` at every order `κ ≥ motzkinProblem.minOrder`, and fails asymptotic
convergence `Tendsto motzkinProblem.lasserreOptVal atTop (𝓝 motzkinProblem.popInf)`. -/
theorem lasserreOptVal_motzkinProblem_not_tendsto :
    motzkinProblem.popFeasibleSet.Nonempty ∧
      motzkinProblem.IsGlobalMinimizer ![1, 1] ∧
      motzkinProblem.popInf = (0 : EReal) ∧
      (∀ κ : ℕ, motzkinProblem.minOrder ≤ κ → motzkinProblem.lasserreOptVal κ = ⊥) ∧
      ¬ Filter.Tendsto motzkinProblem.lasserreOptVal Filter.atTop (𝓝 motzkinProblem.popInf) := by
  have hfeas_univ : motzkinProblem.popFeasibleSet = Set.univ := by
    ext x; simp [motzkinProblem_def]
  have hev11 : eval (![1, 1] : Fin 2 → ℝ) motzkinSextic = 0 := by
    simp only [motzkinSextic_def, map_sub, map_add, map_one, map_mul, map_ofNat, eval_pow, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hgmin : motzkinProblem.IsGlobalMinimizer ![1, 1] := by
    refine ⟨by simp [hfeas_univ], fun x _ ↦ ?_⟩
    rw [motzkinProblem_def, hev11]
    simp only [motzkinSextic_def, map_sub, map_add, map_one, map_mul, map_ofNat, eval_pow, eval_X]
    have hid : (1 + x 0 ^ 2) * (1 + x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 - 3 * x 0 ^ 2 * x 1 ^ 2) =
        (1 - x 0 ^ 2 * x 1 ^ 2) ^ 2 + x 0 ^ 2 * (1 - x 1 ^ 2) ^ 2 +
          x 0 ^ 2 * x 1 ^ 2 * (x 0 ^ 2 - 1) ^ 2 := by ring
    exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) (by positivity)
  have hopt : motzkinProblem.popInf = (0 : EReal) := by
    rw [(motzkinProblem.isGlobalMinimizer_iff_popInf_eq.mp hgmin).2, motzkinProblem_def, hev11]
    rfl
  have hbot : ∀ κ : ℕ, motzkinProblem.minOrder ≤ κ → motzkinProblem.lasserreOptVal κ = ⊥ := by
    intro κ hκ
    classical
    let Idx2 := BoundedDegreeIndex (Fin 2) (2 * κ)
    let Sκ : Set (Idx2 → ℝ) := {c | ∃ p : MvPolynomial (Fin 2) ℝ,
      IsBoundedDegreeSOS κ p ∧ ∀ α, p.coeff α.val = c α}
    have hS_conv : Convex ℝ Sκ := by
      rintro c₁ ⟨p₁, hp₁, hc₁⟩ c₂ ⟨p₂, hp₂, hc₂⟩ a b ha hb _
      exact ⟨a • p₁ + b • p₂, (hp₁.smul ha).add (hp₂.smul hb), fun α ↦ by simp [hc₁ α, hc₂ α]⟩
    refine eq_bot_iff.mpr (le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_)
    obtain ⟨γ, -, hγz⟩ := EReal.exists_between_coe_real hz
    let target : Idx2 → ℝ := fun α ↦ (motzkinSextic - C γ).coeff α.val
    have hdeg_motz : motzkinSextic.totalDegree ≤ 2 * κ := by
      simpa [motzkinProblem_def] using motzkinProblem.obj_totalDegree_le_two_mul hκ
    have hnot_mem : target ∉ Sκ := by
      rintro ⟨p, hp, hc⟩
      have hp_eq : p = motzkinSextic - C γ := by
        ext m
        by_cases hm : m.degree ≤ 2 * κ
        · exact hc ⟨m, hm⟩
        · have hp0 : p.coeff m = 0 := by
            by_contra hne
            exact hm ((MvPolynomial.le_totalDegree
              (mem_support_iff.mpr hne)).trans hp.totalDegree_le)
          have hm0 : (motzkinSextic - C γ).coeff m = 0 := by
            by_contra hne
            exact hm ((MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)).trans
              ((MvPolynomial.totalDegree_sub_C_le _ _).trans hdeg_motz))
          rw [hp0, hm0]
      exact motzkinSextic_sub_C_not_isSumSq γ (hp_eq ▸ hp.isSumSq)
    obtain ⟨f, u, hfu, huS⟩ :=
      geometric_hahn_banach_point_closed hS_conv (isClosed_sosCoeffSet κ) hnot_mem
    have hu_neg : u < 0 := by
      simpa using huS 0 ⟨0, isBoundedDegreeSOS_zero κ, fun _ ↦ by simp⟩
    have hf_nonneg : ∀ c ∈ Sκ, 0 ≤ f c := by
      intro c hc
      by_contra! hneg
      let t : ℝ := (|u| + 1) / (-f c)
      have ht : 0 < t := div_pos (by positivity) (by linarith)
      obtain ⟨p, hp, hpc⟩ := hc
      have hgt := huS (t • c) ⟨t • p, hp.smul ht.le, fun α ↦ by simp [hpc α]⟩
      have hft : f (t • c) = -(|u| + 1) := by
        rw [map_smul, smul_eq_mul]
        calc t * f c = -((|u| + 1) / (-f c) * (-f c)) := by ring
          _ = -(|u| + 1) := by rw [div_mul_cancel₀ _ (by linarith)]
      rw [hft] at hgt
      linarith [le_abs_self (-u), abs_neg u]
    let zVec : Idx2 → ℝ := fun α ↦ f (Pi.single α 1)
    have hL_eq : ∀ p : MvPolynomial (Fin 2) ℝ,
        truncatedRieszMap κ zVec p = f (fun α ↦ p.coeff α.val) := fun p ↦ by
      have hdecomp : (fun α : Idx2 ↦ p.coeff α.val) =
          ∑ α : Idx2, p.coeff α.val • Pi.single α 1 := by
        ext β; simp [Finset.sum_apply, Pi.single_apply]
      rw [truncatedRieszMap_apply, hdecomp, map_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]
    have hz_psd : (momentMatrix κ (truncatedRieszMap κ zVec)).PosSemidef := by
      rw [posSemidef_momentMatrix_iff]
      exact fun p hp ↦ by rw [hL_eq p]; exact hf_nonneg _ ⟨p, hp, fun _ ↦ rfl⟩
    have hz0_nn : 0 ≤ zVec ⟨0, by simp⟩ := by
      simpa [truncatedRieszMap_one] using
        posSemidef_momentMatrix_iff.mp hz_psd 1 (isBoundedDegreeSOS_one κ)
    have htarget_lt : truncatedRieszMap κ zVec (motzkinSextic - C γ) < 0 := by
      rw [hL_eq]; exact hfu.trans hu_neg
    have hlin_comb : ∀ (a : ℝ) (v w : Idx2 → ℝ),
        truncatedRieszMap κ (v + a • w) =
          truncatedRieszMap κ v + a • truncatedRieszMap κ w := fun a v w ↦ by
      refine LinearMap.ext fun p ↦ ?_
      rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, truncatedRieszMap_apply,
        truncatedRieszMap_apply, truncatedRieszMap_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rcases eq_or_lt_of_le hz0_nn with hz0 | hz0_pos
    · have hz_motz : truncatedRieszMap κ zVec motzkinSextic < 0 := by
        rw [MvPolynomial.C_eq_smul_one, map_sub, map_smul, smul_eq_mul, truncatedRieszMap_one,
          ← hz0, mul_zero, sub_zero] at htarget_lt
        exact htarget_lt
      let R : ℝ := (|γ| + 1) / (-truncatedRieszMap κ zVec motzkinSextic)
      have hR : 0 < R := div_pos (by positivity) (by linarith)
      let y : Idx2 → ℝ := pointEvalMoments κ ![1, 1] + R • zVec
      have hy_feas : motzkinProblem.IsLasserreMomentFeasible κ y := by
        refine ⟨by simp [y, pointEvalMoments_apply, ← hz0], ?_, fun i ↦ i.elim, fun j ↦ j.elim⟩
        rw [hlin_comb, momentMatrix_add, momentMatrix_smul,
          momentMatrix_pointEvalMoments_eq_pointEvalMatrix]
        exact (posSemidef_pointEvalMatrix κ ![1, 1]).add (hz_psd.smul hR.le)
      have hy_obj : motzkinProblem.lasserreObjective κ y ≤ γ := by
        rw [SemialgebraicPOP.lasserreObjective_apply, motzkinProblem_def, hlin_comb,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          truncatedRieszMap_pointEvalMoments_eq_eval ![1, 1] hdeg_motz, hev11, zero_add]
        have hmul : R * truncatedRieszMap κ zVec motzkinSextic = -(|γ| + 1) := by
          calc R * truncatedRieszMap κ zVec motzkinSextic
              = -((|γ| + 1) / (-truncatedRieszMap κ zVec motzkinSextic) *
                  (-truncatedRieszMap κ zVec motzkinSextic)) := by ring
            _ = -(|γ| + 1) := by rw [div_mul_cancel₀ _ (by linarith)]
        rw [hmul]
        linarith [le_abs_self (-γ), abs_neg γ]
      exact (motzkinProblem.lasserreOptVal_le_lasserreObjective hy_feas).trans
        ((EReal.coe_le_coe_iff.mpr hy_obj).trans hγz.le)
    · let y : Idx2 → ℝ := (zVec ⟨0, by simp⟩)⁻¹ • zVec
      have hy_lin : truncatedRieszMap κ y = (zVec ⟨0, by simp⟩)⁻¹ • truncatedRieszMap κ zVec := by
        refine LinearMap.ext fun p ↦ ?_
        rw [LinearMap.smul_apply, smul_eq_mul, truncatedRieszMap_apply, truncatedRieszMap_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [y, Pi.smul_apply, smul_eq_mul]
        ring
      have hy_feas : motzkinProblem.IsLasserreMomentFeasible κ y := by
        refine ⟨by simp [y, inv_mul_cancel₀ hz0_pos.ne'], ?_, fun i ↦ i.elim, fun j ↦ j.elim⟩
        rw [hy_lin, momentMatrix_smul]
        exact hz_psd.smul (inv_nonneg.mpr hz0_pos.le)
      have hy_obj : motzkinProblem.lasserreObjective κ y ≤ γ := by
        have hneg_prod := mul_neg_of_pos_of_neg (inv_pos.mpr hz0_pos) htarget_lt
        rw [MvPolynomial.C_eq_smul_one, map_sub, map_smul, smul_eq_mul, truncatedRieszMap_one,
          mul_sub] at hneg_prod
        have hcancel : (zVec ⟨0, by simp⟩)⁻¹ * (γ * zVec ⟨0, by simp⟩) = γ := by
          calc (zVec ⟨0, by simp⟩)⁻¹ * (γ * zVec ⟨0, by simp⟩)
              = γ * ((zVec ⟨0, by simp⟩)⁻¹ * zVec ⟨0, by simp⟩) := by ring
            _ = γ := by rw [inv_mul_cancel₀ hz0_pos.ne', mul_one]
        rw [hcancel] at hneg_prod
        rw [SemialgebraicPOP.lasserreObjective_apply, motzkinProblem_def, hy_lin,
          LinearMap.smul_apply, smul_eq_mul]
        linarith
      exact (motzkinProblem.lasserreOptVal_le_lasserreObjective hy_feas).trans
        ((EReal.coe_le_coe_iff.mpr hy_obj).trans hγz.le)
  refine ⟨⟨![1, 1], hgmin.1⟩, hgmin, hopt, hbot, fun htend ↦ ?_⟩
  rw [hopt, tendsto_order] at htend
  have hev := (htend.1 ((-1 : ℝ) : EReal) (EReal.coe_lt_coe_iff.mpr (by norm_num))).and
    (Filter.eventually_ge_atTop motzkinProblem.minOrder)
  obtain ⟨κ, hlt, hκ⟩ := hev.exists
  rw [hbot κ hκ] at hlt
  exact not_lt_bot hlt

end Benchmarks

end Optimization.SumOfSquares
