module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Combination

/-!
# Two-Stage Stochastic Linear Programming with Fixed Recourse

This module develops the duality, convexity, finite-scenario expectation, Jensen lower-bound, and
Birge–Louveaux value-of-information and value-of-the-stochastic-solution theory for two-stage
stochastic linear programs with fixed recourse over `ℝ`:

1. **Fixed-recourse value function and relatively complete recourse**: the second-stage optimal
   value function `Optimization.recourseValue` minimizing `a ⬝ᵥ v` subject to
   `LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v`, together with
   `Optimization.HasRelativelyCompleteRecourse` on first-stage and right-hand-side sets `(X, R)`.
2. **Second-stage LP strong duality and attainment**: dual feasibility of `0` under nonnegative
   recourse costs (`Optimization.isIneqDualFeasible_zero_of_nonneg`), primal and dual attainment of
   `recourseValue`, the dual `sSup` representation (`Optimization.recourseValue_eq_sSup_dual`),
   primal upper and dual lower bounds, and nonnegativity (`Optimization.recourseValue_nonneg`).
3. **Right-hand-side monotonicity and joint convexity**: coordinatewise monotonicity in `r`
   (`Optimization.recourseValue_mono_rhs`), conic combination preservation of primal feasibility
   (`Optimization.isIneqPrimalFeasible_combo`), joint convexity of
   `(x, r) ↦ recourseValue W T a x r` (`Optimization.convexOn_recourseValue_prod`), and separate
   convexity in `x` and `r` (`Optimization.convexOn_recourseValue_fst`,
   `Optimization.convexOn_recourseValue_snd`).
4. **Finite-scenario expectations, Jensen's inequality, and Birge–Louveaux values**: expected
   right-hand side (`Optimization.expectedRhs`, bridged to `Optimization.scenarioExpectation`),
   expected recourse (`Optimization.expectedRecourse`, bridged to `Optimization.recourseObjective`),
   two-stage objective (`Optimization.twoStageObj`, bridged to `Optimization.twoStageObjective`),
   Jensen's inequality (`Optimization.recourseValue_expectedRhs_le`), the Birge–Louveaux quantities
   `Optimization.evpVal`, `Optimization.fixedRecourseWaitAndSeeVal`,
   `Optimization.recourseProblemVal`, and `Optimization.fixedRecourseEevVal` satisfying
   `EV ≤ WS ≤ RP ≤ EEV`, and a concrete two-scenario `Fin 2` witness where `EV < WS < RP < EEV` and
   strict Jensen hold simultaneously (`Optimization.exists_fin_two_strict_jensen_and_vss`).

## Main declarations

- **Fixed-recourse definitions**: `Optimization.recourseValue`, `Optimization.recourseValue_def`,
  `Optimization.HasRelativelyCompleteRecourse`, `Optimization.hasRelativelyCompleteRecourse_def`,
  `Optimization.hasRelativelyCompleteRecourse_iff`,
  `Optimization.HasRelativelyCompleteRecourse.exists_isIneqPrimalFeasible`.
- **Recourse attainment & strong duality**: `Optimization.isIneqDualFeasible_zero_of_nonneg`,
  `Optimization.isIneqPrimalOptimal_dotProduct_eq_recourseValue`,
  `Optimization.exists_isIneqPrimalOptimal_recourseValue`,
  `Optimization.exists_isIneqDualOptimal_recourseValue`,
  `Optimization.recourseValue_eq_sSup_dual`, `Optimization.recourseValue_le_dotProduct`,
  `Optimization.dotProduct_le_recourseValue`, `Optimization.recourseValue_nonneg`.
- **Monotonicity & convexity**: `Optimization.isIneqPrimalFeasible_mono_rhs`,
  `Optimization.recourseValue_mono_rhs`, `Optimization.isIneqPrimalFeasible_combo`,
  `Optimization.convexOn_recourseValue_prod`, `Optimization.convexOn_recourseValue_fst`,
  `Optimization.convexOn_recourseValue_snd`.
- **Expectations, Jensen & Birge–Louveaux hierarchy**: `Optimization.expectedRhs`,
  `Optimization.expectedRhs_def`, `Optimization.expectedRhs_eq_scenarioExpectation`,
  `Optimization.expectedRhs_apply`, `Optimization.expectedRecourse`,
  `Optimization.expectedRecourse_def`, `Optimization.expectedRecourse_eq_recourseObjective`,
  `Optimization.convexOn_expectedRecourse`, `Optimization.twoStageObj`,
  `Optimization.twoStageObj_def`, `Optimization.twoStageObj_eq_twoStageObjective`,
  `Optimization.twoStageObj_eq_sum`, `Optimization.convexOn_twoStageObj`,
  `Optimization.isIneqPrimalFeasible_expectedRhs`,
  `Optimization.exists_isIneqPrimalFeasible_expectedRhs`,
  `Optimization.recourseValue_expectedRhs_le`, `Optimization.evpVal`, `Optimization.evpVal_def`,
  `Optimization.evpVal_eq_of_isMinOn`, `Optimization.fixedRecourseWaitAndSeeVal`,
  `Optimization.fixedRecourseWaitAndSeeVal_def`,
  `Optimization.fixedRecourseWaitAndSeeVal_eq_waitAndSeeWithCostVal`,
  `Optimization.recourseProblemVal`, `Optimization.recourseProblemVal_def`,
  `Optimization.recourseProblemVal_eq_of_isMinOn`, `Optimization.fixedRecourseEevVal`,
  `Optimization.fixedRecourseEevVal_def`, `Optimization.evpVal_le_fixedRecourseWaitAndSeeVal`,
  `Optimization.evpVal_le_recourseProblemVal`,
  `Optimization.fixedRecourseWaitAndSeeVal_le_recourseProblemVal`,
  `Optimization.recourseProblemVal_le_fixedRecourseEevVal`.
- **Non-vacuity & strict-gap witnesses**: `Optimization.exists_fin_two_strict_jensen_and_vss`,
  `Optimization.exists_not_hasRelativelyCompleteRecourse_fin1`.

## References

* Yannick Werner, Juan Miguel Morales, Salvador Pineda, Line Roald, Sonja Wogrin, *Scenario
  Reduction for Two-Stage Stochastic Mixed-Integer Programs*, arXiv:2607.11593 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization

/-! ### 1. Fixed-recourse value function and relatively complete recourse -/

section RecourseDefs

variable {m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Second-stage fixed-recourse optimal value function
`Q(x, r) = inf {a ⬝ᵥ v | W *ᵥ v ≥ r - T *ᵥ x, v ≥ 0}` of a two-stage linear program over `ℝ` with
recourse matrix `W`, technology matrix `T`, and second-stage cost vector `a`. -/
@[expose]
noncomputable def recourseValue (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (x : n₁ → ℝ) (r : m₂ → ℝ) : ℝ :=
  sInf ((a ⬝ᵥ ·) '' {v : n₂ → ℝ | LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v})

/-- Definitional equation for `Optimization.recourseValue`. -/
theorem recourseValue_def (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (x : n₁ → ℝ) (r : m₂ → ℝ) :
    recourseValue W T a x r =
      sInf ((a ⬝ᵥ ·) ''
        {v : n₂ → ℝ | LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v}) :=
  rfl

/-- A two-stage linear program has **relatively complete recourse** on first-stage set `X` and
right-hand-side support `R` if the second-stage inequality-form LP with right-hand side
`r - T *ᵥ x` is primal feasible for every `x ∈ X` and `r ∈ R`. -/
@[expose]
def HasRelativelyCompleteRecourse (X : Set (n₁ → ℝ)) (R : Set (m₂ → ℝ))
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) : Prop :=
  ∀ x ∈ X, ∀ r ∈ R, ∃ v : n₂ → ℝ, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v

/-- Definitional equation for `Optimization.HasRelativelyCompleteRecourse`. -/
theorem hasRelativelyCompleteRecourse_def (X : Set (n₁ → ℝ)) (R : Set (m₂ → ℝ))
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) :
    HasRelativelyCompleteRecourse X R W T =
      (∀ x ∈ X, ∀ r ∈ R, ∃ v : n₂ → ℝ,
        LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v) :=
  rfl

/-- Characterization of `Optimization.HasRelativelyCompleteRecourse`. -/
theorem hasRelativelyCompleteRecourse_iff {X : Set (n₁ → ℝ)} {R : Set (m₂ → ℝ)}
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} :
    HasRelativelyCompleteRecourse X R W T ↔
      ∀ x ∈ X, ∀ r ∈ R, ∃ v : n₂ → ℝ,
        LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v :=
  Iff.rfl

/-- Under `HasRelativelyCompleteRecourse X R W T`, every `x ∈ X` and `r ∈ R` admit a primal
feasible second-stage recourse vector. -/
theorem HasRelativelyCompleteRecourse.exists_isIneqPrimalFeasible
    {X : Set (n₁ → ℝ)} {R : Set (m₂ → ℝ)} {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ}
    (h : HasRelativelyCompleteRecourse X R W T) {x : n₁ → ℝ} (hx : x ∈ X)
    {r : m₂ → ℝ} (hr : r ∈ R) :
    ∃ v : n₂ → ℝ, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v :=
  h x hx r hr

end RecourseDefs

/-! ### 2. Second-stage LP attainment, bounds, and strong duality -/

section ZeroDualFeasible

variable {m₂ n₂ R : Type*} [Fintype m₂] [CommSemiring R] [PartialOrder R]

/-- When all second-stage cost entries satisfy `0 ≤ a j`, the zero multiplier `0 : m₂ → R` is
inequality-form dual feasible for `(W, a)`. -/
theorem isIneqDualFeasible_zero_of_nonneg {W : Matrix m₂ n₂ R} {a : n₂ → R}
    (ha : ∀ j, 0 ≤ a j) : LinearProgramming.IsIneqDualFeasible W a 0 := by
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun j ↦ ?_, fun _ ↦ le_rfl⟩
  rw [Matrix.mulVec_zero, Pi.zero_apply]
  exact ha j

end ZeroDualFeasible

section RecoursePrimalOnly

variable {m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Every second-stage inequality-form primal optimal vector `v` attains `recourseValue W T a x r`.
-/
theorem isIneqPrimalOptimal_dotProduct_eq_recourseValue
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a v : n₂ → ℝ} {x : n₁ → ℝ} {r : m₂ → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal W (r - T *ᵥ x) a v) :
    a ⬝ᵥ v = recourseValue W T a x r := by
  rw [recourseValue_def]
  exact hv.dotProduct_eq_sInf

/-- Under primal feasibility of the second-stage LP and coordinatewise nonnegativity of the
recourse costs `a`, the recourse value `recourseValue W T a x r` is nonnegative. -/
theorem recourseValue_nonneg {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {x : n₁ → ℝ} {r : m₂ → ℝ}
    (hP : ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (ha : ∀ j, 0 ≤ a j) :
    0 ≤ recourseValue W T a x r := by
  rw [recourseValue_def]
  obtain ⟨v₀, hv₀⟩ := hP
  refine le_csInf ⟨a ⬝ᵥ v₀, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hv.nonneg j)

end RecoursePrimalOnly

section RecourseDuality

variable {m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₁] [Fintype n₂]

/-- **Second-stage primal attainment**: whenever the second-stage recourse LP at `(x, r)` is primal
feasible and dual feasible, there exists an inequality-form primal optimal recourse vector `v`
attaining `a ⬝ᵥ v = recourseValue W T a x r`. -/
theorem exists_isIneqPrimalOptimal_recourseValue
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ} {x : n₁ → ℝ} {r : m₂ → ℝ}
    (hP : ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    ∃ v, LinearProgramming.IsIneqPrimalOptimal W (r - T *ᵥ x) a v ∧
      a ⬝ᵥ v = recourseValue W T a x r := by
  obtain ⟨v, _, hv, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  exact ⟨v, hv, isIneqPrimalOptimal_dotProduct_eq_recourseValue hv⟩

/-- **Second-stage dual attainment**: whenever the second-stage recourse LP at `(x, r)` is primal
feasible and dual feasible, there exists an inequality-form dual optimal multiplier `y` attaining
`(r - T *ᵥ x) ⬝ᵥ y = recourseValue W T a x r`. -/
theorem exists_isIneqDualOptimal_recourseValue
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ} {x : n₁ → ℝ} {r : m₂ → ℝ}
    (hP : ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    ∃ y, LinearProgramming.IsIneqDualOptimal W (r - T *ᵥ x) a y ∧
      (r - T *ᵥ x) ⬝ᵥ y = recourseValue W T a x r := by
  obtain ⟨v, y, hv, hy, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  exact ⟨y, hy, hEq.symm.trans (isIneqPrimalOptimal_dotProduct_eq_recourseValue hv)⟩

/-- **Dual supremum representation of `recourseValue`**: when the second-stage LP at `(x, r)` is
both primal feasible and dual feasible, `recourseValue W T a x r` equals the supremum of the dual
objective `(r - T *ᵥ x) ⬝ᵥ y` over `{y | IsIneqDualFeasible W a y}`. -/
theorem recourseValue_eq_sSup_dual
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ} {x : n₁ → ℝ} {r : m₂ → ℝ}
    (hP : ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    recourseValue W T a x r =
      sSup (((r - T *ᵥ x) ⬝ᵥ ·) '' {y : m₂ → ℝ | LinearProgramming.IsIneqDualFeasible W a y}) := by
  rw [recourseValue_def]
  exact LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible hP hD

/-- Under dual feasibility of `(W, a)`, every primal feasible second-stage vector `v` at `(x, r)`
upper-bounds `recourseValue W T a x r`. -/
theorem recourseValue_le_dotProduct
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a v : n₂ → ℝ} {x : n₁ → ℝ} {r : m₂ → ℝ}
    (hv : LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    recourseValue W T a x r ≤ a ⬝ᵥ v := by
  rw [recourseValue_def]
  obtain ⟨y, hy⟩ := hD
  refine csInf_le ⟨(r - T *ᵥ x) ⬝ᵥ y, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨v', hv', rfl⟩
  exact LinearProgramming.ineq_weak_duality hv' hy

/-- Under primal feasibility at `(x, r)`, every dual feasible multiplier `y` yields an affine
lower bound `(r - T *ᵥ x) ⬝ᵥ y ≤ recourseValue W T a x r`. -/
theorem dotProduct_le_recourseValue
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ} {x : n₁ → ℝ} {r y : m₂ → ℝ}
    (hP : ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (hy : LinearProgramming.IsIneqDualFeasible W a y) :
    (r - T *ᵥ x) ⬝ᵥ y ≤ recourseValue W T a x r := by
  rw [recourseValue_def]
  obtain ⟨v₀, hv₀⟩ := hP
  refine le_csInf ⟨a ⬝ᵥ v₀, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact LinearProgramming.ineq_weak_duality hv hy

end RecourseDuality

/-! ### 3. Right-hand-side monotonicity and joint convexity -/

section RecourseCombo

variable {m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Decreasing the right-hand side from `r₂` to `r₁ ≤ r₂` preserves second-stage inequality-form
primal feasibility at `x`. -/
theorem isIneqPrimalFeasible_mono_rhs
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {x : n₁ → ℝ} {r₁ r₂ : m₂ → ℝ} {v : n₂ → ℝ}
    (hr : r₁ ≤ r₂) (hv : LinearProgramming.IsIneqPrimalFeasible W (r₂ - T *ᵥ x) v) :
    LinearProgramming.IsIneqPrimalFeasible W (r₁ - T *ᵥ x) v := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  exact ⟨fun k ↦ (sub_le_sub_right (hr k) _).trans (hv.le_mulVec k), hv.nonneg⟩

/-- Any nonnegative linear combination `c₁ • v₁ + c₂ • v₂` (`0 ≤ c₁`, `0 ≤ c₂`) of primal feasible
recourse vectors at `(x₁, r₁)` and `(x₂, r₂)` is primal feasible at
`(c₁ • x₁ + c₂ • x₂, c₁ • r₁ + c₂ • r₂)` (including every convex combination with `c₁ + c₂ = 1`). -/
theorem isIneqPrimalFeasible_combo
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ}
    {x₁ x₂ : n₁ → ℝ} {r₁ r₂ : m₂ → ℝ} {v₁ v₂ : n₂ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hv₁ : LinearProgramming.IsIneqPrimalFeasible W (r₁ - T *ᵥ x₁) v₁)
    (hv₂ : LinearProgramming.IsIneqPrimalFeasible W (r₂ - T *ᵥ x₂) v₂) :
    LinearProgramming.IsIneqPrimalFeasible W
      ((c₁ • r₁ + c₂ • r₂) - T *ᵥ (c₁ • x₁ + c₂ • x₂)) (c₁ • v₁ + c₂ • v₂) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  refine ⟨fun k ↦ ?_, fun j ↦ add_nonneg (mul_nonneg hc₁ (hv₁.nonneg j))
    (mul_nonneg hc₂ (hv₂.nonneg j))⟩
  have h1 : c₁ * (r₁ - T *ᵥ x₁) k ≤ c₁ * (W *ᵥ v₁) k :=
    mul_le_mul_of_nonneg_left (hv₁.le_mulVec k) hc₁
  have h2 : c₂ * (r₂ - T *ᵥ x₂) k ≤ c₂ * (W *ᵥ v₂) k :=
    mul_le_mul_of_nonneg_left (hv₂.le_mulVec k) hc₂
  have hLhs : ((c₁ • r₁ + c₂ • r₂) - T *ᵥ (c₁ • x₁ + c₂ • x₂)) k =
      c₁ * (r₁ - T *ᵥ x₁) k + c₂ * (r₂ - T *ᵥ x₂) k := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hRhs : (W *ᵥ (c₁ • v₁ + c₂ • v₂)) k = c₁ * (W *ᵥ v₁) k + c₂ * (W *ᵥ v₂) k := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end RecourseCombo

section RecourseConvexity

variable {m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₁] [Fintype n₂]

/-- **Monotonicity of `recourseValue` in the right-hand side**: if `r₁ ≤ r₂`, the second-stage LP
is primal feasible at `(x, r₂)`, and `(W, a)` is dual feasible, then the second-stage LP is primal
feasible at `(x, r₁)` and `recourseValue W T a x r₁ ≤ recourseValue W T a x r₂`. -/
theorem recourseValue_mono_rhs
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ} {x : n₁ → ℝ} {r₁ r₂ : m₂ → ℝ}
    (hr : r₁ ≤ r₂)
    (hP₂ : ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r₂ - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    (∃ v, LinearProgramming.IsIneqPrimalFeasible W (r₁ - T *ᵥ x) v) ∧
      recourseValue W T a x r₁ ≤ recourseValue W T a x r₂ := by
  obtain ⟨v₂, hv₂, hEq₂⟩ := exists_isIneqPrimalOptimal_recourseValue hP₂ hD
  have hv₁ : LinearProgramming.IsIneqPrimalFeasible W (r₁ - T *ᵥ x) v₂ :=
    isIneqPrimalFeasible_mono_rhs hr hv₂.isIneqPrimalFeasible
  exact ⟨⟨v₂, hv₁⟩, (recourseValue_le_dotProduct hv₁ hD).trans_eq hEq₂⟩

/-- **Joint convexity of `recourseValue` in `(x, r)`**: on any convex subset
`S : Set ((n₁ → ℝ) × (m₂ → ℝ))` where the second-stage LP is primal feasible, dual feasibility of
`(W, a)` implies that `p ↦ recourseValue W T a p.1 p.2` is convex on `S`. -/
theorem convexOn_recourseValue_prod
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {S : Set ((n₁ → ℝ) × (m₂ → ℝ))} (hS : Convex ℝ S)
    (hP : ∀ p ∈ S, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (p.2 - T *ᵥ p.1) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    ConvexOn ℝ S (fun p ↦ recourseValue W T a p.1 p.2) := by
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ _ ↦ ?_⟩
  obtain ⟨v₁, hv₁, hEq₁⟩ := exists_isIneqPrimalOptimal_recourseValue (hP p₁ hp₁) hD
  obtain ⟨v₂, hv₂, hEq₂⟩ := exists_isIneqPrimalOptimal_recourseValue (hP p₂ hp₂) hD
  have hComb : LinearProgramming.IsIneqPrimalFeasible W
      ((c₁ • p₁ + c₂ • p₂).2 - T *ᵥ (c₁ • p₁ + c₂ • p₂).1) (c₁ • v₁ + c₂ • v₂) :=
    isIneqPrimalFeasible_combo hc₁ hc₂ hv₁.isIneqPrimalFeasible hv₂.isIneqPrimalFeasible
  calc
    recourseValue W T a (c₁ • p₁ + c₂ • p₂).1 (c₁ • p₁ + c₂ • p₂).2
      ≤ a ⬝ᵥ (c₁ • v₁ + c₂ • v₂) := recourseValue_le_dotProduct hComb hD
    _ = c₁ • recourseValue W T a p₁.1 p₁.2 + c₂ • recourseValue W T a p₂.1 p₂.2 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hEq₁, hEq₂]

/-- **Convexity of `recourseValue` in the first-stage decision `x`** on any convex set `X` where
the second-stage LP at `(x, r)` is primal feasible and `(W, a)` is dual feasible. -/
theorem convexOn_recourseValue_fst
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {X : Set (n₁ → ℝ)} {r : m₂ → ℝ} (hX : Convex ℝ X)
    (hP : ∀ x ∈ X, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    ConvexOn ℝ X (fun x ↦ recourseValue W T a x r) := by
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  have hProd := convexOn_recourseValue_prod (S := X ×ˢ {r}) (hX.prod (convex_singleton r))
    (by rintro ⟨x, r'⟩ ⟨hx, rfl⟩; exact hP x hx) hD
  have hIneq := hProd.2 (x := (x₁, r)) ⟨hx₁, rfl⟩ (y := (x₂, r)) ⟨hx₂, rfl⟩ hc₁ hc₂ hc
  simpa only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hc, one_smul] using hIneq

/-- **Convexity of `recourseValue` in the right-hand side `r`** on any convex set `R` where the
second-stage LP at `(x, r)` is primal feasible and `(W, a)` is dual feasible. -/
theorem convexOn_recourseValue_snd
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {x : n₁ → ℝ} {R : Set (m₂ → ℝ)} (hR : Convex ℝ R)
    (hP : ∀ r ∈ R, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    ConvexOn ℝ R (fun r ↦ recourseValue W T a x r) := by
  refine ⟨hR, fun r₁ hr₁ r₂ hr₂ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  have hProd := convexOn_recourseValue_prod (S := {x} ×ˢ R) ((convex_singleton x).prod hR)
    (by rintro ⟨x', r⟩ ⟨rfl, hr⟩; exact hP r hr) hD
  have hIneq := hProd.2 (x := (x, r₁)) ⟨rfl, hr₁⟩ (y := (x, r₂)) ⟨rfl, hr₂⟩ hc₁ hc₂ hc
  simpa only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hc, one_smul] using hIneq

end RecourseConvexity

/-! ### 4. Finite-scenario expectations, Jensen's inequality, and Birge–Louveaux values -/

section ExpectedRhs

variable {ι m₂ : Type*} [Fintype ι]

/-- Finite-scenario expected right-hand side vector `∑ i, p i • r i`, specializing
`Optimization.scenarioExpectation` to right-hand-side vectors. -/
@[expose]
def expectedRhs (p : ι → ℝ) (r : ι → m₂ → ℝ) : m₂ → ℝ :=
  scenarioExpectation p r

/-- Definitional equation for `Optimization.expectedRhs`. -/
theorem expectedRhs_def (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    expectedRhs p r = ∑ i, p i • r i :=
  rfl

/-- `Optimization.expectedRhs` agrees with `Optimization.scenarioExpectation`. -/
theorem expectedRhs_eq_scenarioExpectation (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    expectedRhs p r = scenarioExpectation p r :=
  rfl

/-- Coordinatewise evaluation of `Optimization.expectedRhs`. -/
@[simp, grind =]
theorem expectedRhs_apply (p : ι → ℝ) (r : ι → m₂ → ℝ) (k : m₂) :
    expectedRhs p r k = ∑ i, p i * r i k := by
  simp [expectedRhs_def]

end ExpectedRhs

section TwoStageExpectations

variable {ι m₂ n₁ n₂ : Type*} [Fintype ι] [Fintype n₁] [Fintype n₂]

/-- Finite-scenario expected recourse cost `∑ i, p i * recourseValue W T a x (r i)`. -/
@[expose]
noncomputable def expectedRecourse (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) (x : n₁ → ℝ) : ℝ :=
  ∑ i, p i * recourseValue W T a x (r i)

/-- Definitional equation for `Optimization.expectedRecourse`. -/
theorem expectedRecourse_def (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) (x : n₁ → ℝ) :
    expectedRecourse W T a p r x = ∑ i, p i * recourseValue W T a x (r i) :=
  rfl

/-- `Optimization.expectedRecourse` specializes `Optimization.recourseObjective` to
`recourseValue W T a · (r i)`. -/
theorem expectedRecourse_eq_recourseObjective (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ)
    (a : n₂ → ℝ) (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    expectedRecourse W T a p r =
      recourseObjective p (fun i x ↦ recourseValue W T a x (r i)) := by
  ext x
  rw [expectedRecourse_def, recourseObjective_apply]

/-- Two-stage stochastic programming objective `f x + expectedRecourse W T a p r x`. -/
@[expose]
noncomputable def twoStageObj (f : (n₁ → ℝ) → ℝ) (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ)
    (a : n₂ → ℝ) (p : ι → ℝ) (r : ι → m₂ → ℝ) (x : n₁ → ℝ) : ℝ :=
  f x + expectedRecourse W T a p r x

/-- Definitional equation for `Optimization.twoStageObj`. -/
theorem twoStageObj_def (f : (n₁ → ℝ) → ℝ) (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ)
    (a : n₂ → ℝ) (p : ι → ℝ) (r : ι → m₂ → ℝ) (x : n₁ → ℝ) :
    twoStageObj f W T a p r x = f x + expectedRecourse W T a p r x :=
  rfl

/-- `Optimization.twoStageObj` specializes `Optimization.twoStageObjective` to
`recourseValue W T a · (r i)`. -/
theorem twoStageObj_eq_twoStageObjective (f : (n₁ → ℝ) → ℝ) (W : Matrix m₂ n₂ ℝ)
    (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ) (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    twoStageObj f W T a p r =
      twoStageObjective f p (fun i x ↦ recourseValue W T a x (r i)) := by
  ext x
  rw [twoStageObj_def, expectedRecourse_def, twoStageObjective_apply]

/-- For a normalized weight vector `p` (`MeasureTheory.IsWeightVec p`), the two-stage objective
equals the scenario expectation `∑ i, p i * (f x + recourseValue W T a x (r i))`. -/
theorem twoStageObj_eq_sum {f : (n₁ → ℝ) → ℝ} {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ}
    {a : n₂ → ℝ} {p : ι → ℝ} {r : ι → m₂ → ℝ} {x : n₁ → ℝ}
    (hp : MeasureTheory.IsWeightVec p) :
    twoStageObj f W T a p r x = ∑ i, p i * (f x + recourseValue W T a x (r i)) := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul,
    twoStageObj_def, expectedRecourse_def]

/-- Given scenario-wise primal feasible recourse vectors `v i` at `(x, r i)` and a probability
weight vector `p`, the averaged recourse vector `∑ i, p i • v i` is primal feasible at
`(x, expectedRhs p r)`. -/
theorem isIneqPrimalFeasible_expectedRhs
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {p : ι → ℝ} {r : ι → m₂ → ℝ}
    {x : n₁ → ℝ} {v : ι → n₂ → ℝ}
    (hp : MeasureTheory.IsWeightVec p)
    (hv : ∀ i, LinearProgramming.IsIneqPrimalFeasible W (r i - T *ᵥ x) (v i)) :
    LinearProgramming.IsIneqPrimalFeasible W (expectedRhs p r - T *ᵥ x) (∑ i, p i • v i) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · have hLhs : (expectedRhs p r - T *ᵥ x) k = ∑ i, p i * (r i - T *ᵥ x) k := by
      simp only [Pi.sub_apply, expectedRhs_apply, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    have hRhs : (W *ᵥ ∑ i, p i • v i) k = ∑ i, p i * (W *ᵥ v i) k := by
      rw [Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hLhs, hRhs]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((hv i).le_mulVec k) (hp.nonneg i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.nonneg i) ((hv i).nonneg j)

/-- If `p` is a weight vector and every scenario `i` is second-stage primal feasible at `x`, then
the expected-value second-stage LP at `(x, expectedRhs p r)` is primal feasible. -/
theorem exists_isIneqPrimalFeasible_expectedRhs
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {p : ι → ℝ} {r : ι → m₂ → ℝ} {x : n₁ → ℝ}
    (hp : MeasureTheory.IsWeightVec p)
    (hP : ∀ i, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r i - T *ᵥ x) v) :
    ∃ v, LinearProgramming.IsIneqPrimalFeasible W (expectedRhs p r - T *ᵥ x) v := by
  choose v hv using hP
  exact ⟨∑ i, p i • v i, isIneqPrimalFeasible_expectedRhs hp hv⟩

end TwoStageExpectations

section JensenAndExpectedConvexity

variable {ι m₂ n₁ n₂ : Type*} [Fintype ι] [Fintype m₂] [Fintype n₁] [Fintype n₂]

/-- **Jensen's inequality for fixed-recourse stochastic linear programming**: for any weight vector
`p`, if every scenario second-stage LP at `(x, r i)` is primal feasible and `(W, a)` is dual
feasible, then `recourseValue W T a x (expectedRhs p r) ≤ expectedRecourse W T a p r x`. -/
theorem recourseValue_expectedRhs_le
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ} {x : n₁ → ℝ}
    (hp : MeasureTheory.IsWeightVec p)
    (hP : ∀ i, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r i - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    recourseValue W T a x (expectedRhs p r) ≤ expectedRecourse W T a p r x := by
  have hOpt : ∀ i, ∃ v, LinearProgramming.IsIneqPrimalOptimal W (r i - T *ᵥ x) a v ∧
      a ⬝ᵥ v = recourseValue W T a x (r i) :=
    fun i ↦ exists_isIneqPrimalOptimal_recourseValue (hP i) hD
  choose v hv hEq using hOpt
  have hFeas : LinearProgramming.IsIneqPrimalFeasible W
      (expectedRhs p r - T *ᵥ x) (∑ i, p i • v i) :=
    isIneqPrimalFeasible_expectedRhs hp fun i ↦ (hv i).isIneqPrimalFeasible
  calc
    recourseValue W T a x (expectedRhs p r)
      ≤ a ⬝ᵥ ∑ i, p i • v i := recourseValue_le_dotProduct hFeas hD
    _ = expectedRecourse W T a p r x := by
      rw [dotProduct_sum, expectedRecourse_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul, hEq i]

/-- Convexity of `expectedRecourse` on a convex first-stage set `X` under nonnegative weights `p`,
scenario-wise primal feasibility on `X`, and dual feasibility of `(W, a)`. -/
theorem convexOn_expectedRecourse
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ} {X : Set (n₁ → ℝ)}
    (hX : Convex ℝ X) (hp : ∀ i, 0 ≤ p i)
    (hP : ∀ x ∈ X, ∀ i, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r i - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    ConvexOn ℝ X (expectedRecourse W T a p r) := by
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  simp only [expectedRecourse_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (convexOn_recourseValue_fst (r := r i) hX (fun x hx ↦ hP x hx i) hD).2
    hx₁ hx₂ hc₁ hc₂ hc
  simp only [smul_eq_mul] at hi
  calc
    p i * recourseValue W T a (c₁ • x₁ + c₂ • x₂) (r i)
      ≤ p i * (c₁ * recourseValue W T a x₁ (r i) + c₂ * recourseValue W T a x₂ (r i)) :=
      mul_le_mul_of_nonneg_left hi (hp i)
    _ = c₁ * (p i * recourseValue W T a x₁ (r i)) +
        c₂ * (p i * recourseValue W T a x₂ (r i)) := by ring

/-- Convexity of the two-stage objective `twoStageObj f W T a p r` on `X` when `f` is convex on `X`
and the hypotheses of `convexOn_expectedRecourse` hold. -/
theorem convexOn_twoStageObj
    {f : (n₁ → ℝ) → ℝ} {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ} {X : Set (n₁ → ℝ)}
    (hf : ConvexOn ℝ X f) (hp : ∀ i, 0 ≤ p i)
    (hP : ∀ x ∈ X, ∀ i, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r i - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y) :
    ConvexOn ℝ X (twoStageObj f W T a p r) :=
  hf.add (convexOn_expectedRecourse hf.1 hp hP hD)

end JensenAndExpectedConvexity

section BirgeLouveauxDefs

variable {ι m₂ n₁ n₂ : Type*} [Fintype ι] [Fintype n₁] [Fintype n₂]

/-- **Expected Value Problem (`EV`) optimal value** (`Birge–Louveaux`):
`inf {f x + recourseValue W T a x (expectedRhs p r) | x ∈ X}`. -/
@[expose]
noncomputable def evpVal (X : Set (n₁ → ℝ)) (f : (n₁ → ℝ) → ℝ)
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) : ℝ :=
  sInf ((fun x ↦ f x + recourseValue W T a x (expectedRhs p r)) '' X)

/-- Definitional equation for `Optimization.evpVal`. -/
theorem evpVal_def (X : Set (n₁ → ℝ)) (f : (n₁ → ℝ) → ℝ)
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    evpVal X f W T a p r =
      sInf ((fun x ↦ f x + recourseValue W T a x (expectedRhs p r)) '' X) :=
  rfl

/-- Attainment of `evpVal` at any minimizer `xBar ∈ X` of the expected-value objective on `X`. -/
theorem evpVal_eq_of_isMinOn {X : Set (n₁ → ℝ)} {f : (n₁ → ℝ) → ℝ}
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ} {xBar : n₁ → ℝ}
    (hxBar : xBar ∈ X)
    (hMin : IsMinOn (fun x ↦ f x + recourseValue W T a x (expectedRhs p r)) X xBar) :
    evpVal X f W T a p r = f xBar + recourseValue W T a xBar (expectedRhs p r) := by
  rw [evpVal_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hMin hx⟩ ⟨xBar, hxBar, rfl⟩
  · exact le_csInf ⟨_, xBar, hxBar, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hMin hx)

/-- **Wait-and-See (`WS`) value for fixed linear recourse** (`Birge–Louveaux`): scenario
expectation `∑ i, p i * inf {f x + recourseValue W T a x (r i) | x ∈ X}` of perfect-information
optimal values. -/
@[expose]
noncomputable def fixedRecourseWaitAndSeeVal (X : Set (n₁ → ℝ)) (f : (n₁ → ℝ) → ℝ)
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) : ℝ :=
  ∑ i, p i * sInf ((fun x ↦ f x + recourseValue W T a x (r i)) '' X)

/-- Definitional equation for `Optimization.fixedRecourseWaitAndSeeVal`. -/
theorem fixedRecourseWaitAndSeeVal_def (X : Set (n₁ → ℝ)) (f : (n₁ → ℝ) → ℝ)
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    fixedRecourseWaitAndSeeVal X f W T a p r =
      ∑ i, p i * sInf ((fun x ↦ f x + recourseValue W T a x (r i)) '' X) :=
  rfl

/-- `Optimization.fixedRecourseWaitAndSeeVal` specializes `Optimization.waitAndSeeWithCostVal` to
`recourseValue W T a · (r i)`. -/
theorem fixedRecourseWaitAndSeeVal_eq_waitAndSeeWithCostVal (X : Set (n₁ → ℝ)) (f : (n₁ → ℝ) → ℝ)
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    fixedRecourseWaitAndSeeVal X f W T a p r =
      waitAndSeeWithCostVal X f p (fun i x ↦ recourseValue W T a x (r i)) :=
  rfl

/-- **Recourse Problem (`RP`) optimal value** (`Birge–Louveaux`):
`inf {twoStageObj f W T a p r x | x ∈ X}`. -/
@[expose]
noncomputable def recourseProblemVal (X : Set (n₁ → ℝ)) (f : (n₁ → ℝ) → ℝ)
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) : ℝ :=
  sInf (twoStageObj f W T a p r '' X)

/-- Definitional equation for `Optimization.recourseProblemVal`. -/
theorem recourseProblemVal_def (X : Set (n₁ → ℝ)) (f : (n₁ → ℝ) → ℝ)
    (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ) (a : n₂ → ℝ)
    (p : ι → ℝ) (r : ι → m₂ → ℝ) :
    recourseProblemVal X f W T a p r = sInf (twoStageObj f W T a p r '' X) :=
  rfl

/-- Attainment of `recourseProblemVal` at any minimizer `xStar ∈ X` of `twoStageObj` on `X`. -/
theorem recourseProblemVal_eq_of_isMinOn {X : Set (n₁ → ℝ)} {f : (n₁ → ℝ) → ℝ}
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ} {xStar : n₁ → ℝ}
    (hxStar : xStar ∈ X)
    (hMin : IsMinOn (twoStageObj f W T a p r) X xStar) :
    recourseProblemVal X f W T a p r = twoStageObj f W T a p r xStar := by
  rw [recourseProblemVal_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hMin hx⟩ ⟨xStar, hxStar, rfl⟩
  · exact le_csInf ⟨_, xStar, hxStar, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hMin hx)

/-- **Expected result of using an `EV` solution (`EEV`) for fixed linear recourse**
(`Birge–Louveaux`): true two-stage expected cost `twoStageObj f W T a p r xBar` of a candidate
expected-value solution `xBar`. -/
@[expose]
noncomputable def fixedRecourseEevVal (f : (n₁ → ℝ) → ℝ) (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ)
    (a : n₂ → ℝ) (p : ι → ℝ) (r : ι → m₂ → ℝ) (xBar : n₁ → ℝ) : ℝ :=
  twoStageObj f W T a p r xBar

/-- Definitional equation for `Optimization.fixedRecourseEevVal`. -/
theorem fixedRecourseEevVal_def (f : (n₁ → ℝ) → ℝ) (W : Matrix m₂ n₂ ℝ) (T : Matrix m₂ n₁ ℝ)
    (a : n₂ → ℝ) (p : ι → ℝ) (r : ι → m₂ → ℝ) (xBar : n₁ → ℝ) :
    fixedRecourseEevVal f W T a p r xBar = twoStageObj f W T a p r xBar :=
  rfl

/-- **Birge–Louveaux inequality `WS ≤ RP`** (nonnegativity of the Expected Value of Perfect
Information `EVPI = RP - WS`): for a nonempty first-stage set `X`, weight vector `p`, and
bounded-below scenario objectives on `X`,
`fixedRecourseWaitAndSeeVal X f W T a p r ≤ recourseProblemVal X f W T a p r`. -/
theorem fixedRecourseWaitAndSeeVal_le_recourseProblemVal {X : Set (n₁ → ℝ)} {f : (n₁ → ℝ) → ℝ}
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ}
    (hX : X.Nonempty) (hp : MeasureTheory.IsWeightVec p)
    (hBdd : ∀ i, BddBelow ((fun x ↦ f x + recourseValue W T a x (r i)) '' X)) :
    fixedRecourseWaitAndSeeVal X f W T a p r ≤ recourseProblemVal X f W T a p r := by
  rw [recourseProblemVal_def]
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [fixedRecourseWaitAndSeeVal_def, twoStageObj_eq_sum hp]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (csInf_le (hBdd i) ⟨x, hx, rfl⟩) (hp.nonneg i)

/-- **Birge–Louveaux inequality `RP ≤ EEV`** (nonnegativity of the Value of the Stochastic Solution
`VSS = EEV - RP`): for any `xBar ∈ X` (in particular any minimizer of `EVP` on `X`), when the
two-stage objective image on `X` is bounded below,
`recourseProblemVal X f W T a p r ≤ fixedRecourseEevVal f W T a p r xBar`. -/
theorem recourseProblemVal_le_fixedRecourseEevVal {X : Set (n₁ → ℝ)} {f : (n₁ → ℝ) → ℝ}
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ} {xBar : n₁ → ℝ}
    (hxBar : xBar ∈ X) (hBdd : BddBelow (twoStageObj f W T a p r '' X)) :
    recourseProblemVal X f W T a p r ≤ fixedRecourseEevVal f W T a p r xBar := by
  rw [recourseProblemVal_def, fixedRecourseEevVal_def]
  exact csInf_le hBdd ⟨xBar, hxBar, rfl⟩

end BirgeLouveauxDefs

section BirgeLouveauxDualityBounds

variable {ι m₂ n₁ n₂ : Type*} [Fintype ι] [Fintype m₂] [Fintype n₁] [Fintype n₂]

/-- **Birge–Louveaux inequality `EV ≤ RP`**: for a nonempty first-stage set `X`, weight vector `p`,
scenario-wise primal feasibility on `X`, dual feasibility of `(W, a)`, and bounded-below `EVP`
objective on `X`, `evpVal X f W T a p r ≤ recourseProblemVal X f W T a p r`. -/
theorem evpVal_le_recourseProblemVal {X : Set (n₁ → ℝ)} {f : (n₁ → ℝ) → ℝ}
    {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ}
    (hX : X.Nonempty) (hp : MeasureTheory.IsWeightVec p)
    (hP : ∀ x ∈ X, ∀ i, ∃ v, LinearProgramming.IsIneqPrimalFeasible W (r i - T *ᵥ x) v)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y)
    (hBdd : BddBelow ((fun x ↦ f x + recourseValue W T a x (expectedRhs p r)) '' X)) :
    evpVal X f W T a p r ≤ recourseProblemVal X f W T a p r := by
  rw [recourseProblemVal_def]
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hEvLe : evpVal X f W T a p r ≤ f x + recourseValue W T a x (expectedRhs p r) := by
    rw [evpVal_def]
    exact csInf_le hBdd ⟨x, hx, rfl⟩
  have hJen := recourseValue_expectedRhs_le hp (hP x hx) hD
  rw [twoStageObj_def]
  linarith

/-- **Birge–Louveaux inequality `EV ≤ WS`** under convex first-stage structure: if `X` and `R` are
convex, `f` is convex on `X`, `p` is a weight vector, `r i ∈ R` for all `i`, `(X, R)` has
relatively complete recourse, `(W, a)` is dual feasible, `X` is nonempty, and the `EVP` objective
is bounded below on `X`, then
`evpVal X f W T a p r ≤ fixedRecourseWaitAndSeeVal X f W T a p r`. -/
theorem evpVal_le_fixedRecourseWaitAndSeeVal {X : Set (n₁ → ℝ)} {R : Set (m₂ → ℝ)}
    {f : (n₁ → ℝ) → ℝ} {W : Matrix m₂ n₂ ℝ} {T : Matrix m₂ n₁ ℝ} {a : n₂ → ℝ}
    {p : ι → ℝ} {r : ι → m₂ → ℝ}
    (hX : X.Nonempty) (hf : ConvexOn ℝ X f) (hR : Convex ℝ R)
    (hp : MeasureTheory.IsWeightVec p) (hr : ∀ i, r i ∈ R)
    (hP : HasRelativelyCompleteRecourse X R W T)
    (hD : ∃ y, LinearProgramming.IsIneqDualFeasible W a y)
    (hBddEv : BddBelow ((fun x ↦ f x + recourseValue W T a x (expectedRhs p r)) '' X)) :
    evpVal X f W T a p r ≤ fixedRecourseWaitAndSeeVal X f W T a p r := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hNear : ∀ i, ∃ xi ∈ X,
      f xi + recourseValue W T a xi (r i) <
        sInf ((fun x ↦ f x + recourseValue W T a x (r i)) '' X) + ε := fun i ↦ by
    obtain ⟨_, ⟨xi, hxi, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hX.image _) (lt_add_of_pos_right _ hε)
    exact ⟨xi, hxi, hlt⟩
  choose xS hxS hltS using hNear
  have hxBar_mem : (∑ i, p i • xS i) ∈ X :=
    hf.1.sum_mem (fun i _ ↦ hp.nonneg i) hp.sum_eq_one fun i _ ↦ hxS i
  have hf_le : f (∑ i, p i • xS i) ≤ ∑ i, p i * f (xS i) := by
    simpa only [smul_eq_mul] using
      hf.map_sum_le (fun i _ ↦ hp.nonneg i) hp.sum_eq_one fun i _ ↦ hxS i
  have hQ_conv : ConvexOn ℝ (X ×ˢ R) (fun q ↦ recourseValue W T a q.1 q.2) :=
    convexOn_recourseValue_prod (hf.1.prod hR)
      (by rintro ⟨x, r'⟩ ⟨hx, hr'⟩; exact hP x hx r' hr') hD
  have hQ_le : recourseValue W T a (∑ i, p i • xS i) (expectedRhs p r) ≤
      ∑ i, p i * recourseValue W T a (xS i) (r i) := by
    have hSum := hQ_conv.map_sum_le (t := Finset.univ) (w := p)
      (p := fun i ↦ (xS i, r i)) (fun i _ ↦ hp.nonneg i) hp.sum_eq_one
      (fun i _ ↦ ⟨hxS i, hr i⟩)
    simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul, ← expectedRhs_def]
      using hSum
  have hEv_le : evpVal X f W T a p r ≤
      f (∑ i, p i • xS i) + recourseValue W T a (∑ i, p i • xS i) (expectedRhs p r) := by
    rw [evpVal_def]
    exact csInf_le hBddEv ⟨_, hxBar_mem, rfl⟩
  have hSum_lt : ∑ i, p i * (f (xS i) + recourseValue W T a (xS i) (r i)) ≤
      fixedRecourseWaitAndSeeVal X f W T a p r + ε := by
    have h1 : ∑ i, p i * (f (xS i) + recourseValue W T a (xS i) (r i)) ≤
        ∑ i, p i * (sInf ((fun x ↦ f x + recourseValue W T a x (r i)) '' X) + ε) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hltS i).le (hp.nonneg i)
    have h2 : ∑ i, p i * (sInf ((fun x ↦ f x + recourseValue W T a x (r i)) '' X) + ε) =
        fixedRecourseWaitAndSeeVal X f W T a p r + ε := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul,
        fixedRecourseWaitAndSeeVal_def]
    exact h1.trans_eq h2
  have hSplit : ∑ i, p i * f (xS i) + ∑ i, p i * recourseValue W T a (xS i) (r i) =
      ∑ i, p i * (f (xS i) + recourseValue W T a (xS i) (r i)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  linarith

end BirgeLouveauxDualityBounds

/-! ### 5. Non-vacuity and strict `Fin 2` Jensen / Birge–Louveaux witness -/

section Witnesses

/-- Negative `Fin 1` witness showing that `HasRelativelyCompleteRecourse` can fail when `W = 0` and
the right-hand-side demand exceeds `T *ᵥ x`. -/
theorem exists_not_hasRelativelyCompleteRecourse_fin1 :
    ∃ (X : Set (Fin 1 → ℝ)) (R : Set (Fin 1 → ℝ))
      (W T : Matrix (Fin 1) (Fin 1) ℝ),
      ¬ HasRelativelyCompleteRecourse X R W T := by
  refine ⟨{0}, {fun _ ↦ 1}, 0, 0, ?_⟩
  rw [hasRelativelyCompleteRecourse_iff]
  rintro h
  obtain ⟨v, hv⟩ := h 0 rfl (fun _ ↦ 1) rfl
  have h0 := hv.le_mulVec 0
  simp only [Matrix.zero_mulVec, Pi.sub_apply, Pi.zero_apply, sub_zero] at h0
  norm_num at h0

/-- **Concrete 1D two-scenario (`Fin 2`) strict Jensen and Birge–Louveaux hierarchy witness**:
for `x ∈ [0, 2]`, `f x = x 0`, `W = [1]`, `T = [1/2]`, `a = (3)`, scenarios `r 0 = 0`, `r 1 = 2`,
and equal weights `p = (1/2, 1/2)`, the unique `EVP` minimizer `xBar = (2)` satisfies strict
Jensen inequality `recourseValue W T a xBar (expectedRhs p r) < expectedRecourse W T a p r xBar`
(`0 < 3/2`) and the strict chain `EV = 2 < WS = 5/2 < RP = 3 < EEV = 7/2`. -/
theorem exists_fin_two_strict_jensen_and_vss :
    ∃ (X : Set (Fin 1 → ℝ)) (f : (Fin 1 → ℝ) → ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ) (T : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin 1 → ℝ)
      (p : Fin 2 → ℝ) (r : Fin 2 → Fin 1 → ℝ) (xBar : Fin 1 → ℝ),
      X = {x | x 0 ∈ Set.Icc 0 2} ∧
      r 0 = 0 ∧ r 1 = (fun _ ↦ 2) ∧ p = (fun _ ↦ 1 / 2) ∧
      MeasureTheory.IsWeightVec p ∧
      HasRelativelyCompleteRecourse X (Set.range r) W T ∧
      xBar ∈ X ∧
      IsMinOn (fun x ↦ f x + recourseValue W T a x (expectedRhs p r)) X xBar ∧
      recourseValue W T a xBar (expectedRhs p r) < expectedRecourse W T a p r xBar ∧
      evpVal X f W T a p r < fixedRecourseWaitAndSeeVal X f W T a p r ∧
      fixedRecourseWaitAndSeeVal X f W T a p r < recourseProblemVal X f W T a p r ∧
      recourseProblemVal X f W T a p r < fixedRecourseEevVal f W T a p r xBar := by
  let X : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc 0 2}
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let a : Fin 1 → ℝ := fun _ ↦ 3
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let r : Fin 2 → Fin 1 → ℝ := ![0, fun _ ↦ 2]
  let xBar : Fin 1 → ℝ := fun _ ↦ 2
  have hp : MeasureTheory.IsWeightVec p := by
    rw [MeasureTheory.isWeightVec_iff]
    refine ⟨fun _ ↦ by norm_num [p], ?_⟩
    norm_num [p, Fin.sum_univ_two]
  have hExpRhs : expectedRhs p r = fun _ ↦ 1 := by
    ext k
    fin_cases k
    norm_num [expectedRhs_apply, p, r, Fin.sum_univ_two]
  have hFeas0 : ∀ x ∈ X, LinearProgramming.IsIneqPrimalFeasible W (0 - T *ᵥ x) 0 := fun x hx ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine ⟨fun k ↦ ?_, fun _ ↦ le_rfl⟩
    fin_cases k
    simp only [W, T, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply, mul_zero]
    linarith [hx.1]
  have hFeasPos : ∀ (c : ℝ) (x : Fin 1 → ℝ), (1 / 2) * x 0 ≤ c →
      LinearProgramming.IsIneqPrimalFeasible W ((fun _ ↦ c) - T *ᵥ x)
        (fun _ ↦ c - (1 / 2) * x 0) := fun c x hcx ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · fin_cases k
      simp only [W, T, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.of_apply, Pi.sub_apply, one_mul]
      linarith
    · fin_cases j; linarith
  have hQ0 : ∀ x ∈ X, recourseValue W T a x 0 = 0 := fun x hx ↦ by
    have hOpt : LinearProgramming.IsIneqPrimalOptimal W (0 - T *ᵥ x) a 0 := by
      rw [LinearProgramming.isIneqPrimalOptimal_iff]
      refine ⟨hFeas0 x hx, fun v hv ↦ ?_⟩
      have hv0 := hv.nonneg 0
      simp only [a, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.zero_apply, mul_zero]
      linarith
    have hEq := isIneqPrimalOptimal_dotProduct_eq_recourseValue hOpt
    simpa [a, dotProduct] using hEq.symm
  have hQpos : ∀ (c : ℝ) (x : Fin 1 → ℝ), x ∈ X → (1 / 2) * x 0 ≤ c →
      recourseValue W T a x (fun _ ↦ c) = 3 * (c - (1 / 2) * x 0) := fun c x _ hcx ↦ by
    let v : Fin 1 → ℝ := fun _ ↦ c - (1 / 2) * x 0
    have hOpt : LinearProgramming.IsIneqPrimalOptimal W ((fun _ ↦ c) - T *ᵥ x) a v := by
      rw [LinearProgramming.isIneqPrimalOptimal_iff]
      refine ⟨hFeasPos c x hcx, fun v' hv' ↦ ?_⟩
      have hv'0 := hv'.le_mulVec 0
      simp only [W, T, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.of_apply, Pi.sub_apply, one_mul] at hv'0
      simp only [a, v, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      linarith
    have hEq := isIneqPrimalOptimal_dotProduct_eq_recourseValue hOpt
    simpa [a, v, dotProduct] using hEq.symm
  have hQ1 : ∀ x ∈ X, recourseValue W T a x (fun _ ↦ 1) = 3 - (3 / 2) * x 0 := fun x hx ↦ by
    rw [hQpos 1 x hx (by linarith [hx.2])]; ring
  have hQ2 : ∀ x ∈ X, recourseValue W T a x (fun _ ↦ 2) = 6 - (3 / 2) * x 0 := fun x hx ↦ by
    rw [hQpos 2 x hx (by linarith [hx.2])]; ring
  have hRCR : HasRelativelyCompleteRecourse X (Set.range r) W T := by
    rw [hasRelativelyCompleteRecourse_iff]
    rintro x hx _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, hFeas0 x hx⟩
    · exact ⟨_, hFeasPos 2 x (by linarith [hx.2])⟩
  have hxBar_mem : xBar ∈ X := ⟨by norm_num [xBar], by norm_num [xBar]⟩
  have hxZero_mem : (0 : Fin 1 → ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hMinEv : IsMinOn (fun x ↦ f x + recourseValue W T a x (expectedRhs p r)) X xBar := by
    intro x hx
    change f xBar + recourseValue W T a xBar (expectedRhs p r) ≤
      f x + recourseValue W T a x (expectedRhs p r)
    rw [hExpRhs, hQ1 xBar hxBar_mem, hQ1 x hx]
    dsimp only [f, xBar]
    linarith [hx.2]
  have hEv_eq : evpVal X f W T a p r = 2 := by
    rw [evpVal_eq_of_isMinOn hxBar_mem hMinEv, hExpRhs, hQ1 xBar hxBar_mem]
    norm_num [f, xBar]
  have hWs0_eq : sInf ((fun x ↦ f x + recourseValue W T a x (r 0)) '' X) = 0 := by
    have hMin0 : IsMinOn (fun x ↦ f x + recourseValue W T a x 0) X 0 := by
      intro x hx
      change f 0 + recourseValue W T a 0 0 ≤ f x + recourseValue W T a x 0
      rw [hQ0 0 hxZero_mem, hQ0 x hx]
      dsimp only [f, Pi.zero_apply]
      linarith [hx.1]
    have hEq0 : sInf ((fun x ↦ f x + recourseValue W T a x 0) '' X) =
        f 0 + recourseValue W T a 0 0 := by
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hMin0 hx⟩ ⟨0, hxZero_mem, rfl⟩
      · exact le_csInf ⟨_, 0, hxZero_mem, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hMin0 hx)
    simpa [r, f, hQ0 0 hxZero_mem] using hEq0
  have hWs1_eq : sInf ((fun x ↦ f x + recourseValue W T a x (r 1)) '' X) = 5 := by
    have hMin1 : IsMinOn (fun x ↦ f x + recourseValue W T a x (fun _ ↦ 2)) X xBar := by
      intro x hx
      change f xBar + recourseValue W T a xBar (fun _ ↦ 2) ≤
        f x + recourseValue W T a x (fun _ ↦ 2)
      rw [hQ2 xBar hxBar_mem, hQ2 x hx]
      dsimp only [f, xBar]
      linarith [hx.2]
    have hEq1 : sInf ((fun x ↦ f x + recourseValue W T a x (fun _ ↦ 2)) '' X) =
        f xBar + recourseValue W T a xBar (fun _ ↦ 2) := by
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hMin1 hx⟩ ⟨xBar, hxBar_mem, rfl⟩
      · exact le_csInf ⟨_, xBar, hxBar_mem, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hMin1 hx)
    rw [show r 1 = (fun _ ↦ 2) from rfl, hEq1, hQ2 xBar hxBar_mem]
    norm_num [f, xBar]
  have hWs_eq : fixedRecourseWaitAndSeeVal X f W T a p r = 5 / 2 := by
    rw [fixedRecourseWaitAndSeeVal_def, Fin.sum_univ_two, hWs0_eq, hWs1_eq]
    norm_num [p]
  have hTwoStage : ∀ x ∈ X, twoStageObj f W T a p r x = 3 + (1 / 4) * x 0 := fun x hx ↦ by
    rw [twoStageObj_def, expectedRecourse_def, Fin.sum_univ_two]
    change f x + (p 0 * recourseValue W T a x 0 + p 1 * recourseValue W T a x (fun _ ↦ 2)) =
      3 + (1 / 4) * x 0
    rw [hQ0 x hx, hQ2 x hx]
    dsimp only [f, p]
    ring
  have hRp_eq : recourseProblemVal X f W T a p r = 3 := by
    have hMinRp : IsMinOn (twoStageObj f W T a p r) X 0 := by
      intro x hx
      change twoStageObj f W T a p r 0 ≤ twoStageObj f W T a p r x
      rw [hTwoStage 0 hxZero_mem, hTwoStage x hx]
      dsimp only [Pi.zero_apply]
      linarith [hx.1]
    rw [recourseProblemVal_eq_of_isMinOn hxZero_mem hMinRp, hTwoStage 0 hxZero_mem]
    norm_num
  have hEev_eq : fixedRecourseEevVal f W T a p r xBar = 7 / 2 := by
    rw [fixedRecourseEevVal_def, hTwoStage xBar hxBar_mem]
    norm_num [xBar]
  have hStrictJensen :
      recourseValue W T a xBar (expectedRhs p r) < expectedRecourse W T a p r xBar := by
    rw [hExpRhs, hQ1 xBar hxBar_mem, expectedRecourse_def, Fin.sum_univ_two]
    change 3 - (3 / 2) * xBar 0 <
      p 0 * recourseValue W T a xBar 0 + p 1 * recourseValue W T a xBar (fun _ ↦ 2)
    rw [hQ0 xBar hxBar_mem, hQ2 xBar hxBar_mem]
    norm_num [p, xBar]
  refine ⟨X, f, W, T, a, p, r, xBar, rfl, rfl, rfl, rfl, hp, hRCR, hxBar_mem, hMinEv,
    hStrictJensen, ?_, ?_, ?_⟩ <;> linarith

end Witnesses

end Optimization
