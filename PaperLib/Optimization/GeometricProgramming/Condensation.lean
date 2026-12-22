/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GeometricProgramming.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monomial Condensation and Successive Inner Approximation for Geometric Programming

This module formalizes the single-condensation method (weighted arithmetic-geometric mean
monomial condensation) for complementary and signomial geometric programming (Duffin (1970);
Chiang (2005); Boyd, Kim, Vandenberghe, and Hassibi (2007)):

1. **Weighted AM-GM condensation inequality and proportional-weight tightness**:
   `Optimization.condensedSum c μ = ∏ k, (μ k / c k) ^ c k` and the anchor weight map
   `Optimization.condensationWeight μ k = μ k / ∑ l, μ l`, proving the global lower bound
   `condensedSum c μ ≤ ∑ k, μ k` (`Optimization.condensedSum_le_sum`) and exact equality
   `condensedSum (condensationWeight μ) μ = ∑ k, μ k` at the proportional weights
   (`Optimization.condensedSum_condensationWeight`).
2. **Monomial condensation of posynomial denominators**: finite product closure of generalized
   monomials (`Optimization.IsMonomialFun.finset_prod`, `Optimization.IsMonomialFun.prod`) and the
   anchor-condensed approximant `Optimization.condensedApprox μ x₀ x`, establishing that
   `condensedApprox μ x₀` is a single generalized monomial
   (`Optimization.isMonomialFun_condensedApprox`), globally lower-bounds `∑ k, μ k x` on
   `StrictPosOrthant ι` (`Optimization.condensedApprox_le_sum`), matches `∑ k, μ k x₀` at the anchor
   (`Optimization.condensedApprox_self`), turns complementary posynomial ratios
   `num x / condensedApprox μ x₀ x` into log-convex posynomials
   (`Optimization.isPosynomialFun_div_condensedApprox`,
   `Optimization.convexOn_expVec_div_condensedApprox`), and provides a conservative inner
   approximation (`Optimization.complementary_le_one_of_condensed_le_one`).
3. **Successive condensed-GP feasibility, monotonic descent, and objective convergence**:
   `Optimization.IsComplementaryGPFeasible` and `Optimization.IsCondensedSubproblemFeasible`,
   proving inner inclusion (`Optimization.IsCondensedSubproblemFeasible.isComplementaryGPFeasible`),
   anchor self-feasibility
   (`Optimization.IsComplementaryGPFeasible.isCondensedSubproblemFeasible_self`), single-step
   objective descent (`Optimization.obj_le_of_isMinOn_condensedSubproblem`), and all-time
   feasibility, `Antitone` descent, and objective convergence for successive condensed-GP iterates
   (`Optimization.condensation_iterates_feasible`,
   `Optimization.condensation_iterates_antitone`,
   `Optimization.condensation_iterates_tendsto`,
   `Optimization.condensation_iterates_tendsto_of_isMinOn`).
4. **Two-variable condensation example**: explicit two-coordinate monomial family
   `Optimization.twoCoordMonomial` on `Fin 2 → ℝ`, proving exact anchor agreement at `![1, 1]`
   and off-diagonal evaluation `4` at `![4, 1]`.

## Main declarations

- `Optimization.condensedSum`, `Optimization.condensedSum_def`,
  `Optimization.condensedSum_pos`, `Optimization.condensedSum_nonneg`,
  `Optimization.condensedSum_le_sum`.
- `Optimization.condensationWeight`, `Optimization.condensationWeight_def`,
  `Optimization.condensationWeight_apply`, `Optimization.condensationWeight_pos`,
  `Optimization.sum_condensationWeight`, `Optimization.condensedSum_condensationWeight`.
- `Optimization.IsMonomialFun.finset_prod`, `Optimization.IsMonomialFun.prod`,
  `Optimization.condensedApprox`, `Optimization.condensedApprox_def`,
  `Optimization.isMonomialFun_condensedApprox`, `Optimization.condensedApprox_pos`,
  `Optimization.condensedApprox_le_sum`, `Optimization.condensedApprox_self`,
  `Optimization.div_sum_le_div_condensedApprox`,
  `Optimization.complementary_le_one_of_condensed_le_one`,
  `Optimization.condensed_anchor_le_one_iff`,
  `Optimization.isPosynomialFun_div_condensedApprox`,
  `Optimization.convexOn_expVec_div_condensedApprox`.
- `Optimization.IsComplementaryGPFeasible`, `Optimization.isComplementaryGPFeasible_def`,
  `Optimization.isComplementaryGPFeasible_iff`,
  `Optimization.IsCondensedSubproblemFeasible`,
  `Optimization.isCondensedSubproblemFeasible_def`,
  `Optimization.isCondensedSubproblemFeasible_iff`,
  `Optimization.IsCondensedSubproblemFeasible.isComplementaryGPFeasible`,
  `Optimization.IsComplementaryGPFeasible.isCondensedSubproblemFeasible_self`,
  `Optimization.isCondensedSubproblemFeasible_self_iff`,
  `Optimization.obj_le_of_isMinOn_condensedSubproblem`,
  `Optimization.condensation_iterates_feasible`,
  `Optimization.condensation_iterates_antitone`,
  `Optimization.condensation_iterates_tendsto`,
  `Optimization.condensation_iterates_antitone_of_isMinOn`,
  `Optimization.condensation_iterates_tendsto_of_isMinOn`.
- `Optimization.twoCoordMonomial`, `Optimization.twoCoordMonomial_def`,
  `Optimization.twoCoordMonomial_apply`, `Optimization.isMonomialFun_twoCoordMonomial`,
  `Optimization.condensationWeight_twoCoordMonomial_ones`,
  `Optimization.condensedApprox_twoCoordMonomial_ones_self`,
  `Optimization.condensedApprox_twoCoordMonomial_ones_four_one`.

## References

* Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin, *Contact-less Material Probing with
  Distributed Sensors: Joint Sensing and Communication Optimization*, arXiv:2205.08263 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set

namespace Optimization

/-! ### 1. Weighted AM-GM Condensation Inequality and Proportional-Weight Tightness -/

/-- Weighted geometric-mean condensation functional `∏ k, (μ k / c k) ^ c k` associated with a
weight vector `c : κ → ℝ` and a term vector `μ : κ → ℝ`. -/
@[expose]
def condensedSum {κ : Type*} [Fintype κ] (c μ : κ → ℝ) : ℝ :=
  ∏ k, (μ k / c k) ^ c k

/-- Definitional expansion of `condensedSum`. -/
theorem condensedSum_def {κ : Type*} [Fintype κ] (c μ : κ → ℝ) :
    condensedSum c μ = ∏ k, (μ k / c k) ^ c k := rfl

/-- If `c k > 0` and `μ k > 0` for all `k`, then `condensedSum c μ > 0`. -/
theorem condensedSum_pos {κ : Type*} [Fintype κ] {c μ : κ → ℝ}
    (hc : ∀ k, 0 < c k) (hμ : ∀ k, 0 < μ k) :
    0 < condensedSum c μ :=
  Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (div_pos (hμ k) (hc k)) (c k)

/-- If `c k > 0` and `μ k ≥ 0` for all `k`, then `condensedSum c μ ≥ 0`. -/
theorem condensedSum_nonneg {κ : Type*} [Fintype κ] {c μ : κ → ℝ}
    (hc : ∀ k, 0 < c k) (hμ : ∀ k, 0 ≤ μ k) :
    0 ≤ condensedSum c μ :=
  Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (div_nonneg (hμ k) (hc k).le) (c k)

/-- **Weighted AM-GM Condensation Inequality**: for positive weights `c k > 0` summing to `1` and
nonnegative terms `μ k ≥ 0`, the condensed product `∏ k, (μ k / c k) ^ c k` never exceeds the sum
`∑ k, μ k`. -/
theorem condensedSum_le_sum {κ : Type*} [Fintype κ] {c μ : κ → ℝ}
    (hc : ∀ k, 0 < c k) (hsum : ∑ k, c k = 1) (hμ : ∀ k, 0 ≤ μ k) :
    condensedSum c μ ≤ ∑ k, μ k := by
  have hamgm :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ c (fun k ↦ μ k / c k)
      (fun k _ ↦ (hc k).le) hsum (fun k _ ↦ div_nonneg (hμ k) (hc k).le)
  have hrhs : (∑ k, c k * (μ k / c k)) = ∑ k, μ k :=
    Finset.sum_congr rfl fun k _ ↦ mul_div_cancel₀ (μ k) (hc k).ne'
  rw [condensedSum_def, ← hrhs]
  exact hamgm

/-- Proportional condensation weights `w_k = μ k / ∑ l, μ l` associated with a family of values
`μ : κ → ℝ`. -/
@[expose]
def condensationWeight {κ : Type*} [Fintype κ] (μ : κ → ℝ) (k : κ) : ℝ :=
  μ k / ∑ l, μ l

/-- Definitional expansion of `condensationWeight`. -/
theorem condensationWeight_def {κ : Type*} [Fintype κ] (μ : κ → ℝ) :
    condensationWeight μ = fun k ↦ μ k / ∑ l, μ l := rfl

/-- Pointwise evaluation of `condensationWeight`. -/
@[simp, grind =]
theorem condensationWeight_apply {κ : Type*} [Fintype κ] (μ : κ → ℝ) (k : κ) :
    condensationWeight μ k = μ k / ∑ l, μ l := rfl

/-- If `μ l > 0` for all `l : κ`, then every condensation weight `condensationWeight μ k` is
strictly positive. -/
theorem condensationWeight_pos {κ : Type*} [Fintype κ] {μ : κ → ℝ}
    (hμ : ∀ l, 0 < μ l) (k : κ) :
    0 < condensationWeight μ k := by
  have : Nonempty κ := ⟨k⟩
  exact div_pos (hμ k) (Finset.sum_pos (fun l _ ↦ hμ l) Finset.univ_nonempty)

/-- On a nonempty finite index type `κ`, the condensation weights of a strictly positive family
`μ : κ → ℝ` sum to `1`. -/
theorem sum_condensationWeight {κ : Type*} [Nonempty κ] [Fintype κ] {μ : κ → ℝ}
    (hμ : ∀ l, 0 < μ l) :
    ∑ k, condensationWeight μ k = 1 := by
  simp only [condensationWeight_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun l _ ↦ hμ l) Finset.univ_nonempty).ne'

/-- **Exact Anchor Tightness of Weighted AM-GM Condensation**: when `c = condensationWeight μ` for
a strictly positive family `μ : κ → ℝ` on a nonempty finite index type `κ`, the condensed product
`condensedSum (condensationWeight μ) μ` equals `∑ k, μ k` identically. -/
theorem condensedSum_condensationWeight {κ : Type*} [Nonempty κ] [Fintype κ] {μ : κ → ℝ}
    (hμ : ∀ k, 0 < μ k) :
    condensedSum (condensationWeight μ) μ = ∑ k, μ k := by
  have hS : 0 < ∑ l, μ l := Finset.sum_pos (fun l _ ↦ hμ l) Finset.univ_nonempty
  rw [condensedSum_def]
  have hterm :
      (∏ k, (μ k / condensationWeight μ k) ^ condensationWeight μ k) =
        ∏ k, (∑ l, μ l) ^ condensationWeight μ k := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [condensationWeight_apply, div_div_cancel₀ (hμ k).ne']
  rw [hterm, ← Real.rpow_sum_of_pos hS (condensationWeight μ) Finset.univ,
    sum_condensationWeight hμ, Real.rpow_one]

/-! ### 2. Monomial Condensation of Posynomial Denominators -/

/-- A finite product of generalized monomials over any `s : Finset κ` is a generalized monomial. -/
theorem IsMonomialFun.finset_prod {κ ι : Type*} [Fintype ι] (s : Finset κ)
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k ∈ s, IsMonomialFun (μ k)) :
    IsMonomialFun (fun x ↦ ∏ k ∈ s, μ k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isMonomialFun_const (ι := ι) one_pos)
  | @insert k s hk ih =>
    have hmul : IsMonomialFun (fun x ↦ μ k x * ∏ l ∈ s, μ l x) :=
      (hμ k (Finset.mem_insert_self k s)).mul
        (ih fun l hl ↦ hμ l (Finset.mem_insert_of_mem hl))
    exact hmul.congr fun x _ ↦ (Finset.prod_insert (f := fun l ↦ μ l x) hk).symm

/-- A product of generalized monomials over a finite index type `κ` is a generalized monomial. -/
theorem IsMonomialFun.prod {κ ι : Type*} [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k)) :
    IsMonomialFun (fun x ↦ ∏ k, μ k x) :=
  IsMonomialFun.finset_prod Finset.univ fun k _ ↦ hμ k

/-- The condensed monomial approximation of a sum of monomials `x ↦ ∑ k, μ k x` anchored at
`x₀ : ι → ℝ`, defined by
`condensedApprox μ x₀ x = ∏ k, (μ k x / w_k(x₀)) ^ w_k(x₀)` where
`w_k(x₀) = condensationWeight (fun l ↦ μ l x₀) k`. -/
@[expose]
def condensedApprox {κ ι : Type*} [Fintype κ] (μ : κ → (ι → ℝ) → ℝ) (x₀ x : ι → ℝ) : ℝ :=
  condensedSum (condensationWeight (fun k ↦ μ k x₀)) (fun k ↦ μ k x)

/-- Definitional expansion of `condensedApprox`. -/
theorem condensedApprox_def {κ ι : Type*} [Fintype κ] (μ : κ → (ι → ℝ) → ℝ)
    (x₀ x : ι → ℝ) :
    condensedApprox μ x₀ x =
      condensedSum (condensationWeight (fun k ↦ μ k x₀)) (fun k ↦ μ k x) := rfl

/-- For any family of generalized monomials `μ k` and any strictly positive anchor `x₀`, the
condensed approximant `condensedApprox μ x₀` is a single generalized monomial on
`StrictPosOrthant ι`. -/
theorem isMonomialFun_condensedApprox {κ ι : Type*} [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {x₀ : ι → ℝ} (hx₀ : IsPositiveVec x₀) :
    IsMonomialFun (condensedApprox μ x₀) := by
  refine IsMonomialFun.prod fun k ↦ ?_
  have hw : 0 < condensationWeight (fun l ↦ μ l x₀) k :=
    condensationWeight_pos (fun l ↦ (hμ l).pos hx₀) k
  exact ((hμ k).div (isMonomialFun_const hw)).rpow (condensationWeight (fun l ↦ μ l x₀) k)

/-- On the strictly positive orthant, `condensedApprox μ x₀ x` is strictly positive. -/
theorem condensedApprox_pos {κ ι : Type*} [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {x₀ x : ι → ℝ} (hx₀ : IsPositiveVec x₀) (hx : IsPositiveVec x) :
    0 < condensedApprox μ x₀ x :=
  (isMonomialFun_condensedApprox hμ hx₀).pos hx

/-- **Global Lower-Bound Property of Monomial Condensation**: for any nonempty finite family of
generalized monomials `μ k` and any strictly positive vectors `x₀, x`, the condensed monomial
approximation at anchor `x₀` satisfies `condensedApprox μ x₀ x ≤ ∑ k, μ k x`. -/
theorem condensedApprox_le_sum {κ ι : Type*} [Nonempty κ] [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {x₀ x : ι → ℝ} (hx₀ : IsPositiveVec x₀) (hx : IsPositiveVec x) :
    condensedApprox μ x₀ x ≤ ∑ k, μ k x :=
  condensedSum_le_sum
    (fun k ↦ condensationWeight_pos (fun l ↦ (hμ l).pos hx₀) k)
    (sum_condensationWeight fun l ↦ (hμ l).pos hx₀)
    (fun k ↦ ((hμ k).pos hx).le)

/-- **Anchor Exactness of Monomial Condensation**: at `x = x₀`, the condensed monomial
approximation coincides with the exact sum `∑ k, μ k x₀`. -/
theorem condensedApprox_self {κ ι : Type*} [Nonempty κ] [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {x₀ : ι → ℝ} (hx₀ : IsPositiveVec x₀) :
    condensedApprox μ x₀ x₀ = ∑ k, μ k x₀ :=
  condensedSum_condensationWeight fun k ↦ (hμ k).pos hx₀

/-- Replacing a strict posynomial denominator `∑ k, μ k x` by its condensed monomial lower bound
`condensedApprox μ x₀ x` upper-bounds the ratio `num x / (∑ k, μ k x)` whenever `num x ≥ 0`. -/
theorem div_sum_le_div_condensedApprox {κ ι : Type*} [Nonempty κ] [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {num : (ι → ℝ) → ℝ} {x₀ x : ι → ℝ}
    (hx₀ : IsPositiveVec x₀) (hx : IsPositiveVec x) (hnum : 0 ≤ num x) :
    num x / (∑ k, μ k x) ≤ num x / condensedApprox μ x₀ x :=
  div_le_div_of_nonneg_left hnum (condensedApprox_pos hμ hx₀ hx) (condensedApprox_le_sum hμ hx₀ hx)

/-- **Conservative Inner Approximation**: every vector `x ∈ StrictPosOrthant ι` satisfying the
condensed constraint `num x / condensedApprox μ x₀ x ≤ 1` (with `num x ≥ 0`) satisfies the original
complementary constraint `num x / (∑ k, μ k x) ≤ 1`. -/
theorem complementary_le_one_of_condensed_le_one {κ ι : Type*} [Nonempty κ] [Fintype κ]
    [Fintype ι] {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {num : (ι → ℝ) → ℝ} {x₀ x : ι → ℝ}
    (hx₀ : IsPositiveVec x₀) (hx : IsPositiveVec x) (hnum : 0 ≤ num x)
    (hcond : num x / condensedApprox μ x₀ x ≤ 1) :
    num x / (∑ k, μ k x) ≤ 1 :=
  (div_sum_le_div_condensedApprox hμ hx₀ hx hnum).trans hcond

/-- At the anchor `x₀`, feasibility for the condensed ratio constraint is equivalent to feasibility
for the original complementary ratio constraint. -/
theorem condensed_anchor_le_one_iff {κ ι : Type*} [Nonempty κ] [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    (num : (ι → ℝ) → ℝ) {x₀ : ι → ℝ} (hx₀ : IsPositiveVec x₀) :
    num x₀ / condensedApprox μ x₀ x₀ ≤ 1 ↔ num x₀ / (∑ k, μ k x₀) ≤ 1 := by
  rw [condensedApprox_self hμ hx₀]

/-- Dividing a posynomial numerator `num` by the condensed monomial `condensedApprox μ x₀` yields
a posynomial on `StrictPosOrthant ι`. -/
theorem isPosynomialFun_div_condensedApprox {κ ι : Type*} [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {num : (ι → ℝ) → ℝ} (hnum : IsPosynomialFun num)
    {x₀ : ι → ℝ} (hx₀ : IsPositiveVec x₀) :
    IsPosynomialFun (fun x ↦ num x / condensedApprox μ x₀ x) :=
  hnum.div_monomial (isMonomialFun_condensedApprox hμ hx₀)

/-- Under the exponential change of variables `y ↦ expVec y`, the condensed ratio
`y ↦ num (expVec y) / condensedApprox μ x₀ (expVec y)` is convex on `ι → ℝ`. -/
theorem convexOn_expVec_div_condensedApprox {κ ι : Type*} [Fintype κ] [Fintype ι]
    {μ : κ → (ι → ℝ) → ℝ} (hμ : ∀ k, IsMonomialFun (μ k))
    {num : (ι → ℝ) → ℝ} (hnum : IsPosynomialFun num)
    {x₀ : ι → ℝ} (hx₀ : IsPositiveVec x₀) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ num (expVec y) / condensedApprox μ x₀ (expVec y)) :=
  (isPosynomialFun_div_condensedApprox hμ hnum hx₀).convexOn_expVec

/-! ### 3. Successive Condensed-GP Feasibility, Monotonic Descent, and Objective Convergence -/

/-- Feasibility of a point `x : ι → ℝ` for a complementary geometric program with ambient constraint
set `S ⊆ StrictPosOrthant ι` and complementary posynomial ratio constraints
`num j x / (∑ k, μ j k x) ≤ 1` (`j : J`). -/
@[expose]
def IsComplementaryGPFeasible {ι J : Type*} {κ : J → Type*} [∀ j, Fintype (κ j)]
    (S : Set (ι → ℝ)) (num : J → (ι → ℝ) → ℝ) (μ : (j : J) → κ j → (ι → ℝ) → ℝ)
    (x : ι → ℝ) : Prop :=
  x ∈ S ∧ ∀ j, num j x / (∑ k, μ j k x) ≤ 1

/-- Definitional expansion of `IsComplementaryGPFeasible`. -/
theorem isComplementaryGPFeasible_def {ι J : Type*} {κ : J → Type*} [∀ j, Fintype (κ j)]
    (S : Set (ι → ℝ)) (num : J → (ι → ℝ) → ℝ) (μ : (j : J) → κ j → (ι → ℝ) → ℝ)
    (x : ι → ℝ) :
    IsComplementaryGPFeasible S num μ x = (x ∈ S ∧ ∀ j, num j x / (∑ k, μ j k x) ≤ 1) := rfl

/-- Characterization of `IsComplementaryGPFeasible`. -/
theorem isComplementaryGPFeasible_iff {ι J : Type*} {κ : J → Type*} [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} {num : J → (ι → ℝ) → ℝ} {μ : (j : J) → κ j → (ι → ℝ) → ℝ}
    {x : ι → ℝ} :
    IsComplementaryGPFeasible S num μ x ↔ x ∈ S ∧ ∀ j, num j x / (∑ k, μ j k x) ≤ 1 := Iff.rfl

/-- Feasibility of a point `x : ι → ℝ` for the condensed geometric-programming subproblem anchored
at `x₀ : ι → ℝ`, requiring `x ∈ S` and `num j x / condensedApprox (μ j) x₀ x ≤ 1` for all
`j : J`. -/
@[expose]
def IsCondensedSubproblemFeasible {ι J : Type*} {κ : J → Type*} [∀ j, Fintype (κ j)]
    (S : Set (ι → ℝ)) (num : J → (ι → ℝ) → ℝ) (μ : (j : J) → κ j → (ι → ℝ) → ℝ)
    (x₀ x : ι → ℝ) : Prop :=
  x ∈ S ∧ ∀ j, num j x / condensedApprox (μ j) x₀ x ≤ 1

/-- Definitional expansion of `IsCondensedSubproblemFeasible`. -/
theorem isCondensedSubproblemFeasible_def {ι J : Type*} {κ : J → Type*} [∀ j, Fintype (κ j)]
    (S : Set (ι → ℝ)) (num : J → (ι → ℝ) → ℝ) (μ : (j : J) → κ j → (ι → ℝ) → ℝ)
    (x₀ x : ι → ℝ) :
    IsCondensedSubproblemFeasible S num μ x₀ x =
      (x ∈ S ∧ ∀ j, num j x / condensedApprox (μ j) x₀ x ≤ 1) := rfl

/-- Characterization of `IsCondensedSubproblemFeasible`. -/
theorem isCondensedSubproblemFeasible_iff {ι J : Type*} {κ : J → Type*} [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} {num : J → (ι → ℝ) → ℝ} {μ : (j : J) → κ j → (ι → ℝ) → ℝ}
    {x₀ x : ι → ℝ} :
    IsCondensedSubproblemFeasible S num μ x₀ x ↔
      x ∈ S ∧ ∀ j, num j x / condensedApprox (μ j) x₀ x ≤ 1 := Iff.rfl

/-- **Inner Approximation Inclusion**: every point `x` feasible for the condensed subproblem
anchored at `x₀ ∈ S` is feasible for the original complementary geometric program. -/
theorem IsCondensedSubproblemFeasible.isComplementaryGPFeasible
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ} (hnum : ∀ j, ∀ x ∈ S, 0 ≤ num j x)
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    {x₀ x : ι → ℝ} (hx₀ : x₀ ∈ S)
    (hfeas : IsCondensedSubproblemFeasible S num μ x₀ x) :
    IsComplementaryGPFeasible S num μ x :=
  ⟨hfeas.1, fun j ↦
    complementary_le_one_of_condensed_le_one (hμ j) (hS hx₀) (hS hfeas.1)
      (hnum j x hfeas.1) (hfeas.2 j)⟩

/-- **Anchor Self-Feasibility**: every feasible point `x₀` of the complementary geometric program is
feasible for its own condensed subproblem anchored at `x₀`. -/
theorem IsComplementaryGPFeasible.isCondensedSubproblemFeasible_self
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ}
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    {x₀ : ι → ℝ} (hfeas : IsComplementaryGPFeasible S num μ x₀) :
    IsCondensedSubproblemFeasible S num μ x₀ x₀ := by
  refine ⟨hfeas.1, fun j ↦ ?_⟩
  rw [condensedApprox_self (hμ j) (hS hfeas.1)]
  exact hfeas.2 j

/-- Equivalence between condensed-subproblem self-feasibility and true complementary-GP feasibility
for any anchor `x₀` in `S ⊆ StrictPosOrthant ι`. -/
theorem isCondensedSubproblemFeasible_self_iff
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ}
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    {x₀ : ι → ℝ} :
    IsCondensedSubproblemFeasible S num μ x₀ x₀ ↔ IsComplementaryGPFeasible S num μ x₀ := by
  refine ⟨fun h ↦ ⟨h.1, fun j ↦ ?_⟩, fun h ↦ h.isCondensedSubproblemFeasible_self hS hμ⟩
  have hj := h.2 j
  rwa [condensedApprox_self (hμ j) (hS h.1)] at hj

/-- **Single-Step Condensed-GP Objective Descent**: if `x₀` is feasible for the complementary GP and
`x₁` minimizes the objective `obj` over the condensed subproblem anchored at `x₀`, then
`obj x₁ ≤ obj x₀`. -/
theorem obj_le_of_isMinOn_condensedSubproblem
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ}
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    (obj : (ι → ℝ) → ℝ) {x₀ x₁ : ι → ℝ}
    (hx₀ : IsComplementaryGPFeasible S num μ x₀)
    (hmin : IsMinOn obj {z | IsCondensedSubproblemFeasible S num μ x₀ z} x₁) :
    obj x₁ ≤ obj x₀ :=
  hmin (hx₀.isCondensedSubproblemFeasible_self hS hμ)

/-- **All-Time Complementary-GP Feasibility of Successive Condensed Iterates**: if `x 0` is
feasible for the complementary GP and each `x (q + 1)` is feasible for the condensed subproblem
anchored at `x q`, then `x q` is feasible for the complementary GP for every `q : ℕ`. -/
theorem condensation_iterates_feasible
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ} (hnum : ∀ j, ∀ z ∈ S, 0 ≤ num j z)
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    {x : ℕ → ι → ℝ} (hx₀ : IsComplementaryGPFeasible S num μ (x 0))
    (hstep : ∀ q, IsCondensedSubproblemFeasible S num μ (x q) (x (q + 1))) :
    ∀ q, IsComplementaryGPFeasible S num μ (x q)
  | 0 => hx₀
  | q + 1 =>
    (hstep q).isComplementaryGPFeasible hS hnum hμ
      (condensation_iterates_feasible hS hnum hμ hx₀ hstep q).1

/-- **Monotonic Objective Descent of Successive Condensed-GP Iterates**: if each iterate satisfies
`obj (x (q + 1)) ≤ obj (x q)`, then the objective value sequence `q ↦ obj (x q)` is `Antitone`. -/
theorem condensation_iterates_antitone {ι : Type*} (obj : (ι → ℝ) → ℝ) {x : ℕ → ι → ℝ}
    (hdesc : ∀ q, obj (x (q + 1)) ≤ obj (x q)) :
    Antitone (fun q ↦ obj (x q)) :=
  antitone_nat_of_succ_le hdesc

/-- **Objective Value Convergence of Successive Condensed-GP Iterates**: if `x 0` is feasible for
the complementary GP, each `x (q + 1)` is feasible for the condensed subproblem at `x q` with
`obj (x (q + 1)) ≤ obj (x q)`, and `obj` is bounded below by `B` on the complementary-GP feasible
set, then `q ↦ obj (x q)` converges to a finite limit `L ≥ B` with `L ≤ obj (x q)` for all `q`. -/
theorem condensation_iterates_tendsto
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ} (hnum : ∀ j, ∀ z ∈ S, 0 ≤ num j z)
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    (obj : (ι → ℝ) → ℝ) {x : ℕ → ι → ℝ}
    (hx₀ : IsComplementaryGPFeasible S num μ (x 0))
    (hstep : ∀ q, IsCondensedSubproblemFeasible S num μ (x q) (x (q + 1)))
    (hdesc : ∀ q, obj (x (q + 1)) ≤ obj (x q))
    {B : ℝ} (hbdd : ∀ z, IsComplementaryGPFeasible S num μ z → B ≤ obj z) :
    ∃ L : ℝ,
      Tendsto (fun q ↦ obj (x q)) atTop (nhds L) ∧
        B ≤ L ∧ ∀ q, L ≤ obj (x q) := by
  have hfeas : ∀ q, IsComplementaryGPFeasible S num μ (x q) :=
    condensation_iterates_feasible hS hnum hμ hx₀ hstep
  have hanti : Antitone (fun q ↦ obj (x q)) :=
    antitone_nat_of_succ_le hdesc
  have hrange_bdd : BddBelow (Set.range fun q ↦ obj (x q)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hbdd (x q) (hfeas q)
  refine ⟨⨅ q, obj (x q), tendsto_atTop_ciInf hanti hrange_bdd, ?_, ?_⟩
  · exact le_ciInf fun q ↦ hbdd (x q) (hfeas q)
  · intro q
    exact ciInf_le hrange_bdd q

/-- If each iterate `x (q + 1)` minimizes `obj` over the condensed subproblem anchored at `x q`,
then the objective sequence `q ↦ obj (x q)` is automatically `Antitone`. -/
theorem condensation_iterates_antitone_of_isMinOn
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ} (hnum : ∀ j, ∀ z ∈ S, 0 ≤ num j z)
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    (obj : (ι → ℝ) → ℝ) {x : ℕ → ι → ℝ}
    (hx₀ : IsComplementaryGPFeasible S num μ (x 0))
    (hstep : ∀ q, IsCondensedSubproblemFeasible S num μ (x q) (x (q + 1)))
    (hmin : ∀ q, IsMinOn obj {z | IsCondensedSubproblemFeasible S num μ (x q) z} (x (q + 1))) :
    Antitone (fun q ↦ obj (x q)) := by
  have hfeas : ∀ q, IsComplementaryGPFeasible S num μ (x q) :=
    condensation_iterates_feasible hS hnum hμ hx₀ hstep
  exact antitone_nat_of_succ_le fun q ↦
    obj_le_of_isMinOn_condensedSubproblem hS hμ obj (hfeas q) (hmin q)

/-- If each iterate `x (q + 1)` minimizes `obj` over the condensed subproblem anchored at `x q` and
`obj` is bounded below by `B` on the complementary-GP feasible set, then `q ↦ obj (x q)` converges
monotonically to a finite limit `L ≥ B`. -/
theorem condensation_iterates_tendsto_of_isMinOn
    {ι J : Type*} [Fintype ι] {κ : J → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
    {S : Set (ι → ℝ)} (hS : S ⊆ StrictPosOrthant ι)
    {num : J → (ι → ℝ) → ℝ} (hnum : ∀ j, ∀ z ∈ S, 0 ≤ num j z)
    {μ : (j : J) → κ j → (ι → ℝ) → ℝ} (hμ : ∀ j k, IsMonomialFun (μ j k))
    (obj : (ι → ℝ) → ℝ) {x : ℕ → ι → ℝ}
    (hx₀ : IsComplementaryGPFeasible S num μ (x 0))
    (hstep : ∀ q, IsCondensedSubproblemFeasible S num μ (x q) (x (q + 1)))
    (hmin : ∀ q, IsMinOn obj {z | IsCondensedSubproblemFeasible S num μ (x q) z} (x (q + 1)))
    {B : ℝ} (hbdd : ∀ z, IsComplementaryGPFeasible S num μ z → B ≤ obj z) :
    ∃ L : ℝ,
      Tendsto (fun q ↦ obj (x q)) atTop (nhds L) ∧
        B ≤ L ∧ ∀ q, L ≤ obj (x q) := by
  have hfeas : ∀ q, IsComplementaryGPFeasible S num μ (x q) :=
    condensation_iterates_feasible hS hnum hμ hx₀ hstep
  exact condensation_iterates_tendsto hS hnum hμ obj hx₀ hstep
    (fun q ↦ obj_le_of_isMinOn_condensedSubproblem hS hμ obj (hfeas q) (hmin q)) hbdd

/-! ### 4. Concrete Two-Variable Condensation Example -/

/-- The two-term coordinate monomial family `twoCoordMonomial k x = x k` on `Fin 2 → ℝ`, whose sum
is the two-variable strict posynomial `x 0 + x 1`. -/
@[expose]
def twoCoordMonomial (k : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  x k

/-- Definitional expansion of `twoCoordMonomial`. -/
theorem twoCoordMonomial_def (k : Fin 2) (x : Fin 2 → ℝ) :
    twoCoordMonomial k x = x k := rfl

/-- Pointwise evaluation of `twoCoordMonomial`. -/
@[simp, grind =]
theorem twoCoordMonomial_apply (k : Fin 2) (x : Fin 2 → ℝ) :
    twoCoordMonomial k x = x k := rfl

/-- Each term `twoCoordMonomial k` (`k : Fin 2`) is a generalized monomial on `Fin 2 → ℝ`. -/
theorem isMonomialFun_twoCoordMonomial (k : Fin 2) :
    IsMonomialFun (twoCoordMonomial k) :=
  isMonomialFun_coord k

/-- At the symmetric anchor `fun _ : Fin 2 ↦ (1 : ℝ)`, both condensation weights of
`twoCoordMonomial` equal `1 / 2`. -/
theorem condensationWeight_twoCoordMonomial_ones (k : Fin 2) :
    condensationWeight (fun l : Fin 2 ↦ twoCoordMonomial l (fun _ ↦ (1 : ℝ))) k = 1 / 2 := by
  simp [condensationWeight_apply]

/-- At the symmetric anchor `x₀ = (1, 1)`, the condensed monomial approximation evaluates to `2`,
matching `(1 : ℝ) + 1 = 2`. -/
theorem condensedApprox_twoCoordMonomial_ones_self :
    condensedApprox twoCoordMonomial (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by
  have hx₀ : IsPositiveVec (fun _ : Fin 2 ↦ (1 : ℝ)) := isPositiveVec_const one_pos
  rw [condensedApprox_self isMonomialFun_twoCoordMonomial hx₀, Fin.sum_univ_two]
  norm_num

/-- At the off-diagonal vector `![4, 1]`, the condensed monomial approximation of `x 0 + x 1`
anchored at `(1, 1)` evaluates to `2 * 4 ^ (1/2) * 1 ^ (1/2) = 4`. -/
theorem condensedApprox_twoCoordMonomial_ones_four_one :
    condensedApprox twoCoordMonomial (fun _ : Fin 2 ↦ (1 : ℝ)) ![4, 1] = 4 := by
  rw [condensedApprox_def, condensedSum_def, Fin.prod_univ_two,
    condensationWeight_twoCoordMonomial_ones 0, condensationWeight_twoCoordMonomial_ones 1]
  simp only [twoCoordMonomial_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h8 : (4 : ℝ) / (1 / 2 : ℝ) = 8 := by norm_num
  have h2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [h8, h2, ← Real.mul_rpow (by norm_num) (by norm_num)]
  have h16 : (8 : ℝ) * 2 = 4 ^ (2 : ℝ) := by norm_num
  rw [h16, ← Real.rpow_mul (by norm_num)]
  norm_num

end Optimization

end
