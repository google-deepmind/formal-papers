/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Topology.Algebra.Polynomial

/-!
# Left-Endpoint Legendre–Gauss–Radau Quadrature on `[0, 1]`

Left-endpoint Legendre–Gauss–Radau quadrature on the reference unit interval `[0, 1]`, transferred
from the standard rule `(lgrNode (M + 1), lgrWeight (M + 1))` on `[-1, 1]` via the affine
rescaling `x ↦ (x + 1) / 2`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Quadrature.gaussRadauUnitRule`: the `(M + 1)`-point left-endpoint Legendre–Gauss–Radau unit
  quadrature rule `UnitRule (M + 1)` obtained by rescaling `lgrNode (M + 1)` and
  `lgrWeight (M + 1)` from `[-1, 1)` to `[0, 1)`.

## Main results

* `Quadrature.gaussRadauUnitRule_nodes`, `Quadrature.gaussRadauUnitRule_weights`,
  `Quadrature.gaussRadauUnitRule_nodes_zero`, `Quadrature.strictMono_gaussRadauUnitRule_nodes`,
  `Quadrature.injective_gaussRadauUnitRule_nodes`, `Quadrature.gaussRadauUnitRule_nodes_mem_Ico`,
  `Quadrature.gaussRadauUnitRule_nodes_lt_one`, `Quadrature.gaussRadauUnitRule_nodes_succ_mem_Ioo`,
  `Quadrature.isInUnitInterval_gaussRadauUnitRule`, `Quadrature.isPositive_gaussRadauUnitRule`,
  `Quadrature.gaussRadauUnitRule_weights_zero`, `Quadrature.weightNorm_gaussRadauUnitRule`: node
  ordering, half-open interval localization `[0, 1)`, strict positivity of weights, closed-form
  left-endpoint weight `1 / (M + 1)^2`, and unit `ℓ¹` weight norm.
* `Quadrature.isExactOfDegree_gaussRadauUnitRule`,
  `Quadrature.gaussRadauUnitRule_eq_interpolatoryUnitRule`,
  `Quadrature.not_isExactOfDegree_gaussRadauUnitRule`: polynomial exactness up to degree `2 * M`,
  interpolatory characterization, and degree-`(2 * M + 1)` sharpness.
* `Quadrature.gaussRadauUnitRule_zero`, `Quadrature.gaussRadauUnitRule_zero_nodes_zero`,
  `Quadrature.gaussRadauUnitRule_zero_weights_zero`, `Quadrature.gaussRadauUnitRule_one`,
  `Quadrature.gaussRadauUnitRule_one_nodes_zero`, `Quadrature.gaussRadauUnitRule_one_nodes_one`,
  `Quadrature.gaussRadauUnitRule_one_weights_zero`, `Quadrature.gaussRadauUnitRule_one_weights_one`,
  `Quadrature.isExactOfDegree_gaussRadauUnitRule_one`,
  `Quadrature.not_isExactOfDegree_gaussRadauUnitRule_one`: explicit low-order formulas (`M = 0`
  and `M = 1`) and concrete exactness/sharpness witnesses.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, Springer Series in Computational Mathematics **14**,
  Springer-Verlag, Berlin, 1996, `doi:10.1007/978-3-642-05221-7`.
* J. Shen, T. Tang, and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics **41**, Springer-Verlag, Berlin, 2011,
  `doi:10.1007/978-3-540-71041-7`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  Orlando, FL, 1984, `doi:10.1016/c2013-0-10566-1`.
* Jiuhua Hu, Daniel Appelö, Yingda Cheng, *Arbitrary High Order Low-rank Completely Positive and
  Trace Preserving (CPTP) Schemes for Lindblad Equations with Time-dependent Hamiltonian*,
  arXiv:2511.12012 (2025) (source licensed under CC BY 4.0).

## Tags

numerical integration, Gauss-Radau quadrature, orthogonal polynomials, unit interval
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Quadrature

/-! ### 1. Definition and Core Node/Weight API -/

/-- The `(M + 1)`-point left-endpoint Legendre–Gauss–Radau quadrature rule on `[0, 1]`, obtained
by rescaling `lgrNode (M + 1)` from `[-1, 1)` to `[0, 1)` via `x ↦ (x + 1) / 2` and
`lgrWeight (M + 1)` via `w ↦ w / 2`. -/
@[expose] def gaussRadauUnitRule (M : ℕ) : UnitRule (M + 1) where
  nodes j := (lgrNode (M + 1) j + 1) / 2
  weights j := lgrWeight (M + 1) j / 2

/-- Definitional equation for `gaussRadauUnitRule`. -/
theorem gaussRadauUnitRule_def (M : ℕ) :
    gaussRadauUnitRule M =
      ⟨fun j ↦ (lgrNode (M + 1) j + 1) / 2, fun j ↦ lgrWeight (M + 1) j / 2⟩ := rfl

/-- Node coordinate formula for `gaussRadauUnitRule M`. -/
@[simp, grind =]
theorem gaussRadauUnitRule_nodes (M : ℕ) (j : Fin (M + 1)) :
    (gaussRadauUnitRule M).nodes j = (lgrNode (M + 1) j + 1) / 2 := rfl

/-- Weight coordinate formula for `gaussRadauUnitRule M`. -/
@[simp, grind =]
theorem gaussRadauUnitRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (gaussRadauUnitRule M).weights j = lgrWeight (M + 1) j / 2 := rfl

/-- The initial node of `gaussRadauUnitRule M` is fixed at the left endpoint `0`. -/
@[grind =]
theorem gaussRadauUnitRule_nodes_zero (M : ℕ) : (gaussRadauUnitRule M).nodes 0 = 0 := by
  rw [gaussRadauUnitRule_nodes, lgrNode_zero]; norm_num

/-- The nodes of `gaussRadauUnitRule M` are strictly increasing. -/
theorem strictMono_gaussRadauUnitRule_nodes (M : ℕ) :
    StrictMono (gaussRadauUnitRule M).nodes := fun _ _ hij ↦ by
  simp only [gaussRadauUnitRule_nodes]; linarith [strictMono_lgrNode (M + 1) hij]

/-- The nodes of `gaussRadauUnitRule M` are pairwise distinct. -/
theorem injective_gaussRadauUnitRule_nodes (M : ℕ) :
    Function.Injective (gaussRadauUnitRule M).nodes :=
  (strictMono_gaussRadauUnitRule_nodes M).injective

/-- Every node of `gaussRadauUnitRule M` lies in the half-open unit interval `[0, 1)`. -/
theorem gaussRadauUnitRule_nodes_mem_Ico (M : ℕ) (j : Fin (M + 1)) :
    (gaussRadauUnitRule M).nodes j ∈ Set.Ico (0 : ℝ) 1 := by
  have hj := lgrNode_mem_Ico (M + 1) j
  exact ⟨by rw [gaussRadauUnitRule_nodes]; linarith [hj.1],
    by rw [gaussRadauUnitRule_nodes]; linarith [hj.2]⟩

/-- Every node of `gaussRadauUnitRule M` is strictly less than `1`, distinguishing left
Gauss–Radau quadrature from Gauss–Lobatto quadrature. -/
theorem gaussRadauUnitRule_nodes_lt_one (M : ℕ) (j : Fin (M + 1)) :
    (gaussRadauUnitRule M).nodes j < 1 :=
  (gaussRadauUnitRule_nodes_mem_Ico M j).2

/-- Every interior node `j.succ` of `gaussRadauUnitRule (m + 1)` lies strictly inside `(0, 1)`. -/
theorem gaussRadauUnitRule_nodes_succ_mem_Ioo (m : ℕ) (j : Fin (m + 1)) :
    (gaussRadauUnitRule (m + 1)).nodes j.succ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hj := lgrNode_succ_mem_Ioo (m + 1) j
  exact ⟨by rw [gaussRadauUnitRule_nodes]; linarith [hj.1],
    by rw [gaussRadauUnitRule_nodes]; linarith [hj.2]⟩

/-- All nodes of `gaussRadauUnitRule M` lie in `[0, 1]`. -/
theorem isInUnitInterval_gaussRadauUnitRule (M : ℕ) :
    (gaussRadauUnitRule M).IsInUnitInterval :=
  (UnitRule.isInUnitInterval_iff _).mpr fun j ↦
    Set.Ico_subset_Icc_self (gaussRadauUnitRule_nodes_mem_Ico M j)

/-- Every quadrature weight of `gaussRadauUnitRule M` is strictly positive. -/
theorem isPositive_gaussRadauUnitRule (M : ℕ) :
    (gaussRadauUnitRule M).IsPositive :=
  (UnitRule.isPositive_iff _).mpr fun j ↦ by
    rw [gaussRadauUnitRule_weights]; exact div_pos (lgrWeight_pos (M + 1) j) (by norm_num)

/-- Closed-form left-endpoint weight `(gaussRadauUnitRule M).weights 0 = 1 / (M + 1) ^ 2`. -/
theorem gaussRadauUnitRule_weights_zero (M : ℕ) :
    (gaussRadauUnitRule M).weights 0 = 1 / ((M : ℝ) + 1) ^ 2 := by
  rw [gaussRadauUnitRule_weights, lgrWeight_zero]; ring

/-! ### 2. Polynomial Exactness and Weight Norm -/

/-- **Left Gauss–Radau polynomial exactness on `[0, 1]`**: the `(M + 1)`-point rule
`gaussRadauUnitRule M` integrates every polynomial of degree at most `2 * M` exactly over
`[0, 1]`. -/
theorem isExactOfDegree_gaussRadauUnitRule (M : ℕ) :
    (gaussRadauUnitRule M).IsExactOfDegree (2 * M) := by
  rw [UnitRule.isExactOfDegree_iff]
  intro p hp
  let aff : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)
  let q : ℝ[X] := p.comp aff
  have haff_deg : aff.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
  have hq_deg : q.natDegree ≤ 2 * M :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans (by simpa using hp)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval ((x + 1) / 2) := fun x ↦ by
    simp only [q, aff, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; ring_nf
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ p.eval t) (c := (1 / 2 : ℝ)) (by norm_num) (1 / 2 : ℝ)
  have ha : (1 / 2 : ℝ) * (-1 : ℝ) + 1 / 2 = 0 := by norm_num
  have hb : (1 / 2 : ℝ) * (1 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [ha, hb, smul_eq_mul] at hcomp
  have hint : ∫ t in (0 : ℝ)..1, p.eval t = (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, q.eval x := by
    have hcongr : (∫ x in (-1 : ℝ)..1, q.eval x) =
        ∫ x in (-1 : ℝ)..1, p.eval ((1 / 2 : ℝ) * x + 1 / 2) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hq_eval x]; congr 1; ring
    rw [hcongr, hcomp]; ring
  rw [hint, integral_poly_eq_sum_lgrWeight M hq_deg, UnitRule.eval_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [gaussRadauUnitRule_weights, gaussRadauUnitRule_nodes, hq_eval, smul_eq_mul]; ring

/-- `gaussRadauUnitRule M` coincides with the interpolatory unit quadrature rule on its nodes. -/
theorem gaussRadauUnitRule_eq_interpolatoryUnitRule (M : ℕ) :
    gaussRadauUnitRule M = interpolatoryUnitRule (gaussRadauUnitRule M).nodes :=
  eq_interpolatoryUnitRule_of_isExactOfDegree (injective_gaussRadauUnitRule_nodes M)
    ((isExactOfDegree_gaussRadauUnitRule M).mono (by omega))

/-- The `ℓ¹` weight norm of `gaussRadauUnitRule M` equals `1`. -/
@[grind =]
theorem weightNorm_gaussRadauUnitRule (M : ℕ) :
    (gaussRadauUnitRule M).weightNorm = 1 := by
  rw [UnitRule.weightNorm_apply]
  have hpos := isPositive_gaussRadauUnitRule M
  rw [UnitRule.isPositive_iff] at hpos
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_pos (hpos j)]
  exact (isExactOfDegree_gaussRadauUnitRule M).sum_weights

/-! ### 3. Explicit Low-Order Formulas (`M = 0` and `M = 1`) -/

/-- Explicit `1`-point (`M = 0`) left-endpoint Gauss–Radau rule on `[0, 1]`:
nodes `![0]` and weights `![1]`. -/
theorem gaussRadauUnitRule_zero :
    gaussRadauUnitRule 0 = ⟨![(0 : ℝ)], ![(1 : ℝ)]⟩ := by
  ext j <;> fin_cases j <;> simp [lgrWeight_one_zero]

/-- Unique node of `gaussRadauUnitRule 0`. -/
theorem gaussRadauUnitRule_zero_nodes_zero : (gaussRadauUnitRule 0).nodes 0 = 0 := by
  rw [gaussRadauUnitRule_zero]; rfl

/-- Unique weight of `gaussRadauUnitRule 0`. -/
theorem gaussRadauUnitRule_zero_weights_zero : (gaussRadauUnitRule 0).weights 0 = 1 := by
  rw [gaussRadauUnitRule_zero]; rfl

/-- Explicit `2`-point (`M = 1`) left-endpoint Gauss–Radau rule on `[0, 1]`:
nodes `![0, 2 / 3]` and weights `![1 / 4, 3 / 4]`. -/
theorem gaussRadauUnitRule_one :
    gaussRadauUnitRule 1 = ⟨![(0 : ℝ), 2 / 3], ![(1 / 4 : ℝ), 3 / 4]⟩ := by
  ext j <;> fin_cases j
  · simp [lgrNode_two.1]
  · simp [lgrNode_two.2]; norm_num
  · simp [lgrWeight_two.1]; norm_num
  · simp [lgrWeight_two.2]; norm_num

/-- First node of `gaussRadauUnitRule 1`. -/
theorem gaussRadauUnitRule_one_nodes_zero : (gaussRadauUnitRule 1).nodes 0 = 0 := by
  rw [gaussRadauUnitRule_one]; rfl

/-- Second node of `gaussRadauUnitRule 1`. -/
theorem gaussRadauUnitRule_one_nodes_one : (gaussRadauUnitRule 1).nodes 1 = 2 / 3 := by
  rw [gaussRadauUnitRule_one]; rfl

/-- First weight of `gaussRadauUnitRule 1`. -/
theorem gaussRadauUnitRule_one_weights_zero : (gaussRadauUnitRule 1).weights 0 = 1 / 4 := by
  rw [gaussRadauUnitRule_one]; rfl

/-- Second weight of `gaussRadauUnitRule 1`. -/
theorem gaussRadauUnitRule_one_weights_one : (gaussRadauUnitRule 1).weights 1 = 3 / 4 := by
  rw [gaussRadauUnitRule_one]; rfl

/-! ### 4. Degree-`(2M + 1)` Sharpness and Concrete Witnesses -/

/-- **Degree-`(2M + 1)` sharpness of left Gauss–Radau quadrature**: for every `M : ℕ`, the
`(M + 1)`-point rule `gaussRadauUnitRule M` is not exact of degree `2 * M + 1`.
Explicitly, `p(X) = X * ∏ j ∈ Finset.univ.erase 0, (X - C (nodes j))^2` has degree `2 * M + 1`,
vanishes at all `M + 1` nodes of `gaussRadauUnitRule M`, and satisfies `∫_0^1 p(x) dx > 0`. -/
theorem not_isExactOfDegree_gaussRadauUnitRule (M : ℕ) :
    ¬ (gaussRadauUnitRule M).IsExactOfDegree (2 * M + 1) := by
  intro hexact
  let ξ : Fin (M + 1) → ℝ := (gaussRadauUnitRule M).nodes
  let s : Finset (Fin (M + 1)) := Finset.univ.erase 0
  let q : ℝ[X] := ∏ j ∈ s, (Polynomial.X - Polynomial.C (ξ j))
  let p : ℝ[X] := Polynomial.X * q ^ 2
  have hs_card : s.card = M := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (M + 1))),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hq_monic : q.Monic := Polynomial.monic_prod_X_sub_C ξ s
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hq_deg : q.natDegree = M := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (ξ j)),
      Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _, Finset.sum_const,
      smul_eq_mul, mul_one, hs_card]
  have hp_deg : p.natDegree = 2 * M + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq_ne),
      Polynomial.natDegree_X, Polynomial.natDegree_pow, hq_deg]
    omega
  have hp_eval : ∀ x : ℝ, p.eval x = x * (∏ j ∈ s, (x - ξ j)) ^ 2 := fun x ↦ by
    simp [p, q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
  have hquad_zero : (gaussRadauUnitRule M).eval (fun x ↦ p.eval x) = 0 := by
    rw [UnitRule.eval_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpj : p.eval (ξ j) = 0 := by
      rw [hp_eval]
      by_cases hj0 : j = 0
      · subst hj0; simp [ξ]
      · have hjs : j ∈ s := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
        have hprod : ∏ k ∈ s, (ξ j - ξ k) = 0 := Finset.prod_eq_zero hjs (sub_self _)
        rw [hprod]; ring
    change (gaussRadauUnitRule M).weights j • p.eval (ξ j) = 0
    rw [hpj, smul_zero]
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := fun x hx ↦ by
    rw [hp_eval]; exact mul_nonneg hx.1 (sq_nonneg _)
  have hq1_ne : q.eval 1 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact (gaussRadauUnitRule_nodes_lt_one M j).ne'
  have hp1_pos : 0 < p.eval 1 := by
    have hq1 : q.eval 1 = ∏ j ∈ s, (1 - ξ j) := by simp [q, Polynomial.eval_prod]
    rw [hp_eval, ← hq1, one_mul]
    exact sq_pos_of_ne_zero hq1_ne
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, p.eval x := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const p.continuous.continuousOn
      (fun x hx ↦ hnonneg x (Set.Ioc_subset_Icc_self hx))
      ⟨1, Set.right_mem_Icc.mpr zero_le_one, hp1_pos⟩
  have heq := hexact p hp_deg.le
  rw [hquad_zero] at heq
  exact hint_pos.ne heq

/-- Concrete exactness witness at `M = 1`: the `2`-point left Gauss–Radau rule integrates
quadratics (`degree ≤ 2`, in particular `X^2`) exactly. -/
theorem isExactOfDegree_gaussRadauUnitRule_one :
    (gaussRadauUnitRule 1).IsExactOfDegree 2 :=
  isExactOfDegree_gaussRadauUnitRule 1

/-- Concrete sharpness witness at `M = 1`: the `2`-point left Gauss–Radau rule is not exact of
degree `3`. -/
theorem not_isExactOfDegree_gaussRadauUnitRule_one :
    ¬ (gaussRadauUnitRule 1).IsExactOfDegree 3 :=
  not_isExactOfDegree_gaussRadauUnitRule 1

end Quadrature
