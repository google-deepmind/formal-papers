/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Right Legendre–Gauss–Radau Quadrature on `[0, 1]` and Radau IIA Collocation

Scales the `(M + 1)`-point flipped Legendre–Gauss–Radau quadrature rule from `[-1, 1]` to
`[0, 1]` (`Quadrature.radauRightUnitNodes`, `Quadrature.radauRightUnitRule`) and constructs the
`(M + 1)`-stage Radau IIA collocation Runge–Kutta Butcher tableau `ButcherTableau.radauCollocation`
for every `M : ℕ`:

1. **Unit-interval right Gauss–Radau quadrature**: affine scaling `(flgrNode (M + 1) j + 1) / 2`,
   equivalence with reflected left-Radau nodes `(1 - lgrNode (M + 1) j.rev) / 2`, strict
   monotonicity on `(0, 1]` with fixed right endpoint `τ M = 1`, weight identity
   `flgrWeight (M + 1) j / 2 > 0`, unit weight norm, and degree-`2M` polynomial exactness.
2. **Radau IIA collocation tableau**: identification with `backwardEulerTableau` at `M = 0`,
   Butcher simplifying assumptions $C(M + 1)$ and $B(2M + 1)$, classical order conditions through
   order `3`, and unconditional algebraic stability `(radauCollocation M).IsAlgebraicallyStable`
   for every `M : ℕ` proved via the exact Burrage–Butcher polynomial remainder identity using
   the Radau degree-`(2M + 1)` remainder polynomial `(X - 1) * P_M^{(1, 0)}(X)^2`.
3. **Concrete witnesses and Lobatto IIIA separation**: explicit `M = 1` (2-stage, 3rd-order)
   Radau IIA tableau `[5/12, -1/12; 3/4, 1/4]` with `IsAStable` and `IsLStable`, alongside the
   negative theorem showing that every collocation tableau on `[0, 1]` with `τ 0 = 0` and
   `weights 0 ≠ 0` (including `gaussLobattoUnitNodes M` for all `M ≥ 1`, even `M = 1`) fails
   algebraic stability.

## Main declarations

* `Quadrature.radauRightUnitNodes`, `Quadrature.radauRightUnitNodes_eq_reflected_lgrNode`,
  `Quadrature.strictMono_radauRightUnitNodes`, `Quadrature.injective_radauRightUnitNodes`,
  `Quadrature.radauRightUnitNodes_mem_Ioc`, `Quadrature.radauRightUnitNodes_pos`,
  `Quadrature.radauRightUnitNodes_last`, `Quadrature.radauRightUnitNodes_two_eq`.
* `Quadrature.radauRightUnitRule`, `Quadrature.radauRightUnitRule_weights_eq_flgrWeight_div_two`,
  `Quadrature.isPositive_radauRightUnitRule`, `Quadrature.isExactOfDegree_radauRightUnitRule`,
  `Quadrature.not_isExactOfDegree_radauRightUnitRule`, `Quadrature.weightNorm_radauRightUnitRule`,
  `Quadrature.radauRightUnitRule_two_weights`.
* `ButcherTableau.radauCollocation`, `ButcherTableau.radauCollocation_zero_eq_backwardEuler`,
  `ButcherTableau.radauCollocation_weights_pos`,
  `ButcherTableau.radauCollocation_last_row_eq_weights`,
  `ButcherTableau.radauCollocation_hasStageOrder`,
  `ButcherTableau.radauCollocation_hasQuadratureOrder`,
  `ButcherTableau.not_radauCollocation_hasQuadratureOrder`,
  `ButcherTableau.radauCollocation_isAlgebraicallyStable`,
  `ButcherTableau.radauCollocation_one_eq`, `ButcherTableau.radauCollocation_one_isLStable`,
  `ButcherTableau.radauCollocation_two_eq`,
  `ButcherTableau.not_isAlgebraicallyStable_collocation_of_node_zero`,
  `ButcherTableau.not_isAlgebraicallyStable_gaussLobattoCollocation`.

## References

* Pezzella Mario, *Stable Positive Integral Deferred Correction Methods for Positive Dynamical
  Systems*, arXiv:2606.29523 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix Polynomial Topology

namespace Quadrature

/-! ### Right Legendre–Gauss–Radau Nodes and Rule on `[0, 1]` -/

/-- The `(M + 1)`-point right Legendre–Gauss–Radau nodes on `(0, 1]`, obtained by scaling the
flipped Legendre–Gauss–Radau nodes `flgrNode (M + 1)` from `(-1, 1]` via `x ↦ (x + 1) / 2`. -/
@[expose] noncomputable def radauRightUnitNodes (M : ℕ) : Fin (M + 1) → ℝ :=
  fun j ↦ (flgrNode (M + 1) j + 1) / 2

theorem radauRightUnitNodes_def (M : ℕ) :
    radauRightUnitNodes M = fun j ↦ (flgrNode (M + 1) j + 1) / 2 := rfl

@[simp, grind =]
theorem radauRightUnitNodes_apply (M : ℕ) (j : Fin (M + 1)) :
    radauRightUnitNodes M j = (flgrNode (M + 1) j + 1) / 2 := rfl

/-- Reflected representation `(1 - lgrNode (M + 1) j.rev) / 2` in terms of standard left
Legendre–Gauss–Radau nodes on `[-1, 1)`. -/
theorem radauRightUnitNodes_eq_reflected_lgrNode (M : ℕ) (j : Fin (M + 1)) :
    radauRightUnitNodes M j = (1 - lgrNode (M + 1) j.rev) / 2 := by
  rw [radauRightUnitNodes_apply, flgrNode_eq_neg_lgrNode_rev]
  ring

/-- The right Gauss–Radau unit nodes `radauRightUnitNodes M` are strictly increasing. -/
theorem strictMono_radauRightUnitNodes (M : ℕ) : StrictMono (radauRightUnitNodes M) := by
  intro i j hij
  rw [radauRightUnitNodes_apply, radauRightUnitNodes_apply]
  linarith [strictMono_flgrNode (M + 1) hij]

/-- The right Gauss–Radau unit nodes `radauRightUnitNodes M` are pairwise distinct. -/
theorem injective_radauRightUnitNodes (M : ℕ) : Function.Injective (radauRightUnitNodes M) :=
  (strictMono_radauRightUnitNodes M).injective

/-- Every right Gauss–Radau unit node lies in `(0, 1]`. -/
theorem radauRightUnitNodes_mem_Ioc (M : ℕ) (j : Fin (M + 1)) :
    radauRightUnitNodes M j ∈ Set.Ioc (0 : ℝ) 1 := by
  have hmem := flgrNode_mem_Ioc (M + 1) j
  rw [radauRightUnitNodes_apply]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Every right Gauss–Radau unit node is strictly positive (`0 < τ j`). -/
theorem radauRightUnitNodes_pos (M : ℕ) (j : Fin (M + 1)) :
    0 < radauRightUnitNodes M j :=
  (radauRightUnitNodes_mem_Ioc M j).1

/-- Every right Gauss–Radau unit node lies in `[0, 1]`. -/
theorem radauRightUnitNodes_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    radauRightUnitNodes M j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (radauRightUnitNodes_mem_Ioc M j)

/-- The last right Gauss–Radau unit node equals `1`. -/
@[grind =]
theorem radauRightUnitNodes_last (M : ℕ) : radauRightUnitNodes M (Fin.last M) = 1 := by
  rw [radauRightUnitNodes_apply, flgrNode_last]; norm_num

/-- At `M = 0`, the unique right Gauss–Radau unit node is `1`. -/
theorem radauRightUnitNodes_zero_eq : radauRightUnitNodes 0 0 = 1 := by
  simpa using radauRightUnitNodes_last 0

/-- Explicit `M = 1` (2-point) right Gauss–Radau unit nodes: `1 / 3` and `1`. -/
theorem radauRightUnitNodes_one_eq :
    radauRightUnitNodes 1 0 = 1 / 3 ∧ radauRightUnitNodes 1 1 = 1 := by
  have hfl := flgrNode_two
  refine ⟨?_, ?_⟩
  · rw [radauRightUnitNodes_apply, hfl.1]; norm_num
  · rw [radauRightUnitNodes_apply, hfl.2]; norm_num

/-- Explicit `M = 2` (3-point) right Gauss–Radau unit nodes:
`![(4 - √6) / 10, (4 + √6) / 10, 1]`. -/
theorem radauRightUnitNodes_two_eq :
    radauRightUnitNodes 2 = ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1] := by
  have hpoly : ∀ x : ℝ, (Polynomial.jacobiPoly ℝ 1 0 2).eval x = (5 * x ^ 2 + 2 * x - 1) / 2 := by
    intro x
    rw [Polynomial.jacobiPoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, pow_zero, mul_one, pow_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]
    have hc1 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 0 = 1 := by simp
    have hc2 : Ring.choose ((2 : ℕ) : ℝ) 2 = 1 := by
      rw [Ring.choose_natCast]; norm_num
    have hc3 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 1 = 3 := by
      rw [show (1 : ℝ) + (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
    have hc4 : Ring.choose ((2 : ℕ) : ℝ) 1 = 2 := by
      rw [Ring.choose_natCast]; norm_num
    have hc5 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 2 = 3 := by
      rw [show (1 : ℝ) + (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
    have hc6 : Ring.choose ((2 : ℕ) : ℝ) 0 = 1 := by simp
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    ring
  let r₀ : ℝ := (-1 - Real.sqrt 6) / 5
  let r₁ : ℝ := (-1 + Real.sqrt 6) / 5
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hne : Polynomial.jacobiPoly ℝ 1 0 2 ≠ 0 :=
    Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 2
  have hev₀ : (Polynomial.jacobiPoly ℝ 1 0 2).eval r₀ = 0 := by
    rw [hpoly]; dsimp [r₀]; linear_combination (1 / 10 : ℝ) * hsq
  have hev₁ : (Polynomial.jacobiPoly ℝ 1 0 2).eval r₁ = 0 := by
    rw [hpoly]; dsimp [r₁]; linear_combination (1 / 10 : ℝ) * hsq
  obtain ⟨k₀, hk₀⟩ := (Polynomial.mem_roots_jacobiPoly_iff_exists_jacobiZero
    (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 0)).mp
    (Polynomial.mem_roots'.mpr ⟨hne, hev₀⟩)
  obtain ⟨k₁, hk₁⟩ := (Polynomial.mem_roots_jacobiPoly_iff_exists_jacobiZero
    (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 0)).mp
    (Polynomial.mem_roots'.mpr ⟨hne, hev₁⟩)
  have hr₀₁ : r₀ < r₁ := by
    have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [r₀, r₁]; linarith
  have hk_lt : k₀ < k₁ := by
    by_contra hle
    have hle' : Polynomial.jacobiZero 1 0 2 k₁ ≤ Polynomial.jacobiZero 1 0 2 k₀ :=
      (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) 2).monotone (not_lt.mp hle)
    linarith [hk₀, hk₁, hr₀₁]
  have hk₀_zero : k₀ = 0 := by fin_cases k₀ <;> fin_cases k₁ <;> simp_all
  have hk₁_one : k₁ = 1 := by fin_cases k₀ <;> fin_cases k₁ <;> simp_all
  subst hk₀_zero hk₁_one
  ext j; fin_cases j
  · change (flgrNode 3 (0 : Fin 2).castSucc + 1) / 2 = (4 - Real.sqrt 6) / 10
    rw [flgrNode_castSucc 2 0, hk₀]
    dsimp [r₀]; ring
  · change (flgrNode 3 (1 : Fin 2).castSucc + 1) / 2 = (4 + Real.sqrt 6) / 10
    rw [flgrNode_castSucc 2 1, hk₁]
    dsimp [r₁]; ring
  · exact radauRightUnitNodes_last 2

/-- The `(M + 1)`-point right Legendre–Gauss–Radau quadrature rule on `[0, 1]`. -/
@[expose] noncomputable def radauRightUnitRule (M : ℕ) : UnitRule (M + 1) :=
  interpolatoryUnitRule (radauRightUnitNodes M)

theorem radauRightUnitRule_def (M : ℕ) :
    radauRightUnitRule M = interpolatoryUnitRule (radauRightUnitNodes M) := rfl

@[simp, grind =]
theorem radauRightUnitRule_nodes (M : ℕ) :
    (radauRightUnitRule M).nodes = radauRightUnitNodes M := rfl

@[simp, grind =]
theorem radauRightUnitRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (radauRightUnitRule M).weights j =
      ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ (radauRightUnitNodes M) j).eval t := rfl

/-- The weights of `radauRightUnitRule M` equal `flgrWeight (M + 1) j / 2`. -/
theorem radauRightUnitRule_weights_eq_flgrWeight_div_two (M : ℕ) (j : Fin (M + 1)) :
    (radauRightUnitRule M).weights j = flgrWeight (M + 1) j / 2 := by
  rw [radauRightUnitRule_weights, flgrWeight_def]
  have hrad : radauRightUnitNodes M = fun k ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * flgrNode (M + 1) k := by
    ext k; rw [radauRightUnitNodes_apply]; ring
  have haff : ∀ x : ℝ,
      (Lagrange.basis Finset.univ (radauRightUnitNodes M) j).eval ((1 / 2 : ℝ) * x + 1 / 2) =
        (Lagrange.basis Finset.univ (flgrNode (M + 1)) j).eval x := fun x ↦ by
    rw [hrad, add_comm ((1 / 2 : ℝ) * x)]
    exact Lagrange.eval_basis_affine (by norm_num : (1 / 2 : ℝ) ≠ 0) j x
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ (Lagrange.basis Finset.univ (radauRightUnitNodes M) j).eval t)
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
  simp only [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
    show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, inv_div, div_one] at hcomp
  have hint_eq :
      (∫ x in (-1 : ℝ)..1,
        (Lagrange.basis Finset.univ (radauRightUnitNodes M) j).eval ((1 / 2 : ℝ) * x + 1 / 2)) =
        ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (flgrNode (M + 1)) j).eval x :=
    intervalIntegral.integral_congr fun x _ ↦ haff x
  rw [hint_eq, smul_eq_mul] at hcomp
  linarith

/-- Every weight of `radauRightUnitRule M` is strictly positive. -/
theorem isPositive_radauRightUnitRule (M : ℕ) : (radauRightUnitRule M).IsPositive := fun j ↦ by
  rw [radauRightUnitRule_weights_eq_flgrWeight_div_two]
  exact div_pos (flgrWeight_pos (M + 1) j) two_pos

/-- Every node of `radauRightUnitRule M` lies in `[0, 1]`. -/
theorem isInUnitInterval_radauRightUnitRule (M : ℕ) :
    (radauRightUnitRule M).IsInUnitInterval :=
  radauRightUnitNodes_mem_Icc M

/-- **Right Gauss–Radau unit quadrature exactness**: `radauRightUnitRule M` integrates every
real polynomial of degree at most `2 * M` exactly over `[0, 1]`. -/
theorem isExactOfDegree_radauRightUnitRule (M : ℕ) :
    (radauRightUnitRule M).IsExactOfDegree (2 * M) := by
  intro p hp
  let q : ℝ[X] := p.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ))
  have hlin_deg : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)).natDegree ≤
      1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  have hq_deg : q.natDegree ≤ 2 * M :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin_deg)).trans (by simpa using hp)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval ((x + 1) / 2) := fun x ↦ by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; ring_nf
  have hquad := integral_poly_eq_sum_flgrWeight M hq_deg
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ p.eval t) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
  simp only [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
    show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, inv_div, div_one, smul_eq_mul] at hcomp
  have hint_eq :
      (∫ x in (-1 : ℝ)..1, q.eval x) = 2 * ∫ t in (0 : ℝ)..1, p.eval t := by
    rw [show (fun x : ℝ ↦ q.eval x) = fun x ↦ p.eval ((1 / 2 : ℝ) * x + 1 / 2) from
      funext fun x ↦ (hq_eval x).trans (by ring_nf)]
    rw [← hcomp]
  rw [UnitRule.eval_apply, radauRightUnitRule_nodes]
  have hsum_eq :
      (∑ j : Fin (M + 1), (radauRightUnitRule M).weights j • p.eval (radauRightUnitNodes M j)) =
        (∑ j : Fin (M + 1), flgrWeight (M + 1) j * q.eval (flgrNode (M + 1) j)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [radauRightUnitRule_weights_eq_flgrWeight_div_two, smul_eq_mul, hq_eval,
      radauRightUnitNodes_apply]
    ring
  rw [hsum_eq, ← hquad, hint_eq]
  ring

/-- Right Gauss–Radau unit quadrature exactness is sharp: `radauRightUnitRule M` fails
polynomial exactness at degree `2 * M + 1`. -/
theorem not_isExactOfDegree_radauRightUnitRule (M : ℕ) :
    ¬ (radauRightUnitRule M).IsExactOfDegree (2 * M + 1) := by
  intro hex
  obtain ⟨hdeg, hne⟩ := integral_ne_sum_flgrWeight_sharp M
  let p : ℝ[X] := (Polynomial.X - 1) * Polynomial.jacobiPoly ℝ 1 0 M ^ 2
  let q : ℝ[X] := p.comp (Polynomial.C 2 * Polynomial.X - 1)
  have hlin_deg : (Polynomial.C 2 * Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hq_deg : q.natDegree ≤ 2 * M + 1 :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin_deg)).trans
      (by simpa [p] using hdeg.le)
  have hq_eval : ∀ x : ℝ, p.eval x = q.eval ((1 / 2 : ℝ) * x + 1 / 2) := fun x ↦ by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring_nf
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ q.eval t) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
  simp only [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
    show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, inv_div, div_one, smul_eq_mul] at hcomp
  have hint_eq : (∫ x in (-1 : ℝ)..1, p.eval x) = 2 * ∫ t in (0 : ℝ)..1, q.eval t := by
    rw [show (fun x : ℝ ↦ p.eval x) = fun x ↦ q.eval ((1 / 2 : ℝ) * x + 1 / 2) from
      funext hq_eval]
    exact hcomp
  have hsum_eq :
      (∑ j : Fin (M + 1), flgrWeight (M + 1) j * p.eval (flgrNode (M + 1) j)) =
        2 * (radauRightUnitRule M).eval (fun t ↦ q.eval t) := by
    rw [UnitRule.eval_apply, radauRightUnitRule_nodes, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [radauRightUnitRule_weights_eq_flgrWeight_div_two, smul_eq_mul,
      hq_eval (flgrNode (M + 1) j), radauRightUnitNodes_apply]
    ring
  exact hne (by rw [hint_eq, hsum_eq, hex q hq_deg])

/-- The `ℓ¹` weight norm of `radauRightUnitRule M` equals `1`. -/
theorem weightNorm_radauRightUnitRule (M : ℕ) : (radauRightUnitRule M).weightNorm = 1 :=
  UnitRule.weightNorm_eq_one_of_isPositive (isPositive_radauRightUnitRule M)
    (isExactOfDegree_radauRightUnitRule M)

/-- Closed-form final weight `(radauRightUnitRule M).weights (Fin.last M) = 1 / (M + 1)^2`. -/
theorem radauRightUnitRule_last_weight (M : ℕ) :
    (radauRightUnitRule M).weights (Fin.last M) = 1 / ((M : ℝ) + 1) ^ 2 := by
  rw [radauRightUnitRule_weights_eq_flgrWeight_div_two, flgrWeight_last]
  ring

/-- Explicit `M = 1` (2-point) right Gauss–Radau unit weights: `3 / 4` and `1 / 4`. -/
theorem radauRightUnitRule_one_weights :
    (radauRightUnitRule 1).weights 0 = 3 / 4 ∧
      (radauRightUnitRule 1).weights 1 = 1 / 4 := by
  rw [radauRightUnitRule_weights_eq_flgrWeight_div_two,
    radauRightUnitRule_weights_eq_flgrWeight_div_two, flgrWeight_two.1, flgrWeight_two.2]
  norm_num

/-- Explicit `M = 2` (3-point) right Gauss–Radau unit weights:
`![(16 - √6) / 36, (16 + √6) / 36, 1 / 9]`. -/
theorem radauRightUnitRule_two_weights :
    (radauRightUnitRule 2).weights =
      ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9] := by
  let w : Fin 3 → ℝ := ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9]
  let rule : UnitRule 3 := ⟨radauRightUnitNodes 2, w⟩
  have hrule_ex : rule.IsExactOfDegree 2 := by
    rw [UnitRule.isExactOfDegree_iff_pow]
    intro k hk
    have hnodes : rule.nodes = ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1] :=
      radauRightUnitNodes_two_eq
    rw [UnitRule.eval_apply, Fin.sum_univ_three, hnodes]
    dsimp [rule, w]
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    interval_cases k
    · norm_num; ring
    · norm_num; linear_combination (1 / 180 : ℝ) * hsq
    · norm_num; linear_combination (1 / 75 : ℝ) * hsq
  have heq : rule = radauRightUnitRule 2 :=
    eq_interpolatoryUnitRule_of_isExactOfDegree (injective_radauRightUnitNodes 2) hrule_ex
  exact (congrArg UnitRule.weights heq).symm

end Quadrature

/-! ### Radau IIA Collocation Runge–Kutta Butcher Tableau and Algebraic Stability -/

namespace ButcherTableau

/-- The `(M + 1)`-stage Radau IIA collocation Runge–Kutta Butcher tableau, defined as
`ButcherTableau.collocation (Quadrature.radauRightUnitNodes M)`. -/
@[expose] noncomputable def radauCollocation (M : ℕ) : ButcherTableau (M + 1) :=
  collocation (Quadrature.radauRightUnitNodes M)

theorem radauCollocation_def (M : ℕ) :
    radauCollocation M = collocation (Quadrature.radauRightUnitNodes M) := rfl

@[simp, grind =]
lemma radauCollocation_matrix_apply (M : ℕ) (m r : Fin (M + 1)) :
    (radauCollocation M).matrix m r =
      ∫ τ in (0 : ℝ)..Quadrature.radauRightUnitNodes M m,
        (Lagrange.basis Finset.univ (Quadrature.radauRightUnitNodes M) r).eval τ := rfl

@[simp, grind =]
lemma radauCollocation_weights_apply (M : ℕ) (r : Fin (M + 1)) :
    (radauCollocation M).weights r =
      ∫ τ in (0 : ℝ)..1,
        (Lagrange.basis Finset.univ (Quadrature.radauRightUnitNodes M) r).eval τ := rfl

@[simp, grind =]
lemma radauCollocation_nodes_apply (M : ℕ) (m : Fin (M + 1)) :
    (radauCollocation M).nodes m = Quadrature.radauRightUnitNodes M m := rfl

/-- The weights of `radauCollocation M` coincide with those of `Quadrature.radauRightUnitRule M`. -/
theorem radauCollocation_weights_eq_radauRightUnitRule (M : ℕ) :
    (radauCollocation M).weights = (Quadrature.radauRightUnitRule M).weights :=
  collocation_weights_eq_interpolatoryUnitRule (Quadrature.radauRightUnitNodes M)

/-- Every quadrature weight of `radauCollocation M` is strictly positive. -/
theorem radauCollocation_weights_pos (M : ℕ) (r : Fin (M + 1)) :
    0 < (radauCollocation M).weights r := by
  rw [radauCollocation_weights_eq_radauRightUnitRule]
  exact Quadrature.isPositive_radauRightUnitRule M r

/-- The `ℓ¹` weight norm of `radauCollocation M` equals `1`. -/
@[simp, grind =]
theorem radauCollocation_weightNorm (M : ℕ) : (radauCollocation M).weightNorm = 1 := by
  rw [radauCollocation_def, collocation_weightNorm_eq_interpolatoryUnitRule,
    ← Quadrature.radauRightUnitRule_def, Quadrature.weightNorm_radauRightUnitRule]

/-- Every `(M + 1)`-stage Radau IIA collocation tableau is stiffly accurate in the sense that its
terminal row equals its quadrature weight vector (`matrix (Fin.last M) = weights`). -/
theorem radauCollocation_last_row_eq_weights (M : ℕ) :
    (radauCollocation M).matrix (Fin.last M) = (radauCollocation M).weights := by
  ext r
  exact collocation_matrix_eq_weights_of_node_one (Quadrature.radauRightUnitNodes_last M) r

/-- Every Radau IIA collocation tableau is node-consistent (`∑ r, a_{mr} = c_m`). -/
theorem radauCollocation_isNodeConsistent (M : ℕ) : (radauCollocation M).IsNodeConsistent :=
  collocation_isNodeConsistent (Quadrature.injective_radauRightUnitNodes M)

/-- Every `(M + 1)`-stage Radau IIA collocation tableau satisfies the Butcher simplifying
assumption $C(M + 1)$ (`HasStageOrder (M + 1)`). -/
theorem radauCollocation_hasStageOrder (M : ℕ) : (radauCollocation M).HasStageOrder (M + 1) :=
  collocation_hasStageOrder (Quadrature.injective_radauRightUnitNodes M)

/-- Every `(M + 1)`-stage Radau IIA collocation tableau satisfies the Butcher simplifying
assumption $B(2M + 1)$ (`HasQuadratureOrder (2 * M + 1)`). -/
theorem radauCollocation_hasQuadratureOrder (M : ℕ) :
    (radauCollocation M).HasQuadratureOrder (2 * M + 1) :=
  collocation_hasQuadratureOrder (Quadrature.isExactOfDegree_radauRightUnitRule M)

/-- Sharpness of $B(2M + 1)$: `(radauCollocation M)` violates `HasQuadratureOrder (2 * M + 2)`. -/
theorem not_radauCollocation_hasQuadratureOrder (M : ℕ) :
    ¬ (radauCollocation M).HasQuadratureOrder (2 * M + 2) := by
  intro hB
  apply Quadrature.not_isExactOfDegree_radauRightUnitRule M
  rw [Quadrature.UnitRule.isExactOfDegree_iff_pow]
  intro k hk
  have hBk := hB (k + 1) (Nat.succ_pos k) (by omega)
  rw [Quadrature.UnitRule.eval_apply, Quadrature.radauRightUnitRule_nodes,
    ← radauCollocation_weights_eq_radauRightUnitRule]
  simpa [smul_eq_mul, Nat.cast_add, Nat.cast_one] using hBk

/-- Every Radau IIA collocation tableau satisfies the classical order-1 Butcher condition. -/
theorem radauCollocation_isOrderOne (M : ℕ) : (radauCollocation M).IsOrderOne :=
  collocation_isOrderOne (Quadrature.injective_radauRightUnitNodes M)

/-- Every `(M + 1)`-stage Radau IIA collocation tableau with `1 ≤ M` satisfies the classical
order-2 Butcher conditions. -/
theorem radauCollocation_isOrderTwo {M : ℕ} (hM : 1 ≤ M) : (radauCollocation M).IsOrderTwo :=
  collocation_isOrderTwo (Quadrature.isExactOfDegree_radauRightUnitRule M) (by omega)

/-- Every `(M + 1)`-stage Radau IIA collocation tableau with `1 ≤ M` satisfies the classical
order-3 Butcher conditions. -/
theorem radauCollocation_isOrderThree {M : ℕ} (hM : 1 ≤ M) : (radauCollocation M).IsOrderThree :=
  collocation_isOrderThree (Quadrature.injective_radauRightUnitNodes M)
    (Quadrature.isExactOfDegree_radauRightUnitRule M) (by omega) hM

/-- The `1`-stage Radau IIA collocation tableau (`M = 0`) coincides identically with
`backwardEulerTableau`. -/
theorem radauCollocation_zero_eq_backwardEuler :
    radauCollocation 0 = backwardEulerTableau := by
  have h1 : (1 : ℝ) = Quadrature.radauRightUnitNodes 0 0 :=
    Quadrature.radauRightUnitNodes_zero_eq.symm
  ext i j
  · fin_cases i; fin_cases j
    change (radauCollocation 0).matrix 0 0 = backwardEulerTableau.matrix 0 0
    rw [radauCollocation_matrix_apply, backwardEulerTableau_matrix_apply, ← h1, Lagrange.basis]
    simp
  · fin_cases i
    change (radauCollocation 0).weights 0 = backwardEulerTableau.weights 0
    rw [radauCollocation_weights_apply, backwardEulerTableau_weights_apply, Lagrange.basis]
    simp
  · fin_cases i
    change Quadrature.radauRightUnitNodes 0 0 = 1
    exact h1.symm

private lemma poly_antideriv_zero_spec (p : ℝ[X]) :
    ∃ P : ℝ[X],
      P.derivative = p ∧ P.eval 0 = 0 ∧
      P.coeff (p.natDegree + 1) = p.coeff p.natDegree / ((p.natDegree : ℝ) + 1) ∧
      P.natDegree ≤ p.natDegree + 1 := by
  let P : ℝ[X] := ∑ k ∈ range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
  have hderiv : P.derivative = p := by
    dsimp only [P]
    rw [Polynomial.derivative_sum]
    have hterm : ∀ k ∈ range (p.natDegree + 1),
        (Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).derivative =
          Polynomial.C (p.coeff k) * Polynomial.X ^ k := fun k _ ↦ by
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
      push_cast
      rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hk]
    rw [Finset.sum_congr rfl hterm, ← p.as_sum_range_C_mul_X_pow]
  have hev0 : P.eval 0 = 0 := by
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  have hcoeff : P.coeff (p.natDegree + 1) = p.coeff p.natDegree / ((p.natDegree : ℝ) + 1) := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single p.natDegree]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp_all
    · intro k hk hkne
      have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · omega
      · rfl
    · intro hmem; exact absurd (mem_range.mpr (Nat.lt_succ_self p.natDegree)) hmem
  have hdeg : P.natDegree ≤ p.natDegree + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow (k + 1)).le.trans
      (by omega))
  exact ⟨P, hderiv, hev0, hcoeff, hdeg⟩

private lemma radau_remainder_poly_props (M : ℕ) :
    let J : ℝ[X] := Polynomial.jacobiPoly ℝ 1 0 M
    let R : ℝ[X] := (Polynomial.X - 1) * (J.comp (Polynomial.C 2 * Polynomial.X - 1)) ^ 2
    (∀ j : Fin (M + 1), R.eval (Quadrature.radauRightUnitNodes M j) = 0) ∧
      R.natDegree = 2 * M + 1 ∧ 0 < R.coeff (2 * M + 1) ∧
      ∫ s in (0 : ℝ)..1, R.eval s = -Polynomial.jacobiNormSq 1 0 M / 4 := by
  intro J R
  let K0 : ℝ[X] := Polynomial.jacobiPoly ℝ 1 0 M
  let S : ℝ[X] := (Polynomial.X - 1) * K0 ^ 2
  have hK0_ne : K0 ≠ 0 := Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 M
  have hK0_deg : K0.natDegree = M :=
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) M
  have hK0_lc : 0 < K0.coeff M := by
    have hself := Polynomial.coeff_jacobiPoly_self ℝ 1 0 M
    have hchoose : 0 < Ring.choose ((1 : ℝ) + 0 + 2 * (M : ℝ)) M := by
      have heq : (1 : ℝ) + 0 + 2 * (M : ℝ) = ((2 * M + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq, Ring.choose_natCast]
      exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    simpa [K0, hself] using div_pos hchoose (pow_pos two_pos M)
  have hvanish : ∀ j : Fin (M + 1), R.eval (Quadrature.radauRightUnitNodes M j) = 0 := fun j ↦ by
    have hfl :=
      (Quadrature.eval_jacobiPoly_sub_prev_eq_zero_iff M (Quadrature.flgrNode (M + 1) j)).mpr
        ⟨j, rfl⟩
    rw [Quadrature.jacobiPoly_zero_zero_sub_prev] at hfl
    have hev_s : S.eval (Quadrature.flgrNode (M + 1) j) = 0 := by
      simp only [S, Polynomial.eval_mul, Polynomial.eval_pow]
      rw [sq, ← mul_assoc]
      dsimp only [K0]
      simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        zero_mul]
        using congrArg (· * (Polynomial.jacobiPoly ℝ 1 0 M).eval (Quadrature.flgrNode (M + 1) j))
          hfl
    have hR_eval : R.eval (Quadrature.radauRightUnitNodes M j) =
        S.eval (Quadrature.flgrNode (M + 1) j) / 2 := by
      have harg : 2 * Quadrature.radauRightUnitNodes M j - 1 = Quadrature.flgrNode (M + 1) j := by
        rw [Quadrature.radauRightUnitNodes_apply]; ring
      have harg1 : Quadrature.radauRightUnitNodes M j - 1 =
          (Quadrature.flgrNode (M + 1) j - 1) / 2 := by
        rw [Quadrature.radauRightUnitNodes_apply]; ring
      simp only [R, S, J, K0, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_C, harg]
      rw [harg1]; ring
    rw [hR_eval, hev_s, zero_div]
  have hlin_deg : (Polynomial.C 2 * Polynomial.X - 1 : ℝ[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, ← Polynomial.C_neg]
    exact Polynomial.natDegree_linear (by norm_num)
  have hcomp_ne : K0.comp (Polynomial.C 2 * Polynomial.X - 1) ≠ 0 := by
    intro h0
    have hcomp1 := congrArg (Polynomial.eval (1 : ℝ)) h0
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at hcomp1
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hcomp1
    have h1 := Polynomial.eval_one_jacobiPoly ℝ 1 0 M
    rw [show K0.eval 1 = (Polynomial.jacobiPoly ℝ 1 0 M).eval 1 from rfl, h1] at hcomp1
    have hpos : (0 : ℝ) < Ring.choose ((1 : ℝ) + M) M := by
      rw [show (1 : ℝ) + (M : ℝ) = ((M + 1 : ℕ) : ℝ) by push_cast; ring,
        Ring.choose_natCast, Nat.choose_succ_self_right]
      positivity
    linarith
  have hcomp_deg : (K0.comp (Polynomial.C 2 * Polynomial.X - 1)).natDegree = M := by
    rw [Polynomial.natDegree_comp, hK0_deg, hlin_deg, mul_one]
  have hcomp_lc : (K0.comp (Polynomial.C 2 * Polynomial.X - 1)).coeff M =
      K0.coeff M * (2 : ℝ) ^ M := by
    have hlc := Polynomial.leadingCoeff_comp (p := K0) (q := Polynomial.C 2 * Polynomial.X - 1)
      (by rw [hlin_deg]; omega)
    have hq_lc : (Polynomial.C 2 * Polynomial.X - 1 : ℝ[X]).leadingCoeff = 2 := by
      rw [sub_eq_add_neg, ← Polynomial.C_1, ← Polynomial.C_neg]
      exact Polynomial.leadingCoeff_linear (by norm_num)
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hcomp_deg, hK0_deg, hq_lc] at hlc
    exact hlc
  have hX1_ne : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this
  have hX1_deg : (Polynomial.X - 1 : ℝ[X]).natDegree = 1 := by
    rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_sub_C (1 : ℝ)
  have hX1_lc : (Polynomial.X - 1 : ℝ[X]).leadingCoeff = 1 := by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C (1 : ℝ) |>.leadingCoeff
  have hR_deg : R.natDegree = 2 * M + 1 := by
    dsimp only [R]
    rw [Polynomial.natDegree_mul hX1_ne (pow_ne_zero 2 hcomp_ne), hX1_deg,
      Polynomial.natDegree_pow, hcomp_deg]
    omega
  have hR_lc : 0 < R.coeff (2 * M + 1) := by
    dsimp only [R]
    rw [← hR_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hX1_lc, one_mul,
      Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff, hcomp_deg, hcomp_lc]
    exact sq_pos_of_pos (mul_pos hK0_lc (pow_pos two_pos M))
  have hint : ∫ s in (0 : ℝ)..1, R.eval s = -Polynomial.jacobiNormSq 1 0 M / 4 := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := fun s ↦ R.eval s) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
    simp only [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, inv_div, div_one, smul_eq_mul] at hcomp
    have hfun : (fun x : ℝ ↦ R.eval ((1 / 2 : ℝ) * x + 1 / 2)) =
        fun x ↦ (-1 / 2 : ℝ) * (Polynomial.jacobiWeight 1 0 x * K0.eval x ^ 2) := by
      ext x
      have hx : 2 * ((1 / 2 : ℝ) * x + 1 / 2) - 1 = x := by ring
      have hx1 : ((1 / 2 : ℝ) * x + 1 / 2) - 1 = -((1 - x) / 2) := by ring
      simp only [R, J, K0, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_C, hx, hx1,
        Polynomial.jacobiWeight_def, Real.rpow_one, Real.rpow_zero, mul_one]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, ← Polynomial.jacobiNormSq_def] at hcomp
    linarith
  exact ⟨hvanish, hR_deg, hR_lc, hint⟩

/-- **Unconditional algebraic stability of Radau IIA collocation**: for every `M : ℕ`, the
`(M + 1)`-stage right Legendre–Gauss–Radau collocation tableau `radauCollocation M` is
algebraically stable (`weights j ≥ 0` and Burrage–Butcher matrix `M ⪰ 0`). -/
theorem radauCollocation_isAlgebraicallyStable (M : ℕ) :
    (radauCollocation M).IsAlgebraicallyStable := by
  rw [isAlgebraicallyStable_iff]
  refine ⟨fun j ↦ (radauCollocation_weights_pos M j).le, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(radauCollocation M).isHermitian_burrageButcherMatrix, fun v ↦ ?_⟩
  let τ : Fin (M + 1) → ℝ := Quadrature.radauRightUnitNodes M
  have hτ : Function.Injective τ := Quadrature.injective_radauRightUnitNodes M
  let p : ℝ[X] := ∑ j : Fin (M + 1), Polynomial.C (v j) * Lagrange.basis Finset.univ τ j
  have hp_deg : p.natDegree ≤ M := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    have hb_deg := Lagrange.natDegree_basis (s := (Finset.univ : Finset (Fin (M + 1)))) hτ.injOn
      (Finset.mem_univ j)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hb_deg
    exact (Polynomial.natDegree_C_mul_le _ _).trans hb_deg.le
  have hp_eval : ∀ j : Fin (M + 1), p.eval (τ j) = v j := fun j ↦ by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self hτ.injOn (Finset.mem_univ j), mul_one]
    · intro k _ hkj
      rw [Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  obtain ⟨P, hP_deriv, hP_zero, hP_coeff, hP_deg⟩ := poly_antideriv_zero_spec p
  have hP_int : ∀ t : ℝ, P.eval t = ∫ s in (0 : ℝ)..t, p.eval s := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hP_deriv ▸ P.hasDerivAt x : HasDerivAt (fun z ↦ P.eval z) (p.eval x) x))
      (p.continuous.intervalIntegrable 0 t)
    rw [hftc, hP_zero, sub_zero]
  have hP_node : ∀ j : Fin (M + 1), P.eval (τ j) =
      ∑ l : Fin (M + 1), (radauCollocation M).matrix j l * v l := fun j ↦ by
    rw [hP_int (τ j)]
    have hcol := collocation_sum_matrix_mul_eval_poly hτ hp_deg j
    simp_rw [hp_eval] at hcol
    exact hcol.symm
  have hP_one : P.eval 1 = ∑ j : Fin (M + 1), (radauCollocation M).weights j * v j := by
    rw [hP_int 1]
    have hex := Quadrature.isExactOfDegree_radauRightUnitRule M p (hp_deg.trans (by omega))
    rw [Quadrature.UnitRule.eval_apply, Quadrature.radauRightUnitRule_nodes,
      ← radauCollocation_weights_eq_radauRightUnitRule] at hex
    simp_rw [smul_eq_mul, show ∀ j, p.eval (Quadrature.radauRightUnitNodes M j) = v j from hp_eval]
      at hex
    exact hex.symm
  have hquad_form :
      dotProduct v ((radauCollocation M).burrageButcherMatrix *ᵥ v) =
        2 * ∑ j : Fin (M + 1), (radauCollocation M).weights j * (P * p).eval (τ j) -
          (P.eval 1) ^ 2 := by
    have hsum1 : dotProduct v ((radauCollocation M).burrageButcherMatrix *ᵥ v) =
        ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
          v i * ((radauCollocation M).burrageButcherMatrix i j * v j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsum2 : (∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
          v i * ((radauCollocation M).burrageButcherMatrix i j * v j)) =
        2 * (∑ i : Fin (M + 1), (radauCollocation M).weights i * v i * P.eval (τ i)) -
          (∑ i : Fin (M + 1), (radauCollocation M).weights i * v i) ^ 2 := by
      simp_rw [burrageButcherMatrix_apply, radauCollocation_weights_apply,
        radauCollocation_matrix_apply]
      have hterm : ∀ i j : Fin (M + 1),
          v i * (((radauCollocation M).weights i * (radauCollocation M).matrix i j +
            (radauCollocation M).weights j * (radauCollocation M).matrix j i -
            (radauCollocation M).weights i * (radauCollocation M).weights j) * v j) =
          (radauCollocation M).weights i * v i * ((radauCollocation M).matrix i j * v j) +
            (radauCollocation M).weights j * v j * ((radauCollocation M).matrix j i * v i) -
            ((radauCollocation M).weights i * v i) * ((radauCollocation M).weights j * v j) := by
        intro i j; ring
      simp only [← radauCollocation_weights_apply, ← radauCollocation_matrix_apply, hterm,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
            (radauCollocation M).weights j * v j * ((radauCollocation M).matrix j i * v i)) =
          ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
            (radauCollocation M).weights i * v i * ((radauCollocation M).matrix i j * v j) := by
        rw [Finset.sum_comm]
      rw [hswap]
      simp_rw [← Finset.mul_sum, ← hP_node, sq, ← Finset.sum_mul]
      ring
    rw [hsum1, hsum2, ← hP_one]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, hp_eval]; ring
  have hPp_int : (P.eval 1) ^ 2 = 2 * ∫ s in (0 : ℝ)..1, (P * p).eval s := by
    have hderiv_sq : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (P.eval t) ^ 2 / 2) ((P * p).eval x) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ P.eval t) (p.eval x) x := hP_deriv ▸ P.hasDerivAt x
      simpa using ((hd.pow 2).div_const 2).congr_deriv (by simp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq
      ((P * p).continuous.intervalIntegrable 0 1)
    rw [hP_zero] at hftc
    linarith
  let R : ℝ[X] := (Polynomial.X - 1) *
    ((Polynomial.jacobiPoly ℝ 1 0 M).comp (Polynomial.C 2 * Polynomial.X - 1)) ^ 2
  obtain ⟨hR_vanish, hR_deg, hR_lc, hR_int⟩ := radau_remainder_poly_props M
  let α : ℝ := (P * p).coeff (2 * M + 1) / R.coeff (2 * M + 1)
  have hPp_coeff : (P * p).coeff (2 * M + 1) = (p.coeff M) ^ 2 / ((M : ℝ) + 1) := by
    have hsum : (P * p).coeff (2 * M + 1) =
        ∑ ij ∈ Finset.antidiagonal (2 * M + 1), P.coeff ij.1 * p.coeff ij.2 :=
      Polynomial.coeff_mul P p (2 * M + 1)
    rw [hsum, Finset.sum_eq_single (M + 1, M)]
    · by_cases hnd : p.natDegree = M
      · rw [← hnd, hP_coeff, hnd]; ring
      · have hlt : p.natDegree < M := lt_of_le_of_ne hp_deg hnd
        have hpM : p.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        have hPM1 : P.coeff (M + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt (Nat.add_lt_add_right hlt 1))
        rw [hpM, hPM1]; ring
    · rintro ⟨a, b⟩ hab hne
      have hab_eq : a + b = 2 * M + 1 := Finset.mem_antidiagonal.mp hab
      have hne' : a ≠ M + 1 ∨ b ≠ M := by
        by_contra hcon; push Not at hcon; exact hne (Prod.ext hcon.1 hcon.2)
      have hcases : M < b ∨ M + 1 < a := by omega
      rcases hcases with hb | ha
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg hb), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hP_deg.trans (Nat.add_le_add_right hp_deg 1)) ha), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (by omega : (M + 1) + M = 2 * M + 1)) hmem
  have hα_nonneg : 0 ≤ α := by
    dsimp only [α]; rw [hPp_coeff]
    exact div_nonneg (div_nonneg (sq_nonneg _) (by positivity)) hR_lc.le
  let q : ℝ[X] := P * p - Polynomial.C α * R
  have hq_deg : q.natDegree ≤ 2 * M := by
    have hPp_deg : (P * p).natDegree ≤ 2 * M + 1 :=
      Polynomial.natDegree_mul_le.trans (by omega)
    have hCR_deg : (Polynomial.C α * R).natDegree ≤ 2 * M + 1 :=
      (Polynomial.natDegree_C_mul_le α R).trans hR_deg.le
    have hq_le : q.natDegree ≤ 2 * M + 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hPp_deg hCR_deg)
    have hq_top : q.coeff (2 * M + 1) = 0 := by
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, α]
      rw [div_mul_cancel₀ _ hR_lc.ne', sub_self]
    by_contra hgt
    have hq_eq : q.natDegree = 2 * M + 1 := by omega
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_eq
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      (by rw [Polynomial.leadingCoeff, hq_eq]; exact hq_top)
  have hq_exact := Quadrature.isExactOfDegree_radauRightUnitRule M q hq_deg
  have hq_sum :
      (Quadrature.radauRightUnitRule M).eval (fun t ↦ q.eval t) =
        ∑ j : Fin (M + 1), (radauCollocation M).weights j * (P * p).eval (τ j) := by
    rw [Quadrature.UnitRule.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← radauCollocation_weights_eq_radauRightUnitRule, Quadrature.radauRightUnitRule_nodes,
      smul_eq_mul]
    congr 1
    dsimp only [q]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [R]
    rw [hR_vanish j, mul_zero, sub_zero]
  have hq_int :
      ∫ t in (0 : ℝ)..1, q.eval t =
        (∫ t in (0 : ℝ)..1, (P * p).eval t) - α * ∫ t in (0 : ℝ)..1, R.eval t := by
    have h1 : (fun t : ℝ ↦ q.eval t) = fun t ↦ (P * p).eval t - α * R.eval t := by
      ext t; simp [q]
    rw [h1, intervalIntegral.integral_sub ((P * p).continuous.intervalIntegrable 0 1)
      ((R.continuous.const_mul α).intervalIntegrable 0 1), intervalIntegral.integral_const_mul]
  rw [star_trivial, hquad_form, hPp_int, ← hq_sum, hq_exact, hq_int, hR_int]
  have hnorm_nonneg : 0 ≤ Polynomial.jacobiNormSq 1 0 M :=
    (Polynomial.jacobiNormSq_pos (by norm_num) (by norm_num) M).le
  linarith [mul_nonneg hα_nonneg hnorm_nonneg]

/-! ### Concrete `[Nontrivial]` Witnesses and Lobatto IIIA Non-Algebraic-Stability -/

/-- Explicit `2`-stage (`M = 1`, order `3`) Radau IIA Butcher tableau:
`matrix = ![![5/12, -1/12], ![3/4, 1/4]]`, `weights = ![3/4, 1/4]`, `nodes = ![1/3, 1]`. -/
theorem radauCollocation_one_eq :
    radauCollocation 1 =
      ⟨Matrix.of ![![(5 / 12 : ℝ), -1 / 12], ![3 / 4, 1 / 4]],
        ![(3 / 4 : ℝ), 1 / 4], ![(1 / 3 : ℝ), 1]⟩ := by
  have hnodes : Quadrature.radauRightUnitNodes 1 = ![(1 / 3 : ℝ), 1] := by
    ext j; fin_cases j
    · exact Quadrature.radauRightUnitNodes_one_eq.1
    · exact Quadrature.radauRightUnitNodes_one_eq.2
  have hw : (radauCollocation 1).weights = ![(3 / 4 : ℝ), 1 / 4] := by
    rw [radauCollocation_weights_eq_radauRightUnitRule]
    ext j; fin_cases j
    · exact Quadrature.radauRightUnitRule_one_weights.1
    · exact Quadrature.radauRightUnitRule_one_weights.2
  have hmat : (radauCollocation 1).matrix =
      Matrix.of ![![(5 / 12 : ℝ), -1 / 12], ![3 / 4, 1 / 4]] := by
    have h00 : (radauCollocation 1).matrix 0 0 + (radauCollocation 1).matrix 0 1 = 1 / 3 := by
      have hc := radauCollocation_isNodeConsistent 1 0
      rw [radauCollocation_nodes_apply, hnodes, Fin.sum_univ_two] at hc
      simpa using hc.symm
    have h01 : (radauCollocation 1).matrix 0 0 * (1 / 3 : ℝ) +
        (radauCollocation 1).matrix 0 1 * 1 = (1 / 3 : ℝ) ^ 2 / 2 := by
      have hs := (hasStageOrder_iff.mp (radauCollocation_hasStageOrder 1)) 0 2 (by omega) (by omega)
      rw [Fin.sum_univ_two] at hs
      simp only [radauCollocation_nodes_apply, hnodes] at hs
      norm_num at hs ⊢
      exact hs
    have hrow1 : ∀ j : Fin 2, (radauCollocation 1).matrix 1 j = (radauCollocation 1).weights j :=
      fun j ↦ by
        rw [radauCollocation_def, collocation_matrix_eq_weights_of_node_one (by rw [hnodes]; rfl) j]
    ext i j; fin_cases i <;> fin_cases j
    · change (radauCollocation 1).matrix 0 0 = 5 / 12; linarith
    · change (radauCollocation 1).matrix 0 1 = -1 / 12; linarith
    · change (radauCollocation 1).matrix 1 0 = 3 / 4; rw [hrow1 0, hw]; rfl
    · change (radauCollocation 1).matrix 1 1 = 1 / 4; rw [hrow1 1, hw]; rfl
  exact ButcherTableau.ext hmat hw hnodes

/-- The `2`-stage Radau IIA tableau `radauCollocation 1` is `A`-stable and `L`-stable. -/
theorem radauCollocation_one_isLStable : (radauCollocation 1).IsLStable := by
  have hdet_pencil : ∀ z : ℂ, z.re ≤ 0 → ((radauCollocation 1).stabilityPencil z).det ≠ 0 := by
    intro z hz h0
    have hdet : ((radauCollocation 1).stabilityPencil z).det = 1 - 2 / 3 * z + z ^ 2 / 6 := by
      rw [radauCollocation_one_eq, Matrix.det_fin_two]
      simp [stabilityPencil_apply]
      ring
    rw [hdet] at h0
    have hmul : z ^ 2 - 4 * z + 6 = 0 := by linear_combination 6 * h0
    have hsq : (z - 2) ^ 2 = -2 := by linear_combination hmul
    have hre := congrArg Complex.re hsq
    have him := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.re_ofNat, Complex.im_ofNat, sub_zero, Complex.neg_re, Complex.neg_im,
      neg_zero] at hre him
    have hzre2 : z.re - 2 < 0 := by linarith
    have him0 : z.im = 0 := by nlinarith
    rw [him0] at hre
    nlinarith
  have hA : (radauCollocation 1).IsAStable :=
    (radauCollocation_isAlgebraicallyStable 1).isAStable hdet_pencil
  refine ⟨hA, (radauCollocation 1).tendsto_stabilityFunction_cobounded_zero ?_
    ⟨1, fun j ↦ ?_⟩⟩
  · have hdet : (radauCollocation 1).matrix.det = 1 / 6 := by
      rw [radauCollocation_one_eq, Matrix.det_fin_two]
      norm_num
    exact isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)
  · rw [radauCollocation_one_eq]; fin_cases j <;> rfl

/-- Explicit `3`-stage (`M = 2`, order `5`) Radau IIA Butcher tableau in closed form. -/
theorem radauCollocation_two_eq :
    radauCollocation 2 =
      ⟨Matrix.of
          ![![(88 - 7 * Real.sqrt 6) / 360, (296 - 169 * Real.sqrt 6) / 1800,
              (-2 + 3 * Real.sqrt 6) / 225],
            ![(296 + 169 * Real.sqrt 6) / 1800, (88 + 7 * Real.sqrt 6) / 360,
              (-2 - 3 * Real.sqrt 6) / 225],
            ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9]],
        ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9],
        ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1]⟩ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![(88 - 7 * Real.sqrt 6) / 360, (296 - 169 * Real.sqrt 6) / 1800,
        (-2 + 3 * Real.sqrt 6) / 225],
      ![(296 + 169 * Real.sqrt 6) / 1800, (88 + 7 * Real.sqrt 6) / 360,
        (-2 - 3 * Real.sqrt 6) / 225],
      ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9]]
  let c : Fin 3 → ℝ := Quadrature.radauRightUnitNodes 2
  have hc_eq : c = ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1] :=
    Quadrature.radauRightUnitNodes_two_eq
  have hw_eq : (radauCollocation 2).weights =
      ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9] := by
    rw [radauCollocation_weights_eq_radauRightUnitRule, Quadrature.radauRightUnitRule_two_weights]
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by
    rw [show Real.sqrt 6 ^ 3 = Real.sqrt 6 ^ 2 * Real.sqrt 6 by ring, hsq]
  have hpow : ∀ i : Fin 3, ∀ k : ℕ, k < 3 →
      ∑ j : Fin 3, A i j * c j ^ k = c i ^ (k + 1) / ((k : ℝ) + 1) := by
    intro i k hk
    rw [Fin.sum_univ_three, hc_eq]
    fin_cases i <;> interval_cases k <;> norm_num [A] <;> ring_nf
    · rw [hsq]; ring
    · rw [hcube, hsq]; ring
    · rw [hsq]; ring
    · rw [hcube, hsq]; ring
    · rw [hsq]; ring
    · rw [hsq]; ring
  have hpoly : ∀ i : Fin 3, ∀ q : ℝ[X], q.natDegree ≤ 2 →
      ∑ j : Fin 3, A i j * q.eval (c j) = ∫ τ in (0 : ℝ)..c i, q.eval τ := by
    intro i q hq
    have hev : ∀ x : ℝ, q.eval x = ∑ k ∈ Finset.range 3, q.coeff k * x ^ k :=
      fun x ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
    simp_rw [hev, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hint_sum : (∫ τ in (0 : ℝ)..c i, ∑ k ∈ Finset.range 3, q.coeff k * τ ^ k) =
        ∑ k ∈ Finset.range 3, ∫ τ in (0 : ℝ)..c i, q.coeff k * τ ^ k :=
      intervalIntegral.integral_finsetSum fun k _ ↦
        (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 (c i)
    rw [hint_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkc : k < 3 := Finset.mem_range.mp hk
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, ← hpow i k hkc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmat : (radauCollocation 2).matrix = A := by
    ext i r
    let b : ℝ[X] := Lagrange.basis Finset.univ c r
    have hinj : Function.Injective c := Quadrature.injective_radauRightUnitNodes 2
    have hb_deg : b.natDegree ≤ 2 := by
      have hb := Lagrange.natDegree_basis (s := (Finset.univ : Finset (Fin 3))) hinj.injOn
        (Finset.mem_univ r)
      simpa using hb.le
    have hcol := collocation_sum_matrix_mul_eval_poly hinj hb_deg i
    have hA := hpoly i b hb_deg
    have hb_lhs : ∑ j : Fin 3, (radauCollocation 2).matrix i j * b.eval (c j) =
        (radauCollocation 2).matrix i r := by
      rw [Finset.sum_eq_single r]
      · dsimp only [b]
        rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ r), mul_one]
      · intro j _ hjr
        dsimp only [b]
        rw [Lagrange.eval_basis_of_ne hjr.symm (Finset.mem_univ j), mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hb_rhs : ∑ j : Fin 3, A i j * b.eval (c j) = A i r := by
      rw [Finset.sum_eq_single r]
      · dsimp only [b]
        rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ r), mul_one]
      · intro j _ hjr
        dsimp only [b]
        rw [Lagrange.eval_basis_of_ne hjr.symm (Finset.mem_univ j), mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [radauCollocation_def] at hb_lhs ⊢
    change (collocation c).matrix i r = A i r
    linarith [hcol, hA, hb_lhs, hb_rhs]
  exact ButcherTableau.ext hmat hw_eq hc_eq

/-- **Negative witness for Lobatto IIIA / left-endpoint collocation**: any `(M + 1)`-stage
collocation tableau on `[0, 1]` with `τ 0 = 0` and `(collocation τ).weights 0 ≠ 0` has negative
diagonal Burrage–Butcher entry `M_{0,0} = -(weights 0)^2 < 0`, so it is **not** algebraically
stable. -/
theorem not_isAlgebraicallyStable_collocation_of_node_zero {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (h0 : τ 0 = 0) (hw0 : (collocation τ).weights 0 ≠ 0) :
    ¬ (collocation τ).IsAlgebraicallyStable := by
  intro hstab
  have hdiag : 0 ≤ (collocation τ).burrageButcherMatrix 0 0 := by
    have hpsd := hstab.2.dotProduct_mulVec_nonneg (Pi.single 0 (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hpsd
  have hval : (collocation τ).burrageButcherMatrix 0 0 = -((collocation τ).weights 0) ^ 2 := by
    rw [burrageButcherMatrix_apply, collocation_matrix_of_node_zero h0 0]
    ring
  rw [hval] at hdiag
  exact hw0 (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Every `(M + 1)`-point Gauss–Lobatto–Legendre collocation tableau (`1 ≤ M`, including the
2-stage trapezoidal rule at `M = 1`) fails algebraic stability. -/
theorem not_isAlgebraicallyStable_gaussLobattoCollocation {M : ℕ} (hM : 1 ≤ M) :
    ¬ (collocation (Quadrature.gaussLobattoUnitNodes M)).IsAlgebraicallyStable := by
  apply not_isAlgebraicallyStable_collocation_of_node_zero (Quadrature.gaussLobattoUnitNodes_zero M)
  rw [collocation_weights_eq_interpolatoryUnitRule, ← Quadrature.gaussLobattoUnitRule_def]
  exact (Quadrature.isPositive_gaussLobattoUnitRule hM 0).ne'

end ButcherTableau
