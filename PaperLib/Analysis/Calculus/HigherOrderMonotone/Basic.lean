/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import PaperLib.Algebra.Polynomial.DividedDifference

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Higher-Order Monotone Functions: Divided-Difference Foundations, Cones, and Derivative Reduction

This module develops the foundational theory of higher-order monotone (`n`-increasing and
`n`-decreasing) real-valued functions on subsets of `ℝ` via Lagrange divided differences:

1. **Divided-difference algebra, polynomials, affine scaling, and limits (`PaperLib.Lagrange`)**:
   linearity, polynomial coefficient evaluation (`PaperLib.Lagrange.dividedDiff_polynomial_eval`),
   vanishing on constants and lower-degree polynomials/monomials, affine argument change
   (`PaperLib.Lagrange.dividedDiff_comp_affine`), pointwise limit continuity
   (`PaperLib.Lagrange.tendsto_dividedDiff`), the general two-node deletion recurrence
   (`PaperLib.Lagrange.sub_mul_dividedDiff_succAbove`), and the hybrid node-shift telescoping
   identity (`PaperLib.Lagrange.dividedDiff_shift_sub_div`).
2. **Higher-order monotonicity (`PaperLib.Function.IsNIncreasingOn`,
   `PaperLib.Function.IsNDecreasingOn`)**: definitions on arbitrary `I : Set ℝ`, negation duality,
   congruence, and equivalence with nonnegativity on strictly increasing node tuples
   (`PaperLib.Function.isNIncreasingOn_iff_strictMono`).
3. **Low-order characterizations**: exact equivalences of `0`-increasing with nonnegativity on `I`,
   `1`-increasing with `MonotoneOn`, and `2`-increasing on convex `I` with `ConvexOn ℝ I` (along
   with the dual `0`-, `1`-, and `2`-decreasing characterizations).
4. **Convex cone, affine composition, pointwise limits, and derivative reduction**: cone closure,
   stability under lower-degree polynomials, affine changes of variable of either sign, closure
   under pointwise limits along nontrivial filters, and order-lowering under right derivatives
   (`PaperLib.Function.IsNIncreasingOn.of_hasDerivWithinAt_Ioi`), two-sided derivatives, and
   iterated derivatives on open sets.
5. **Non-vacuity and non-tautology witnesses**: explicit monomial witnesses establishing both
   satisfiability and refutability of `PaperLib.Function.IsNIncreasingOn` and
   `PaperLib.Function.IsNDecreasingOn`.

## Main definitions

* `PaperLib.Lagrange.shiftInsert`: hybrid shifted `(n + 2)`-tuple inserting `x j + h` at `j.succ`.
* `PaperLib.Function.IsNIncreasingOn`, `PaperLib.Function.IsNDecreasingOn`: `n`-increasing and
  `n`-decreasing predicates on arbitrary subsets `I : Set ℝ` via Lagrange divided differences.

## Main results

* `PaperLib.Lagrange.dividedDiff_polynomial_eval`, `PaperLib.Lagrange.dividedDiff_const`,
  `PaperLib.Lagrange.dividedDiff_pow_of_lt`, `PaperLib.Lagrange.dividedDiff_pow_self`,
  `PaperLib.Lagrange.dividedDiff_comp_affine`, `PaperLib.Lagrange.tendsto_dividedDiff`: algebraic,
  polynomial, affine, and limit API for `Lagrange.dividedDiff`.
* `PaperLib.Lagrange.sub_mul_dividedDiff_succAbove`,
  `PaperLib.Lagrange.mul_dividedDiff_shiftInsert`, `PaperLib.Lagrange.dividedDiff_shift_sub_div`:
  general two-node deletion recurrence and hybrid node-shift telescoping decomposition of difference
  quotients.
* `PaperLib.Function.isNIncreasingOn_iff_strictMono`,
  `PaperLib.Function.isNDecreasingOn_iff_strictMono`, `PaperLib.Function.isNIncreasingOn_zero_iff`,
  `PaperLib.Function.isNIncreasingOn_one_iff`,
  `PaperLib.Function.isNIncreasingOn_two_iff_convexOn`,
  `PaperLib.Function.isNDecreasingOn_two_iff_concaveOn`: strictly increasing node reduction and
  low-order characterizations at `n = 0, 1, 2`.
* `PaperLib.Function.IsNIncreasingOn.add`, `PaperLib.Function.IsNIncreasingOn.const_mul`,
  `PaperLib.Function.isNIncreasingOn_polynomial_of_natDegree_lt`,
  `PaperLib.Function.IsNIncreasingOn.comp_affine_of_pos`,
  `PaperLib.Function.IsNIncreasingOn.comp_affine_of_neg`,
  `PaperLib.Function.isNIncreasingOn_of_tendsto`: convex-cone, polynomial, affine, and limit
  closure.
* `PaperLib.Function.IsNIncreasingOn.of_hasDerivWithinAt_Ioi`,
  `PaperLib.Function.IsNIncreasingOn.hasDerivAt`, `PaperLib.Function.IsNIncreasingOn.deriv`,
  `PaperLib.Function.IsNIncreasingOn.iteratedDeriv`: derivative and iterated-derivative order
  reduction.
* `PaperLib.Function.isNIncreasingOn_pow_self`,
  `PaperLib.Function.not_isNIncreasingOn_neg_pow_self`, `PaperLib.Function.exists_isNIncreasingOn`,
  `PaperLib.Function.exists_not_isNIncreasingOn`:
  non-vacuity and non-tautology witnesses.

## References

* Josip E. Pečarić, Frank Proschan, and Yung Liang Tong, *Convex Functions, Partial Orderings,
  and Statistical Applications*, Academic Press, 1992, DOI: 10.1016/s0076-5392(08)x6162-4.
* Constantin P. Niculescu and Lars-Erik Persson, *Convex Functions and Their Applications*,
  Springer, Cham, 2018, DOI: 10.1007/978-3-319-78337-6.
* Peter Bullen, *A criterion for n-convexity*, Pacific Journal of Mathematics 36 (1971), 81–98,
  DOI: 10.2140/pjm.1971.36.81.
* Dragoslav S. Mitrinović, *Analytic Inequalities*, Springer-Verlag, Berlin, 1970,
  DOI: 10.1007/978-3-642-99970-3.
* Zsolt Páles, Tomasz Szostok, *Orderings on measures induced by higher-order monotone
  functions*, arXiv:2503.21678 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter Set
open scoped Topology

namespace PaperLib.Lagrange

open _root_.Lagrange

section AlgebraicAPI

variable {F : Type*} [Field F]

/-- Congruence for `Lagrange.dividedDiff` when two functions agree at all entries of `x`. -/
theorem dividedDiff_congr {m : ℕ} {x : Fin m → F} {f g : F → F} (h : ∀ i, f (x i) = g (x i)) :
    dividedDiff x f = dividedDiff x g := by
  rw [dividedDiff_apply, dividedDiff_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- On an empty node tuple (`Fin 0`), `Lagrange.dividedDiff` vanishes. -/
theorem dividedDiff_fin_zero (x : Fin 0 → F) (f : F → F) : dividedDiff x f = 0 := by
  simp [dividedDiff_apply]

/-- On a single node (`Fin 1`), `Lagrange.dividedDiff` evaluates `f` at `x 0`. -/
theorem dividedDiff_fin_one (x : Fin 1 → F) (f : F → F) : dividedDiff x f = f (x 0) := by
  simp [dividedDiff_apply]

/-- On two distinct nodes (`Fin 2`), `Lagrange.dividedDiff` equals the difference quotient
`(f (x 1) - f (x 0)) / (x 1 - x 0)`. -/
theorem dividedDiff_fin_two {x : Fin 2 → F} (hx : x 0 ≠ x 1) (f : F → F) :
    dividedDiff x f = (f (x 1) - f (x 0)) / (x 1 - x 0) := by
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hx hij).elim
    · exact (hx hij.symm).elim
    · rfl
  have hsub : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hrec := sub_mul_dividedDiff_tail_init (m := 0) hinj f
  change (x 1 - x 0) * dividedDiff x f =
    dividedDiff (Fin.tail x) f - dividedDiff (Fin.init x) f at hrec
  rw [dividedDiff_fin_one, dividedDiff_fin_one] at hrec
  change (x 1 - x 0) * dividedDiff x f = f (x 1) - f (x 0) at hrec
  exact (eq_div_iff hsub).mpr (by linear_combination hrec)

/-- On three pairwise distinct nodes (`Fin 3`), `Lagrange.dividedDiff` equals the second-order
difference quotient of adjacent slopes. -/
theorem dividedDiff_fin_three {x : Fin 3 → F} (hx : Function.Injective x) (f : F → F) :
    dividedDiff x f =
      ((f (x 2) - f (x 1)) / (x 2 - x 1) - (f (x 1) - f (x 0)) / (x 1 - x 0)) / (x 2 - x 0) := by
  have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h12 : Fin.tail x 0 ≠ Fin.tail x 1 := hx.ne (by decide)
  have h01 : Fin.init x 0 ≠ Fin.init x 1 := hx.ne (by decide)
  have hrec := sub_mul_dividedDiff_tail_init (m := 1) hx f
  rw [dividedDiff_fin_two h12, dividedDiff_fin_two h01] at hrec
  change (x 2 - x 0) * dividedDiff x f =
    (f (x 2) - f (x 1)) / (x 2 - x 1) - (f (x 1) - f (x 0)) / (x 1 - x 0) at hrec
  exact (eq_div_iff h20).mpr (by linear_combination hrec)

/-- Divided difference of the constant zero function `fun _ ↦ 0` vanishes. -/
theorem dividedDiff_zero_fun {m : ℕ} (x : Fin m → F) : dividedDiff x (fun _ ↦ (0 : F)) = 0 := by
  simp [dividedDiff_apply]

/-- Divided difference of `0 : F → F` vanishes. -/
theorem dividedDiff_zero {m : ℕ} (x : Fin m → F) : dividedDiff x (0 : F → F) = 0 := by
  simp [dividedDiff_apply]

/-- Additivity of `Lagrange.dividedDiff` in the function argument. -/
theorem dividedDiff_add {m : ℕ} (x : Fin m → F) (f g : F → F) :
    dividedDiff x (fun t ↦ f t + g t) = dividedDiff x f + dividedDiff x g := by
  simp only [dividedDiff_apply, add_mul, Finset.sum_add_distrib]

/-- Compatibility of `Lagrange.dividedDiff` with pointwise subtraction. -/
theorem dividedDiff_sub {m : ℕ} (x : Fin m → F) (f g : F → F) :
    dividedDiff x (fun t ↦ f t - g t) = dividedDiff x f - dividedDiff x g := by
  simp only [dividedDiff_apply, sub_mul, Finset.sum_sub_distrib]

/-- Compatibility of `Lagrange.dividedDiff` with pointwise negation `fun t ↦ -f t`. -/
theorem dividedDiff_neg {m : ℕ} (x : Fin m → F) (f : F → F) :
    dividedDiff x (fun t ↦ -f t) = -dividedDiff x f := by
  simp only [dividedDiff_apply, neg_mul, Finset.sum_neg_distrib]

/-- Compatibility of `Lagrange.dividedDiff` with Pi negation `-f`. -/
theorem dividedDiff_pi_neg {m : ℕ} (x : Fin m → F) (f : F → F) :
    dividedDiff x (-f) = -dividedDiff x f :=
  dividedDiff_neg x f

/-- Left scalar linearity of `Lagrange.dividedDiff` under multiplication by a constant. -/
theorem dividedDiff_const_mul {m : ℕ} (x : Fin m → F) (c : F) (f : F → F) :
    dividedDiff x (fun t ↦ c * f t) = c * dividedDiff x f := by
  simp only [dividedDiff_apply, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `Lagrange.dividedDiff` under multiplication by a constant. -/
theorem dividedDiff_mul_const {m : ℕ} (x : Fin m → F) (f : F → F) (c : F) :
    dividedDiff x (fun t ↦ f t * c) = dividedDiff x f * c := by
  simp only [dividedDiff_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Compatibility of `Lagrange.dividedDiff` with division by a constant `c : F`. -/
theorem dividedDiff_div_const {m : ℕ} (x : Fin m → F) (f : F → F) (c : F) :
    dividedDiff x (fun t ↦ f t / c) = dividedDiff x f / c := by
  simp only [div_eq_mul_inv, dividedDiff_mul_const]

/-- Scalar-action linearity of `Lagrange.dividedDiff`. -/
theorem dividedDiff_smul {R : Type*} [DistribSMul R F] [IsScalarTower R F F] {m : ℕ}
    (x : Fin m → F) (c : R) (f : F → F) :
    dividedDiff x (fun t ↦ c • f t) = c • dividedDiff x f := by
  simp only [dividedDiff_apply, smul_mul_assoc, Finset.smul_sum]

/-- Finite-sum linearity of `Lagrange.dividedDiff`. -/
theorem dividedDiff_sum {α : Type*} {m : ℕ} (x : Fin m → F) (u : Finset α) (g : α → F → F) :
    dividedDiff x (fun t ↦ ∑ j ∈ u, g j t) = ∑ j ∈ u, dividedDiff x (g j) := by
  simp only [dividedDiff_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- For any polynomial `P : Polynomial F` of degree `P.natDegree ≤ n` and pairwise distinct nodes
`x : Fin (n + 1) → F`, `Lagrange.dividedDiff x (fun t ↦ P.eval t)` equals `P.coeff n`. -/
theorem dividedDiff_polynomial_eval {n : ℕ} {x : Fin (n + 1) → F} (hx : Function.Injective x)
    {P : Polynomial F} (hP : P.natDegree ≤ n) :
    dividedDiff x (fun t ↦ P.eval t) = P.coeff n := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · have hdeg : P.degree < #(Finset.univ : Finset (Fin (n + 1))) := by
      rw [Polynomial.degree_eq_natDegree hP0, Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
      exact Nat.lt_succ_of_le hP
    have hcoeff := coeff_eq_sum (s := (Finset.univ : Finset (Fin (n + 1)))) hx.injOn hdeg
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hcoeff
    rw [hcoeff, dividedDiff_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, Finset.prod_inv_distrib]

/-- For any polynomial `P : Polynomial F` with `P.natDegree < n` and pairwise distinct nodes
`x : Fin (n + 1) → F`, `Lagrange.dividedDiff x (fun t ↦ P.eval t) = 0`. -/
theorem dividedDiff_polynomial_eval_of_natDegree_lt {n : ℕ} {x : Fin (n + 1) → F}
    (hx : Function.Injective x) {P : Polynomial F} (hP : P.natDegree < n) :
    dividedDiff x (fun t ↦ P.eval t) = 0 := by
  rw [dividedDiff_polynomial_eval hx hP.le, Polynomial.coeff_eq_zero_of_natDegree_lt hP]

/-- On `n + 2` pairwise distinct nodes, the divided difference of any constant function vanishes. -/
theorem dividedDiff_const {n : ℕ} {x : Fin (n + 2) → F} (hx : Function.Injective x) (c : F) :
    dividedDiff x (fun _ ↦ c) = 0 := by
  simpa using dividedDiff_polynomial_eval_of_natDegree_lt (n := n + 1) hx (P := Polynomial.C c)
    (by simp)

/-- On `n + 1` pairwise distinct nodes, the divided difference of `t ↦ t ^ k` vanishes whenever
`k < n`. -/
theorem dividedDiff_pow_of_lt {n k : ℕ} {x : Fin (n + 1) → F} (hx : Function.Injective x)
    (hk : k < n) : dividedDiff x (fun t ↦ t ^ k) = 0 := by
  have hdeg : (Polynomial.X ^ k : Polynomial F).natDegree < n := by
    simpa [Polynomial.natDegree_X_pow] using hk
  simpa using dividedDiff_polynomial_eval_of_natDegree_lt hx hdeg

/-- On `n + 1` pairwise distinct nodes, the divided difference of `t ↦ t ^ n` equals `1`. -/
theorem dividedDiff_pow_self {n : ℕ} {x : Fin (n + 1) → F} (hx : Function.Injective x) :
    dividedDiff x (fun t ↦ t ^ n) = 1 := by
  have hdeg : (Polynomial.X ^ n : Polynomial F).natDegree ≤ n := by simp
  simpa using dividedDiff_polynomial_eval hx hdeg

/-- Affine argument scaling and translation for `Lagrange.dividedDiff`: for `a ≠ 0` and
`x : Fin (n + 1) → F`,
`dividedDiff x (fun t ↦ f (a * t + b)) = a ^ n * dividedDiff (fun i ↦ a * x i + b) f`. -/
theorem dividedDiff_comp_affine {n : ℕ} {a : F} (ha : a ≠ 0) (b : F) (x : Fin (n + 1) → F)
    (f : F → F) :
    dividedDiff x (fun t ↦ f (a * t + b)) = a ^ n * dividedDiff (fun i ↦ a * x i + b) f := by
  rw [dividedDiff_apply, dividedDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : #(Finset.univ.erase i) = n := by simp
  have hprod : ∏ j ∈ Finset.univ.erase i, (a * x i + b - (a * x j + b))⁻¹ =
      (a⁻¹) ^ n * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
    have hterm : ∀ j : Fin (n + 1),
        (a * x i + b - (a * x j + b))⁻¹ = a⁻¹ * (x i - x j)⁻¹ := fun j ↦ by
      rw [show a * x i + b - (a * x j + b) = a * (x i - x j) by ring, mul_inv]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hprod]
  calc f (a * x i + b) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹
    _ = (a * a⁻¹) ^ n * (f (a * x i + b) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) := by
        rw [mul_inv_cancel₀ ha, one_pow, one_mul]
    _ = a ^ n * (f (a * x i + b) * (a⁻¹ ^ n * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹)) := by
        rw [mul_pow]; ring

/-- Pure linear scaling for `Lagrange.dividedDiff` (`a ≠ 0`). -/
theorem dividedDiff_comp_mul_left {n : ℕ} {a : F} (ha : a ≠ 0) (x : Fin (n + 1) → F)
    (f : F → F) :
    dividedDiff x (fun t ↦ f (a * t)) = a ^ n * dividedDiff (fun i ↦ a * x i) f := by
  simpa using dividedDiff_comp_affine ha 0 x f

/-- Translation invariance of `Lagrange.dividedDiff` under `t ↦ t + c`. -/
theorem dividedDiff_comp_add_right {m : ℕ} (c : F) (x : Fin m → F) (f : F → F) :
    dividedDiff x (fun t ↦ f (t + c)) = dividedDiff (fun i ↦ x i + c) f := by
  rw [dividedDiff_apply, dividedDiff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (f (x i + c) * ·) ?_
  exact Finset.prod_congr rfl fun j _ ↦ by rw [add_sub_add_right_eq_sub]

/-- Translation invariance of `Lagrange.dividedDiff` under `t ↦ t - c`. -/
theorem dividedDiff_comp_sub_right {m : ℕ} (c : F) (x : Fin m → F) (f : F → F) :
    dividedDiff x (fun t ↦ f (t - c)) = dividedDiff (fun i ↦ x i - c) f := by
  simpa only [sub_eq_add_neg] using dividedDiff_comp_add_right (-c) x f

/-- Argument reflection for `Lagrange.dividedDiff`:
`dividedDiff x (fun t ↦ f (-t)) = (-1) ^ n * dividedDiff (fun i ↦ -x i) f`. -/
theorem dividedDiff_comp_neg {n : ℕ} (x : Fin (n + 1) → F) (f : F → F) :
    dividedDiff x (fun t ↦ f (-t)) = (-1 : F) ^ n * dividedDiff (fun i ↦ -x i) f := by
  simpa using dividedDiff_comp_mul_left (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) x f

/-- Reflected translation `t ↦ c - t` for `Lagrange.dividedDiff`. -/
theorem dividedDiff_comp_sub_left {n : ℕ} (c : F) (x : Fin (n + 1) → F) (f : F → F) :
    dividedDiff x (fun t ↦ f (c - t)) = (-1 : F) ^ n * dividedDiff (fun i ↦ c - x i) f := by
  simpa [sub_eq_neg_add] using
    dividedDiff_comp_affine (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) c x f

end AlgebraicAPI

section LimitAndTelescope

/-- Pointwise limit continuity of `Lagrange.dividedDiff` at fixed nodes `x : Fin m → K` over any
field with continuous addition and multiplication. -/
theorem tendsto_dividedDiff {α K : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    [ContinuousMul K] {m : ℕ} {x : Fin m → K} {l : Filter α} {G : α → K → K} {f : K → K}
    (hG : ∀ i : Fin m, Tendsto (fun a ↦ G a (x i)) l (𝓝 (f (x i)))) :
    Tendsto (fun a ↦ dividedDiff x (G a)) l (𝓝 (dividedDiff x f)) := by
  simp only [dividedDiff_apply]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (hG i).mul_const _

/-- General two-node deletion recurrence for `Lagrange.dividedDiff` on `Fin (m + 2)`: for any
pairwise distinct tuple `z : Fin (m + 2) → F` and indices `a, b : Fin (m + 2)`,
`(z b - z a) * dividedDiff z f = dividedDiff (z ∘ a.succAbove) f -
  dividedDiff (z ∘ b.succAbove) f`. -/
theorem sub_mul_dividedDiff_succAbove {F : Type*} [Field F] {m : ℕ} {z : Fin (m + 2) → F}
    (hz : Function.Injective z) (a b : Fin (m + 2)) (f : F → F) :
    (z b - z a) * dividedDiff z f =
      dividedDiff (z ∘ a.succAbove) f - dividedDiff (z ∘ b.succAbove) f := by
  have herase : ∀ c : Fin (m + 2),
      dividedDiff (z ∘ c.succAbove) f =
        ∑ k : Fin (m + 2),
          f (z k) * ((∏ j ∈ Finset.univ.erase k, (z k - z j)⁻¹) * (z k - z c)) := fun c ↦ by
    rw [Fin.sum_univ_succAbove _ c, sub_self, mul_zero, mul_zero, zero_add, dividedDiff_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (f (z (c.succAbove i)) * ·) ?_
    have hkc : c.succAbove i ≠ c := Fin.succAbove_ne c i
    have hc_mem : c ∈ (Finset.univ : Finset (Fin (m + 2))).erase (c.succAbove i) :=
      Finset.mem_erase.mpr ⟨hkc.symm, Finset.mem_univ c⟩
    rw [← Finset.mul_prod_erase _ _ hc_mem, mul_right_comm,
      inv_mul_cancel₀ (sub_ne_zero.mpr (hz.ne hkc)), one_mul]
    refine Finset.prod_bij (fun (r : Fin (m + 1)) _ ↦ c.succAbove r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne c r,
        Finset.mem_erase.mpr ⟨Fin.succAbove_right_injective.ne (Finset.mem_erase.mp hr).1,
          Finset.mem_univ _⟩⟩
    · intro _ _ _ _ h
      exact Fin.succAbove_right_injective h
    · intro k hk
      have hkc' : k ≠ c := (Finset.mem_erase.mp hk).1
      have hki : k ≠ c.succAbove i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkc'
      exact ⟨r, Finset.mem_erase.mpr ⟨fun h ↦ hki (congrArg c.succAbove h), Finset.mem_univ r⟩,
        rfl⟩
  rw [herase a, herase b, ← Finset.sum_sub_distrib, dividedDiff_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The `j`-th hybrid shifted `(n + 2)`-tuple associated with nodes `x : Fin (n + 1) → G` and
step `h : G`, inserting `x j + h` at position `j.succ` into the tuple that shifts `x i` by `h` for
`i < j` and leaves `x i` unshifted for `j ≤ i`. Its ordered entries are
`(x 0 + h, …, x (j - 1) + h, x j, x j + h, x (j + 1), …, x n)`. -/
@[expose] def shiftInsert {G : Type*} [Add G] {n : ℕ} (x : Fin (n + 1) → G) (h : G)
    (j : Fin (n + 1)) : Fin (n + 2) → G :=
  j.succ.insertNth (x j + h) (fun i ↦ if i < j then x i + h else x i)

/-- Unapplied definitional equation for `PaperLib.Lagrange.shiftInsert`. -/
theorem shiftInsert_def {G : Type*} [Add G] {n : ℕ} :
    shiftInsert (G := G) (n := n) =
      fun x h j ↦ j.succ.insertNth (x j + h) (fun i ↦ if i < j then x i + h else x i) :=
  rfl

/-- Explicit indexwise evaluation of `PaperLib.Lagrange.shiftInsert x h j k`. -/
theorem shiftInsert_apply {G : Type*} [Add G] {n : ℕ} (x : Fin (n + 1) → G) (h : G)
    (j : Fin (n + 1)) (k : Fin (n + 2)) :
    shiftInsert x h j k =
      if hlt : k.val < j.val then x ⟨k.val, by omega⟩ + h
      else if k.val = j.val then x j
      else if k.val = j.val + 1 then x j + h
      else x ⟨k.val - 1, by omega⟩ := by
  rcases eq_or_ne k j.succ with rfl | hne
  · rw [shiftInsert, Fin.insertNth_apply_same]
    split_ifs with h1 h2 h3
    · exfalso; simp [Fin.val_succ] at h1
    · exfalso; simp [Fin.val_succ] at h2
    · rfl
    · exfalso; exact h3 (Fin.val_succ j)
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [shiftInsert, Fin.insertNth_apply_succAbove]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have his : j.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij.le)
      have hlt : (j.succ.succAbove i).val < j.val := by
        rw [his, Fin.val_castSucc]; exact Fin.lt_def.mp hij
      rw [dite_eq_left hlt]
      simp [hij, his]
    · have his : i.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
      rw [his]
      simp
    · have his : j.succ.succAbove i = i.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hij)
      have _hij_val : j.val < i.val := Fin.lt_def.mp hij
      rw [his, ite_eq_right hij.not_gt]
      split_ifs with h1 h2 h3
      · exfalso; simp [Fin.val_succ] at h1; omega
      · exfalso; simp [Fin.val_succ] at h2; omega
      · exfalso; simp [Fin.val_succ] at h3; omega
      · congr 1

/-- At index `j.succ`, `PaperLib.Lagrange.shiftInsert x h j` evaluates to the inserted shifted node
`x j + h`. -/
@[simp, grind =]
theorem shiftInsert_apply_succ_self {G : Type*} [Add G] {n : ℕ} (x : Fin (n + 1) → G) (h : G)
    (j : Fin (n + 1)) : shiftInsert x h j j.succ = x j + h :=
  Fin.insertNth_apply_same _ _ _

/-- At index `j.castSucc`, `PaperLib.Lagrange.shiftInsert x h j` evaluates to the unshifted node
`x j`. -/
@[simp, grind =]
theorem shiftInsert_apply_castSucc_self {G : Type*} [Add G] {n : ℕ} (x : Fin (n + 1) → G) (h : G)
    (j : Fin (n + 1)) : shiftInsert x h j j.castSucc = x j := by
  have his : j.succ.succAbove j = j.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
  rw [← his, shiftInsert, Fin.insertNth_apply_succAbove]
  simp

/-- Deleting `j.succ` from `PaperLib.Lagrange.shiftInsert x h j` recovers the prefix-shifted tuple
`fun i ↦ if i < j then x i + h else x i`. -/
@[simp, grind =]
theorem shiftInsert_comp_succ_succAbove {G : Type*} [Add G] {n : ℕ} (x : Fin (n + 1) → G) (h : G)
    (j : Fin (n + 1)) :
    shiftInsert x h j ∘ j.succ.succAbove = fun i ↦ if i < j then x i + h else x i := by
  ext i
  dsimp only [Function.comp_apply, shiftInsert]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ G) j.succ (x j + h)
    (fun r ↦ if r < j then x r + h else x r) i

/-- Deleting `j.castSucc` from `PaperLib.Lagrange.shiftInsert x h j` recovers the prefix-shifted
tuple `fun i ↦ if i ≤ j then x i + h else x i`. -/
@[simp, grind =]
theorem shiftInsert_comp_castSucc_succAbove {G : Type*} [Add G] {n : ℕ} (x : Fin (n + 1) → G)
    (h : G) (j : Fin (n + 1)) :
    shiftInsert x h j ∘ j.castSucc.succAbove = fun i ↦ if i ≤ j then x i + h else x i := by
  ext i
  dsimp only [Function.comp_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 : j.castSucc.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have h2 : j.succ.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij.le)
    rw [h1, ← h2, shiftInsert, Fin.insertNth_apply_succAbove]
    simp [hij, hij.le]
  · have h1 : i.castSucc.succAbove i = i.succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    rw [h1, shiftInsert_apply_succ_self]
    simp
  · have h1 : j.castSucc.succAbove i = i.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij.le)
    have h2 : j.succ.succAbove i = i.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hij)
    rw [h1, ← h2, shiftInsert, Fin.insertNth_apply_succAbove]
    simp [hij.not_gt, hij.not_ge]

/-- If every `x i` and `x i + h` belongs to `I`, then every entry of
`PaperLib.Lagrange.shiftInsert x h j` belongs to `I`. -/
theorem shiftInsert_mem {G : Type*} [Add G] {n : ℕ} {I : Set G} {x : Fin (n + 1) → G} {h : G}
    (hx : ∀ i, x i ∈ I) (hxh : ∀ i, x i + h ∈ I) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    shiftInsert x h j k ∈ I := by
  rw [shiftInsert_apply]
  split_ifs
  · exact hxh _
  · exact hx j
  · exact hxh j
  · exact hx _

/-- Over a linearly ordered cancellative additive monoid, if `x : Fin (n + 1) → G` is strictly
increasing, `0 < h`, and `x i.castSucc + h < x i.succ` for all `i : Fin n`, then every hybrid tuple
`PaperLib.Lagrange.shiftInsert x h j` is strictly increasing. -/
theorem strictMono_shiftInsert {G : Type*} [AddCommMonoid G] [LinearOrder G]
    [IsOrderedCancelAddMonoid G] {n : ℕ} {x : Fin (n + 1) → G} {h : G} (hx : StrictMono x)
    (hh : 0 < h) (hgap : ∀ i : Fin n, x i.castSucc + h < x i.succ) (j : Fin (n + 1)) :
    StrictMono (shiftInsert x h j) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  have hlhs := shiftInsert_apply x h j k.castSucc
  have hrhs := shiftInsert_apply x h j k.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hlhs hrhs
  rw [hlhs, hrhs]
  by_cases h1 : k.val + 1 < j.val
  · have h0 : k.val < j.val := by omega
    rw [dite_eq_left h0, dite_eq_left h1]
    exact add_lt_add_left (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val))) h
  · by_cases h2 : k.val + 1 = j.val
    · have h0 : k.val < j.val := by omega
      rw [dite_eq_left h0, dite_eq_right h1, ite_eq_left h2]
      have hg := hgap ⟨k.val, by omega⟩
      have heq1 : (⟨k.val, by omega⟩ : Fin n).castSucc = k := by ext; rfl
      have heq2 : (⟨k.val, by omega⟩ : Fin n).succ = j := by ext; simp [h2]
      rwa [heq1, heq2] at hg
    · by_cases h3 : k.val = j.val
      · have h0 : ¬ k.val < j.val := by omega
        rw [dite_eq_right h0, ite_eq_left h3, dite_eq_right h1, ite_eq_right h2,
          ite_eq_left (congrArg (· + 1) h3)]
        exact lt_add_of_pos_right (x j) hh
      · by_cases h4 : k.val = j.val + 1
        · have h0 : ¬ k.val < j.val := by omega
          have h5 : k.val + 1 ≠ j.val + 1 := by omega
          rw [dite_eq_right h0, ite_eq_right h3, ite_eq_left h4,
            dite_eq_right h1, ite_eq_right h2, ite_eq_right h5]
          have hg := hgap ⟨j.val, by omega⟩
          have heq1 : (⟨j.val, by omega⟩ : Fin n).castSucc = j := by ext; rfl
          have heq2 : (⟨j.val, by omega⟩ : Fin n).succ = ⟨k.val + 1 - 1, by omega⟩ := by
            ext; simp [h4]
          rwa [heq1, heq2] at hg
        · have h0 : ¬ k.val < j.val := by omega
          have h5 : k.val + 1 ≠ j.val + 1 := by omega
          rw [dite_eq_right h0, ite_eq_right h3, ite_eq_right h4,
            dite_eq_right h1, ite_eq_right h2, ite_eq_right h5]
          exact hx (Fin.mk_lt_mk.mpr (by omega))

/-- Single-step telescoping relation for the hybrid tuple `PaperLib.Lagrange.shiftInsert x h j`:
when `shiftInsert x h j` is injective, `h * dividedDiff (shiftInsert x h j) f` equals the difference
between the divided differences with prefix shifts `i ≤ j` and `i < j`. -/
theorem mul_dividedDiff_shiftInsert {F : Type*} [Field F] {n : ℕ} {x : Fin (n + 1) → F} {h : F}
    {j : Fin (n + 1)} (hy : Function.Injective (shiftInsert x h j)) (f : F → F) :
    h * dividedDiff (shiftInsert x h j) f =
      dividedDiff (fun i ↦ if i ≤ j then x i + h else x i) f -
        dividedDiff (fun i ↦ if i < j then x i + h else x i) f := by
  have hrec := sub_mul_dividedDiff_succAbove hy j.castSucc j.succ f
  rw [shiftInsert_apply_succ_self, shiftInsert_apply_castSucc_self, add_sub_cancel_left,
    shiftInsert_comp_castSucc_succAbove, shiftInsert_comp_succ_succAbove] at hrec
  exact hrec

/-- **Telescoping node-shift identity:** for `h ≠ 0` and nodes `x : Fin (n + 1) → F` whose hybrid
tuples `PaperLib.Lagrange.shiftInsert x h j` are injective, the divided difference of the
forward
difference quotient `t ↦ (f (t + h) - f t) / h` equals the sum of the `(n + 2)`-point divided
differences `∑ j, dividedDiff (shiftInsert x h j) f`. -/
theorem dividedDiff_shift_sub_div {F : Type*} [Field F] {n : ℕ} {x : Fin (n + 1) → F} {h : F}
    (hh : h ≠ 0) (hy : ∀ j : Fin (n + 1), Function.Injective (shiftInsert x h j)) (f : F → F) :
    dividedDiff x (fun t ↦ (f (t + h) - f t) / h) =
      ∑ j : Fin (n + 1), dividedDiff (shiftInsert x h j) f := by
  rw [dividedDiff_div_const, div_eq_iff hh, mul_comm _ h, Finset.mul_sum]
  let g : Fin (n + 2) → F := fun k ↦
    dividedDiff (fun i : Fin (n + 1) ↦ if i.val < k.val then x i + h else x i) f
  have hstep : ∀ j : Fin (n + 1), h * dividedDiff (shiftInsert x h j) f = g j.succ - g j.castSucc :=
    fun j ↦ by
      rw [mul_dividedDiff_shiftInsert (hy j) f]
      dsimp only [g]
      have hle : (fun i : Fin (n + 1) ↦ if i ≤ j then x i + h else x i) =
          fun i : Fin (n + 1) ↦ if i.val < j.succ.val then x i + h else x i := by
        ext i
        exact if_ctx_congr (by rw [Fin.le_iff_val_le_val, Fin.val_succ, Nat.lt_succ_iff])
          (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hlt : (fun i : Fin (n + 1) ↦ if i < j then x i + h else x i) =
          fun i : Fin (n + 1) ↦ if i.val < j.castSucc.val then x i + h else x i := rfl
      rw [hle, hlt]
  have htel : ∑ j : Fin (n + 1), (g j.succ - g j.castSucc) = g (Fin.last (n + 1)) - g 0 := by
    have h1 := Fin.sum_univ_castSucc g
    have h2 := Fin.sum_univ_succ g
    rw [Finset.sum_sub_distrib]
    linear_combination h1 - h2
  have hlast : g (Fin.last (n + 1)) = dividedDiff x (fun t ↦ f (t + h)) := by
    dsimp only [g]
    have hall : (fun i : Fin (n + 1) ↦ if i.val < (Fin.last (n + 1)).val then x i + h else x i) =
        fun i : Fin (n + 1) ↦ x i + h := by
      ext i; simp [Fin.val_last, i.isLt]
    rw [hall, ← dividedDiff_comp_add_right]
  have hzero : g 0 = dividedDiff x f := by
    dsimp only [g]
    have hnone : (fun i : Fin (n + 1) ↦ if i.val < (0 : Fin (n + 2)).val then x i + h else x i) =
        x := by
      ext i; simp
    rw [hnone]
  rw [Finset.sum_congr rfl fun j _ ↦ hstep j, htel, hlast, hzero, ← dividedDiff_sub]

/-- Ordered-field specialization of `PaperLib.Lagrange.dividedDiff_shift_sub_div`: when `x` is
strictly increasing, `0 < h`, and `x i.castSucc + h < x i.succ` for all `i : Fin n`, all hybrid
tuples are automatically strictly increasing hence injective. -/
theorem dividedDiff_shift_sub_div_of_strictMono {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {x : Fin (n + 1) → F} {h : F} (hx : StrictMono x) (hh : 0 < h)
    (hgap : ∀ i : Fin n, x i.castSucc + h < x i.succ) (f : F → F) :
    dividedDiff x (fun t ↦ (f (t + h) - f t) / h) =
      ∑ j : Fin (n + 1), dividedDiff (shiftInsert x h j) f :=
  dividedDiff_shift_sub_div hh.ne' (fun j ↦ (strictMono_shiftInsert hx hh hgap j).injective) f

end LimitAndTelescope

end PaperLib.Lagrange

namespace PaperLib.Function

section Predicates

/-- A function `f : ℝ → ℝ` is **`n`-increasing on `I : Set ℝ`** if its `(n + 1)`-point Lagrange
divided difference `_root_.Lagrange.dividedDiff x f` is nonnegative for every injective tuple
`x : Fin (n + 1) → ℝ` with entries in `I`. -/
@[expose] def IsNIncreasingOn (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : Fin (n + 1) → ℝ, _root_.Function.Injective x → (∀ i, x i ∈ I) →
    0 ≤ _root_.Lagrange.dividedDiff x f

/-- Unapplied definitional unfolding of `PaperLib.Function.IsNIncreasingOn`. -/
theorem isNIncreasingOn_def (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsNIncreasingOn n I f =
      (∀ x : Fin (n + 1) → ℝ, _root_.Function.Injective x → (∀ i, x i ∈ I) →
        0 ≤ _root_.Lagrange.dividedDiff x f) :=
  rfl

/-- Equivalence characterizing `PaperLib.Function.IsNIncreasingOn` by nonnegativity of all
`(n + 1)`-point divided differences on injective tuples in `I`. -/
@[grind =]
theorem isNIncreasingOn_iff {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn n I f ↔
      ∀ x : Fin (n + 1) → ℝ, _root_.Function.Injective x → (∀ i, x i ∈ I) →
        0 ≤ _root_.Lagrange.dividedDiff x f :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **`n`-decreasing on `I : Set ℝ`** if `-f` is `n`-increasing on `I`,
equivalently all `(n + 1)`-point divided differences of `f` on injective tuples in `I` are
nonpositive. -/
@[expose] def IsNDecreasingOn (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsNIncreasingOn n I (-f)

/-- Definitional unfolding of `PaperLib.Function.IsNDecreasingOn` as `IsNIncreasingOn n I (-f)`. -/
theorem isNDecreasingOn_def (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsNDecreasingOn n I f = IsNIncreasingOn n I (-f) :=
  rfl

/-- Equivalence characterizing `PaperLib.Function.IsNDecreasingOn` by nonpositivity of all
`(n + 1)`-point divided differences on injective tuples in `I`. -/
@[grind =]
theorem isNDecreasingOn_iff_dividedDiff_nonpos {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn n I f ↔
      ∀ x : Fin (n + 1) → ℝ, _root_.Function.Injective x → (∀ i, x i ∈ I) →
        _root_.Lagrange.dividedDiff x f ≤ 0 := by
  rw [isNDecreasingOn_def, isNIncreasingOn_iff]
  refine forall₃_congr fun x _ _ ↦ ?_
  rw [PaperLib.Lagrange.dividedDiff_pi_neg, Left.nonneg_neg_iff]

/-- Duality between `IsNIncreasingOn` of `-f` and `IsNDecreasingOn` of `f`. -/
theorem isNIncreasingOn_neg_iff {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn n I (-f) ↔ IsNDecreasingOn n I f :=
  Iff.rfl

/-- Lambda-form duality between `IsNIncreasingOn` of `fun t ↦ -f t` and `IsNDecreasingOn` of `f`. -/
theorem isNIncreasingOn_neg_fun_iff {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn n I (fun t ↦ -f t) ↔ IsNDecreasingOn n I f :=
  Iff.rfl

/-- Duality between `IsNDecreasingOn` of `-f` and `IsNIncreasingOn` of `f`. -/
theorem isNDecreasingOn_neg_iff {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn n I (-f) ↔ IsNIncreasingOn n I f := by
  rw [isNDecreasingOn_def, neg_neg]

/-- Lambda-form duality between `IsNDecreasingOn` of `fun t ↦ -f t` and `IsNIncreasingOn` of `f`. -/
theorem isNDecreasingOn_neg_fun_iff {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn n I (fun t ↦ -f t) ↔ IsNIncreasingOn n I f :=
  isNDecreasingOn_neg_iff

/-- Negating an `n`-increasing function yields an `n`-decreasing function. -/
theorem IsNIncreasingOn.neg {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn n I f) :
    IsNDecreasingOn n I (-f) :=
  isNDecreasingOn_neg_iff.mpr hf

/-- Negating an `n`-decreasing function yields an `n`-increasing function. -/
theorem IsNDecreasingOn.neg {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn n I f) :
    IsNIncreasingOn n I (-f) :=
  hf

/-- `IsNIncreasingOn` respects pointwise equality on `I`. -/
theorem IsNIncreasingOn.congr {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    (hfg : Set.EqOn f g I) : IsNIncreasingOn n I g :=
  fun x hx hxI ↦ PaperLib.Lagrange.dividedDiff_congr (fun i ↦ hfg (hxI i)) ▸ hf x hx hxI

/-- Equivalence of `IsNIncreasingOn` for functions agreeing on `I`. -/
theorem isNIncreasingOn_congr {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g I) :
    IsNIncreasingOn n I f ↔ IsNIncreasingOn n I g :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- `IsNDecreasingOn` respects pointwise equality on `I`. -/
theorem IsNDecreasingOn.congr {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    (hfg : Set.EqOn f g I) : IsNDecreasingOn n I g :=
  IsNIncreasingOn.congr hf fun _ ht ↦ neg_inj.mpr (hfg ht)

/-- Equivalence of `IsNDecreasingOn` for functions agreeing on `I`. -/
theorem isNDecreasingOn_congr {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g I) :
    IsNDecreasingOn n I f ↔ IsNDecreasingOn n I g :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Every function is vacuously `n`-increasing on the empty set. -/
theorem isNIncreasingOn_empty (n : ℕ) (f : ℝ → ℝ) : IsNIncreasingOn n ∅ f :=
  fun _ _ hx ↦ False.elim (hx 0)

/-- Every function is vacuously `n`-decreasing on the empty set. -/
theorem isNDecreasingOn_empty (n : ℕ) (f : ℝ → ℝ) : IsNDecreasingOn n ∅ f :=
  isNIncreasingOn_empty n (-f)

/-- When `1 ≤ n` and `I` has at most one element, every function is vacuously `n`-increasing on
`I`. -/
theorem isNIncreasingOn_subsingleton {I : Set ℝ} (hI : I.Subsingleton) {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ) : IsNIncreasingOn n I f := by
  intro x hx hxI
  have h01 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact False.elim (h01 (hx (hI (hxI 0) (hxI ⟨1, by omega⟩))))

/-- When `1 ≤ n` and `I` has at most one element, every function is vacuously `n`-decreasing on
`I`. -/
theorem isNDecreasingOn_subsingleton {I : Set ℝ} (hI : I.Subsingleton) {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ) : IsNDecreasingOn n I f :=
  isNIncreasingOn_subsingleton hI hn (-f)

/-- **Strict-monotone node reduction:** `f` is `n`-increasing on `I` if and only if
`0 ≤ Lagrange.dividedDiff x f` holds for all strictly increasing tuples `x : Fin (n + 1) → ℝ`
with entries in `I`. -/
theorem isNIncreasingOn_iff_strictMono {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn n I f ↔
      ∀ x : Fin (n + 1) → ℝ, StrictMono x → (∀ i, x i ∈ I) →
        0 ≤ _root_.Lagrange.dividedDiff x f := by
  refine ⟨fun hf x hx hxI ↦ hf x hx.injective hxI, fun hf x hx hxI ↦ ?_⟩
  rw [← _root_.Lagrange.dividedDiff_comp_equiv x (Tuple.sort x) f]
  exact hf (x ∘ Tuple.sort x) (Tuple.strictMono_comp_sort hx) fun i ↦ hxI (Tuple.sort x i)

/-- **Strict-monotone node reduction for `IsNDecreasingOn`:** `f` is `n`-decreasing on `I` if and
only if `_root_.Lagrange.dividedDiff x f ≤ 0` holds for all strictly increasing tuples
`x : Fin (n + 1) → ℝ` with entries in `I`. -/
theorem isNDecreasingOn_iff_strictMono {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn n I f ↔
      ∀ x : Fin (n + 1) → ℝ, StrictMono x → (∀ i, x i ∈ I) →
        _root_.Lagrange.dividedDiff x f ≤ 0 := by
  rw [isNDecreasingOn_def, isNIncreasingOn_iff_strictMono]
  refine forall₃_congr fun x _ _ ↦ ?_
  rw [PaperLib.Lagrange.dividedDiff_pi_neg, Left.nonneg_neg_iff]

end Predicates

section LowOrder

/-- A function `f : ℝ → ℝ` is `0`-increasing on `I` if and only if `0 ≤ f x` for all `x ∈ I`. -/
theorem isNIncreasingOn_zero_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn 0 I f ↔ ∀ x ∈ I, 0 ≤ f x := by
  rw [isNIncreasingOn_iff]
  refine ⟨fun hf t ht ↦ ?_, fun hf x _ hxI ↦ ?_⟩
  · simpa using hf (fun _ ↦ t) (fun a b _ ↦ Fin.ext (by omega)) fun _ ↦ ht
  · simpa using hf (x 0) (hxI 0)

/-- A function `f : ℝ → ℝ` is `0`-decreasing on `I` if and only if `f x ≤ 0` for all `x ∈ I`. -/
theorem isNDecreasingOn_zero_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn 0 I f ↔ ∀ x ∈ I, f x ≤ 0 := by
  rw [isNDecreasingOn_def, isNIncreasingOn_zero_iff]
  exact forall₂_congr fun _ _ ↦ Left.nonneg_neg_iff

/-- A function `f : ℝ → ℝ` is `1`-increasing on `I` if and only if `f` is `MonotoneOn` on `I`. -/
theorem isNIncreasingOn_one_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn 1 I f ↔ MonotoneOn f I := by
  rw [isNIncreasingOn_iff_strictMono]
  refine ⟨fun hf a ha b hb hab ↦ ?_, fun hf x hx hxI ↦ ?_⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · let x : Fin 2 → ℝ := ![a, b]
      have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hlt
      have hxI : ∀ i, x i ∈ I := Fin.forall_fin_two.mpr ⟨ha, hb⟩
      have hdd := hf x hx hxI
      rw [PaperLib.Lagrange.dividedDiff_fin_two hlt.ne f] at hdd
      change 0 ≤ (f b - f a) / (b - a) at hdd
      rw [div_nonneg_iff] at hdd
      rcases hdd with ⟨hnum, _⟩ | ⟨_, hden⟩
      · exact sub_nonneg.mp hnum
      · linarith
  · have h01 : x 0 < x 1 := hx (by decide)
    rw [PaperLib.Lagrange.dividedDiff_fin_two h01.ne f]
    exact div_nonneg (sub_nonneg.mpr (hf (hxI 0) (hxI 1) h01.le)) (sub_nonneg.mpr h01.le)

/-- A function `f : ℝ → ℝ` is `1`-decreasing on `I` if and only if `f` is `AntitoneOn` on `I`. -/
theorem isNDecreasingOn_one_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn 1 I f ↔ AntitoneOn f I := by
  rw [isNDecreasingOn_def, isNIncreasingOn_one_iff]
  exact ⟨fun hf a ha b hb hab ↦ neg_le_neg_iff.mp (hf ha hb hab),
    fun hf a ha b hb hab ↦ neg_le_neg (hf ha hb hab)⟩

/-- On an arbitrary subset `I : Set ℝ`, `f : ℝ → ℝ` is `2`-increasing on `I` if and only if
secant slopes are nondecreasing on adjacent triples `x₀ < x₁ < x₂` in `I`. -/
theorem isNIncreasingOn_two_iff_secant_le {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn 2 I f ↔
      ∀ {x₀ x₁ x₂ : ℝ}, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₀ < x₁ → x₁ < x₂ →
        (f x₁ - f x₀) / (x₁ - x₀) ≤ (f x₂ - f x₁) / (x₂ - x₁) := by
  rw [isNIncreasingOn_iff_strictMono]
  refine ⟨fun hf x₀ x₁ x₂ hx₀ hx₁ hx₂ h₀₁ h₁₂ ↦ ?_, fun hf x hx hxI ↦ ?_⟩
  · let y : Fin 3 → ℝ := ![x₀, x₁, x₂]
    have hy : StrictMono y := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact h₀₁
      · exact h₁₂
    have hyI : ∀ i, y i ∈ I := fun i ↦ by
      fin_cases i
      · exact hx₀
      · exact hx₁
      · exact hx₂
    have hdd := hf y hy hyI
    rw [PaperLib.Lagrange.dividedDiff_fin_three hy.injective f] at hdd
    change 0 ≤ ((f x₂ - f x₁) / (x₂ - x₁) - (f x₁ - f x₀) / (x₁ - x₀)) / (x₂ - x₀) at hdd
    have h₂₀ : 0 < x₂ - x₀ := sub_pos.mpr (h₀₁.trans h₁₂)
    rw [div_nonneg_iff] at hdd
    rcases hdd with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact sub_nonneg.mp hnum
    · linarith
  · have h₀₁ : x 0 < x 1 := hx (by decide)
    have h₁₂ : x 1 < x 2 := hx (by decide)
    rw [PaperLib.Lagrange.dividedDiff_fin_three hx.injective f]
    exact div_nonneg (sub_nonneg.mpr (hf (hxI 0) (hxI 1) (hxI 2) h₀₁ h₁₂))
      (sub_nonneg.mpr (h₀₁.trans h₁₂).le)

/-- On an arbitrary subset `I : Set ℝ`, `f : ℝ → ℝ` is `2`-increasing on `I` if and only if
`f[x₀, x₁] ≤ f[x₀, x₂] ≤ f[x₁, x₂]` holds for all `x₀ < x₁ < x₂` in `I`. -/
theorem isNIncreasingOn_two_iff_secant_chain_le {I : Set ℝ} {f : ℝ → ℝ} :
    IsNIncreasingOn 2 I f ↔
      ∀ {x₀ x₁ x₂ : ℝ}, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₀ < x₁ → x₁ < x₂ →
        (f x₁ - f x₀) / (x₁ - x₀) ≤ (f x₂ - f x₀) / (x₂ - x₀) ∧
          (f x₂ - f x₀) / (x₂ - x₀) ≤ (f x₂ - f x₁) / (x₂ - x₁) := by
  rw [isNIncreasingOn_two_iff_secant_le]
  refine forall₃_congr fun x₀ x₁ x₂ ↦ forall₃_congr fun _ _ _ ↦ forall₂_congr fun h₀₁ h₁₂ ↦ ?_
  have h₂₀ : 0 < x₂ - x₀ := sub_pos.mpr (h₀₁.trans h₁₂)
  have h₁₀ : 0 < x₁ - x₀ := sub_pos.mpr h₀₁
  have h₂₁ : 0 < x₂ - x₁ := sub_pos.mpr h₁₂
  set s₀₁ : ℝ := (f x₁ - f x₀) / (x₁ - x₀)
  set s₁₂ : ℝ := (f x₂ - f x₁) / (x₂ - x₁)
  set s₀₂ : ℝ := (f x₂ - f x₀) / (x₂ - x₀)
  have hmid : (x₂ - x₀) * s₀₂ = (x₁ - x₀) * s₀₁ + (x₂ - x₁) * s₁₂ := by
    dsimp [s₀₁, s₁₂, s₀₂]
    field_simp [h₂₀.ne', h₁₀.ne', h₂₁.ne']
    ring
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩
  · have hmul : (x₂ - x₀) * s₀₁ ≤ (x₂ - x₀) * s₀₂ := by
      have hsub : (x₂ - x₀) * s₀₂ - (x₂ - x₀) * s₀₁ = (x₂ - x₁) * (s₁₂ - s₀₁) := by
        linear_combination hmid
      have hdiff : 0 ≤ (x₂ - x₀) * s₀₂ - (x₂ - x₀) * s₀₁ := by
        rw [hsub]; exact mul_nonneg h₂₁.le (sub_nonneg.mpr h)
      linarith
    exact le_of_mul_le_mul_left hmul h₂₀
  · have hmul : (x₂ - x₀) * s₀₂ ≤ (x₂ - x₀) * s₁₂ := by
      have hsub : (x₂ - x₀) * s₁₂ - (x₂ - x₀) * s₀₂ = (x₁ - x₀) * (s₁₂ - s₀₁) := by
        linear_combination -hmid
      have hdiff : 0 ≤ (x₂ - x₀) * s₁₂ - (x₂ - x₀) * s₀₂ := by
        rw [hsub]; exact mul_nonneg h₁₀.le (sub_nonneg.mpr h)
      linarith
    exact le_of_mul_le_mul_left hmul h₂₀

/-- On an arbitrary subset `I : Set ℝ`, `f : ℝ → ℝ` is `2`-decreasing on `I` if and only if
secant slopes are nonincreasing on adjacent triples `x₀ < x₁ < x₂` in `I`. -/
theorem isNDecreasingOn_two_iff_secant_ge {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn 2 I f ↔
      ∀ {x₀ x₁ x₂ : ℝ}, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₀ < x₁ → x₁ < x₂ →
        (f x₂ - f x₁) / (x₂ - x₁) ≤ (f x₁ - f x₀) / (x₁ - x₀) := by
  rw [isNDecreasingOn_def, isNIncreasingOn_two_iff_secant_le]
  refine forall₃_congr fun x₀ x₁ x₂ ↦ forall₃_congr fun _ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.neg_apply, neg_sub_neg, ← neg_sub (f x₁) (f x₀), ← neg_sub (f x₂) (f x₁),
    neg_div]
  exact neg_le_neg_iff

/-- On an arbitrary subset `I : Set ℝ`, `f : ℝ → ℝ` is `2`-decreasing on `I` if and only if
`f[x₁, x₂] ≤ f[x₀, x₂] ≤ f[x₀, x₁]` holds for all `x₀ < x₁ < x₂` in `I`. -/
theorem isNDecreasingOn_two_iff_secant_chain_ge {I : Set ℝ} {f : ℝ → ℝ} :
    IsNDecreasingOn 2 I f ↔
      ∀ {x₀ x₁ x₂ : ℝ}, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₀ < x₁ → x₁ < x₂ →
        (f x₂ - f x₁) / (x₂ - x₁) ≤ (f x₂ - f x₀) / (x₂ - x₀) ∧
          (f x₂ - f x₀) / (x₂ - x₀) ≤ (f x₁ - f x₀) / (x₁ - x₀) := by
  rw [isNDecreasingOn_def, isNIncreasingOn_two_iff_secant_chain_le]
  refine forall₃_congr fun x₀ x₁ x₂ ↦ forall₃_congr fun _ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.neg_apply, neg_sub_neg, ← neg_sub (f x₁) (f x₀), ← neg_sub (f x₂) (f x₀),
    ← neg_sub (f x₂) (f x₁), neg_div, neg_le_neg_iff, and_comm]

/-- On a convex subset `I : Set ℝ`, `f : ℝ → ℝ` is `2`-increasing on `I` if and only if `f` is
convex on `I` (`ConvexOn ℝ I f`). -/
theorem isNIncreasingOn_two_iff_convexOn {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    IsNIncreasingOn 2 I f ↔ ConvexOn ℝ I f := by
  rw [isNIncreasingOn_two_iff_secant_le, convexOn_iff_slope_mono_adjacent]
  refine ⟨fun hf ↦ ⟨hI, fun a b c ha hc hab hbc ↦ ?_⟩, fun ⟨_, hf⟩ a b c ha _ hc hab hbc ↦ ?_⟩
  · exact hf ha (hI.ordConnected.out ha hc ⟨hab.le, hbc.le⟩) hc hab hbc
  · exact hf ha hc hab hbc

/-- On a convex subset `I : Set ℝ`, `f : ℝ → ℝ` is `2`-decreasing on `I` if and only if `f` is
concave on `I` (`ConcaveOn ℝ I f`). -/
theorem isNDecreasingOn_two_iff_concaveOn {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    IsNDecreasingOn 2 I f ↔ ConcaveOn ℝ I f := by
  rw [isNDecreasingOn_def, isNIncreasingOn_two_iff_convexOn hI, neg_convexOn_iff]

end LowOrder

section ConeAffineAndLimits

/-- The constant zero function is `n`-increasing on every set `I`. -/
theorem isNIncreasingOn_zero_fun (n : ℕ) (I : Set ℝ) : IsNIncreasingOn n I (fun _ ↦ 0) :=
  fun x _ _ ↦ by simp

/-- The constant zero function is `n`-decreasing on every set `I`. -/
theorem isNDecreasingOn_zero_fun (n : ℕ) (I : Set ℝ) : IsNDecreasingOn n I (fun _ ↦ 0) :=
  fun x _ _ ↦ by simp

/-- Restriction of `IsNIncreasingOn` to a subset `J ⊆ I`. -/
theorem IsNIncreasingOn.mono {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    (hJI : J ⊆ I) : IsNIncreasingOn n J f :=
  fun x hx hxJ ↦ hf x hx fun i ↦ hJI (hxJ i)

/-- Restriction of `IsNDecreasingOn` to a subset `J ⊆ I`. -/
theorem IsNDecreasingOn.mono {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    (hJI : J ⊆ I) : IsNDecreasingOn n J f :=
  IsNIncreasingOn.mono hf hJI

/-- Pointwise sum of two `n`-increasing functions is `n`-increasing. -/
theorem IsNIncreasingOn.add {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    (hg : IsNIncreasingOn n I g) : IsNIncreasingOn n I (fun t ↦ f t + g t) :=
  fun x hx hxI ↦ by
    rw [PaperLib.Lagrange.dividedDiff_add]
    exact add_nonneg (hf x hx hxI) (hg x hx hxI)

/-- Pointwise sum of two `n`-decreasing functions is `n`-decreasing. -/
theorem IsNDecreasingOn.add {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    (hg : IsNDecreasingOn n I g) : IsNDecreasingOn n I (fun t ↦ f t + g t) := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos] at hf hg ⊢
  intro x hx hxI
  rw [PaperLib.Lagrange.dividedDiff_add]
  exact add_nonpos (hf x hx hxI) (hg x hx hxI)

/-- Subtracting an `n`-decreasing function from an `n`-increasing function yields an `n`-increasing
function. -/
theorem IsNIncreasingOn.sub {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    (hg : IsNDecreasingOn n I g) : IsNIncreasingOn n I (fun t ↦ f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Subtracting an `n`-increasing function from an `n`-decreasing function yields an `n`-decreasing
function. -/
theorem IsNDecreasingOn.sub {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    (hg : IsNIncreasingOn n I g) : IsNDecreasingOn n I (fun t ↦ f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums of `n`-increasing functions are `n`-increasing. -/
theorem isNIncreasingOn_sum {α : Type*} {n : ℕ} {I : Set ℝ} {u : Finset α} {F : α → ℝ → ℝ}
    (hF : ∀ j ∈ u, IsNIncreasingOn n I (F j)) :
    IsNIncreasingOn n I (fun t ↦ ∑ j ∈ u, F j t) :=
  fun x hx hxI ↦ by
    rw [PaperLib.Lagrange.dividedDiff_sum]
    exact Finset.sum_nonneg fun j hj ↦ hF j hj x hx hxI

/-- Finite sums of `n`-decreasing functions are `n`-decreasing. -/
theorem isNDecreasingOn_sum {α : Type*} {n : ℕ} {I : Set ℝ} {u : Finset α} {F : α → ℝ → ℝ}
    (hF : ∀ j ∈ u, IsNDecreasingOn n I (F j)) :
    IsNDecreasingOn n I (fun t ↦ ∑ j ∈ u, F j t) := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos]
  intro x hx hxI
  rw [PaperLib.Lagrange.dividedDiff_sum]
  exact Finset.sum_nonpos fun j hj ↦ isNDecreasingOn_iff_dividedDiff_nonpos.mp (hF j hj) x hx hxI

/-- Nonnegative left scalar multiplication preserves `IsNIncreasingOn`. -/
theorem IsNIncreasingOn.const_mul {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    {c : ℝ} (hc : 0 ≤ c) : IsNIncreasingOn n I (fun t ↦ c * f t) :=
  fun x hx hxI ↦ by
    rw [PaperLib.Lagrange.dividedDiff_const_mul]
    exact mul_nonneg hc (hf x hx hxI)

/-- Nonnegative scalar action preserves `IsNIncreasingOn`. -/
theorem IsNIncreasingOn.smul {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    {c : ℝ} (hc : 0 ≤ c) : IsNIncreasingOn n I (c • f) :=
  hf.const_mul hc

/-- Nonpositive left scalar multiplication sends `IsNIncreasingOn` to `IsNDecreasingOn`. -/
theorem IsNIncreasingOn.const_mul_of_nonpos {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) {c : ℝ} (hc : c ≤ 0) :
    IsNDecreasingOn n I (fun t ↦ c * f t) := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos]
  intro x hx hxI
  rw [PaperLib.Lagrange.dividedDiff_const_mul]
  exact mul_nonpos_of_nonpos_of_nonneg hc (hf x hx hxI)

/-- Nonnegative left scalar multiplication preserves `IsNDecreasingOn`. -/
theorem IsNDecreasingOn.const_mul {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    {c : ℝ} (hc : 0 ≤ c) : IsNDecreasingOn n I (fun t ↦ c * f t) := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos] at hf ⊢
  intro x hx hxI
  rw [PaperLib.Lagrange.dividedDiff_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hf x hx hxI)

/-- Nonnegative scalar action preserves `IsNDecreasingOn`. -/
theorem IsNDecreasingOn.smul {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    {c : ℝ} (hc : 0 ≤ c) : IsNDecreasingOn n I (c • f) :=
  hf.const_mul hc

/-- Nonpositive left scalar multiplication sends `IsNDecreasingOn` to `IsNIncreasingOn`. -/
theorem IsNDecreasingOn.const_mul_of_nonpos {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) {c : ℝ} (hc : c ≤ 0) :
    IsNIncreasingOn n I (fun t ↦ c * f t) :=
  fun x hx hxI ↦ by
    rw [PaperLib.Lagrange.dividedDiff_const_mul]
    exact mul_nonneg_of_nonpos_of_nonpos hc
      (isNDecreasingOn_iff_dividedDiff_nonpos.mp hf x hx hxI)

/-- Any polynomial `P : Polynomial ℝ` of `natDegree < n` has vanishing `(n + 1)`-point divided
differences and is therefore `n`-increasing on every set `I`. -/
theorem isNIncreasingOn_polynomial_of_natDegree_lt {n : ℕ} (I : Set ℝ) {P : Polynomial ℝ}
    (hP : P.natDegree < n) : IsNIncreasingOn n I (fun t ↦ P.eval t) :=
  fun _ hx _ ↦ (PaperLib.Lagrange.dividedDiff_polynomial_eval_of_natDegree_lt hx hP).ge

/-- Any polynomial `P : Polynomial ℝ` of `natDegree < n` has vanishing `(n + 1)`-point divided
differences and is therefore `n`-decreasing on every set `I`. -/
theorem isNDecreasingOn_polynomial_of_natDegree_lt {n : ℕ} (I : Set ℝ) {P : Polynomial ℝ}
    (hP : P.natDegree < n) : IsNDecreasingOn n I (fun t ↦ P.eval t) := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos]
  exact fun _ hx _ ↦ (PaperLib.Lagrange.dividedDiff_polynomial_eval_of_natDegree_lt hx hP).le

/-- For `1 ≤ n`, every constant function is `n`-increasing on `I`. -/
theorem isNIncreasingOn_const {n : ℕ} (hn : 1 ≤ n) (I : Set ℝ) (c : ℝ) :
    IsNIncreasingOn n I (fun _ ↦ c) := by
  simpa using isNIncreasingOn_polynomial_of_natDegree_lt I (P := Polynomial.C c)
    (by simp; omega)

/-- For `1 ≤ n`, every constant function is `n`-decreasing on `I`. -/
theorem isNDecreasingOn_const {n : ℕ} (hn : 1 ≤ n) (I : Set ℝ) (c : ℝ) :
    IsNDecreasingOn n I (fun _ ↦ c) := by
  simpa using isNDecreasingOn_polynomial_of_natDegree_lt I (P := Polynomial.C c)
    (by simp; omega)

/-- Adding any constant preserves `IsNIncreasingOn` when `1 ≤ n`. -/
theorem IsNIncreasingOn.add_const {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) (c : ℝ) : IsNIncreasingOn n I (fun t ↦ f t + c) :=
  hf.add (isNIncreasingOn_const hn I c)

/-- Adding any constant preserves `IsNDecreasingOn` when `1 ≤ n`. -/
theorem IsNDecreasingOn.add_const {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) (c : ℝ) : IsNDecreasingOn n I (fun t ↦ f t + c) :=
  hf.add (isNDecreasingOn_const hn I c)

/-- Every monomial `t ↦ t ^ k` of degree `k < n` is `n`-increasing on `I`. -/
theorem isNIncreasingOn_pow_of_lt {n k : ℕ} (hk : k < n) (I : Set ℝ) :
    IsNIncreasingOn n I (fun t ↦ t ^ k) :=
  fun _ hx _ ↦ (PaperLib.Lagrange.dividedDiff_pow_of_lt hx hk).ge

/-- Every monomial `t ↦ t ^ k` of degree `k < n` is `n`-decreasing on `I`. -/
theorem isNDecreasingOn_pow_of_lt {n k : ℕ} (hk : k < n) (I : Set ℝ) :
    IsNDecreasingOn n I (fun t ↦ t ^ k) := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos]
  exact fun _ hx _ ↦ (PaperLib.Lagrange.dividedDiff_pow_of_lt hx hk).le

/-- Precomposition with an orientation-preserving affine map `t ↦ a * t + b` (`0 < a`) mapping `J`
into `I` preserves `IsNIncreasingOn`. -/
theorem IsNIncreasingOn.comp_affine_of_pos {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) {a : ℝ} (ha : 0 < a) (b : ℝ) (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNIncreasingOn n J (fun t ↦ f (a * t + b)) := by
  intro x hx hxJ
  have hy : _root_.Function.Injective (fun i ↦ a * x i + b) :=
    (add_left_injective b).comp ((mul_right_injective₀ ha.ne').comp hx)
  rw [PaperLib.Lagrange.dividedDiff_comp_affine ha.ne' b x f]
  exact mul_nonneg (pow_nonneg ha.le n) (hf _ hy fun i ↦ hJI (x i) (hxJ i))

/-- Precomposition with an orientation-preserving affine map `t ↦ a * t + b` (`0 < a`) mapping `J`
into `I` preserves `IsNDecreasingOn`. -/
theorem IsNDecreasingOn.comp_affine_of_pos {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) {a : ℝ} (ha : 0 < a) (b : ℝ) (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNDecreasingOn n J (fun t ↦ f (a * t + b)) :=
  IsNIncreasingOn.comp_affine_of_pos hf ha b hJI

/-- Translation `t ↦ f (t + c)` preserves `IsNIncreasingOn` when `J + c ⊆ I`. -/
theorem IsNIncreasingOn.comp_add_right {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) (c : ℝ) (hJI : ∀ t ∈ J, t + c ∈ I) :
    IsNIncreasingOn n J (fun t ↦ f (t + c)) := by
  simpa using hf.comp_affine_of_pos one_pos c (by simpa using hJI)

/-- Translation `t ↦ f (t + c)` preserves `IsNDecreasingOn` when `J + c ⊆ I`. -/
theorem IsNDecreasingOn.comp_add_right {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) (c : ℝ) (hJI : ∀ t ∈ J, t + c ∈ I) :
    IsNDecreasingOn n J (fun t ↦ f (t + c)) :=
  IsNIncreasingOn.comp_add_right hf c hJI

/-- Translation `t ↦ f (t - c)` preserves `IsNIncreasingOn` when `J - c ⊆ I`. -/
theorem IsNIncreasingOn.comp_sub_right {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) (c : ℝ) (hJI : ∀ t ∈ J, t - c ∈ I) :
    IsNIncreasingOn n J (fun t ↦ f (t - c)) := by
  simpa [sub_eq_add_neg] using hf.comp_add_right (-c) (by simpa [sub_eq_add_neg] using hJI)

/-- Translation `t ↦ f (t - c)` preserves `IsNDecreasingOn` when `J - c ⊆ I`. -/
theorem IsNDecreasingOn.comp_sub_right {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) (c : ℝ) (hJI : ∀ t ∈ J, t - c ∈ I) :
    IsNDecreasingOn n J (fun t ↦ f (t - c)) :=
  IsNIncreasingOn.comp_sub_right hf c hJI

/-- Precomposition of an `n`-increasing function `f` with an orientation-reversing affine map
`t ↦ a * t + b` (`a < 0`) mapping `J` into `I` makes `t ↦ (-1) ^ n * f (a * t + b)`
`n`-increasing on `J`. -/
theorem IsNIncreasingOn.comp_affine_of_neg {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) {a : ℝ} (ha : a < 0) (b : ℝ) (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNIncreasingOn n J (fun t ↦ (-1 : ℝ) ^ n * f (a * t + b)) := by
  intro x hx hxJ
  have hy : _root_.Function.Injective (fun i ↦ a * x i + b) :=
    (add_left_injective b).comp ((mul_right_injective₀ ha.ne).comp hx)
  rw [PaperLib.Lagrange.dividedDiff_const_mul,
    PaperLib.Lagrange.dividedDiff_comp_affine ha.ne b x f, ← mul_assoc,
    ← mul_pow, neg_one_mul]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr ha.le) n) (hf _ hy fun i ↦ hJI (x i) (hxJ i))

/-- Precomposition of an `n`-decreasing function `f` with an orientation-reversing affine map
`t ↦ a * t + b` (`a < 0`) mapping `J` into `I` makes `t ↦ (-1) ^ n * f (a * t + b)`
`n`-decreasing on `J`. -/
theorem IsNDecreasingOn.comp_affine_of_neg {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) {a : ℝ} (ha : a < 0) (b : ℝ) (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNDecreasingOn n J (fun t ↦ (-1 : ℝ) ^ n * f (a * t + b)) := by
  have h := IsNIncreasingOn.comp_affine_of_neg hf ha b hJI
  exact h.congr fun _ _ ↦ by simp [mul_neg]

/-- For even `n`, precomposition with `t ↦ a * t + b` (`a < 0`) preserves `IsNIncreasingOn`. -/
theorem IsNIncreasingOn.comp_affine_of_neg_of_even {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) (hn : Even n) {a : ℝ} (ha : a < 0) (b : ℝ)
    (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNIncreasingOn n J (fun t ↦ f (a * t + b)) :=
  (hf.comp_affine_of_neg ha b hJI).congr fun _ _ ↦ by simp [hn.neg_one_pow]

/-- For odd `n`, precomposition with `t ↦ a * t + b` (`a < 0`) sends `IsNIncreasingOn` to
`IsNDecreasingOn`. -/
theorem IsNIncreasingOn.comp_affine_of_neg_of_odd {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) (hn : Odd n) {a : ℝ} (ha : a < 0) (b : ℝ)
    (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNDecreasingOn n J (fun t ↦ f (a * t + b)) := by
  rw [← isNIncreasingOn_neg_fun_iff]
  exact (hf.comp_affine_of_neg ha b hJI).congr fun _ _ ↦ by simp [hn.neg_one_pow]

/-- For even `n`, precomposition with `t ↦ a * t + b` (`a < 0`) preserves `IsNDecreasingOn`. -/
theorem IsNDecreasingOn.comp_affine_of_neg_of_even {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) (hn : Even n) {a : ℝ} (ha : a < 0) (b : ℝ)
    (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNDecreasingOn n J (fun t ↦ f (a * t + b)) :=
  (hf.comp_affine_of_neg ha b hJI).congr fun _ _ ↦ by simp [hn.neg_one_pow]

/-- For odd `n`, precomposition with `t ↦ a * t + b` (`a < 0`) sends `IsNDecreasingOn` to
`IsNIncreasingOn`. -/
theorem IsNDecreasingOn.comp_affine_of_neg_of_odd {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) (hn : Odd n) {a : ℝ} (ha : a < 0) (b : ℝ)
    (hJI : ∀ t ∈ J, a * t + b ∈ I) :
    IsNIncreasingOn n J (fun t ↦ f (a * t + b)) := by
  rw [← isNDecreasingOn_neg_fun_iff]
  exact (hf.comp_affine_of_neg ha b hJI).congr fun _ _ ↦ by simp [hn.neg_one_pow]

/-- Reflection `t ↦ (-1) ^ n * f (-t)` preserves `IsNIncreasingOn` when `-J ⊆ I`. -/
theorem IsNIncreasingOn.comp_neg {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    (hJI : ∀ t ∈ J, -t ∈ I) : IsNIncreasingOn n J (fun t ↦ (-1 : ℝ) ^ n * f (-t)) := by
  simpa using hf.comp_affine_of_neg neg_one_lt_zero 0 (by simpa using hJI)

/-- Reflection `t ↦ (-1) ^ n * f (-t)` preserves `IsNDecreasingOn` when `-J ⊆ I`. -/
theorem IsNDecreasingOn.comp_neg {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    (hJI : ∀ t ∈ J, -t ∈ I) : IsNDecreasingOn n J (fun t ↦ (-1 : ℝ) ^ n * f (-t)) := by
  simpa using hf.comp_affine_of_neg neg_one_lt_zero 0 (by simpa using hJI)

/-- Reflection `t ↦ (-1) ^ n * f (c - t)` preserves `IsNIncreasingOn` when `c - J ⊆ I`. -/
theorem IsNIncreasingOn.comp_sub_left {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) (c : ℝ) (hJI : ∀ t ∈ J, c - t ∈ I) :
    IsNIncreasingOn n J (fun t ↦ (-1 : ℝ) ^ n * f (c - t)) := by
  simpa [sub_eq_neg_add] using
    hf.comp_affine_of_neg neg_one_lt_zero c (by simpa [sub_eq_neg_add] using hJI)

/-- Reflection `t ↦ (-1) ^ n * f (c - t)` preserves `IsNDecreasingOn` when `c - J ⊆ I`. -/
theorem IsNDecreasingOn.comp_sub_left {n : ℕ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) (c : ℝ) (hJI : ∀ t ∈ J, c - t ∈ I) :
    IsNDecreasingOn n J (fun t ↦ (-1 : ℝ) ^ n * f (c - t)) := by
  simpa [sub_eq_neg_add] using
    hf.comp_affine_of_neg neg_one_lt_zero c (by simpa [sub_eq_neg_add] using hJI)

/-- **Pointwise limit closure for `IsNIncreasingOn`:** if `F a` is eventually `n`-increasing on `I`
along a nontrivial filter `l` and `F a t → f t` for every `t ∈ I`, then `f` is `n`-increasing on
`I`. -/
theorem isNIncreasingOn_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ} {I : Set ℝ}
    {F : α → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ᶠ a in l, IsNIncreasingOn n I (F a))
    (hlim : ∀ t ∈ I, Tendsto (fun a ↦ F a t) l (𝓝 (f t))) :
    IsNIncreasingOn n I f := by
  intro x hx hxI
  exact ge_of_tendsto (PaperLib.Lagrange.tendsto_dividedDiff fun i ↦ hlim (x i) (hxI i))
    (hF.mono fun _ ha ↦ ha x hx hxI)

/-- **Pointwise limit closure for `IsNDecreasingOn`:** if `F a` is eventually `n`-decreasing on `I`
along a nontrivial filter `l` and `F a t → f t` for every `t ∈ I`, then `f` is `n`-decreasing on
`I`. -/
theorem isNDecreasingOn_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ} {I : Set ℝ}
    {F : α → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ᶠ a in l, IsNDecreasingOn n I (F a))
    (hlim : ∀ t ∈ I, Tendsto (fun a ↦ F a t) l (𝓝 (f t))) :
    IsNDecreasingOn n I f := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos]
  intro x hx hxI
  exact le_of_tendsto (PaperLib.Lagrange.tendsto_dividedDiff fun i ↦ hlim (x i) (hxI i))
    (hF.mono fun _ ha ↦ isNDecreasingOn_iff_dividedDiff_nonpos.mp ha x hx hxI)

end ConeAffineAndLimits

section DerivativeReduction

private lemma tendsto_sub_div_of_hasDerivWithinAt_Ioi {f : ℝ → ℝ} {t d : ℝ}
    (hd : HasDerivWithinAt f d (Set.Ioi t) t) :
    Tendsto (fun h : ℝ ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 d) := by
  have hslope : Tendsto (slope f t) (𝓝[>] t) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  have hadd : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
  have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝 t) :=
    (by simpa [add_zero] using hadd.tendsto : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t)).mono_left
      nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, t < t + h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact lt_add_of_pos_right t hh
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos_ev
  refine (hslope.comp hshift).congr fun h ↦ ?_
  simp [slope_def_field]

/-- **Right-derivative reduction (`(n + 1)`-increasing implies `n`-increasing of the right
derivative):** if `f` is `(n + 1)`-increasing on `I`, every point `t ∈ I` admits small positive
right shifts in `I`, and `f` has right derivative `f' t` at every `t ∈ I`, then `f'` is
`n`-increasing on `I`. -/
theorem IsNIncreasingOn.of_hasDerivWithinAt_Ioi {n : ℕ} {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : IsNIncreasingOn (n + 1) I f) (hI : ∀ t ∈ I, ∀ᶠ h in 𝓝[>] (0 : ℝ), t + h ∈ I)
    (hf' : ∀ t ∈ I, HasDerivWithinAt f (f' t) (Set.Ioi t) t) :
    IsNIncreasingOn n I f' := by
  rw [isNIncreasingOn_iff_strictMono]
  intro x hx hxI
  have hmem : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i : Fin (n + 1), x i + h ∈ I :=
    eventually_all.mpr fun i ↦ hI (x i) (hxI i)
  have hgap : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i : Fin n, x i.castSucc + h < x i.succ :=
    eventually_all.mpr fun i ↦ by
      have hpos : 0 < x i.succ - x i.castSucc := sub_pos.mpr (hx Fin.castSucc_lt_succ)
      have hlt_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < x i.succ - x i.castSucc :=
        nhdsWithin_le_nhds (Iio_mem_nhds hpos)
      filter_upwards [hlt_ev] with h hh
      linarith
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 ≤ _root_.Lagrange.dividedDiff x (fun t ↦ (f (t + h) - f t) / h) := by
    filter_upwards [self_mem_nhdsWithin, hmem, hgap] with h (hh : 0 < h) hxh hg
    rw [PaperLib.Lagrange.dividedDiff_shift_sub_div_of_strictMono hx hh hg f]
    exact Finset.sum_nonneg fun j _ ↦
      hf (PaperLib.Lagrange.shiftInsert x h j)
        (PaperLib.Lagrange.strictMono_shiftInsert hx hh hg j).injective
        (PaperLib.Lagrange.shiftInsert_mem hxI hxh j)
  exact ge_of_tendsto
    (PaperLib.Lagrange.tendsto_dividedDiff fun i ↦
      tendsto_sub_div_of_hasDerivWithinAt_Ioi (hf' _ (hxI i)))
    hev

/-- **Right-derivative reduction for `IsNDecreasingOn`:** if `f` is `(n + 1)`-decreasing on `I`,
every `t ∈ I` admits small positive right shifts in `I`, and `f` has right derivative `f' t` at
every `t ∈ I`, then `f'` is `n`-decreasing on `I`. -/
theorem IsNDecreasingOn.of_hasDerivWithinAt_Ioi {n : ℕ} {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : IsNDecreasingOn (n + 1) I f) (hI : ∀ t ∈ I, ∀ᶠ h in 𝓝[>] (0 : ℝ), t + h ∈ I)
    (hf' : ∀ t ∈ I, HasDerivWithinAt f (f' t) (Set.Ioi t) t) :
    IsNDecreasingOn n I f' :=
  IsNIncreasingOn.of_hasDerivWithinAt_Ioi hf hI fun t ht ↦ (hf' t ht).neg

/-- **Derivative reduction on open sets (`HasDerivAt` form):** if `I : Set ℝ` is open, `f` is
`(n + 1)`-increasing on `I`, and `HasDerivAt f (f' t) t` holds for every `t ∈ I`, then `f'` is
`n`-increasing on `I`. -/
theorem IsNIncreasingOn.hasDerivAt {n : ℕ} {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : IsNIncreasingOn (n + 1) I f) (hI : IsOpen I) (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) :
    IsNIncreasingOn n I f' := by
  refine hf.of_hasDerivWithinAt_Ioi (fun t ht ↦ ?_) (fun t ht ↦ (hf' t ht).hasDerivWithinAt)
  have hadd : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
  have ht0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by simpa [add_zero] using hadd.tendsto
  exact nhdsWithin_le_nhds (ht0.eventually (hI.mem_nhds ht))

/-- **Derivative reduction on open sets for `IsNDecreasingOn` (`HasDerivAt` form).** -/
theorem IsNDecreasingOn.hasDerivAt {n : ℕ} {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : IsNDecreasingOn (n + 1) I f) (hI : IsOpen I) (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) :
    IsNDecreasingOn n I f' :=
  IsNIncreasingOn.hasDerivAt hf hI fun t ht ↦ (hf' t ht).neg

/-- If `I : Set ℝ` is open and `f` is differentiable and `(n + 1)`-increasing on `I`, then `deriv f`
is `n`-increasing on `I`. -/
theorem IsNIncreasingOn.deriv {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn (n + 1) I f) (hI : IsOpen I) (hdiff : DifferentiableOn ℝ f I) :
    IsNIncreasingOn n I (deriv f) :=
  hf.hasDerivAt hI fun _ ht ↦ (hdiff.differentiableAt (hI.mem_nhds ht)).hasDerivAt

/-- If `I : Set ℝ` is open and `f` is differentiable and `(n + 1)`-decreasing on `I`, then `deriv f`
is `n`-decreasing on `I`. -/
theorem IsNDecreasingOn.deriv {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn (n + 1) I f) (hI : IsOpen I) (hdiff : DifferentiableOn ℝ f I) :
    IsNDecreasingOn n I (deriv f) :=
  hf.hasDerivAt hI fun _ ht ↦ (hdiff.differentiableAt (hI.mem_nhds ht)).hasDerivAt

/-- **Iterated-derivative order reduction:** if `I : Set ℝ` is open, `f` is `(n + k)`-increasing on
`I`, and `iteratedDeriv j f` is differentiable on `I` for all `j < k`, then `iteratedDeriv k f` is
`n`-increasing on `I`. -/
theorem IsNIncreasingOn.iteratedDeriv {n k : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn (n + k) I f) (hI : IsOpen I)
    (hdiff : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) I) :
    IsNIncreasingOn n I (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hf_eq : IsNIncreasingOn ((n + 1) + k) I f := by
      rwa [show (n + 1) + k = n + (k + 1) by omega]
    exact (ih hf_eq fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj)).deriv hI
      (hdiff k (Nat.lt_succ_self k))

/-- **Iterated-derivative order reduction for `IsNDecreasingOn`.** -/
theorem IsNDecreasingOn.iteratedDeriv {n k : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn (n + k) I f) (hI : IsOpen I)
    (hdiff : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) I) :
    IsNDecreasingOn n I (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hf_eq : IsNDecreasingOn ((n + 1) + k) I f := by
      rwa [show (n + 1) + k = n + (k + 1) by omega]
    exact (ih hf_eq fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj)).deriv hI
      (hdiff k (Nat.lt_succ_self k))

end DerivativeReduction

section Witnesses

/-- The critical monomial `t ↦ t ^ n` has `(n + 1)`-point divided difference identically `1` and is
therefore `n`-increasing on every subset `I : Set ℝ`. -/
theorem isNIncreasingOn_pow_self (n : ℕ) (I : Set ℝ) : IsNIncreasingOn n I (fun t ↦ t ^ n) :=
  fun _ hx _ ↦ (PaperLib.Lagrange.dividedDiff_pow_self hx).trans_ge zero_le_one

/-- The negated critical monomial `t ↦ -t ^ n` is `n`-decreasing on every subset `I : Set ℝ`. -/
theorem isNDecreasingOn_neg_pow_self (n : ℕ) (I : Set ℝ) :
    IsNDecreasingOn n I (fun t ↦ -t ^ n) := by
  rw [isNDecreasingOn_iff_dividedDiff_nonpos]
  intro x hx _
  rw [PaperLib.Lagrange.dividedDiff_neg, PaperLib.Lagrange.dividedDiff_pow_self hx]
  norm_num

/-- On any infinite subset `I : Set ℝ`, the negated critical monomial `t ↦ -t ^ n` is **not**
`n`-increasing on `I`. -/
theorem not_isNIncreasingOn_neg_pow_self_of_infinite {I : Set ℝ} (hI : I.Infinite) (n : ℕ) :
    ¬ IsNIncreasingOn n I (fun t ↦ -t ^ n) := by
  intro hf
  let e := hI.natEmbedding
  let x : Fin (n + 1) → ℝ := fun i ↦ (e i.val).val
  have hx : _root_.Function.Injective x :=
    Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  have hxI : ∀ i, x i ∈ I := fun i ↦ (e i.val).property
  have hdd := hf x hx hxI
  rw [PaperLib.Lagrange.dividedDiff_neg, PaperLib.Lagrange.dividedDiff_pow_self hx] at hdd
  linarith

/-- On any nonempty open interval `Set.Ioo a b` (`a < b`), `t ↦ -t ^ n` is not `n`-increasing. -/
theorem not_isNIncreasingOn_neg_pow_self_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) :
    ¬ IsNIncreasingOn n (Set.Ioo a b) (fun t ↦ -t ^ n) :=
  not_isNIncreasingOn_neg_pow_self_of_infinite (Set.Ioo_infinite hab) n

/-- Globally on `Set.univ`, `t ↦ -t ^ n` is not `n`-increasing. -/
theorem not_isNIncreasingOn_neg_pow_self (n : ℕ) :
    ¬ IsNIncreasingOn n Set.univ (fun t ↦ -t ^ n) :=
  not_isNIncreasingOn_neg_pow_self_of_infinite Set.infinite_univ n

/-- Non-vacuity witness: on any infinite subset `I : Set ℝ`, there exists a function `f : ℝ → ℝ`
that is `n`-increasing on `I` and strictly non-polynomial-trivial (`¬ IsNDecreasingOn n I f`). -/
theorem exists_isNIncreasingOn {I : Set ℝ} (hI : I.Infinite) (n : ℕ) :
    ∃ f : ℝ → ℝ, IsNIncreasingOn n I f ∧ ¬ IsNDecreasingOn n I f :=
  ⟨fun t ↦ t ^ n, isNIncreasingOn_pow_self n I, fun h ↦
    not_isNIncreasingOn_neg_pow_self_of_infinite hI n h⟩

/-- Non-tautology witness: on any infinite subset `I : Set ℝ`, there exists a smooth function that
is not `n`-increasing on `I`. -/
theorem exists_not_isNIncreasingOn {I : Set ℝ} (hI : I.Infinite) (n : ℕ) :
    ∃ f : ℝ → ℝ, ¬ IsNIncreasingOn n I f :=
  ⟨fun t ↦ -t ^ n, not_isNIncreasingOn_neg_pow_self_of_infinite hI n⟩

/-- Non-vacuity witness for `IsNDecreasingOn` on any infinite subset `I : Set ℝ`. -/
theorem exists_isNDecreasingOn {I : Set ℝ} (hI : I.Infinite) (n : ℕ) :
    ∃ f : ℝ → ℝ, IsNDecreasingOn n I f ∧ ¬ IsNIncreasingOn n I f :=
  ⟨fun t ↦ -t ^ n, isNDecreasingOn_neg_pow_self n I,
    not_isNIncreasingOn_neg_pow_self_of_infinite hI n⟩

/-- Non-tautology witness for `IsNDecreasingOn` on any infinite subset `I : Set ℝ`. -/
theorem exists_not_isNDecreasingOn {I : Set ℝ} (hI : I.Infinite) (n : ℕ) :
    ∃ f : ℝ → ℝ, ¬ IsNDecreasingOn n I f :=
  ⟨fun t ↦ t ^ n, fun h ↦ not_isNIncreasingOn_neg_pow_self_of_infinite hI n h⟩

end Witnesses

end PaperLib.Function
