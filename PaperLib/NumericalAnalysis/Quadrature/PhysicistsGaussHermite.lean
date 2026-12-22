/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros

/-!
# Gauss–Hermite Quadrature, Christoffel Weights, and Double-Node Error Analysis

This module develops the `n`-point Gauss–Hermite quadrature rule on `ℝ` for the Gaussian weight
`exp (-x ^ 2)` using the physicists' Hermite polynomials `Polynomial.physicistsHermiteR`. It
establishes polynomial exactness up to degree `2 * n - 1`, proves the closed-form Christoffel
weight formulas in terms of `(physicistsHermiteR n).derivative` and `physicistsHermiteR (n + 1)`,
constructs the double-node Hermite interpolant and derives its Cauchy–Rolle pointwise remainder,
proves the classical `C^{2n}` quadrature error formula on `ℝ`, extends the rule to shifted and
scaled Gaussian envelopes `exp (-a * x ^ 2 + κ * x + γ)` (`0 < a`), and provides concrete
low-order (`n = 1, 2`) and degree-`2 * n` sharpness witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Quadrature.physicistsGaussHermiteNode`: `j`-th Gauss–Hermite node `x_j`, given by the `j`-th
  smallest real root `Polynomial.hermiteZero n j` of `physicistsHermiteR n`.
* `Quadrature.physicistsGaussHermiteWeight`: `j`-th Christoffel quadrature weight `w_j`.
* `Quadrature.physicistsGaussHermiteEval`: `n`-point Gauss–Hermite quadrature functional
  `f ↦ ∑ j, w_j * f x_j`.
* `Quadrature.physicistsHermiteDoubleInterp`: double-node Hermite interpolating polynomial of
  degree `< 2 * n` matching values and first derivatives at the Gauss–Hermite nodes.
* `Quadrature.physicistsGaussHermiteShiftedEval`: shifted and scaled `n`-point Gauss–Hermite
  quadrature rule for the quadratic Gaussian weight `exp (-a * x ^ 2 + κ * x + γ)` (`0 < a`).

## Main results

* `Quadrature.physicistsGaussHermiteNode_strictMono`, `Quadrature.physicistsGaussHermiteNode_rev`,
  `Quadrature.physicistsGaussHermiteNode_mid_odd`: strict monotonicity and reflection symmetry of
  Gauss–Hermite nodes.
* `Quadrature.physicistsGaussHermiteEval_eq_integral_of_degree_lt`,
  `Quadrature.sum_physicistsGaussHermiteWeight`: exactness for polynomials of degree `< 2 * n` and
  total weight `√π` for `1 ≤ n`.
* `Quadrature.physicistsGaussHermiteWeight_eq_div_deriv_sq`,
  `Quadrature.physicistsGaussHermiteWeight_eq_div_sq`,
  `Quadrature.physicistsGaussHermiteWeight_pos`, `Quadrature.physicistsGaussHermiteWeight_rev`:
  closed-form Christoffel weights, strict positivity, and reflection symmetry.
* `Quadrature.exists_sub_physicistsHermiteDoubleInterp_eq_iteratedDeriv`,
  `Quadrature.integral_mul_exp_neg_sq_eq_physicistsGaussHermiteEval_add`,
  `Quadrature.abs_integral_mul_exp_neg_sq_sub_physicistsGaussHermiteEval_le`: Cauchy–Rolle
  pointwise interpolation remainder and classical `C^{2n}` quadrature error formula and bound.
* `Quadrature.physicistsGaussHermiteShiftedEval_eq_integral_of_degree_lt`,
  `Quadrature.integral_mul_exp_quadratic_eq_physicistsGaussHermiteShiftedEval_add`: exactness and
  `C^{2n}` error formula for shifted and scaled Gaussian envelopes.
* `Quadrature.physicistsGaussHermite_one_node_weight`,
  `Quadrature.physicistsGaussHermiteEval_one_linear`,
  `Quadrature.physicistsGaussHermiteEval_one_sq_remainder`,
  `Quadrature.physicistsGaussHermite_two_nodes_weights`,
  `Quadrature.physicistsGaussHermiteEval_pow_two_mul_ne_integral`: concrete `n = 1, 2` evaluations
  and degree-`2 * n` sharpness witnesses.

## References

* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ. **23**, American Mathematical
  Society, Providence, RI, 1939, `doi:10.1090/coll/023`, ISBN `9780821810231`.
* A. H. Stroud and D. Secrest, *Gaussian Quadrature Formulas*, Prentice-Hall, Englewood Cliffs, NJ,
  1966.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  Orlando, FL, 1984, `doi:10.1016/c2013-0-10566-1`, ISBN `9780122063602`.
* Eddy de Leon, Caroline Lasser, *Residual-Based Time Discretization on Nonlinear Approximation
  Manifolds: Analysis and Gaussian Applications*, arXiv:2607.15086 (2026) (source licensed under
  CC BY 4.0).

## Tags

numerical integration, Gauss-Hermite quadrature, Christoffel weights, Hermite interpolation,
quadrature error
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter MeasureTheory Set
open scoped Nat Polynomial Topology

namespace Quadrature

/-! ### 1. Gauss–Hermite Quadrature Nodes, Weights, and Evaluation -/

/-- The `j`-th node of the `n`-point Gauss–Hermite quadrature rule, given by the `j`-th smallest
real zero `Polynomial.hermiteZero n j` of the physicists' Hermite polynomial `Hₙ`. -/
@[expose] def physicistsGaussHermiteNode (n : ℕ) (j : Fin n) : ℝ := Polynomial.hermiteZero n j

/-- Definitional characterization of `physicistsGaussHermiteNode`. -/
theorem physicistsGaussHermiteNode_def (n : ℕ) (j : Fin n) :
    physicistsGaussHermiteNode n j = Polynomial.hermiteZero n j := rfl

/-- The `j`-th weight of the `n`-point Gauss–Hermite quadrature rule, given by the Christoffel
number of the Gaussian integral functional at `Polynomial.hermiteZero n`. -/
@[expose] def physicistsGaussHermiteWeight (n : ℕ) (j : Fin n) : ℝ :=
  Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap (Polynomial.hermiteZero n) j

/-- Definitional characterization of `physicistsGaussHermiteWeight`. -/
theorem physicistsGaussHermiteWeight_def (n : ℕ) (j : Fin n) :
    physicistsGaussHermiteWeight n j =
      Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
        (Polynomial.hermiteZero n) j := rfl

/-- The `n`-point Gauss–Hermite quadrature evaluation `∑ j, w_j * f(x_j)`. -/
@[expose] def physicistsGaussHermiteEval (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin n, physicistsGaussHermiteWeight n j * f (physicistsGaussHermiteNode n j)

/-- Definitional characterization of `physicistsGaussHermiteEval`. -/
theorem physicistsGaussHermiteEval_def (n : ℕ) (f : ℝ → ℝ) :
    physicistsGaussHermiteEval n f =
      ∑ j : Fin n, physicistsGaussHermiteWeight n j *
        f (physicistsGaussHermiteNode n j) := rfl

/-- The `0`-point Gauss–Hermite quadrature rule evaluates to `0`. -/
@[simp, grind =] theorem physicistsGaussHermiteEval_zero_nodes (f : ℝ → ℝ) :
    physicistsGaussHermiteEval 0 f = 0 := by
  simp [physicistsGaussHermiteEval_def]

/-- Evaluating `physicistsGaussHermiteEval n` on the zero function gives `0`. -/
@[simp, grind =] theorem physicistsGaussHermiteEval_zero (n : ℕ) :
    physicistsGaussHermiteEval n 0 = 0 := by
  simp [physicistsGaussHermiteEval_def]

/-- Evaluating `physicistsGaussHermiteEval n` on `fun _ ↦ 0` gives `0`. -/
@[simp] theorem physicistsGaussHermiteEval_fun_zero (n : ℕ) :
    physicistsGaussHermiteEval n (fun _ ↦ 0) = 0 :=
  physicistsGaussHermiteEval_zero n

/-- Additivity of `physicistsGaussHermiteEval`. -/
@[simp, grind =] theorem physicistsGaussHermiteEval_add (n : ℕ) (f g : ℝ → ℝ) :
    physicistsGaussHermiteEval n (f + g) =
      physicistsGaussHermiteEval n f + physicistsGaussHermiteEval n g := by
  simp [physicistsGaussHermiteEval_def, mul_add, Finset.sum_add_distrib]

/-- Pointwise additivity of `physicistsGaussHermiteEval`. -/
@[simp] theorem physicistsGaussHermiteEval_fun_add (n : ℕ) (f g : ℝ → ℝ) :
    physicistsGaussHermiteEval n (fun x ↦ f x + g x) =
      physicistsGaussHermiteEval n f + physicistsGaussHermiteEval n g :=
  physicistsGaussHermiteEval_add n f g

/-- Subtractivity of `physicistsGaussHermiteEval`. -/
@[simp, grind =] theorem physicistsGaussHermiteEval_sub (n : ℕ) (f g : ℝ → ℝ) :
    physicistsGaussHermiteEval n (f - g) =
      physicistsGaussHermiteEval n f - physicistsGaussHermiteEval n g := by
  simp [physicistsGaussHermiteEval_def, mul_sub, Finset.sum_sub_distrib]

/-- Pointwise subtractivity of `physicistsGaussHermiteEval`. -/
@[simp] theorem physicistsGaussHermiteEval_fun_sub (n : ℕ) (f g : ℝ → ℝ) :
    physicistsGaussHermiteEval n (fun x ↦ f x - g x) =
      physicistsGaussHermiteEval n f - physicistsGaussHermiteEval n g :=
  physicistsGaussHermiteEval_sub n f g

/-- Negation linearity of `physicistsGaussHermiteEval`. -/
@[simp, grind =] theorem physicistsGaussHermiteEval_neg (n : ℕ) (f : ℝ → ℝ) :
    physicistsGaussHermiteEval n (-f) = -physicistsGaussHermiteEval n f := by
  simp [physicistsGaussHermiteEval_def, Finset.sum_neg_distrib]

/-- Pointwise negation linearity of `physicistsGaussHermiteEval`. -/
@[simp] theorem physicistsGaussHermiteEval_fun_neg (n : ℕ) (f : ℝ → ℝ) :
    physicistsGaussHermiteEval n (fun x ↦ -f x) = -physicistsGaussHermiteEval n f :=
  physicistsGaussHermiteEval_neg n f

/-- Scalar homogeneity of `physicistsGaussHermiteEval`. -/
@[simp, grind =] theorem physicistsGaussHermiteEval_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    physicistsGaussHermiteEval n (c • f) = c * physicistsGaussHermiteEval n f := by
  rw [physicistsGaussHermiteEval_def, physicistsGaussHermiteEval_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise scalar homogeneity of `physicistsGaussHermiteEval`. -/
@[simp] theorem physicistsGaussHermiteEval_fun_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    physicistsGaussHermiteEval n (fun x ↦ c * f x) = c * physicistsGaussHermiteEval n f :=
  physicistsGaussHermiteEval_smul n c f

/-- Congruence of `physicistsGaussHermiteEval` for functions agreeing at all quadrature nodes. -/
theorem physicistsGaussHermiteEval_congr {n : ℕ} {f g : ℝ → ℝ}
    (h : ∀ j : Fin n, f (physicistsGaussHermiteNode n j) = g (physicistsGaussHermiteNode n j)) :
    physicistsGaussHermiteEval n f = physicistsGaussHermiteEval n g := by
  rw [physicistsGaussHermiteEval_def, physicistsGaussHermiteEval_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- The Gauss–Hermite quadrature nodes `physicistsGaussHermiteNode n` are strictly increasing. -/
theorem physicistsGaussHermiteNode_strictMono (n : ℕ) :
    StrictMono (physicistsGaussHermiteNode n) := fun _ _ hij ↦ by
  rw [physicistsGaussHermiteNode_def, physicistsGaussHermiteNode_def]
  exact Polynomial.strictMono_hermiteZero n hij

/-- The Gauss–Hermite quadrature nodes `physicistsGaussHermiteNode n` are pairwise distinct. -/
theorem physicistsGaussHermiteNode_injective (n : ℕ) :
    Function.Injective (physicistsGaussHermiteNode n) :=
  (physicistsGaussHermiteNode_strictMono n).injective

/-- Every Gauss–Hermite node is a root of the real physicists' Hermite polynomial. -/
theorem eval_physicistsHermiteR_physicistsGaussHermiteNode (n : ℕ) (j : Fin n) :
    (Polynomial.physicistsHermiteR n).eval (physicistsGaussHermiteNode n j) = 0 := by
  rw [physicistsGaussHermiteNode_def, Polynomial.eval_hermiteZero]

/-- Every Gauss–Hermite node is a root of `PaperLib.Polynomial.physicistsHermite n` under `aeval`.
-/
@[simp] theorem aeval_physicistsHermite_physicistsGaussHermiteNode (n : ℕ) (j : Fin n) :
    Polynomial.aeval (physicistsGaussHermiteNode n j) (PaperLib.Polynomial.physicistsHermite n) =
      (0 : ℝ) := by
  simpa using eval_physicistsHermiteR_physicistsGaussHermiteNode n j

/-- Reflection symmetry of Gauss–Hermite nodes: `x_{n - 1 - j} = -x_j`. -/
theorem physicistsGaussHermiteNode_rev (n : ℕ) (j : Fin n) :
    physicistsGaussHermiteNode n (Fin.rev j) = -physicistsGaussHermiteNode n j := by
  rw [physicistsGaussHermiteNode_def, physicistsGaussHermiteNode_def, Polynomial.hermiteZero_rev]

/-- For odd quadrature order `2 * k + 1`, the middle Gauss–Hermite node vanishes. -/
theorem physicistsGaussHermiteNode_mid_odd (k : ℕ) :
    physicistsGaussHermiteNode (2 * k + 1) ⟨k, by omega⟩ = 0 := by
  rw [physicistsGaussHermiteNode_def, Polynomial.hermiteZero_mid_odd]

/-! ### 2. Polynomial Exactness and Closed-Form Christoffel Weights -/

private lemma physicistsHermiteR_eq_C_mul_nodal (n : ℕ) :
    Polynomial.physicistsHermiteR n =
      Polynomial.C ((2 : ℝ) ^ n) * Lagrange.nodal Finset.univ (physicistsGaussHermiteNode n) := by
  classical
  have himg : (Polynomial.physicistsHermiteR n).roots.toFinset =
      Finset.univ.image (physicistsGaussHermiteNode n) := by
    ext x; simp only [Multiset.mem_toFinset,
      Polynomial.mem_roots_physicistsHermiteR_iff_exists_hermiteZero,
      Finset.mem_image, Finset.mem_univ, true_and, physicistsGaussHermiteNode_def]
  have hval : (Polynomial.physicistsHermiteR n).roots.toFinset.val =
      (Polynomial.physicistsHermiteR n).roots :=
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots_physicistsHermiteR n)
  conv_lhs => rw [(Polynomial.splits_physicistsHermiteR n).eq_prod_roots]
  rw [Polynomial.leadingCoeff_physicistsHermiteR, ← hval, himg]
  congr 1
  change ∏ x ∈ Finset.univ.image (physicistsGaussHermiteNode n), (Polynomial.X - Polynomial.C x) = _
  rw [Finset.prod_image fun i _ j _ hij ↦ physicistsGaussHermiteNode_injective n hij,
    Lagrange.nodal_eq]

private lemma exists_sum_C_mul_physicistsHermiteR_of_degree_lt :
    ∀ {M : ℕ} {p : ℝ[X]}, p.degree < M →
      ∃ α : ℕ → ℝ, p = ∑ k ∈ Finset.range M, Polynomial.C (α k) * Polynomial.physicistsHermiteR k
  | 0, p, hp => ⟨fun _ ↦ 0, by
      by_contra hne; rw [Finset.sum_range_zero] at hne
      rw [Polynomial.degree_eq_natDegree hne] at hp
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hp)⟩
  | m + 1, p, hp => by
      let c : ℝ := p.coeff m / (Polynomial.physicistsHermiteR m).leadingCoeff
      let g : ℝ[X] := p - Polynomial.C c * Polynomial.physicistsHermiteR m
      have hg_deg : g.degree < m := by
        rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; dsimp only [g, c]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hk with rfl | hgt
        · rw [show (Polynomial.physicistsHermiteR m).coeff m =
                (Polynomial.physicistsHermiteR m).leadingCoeff by
              rw [Polynomial.leadingCoeff, Polynomial.natDegree_physicistsHermiteR],
            div_mul_cancel₀ _
              (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.physicistsHermiteR_ne_zero m)),
            sub_self]
        · rw [Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hgt)),
            Polynomial.coeff_eq_zero_of_degree_lt
              ((Polynomial.degree_physicistsHermiteR m).trans_lt (by exact_mod_cast hgt)),
            mul_zero, sub_zero]
      obtain ⟨α, hα⟩ := exists_sum_C_mul_physicistsHermiteR_of_degree_lt hg_deg
      refine ⟨fun k ↦ if k < m then α k else c, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_right (lt_irrefl m),
        show ∑ k ∈ Finset.range m, Polynomial.C (if k < m then α k else c) *
            Polynomial.physicistsHermiteR k = g by
          rw [hα]; exact Finset.sum_congr rfl fun k hk ↦ by
            rw [ite_eq_left (Finset.mem_range.mp hk)]]
      exact (sub_add_cancel p (Polynomial.C c * Polynomial.physicistsHermiteR m)).symm

private lemma integral_physicistsHermiteR_mul_poly_eq_zero {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) :
    Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR n * q) = 0 := by
  obtain ⟨α, hα⟩ := exists_sum_C_mul_physicistsHermiteR_of_degree_lt hq
  rw [hα, Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [show Polynomial.physicistsHermiteR n *
        (Polynomial.C (α k) * Polynomial.physicistsHermiteR k) =
      α k • (Polynomial.physicistsHermiteR n * Polynomial.physicistsHermiteR k) by
    rw [Polynomial.smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, Polynomial.hermiteIntegralLinearMap_apply]
  simp_rw [Polynomial.eval_mul]
  rw [Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq n k,
    ite_eq_right (Finset.mem_range.mp hk).ne', mul_zero]

/-- **Gauss–Hermite polynomial exactness**: for every polynomial `p : ℝ[X]` of degree strictly less
than `2 * n`, the `n`-point Gauss–Hermite rule integrates `p` against `exp (-x ^ 2)` exactly. -/
theorem physicistsGaussHermiteEval_eq_integral_of_degree_lt (n : ℕ) {p : ℝ[X]}
    (hp : p.degree < 2 * n) :
    physicistsGaussHermiteEval n (fun x ↦ p.eval x) = ∫ x : ℝ, p.eval x * Real.exp (-x ^ 2) := by
  have hnod : Polynomial.physicistsHermiteR n =
      Polynomial.C ((2 : ℝ) ^ n) * Lagrange.nodal Finset.univ (Polynomial.hermiteZero n) := by
    have h := physicistsHermiteR_eq_C_mul_nodal n
    rwa [show Lagrange.nodal Finset.univ (physicistsGaussHermiteNode n) =
        Lagrange.nodal Finset.univ (Polynomial.hermiteZero n) from rfl] at h
  have hquad := Polynomial.quadrature_exact_of_degree_lt_two_mul
    (I := Polynomial.hermiteIntegralLinearMap) (by positivity)
    (Polynomial.strictMono_hermiteZero n).injective hnod
    (fun _ hQ ↦ integral_physicistsHermiteR_mul_poly_eq_zero hQ) hp
  rw [Polynomial.hermiteIntegralLinearMap_apply] at hquad
  rw [hquad, physicistsGaussHermiteEval_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [physicistsGaussHermiteWeight_def, physicistsGaussHermiteNode_def]

/-- Natural-degree form of Gauss–Hermite polynomial exactness for `1 ≤ n` and
`p.natDegree ≤ 2 * n - 1`. -/
theorem physicistsGaussHermiteEval_eq_integral_of_natDegree_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * n - 1) :
    physicistsGaussHermiteEval n (fun x ↦ p.eval x) = ∫ x : ℝ, p.eval x * Real.exp (-x ^ 2) :=
  physicistsGaussHermiteEval_eq_integral_of_degree_lt n
    (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by omega : p.natDegree < 2 * n)))

/-- Total weight identity: for every `1 ≤ n`, the `n`-point Gauss–Hermite weights sum to `√π`. -/
theorem sum_physicistsGaussHermiteWeight (n : ℕ) (hn : 1 ≤ n) :
    ∑ j : Fin n, physicistsGaussHermiteWeight n j = Real.sqrt Real.pi := by
  have h := physicistsGaussHermiteEval_eq_integral_of_degree_lt n (p := 1)
    (by rw [Polynomial.degree_one]; exact_mod_cast (by omega : 0 < 2 * n))
  have hint : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
    simpa using Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq 0 0
  simpa [physicistsGaussHermiteEval_def, hint] using h

/-- Exact evaluation of `physicistsGaussHermiteEval` on constant functions for `1 ≤ n`. -/
theorem physicistsGaussHermiteEval_const (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    physicistsGaussHermiteEval n (fun _ ↦ c) = c * Real.sqrt Real.pi := by
  rw [physicistsGaussHermiteEval_def, ← Finset.sum_mul,
    sum_physicistsGaussHermiteWeight n hn, mul_comm]

/-- Evaluation of `physicistsHermiteR (n + 1)` at a node `physicistsGaussHermiteNode n j`. -/
theorem eval_physicistsHermiteR_succ_at_node {n : ℕ} (j : Fin n) :
    (Polynomial.physicistsHermiteR (n + 1)).eval (physicistsGaussHermiteNode n j) =
      -(2 * (n : ℝ)) *
        (Polynomial.physicistsHermiteR (n - 1)).eval (physicistsGaussHermiteNode n j) := by
  have hs := congrArg (Polynomial.aeval (physicistsGaussHermiteNode n j))
    (PaperLib.Polynomial.physicistsHermite_succ n)
  rw [map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X, map_zsmul, zsmul_eq_mul,
    ← Polynomial.eval_physicistsHermiteR, ← Polynomial.eval_physicistsHermiteR,
    ← Polynomial.eval_physicistsHermiteR, eval_physicistsHermiteR_physicistsGaussHermiteNode] at hs
  push_cast at hs; linear_combination hs

/-- Evaluation of `(physicistsHermiteR n).derivative` at a node `physicistsGaussHermiteNode n j`. -/
theorem eval_derivative_physicistsHermiteR_at_node {n : ℕ} (j : Fin n) :
    (Polynomial.physicistsHermiteR n).derivative.eval (physicistsGaussHermiteNode n j) =
      2 * (n : ℝ) *
        (Polynomial.physicistsHermiteR (n - 1)).eval (physicistsGaussHermiteNode n j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  rw [Polynomial.derivative_physicistsHermiteR_succ, Polynomial.eval_mul, Polynomial.eval_C,
    Nat.succ_sub_one]; push_cast; rfl

/-- Relation between `H_{n+1}` and `H'_n` at each Gauss–Hermite node `x_j`:
`H_{n+1}(x_j) = -H'_n(x_j)`. -/
theorem eval_physicistsHermiteR_succ_at_node_eq_neg_deriv {n : ℕ} (j : Fin n) :
    (Polynomial.physicistsHermiteR (n + 1)).eval (physicistsGaussHermiteNode n j) =
      -((Polynomial.physicistsHermiteR n).derivative.eval (physicistsGaussHermiteNode n j)) := by
  rw [eval_physicistsHermiteR_succ_at_node, eval_derivative_physicistsHermiteR_at_node]; ring

/-- Nonvanishing of `H'_n` at every Gauss–Hermite node `physicistsGaussHermiteNode n j`. -/
theorem eval_derivative_physicistsHermiteR_at_node_ne_zero {n : ℕ} (j : Fin n) :
    (Polynomial.physicistsHermiteR n).derivative.eval (physicistsGaussHermiteNode n j) ≠ 0 := by
  rw [physicistsHermiteR_eq_C_mul_nodal n, Polynomial.derivative_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  have hnw := Lagrange.nodalWeight_ne_zero
    (physicistsGaussHermiteNode_injective n).injOn (Finset.mem_univ j)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)] at hnw
  exact mul_ne_zero (by positivity) fun h0 ↦ hnw (by simp [h0])

/-- Nonvanishing of `H_{n+1}` at every Gauss–Hermite node `physicistsGaussHermiteNode n j`. -/
theorem eval_physicistsHermiteR_succ_at_node_ne_zero {n : ℕ} (j : Fin n) :
    (Polynomial.physicistsHermiteR (n + 1)).eval (physicistsGaussHermiteNode n j) ≠ 0 := by
  rw [eval_physicistsHermiteR_succ_at_node_eq_neg_deriv]
  exact neg_ne_zero.mpr (eval_derivative_physicistsHermiteR_at_node_ne_zero j)

/-- **Closed-form Gauss–Hermite weights (derivative form)**: for every `n ≥ 1` and `j : Fin n`,
`w_j = 2^{n + 1} * n! * √π / (H'_n(x_j)) ^ 2`. -/
theorem physicistsGaussHermiteWeight_eq_div_deriv_sq {n : ℕ} (j : Fin n) :
    physicistsGaussHermiteWeight n j =
      (2 ^ (n + 1) * (n ! : ℝ) * Real.sqrt Real.pi) /
        ((Polynomial.physicistsHermiteR n).derivative.eval
          (physicistsGaussHermiteNode n j)) ^ 2 := by
  -- Step 1: Relate the leading coefficient of the Lagrange basis polynomial to `H'_n(x_j)`.
  have hn_pos : 0 < n := Fin.pos j
  let xj := physicistsGaussHermiteNode n j
  let L := Lagrange.basis Finset.univ (physicistsGaussHermiteNode n) j
  let d := (Polynomial.physicistsHermiteR n).derivative.eval xj
  have hd_ne : d ≠ 0 := eval_derivative_physicistsHermiteR_at_node_ne_zero j
  have hinj : Set.InjOn (physicistsGaussHermiteNode n) (Finset.univ : Finset (Fin n)) :=
    (physicistsGaussHermiteNode_injective n).injOn
  have hL_deg : L.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (Finset.mem_univ j)
  have hL_lc : L.leadingCoeff = 2 ^ n / d := by
    have hnd : d = (2 : ℝ) ^ n *
        (Lagrange.nodal Finset.univ (physicistsGaussHermiteNode n)).derivative.eval xj := by
      dsimp only [d, xj]; rw [physicistsHermiteR_eq_C_mul_nodal n, Polynomial.derivative_C_mul,
        Polynomial.eval_mul, Polynomial.eval_C]
    rw [Lagrange.leadingCoeff_basis hinj (Finset.mem_univ j), ← Lagrange.eval_nodal,
      ← Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
      Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j), hnd]
    have hnod_ne :
        (Lagrange.nodal Finset.univ (physicistsGaussHermiteNode n)).derivative.eval xj ≠ 0 :=
      fun h0 ↦ hd_ne (by simp only [h0, mul_zero] at hnd; exact hnd)
    dsimp only [xj]; field_simp [hnod_ne]
  -- Step 2: Subtract `(2 / d) * H_{n-1}` from `L` to drop degree strictly below `n - 1`.
  let Q := Polynomial.C (2 / d) * Polynomial.physicistsHermiteR (n - 1)
  let R := L - Q
  have hR_deg : R.degree < ((n - 1 : ℕ) : WithBot ℕ) := by
    have hQ_deg : Q.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_C_mul (div_ne_zero two_ne_zero hd_ne),
        Polynomial.degree_physicistsHermiteR]
    have hQ_lc : Q.leadingCoeff = 2 ^ n / d := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_physicistsHermiteR, div_mul_eq_mul_div, mul_comm 2, ← pow_succ,
        Nat.sub_add_cancel hn_pos]
    rw [← hL_deg]; exact Polynomial.degree_sub_lt_left (hL_deg.trans hQ_deg.symm)
      (Lagrange.basis_ne_zero hinj (Finset.mem_univ j)) (hL_lc.trans hQ_lc.symm)
  -- Step 3: Evaluate both quadrature and integral of `H_{n-1} * L` using orthogonality.
  let P := Polynomial.physicistsHermiteR (n - 1) * L
  have hquad := physicistsGaussHermiteEval_eq_integral_of_degree_lt n (p := P)
    ((Polynomial.degree_mul_le _ _).trans_lt (by
      rw [Polynomial.degree_physicistsHermiteR, hL_deg]
      exact_mod_cast (by omega : (n - 1) + (n - 1) < 2 * n)))
  have heval_sum : physicistsGaussHermiteEval n (fun x ↦ P.eval x) =
      physicistsGaussHermiteWeight n j * (Polynomial.physicistsHermiteR (n - 1)).eval xj := by
    rw [physicistsGaussHermiteEval_def, Finset.sum_eq_single j]
    · simp [P, L, xj, Lagrange.eval_basis_self hinj (Finset.mem_univ j)]
    · intro i _ hij; simp [P, L, Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hint_P : ∫ x : ℝ, P.eval x * Real.exp (-x ^ 2) =
      (2 / d) * (2 ^ (n - 1) * (((n - 1)! : ℝ) * Real.sqrt Real.pi)) := by
    have hP_eq : P = Polynomial.C (2 / d) *
          (Polynomial.physicistsHermiteR (n - 1) * Polynomial.physicistsHermiteR (n - 1)) +
        Polynomial.physicistsHermiteR (n - 1) * R := by
      dsimp only [P]; rw [show L = Q + R from (add_sub_cancel Q L).symm]; dsimp only [Q]; ring
    have horth := integral_physicistsHermiteR_mul_poly_eq_zero hR_deg
    rw [Polynomial.hermiteIntegralLinearMap_apply] at horth
    rw [show (fun x : ℝ ↦ P.eval x * Real.exp (-x ^ 2)) = fun x : ℝ ↦
        (2 / d) * ((Polynomial.physicistsHermiteR (n - 1)).eval x *
            (Polynomial.physicistsHermiteR (n - 1)).eval x * Real.exp (-x ^ 2)) +
          (Polynomial.physicistsHermiteR (n - 1) * R).eval x * Real.exp (-x ^ 2) by
        ext x; rw [hP_eq]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring,
      integral_add (((Polynomial.integrable_eval_mul_exp_neg_sq
          (Polynomial.physicistsHermiteR (n - 1) * Polynomial.physicistsHermiteR (n - 1))).congr
          (Filter.Eventually.of_forall fun x ↦ by simp [Polynomial.eval_mul])).const_mul _)
        (Polynomial.integrable_eval_mul_exp_neg_sq _),
      horth, add_zero, integral_const_mul,
      Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq (n - 1) (n - 1), ite_eq_left rfl]
    ring
  -- Step 4: Substitute `H_{n-1}(x_j) = d / (2 * n)` and solve for `w_j`.
  have hprev : (Polynomial.physicistsHermiteR (n - 1)).eval xj = d / (2 * (n : ℝ)) := by
    have hd_eq : d = 2 * (n : ℝ) * (Polynomial.physicistsHermiteR (n - 1)).eval xj :=
      eval_derivative_physicistsHermiteR_at_node j
    field_simp [(by positivity : (2 * (n : ℝ)) ≠ 0)]; linarith
  rw [heval_sum, hint_P, hprev] at hquad
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  apply mul_right_cancel₀ (div_ne_zero hd_ne (by positivity : (2 * (m.succ : ℝ)) ≠ 0))
  rw [hquad, show ((m.succ)! : ℝ) = (m.succ : ℝ) * ((m.succ - 1)! : ℝ) by
      rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul],
    show (2 : ℝ) ^ (m.succ + 1) = 4 * (2 : ℝ) ^ (m.succ - 1) by
      rw [Nat.succ_sub_one, pow_succ, pow_succ]; ring]
  dsimp only [d, xj]; field_simp [hd_ne, (Nat.cast_ne_zero.mpr hn_pos.ne' : (m.succ : ℝ) ≠ 0)]
  norm_num

/-- **Closed-form Gauss–Hermite weights**: for every `n ≥ 1` and `j : Fin n`,
`w_j = 2^{n + 1} * n! * √π / (H_{n+1}(x_j)) ^ 2`. -/
theorem physicistsGaussHermiteWeight_eq_div_sq {n : ℕ} (j : Fin n) :
    physicistsGaussHermiteWeight n j =
      (2 ^ (n + 1) * (n ! : ℝ) * Real.sqrt Real.pi) /
        ((Polynomial.physicistsHermiteR (n + 1)).eval (physicistsGaussHermiteNode n j)) ^ 2 := by
  rw [physicistsGaussHermiteWeight_eq_div_deriv_sq j,
    eval_physicistsHermiteR_succ_at_node_eq_neg_deriv, neg_sq]

/-- Strict positivity of every Gauss–Hermite quadrature weight. -/
theorem physicistsGaussHermiteWeight_pos {n : ℕ} (j : Fin n) :
    0 < physicistsGaussHermiteWeight n j := by
  rw [physicistsGaussHermiteWeight_eq_div_sq j]
  exact div_pos (by positivity [Real.pi_pos])
    (sq_pos_of_ne_zero (eval_physicistsHermiteR_succ_at_node_ne_zero j))

/-- Reflection symmetry of Gauss–Hermite weights: `w_{n - 1 - j} = w_j`. -/
theorem physicistsGaussHermiteWeight_rev (n : ℕ) (j : Fin n) :
    physicistsGaussHermiteWeight n (Fin.rev j) = physicistsGaussHermiteWeight n j := by
  rw [physicistsGaussHermiteWeight_eq_div_sq (Fin.rev j), physicistsGaussHermiteWeight_eq_div_sq j,
    physicistsGaussHermiteNode_rev, Polynomial.eval_physicistsHermiteR,
    PaperLib.Polynomial.physicistsHermite_aeval_neg, ← Polynomial.eval_physicistsHermiteR,
    mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### 3. Double-Node Hermite Interpolation & Classical Error Representation -/

private def nodalSqPoly (n : ℕ) : ℝ[X] :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j)) ^ 2

private lemma nodalSqPoly_eval (n : ℕ) (x : ℝ) :
    (nodalSqPoly n).eval x = ∏ j : Fin n, (x - physicistsGaussHermiteNode n j) ^ 2 := by
  simp [nodalSqPoly, Polynomial.eval_prod]

private lemma nodalSqPoly_monic (n : ℕ) : (nodalSqPoly n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow 2

private lemma nodalSqPoly_natDegree (n : ℕ) : (nodalSqPoly n).natDegree = 2 * n := by
  rw [nodalSqPoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦
    (Polynomial.monic_X_sub_C _).pow 2]
  simp [mul_comm 2 n]

private lemma degree_C_mul_sub_le (a b : ℝ) :
    (Polynomial.C a * (Polynomial.X - Polynomial.C b)).degree ≤ (1 : WithBot ℕ) := by
  have hsub : (Polynomial.X - Polynomial.C b).degree ≤ (1 : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans
      (max_le Polynomial.degree_X.le (Polynomial.degree_C_le.trans zero_le_one))
  exact (Polynomial.degree_mul_le _ _).trans
    ((add_le_add Polynomial.degree_C_le hsub).trans (by norm_num))

private lemma degree_hermite_linear_factor_le (a b c d : ℝ) :
    (Polynomial.C a * (1 - Polynomial.C b * (Polynomial.X - Polynomial.C c)) +
      Polynomial.C d * (Polynomial.X - Polynomial.C c)).degree ≤ (1 : WithBot ℕ) := by
  have h1 : (1 - Polynomial.C b * (Polynomial.X - Polynomial.C c)).degree ≤ (1 : WithBot ℕ) :=
    (Polynomial.degree_sub_le 1 _).trans
      (max_le (Polynomial.degree_one.le.trans zero_le_one) (degree_C_mul_sub_le b c))
  have h2 : (Polynomial.C a * (1 - Polynomial.C b * (Polynomial.X - Polynomial.C c))).degree ≤
      (1 : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le h1).trans (by norm_num))
  exact (Polynomial.degree_add_le _ _).trans (max_le h2 (degree_C_mul_sub_le d c))

/-- Double-node Hermite interpolating polynomial of degree `< 2 * n` on the Gauss–Hermite nodes
`physicistsGaussHermiteNode n`, matching values `f (x_j)` and derivatives `f' (x_j)` for each
`j : Fin n`. -/
@[expose] def physicistsHermiteDoubleInterp (n : ℕ) (f f' : ℝ → ℝ) : ℝ[X] :=
  ∑ j : Fin n,
    (Polynomial.C (f (physicistsGaussHermiteNode n j)) *
        (1 - Polynomial.C (2 *
          (Lagrange.basis Finset.univ (physicistsGaussHermiteNode n) j).derivative.eval
            (physicistsGaussHermiteNode n j)) *
          (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j))) +
      Polynomial.C (f' (physicistsGaussHermiteNode n j)) *
        (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j))) *
      (Lagrange.basis Finset.univ (physicistsGaussHermiteNode n) j) ^ 2

/-- Definitional characterization of `physicistsHermiteDoubleInterp`. -/
theorem physicistsHermiteDoubleInterp_def (n : ℕ) (f f' : ℝ → ℝ) :
    physicistsHermiteDoubleInterp n f f' =
      ∑ j : Fin n,
        (Polynomial.C (f (physicistsGaussHermiteNode n j)) *
            (1 - Polynomial.C (2 * (Lagrange.basis Finset.univ (physicistsGaussHermiteNode n)
              j).derivative.eval (physicistsGaussHermiteNode n j)) *
              (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j))) +
          Polynomial.C (f' (physicistsGaussHermiteNode n j)) *
            (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j))) *
          (Lagrange.basis Finset.univ (physicistsGaussHermiteNode n) j) ^ 2 := rfl

/-- The `0`-node double Hermite interpolant vanishes identically. -/
@[simp, grind =] theorem physicistsHermiteDoubleInterp_zero_nodes (f f' : ℝ → ℝ) :
    physicistsHermiteDoubleInterp 0 f f' = 0 := by simp [physicistsHermiteDoubleInterp_def]

/-- Degree bound for double-node Hermite interpolation:
`(physicistsHermiteDoubleInterp n f f').degree < 2 * n`. -/
theorem degree_physicistsHermiteDoubleInterp_lt (n : ℕ) (f f' : ℝ → ℝ) :
    (physicistsHermiteDoubleInterp n f f').degree < 2 * n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [physicistsHermiteDoubleInterp_def]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [show (2 : WithBot ℕ) * ((m + 1 : ℕ) : WithBot ℕ) = ((2 * (m + 1) : ℕ) : WithBot ℕ) by
        norm_cast]
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * (m + 1)))).mpr fun j _ ↦ ?_
    have hL_deg : (Lagrange.basis Finset.univ (physicistsGaussHermiteNode (m + 1)) j).degree =
        (m : WithBot ℕ) := by
      simpa using Lagrange.degree_basis (physicistsGaussHermiteNode_injective (m + 1)).injOn
        (Finset.mem_univ j)
    have hL2_deg :
        ((Lagrange.basis Finset.univ (physicistsGaussHermiteNode (m + 1)) j) ^ 2).degree ≤
        ((2 * m : ℕ) : WithBot ℕ) := by
      rw [sq]; refine (Polynomial.degree_mul_le _ _).trans ?_; rw [hL_deg]
      exact_mod_cast (by omega : m + m ≤ 2 * m)
    have hlt : (1 : WithBot ℕ) + ((2 * m : ℕ) : WithBot ℕ) < ((2 * (m + 1) : ℕ) : WithBot ℕ) := by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact Nat.cast_lt.mpr (by omega)
    exact (Polynomial.degree_mul_le _ _).trans_lt
      ((add_le_add (degree_hermite_linear_factor_le _ _ _ _) hL2_deg).trans_lt hlt)

/-- Value interpolation property: `(physicistsHermiteDoubleInterp n f f').eval (x_i) = f (x_i)`. -/
@[simp, grind =] theorem eval_physicistsHermiteDoubleInterp_node (n : ℕ) (f f' : ℝ → ℝ)
    (i : Fin n) :
    (physicistsHermiteDoubleInterp n f f').eval (physicistsGaussHermiteNode n i) =
      f (physicistsGaussHermiteNode n i) := by
  have hinj : Set.InjOn (physicistsGaussHermiteNode n) (Finset.univ : Finset (Fin n)) :=
    (physicistsGaussHermiteNode_injective n).injOn
  rw [physicistsHermiteDoubleInterp_def, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp [Lagrange.eval_basis_self hinj (Finset.mem_univ i)]
  · intro j _ hji; simp [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i)]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Derivative interpolation property:
`(physicistsHermiteDoubleInterp n f f').derivative.eval (x_i) = f' (x_i)`. -/
@[simp, grind =] theorem eval_derivative_physicistsHermiteDoubleInterp_node (n : ℕ) (f f' : ℝ → ℝ)
    (i : Fin n) :
    (physicistsHermiteDoubleInterp n f f').derivative.eval (physicistsGaussHermiteNode n i) =
      f' (physicistsGaussHermiteNode n i) := by
  have hinj : Set.InjOn (physicistsGaussHermiteNode n) (Finset.univ : Finset (Fin n)) :=
    (physicistsGaussHermiteNode_injective n).injOn
  rw [physicistsHermiteDoubleInterp_def, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    Finset.sum_eq_single i]
  · have hLi := Lagrange.eval_basis_self hinj (Finset.mem_univ i)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_one, zero_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_zero, hLi]
    ring
  · intro j _ hji
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow,
      Lagrange.eval_basis_of_ne hji (Finset.mem_univ i)]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Uniqueness / polynomial reproduction for double-node Hermite interpolation: every polynomial
`p` of degree `< 2 * n` is reproduced identically by
`physicistsHermiteDoubleInterp n p.eval p'.eval`. -/
theorem physicistsHermiteDoubleInterp_eq_of_degree_lt (n : ℕ) {p : ℝ[X]} (hp : p.degree < 2 * n) :
    physicistsHermiteDoubleInterp n (fun x ↦ p.eval x) (fun x ↦ p.derivative.eval x) = p := by
  let q := p - physicistsHermiteDoubleInterp n (fun x ↦ p.eval x) (fun x ↦ p.derivative.eval x)
  have hq_deg : q.degree < 2 * n :=
    (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt hp (degree_physicistsHermiteDoubleInterp_lt n _ _))
  have hdvd : ∀ j : Fin n, (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j)) ^ 2 ∣ q :=
    fun j ↦ by
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr
        (show q.eval (physicistsGaussHermiteNode n j) = 0 by simp [q])
      have hr0 : r.eval (physicistsGaussHermiteNode n j) = 0 := by
        have hq1 : q.derivative.eval (physicistsGaussHermiteNode n j) = 0 := by
          simp [q, Polynomial.derivative_sub]
        have hdr := congrArg (Polynomial.eval (physicistsGaussHermiteNode n j))
          (congrArg Polynomial.derivative hr)
        simp only [hq1, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
          zero_mul, add_zero] at hdr
        exact hdr.symm
      obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr0; exact ⟨s, by rw [hr, hs]; ring⟩
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin n)) fun i j ↦
      IsCoprime ((Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n i)) ^ 2)
        ((Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j)) ^ 2) := fun i _ j _ hij ↦ by
    refine IsCoprime.pow
      ⟨-Polynomial.C (physicistsGaussHermiteNode n i - physicistsGaussHermiteNode n j)⁻¹,
        Polynomial.C (physicistsGaussHermiteNode n i - physicistsGaussHermiteNode n j)⁻¹, ?_⟩
    have hne := sub_ne_zero.mpr ((physicistsGaussHermiteNode_injective n).ne hij)
    calc (-Polynomial.C (physicistsGaussHermiteNode n i - physicistsGaussHermiteNode n j)⁻¹) *
            (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n i)) +
          Polynomial.C (physicistsGaussHermiteNode n i - physicistsGaussHermiteNode n j)⁻¹ *
            (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode n j))
        = (Polynomial.C (physicistsGaussHermiteNode n i) -
              Polynomial.C (physicistsGaussHermiteNode n j)) *
            Polynomial.C (physicistsGaussHermiteNode n i -
              physicistsGaussHermiteNode n j)⁻¹ := by ring
      _ = 1 := by rw [← map_sub, ← Polynomial.C_mul, mul_inv_cancel₀ hne, map_one]
  have hprod_dvd : nodalSqPoly n ∣ q := Finset.prod_dvd_of_coprime hcop fun j _ ↦ hdvd j
  have hq0 : q = 0 := by
    by_contra hqne
    have hnat_le := Polynomial.natDegree_le_of_dvd hprod_dvd hqne
    rw [nodalSqPoly_natDegree] at hnat_le; rw [Polynomial.degree_eq_natDegree hqne] at hq_deg
    have hq_lt : q.natDegree < 2 * n := WithBot.coe_lt_coe.mp hq_deg; omega
  exact (sub_eq_zero.mp hq0).symm

private lemma exists_iteratedDeriv_eq_zero_of_strictMono_zeros :
    ∀ {m : ℕ} {h : ℝ → ℝ}, ContDiff ℝ m h →
      ∀ (w : Fin (m + 1) → ℝ), StrictMono w → (∀ i, h (w i) = 0) →
        ∃ ξ : ℝ, iteratedDeriv m h ξ = 0
  | 0, _, _, w, _, hw0 => ⟨w 0, by simpa using hw0 0⟩
  | m + 1, h, hh, w, hw_mono, hw0 => by
      have hrolle : ∀ i : Fin (m + 1),
          ∃ y ∈ Set.Ioo (w i.castSucc) (w i.succ), deriv h y = 0 := fun i ↦
        exists_deriv_eq_zero (hw_mono Fin.castSucc_lt_succ)
          hh.continuous.continuousOn ((hw0 i.castSucc).trans (hw0 i.succ).symm)
      choose y hy_mem hy_deriv using hrolle
      have hy_mono : StrictMono y := fun i j hij ↦ (hy_mem i).2.trans
        ((hw_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
      obtain ⟨ξ, hξ⟩ :=
        exists_iteratedDeriv_eq_zero_of_strictMono_zeros hh.deriv' y hy_mono hy_deriv
      exact ⟨ξ, by rwa [iteratedDeriv_succ']⟩

private lemma poly_contDiff (p : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) m

private lemma iteratedDeriv_poly_eval (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ p.eval t) x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply,
        show deriv (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ p.derivative.eval t from
          funext fun t ↦ (p.hasDerivAt t).deriv, ih p.derivative]

private lemma iterate_derivative_nodalSqPoly_eval (n : ℕ) (x : ℝ) :
    (Polynomial.derivative^[2 * n] (nodalSqPoly n)).eval x = ((2 * n)! : ℝ) := by
  have hconst : (Polynomial.derivative^[2 * n] (nodalSqPoly n)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative (nodalSqPoly n) (2 * n)).trans
      (by rw [nodalSqPoly_natDegree]; omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hconst, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← nodalSqPoly_natDegree n, Polynomial.coeff_natDegree, (nodalSqPoly_monic n).leadingCoeff,
    nsmul_eq_mul, mul_one]

private lemma exists_iteratedDeriv_eq_zero_of_double_roots {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (2 * (m + 1)) g) {x : ℝ} {node : Fin (m + 1) → ℝ}
    (hnode : Function.Injective node) (hnot : ∀ j, x ≠ node j)
    (hgx : g x = 0) (hg0 : ∀ j, g (node j) = 0) (hg1 : ∀ j, deriv g (node j) = 0) :
    ∃ ξ : ℝ, iteratedDeriv (2 * (m + 1)) g ξ = 0 := by
  classical
  -- Step 1: Collect `{x} ∪ {node j}` as `m + 2` strictly ordered zeros of `g`.
  let nodeSet := Finset.univ.image node
  let pts := insert x nodeSet
  have hx_not : x ∉ nodeSet := by
    simp only [nodeSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj ↦ hnot j hj.symm
  have hpts_card : pts.card = m + 2 := by
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective _ hnode,
      Finset.card_univ, Fintype.card_fin]
  let z := pts.orderEmbOfFin hpts_card
  have hz_zero : ∀ i : Fin (m + 2), g (z i) = 0 := fun i ↦ by
    rcases Finset.mem_insert.mp (pts.orderEmbOfFin_mem hpts_card i) with hEq | hIm
    · dsimp only [z]; rwa [hEq]
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hIm; dsimp only [z]; rw [← hj]; exact hg0 j
  -- Step 2: Apply Rolle's theorem on each adjacent gap to obtain `m + 1` zeros of `deriv g`.
  have hrolle : ∀ i : Fin (m + 1), ∃ y ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv g y = 0 :=
    fun i ↦ exists_deriv_eq_zero ((pts.orderEmbOfFin hpts_card).strictMono Fin.castSucc_lt_succ)
      hg.continuous.continuousOn ((hz_zero i.castSucc).trans (hz_zero i.succ).symm)
  choose y hy_mem hy_deriv using hrolle
  have hy_mono : StrictMono y := fun i j hij ↦ (hy_mem i).2.trans
    (((pts.orderEmbOfFin hpts_card).strictMono.monotone
      (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
  have hy_not_pts : ∀ i : Fin (m + 1), y i ∉ pts := fun i hy_in ↦ by
    have hy_set : y i ∈ (pts : Set ℝ) := hy_in
    rw [← pts.range_orderEmbOfFin hpts_card] at hy_set; obtain ⟨k, hk⟩ := hy_set
    rcases le_or_gt k.val i.val with hle | hlt
    · linarith [(hy_mem i).1, hk,
        (pts.orderEmbOfFin hpts_card).monotone (show k ≤ i.castSucc from hle)]
    · linarith [(hy_mem i).2, hk,
        (pts.orderEmbOfFin hpts_card).monotone (show i.succ ≤ k from hlt)]
  -- Step 3: Merge the interior Rolle zeros with `{node j}` and iterate Rolle `2 * m + 1` times.
  have hdisj : Disjoint (Finset.univ.image y) nodeSet := by
    rw [Finset.disjoint_left]; intro u hu_y hu_n
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu_y
    exact hy_not_pts i (Finset.mem_insert_of_mem hu_n)
  let zeros := Finset.univ.image y ∪ nodeSet
  have hzeros_card : zeros.card = (2 * m + 1) + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hy_mono.injective,
      Finset.card_image_of_injective _ hnode, Finset.card_univ, Fintype.card_fin]; omega
  let w := zeros.orderEmbOfFin hzeros_card
  have hw_zero : ∀ i, deriv g (w i) = 0 := fun i ↦ by
    rcases Finset.mem_union.mp (zeros.orderEmbOfFin_mem hzeros_card i) with hu_y | hu_n
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hu_y; dsimp only [w]; rw [← hk]; exact hy_deriv k
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hu_n; dsimp only [w]; rw [← hj]; exact hg1 j
  obtain ⟨ξ, hξ⟩ := exists_iteratedDeriv_eq_zero_of_strictMono_zeros
    (ContDiff.deriv' (by convert hg using 2; norm_cast) : ContDiff ℝ (2 * m + 1 : ℕ) (deriv g))
    w (zeros.orderEmbOfFin hzeros_card).strictMono hw_zero
  exact ⟨ξ, by rwa [← iteratedDeriv_succ', show (2 * m + 1) + 1 = 2 * (m + 1) by omega] at hξ⟩

/-- **Cauchy–Rolle pointwise remainder** for double-node Hermite interpolation at the
Gauss–Hermite nodes: for `f` of class `C^{2n}` on `ℝ` and any `x : ℝ`, there exists `ξ : ℝ`
with `f x - H_{2n-1}(x) = (f^{(2n)}(ξ) / (2n)!) * ∏ j, (x - x_j)^2`. -/
theorem exists_sub_physicistsHermiteDoubleInterp_eq_iteratedDeriv (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * n) f) (x : ℝ) :
    ∃ ξ : ℝ, f x - (physicistsHermiteDoubleInterp n f (deriv f)).eval x =
      (iteratedDeriv (2 * n) f ξ / ((2 * n)! : ℝ)) *
        ∏ j : Fin n, (x - physicistsGaussHermiteNode n j) ^ 2 := by
  -- Step 1: Handle `n = 0` and the case where `x` coincides with a quadrature node.
  cases n with
  | zero => exact ⟨x, by simp⟩
  | succ m =>
    by_cases hhit : ∃ j : Fin (m + 1), x = physicistsGaussHermiteNode (m + 1) j
    · obtain ⟨j, rfl⟩ := hhit
      exact ⟨physicistsGaussHermiteNode (m + 1) j, by
        rw [eval_physicistsHermiteDoubleInterp_node, sub_self,
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]⟩
    · -- Step 2: Build auxiliary `g` with double zeros at all nodes and a simple zero at `x`.
      push Not at hhit
      let P := physicistsHermiteDoubleInterp (m + 1) f (deriv f)
      let ω := nodalSqPoly (m + 1)
      have hω_at :
          ∀ j : Fin (m + 1), ω.eval (physicistsGaussHermiteNode (m + 1) j) = 0 := fun j ↦ by
        dsimp only [ω]; rw [nodalSqPoly_eval]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      have hω'_at :
          ∀ j : Fin (m + 1), ω.derivative.eval (physicistsGaussHermiteNode (m + 1) j) = 0 :=
        fun j ↦ by
          have hfac : ω = (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode (m + 1) j)) ^ 2 *
              ∏ i ∈ Finset.univ.erase j,
                (Polynomial.X - Polynomial.C (physicistsGaussHermiteNode (m + 1) i)) ^ 2 :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
          rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp
      let g : ℝ → ℝ := fun t ↦ (f t - P.eval t) * ω.eval x - (f x - P.eval x) * ω.eval t
      have hg_deriv : ∀ t : ℝ, deriv g t =
          (deriv f t - P.derivative.eval t) * ω.eval x -
            (f x - P.eval x) * ω.derivative.eval t := fun t ↦
        ((((hf.differentiable (by norm_cast)) t).hasDerivAt.sub
          (P.hasDerivAt t)).mul_const (ω.eval x) |>.sub
            ((ω.hasDerivAt t).const_mul (f x - P.eval x))).deriv
      -- Step 3: Apply repeated Rolle to get `g^{(2n)}(ξ) = 0` and solve for `f x - P.eval x`.
      obtain ⟨ξ, hξ⟩ := exists_iteratedDeriv_eq_zero_of_double_roots
        (((hf.sub (poly_contDiff P _)).mul contDiff_const).sub
          (contDiff_const.mul (poly_contDiff ω _)))
        (physicistsGaussHermiteNode_injective (m + 1)) hhit (sub_self _)
        (fun j ↦ by simp [P, eval_physicistsHermiteDoubleInterp_node, hω_at j])
        (fun j ↦ by
          rw [hg_deriv]; simp [P, eval_derivative_physicistsHermiteDoubleInterp_node, hω'_at j])
      have hP_zero : (Polynomial.derivative^[2 * (m + 1)] P).eval ξ = 0 := by
        have hP_nat : P.natDegree < 2 * (m + 1) := by
          rcases eq_or_ne P 0 with hP0 | hP0
          · simp [hP0]
          · have hd := degree_physicistsHermiteDoubleInterp_lt (m + 1) f (deriv f)
            rw [Polynomial.degree_eq_natDegree hP0] at hd; exact WithBot.coe_lt_coe.mp hd
        rw [Polynomial.iterate_derivative_eq_zero hP_nat, Polynomial.eval_zero]
      have hg_id : iteratedDeriv (2 * (m + 1)) g ξ =
          iteratedDeriv (2 * (m + 1)) f ξ * ω.eval x -
            (f x - P.eval x) * (((2 * (m + 1))! : ℝ)) := by
        change iteratedDeriv (2 * (m + 1))
            (fun t ↦ (f t - P.eval t) * ω.eval x - (f x - P.eval x) * ω.eval t) ξ = _
        rw [iteratedDeriv_fun_sub ((hf.sub (poly_contDiff P _)).mul contDiff_const).contDiffAt
            (contDiff_const.mul (poly_contDiff ω _)).contDiffAt,
          iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
          iteratedDeriv_fun_sub hf.contDiffAt (poly_contDiff P _).contDiffAt,
          iteratedDeriv_poly_eval, hP_zero, sub_zero, iteratedDeriv_poly_eval,
          iterate_derivative_nodalSqPoly_eval (m + 1) ξ]
      rw [hg_id, sub_eq_zero] at hξ
      have hfac_pos : (0 : ℝ) < ((2 * (m + 1))! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      refine ⟨ξ, ?_⟩; dsimp only [ω] at *; rw [← nodalSqPoly_eval (m + 1) x]
      field_simp [hfac_pos.ne']; linarith

/-- Gaussian moment of the squared nodal polynomial:
`∫ x, (∏ j : Fin n, (x - x_j) ^ 2) * exp (-x ^ 2) = n! * √π / 2 ^ n`. -/
theorem integral_prod_sq_hermiteNode_mul_exp_neg_sq (n : ℕ) :
    ∫ x : ℝ, (∏ j : Fin n, (x - physicistsGaussHermiteNode n j) ^ 2) * Real.exp (-x ^ 2) =
      (n ! : ℝ) * Real.sqrt Real.pi / 2 ^ n := by
  have hfun :
      (fun x : ℝ ↦
        (∏ j : Fin n, (x - physicistsGaussHermiteNode n j) ^ 2) * Real.exp (-x ^ 2)) =
      fun x : ℝ ↦ (2 ^ (2 * n) : ℝ)⁻¹ * ((Polynomial.physicistsHermiteR n).eval x *
        (Polynomial.physicistsHermiteR n).eval x * Real.exp (-x ^ 2)) := by
    ext x
    rw [physicistsHermiteR_eq_C_mul_nodal n, Polynomial.eval_mul, Polynomial.eval_C,
      Lagrange.eval_nodal, Finset.prod_pow]
    have h2ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp [h2ne]; rw [← pow_mul, mul_comm 2 n]
  rw [hfun, integral_const_mul, Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq n n,
    ite_eq_left rfl, show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul]]
  field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]

private lemma exists_le_iteratedDeriv_of_weighted_integral (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * n) f)
    (hf_int : Integrable (fun x : ℝ ↦ f x * Real.exp (-x ^ 2))) :
    ∃ a : ℝ, iteratedDeriv (2 * n) f a ≤
      (((2 * n)! : ℝ) * ((∫ x : ℝ, f x * Real.exp (-x ^ 2)) - physicistsGaussHermiteEval n f)) /
        ((n ! : ℝ) * Real.sqrt Real.pi / 2 ^ n) := by
  classical
  -- Step 1: Express the quadrature error `R` as the weighted integral of `f - P`.
  let P := physicistsHermiteDoubleInterp n f (deriv f)
  have hP_int := Polynomial.integrable_eval_mul_exp_neg_sq P
  let R := ∫ x : ℝ, (f x - P.eval x) * Real.exp (-x ^ 2)
  have hR_eq : R = (∫ x : ℝ, f x * Real.exp (-x ^ 2)) - physicistsGaussHermiteEval n f := by
    dsimp only [R]; rw [show (fun x : ℝ ↦ (f x - P.eval x) * Real.exp (-x ^ 2)) =
        fun x : ℝ ↦ f x * Real.exp (-x ^ 2) - P.eval x * Real.exp (-x ^ 2) by ext x; ring,
      integral_sub hf_int hP_int,
      ← physicistsGaussHermiteEval_eq_integral_of_degree_lt n
          (degree_physicistsHermiteDoubleInterp_lt n f (deriv f)),
      physicistsGaussHermiteEval_congr fun j ↦
        eval_physicistsHermiteDoubleInterp_node n f (deriv f) j]
  let w : ℝ → ℝ := fun x ↦ (nodalSqPoly n).eval x * Real.exp (-x ^ 2)
  let W := ∫ x : ℝ, w x
  have hW_eq : W = (n ! : ℝ) * Real.sqrt Real.pi / 2 ^ n := by
    dsimp only [W, w]; simp_rw [nodalSqPoly_eval]
    exact integral_prod_sq_hermiteNode_mul_exp_neg_sq n
  have hW_pos : 0 < W := by rw [hW_eq]; positivity [Real.pi_pos]
  let Q := ((2 * n)! : ℝ) * R / W
  have hfac_pos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let h₁ : ℝ → ℝ := fun x ↦ (Q / ((2 * n)! : ℝ)) * w x
  let h₂ : ℝ → ℝ := fun x ↦ (f x - P.eval x) * Real.exp (-x ^ 2)
  have hh₁_int : Integrable h₁ :=
    (Polynomial.integrable_eval_mul_exp_neg_sq (nodalSqPoly n)).const_mul _
  have hh₂_int : Integrable h₂ := by
    rw [show h₂ = (fun x ↦ f x * Real.exp (-x ^ 2)) - (fun x ↦ P.eval x * Real.exp (-x ^ 2)) by
      ext x; dsimp only [h₂, Pi.sub_apply]; ring]
    exact hf_int.sub hP_int
  have hh₁_eq : ∫ x : ℝ, h₁ x = R := by
    dsimp only [h₁]; rw [integral_const_mul]; change (Q / ((2 * n)! : ℝ)) * W = R
    dsimp only [Q]; field_simp [hfac_pos.ne', hW_pos.ne']
  -- Step 2: Suppose `f^{(2n)} > Q` everywhere and compare `h₂` against `h₁`.
  rw [← hW_eq, ← hR_eq]; change ∃ a : ℝ, iteratedDeriv (2 * n) f a ≤ Q
  by_contra hno; push Not at hno
  let S := Finset.univ.image (physicistsGaussHermiteNode n)
  let d : ℝ → ℝ := fun x ↦ h₂ x - h₁ x
  have hd_eq : ∀ x : ℝ, ∃ ξx : ℝ, d x = ((iteratedDeriv (2 * n) f ξx - Q) / ((2 * n)! : ℝ)) *
      (nodalSqPoly n).eval x * Real.exp (-x ^ 2) := fun x ↦ by
    obtain ⟨ξx, hξx⟩ := exists_sub_physicistsHermiteDoubleInterp_eq_iteratedDeriv n hf x
    exact ⟨ξx, by dsimp only [d, h₂, h₁, w]; rw [nodalSqPoly_eval, hξx]; ring⟩
  have hd_nonneg : ∀ x : ℝ, 0 ≤ d x := fun x ↦ by
    obtain ⟨ξx, hdx⟩ := hd_eq x; rw [hdx, nodalSqPoly_eval]
    exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr (hno ξx).le) hfac_pos.le)
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_pos _).le
  have hd_pos_off : ∀ x : ℝ, x ∉ S → 0 < d x := fun x hx ↦ by
    obtain ⟨ξx, hdx⟩ := hd_eq x; rw [hdx, nodalSqPoly_eval]
    exact mul_pos (mul_pos (div_pos (sub_pos.mpr (hno ξx)) hfac_pos)
      (Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr fun hEq ↦
        hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩)))) (Real.exp_pos _)
  -- Step 3: Deduce `0 < ∫ d` from positivity on `Sᶜ`, contradicting `∫ d = R - R = 0`.
  have hS_null : volume (S : Set ℝ) = 0 := S.finite_toSet.measure_zero volume
  have hSc_pos : 0 < volume ((S : Set ℝ)ᶜ) := by
    rw [measure_compl S.measurableSet (by simp [hS_null]), Real.volume_univ, hS_null]; simp
  have hd_int_pos : 0 < ∫ x : ℝ, d x :=
    (integral_pos_iff_support_of_nonneg hd_nonneg (hh₂_int.sub hh₁_int)).mpr
      (hSc_pos.trans_le (measure_mono fun x hx ↦ Function.mem_support.mpr (hd_pos_off x hx).ne'))
  rw [show ∫ x : ℝ, d x = (∫ x : ℝ, h₂ x) - (∫ x : ℝ, h₁ x) from integral_sub hh₂_int hh₁_int,
    hh₁_eq] at hd_int_pos
  exact lt_irrefl R (by simp [R, h₂] at hd_int_pos)

/-- **Classical Gauss–Hermite quadrature error formula**: for every `n : ℕ` and `f : ℝ → ℝ` with
`ContDiff ℝ (2 * n) f` such that `x ↦ f x * exp (-x ^ 2)` is Lebesgue-integrable on `ℝ`, there
exists `ξ : ℝ` such that
`∫ x, f x * exp (-x ^ 2) = physicistsGaussHermiteEval n f +
  (n! * √π / (2 ^ n * (2n)!)) * f^{(2n)}(ξ)`. -/
theorem integral_mul_exp_neg_sq_eq_physicistsGaussHermiteEval_add (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * n) f)
    (hf_int : Integrable (fun x : ℝ ↦ f x * Real.exp (-x ^ 2))) :
    ∃ ξ : ℝ, ∫ x : ℝ, f x * Real.exp (-x ^ 2) =
      physicistsGaussHermiteEval n f +
        ((n ! : ℝ) * Real.sqrt Real.pi / (2 ^ n * ((2 * n)! : ℝ))) *
          iteratedDeriv (2 * n) f ξ := by
  let W := (n ! : ℝ) * Real.sqrt Real.pi / 2 ^ n
  let R := (∫ x : ℝ, f x * Real.exp (-x ^ 2)) - physicistsGaussHermiteEval n f
  let Q := ((2 * n)! : ℝ) * R / W
  have hW_pos : 0 < W := by positivity [Real.pi_pos]
  have hfac_pos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨a, ha⟩ := exists_le_iteratedDeriv_of_weighted_integral n hf hf_int
  obtain ⟨b, hb_neg⟩ := exists_le_iteratedDeriv_of_weighted_integral n hf.neg
    (by simpa [neg_mul] using hf_int.neg : Integrable (fun x : ℝ ↦ (-f x) * Real.exp (-x ^ 2)))
  have hb : Q ≤ iteratedDeriv (2 * n) f b := by
    have hneg_int : ∫ x : ℝ, (-f x) * Real.exp (-x ^ 2) = -(∫ x : ℝ, f x * Real.exp (-x ^ 2)) := by
      rw [← integral_neg]; congr 1; ext x; ring
    change iteratedDeriv (2 * n) (-f) b ≤ _ at hb_neg
    rw [iteratedDeriv_neg, hneg_int, physicistsGaussHermiteEval_fun_neg] at hb_neg
    rw [show (((2 * n)! : ℝ) *
        (-(∫ x : ℝ, f x * Real.exp (-x ^ 2)) - -physicistsGaussHermiteEval n f)) /
        W = -Q by dsimp only [Q, R]; ring] at hb_neg
    linarith
  have hg_cont := hf.continuous_iteratedDeriv' (2 * n)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, iteratedDeriv (2 * n) f ξ = Q := by
    rcases le_or_gt a b with hab | hba
    · obtain ⟨ξ, -, hξ⟩ := intermediate_value_Icc hab hg_cont.continuousOn ⟨ha, hb⟩; exact ⟨ξ, hξ⟩
    · obtain ⟨ξ, -, hξ⟩ := intermediate_value_Icc' hba.le hg_cont.continuousOn ⟨ha, hb⟩
      exact ⟨ξ, hξ⟩
  refine ⟨ξ, ?_⟩
  have hRQ : R = (W / ((2 * n)! : ℝ)) * iteratedDeriv (2 * n) f ξ := by
    rw [hξ]; dsimp only [Q]; field_simp [hfac_pos.ne', hW_pos.ne']
  dsimp only [R] at hRQ; rw [sub_eq_iff_eq_add'] at hRQ; rw [hRQ]; dsimp only [W]; ring

/-- Uniform error bound corollary of the classical Gauss–Hermite quadrature error formula when
`|f^{(2n)}| ≤ M` on `ℝ`. -/
theorem abs_integral_mul_exp_neg_sq_sub_physicistsGaussHermiteEval_le (n : ℕ) {M : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * n) f)
    (hf_int : Integrable (fun x : ℝ ↦ f x * Real.exp (-x ^ 2)))
    (hM : ∀ x : ℝ, |iteratedDeriv (2 * n) f x| ≤ M) :
    |(∫ x : ℝ, f x * Real.exp (-x ^ 2)) - physicistsGaussHermiteEval n f| ≤
      ((n ! : ℝ) * Real.sqrt Real.pi / (2 ^ n * ((2 * n)! : ℝ))) * M := by
  obtain ⟨ξ, hξ⟩ := integral_mul_exp_neg_sq_eq_physicistsGaussHermiteEval_add n hf hf_int
  rw [hξ, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity [Real.pi_pos])]
  exact mul_le_mul_of_nonneg_left (hM ξ) (by positivity [Real.pi_pos])

/-! ### 4. Shifted and Scaled Gaussian-Envelope Quadrature -/

/-- The shifted and scaled `n`-point Gauss–Hermite quadrature approximation to
`∫ x, f x * exp (-a * x ^ 2 + κ * x + γ)` for parameters `a, κ, γ : ℝ` (`0 < a`). -/
@[expose] def physicistsGaussHermiteShiftedEval (n : ℕ) (a κ γ : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.exp (κ ^ 2 / (4 * a) + γ) / Real.sqrt a *
    physicistsGaussHermiteEval n (fun u ↦ f (u / Real.sqrt a + κ / (2 * a)))

/-- Definitional characterization of `physicistsGaussHermiteShiftedEval`. -/
theorem physicistsGaussHermiteShiftedEval_def (n : ℕ) (a κ γ : ℝ) (f : ℝ → ℝ) :
    physicistsGaussHermiteShiftedEval n a κ γ f =
      Real.exp (κ ^ 2 / (4 * a) + γ) / Real.sqrt a *
        physicistsGaussHermiteEval n (fun u ↦ f (u / Real.sqrt a + κ / (2 * a))) := rfl

/-- Evaluating `physicistsGaussHermiteShiftedEval` on the zero function gives `0`. -/
@[simp, grind =] theorem physicistsGaussHermiteShiftedEval_zero (n : ℕ) (a κ γ : ℝ) :
    physicistsGaussHermiteShiftedEval n a κ γ 0 = 0 := by
  simp [physicistsGaussHermiteShiftedEval_def]

/-- Evaluating `physicistsGaussHermiteShiftedEval` on `fun _ ↦ 0` gives `0`. -/
@[simp] theorem physicistsGaussHermiteShiftedEval_fun_zero (n : ℕ) (a κ γ : ℝ) :
    physicistsGaussHermiteShiftedEval n a κ γ (fun _ ↦ 0) = 0 :=
  physicistsGaussHermiteShiftedEval_zero n a κ γ

/-- Additivity of `physicistsGaussHermiteShiftedEval`. -/
@[simp, grind =] theorem physicistsGaussHermiteShiftedEval_add (n : ℕ) (a κ γ : ℝ) (f g : ℝ → ℝ) :
    physicistsGaussHermiteShiftedEval n a κ γ (f + g) =
      physicistsGaussHermiteShiftedEval n a κ γ f +
        physicistsGaussHermiteShiftedEval n a κ γ g := by
  simp [physicistsGaussHermiteShiftedEval_def, Pi.add_def, mul_add]

/-- Pointwise additivity of `physicistsGaussHermiteShiftedEval`. -/
@[simp] theorem physicistsGaussHermiteShiftedEval_fun_add (n : ℕ) (a κ γ : ℝ) (f g : ℝ → ℝ) :
    physicistsGaussHermiteShiftedEval n a κ γ (fun x ↦ f x + g x) =
      physicistsGaussHermiteShiftedEval n a κ γ f + physicistsGaussHermiteShiftedEval n a κ γ g :=
  physicistsGaussHermiteShiftedEval_add n a κ γ f g

/-- Scalar homogeneity of `physicistsGaussHermiteShiftedEval`. -/
@[simp, grind =] theorem physicistsGaussHermiteShiftedEval_smul (n : ℕ) (a κ γ c : ℝ) (f : ℝ → ℝ) :
    physicistsGaussHermiteShiftedEval n a κ γ (c • f) =
      c * physicistsGaussHermiteShiftedEval n a κ γ f := by
  rw [physicistsGaussHermiteShiftedEval_def, physicistsGaussHermiteShiftedEval_def]
  simp only [Pi.smul_apply, smul_eq_mul, physicistsGaussHermiteEval_fun_smul]; ring

/-- Pointwise scalar homogeneity of `physicistsGaussHermiteShiftedEval`. -/
@[simp] theorem physicistsGaussHermiteShiftedEval_fun_smul (n : ℕ) (a κ γ c : ℝ) (f : ℝ → ℝ) :
    physicistsGaussHermiteShiftedEval n a κ γ (fun x ↦ c * f x) =
      c * physicistsGaussHermiteShiftedEval n a κ γ f :=
  physicistsGaussHermiteShiftedEval_smul n a κ γ c f

private lemma quadratic_exponent_identity {a : ℝ} (ha : 0 < a) (κ γ u : ℝ) :
    -a * (u / Real.sqrt a + κ / (2 * a)) ^ 2 + κ * (u / Real.sqrt a + κ / (2 * a)) + γ =
      κ ^ 2 / (4 * a) + γ + (-u ^ 2) := by
  have h1 : (u / Real.sqrt a) ^ 2 = u ^ 2 / a := by rw [div_pow, Real.sq_sqrt ha.le]
  calc -a * (u / Real.sqrt a + κ / (2 * a)) ^ 2 + κ * (u / Real.sqrt a + κ / (2 * a)) + γ
      = -a * (u / Real.sqrt a) ^ 2 - 2 * a * (u / Real.sqrt a) * (κ / (2 * a)) -
          a * (κ / (2 * a)) ^ 2 + κ * (u / Real.sqrt a) + κ * (κ / (2 * a)) + γ := by ring
    _ = -a * (u ^ 2 / a) - a * (κ / (2 * a)) ^ 2 + κ * (κ / (2 * a)) + γ := by
          rw [h1]; field_simp [ha.ne']; ring
    _ = κ ^ 2 / (4 * a) + γ + (-u ^ 2) := by field_simp [ha.ne']; ring

private lemma shifted_gaussian_integrand_eq {a : ℝ} (ha : 0 < a) (κ γ : ℝ) (f : ℝ → ℝ) :
    (fun u : ℝ ↦ f (u / Real.sqrt a + κ / (2 * a)) *
        Real.exp (-a * (u / Real.sqrt a + κ / (2 * a)) ^ 2 +
          κ * (u / Real.sqrt a + κ / (2 * a)) + γ)) =
      fun u : ℝ ↦ Real.exp (κ ^ 2 / (4 * a) + γ) *
        (f (u / Real.sqrt a + κ / (2 * a)) * Real.exp (-u ^ 2)) := by
  ext u; rw [quadratic_exponent_identity ha κ γ u, Real.exp_add]; ring

private lemma integrable_shifted_iff {a κ γ : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable (fun u : ℝ ↦ f (u / Real.sqrt a + κ / (2 * a)) * Real.exp (-u ^ 2)) ↔
      Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2 + κ * x + γ)) := by
  let F : ℝ → ℝ := fun x ↦ f x * Real.exp (-a * x ^ 2 + κ * x + γ)
  have hadd : Integrable (fun y : ℝ ↦ F (y + κ / (2 * a))) ↔ Integrable F :=
    ⟨fun h ↦ by simpa using h.comp_add_right (-(κ / (2 * a))), fun h ↦ h.comp_add_right _⟩
  have hdiv := MeasureTheory.integrable_comp_div_iff (fun y ↦ F (y + κ / (2 * a)))
    (Real.sqrt_pos.mpr ha).ne'
  have hconst := integrable_const_mul_iff (μ := volume)
    (IsUnit.mk0 _ (Real.exp_pos (κ ^ 2 / (4 * a) + γ)).ne')
    (fun u : ℝ ↦ f (u / Real.sqrt a + κ / (2 * a)) * Real.exp (-u ^ 2))
  rw [← hconst, ← shifted_gaussian_integrand_eq ha κ γ f]
  exact hdiv.trans hadd

/-- Change of variables reducing a real quadratic-exponent Gaussian integral (`0 < a`) to the
standard `exp (-u ^ 2)` Gaussian integral. -/
theorem integral_mul_exp_quadratic_eq {a : ℝ} (ha : 0 < a) (κ γ : ℝ) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x * Real.exp (-a * x ^ 2 + κ * x + γ) =
      (Real.exp (κ ^ 2 / (4 * a) + γ) / Real.sqrt a) *
        ∫ u : ℝ, f (u / Real.sqrt a + κ / (2 * a)) * Real.exp (-u ^ 2) := by
  have hs_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let F : ℝ → ℝ := fun x ↦ f x * Real.exp (-a * x ^ 2 + κ * x + γ)
  have hdiv : (∫ u : ℝ, F (u / Real.sqrt a + κ / (2 * a))) = Real.sqrt a * ∫ x : ℝ, F x := by
    simpa [smul_eq_mul, abs_of_pos hs_pos, MeasureTheory.integral_add_right_eq_self F (κ / (2 * a))]
      using Measure.integral_comp_div (fun y ↦ F (y + κ / (2 * a))) (Real.sqrt a)
  rw [show (fun u : ℝ ↦ F (u / Real.sqrt a + κ / (2 * a))) =
      fun u : ℝ ↦ Real.exp (κ ^ 2 / (4 * a) + γ) *
        (f (u / Real.sqrt a + κ / (2 * a)) * Real.exp (-u ^ 2)) from
      shifted_gaussian_integrand_eq ha κ γ f, integral_const_mul] at hdiv
  calc ∫ x : ℝ, F x = (Real.sqrt a)⁻¹ * (Real.sqrt a * ∫ x : ℝ, F x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
    _ = (Real.exp (κ ^ 2 / (4 * a) + γ) / Real.sqrt a) *
          ∫ u : ℝ, f (u / Real.sqrt a + κ / (2 * a)) * Real.exp (-u ^ 2) := by rw [← hdiv]; ring

/-- Polynomial exactness of shifted/scaled Gauss–Hermite quadrature for `0 < a` and polynomials
of degree `< 2 * n`. -/
theorem physicistsGaussHermiteShiftedEval_eq_integral_of_degree_lt {a : ℝ} (ha : 0 < a) (κ γ : ℝ)
    (n : ℕ)
    {p : ℝ[X]} (hp : p.degree < 2 * n) :
    physicistsGaussHermiteShiftedEval n a κ γ (fun x ↦ p.eval x) =
      ∫ x : ℝ, p.eval x * Real.exp (-a * x ^ 2 + κ * x + γ) := by
  let aff := Polynomial.C (κ / (2 * a)) + Polynomial.C ((Real.sqrt a)⁻¹) * Polynomial.X
  let q := p.comp aff
  have hq_deg : q.degree < 2 * n := by
    by_cases hq0 : q = 0
    · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hlin : aff.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by
        simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      by_cases hp0 : p = 0
      · simp [q, hp0] at hq0
      · have hp_nat : p.natDegree < 2 * n := by
          rw [Polynomial.degree_eq_natDegree hp0] at hp; exact_mod_cast hp
        rw [Polynomial.degree_eq_natDegree hq0]
        exact_mod_cast (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans_lt
          (by simpa using hp_nat)
  rw [integral_mul_exp_quadratic_eq ha κ γ, physicistsGaussHermiteShiftedEval_def]
  congr 1; simpa only [show ∀ u : ℝ, q.eval u = p.eval (u / Real.sqrt a + κ / (2 * a)) from
    fun u ↦ by simp [q, aff, Polynomial.eval_comp, div_eq_inv_mul, add_comm]] using
    physicistsGaussHermiteEval_eq_integral_of_degree_lt n hq_deg

/-- **Shifted/scaled Gauss–Hermite quadrature error formula** for `0 < a` and `f` of class
`C^{2n}` integrable against `exp (-a * x ^ 2 + κ * x + γ)`. -/
theorem integral_mul_exp_quadratic_eq_physicistsGaussHermiteShiftedEval_add {a : ℝ} (ha : 0 < a)
    (κ γ : ℝ)
    (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n) f)
    (hf_int : Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2 + κ * x + γ))) :
    ∃ ξ : ℝ, ∫ x : ℝ, f x * Real.exp (-a * x ^ 2 + κ * x + γ) =
      physicistsGaussHermiteShiftedEval n a κ γ f +
        ((n ! : ℝ) * Real.sqrt Real.pi / (2 ^ n * ((2 * n)! : ℝ))) *
          (Real.exp (κ ^ 2 / (4 * a) + γ) / (a ^ n * Real.sqrt a)) *
          iteratedDeriv (2 * n) f ξ := by
  let g : ℝ → ℝ := fun u ↦ f (u / Real.sqrt a + κ / (2 * a))
  have hg_cd : ContDiff ℝ (2 * n) g := hf.comp ((contDiff_id.div_const _).add contDiff_const)
  obtain ⟨u₀, hu₀⟩ := integral_mul_exp_neg_sq_eq_physicistsGaussHermiteEval_add n hg_cd
    ((integrable_shifted_iff ha f).mpr hf_int)
  let ξ := u₀ / Real.sqrt a + κ / (2 * a)
  have hderiv : iteratedDeriv (2 * n) g u₀ = (a ^ n)⁻¹ * iteratedDeriv (2 * n) f ξ := by
    rw [show g = fun u ↦ (fun t ↦ f (t + κ / (2 * a))) ((Real.sqrt a)⁻¹ * u) by
        ext u; simp [g, div_eq_inv_mul],
      congrFun (iteratedDeriv_comp_const_mul (n := 2 * n)
        (f := fun t ↦ f (t + κ / (2 * a))) (hf.comp (contDiff_id.add contDiff_const))
        (Real.sqrt a)⁻¹) u₀,
      iteratedDeriv_comp_add_const, inv_pow, pow_mul, Real.sq_sqrt ha.le]
    dsimp only [ξ]; rw [div_eq_inv_mul u₀]
  refine ⟨ξ, ?_⟩
  rw [integral_mul_exp_quadratic_eq ha κ γ f, hu₀, hderiv,
    physicistsGaussHermiteShiftedEval_def, mul_add]
  congr 1; field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']

/-! ### 5. Positive and Negative Benchmark Witnesses -/

/-- Exact `n = 1` Gauss–Hermite node `x₀ = 0` and weight `w₀ = √π`. -/
theorem physicistsGaussHermite_one_node_weight :
    physicistsGaussHermiteNode 1 0 = 0 ∧ physicistsGaussHermiteWeight 1 0 = Real.sqrt Real.pi :=
  ⟨by simpa [Polynomial.physicistsHermiteR_one] using
      eval_physicistsHermiteR_physicistsGaussHermiteNode 1 0,
   by rw [physicistsGaussHermiteWeight_eq_div_deriv_sq 0, Polynomial.physicistsHermiteR_one]; simp⟩

/-- Positive `n = 1` exactness witness on the affine function `x ↦ 3 * x + 2`. -/
theorem physicistsGaussHermiteEval_one_linear :
    physicistsGaussHermiteEval 1 (fun x ↦ 3 * x + 2) = 2 * Real.sqrt Real.pi ∧
      ∫ x : ℝ, (3 * x + 2) * Real.exp (-x ^ 2) = 2 * Real.sqrt Real.pi := by
  let p : ℝ[X] := Polynomial.C 3 * Polynomial.X + Polynomial.C 2
  have hp_deg : p.degree < (2 * 1 : ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans_lt (by simp)))
      (Polynomial.degree_C_le.trans_lt (by simp)))
  have heval : physicistsGaussHermiteEval 1 (fun x ↦ 3 * x + 2) = 2 * Real.sqrt Real.pi := by
    rw [physicistsGaussHermiteEval_def, Fin.sum_univ_one, physicistsGaussHermite_one_node_weight.1,
      physicistsGaussHermite_one_node_weight.2]; ring
  have hint := physicistsGaussHermiteEval_eq_integral_of_degree_lt 1 hp_deg
  simp_rw [show ∀ x : ℝ, p.eval x = 3 * x + 2 from fun x ↦ by simp [p]] at hint
  exact ⟨heval, hint.symm.trans heval⟩

/-- Positive `n = 1` remainder witness on `x ↦ x ^ 2`: quadrature gives `0`, the exact integral is
`√π / 2`, and the `C²` error formula holds at every `ξ : ℝ`. -/
theorem physicistsGaussHermiteEval_one_sq_remainder :
    physicistsGaussHermiteEval 1 (fun x ↦ x ^ 2) = 0 ∧
      ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 ∧
      ∀ ξ : ℝ, ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) =
        physicistsGaussHermiteEval 1 (fun x ↦ x ^ 2) +
          ((1 ! : ℝ) * Real.sqrt Real.pi / (2 ^ 1 * ((2 * 1)! : ℝ))) *
            iteratedDeriv (2 * 1) (fun x : ℝ ↦ x ^ 2) ξ := by
  have heval : physicistsGaussHermiteEval 1 (fun x ↦ x ^ 2) = 0 := by
    rw [physicistsGaussHermiteEval_def, Fin.sum_univ_one,
      physicistsGaussHermite_one_node_weight.1]; simp
  have hint : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa [physicistsGaussHermite_one_node_weight.1] using
      integral_prod_sq_hermiteNode_mul_exp_neg_sq 1
  refine ⟨heval, hint, fun ξ ↦ ?_⟩
  rw [heval, hint, show iteratedDeriv (2 * 1) (fun x : ℝ ↦ x ^ 2) ξ = 2 by
    simp [Nat.descFactorial]]
  norm_num [Nat.factorial]; ring

/-- Exact `n = 2` Gauss–Hermite nodes `∓1 / √2` and equal weights `√π / 2`. -/
theorem physicistsGaussHermite_two_nodes_weights :
    physicistsGaussHermiteNode 2 0 = -(1 / Real.sqrt 2) ∧
      physicistsGaussHermiteNode 2 1 = 1 / Real.sqrt 2 ∧
      ∀ j : Fin 2, physicistsGaussHermiteWeight 2 j = Real.sqrt Real.pi / 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have htwo := Polynomial.probabilistsHermiteZero_two
  rw [Polynomial.probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero,
    Polynomial.probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero] at htwo
  have hx0 : physicistsGaussHermiteNode 2 0 = -(1 / Real.sqrt 2) := by
    rw [physicistsGaussHermiteNode_def]; apply mul_left_cancel₀ hs2.ne'
    rw [htwo.1]; field_simp [hs2.ne']
  have hx1 : physicistsGaussHermiteNode 2 1 = 1 / Real.sqrt 2 := by
    rw [physicistsGaussHermiteNode_def]; apply mul_left_cancel₀ hs2.ne'
    rw [htwo.2]; field_simp [hs2.ne']
  have hw : ∀ j : Fin 2, physicistsGaussHermiteWeight 2 j = Real.sqrt Real.pi / 2 := fun j ↦ by
    rw [physicistsGaussHermiteWeight_eq_div_deriv_sq j]
    have hH2 : (Polynomial.physicistsHermiteR 2).derivative = Polynomial.C 8 * Polynomial.X := by
      rw [Polynomial.derivative_physicistsHermiteR_succ 1, Polynomial.physicistsHermiteR_one,
        ← mul_assoc]
      congr 1; rw [show (2 : ℝ[X]) = Polynomial.C 2 from
        (Polynomial.C_ofNat (n := 2) (R := ℝ)).symm, ← Polynomial.C_mul]; norm_num
    rw [hH2]
    have hx_sq : physicistsGaussHermiteNode 2 j ^ 2 = 1 / 2 := by
      fin_cases j
      · change physicistsGaussHermiteNode 2 0 ^ 2 = 1 / 2
        rw [hx0, neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
      · change physicistsGaussHermiteNode 2 1 ^ 2 = 1 / 2
        rw [hx1, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_pow, hx_sq]
    norm_num [Nat.factorial]; ring
  exact ⟨hx0, hx1, hw⟩

/-- Sharpness / degree-`2n` non-exactness witness: for every `n : ℕ`, the `n`-point
Gauss–Hermite quadrature error on `x ↦ x ^ (2 * n)` equals `n! * √π / 2 ^ n > 0`. -/
theorem physicistsGaussHermiteEval_pow_two_mul_ne_integral (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2) =
      physicistsGaussHermiteEval n (fun x ↦ x ^ (2 * n)) + (n ! : ℝ) * Real.sqrt Real.pi / 2 ^ n ∧
    physicistsGaussHermiteEval n (fun x ↦ x ^ (2 * n)) ≠
      ∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2) := by
  let d := Polynomial.X ^ (2 * n) - nodalSqPoly n
  have hω_deg : (nodalSqPoly n).degree = ((2 * n : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (nodalSqPoly_monic n).ne_zero, nodalSqPoly_natDegree]
  have hd_deg : d.degree < 2 * n := by
    have hX_deg : (Polynomial.X ^ (2 * n) : ℝ[X]).degree = ((2 * n : ℕ) : WithBot ℕ) := by simp
    exact (Polynomial.degree_sub_lt_left (hX_deg.trans hω_deg.symm)
      (pow_ne_zero _ Polynomial.X_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_pow, (nodalSqPoly_monic n).leadingCoeff])).trans_eq hX_deg
  have hquad := physicistsGaussHermiteEval_eq_integral_of_degree_lt n hd_deg
  have hω_quad : physicistsGaussHermiteEval n (fun x ↦ (nodalSqPoly n).eval x) = 0 := by
    rw [physicistsGaussHermiteEval_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [nodalSqPoly_eval, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  have hsplit : (fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-x ^ 2)) = fun x : ℝ ↦
      d.eval x * Real.exp (-x ^ 2) + (nodalSqPoly n).eval x * Real.exp (-x ^ 2) := by
    ext x; simp only [d, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hint_eq : ∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2) =
      physicistsGaussHermiteEval n (fun x ↦ x ^ (2 * n)) +
        (n ! : ℝ) * Real.sqrt Real.pi / 2 ^ n := by
    rw [hsplit, integral_add (Polynomial.integrable_eval_mul_exp_neg_sq d)
        (Polynomial.integrable_eval_mul_exp_neg_sq (nodalSqPoly n)), ← hquad,
      show physicistsGaussHermiteEval n (fun x ↦ d.eval x) =
          physicistsGaussHermiteEval n (fun x ↦ x ^ (2 * n)) by
        rw [show (fun x : ℝ ↦ d.eval x) = fun x : ℝ ↦ x ^ (2 * n) - (nodalSqPoly n).eval x by
            ext x; simp [d], physicistsGaussHermiteEval_fun_sub, hω_quad, sub_zero]]
    simpa [nodalSqPoly_eval] using
      congrArg (physicistsGaussHermiteEval n (fun x ↦ x ^ (2 * n)) + ·)
        (integral_prod_sq_hermiteNode_mul_exp_neg_sq n)
  refine ⟨hint_eq, ?_⟩
  have hpos : 0 < (n ! : ℝ) * Real.sqrt Real.pi / 2 ^ n := by positivity [Real.pi_pos]
  linarith

end Quadrature
