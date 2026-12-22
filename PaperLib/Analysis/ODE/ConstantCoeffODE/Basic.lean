module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Constant-Coefficient Higher-Order Scalar Linear Homogeneous ODEs

Algebraic and analytic theory of higher-order scalar linear homogeneous ODEs with constant complex
or real coefficients on $\mathbb{R}$, represented via univariate polynomial differential operators
$P(\mathrm{D})$:

1. **Polynomial differential operators**: `PaperLib.ODE.polyDiffOp`,
   `PaperLib.ODE.realPolyDiffOp`, degree-bound sum invariance, polynomial and functional linearity,
   complexification compatibility (`PaperLib.ODE.polyDiffOp_map_ofReal`), and exponential
   eigenfunction identities (`PaperLib.ODE.iteratedDeriv_cexp_const_mul`,
   `PaperLib.ODE.polyDiffOp_cexp`, `PaperLib.ODE.iteratedDeriv_rexp_const_mul`,
   `PaperLib.ODE.realPolyDiffOp_rexp`).
2. **Factorization and first-order reduction**: right multiplication by $X$ and $X - C(r)$
   (`PaperLib.ODE.polyDiffOp_mul_X_sub_C`, `PaperLib.ODE.realPolyDiffOp_mul_X_sub_C`),
   integrating-factor classification (`PaperLib.ODE.deriv_sub_mul_eq_zero_iff`), and non-resonant
   exponential forcing (`PaperLib.ODE.exists_particular_deriv_sub_mul_cexp`).
3. **Separable higher-order classification**: complete $C^n$ general solution formulas over
   $\mathbb{C}$ (`PaperLib.ODE.contDiff_and_polyDiffOp_eq_zero_iff`) and $\mathbb{R}$
   (`PaperLib.ODE.contDiff_and_realPolyDiffOp_eq_zero_iff`) when $P$ splits into distinct linear
   factors.
4. **Vandermonde linear independence and non-real root obstructions**: modal uniqueness and
   $\mathbb{C}$-linear independence (`PaperLib.ODE.eq_of_sum_mul_cexp_eq`,
   `PaperLib.ODE.linearIndependent_cexp`), smooth real/imaginary part solutions
   (`PaperLib.ODE.real_re_cexp_sol_of_root`, `PaperLib.ODE.real_im_cexp_sol_of_root`), and
   obstructions to real modal weights and finite real-rate exponential expansions
   (`PaperLib.ODE.not_exists_real_coeff_cexp_of_im_ne_zero`,
   `PaperLib.ODE.not_exists_real_rates_exp_of_im_ne_zero`,
   `PaperLib.ODE.not_exists_real_rates_rexp_of_im_ne_zero`).
5. **Concrete positive and sharpness witnesses**: harmonic oscillator $X^2 + 1$, third-order
   $X^3 - X$, and repeated-root $X^2$ ($y(x) = x$) demonstrating sharpness of `Function.Injective`.

## Main declarations

* `PaperLib.ODE.polyDiffOp`, `PaperLib.ODE.realPolyDiffOp`,
  `PaperLib.ODE.polyDiffOp_eq_sum_range`, `PaperLib.ODE.realPolyDiffOp_eq_sum_range`,
  `PaperLib.ODE.polyDiffOp_map_ofReal`.
* `PaperLib.ODE.iteratedDeriv_cexp_const_mul`, `PaperLib.ODE.polyDiffOp_cexp`,
  `PaperLib.ODE.iteratedDeriv_rexp_const_mul`, `PaperLib.ODE.realPolyDiffOp_rexp`,
  `PaperLib.ODE.polyDiffOp_mul_X_sub_C`, `PaperLib.ODE.realPolyDiffOp_mul_X_sub_C`.
* `PaperLib.ODE.deriv_sub_mul_eq_zero_iff`, `PaperLib.ODE.exists_particular_deriv_sub_mul_cexp`,
  `PaperLib.ODE.contDiff_and_polyDiffOp_eq_zero_iff`,
  `PaperLib.ODE.contDiff_and_realPolyDiffOp_eq_zero_iff`.
* `PaperLib.ODE.eq_of_sum_mul_cexp_eq`, `PaperLib.ODE.linearIndependent_cexp`,
  `PaperLib.ODE.real_re_cexp_sol_of_root`, `PaperLib.ODE.real_im_cexp_sol_of_root`,
  `PaperLib.ODE.not_exists_real_coeff_cexp_of_im_ne_zero`,
  `PaperLib.ODE.not_exists_real_rates_exp_of_im_ne_zero`,
  `PaperLib.ODE.not_exists_real_rates_rexp_of_im_ne_zero`.
* `PaperLib.ODE.contDiff_and_realPolyDiffOp_X_sq_add_one_eq_zero_iff`,
  `PaperLib.ODE.contDiff_and_realPolyDiffOp_X_cube_sub_X_eq_zero_iff`,
  `PaperLib.ODE.polyDiffOp_X_sq_ofReal_id_sharpness`,
  `PaperLib.ODE.realPolyDiffOp_X_sq_id_sharpness`.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, Springer, 1996,
  `doi:10.1007/978-3-642-05221-7`.
* T. Miura, S. Miyajima, and S.-E. Takahasi, *Hyers–Ulam stability of linear differential operator
  with constant coefficients*, Math. Nachr. **258** (2003), 90–96,
  `doi:10.1002/mana.200310088`.
* S.-M. Jung, *Hyers–Ulam stability of a system of first order linear differential equations with
  constant coefficients*, J. Math. Anal. Appl. **320** (2006), 549–561,
  `doi:10.1016/j.jmaa.2005.07.032`.
* Tapas Chatterjee, Karishan Kumar, *On characterization of Monogenic number fields associated
  with certain quadrinomials and its applications*, arXiv:2408.14117 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped ContDiff
open Polynomial

namespace PaperLib.ODE

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_cexp_const_mul_ofReal (r : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) (r * Complex.exp (r * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * (t : ℂ)) r x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma contDiff_cexp_const_mul_ofReal (r : ℂ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) :=
  ((Complex.ofRealCLM.contDiff (n := n)).const_smul r).cexp

private lemma hasDerivAt_rexp_const_mul (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (r * Real.exp (r * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * t) r x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul r
  simpa only [mul_comm (Real.exp _)] using hlin.exp

private lemma iteratedDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (k : ℕ) {y : ℝ → E}, ContDiff ℝ k y → ∀ x : ℝ,
      iteratedDeriv k (fun t ↦ L (y t)) x = L (iteratedDeriv k y x)
  | 0, _, _, _ => by simp
  | k + 1, y, hy, x => by
    have hy' : Differentiable ℝ y ∧ ContDiff ℝ k (deriv y) := by
      have h := contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((k : ℕ∞ω) + 1) y from hy)
      exact ⟨h.1, h.2.2⟩
    have hderiv : deriv (fun t ↦ L (y t)) = fun t ↦ L (deriv y t) := by
      ext t; exact (L.hasFDerivAt.comp_hasDerivAt t (hy'.1 t).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_comp_clm L k hy'.2 x, iteratedDeriv_succ']

private lemma ofReal_im_eq_cexp_sub (w : ℂ) :
    (w.im : ℂ) = (-Complex.I / 2) * w + (Complex.I / 2) * starRingEnd ℂ w := by
  refine Complex.ext ?_ ?_
  · simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.neg_re, Complex.I_re, neg_zero, zero_div, zero_mul, Complex.div_ofNat_im,
      Complex.neg_im, Complex.I_im, zero_sub, Complex.conj_re, one_div, Complex.conj_im, mul_neg,
      sub_neg_eq_add, zero_add]
    ring
  · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_re,
      Complex.neg_re, Complex.I_re, neg_zero, zero_div, zero_mul, Complex.div_ofNat_im,
      Complex.neg_im, Complex.I_im, zero_add, Complex.conj_im, mul_neg, one_div, Complex.conj_re]
    ring

/-! ### 1. Polynomial Constant-Coefficient Differential Operators -/

/-- Complex constant-coefficient polynomial differential operator
$P(\mathrm{D})y(x) = \sum_{k=0}^{\deg_{\mathbb{N}}(P)} p_k y^{(k)}(x)$ acting on functions
$y : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def polyDiffOp (P : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y x

/-- Function-level defining formula for `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_def (P : ℂ[X]) (y : ℝ → ℂ) :
    polyDiffOp P y =
      fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y x := by rfl

@[simp, grind =] theorem polyDiffOp_apply (P : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp P y x =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y x := by rfl

/-- Real constant-coefficient polynomial differential operator
$P(\mathrm{D})y(x) = \sum_{k=0}^{\deg_{\mathbb{N}}(P)} p_k y^{(k)}(x)$ acting on functions
$y : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def realPolyDiffOp (P : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y x

/-- Function-level defining formula for `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_def (P : ℝ[X]) (y : ℝ → ℝ) :
    realPolyDiffOp P y =
      fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y x := by rfl

@[simp, grind =] theorem realPolyDiffOp_apply (P : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp P y x =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y x := by rfl

/-- Extending the defining sum of `PaperLib.ODE.polyDiffOp` to any upper bound
$m \ge \deg_{\mathbb{N}}(P)$ leaves its value unchanged because higher coefficients of $P$
vanish. -/
theorem polyDiffOp_eq_sum_range {P : ℂ[X]} {m : ℕ} (hm : P.natDegree ≤ m) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp P y x = ∑ k ∈ Finset.range (m + 1), P.coeff k * iteratedDeriv k y x := by
  rw [polyDiffOp_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]

/-- Extending the defining sum of `PaperLib.ODE.realPolyDiffOp` to any upper bound
$m \ge \deg_{\mathbb{N}}(P)$ leaves its value unchanged because higher coefficients of $P$
vanish. -/
theorem realPolyDiffOp_eq_sum_range {P : ℝ[X]} {m : ℕ} (hm : P.natDegree ≤ m) (y : ℝ → ℝ)
    (x : ℝ) :
    realPolyDiffOp P y x = ∑ k ∈ Finset.range (m + 1), P.coeff k * iteratedDeriv k y x := by
  rw [realPolyDiffOp_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]

/-- The zero complex polynomial induces the zero differential operator. -/
@[simp high] theorem polyDiffOp_zero (y : ℝ → ℂ) (x : ℝ) : polyDiffOp 0 y x = 0 := by
  simp [polyDiffOp_apply]

/-- A constant complex polynomial $C(a)$ acts by pointwise multiplication by $a$. -/
@[simp high] theorem polyDiffOp_C (a : ℂ) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (C a) y x = a * y x := by
  rw [polyDiffOp_eq_sum_range (m := 0) (natDegree_C a).le]; simp

/-- The unit polynomial $1 \in \mathbb{C}[X]$ induces the identity operator. -/
@[simp high] theorem polyDiffOp_one (y : ℝ → ℂ) (x : ℝ) : polyDiffOp 1 y x = y x := by
  have h := polyDiffOp_C 1 y x; rwa [map_one, one_mul] at h

/-- The indeterminate $X \in \mathbb{C}[X]$ induces first-order differentiation `deriv`. -/
@[simp high] theorem polyDiffOp_X (y : ℝ → ℂ) (x : ℝ) : polyDiffOp X y x = deriv y x := by
  rw [polyDiffOp_eq_sum_range (m := 1) natDegree_X_le, Finset.sum_range_succ,
    Finset.sum_range_one]; simp

/-- A monomial $X^k \in \mathbb{C}[X]$ induces the $k$-th iterated derivative `iteratedDeriv k`. -/
@[simp high] theorem polyDiffOp_X_pow (k : ℕ) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (X ^ k) y x = iteratedDeriv k y x := by
  rw [polyDiffOp_eq_sum_range (m := k) (natDegree_X_pow_le k)]; simp [coeff_X_pow]

/-- A monic linear factor $X - C(r) \in \mathbb{C}[X]$ acts as $y'(x) - r y(x)$. -/
theorem polyDiffOp_X_sub_C (r : ℂ) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (X - C r) y x = deriv y x - r * y x := by
  rw [polyDiffOp_eq_sum_range (m := 1) (natDegree_X_sub_C r).le, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, iteratedDeriv_zero, coeff_X_one,
    coeff_C_of_ne_zero one_ne_zero, sub_zero, one_mul, iteratedDeriv_one]
  ring

/-- The zero real polynomial induces the zero differential operator. -/
@[simp high] theorem realPolyDiffOp_zero (y : ℝ → ℝ) (x : ℝ) : realPolyDiffOp 0 y x = 0 := by
  simp [realPolyDiffOp_apply]

/-- A constant real polynomial $C(a)$ acts by pointwise multiplication by $a$. -/
@[simp high] theorem realPolyDiffOp_C (a : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (C a) y x = a * y x := by
  rw [realPolyDiffOp_eq_sum_range (m := 0) (natDegree_C a).le]; simp

/-- The unit polynomial $1 \in \mathbb{R}[X]$ induces the identity operator. -/
@[simp high] theorem realPolyDiffOp_one (y : ℝ → ℝ) (x : ℝ) : realPolyDiffOp 1 y x = y x := by
  have h := realPolyDiffOp_C 1 y x; rwa [map_one, one_mul] at h

/-- The indeterminate $X \in \mathbb{R}[X]$ induces first-order differentiation `deriv`. -/
@[simp high] theorem realPolyDiffOp_X (y : ℝ → ℝ) (x : ℝ) : realPolyDiffOp X y x = deriv y x := by
  rw [realPolyDiffOp_eq_sum_range (m := 1) natDegree_X_le, Finset.sum_range_succ,
    Finset.sum_range_one]; simp

/-- A monomial $X^k \in \mathbb{R}[X]$ induces the $k$-th iterated derivative `iteratedDeriv k`. -/
@[simp high] theorem realPolyDiffOp_X_pow (k : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (X ^ k) y x = iteratedDeriv k y x := by
  rw [realPolyDiffOp_eq_sum_range (m := k) (natDegree_X_pow_le k)]; simp [coeff_X_pow]

/-- A monic linear factor $X - C(r) \in \mathbb{R}[X]$ acts as $y'(x) - r y(x)$. -/
theorem realPolyDiffOp_X_sub_C (r : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (X - C r) y x = deriv y x - r * y x := by
  rw [realPolyDiffOp_eq_sum_range (m := 1) (natDegree_X_sub_C r).le, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, iteratedDeriv_zero, coeff_X_one,
    coeff_C_of_ne_zero one_ne_zero, sub_zero, one_mul, iteratedDeriv_one]
  ring

/-! ### Polynomial and Functional Linearity and Complexification Bridge -/

/-- Additivity of `PaperLib.ODE.polyDiffOp` in the polynomial symbol $P + Q$, requiring no
regularity on $y$. -/
theorem polyDiffOp_add_left (P Q : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (P + Q) y x = polyDiffOp P y x + polyDiffOp Q y x := by
  rw [polyDiffOp_eq_sum_range (m := max P.natDegree Q.natDegree) (natDegree_add_le P Q),
    polyDiffOp_eq_sum_range (m := max P.natDegree Q.natDegree) (le_max_left _ _),
    polyDiffOp_eq_sum_range (m := max P.natDegree Q.natDegree) (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_add, add_mul]

/-- Left scalar-polynomial homogeneity $(C(a) P)(\mathrm{D})y(x) = a\, P(\mathrm{D})y(x)$ for
`PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_C_mul (a : ℂ) (P : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (C a * P) y x = a * polyDiffOp P y x := by
  rw [polyDiffOp_eq_sum_range (m := P.natDegree) (natDegree_C_mul_le a P), polyDiffOp_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, mul_assoc]

/-- Negation in the polynomial symbol for `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_neg_left (P : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (-P) y x = -polyDiffOp P y x := by
  simpa only [map_neg, map_one, neg_one_mul] using polyDiffOp_C_mul (-1) P y x

/-- Subtractitivity in the polynomial symbol $P - Q$ for `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_sub_left (P Q : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (P - Q) y x = polyDiffOp P y x - polyDiffOp Q y x := by
  rw [sub_eq_add_neg, polyDiffOp_add_left, polyDiffOp_neg_left, sub_eq_add_neg]

/-- Additivity of `PaperLib.ODE.realPolyDiffOp` in the polynomial symbol $P + Q$, requiring no
regularity on $y$. -/
theorem realPolyDiffOp_add_left (P Q : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (P + Q) y x = realPolyDiffOp P y x + realPolyDiffOp Q y x := by
  rw [realPolyDiffOp_eq_sum_range (m := max P.natDegree Q.natDegree) (natDegree_add_le P Q),
    realPolyDiffOp_eq_sum_range (m := max P.natDegree Q.natDegree) (le_max_left _ _),
    realPolyDiffOp_eq_sum_range (m := max P.natDegree Q.natDegree) (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_add, add_mul]

/-- Left scalar-polynomial homogeneity $(C(a) P)(\mathrm{D})y(x) = a\, P(\mathrm{D})y(x)$ for
`PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_C_mul (a : ℝ) (P : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (C a * P) y x = a * realPolyDiffOp P y x := by
  rw [realPolyDiffOp_eq_sum_range (m := P.natDegree) (natDegree_C_mul_le a P), realPolyDiffOp_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, mul_assoc]

/-- Negation in the polynomial symbol for `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_neg_left (P : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (-P) y x = -realPolyDiffOp P y x := by
  simpa only [map_neg, map_one, neg_one_mul] using realPolyDiffOp_C_mul (-1) P y x

/-- Subtractitivity in the polynomial symbol $P - Q$ for `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_sub_left (P Q : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (P - Q) y x = realPolyDiffOp P y x - realPolyDiffOp Q y x := by
  rw [sub_eq_add_neg, realPolyDiffOp_add_left, realPolyDiffOp_neg_left, sub_eq_add_neg]

/-- `PaperLib.ODE.polyDiffOp` maps the zero function to $0$. -/
@[simp high] theorem polyDiffOp_zero_fun (P : ℂ[X]) (x : ℝ) : polyDiffOp P 0 x = 0 := by
  simp [polyDiffOp_apply]

/-- Unconditional complex-scalar homogeneity of `PaperLib.ODE.polyDiffOp` in the function
argument. -/
theorem polyDiffOp_const_mul (P : ℂ[X]) (c : ℂ) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp P (fun t ↦ c * y t) x = c * polyDiffOp P y x := by
  simp only [polyDiffOp_apply, iteratedDeriv_const_mul_field, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise scalar-multiplication homogeneity of `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_smul (P : ℂ[X]) (c : ℂ) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp P (c • y) x = c * polyDiffOp P y x := polyDiffOp_const_mul P c y x

/-- Function negation commutes with `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_neg (P : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp P (-y) x = -polyDiffOp P y x := by
  simpa only [neg_one_smul, neg_one_mul] using polyDiffOp_smul P (-1) y x

/-- Pointwise additivity of `PaperLib.ODE.polyDiffOp` for functions that are
$C^{\deg_{\mathbb{N}}(P)}$ at $x$. -/
theorem polyDiffOp_add (P : ℂ[X]) {y₁ y₂ : ℝ → ℂ} {x : ℝ}
    (hy₁ : ContDiffAt ℝ P.natDegree y₁ x) (hy₂ : ContDiffAt ℝ P.natDegree y₂ x) :
    polyDiffOp P (y₁ + y₂) x = polyDiffOp P y₁ x + polyDiffOp P y₂ x := by
  simp only [polyDiffOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : (k : ℕ∞ω) ≤ (P.natDegree : ℕ∞ω) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedDeriv_add (hy₁.of_le hle) (hy₂.of_le hle), mul_add]

/-- Pointwise subtractitivity of `PaperLib.ODE.polyDiffOp` for functions that are
$C^{\deg_{\mathbb{N}}(P)}$ at $x$. -/
theorem polyDiffOp_sub (P : ℂ[X]) {y₁ y₂ : ℝ → ℂ} {x : ℝ}
    (hy₁ : ContDiffAt ℝ P.natDegree y₁ x) (hy₂ : ContDiffAt ℝ P.natDegree y₂ x) :
    polyDiffOp P (y₁ - y₂) x = polyDiffOp P y₁ x - polyDiffOp P y₂ x := by
  have hy₂_neg : ContDiffAt ℝ P.natDegree (-y₂) x := hy₂.neg
  rw [sub_eq_add_neg, polyDiffOp_add P hy₁ hy₂_neg, polyDiffOp_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `PaperLib.ODE.polyDiffOp` for families of functions that are
$C^{\deg_{\mathbb{N}}(P)}$ at $x$. -/
theorem polyDiffOp_sum {ι : Type*} (P : ℂ[X]) (I : Finset ι) {y : ι → ℝ → ℂ} {x : ℝ}
    (hy : ∀ i ∈ I, ContDiffAt ℝ P.natDegree (y i) x) :
    polyDiffOp P (fun t ↦ ∑ i ∈ I, y i t) x = ∑ i ∈ I, polyDiffOp P (y i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, y i t) = y a + fun t ↦ ∑ i ∈ s, y i t := by
      ext t; exact Finset.sum_insert ha
    have hcd_s : ContDiffAt ℝ P.natDegree (fun t ↦ ∑ i ∈ s, y i t) x :=
      ContDiffAt.sum fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    rw [hsum, Finset.sum_insert ha,
      polyDiffOp_add P (hy a (Finset.mem_insert_self a s)) hcd_s,
      ih fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)]

/-- `PaperLib.ODE.realPolyDiffOp` maps the zero function to $0$. -/
@[simp high] theorem realPolyDiffOp_zero_fun (P : ℝ[X]) (x : ℝ) : realPolyDiffOp P 0 x = 0 := by
  simp [realPolyDiffOp_apply]

/-- Unconditional real-scalar homogeneity of `PaperLib.ODE.realPolyDiffOp` in the function
argument. -/
theorem realPolyDiffOp_const_mul (P : ℝ[X]) (c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp P (fun t ↦ c * y t) x = c * realPolyDiffOp P y x := by
  simp only [realPolyDiffOp_apply, iteratedDeriv_const_mul_field, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise scalar-multiplication homogeneity of `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_smul (P : ℝ[X]) (c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp P (c • y) x = c * realPolyDiffOp P y x := realPolyDiffOp_const_mul P c y x

/-- Function negation commutes with `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_neg (P : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp P (-y) x = -realPolyDiffOp P y x := by
  simpa only [neg_one_smul, neg_one_mul] using realPolyDiffOp_smul P (-1) y x

/-- Pointwise additivity of `PaperLib.ODE.realPolyDiffOp` for functions that are
$C^{\deg_{\mathbb{N}}(P)}$ at $x$. -/
theorem realPolyDiffOp_add (P : ℝ[X]) {y₁ y₂ : ℝ → ℝ} {x : ℝ}
    (hy₁ : ContDiffAt ℝ P.natDegree y₁ x) (hy₂ : ContDiffAt ℝ P.natDegree y₂ x) :
    realPolyDiffOp P (y₁ + y₂) x = realPolyDiffOp P y₁ x + realPolyDiffOp P y₂ x := by
  simp only [realPolyDiffOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : (k : ℕ∞ω) ≤ (P.natDegree : ℕ∞ω) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedDeriv_add (hy₁.of_le hle) (hy₂.of_le hle), mul_add]

/-- Pointwise subtractitivity of `PaperLib.ODE.realPolyDiffOp` for functions that are
$C^{\deg_{\mathbb{N}}(P)}$ at $x$. -/
theorem realPolyDiffOp_sub (P : ℝ[X]) {y₁ y₂ : ℝ → ℝ} {x : ℝ}
    (hy₁ : ContDiffAt ℝ P.natDegree y₁ x) (hy₂ : ContDiffAt ℝ P.natDegree y₂ x) :
    realPolyDiffOp P (y₁ - y₂) x = realPolyDiffOp P y₁ x - realPolyDiffOp P y₂ x := by
  have hy₂_neg : ContDiffAt ℝ P.natDegree (-y₂) x := hy₂.neg
  rw [sub_eq_add_neg, realPolyDiffOp_add P hy₁ hy₂_neg, realPolyDiffOp_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `PaperLib.ODE.realPolyDiffOp` for families of functions that are
$C^{\deg_{\mathbb{N}}(P)}$ at $x$. -/
theorem realPolyDiffOp_sum {ι : Type*} (P : ℝ[X]) (I : Finset ι) {y : ι → ℝ → ℝ} {x : ℝ}
    (hy : ∀ i ∈ I, ContDiffAt ℝ P.natDegree (y i) x) :
    realPolyDiffOp P (fun t ↦ ∑ i ∈ I, y i t) x = ∑ i ∈ I, realPolyDiffOp P (y i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, y i t) = y a + fun t ↦ ∑ i ∈ s, y i t := by
      ext t; exact Finset.sum_insert ha
    have hcd_s : ContDiffAt ℝ P.natDegree (fun t ↦ ∑ i ∈ s, y i t) x :=
      ContDiffAt.sum fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    rw [hsum, Finset.sum_insert ha,
      realPolyDiffOp_add P (hy a (Finset.mem_insert_self a s)) hcd_s,
      ih fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)]

/-- Complexification compatibility: for $P \in \mathbb{R}[X]$ and $y : \mathbb{R} \to \mathbb{R}$
of class $C^{\deg_{\mathbb{N}}(P)}$ on $\mathbb{R}$, applying the complexified operator
$(P.\mathrm{map}(\mathbb{R} \to \mathbb{C}))(\mathrm{D})$ to $t \mapsto (y(t) : \mathbb{C})$ agrees
with the complex cast of `PaperLib.ODE.realPolyDiffOp P y`. -/
theorem polyDiffOp_map_ofReal (P : ℝ[X]) {y : ℝ → ℝ} (hy : ContDiff ℝ P.natDegree y) (x : ℝ) :
    polyDiffOp (P.map (algebraMap ℝ ℂ)) (fun t ↦ (y t : ℂ)) x = (realPolyDiffOp P y x : ℂ) := by
  rw [polyDiffOp_apply, realPolyDiffOp_apply,
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : (k : ℕ∞ω) ≤ (P.natDegree : ℕ∞ω) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hiter := iteratedDeriv_comp_clm Complex.ofRealCLM k (hy.of_le hle) x
  simp only [Complex.ofRealCLM_apply] at hiter
  rw [coeff_map, Complex.coe_algebraMap, hiter, Complex.ofReal_mul]

/-! ### Exponential Eigenfunction Laws -/

/-- The $k$-th iterated real derivative of $t \mapsto \exp(r t)$ ($r \in \mathbb{C}$,
$t \in \mathbb{R}$) is $r^k \exp(r x)$. -/
theorem iteratedDeriv_cexp_const_mul (k : ℕ) (r : ℂ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) x =
      r ^ k * Complex.exp (r * (x : ℂ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) =
        fun t : ℝ ↦ r * Complex.exp (r * (t : ℂ)) := by
      ext t; exact (hasDerivAt_cexp_const_mul_ofReal r t).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih x, pow_succ', mul_assoc]

/-- Exponential eigenfunction law for complex constant-coefficient differential operators:
$P(\mathrm{D})(t \mapsto \exp(r t))(x) = P(r)\exp(r x)$. -/
@[simp high] theorem polyDiffOp_cexp (P : ℂ[X]) (r : ℂ) (x : ℝ) :
    polyDiffOp P (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) x =
      P.eval r * Complex.exp (r * (x : ℂ)) := by
  rw [polyDiffOp_apply, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_cexp_const_mul, mul_assoc]

/-- The $k$-th iterated derivative of $t \mapsto \exp(r t)$ ($r, t \in \mathbb{R}$) is
$r^k \exp(r x)$. -/
theorem iteratedDeriv_rexp_const_mul (k : ℕ) (r x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (r * t)) x = r ^ k * Real.exp (r * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun t : ℝ ↦ Real.exp (r * t)) = fun t : ℝ ↦ r * Real.exp (r * t) := by
      ext t; exact (hasDerivAt_rexp_const_mul r t).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih x, pow_succ', mul_assoc]

/-- Exponential eigenfunction law for real constant-coefficient differential operators:
$P(\mathrm{D})(t \mapsto \exp(r t))(x) = P(r)\exp(r x)$. -/
@[simp high] theorem realPolyDiffOp_rexp (P : ℝ[X]) (r x : ℝ) :
    realPolyDiffOp P (fun t : ℝ ↦ Real.exp (r * t)) x = P.eval r * Real.exp (r * x) := by
  rw [realPolyDiffOp_apply, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_rexp_const_mul, mul_assoc]

/-! ### 2. Operator Factorization and Integrating-Factor Reduction -/

/-- Right multiplication of $Q \in \mathbb{C}[X]$ by $X$ precomposes `PaperLib.ODE.polyDiffOp Q`
with `deriv`, requiring no regularity assumptions on $y$. -/
theorem polyDiffOp_mul_X (Q : ℂ[X]) (y : ℝ → ℂ) (x : ℝ) :
    polyDiffOp (Q * X) y x = polyDiffOp Q (deriv y) x := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  · rw [polyDiffOp_apply, natDegree_mul_X hQ, Finset.sum_range_succ', coeff_mul_X_zero, zero_mul,
      add_zero, polyDiffOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mul_X, iteratedDeriv_succ']

/-- Right linear-factor operator factorization over $\mathbb{C}$: for $y$ of class
$C^{\deg_{\mathbb{N}}(Q)+1}$ on $\mathbb{R}$,
$(Q(X)(X - C(r)))(\mathrm{D})y(x) = Q(\mathrm{D})(t \mapsto y'(t) - r y(t))(x)$. -/
theorem polyDiffOp_mul_X_sub_C (Q : ℂ[X]) (r : ℂ) {y : ℝ → ℂ}
    (hy : ContDiff ℝ (Q.natDegree + 1 : ℕ) y) (x : ℝ) :
    polyDiffOp (Q * (X - C r)) y x = polyDiffOp Q (fun t ↦ deriv y t - r * y t) x := by
  have hhy : ContDiff ℝ ((Q.natDegree : ℕ∞ω) + 1) y := by exact_mod_cast hy
  have hdy : ContDiffAt ℝ Q.natDegree (deriv y) x := hhy.deriv'.contDiffAt
  have hry : ContDiffAt ℝ Q.natDegree (fun t ↦ r * y t) x :=
    ((hhy.of_le (by simp)).const_smul r).contDiffAt
  have hmul : Q * (X - C r) = Q * X - C r * Q := by ring
  rw [hmul, polyDiffOp_sub_left, polyDiffOp_mul_X, polyDiffOp_C_mul, ← polyDiffOp_const_mul]
  exact (polyDiffOp_sub Q hdy hry).symm

/-- Right multiplication of $Q \in \mathbb{R}[X]$ by $X$ precomposes
`PaperLib.ODE.realPolyDiffOp Q` with `deriv`, requiring no regularity assumptions on $y$. -/
theorem realPolyDiffOp_mul_X (Q : ℝ[X]) (y : ℝ → ℝ) (x : ℝ) :
    realPolyDiffOp (Q * X) y x = realPolyDiffOp Q (deriv y) x := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  · rw [realPolyDiffOp_apply, natDegree_mul_X hQ, Finset.sum_range_succ', coeff_mul_X_zero,
      zero_mul, add_zero, realPolyDiffOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mul_X, iteratedDeriv_succ']

/-- Right linear-factor operator factorization over $\mathbb{R}$: for $y$ of class
$C^{\deg_{\mathbb{N}}(Q)+1}$ on $\mathbb{R}$,
$(Q(X)(X - C(r)))(\mathrm{D})y(x) = Q(\mathrm{D})(t \mapsto y'(t) - r y(t))(x)$. -/
theorem realPolyDiffOp_mul_X_sub_C (Q : ℝ[X]) (r : ℝ) {y : ℝ → ℝ}
    (hy : ContDiff ℝ (Q.natDegree + 1 : ℕ) y) (x : ℝ) :
    realPolyDiffOp (Q * (X - C r)) y x = realPolyDiffOp Q (fun t ↦ deriv y t - r * y t) x := by
  have hhy : ContDiff ℝ ((Q.natDegree : ℕ∞ω) + 1) y := by exact_mod_cast hy
  have hdy : ContDiffAt ℝ Q.natDegree (deriv y) x := hhy.deriv'.contDiffAt
  have hry : ContDiffAt ℝ Q.natDegree (fun t ↦ r * y t) x :=
    ((hhy.of_le (by simp)).const_smul r).contDiffAt
  have hmul : Q * (X - C r) = Q * X - C r * Q := by ring
  rw [hmul, realPolyDiffOp_sub_left, realPolyDiffOp_mul_X, realPolyDiffOp_C_mul,
    ← realPolyDiffOp_const_mul]
  exact (realPolyDiffOp_sub Q hdy hry).symm

/-- First-order homogeneous constant-coefficient classification via the integrating factor
$\exp(-r x)$: a differentiable map $y : \mathbb{R} \to \mathbb{C}$ satisfies
$y'(x) - r y(x) = 0$ everywhere on $\mathbb{R}$ if and only if $y(x) = c \exp(r x)$ for some
$c \in \mathbb{C}$. -/
theorem deriv_sub_mul_eq_zero_iff (r : ℂ) (y : ℝ → ℂ) :
    (Differentiable ℝ y ∧ ∀ x : ℝ, deriv y x - r * y x = 0) ↔
      ∃ c : ℂ, ∀ x : ℝ, y x = c * Complex.exp (r * (x : ℂ)) := by
  constructor
  · rintro ⟨hy, hode⟩
    let g : ℝ → ℂ := fun x ↦ y x * Complex.exp (-r * (x : ℂ))
    have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g 0 x := fun x ↦ by
      have hprod := (hy x).hasDerivAt.mul (hasDerivAt_cexp_const_mul_ofReal (-r) x)
      convert hprod using 1
      linear_combination Complex.exp (-r * (x : ℂ)) * (hode x).symm
    have hg_diff : Differentiable ℝ g := fun x ↦ (hg_hasDeriv x).differentiableAt
    have hg_deriv : ∀ x : ℝ, deriv g x = 0 := fun x ↦ (hg_hasDeriv x).deriv
    refine ⟨y 0, fun x ↦ ?_⟩
    have hconst : g x = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv x 0
    have hexp0 : g 0 = y 0 := by simp [g]
    calc
      y x = g x * Complex.exp (r * (x : ℂ)) := by
        simp only [g, mul_assoc, ← Complex.exp_add]
        have hsum : -r * (x : ℂ) + r * (x : ℂ) = 0 := by ring
        rw [hsum, Complex.exp_zero, mul_one]
      _ = y 0 * Complex.exp (r * (x : ℂ)) := by rw [hconst, hexp0]
  · rintro ⟨c, hc⟩
    have hy_eq : y = fun x : ℝ ↦ c * Complex.exp (r * (x : ℂ)) := funext hc
    rw [hy_eq]
    refine ⟨fun x ↦ ((hasDerivAt_cexp_const_mul_ofReal r x).const_mul c).differentiableAt,
      fun x ↦ ?_⟩
    rw [((hasDerivAt_cexp_const_mul_ofReal r x).const_mul c).deriv]
    ring

/-- $C^1$ variant of `PaperLib.ODE.deriv_sub_mul_eq_zero_iff`: a function
$y : \mathbb{R} \to \mathbb{C}$ is of class $C^1$ and satisfies $y'(x) - r y(x) = 0$ everywhere
if and only if $y(x) = c \exp(r x)$ for some $c \in \mathbb{C}$. -/
theorem contDiff_one_and_deriv_sub_mul_eq_zero_iff (r : ℂ) (y : ℝ → ℂ) :
    (ContDiff ℝ 1 y ∧ ∀ x : ℝ, deriv y x - r * y x = 0) ↔
      ∃ c : ℂ, ∀ x : ℝ, y x = c * Complex.exp (r * (x : ℂ)) := by
  constructor
  · rintro ⟨hy, hode⟩
    exact (deriv_sub_mul_eq_zero_iff r y).mp ⟨hy.differentiable one_ne_zero, hode⟩
  · rintro ⟨c, hc⟩
    have hy_eq : y = fun x : ℝ ↦ c * Complex.exp (r * (x : ℂ)) := funext hc
    refine ⟨?_, ((deriv_sub_mul_eq_zero_iff r y).mpr ⟨c, hc⟩).2⟩
    rw [hy_eq]; exact (contDiff_cexp_const_mul_ofReal r).const_smul c

/-- Non-resonant first-order exponential forcing: for $s \ne r$ in $\mathbb{C}$ and any
$d \in \mathbb{C}$, the explicit function $y_p(x) = \frac{d}{s - r}\exp(s x)$ is $C^\infty$ on
$\mathbb{R}$ and solves $y_p'(x) - r y_p(x) = d \exp(s x)$. -/
theorem exists_particular_deriv_sub_mul_cexp (r : ℂ) {s : ℂ} (hsr : s ≠ r) (d : ℂ) :
    let y_p : ℝ → ℂ := fun x ↦ (d / (s - r)) * Complex.exp (s * (x : ℂ))
    ContDiff ℝ ∞ y_p ∧ ∀ x : ℝ, deriv y_p x - r * y_p x = d * Complex.exp (s * (x : ℂ)) := by
  dsimp only
  refine ⟨(contDiff_cexp_const_mul_ofReal s).const_smul (d / (s - r)), fun x ↦ ?_⟩
  rw [((hasDerivAt_cexp_const_mul_ofReal s x).const_mul (d / (s - r))).deriv]
  have hsub : s - r ≠ 0 := sub_ne_zero.mpr hsr
  calc
    d / (s - r) * (s * Complex.exp (s * (x : ℂ))) -
        r * (d / (s - r) * Complex.exp (s * (x : ℂ)))
      = (d / (s - r) * (s - r)) * Complex.exp (s * (x : ℂ)) := by ring
    _ = d * Complex.exp (s * (x : ℂ)) := by rw [div_mul_cancel₀ d hsub]

/-! ### 3. General Solution Classification for Separable Higher-Order ODEs -/

/-- Monic separable $n$-th order constant-coefficient general solution classification over
$\mathbb{C}$: when $s : \mathrm{Fin}\, n \to \mathbb{C}$ is injective and
$P(X) = \prod_{i} (X - C(s_i))$, the $C^n$ solutions of $P(\mathrm{D})y = 0$ on $\mathbb{R}$ are
precisely the linear combinations $\sum_i c_i \exp(s_i x)$. -/
theorem contDiff_and_polyDiffOp_prod_X_sub_C_eq_zero_iff {n : ℕ} {s : Fin n → ℂ}
    (hs : Function.Injective s) (y : ℝ → ℂ) :
    (ContDiff ℝ n y ∧ ∀ x : ℝ, polyDiffOp (∏ i : Fin n, (X - C (s i))) y x = 0) ↔
      ∃ c : Fin n → ℂ, ∀ x : ℝ, y x = ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ)) := by
  constructor
  · revert y
    induction n with
    | zero =>
      intro y ⟨_, hsol⟩
      exact ⟨Fin.elim0, fun x ↦ by simpa using hsol x⟩
    | succ n ih =>
      intro y ⟨hy, hsol⟩
      let s' : Fin n → ℂ := s ∘ Fin.castSucc
      let r : ℂ := s (Fin.last n)
      let Q : ℂ[X] := ∏ i : Fin n, (X - C (s' i))
      have hs' : Function.Injective s' := hs.comp (Fin.castSucc_injective n)
      have hQ_deg : Q.natDegree = n := by
        rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (s' i)]; simp
      have hprod : (∏ i : Fin (n + 1), (X - C (s i))) = Q * (X - C r) :=
        Fin.prod_univ_castSucc fun i ↦ X - C (s i)
      have hy_succ : ContDiff ℝ ((n : ℕ∞ω) + 1) y := by exact_mod_cast hy
      have hy_diff : Differentiable ℝ y := (contDiff_succ_iff_deriv.mp hy_succ).1
      have hy_deriv_cd : ContDiff ℝ n (deriv y) := (contDiff_succ_iff_deriv.mp hy_succ).2.2
      have hy_cd_n : ContDiff ℝ n y := hy_succ.of_le (by simp)
      let z : ℝ → ℂ := fun t ↦ deriv y t - r * y t
      have hz_cd : ContDiff ℝ n z := hy_deriv_cd.sub (hy_cd_n.const_smul r)
      have hy_Q : ContDiff ℝ (Q.natDegree + 1 : ℕ) y := by rwa [hQ_deg]
      have hz_sol : ∀ x : ℝ, polyDiffOp Q z x = 0 := fun x ↦ by
        rw [← polyDiffOp_mul_X_sub_C Q r hy_Q x, ← hprod]; exact hsol x
      obtain ⟨d, hd⟩ := ih hs' z ⟨hz_cd, hz_sol⟩
      have hsr : ∀ i : Fin n, s' i ≠ r := fun i h ↦ (Fin.castSucc_ne_last i) (hs h)
      let c' : Fin n → ℂ := fun i ↦ d i / (s' i - r)
      let y_p : ℝ → ℂ := fun t ↦ ∑ i : Fin n, c' i * Complex.exp (s' i * (t : ℂ))
      have hyp_diff : Differentiable ℝ y_p := fun t ↦
        DifferentiableAt.fun_sum fun i _ ↦
          ((hasDerivAt_cexp_const_mul_ofReal (s' i) t).const_mul (c' i)).differentiableAt
      have hyp_ode : ∀ t : ℝ, deriv y_p t - r * y_p t = z t := fun t ↦ by
        have hderiv_sum : deriv y_p t =
            ∑ i : Fin n, deriv (fun u : ℝ ↦ c' i * Complex.exp (s' i * (u : ℂ))) t := by
          refine (HasDerivAt.fun_sum fun i _ ↦ ?_).deriv
          exact ((hasDerivAt_cexp_const_mul_ofReal (s' i) t).const_mul (c' i)).congr_deriv
            ((hasDerivAt_cexp_const_mul_ofReal (s' i) t).const_mul (c' i)).deriv.symm
        rw [hd t, hderiv_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦
          (exists_particular_deriv_sub_mul_cexp r (hsr i) (d i)).2 t
      have hw : Differentiable ℝ (y - y_p) ∧ ∀ t : ℝ, deriv (y - y_p) t - r * (y - y_p) t = 0 := by
        refine ⟨hy_diff.sub hyp_diff, fun t ↦ ?_⟩
        rw [deriv_sub (hy_diff t) (hyp_diff t), Pi.sub_apply]
        have hsub : deriv y_p t - r * y_p t = deriv y t - r * y t := hyp_ode t
        linear_combination -hsub
      obtain ⟨c_last, hcl⟩ := (deriv_sub_mul_eq_zero_iff r (y - y_p)).mp hw
      refine ⟨Fin.snoc c' c_last, fun x ↦ ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hx := hcl x; simp only [Pi.sub_apply] at hx
      change y x = y_p x + c_last * Complex.exp (r * (x : ℂ))
      linear_combination hx
  · rintro ⟨c, hc⟩
    let P : ℂ[X] := ∏ i : Fin n, (X - C (s i))
    have hy_eq : y = fun x : ℝ ↦ ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ)) := funext hc
    rw [hy_eq]
    have hterm_cd : ∀ i : Fin n,
        ContDiff ℝ ∞ (fun x : ℝ ↦ c i * Complex.exp (s i * (x : ℂ))) :=
      fun i ↦ (contDiff_cexp_const_mul_ofReal (s i)).const_smul (c i)
    have hcd_inf : ContDiff ℝ ∞ (fun x : ℝ ↦ ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ))) :=
      ContDiff.sum fun i _ ↦ hterm_cd i
    refine ⟨hcd_inf.of_le (by simp), fun x ↦ ?_⟩
    rw [polyDiffOp_sum P Finset.univ fun i _ ↦ ((hterm_cd i).of_le (by simp)).contDiffAt]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [polyDiffOp_const_mul, polyDiffOp_cexp]
    have hroot : P.eval (s i) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hroot, zero_mul, mul_zero]

/-- General solution classification for separable $n$-th order constant-coefficient homogeneous
ODEs over $\mathbb{C}$: if $P \in \mathbb{C}[X]$ has nonzero leading coefficient and factors into
pairwise distinct linear factors $C(\mathrm{leadingCoeff}(P)) \prod_i (X - C(s_i))$, then $y$ is
$C^n$ and satisfies $P(\mathrm{D})y = 0$ on $\mathbb{R}$ if and only if
$y(x) = \sum_i c_i \exp(s_i x)$ for some $c : \mathrm{Fin}\, n \to \mathbb{C}$. -/
theorem contDiff_and_polyDiffOp_eq_zero_iff {n : ℕ} {P : ℂ[X]} {s : Fin n → ℂ}
    (hs : Function.Injective s) (hP₀ : P.leadingCoeff ≠ 0)
    (hP : P = C P.leadingCoeff * ∏ i : Fin n, (X - C (s i))) (y : ℝ → ℂ) :
    (ContDiff ℝ n y ∧ ∀ x : ℝ, polyDiffOp P y x = 0) ↔
      ∃ c : Fin n → ℂ, ∀ x : ℝ, y x = ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ)) := by
  have heq : (∀ x : ℝ, polyDiffOp P y x = 0) ↔
      ∀ x : ℝ, polyDiffOp (∏ i : Fin n, (X - C (s i))) y x = 0 := by
    refine forall_congr' fun x ↦ ?_
    rw [hP, polyDiffOp_C_mul, mul_eq_zero, or_iff_right hP₀]
  rw [heq]; exact contDiff_and_polyDiffOp_prod_X_sub_C_eq_zero_iff hs y

/-- Real-valued general solution classification via complexification: if $P \in \mathbb{R}[X]$ has
nonzero leading coefficient and its complexification splits into pairwise distinct linear factors
$C(\mathrm{leadingCoeff}(P)) \prod_i (X - C(s_i))$ over $\mathbb{C}$, then a real-valued function
$y : \mathbb{R} \to \mathbb{R}$ is $C^n$ and satisfies $P(\mathrm{D})y = 0$ on $\mathbb{R}$ if and
only if $(y(x) : \mathbb{C}) = \sum_i c_i \exp(s_i x)$ for some
$c : \mathrm{Fin}\, n \to \mathbb{C}$. -/
theorem contDiff_and_realPolyDiffOp_eq_zero_iff {n : ℕ} {P : ℝ[X]} {s : Fin n → ℂ}
    (hs : Function.Injective s) (hP₀ : P.leadingCoeff ≠ 0)
    (hP : P.map (algebraMap ℝ ℂ) = C (P.leadingCoeff : ℂ) * ∏ i : Fin n, (X - C (s i)))
    (y : ℝ → ℝ) :
    (ContDiff ℝ n y ∧ ∀ x : ℝ, realPolyDiffOp P y x = 0) ↔
      ∃ c : Fin n → ℂ, ∀ x : ℝ, (y x : ℂ) = ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ)) := by
  let Pℂ : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP₀
  have hmonic : (∏ i : Fin n, (X - C (s i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (s i)
  have hP_deg : P.natDegree = n := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, hP, natDegree_C_mul hlc_ne,
      natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (s i)]
    simp
  have hPℂ_lc : Pℂ.leadingCoeff = (P.leadingCoeff : ℂ) := by
    change (P.map (algebraMap ℝ ℂ)).leadingCoeff = _
    rw [hP, leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]
  have hPℂ_fac : Pℂ = C Pℂ.leadingCoeff * ∏ i : Fin n, (X - C (s i)) := hPℂ_lc ▸ hP
  have hPℂ₀ : Pℂ.leadingCoeff ≠ 0 := hPℂ_lc ▸ hlc_ne
  constructor
  · rintro ⟨hy, hsol⟩
    have hyℂ : ContDiff ℝ n (fun x : ℝ ↦ (y x : ℂ)) := Complex.ofRealCLM.contDiff.comp hy
    have hy_deg : ContDiff ℝ P.natDegree y := hP_deg ▸ hy
    have hsolℂ : ∀ x : ℝ, polyDiffOp Pℂ (fun t ↦ (y t : ℂ)) x = 0 := fun x ↦ by
      rw [polyDiffOp_map_ofReal P hy_deg x, hsol x, Complex.ofReal_zero]
    exact (contDiff_and_polyDiffOp_eq_zero_iff hs hPℂ₀ hPℂ_fac _).mp ⟨hyℂ, hsolℂ⟩
  · rintro ⟨c, hc⟩
    have hy_re : y = fun x : ℝ ↦
        Complex.reCLM (∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ))) := by
      ext x; simpa using congr_arg Complex.re (hc x)
    have hsum_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ))) :=
      ContDiff.sum fun i _ ↦ (contDiff_cexp_const_mul_ofReal (s i)).const_smul (c i)
    have hy_inf : ContDiff ℝ ∞ y := by rw [hy_re]; exact Complex.reCLM.contDiff.comp hsum_cd
    have hy_n : ContDiff ℝ n y := hy_inf.of_le (by simp)
    have hy_deg : ContDiff ℝ P.natDegree y := hP_deg ▸ hy_n
    obtain ⟨_, hsolℂ⟩ :=
      (contDiff_and_polyDiffOp_eq_zero_iff hs hPℂ₀ hPℂ_fac (fun x : ℝ ↦ (y x : ℂ))).mpr ⟨c, hc⟩
    refine ⟨hy_n, fun x ↦ ?_⟩
    have hx := hsolℂ x
    rwa [polyDiffOp_map_ofReal P hy_deg x, Complex.ofReal_eq_zero] at hx

/-! ### 4. Vandermonde Linear Independence and Non-Real Root Obstructions -/

/-- Zero-sum rigidity of distinct complex exponential modes on $\mathbb{R}$, proved by evaluating
the first $n$ iterated derivatives at $0$ and inverting the Vandermonde matrix. -/
theorem eq_zero_of_sum_mul_cexp_eq_zero {n : ℕ} {s : Fin n → ℂ} (hs : Function.Injective s)
    {c : Fin n → ℂ} (h : ∀ x : ℝ, ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ)) = 0) :
    c = 0 := by
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hs fun k ↦ ?_
  have hzero : iteratedDeriv (k : ℕ) (fun x : ℝ ↦ ∑ j : Fin n, c j * Complex.exp (s j * (x : ℂ))) 0
      = 0 := by rw [funext h]; exact iteratedDeriv_fun_const_zero
  have hcd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℝ (k : ℕ) (fun x : ℝ ↦ c j * Complex.exp (s j * (x : ℂ))) 0 :=
    fun j _ ↦ ((contDiff_cexp_const_mul_ofReal (s j)).const_smul (c j)).contDiffAt
  rw [iteratedDeriv_fun_sum hcd] at hzero
  simpa only [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one] using hzero

/-- Modal coefficient uniqueness: if $s : \mathrm{Fin}\, n \to \mathbb{C}$ is injective and two
exponential sums $\sum_i c_i \exp(s_i x)$ and $\sum_i d_i \exp(s_i x)$ agree everywhere on
$\mathbb{R}$, then $c = d$. -/
theorem eq_of_sum_mul_cexp_eq {n : ℕ} {s : Fin n → ℂ} (hs : Function.Injective s)
    {c d : Fin n → ℂ}
    (h : ∀ x : ℝ,
      ∑ i : Fin n, c i * Complex.exp (s i * (x : ℂ)) =
        ∑ i : Fin n, d i * Complex.exp (s i * (x : ℂ))) :
    c = d := by
  have hsub : c - d = 0 := eq_zero_of_sum_mul_cexp_eq_zero hs fun x ↦ by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h x, sub_self]
  exact sub_eq_zero.mp hsub

/-- Distinct complex rates $s : \mathrm{Fin}\, n \to \mathbb{C}$ generate $\mathbb{C}$-linearly
independent exponential functions $x \mapsto \exp(s_i x)$ in $\mathbb{R} \to \mathbb{C}$. -/
theorem linearIndependent_cexp {n : ℕ} {s : Fin n → ℂ} (hs : Function.Injective s) :
    LinearIndependent ℂ (fun i : Fin n ↦ fun x : ℝ ↦ Complex.exp (s i * (x : ℂ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hzero : g = 0 := eq_zero_of_sum_mul_cexp_eq_zero hs fun x ↦ by
    simpa [Finset.sum_apply] using congr_fun hg x
  simp [hzero]

/-- If $z \in \mathbb{C}$ is a root of $P \in \mathbb{R}[X]$ (`Polynomial.aeval z P = 0`), then
$x \mapsto \mathrm{Re}(\exp(z x))$ is $C^\infty$ on $\mathbb{R}$ and solves
`PaperLib.ODE.realPolyDiffOp P y x = 0` everywhere. -/
theorem real_re_cexp_sol_of_root (P : ℝ[X]) {z : ℂ} (hz : Polynomial.aeval z P = 0) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Complex.exp (z * (x : ℂ))).re) ∧
      ∀ x : ℝ, realPolyDiffOp P (fun t : ℝ ↦ (Complex.exp (z * (t : ℂ))).re) x = 0 := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (z * (t : ℂ))
  have hf_cd : ContDiff ℝ ∞ f := contDiff_cexp_const_mul_ofReal z
  refine ⟨Complex.reCLM.contDiff.comp hf_cd, fun x ↦ ?_⟩
  have hcexp : polyDiffOp (P.map (algebraMap ℝ ℂ)) f x = 0 := by
    rw [polyDiffOp_cexp, eval_map, ← aeval_def, hz, zero_mul]
  have hre_op : realPolyDiffOp P (fun t : ℝ ↦ (f t).re) x =
      (polyDiffOp (P.map (algebraMap ℝ ℂ)) f x).re := by
    rw [polyDiffOp_apply, realPolyDiffOp_apply,
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiter := iteratedDeriv_comp_clm Complex.reCLM k (hf_cd.of_le (by simp)) x
    simp only [Complex.reCLM_apply] at hiter
    rw [coeff_map, Complex.coe_algebraMap, Complex.re_ofReal_mul, hiter]
  rw [hre_op, hcexp, Complex.zero_re]

/-- If $z \in \mathbb{C}$ is a root of $P \in \mathbb{R}[X]$ (`Polynomial.aeval z P = 0`), then
$x \mapsto \mathrm{Im}(\exp(z x))$ is $C^\infty$ on $\mathbb{R}$ and solves
`PaperLib.ODE.realPolyDiffOp P y x = 0` everywhere. -/
theorem real_im_cexp_sol_of_root (P : ℝ[X]) {z : ℂ} (hz : Polynomial.aeval z P = 0) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Complex.exp (z * (x : ℂ))).im) ∧
      ∀ x : ℝ, realPolyDiffOp P (fun t : ℝ ↦ (Complex.exp (z * (t : ℂ))).im) x = 0 := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (z * (t : ℂ))
  have hf_cd : ContDiff ℝ ∞ f := contDiff_cexp_const_mul_ofReal z
  refine ⟨Complex.imCLM.contDiff.comp hf_cd, fun x ↦ ?_⟩
  have hcexp : polyDiffOp (P.map (algebraMap ℝ ℂ)) f x = 0 := by
    rw [polyDiffOp_cexp, eval_map, ← aeval_def, hz, zero_mul]
  have him_op : realPolyDiffOp P (fun t : ℝ ↦ (f t).im) x =
      (polyDiffOp (P.map (algebraMap ℝ ℂ)) f x).im := by
    rw [polyDiffOp_apply, realPolyDiffOp_apply,
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiter := iteratedDeriv_comp_clm Complex.imCLM k (hf_cd.of_le (by simp)) x
    simp only [Complex.imCLM_apply] at hiter
    rw [coeff_map, Complex.coe_algebraMap, Complex.im_ofReal_mul, hiter]
  rw [him_op, hcexp, Complex.zero_im]

/-- Obstruction to real modal coefficients at a non-real conjugate root pair: if
$s : \mathrm{Fin}\, n \to \mathbb{C}$ is injective, $\mathrm{Im}(s_{i_0}) \ne 0$, and
$s_{j_0} = \overline{s_{i_0}}$, then $y(x) = \mathrm{Im}(\exp(s_{i_0} x))$ cannot be written as
$\sum_i c_i \exp(s_i x)$ with real coefficients $c : \mathrm{Fin}\, n \to \mathbb{R}$. -/
theorem not_exists_real_coeff_cexp_of_im_ne_zero {n : ℕ} {s : Fin n → ℂ}
    (hs : Function.Injective s) {i₀ : Fin n} (him : (s i₀).im ≠ 0)
    (hconj : ∃ j₀ : Fin n, s j₀ = starRingEnd ℂ (s i₀)) :
    ¬ ∃ c : Fin n → ℝ, ∀ x : ℝ,
      ((Complex.exp (s i₀ * (x : ℂ))).im : ℂ) =
        ∑ i : Fin n, (c i : ℂ) * Complex.exp (s i * (x : ℂ)) := by
  classical
  rintro ⟨c, hc⟩
  obtain ⟨j₀, hj₀⟩ := hconj
  have hij : i₀ ≠ j₀ := by
    rintro rfl
    have h1 := congr_arg Complex.im hj₀
    simp only [Complex.conj_im] at h1
    exact him (by linarith)
  let d : Fin n → ℂ := fun i ↦
    (if i = i₀ then -Complex.I / 2 else 0) + (if i = j₀ then Complex.I / 2 else 0)
  have hd : ∀ x : ℝ,
      ∑ i : Fin n, (c i : ℂ) * Complex.exp (s i * (x : ℂ)) =
        ∑ i : Fin n, d i * Complex.exp (s i * (x : ℂ)) := fun x ↦ by
    rw [← hc x, ofReal_im_eq_cexp_sub, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← hj₀]
    simp only [d, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hcd := congr_fun (eq_of_sum_mul_cexp_eq hs hd) i₀
  simp only [d, ↓reduceIte, hij, add_zero] at hcd
  have him_eq := congr_arg Complex.im hcd
  norm_num [Complex.div_ofNat_im] at him_eq

/-- Obstruction to finite real-rate exponential expansions (complex-coefficient form): for any
$z \in \mathbb{C}$ with $\mathrm{Im}(z) \ne 0$, the oscillatory function
$y(x) = \mathrm{Im}(\exp(z x))$ cannot be expressed as a finite sum
$\sum_{j=1}^m c_j \exp(r_j x)$ with complex weights $c_j \in \mathbb{C}$ and real rates
$r_j \in \mathbb{R}$. -/
theorem not_exists_real_rates_exp_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    ¬ ∃ (m : ℕ) (c : Fin m → ℂ) (r : Fin m → ℝ), ∀ x : ℝ,
      ((Complex.exp (z * (x : ℂ))).im : ℂ) =
        ∑ i : Fin m, c i * Complex.exp ((r i : ℂ) * (x : ℂ)) := by
  rintro ⟨m, c, r, h⟩
  let R : ℂ[X] := (X - C (starRingEnd ℂ z)) * ∏ i : Fin m, (X - C (r i : ℂ))
  let lhs : ℝ → ℂ := fun x ↦ ((Complex.exp (z * (x : ℂ))).im : ℂ)
  let rhs : ℝ → ℂ := fun x ↦ ∑ i : Fin m, c i * Complex.exp ((r i : ℂ) * (x : ℂ))
  have hlhs_eq : lhs = fun x : ℝ ↦
      (-Complex.I / 2) * Complex.exp (z * (x : ℂ)) +
        (Complex.I / 2) * Complex.exp (starRingEnd ℂ z * (x : ℂ)) := by
    ext x; simp only [lhs, ofReal_im_eq_cexp_sub, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have hrhs_zero : polyDiffOp R rhs 0 = 0 := by
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ContDiffAt ℝ R.natDegree (fun x : ℝ ↦ c i * Complex.exp ((r i : ℂ) * (x : ℂ))) 0 :=
      fun i _ ↦ ((contDiff_cexp_const_mul_ofReal (r i : ℂ)).const_smul (c i)).contDiffAt
    rw [polyDiffOp_sum R Finset.univ hcd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [polyDiffOp_const_mul, polyDiffOp_cexp]
    have hroot : R.eval (r i : ℂ) = 0 := by
      simp only [R, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
    rw [hroot, zero_mul, mul_zero]
  have hlhs_val : polyDiffOp R lhs 0 = (-Complex.I / 2) * R.eval z := by
    rw [hlhs_eq]
    have hcd1 : ContDiffAt ℝ R.natDegree
        (fun x : ℝ ↦ (-Complex.I / 2) * Complex.exp (z * (x : ℂ))) 0 :=
      ((contDiff_cexp_const_mul_ofReal z).const_smul (-Complex.I / 2)).contDiffAt
    have hcd2 : ContDiffAt ℝ R.natDegree
        (fun x : ℝ ↦ (Complex.I / 2) * Complex.exp (starRingEnd ℂ z * (x : ℂ))) 0 :=
      ((contDiff_cexp_const_mul_ofReal (starRingEnd ℂ z)).const_smul (Complex.I / 2)).contDiffAt
    change polyDiffOp R ((fun x : ℝ ↦ (-Complex.I / 2) * Complex.exp (z * (x : ℂ))) +
      fun x : ℝ ↦ (Complex.I / 2) * Complex.exp (starRingEnd ℂ z * (x : ℂ))) 0 = _
    rw [polyDiffOp_add R hcd1 hcd2, polyDiffOp_const_mul, polyDiffOp_const_mul, polyDiffOp_cexp,
      polyDiffOp_cexp]
    have hconj_root : R.eval (starRingEnd ℂ z) = 0 := by simp [R]
    simp [hconj_root]
  have heq_fun : lhs = rhs := funext h
  rw [← heq_fun, hlhs_val] at hrhs_zero
  have hI_ne : (-Complex.I / 2 : ℂ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero
  have hRz : R.eval z = 0 := (mul_eq_zero.mp hrhs_zero).resolve_left hI_ne
  simp only [R, eval_mul, eval_prod, eval_sub, eval_X, eval_C] at hRz
  have hne1 : z - starRingEnd ℂ z ≠ 0 := fun h0 ↦ by
    have him0 := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him0
    exact hz (by linarith)
  have hne2 : (∏ i : Fin m, (z - (r i : ℂ))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
    have him0 := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him0
    exact hz him0
  exact mul_ne_zero hne1 hne2 hRz

/-- Obstruction to finite real-rate exponential expansions (real-coefficient form): for any
$z \in \mathbb{C}$ with $\mathrm{Im}(z) \ne 0$, $x \mapsto \mathrm{Im}(\exp(z x))$ cannot be
expressed as $\sum_{j=1}^m c_j \exp(r_j x)$ with real coefficients $c_j \in \mathbb{R}$ and real
rates $r_j \in \mathbb{R}$. -/
theorem not_exists_real_rates_rexp_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    ¬ ∃ (m : ℕ) (c : Fin m → ℝ) (r : Fin m → ℝ), ∀ x : ℝ,
      (Complex.exp (z * (x : ℂ))).im = ∑ i : Fin m, c i * Real.exp (r i * x) := by
  rintro ⟨m, c, r, h⟩
  refine not_exists_real_rates_exp_of_im_ne_zero hz ⟨m, fun i ↦ (c i : ℂ), r, fun x ↦ ?_⟩
  have hx := congr_arg (fun u : ℝ ↦ (u : ℂ)) (h x)
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp] using hx

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

/-- `Real.cos` is $C^\infty$ and solves the harmonic oscillator equation
$(X^2 + 1)(\mathrm{D})\cos = 0$ on $\mathbb{R}$. -/
theorem realPolyDiffOp_X_sq_add_one_cos :
    ContDiff ℝ ∞ Real.cos ∧ ∀ x : ℝ, realPolyDiffOp (X ^ 2 + 1) Real.cos x = 0 := by
  have hroot : Polynomial.aeval Complex.I (X ^ 2 + 1 : ℝ[X]) = 0 := by simp [Complex.I_sq]
  have hsol := real_re_cexp_sol_of_root (X ^ 2 + 1) hroot
  have hcos : (fun x : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ))).re) = Real.cos := by
    ext x; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  rwa [hcos] at hsol

/-- `Real.sin` is $C^\infty$ and solves the harmonic oscillator equation
$(X^2 + 1)(\mathrm{D})\sin = 0$ on $\mathbb{R}$. -/
theorem realPolyDiffOp_X_sq_add_one_sin :
    ContDiff ℝ ∞ Real.sin ∧ ∀ x : ℝ, realPolyDiffOp (X ^ 2 + 1) Real.sin x = 0 := by
  have hroot : Polynomial.aeval Complex.I (X ^ 2 + 1 : ℝ[X]) = 0 := by simp [Complex.I_sq]
  have hsol := real_im_cexp_sol_of_root (X ^ 2 + 1) hroot
  have hsin : (fun x : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ))).im) = Real.sin := by
    ext x; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rwa [hsin] at hsol

/-- Complete trigonometric classification of $C^2$ real solutions of the harmonic oscillator
$(X^2 + 1)(\mathrm{D})y = 0$ on $\mathbb{R}$: they are precisely the linear combinations
$a \cos x + b \sin x$ ($a, b \in \mathbb{R}$). -/
theorem contDiff_and_realPolyDiffOp_X_sq_add_one_eq_zero_iff (y : ℝ → ℝ) :
    (ContDiff ℝ 2 y ∧ ∀ x : ℝ, realPolyDiffOp (X ^ 2 + 1) y x = 0) ↔
      ∃ a b : ℝ, ∀ x : ℝ, y x = a * Real.cos x + b * Real.sin x := by
  let P : ℝ[X] := X ^ 2 + 1
  let s : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  have hs : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (have him := congr_arg Complex.im hij; norm_num [s] at him)
  have hP_monic : P.Monic := monic_X_pow_add_C 1 two_ne_zero
  have hP₀ : P.leadingCoeff ≠ 0 := by simp [hP_monic.leadingCoeff]
  have hP_fac : P.map (algebraMap ℝ ℂ) = C (P.leadingCoeff : ℂ) * ∏ i : Fin 2, (X - C (s i)) := by
    rw [hP_monic.leadingCoeff, Complex.ofReal_one, map_one, one_mul, Fin.prod_univ_two]
    simp only [P, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg]
    calc
      (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - C (-1 : ℂ) := by rw [map_neg, map_one, sub_neg_eq_add]
      _ = X ^ 2 - C (Complex.I ^ 2) := by rw [Complex.I_sq]
      _ = (X - C Complex.I) * (X - -C Complex.I) := by rw [map_pow]; ring
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := (contDiff_and_realPolyDiffOp_eq_zero_iff hs hP₀ hP_fac y).mp hy
    refine ⟨(c 0 + c 1).re, -(c 0).im + (c 1).im, fun x ↦ ?_⟩
    have hx := congr_arg Complex.re (hc x)
    rw [Fin.sum_univ_two] at hx
    have he1 : Complex.exp (Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : Complex.exp (-Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
      have hneg : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, Complex.ofReal_neg]
      ring
    simp only [Complex.ofReal_re, s, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, he1, he2] at hx
    rw [hx]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rintro ⟨a, b, hab⟩
    have hy_eq : y = (fun x ↦ a * Real.cos x) + fun x ↦ b * Real.sin x := funext hab
    rw [hy_eq]
    have hcd1 : ContDiff ℝ ∞ (fun x ↦ a * Real.cos x) := by fun_prop
    have hcd2 : ContDiff ℝ ∞ (fun x ↦ b * Real.sin x) := by fun_prop
    refine ⟨(hcd1.add hcd2).of_le (by simp), fun x ↦ ?_⟩
    rw [realPolyDiffOp_add P (hcd1.of_le (by simp)).contDiffAt (hcd2.of_le (by simp)).contDiffAt,
      realPolyDiffOp_const_mul, realPolyDiffOp_const_mul, realPolyDiffOp_X_sq_add_one_cos.2 x,
      realPolyDiffOp_X_sq_add_one_sin.2 x, mul_zero, mul_zero, add_zero]

/-- Although `Real.sin` solves the real constant-coefficient equation $(X^2 + 1)(\mathrm{D})y = 0$,
it admits no finite expansion $\sum_{j=1}^m c_j \exp(r_j x)$ with real rates
$r_j \in \mathbb{R}$. -/
theorem not_exists_real_rates_rexp_sin :
    ¬ ∃ (m : ℕ) (c : Fin m → ℝ) (r : Fin m → ℝ), ∀ x : ℝ,
      Real.sin x = ∑ i : Fin m, c i * Real.exp (r i * x) := by
  have him : (Complex.I : ℂ).im ≠ 0 := by simp
  have hobs := not_exists_real_rates_rexp_of_im_ne_zero him
  have hsin : ∀ x : ℝ, (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := fun x ↦ by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  simpa only [hsin] using hobs

/-- Complex classification witness for the third-order separable operator $X^3 - X$: its $C^3$
solutions on $\mathbb{R}$ are $c_0 + c_1 \exp(x) + c_2 \exp(-x)$
($c_0, c_1, c_2 \in \mathbb{C}$). -/
theorem contDiff_and_polyDiffOp_X_cube_sub_X_eq_zero_iff (y : ℝ → ℂ) :
    (ContDiff ℝ 3 y ∧ ∀ x : ℝ, polyDiffOp (X ^ 3 - X) y x = 0) ↔
      ∃ c₀ c₁ c₂ : ℂ, ∀ x : ℝ,
        y x = c₀ + c₁ * Complex.exp (x : ℂ) + c₂ * Complex.exp (-(x : ℂ)) := by
  let s : Fin 3 → ℂ := ![(0 : ℂ), 1, -1]
  have hs : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [s] at hij
  have hprod : (X ^ 3 - X : ℂ[X]) = ∏ i : Fin 3, (X - C (s i)) := by
    rw [Fin.prod_univ_three]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_zero, sub_zero, map_one, map_neg]
    ring
  have h3 : (3 : ℕ∞ω) = ((3 : ℕ) : ℕ∞ω) := rfl
  rw [hprod, h3, contDiff_and_polyDiffOp_prod_X_sub_C_eq_zero_iff hs y]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c 0, c 1, c 2, fun x ↦ ?_⟩
    rw [hc x, Fin.sum_univ_three]; simp [s]
  · rintro ⟨c₀, c₁, c₂, hc⟩
    refine ⟨![c₀, c₁, c₂], fun x ↦ ?_⟩
    rw [hc x, Fin.sum_univ_three]; simp [s]

/-- Real classification witness for the third-order separable operator $X^3 - X$: its $C^3$ real
solutions on $\mathbb{R}$ are $a_0 + a_1 \exp(x) + a_2 \exp(-x)$
($a_0, a_1, a_2 \in \mathbb{R}$). -/
theorem contDiff_and_realPolyDiffOp_X_cube_sub_X_eq_zero_iff (y : ℝ → ℝ) :
    (ContDiff ℝ 3 y ∧ ∀ x : ℝ, realPolyDiffOp (X ^ 3 - X) y x = 0) ↔
      ∃ a₀ a₁ a₂ : ℝ, ∀ x : ℝ, y x = a₀ + a₁ * Real.exp x + a₂ * Real.exp (-x) := by
  let P : ℝ[X] := X ^ 3 - X
  let s : Fin 3 → ℂ := ![(0 : ℂ), 1, -1]
  have hs : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [s] at hij
  have hP_deg_X : (X : ℝ[X]).degree < (X ^ 3 : ℝ[X]).degree := by
    rw [degree_X, degree_X_pow]; norm_num
  have hP_monic : P.Monic := (monic_X_pow 3).sub_of_left hP_deg_X
  have hP₀ : P.leadingCoeff ≠ 0 := by simp [hP_monic.leadingCoeff]
  have hP_fac : P.map (algebraMap ℝ ℂ) = C (P.leadingCoeff : ℂ) * ∏ i : Fin 3, (X - C (s i)) := by
    rw [hP_monic.leadingCoeff, Complex.ofReal_one, map_one, one_mul, Fin.prod_univ_three]
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, s, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_zero,
      sub_zero, map_one, map_neg]
    ring
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := (contDiff_and_realPolyDiffOp_eq_zero_iff hs hP₀ hP_fac y).mp hy
    refine ⟨(c 0).re, (c 1).re, (c 2).re, fun x ↦ ?_⟩
    have hx := congr_arg Complex.re (hc x)
    rw [Fin.sum_univ_three] at hx
    have he1 : Complex.exp (x : ℂ) = (Real.exp x : ℂ) := (Complex.ofReal_exp x).symm
    have he2 : Complex.exp (-(x : ℂ)) = (Real.exp (-x) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    simp only [Complex.ofReal_re, s, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, Complex.exp_zero, mul_one,
      one_mul, neg_one_mul, he1, he2, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hx
    exact hx
  · rintro ⟨a₀, a₁, a₂, ha⟩
    refine (contDiff_and_realPolyDiffOp_eq_zero_iff hs hP₀ hP_fac y).mpr
      ⟨![(a₀ : ℂ), (a₁ : ℂ), (a₂ : ℂ)], fun x ↦ ?_⟩
    rw [ha x, Fin.sum_univ_three]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_mul, Complex.exp_zero, mul_one, one_mul, neg_one_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Repeated-root sharpness counterexample over $\mathbb{C}$: for $P(X) = X^2 = (X - 0)(X - 0)$
with non-injective root tuple $(0, 0)$, the smooth function $x \mapsto (x : \mathbb{C})$ satisfies
$(X^2)(\mathrm{D})y = 0$, yet lies outside the span of $\exp(0 \cdot x)$, proving sharpness of
`Function.Injective s` in `PaperLib.ODE.contDiff_and_polyDiffOp_eq_zero_iff`. -/
theorem polyDiffOp_X_sq_ofReal_id_sharpness :
    let y : ℝ → ℂ := fun x ↦ (x : ℂ)
    ContDiff ℝ 2 y ∧ (∀ x : ℝ, polyDiffOp (X ^ 2) y x = 0) ∧
      ¬ ∃ c : Fin 2 → ℂ, ∀ x : ℝ, y x = ∑ i : Fin 2, c i * Complex.exp (0 * (x : ℂ)) := by
  dsimp only
  refine ⟨Complex.ofRealCLM.contDiff, fun x ↦ ?_, ?_⟩
  · rw [polyDiffOp_X_pow]
    have hiter := iteratedDeriv_comp_clm Complex.ofRealCLM 2 (y := fun t : ℝ ↦ t) contDiff_id x
    simp only [Complex.ofRealCLM_apply] at hiter
    rw [hiter, iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const, Complex.ofReal_zero]
  · rintro ⟨c, hc⟩
    have h0 := hc 0; have h1 := hc 1
    simp only [Fin.sum_univ_two, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_zero,
      Complex.ofReal_one] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)

/-- Repeated-root sharpness counterexample over $\mathbb{R}$: for $P(X) = X^2$, the identity
function $y(x) = x$ is $C^2$ and solves $(X^2)(\mathrm{D})y = 0$, yet admits no representation
$(y(x) : \mathbb{C}) = \sum_{i=0}^1 c_i \exp(0 \cdot x)$, proving sharpness of
`Function.Injective s` in `PaperLib.ODE.contDiff_and_realPolyDiffOp_eq_zero_iff`. -/
theorem realPolyDiffOp_X_sq_id_sharpness :
    ContDiff ℝ 2 (fun x : ℝ ↦ x) ∧ (∀ x : ℝ, realPolyDiffOp (X ^ 2) (fun t ↦ t) x = 0) ∧
      ¬ ∃ c : Fin 2 → ℂ, ∀ x : ℝ, (x : ℂ) = ∑ i : Fin 2, c i * Complex.exp (0 * (x : ℂ)) := by
  refine ⟨contDiff_id, fun x ↦ ?_, polyDiffOp_X_sq_ofReal_id_sharpness.2.2⟩
  rw [realPolyDiffOp_X_pow, iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]

/-- Sharpness of `Function.Injective s` in `PaperLib.ODE.eq_of_sum_mul_cexp_eq`: for the repeated
rate tuple $s = (0, 0)$, distinct coefficient vectors $c = (1, -1)$ and $d = (0, 0)$ produce
identical exponential sums on $\mathbb{R}$. -/
theorem exists_ne_sum_mul_cexp_eq_of_not_injective :
    let s : Fin 2 → ℂ := ![(0 : ℂ), 0]
    ¬ Function.Injective s ∧ ∃ c d : Fin 2 → ℂ, c ≠ d ∧
      ∀ x : ℝ, ∑ i : Fin 2, c i * Complex.exp (s i * (x : ℂ)) =
        ∑ i : Fin 2, d i * Complex.exp (s i * (x : ℂ)) := by
  dsimp only
  refine ⟨fun h ↦ Fin.zero_ne_one (h rfl), ![(1 : ℂ), -1], ![(0 : ℂ), 0], ?_, fun x ↦ ?_⟩
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · simp [Fin.sum_univ_two]

end PaperLib.ODE
