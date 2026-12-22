module

public import PaperLib.Analysis.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Modified Bernstein Basis Polynomials with Homogeneous Dirichlet Boundary Conditions

Defines the quadratic Dirichlet bubble $(X - a)(b - X)$ and the degree-$(m + 2)$ modified
Bernstein basis polynomials $B_{j, m}(x) = (x - a)(b - x)\,b_{m, j}^{[a, b]}(x)$ vanishing at
both boundary endpoints $a$ and $b$, establishes their algebraic, positivity, partition,
smoothness, derivative, unimodality, and symmetry properties, proves linear independence of both
the basis and its derivatives (in $\mathbb{R}[X]$ and on $[a, b]$ when $a < b$), characterizes the
homogeneous and boundary-shifted polynomial spans when $a \ne b$, and records unit-interval and
degenerate-interval witnesses.

## Main declarations

- `PaperLib.NumericalAnalysis.dirichletBubble`,
  `PaperLib.NumericalAnalysis.dirichletBubble_def`,
  `PaperLib.NumericalAnalysis.dirichletBubble_eval`,
  `PaperLib.NumericalAnalysis.dirichletBubble_eval_left`,
  `PaperLib.NumericalAnalysis.dirichletBubble_eval_right`,
  `PaperLib.NumericalAnalysis.dirichletBubble_ne_zero`,
  `PaperLib.NumericalAnalysis.natDegree_dirichletBubble`,
  `PaperLib.NumericalAnalysis.derivative_dirichletBubble`,
  `PaperLib.NumericalAnalysis.dirichletBubble_eval_nonneg`,
  `PaperLib.NumericalAnalysis.dirichletBubble_eval_pos`,
  `PaperLib.NumericalAnalysis.dirichletBubble_eval_le_sq_div_four`: Dirichlet boundary bubble
  polynomial $(X - a)(b - X)$ and its algebraic, sign, and quadratic envelope API.
- `PaperLib.NumericalAnalysis.modifiedBernsteinPoly`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPoly_def`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPoly_of_lt`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPoly_eval_left`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPoly_eval_right`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPoly_eq_factor`,
  `PaperLib.NumericalAnalysis.leadingCoeff_modifiedBernsteinPoly`,
  `PaperLib.NumericalAnalysis.leadingCoeff_modifiedBernsteinPoly_ne_zero`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPoly_ne_zero`,
  `PaperLib.NumericalAnalysis.natDegree_modifiedBernsteinPoly_le`,
  `PaperLib.NumericalAnalysis.natDegree_modifiedBernsteinPoly`,
  `PaperLib.NumericalAnalysis.rootMultiplicity_left_modifiedBernsteinPoly`,
  `PaperLib.NumericalAnalysis.rootMultiplicity_right_modifiedBernsteinPoly`: modified Bernstein
  polynomials in $\mathbb{R}[X]$, factorization, leading coefficients, degrees, and endpoint
  multiplicities.
- `PaperLib.NumericalAnalysis.modifiedBernstein`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_def`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_eq_bubble_mul_intervalBernstein`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_apply`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_eq_smul_intervalBernstein_succ_succ`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_affine`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_reflect`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_reflect_fin`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_of_lt`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_left`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_right`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_nonneg`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_pos`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_le_dirichletBubble`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_eq_zero_iff_mem_pair`,
  `PaperLib.NumericalAnalysis.sum_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.sum_modifiedBernstein_fin`,
  `PaperLib.NumericalAnalysis.continuous_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.continuousOn_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.contDiff_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.hasDerivAt_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.deriv_modifiedBernstein_eq_eval_derivative`,
  `PaperLib.NumericalAnalysis.deriv_modifiedBernstein_eq`,
  `PaperLib.NumericalAnalysis.deriv_modifiedBernstein_eq_intervalBernstein_sub`,
  `PaperLib.NumericalAnalysis.sum_deriv_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.deriv_modifiedBernstein_left`,
  `PaperLib.NumericalAnalysis.deriv_modifiedBernstein_right`,
  `PaperLib.NumericalAnalysis.continuous_deriv_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.continuousOn_deriv_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.hasDerivAt_deriv_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPeak`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPeak_def`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinPeak_mem_Ioo`,
  `PaperLib.NumericalAnalysis.strictMonoOn_modifiedBernstein_Icc_peak`,
  `PaperLib.NumericalAnalysis.strictAntiOn_modifiedBernstein_Icc_peak`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_lt_peak`: pointwise modified Bernstein basis
  functions on $\mathbb{R}$, degree elevation, affine/reflection symmetries, positivity and
  zero-locus characterization, weighted partition identity, $C^\infty$ calculus, closed-form
  derivatives, and unimodality.
- `PaperLib.NumericalAnalysis.bernsteinPolynomial_linearIndependent_real`,
  `PaperLib.NumericalAnalysis.linearIndependent_modifiedBernsteinPoly`,
  `PaperLib.NumericalAnalysis.linearIndependent_derivative_modifiedBernsteinPoly`,
  `PaperLib.NumericalAnalysis.linearIndependent_modifiedBernstein_Icc`,
  `PaperLib.NumericalAnalysis.linearIndependent_deriv_modifiedBernstein_Icc`,
  `PaperLib.NumericalAnalysis.mem_span_modifiedBernsteinPoly_iff`,
  `PaperLib.NumericalAnalysis.finrank_span_modifiedBernsteinPoly`,
  `PaperLib.NumericalAnalysis.exists_sum_modifiedBernsteinPoly_eq_sub_C_iff`: linear independence
  of standard and modified Bernstein polynomials and their derivatives, dimension, and exact
  characterization of the homogeneous and boundary-shifted polynomial spans.
- `PaperLib.NumericalAnalysis.modifiedBernstein_zero_zero_unit`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_one_zero_unit`,
  `PaperLib.NumericalAnalysis.modifiedBernstein_one_one_unit`,
  `PaperLib.NumericalAnalysis.not_linearIndependent_modifiedBernstein_Icc_self`: unit-interval
  explicit basis witnesses and degenerate-interval failure of linear independence.

## References

- D. D. Bhatta and M. I. Bhatti, *Numerical solution of KdV equation using modified Bernstein
  polynomials*, Appl. Math. Comput. **174** (2006), 1255--1268,
  doi:10.1016/j.amc.2005.05.049.
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften, vol. 303, Springer, Berlin, 1993, doi:10.1007/978-3-662-02888-9.
* Hazrat Ali, Nilormy Gupta Trisha, Md. Shafiqul Islam, *Galerkin-Bernstein Approximations of
  the System of Time Dependent Nonlinear Parabolic PDEs*, arXiv:2307.04581 (2023) (source
  licensed under CC0 1.0).
-/

public section

namespace PaperLib.NumericalAnalysis

open _root_.Polynomial

section DirichletBubble

/-- Quadratic Dirichlet bubble polynomial $(X - a)(b - X)$ in $\mathbb{R}[X]$. -/
noncomputable def dirichletBubble (a b : ℝ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C a) * (Polynomial.C b - Polynomial.X)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.dirichletBubble`. -/
lemma dirichletBubble_def (a b : ℝ) :
    dirichletBubble a b = (Polynomial.X - Polynomial.C a) * (Polynomial.C b - Polynomial.X) := by
  rfl

/-- Pointwise evaluation of `dirichletBubble a b` at $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem dirichletBubble_eval (a b x : ℝ) :
    (dirichletBubble a b).eval x = (x - a) * (b - x) := by
  simp [dirichletBubble_def]

/-- Left-endpoint vanishing of `dirichletBubble a b` at $x = a$. -/
theorem dirichletBubble_eval_left (a b : ℝ) : (dirichletBubble a b).eval a = 0 := by
  simp

/-- Right-endpoint vanishing of `dirichletBubble a b` at $x = b$. -/
theorem dirichletBubble_eval_right (a b : ℝ) : (dirichletBubble a b).eval b = 0 := by
  simp

private lemma dirichletBubble_eq_expanded (a b : ℝ) :
    dirichletBubble a b =
      -(Polynomial.X ^ 2) + Polynomial.C (a + b) * Polynomial.X - Polynomial.C (a * b) := by
  rw [dirichletBubble_def, map_add, map_mul]
  ring

/-- Non-vanishing of `dirichletBubble a b` in $\mathbb{R}[X]$ for all $a, b \in \mathbb{R}$. -/
theorem dirichletBubble_ne_zero (a b : ℝ) : dirichletBubble a b ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h
  rw [dirichletBubble_eq_expanded] at h2
  simp [coeff_X_pow] at h2

/-- The natural degree of `dirichletBubble a b` is always $2$. -/
theorem natDegree_dirichletBubble (a b : ℝ) : (dirichletBubble a b).natDegree = 2 := by
  have hle : (dirichletBubble a b).natDegree ≤ 2 := by
    rw [dirichletBubble_def]
    refine natDegree_mul_le.trans ?_
    have h1 : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 := by
      rw [natDegree_X_sub_C]
    have h2 : (Polynomial.C b - Polynomial.X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact zero_le_one) natDegree_X_le)
    omega
  have hc2 : (dirichletBubble a b).coeff 2 ≠ 0 := by
    rw [dirichletBubble_eq_expanded]
    simp [coeff_X_pow]
  exact le_antisymm hle (le_natDegree_of_ne_zero hc2)

/-- Algebraic derivative of `dirichletBubble a b` in $\mathbb{R}[X]$. -/
theorem derivative_dirichletBubble (a b : ℝ) :
    (dirichletBubble a b).derivative = Polynomial.C (a + b) - 2 * Polynomial.X := by
  rw [dirichletBubble_eq_expanded, derivative_sub, derivative_add, derivative_neg, derivative_pow,
    derivative_C_mul, derivative_X, derivative_C]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, sub_zero, map_ofNat]
  ring

/-- Nonnegativity of `(dirichletBubble a b).eval x` for $x \in [a, b]$. -/
theorem dirichletBubble_eval_nonneg {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ (dirichletBubble a b).eval x := by
  rw [dirichletBubble_eval]
  exact mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)

/-- Strict positivity of `(dirichletBubble a b).eval x` for $x \in (a, b)$. -/
theorem dirichletBubble_eval_pos {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    0 < (dirichletBubble a b).eval x := by
  rw [dirichletBubble_eval]
  exact mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)

/-- Pointwise quadratic upper bound `(dirichletBubble a b).eval x ≤ (b - a) ^ 2 / 4` for all
$a, b, x \in \mathbb{R}$. -/
theorem dirichletBubble_eval_le_sq_div_four (a b x : ℝ) :
    (dirichletBubble a b).eval x ≤ (b - a) ^ 2 / 4 := by
  rw [dirichletBubble_eval]
  have : (x - a) * (b - x) = (b - a) ^ 2 / 4 - (x - (a + b) / 2) ^ 2 := by ring
  linarith [sq_nonneg (x - (a + b) / 2)]

end DirichletBubble

section ModifiedBernsteinPoly

/-- Modified Bernstein basis polynomial of degree $m + 2$ on $[a, b]$ in $\mathbb{R}[X]$, obtained
by multiplying the Dirichlet bubble $(X - a)(b - X)$ with the affinely rescaled Bernstein
polynomial $b_{m, j}((X - a) / (b - a))$. -/
noncomputable def modifiedBernsteinPoly (a b : ℝ) (m j : ℕ) : Polynomial ℝ :=
  dirichletBubble a b *
    (bernsteinPolynomial ℝ m j).comp (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.modifiedBernsteinPoly`. -/
lemma modifiedBernsteinPoly_def (a b : ℝ) (m j : ℕ) :
    modifiedBernsteinPoly a b m j =
      dirichletBubble a b *
        (bernsteinPolynomial ℝ m j).comp
          (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)) := by
  rfl

/-- Out-of-range vanishing of `modifiedBernsteinPoly a b m j` when $m < j$. -/
@[simp, grind =]
theorem modifiedBernsteinPoly_of_lt (a b : ℝ) {m j : ℕ} (hj : m < j) :
    modifiedBernsteinPoly a b m j = 0 := by
  simp [modifiedBernsteinPoly_def, bernsteinPolynomial.eq_zero_of_lt ℝ hj]

/-- Left-endpoint vanishing `(modifiedBernsteinPoly a b m j).eval a = 0`. -/
@[simp, grind =]
theorem modifiedBernsteinPoly_eval_left (a b : ℝ) (m j : ℕ) :
    (modifiedBernsteinPoly a b m j).eval a = 0 := by
  simp [modifiedBernsteinPoly_def]

/-- Right-endpoint vanishing `(modifiedBernsteinPoly a b m j).eval b = 0`. -/
@[simp, grind =]
theorem modifiedBernsteinPoly_eval_right (a b : ℝ) (m j : ℕ) :
    (modifiedBernsteinPoly a b m j).eval b = 0 := by
  simp [modifiedBernsteinPoly_def]

private lemma natDegree_bernsteinPolynomial_le (m j : ℕ) :
    (bernsteinPolynomial ℝ m j).natDegree ≤ m := by
  by_cases hj : j ≤ m
  · rw [bernsteinPolynomial]
    have h1 : ((m.choose j : ℝ[X]) * X ^ j).natDegree ≤ j :=
      natDegree_mul_le.trans (by simp)
    have h2 : ((1 - X : ℝ[X]) ^ (m - j)).natDegree ≤ m - j :=
      natDegree_pow_le.trans (by
        have h1x : (1 - X : ℝ[X]).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans
            (max_le (by rw [natDegree_one]; exact zero_le_one) natDegree_X_le)
        nlinarith)
    exact natDegree_mul_le.trans (by omega)
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hj), natDegree_zero]
    exact Nat.zero_le m

/-- Upper bound `(modifiedBernsteinPoly a b m j).natDegree ≤ m + 2`. -/
theorem natDegree_modifiedBernsteinPoly_le (a b : ℝ) (m j : ℕ) :
    (modifiedBernsteinPoly a b m j).natDegree ≤ m + 2 := by
  rw [modifiedBernsteinPoly_def]
  have hL : (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by
      rw [natDegree_C, natDegree_X_sub_C, zero_add])
  have hcomp :
      ((bernsteinPolynomial ℝ m j).comp
        (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a))).natDegree ≤ m :=
    natDegree_comp_le.trans (by nlinarith [natDegree_bernsteinPolynomial_le m j])
  exact natDegree_mul_le.trans (by rw [natDegree_dirichletBubble]; omega)

/-- Explicit factored form of `modifiedBernsteinPoly a b m j` in $\mathbb{R}[X]$ when $a \ne b$
and $j \le m$. -/
theorem modifiedBernsteinPoly_eq_factor {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) :
    modifiedBernsteinPoly a b m j =
      Polynomial.C ((m.choose j : ℝ) / (b - a) ^ m) *
        (Polynomial.X - Polynomial.C a) ^ (j + 1) *
        (Polynomial.C b - Polynomial.X) ^ (m - j + 1) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : (1 : ℝ[X]) - Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) =
      Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.X) := by
    have hba_eq : Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) = (1 : ℝ[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hba, C_1]
    calc
      (1 : ℝ[X]) - Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)
          = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) -
              Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) := by rw [hba_eq]
      _ = Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.X) := by
            rw [C_sub]; ring
  rw [modifiedBernsteinPoly_def, dirichletBubble_def, bernsteinPolynomial, mul_comp, mul_comp,
    natCast_comp, pow_comp, X_comp, pow_comp, sub_comp, one_comp, X_comp, h1, mul_pow, mul_pow,
    ← C_pow, ← C_pow]
  have hpow : (b - a)⁻¹ ^ j * (b - a)⁻¹ ^ (m - j) = ((b - a) ^ m)⁻¹ := by
    rw [← pow_add, Nat.add_sub_of_le hj, inv_pow]
  have hC : Polynomial.C (m.choose j : ℝ) * Polynomial.C ((b - a)⁻¹ ^ j) *
      Polynomial.C ((b - a)⁻¹ ^ (m - j)) = Polynomial.C ((m.choose j : ℝ) / (b - a) ^ m) := by
    rw [← C_mul, ← C_mul, mul_assoc, hpow, div_eq_mul_inv]
  calc
    (Polynomial.X - Polynomial.C a) * (Polynomial.C b - Polynomial.X) *
        ((m.choose j : ℝ[X]) *
            (Polynomial.C ((b - a)⁻¹ ^ j) * (Polynomial.X - Polynomial.C a) ^ j) *
          (Polynomial.C ((b - a)⁻¹ ^ (m - j)) * (Polynomial.C b - Polynomial.X) ^ (m - j)))
        = (Polynomial.C (m.choose j : ℝ) * Polynomial.C ((b - a)⁻¹ ^ j) *
              Polynomial.C ((b - a)⁻¹ ^ (m - j))) *
            ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) ^ j) *
            ((Polynomial.C b - Polynomial.X) * (Polynomial.C b - Polynomial.X) ^ (m - j)) := by
          simp only [map_natCast]; ring
    _ = _ := by rw [hC, ← pow_succ', ← pow_succ']

private lemma modifiedBernsteinPoly_eq_factor_sub {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) :
    modifiedBernsteinPoly a b m j =
      Polynomial.C ((-1 : ℝ) ^ (m - j + 1) * (m.choose j : ℝ) / (b - a) ^ m) *
        (Polynomial.X - Polynomial.C a) ^ (j + 1) *
        (Polynomial.X - Polynomial.C b) ^ (m - j + 1) := by
  rw [modifiedBernsteinPoly_eq_factor hab hj,
    show Polynomial.C b - Polynomial.X = Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C b) by
      rw [C_neg, C_1]; ring,
    mul_pow, ← C_pow]
  have hC : Polynomial.C ((m.choose j : ℝ) / (b - a) ^ m) *
      Polynomial.C ((-1 : ℝ) ^ (m - j + 1)) =
      Polynomial.C ((-1 : ℝ) ^ (m - j + 1) * (m.choose j : ℝ) / (b - a) ^ m) := by
    rw [← C_mul]; congr 1; ring
  calc
    Polynomial.C ((m.choose j : ℝ) / (b - a) ^ m) * (Polynomial.X - Polynomial.C a) ^ (j + 1) *
        (Polynomial.C ((-1 : ℝ) ^ (m - j + 1)) * (Polynomial.X - Polynomial.C b) ^ (m - j + 1))
        = (Polynomial.C ((m.choose j : ℝ) / (b - a) ^ m) *
            Polynomial.C ((-1 : ℝ) ^ (m - j + 1))) *
            (Polynomial.X - Polynomial.C a) ^ (j + 1) *
            (Polynomial.X - Polynomial.C b) ^ (m - j + 1) := by ring
    _ = _ := by rw [hC]

/-- Exact leading coefficient of `modifiedBernsteinPoly a b m j` when $a \ne b$ and $j \le m$. -/
theorem leadingCoeff_modifiedBernsteinPoly {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) :
    (modifiedBernsteinPoly a b m j).leadingCoeff =
      (-1 : ℝ) ^ (m - j + 1) * (m.choose j : ℝ) / (b - a) ^ m := by
  rw [modifiedBernsteinPoly_eq_factor_sub hab hj, leadingCoeff_mul, leadingCoeff_mul,
    leadingCoeff_C, ((monic_X_sub_C a).pow (j + 1)).leadingCoeff,
    ((monic_X_sub_C b).pow (m - j + 1)).leadingCoeff, mul_one, mul_one]

/-- Non-vanishing of `(modifiedBernsteinPoly a b m j).leadingCoeff` when $a \ne b$ and $j \le m$.
-/
theorem leadingCoeff_modifiedBernsteinPoly_ne_zero {a b : ℝ} (hab : a ≠ b) {m j : ℕ}
    (hj : j ≤ m) : (modifiedBernsteinPoly a b m j).leadingCoeff ≠ 0 := by
  rw [leadingCoeff_modifiedBernsteinPoly hab hj]
  have hch : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hch) (pow_ne_zero _ hba)

/-- Non-vanishing of `modifiedBernsteinPoly a b m j` in $\mathbb{R}[X]$ when $a \ne b$ and
$j \le m$. -/
theorem modifiedBernsteinPoly_ne_zero {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) :
    modifiedBernsteinPoly a b m j ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_modifiedBernsteinPoly_ne_zero hab hj)

/-- Exact degree `(modifiedBernsteinPoly a b m j).natDegree = m + 2` when $a \ne b$ and
$j \le m$. -/
theorem natDegree_modifiedBernsteinPoly {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) :
    (modifiedBernsteinPoly a b m j).natDegree = m + 2 := by
  have hc_ne : Polynomial.C ((-1 : ℝ) ^ (m - j + 1) * (m.choose j : ℝ) / (b - a) ^ m) ≠ 0 := by
    rw [← leadingCoeff_modifiedBernsteinPoly hab hj]
    exact C_ne_zero.mpr (leadingCoeff_modifiedBernsteinPoly_ne_zero hab hj)
  have ha_ne : (Polynomial.X - Polynomial.C a) ^ (j + 1) ≠ 0 :=
    ((monic_X_sub_C a).pow _).ne_zero
  have hb_ne : (Polynomial.X - Polynomial.C b) ^ (m - j + 1) ≠ 0 :=
    ((monic_X_sub_C b).pow _).ne_zero
  rw [modifiedBernsteinPoly_eq_factor_sub hab hj,
    natDegree_mul (mul_ne_zero hc_ne ha_ne) hb_ne,
    natDegree_mul hc_ne ha_ne, natDegree_C, zero_add,
    (monic_X_sub_C a).natDegree_pow, (monic_X_sub_C b).natDegree_pow,
    natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]
  omega

/-- Exact root multiplicity $j + 1$ of `modifiedBernsteinPoly a b m j` at $x = a$ when $a \ne b$
and $j \le m$. -/
theorem rootMultiplicity_left_modifiedBernsteinPoly {a b : ℝ} (hab : a ≠ b) {m j : ℕ}
    (hj : j ≤ m) : (modifiedBernsteinPoly a b m j).rootMultiplicity a = j + 1 := by
  let p : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (m - j + 1) * (m.choose j : ℝ) / (b - a) ^ m) *
    (Polynomial.X - Polynomial.C b) ^ (m - j + 1)
  have hrew : modifiedBernsteinPoly a b m j = p * (Polynomial.X - Polynomial.C a) ^ (j + 1) := by
    rw [modifiedBernsteinPoly_eq_factor_sub hab hj]; dsimp [p]; ring
  have hch : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hp_eval : p.eval a ≠ 0 := by
    simp only [p, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hch) (pow_ne_zero _ hba))
      (pow_ne_zero _ (sub_ne_zero.mpr hab))
  have hp_ne : p ≠ 0 := fun h ↦ hp_eval (by simp [h])
  rw [hrew, rootMultiplicity_mul_X_sub_C_pow hp_ne, rootMultiplicity_eq_zero hp_eval, zero_add]

/-- Exact root multiplicity $m - j + 1$ of `modifiedBernsteinPoly a b m j` at $x = b$ when
$a \ne b$ and $j \le m$. -/
theorem rootMultiplicity_right_modifiedBernsteinPoly {a b : ℝ} (hab : a ≠ b) {m j : ℕ}
    (hj : j ≤ m) : (modifiedBernsteinPoly a b m j).rootMultiplicity b = m - j + 1 := by
  let p : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (m - j + 1) * (m.choose j : ℝ) / (b - a) ^ m) *
    (Polynomial.X - Polynomial.C a) ^ (j + 1)
  have hrew : modifiedBernsteinPoly a b m j = p * (Polynomial.X - Polynomial.C b) ^ (m - j + 1) :=
    modifiedBernsteinPoly_eq_factor_sub hab hj
  have hch : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hp_eval : p.eval b ≠ 0 := by
    simp only [p, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hch) (pow_ne_zero _ hba))
      (pow_ne_zero _ hba)
  have hp_ne : p ≠ 0 := fun h ↦ hp_eval (by simp [h])
  rw [hrew, rootMultiplicity_mul_X_sub_C_pow hp_ne, rootMultiplicity_eq_zero hp_eval, zero_add]

end ModifiedBernsteinPoly

section ModifiedBernsteinFn

/-- Pointwise modified Bernstein basis function $B_{j, m}(x)$ on $[a, b]$. -/
noncomputable def modifiedBernstein (a b : ℝ) (m j : ℕ) (x : ℝ) : ℝ :=
  (modifiedBernsteinPoly a b m j).eval x

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.modifiedBernstein`. -/
lemma modifiedBernstein_def (a b : ℝ) (m j : ℕ) (x : ℝ) :
    modifiedBernstein a b m j x = (modifiedBernsteinPoly a b m j).eval x := by
  rfl

/-- Factorization of `modifiedBernstein` as the Dirichlet bubble times
`Polynomial.intervalBernstein`. -/
theorem modifiedBernstein_eq_bubble_mul_intervalBernstein (a b : ℝ) (m j : ℕ) (x : ℝ) :
    modifiedBernstein a b m j x =
      (x - a) * (b - x) * Polynomial.intervalBernstein a b m j x := by
  rw [modifiedBernstein_def, modifiedBernsteinPoly_def, eval_mul, dirichletBubble_eval,
    eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_eq_div,
    Polynomial.intervalBernstein_def]

/-- Closed-form ratio formula for `modifiedBernstein a b m j x` when $a < b$ and $j \le m$. -/
theorem modifiedBernstein_apply {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j ≤ m) (x : ℝ) :
    modifiedBernstein a b m j x =
      (m.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (m - j) * ((x - a) * (b - x)) /
        (b - a) ^ m := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h1 : 1 - (x - a) / (b - a) = (b - x) / (b - a) := by
    field_simp [hba]
    ring
  rw [modifiedBernstein_def, modifiedBernsteinPoly_def, eval_mul, dirichletBubble_eval,
    eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_eq_div]
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one,
    eval_X, h1, div_pow]
  have hpow : (b - a) ^ j * (b - a) ^ (m - j) = (b - a) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  field_simp [hba]
  rw [← hpow]
  ring

/-- Degree-elevation identity relating `modifiedBernstein a b m j x` to
`Polynomial.intervalBernstein a b (m + 2) (j + 1) x` when $a < b$ and $j \le m$. -/
theorem modifiedBernstein_eq_smul_intervalBernstein_succ_succ {a b : ℝ} (hab : a < b)
    {m j : ℕ} (hj : j ≤ m) (x : ℝ) :
    modifiedBernstein a b m j x =
      (b - a) ^ 2 *
        (((j : ℝ) + 1) * ((m - j : ℕ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) *
        Polynomial.intervalBernstein a b (m + 2) (j + 1) x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hnat : (j + 1) * (m - j + 1) * (m + 2).choose (j + 1) = (m + 1) * (m + 2) * m.choose j :=
    calc
      (j + 1) * (m - j + 1) * (m + 2).choose (j + 1)
          = (m - j + 1) * ((m + 2).choose (j + 1) * (j + 1)) := by ring
      _ = (m - j + 1) * ((m + 2) * (m + 1).choose j) := by
            rw [Nat.add_one_mul_choose_eq (m + 1) j]
      _ = (m + 2) * ((m + 1).choose j * (m + 1 - j)) := by
            rw [show m + 1 - j = m - j + 1 by omega]; ring
      _ = (m + 2) * (m.choose j * (m + 1)) := by
            rw [Nat.choose_mul_succ_eq m j]
      _ = (m + 1) * (m + 2) * m.choose j := by ring
  have hchR : (((j : ℝ) + 1) * ((m - j : ℕ) + 1 : ℝ) * ((m + 2).choose (j + 1) : ℝ)) =
      (((m : ℝ) + 1) * ((m : ℝ) + 2) * (m.choose j : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at h
    exact h
  rw [modifiedBernstein_apply hab hj, Polynomial.intervalBernstein_apply hab,
    show m + 2 - (j + 1) = m - j + 1 by omega, pow_succ (x - a) j, pow_succ (b - x) (m - j),
    show (b - a) ^ (m + 2) = (b - a) ^ m * (b - a) ^ 2 by ring]
  field_simp [hba]
  have hcancel :
      (x - a) ^ j * (x - a) * ((b - x) ^ (m - j) * (b - x)) *
          ((m.choose j : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2))) =
        (x - a) ^ j * (x - a) * ((b - x) ^ (m - j) * (b - x)) *
          (((j : ℝ) + 1) * ((m - j : ℕ) + 1 : ℝ) * ((m + 2).choose (j + 1) : ℝ)) := by
    rw [hchR]; ring
  linarith

/-- Affine rescaling identity $B_{j, m}^{[a, b]}(a + (b - a)t) = (b - a)^2 B_{j, m}^{[0, 1]}(t)$
for all $a \ne b$, $m, j \in \mathbb{N}$, and $t \in \mathbb{R}$. -/
theorem modifiedBernstein_affine {a b : ℝ} (hab : a ≠ b) (m j : ℕ) (t : ℝ) :
    modifiedBernstein a b m j (a + (b - a) * t) =
      (b - a) ^ 2 * modifiedBernstein 0 1 m j t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [modifiedBernstein_eq_bubble_mul_intervalBernstein, Polynomial.intervalBernstein_def]
  have h1 : (a + (b - a) * t - a) / (b - a) = t := by field_simp [hba]; ring
  have h2 : (t - 0) / (1 - 0) = t := by ring
  rw [h1, h2]
  ring

/-- Reflection symmetry $B_{m - j, m}^{[a, b]}(a + b - x) = B_{j, m}^{[a, b]}(x)$ when
$a \ne b$ and $j \le m$. -/
theorem modifiedBernstein_reflect (a b : ℝ) (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) (x : ℝ) :
    modifiedBernstein a b m (m - j) (a + b - x) = modifiedBernstein a b m j x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [modifiedBernstein_eq_bubble_mul_intervalBernstein, Polynomial.intervalBernstein_def]
  have harg : (a + b - x - a) / (b - a) = 1 - (x - a) / (b - a) := by field_simp [hba]; ring
  rw [harg, Polynomial.bernsteinPolynomial_eval_one_sub hj,
    show (a + b - x - a) * (b - (a + b - x)) = (x - a) * (b - x) by ring]

/-- Finite-index reflection symmetry
$B_{\mathrm{rev}\,j, m}^{[a, b]}(a + b - x) = B_{j, m}^{[a, b]}(x)$ for $j : \mathrm{Fin}(m + 1)$
when $a \ne b$. -/
theorem modifiedBernstein_reflect_fin (a b : ℝ) (hab : a ≠ b) (m : ℕ) (j : Fin (m + 1)) (x : ℝ) :
    modifiedBernstein a b m (Fin.rev j) (a + b - x) = modifiedBernstein a b m j x := by
  have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hrev : (Fin.rev j : ℕ) = m - j.val := by have h := j.add_rev_cast; omega
  rw [hrev]
  exact modifiedBernstein_reflect a b hab hj x

/-- Out-of-range vanishing of `modifiedBernstein a b m j x` when $m < j$. -/
@[simp, grind =]
theorem modifiedBernstein_of_lt (a b : ℝ) {m j : ℕ} (hj : m < j) (x : ℝ) :
    modifiedBernstein a b m j x = 0 := by
  simp [modifiedBernstein_def, hj]

/-- Left-endpoint vanishing `modifiedBernstein a b m j a = 0`. -/
@[simp, grind =]
theorem modifiedBernstein_left (a b : ℝ) (m j : ℕ) : modifiedBernstein a b m j a = 0 := by
  simp [modifiedBernstein_def]

/-- Right-endpoint vanishing `modifiedBernstein a b m j b = 0`. -/
@[simp, grind =]
theorem modifiedBernstein_right (a b : ℝ) (m j : ℕ) : modifiedBernstein a b m j b = 0 := by
  simp [modifiedBernstein_def]

/-- Nonnegativity of `modifiedBernstein a b m j x` for $x \in [a, b]$ when $a < b$. -/
theorem modifiedBernstein_nonneg {a b : ℝ} (hab : a < b) (m j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : 0 ≤ modifiedBernstein a b m j x := by
  rw [modifiedBernstein_eq_bubble_mul_intervalBernstein]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
    (Polynomial.intervalBernstein_nonneg hab m j hx)

/-- Strict interior positivity of `modifiedBernstein a b m j x` on $(a, b)$ when $a < b$ and
$j \le m$. -/
theorem modifiedBernstein_pos {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) : 0 < modifiedBernstein a b m j x := by
  rw [modifiedBernstein_eq_bubble_mul_intervalBernstein]
  exact mul_pos (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    (Polynomial.intervalBernstein_pos hab hj hx)

/-- Pointwise envelope bound $B_{j, m}^{[a, b]}(x) \le (x - a)(b - x)$ for $x \in [a, b]$
when $a < b$. -/
theorem modifiedBernstein_le_dirichletBubble {a b : ℝ} (hab : a < b) (m j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : modifiedBernstein a b m j x ≤ (x - a) * (b - x) := by
  by_cases hj : j ≤ m
  · calc
      modifiedBernstein a b m j x
          ≤ ∑ k ∈ Finset.range (m + 1), modifiedBernstein a b m k x :=
            Finset.single_le_sum (fun k _ ↦ modifiedBernstein_nonneg hab m k hx)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ = (x - a) * (b - x) := by
            simp_rw [modifiedBernstein_eq_bubble_mul_intervalBernstein, ← Finset.mul_sum,
              Polynomial.sum_intervalBernstein, mul_one]
  · rw [modifiedBernstein_of_lt a b (Nat.lt_of_not_ge hj)]
    exact mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)

/-- Zero-locus characterization on $[a, b]$ when $a < b$ and $j \le m$:
$B_{j, m}^{[a, b]}(x) = 0 \iff x = a \lor x = b$. -/
theorem modifiedBernstein_eq_zero_iff_mem_pair {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    modifiedBernstein a b m j x = 0 ↔ x = a ∨ x = b := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    have hxIoo : x ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2 hne.2⟩
    exact (modifiedBernstein_pos hab hj hxIoo).ne' h0
  · rintro (rfl | rfl) <;> simp

/-- Weighted partition identity summing `modifiedBernstein a b m j x` over $0 \le j \le m$. -/
theorem sum_modifiedBernstein (a b : ℝ) (m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (m + 1), modifiedBernstein a b m j x = (x - a) * (b - x) := by
  simp_rw [modifiedBernstein_eq_bubble_mul_intervalBernstein, ← Finset.mul_sum,
    Polynomial.sum_intervalBernstein, mul_one]

/-- Finite-index form of the weighted partition identity for `modifiedBernstein`. -/
theorem sum_modifiedBernstein_fin (a b : ℝ) (m : ℕ) (x : ℝ) :
    ∑ j : Fin (m + 1), modifiedBernstein a b m j x = (x - a) * (b - x) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ modifiedBernstein a b m j x), sum_modifiedBernstein]

/-- Global continuity of `modifiedBernstein a b m j` on $\mathbb{R}$. -/
theorem continuous_modifiedBernstein (a b : ℝ) (m j : ℕ) :
    Continuous (modifiedBernstein a b m j) := by
  rw [show modifiedBernstein a b m j = fun x ↦ (modifiedBernsteinPoly a b m j).eval x from
    _root_.funext (modifiedBernstein_def a b m j)]
  exact (modifiedBernsteinPoly a b m j).continuous

/-- Continuity of `modifiedBernstein a b m j` on any subset $s \subseteq \mathbb{R}$. -/
theorem continuousOn_modifiedBernstein (a b : ℝ) (m j : ℕ) (s : Set ℝ) :
    ContinuousOn (modifiedBernstein a b m j) s :=
  (continuous_modifiedBernstein a b m j).continuousOn

/-- Infinite differentiability (`ContDiff ℝ n`) of `modifiedBernstein a b m j`. -/
theorem contDiff_modifiedBernstein (a b : ℝ) (m j : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (modifiedBernstein a b m j) := by
  rw [show modifiedBernstein a b m j = fun x ↦ (modifiedBernsteinPoly a b m j).aeval x from
    _root_.funext fun x ↦ by rw [modifiedBernstein_def, Polynomial.coe_aeval_eq_eval]]
  exact (modifiedBernsteinPoly a b m j).contDiff_aeval (𝕜 := ℝ) n

/-- Differentiability (`HasDerivAt`) of `modifiedBernstein a b m j` with derivative given by the
algebraic polynomial derivative. -/
theorem hasDerivAt_modifiedBernstein (a b : ℝ) (m j : ℕ) (x : ℝ) :
    HasDerivAt (modifiedBernstein a b m j)
      ((modifiedBernsteinPoly a b m j).derivative.eval x) x := by
  rw [show modifiedBernstein a b m j = fun y ↦ (modifiedBernsteinPoly a b m j).eval y from
    _root_.funext (modifiedBernstein_def a b m j)]
  exact (modifiedBernsteinPoly a b m j).hasDerivAt x

/-- Pointwise equality between `deriv (modifiedBernstein a b m j) x` and the evaluated algebraic
derivative. -/
theorem deriv_modifiedBernstein_eq_eval_derivative (a b : ℝ) (m j : ℕ) (x : ℝ) :
    deriv (modifiedBernstein a b m j) x = (modifiedBernsteinPoly a b m j).derivative.eval x :=
  (hasDerivAt_modifiedBernstein a b m j x).deriv

/-- Global continuity of `deriv (modifiedBernstein a b m j)` on $\mathbb{R}$. -/
theorem continuous_deriv_modifiedBernstein (a b : ℝ) (m j : ℕ) :
    Continuous (deriv (modifiedBernstein a b m j)) := by
  rw [show deriv (modifiedBernstein a b m j) =
      fun x ↦ (modifiedBernsteinPoly a b m j).derivative.eval x from
    _root_.funext (deriv_modifiedBernstein_eq_eval_derivative a b m j)]
  exact (modifiedBernsteinPoly a b m j).derivative.continuous

/-- Continuity of `deriv (modifiedBernstein a b m j)` on any subset $s \subseteq \mathbb{R}$. -/
theorem continuousOn_deriv_modifiedBernstein (a b : ℝ) (m j : ℕ) (s : Set ℝ) :
    ContinuousOn (deriv (modifiedBernstein a b m j)) s :=
  (continuous_deriv_modifiedBernstein a b m j).continuousOn

/-- Second-derivative `HasDerivAt` formula for `deriv (modifiedBernstein a b m j)`. -/
theorem hasDerivAt_deriv_modifiedBernstein (a b : ℝ) (m j : ℕ) (x : ℝ) :
    HasDerivAt (deriv (modifiedBernstein a b m j))
      ((modifiedBernsteinPoly a b m j).derivative.derivative.eval x) x := by
  rw [show deriv (modifiedBernstein a b m j) =
      fun y ↦ (modifiedBernsteinPoly a b m j).derivative.eval y from
    _root_.funext (deriv_modifiedBernstein_eq_eval_derivative a b m j)]
  exact (modifiedBernsteinPoly a b m j).derivative.hasDerivAt x

private lemma intervalBernstein_eq_of_ne {a b : ℝ} (hab : a ≠ b) {m ν : ℕ} (hν : ν ≤ m)
    (x : ℝ) :
    Polynomial.intervalBernstein a b m ν x =
      (m.choose ν : ℝ) * (x - a) ^ ν * (b - x) ^ (m - ν) / (b - a) ^ m := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : 1 - (x - a) / (b - a) = (b - x) / (b - a) := by field_simp [hba]; ring
  simp only [Polynomial.intervalBernstein_def, bernsteinPolynomial, eval_mul, eval_natCast,
    eval_pow, eval_sub, eval_one, eval_X, h1, div_pow]
  have hpow : (b - a) ^ ν * (b - a) ^ (m - ν) = (b - a) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hν]
  field_simp [hba]
  rw [← hpow]
  ring

/-- Closed-form derivative of `modifiedBernstein a b m j` when $a \ne b$ and $j \le m$. -/
theorem deriv_modifiedBernstein_eq {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) (x : ℝ) :
    deriv (modifiedBernstein a b m j) x =
      (m.choose j : ℝ) * (x - a) ^ j * (b - x) ^ (m - j) / (b - a) ^ m *
        (((j : ℝ) + 1) * (b - x) - ((m - j : ℕ) + 1 : ℝ) * (x - a)) := by
  have hfn : modifiedBernstein a b m j = fun y ↦
      (m.choose j : ℝ) / (b - a) ^ m * ((y - a) ^ (j + 1) * (b - y) ^ (m - j + 1)) := by
    ext y
    rw [modifiedBernstein_def, modifiedBernsteinPoly_eq_factor hab hj]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    ring
  have hd1 : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (j + 1)) (((j : ℝ) + 1) * (x - a) ^ j) x := by
    have hbase : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
    simpa [Pi.pow_def, Nat.cast_add, Nat.cast_one] using hbase.pow (j + 1)
  have hd2 : HasDerivAt (fun y : ℝ ↦ (b - y) ^ (m - j + 1))
      (-(((m - j : ℕ) + 1 : ℝ) * (b - x) ^ (m - j))) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ b - y) (-1) x :=
      ((hasDerivAt_const x b).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hpow := hsub.pow (m - j + 1)
    simpa [Pi.pow_def, mul_neg, mul_comm, Nat.cast_add, Nat.cast_one] using hpow
  have hmul : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (j + 1) * (b - y) ^ (m - j + 1))
      (((j : ℝ) + 1) * (x - a) ^ j * (b - x) ^ (m - j + 1) +
        (x - a) ^ (j + 1) * (-(((m - j : ℕ) + 1 : ℝ) * (b - x) ^ (m - j)))) x :=
    hd1.mul hd2
  have hderiv := (hmul.const_mul ((m.choose j : ℝ) / (b - a) ^ m)).deriv
  rw [← hfn] at hderiv
  rw [hderiv, pow_succ (b - x), pow_succ (x - a)]
  ring

/-- Forward-difference Bernstein representation of `deriv (modifiedBernstein a b m j) x` when
$a \ne b$ and $j \le m$. -/
theorem deriv_modifiedBernstein_eq_intervalBernstein_sub {a b : ℝ} (hab : a ≠ b) {m j : ℕ}
    (hj : j ≤ m) (x : ℝ) :
    deriv (modifiedBernstein a b m j) x =
      (b - a) * (((j : ℝ) + 1) * ((m - j : ℕ) + 1) / ((m : ℝ) + 1)) *
        (Polynomial.intervalBernstein a b (m + 1) j x -
          Polynomial.intervalBernstein a b (m + 1) (j + 1) x) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hc1 : (((j : ℝ) + 1) * (m.choose j : ℝ)) * ((m : ℝ) + 1) =
      (((j : ℝ) + 1) * ((m - j : ℕ) + 1 : ℝ)) * ((m + 1).choose j : ℝ) := by
    have hnat : (m + 1) * ((j + 1) * m.choose j) =
        (j + 1) * (m - j + 1) * (m + 1).choose j := by
      calc
        (m + 1) * ((j + 1) * m.choose j)
            = (j + 1) * (m.choose j * (m + 1)) := by ring
        _ = (j + 1) * ((m + 1).choose j * (m + 1 - j)) := by rw [Nat.choose_mul_succ_eq m j]
        _ = (j + 1) * (m - j + 1) * (m + 1).choose j := by
              rw [show m + 1 - j = m - j + 1 by omega]; ring
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    linarith
  have hc2 : (((m - j : ℕ) + 1 : ℝ) * (m.choose j : ℝ)) * ((m : ℝ) + 1) =
      (((j : ℝ) + 1) * ((m - j : ℕ) + 1 : ℝ)) * ((m + 1).choose (j + 1) : ℝ) := by
    have hnat : (m + 1) * ((m - j + 1) * m.choose j) =
        (j + 1) * (m - j + 1) * (m + 1).choose (j + 1) := by
      calc
        (m + 1) * ((m - j + 1) * m.choose j)
            = (m - j + 1) * ((m + 1) * m.choose j) := by ring
        _ = (m - j + 1) * ((m + 1).choose (j + 1) * (j + 1)) := by
              rw [Nat.add_one_mul_choose_eq m j]
        _ = (j + 1) * (m - j + 1) * (m + 1).choose (j + 1) := by ring
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    linarith
  rw [deriv_modifiedBernstein_eq hab hj,
    intervalBernstein_eq_of_ne hab (Nat.le_succ_of_le hj),
    intervalBernstein_eq_of_ne hab (Nat.succ_le_succ hj),
    show m + 1 - j = m - j + 1 by omega, show m + 1 - (j + 1) = m - j by omega,
    pow_succ (b - x), pow_succ (x - a), pow_succ (b - a)]
  field_simp [hba, hm1]
  have hid1 :
      (m.choose j : ℝ) * (((j : ℝ) + 1) * ((m : ℝ) + 1)) =
        (((j : ℝ) + 1) * ((m - j : ℕ) + 1 : ℝ)) * ((m + 1).choose j : ℝ) := by
    linear_combination hc1
  have hid2 :
      (m.choose j : ℝ) * (((m - j : ℕ) + 1 : ℝ) * ((m : ℝ) + 1)) =
        (((j : ℝ) + 1) * ((m - j : ℕ) + 1 : ℝ)) * ((m + 1).choose (j + 1) : ℝ) := by
    linear_combination hc2
  linear_combination (x - a) ^ j * (b - x) ^ (m - j) * ((b - x) * hid1 - (x - a) * hid2)

/-- Derivative of the weighted partition identity:
$\sum_{j = 0}^m (B_{j, m}^{[a, b]})'(x) = a + b - 2x$. -/
theorem sum_deriv_modifiedBernstein (a b : ℝ) (m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (m + 1), deriv (modifiedBernstein a b m j) x = a + b - 2 * x := by
  have hsum : HasDerivAt
      (fun y ↦ ∑ j ∈ Finset.range (m + 1), modifiedBernstein a b m j y)
      (∑ j ∈ Finset.range (m + 1), deriv (modifiedBernstein a b m j) x) x :=
    HasDerivAt.fun_sum fun j _ ↦
      (deriv_modifiedBernstein_eq_eval_derivative a b m j x).symm ▸
        hasDerivAt_modifiedBernstein a b m j x
  have hfn : (fun y ↦ ∑ j ∈ Finset.range (m + 1), modifiedBernstein a b m j y) =
      fun y ↦ (y - a) * (b - y) := funext (sum_modifiedBernstein a b m)
  have hquad : HasDerivAt (fun y ↦ (y - a) * (b - y)) (a + b - 2 * x) x :=
    (((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_const x b).sub (hasDerivAt_id x))).congr_deriv
      (by dsimp; ring)
  rw [hfn] at hsum
  exact hsum.unique hquad

/-- Left-endpoint derivative `(B_{j, m}^{[a, b]})'(a) = b - a` if $j = 0$ and $0$ if
$1 \le j \le m$, when $a \ne b$ and $j \le m$. -/
theorem deriv_modifiedBernstein_left {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) :
    deriv (modifiedBernstein a b m j) a = if j = 0 then b - a else 0 := by
  rw [deriv_modifiedBernstein_eq hab hj a, sub_self]
  rcases eq_or_ne j 0 with rfl | hj0
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.sub_zero, Nat.cast_zero, zero_add, one_mul, mul_zero, sub_zero]
    field_simp [hba]
  · simp [hj0, zero_pow hj0]

/-- Right-endpoint derivative `(B_{j, m}^{[a, b]})'(b) = -(b - a)` if $j = m$ and $0$ if
$0 \le j \le m - 1$, when $a \ne b$ and $j \le m$. -/
theorem deriv_modifiedBernstein_right {a b : ℝ} (hab : a ≠ b) {m j : ℕ} (hj : j ≤ m) :
    deriv (modifiedBernstein a b m j) b = if j = m then -(b - a) else 0 := by
  rw [deriv_modifiedBernstein_eq hab hj b, sub_self]
  rcases eq_or_ne j m with rfl | hjm
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      mul_one, mul_zero, Nat.cast_zero, zero_add, zero_sub]
    field_simp [hba]
  · have hmj : m - j ≠ 0 := by omega
    simp [hjm, zero_pow hmj]

/-- Unique interior maximizer $x_{j, m}^* = a + \frac{j + 1}{m + 2}(b - a)$ of
$B_{j, m}^{[a, b]}$ on $[a, b]$. -/
noncomputable def modifiedBernsteinPeak (a b : ℝ) (m j : ℕ) : ℝ :=
  a + ((j : ℝ) + 1) / ((m : ℝ) + 2) * (b - a)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.modifiedBernsteinPeak`. -/
lemma modifiedBernsteinPeak_def (a b : ℝ) (m j : ℕ) :
    modifiedBernsteinPeak a b m j = a + ((j : ℝ) + 1) / ((m : ℝ) + 2) * (b - a) := by
  rfl

/-- When $a < b$ and $j \le m$, the peak `modifiedBernsteinPeak a b m j` lies in $(a, b)$. -/
theorem modifiedBernsteinPeak_mem_Ioo {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j ≤ m) :
    modifiedBernsteinPeak a b m j ∈ Set.Ioo a b := by
  have : 0 < b - a := sub_pos.mpr hab
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hlt : ((j : ℝ) + 1) / ((m : ℝ) + 2) < 1 :=
    (div_lt_one hm2).mpr (by exact_mod_cast (by omega : j + 1 < m + 2))
  have hpos : 0 < ((j : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
  rw [modifiedBernsteinPeak_def]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma linear_factor_eq_mul_peak_sub {a b : ℝ} {m j : ℕ} (hj : j ≤ m) (x : ℝ) :
    ((j : ℝ) + 1) * (b - x) - ((m - j : ℕ) + 1 : ℝ) * (x - a) =
      ((m : ℝ) + 2) * (modifiedBernsteinPeak a b m j - x) := by
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hj
  rw [modifiedBernsteinPeak_def, hmj]
  field_simp [hm2]
  ring

/-- Strict monotonicity of `modifiedBernstein a b m j` on
$[a, \mathrm{modifiedBernsteinPeak}\;a\;b\;m\;j]$ when $a < b$ and $j \le m$. -/
theorem strictMonoOn_modifiedBernstein_Icc_peak {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j ≤ m) :
    StrictMonoOn (modifiedBernstein a b m j) (Set.Icc a (modifiedBernsteinPeak a b m j)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_modifiedBernstein a b m j _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hpeak := modifiedBernsteinPeak_mem_Ioo hab hj
  have hxIoo : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans hpeak.2⟩
  rw [deriv_modifiedBernstein_eq hab.ne hj, linear_factor_eq_mul_peak_sub hj]
  have hch : (0 : ℝ) < m.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hxa : 0 < x - a := sub_pos.mpr hxIoo.1
  have hbx : 0 < b - x := sub_pos.mpr hxIoo.2
  have : 0 < b - a := sub_pos.mpr hab
  have hpx : 0 < modifiedBernsteinPeak a b m j - x := sub_pos.mpr hx.2
  positivity

/-- Strict antitonicity of `modifiedBernstein a b m j` on
$[\mathrm{modifiedBernsteinPeak}\;a\;b\;m\;j, b]$ when $a < b$ and $j \le m$. -/
theorem strictAntiOn_modifiedBernstein_Icc_peak {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j ≤ m) :
    StrictAntiOn (modifiedBernstein a b m j) (Set.Icc (modifiedBernsteinPeak a b m j) b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuousOn_modifiedBernstein a b m j _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hpeak := modifiedBernsteinPeak_mem_Ioo hab hj
  have hxIoo : x ∈ Set.Ioo a b := ⟨hpeak.1.trans hx.1, hx.2⟩
  rw [deriv_modifiedBernstein_eq hab.ne hj, linear_factor_eq_mul_peak_sub hj]
  have hch : (0 : ℝ) < m.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hxa : 0 < x - a := sub_pos.mpr hxIoo.1
  have hbx : 0 < b - x := sub_pos.mpr hxIoo.2
  have : 0 < b - a := sub_pos.mpr hab
  have hxp : ((m : ℝ) + 2) * (modifiedBernsteinPeak a b m j - x) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx.1)
  exact mul_neg_of_pos_of_neg (by positivity) hxp

/-- Unique global maximizer property on $[a, b]$: for $a < b$, $j \le m$, and
$x \in [a, b] \setminus \{x_{j, m}^*\}$,
$B_{j, m}^{[a, b]}(x) < B_{j, m}^{[a, b]}(x_{j, m}^*)$. -/
theorem modifiedBernstein_lt_peak {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hxne : x ≠ modifiedBernsteinPeak a b m j) :
    modifiedBernstein a b m j x <
      modifiedBernstein a b m j (modifiedBernsteinPeak a b m j) := by
  have hpeak := modifiedBernsteinPeak_mem_Ioo hab hj
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · exact strictMonoOn_modifiedBernstein_Icc_peak hab hj
      ⟨hx.1, hlt.le⟩ ⟨hpeak.1.le, le_rfl⟩ hlt
  · exact strictAntiOn_modifiedBernstein_Icc_peak hab hj
      ⟨le_rfl, hpeak.2.le⟩ ⟨hgt.le, hx.2⟩ hgt

end ModifiedBernsteinFn

section LinearIndependenceAndSpan

/-- Real linear independence of the standard degree-$m$ Bernstein polynomials
`bernsteinPolynomial ℝ m j` for $j = 0, \dots, m$. -/
theorem bernsteinPolynomial_linearIndependent_real (m : ℕ) :
    LinearIndependent ℝ (fun j : Fin (m + 1) ↦ bernsteinPolynomial ℝ m j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum_d : ∀ (k : ℕ) (s : Finset (Fin (m + 1))) (g : Fin (m + 1) → ℝ[X]),
      derivative^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, derivative^[k] (g i) := by
    intro k s g
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih]
  have hsmul_d : ∀ (k : ℕ) (α : ℝ) (q : ℝ[X]),
      derivative^[k] (α • q) = α • derivative^[k] q := by
    intro k α q
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih]
  have hzero : ∀ d ≤ m + 1, ∀ r : Fin (m + 1), r.val < d → c r = 0 := by
    intro d hd
    induction d with
    | zero => intro r hr; omega
    | succ d ih =>
      intro r hr
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | hEq
      · exact ih (by omega) r hlt
      · have hderiv := congrArg (fun q : ℝ[X] ↦ (derivative^[d] q).eval 0) hc
        have hzero_d : (derivative^[d] (0 : ℝ[X])).eval 0 = 0 := by
          induction d with
          | zero => simp
          | succ _ _ => simp [Function.iterate_succ_apply']
        rw [hsum_d, eval_finsetSum, hzero_d,
          Finset.sum_eq_single r
            (fun i _ hi ↦ by
              rw [hsmul_d, eval_smul, smul_eq_mul]
              rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h)) with hlt_i | hgt_i
              · rw [ih (by omega) i (by omega), zero_mul]
              · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ m (by omega),
                  mul_zero])
            (fun h ↦ absurd (Finset.mem_univ r) h),
          hsmul_d, eval_smul, smul_eq_mul, hEq] at hderiv
        exact (mul_eq_zero.mp hderiv).resolve_right
          (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ m d (by omega))
  exact fun r ↦ hzero (m + 1) le_rfl r r.isLt

private lemma comp_affine_left_inv {a b : ℝ} (hab : a ≠ b) :
    (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)).comp
        (Polynomial.C (b - a) * Polynomial.X + Polynomial.C a) =
      Polynomial.X := by
  simp only [mul_comp, sub_comp, C_comp, X_comp, add_sub_cancel_right]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), C_1, one_mul]

private lemma comp_affine_right_inv {a b : ℝ} (hab : a ≠ b) :
    (Polynomial.C (b - a) * Polynomial.X + Polynomial.C a).comp
        (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)) =
      Polynomial.X := by
  simp only [add_comp, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hab.symm), C_1, one_mul,
    sub_add_cancel]

/-- Linear independence of `modifiedBernsteinPoly a b m j` ($0 \le j \le m$) in $\mathbb{R}[X]$
whenever $a \ne b$. -/
theorem linearIndependent_modifiedBernsteinPoly {a b : ℝ} (hab : a ≠ b) (m : ℕ) :
    LinearIndependent ℝ (fun j : Fin (m + 1) ↦ modifiedBernsteinPoly a b m j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let L : ℝ[X] := Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)
  let L_inv : ℝ[X] := Polynomial.C (b - a) * Polynomial.X + Polynomial.C a
  have hfact :
      dirichletBubble a b * ∑ j : Fin (m + 1), c j • (bernsteinPolynomial ℝ m j).comp L = 0 := by
    rw [Finset.mul_sum]
    convert hc using 2 with j _
    rw [modifiedBernsteinPoly_def, smul_eq_C_mul, smul_eq_C_mul, mul_left_comm]
  have hsumL : ∑ j : Fin (m + 1), c j • (bernsteinPolynomial ℝ m j).comp L = 0 :=
    (mul_eq_zero.mp hfact).resolve_left (dirichletBubble_ne_zero a b)
  have hsumB := congrArg (fun p : ℝ[X] ↦ p.comp L_inv) hsumL
  rw [zero_comp, Polynomial.sum_comp] at hsumB
  have hrew :
      ∑ j : Fin (m + 1), (c j • (bernsteinPolynomial ℝ m j).comp L).comp L_inv =
        ∑ j : Fin (m + 1), c j • bernsteinPolynomial ℝ m j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_C_mul, mul_comp, C_comp, comp_assoc, comp_affine_left_inv hab, comp_X,
      smul_eq_C_mul]
  rw [hrew] at hsumB
  exact (Fintype.linearIndependent_iff.mp (bernsteinPolynomial_linearIndependent_real m)) c hsumB

/-- Linear independence of the algebraic derivatives `(modifiedBernsteinPoly a b m j).derivative`
($0 \le j \le m$) in $\mathbb{R}[X]$ whenever $a \ne b$. -/
theorem linearIndependent_derivative_modifiedBernsteinPoly {a b : ℝ} (hab : a ≠ b) (m : ℕ) :
    LinearIndependent ℝ (fun j : Fin (m + 1) ↦ (modifiedBernsteinPoly a b m j).derivative) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : ℝ[X] := ∑ j : Fin (m + 1), c j • modifiedBernsteinPoly a b m j
  have hp_deriv : p.derivative = 0 := by
    simpa [p, derivative_sum, smul_eq_C_mul, derivative_C_mul] using hc
  have hp_C : p = Polynomial.C (p.coeff 0) := eq_C_of_derivative_eq_zero hp_deriv
  have hpa : p.eval a = 0 := by
    simp [p, eval_finsetSum, eval_smul, modifiedBernsteinPoly_eval_left]
  have hc0 : p.coeff 0 = 0 := by
    have he := congrArg (eval a) hp_C
    rw [hpa, eval_C] at he
    exact he.symm
  have hp0 : p = 0 := by rw [hp_C, hc0, C_0]
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_modifiedBernsteinPoly hab m)) c hp0

private lemma eq_zero_of_eval_eq_zero_on_Icc {a b : ℝ} (hab : a < b) {p : Polynomial ℝ}
    (hp : ∀ x ∈ Set.Icc a b, p.eval x = 0) : p = 0 := by
  by_contra hp0
  obtain ⟨x, hxIcc, hxnot⟩ := (Set.Icc_infinite hab).exists_notMem_finset p.roots.toFinset
  have hxroot : x ∈ p.roots := (mem_roots hp0).mpr (hp x hxIcc)
  exact hxnot (Multiset.mem_toFinset.mpr hxroot)

/-- Linear independence of the functions `modifiedBernstein a b m j` restricted to $[a, b]$ when
$a < b$. -/
theorem linearIndependent_modifiedBernstein_Icc {a b : ℝ} (hab : a < b) (m : ℕ) :
    LinearIndependent ℝ
      (fun (j : Fin (m + 1)) (x : Set.Icc a b) ↦ modifiedBernstein a b m j x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : ℝ[X] := ∑ j : Fin (m + 1), c j • modifiedBernsteinPoly a b m j
  have hp : p = 0 := by
    refine eq_zero_of_eval_eq_zero_on_Icc hab fun x hx ↦ ?_
    have hev := congrFun hc ⟨x, hx⟩
    simpa [p, eval_finsetSum, eval_smul, smul_eq_mul, modifiedBernstein_def] using hev
  exact (Fintype.linearIndependent_iff.mp
    (linearIndependent_modifiedBernsteinPoly hab.ne m)) c hp

/-- Linear independence of the derivatives `deriv (modifiedBernstein a b m j)` restricted to
$[a, b]$ when $a < b$. -/
theorem linearIndependent_deriv_modifiedBernstein_Icc {a b : ℝ} (hab : a < b) (m : ℕ) :
    LinearIndependent ℝ
      (fun (j : Fin (m + 1)) (x : Set.Icc a b) ↦ deriv (modifiedBernstein a b m j) x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let q : ℝ[X] := ∑ j : Fin (m + 1), c j • (modifiedBernsteinPoly a b m j).derivative
  have hq : q = 0 := by
    refine eq_zero_of_eval_eq_zero_on_Icc hab fun x hx ↦ ?_
    have hev := congrFun hc ⟨x, hx⟩
    simpa [q, eval_finsetSum, eval_smul, smul_eq_mul,
      deriv_modifiedBernstein_eq_eval_derivative] using hev
  exact (Fintype.linearIndependent_iff.mp
    (linearIndependent_derivative_modifiedBernsteinPoly hab.ne m)) c hq

private lemma mem_span_bernsteinPolynomial_of_natDegree_le (m : ℕ) {r : Polynomial ℝ}
    (hr : r.natDegree ≤ m) :
    r ∈ Submodule.span ℝ (Set.range (fun j : Fin (m + 1) ↦ bernsteinPolynomial ℝ m j)) := by
  have hX_pow : ∀ k ≤ m,
      (Polynomial.X ^ k : ℝ[X]) ∈
        Submodule.span ℝ (Set.range (fun j : Fin (m + 1) ↦ bernsteinPolynomial ℝ m j)) := by
    intro k hk
    have hpow : (Polynomial.X ^ k : ℝ[X]) =
        ∑ i ∈ Finset.range (m - k + 1),
          (((m - k).choose i : ℝ) / (m.choose (k + i) : ℝ)) •
            bernsteinPolynomial ℝ m (k + i) := by
      have h1 : (Polynomial.X ^ k : ℝ[X]) =
          Polynomial.X ^ k * (Polynomial.X + (1 - Polynomial.X)) ^ (m - k) := by
        simp
      rw [h1, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hki_le : k + i ≤ m := by omega
      have hchoose_ne : (m.choose (k + i) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hki_le).ne'
      rw [bernsteinPolynomial, smul_eq_C_mul, div_eq_mul_inv, show m - (k + i) = m - k - i by omega,
        ← map_natCast Polynomial.C (m.choose (k + i)),
        ← map_natCast Polynomial.C ((m - k).choose i)]
      have hcoeff :
          Polynomial.C (((m - k).choose i : ℝ) * (m.choose (k + i) : ℝ)⁻¹) *
              Polynomial.C (m.choose (k + i) : ℝ) =
            Polynomial.C ((m - k).choose i : ℝ) := by
        rw [← C_mul, mul_assoc, inv_mul_cancel₀ hchoose_ne, mul_one]
      calc
        Polynomial.X ^ k *
            (Polynomial.X ^ i * (1 - Polynomial.X) ^ (m - k - i) *
              Polynomial.C ((m - k).choose i : ℝ))
            = Polynomial.C ((m - k).choose i : ℝ) *
                (Polynomial.X ^ k * Polynomial.X ^ i) * (1 - Polynomial.X) ^ (m - k - i) := by
              ring
        _ = (Polynomial.C (((m - k).choose i : ℝ) * (m.choose (k + i) : ℝ)⁻¹) *
              Polynomial.C (m.choose (k + i) : ℝ)) *
                Polynomial.X ^ (k + i) * (1 - Polynomial.X) ^ (m - k - i) := by
              rw [hcoeff, pow_add]
        _ = _ := by ring
    rw [hpow]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    have hi_lt : k + i < m + 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact Submodule.subset_span ⟨⟨k + i, hi_lt⟩, rfl⟩
  rw [r.as_sum_range' (m + 1) (Nat.lt_succ_of_le hr)]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (hX_pow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Exact characterization of the span of `modifiedBernsteinPoly a b m j` ($0 \le j \le m$) when
$a \ne b$: a polynomial lies in the span iff its degree is at most $m + 2$ and it vanishes at both
endpoints $a$ and $b$. -/
theorem mem_span_modifiedBernsteinPoly_iff {a b : ℝ} (hab : a ≠ b) (m : ℕ) (p : Polynomial ℝ) :
    p ∈ Submodule.span ℝ (Set.range (fun j : Fin (m + 1) ↦ modifiedBernsteinPoly a b m j)) ↔
      p.natDegree ≤ m + 2 ∧ p.eval a = 0 ∧ p.eval b = 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩
      exact ⟨natDegree_modifiedBernsteinPoly_le a b m j,
        modifiedBernsteinPoly_eval_left a b m j, modifiedBernsteinPoly_eval_right a b m j⟩
    · simp
    · intro x y _ _ hx hy
      exact ⟨(natDegree_add_le x y).trans (max_le hx.1 hy.1), by simp [hx.2.1, hy.2.1],
        by simp [hx.2.2, hy.2.2]⟩
    · intro c x _ hx
      exact ⟨(natDegree_smul_le c x).trans hx.1, by simp [hx.2.1], by simp [hx.2.2]⟩
  · rintro ⟨hpdeg, hpa, hpb⟩
    obtain ⟨p₁, hp₁⟩ := dvd_iff_isRoot.mpr hpa
    have hp₁_b : p₁.eval b = 0 := by
      have hev := congrArg (eval b) hp₁
      rw [hpb, eval_mul, eval_sub, eval_X, eval_C] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hab.symm)
    obtain ⟨p₂, hp₂⟩ := dvd_iff_isRoot.mpr hp₁_b
    let q₀ : ℝ[X] := -p₂
    have hp_eq : p = dirichletBubble a b * q₀ := by
      rw [hp₁, hp₂, dirichletBubble_def]
      dsimp [q₀]
      ring
    by_cases hq₀ : q₀ = 0
    · rw [hp_eq, hq₀, mul_zero]
      exact Submodule.zero_mem _
    · have hq₀_deg : q₀.natDegree ≤ m := by
        have hdeg_mul : p.natDegree = (dirichletBubble a b).natDegree + q₀.natDegree := by
          rw [hp_eq]
          exact natDegree_mul (dirichletBubble_ne_zero a b) hq₀
        rw [natDegree_dirichletBubble] at hdeg_mul
        omega
      let L : ℝ[X] := Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)
      let L_inv : ℝ[X] := Polynomial.C (b - a) * Polynomial.X + Polynomial.C a
      let r : ℝ[X] := q₀.comp L_inv
      have hr_deg : r.natDegree ≤ m := by
        have hL_inv_deg : L_inv.natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans
            (max_le (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le))
              (by rw [natDegree_C]; exact zero_le_one))
        exact natDegree_comp_le.trans (by nlinarith)
      obtain ⟨c, hc⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℝ).mp
          (mem_span_bernsteinPolynomial_of_natDegree_le m hr_deg)
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, ?_⟩
      have hr_comp : r.comp L = q₀ := by
        dsimp [r]
        rw [comp_assoc, comp_affine_right_inv hab, comp_X]
      have hc_comp := congrArg (fun u : ℝ[X] ↦ dirichletBubble a b * u.comp L) hc
      rw [hr_comp, ← hp_eq, Polynomial.sum_comp, Finset.mul_sum] at hc_comp
      rw [← hc_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, mul_comp, C_comp, modifiedBernsteinPoly_def]
      ring

/-- Exact dimension $\dim_{\mathbb{R}} \mathcal{P}_{m + 2, 0}([a, b]) = m + 1$ of the modified
Bernstein polynomial span when $a \ne b$. -/
theorem finrank_span_modifiedBernsteinPoly {a b : ℝ} (hab : a ≠ b) (m : ℕ) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun j : Fin (m + 1) ↦ modifiedBernsteinPoly a b m j))) =
      m + 1 := by
  simpa using finrank_span_eq_card (linearIndependent_modifiedBernsteinPoly hab m)

/-- Characterization of the boundary-shifted affine span
$\theta_0 + \mathrm{span}_{\mathbb{R}}\{B_{0, m}^{[a, b]}, \dots, B_{m, m}^{[a, b]}\}$
when $a \ne b$: a polynomial $p \in \mathbb{R}[X]$ belongs to the shifted span iff
$\deg p \le m + 2$ and $p(a) = p(b) = \theta_0$. -/
theorem exists_sum_modifiedBernsteinPoly_eq_sub_C_iff {a b : ℝ} (hab : a ≠ b) (m : ℕ)
    (θ₀ : ℝ) (p : Polynomial ℝ) :
    (∃ c : Fin (m + 1) → ℝ,
        p = Polynomial.C θ₀ + ∑ j : Fin (m + 1), c j • modifiedBernsteinPoly a b m j) ↔
      p.natDegree ≤ m + 2 ∧ p.eval a = θ₀ ∧ p.eval b = θ₀ := by
  have hsub_iff :
      (∃ c : Fin (m + 1) → ℝ,
          p = Polynomial.C θ₀ + ∑ j : Fin (m + 1), c j • modifiedBernsteinPoly a b m j) ↔
        p - Polynomial.C θ₀ ∈
          Submodule.span ℝ (Set.range (fun j : Fin (m + 1) ↦ modifiedBernsteinPoly a b m j)) := by
    rw [Submodule.mem_span_range_iff_exists_fun ℝ]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [hc, add_sub_cancel_left]⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by calc
        p = Polynomial.C θ₀ + (p - Polynomial.C θ₀) := by ring
        _ = _ := by rw [← hc]⟩
  rw [hsub_iff, mem_span_modifiedBernsteinPoly_iff hab m]
  have hdeg : (p - Polynomial.C θ₀).natDegree ≤ m + 2 ↔ p.natDegree ≤ m + 2 := by
    constructor
    · intro h
      have hp : p = (p - Polynomial.C θ₀) + Polynomial.C θ₀ := by ring
      rw [hp]
      exact (natDegree_add_le _ _).trans (max_le h (by simp))
    · intro h
      exact (natDegree_sub_le _ _).trans (max_le h (by simp))
  rw [hdeg]
  simp [sub_eq_zero]

end LinearIndependenceAndSpan

section Witnesses

/-- Concrete unit-interval witness $B_{0, 0}(x) = x(1 - x)$ on $[0, 1]$. -/
theorem modifiedBernstein_zero_zero_unit (x : ℝ) :
    modifiedBernstein 0 1 0 0 x = x * (1 - x) := by
  rw [modifiedBernstein_apply zero_lt_one le_rfl]
  norm_num

/-- Concrete unit-interval witness $B_{0, 1}(x) = x(1 - x)^2$ on $[0, 1]$. -/
theorem modifiedBernstein_one_zero_unit (x : ℝ) :
    modifiedBernstein 0 1 1 0 x = x * (1 - x) ^ 2 := by
  rw [modifiedBernstein_apply zero_lt_one (Nat.zero_le 1)]
  norm_num
  ring

/-- Concrete unit-interval witness $B_{1, 1}(x) = x^2(1 - x)$ on $[0, 1]$. -/
theorem modifiedBernstein_one_one_unit (x : ℝ) :
    modifiedBernstein 0 1 1 1 x = x ^ 2 * (1 - x) := by
  rw [modifiedBernstein_apply zero_lt_one le_rfl]
  norm_num
  ring

/-- Degenerate-interval failure of linear independence when $a = b$: on $[a, a] = \{a\}$, every
modified Bernstein basis function vanishes identically. -/
theorem not_linearIndependent_modifiedBernstein_Icc_self (a : ℝ) (m : ℕ) :
    ¬ LinearIndependent ℝ
      (fun (j : Fin (m + 1)) (x : Set.Icc a a) ↦ modifiedBernstein a a m j x.val) := by
  intro h
  have hne : (fun x : Set.Icc a a ↦ modifiedBernstein a a m (0 : Fin (m + 1)) x.val) ≠ 0 :=
    h.ne_zero 0
  apply hne
  ext x
  have hxa : x.val = a := le_antisymm x.property.2 x.property.1
  simp [hxa]

end Witnesses

end PaperLib.NumericalAnalysis
