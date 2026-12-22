module

public import Mathlib.Analysis.SpecialFunctions.Bernstein

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Algebraic Bernstein Polynomial Operators, Quantitative Variance Bounds, and Node Interpolation

This module develops the algebraic Bernstein polynomial operator directly inside the polynomial
ring `ℝ[X]`, derives constructive quantitative Lipschitz and Popoviciu error bounds on `[0, 1]`
from the Bernstein variance identity without compactness arguments, and combines Weierstrass
polynomial density with Lagrange interpolation to obtain simultaneous finite-node interpolation
under positive continuous Carleman error tolerances on `[a, b]`:

- **Algebraic Bernstein operator and exact moments**: bundled `ℝ`-linear map
  `PaperLib.Polynomial.bernsteinOperator` sending `f : ℝ → ℝ` to
  `∑ k : Fin (n + 1), C (f (k / n)) * bernsteinPolynomial ℝ n k`, degree bound `≤ n` in
  `WithBot ℕ`, endpoint interpolation at `0` and `1`, agreement on `[0, 1]` with
  `bernsteinApproximation` for continuous functions, exact reproduction of affine polynomials for
  `n ≠ 0`, and the exact quadratic excess formula
  `bernsteinOperator n (fun x ↦ x ^ 2) = X ^ 2 + C (1 / n) * X * (1 - X)` together with nontrivial
  fixed-point and non-fixed-point witnesses in `ℝ[X]`.
- **Quantitative Bernstein error rates**: Cauchy–Schwarz first absolute central moment bounds
  `≤ √(x (1 - x) / n) ≤ 1 / (2 √n)`, quantitative Lipschitz rates
  `≤ L √(x (1 - x) / n) ≤ L / (2 √n)` (deducing `0 ≤ L` directly from the Lipschitz condition on
  `[0, 1]`), and Popoviciu's convex-subdivision modulus inequalities
  `≤ (1 + x (1 - x) / (n δ ^ 2)) ω ≤ (1 + 1 / (4 n δ ^ 2)) ω` with the universal `(5 / 4) ω`
  specialization at `δ = 1 / √n`.
- **Simultaneous finite-node interpolation and compact Carleman approximation**: for arbitrary
  `a b : ℝ`, any finite node set `S : Finset ℝ` (allowing nodes both inside and outside `[a, b]`),
  `f` continuous on `[a, b]`, and positive continuous tolerance `ε` on `[a, b]`, existence of
  `p : ℝ[X]` satisfying `p.eval s = f s` on `S` and `|p.eval x - f x| < ε x` on `[a, b]`.

## Main declarations

- `PaperLib.Polynomial.bernsteinOperator`, `PaperLib.Polynomial.bernsteinOperator_def`,
  `PaperLib.Polynomial.bernsteinOperator_apply`,
  `PaperLib.Polynomial.bernsteinOperator_zero_degree`,
  `PaperLib.Polynomial.bernsteinOperator_const`, `PaperLib.Polynomial.eval_bernsteinOperator`,
  `PaperLib.Polynomial.eval_zero_bernsteinOperator`,
  `PaperLib.Polynomial.eval_one_bernsteinOperator`: bundled `ℝ`-linear Bernstein polynomial
  operator and evaluation normal forms.
- `PaperLib.Polynomial.degree_bernsteinOperator_le`,
  `PaperLib.Polynomial.toContinuousMapOn_bernsteinOperator_eq_bernsteinApproximation`: degree
  bound in `WithBot ℕ` and continuous-map bridge on `unitInterval`.
- `PaperLib.Polynomial.bernsteinOperator_id`, `PaperLib.Polynomial.bernsteinOperator_affine`,
  `PaperLib.Polynomial.bernsteinOperator_eval_eq_self_of_degree_le_one`,
  `PaperLib.Polynomial.bernsteinOperator_sq`, `PaperLib.Polynomial.bernsteinOperator_sq_ne_X_sq`,
  `PaperLib.Polynomial.exists_degree_eq_one_bernsteinOperator_eval_eq_self`,
  `PaperLib.Polynomial.exists_polynomial_bernsteinOperator_eval_ne_self`: exact affine
  reproduction, quadratic excess identity, and nontrivial polynomial separation witnesses.
- `PaperLib.Polynomial.sum_abs_sub_mul_bernsteinPolynomial_le`,
  `PaperLib.Polynomial.sum_abs_sub_mul_bernsteinPolynomial_le_inv_two_sqrt`,
  `PaperLib.Polynomial.abs_eval_bernsteinOperator_sub_le_of_lipschitz`,
  `PaperLib.Polynomial.abs_eval_bernsteinOperator_sub_le_div_two_sqrt_of_lipschitz`,
  `PaperLib.Polynomial.abs_eval_bernsteinOperator_sub_le_of_modulus`,
  `PaperLib.Polynomial.abs_eval_bernsteinOperator_sub_le_uniform_of_modulus`,
  `PaperLib.Polynomial.abs_eval_bernsteinOperator_sub_le_five_fourths`: quantitative central
  moment, Lipschitz, and Popoviciu error bounds on `[0, 1]`.
- `PaperLib.Polynomial.exists_polynomial_eval_eq_and_abs_sub_lt_of_continuousOn`: simultaneous
  finite-node interpolation and compact Carleman-error polynomial approximation on `[a, b]`.

## References

* Jesse Jääsaari, *On Signs of Fourier Coefficients of Hecke-Maass Cusp Forms on
  $\mathrm{GL}_3$*, arXiv:2204.06261 (2022) (source licensed under CC BY 4.0).
-/

public section

open _root_.Polynomial

namespace PaperLib.Polynomial

section BernsteinOperator

/-- The `ℝ`-linear algebraic Bernstein polynomial operator $B_n : (\mathbb{R} \to \mathbb{R}) \to
\mathbb{R}[X]$ of degree index $n \in \mathbb{N}$, sending $f$ to
$\sum_{k=0}^{n} f(k / n) b_{n, k}(X)$ (with $0 / 0 = 0$ when $n = 0$). -/
noncomputable def bernsteinOperator (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun f := ∑ k : Fin (n + 1), C (f ((k : ℝ) / n)) * bernsteinPolynomial ℝ n k
  map_add' f g := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, ← C_eq_algebraMap, Algebra.smul_def]

/-- Function-level definitional unfolding of `PaperLib.Polynomial.bernsteinOperator`. -/
lemma bernsteinOperator_def (n : ℕ) :
    ⇑(bernsteinOperator n) =
      fun f : ℝ → ℝ ↦
        ∑ k : Fin (n + 1), C (f ((k : ℝ) / n)) * bernsteinPolynomial ℝ n k := by
  rfl

/-- Pointwise polynomial unfolding of `PaperLib.Polynomial.bernsteinOperator n f`. -/
lemma bernsteinOperator_apply (n : ℕ) (f : ℝ → ℝ) :
    bernsteinOperator n f =
      ∑ k : Fin (n + 1), C (f ((k : ℝ) / n)) * bernsteinPolynomial ℝ n k := by
  rfl

/-- At degree index $n = 0$, the Bernstein polynomial operator evaluates to the constant polynomial
$f(0)$. -/
@[simp, grind =]
theorem bernsteinOperator_zero_degree (f : ℝ → ℝ) :
    bernsteinOperator 0 f = C (f 0) := by
  simp [bernsteinOperator_apply, bernsteinPolynomial]

/-- The Bernstein polynomial operator reproduces every constant function $x \mapsto c$ as the
constant polynomial $c \in \mathbb{R}[X]$. -/
@[simp]
theorem bernsteinOperator_const (n : ℕ) (c : ℝ) :
    bernsteinOperator n (fun _ ↦ c) = C c := by
  rw [bernsteinOperator_apply, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bernsteinPolynomial ℝ n k),
    bernsteinPolynomial.sum, mul_one]

/-- Evaluating $B_n(f)$ at $x \in \mathbb{R}$ expands as the weighted sum
$\sum_{k=0}^{n} f(k / n) b_{n, k}(x)$. -/
theorem eval_bernsteinOperator (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (bernsteinOperator n f).eval x =
      ∑ k : Fin (n + 1), f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x := by
  simp [bernsteinOperator_apply, eval_finsetSum]

/-- At the left endpoint $x = 0$, $B_n(f)(0) = f(0)$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem eval_zero_bernsteinOperator (n : ℕ) (f : ℝ → ℝ) :
    (bernsteinOperator n f).eval 0 = f 0 := by
  rw [eval_bernsteinOperator, Fin.sum_univ_succ]
  simp [bernsteinPolynomial.eval_at_0]

/-- At the right endpoint $x = 1$, $B_n(f)(1) = f(1)$ whenever $n \ne 0$. -/
@[simp, grind =]
theorem eval_one_bernsteinOperator {n : ℕ} (hn : n ≠ 0) (f : ℝ → ℝ) :
    (bernsteinOperator n f).eval 1 = f 1 := by
  rw [eval_bernsteinOperator, Fin.sum_univ_castSucc]
  have hzero : (∑ i : Fin n, f ((i.castSucc : ℝ) / n) *
      (bernsteinPolynomial ℝ n i.castSucc).eval 1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp [bernsteinPolynomial.eval_at_1, Fin.val_castSucc, i.isLt.ne]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [hzero, zero_add]
  simp [bernsteinPolynomial.eval_at_1, div_self hn']

private lemma degree_one_sub_X_pow_le (m : ℕ) :
    ((1 - X : ℝ[X]) ^ m).degree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hsub : (1 - X : ℝ[X]).degree ≤ 1 :=
      (degree_sub_le 1 X).trans (by simp)
    refine (degree_mul_le _ _).trans ((add_le_add ih hsub).trans ?_)
    exact_mod_cast le_rfl

private lemma degree_bernsteinPolynomial_le (n k : ℕ) :
    (bernsteinPolynomial ℝ n k).degree ≤ n := by
  by_cases hkn : k ≤ n
  · rw [bernsteinPolynomial]
    have h1 : ((n.choose k : ℝ[X]) * X ^ k).degree ≤ (k : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_
      exact (add_le_add (degree_natCast_le (n.choose k)) (degree_X_pow_le k)).trans (by simp)
    refine (degree_mul_le _ _).trans ((add_le_add h1 (degree_one_sub_X_pow_le (n - k))).trans ?_)
    exact_mod_cast (Nat.add_sub_of_le hkn).le
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hkn), degree_zero]
    exact bot_le

/-- For every $n \in \mathbb{N}$ and $f : \mathbb{R} \to \mathbb{R}$, the polynomial $B_n(f)$ has
degree at most $n$ in $\mathrm{WithBot}\,\mathbb{N}$. -/
theorem degree_bernsteinOperator_le (n : ℕ) (f : ℝ → ℝ) :
    (bernsteinOperator n f).degree ≤ n := by
  rw [bernsteinOperator_apply]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (degree_mul_le _ _).trans ?_
  simpa using add_le_add degree_C_le (degree_bernsteinPolynomial_le n k)

/-- Restricting the algebraic Bernstein polynomial $B_n(f)$ of a function $f$ continuous on
$[0, 1]$ to `unitInterval` agrees with the continuous-map Bernstein approximation
`bernsteinApproximation`. -/
theorem toContinuousMapOn_bernsteinOperator_eq_bernsteinApproximation (n : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    (bernsteinOperator n f).toContinuousMapOn unitInterval =
      bernsteinApproximation n
        ⟨fun x : unitInterval ↦ f x, hf.comp_continuous continuous_subtypeVal Subtype.prop⟩ := by
  ext x
  simp only [toContinuousMapOn, toContinuousMap_apply, eval_bernsteinOperator,
    bernsteinApproximation.apply, ContinuousMap.coe_mk, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]
  rfl

/-- For every $n \ne 0$, the Bernstein polynomial operator reproduces the identity map as the
indeterminate $X \in \mathbb{R}[X]$. -/
theorem bernsteinOperator_id {n : ℕ} (hn : n ≠ 0) :
    bernsteinOperator n id = X := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [bernsteinOperator_apply,
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ C (id ((k : ℝ) / n)) * bernsteinPolynomial ℝ n k)]
  have hterm : ∀ k : ℕ,
      C (id ((k : ℝ) / n)) * bernsteinPolynomial ℝ n k =
        C (n : ℝ)⁻¹ * (k • bernsteinPolynomial ℝ n k) := fun k ↦ by
    rw [id_eq, div_eq_inv_mul, map_mul, nsmul_eq_mul, map_natCast, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum, bernsteinPolynomial.sum_smul, nsmul_eq_mul,
    ← map_natCast C, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn', map_one, one_mul]

/-- For every $n \ne 0$ and $a, c \in \mathbb{R}$, the Bernstein polynomial operator reproduces the
affine function $x \mapsto a x + c$ as $a X + c \in \mathbb{R}[X]$. -/
theorem bernsteinOperator_affine {n : ℕ} (hn : n ≠ 0) (a c : ℝ) :
    bernsteinOperator n (fun x ↦ a * x + c) = C a * X + C c := by
  have hfun : (fun x : ℝ ↦ a * x + c) = a • id + fun _ ↦ c := by
    ext x
    simp [smul_eq_mul]
  rw [hfun, map_add, map_smul, bernsteinOperator_id hn, bernsteinOperator_const,
    Algebra.smul_def, ← C_eq_algebraMap]

/-- Every polynomial $p \in \mathbb{R}[X]$ of degree $\mathrm{deg}(p) \le 1$ is a fixed point of
$p \mapsto B_n(x \mapsto p(x))$ whenever $n \ne 0$. -/
theorem bernsteinOperator_eval_eq_self_of_degree_le_one {n : ℕ} (hn : n ≠ 0) {p : ℝ[X]}
    (hp : p.degree ≤ 1) :
    bernsteinOperator n (fun x ↦ p.eval x) = p := by
  have hp' := eq_X_add_C_of_degree_le_one hp
  conv_lhs => rw [hp']
  simpa [eval_add, eval_mul, eval_C, eval_X] using
    (bernsteinOperator_affine hn (p.coeff 1) (p.coeff 0)).trans hp'.symm

/-- Exact second-moment identity for the Bernstein polynomial operator: for every $n \ne 0$,
$B_n(x \mapsto x^2) = X^2 + \frac{1}{n} X (1 - X)$ in $\mathbb{R}[X]$. -/
theorem bernsteinOperator_sq {n : ℕ} (hn : n ≠ 0) :
    bernsteinOperator n (fun x ↦ x ^ 2) =
      X ^ 2 + C (1 / (n : ℝ)) * X * (1 - X) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m =>
    rw [bernsteinOperator_apply,
      Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦
          C (((k : ℝ) / (m + 1 : ℕ)) ^ 2) * bernsteinPolynomial ℝ (m + 1) k)]
    have hterm : ∀ k : ℕ,
        C (((k : ℝ) / (m + 1 : ℕ)) ^ 2) * bernsteinPolynomial ℝ (m + 1) k =
          C ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
            ((k * (k - 1)) • bernsteinPolynomial ℝ (m + 1) k +
              k • bernsteinPolynomial ℝ (m + 1) k) := fun k ↦ by
      have hk : k * (k - 1) + k = k ^ 2 := by
        rcases k with _ | k
        · rfl
        · rw [Nat.add_sub_cancel]
          ring
      rw [← add_nsmul, hk, div_pow, div_eq_inv_mul, map_mul, nsmul_eq_mul, Nat.cast_pow,
        ← map_natCast C, map_pow, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, bernsteinPolynomial.sum_mul_smul,
      bernsteinPolynomial.sum_smul, Nat.add_sub_cancel, nsmul_eq_mul, ← map_natCast C,
      mul_add, ← mul_assoc, ← map_mul]
    have hc1 : C (((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) * (((m + 1) * m : ℕ) : ℝ)) =
        1 - C (1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [← C_1, ← C_sub]
      congr 1
      push_cast
      field_simp
      ring
    have hc2 : C (((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) * ((m + 1 : ℕ) : ℝ)) =
        C (1 / ((m + 1 : ℕ) : ℝ)) := by
      congr 1
      push_cast
      field_simp
    rw [hc1, hc2]
    ring

/-- For every $n \ne 0$, the Bernstein polynomial operator does not reproduce the quadratic
monomial $x \mapsto x^2$: $B_n(x \mapsto x^2) \ne X^2$. -/
theorem bernsteinOperator_sq_ne_X_sq {n : ℕ} (hn : n ≠ 0) :
    bernsteinOperator n (fun x ↦ x ^ 2) ≠ X ^ 2 := by
  intro h
  have heval := congrArg (eval (1 / 2 : ℝ)) ((bernsteinOperator_sq hn).symm.trans h)
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub, eval_one] at heval
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpos : (0 : ℝ) < 1 / (n : ℝ) * (1 / 2) * (1 - 1 / 2) := by positivity
  linarith

/-- Non-degenerate positive fixed-point witness in $\mathbb{R}[X]$: for every $n \ne 0$, there
exists a degree-$1$ polynomial $p \in \mathbb{R}[X]$ reproduced by `bernsteinOperator n`. -/
theorem exists_degree_eq_one_bernsteinOperator_eval_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∃ p : ℝ[X], p.degree = 1 ∧ bernsteinOperator n (fun x ↦ p.eval x) = p :=
  ⟨X, degree_X, by simp only [eval_X]; exact bernsteinOperator_id hn⟩

/-- Non-degenerate negative witness in $\mathbb{R}[X]$: for every $n \ne 0$, there exists a
polynomial $p \in \mathbb{R}[X]$ not reproduced by `bernsteinOperator n`. -/
theorem exists_polynomial_bernsteinOperator_eval_ne_self {n : ℕ} (hn : n ≠ 0) :
    ∃ p : ℝ[X], bernsteinOperator n (fun x ↦ p.eval x) ≠ p :=
  ⟨X ^ 2, by simpa [eval_pow, eval_X] using bernsteinOperator_sq_ne_X_sq hn⟩

end BernsteinOperator

section QuantitativeRates

private lemma eval_bernsteinPolynomial_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x :=
  bernstein_nonneg (n := n) (ν := k) (x := ⟨x, hx⟩)

private lemma sum_eval_bernsteinPolynomial (n : ℕ) (x : ℝ) :
    ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (bernsteinPolynomial ℝ n k).eval x),
    ← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

private lemma sum_sq_sub_mul_eval_bernsteinPolynomial {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ∑ k : Fin (n + 1), (x - (k : ℝ) / n) ^ 2 * (bernsteinPolynomial ℝ n k).eval x =
      x * (1 - x) / n :=
  bernstein.variance hn ⟨x, hx⟩

private lemma mul_one_sub_le_one_fourth (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg (2 * x - 1)
  linarith

private lemma node_div_mem_Icc (n : ℕ) (k : Fin (n + 1)) :
    (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
  (bernstein.z k).property

private lemma eval_bernsteinOperator_sub_eq_sum (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (bernsteinOperator n f).eval x - f x =
      ∑ k : Fin (n + 1), (f ((k : ℝ) / n) - f x) * (bernsteinPolynomial ℝ n k).eval x := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← eval_bernsteinOperator, ← Finset.mul_sum,
    sum_eval_bernsteinPolynomial, mul_one]

/-- First absolute central moment bound for Bernstein basis weights: for $n \ne 0$ and
$x \in [0, 1]$,
$\sum_{k=0}^{n} |x - k / n| b_{n, k}(x) \le \sqrt{x (1 - x) / n}$. -/
theorem sum_abs_sub_mul_bernsteinPolynomial_le {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ∑ k : Fin (n + 1), |x - (k : ℝ) / n| * (bernsteinPolynomial ℝ n k).eval x ≤
      Real.sqrt (x * (1 - x) / n) := by
  refine Real.le_sqrt_of_sq_le ?_
  let u : Fin (n + 1) → ℝ :=
    fun k ↦ |x - (k : ℝ) / n| * Real.sqrt ((bernsteinPolynomial ℝ n k).eval x)
  let v : Fin (n + 1) → ℝ := fun k ↦ Real.sqrt ((bernsteinPolynomial ℝ n k).eval x)
  have hrewrite :
      (∑ k : Fin (n + 1), |x - (k : ℝ) / n| * (bernsteinPolynomial ℝ n k).eval x) =
        ∑ k : Fin (n + 1), u k * v k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [u, v]
    rw [mul_assoc, Real.mul_self_sqrt (eval_bernsteinPolynomial_nonneg hx)]
  have hu : ∑ k : Fin (n + 1), u k ^ 2 = x * (1 - x) / n := by
    rw [← sum_sq_sub_mul_eval_bernsteinPolynomial hn hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [u]
    rw [mul_pow, sq_abs, Real.sq_sqrt (eval_bernsteinPolynomial_nonneg hx)]
  have hv : ∑ k : Fin (n + 1), v k ^ 2 = 1 := by
    rw [← sum_eval_bernsteinPolynomial n x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [v]
    exact Real.sq_sqrt (eval_bernsteinPolynomial_nonneg hx)
  calc
    (∑ k : Fin (n + 1), |x - (k : ℝ) / n| * (bernsteinPolynomial ℝ n k).eval x) ^ 2
        = (∑ k : Fin (n + 1), u k * v k) ^ 2 := by rw [hrewrite]
    _ ≤ (∑ k : Fin (n + 1), u k ^ 2) * ∑ k : Fin (n + 1), v k ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    _ = x * (1 - x) / n := by rw [hu, hv, mul_one]

private lemma sqrt_mul_one_sub_div_le {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    Real.sqrt (x * (1 - x) / n) ≤ 1 / (2 * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hrhs_pos : 0 ≤ 1 / (2 * Real.sqrt n) := by positivity
  rw [← Real.sqrt_sq hrhs_pos]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (1 / (2 * Real.sqrt n)) ^ 2 = (1 / 4 : ℝ) / n := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    ring
  rw [hsq]
  exact div_le_div_of_nonneg_right (mul_one_sub_le_one_fourth x) hn_pos.le

/-- Uniform first absolute central moment bound for Bernstein basis weights: for $n \ne 0$ and
$x \in [0, 1]$, $\sum_{k=0}^{n} |x - k / n| b_{n, k}(x) \le \frac{1}{2\sqrt{n}}$. -/
theorem sum_abs_sub_mul_bernsteinPolynomial_le_inv_two_sqrt {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ∑ k : Fin (n + 1), |x - (k : ℝ) / n| * (bernsteinPolynomial ℝ n k).eval x ≤
      1 / (2 * Real.sqrt n) :=
  (sum_abs_sub_mul_bernsteinPolynomial_le hn hx).trans (sqrt_mul_one_sub_div_le hn x)

/-- Pointwise quantitative Lipschitz error bound for the Bernstein polynomial operator: if
$|f(u) - f(v)| \le L |u - v|$ for all $u, v \in [0, 1]$, then for $n \ne 0$ and $x \in [0, 1]$,
$|B_n(f)(x) - f(x)| \le L \sqrt{x (1 - x) / n}$. -/
theorem abs_eval_bernsteinOperator_sub_le_of_lipschitz {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ} {L : ℝ}
    (hL : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f u - f v| ≤ L * |u - v|)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(bernsteinOperator n f).eval x - f x| ≤ L * Real.sqrt (x * (1 - x) / n) := by
  have hL0 : 0 ≤ L := by
    have h01 := hL 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have habs : 0 ≤ |f 0 - f 1| := abs_nonneg _
    norm_num at h01
    linarith
  calc
    |(bernsteinOperator n f).eval x - f x|
        = |∑ k : Fin (n + 1), (f ((k : ℝ) / n) - f x) * (bernsteinPolynomial ℝ n k).eval x| := by
          rw [eval_bernsteinOperator_sub_eq_sum]
    _ ≤ ∑ k : Fin (n + 1), |(f ((k : ℝ) / n) - f x) * (bernsteinPolynomial ℝ n k).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1),
          L * |x - (k : ℝ) / n| * (bernsteinPolynomial ℝ n k).eval x := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hb := eval_bernsteinPolynomial_nonneg (n := n) (k := k) hx
          rw [abs_mul, abs_of_nonneg hb]
          refine mul_le_mul_of_nonneg_right ?_ hb
          simpa [abs_sub_comm] using hL ((k : ℝ) / n) (node_div_mem_Icc n k) x hx
    _ = L * ∑ k : Fin (n + 1), |x - (k : ℝ) / n| * (bernsteinPolynomial ℝ n k).eval x := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
    _ ≤ L * Real.sqrt (x * (1 - x) / n) :=
          mul_le_mul_of_nonneg_left (sum_abs_sub_mul_bernsteinPolynomial_le hn hx) hL0

/-- Uniform quantitative Lipschitz error bound for the Bernstein polynomial operator: if
$|f(u) - f(v)| \le L |u - v|$ for all $u, v \in [0, 1]$, then for $n \ne 0$ and $x \in [0, 1]$,
$|B_n(f)(x) - f(x)| \le \frac{L}{2\sqrt{n}}$. -/
theorem abs_eval_bernsteinOperator_sub_le_div_two_sqrt_of_lipschitz {n : ℕ} (hn : n ≠ 0)
    {f : ℝ → ℝ} {L : ℝ}
    (hL : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f u - f v| ≤ L * |u - v|)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(bernsteinOperator n f).eval x - f x| ≤ L / (2 * Real.sqrt n) := by
  have hL0 : 0 ≤ L := by
    have h01 := hL 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have habs : 0 ≤ |f 0 - f 1| := abs_nonneg _
    norm_num at h01
    linarith
  refine (abs_eval_bernsteinOperator_sub_le_of_lipschitz hn hL hx).trans ?_
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (sqrt_mul_one_sub_div_le hn x) hL0

private lemma abs_sub_le_one_add_sq_div_sq_mul_of_modulus {f : ℝ → ℝ} {δ ω : ℝ} (hδ : 0 < δ)
    (hω : 0 ≤ ω)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ δ → |f u - f v| ≤ ω)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |f u - f v| ≤ (1 + (u - v) ^ 2 / δ ^ 2) * ω := by
  let m : ℕ := ⌊|u - v| / δ⌋₊
  have hm_le : (m : ℝ) ≤ |u - v| / δ := Nat.floor_le (div_nonneg (abs_nonneg _) hδ.le)
  have hm_lt : |u - v| / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (|u - v| / δ)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let t : ℕ → ℝ := fun j ↦ u + ((j : ℝ) / ((m : ℝ) + 1)) * (v - u)
  have ht_mem : ∀ j : ℕ, j ≤ m + 1 → t j ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦ by
    let α : ℝ := (j : ℝ) / ((m : ℝ) + 1)
    have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg j) hm1_pos.le
    have hα1 : α ≤ 1 := by
      refine (div_le_one hm1_pos).mpr ?_
      exact_mod_cast hj
    have hconv : t j = (1 - α) * u + α * v := by
      dsimp [t, α]
      ring
    rw [hconv]
    exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
  have hstep_dist : ∀ j : ℕ, |t (j + 1) - t j| ≤ δ := fun j ↦ by
    have hdiff : t (j + 1) - t j = (v - u) / ((m : ℝ) + 1) := by
      dsimp [t]
      push_cast
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hm1_pos, abs_sub_comm]
    have hlt : |u - v| < δ * ((m : ℝ) + 1) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hm_lt
    exact ((div_lt_iff₀ hm1_pos).mpr hlt).le
  have htel : ∑ j ∈ Finset.range (m + 1), (f (t (j + 1)) - f (t j)) = f v - f u := by
    rw [Finset.sum_range_sub (fun j ↦ f (t j)) (m + 1)]
    have ht0 : t 0 = u := by simp [t]
    have htm : t (m + 1) = v := by
      dsimp [t]
      push_cast
      rw [div_self hm1_pos.ne', one_mul, add_sub_cancel]
    rw [ht0, htm]
  have hsum_le : |f u - f v| ≤ ((m : ℝ) + 1) * ω := by
    rw [abs_sub_comm, ← htel]
    calc
      |∑ j ∈ Finset.range (m + 1), (f (t (j + 1)) - f (t j))|
          ≤ ∑ j ∈ Finset.range (m + 1), |f (t (j + 1)) - f (t j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ω := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' : j < m + 1 := Finset.mem_range.mp hj
            exact hmod (t (j + 1)) (ht_mem (j + 1) hj') (t j) (ht_mem j hj'.le) (hstep_dist j)
      _ = ((m : ℝ) + 1) * ω := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hm_sq : (m : ℝ) ≤ (u - v) ^ 2 / δ ^ 2 := by
    have hm_nat : m ≤ m ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self m
    have hm_cast : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm_nat
    have hpow : (m : ℝ) ^ 2 ≤ (|u - v| / δ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
    refine hm_cast.trans (hpow.trans ?_)
    rw [div_pow, sq_abs]
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (by linarith) hω)

/-- Pointwise Popoviciu modulus-of-continuity inequality for the Bernstein polynomial operator: if
$\delta > 0$, $\omega \ge 0$, and $|f(u) - f(v)| \le \omega$ whenever $u, v \in [0, 1]$ satisfy
$|u - v| \le \delta$, then for $n \ne 0$ and $x \in [0, 1]$,
$|B_n(f)(x) - f(x)| \le \bigl(1 + \frac{x (1 - x)}{n \delta^2}\bigr) \omega$. -/
theorem abs_eval_bernsteinOperator_sub_le_of_modulus {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ} {δ ω : ℝ}
    (hδ : 0 < δ) (hω : 0 ≤ ω)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ δ → |f u - f v| ≤ ω)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(bernsteinOperator n f).eval x - f x| ≤ (1 + x * (1 - x) / (n * δ ^ 2)) * ω := by
  calc
    |(bernsteinOperator n f).eval x - f x|
        = |∑ k : Fin (n + 1), (f ((k : ℝ) / n) - f x) * (bernsteinPolynomial ℝ n k).eval x| := by
          rw [eval_bernsteinOperator_sub_eq_sum]
    _ ≤ ∑ k : Fin (n + 1), |(f ((k : ℝ) / n) - f x) * (bernsteinPolynomial ℝ n k).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1),
          (1 + (x - (k : ℝ) / n) ^ 2 / δ ^ 2) * ω * (bernsteinPolynomial ℝ n k).eval x := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hb := eval_bernsteinPolynomial_nonneg (n := n) (k := k) hx
          rw [abs_mul, abs_of_nonneg hb, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right
            (abs_sub_le_one_add_sq_div_sq_mul_of_modulus hδ hω hmod hx (node_div_mem_Icc n k)) hb
    _ = (1 + x * (1 - x) / (n * δ ^ 2)) * ω := by
          have hsplit : ∀ k : Fin (n + 1),
              (1 + (x - (k : ℝ) / n) ^ 2 / δ ^ 2) * ω * (bernsteinPolynomial ℝ n k).eval x =
                ω * (bernsteinPolynomial ℝ n k).eval x +
                  ω / δ ^ 2 * ((x - (k : ℝ) / n) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) :=
            fun k ↦ by ring
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_eval_bernsteinPolynomial, sum_sq_sub_mul_eval_bernsteinPolynomial hn hx]
          ring

/-- Uniform Popoviciu modulus-of-continuity inequality for the Bernstein polynomial operator:
under the hypotheses of `abs_eval_bernsteinOperator_sub_le_of_modulus`,
$|B_n(f)(x) - f(x)| \le \bigl(1 + \frac{1}{4 n \delta^2}\bigr) \omega$ for all $x \in [0, 1]$. -/
theorem abs_eval_bernsteinOperator_sub_le_uniform_of_modulus {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ}
    {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 ≤ ω)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ δ → |f u - f v| ≤ ω)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(bernsteinOperator n f).eval x - f x| ≤ (1 + 1 / (4 * n * δ ^ 2)) * ω := by
  refine (abs_eval_bernsteinOperator_sub_le_of_modulus hn hδ hω hmod hx).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hω
  have hdenom : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
  have hdiv : x * (1 - x) / (n * δ ^ 2) ≤ (1 / 4 : ℝ) / (n * δ ^ 2) :=
    div_le_div_of_nonneg_right (mul_one_sub_le_one_fourth x) hdenom
  have heq : (1 / 4 : ℝ) / (n * δ ^ 2) = 1 / (4 * n * δ ^ 2) := by ring
  linarith

/-- Popoviciu's universal $\frac{5}{4}$ modulus bound: if $n \ne 0$, $\omega \ge 0$, and
$|f(u) - f(v)| \le \omega$ whenever $u, v \in [0, 1]$ satisfy $|u - v| \le 1 / \sqrt{n}$, then
$|B_n(f)(x) - f(x)| \le \frac{5}{4} \omega$ for every $x \in [0, 1]$. -/
theorem abs_eval_bernsteinOperator_sub_le_five_fourths {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ} {ω : ℝ}
    (hω : 0 ≤ ω)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| ≤ 1 / Real.sqrt n → |f u - f v| ≤ ω)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(bernsteinOperator n f).eval x - f x| ≤ (5 / 4 : ℝ) * ω := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hδ : 0 < 1 / Real.sqrt n := by positivity
  refine (abs_eval_bernsteinOperator_sub_le_uniform_of_modulus hn hδ hω hmod hx).trans ?_
  have hconst : (1 + 1 / (4 * (n : ℝ) * (1 / Real.sqrt n) ^ 2)) = (5 / 4 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    field_simp
    norm_num
  rw [hconst]

end QuantitativeRates

section SimultaneousInterpolation

/-- Simultaneous finite-node Lagrange interpolation and compact Carleman-error polynomial
approximation: for any $a, b \in \mathbb{R}$, any finite node set $S \subset \mathbb{R}$, any
$f : \mathbb{R} \to \mathbb{R}$ continuous on $[a, b]$, and any continuous positive tolerance
$\varepsilon : \mathbb{R} \to \mathbb{R}$ with $\varepsilon(x) > 0$ on $[a, b]$, there exists an
algebraic polynomial $p \in \mathbb{R}[X]$ such that $p(s) = f(s)$ for all $s \in S$ and
$|p(x) - f(x)| < \varepsilon(x)$ for all $x \in [a, b]$. -/
theorem exists_polynomial_eval_eq_and_abs_sub_lt_of_continuousOn (a b : ℝ) {f ε : ℝ → ℝ}
    (S : Finset ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (hεc : ContinuousOn ε (Set.Icc a b)) (hεp : ∀ x ∈ Set.Icc a b, 0 < ε x) :
    ∃ p : ℝ[X], (∀ s ∈ S, p.eval s = f s) ∧ (∀ x ∈ Set.Icc a b, |p.eval x - f x| < ε x) := by
  classical
  by_cases hab : a ≤ b
  · let S₁ : Finset ℝ := S.filter (· ∈ Set.Icc a b)
    let S₂ : Finset ℝ := S.filter (· ∉ Set.Icc a b)
    let L₂ : ℝ[X] := Lagrange.interpolate S₂ id f
    let Q : ℝ[X] := ∏ u ∈ S₂, (X - C u)
    have hQ_zero : ∀ u ∈ S₂, Q.eval u = 0 := fun u hu ↦ by
      rw [eval_prod]
      exact Finset.prod_eq_zero hu (by simp)
    have hQ_ne : ∀ x ∈ Set.Icc a b, Q.eval x ≠ 0 := fun x hx ↦ by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro u hu
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      rintro rfl
      exact (Finset.mem_filter.mp hu).2 hx
    let g : ℝ → ℝ := fun x ↦ (f x - L₂.eval x) / Q.eval x
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      (hf.sub L₂.continuous.continuousOn).div Q.continuous.continuousOn hQ_ne
    let ε_scaled : ℝ → ℝ := fun x ↦ ε x / |Q.eval x|
    have hε_scaled_cont : ContinuousOn ε_scaled (Set.Icc a b) :=
      hεc.div (continuous_abs.comp Q.continuous).continuousOn
        (fun x hx ↦ abs_ne_zero.mpr (hQ_ne x hx))
    obtain ⟨x₀, hx₀, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hε_scaled_cont
    let η : ℝ := ε_scaled x₀
    have hη_pos : 0 < η := div_pos (hεp x₀ hx₀) (abs_pos.mpr (hQ_ne x₀ hx₀))
    let Λ : ℝ → ℝ := fun x ↦ ∑ s ∈ S₁, |(Lagrange.basis S₁ id s).eval x|
    have hΛ_cont : Continuous Λ := by
      dsimp [Λ]
      fun_prop
    obtain ⟨x₁, _, hx₁_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hΛ_cont.continuousOn
    let K : ℝ := Λ x₁
    have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1K_pos : 0 < 1 + K := by linarith
    let δ : ℝ := η / (1 + K)
    have hδ_pos : 0 < δ := div_pos hη_pos h1K_pos
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b g hg_cont δ hδ_pos
    let p_int : ℝ[X] := q + Lagrange.interpolate S₁ id (fun s ↦ g s - q.eval s)
    let p : ℝ[X] := L₂ + Q * p_int
    refine ⟨p, fun s hs ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hs_mem : s ∈ Set.Icc a b
      · have hs₁ : s ∈ S₁ := Finset.mem_filter.mpr ⟨hs, hs_mem⟩
        have hp_int : p_int.eval s = g s := by
          simp only [p_int, eval_add]
          have hinterp :
              (Lagrange.interpolate S₁ id (fun t ↦ g t - q.eval t)).eval s = g s - q.eval s :=
            Lagrange.eval_interpolate_at_node (fun t ↦ g t - q.eval t) (Set.injOn_id _) hs₁
          rw [hinterp, add_sub_cancel]
        simp only [p, eval_add, eval_mul, hp_int, g]
        rw [mul_div_cancel₀ _ (hQ_ne s hs_mem), add_sub_cancel]
      · have hs₂ : s ∈ S₂ := Finset.mem_filter.mpr ⟨hs, hs_mem⟩
        have hL₂_eval : L₂.eval s = f s :=
          Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hs₂
        simp [p, hL₂_eval, hQ_zero s hs₂]
    · have hQ_pos : 0 < |Q.eval x| := abs_pos.mpr (hQ_ne x hx)
      have hdiff_eq : p.eval x - f x = Q.eval x * (p_int.eval x - g x) := by
        simp only [p, eval_add, eval_mul, g]
        have hcancel : Q.eval x * ((f x - L₂.eval x) / Q.eval x) = f x - L₂.eval x :=
          mul_div_cancel₀ _ (hQ_ne x hx)
        linarith
      have hcorr_le :
          |(Lagrange.interpolate S₁ id (fun s ↦ g s - q.eval s)).eval x| ≤ δ * K := by
        rw [Lagrange.interpolate_apply, eval_finsetSum]
        calc
          |∑ s ∈ S₁, (C (g s - q.eval s) * Lagrange.basis S₁ id s).eval x|
              ≤ ∑ s ∈ S₁, |(C (g s - q.eval s) * Lagrange.basis S₁ id s).eval x| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ S₁, δ * |(Lagrange.basis S₁ id s).eval x| := by
                refine Finset.sum_le_sum fun s hs₁ ↦ ?_
                have hs_mem : s ∈ Set.Icc a b := (Finset.mem_filter.mp hs₁).2
                rw [eval_mul, eval_C, abs_mul, abs_sub_comm]
                exact mul_le_mul_of_nonneg_right (hq s hs_mem).le (abs_nonneg _)
          _ = δ * Λ x := by rw [← Finset.mul_sum]
          _ ≤ δ * K := mul_le_mul_of_nonneg_left (hx₁_max hx) hδ_pos.le
      have hp_int_lt : |p_int.eval x - g x| < ε x / |Q.eval x| := by
        have hsub : p_int.eval x - g x =
            (q.eval x - g x) + (Lagrange.interpolate S₁ id (fun s ↦ g s - q.eval s)).eval x := by
          simp only [p_int, eval_add]
          ring
        calc
          |p_int.eval x - g x|
              ≤ |q.eval x - g x| +
                  |(Lagrange.interpolate S₁ id (fun s ↦ g s - q.eval s)).eval x| := by
                rw [hsub]
                exact abs_add_le _ _
          _ < δ + δ * K := add_lt_add_of_lt_of_le (hq x hx) hcorr_le
          _ = η := by
                dsimp [δ]
                calc
                  η / (1 + K) + η / (1 + K) * K = η / (1 + K) * (1 + K) := by ring
                  _ = η := div_mul_cancel₀ η h1K_pos.ne'
          _ ≤ ε x / |Q.eval x| := hx₀_min hx
      calc
        |p.eval x - f x| = |Q.eval x| * |p_int.eval x - g x| := by rw [hdiff_eq, abs_mul]
        _ < |Q.eval x| * (ε x / |Q.eval x|) := mul_lt_mul_of_pos_left hp_int_lt hQ_pos
        _ = ε x := mul_div_cancel₀ (ε x) hQ_pos.ne'
  · refine ⟨Lagrange.interpolate S id f, fun s hs ↦ ?_, fun x hx ↦ ?_⟩
    · exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hs
    · exact False.elim (hab (hx.1.trans hx.2))

end SimultaneousInterpolation

end PaperLib.Polynomial
