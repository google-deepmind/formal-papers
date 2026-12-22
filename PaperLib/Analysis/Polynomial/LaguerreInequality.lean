module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Laguerre and Foster–Krasikov Derivative Inequalities for Real-Rooted Polynomials

Formalizes the classical second-order Laguerre inequality, Laguerre's third-order derivative
inequality at a root, and the Foster–Krasikov sums (`m = 0, 1, 2`) for real-rooted polynomials
`f : ℝ[X]` (`f.Splits`), together with the bridge between formal and analytic derivatives.

1. **Formal vs. analytic iterated derivatives**:
   `Polynomial.eval_iterate_derivative_eq_iteratedDeriv` equates `(derivative^[k] f).eval x` with
   `iteratedDeriv k (fun t ↦ f.eval t) x`.
2. **Second-order Laguerre inequality**: by induction on the multiset of real roots via
   `Polynomial.laguerre_second_order_step`, every split polynomial `g : ℝ[X]` satisfies
   `((g.natDegree : ℝ) - 1) * (g'.eval x) ^ 2 ≥ g.natDegree * g.eval x * g''.eval x`
   (`Polynomial.laguerre_second_order_ineq_of_splits`), with analytic `deriv` form
   `Polynomial.laguerre_second_order_deriv_ineq_of_splits`.
3. **Third-order Laguerre inequality at a root**: factoring `f = (X - C x₀) * g` at a root `x₀`
   gives `Polynomial.laguerre_third_order_root_identity`, reducing
   `3 * (n - 2) * (f''(x₀))² - 4 * (n - 1) * f'(x₀) * f'''(x₀)` to `12` times the degree-`m`
   second-order Laguerre expression of `g` at `x₀`, yielding
   `Polynomial.laguerre_third_order_ineq_of_splits_of_isRoot` and its `eval`-zero and
   `iteratedDeriv` forms.
4. **Foster–Krasikov sums**: `Polynomial.fosterKrasikovSum` defines the normalized `m`-th
   Foster–Krasikov quadratic form in the derivatives of `f`, with explicit expansions and
   nonnegativity for `m = 0, 1, 2` (`Polynomial.fosterKrasikovSum_zero`,
   `Polynomial.fosterKrasikovSum_one`, `Polynomial.fosterKrasikovSum_two`,
   `Polynomial.fosterKrasikovSum_two_eq_of_isRoot`, `Polynomial.fosterKrasikovSum_two_nonneg`).
5. **Non-vacuity and sharpness witnesses**: tightness on `(X - 1) ^ 2`, strict positivity on
   `(X - 1) * (X - 2)`, failure without `Splits` on `X ^ 2 + 1` at `0` (`-4 < 0`), and a strict
   witness for the third-order root inequality on `X * (X - 1) * (X + 1)` at `1`.

## Main declarations

- `Polynomial.eval_iterate_derivative_eq_iteratedDeriv`
- `Polynomial.laguerre_second_order_step`, `Polynomial.laguerre_second_order_ineq_of_splits`,
  `Polynomial.laguerre_second_order_deriv_ineq_of_splits`
- `Polynomial.laguerre_third_order_root_identity`,
  `Polynomial.laguerre_third_order_ineq_of_splits_of_isRoot`,
  `Polynomial.laguerre_third_order_ineq_of_splits_of_eval_eq_zero`,
  `Polynomial.laguerre_third_order_iteratedDeriv_ineq_of_splits_of_isRoot`
- `Polynomial.fosterKrasikovSum`, `Polynomial.fosterKrasikovSum_def`,
  `Polynomial.fosterKrasikovSum_zero`, `Polynomial.fosterKrasikovSum_zero_nonneg`,
  `Polynomial.fosterKrasikovSum_one`, `Polynomial.fosterKrasikovSum_one_nonneg`,
  `Polynomial.fosterKrasikovSum_two`, `Polynomial.fosterKrasikovSum_two_eq_of_isRoot`,
  `Polynomial.fosterKrasikovSum_two_nonneg_of_isRoot`, `Polynomial.fosterKrasikovSum_two_nonneg`
- `Polynomial.laguerre_second_order_eq_zero_X_sub_one_sq`,
  `Polynomial.laguerre_second_order_pos_X_sub_one_mul_X_sub_two`,
  `Polynomial.laguerre_second_order_neg_X_sq_add_one`,
  `Polynomial.laguerre_third_order_pos_X_mul_X_sub_one_mul_X_add_one`
-/

@[expose] public section

namespace Polynomial

/-! ### Formal and analytic iterated derivatives -/

section IteratedDerivBridge

/-- The evaluation of the `k`-th formal derivative of a real polynomial agrees with the `k`-th
analytic iterated derivative of its polynomial function. -/
theorem eval_iterate_derivative_eq_iteratedDeriv (f : ℝ[X]) (k : ℕ) (x : ℝ) :
    (derivative^[k] f).eval x = iteratedDeriv k (fun t ↦ f.eval t) x :=
  (congrFun (Polynomial.iteratedDeriv f k) x).symm

end IteratedDerivBridge

/-! ### Second-order Laguerre inequality -/

section SecondOrderLaguerre

private lemma deriv_X_sub_C_mul (g : ℝ[X]) (r : ℝ) :
    ((X - C r) * g).derivative = g + (X - C r) * g.derivative := by
  simp [derivative_mul, derivative_sub, derivative_X, derivative_C]

private lemma deriv2_X_sub_C_mul (g : ℝ[X]) (r : ℝ) :
    ((X - C r) * g).derivative.derivative =
      2 * g.derivative + (X - C r) * g.derivative.derivative := by
  rw [deriv_X_sub_C_mul, derivative_add, deriv_X_sub_C_mul]; ring

private lemma deriv3_X_sub_C_mul (g : ℝ[X]) (r : ℝ) :
    ((X - C r) * g).derivative.derivative.derivative =
      3 * g.derivative.derivative + (X - C r) * g.derivative.derivative.derivative := by
  rw [deriv2_X_sub_C_mul, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    deriv_X_sub_C_mul]
  ring

private lemma deriv4_X_sub_C_mul (g : ℝ[X]) (r : ℝ) :
    derivative^[4] ((X - C r) * g) =
      4 * g.derivative.derivative.derivative + (X - C r) * (derivative^[4] g) := by
  change ((X - C r) * g).derivative.derivative.derivative.derivative =
    4 * g.derivative.derivative.derivative +
      (X - C r) * g.derivative.derivative.derivative.derivative
  rw [deriv3_X_sub_C_mul, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    deriv_X_sub_C_mul]
  ring

/-- Algebraic step identity for multiplying a polynomial `g` by a real linear factor `X - C r`:
`m * (m * h'(x)^2 - (m + 1) * h(x) * h''(x))` equals `(m + 1) * (x - r)^2` times the
degree-`m` Laguerre expression of `g` plus a square. -/
theorem laguerre_second_order_step (g : ℝ[X]) (r x m : ℝ) :
    let h := (X - C r) * g
    m * (m * (h.derivative.eval x) ^ 2 -
        (m + 1) * h.eval x * h.derivative.derivative.eval x) =
      (m + 1) * (x - r) ^ 2 *
          ((m - 1) * (g.derivative.eval x) ^ 2 - m * g.eval x * g.derivative.derivative.eval x) +
        ((x - r) * g.derivative.eval x - m * g.eval x) ^ 2 := by
  intro h
  have he0 : h.eval x = (x - r) * g.eval x := by simp [h]
  have he1 : h.derivative.eval x = g.eval x + (x - r) * g.derivative.eval x := by
    rw [show h = (X - C r) * g from rfl, deriv_X_sub_C_mul]; simp
  have he2 : h.derivative.derivative.eval x =
      2 * g.derivative.eval x + (x - r) * g.derivative.derivative.eval x := by
    rw [show h = (X - C r) * g from rfl, deriv2_X_sub_C_mul]; simp
  rw [he0, he1, he2]; ring

private lemma laguerre_second_order_monic_prod (s : Multiset ℝ) (x : ℝ) :
    let g := (s.map (X - C ·)).prod
    0 ≤ ((s.card : ℝ) - 1) * (g.derivative.eval x) ^ 2 -
      (s.card : ℝ) * g.eval x * g.derivative.derivative.eval x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    intro h
    set g := (s.map (X - C ·)).prod with hg_def
    have hh : h = (X - C r) * g := by simp [h, hg_def]
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    by_cases hs : s.card = 0
    · obtain rfl : s = 0 := Multiset.card_eq_zero.mp hs
      have hg1 : g = 1 := by simp [hg_def]
      simp [hh, hg1, derivative_sub, derivative_X, derivative_C]
    · have hm_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      have hstep := laguerre_second_order_step g r x (s.card : ℝ)
      dsimp only at hstep
      rw [← hh] at hstep
      have h1 : 0 ≤ ((s.card : ℝ) + 1) * (x - r) ^ 2 := by positivity
      have h2 : 0 ≤ ((x - r) * g.derivative.eval x - (s.card : ℝ) * g.eval x) ^ 2 := sq_nonneg _
      have h_mul : 0 ≤ (s.card : ℝ) * (((s.card : ℝ) + 1 - 1) * (h.derivative.eval x) ^ 2 -
          ((s.card : ℝ) + 1) * h.eval x * h.derivative.derivative.eval x) := by
        rw [show (s.card : ℝ) + 1 - 1 = (s.card : ℝ) by ring, hstep]; nlinarith [ih]
      exact nonneg_of_mul_nonneg_right h_mul hm_pos

/-- **Second-order Laguerre inequality**: if `g : ℝ[X]` splits over `ℝ`, then for all `x : ℝ`,
`((g.natDegree : ℝ) - 1) * (g'(x))² - g.natDegree * g(x) * g''(x) ≥ 0`. -/
theorem laguerre_second_order_ineq_of_splits {g : ℝ[X]} (hg : g.Splits) (x : ℝ) :
    0 ≤ ((g.natDegree : ℝ) - 1) * (g.derivative.eval x) ^ 2 -
      (g.natDegree : ℝ) * g.eval x * g.derivative.derivative.eval x := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  set c : ℝ := g.leadingCoeff
  set p : ℝ[X] := (g.roots.map (X - C ·)).prod
  have hgp : g = C c * p := hg.eq_prod_roots
  have h0 : g.eval x = c * p.eval x := by rw [hgp]; simp
  have h1 : g.derivative.eval x = c * p.derivative.eval x := by rw [hgp, derivative_C_mul]; simp
  have h2 : g.derivative.derivative.eval x = c * p.derivative.derivative.eval x := by
    rw [hgp, derivative_C_mul, derivative_C_mul]; simp
  rw [hg.natDegree_eq_card_roots, h0, h1, h2]
  have hfactor : ((g.roots.card : ℝ) - 1) * (c * p.derivative.eval x) ^ 2 -
      (g.roots.card : ℝ) * (c * p.eval x) * (c * p.derivative.derivative.eval x) =
      c ^ 2 * (((g.roots.card : ℝ) - 1) * (p.derivative.eval x) ^ 2 -
        (g.roots.card : ℝ) * p.eval x * p.derivative.derivative.eval x) := by ring
  rw [hfactor]
  exact mul_nonneg (sq_nonneg c) (laguerre_second_order_monic_prod g.roots x)

/-- Analytic derivative form of the second-order Laguerre inequality for real-rooted
polynomials `g : ℝ[X]`. -/
theorem laguerre_second_order_deriv_ineq_of_splits {g : ℝ[X]} (hg : g.Splits) (x : ℝ) :
    0 ≤ ((g.natDegree : ℝ) - 1) * (deriv (fun t ↦ g.eval t) x) ^ 2 -
      (g.natDegree : ℝ) * g.eval x * iteratedDeriv 2 (fun t ↦ g.eval t) x := by
  rw [g.deriv, ← eval_iterate_derivative_eq_iteratedDeriv]
  exact laguerre_second_order_ineq_of_splits hg x

end SecondOrderLaguerre

/-! ### Third-order Laguerre inequality at a root -/

section ThirdOrderLaguerre

/-- Exact algebraic identity at a root `x₀` for `f = (X - C x₀) * g`:
`3 * ((m + 1) - 2) * f''(x₀)² - 4 * ((m + 1) - 1) * f'(x₀) * f'''(x₀)` equals `12` times the
degree-`m` second-order Laguerre expression of `g` at `x₀`. -/
theorem laguerre_third_order_root_identity (g : ℝ[X]) (x₀ m : ℝ) :
    let f := (X - C x₀) * g
    3 * ((m + 1) - 2) * (f.derivative.derivative.eval x₀) ^ 2 -
        4 * ((m + 1) - 1) * f.derivative.eval x₀ *
          f.derivative.derivative.derivative.eval x₀ =
      12 * ((m - 1) * (g.derivative.eval x₀) ^ 2 -
        m * g.eval x₀ * g.derivative.derivative.eval x₀) := by
  intro f
  have he1 : f.derivative.eval x₀ = g.eval x₀ := by
    rw [show f = (X - C x₀) * g from rfl, deriv_X_sub_C_mul]; simp
  have he2 : f.derivative.derivative.eval x₀ = 2 * g.derivative.eval x₀ := by
    rw [show f = (X - C x₀) * g from rfl, deriv2_X_sub_C_mul]; simp
  have he3 : f.derivative.derivative.derivative.eval x₀ =
      3 * g.derivative.derivative.eval x₀ := by
    rw [show f = (X - C x₀) * g from rfl, deriv3_X_sub_C_mul]; simp
  rw [he1, he2, he3]; ring

/-- **Third-order Laguerre inequality at a root**: if `f : ℝ[X]` splits over `ℝ` and
`f.IsRoot x₀`, then
`3 * (f.natDegree - 2) * (f''(x₀))² - 4 * (f.natDegree - 1) * f'(x₀) * f'''(x₀) ≥ 0`. -/
theorem laguerre_third_order_ineq_of_splits_of_isRoot {f : ℝ[X]} (hf : f.Splits)
    {x₀ : ℝ} (hx₀ : f.IsRoot x₀) :
    0 ≤ 3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval x₀) ^ 2 -
      4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval x₀ *
        f.derivative.derivative.derivative.eval x₀ := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  obtain ⟨g, hfg⟩ := dvd_iff_isRoot.mpr hx₀
  have hg0 : g ≠ 0 := fun hg0 ↦ hf0 (by rw [hfg, hg0, mul_zero])
  have hg_splits : g.Splits := splits_X_sub_C_mul_iff.mp (hfg ▸ hf)
  have hdeg : f.natDegree = g.natDegree + 1 := by
    rw [hfg, natDegree_mul (X_sub_C_ne_zero x₀) hg0, natDegree_X_sub_C, add_comm]
  have hcast : (f.natDegree : ℝ) = (g.natDegree : ℝ) + 1 := by exact_mod_cast hdeg
  rw [hcast, hfg, laguerre_third_order_root_identity g x₀ (g.natDegree : ℝ)]
  exact mul_nonneg (by norm_num) (laguerre_second_order_ineq_of_splits hg_splits x₀)

/-- Equivalent statement of `laguerre_third_order_ineq_of_splits_of_isRoot` using
`f.eval x₀ = 0`. -/
theorem laguerre_third_order_ineq_of_splits_of_eval_eq_zero {f : ℝ[X]} (hf : f.Splits)
    {x₀ : ℝ} (hx₀ : f.eval x₀ = 0) :
    0 ≤ 3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval x₀) ^ 2 -
      4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval x₀ *
        f.derivative.derivative.derivative.eval x₀ :=
  laguerre_third_order_ineq_of_splits_of_isRoot hf hx₀

/-- Analytic `iteratedDeriv` form of Laguerre's third-order inequality at a root `x₀` of a
real-rooted polynomial `f : ℝ[X]`. -/
theorem laguerre_third_order_iteratedDeriv_ineq_of_splits_of_isRoot {f : ℝ[X]} (hf : f.Splits)
    {x₀ : ℝ} (hx₀ : f.IsRoot x₀) :
    0 ≤ 3 * ((f.natDegree : ℝ) - 2) * (iteratedDeriv 2 (fun t ↦ f.eval t) x₀) ^ 2 -
      4 * ((f.natDegree : ℝ) - 1) * iteratedDeriv 1 (fun t ↦ f.eval t) x₀ *
        iteratedDeriv 3 (fun t ↦ f.eval t) x₀ := by
  simp_rw [← eval_iterate_derivative_eq_iteratedDeriv]
  exact laguerre_third_order_ineq_of_splits_of_isRoot hf hx₀

end ThirdOrderLaguerre

/-! ### Foster–Krasikov sums for `m = 0, 1, 2` -/

section FosterKrasikov

/-- The `m`-th Foster–Krasikov quadratic form in the formal derivatives of a real polynomial `f`
at `x`:
$$\sum_{j=0}^{2m} (-1)^{m+j} \binom{2m}{j} \frac{(n-j)!(n-2m+j)!}{(n-m)!(n-2m)!}
  f^{(j)}(x) f^{(2m-j)}(x)$$
where $n = \mathrm{natDegree}(f)$. -/
noncomputable def fosterKrasikovSum (f : ℝ[X]) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * m + 1),
    (-1 : ℝ) ^ (m + j) * ((2 * m).choose j : ℝ) *
      (((f.natDegree - j).factorial * (f.natDegree - 2 * m + j).factorial : ℕ) : ℝ) /
      (((f.natDegree - m).factorial * (f.natDegree - 2 * m).factorial : ℕ) : ℝ) *
      (derivative^[j] f).eval x * (derivative^[2 * m - j] f).eval x

/-- Unfolding identity for `Polynomial.fosterKrasikovSum`. -/
theorem fosterKrasikovSum_def (f : ℝ[X]) (m : ℕ) (x : ℝ) :
    fosterKrasikovSum f m x =
      ∑ j ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ (m + j) * ((2 * m).choose j : ℝ) *
          (((f.natDegree - j).factorial * (f.natDegree - 2 * m + j).factorial : ℕ) : ℝ) /
          (((f.natDegree - m).factorial * (f.natDegree - 2 * m).factorial : ℕ) : ℝ) *
          (derivative^[j] f).eval x * (derivative^[2 * m - j] f).eval x :=
  rfl

/-- At `m = 0`, `fosterKrasikovSum f 0 x = (f.eval x) ^ 2`. -/
@[simp, grind =]
theorem fosterKrasikovSum_zero (f : ℝ[X]) (x : ℝ) :
    fosterKrasikovSum f 0 x = (f.eval x) ^ 2 := by
  rw [fosterKrasikovSum_def]
  have hne : (f.natDegree.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [Nat.mul_zero, zero_add, Nat.add_zero, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_mul,
    Function.iterate_zero, id_eq]
  rw [div_self (mul_ne_zero hne hne), one_mul, sq]

/-- The `m = 0` Foster–Krasikov sum is unconditionally nonnegative. -/
theorem fosterKrasikovSum_zero_nonneg (f : ℝ[X]) (x : ℝ) :
    0 ≤ fosterKrasikovSum f 0 x := by
  rw [fosterKrasikovSum_zero]; exact sq_nonneg _

private lemma factorial_succ_sub {n k : ℕ} (hk : k + 1 ≤ n) :
    (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
  have h : n - k = (n - (k + 1)) + 1 := by omega
  conv_lhs => rw [h]
  rw [Nat.factorial_succ, ← h]

/-- At `m = 1` and `2 ≤ f.natDegree`, `fosterKrasikovSum f 1 x` equals twice the second-order
Laguerre expression `((f.natDegree : ℝ) - 1) * (f'(x))² - f.natDegree * f(x) * f''(x)`. -/
theorem fosterKrasikovSum_one {f : ℝ[X]} (hn : 2 ≤ f.natDegree) (x : ℝ) :
    fosterKrasikovSum f 1 x =
      2 * (((f.natDegree : ℝ) - 1) * (f.derivative.eval x) ^ 2 -
        (f.natDegree : ℝ) * f.eval x * f.derivative.derivative.eval x) := by
  rw [fosterKrasikovSum_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h21 : f.natDegree - 2 + 1 = f.natDegree - 1 := by omega
  have h22 : f.natDegree - 2 + 2 = f.natDegree := by omega
  have hc1 : (2 : ℕ).choose 1 = 2 := by decide
  simp only [Nat.mul_one, h21, h22, Nat.sub_zero, Nat.add_zero, Nat.sub_self, hc1,
    Function.iterate_zero, id_eq, Function.iterate_succ_apply, Nat.choose_zero_right,
    Nat.choose_self]
  have hf0 : f.natDegree.factorial = f.natDegree * (f.natDegree - 1).factorial := by
    simpa using factorial_succ_sub (n := f.natDegree) (k := 0) (by omega)
  have hf1 : (f.natDegree - 1).factorial = (f.natDegree - 1) * (f.natDegree - 2).factorial :=
    factorial_succ_sub (n := f.natDegree) (k := 1) (by omega)
  have hne2 : ((f.natDegree - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs1 : ((f.natDegree - 1 : ℕ) : ℝ) = (f.natDegree : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hne1 : (f.natDegree : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ f.natDegree := Nat.cast_le.mpr hn; linarith
  push_cast [hf0, hf1]; rw [hs1]; field_simp; ring

/-- Nonnegativity of the `m = 1` Foster–Krasikov sum for real-rooted polynomials of degree at
least `2`. -/
theorem fosterKrasikovSum_one_nonneg {f : ℝ[X]} (hf : f.Splits) (hn : 2 ≤ f.natDegree)
    (x : ℝ) : 0 ≤ fosterKrasikovSum f 1 x := by
  rw [fosterKrasikovSum_one hn]
  exact mul_nonneg (by norm_num) (laguerre_second_order_ineq_of_splits hf x)

/-- Explicit expansion of `fosterKrasikovSum f 2 x` for polynomials of degree `n ≥ 4`:
`2 * n * (n - 1) * f(x) * f''''(x) - 8 * (n - 1) * (n - 3) * f'(x) * f'''(x) +
6 * (n - 2) * (n - 3) * (f''(x))²`. -/
theorem fosterKrasikovSum_two {f : ℝ[X]} (hn : 4 ≤ f.natDegree) (x : ℝ) :
    fosterKrasikovSum f 2 x =
      2 * (f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1) * f.eval x *
          (derivative^[4] f).eval x -
        8 * ((f.natDegree : ℝ) - 1) * ((f.natDegree : ℝ) - 3) * f.derivative.eval x *
          f.derivative.derivative.derivative.eval x +
        6 * ((f.natDegree : ℝ) - 2) * ((f.natDegree : ℝ) - 3) *
          (f.derivative.derivative.eval x) ^ 2 := by
  rw [fosterKrasikovSum_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h41 : f.natDegree - 4 + 1 = f.natDegree - 3 := by omega
  have h42 : f.natDegree - 4 + 2 = f.natDegree - 2 := by omega
  have h43 : f.natDegree - 4 + 3 = f.natDegree - 1 := by omega
  have h44 : f.natDegree - 4 + 4 = f.natDegree := by omega
  simp only [show (2 * 2 : ℕ) = 4 from rfl, h41, h42, h43, h44, Nat.sub_zero, Nat.add_zero,
    show (4 : ℕ).choose 0 = 1 by decide, show (4 : ℕ).choose 1 = 4 by decide,
    show (4 : ℕ).choose 2 = 6 by decide, show (4 : ℕ).choose 3 = 4 by decide,
    show (4 : ℕ).choose 4 = 1 by decide]
  have hf0 : f.natDegree.factorial = f.natDegree * (f.natDegree - 1).factorial := by
    simpa using factorial_succ_sub (n := f.natDegree) (k := 0) (by omega)
  have hf1 := factorial_succ_sub (n := f.natDegree) (k := 1) (by omega)
  have hf2 := factorial_succ_sub (n := f.natDegree) (k := 2) (by omega)
  have hf3 := factorial_succ_sub (n := f.natDegree) (k := 3) (by omega)
  have hne4 : ((f.natDegree - 4).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs1 : ((f.natDegree - 1 : ℕ) : ℝ) = (f.natDegree : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((f.natDegree - 2 : ℕ) : ℝ) = (f.natDegree : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hs3 : ((f.natDegree - 3 : ℕ) : ℝ) = (f.natDegree : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h4r : (4 : ℝ) ≤ f.natDegree := Nat.cast_le.mpr hn
  have hne2 : (f.natDegree : ℝ) - 2 ≠ 0 := by linarith
  have hne3 : (f.natDegree : ℝ) - 3 ≠ 0 := by linarith
  rw [show (derivative^[0] f).eval x = f.eval x from rfl,
    show (derivative^[1] f).eval x = f.derivative.eval x from rfl,
    show (derivative^[2] f).eval x = f.derivative.derivative.eval x from rfl,
    show (derivative^[3] f).eval x = f.derivative.derivative.derivative.eval x from rfl]
  push_cast [hf0, hf1, hf2, hf3]; rw [hs1, hs2, hs3]; field_simp; ring

/-- At a root `x₀` of a polynomial `f` of degree `n ≥ 4`, `fosterKrasikovSum f 2 x₀` factors
as `2 * (n - 3)` times the third-order Laguerre expression at `x₀`. -/
theorem fosterKrasikovSum_two_eq_of_isRoot {f : ℝ[X]} (hn : 4 ≤ f.natDegree)
    {x₀ : ℝ} (hx₀ : f.IsRoot x₀) :
    fosterKrasikovSum f 2 x₀ =
      2 * ((f.natDegree : ℝ) - 3) *
        (3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval x₀) ^ 2 -
          4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval x₀ *
            f.derivative.derivative.derivative.eval x₀) := by
  rw [fosterKrasikovSum_two hn x₀, hx₀.eq_zero]; ring

/-- Nonnegativity of `fosterKrasikovSum f 2 x₀` at any root `x₀` of a real-rooted polynomial `f`
of degree at least `4`. -/
theorem fosterKrasikovSum_two_nonneg_of_isRoot {f : ℝ[X]} (hf : f.Splits)
    (hn : 4 ≤ f.natDegree) {x₀ : ℝ} (hx₀ : f.IsRoot x₀) :
    0 ≤ fosterKrasikovSum f 2 x₀ := by
  rw [fosterKrasikovSum_two_eq_of_isRoot hn hx₀]
  have h3 : (0 : ℝ) ≤ (f.natDegree : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (f.natDegree : ℝ) := Nat.cast_le.mpr hn; linarith
  exact mul_nonneg (mul_nonneg (by norm_num) h3)
    (laguerre_third_order_ineq_of_splits_of_isRoot hf hx₀)

/-! #### General `m = 2` Foster–Krasikov inequality for all `x : ℝ` -/

private lemma centered_fourth_moment_ineq {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ)
    (hv : ∑ i, v i = 0) :
    0 ≤ (((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) * (∑ i, v i ^ 2) ^ 2 -
      (n : ℝ) * ((n : ℝ) - 1) * ∑ i, v i ^ 4) := by
  set N : ℝ := (n : ℝ)
  set m2 : ℝ := ∑ i, v i ^ 2
  set m3 : ℝ := ∑ i, v i ^ 3
  set m4 : ℝ := ∑ i, v i ^ 4
  have hterm : ∀ i j : Fin n,
      0 ≤ (v i - v j) ^ 2 * ((N - 2) * (m2 - v i ^ 2 - v j ^ 2) - (v i + v j) ^ 2) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · refine mul_nonneg (sq_nonneg _) ?_
      set s : Finset (Fin n) := (Finset.univ.erase i).erase j
      have hj : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hcard : (s.card : ℝ) = N - 2 := by
        have hc : s.card = n - 2 := by
          rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]; omega
        rw [hc, Nat.cast_sub hn]; simp [N]
      have hsum1 : ∑ k ∈ s, v k = -(v i + v j) := by
        rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub (Finset.mem_univ i), hv]; ring
      have hsum2 : ∑ k ∈ s, v k ^ 2 = m2 - v i ^ 2 - v j ^ 2 := by
        rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      have hcs : (∑ k ∈ s, v k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, v k ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hcard, hsum1, hsum2, neg_sq] at hcs; linarith
  have hsum_nonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (v i - v j) ^ 2 * ((N - 2) * (m2 - v i ^ 2 - v j ^ 2) - (v i + v j) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n,
        (v i - v j) ^ 2 * ((N - 2) * (m2 - v i ^ 2 - v j ^ 2) - (v i + v j) ^ 2) =
      ((N - 2) * m2 ^ 2 - (N - 1) * m4) + (2 * (N - 2) * m3) * v i +
        ((N ^ 2 - 4 * N + 6) * m2) * v i ^ 2 + (-N * (N - 1)) * v i ^ 4 := fun i ↦ by
    have hexp : ∀ j : Fin n,
        (v i - v j) ^ 2 * ((N - 2) * (m2 - v i ^ 2 - v j ^ 2) - (v i + v j) ^ 2) =
          ((N - 2) * m2 - (N - 1) * v i ^ 2) * v i ^ 2 +
          (-2 * ((N - 2) * m2 - (N - 1) * v i ^ 2) * v i - 2 * v i ^ 3) * v j +
          (((N - 2) * m2 - (N - 1) * v i ^ 2) - (N - 1) * v i ^ 2 + 4 * v i ^ 2) * v j ^ 2 +
          (2 * (N - 1) * v i - 2 * v i) * v j ^ 3 + (-(N - 1)) * v j ^ 4 := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hv, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, hv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_nonneg
  linarith

private lemma eval_deriv_prod_pow_sum {n : ℕ} (a : Fin n → ℝ) (x : ℝ)
    (hx : ∀ i, x - a i ≠ 0) (s : Finset (Fin n)) :
    let q : ℝ[X] := ∏ i ∈ s, (X - C (a i))
    let Q : ℝ := q.eval x
    let u : Fin n → ℝ := fun i ↦ (x - a i)⁻¹
    let t1 : ℝ := ∑ i ∈ s, u i
    let t2 : ℝ := ∑ i ∈ s, u i ^ 2
    let t3 : ℝ := ∑ i ∈ s, u i ^ 3
    let t4 : ℝ := ∑ i ∈ s, u i ^ 4
    q.derivative.eval x = Q * t1 ∧
    q.derivative.derivative.eval x = Q * (t1 ^ 2 - t2) ∧
    q.derivative.derivative.derivative.eval x = Q * (t1 ^ 3 - 3 * t1 * t2 + 2 * t3) ∧
    (derivative^[4] q).eval x =
      Q * (t1 ^ 4 - 6 * t1 ^ 2 * t2 + 3 * t2 ^ 2 + 8 * t1 * t3 - 6 * t4) := by
  induction s using Finset.induction_on with
  | empty => simp [Function.iterate_succ_apply]
  | insert i s hi ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    set q : ℝ[X] := ∏ j ∈ s, (X - C (a j))
    set q' : ℝ[X] := (X - C (a i)) * q
    have hprod : ∏ j ∈ insert i s, (X - C (a j)) = q' := Finset.prod_insert hi
    have hQ' : q'.eval x = (x - a i) * q.eval x := by simp [q']
    have hu : (x - a i) * (x - a i)⁻¹ = 1 := mul_inv_cancel₀ (hx i)
    simp only [hprod, hQ', Finset.sum_insert hi]
    have he1 : q'.derivative.eval x = q.eval x + (x - a i) * q.derivative.eval x := by
      rw [show q' = (X - C (a i)) * q from rfl, deriv_X_sub_C_mul]; simp
    have he2 : q'.derivative.derivative.eval x =
        2 * q.derivative.eval x + (x - a i) * q.derivative.derivative.eval x := by
      rw [show q' = (X - C (a i)) * q from rfl, deriv2_X_sub_C_mul]; simp
    have he3 : q'.derivative.derivative.derivative.eval x =
        3 * q.derivative.derivative.eval x +
          (x - a i) * q.derivative.derivative.derivative.eval x := by
      rw [show q' = (X - C (a i)) * q from rfl, deriv3_X_sub_C_mul]; simp
    have he4 : (derivative^[4] q').eval x =
        4 * q.derivative.derivative.derivative.eval x +
          (x - a i) * (derivative^[4] q).eval x := by
      rw [show q' = (X - C (a i)) * q from rfl, deriv4_X_sub_C_mul]; simp
    rw [he1, he2, he3, he4, ih1, ih2, ih3, ih4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -q.eval x * hu
    · linear_combination -2 * q.eval x * (∑ j ∈ s, (x - a j)⁻¹) * hu
    · linear_combination
        -3 * q.eval x * ((∑ j ∈ s, (x - a j)⁻¹) ^ 2 - ∑ j ∈ s, (x - a j)⁻¹ ^ 2) * hu
    · linear_combination
        -4 * q.eval x * ((∑ j ∈ s, (x - a j)⁻¹) ^ 3 -
          3 * (∑ j ∈ s, (x - a j)⁻¹) * (∑ j ∈ s, (x - a j)⁻¹ ^ 2) +
          2 * ∑ j ∈ s, (x - a j)⁻¹ ^ 3) * hu

private lemma pow_sum_shift {n : ℕ} (u : Fin n → ℝ) (μ : ℝ) (hv : ∑ i, (u i - μ) = 0) :
    let v : Fin n → ℝ := fun i ↦ u i - μ
    (∑ i, u i = (n : ℝ) * μ) ∧
    (∑ i, u i ^ 2 = (∑ i, v i ^ 2) + (n : ℝ) * μ ^ 2) ∧
    (∑ i, u i ^ 3 = (∑ i, v i ^ 3) + 3 * μ * (∑ i, v i ^ 2) + (n : ℝ) * μ ^ 3) ∧
    (∑ i, u i ^ 4 = (∑ i, v i ^ 4) + 4 * μ * (∑ i, v i ^ 3) +
      6 * μ ^ 2 * (∑ i, v i ^ 2) + (n : ℝ) * μ ^ 4) := by
  intro v
  have hv' : ∑ i : Fin n, v i = 0 := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ∑ i : Fin n, (u i - μ) = (∑ i, u i) - (n : ℝ) * μ := by
      simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  · rw [Finset.sum_congr rfl fun i _ ↦ show u i ^ 2 = v i ^ 2 + 2 * μ * v i + μ ^ 2 by
      dsimp only [v]; ring]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; rw [hv']; ring
  · rw [Finset.sum_congr rfl fun i _ ↦
      show u i ^ 3 = v i ^ 3 + 3 * μ * v i ^ 2 + 3 * μ ^ 2 * v i + μ ^ 3 by dsimp only [v]; ring]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; rw [hv']; ring
  · rw [Finset.sum_congr rfl fun i _ ↦
      show u i ^ 4 = v i ^ 4 + 4 * μ * v i ^ 3 + 6 * μ ^ 2 * v i ^ 2 +
          4 * μ ^ 3 * v i + μ ^ 4 by dsimp only [v]; ring]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; rw [hv']; ring

/-- **General `m = 2` Foster–Krasikov inequality**: for every real-rooted polynomial `f : ℝ[X]`
of degree at least `4` and every `x : ℝ`, `0 ≤ fosterKrasikovSum f 2 x`. -/
theorem fosterKrasikovSum_two_nonneg {f : ℝ[X]} (hf : f.Splits) (hn : 4 ≤ f.natDegree)
    (x : ℝ) : 0 ≤ fosterKrasikovSum f 2 x := by
  by_cases hx : f.IsRoot x
  · exact fosterKrasikovSum_two_nonneg_of_isRoot hf hn hx
  rw [fosterKrasikovSum_two hn x]
  set n := f.natDegree
  set c : ℝ := f.leadingCoeff
  obtain ⟨l, hl⟩ : ∃ l : List ℝ, (l : Multiset ℝ) = f.roots := Quotient.exists_rep f.roots
  have hlen : l.length = n := by rw [← Multiset.coe_card, hl, hf.natDegree_eq_card_roots.symm]
  set a : Fin n → ℝ := fun i ↦ l[i.val]'(i.isLt.trans_eq hlen.symm)
  set p : ℝ[X] := ∏ i : Fin n, (X - C (a i))
  have hp_eq : (f.roots.map (X - C ·)).prod = p := by
    rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem (l.map (X - C ·))]
    exact Fintype.prod_equiv (finCongr (by rw [List.length_map, hlen])) _ _ fun i ↦ by simp [a]
  have hfp : f = C c * p := by rw [← hp_eq]; exact hf.eq_prod_roots
  have hx_ne : ∀ i : Fin n, x - a i ≠ 0 := fun i hi ↦ hx <| by
    rw [IsRoot.def, hfp, eval_mul, eval_C, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  have he0 : f.eval x = c * p.eval x := by rw [hfp]; simp
  have he1 : f.derivative.eval x = c * p.derivative.eval x := by rw [hfp, derivative_C_mul]; simp
  have he2 : f.derivative.derivative.eval x = c * p.derivative.derivative.eval x := by
    rw [hfp, derivative_C_mul, derivative_C_mul]; simp
  have he3 : f.derivative.derivative.derivative.eval x =
      c * p.derivative.derivative.derivative.eval x := by
    rw [hfp, derivative_C_mul, derivative_C_mul, derivative_C_mul]; simp
  have he4 : (derivative^[4] f).eval x = c * (derivative^[4] p).eval x := by
    rw [hfp, iterate_derivative_C_mul]; simp
  obtain ⟨hd1, hd2, hd3, hd4⟩ := eval_deriv_prod_pow_sum a x hx_ne Finset.univ
  rw [he0, he1, he2, he3, he4, hd1, hd2, hd3, hd4]
  set u : Fin n → ℝ := fun i ↦ (x - a i)⁻¹
  have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set μ : ℝ := (∑ i, u i) / (n : ℝ)
  set v : Fin n → ℝ := fun i ↦ u i - μ
  have hv1 : ∑ i : Fin n, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μ]
    field_simp; ring
  obtain ⟨hs1, hs2, hs3, hs4⟩ := pow_sum_shift u μ hv1
  have hfactor :
      2 * (n : ℝ) * ((n : ℝ) - 1) * (c * p.eval x) *
          (c * (p.eval x * ((∑ i, u i) ^ 4 - 6 * (∑ i, u i) ^ 2 * (∑ i, u i ^ 2) +
            3 * (∑ i, u i ^ 2) ^ 2 + 8 * (∑ i, u i) * (∑ i, u i ^ 3) - 6 * ∑ i, u i ^ 4))) -
        8 * ((n : ℝ) - 1) * ((n : ℝ) - 3) * (c * (p.eval x * ∑ i, u i)) *
          (c * (p.eval x * ((∑ i, u i) ^ 3 - 3 * (∑ i, u i) * (∑ i, u i ^ 2) +
            2 * ∑ i, u i ^ 3))) +
        6 * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
          (c * (p.eval x * ((∑ i, u i) ^ 2 - ∑ i, u i ^ 2))) ^ 2 =
      12 * (c * p.eval x) ^ 2 *
        (((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) * (∑ i, v i ^ 2) ^ 2 -
          (n : ℝ) * ((n : ℝ) - 1) * ∑ i, v i ^ 4) := by
    rw [hs1, hs2, hs3, hs4]; ring
  rw [hfactor]
  exact mul_nonneg (by positivity) (centered_fourth_moment_ineq (by omega) v hv1)

end FosterKrasikov

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Tightness witness for the second-order Laguerre inequality: `(X - 1) ^ 2` attains equality
at every `x : ℝ`. -/
theorem laguerre_second_order_eq_zero_X_sub_one_sq (x : ℝ) :
    let g : ℝ[X] := (X - C 1) ^ 2
    ((g.natDegree : ℝ) - 1) * (g.derivative.eval x) ^ 2 -
      (g.natDegree : ℝ) * g.eval x * g.derivative.derivative.eval x = 0 := by
  intro g
  have hdeg : g.natDegree = 2 := by
    rw [show g = (X - C 1) ^ 2 from rfl, natDegree_pow, natDegree_X_sub_C]
  have hd1 : g.derivative = 2 * (X - C 1) := by
    simp [g, derivative_pow, derivative_sub, derivative_X, map_ofNat]
  have hd2 : g.derivative.derivative = 2 := by
    rw [hd1]; simp [derivative_mul, derivative_sub, derivative_X]
  rw [hdeg, hd2, hd1]; simp [g]; ring

/-- Non-vacuity witness for the second-order Laguerre inequality: `(X - 1) * (X - 2)` splits
over `ℝ` and yields the strictly positive value `1` at every `x : ℝ`. -/
theorem laguerre_second_order_pos_X_sub_one_mul_X_sub_two (x : ℝ) :
    let g : ℝ[X] := (X - C 1) * (X - C 2)
    g.Splits ∧
      0 < ((g.natDegree : ℝ) - 1) * (g.derivative.eval x) ^ 2 -
        (g.natDegree : ℝ) * g.eval x * g.derivative.derivative.eval x := by
  intro g
  refine ⟨(Splits.X_sub_C 1).mul (Splits.X_sub_C 2), ?_⟩
  have hdeg : g.natDegree = 2 := by
    rw [show g = (X - C 1) * (X - C 2) from rfl,
      natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 2), natDegree_X_sub_C, natDegree_X_sub_C]
  have hd1 : g.derivative = (X - C 2) + (X - C 1) := by
    simp [g, derivative_mul, derivative_sub, derivative_X, derivative_C]
  have hd2 : g.derivative.derivative = 2 := by
    rw [hd1]; simp [derivative_add, derivative_sub, derivative_X, derivative_C]; ring
  rw [hdeg, hd2, hd1]
  have he0 : g.eval x = (x - 1) * (x - 2) := by simp [g]
  have he1 : ((X - C 2) + (X - C 1) : ℝ[X]).eval x = (x - 2) + (x - 1) := by simp
  have he2 : (2 : ℝ[X]).eval x = 2 := by simp
  rw [he0, he1, he2]
  have hval : ((2 : ℕ) - 1 : ℝ) * ((x - 2) + (x - 1)) ^ 2 -
      (2 : ℕ) * ((x - 1) * (x - 2)) * 2 = 1 := by norm_num; ring
  linarith

/-- Sharpness counterexample showing `g.Splits` cannot be dropped from the second-order Laguerre
inequality: `g = X ^ 2 + 1` evaluates to `-4 < 0` at `x = 0`. -/
theorem laguerre_second_order_neg_X_sq_add_one :
    let g : ℝ[X] := X ^ 2 + 1
    ((g.natDegree : ℝ) - 1) * (g.derivative.eval 0) ^ 2 -
      (g.natDegree : ℝ) * g.eval 0 * g.derivative.derivative.eval 0 = -4 ∧
    ((g.natDegree : ℝ) - 1) * (g.derivative.eval 0) ^ 2 -
      (g.natDegree : ℝ) * g.eval 0 * g.derivative.derivative.eval 0 < 0 := by
  intro g
  have hdeg : g.natDegree = 2 := by
    have h1 : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by simp
    rw [show g = X ^ 2 + 1 from rfl, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hd1 : g.derivative = 2 * X := by
    simp [g, derivative_add, derivative_pow, derivative_X, derivative_one, map_ofNat]
  have hd2 : g.derivative.derivative = 2 := by
    rw [hd1]; simp [derivative_mul, derivative_X]
  rw [hdeg, hd2, hd1]; simp [g]; norm_num

/-- Non-vacuity witness for Laguerre's third-order root inequality: `X * (X - 1) * (X + 1)` splits
over `ℝ`, vanishes at `1`, and yields the strictly positive value `12` at `x₀ = 1`. -/
theorem laguerre_third_order_pos_X_mul_X_sub_one_mul_X_add_one :
    let f : ℝ[X] := X * (X - C 1) * (X + C 1)
    f.Splits ∧ f.IsRoot 1 ∧
      0 < 3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval 1) ^ 2 -
        4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval 1 *
          f.derivative.derivative.derivative.eval 1 := by
  intro f
  have hsp : f.Splits := (Splits.X.mul (Splits.X_sub_C 1)).mul (Splits.X_add_C 1)
  have hrt : f.IsRoot 1 := by simp [f, IsRoot.def]
  refine ⟨hsp, hrt, ?_⟩
  have hf_eq : f = X ^ 3 - X := by simp only [f, C_1]; ring
  have hdeg : f.natDegree = 3 := by
    rw [hf_eq]
    have hlt : (X : ℝ[X]).natDegree < (X ^ 3 : ℝ[X]).natDegree := by simp
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hd1 : f.derivative = 3 * X ^ 2 - 1 := by
    rw [hf_eq]; simp [derivative_sub, derivative_pow, derivative_X, map_ofNat]
  have hd2 : f.derivative.derivative = 6 * X := by
    rw [hd1]
    simp [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_one, map_ofNat]
    ring
  have hd3 : f.derivative.derivative.derivative = 6 := by
    rw [hd2]; simp [derivative_mul, derivative_X]
  rw [hdeg, hd3, hd2, hd1]; simp; norm_num

end Witnesses

end Polynomial
