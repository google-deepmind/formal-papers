module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Exponential-Polynomial Maximization Bounds

This module establishes sharp global maximization bounds, exact attainment, monotonicity/unimodality
structure, polynomial absorption inequalities, and elementary binomial-exponential tail bounds for
exponential-polynomial products $x^\beta \exp(-a x^\alpha)$ on $[0, \infty)$ with positive
parameters $a, \alpha, \beta > 0$.

For $a, \alpha, \beta > 0$, the product $x \mapsto x^\beta \exp(-a x^\alpha)$ attains its unique
global maximum on $[0, \infty)$ at $x_* = (\beta / (a \alpha))^{1 / \alpha}$ with exact maximum
value $\bigl(\beta / (a \alpha e)\bigr)^{\beta / \alpha}$. Consequently, any sum
$A x^{-\beta} + B \exp(-a x^\alpha)$ on $(0, \infty)$ with $B \ge 0$ is dominated by an explicit
constant multiple of $x^{-\beta}$. We also record the exact Chernoff-style specialization
$x \exp(-x / 8) \le 8 e^{-1}$ on $[0, \infty)$, the Bernoulli-exponential inequality
$(1 - p)^n \le \exp(-n p)$ for $p \le 1$, and sharpness / boundary witnesses.

## Main declarations

* `Real.expPolyMaximizer`: canonical maximizer $x_* = (\beta / (a \alpha))^{1 / \alpha}$ of
  $x \mapsto x^\beta \exp(-a x^\alpha)$ on $[0, \infty)$, with `_def`, positivity, and power
  evaluations.
* `Real.expPolyMaxValue`: exact global maximum
  $\bigl(\beta / (a \alpha e)\bigr)^{\beta / \alpha}$ of $x^\beta \exp(-a x^\alpha)$ on
  $[0, \infty)$.
* `Real.rpow_mul_exp_neg_mul_rpow_le`, `Real.rpow_mul_exp_neg_mul_rpow_eq_max`,
  `Real.rpow_mul_exp_neg_mul_rpow_le_no_exp`, `Real.rpow_mul_exp_neg_mul_rpow_eq_iff`: sharp
  global upper bound, exact attainment at $x_*$, $e$-free relaxation, and uniqueness of the
  maximizer.
* `Real.isGreatest_rpow_mul_exp_neg_mul_rpow`: exact characterization of `expPolyMaxValue` as the
  greatest value of $x \mapsto x^\beta \exp(-a x^\alpha)$ on $[0, \infty)$.
* `Real.add_exp_neg_mul_rpow_le_rpow_neg_exp_one`, `Real.add_exp_neg_mul_rpow_le_rpow_neg`:
  polynomial absorption inequalities for $A x^{-\beta} + B \exp(-a x^\alpha)$ on $(0, \infty)$.
* `Real.mul_exp_neg_div_eight_le`, `Real.mul_exp_neg_div_eight_self`,
  `Real.mul_exp_neg_mul_le`, `Real.mul_exp_neg_mul_self`: linear-exponential specializations
  including the Chernoff-rate bound $x \exp(-x / 8) \le 8 e^{-1}$ attained at $x = 8$.
* `Real.one_sub_pow_le_exp_neg_mul`, `Real.one_sub_pow_lt_exp_neg_mul`: Bernoulli-exponential
  upper bound $(1 - p)^n \le \exp(-n p)$ for $p \le 1$ and strictness for $p \in (0, 1]$, $n \ge 1$.
* `Real.rpow_mul_exp_neg_mul_rpow_sharp`, `Real.rpow_mul_exp_neg_mul_rpow_lt_max_of_ne`,
  `Real.exists_rpow_mul_exp_neg_mul_rpow_gt_of_lt`, `Real.exists_one_sub_pow_gt_exp_neg_mul`:
  sharpness and boundary counterexample witnesses.
* `PaperLib.Real.pow_mul_exp_neg_le_factorial`, `PaperLib.Real.pow_two_mul_exp_neg_mul_sq_le`,
  `PaperLib.Real.pow_two_mul_add_one_mul_exp_neg_mul_sq_le`,
  `PaperLib.Real.pow_mul_exp_neg_mul_le_of_ge`: factorial and parametrized Gaussian
  polynomial absorption bounds, plus tail-retaining exponential-polynomial absorption on
  $s \ge s_0 > 0$.
-/

@[expose] public section

namespace Real

section ExpPolyMaximization

/-- The canonical global maximizer $x_* = (\beta / (a \alpha))^{1 / \alpha}$ of
$x \mapsto x^\beta \exp(-a x^\alpha)$ on $[0, \infty)$ for positive parameters
$a, \alpha, \beta > 0$. -/
noncomputable def expPolyMaximizer (a α β : ℝ) : ℝ :=
  (β / (a * α)) ^ (1 / α)

/-- Unfolding identity for `Real.expPolyMaximizer`. -/
lemma expPolyMaximizer_def (a α β : ℝ) :
    expPolyMaximizer a α β = (β / (a * α)) ^ (1 / α) :=
  rfl

/-- The exact global maximum value $(\beta / (a \alpha e))^{\beta / \alpha}$ of
$x \mapsto x^\beta \exp(-a x^\alpha)$ on $[0, \infty)$ for positive parameters
$a, \alpha, \beta > 0$. -/
noncomputable def expPolyMaxValue (a α β : ℝ) : ℝ :=
  (β / (a * α * exp 1)) ^ (β / α)

/-- Unfolding identity for `Real.expPolyMaxValue`. -/
lemma expPolyMaxValue_def (a α β : ℝ) :
    expPolyMaxValue a α β = (β / (a * α * exp 1)) ^ (β / α) :=
  rfl

/-- Positivity of the canonical maximizer $x_* = (\beta / (a \alpha))^{1 / \alpha}$ when
$a, \alpha, \beta > 0$. -/
@[simp]
lemma expPolyMaximizer_pos {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    0 < expPolyMaximizer a α β := by
  rw [expPolyMaximizer_def]
  exact rpow_pos_of_pos (div_pos hβ (mul_pos ha hα)) (1 / α)

/-- Positivity of the exact maximum value $(\beta / (a \alpha e))^{\beta / \alpha}$ when
$a, \alpha, \beta > 0$. -/
@[simp]
lemma expPolyMaxValue_pos {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    0 < expPolyMaxValue a α β := by
  rw [expPolyMaxValue_def]
  exact rpow_pos_of_pos (div_pos hβ (mul_pos (mul_pos ha hα) (exp_pos 1))) (β / α)

/-- Raising the canonical maximizer to the exponent $\alpha$ yields $\beta / (a \alpha)$. -/
@[simp, grind =]
lemma expPolyMaximizer_rpow_alpha {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    expPolyMaximizer a α β ^ α = β / (a * α) := by
  have hbase : 0 ≤ β / (a * α) := le_of_lt (div_pos hβ (mul_pos ha hα))
  rw [expPolyMaximizer_def, ← rpow_mul hbase, one_div_mul_cancel hα.ne', rpow_one]

/-- Raising the canonical maximizer to the exponent $\beta$ yields
$(\beta / (a \alpha))^{\beta / \alpha}$. -/
@[simp, grind =]
lemma expPolyMaximizer_rpow_beta {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    expPolyMaximizer a α β ^ β = (β / (a * α)) ^ (β / α) := by
  have hbase : 0 ≤ β / (a * α) := le_of_lt (div_pos hβ (mul_pos ha hα))
  rw [expPolyMaximizer_def, ← rpow_mul hbase, one_div_mul_eq_div]

/-- Factored form of the exact maximum value:
$(\beta / (a \alpha e))^{\beta / \alpha} = (\beta / (a \alpha))^{\beta / \alpha}
\exp(-\beta / \alpha)$. -/
lemma expPolyMaxValue_eq_mul_exp {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    expPolyMaxValue a α β = (β / (a * α)) ^ (β / α) * exp (-(β / α)) := by
  have hbase : 0 < β / (a * α) := div_pos hβ (mul_pos ha hα)
  have hdiv : β / (a * α * exp 1) = (β / (a * α)) * (exp 1)⁻¹ := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  rw [expPolyMaxValue_def, hdiv, mul_rpow hbase.le (inv_nonneg.mpr (exp_pos 1).le),
    inv_rpow (exp_pos 1).le, exp_one_rpow, exp_neg]

private lemma expPoly_mul_exp_neg_lt_of_ne {u : ℝ} (hu : u ≠ 1) :
    u * exp (-u) < exp (-1) := by
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have h : u < exp (u - 1) := by
    have hlt := add_one_lt_exp hne
    linarith
  calc
    u * exp (-u) < exp (u - 1) * exp (-u) :=
      mul_lt_mul_of_pos_right h (exp_pos (-u))
    _ = exp (-1) := by
      rw [← exp_add]
      congr 1
      ring

private lemma expPoly_scaled_eq {a α β x : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) :
    x ^ β * exp (-a * x ^ α) =
      (β / (a * α)) ^ (β / α) *
        ((a * α / β * x ^ α) * exp (-(a * α / β * x ^ α))) ^ (β / α) := by
  set u : ℝ := a * α / β * x ^ α
  have hu_pos : 0 < u := by positivity
  have hlhs : (u * exp (-u)) ^ (β / α) =
      (a * α / β) ^ (β / α) * (x ^ β * exp (-a * x ^ α)) := by
    rw [mul_rpow hu_pos.le (exp_pos (-u)).le]
    have hu_rpow : u ^ (β / α) = (a * α / β) ^ (β / α) * x ^ β := by
      rw [show u = (a * α / β) * x ^ α from rfl,
        mul_rpow (by positivity) (rpow_nonneg hx.le α),
        ← rpow_mul hx.le, mul_div_cancel₀ β hα.ne']
    have hexp_rpow : (exp (-u)) ^ (β / α) = exp (-a * x ^ α) := by
      rw [← exp_mul]
      congr 1
      dsimp [u]
      field_simp [hα.ne', hβ.ne']
    rw [hu_rpow, hexp_rpow, mul_assoc]
  have hcancel : (β / (a * α)) ^ (β / α) * (a * α / β) ^ (β / α) = 1 := by
    rw [← mul_rpow (by positivity) (by positivity)]
    have h1 : (β / (a * α)) * (a * α / β) = 1 := by
      field_simp [ha.ne', hα.ne', hβ.ne']
    rw [h1, one_rpow]
  rw [hlhs, ← mul_assoc, hcancel, one_mul]

private lemma expPoly_rhs_eq {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    (β / (a * α)) ^ (β / α) * (exp (-1)) ^ (β / α) =
      (β / (a * α * exp 1)) ^ (β / α) := by
  rw [← exp_mul, neg_one_mul, ← expPolyMaxValue_eq_mul_exp ha hα hβ, expPolyMaxValue_def]

/-- Sharp exponential-polynomial maximization inequality: for all $a, \alpha, \beta > 0$ and
$x \ge 0$,
$$x^\beta \exp(-a x^\alpha) \le \left(\frac{\beta}{a \alpha e}\right)^{\beta / \alpha}.$$ -/
theorem rpow_mul_exp_neg_mul_rpow_le {a α β x : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 ≤ x) :
    x ^ β * exp (-a * x ^ α) ≤ (β / (a * α * exp 1)) ^ (β / α) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_rpow hβ.ne', zero_mul]
    exact (expPolyMaxValue_pos ha hα hβ).le
  · set u : ℝ := a * α / β * x ^ α
    have hu_pos : 0 < u := by positivity
    have hu_le : u * exp (-u) ≤ exp (-1) := mul_exp_neg_le_exp_neg_one u
    have hpow : (u * exp (-u)) ^ (β / α) ≤ (exp (-1)) ^ (β / α) :=
      rpow_le_rpow (mul_nonneg hu_pos.le (exp_pos (-u)).le) hu_le (div_pos hβ hα).le
    have hscale_pos : 0 < (β / (a * α)) ^ (β / α) :=
      rpow_pos_of_pos (div_pos hβ (mul_pos ha hα)) (β / α)
    rw [expPoly_scaled_eq ha hα hβ hx_pos, ← expPoly_rhs_eq ha hα hβ]
    exact mul_le_mul_of_nonneg_left hpow hscale_pos.le

/-- Exact attainment of the exponential-polynomial maximum at
$x_* = (\beta / (a \alpha))^{1 / \alpha}$:
$$x_*^\beta \exp(-a x_*^\alpha) = \left(\frac{\beta}{a \alpha e}\right)^{\beta / \alpha}.$$ -/
theorem rpow_mul_exp_neg_mul_rpow_eq_max {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    ((β / (a * α)) ^ (1 / α)) ^ β * exp (-a * ((β / (a * α)) ^ (1 / α)) ^ α) =
      (β / (a * α * exp 1)) ^ (β / α) := by
  have h1 : ((β / (a * α)) ^ (1 / α)) ^ β = (β / (a * α)) ^ (β / α) :=
    expPolyMaximizer_rpow_beta ha hα hβ
  have h2 : ((β / (a * α)) ^ (1 / α)) ^ α = β / (a * α) :=
    expPolyMaximizer_rpow_alpha ha hα hβ
  rw [h1, h2]
  have h3 : -a * (β / (a * α)) = -(β / α) := by
    field_simp [ha.ne', hα.ne']
  rw [h3, ← expPolyMaxValue_eq_mul_exp ha hα hβ, expPolyMaxValue_def]

/-- Strict inequality away from the unique maximizer: for $a, \alpha, \beta > 0$ and
$x \ge 0$ with $x \ne (\beta / (a \alpha))^{1 / \alpha}$,
$$x^\beta \exp(-a x^\alpha) < \left(\frac{\beta}{a \alpha e}\right)^{\beta / \alpha}.$$ -/
theorem rpow_mul_exp_neg_mul_rpow_lt_max_of_ne {a α β x : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 ≤ x) (hne : x ≠ (β / (a * α)) ^ (1 / α)) :
    x ^ β * exp (-a * x ^ α) < (β / (a * α * exp 1)) ^ (β / α) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_rpow hβ.ne', zero_mul]
    exact expPolyMaxValue_pos ha hα hβ
  · set u : ℝ := a * α / β * x ^ α
    have hu_pos : 0 < u := by positivity
    have hu_ne : u ≠ 1 := by
      intro hu1
      apply hne
      have hx_pow : x ^ α = β / (a * α) := by
        have hpos : a * α / β ≠ 0 := by positivity
        calc
          x ^ α = (a * α / β)⁻¹ * ((a * α / β) * x ^ α) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
          _ = (a * α / β)⁻¹ * u := rfl
          _ = (a * α / β)⁻¹ * 1 := by rw [hu1]
          _ = β / (a * α) := by rw [mul_one, inv_div]
      calc
        x = (x ^ α) ^ (1 / α) := by
          rw [← rpow_mul hx_pos.le, mul_one_div_cancel hα.ne', rpow_one]
        _ = (β / (a * α)) ^ (1 / α) := by rw [hx_pow]
    have hu_lt : u * exp (-u) < exp (-1) := expPoly_mul_exp_neg_lt_of_ne hu_ne
    have hpow : (u * exp (-u)) ^ (β / α) < (exp (-1)) ^ (β / α) :=
      rpow_lt_rpow (mul_nonneg hu_pos.le (exp_pos (-u)).le) hu_lt (div_pos hβ hα)
    have hscale_pos : 0 < (β / (a * α)) ^ (β / α) :=
      rpow_pos_of_pos (div_pos hβ (mul_pos ha hα)) (β / α)
    rw [expPoly_scaled_eq ha hα hβ hx_pos, ← expPoly_rhs_eq ha hα hβ]
    exact mul_lt_mul_of_pos_left hpow hscale_pos

/-- Uniqueness of the maximizer: for $a, \alpha, \beta > 0$ and $x \ge 0$,
$x^\beta \exp(-a x^\alpha) = (\beta / (a \alpha e))^{\beta / \alpha}$ if and only if
$x = (\beta / (a \alpha))^{1 / \alpha}$. -/
theorem rpow_mul_exp_neg_mul_rpow_eq_iff {a α β x : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 ≤ x) :
    x ^ β * exp (-a * x ^ α) = (β / (a * α * exp 1)) ^ (β / α) ↔
      x = (β / (a * α)) ^ (1 / α) := by
  constructor
  · intro heq
    by_contra hne
    exact ne_of_lt (rpow_mul_exp_neg_mul_rpow_lt_max_of_ne ha hα hβ hx hne) heq
  · rintro rfl
    exact rpow_mul_exp_neg_mul_rpow_eq_max ha hα hβ

/-- The value $(\beta / (a \alpha e))^{\beta / \alpha}$ is the greatest element of the image of
$x \mapsto x^\beta \exp(-a x^\alpha)$ over $[0, \infty)$. -/
theorem isGreatest_rpow_mul_exp_neg_mul_rpow {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    IsGreatest ((fun x : ℝ ↦ x ^ β * exp (-a * x ^ α)) '' Set.Ici 0)
      ((β / (a * α * exp 1)) ^ (β / α)) := by
  refine ⟨⟨(β / (a * α)) ^ (1 / α), (expPolyMaximizer_pos ha hα hβ).le,
    rpow_mul_exp_neg_mul_rpow_eq_max ha hα hβ⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact rpow_mul_exp_neg_mul_rpow_le ha hα hβ hx

/-- Relaxed $e$-free exponential-polynomial maximization bound: for all $a, \alpha, \beta > 0$
and $x \ge 0$,
$$x^\beta \exp(-a x^\alpha) \le \left(\frac{\beta}{a \alpha}\right)^{\beta / \alpha}.$$ -/
theorem rpow_mul_exp_neg_mul_rpow_le_no_exp {a α β x : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 ≤ x) :
    x ^ β * exp (-a * x ^ α) ≤ (β / (a * α)) ^ (β / α) := by
  have h1 := rpow_mul_exp_neg_mul_rpow_le ha hα hβ hx
  have he : 1 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hdiv : β / (a * α * exp 1) ≤ β / (a * α) := by
    refine div_le_div_of_nonneg_left hβ.le (mul_pos ha hα) ?_
    exact le_mul_of_one_le_right (mul_pos ha hα).le he
  have h2 : (β / (a * α * exp 1)) ^ (β / α) ≤ (β / (a * α)) ^ (β / α) :=
    rpow_le_rpow (by positivity) hdiv (div_pos hβ hα).le
  exact h1.trans h2

/-- Strict relaxation: the $e$-free bound strictly dominates the sharp maximum value for all
$a, \alpha, \beta > 0$. -/
theorem expPolyMaxValue_lt_no_exp {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    expPolyMaxValue a α β < (β / (a * α)) ^ (β / α) := by
  rw [expPolyMaxValue_eq_mul_exp ha hα hβ]
  have hbase : 0 < (β / (a * α)) ^ (β / α) :=
    rpow_pos_of_pos (div_pos hβ (mul_pos ha hα)) (β / α)
  have hexp : exp (-(β / α)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hβ hα))
  simpa using mul_lt_mul_of_pos_left hexp hbase

end ExpPolyMaximization

section PolynomialAbsorptionAndSpecializations

/-- Sharp polynomial absorption of a stretched-exponential term: for $x > 0$, $B \ge 0$, and
$a, \alpha, \beta > 0$,
$$A x^{-\beta} + B \exp(-a x^\alpha) \le
  \left(A + B \left(\frac{\beta}{a \alpha e}\right)^{\beta / \alpha}\right) x^{-\beta}.$$ -/
theorem add_exp_neg_mul_rpow_le_rpow_neg_exp_one {A B a α β x : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    A * x ^ (-β) + B * exp (-a * x ^ α) ≤
      (A + B * (β / (a * α * exp 1)) ^ (β / α)) * x ^ (-β) := by
  have hmax : x ^ β * exp (-a * x ^ α) ≤ (β / (a * α * exp 1)) ^ (β / α) :=
    rpow_mul_exp_neg_mul_rpow_le ha hα hβ hx.le
  have hexp_le : exp (-a * x ^ α) ≤ (β / (a * α * exp 1)) ^ (β / α) * x ^ (-β) := by
    have hmul := mul_le_mul_of_nonneg_right hmax (rpow_pos_of_pos hx (-β)).le
    have hcancel : x ^ β * exp (-a * x ^ α) * x ^ (-β) = exp (-a * x ^ α) := by
      rw [mul_right_comm, ← rpow_add hx, add_neg_cancel, rpow_zero, one_mul]
    rwa [hcancel] at hmul
  rw [add_mul, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hexp_le hB) (A * x ^ (-β))

/-- Relaxed $e$-free polynomial absorption of a stretched-exponential term: for $x > 0$, $B \ge 0$,
and $a, \alpha, \beta > 0$,
$$A x^{-\beta} + B \exp(-a x^\alpha) \le
  \left(A + B \left(\frac{\beta}{a \alpha}\right)^{\beta / \alpha}\right) x^{-\beta}.$$ -/
theorem add_exp_neg_mul_rpow_le_rpow_neg {A B a α β x : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    A * x ^ (-β) + B * exp (-a * x ^ α) ≤
      (A + B * (β / (a * α)) ^ (β / α)) * x ^ (-β) := by
  have h1 := add_exp_neg_mul_rpow_le_rpow_neg_exp_one (A := A) hB ha hα hβ hx
  have h2 : (β / (a * α * exp 1)) ^ (β / α) ≤ (β / (a * α)) ^ (β / α) :=
    (expPolyMaxValue_lt_no_exp ha hα hβ).le
  have h3 : (A + B * (β / (a * α * exp 1)) ^ (β / α)) * x ^ (-β) ≤
      (A + B * (β / (a * α)) ^ (β / α)) * x ^ (-β) := by
    refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hx (-β)).le
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 hB) A
  exact h1.trans h3

/-- Linear-exponential sharp upper bound: for all $a > 0$ and $x \ge 0$,
$x \exp(-a x) \le (a e)^{-1} = a^{-1} e^{-1}$. -/
theorem mul_exp_neg_mul_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x * exp (-a * x) ≤ a⁻¹ * exp (-1) := by
  have h := rpow_mul_exp_neg_mul_rpow_le ha zero_lt_one zero_lt_one hx
  simp only [rpow_one, mul_one, div_one] at h
  calc
    x * exp (-a * x) ≤ (a * exp 1)⁻¹ := by simpa [one_div] using h
    _ = a⁻¹ * exp (-1) := by rw [mul_inv, exp_neg]

/-- Exact attainment of the linear-exponential bound at $x = a^{-1}$. -/
theorem mul_exp_neg_mul_self {a : ℝ} (ha : 0 < a) :
    a⁻¹ * exp (-a * a⁻¹) = a⁻¹ * exp (-1) := by
  rw [neg_mul, mul_inv_cancel₀ ha.ne']

/-- Chernoff-rate specialization: for every $x \ge 0$, $x \exp(-x / 8) \le 8 e^{-1}$. -/
theorem mul_exp_neg_div_eight_le {x : ℝ} (hx : 0 ≤ x) :
    x * exp (-x / 8) ≤ 8 * exp (-1) := by
  have h := mul_exp_neg_mul_le (a := (8 : ℝ)⁻¹) (by norm_num) hx
  have heq1 : -(8 : ℝ)⁻¹ * x = -x / 8 := by ring
  have heq2 : ((8 : ℝ)⁻¹)⁻¹ = 8 := by norm_num
  rwa [heq1, heq2] at h

/-- Exact attainment of the Chernoff-rate bound $x \exp(-x / 8) \le 8 e^{-1}$ at $x = 8$. -/
theorem mul_exp_neg_div_eight_self :
    (8 : ℝ) * exp (-(8 : ℝ) / 8) = 8 * exp (-1) := by
  norm_num

end PolynomialAbsorptionAndSpecializations

section BernoulliExponentialBounds

/-- Elementary Bernoulli-exponential inequality: for every $p \le 1$ and $n \in \mathbb{N}$,
$(1 - p)^n \le \exp(-n p)$. -/
theorem one_sub_pow_le_exp_neg_mul {p : ℝ} (hp : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n ≤ exp (-(n : ℝ) * p) := by
  have hbase : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have h1 : 1 - p ≤ exp (-p) := by
    have h := add_one_le_exp (-p)
    linarith
  calc
    (1 - p) ^ n ≤ (exp (-p)) ^ n := pow_le_pow_left₀ hbase h1 n
    _ = exp ((n : ℝ) * (-p)) := by rw [← exp_natCast_mul]
    _ = exp (-(n : ℝ) * p) := by
      congr 1
      ring

/-- Strict Bernoulli-exponential inequality: for $p \in (0, 1]$ and $n \ge 1$,
$(1 - p)^n < \exp(-n p)$. -/
theorem one_sub_pow_lt_exp_neg_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - p) ^ n < exp (-(n : ℝ) * p) := by
  have hbase : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1 : 1 - p < exp (-p) := by
    have h := add_one_lt_exp (neg_ne_zero.mpr hp0.ne')
    linarith
  calc
    (1 - p) ^ n < (exp (-p)) ^ n := pow_lt_pow_left₀ h1 hbase (Nat.pos_of_ne_zero (by omega)).ne'
    _ = exp ((n : ℝ) * (-p)) := by rw [← exp_natCast_mul]
    _ = exp (-(n : ℝ) * p) := by
      congr 1
      ring

end BernoulliExponentialBounds

section SharpnessAndWitnesses

/-- Sharpness witness for the exponential-polynomial bound: for every $a, \alpha, \beta > 0$,
there exists $x > 0$ attaining the exact upper bound $(\beta / (a \alpha e))^{\beta / \alpha}$. -/
theorem rpow_mul_exp_neg_mul_rpow_sharp {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    ∃ x > 0, x ^ β * exp (-a * x ^ α) = (β / (a * α * exp 1)) ^ (β / α) :=
  ⟨expPolyMaximizer a α β, expPolyMaximizer_pos ha hα hβ,
    rpow_mul_exp_neg_mul_rpow_eq_max ha hα hβ⟩

/-- No constant strictly smaller than $(\beta / (a \alpha e))^{\beta / \alpha}$ can bound
$x^\beta \exp(-a x^\alpha)$ uniformly on $[0, \infty)$. -/
theorem exists_rpow_mul_exp_neg_mul_rpow_gt_of_lt {a α β C : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hC : C < (β / (a * α * exp 1)) ^ (β / α)) :
    ∃ x > 0, C < x ^ β * exp (-a * x ^ α) := by
  refine ⟨expPolyMaximizer a α β, expPolyMaximizer_pos ha hα hβ, ?_⟩
  rwa [expPolyMaximizer_def, rpow_mul_exp_neg_mul_rpow_eq_max ha hα hβ]

/-- Boundary sharpness for `Real.one_sub_pow_le_exp_neg_mul`: the hypothesis $p \le 1$ cannot be
dropped when $n$ is even, since at $p = 3$ and $n = 2$ we have $(1 - 3)^2 = 4 > \exp(-6)$. -/
theorem exists_one_sub_pow_gt_exp_neg_mul :
    ∃ (p : ℝ) (n : ℕ), 1 < p ∧ exp (-(n : ℝ) * p) < (1 - p) ^ n := by
  refine ⟨3, 2, by norm_num, ?_⟩
  have hexp : exp (-((2 : ℕ) : ℝ) * 3) ≤ 1 := by
    rw [exp_le_one_iff]
    norm_num
  have hpow : (1 - (3 : ℝ)) ^ 2 = 4 := by norm_num
  linarith

end SharpnessAndWitnesses

end Real

end

public section

namespace PaperLib.Real

section FactorialAndGaussianAbsorption

/-- Factorial absorption bound for exponential-power products: for any $u \ge 0$ and
$m \in \mathbb{N}$,
$$u^m \exp(-u) \le m!.$$ -/
theorem pow_mul_exp_neg_le_factorial {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    u ^ m * Real.exp (-u) ≤ (m.factorial : ℝ) := by
  have h1 : u ^ m / (m.factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu m
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have hpos : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have h2 : u ^ m ≤ Real.exp u * (m.factorial : ℝ) := (div_le_iff₀ hfac).mp h1
  linarith

/-- Even-power Gaussian polynomial absorption: for any $a > 0$, $m \in \mathbb{N}$, and
$u \in \mathbb{R}$,
$$u^{2m} \exp(-a u^2) \le m! \, a^{-m}.$$ -/
theorem pow_two_mul_exp_neg_mul_sq_le {a u : ℝ} (ha : 0 < a) (m : ℕ) :
    u ^ (2 * m) * Real.exp (-a * u ^ 2) ≤ (m.factorial : ℝ) * a⁻¹ ^ m := by
  have hfac := pow_mul_exp_neg_le_factorial (u := a * u ^ 2) (by positivity) m
  have hpow : (a * u ^ 2) ^ m = a ^ m * u ^ (2 * m) := by
    rw [mul_pow, ← pow_mul]
  rw [hpow, mul_assoc] at hfac
  calc u ^ (2 * m) * Real.exp (-a * u ^ 2)
      = a⁻¹ ^ m * (a ^ m * (u ^ (2 * m) * Real.exp (-(a * u ^ 2)))) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul, neg_mul]
    _ ≤ a⁻¹ ^ m * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (m.factorial : ℝ) * a⁻¹ ^ m := mul_comm _ _

/-- Odd-power Gaussian polynomial absorption: for any $a > 0$, $m \in \mathbb{N}$, and
$u \in \mathbb{R}$,
$$u^{2m+1} \exp(-a u^2) \le \frac{m! \, a^{-m} + (m + 1)! \, a^{-(m + 1)}}{2}.$$
The inequality holds for all $u \in \mathbb{R}$ without sign restriction. -/
theorem pow_two_mul_add_one_mul_exp_neg_mul_sq_le {a u : ℝ} (ha : 0 < a) (m : ℕ) :
    u ^ (2 * m + 1) * Real.exp (-a * u ^ 2) ≤
      ((m.factorial : ℝ) * a⁻¹ ^ m + ((m + 1).factorial : ℝ) * a⁻¹ ^ (m + 1)) / 2 := by
  have hdiff : 0 ≤ u ^ (2 * m) * (u - 1) ^ 2 := by
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg u) m) (sq_nonneg _)
  have hle : u ^ (2 * m + 1) ≤ (u ^ (2 * m) + u ^ (2 * (m + 1))) / 2 := by
    have hexp : u ^ (2 * m) + u ^ (2 * (m + 1)) - 2 * u ^ (2 * m + 1) =
        u ^ (2 * m) * (u - 1) ^ 2 := by
      have hpow1 : u ^ (2 * (m + 1)) = u ^ (2 * m) * u ^ 2 := by
        rw [Nat.mul_add, mul_one, pow_add]
      have hpow2 : u ^ (2 * m + 1) = u ^ (2 * m) * u := by rw [pow_succ]
      rw [hpow1, hpow2]
      ring
    linarith
  have hm := pow_two_mul_exp_neg_mul_sq_le (a := a) (u := u) ha m
  have hm1 := pow_two_mul_exp_neg_mul_sq_le (a := a) (u := u) ha (m + 1)
  calc u ^ (2 * m + 1) * Real.exp (-a * u ^ 2)
      ≤ ((u ^ (2 * m) + u ^ (2 * (m + 1))) / 2) * Real.exp (-a * u ^ 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (u ^ (2 * m) * Real.exp (-a * u ^ 2) + u ^ (2 * (m + 1)) * Real.exp (-a * u ^ 2)) / 2 := by
        ring
    _ ≤ ((m.factorial : ℝ) * a⁻¹ ^ m + ((m + 1).factorial : ℝ) * a⁻¹ ^ (m + 1)) / 2 := by
        linarith

/-- Tail-retaining exponential-polynomial absorption on $s \ge s_0 > 0$: for any
$c_1 < c_2$, $s_0 > 0$, $k \ge 0$, $s \ge s_0$, and $m \in \mathbb{N}$,
$$k^m \exp(-c_2 k s) \le m! \, \bigl((c_2 - c_1) s_0\bigr)^{-m} \exp(-c_1 k s).$$ -/
theorem pow_mul_exp_neg_mul_le_of_ge {c₁ c₂ s₀ k s : ℝ} (hc : c₁ < c₂) (hs₀ : 0 < s₀)
    (hk : 0 ≤ k) (hs : s₀ ≤ s) (m : ℕ) :
    k ^ m * Real.exp (-c₂ * k * s) ≤
      (m.factorial : ℝ) * (((c₂ - c₁) * s₀)⁻¹) ^ m * Real.exp (-c₁ * k * s) := by
  have hsplit : Real.exp (-c₂ * k * s) =
      Real.exp (-(c₂ - c₁) * k * s) * Real.exp (-c₁ * k * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgap : 0 < (c₂ - c₁) * s₀ := mul_pos (sub_pos.mpr hc) hs₀
  have hdecay : Real.exp (-(c₂ - c₁) * k * s) ≤ Real.exp (-((c₂ - c₁) * s₀ * k)) := by
    apply Real.exp_le_exp.mpr
    have hk_sub : 0 ≤ (c₂ - c₁) * k := mul_nonneg (sub_pos.mpr hc).le hk
    have hmul : (c₂ - c₁) * k * s₀ ≤ (c₂ - c₁) * k * s := mul_le_mul_of_nonneg_left hs hk_sub
    linarith
  have habs := pow_mul_exp_neg_le_factorial (u := (c₂ - c₁) * s₀ * k) (by positivity) m
  have hkm : k ^ m * Real.exp (-((c₂ - c₁) * s₀ * k)) ≤
      (m.factorial : ℝ) * (((c₂ - c₁) * s₀)⁻¹) ^ m := by
    have hpow : k ^ m = (((c₂ - c₁) * s₀)⁻¹) ^ m * ((c₂ - c₁) * s₀ * k) ^ m := by
      rw [← mul_pow]
      congr 1
      field_simp [hgap.ne']
    calc k ^ m * Real.exp (-((c₂ - c₁) * s₀ * k))
        = (((c₂ - c₁) * s₀)⁻¹) ^ m *
            (((c₂ - c₁) * s₀ * k) ^ m * Real.exp (-((c₂ - c₁) * s₀ * k))) := by
          rw [hpow, mul_assoc]
      _ ≤ (((c₂ - c₁) * s₀)⁻¹) ^ m * (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (m.factorial : ℝ) * (((c₂ - c₁) * s₀)⁻¹) ^ m := mul_comm _ _
  calc k ^ m * Real.exp (-c₂ * k * s)
      = (k ^ m * Real.exp (-(c₂ - c₁) * k * s)) * Real.exp (-c₁ * k * s) := by
        rw [hsplit]; ring
    _ ≤ (k ^ m * Real.exp (-((c₂ - c₁) * s₀ * k))) * Real.exp (-c₁ * k * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity))
          (Real.exp_pos _).le
    _ ≤ (m.factorial : ℝ) * (((c₂ - c₁) * s₀)⁻¹) ^ m * Real.exp (-c₁ * k * s) :=
        mul_le_mul_of_nonneg_right hkm (Real.exp_pos _).le

end FactorialAndGaussianAbsorption

end PaperLib.Real

