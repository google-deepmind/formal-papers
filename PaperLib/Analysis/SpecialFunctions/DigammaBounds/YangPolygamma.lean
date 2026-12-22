module

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Yang's Logarithmic Digamma Approximant and Sharp Rational Polygamma Bounds

This module develops Yang's two-weight logarithmic digamma approximant
$$\mathcal{L}(x, a) = \frac{1}{90 a^2 + 2}\log\!\left(x^2 + x + \frac{3a + 1}{3}\right)
  + \frac{45 a^2}{90 a^2 + 2}\log\!\left(x^2 + x + \frac{15a - 1}{45a}\right)$$
for $x \ge 0$ and $a > 1/15$, its exact rational first and second derivatives $\mathcal{L}_x(x, a)$
and $\mathcal{L}_{xx}(x, a)$, their strict parameter monotonicity on $(1/15, \infty)$, and
Zhao, Yang, and Chu's sharp trigamma and tetragamma enclosures on $(0, \infty)$, including the
rational specializations at $a = 2/5$ and $a = 4/5$.

## Main declarations

- `Real.yangDigammaApprox`, `Real.yangDigammaApprox_def`: Yang's logarithmic approximant
  $\mathcal{L}(x, a)$.
- `Real.yangTrigammaApprox`, `Real.yangTrigammaApprox_def`, `Real.yangTetragammaApprox`,
  `Real.yangTetragammaApprox_def`: rational first and second $x$-derivatives $\mathcal{L}_x(x, a)$
  and $\mathcal{L}_{xx}(x, a)$, together with `Real.hasDerivAt_yangDigammaApprox`,
  `Real.hasDerivAt_yangTrigammaApprox`, and the rational specializations
  `Real.yangTrigammaApprox_two_fifths`, `Real.yangTrigammaApprox_four_fifths`,
  `Real.yangTetragammaApprox_two_fifths`, `Real.yangTetragammaApprox_four_fifths`.
- `Real.strictAntiOn_yangTrigammaApprox`, `Real.strictMonoOn_yangTetragammaApprox`:
  strict parameter monotonicity of $a \mapsto \mathcal{L}_x(x, a)$ and
  $a \mapsto \mathcal{L}_{xx}(x, a)$ on $(1/15, \infty)$ for every $x \ge 0$.
- `Real.yangCriticalA1`, `Real.yangCriticalA2`, `Real.existsUnique_yangCriticalA3`,
  `Real.yangCriticalA3`: sharp critical parameters $a_1, a_2, a_3 \in (1/15, \infty)$ with
  $2/5 < a_3 < a_2 < a_1 < 4/5$.
- `Real.yangTrigammaApprox_four_fifths_lt_polygamma_one`,
  `Real.polygamma_one_lt_yangTrigammaApprox_two_fifths`,
  `Real.yangTetragammaApprox_two_fifths_lt_polygamma_two`,
  `Real.polygamma_two_lt_yangTetragammaApprox_four_fifths`: sharp rational trigamma and tetragamma
  bounds on $(0, \infty)$ at $a = 2/5$ and $a = 4/5$ (and via $a_1, a_2, a_3$).

## References

* Tiehong Zhao, Miaokun Wang, *A lower bound for the beta function*, arXiv:2305.02754 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-- **Yang's logarithmic digamma approximant**:
$\mathcal{L}(x, a) = \frac{1}{90 a^2 + 2}\log\!\bigl(x^2 + x + \frac{3a + 1}{3}\bigr)
  + \frac{45 a^2}{90 a^2 + 2}\log\!\bigl(x^2 + x + \frac{15a - 1}{45a}\bigr)$. -/
def yangDigammaApprox (x a : ℝ) : ℝ :=
  (1 / (90 * a ^ 2 + 2)) * log (x ^ 2 + x + (3 * a + 1) / 3) +
    (45 * a ^ 2 / (90 * a ^ 2 + 2)) * log (x ^ 2 + x + (15 * a - 1) / (45 * a))

/-- Definitional unfolding of `Real.yangDigammaApprox`. -/
lemma yangDigammaApprox_def (x a : ℝ) :
    yangDigammaApprox x a =
      (1 / (90 * a ^ 2 + 2)) * log (x ^ 2 + x + (3 * a + 1) / 3) +
        (45 * a ^ 2 / (90 * a ^ 2 + 2)) * log (x ^ 2 + x + (15 * a - 1) / (45 * a)) :=
  rfl

/-- Rational first $x$-derivative $\mathcal{L}_x(x, a)$ of Yang's digamma approximant,
expressed in terms of $u = x^2 + x + 1/3$ and $c = a - 1/(45 a)$. -/
def yangTrigammaApprox (x a : ℝ) : ℝ :=
  let u := x ^ 2 + x + 1 / 3
  let c := a - 1 / (45 * a)
  (2 * x + 1) * (u + c) / (2 * (u ^ 2 + c * u - 1 / 45))

/-- Definitional unfolding of `Real.yangTrigammaApprox`. -/
lemma yangTrigammaApprox_def (x a : ℝ) :
    yangTrigammaApprox x a =
      let u := x ^ 2 + x + 1 / 3
      let c := a - 1 / (45 * a)
      (2 * x + 1) * (u + c) / (2 * (u ^ 2 + c * u - 1 / 45)) :=
  rfl

/-- Rational second $x$-derivative $\mathcal{L}_{xx}(x, a)$ of Yang's digamma approximant,
expressed in terms of $u = x^2 + x + 1/3$ and $c = a - 1/(45 a)$. -/
def yangTetragammaApprox (x a : ℝ) : ℝ :=
  let u := x ^ 2 + x + 1 / 3
  let c := a - 1 / (45 * a)
  let D := u ^ 2 + c * u - 1 / 45
  (2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) / (2 * D ^ 2)

/-- Definitional unfolding of `Real.yangTetragammaApprox`. -/
lemma yangTetragammaApprox_def (x a : ℝ) :
    yangTetragammaApprox x a =
      let u := x ^ 2 + x + 1 / 3
      let c := a - 1 / (45 * a)
      let D := u ^ 2 + c * u - 1 / 45
      (2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) / (2 * D ^ 2) :=
  rfl

private lemma yang_u_ge_third {x : ℝ} (hx : 0 ≤ x) : 1 / 3 ≤ x ^ 2 + x + 1 / 3 := by
  nlinarith

private lemma yang_arg1_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    0 < x ^ 2 + x + (3 * a + 1) / 3 := by
  nlinarith

private lemma yang_arg2_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    0 < x ^ 2 + x + (15 * a - 1) / (45 * a) := by
  have ha0 : 0 < a := by linarith
  have hnum : 0 < 45 * a * (x ^ 2 + x) + (15 * a - 1) := by nlinarith
  have heq : x ^ 2 + x + (15 * a - 1) / (45 * a) =
      (45 * a * (x ^ 2 + x) + (15 * a - 1)) / (45 * a) := by
    field_simp [ha0.ne']
  rw [heq]
  positivity

private lemma yang_denom_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    0 < (x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45 := by
  have ha0 : 0 < a := by linarith
  have h1 := yang_arg1_pos hx ha
  have h2 := yang_arg2_pos hx ha
  have hprod :
      (x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45 =
        (x ^ 2 + x + (3 * a + 1) / 3) * (x ^ 2 + x + (15 * a - 1) / (45 * a)) := by
    field_simp [ha0.ne']
    ring
  rw [hprod]
  exact mul_pos h1 h2

/-- First $x$-derivative of `Real.yangDigammaApprox` on $[0, \infty)$ for $a > 1/15$. -/
theorem hasDerivAt_yangDigammaApprox {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    HasDerivAt (fun t : ℝ ↦ yangDigammaApprox t a) (yangTrigammaApprox x a) x := by
  have ha0 : 0 < a := by linarith
  have hq1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + (3 * a + 1) / 3) (2 * x + 1) x := by
    simpa using (((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).add_const ((3 * a + 1) / 3))
  have hq2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + (15 * a - 1) / (45 * a)) (2 * x + 1) x := by
    simpa using (((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).add_const ((15 * a - 1) / (45 * a)))
  have hlog1 := (hq1.log (yang_arg1_pos hx ha).ne').const_mul (1 / (90 * a ^ 2 + 2))
  have hlog2 := (hq2.log (yang_arg2_pos hx ha).ne').const_mul (45 * a ^ 2 / (90 * a ^ 2 + 2))
  refine (hlog1.add hlog2).congr_deriv ?_
  dsimp only [yangTrigammaApprox]
  have hA : 0 < x ^ 2 + x + (3 * a + 1) / 3 := yang_arg1_pos hx ha
  have hB : 0 < x ^ 2 + x + (15 * a - 1) / (45 * a) := yang_arg2_pos hx ha
  have hC : 0 < 90 * a ^ 2 + 2 := by positivity
  have hprod :
      (x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45 =
        (x ^ 2 + x + (3 * a + 1) / 3) * (x ^ 2 + x + (15 * a - 1) / (45 * a)) := by
    field_simp [ha0.ne']
    ring
  rw [hprod, ← mul_div_mul_comm, ← mul_div_mul_comm,
    div_add_div _ _ (mul_ne_zero hC.ne' hA.ne') (mul_ne_zero hC.ne' hB.ne'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hC.ne' hA.ne') (mul_ne_zero hC.ne' hB.ne'))
      (mul_ne_zero two_ne_zero (mul_ne_zero hA.ne' hB.ne'))]
  field_simp [ha0.ne']
  ring

/-- Second $x$-derivative of `Real.yangDigammaApprox` (derivative of `Real.yangTrigammaApprox`)
on $[0, \infty)$ for $a > 1/15$. -/
theorem hasDerivAt_yangTrigammaApprox {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    HasDerivAt (fun t : ℝ ↦ yangTrigammaApprox t a) (yangTetragammaApprox x a) x := by
  let c := a - 1 / (45 * a)
  let u : ℝ → ℝ := fun t ↦ t ^ 2 + t + 1 / 3
  let D : ℝ → ℝ := fun t ↦ u t ^ 2 + c * u t - 1 / 45
  have hu : ∀ t, HasDerivAt u (2 * t + 1) t := fun t ↦ by
    simpa [u] using ((hasDerivAt_pow 2 t).add (hasDerivAt_id t)).add_const (1 / 3 : ℝ)
  have hnum : HasDerivAt (fun t ↦ (2 * t + 1) * (u t + c))
      (2 * (u x + c) + (2 * x + 1) * (2 * x + 1)) x := by
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    exact (h2x.mul ((hu x).add_const c)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t ↦ 2 * D t) (2 * ((2 * u x + c) * (2 * x + 1))) x := by
    have hD : HasDerivAt D ((2 * u x + c) * (2 * x + 1)) x := by
      have hsq : HasDerivAt (fun t ↦ u t ^ 2) (2 * u x * (2 * x + 1)) x :=
        ((hu x).pow 2).congr_deriv (by ring)
      exact ((hsq.add ((hu x).const_mul c)).sub_const (1 / 45 : ℝ)).congr_deriv (by ring)
    exact hD.const_mul 2
  have hDne : 2 * D x ≠ 0 := mul_ne_zero two_ne_zero (yang_denom_pos hx ha).ne'
  refine (hnum.div hden hDne).congr_deriv ?_
  dsimp only [yangTetragammaApprox, D, u, c]
  have hdD : (x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45 ≠ 0 :=
    (yang_denom_pos hx ha).ne'
  field_simp [hdD]
  ring

/-- Rational specialization of $\mathcal{L}_x(x, a)$ at $a = 2/5$. -/
theorem yangTrigammaApprox_two_fifths (x : ℝ) :
    yangTrigammaApprox x (2 / 5) =
      3 * (1 + 2 * x) * (61 + 90 * x + 90 * x ^ 2) /
        (2 * (11 + 15 * x + 15 * x ^ 2) * (5 + 18 * x + 18 * x ^ 2)) := by
  dsimp only [yangTrigammaApprox]
  have h1 : 11 + 15 * x + 15 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h2 : 5 + 18 * x + 18 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h3 : (x ^ 2 + x + 1 / 3) ^ 2 +
      (2 / 5 - 1 / (45 * (2 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 ≠ 0 := by
    have : (x ^ 2 + x + 1 / 3) ^ 2 +
        (2 / 5 - 1 / (45 * (2 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 =
        (11 + 15 * x + 15 * x ^ 2) * (5 + 18 * x + 18 * x ^ 2) / 270 := by ring
    rw [this]; positivity
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero h3) (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)]
  ring

/-- Rational specialization of $\mathcal{L}_x(x, a)$ at $a = 4/5$. -/
theorem yangTrigammaApprox_four_fifths (x : ℝ) :
    yangTrigammaApprox x (4 / 5) =
      3 * (1 + 2 * x) * (199 + 180 * x + 180 * x ^ 2) /
        (2 * (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2)) := by
  dsimp only [yangTrigammaApprox]
  have h1 : 17 + 15 * x + 15 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h2 : 11 + 36 * x + 36 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h3 : (x ^ 2 + x + 1 / 3) ^ 2 +
      (4 / 5 - 1 / (45 * (4 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 ≠ 0 := by
    have : (x ^ 2 + x + 1 / 3) ^ 2 +
        (4 / 5 - 1 / (45 * (4 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 =
        (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2) / 540 := by ring
    rw [this]; positivity
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero h3) (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)]
  ring

/-- Rational specialization of $\mathcal{L}_{xx}(x, a)$ at $a = 2/5$. -/
theorem yangTetragammaApprox_two_fifths (x : ℝ) :
    yangTetragammaApprox x (2 / 5) =
      -(3 * (4993 + 36546 * x + 110526 * x ^ 2 + 196560 * x ^ 3 +
          219780 * x ^ 4 + 145800 * x ^ 5 + 48600 * x ^ 6) /
        (2 * (11 + 15 * x + 15 * x ^ 2) ^ 2 * (5 + 18 * x + 18 * x ^ 2) ^ 2)) := by
  dsimp only [yangTetragammaApprox]
  have h1 : 11 + 15 * x + 15 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h2 : 5 + 18 * x + 18 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h3 : (x ^ 2 + x + 1 / 3) ^ 2 +
      (2 / 5 - 1 / (45 * (2 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 ≠ 0 := by
    have : (x ^ 2 + x + 1 / 3) ^ 2 +
        (2 / 5 - 1 / (45 * (2 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 =
        (11 + 15 * x + 15 * x ^ 2) * (5 + 18 * x + 18 * x ^ 2) / 270 := by ring
    rw [this]; positivity
  rw [← neg_div, div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 h3))
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1)) (pow_ne_zero 2 h2))]
  ring

/-- Rational specialization of $\mathcal{L}_{xx}(x, a)$ at $a = 4/5$. -/
theorem yangTetragammaApprox_four_fifths (x : ℝ) :
    yangTetragammaApprox x (4 / 5) =
      -(3 * (46537 + 322206 * x + 784446 * x ^ 2 + 1118880 * x ^ 3 +
          1045440 * x ^ 4 + 583200 * x ^ 5 + 194400 * x ^ 6) /
        (2 * (17 + 15 * x + 15 * x ^ 2) ^ 2 * (11 + 36 * x + 36 * x ^ 2) ^ 2)) := by
  dsimp only [yangTetragammaApprox]
  have h1 : 17 + 15 * x + 15 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h2 : 11 + 36 * x + 36 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have h3 : (x ^ 2 + x + 1 / 3) ^ 2 +
      (4 / 5 - 1 / (45 * (4 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 ≠ 0 := by
    have : (x ^ 2 + x + 1 / 3) ^ 2 +
        (4 / 5 - 1 / (45 * (4 / 5))) * (x ^ 2 + x + 1 / 3) - 1 / 45 =
        (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2) / 540 := by ring
    rw [this]; positivity
  rw [← neg_div, div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 h3))
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1)) (pow_ne_zero 2 h2))]
  ring

private lemma yang_c_strictMono {a₁ a₂ : ℝ} (ha₁ : 1 / 15 < a₁) (hlt : a₁ < a₂) :
    a₁ - 1 / (45 * a₁) < a₂ - 1 / (45 * a₂) := by
  have ha₁0 : 0 < a₁ := by linarith
  have ha₂0 : 0 < a₂ := by linarith
  have hdiff : (a₂ - 1 / (45 * a₂)) - (a₁ - 1 / (45 * a₁)) =
      (a₂ - a₁) * (45 * a₁ * a₂ + 1) / (45 * a₁ * a₂) := by
    field_simp [ha₁0.ne', ha₂0.ne']
    ring
  rw [← sub_pos, hdiff]
  have hsub : 0 < a₂ - a₁ := sub_pos.mpr hlt
  positivity

private lemma yang_c_gt_neg_four_fifteenths {a : ℝ} (ha : 1 / 15 < a) :
    -4 / 15 < a - 1 / (45 * a) := by
  have ha0 : 0 < a := by linarith
  have h1 : 0 < 15 * a - 1 := by linarith
  have h2 : 0 < 3 * a + 1 := by linarith
  have hdiff : (a - 1 / (45 * a)) - (-4 / 15) = (15 * a - 1) * (3 * a + 1) / (45 * a) := by
    field_simp [ha0.ne']
    ring
  rw [← sub_pos, hdiff]
  positivity

private lemma yang_denom_c_pos {u c : ℝ} (hu : 1 / 3 ≤ u) (hc : -4 / 15 < c) :
    0 < u ^ 2 + c * u - 1 / 45 := by
  have hu0 : 0 < u := by linarith
  nlinarith

/-- For every fixed $x \ge 0$, the parameter map $a \mapsto \mathcal{L}_x(x, a)$ is strictly
decreasing on $(1/15, \infty)$. -/
theorem strictAntiOn_yangTrigammaApprox {x : ℝ} (hx : 0 ≤ x) :
    StrictAntiOn (yangTrigammaApprox x) (Ioi (1 / 15)) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  let u := x ^ 2 + x + 1 / 3
  let c₁ := a₁ - 1 / (45 * a₁)
  let c₂ := a₂ - 1 / (45 * a₂)
  have hu : 1 / 3 ≤ u := yang_u_ge_third hx
  have hc₁ : -4 / 15 < c₁ := yang_c_gt_neg_four_fifteenths ha₁
  have hc₂ : -4 / 15 < c₂ := yang_c_gt_neg_four_fifteenths ha₂
  have hc12 : c₁ < c₂ := yang_c_strictMono ha₁ hlt
  have hD₁ : 0 < u ^ 2 + c₁ * u - 1 / 45 := yang_denom_c_pos hu hc₁
  have hD₂ : 0 < u ^ 2 + c₂ * u - 1 / 45 := yang_denom_c_pos hu hc₂
  have h2x1 : 0 < 2 * x + 1 := by linarith
  have hdiff : yangTrigammaApprox x a₂ - yangTrigammaApprox x a₁ =
      -(2 * x + 1) * (c₂ - c₁) /
        (90 * (u ^ 2 + c₁ * u - 1 / 45) * (u ^ 2 + c₂ * u - 1 / 45)) := by
    dsimp only [yangTrigammaApprox, u, c₁, c₂]
    rw [div_sub_div _ _ (mul_ne_zero two_ne_zero hD₂.ne') (mul_ne_zero two_ne_zero hD₁.ne'),
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero two_ne_zero hD₂.ne') (mul_ne_zero two_ne_zero hD₁.ne'))
        (mul_ne_zero (mul_ne_zero (by norm_num) hD₁.ne') hD₂.ne')]
    ring
  rw [← sub_lt_zero, hdiff]
  have hsub : 0 < c₂ - c₁ := sub_pos.mpr hc12
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- For every fixed $x \ge 0$, the parameter map $a \mapsto \mathcal{L}_{xx}(x, a)$ is strictly
increasing on $(1/15, \infty)$. -/
theorem strictMonoOn_yangTetragammaApprox {x : ℝ} (hx : 0 ≤ x) :
    StrictMonoOn (yangTetragammaApprox x) (Ioi (1 / 15)) := by
  let u := x ^ 2 + x + 1 / 3
  have hu : 1 / 3 ≤ u := yang_u_ge_third hx
  let phi : ℝ → ℝ := fun c ↦
    let D := u ^ 2 + c * u - 1 / 45
    (2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) / (2 * D ^ 2)
  have hphi_mono : StrictMonoOn phi (Ioi (-4 / 15)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (-4 / 15)) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    · have hD : 0 < u ^ 2 + c * u - 1 / 45 := yang_denom_c_pos hu hc
      dsimp only [phi]
      fun_prop (disch := positivity)
    · rw [interior_Ioi, mem_Ioi] at hc
      have hD : 0 < u ^ 2 + c * u - 1 / 45 := yang_denom_c_pos hu hc
      have hd : HasDerivAt phi
          ((7 * u ^ 2 + (3 * u - 1 / 3) * c - 2 / 3 * u + 1 / 45) /
            (45 * (u ^ 2 + c * u - 1 / 45) ^ 3)) c := by
        have hD' : HasDerivAt (fun s : ℝ ↦ u ^ 2 + s * u - 1 / 45) u c := by
          simpa using ((hasDerivAt_const c (u ^ 2)).add ((hasDerivAt_id c).mul_const u)).sub_const
            (1 / 45 : ℝ)
        have huc : HasDerivAt (fun s : ℝ ↦ u + s) 1 c := (hasDerivAt_id c).const_add u
        have hnum : HasDerivAt
            (fun s : ℝ ↦ 2 * (u + s) * (u ^ 2 + s * u - 1 / 45) -
              (4 * u - 1 / 3) * ((u + s) ^ 2 + 1 / 45))
            ((2 * 1 * (u ^ 2 + c * u - 1 / 45) + 2 * (u + c) * u) -
              (4 * u - 1 / 3) * (2 * (u + c) ^ 1 * 1)) c :=
          ((huc.const_mul 2).mul hD').sub
            (((huc.pow 2).add_const (1 / 45)).const_mul (4 * u - 1 / 3))
        have hden : HasDerivAt (fun s : ℝ ↦ 2 * (u ^ 2 + s * u - 1 / 45) ^ 2)
            (2 * (2 * (u ^ 2 + c * u - 1 / 45) ^ 1 * u)) c :=
          (hD'.pow 2).const_mul 2
        refine (HasDerivAt.div hnum hden (by positivity)).congr_deriv ?_
        field_simp [hD.ne']
        ring
      rw [hd.deriv]
      have h3u : 0 < 3 * u - 1 / 3 := by linarith
      have hc4 : 0 < c + 4 / 15 := by linarith
      have hnum_pos : 0 < 7 * u ^ 2 + (3 * u - 1 / 3) * c - 2 / 3 * u + 1 / 45 := by
        have hsq : 0 ≤ 7 * (u - 11 / 105) ^ 2 := by positivity
        nlinarith
      positivity
  intro a₁ ha₁ a₂ ha₂ hlt
  exact hphi_mono (yang_c_gt_neg_four_fifteenths ha₁) (yang_c_gt_neg_four_fifteenths ha₂)
    (yang_c_strictMono ha₁ hlt)

/-- Critical upper parameter $a_1 = (40 + 3\sqrt{205}) / 105$ in Zhao, Yang, and Chu's sharp
polygamma bounds, satisfying $c(a_1) = 16/21$. -/
def yangCriticalA1 : ℝ := (40 + 3 * sqrt 205) / 105

/-- Critical lower trigamma parameter $a_2$ in Zhao, Yang, and Chu's sharp polygamma bounds,
satisfying $\mathcal{L}_x(0, a_2) = \psi'(1) = \pi^2/6$. -/
def yangCriticalA2 : ℝ :=
  (45 - 4 * Real.pi ^ 2 + 3 * sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405)) /
    (30 * (Real.pi ^ 2 - 9))

/-- Characteristic identity $c(a_1) = a_1 - 1/(45 a_1) = 16/21$ for `Real.yangCriticalA1`. -/
lemma yangCriticalA1_c : yangCriticalA1 - 1 / (45 * yangCriticalA1) = 16 / 21 := by
  dsimp only [yangCriticalA1]
  have hsq : sqrt 205 ^ 2 = 205 := sq_sqrt (by norm_num)
  have ha1_pos : 0 < (40 + 3 * sqrt 205) / 105 := by positivity
  field_simp [ha1_pos.ne']
  have hexp : (40 + 3 * sqrt 205) ^ 2 = 1600 + 240 * sqrt 205 + 9 * sqrt 205 ^ 2 := by ring
  rw [hexp, hsq]
  ring

private lemma yangCriticalA1_bounds : 2 / 5 < yangCriticalA1 ∧ yangCriticalA1 < 4 / 5 := by
  have h14 : (14 : ℝ) < sqrt 205 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h15 : sqrt 205 < 14 + 2 / 5 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 + 2 / 5)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp only [yangCriticalA1]
  constructor <;> linarith

private lemma pi_sq_bounds : (98696 : ℝ) / 10000 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 98697 / 10000 := by
  have hlo : (3141592 : ℝ) / 1000000 < Real.pi := by
    have := pi_gt_d6; linarith
  have hhi : Real.pi < 31416 / 10000 := by
    have := pi_lt_d4; linarith
  constructor <;> nlinarith

private lemma yangCriticalA2_c :
    yangCriticalA2 - 1 / (45 * yangCriticalA2) =
      (45 - 4 * Real.pi ^ 2) / (15 * (Real.pi ^ 2 - 9)) := by
  obtain ⟨hpi_lo, _⟩ := pi_sq_bounds
  have hdisc_pos : 0 < 4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 := by
    have : 4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 = (2 * Real.pi ^ 2 - 20) ^ 2 + 5 := by ring
    rw [this]; positivity
  have hsq : sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405) ^ 2 =
      4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 :=
    sq_sqrt hdisc_pos.le
  have hden : 0 < 30 * (Real.pi ^ 2 - 9) := by linarith
  have hnum : 0 < 45 - 4 * Real.pi ^ 2 + 3 * sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405) := by
    have hgt : 2 / 5 < sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405) := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      exact sqrt_lt_sqrt (by norm_num) (by nlinarith)
    linarith
  dsimp only [yangCriticalA2]
  set S := sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405)
  have hS : S ^ 2 = 4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 := hsq
  have hpi9 : Real.pi ^ 2 - 9 ≠ 0 := by linarith
  have hN : 45 - 4 * Real.pi ^ 2 + 3 * S ≠ 0 := hnum.ne'
  field_simp [hpi9, hN]
  have hexp : (45 - 4 * Real.pi ^ 2 + 3 * S) ^ 2 =
      (45 - 4 * Real.pi ^ 2) ^ 2 + 6 * (45 - 4 * Real.pi ^ 2) * S + 9 * S ^ 2 := by ring
  rw [hexp, hS]
  ring

private lemma yangCriticalA2_c_bounds :
    (423 : ℝ) / 1000 < yangCriticalA2 - 1 / (45 * yangCriticalA2) ∧
      yangCriticalA2 - 1 / (45 * yangCriticalA2) < 424 / 1000 := by
  rw [yangCriticalA2_c]
  obtain ⟨hlo, hhi⟩ := pi_sq_bounds
  set P := Real.pi ^ 2
  clear_value P
  have hden : 0 < 15 * (P - 9) := by linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  have heq1 : (423 : ℝ) / 1000 * (15 * (P - 9)) = 1269 / 200 * P - 11421 / 200 := by ring
  have heq2 : (424 : ℝ) / 1000 * (15 * (P - 9)) = 159 / 25 * P - 1431 / 25 := by ring
  rw [heq1, heq2]
  constructor <;> linarith

private lemma yangCriticalA2_bounds : 2 / 5 < yangCriticalA2 ∧ yangCriticalA2 < yangCriticalA1 := by
  obtain ⟨hc2_lo, hc2_hi⟩ := yangCriticalA2_c_bounds
  have h25 : 2 / 5 - 1 / (45 * (2 / 5)) < yangCriticalA2 - 1 / (45 * yangCriticalA2) := by
    linarith
  have ha1 : yangCriticalA2 - 1 / (45 * yangCriticalA2) <
      yangCriticalA1 - 1 / (45 * yangCriticalA1) := by
    rw [yangCriticalA1_c]; linarith
  have ha2_gt : 1 / 15 < yangCriticalA2 := by
    by_contra hle
    push Not at hle
    have hpos : 0 < yangCriticalA2 := by
      obtain ⟨hpi_lo, _⟩ := pi_sq_bounds
      have hdisc_pos : 0 < 4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 := by
        have : 4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405 = (2 * Real.pi ^ 2 - 20) ^ 2 + 5 := by ring
        rw [this]; positivity
      have hgt : 2 / 5 < sqrt (4 * Real.pi ^ 4 - 80 * Real.pi ^ 2 + 405) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
        exact sqrt_lt_sqrt (by norm_num) (by nlinarith)
      dsimp only [yangCriticalA2]
      exact div_pos (by linarith) (by linarith)
    have hsub : yangCriticalA2 - 1 / (45 * yangCriticalA2) ≤ -4 / 15 := by
      have : yangCriticalA2 - 1 / (45 * yangCriticalA2) - (-4 / 15) =
          (15 * yangCriticalA2 - 1) * (3 * yangCriticalA2 + 1) / (45 * yangCriticalA2) := by
        field_simp [hpos.ne']
        ring
      have hneg :
          (15 * yangCriticalA2 - 1) * (3 * yangCriticalA2 + 1) / (45 * yangCriticalA2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      linarith
    linarith
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · rw [h_eq] at h25; linarith
    · linarith [yang_c_strictMono ha2_gt hlt]
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · rw [h_eq] at ha1; linarith
    · have ha1_gt : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
      linarith [yang_c_strictMono ha1_gt hlt]

private lemma yangTrigammaApprox_zero_eq {a : ℝ} (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    yangTrigammaApprox 0 a = 15 * (3 * c + 1) / (2 * (15 * c + 4)) := by
  dsimp only [yangTrigammaApprox]
  have hc : -4 / 15 < a - 1 / (45 * a) := yang_c_gt_neg_four_fifteenths ha
  have h1 : 15 * (a - 1 / (45 * a)) + 4 ≠ 0 := by linarith
  have h2 : (0 ^ 2 + 0 + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (0 ^ 2 + 0 + 1 / 3) - 1 / 45 ≠ 0 := by
    have : (0 ^ 2 + 0 + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (0 ^ 2 + 0 + 1 / 3) - 1 / 45 =
        (15 * (a - 1 / (45 * a)) + 4) / 45 := by ring
    rw [this]; positivity
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero h2) (mul_ne_zero two_ne_zero h1)]
  ring

private lemma yangTrigammaApprox_zero_a2 : yangTrigammaApprox 0 yangCriticalA2 = polygamma 1 1 := by
  have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
  rw [yangTrigammaApprox_zero_eq ha2, yangCriticalA2_c, polygamma_one_one]
  obtain ⟨hpi_lo, _⟩ := pi_sq_bounds
  have hP : Real.pi ^ 2 - 9 ≠ 0 := by linarith
  field_simp [hP]
  ring

private lemma yangTetragammaApprox_zero_eq {a : ℝ} (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    yangTetragammaApprox 0 a = -15 * (45 * c ^ 2 + 36 * c + 10) / (2 * (15 * c + 4) ^ 2) := by
  dsimp only [yangTetragammaApprox]
  have hc : -4 / 15 < a - 1 / (45 * a) := yang_c_gt_neg_four_fifteenths ha
  have h1 : 15 * (a - 1 / (45 * a)) + 4 ≠ 0 := by linarith
  have h2 : (0 ^ 2 + 0 + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (0 ^ 2 + 0 + 1 / 3) - 1 / 45 ≠ 0 := by
    have : (0 ^ 2 + 0 + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (0 ^ 2 + 0 + 1 / 3) - 1 / 45 =
        (15 * (a - 1 / (45 * a)) + 4) / 45 := by ring
    rw [this]; positivity
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 h2))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1))]
  ring

private lemma yangTetragammaApprox_zero_two_fifths :
    yangTetragammaApprox 0 (2 / 5) = -14979 / 6050 := by
  rw [yangTetragammaApprox_two_fifths]; norm_num

private lemma yangTetragammaApprox_zero_a2_gt :
    -234 / 100 < yangTetragammaApprox 0 yangCriticalA2 := by
  have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
  rw [yangTetragammaApprox_zero_eq ha2]
  obtain ⟨hc_lo, hc_hi⟩ := yangCriticalA2_c_bounds
  set c := yangCriticalA2 - 1 / (45 * yangCriticalA2)
  have hden : 0 < 2 * (15 * c + 4) ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hden]
  nlinarith

private lemma polygamma_two_one_bounds :
    -242 / 100 < polygamma 2 1 ∧ polygamma 2 1 < -238 / 100 := by
  have hs := hasSum_polygamma_of_pos (by omega : 1 ≤ 2) zero_lt_one
  have hs' : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) (-polygamma 2 1 / 2) := by
    rw [show -polygamma 2 1 / 2 = -1 / 2 * polygamma 2 1 by ring]
    refine (hs.mul_left (-1 / 2)).congr_fun fun k ↦ ?_
    rw [Nat.factorial_two]
    push_cast
    ring
  have hlo : (119 : ℝ) / 100 < -polygamma 2 1 / 2 := by
    have hsum6 : (119 : ℝ) / 100 < ∑ k ∈ Finset.range 6, 1 / ((k : ℝ) + 1) ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have hle6 := sum_le_hasSum (Finset.range 6) (fun k _ ↦ by positivity) hs'
    linarith
  have hhi : -polygamma 2 1 / 2 < 121 / 100 := by
    have htail_tel : HasSum (fun k : ℕ ↦ 1 / (((k + 8 : ℕ) : ℝ) * (k + 9)) -
        1 / (((k + 9 : ℕ) : ℝ) * (k + 10))) (1 / 72) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h1 : 0 < ((k + 8 : ℕ) : ℝ) * (k + 9) := by push_cast; positivity
        have h2 : ((k + 8 : ℕ) : ℝ) * (k + 9) ≤ ((k + 9 : ℕ) : ℝ) * (k + 10) := by
          push_cast; nlinarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)]
      have hpart (N : ℕ) : ∑ k ∈ Finset.range N, (1 / (((k + 8 : ℕ) : ℝ) * (k + 9)) -
          1 / (((k + 9 : ℕ) : ℝ) * (k + 10))) =
          1 / 72 - 1 / (((N + 8 : ℕ) : ℝ) * (N + 9)) := by
        have := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (((k + 8 : ℕ) : ℝ) * (k + 9))) N
        simp only [Nat.cast_zero] at this
        rw [show (1 : ℝ) / 72 = 1 / (((0 + 8 : ℕ) : ℝ) * (0 + 9)) by norm_num, ← this]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ ↦ 1 / (((N + 8 : ℕ) : ℝ) * (N + 9))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have hn : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        refine Filter.tendsto_atTop_mono (fun N : ℕ ↦ ?_) hn
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
      simpa using tendsto_const_nhds.sub hlim
    have htail_shift := (hasSum_nat_add_iff' 8).mpr hs'
    have hterm_le (k : ℕ) : 1 / (((k + 8 : ℕ) : ℝ) + 1) ^ 3 ≤
        1 / (((k + 8 : ℕ) : ℝ) * (k + 9)) - 1 / (((k + 9 : ℕ) : ℝ) * (k + 10)) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : 0 < (((k + 8 : ℕ) : ℝ) + 1) ^ 3 := by push_cast; positivity
      have h2 : 0 < ((k + 8 : ℕ) : ℝ) * (k + 9) := by push_cast; positivity
      have h3 : 0 < ((k + 9 : ℕ) : ℝ) * (k + 10) := by push_cast; positivity
      have heq : 1 / (((k + 8 : ℕ) : ℝ) * (k + 9)) - 1 / (((k + 9 : ℕ) : ℝ) * (k + 10)) =
          2 / (((k + 8 : ℕ) : ℝ) * (k + 9) * (k + 10)) := by
        rw [div_sub_div _ _ h2.ne' h3.ne',
          div_eq_div_iff (mul_ne_zero h2.ne' h3.ne')
            (mul_ne_zero h2.ne' (by positivity))]
        push_cast; ring
      rw [heq, div_le_div_iff₀ h1 (by positivity)]
      push_cast
      have hid : 2 * ((k : ℝ) + 8 + 1) ^ 3 - 1 * (((k : ℝ) + 8) * ((k : ℝ) + 9) * ((k : ℝ) + 10)) =
          ((k : ℝ) + 9) * ((k : ℝ) ^ 2 + 18 * (k : ℝ) + 82) := by ring
      have hpos : 0 ≤ ((k : ℝ) + 9) * ((k : ℝ) ^ 2 + 18 * (k : ℝ) + 82) := by positivity
      linarith
    have htail_le := hasSum_le hterm_le htail_shift htail_tel
    have hsplit := hs'.summable.sum_add_tsum_nat_add 8
    rw [hs'.tsum_eq] at hsplit
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_div, Nat.cast_add,
      Nat.cast_ofNat] at hsplit htail_le
    norm_num at hsplit htail_le
    linarith
  constructor <;> linarith

/-- Existence and uniqueness of the critical tetragamma parameter $a_3 \in (1/15, \infty)$
solving $\mathcal{L}_{xx}(0, a_3) = \psi''(1)$. -/
theorem existsUnique_yangCriticalA3 :
    ∃! a : ℝ, a ∈ Ioi (1 / 15) ∧ yangTetragammaApprox 0 a = polygamma 2 1 := by
  have hmono := strictMonoOn_yangTetragammaApprox le_rfl
  have hcont : ContinuousOn (yangTetragammaApprox 0) (Icc (2 / 5) yangCriticalA2) := by
    intro a ha
    have ha15 : 1 / 15 < a := by linarith [ha.1]
    have hd : (0 ^ 2 + 0 + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (0 ^ 2 + 0 + 1 / 3) - 1 / 45 ≠ 0 :=
      (yang_denom_pos le_rfl ha15).ne'
    have ha0 : a ≠ 0 := by linarith
    change ContinuousWithinAt (fun s : ℝ ↦
      let u := (0 : ℝ) ^ 2 + 0 + 1 / 3
      let c := s - 1 / (45 * s)
      let D := u ^ 2 + c * u - 1 / 45
      (2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) / (2 * D ^ 2))
      (Icc (2 / 5) yangCriticalA2) a
    fun_prop (disch := positivity)
  have hle_ab : (2 : ℝ) / 5 ≤ yangCriticalA2 := yangCriticalA2_bounds.1.le
  obtain ⟨hpsi_lo, hpsi_hi⟩ := polygamma_two_one_bounds
  have hfa : yangTetragammaApprox 0 (2 / 5) ≤ polygamma 2 1 := by
    rw [yangTetragammaApprox_zero_two_fifths]; linarith
  have hfb : polygamma 2 1 ≤ yangTetragammaApprox 0 yangCriticalA2 := by
    linarith [yangTetragammaApprox_zero_a2_gt]
  obtain ⟨a₃, ha₃_mem, ha₃_eq⟩ := intermediate_value_Icc hle_ab hcont ⟨hfa, hfb⟩
  have ha₃_gt : (1 : ℝ) / 15 < a₃ := by linarith [ha₃_mem.1]
  refine ⟨a₃, ⟨ha₃_gt, ha₃_eq⟩, ?_⟩
  rintro a ⟨ha_mem, ha_eq⟩
  exact hmono.injOn ha_mem ha₃_gt (ha_eq.trans ha₃_eq.symm)

/-- Critical tetragamma parameter $a_3 \in (2/5, a_2)$ solving
$\mathcal{L}_{xx}(0, a_3) = \psi''(1)$. -/
def yangCriticalA3 : ℝ := existsUnique_yangCriticalA3.choose

/-- Defining equation $\mathcal{L}_{xx}(0, a_3) = \psi''(1)$ for `Real.yangCriticalA3`. -/
@[simp]
lemma yangTetragammaApprox_zero_yangCriticalA3 :
    yangTetragammaApprox 0 yangCriticalA3 = polygamma 2 1 :=
  existsUnique_yangCriticalA3.choose_spec.1.2

private lemma yangCriticalA3_spec :
    yangCriticalA3 ∈ Ioi (1 / 15) ∧ yangTetragammaApprox 0 yangCriticalA3 = polygamma 2 1 :=
  existsUnique_yangCriticalA3.choose_spec.1

private lemma yangCriticalA3_bounds : 2 / 5 < yangCriticalA3 ∧ yangCriticalA3 < yangCriticalA2 := by
  have hmono := strictMonoOn_yangTetragammaApprox le_rfl
  obtain ⟨ha3_mem, ha3_eq⟩ := yangCriticalA3_spec
  obtain ⟨hpsi_lo, hpsi_hi⟩ := polygamma_two_one_bounds
  have ha2_mem : yangCriticalA2 ∈ Ioi (1 / 15) := by
    rw [mem_Ioi]; linarith [yangCriticalA2_bounds.1]
  have h25_mem : (2 : ℝ) / 5 ∈ Ioi (1 / 15) := by norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · rw [h_eq, yangTetragammaApprox_zero_two_fifths] at ha3_eq; linarith
    · have := hmono ha3_mem h25_mem hlt
      rw [ha3_eq, yangTetragammaApprox_zero_two_fifths] at this; linarith
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · have hgt := yangTetragammaApprox_zero_a2_gt
      rw [h_eq, ha3_eq] at hgt; linarith
    · have := hmono ha2_mem ha3_mem hlt
      rw [ha3_eq] at this; linarith [yangTetragammaApprox_zero_a2_gt]

private lemma polygamma_one_add_one_bounds {x : ℝ} (hx : 0 < x) :
    0 < polygamma 1 (x + 1) ∧ polygamma 1 (x + 1) ≤ 1 / x := by
  refine ⟨by simpa using neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 1) (by linarith), ?_⟩
  have hs := hasSum_polygamma_of_pos (by omega : 1 ≤ 1) (by linarith : 0 < x + 1)
  have hs' : HasSum (fun k : ℕ ↦ 1 / (x + 1 + k) ^ 2) (polygamma 1 (x + 1)) := by
    refine hs.congr_fun fun k ↦ ?_
    simp
  have htel : HasSum (fun k : ℕ ↦ 1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ))) (1 / x) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by push_cast; linarith))]
    have hpart (N : ℕ) : ∑ k ∈ Finset.range N, (1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ))) =
        1 / x - 1 / (x + N) := by
      have := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (x + k)) N
      simpa using this
    simp_rw [hpart]
    have hlim : Tendsto (fun N : ℕ ↦ 1 / (x + N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hlim
  refine hasSum_le (fun k ↦ ?_) hs' htel
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < x + 1 + k := by linarith
  have h2 : 0 < x + k := by linarith
  have h3 : 0 < x + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have heq : 1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ)) =
      1 / ((x + k) * (x + ((k + 1 : ℕ) : ℝ))) := by
    field_simp [h2.ne', h3.ne']; push_cast; ring
  rw [heq]
  exact one_div_le_one_div_of_le (by push_cast; positivity) (by push_cast; nlinarith)

private lemma polygamma_two_add_one_bounds {x : ℝ} (hx : 0 < x) :
    -2 / x ^ 2 ≤ polygamma 2 (x + 1) ∧ polygamma 2 (x + 1) < 0 := by
  refine ⟨?_, ?_⟩
  · have hs := hasSum_polygamma_of_pos (by omega : 1 ≤ 2) (by linarith : 0 < x + 1)
    have hs' : HasSum (fun k : ℕ ↦ 1 / (x + 1 + k) ^ 3) (-polygamma 2 (x + 1) / 2) := by
      rw [show -polygamma 2 (x + 1) / 2 = -1 / 2 * polygamma 2 (x + 1) by ring]
      refine (hs.mul_left (-1 / 2)).congr_fun fun k ↦ ?_
      rw [Nat.factorial_two]; push_cast; ring
    have htel : HasSum (fun k : ℕ ↦ 1 / (x + k) ^ 2 - 1 / (x + ((k + 1 : ℕ) : ℝ)) ^ 2)
        (1 / x ^ 2) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
          (by push_cast; nlinarith))]
      have hpart (N : ℕ) :
          ∑ k ∈ Finset.range N, (1 / (x + k) ^ 2 - 1 / (x + ((k + 1 : ℕ) : ℝ)) ^ 2) =
            1 / x ^ 2 - 1 / (x + N) ^ 2 := by
        have := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (x + k) ^ 2) N
        simpa using this
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ ↦ 1 / (x + N) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop))
      simpa using tendsto_const_nhds.sub hlim
    have hle := hasSum_le (fun k ↦ ?_) hs' htel
    · linarith [show -2 / x ^ 2 = -(2 * (1 / x ^ 2)) by ring]
    · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : 0 < x + 1 + k := by linarith
      have h2 : 0 < x + k := by linarith
      have h3 : 0 < x + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have heq : 1 / (x + k) ^ 2 - 1 / (x + ((k + 1 : ℕ) : ℝ)) ^ 2 =
          (2 * (x + k) + 1) / ((x + k) ^ 2 * (x + ((k + 1 : ℕ) : ℝ)) ^ 2) := by
        rw [div_sub_div _ _ (pow_ne_zero 2 h2.ne') (pow_ne_zero 2 h3.ne'),
          div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h2.ne') (pow_ne_zero 2 h3.ne'))
            (mul_ne_zero (pow_ne_zero 2 h2.ne') (pow_ne_zero 2 h3.ne'))]
        push_cast; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
  · have hpos := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) (by linarith : 0 < x + 1)
    linarith [show (-1 : ℝ) ^ (2 + 1) * polygamma 2 (x + 1) = -polygamma 2 (x + 1) by ring]

private lemma tendsto_yangTrigammaApprox_nat (x : ℝ) {a : ℝ} (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ yangTrigammaApprox (x + N) a) atTop (𝓝 0) := by
  have hc : -4 / 15 < a - 1 / (45 * a) := yang_c_gt_neg_four_fifteenths ha
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hbound :
      Tendsto (fun N : ℕ ↦ 1 / (x + (N : ℝ)) * (3 * (|a - 1 / (45 * a)| + 3))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlim).mul_const
      (3 * (|a - 1 / (45 * a)| + 3)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hlim.eventually_ge_atTop 1] with N hN
  dsimp only [yangTrigammaApprox]
  set y := x + (N : ℝ)
  set c := a - 1 / (45 * a)
  have hy1 : 1 ≤ y := hN
  have hu : 1 / 3 ≤ y ^ 2 + y + 1 / 3 := by nlinarith
  have hD : 0 < (y ^ 2 + y + 1 / 3) ^ 2 + c * (y ^ 2 + y + 1 / 3) - 1 / 45 :=
    yang_denom_c_pos hu hc
  have hD_ge : y ^ 4 ≤ 2 * ((y ^ 2 + y + 1 / 3) ^ 2 + c * (y ^ 2 + y + 1 / 3) - 1 / 45) := by
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hnum_nn : 0 ≤ (2 * y + 1) * (y ^ 2 + y + 1 / 3 + c) := by nlinarith
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (by positivity))]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by linarith)]
  have hc_abs : c ≤ |c| := le_abs_self c
  nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]

private lemma tendsto_yangTetragammaApprox_nat (x : ℝ) {a : ℝ} (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ yangTetragammaApprox (x + N) a) atTop (𝓝 0) := by
  have hc : -4 / 15 < a - 1 / (45 * a) := yang_c_gt_neg_four_fifteenths ha
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hbound :
      Tendsto (fun N : ℕ ↦ 1 / (x + (N : ℝ)) * (400 * (|a - 1 / (45 * a)| + 4) ^ 2 + 40))
        atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlim).mul_const
      (400 * (|a - 1 / (45 * a)| + 4) ^ 2 + 40))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hlim.eventually_ge_atTop 1] with N hN
  dsimp only [yangTetragammaApprox]
  set y := x + (N : ℝ)
  set c := a - 1 / (45 * a)
  set u := y ^ 2 + y + 1 / 3
  set D := u ^ 2 + c * u - 1 / 45
  have hy1 : 1 ≤ y := hN
  have hu : 1 / 3 ≤ u := by dsimp only [u]; nlinarith
  have hD : 0 < D := yang_denom_c_pos hu hc
  have hD_ge : y ^ 4 ≤ 2 * D := by dsimp only [D, u]; nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hu_le : u ≤ 3 * y ^ 2 := by dsimp only [u]; nlinarith
  have hD_sub : D ≤ u ^ 2 + (|c| + 4) * u := by
    dsimp only [D]; nlinarith [le_abs_self c, abs_nonneg c]
  clear_value y c u D
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * D ^ 2)]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by linarith)]
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hy24 : y ^ 2 ≤ y ^ 4 := by nlinarith [sq_nonneg y]
  have hu_sq : u ^ 2 ≤ 9 * y ^ 4 := by
    calc u ^ 2 ≤ (3 * y ^ 2) ^ 2 := by gcongr
      _ = 9 * y ^ 4 := by ring
  have hc4_ge : 1 ≤ |c| + 4 := by linarith [abs_nonneg c]
  have hD_le : D ≤ 12 * (|c| + 4) * y ^ 4 := by
    have h1 : 9 * y ^ 4 ≤ 9 * (|c| + 4) * y ^ 4 := by
      calc 9 * y ^ 4 = (9 * 1) * y ^ 4 := by ring
        _ ≤ (9 * (|c| + 4)) * y ^ 4 := by gcongr
    have h2 : (|c| + 4) * (3 * y ^ 2) ≤ 3 * (|c| + 4) * y ^ 4 := by
      calc (|c| + 4) * (3 * y ^ 2) = 3 * (|c| + 4) * y ^ 2 := by ring
        _ ≤ 3 * (|c| + 4) * y ^ 4 := by gcongr
    have h3 : (|c| + 4) * u ≤ (|c| + 4) * (3 * y ^ 2) := by gcongr
    linarith
  have hnum_abs : |2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)| ≤
      2 * (u + |c|) * D + (4 * u + 1 / 3) * ((u + |c|) ^ 2 + 1 / 45) := by
    calc |2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)|
      _ ≤ |2 * (u + c) * D| + |(4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)| := abs_sub _ _
      _ = 2 * |u + c| * D + |4 * u - 1 / 3| * ((u + c) ^ 2 + 1 / 45) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hD,
            abs_of_pos (by positivity : 0 < (u + c) ^ 2 + 1 / 45)]
      _ ≤ 2 * (u + |c|) * D + (4 * u + 1 / 3) * ((u + |c|) ^ 2 + 1 / 45) := by
          have h1 : |u + c| ≤ u + |c| := by
            simpa [abs_of_pos (by linarith : 0 < u)] using abs_add_le u c
          have h2 : |4 * u - 1 / 3| ≤ 4 * u + 1 / 3 := by
            rw [abs_of_pos (by linarith)]; linarith
          have h3 : (u + c) ^ 2 ≤ (u + |c|) ^ 2 := by
            have hprod : 0 ≤ (|c| - c) * (2 * u + |c| + c) :=
              mul_nonneg (sub_nonneg.mpr (le_abs_self c)) (by linarith [neg_abs_le c])
            linarith [show (u + |c|) ^ 2 - (u + c) ^ 2 = (|c| - c) * (2 * u + |c| + c) by ring]
          have h4 : 0 ≤ (u + c) ^ 2 + 1 / 45 := by positivity
          have h5 : (u + c) ^ 2 + 1 / 45 ≤ (u + |c|) ^ 2 + 1 / 45 := by linarith
          gcongr
  have hu_plus_c : u + |c| ≤ 3 * (|c| + 4) * y ^ 2 := by
    calc u + |c| ≤ 3 * y ^ 2 + (|c| + 4) * 1 := by linarith
      _ ≤ 3 * y ^ 2 + (|c| + 4) * y ^ 2 := by gcongr
      _ = (|c| + 7) * y ^ 2 := by ring
      _ ≤ (3 * (|c| + 4)) * y ^ 2 := by gcongr; linarith [abs_nonneg c]
  have hnum_le : |2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)| ≤
      (200 * (|c| + 4) ^ 2 + 20) * y ^ 6 := by
    have h0 : 0 ≤ u + |c| := by linarith [abs_nonneg c]
    have h1 : 2 * (u + |c|) * D ≤ 72 * (|c| + 4) ^ 2 * y ^ 6 := by
      calc 2 * (u + |c|) * D ≤ 2 * (3 * (|c| + 4) * y ^ 2) * (12 * (|c| + 4) * y ^ 4) := by
            gcongr
        _ = 72 * (|c| + 4) ^ 2 * y ^ 6 := by ring
    have ha' : 4 * u + 1 / 3 ≤ 13 * y ^ 2 := by linarith
    have hy4 : 1 / 45 ≤ y ^ 4 := by linarith
    have hb' : (u + |c|) ^ 2 + 1 / 45 ≤ (9 * (|c| + 4) ^ 2 + 1) * y ^ 4 := by
      have hsq' : (u + |c|) ^ 2 ≤ (3 * (|c| + 4) * y ^ 2) ^ 2 := by gcongr
      calc (u + |c|) ^ 2 + 1 / 45 ≤ (3 * (|c| + 4) * y ^ 2) ^ 2 + y ^ 4 := by linarith
        _ = (9 * (|c| + 4) ^ 2 + 1) * y ^ 4 := by ring
    have h2 : (4 * u + 1 / 3) * ((u + |c|) ^ 2 + 1 / 45) ≤
        (117 * (|c| + 4) ^ 2 + 13) * y ^ 6 := by
      calc (4 * u + 1 / 3) * ((u + |c|) ^ 2 + 1 / 45)
        _ ≤ (13 * y ^ 2) * ((9 * (|c| + 4) ^ 2 + 1) * y ^ 4) := by gcongr
        _ = (117 * (|c| + 4) ^ 2 + 13) * y ^ 6 := by ring
    have h189 : 189 * (|c| + 4) ^ 2 + 13 ≤ 200 * (|c| + 4) ^ 2 + 20 := by
      linarith [sq_nonneg (|c| + 4)]
    calc |2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)|
      _ ≤ 2 * (u + |c|) * D + (4 * u + 1 / 3) * ((u + |c|) ^ 2 + 1 / 45) := hnum_abs
      _ ≤ 72 * (|c| + 4) ^ 2 * y ^ 6 + (117 * (|c| + 4) ^ 2 + 13) * y ^ 6 := add_le_add h1 h2
      _ = (189 * (|c| + 4) ^ 2 + 13) * y ^ 6 := by ring
      _ ≤ (200 * (|c| + 4) ^ 2 + 20) * y ^ 6 := by gcongr
  have hy7 : y ^ 7 ≤ 2 * (2 * D ^ 2) := by
    have hy78 : y ^ 7 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
    have hy8D : y ^ 8 ≤ 4 * D ^ 2 := by
      calc y ^ 8 = (y ^ 4) ^ 2 := by ring
        _ ≤ (2 * D) ^ 2 := by gcongr
        _ = 4 * D ^ 2 := by ring
    linarith
  calc |2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)| * y
    _ ≤ ((200 * (|c| + 4) ^ 2 + 20) * y ^ 6) * y := by gcongr
    _ = (200 * (|c| + 4) ^ 2 + 20) * y ^ 7 := by ring
    _ ≤ (200 * (|c| + 4) ^ 2 + 20) * (2 * (2 * D ^ 2)) := by gcongr
    _ = 1 * (400 * (|c| + 4) ^ 2 + 40) * (2 * D ^ 2) := by ring

private def yangQuarticQ (T c : ℝ) : ℝ :=
  T ^ 4 + (2 * c - 2 / 3) * T ^ 3 + (c ^ 2 + 13 / 45) * T ^ 2 -
    (45 * c ^ 2 + 6 * c + 20) / 135 * T + (15 * c + 4) ^ 2 / 2025

private lemma yangQuarticQ_eq_mul (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    let u0 := x ^ 2 + x + 1 / 3
    let u1 := (x + 1) ^ 2 + (x + 1) + 1 / 3
    let c := a - 1 / (45 * a)
    yangQuarticQ ((x + 1) ^ 2) c = (u0 ^ 2 + c * u0 - 1 / 45) * (u1 ^ 2 + c * u1 - 1 / 45) := by
  dsimp only [yangQuarticQ]
  field_simp [ha]
  ring

private lemma yangQuarticQ_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    0 < yangQuarticQ ((x + 1) ^ 2) (a - 1 / (45 * a)) := by
  rw [yangQuarticQ_eq_mul x (by linarith : a ≠ 0)]
  exact mul_pos (yang_denom_pos hx ha) (yang_denom_pos (by linarith) ha)

private lemma yang_delta1_eq_of_pos {x a : ℝ} (hx1 : 0 < x + 1) (ha : a ≠ 0)
    (hD0 : (x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45 ≠ 0)
    (hD1 : ((x + 1) ^ 2 + (x + 1) + 1 / 3) ^ 2 +
      (a - 1 / (45 * a)) * ((x + 1) ^ 2 + (x + 1) + 1 / 3) - 1 / 45 ≠ 0) :
    let c := a - 1 / (45 * a)
    let T := (x + 1) ^ 2
    (polygamma 1 (x + 1) - yangTrigammaApprox x a) -
        (polygamma 1 (x + 2) - yangTrigammaApprox (x + 1) a) =
      (15 * (21 * c - 16) * T + (15 * c + 4) ^ 2) / (2025 * T * yangQuarticQ T c) := by
  have hk_ne : ∀ k : ℕ, x + 1 + k ≠ 0 := by
    intro k; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hshift := polygamma_add_one (by omega : 1 ≤ 1) hk_ne
  rw [show x + 1 + 1 = x + 2 by ring, pow_one, Nat.factorial_one] at hshift
  push_cast at hshift
  have hQ_eq := yangQuarticQ_eq_mul x ha
  dsimp only at hQ_eq
  dsimp only [yangTrigammaApprox]
  rw [hshift]
  have hlhs : polygamma 1 (x + 1) -
      (2 * x + 1) * (x ^ 2 + x + 1 / 3 + (a - 1 / (45 * a))) /
        (2 * ((x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45)) -
      (polygamma 1 (x + 1) + -1 * 1 / (x + 1) ^ 2 -
        (2 * (x + 1) + 1) * ((x + 1) ^ 2 + (x + 1) + 1 / 3 + (a - 1 / (45 * a))) /
          (2 * (((x + 1) ^ 2 + (x + 1) + 1 / 3) ^ 2 +
            (a - 1 / (45 * a)) * ((x + 1) ^ 2 + (x + 1) + 1 / 3) - 1 / 45))) =
      ((2 * (x + 1) + 1) * ((x + 1) ^ 2 + (x + 1) + 1 / 3 + (a - 1 / (45 * a))) /
        (2 * (((x + 1) ^ 2 + (x + 1) + 1 / 3) ^ 2 +
          (a - 1 / (45 * a)) * ((x + 1) ^ 2 + (x + 1) + 1 / 3) - 1 / 45)) -
      (2 * x + 1) * (x ^ 2 + x + 1 / 3 + (a - 1 / (45 * a))) /
        (2 * ((x ^ 2 + x + 1 / 3) ^ 2 + (a - 1 / (45 * a)) * (x ^ 2 + x + 1 / 3) - 1 / 45))) +
      1 / (x + 1) ^ 2 := by ring
  rw [hlhs, hQ_eq, div_sub_div _ _ (mul_ne_zero two_ne_zero hD1) (mul_ne_zero two_ne_zero hD0),
    div_add_div _ _ (mul_ne_zero (mul_ne_zero two_ne_zero hD1) (mul_ne_zero two_ne_zero hD0))
      (pow_ne_zero 2 hx1.ne'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hD1)
      (mul_ne_zero two_ne_zero hD0)) (pow_ne_zero 2 hx1.ne'))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx1.ne')) (mul_ne_zero hD0 hD1))]
  ring

private lemma yang_delta1_eq {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    let T := (x + 1) ^ 2
    (polygamma 1 (x + 1) - yangTrigammaApprox x a) -
        (polygamma 1 (x + 2) - yangTrigammaApprox (x + 1) a) =
      (15 * (21 * c - 16) * T + (15 * c + 4) ^ 2) / (2025 * T * yangQuarticQ T c) :=
  yang_delta1_eq_of_pos (by linarith) (by linarith) (yang_denom_pos hx ha).ne'
    (yang_denom_pos (by linarith) ha).ne'

private def yangQuinticR (T c : ℝ) : ℝ :=
  let Q' := 4 * T ^ 3 + 3 * (2 * c - 2 / 3) * T ^ 2 + 2 * (c ^ 2 + 13 / 45) * T -
    (45 * c ^ 2 + 6 * c + 20) / 135
  15 * (21 * c - 16) * T ^ 2 * Q' + (15 * c + 4) ^ 2 * (yangQuarticQ T c + T * Q')

private lemma yang_delta2_eq {x a : ℝ} (hx : 0 ≤ x) (ha : 1 / 15 < a) :
    let c := a - 1 / (45 * a)
    let T := (x + 1) ^ 2
    (polygamma 2 (x + 1) - yangTetragammaApprox x a) -
        (polygamma 2 (x + 2) - yangTetragammaApprox (x + 1) a) =
      -(2 * (x + 1) * yangQuinticR T c) / (2025 * T ^ 2 * yangQuarticQ T c ^ 2) := by
  let c := a - 1 / (45 * a)
  let G₁ : ℝ → ℝ := fun t ↦ polygamma 1 (t + 1) - yangTrigammaApprox t a
  let Δ₁ : ℝ → ℝ := fun t ↦ G₁ t - G₁ (t + 1)
  have hd_G₁ (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt G₁ (polygamma 2 (t + 1) - yangTetragammaApprox t a) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ polygamma 1 (s + 1)) (polygamma 2 (t + 1)) t := by
      have hd := (differentiableAt_polygamma 1
        (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] :
          (t + 1) + (k : ℝ) ≠ 0))).hasDerivAt
      rw [← polygamma_succ] at hd
      have hcomp : HasDerivAt (fun s : ℝ ↦ polygamma 1 (s + 1))
          (polygamma 2 (t + 1) * 1) t :=
        hd.comp t ((hasDerivAt_id' t).add_const (1 : ℝ))
      rwa [mul_one] at hcomp
    exact hp.sub (hasDerivAt_yangTrigammaApprox ht ha)
  have hd_lhs : HasDerivAt Δ₁
      ((polygamma 2 (x + 1) - yangTetragammaApprox x a) -
        (polygamma 2 (x + 2) - yangTetragammaApprox (x + 1) a)) x := by
    have hd2 : HasDerivAt (fun t : ℝ ↦ G₁ (t + 1))
        (polygamma 2 (x + 2) - yangTetragammaApprox (x + 1) a) x := by
      have hc2 := (hd_G₁ (x + 1) (by linarith)).comp x ((hasDerivAt_id' x).add_const (1 : ℝ))
      exact hc2.congr_deriv (by simp [show x + 1 + 1 = x + 2 by ring])
    exact (hd_G₁ x hx).sub hd2
  let Rhs : ℝ → ℝ := fun t ↦
    let T := (t + 1) ^ 2
    (15 * (21 * c - 16) * T + (15 * c + 4) ^ 2) / (2025 * T * yangQuarticQ T c)
  have hd_rhs : HasDerivAt Rhs
      (-(2 * (x + 1) * yangQuinticR ((x + 1) ^ 2) c) /
        (2025 * ((x + 1) ^ 2) ^ 2 * yangQuarticQ ((x + 1) ^ 2) c ^ 2)) x := by
    have hT : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2) (2 * (x + 1)) x :=
      (((hasDerivAt_id x).add_const (1 : ℝ)).pow 2).congr_deriv (by simp [id])
    have hQ : HasDerivAt (fun t : ℝ ↦ yangQuarticQ ((t + 1) ^ 2) c)
        ((4 * ((x + 1) ^ 2) ^ 3 + 3 * (2 * c - 2 / 3) * ((x + 1) ^ 2) ^ 2 +
          2 * (c ^ 2 + 13 / 45) * ((x + 1) ^ 2) - (45 * c ^ 2 + 6 * c + 20) / 135) *
          (2 * (x + 1))) x := by
      dsimp only [yangQuarticQ]
      have hp4 := hT.pow 4
      have hp3 := (hT.pow 3).const_mul (2 * c - 2 / 3)
      have hp2 := (hT.pow 2).const_mul (c ^ 2 + 13 / 45)
      have hp1 := hT.const_mul ((45 * c ^ 2 + 6 * c + 20) / 135)
      refine (((hp4.add hp3).add hp2).sub hp1).add_const ((15 * c + 4) ^ 2 / 2025) |>.congr_deriv ?_
      ring
    have hnum := (hT.const_mul (15 * (21 * c - 16))).add_const ((15 * c + 4) ^ 2)
    have hden := (hT.mul hQ).const_mul (2025 : ℝ)
    have hQpos : 0 < yangQuarticQ ((x + 1) ^ 2) c := yangQuarticQ_pos hx ha
    have hx1 : 0 < x + 1 := by linarith
    have hc_gt : -4 / 15 < c := yang_c_gt_neg_four_fifteenths ha
    have hQp_pos : 0 < 4 * ((x + 1) ^ 2) ^ 3 + 3 * (2 * c - 2 / 3) * ((x + 1) ^ 2) ^ 2 +
        2 * (c ^ 2 + 13 / 45) * ((x + 1) ^ 2) - (45 * c ^ 2 + 6 * c + 20) / 135 := by
      set w := (x + 1) ^ 2 - 1
      set d := c + 4 / 15
      have hw : 0 ≤ w := by dsimp only [w]; nlinarith
      have hd_pos : 0 < d := by dsimp only [d]; linarith
      have hT_eq : (x + 1) ^ 2 = 1 + w := by dsimp only [w]; ring
      have hc_eq : c = d - 4 / 15 := by dsimp only [d]; ring
      rw [hT_eq, hc_eq]
      have hid : 4 * (1 + w) ^ 3 + 3 * (2 * (d - 4 / 15) - 2 / 3) * (1 + w) ^ 2 +
          2 * ((d - 4 / 15) ^ 2 + 13 / 45) * (1 + w) -
          (45 * (d - 4 / 15) ^ 2 + 6 * (d - 4 / 15) + 20) / 135 =
          4 * w ^ 3 + (42 / 5 + 6 * d) * w ^ 2 +
          (138 / 25 + 164 / 15 * d + 2 * d ^ 2) * w +
          (24 / 25 + 76 / 15 * d + 5 / 3 * d ^ 2) := by ring
      rw [hid]; positivity
    have hden_ne : 2025 * ((x + 1) ^ 2 * yangQuarticQ ((x + 1) ^ 2) c) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hx1.ne') hQpos.ne')
    have hquot := HasDerivAt.div hnum hden hden_ne
    refine (hquot.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    · dsimp only [yangQuinticR]
      set T := (x + 1) ^ 2
      set Q := yangQuarticQ T c
      have hTne : T ≠ 0 := pow_ne_zero 2 hx1.ne'
      have hQne : Q ≠ 0 := hQpos.ne'
      simp only [Pi.mul_apply]
      rw [div_eq_div_iff (pow_ne_zero 2 hden_ne)
        (mul_ne_zero (mul_ne_zero (by norm_num : (2025 : ℝ) ≠ 0) (pow_ne_zero 2 hTne))
          (pow_ne_zero 2 hQne))]
      ring
    · change ((15 * (21 * c - 16) * (t + 1) ^ 2 + (15 * c + 4) ^ 2) /
          (2025 * (t + 1) ^ 2 * yangQuarticQ ((t + 1) ^ 2) c)) =
        ((15 * (21 * c - 16) * (t + 1) ^ 2 + (15 * c + 4) ^ 2) /
          (2025 * ((t + 1) ^ 2 * yangQuarticQ ((t + 1) ^ 2) c)))
      congr 1
      rw [mul_assoc]
  have hD0_cont : Continuous (fun t : ℝ ↦
      (t ^ 2 + t + 1 / 3) ^ 2 + c * (t ^ 2 + t + 1 / 3) - 1 / 45) := by fun_prop
  have hD1_cont : Continuous (fun t : ℝ ↦
      ((t + 1) ^ 2 + (t + 1) + 1 / 3) ^ 2 + c * ((t + 1) ^ 2 + (t + 1) + 1 / 3) - 1 / 45) := by
    fun_prop
  have hev : Δ₁ =ᶠ[𝓝 x] Rhs := by
    filter_upwards [Ioi_mem_nhds (by linarith : -1 / 2 < x),
      (hD0_cont.isOpen_preimage _ isOpen_compl_singleton).mem_nhds (yang_denom_pos hx ha).ne',
      (hD1_cont.isOpen_preimage _ isOpen_compl_singleton).mem_nhds
        (yang_denom_pos (by linarith) ha).ne'] with t ht h0 h1
    dsimp only [Δ₁, G₁, Rhs]
    simpa only [show t + 1 + 1 = t + 2 by ring] using
      yang_delta1_eq_of_pos (by linarith [mem_Ioi.mp ht]) (by linarith) h0 h1
  exact (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs

private lemma pos_of_tendsto_zero_of_step_pos {F : ℕ → ℝ}
    (hlim : Tendsto F atTop (𝓝 0)) (hstep : ∀ n : ℕ, 0 < F n - F (n + 1)) : 0 < F 0 := by
  have hsum (N : ℕ) : F 0 - F N = ∑ n ∈ Finset.range N, (F n - F (n + 1)) := by
    simpa using (Finset.sum_range_sub' F N).symm
  have hge (N : ℕ) (hN : 1 ≤ N) : F 0 - F 1 ≤ F 0 - F N := by
    rw [hsum N]
    exact Finset.single_le_sum (fun n _ ↦ (hstep n).le) (Finset.mem_range.mpr hN)
  have ht : Tendsto (fun N : ℕ ↦ F 0 - F N) atTop (𝓝 (F 0)) := by
    simpa using tendsto_const_nhds.sub hlim
  have hle : F 0 - F 1 ≤ F 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht
      ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ hge N hN)
  linarith [hstep 0]

private lemma tendsto_G1_nat {x a : ℝ} (hx : 0 < x) (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ polygamma 1 (x + N + 1) - yangTrigammaApprox (x + N) a) atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ ↦ polygamma 1 (x + N + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlim)
    intro N
    obtain ⟨hpos, hle⟩ :=
      polygamma_one_add_one_bounds (x := x + (N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    rw [Real.norm_of_nonneg hpos.le]
    exact hle
  simpa using hp.sub (tendsto_yangTrigammaApprox_nat x ha)

private lemma tendsto_G2_nat {x a : ℝ} (hx : 0 < x) (ha : 1 / 15 < a) :
    Tendsto (fun N : ℕ ↦ polygamma 2 (x + N + 1) - yangTetragammaApprox (x + N) a) atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ ↦ polygamma 2 (x + N + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlim)).mul_const 2))
    intro N
    obtain ⟨hlo, hneg⟩ :=
      polygamma_two_add_one_bounds (x := x + (N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    rw [Real.norm_of_nonpos hneg.le]
    linarith [show -2 / (x + (N : ℝ)) ^ 2 = -(((x + (N : ℝ)) ^ 2)⁻¹ * 2) by ring]
  simpa using hp.sub (tendsto_yangTetragammaApprox_nat x ha)

private lemma yangTrigammaApprox_a1_lt_polygamma_one {x : ℝ} (hx : 0 < x) :
    yangTrigammaApprox x yangCriticalA1 < polygamma 1 (x + 1) := by
  have ha1 : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
  have hpos := pos_of_tendsto_zero_of_step_pos (tendsto_G1_nat hx ha1) fun n ↦ by
    have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := yang_delta1_eq hxn ha1
    dsimp only at hd
    rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
      show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring]
    rw [hd, yangCriticalA1_c]
    have hQ := yangQuarticQ_pos hxn ha1
    rw [yangCriticalA1_c] at hQ
    have hT : 0 < (x + (n : ℝ) + 1) ^ 2 := by positivity
    positivity
  simpa using hpos

private lemma polygamma_two_lt_yangTetragammaApprox_a1 {x : ℝ} (hx : 0 < x) :
    polygamma 2 (x + 1) < yangTetragammaApprox x yangCriticalA1 := by
  have ha1 : 1 / 15 < yangCriticalA1 := by linarith [yangCriticalA1_bounds.1]
  have hpos := pos_of_tendsto_zero_of_step_pos
    (by simpa using (tendsto_G2_nat hx ha1).neg) fun n ↦ by
    have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := yang_delta2_eq hxn ha1
    dsimp only at hd
    rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
      show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring]
    have hstep : (x + (n : ℝ)).yangTetragammaApprox yangCriticalA1 -
        polygamma 2 (x + n + 1) -
        ((x + n + 1).yangTetragammaApprox yangCriticalA1 - polygamma 2 (x + n + 2)) =
        -((polygamma 2 (x + n + 1) - (x + n).yangTetragammaApprox yangCriticalA1) -
          (polygamma 2 (x + n + 2) - (x + n + 1).yangTetragammaApprox yangCriticalA1)) := by ring
    rw [hstep, hd, yangCriticalA1_c]
    have hQ := yangQuarticQ_pos hxn ha1
    rw [yangCriticalA1_c] at hQ
    set T := (x + (n : ℝ) + 1) ^ 2
    set w := T - 1
    have hw : 0 ≤ w := by dsimp only [w, T]; nlinarith
    have hT_eq : T = 1 + w := by dsimp only [w]; ring
    have hR : 0 < yangQuinticR T (16 / 21) := by
      rw [hT_eq]
      dsimp only [yangQuinticR, yangQuarticQ]
      have hid : 15 * (21 * (16 / 21 : ℝ) - 16) * (1 + w) ^ 2 *
          (4 * (1 + w) ^ 3 + 3 * (2 * (16 / 21) - 2 / 3) * (1 + w) ^ 2 +
            2 * ((16 / 21) ^ 2 + 13 / 45) * (1 + w) -
            (45 * (16 / 21) ^ 2 + 6 * (16 / 21) + 20) / 135) +
          (15 * (16 / 21) + 4) ^ 2 *
            (((1 + w) ^ 4 + (2 * (16 / 21) - 2 / 3) * (1 + w) ^ 3 +
              ((16 / 21) ^ 2 + 13 / 45) * (1 + w) ^ 2 -
              (45 * (16 / 21) ^ 2 + 6 * (16 / 21) + 20) / 135 * (1 + w) +
              (15 * (16 / 21) + 4) ^ 2 / 2025) +
              (1 + w) * (4 * (1 + w) ^ 3 + 3 * (2 * (16 / 21) - 2 / 3) * (1 + w) ^ 2 +
                2 * ((16 / 21) ^ 2 + 13 / 45) * (1 + w) -
                (45 * (16 / 21) ^ 2 + 6 * (16 / 21) + 20) / 135)) =
          148646016 / 60025 + 99307296 / 12005 * w + 122576976 / 12005 * w ^ 2 +
            1912896 / 343 * w ^ 3 + 58320 / 49 * w ^ 4 := by ring
      rw [hid]; positivity
    have hx1 : 0 < x + (n : ℝ) + 1 := by linarith
    have hnum_neg : -(2 * (x + (n : ℝ) + 1) * yangQuinticR T (16 / 21)) < 0 := by nlinarith
    have hneg_div : -(2 * (x + (n : ℝ) + 1) * yangQuinticR T (16 / 21)) /
        (2025 * T ^ 2 * yangQuarticQ T (16 / 21) ^ 2) < 0 :=
      div_neg_of_neg_of_pos hnum_neg (by positivity)
    linarith
  simp only [Nat.cast_zero, add_zero] at hpos
  linarith

private lemma yangTetragammaApprox_mono_in_x {a : ℝ} (ha : 1 / 15 < a) :
    StrictMonoOn (fun t : ℝ ↦ yangTetragammaApprox t a) (Ici 0) := by
  let c := a - 1 / (45 * a)
  have hc : -4 / 15 < c := yang_c_gt_neg_four_fifteenths ha
  let h : ℝ → ℝ := fun u ↦
    let D := u ^ 2 + c * u - 1 / 45
    (2 * (u + c) * D - (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) / (2 * D ^ 2)
  have hh_mono : StrictMonoOn h (Ici (1 / 3)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (1 / 3)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hD : 0 < u ^ 2 + c * u - 1 / 45 := yang_denom_c_pos hu hc
      dsimp only [h]
      fun_prop (disch := positivity)
    · rw [interior_Ici] at hu
      have hD : 0 < u ^ 2 + c * u - 1 / 45 := yang_denom_c_pos hu.le hc
      have hD' : HasDerivAt (fun s : ℝ ↦ s ^ 2 + c * s - 1 / 45) (2 * u + c) u := by
        simpa using (((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul c)).sub_const (1 / 45))
      have huc : HasDerivAt (fun s : ℝ ↦ s + c) 1 u := (hasDerivAt_id u).add_const c
      have h4u : HasDerivAt (fun s : ℝ ↦ 4 * s - 1 / 3) 4 u := by
        simpa using ((hasDerivAt_id u).const_mul (4 : ℝ)).sub_const (1 / 3 : ℝ)
      have hnum : HasDerivAt
          (fun s : ℝ ↦ 2 * (s + c) * (s ^ 2 + c * s - 1 / 45) -
            (4 * s - 1 / 3) * ((s + c) ^ 2 + 1 / 45))
          ((2 * 1 * (u ^ 2 + c * u - 1 / 45) + 2 * (u + c) * (2 * u + c)) -
            (4 * ((u + c) ^ 2 + 1 / 45) + (4 * u - 1 / 3) * (2 * (u + c) ^ 1 * 1))) u :=
        ((huc.const_mul 2).mul hD').sub (h4u.mul ((huc.pow 2).add_const (1 / 45)))
      have hden : HasDerivAt (fun s : ℝ ↦ 2 * (s ^ 2 + c * s - 1 / 45) ^ 2)
          (2 * (2 * (u ^ 2 + c * u - 1 / 45) ^ 1 * (2 * u + c))) u :=
        (hD'.pow 2).const_mul 2
      have hd : HasDerivAt h
          ((((2 * 1 * (u ^ 2 + c * u - 1 / 45) + 2 * (u + c) * (2 * u + c)) -
              (4 * ((u + c) ^ 2 + 1 / 45) + (4 * u - 1 / 3) * (2 * (u + c) ^ 1 * 1))) *
            (2 * (u ^ 2 + c * u - 1 / 45) ^ 2) -
            (2 * (u + c) * (u ^ 2 + c * u - 1 / 45) -
              (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) *
              (2 * (2 * (u ^ 2 + c * u - 1 / 45) ^ 1 * (2 * u + c)))) /
            (2 * (u ^ 2 + c * u - 1 / 45) ^ 2) ^ 2) u :=
        HasDerivAt.div hnum hden (by positivity)
      rw [hd.deriv]
      have hd_pos : 0 < c + 4 / 15 := by linarith
      set w := u - 1 / 3
      set d := c + 4 / 15
      have hw : 0 < w := sub_pos.mpr hu
      have hu_eq : u = w + 1 / 3 := by dsimp only [w]; ring
      have hc_eq : c = d - 4 / 15 := by dsimp only [d]; ring
      have hquot :
          0 < ((2 * 1 * (u ^ 2 + c * u - 1 / 45) + 2 * (u + c) * (2 * u + c)) -
            (4 * ((u + c) ^ 2 + 1 / 45) + (4 * u - 1 / 3) * (2 * (u + c) ^ 1 * 1))) *
              (2 * (u ^ 2 + c * u - 1 / 45) ^ 2) -
            (2 * (u + c) * (u ^ 2 + c * u - 1 / 45) -
              (4 * u - 1 / 3) * ((u + c) ^ 2 + 1 / 45)) *
              (2 * (2 * (u ^ 2 + c * u - 1 / 45) ^ 1 * (2 * u + c))) := by
        rw [hu_eq, hc_eq]
        ring_nf
        positivity
      exact div_pos hquot (by positivity)
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁0 : 0 ≤ x₁ := hx₁
  have hx₂0 : 0 ≤ x₂ := hx₂
  have hu1 : 1 / 3 ≤ x₁ ^ 2 + x₁ + 1 / 3 := yang_u_ge_third hx₁0
  have hu2 : 1 / 3 ≤ x₂ ^ 2 + x₂ + 1 / 3 := yang_u_ge_third hx₂0
  have hult : x₁ ^ 2 + x₁ + 1 / 3 < x₂ ^ 2 + x₂ + 1 / 3 := by nlinarith
  exact hh_mono hu1 hu2 hult

private lemma polygamma_three_one_bounds :
    (644 : ℝ) / 100 < polygamma 3 1 ∧ polygamma 3 1 < 74 / 10 := by
  have hs := hasSum_polygamma_of_pos (by omega : 1 ≤ 3) zero_lt_one
  have hs' : HasSum (fun k : ℕ ↦ 6 / ((k : ℝ) + 1) ^ 4) (polygamma 3 1) := by
    refine hs.congr_fun fun k ↦ ?_
    have : (3 : ℕ).factorial = 6 := by decide
    rw [this]; push_cast; ring
  have hlo : (644 : ℝ) / 100 < polygamma 3 1 := by
    have hsum3 : (644 : ℝ) / 100 < ∑ k ∈ Finset.range 3, 6 / ((k : ℝ) + 1) ^ 4 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have hle3 := sum_le_hasSum (Finset.range 3) (fun k _ ↦ by positivity) hs'
    linarith
  have hhi : polygamma 3 1 < 74 / 10 := by
    have htail_tel : HasSum (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) * (k + 3)) -
        1 / (((k + 3 : ℕ) : ℝ) * (k + 4))) (1 / 6) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h1 : 0 < ((k + 2 : ℕ) : ℝ) * (k + 3) := by push_cast; positivity
        have h2 : ((k + 2 : ℕ) : ℝ) * (k + 3) ≤ ((k + 3 : ℕ) : ℝ) * (k + 4) := by
          push_cast; nlinarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)]
      have hpart (N : ℕ) : ∑ k ∈ Finset.range N, (1 / (((k + 2 : ℕ) : ℝ) * (k + 3)) -
          1 / (((k + 3 : ℕ) : ℝ) * (k + 4))) =
          1 / 6 - 1 / (((N + 2 : ℕ) : ℝ) * (N + 3)) := by
        have := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) * (k + 3))) N
        push_cast at this ⊢
        simp only [add_assoc] at this ⊢
        norm_num at this ⊢
        linarith
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ ↦ 1 / (((N + 2 : ℕ) : ℝ) * (N + 3))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have hn : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        refine Filter.tendsto_atTop_mono (fun N : ℕ ↦ ?_) hn
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
      simpa using tendsto_const_nhds.sub hlim
    have hs1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 4) (polygamma 3 1 / 6) := by
      rw [show polygamma 3 1 / 6 = polygamma 3 1 * (1 / 6) by ring]
      refine (hs'.mul_right (1 / 6)).congr_fun fun k ↦ ?_
      ring
    have htail_shift := (hasSum_nat_add_iff' 2).mpr hs1
    have hterm_le (k : ℕ) : 1 / (((k + 2 : ℕ) : ℝ) + 1) ^ 4 ≤
        1 / (((k + 2 : ℕ) : ℝ) * (k + 3)) - 1 / (((k + 3 : ℕ) : ℝ) * (k + 4)) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : 0 < (((k + 2 : ℕ) : ℝ) + 1) ^ 4 := by push_cast; positivity
      have h2 : 0 < ((k + 2 : ℕ) : ℝ) * (k + 3) := by push_cast; positivity
      have h3 : 0 < ((k + 3 : ℕ) : ℝ) * (k + 4) := by push_cast; positivity
      have heq : 1 / (((k + 2 : ℕ) : ℝ) * (k + 3)) - 1 / (((k + 3 : ℕ) : ℝ) * (k + 4)) =
          2 / (((k + 2 : ℕ) : ℝ) * (k + 3) * (k + 4)) := by
        rw [div_sub_div _ _ h2.ne' h3.ne',
          div_eq_div_iff (mul_ne_zero h2.ne' h3.ne')
            (mul_ne_zero h2.ne' (by positivity))]
        push_cast; ring
      rw [heq, div_le_div_iff₀ h1 (by positivity)]
      push_cast
      have hid : 2 * ((k : ℝ) + 2 + 1) ^ 4 - 1 * (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) =
          2 * (k : ℝ) ^ 4 + 23 * (k : ℝ) ^ 3 + 99 * (k : ℝ) ^ 2 + 190 * (k : ℝ) + 138 := by ring
      have hpos : 0 ≤ 2 * (k : ℝ) ^ 4 + 23 * (k : ℝ) ^ 3 + 99 * (k : ℝ) ^ 2 +
          190 * (k : ℝ) + 138 := by
        positivity
      linarith
    have htail_le := hasSum_le hterm_le htail_shift htail_tel
    have hsplit := hs1.summable.sum_add_tsum_nat_add 2
    rw [hs1.tsum_eq] at hsplit
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsplit
    norm_num at hsplit
    linarith
  exact ⟨hlo, hhi⟩

private lemma polygamma_one_lt_yangTrigammaApprox_a2 {x : ℝ} (hx : 0 < x) :
    polygamma 1 (x + 1) < yangTrigammaApprox x yangCriticalA2 := by
  have ha2 : 1 / 15 < yangCriticalA2 := by linarith [yangCriticalA2_bounds.1]
  obtain ⟨hc2_lo, hc2_hi⟩ := yangCriticalA2_c_bounds
  by_cases hx_ge : 1 / 200 ≤ x
  · have hpos := pos_of_tendsto_zero_of_step_pos
      (by simpa using (tendsto_G1_nat hx ha2).neg) fun n ↦ by
      have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd := yang_delta1_eq hxn ha2
      dsimp only at hd
      rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
        show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring]
      have hstep : (x + (n : ℝ)).yangTrigammaApprox yangCriticalA2 -
          polygamma 1 (x + n + 1) -
          ((x + n + 1).yangTrigammaApprox yangCriticalA2 - polygamma 1 (x + n + 2)) =
          -((polygamma 1 (x + n + 1) - (x + n).yangTrigammaApprox yangCriticalA2) -
            (polygamma 1 (x + n + 2) - (x + n + 1).yangTrigammaApprox yangCriticalA2)) := by ring
      rw [hstep, hd]
      have hQ := yangQuarticQ_pos hxn ha2
      set T := (x + (n : ℝ) + 1) ^ 2
      set c := yangCriticalA2 - 1 / (45 * yangCriticalA2)
      have hT : (201 / 200 : ℝ) ^ 2 ≤ T := by
        dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hnum_neg : 15 * (21 * c - 16) * T + (15 * c + 4) ^ 2 < 0 := by nlinarith
      have hdiv_neg : (15 * (21 * c - 16) * T + (15 * c + 4) ^ 2) /
          (2025 * T * yangQuarticQ T c) < 0 :=
        div_neg_of_neg_of_pos hnum_neg (by positivity)
      linarith
    simp only [Nat.cast_zero, add_zero] at hpos
    linarith
  · push Not at hx_ge
    let G₁ : ℝ → ℝ := fun t ↦ polygamma 1 (t + 1) - yangTrigammaApprox t yangCriticalA2
    let G₁' : ℝ → ℝ := fun t ↦ polygamma 2 (t + 1) - yangTetragammaApprox t yangCriticalA2
    have hcont : ContinuousOn G₁ (Icc 0 x) := fun t ht ↦ by
      have hp : ContinuousAt (fun s : ℝ ↦ polygamma 1 (s + 1)) t := by
        have hd := (differentiableAt_polygamma 1
          (fun k : ℕ ↦ (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k] :
            (t + 1) + (k : ℝ) ≠ 0))).hasDerivAt
        exact (hd.comp t ((hasDerivAt_id t).add_const (1 : ℝ))).continuousAt
      exact (hp.sub (hasDerivAt_yangTrigammaApprox ht.1 ha2).continuousAt).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt G₁ (G₁' t) t := fun t ht ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ polygamma 1 (s + 1)) (polygamma 2 (t + 1)) t := by
        have hd := (differentiableAt_polygamma 1
          (fun k : ℕ ↦ (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k] :
            (t + 1) + (k : ℝ) ≠ 0))).hasDerivAt
        rw [← polygamma_succ] at hd
        have hcomp : HasDerivAt (fun s : ℝ ↦ polygamma 1 (s + 1))
            (polygamma 2 (t + 1) * 1) t :=
          hd.comp t ((hasDerivAt_id' t).add_const (1 : ℝ))
        rwa [mul_one] at hcomp
      exact hp.sub (hasDerivAt_yangTrigammaApprox ht.1.le ha2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G₁ G₁' hx hcont hderiv
    have hpoly2_lt : polygamma 2 (ξ + 1) < -234 / 100 := by
      have hcont3 : ContinuousOn (fun s : ℝ ↦ polygamma 2 (s + 1)) (Icc 0 ξ) := fun s hs ↦ by
        have hd3 := (differentiableAt_polygamma 2
          (fun k : ℕ ↦ (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) k] :
            (s + 1) + (k : ℝ) ≠ 0))).hasDerivAt
        exact (hd3.comp s ((hasDerivAt_id' s).add_const (1 : ℝ))).continuousAt.continuousWithinAt
      have hderiv3 : ∀ s ∈ Ioo 0 ξ,
          HasDerivAt (fun r : ℝ ↦ polygamma 2 (r + 1)) (polygamma 3 (s + 1)) s := fun s hs ↦ by
        have hd3 := (differentiableAt_polygamma 2
          (fun k : ℕ ↦ (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) k] :
            (s + 1) + (k : ℝ) ≠ 0))).hasDerivAt
        rw [← polygamma_succ] at hd3
        have hcomp : HasDerivAt (fun r : ℝ ↦ polygamma 2 (r + 1))
            (polygamma 3 (s + 1) * 1) s :=
          hd3.comp s ((hasDerivAt_id' s).add_const (1 : ℝ))
        rwa [mul_one] at hcomp
      obtain ⟨η, hη, hslope3⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ polygamma 2 (s + 1))
        (fun s : ℝ ↦ polygamma 3 (s + 1)) hξ.1 hcont3 hderiv3
      have h3_le : polygamma 3 (η + 1) ≤ polygamma 3 1 := by
        have hanti : AntitoneOn (polygamma 3) (Ioi 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (contDiffOn_polygamma_Ioi 3).continuousOn
            (fun r hr ↦ have hr0 : 0 < r := by simpa using hr
              (differentiableAt_polygamma 3
                (fun k : ℕ ↦ (by linarith [hr0, Nat.cast_nonneg (α := ℝ) k] :
                  r + (k : ℝ) ≠ 0))).differentiableWithinAt)
            (fun r hr ↦ ?_)
          rw [interior_Ioi] at hr
          have hr0 : 0 < r := hr
          have hd4 := (differentiableAt_polygamma 3
            (fun k : ℕ ↦ (by linarith [hr0, Nat.cast_nonneg (α := ℝ) k] :
              r + (k : ℝ) ≠ 0))).hasDerivAt
          rw [← polygamma_succ] at hd4
          rw [hd4.deriv]
          have hpos4 := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 4) hr0
          linarith [show (-1 : ℝ) ^ (4 + 1) * polygamma 4 r = -polygamma 4 r by ring]
        simpa using hanti (by norm_num : (0 : ℝ) < 1) (by linarith [hη.1] : 0 < η + 1)
          (by linarith [hη.1] : 1 ≤ η + 1)
      have hdiff_eq : polygamma 2 (ξ + 1) - polygamma 2 1 = polygamma 3 (η + 1) * ξ := by
        have hdiv := (div_eq_iff (sub_ne_zero.mpr hξ.1.ne')).mp hslope3.symm
        simpa using hdiv
      have hξ_lt : ξ < 1 / 200 := hξ.2.trans hx_ge
      have hprod_le : polygamma 3 (η + 1) * ξ ≤ (74 / 10) * (1 / 200) := by
        have hp3 := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 3)
          (by linarith [hη.1] : 0 < η + 1)
        have h3_nonneg : 0 ≤ polygamma 3 (η + 1) := by
          linarith [show (-1 : ℝ) ^ (3 + 1) * polygamma 3 (η + 1) = polygamma 3 (η + 1) by ring]
        nlinarith [polygamma_three_one_bounds.2, hξ.1]
      linarith [polygamma_two_one_bounds.2]
    have hyang_gt : -234 / 100 < yangTetragammaApprox ξ yangCriticalA2 :=
      lt_of_lt_of_le yangTetragammaApprox_zero_a2_gt
        ((yangTetragammaApprox_mono_in_x ha2).monotoneOn le_rfl hξ.1.le hξ.1.le)
    have hG₁'_neg : G₁' ξ < 0 := by dsimp only [G₁']; linarith
    have hdiff_eq : G₁ x - G₁ 0 = G₁' ξ * x := by
      have hdiv := (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp hslope.symm
      simpa using hdiv
    have hG₁_0 : G₁ 0 = 0 := by
      dsimp only [G₁]; rw [zero_add, yangTrigammaApprox_zero_a2, sub_self]
    have hmul_neg : G₁' ξ * x < 0 := mul_neg_of_neg_of_pos hG₁'_neg hx
    dsimp only [G₁] at hdiff_eq hG₁_0
    linarith

/-- Sharp rational trigamma lower bound $\mathcal{L}_x(x, 4/5) < \psi'(x + 1)$ for $x > 0$. -/
theorem yangTrigammaApprox_four_fifths_lt_polygamma_one {x : ℝ} (hx : 0 < x) :
    yangTrigammaApprox x (4 / 5) < polygamma 1 (x + 1) := by
  have h1 := strictAntiOn_yangTrigammaApprox hx.le
    (by rw [mem_Ioi]; linarith [yangCriticalA1_bounds.1] : yangCriticalA1 ∈ Ioi (1 / 15))
    (by norm_num : (4 : ℝ) / 5 ∈ Ioi (1 / 15)) yangCriticalA1_bounds.2
  exact h1.trans (yangTrigammaApprox_a1_lt_polygamma_one hx)

/-- Sharp rational trigamma upper bound $\psi'(x + 1) < \mathcal{L}_x(x, 2/5)$ for $x > 0$. -/
theorem polygamma_one_lt_yangTrigammaApprox_two_fifths {x : ℝ} (hx : 0 < x) :
    polygamma 1 (x + 1) < yangTrigammaApprox x (2 / 5) := by
  have h1 := strictAntiOn_yangTrigammaApprox hx.le
    (by norm_num : (2 : ℝ) / 5 ∈ Ioi (1 / 15))
    (by rw [mem_Ioi]; linarith [yangCriticalA2_bounds.1] : yangCriticalA2 ∈ Ioi (1 / 15))
    yangCriticalA2_bounds.1
  exact (polygamma_one_lt_yangTrigammaApprox_a2 hx).trans h1

/-- Sharp rational tetragamma lower bound $\mathcal{L}_{xx}(x, 2/5) < \psi''(x + 1)$ for $x > 0$. -/
theorem yangTetragammaApprox_two_fifths_lt_polygamma_two {x : ℝ} (hx : 0 < x) :
    yangTetragammaApprox x (2 / 5) < polygamma 2 (x + 1) := by
  have ha25 : (1 : ℝ) / 15 < 2 / 5 := by norm_num
  have hpos := pos_of_tendsto_zero_of_step_pos (tendsto_G2_nat hx ha25) fun n ↦ by
    have hxn : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := yang_delta2_eq hxn ha25
    dsimp only at hd
    rw [show x + ((n + 1 : ℕ) : ℝ) + 1 = x + n + 2 by push_cast; ring,
      show x + ((n + 1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring]
    rw [hd]
    have hQ := yangQuarticQ_pos hxn ha25
    have hc25 : (2 : ℝ) / 5 - 1 / (45 * (2 / 5)) = 31 / 90 := by norm_num
    rw [hc25] at hQ ⊢
    set T := (x + (n : ℝ) + 1) ^ 2
    set w := T - 1
    have hw : 0 ≤ w := by dsimp only [w, T]; nlinarith
    have hT_eq : T = 1 + w := by dsimp only [w]; ring
    have hR_neg : yangQuinticR T (31 / 90) < 0 := by
      rw [hT_eq]
      dsimp only [yangQuinticR, yangQuarticQ]
      have hid : 15 * (21 * (31 / 90 : ℝ) - 16) * (1 + w) ^ 2 *
          (4 * (1 + w) ^ 3 + 3 * (2 * (31 / 90) - 2 / 3) * (1 + w) ^ 2 +
            2 * ((31 / 90) ^ 2 + 13 / 45) * (1 + w) -
            (45 * (31 / 90) ^ 2 + 6 * (31 / 90) + 20) / 135) +
          (15 * (31 / 90) + 4) ^ 2 *
            (((1 + w) ^ 4 + (2 * (31 / 90) - 2 / 3) * (1 + w) ^ 3 +
              ((31 / 90) ^ 2 + 13 / 45) * (1 + w) ^ 2 -
              (45 * (31 / 90) ^ 2 + 6 * (31 / 90) + 20) / 135 * (1 + w) +
              (15 * (31 / 90) + 4) ^ 2 / 2025) +
              (1 + w) * (4 * (1 + w) ^ 3 + 3 * (2 * (31 / 90) - 2 / 3) * (1 + w) ^ 2 +
                2 * ((31 / 90) ^ 2 + 13 / 45) * (1 + w) -
                (45 * (31 / 90) ^ 2 + 6 * (31 / 90) + 20) / 135)) =
          -(75806909 / 656100 + 57895793 / 54675 * w + 57571061 / 19440 * w ^ 2 +
            10028401 / 2700 * w ^ 3 + 399353 / 180 * w ^ 4 + 526 * w ^ 5) := by ring
      rw [hid]
      have hsum_pos : 0 < 75806909 / 656100 + 57895793 / 54675 * w +
          57571061 / 19440 * w ^ 2 + 10028401 / 2700 * w ^ 3 + 399353 / 180 * w ^ 4 +
          526 * w ^ 5 := by positivity
      linarith
    have hx1 : 0 < x + (n : ℝ) + 1 := by linarith
    have hnum_pos : 0 < -(2 * (x + (n : ℝ) + 1) * yangQuinticR T (31 / 90)) := by nlinarith
    exact div_pos hnum_pos (by positivity)
  simp only [Nat.cast_zero, add_zero] at hpos
  linarith

/-- Sharp rational tetragamma upper bound $\psi''(x + 1) < \mathcal{L}_{xx}(x, 4/5)$ for $x > 0$. -/
theorem polygamma_two_lt_yangTetragammaApprox_four_fifths {x : ℝ} (hx : 0 < x) :
    polygamma 2 (x + 1) < yangTetragammaApprox x (4 / 5) := by
  have h1 := strictMonoOn_yangTetragammaApprox hx.le
    (by rw [mem_Ioi]; linarith [yangCriticalA1_bounds.1] : yangCriticalA1 ∈ Ioi (1 / 15))
    (by norm_num : (4 : ℝ) / 5 ∈ Ioi (1 / 15)) yangCriticalA1_bounds.2
  exact (polygamma_two_lt_yangTetragammaApprox_a1 hx).trans h1

end Real
