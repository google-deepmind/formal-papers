module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Pfaff Continuation and Negative-Argument Asymptotics of ${}_2F_1(1/2, m/2; 3/2; -u^2)$

This module develops the real-analytic Pfaff continuation of the Gaussian hypergeometric function
${}_2F_1(a, b; c; x)$ to the negative real half-line $x \le 0$ and establishes explicit integral
identities, improper limits, tail asymptotics, and elementary $\arctan$ reductions for the family
${}_2F_1(1/2, m/2; 3/2; -u^2)$ ($m > 1$, $u \in \mathbb{R}$).

## Main declarations

* `Real.pfaffHypergeometric`: analytic continuation $(1 - x)^{-a} {}_2F_1(a, c - b; c; x / (x - 1))$
  of ${}_2F_1(a, b; c; x)$ valid for all $x \le 0$.
* `Real.pfaffHypergeometric_eq_ordinaryHypergeometric`: agreement with `ordinaryHypergeometric` on
  $(-1, 0]$.
* `Real.integral_zero_to_one_add_sq_rpow_neg_half` and
  `Real.integral_zero_to_rpow_add_sq_rpow_neg_half`: evaluation of $\int_0^s (r^2 + v^2)^{-m/2}\,dv$
  via `Real.pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-(s / r) ^ 2)`.
* `Real.integral_Ioi_rpow_add_sq_rpow_neg_half` and
  `Real.integral_rpow_add_sq_rpow_neg_half`: improper integrals on $(0, \infty)$ and $\mathbb{R}$
  in terms of `Real.Gamma`.
* `Real.integral_Ioi_from_rpow_add_sq_rpow_neg_half`: upper tail integral $\int_R^\infty
  (r^2 + v^2)^{-m/2}\,dv$ ($R \ge 0$) in closed hypergeometric form.
* `Real.integral_Ioi_from_rpow_add_sq_rpow_neg_half_le` and
  `Real.tendsto_tail_rpow_add_sq_div_asymptotic`: sharp algebraic upper bound and large-$R$
  asymptotic $\frac{1}{(m - 1) R^{m - 1}}$.
* `Real.pfaffHypergeometric_half_one_three_halves`: elementary reduction
  $u \, \mathrm{pfaffHypergeometric}(1/2, 1, 3/2, -u^2) = \arctan u$.

## References

* Andrew Horning, Adam R. Gerlach, *A family of high-order accurate contour integral methods for
  strongly continuous semigroups*, arXiv:2408.07691 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-- Analytic continuation of the Gaussian hypergeometric function ${}_2F_1(a, b; c; x)$ to the
negative real half-line $x \le 0$ via Pfaff's linear transformation
$(1 - x)^{-a} {}_2F_1(a, c - b; c; x / (x - 1))$. -/
@[expose] def pfaffHypergeometric (a b c x : ℝ) : ℝ :=
  (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))

theorem pfaffHypergeometric_def (a b c : ℝ) :
    pfaffHypergeometric a b c = fun x : ℝ ↦
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := rfl

theorem pfaffHypergeometric_apply (a b c x : ℝ) :
    pfaffHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := rfl

@[simp]
theorem pfaffHypergeometric_zero (a b c : ℝ) :
    pfaffHypergeometric a b c 0 = 1 := by
  simp [pfaffHypergeometric]

/-- On the overlap $(-1, 0]$, `Real.pfaffHypergeometric` coincides with the power series
`ordinaryHypergeometric`. -/
theorem pfaffHypergeometric_eq_ordinaryHypergeometric (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx1 : -1 < x) (hx0 : x ≤ 0) :
    pfaffHypergeometric a b c x = ordinaryHypergeometric a b c x :=
  (Real.ordinaryHypergeometric_pfaff_transform a b hc hx1 (by linarith)).symm

private lemma nonpos_int_three_halves_ne (n : ℕ) : (3 / 2 : ℝ) + n ≠ 0 := by
  positivity

private lemma ascPochhammer_half_div_three_halves (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_natCast]
    have h1 : (3 / 2 : ℝ) + n ≠ 0 := nonpos_int_three_halves_ne n
    have h2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_div_mul_comm, ih]
    push_cast
    field_simp [h1, h2, h3]
    ring

private lemma ascPochhammer_eval_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℝ n).eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_ne_zero ihk (by positivity)

private lemma ascPochhammer_three_halves_div_five_halves (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 : ℝ) / (ascPochhammer ℝ n).eval (5 / 2 : ℝ) =
      3 / (2 * (n : ℝ) + 3) := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_natCast]
    have h1 : (5 / 2 : ℝ) + k ≠ 0 := by positivity
    have h2 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h3 : 2 * ((k + 1 : ℕ) : ℝ) + 3 ≠ 0 := by positivity
    rw [mul_div_mul_comm, ihk]
    push_cast
    field_simp [h1, h2, h3]
    ring

private lemma two_mul_self_mul_deriv_ordinaryHypergeometric_add_self (b : ℝ) {w : ℝ}
    (hw : |w| < 1) :
    2 * w * deriv (ordinaryHypergeometric (1 / 2 : ℝ) b (3 / 2 : ℝ)) w +
      ordinaryHypergeometric (1 / 2 : ℝ) b (3 / 2 : ℝ) w = (1 - w) ^ (-b) := by
  have hsum_f := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) b (3 / 2 : ℝ)
    (by simpa [Real.norm_eq_abs] using hw)
  have hsum_df := hasSum_ordinaryHypergeometric (3 / 2 : ℝ) (b + 1) (5 / 2 : ℝ)
    (by simpa [Real.norm_eq_abs] using hw)
  rw [deriv_ordinaryHypergeometric (1 / 2 : ℝ) b (c := (3 / 2 : ℝ)) nonpos_int_three_halves_ne
    (by simpa [Real.norm_eq_abs] using hw)]
  have hsum_f1 := (hasSum_nat_add_iff' 1).mpr hsum_f
  rw [Finset.sum_range_one] at hsum_f1
  have h0 : ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (3 / 2 : ℝ) 0 * w ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  rw [h0] at hsum_f1
  have hcomb : HasSum
      (fun n : ℕ ↦ 2 * w * (((1 / 2 : ℝ) * b / (3 / 2 : ℝ)) *
          (ordinaryHypergeometricCoefficient (3 / 2 : ℝ) (b + 1) (5 / 2 : ℝ) n * w ^ n)) +
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (3 / 2 : ℝ) (n + 1) * w ^ (n + 1))
      (2 * w * ((1 / 2 : ℝ) * b / (3 / 2 : ℝ) *
          ordinaryHypergeometric (3 / 2 : ℝ) (b + 1) (5 / 2 : ℝ) w) +
        (ordinaryHypergeometric (1 / 2 : ℝ) b (3 / 2 : ℝ) w - 1)) :=
    ((hsum_df.mul_left ((1 / 2 : ℝ) * b / (3 / 2 : ℝ))).mul_left (2 * w)).add hsum_f1
  have hbin : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n.factorial : ℝ) * w ^ n)
      ((1 - w) ^ (-b)) := by
    have h1 := Complex.hasSum_one_sub_cpow_neg (b : ℂ) (w := (w : ℂ))
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hw)
    have hre := Complex.reCLM.hasSum h1
    have h_lhs : (fun n : ℕ ↦ Complex.reCLM ((ascPochhammer ℂ n).eval (b : ℂ) /
        (n.factorial : ℂ) * (w : ℂ) ^ n)) =
        fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n.factorial : ℝ) * w ^ n := by
      ext n
      have hp : (ascPochhammer ℂ n).eval (b : ℂ) = (((ascPochhammer ℝ n).eval b : ℝ) : ℂ) := by
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_natCast, ih]
          push_cast; ring
      simp only [Complex.reCLM_apply, hp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h_rhs : Complex.reCLM (((1 : ℂ) - (w : ℂ)) ^ (-(b : ℂ))) = (1 - w) ^ (-b) := by
      have h1w : (0 : ℝ) < 1 - w := by linarith [(abs_lt.mp hw).2]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow h1w.le, Complex.reCLM_apply, Complex.ofReal_re]
    rwa [h_lhs, h_rhs] at hre
  have hbin1 := (hasSum_nat_add_iff' 1).mpr hbin
  rw [Finset.sum_range_one] at hbin1
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_zero, mul_one] at hbin1
  have hres := hcomb.unique (hbin1.congr_fun fun n ↦ ?_)
  · have hres' : 2 * w * ((1 / 2 : ℝ) * b / (3 / 2 : ℝ) *
        ordinaryHypergeometric (3 / 2 : ℝ) (b + 1) (5 / 2 : ℝ) w) +
        (ordinaryHypergeometric (1 / 2 : ℝ) b (3 / 2 : ℝ) w - 1) = (1 - w) ^ (-b) - 1 := by
      convert hres using 2
    linarith
  · have hb_rel : b * (ascPochhammer ℝ n).eval (b + 1) =
        (ascPochhammer ℝ (n + 1)).eval b := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp]
      simp [add_comm]
    have h_ne52 : (ascPochhammer ℝ n).eval (5 / 2 : ℝ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num) n
    have h_ne32s : (ascPochhammer ℝ (n + 1)).eval (3 / 2 : ℝ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num) (n + 1)
    have h_r32 : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
        (3 / (2 * (n : ℝ) + 3)) * (ascPochhammer ℝ n).eval (5 / 2 : ℝ) := by
      have h := ascPochhammer_three_halves_div_five_halves n
      field_simp [h_ne52] at h ⊢
      linarith
    have h_r12 : (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * (ascPochhammer ℝ (n + 1)).eval (3 / 2 : ℝ) := by
      have h := ascPochhammer_half_div_three_halves (n + 1)
      field_simp [h_ne32s] at h ⊢
      linarith
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    rw [h_r32, h_r12]
    have hfac : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfacn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    calc 2 * w * (1 / 2 * b / (3 / 2) *
          ((n.factorial : ℝ)⁻¹ * (3 / (2 * n + 3) * (ascPochhammer ℝ n).eval (5 / 2)) *
            (ascPochhammer ℝ n).eval (b + 1) * ((ascPochhammer ℝ n).eval (5 / 2))⁻¹ * w ^ n)) +
        ((n + 1 : ℕ) * n.factorial : ℝ)⁻¹ *
          (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) * (ascPochhammer ℝ (n + 1)).eval (3 / 2)) *
          (ascPochhammer ℝ (n + 1)).eval b * ((ascPochhammer ℝ (n + 1)).eval (3 / 2))⁻¹ *
          (w * w ^ n)
      _ = 2 * w * (1 / 2 * (b * (ascPochhammer ℝ n).eval (b + 1)) / (3 / 2) *
          ((n.factorial : ℝ)⁻¹ * (3 / (2 * n + 3) * (ascPochhammer ℝ n).eval (5 / 2)) *
            ((ascPochhammer ℝ n).eval (5 / 2))⁻¹ * w ^ n)) +
        ((n + 1 : ℕ) * n.factorial : ℝ)⁻¹ *
          (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) * (ascPochhammer ℝ (n + 1)).eval (3 / 2)) *
          (ascPochhammer ℝ (n + 1)).eval b * ((ascPochhammer ℝ (n + 1)).eval (3 / 2))⁻¹ *
          (w * w ^ n) := by ring
      _ = (ascPochhammer ℝ (n + 1)).eval b / (((n + 1 : ℕ) * n.factorial : ℝ)) * (w * w ^ n) := by
        rw [hb_rel]
        push_cast
        field_simp [h_ne52, h_ne32s, hfac, hfacn, h2n3]
        ring

private lemma hasDerivAt_mul_pfaffHypergeometric_neg_sq (m u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-(t ^ 2)))
      ((1 + u ^ 2) ^ (-(m / 2))) u := by
  let H : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) ((3 - m) / 2) (3 / 2 : ℝ)
  let w : ℝ → ℝ := fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2)
  have hw_lt : ∀ t : ℝ, |w t| < 1 := fun t ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [abs_of_nonneg (div_nonneg (sq_nonneg t) hpos.le), div_lt_one hpos]
    linarith
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (2 * t / (1 + t ^ 2) ^ 2) t := fun t ↦ by
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1
      ring
    convert hnum.div hden hpos using 1
    field_simp [hpos]
    ring
  have hH_deriv : HasDerivAt H (deriv H (w u)) (w u) := by
    have hball : w u ∈ Metric.ball (0 : ℝ) 1 := by
      simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using hw_lt u
    exact ((Hypergeometric.contDiffOn_ordinaryHypergeometric (1 / 2 : ℝ) ((3 - m) / 2) (3 / 2 : ℝ)
      (n := 1)).differentiableOn one_ne_zero (w u) hball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hball) |>.hasDerivAt
  have hHw_deriv : HasDerivAt (fun t : ℝ ↦ H (w t)) (deriv H (w u) * (2 * u / (1 + u ^ 2) ^ 2)) u :=
    hH_deriv.comp u (hw_deriv u)
  have hpref_deriv : HasDerivAt (fun t : ℝ ↦ t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)))
      ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) u := by
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u) using 1
      ring
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(1 / 2 : ℝ)))
        (2 * u * (-(1 / 2 : ℝ)) * (1 + u ^ 2) ^ (-(1 / 2 : ℝ) - 1)) u :=
      hbase.rpow_const (Or.inl hpos.ne')
    refine ((hasDerivAt_id u).mul hrpow).congr_deriv ?_
    have h1 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    have h2 : -(1 / 2 : ℝ) = -(3 / 2 : ℝ) + 1 := by norm_num
    rw [h1, h2, rpow_add hpos, rpow_one]
    simp only [id_eq]
    ring
  have hprod := hpref_deriv.mul hHw_deriv
  have heq_fn : (fun t : ℝ ↦ t * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-(t ^ 2))) =
      fun t : ℝ ↦ (t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) * H (w t) := by
    ext t
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    have h1 : 1 - (-(t ^ 2)) = 1 + t ^ 2 := by ring
    have h2 : -(t ^ 2) / (-(t ^ 2) - 1) = w t := by
      have hneg : -(t ^ 2) - 1 ≠ 0 := by linarith [sq_nonneg t]
      dsimp [w]; field_simp [hpos, hneg]; ring
    have h3 : (3 / 2 : ℝ) - m / 2 = (3 - m) / 2 := by ring
    simp only [pfaffHypergeometric_apply, h1, h2, h3, H]
    ring
  rw [heq_fn]
  refine hprod.congr_deriv ?_
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hpos_ne : 1 + u ^ 2 ≠ 0 := hpos.ne'
  have h_ode := two_mul_self_mul_deriv_ordinaryHypergeometric_add_self ((3 - m) / 2) (hw_lt u)
  have h1w : 1 - w u = (1 + u ^ 2)⁻¹ := by
    dsimp [w]; field_simp [hpos_ne]; ring
  have h_alg : (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) * H (w u) +
      u * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) * (deriv H (w u) * (2 * u / (1 + u ^ 2) ^ 2)) =
      (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * w u * deriv H (w u) + H (w u)) := by
    have hsplit : -(1 / 2 : ℝ) = -(3 / 2 : ℝ) + 1 := by norm_num
    rw [hsplit, rpow_add hpos, rpow_one]
    dsimp [w]
    field_simp [hpos_ne]
    ring
  rw [h_alg, h_ode, h1w, inv_rpow hpos.le, ← rpow_neg hpos.le, ← rpow_add hpos]
  congr 1
  ring

/-- Indefinite integral of $(1 + v^2)^{-m/2}$ on $[0, u]$ via `Real.pfaffHypergeometric`. -/
theorem integral_zero_to_one_add_sq_rpow_neg_half (m u : ℝ) :
    ∫ v in (0 : ℝ)..u, (1 + v ^ 2) ^ (-(m / 2)) =
      u * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-(u ^ 2)) := by
  have hcont : Continuous (fun v : ℝ ↦ (1 + v ^ 2) ^ (-(m / 2))) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun v ↦
      Or.inl (by positivity : (1 : ℝ) + v ^ 2 ≠ 0)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hasDerivAt_mul_pfaffHypergeometric_neg_sq m v) (hcont.intervalIntegrable 0 u)
  simpa using hftc

/-- Scaled integral $\int_0^s (r^2 + v^2)^{-m/2}\,dv$ ($r > 0$) in closed hypergeometric form. -/
theorem integral_zero_to_rpow_add_sq_rpow_neg_half (m : ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∫ v in (0 : ℝ)..s, (r ^ 2 + v ^ 2) ^ (-(m / 2)) =
      (s / r ^ m) * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-((s / r) ^ 2)) := by
  have hrew : (fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2))) =
      fun v : ℝ ↦ r ^ (-m) * (1 + (v / r) ^ 2) ^ (-(m / 2)) := by
    ext v
    have h1 : r ^ 2 + v ^ 2 = r ^ 2 * (1 + (v / r) ^ 2) := by field_simp [hr.ne']
    rw [h1, mul_rpow (sq_nonneg r) (by positivity), ← rpow_ofNat r 2, ← rpow_mul hr.le]
    congr 2; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(m / 2))) hr.ne' (a := 0) (b := s)
  simp only [zero_div, smul_eq_mul] at hsub
  rw [hsub, integral_zero_to_one_add_sq_rpow_neg_half, rpow_neg hr.le]
  field_simp [hr.ne']

private lemma tendsto_pfaffHypergeometric_neg_sq_atTop {m : ℝ} (hm : 1 < m) :
    Tendsto (fun u : ℝ ↦ u * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-(u ^ 2)))
      atTop (𝓝 (Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / Real.Gamma (m / 2))) := by
  let w : ℝ → ℝ := fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)
  have hw_tendsto : Tendsto w atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun u ↦ ?_⟩
    · have heq : ∀ᶠ u : ℝ in atTop, w u = (1 + u ^ (-2 : ℝ))⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        dsimp [w]
        rw [rpow_neg hu.le, rpow_two]
        field_simp [hu.ne']
        ring
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      have hu2 : Tendsto (fun u : ℝ ↦ u ^ (-2 : ℝ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop two_pos
      simpa using (tendsto_const_nhds.add hu2).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    · change w u < 1
      dsimp [w]
      rw [div_lt_one (by positivity)]
      linarith
  have hlim_hg := (Real.tendsto_ordinaryHypergeometric_one_left (a := 1 / 2)
    (b := (3 - m) / 2) (c := 3 / 2) nonpos_int_three_halves_ne (by linarith)).comp hw_tendsto
  have hGamma_eq : Real.Gamma (3 / 2) * Real.Gamma (3 / 2 - 1 / 2 - (3 - m) / 2) /
      (Real.Gamma (3 / 2 - 1 / 2) * Real.Gamma (3 / 2 - (3 - m) / 2)) =
      Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / Real.Gamma (m / 2) := by
    have h1 : (3 / 2 : ℝ) - 1 / 2 - (3 - m) / 2 = (m - 1) / 2 := by ring
    have h2 : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
    have h3 : (3 / 2 : ℝ) - (3 - m) / 2 = m / 2 := by ring
    rw [h1, h2, h3, Real.Gamma_one, one_mul]
  rw [hGamma_eq] at hlim_hg
  have hpref : Tendsto (fun u : ℝ ↦ u * (1 + u ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
    have heq : ∀ᶠ u : ℝ in atTop,
        u * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) = (1 + u ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have h1 : 1 + u ^ 2 = u ^ 2 * (1 + u ^ (-2 : ℝ)) := by
        rw [rpow_neg hu.le, rpow_two]; field_simp [hu.ne']; ring
      rw [h1, mul_rpow (sq_nonneg u) (by positivity), ← rpow_ofNat u 2, ← rpow_mul hu.le,
        show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]
      field_simp [hu.ne']
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    have hu2 : Tendsto (fun u : ℝ ↦ u ^ (-2 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop two_pos
    have ht : Tendsto (fun u : ℝ ↦ (1 + u ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ))) atTop
        (𝓝 ((1 + 0) ^ (-(1 / 2 : ℝ)))) :=
      (tendsto_const_nhds.add hu2).rpow_const (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
    simpa using ht
  have heq_full : (fun u : ℝ ↦ u * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-(u ^ 2))) =
      fun u : ℝ ↦ (u * (1 + u ^ 2) ^ (-(1 / 2 : ℝ))) *
        ordinaryHypergeometric (1 / 2 : ℝ) ((3 - m) / 2) (3 / 2 : ℝ) (w u) := by
    ext u
    have hpos : 1 + u ^ 2 ≠ 0 := by positivity
    have hneg : -(u ^ 2) - 1 ≠ 0 := by linarith [sq_nonneg u]
    have h1 : 1 - -(u ^ 2) = 1 + u ^ 2 := by ring
    have h2 : -(u ^ 2) / (-(u ^ 2) - 1) = w u := by
      dsimp [w]; field_simp [hpos, hneg]; ring
    have h3 : (3 / 2 : ℝ) - m / 2 = (3 - m) / 2 := by ring
    simp only [pfaffHypergeometric_apply, h1, h2, h3]
    ring
  rw [heq_full]
  simpa using hpref.mul hlim_hg

private lemma integrableOn_Ioi_rpow_add_sq_rpow_neg_half {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    IntegrableOn (fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2))) (Ioi 0) := by
  have hdom : IntegrableOn (fun v : ℝ ↦ (1 + v) ^ (-m)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hcont1 : Continuous (fun v : ℝ ↦ (max (1 + v) 1) ^ (-m)) :=
      ((continuous_const.add continuous_id).max continuous_const).rpow_const fun v ↦
        Or.inl (by positivity : max ((1 : ℝ) + v) 1 ≠ 0)
    have h_eq1 : EqOn (fun v : ℝ ↦ (max (1 + v) 1) ^ (-m)) (fun v : ℝ ↦ (1 + v) ^ (-m)) (Ioc 0 1) :=
      fun v hv ↦ by dsimp only; rw [max_eq_left (by linarith [hv.1])]
    have h_eq2 : EqOn (fun v : ℝ ↦ (max (1 + v) 1) ^ (-m)) (fun v : ℝ ↦ (1 + v) ^ (-m)) (Ioi 1) :=
      fun v (hv : 1 < v) ↦ by dsimp only; rw [max_eq_left (by linarith)]
    refine IntegrableOn.union (hcont1.integrableOn_Ioc.congr_fun h_eq1 measurableSet_Ioc) ?_
    have hIoi1 : IntegrableOn (fun v : ℝ ↦ (max (1 + v) 1) ^ (-m)) (Ioi 1) := by
      refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -m < -1) zero_lt_one)
        hcont1.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun v (hv : 1 < v) ↦ ?_
      rw [max_eq_left (by linarith), Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg (by positivity) _)]
      exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    exact hIoi1.congr_fun h_eq2 measurableSet_Ioi
  have hcont : Continuous (fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2))) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun v ↦
      Or.inl (by positivity : r ^ 2 + v ^ 2 ≠ 0)
  let c : ℝ := 2 ^ (m / 2) * (min r 1) ^ (-m)
  refine Integrable.mono' (hdom.const_mul c) hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun v hv ↦ ?_
  have hv_nonneg : 0 ≤ v := le_of_lt hv
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by positivity) _)]
  have hmin : 0 < min r 1 := lt_min hr zero_lt_one
  have hmin_le1 : min r 1 ≤ 1 := min_le_right r 1
  have hmin_ler : min r 1 ≤ r := min_le_left r 1
  have hquad : (min r 1) ^ 2 * (1 + v) ^ 2 ≤ 2 * (r ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (v - 1), pow_le_pow_left₀ hmin.le hmin_le1 2,
      pow_le_pow_left₀ hmin.le hmin_ler 2]
  have h1 : (r ^ 2 + v ^ 2) ^ (-(m / 2)) ≤ (((min r 1) ^ 2 * (1 + v) ^ 2) / 2) ^ (-(m / 2)) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (((min r 1) ^ 2 * (1 + v) ^ 2) / 2) ^ (-(m / 2)) = c * (1 + v) ^ (-m) := by
    rw [div_eq_mul_inv, mul_rpow (by positivity) (by positivity), inv_rpow zero_le_two,
      ← rpow_neg zero_le_two, neg_neg, mul_rpow (sq_nonneg _) (sq_nonneg _),
      ← rpow_ofNat (min r 1) 2, ← rpow_ofNat (1 + v) 2, ← rpow_mul hmin.le,
      ← rpow_mul (by positivity : 0 ≤ 1 + v)]
    dsimp [c]
    have hexp : (2 : ℝ) * -(m / 2) = -m := by ring
    rw [hexp]; ring
  exact h1.trans_eq h2

/-- Improper integral on $(0, \infty)$: for $r > 0$ and $m > 1$,
$\int_0^\infty (r^2 + v^2)^{-m/2}\,dv = \frac{\Gamma(3/2)\Gamma((m-1)/2)}{r^{m-1}\Gamma(m/2)}$. -/
theorem integral_Ioi_rpow_add_sq_rpow_neg_half {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    ∫ v in Ioi (0 : ℝ), (r ^ 2 + v ^ 2) ^ (-(m / 2)) =
      Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / (r ^ (m - 1) * Real.Gamma (m / 2)) := by
  have hint_Ioi := integrableOn_Ioi_rpow_add_sq_rpow_neg_half hm hr
  have hlim_int := intervalIntegral_tendsto_integral_Ioi (a := 0) hint_Ioi tendsto_id
  have hlim : Tendsto (fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, (r ^ 2 + v ^ 2) ^ (-(m / 2))) atTop
      (𝓝 (Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / (r ^ (m - 1) * Real.Gamma (m / 2)))) := by
    have heq : (fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, (r ^ 2 + v ^ 2) ^ (-(m / 2))) =
        fun s : ℝ ↦ r ^ (-(m - 1)) *
          ((s / r) * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-((s / r) ^ 2))) := by
      ext s
      rw [integral_zero_to_rpow_add_sq_rpow_neg_half m hr s, rpow_neg hr.le,
        rpow_sub hr, rpow_one]
      field_simp [hr.ne']
    rw [heq]
    have hdiv : Tendsto (fun s : ℝ ↦ s / r) atTop atTop :=
      tendsto_id.atTop_div_const hr
    have hlim' := ((tendsto_pfaffHypergeometric_neg_sq_atTop hm).comp hdiv).const_mul
      (r ^ (-(m - 1)))
    have hval : r ^ (-(m - 1)) *
        (Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / Real.Gamma (m / 2)) =
        Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / (r ^ (m - 1) * Real.Gamma (m / 2)) := by
      rw [rpow_neg hr.le]; field_simp [hr.ne']
    rwa [hval] at hlim'
  exact tendsto_nhds_unique hlim_int hlim

/-- Full-line integral on $\mathbb{R}$: for $r > 0$ and $m > 1$,
$\int_{-\infty}^\infty (r^2 + v^2)^{-m/2}\,dv =
\frac{2\Gamma(3/2)\Gamma((m-1)/2)}{r^{m-1}\Gamma(m/2)}$. -/
theorem integral_rpow_add_sq_rpow_neg_half {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    ∫ v : ℝ, (r ^ 2 + v ^ 2) ^ (-(m / 2)) =
      2 * Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / (r ^ (m - 1) * Real.Gamma (m / 2)) := by
  have hint_Ioi := integrableOn_Ioi_rpow_add_sq_rpow_neg_half hm hr
  have hint_full : Integrable (fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2))) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    refine IntegrableOn.union ?_ hint_Ioi
    have hneg := hint_Ioi.comp_neg
    have hev : (fun v : ℝ ↦ (r ^ 2 + (-v) ^ 2) ^ (-(m / 2))) =
        fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2)) := by ext v; ring_nf
    open Pointwise in
    have hset : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by simp
    rw [hev, hset] at hneg
    exact hneg.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integral_add_compl measurableSet_Ioi hint_full, compl_Ioi]
  · have hIic : (∫ v in Iic (0 : ℝ), (r ^ 2 + v ^ 2) ^ (-(m / 2))) =
        ∫ v in Ioi (0 : ℝ), (r ^ 2 + v ^ 2) ^ (-(m / 2)) := by
      have h := integral_comp_neg_Ioi (0 : ℝ) (fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2)))
      simp only [neg_zero, neg_sq] at h
      exact h.symm
    rw [hIic, ← two_mul, integral_Ioi_rpow_add_sq_rpow_neg_half hm hr]
    ring

/-- Upper tail integral $\int_R^\infty (r^2 + v^2)^{-m/2}\,dv$ ($R \ge 0$, $r > 0$, $m > 1$) in
closed hypergeometric form. -/
theorem integral_Ioi_from_rpow_add_sq_rpow_neg_half {m r R : ℝ}
    (hm : 1 < m) (hr : 0 < r) (hR : 0 ≤ R) :
    ∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2)) =
      (1 / r ^ (m - 1)) * (Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / Real.Gamma (m / 2) -
        (R / r) * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-((R / r) ^ 2))) := by
  have hint_Ioi := integrableOn_Ioi_rpow_add_sq_rpow_neg_half hm hr
  have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := Ioc_disjoint_Ioi_same
  have hadd : (∫ v in Ioi (0 : ℝ), (r ^ 2 + v ^ 2) ^ (-(m / 2))) =
      (∫ v in Ioc (0 : ℝ) R, (r ^ 2 + v ^ 2) ^ (-(m / 2))) +
        ∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2)) := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Ioi_subset_Ioi hR))]
  rw [← intervalIntegral.integral_of_le hR,
    integral_zero_to_rpow_add_sq_rpow_neg_half m hr R,
    integral_Ioi_rpow_add_sq_rpow_neg_half hm hr] at hadd
  have hsub : (∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2))) =
      Real.Gamma (3 / 2) * Real.Gamma ((m - 1) / 2) / (r ^ (m - 1) * Real.Gamma (m / 2)) -
        (R / r ^ m) * pfaffHypergeometric (1 / 2) (m / 2) (3 / 2) (-((R / r) ^ 2)) := by
    linarith
  have hr_m : r ^ m = r ^ (m - 1) * r := by rw [← rpow_add_one hr.ne', sub_add_cancel]
  rw [hsub, hr_m]
  have hr_pow_ne : r ^ (m - 1) ≠ 0 := (rpow_pos_of_pos hr (m - 1)).ne'
  field_simp [hr.ne', hr_pow_ne]

/-- Algebraic upper bound on the tail integral: for $R > 0$, $r > 0$, and $m > 1$,
$\int_R^\infty (r^2 + v^2)^{-m/2}\,dv \le
\frac{1}{r^{m-1}} \frac{1}{m-1} \left(\frac{r}{R}\right)^{m-1}$. -/
theorem integral_Ioi_from_rpow_add_sq_rpow_neg_half_le {m r R : ℝ}
    (hm : 1 < m) (hr : 0 < r) (hR : 0 < R) :
    ∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2)) ≤
      (1 / r ^ (m - 1)) * ((1 / (m - 1)) * (r / R) ^ (m - 1)) := by
  have hint_dom : IntegrableOn (fun v : ℝ ↦ v ^ (-m)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have hint_lhs : IntegrableOn (fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2))) (Ioi R) :=
    (integrableOn_Ioi_rpow_add_sq_rpow_neg_half hm hr).mono_set (Ioi_subset_Ioi hR.le)
  have hmono : ∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2)) ≤ ∫ v in Ioi R, v ^ (-m) := by
    refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hR.trans hv
    rw [show -m = (2 : ℝ) * -(m / 2) by ring, rpow_mul hv_pos.le, rpow_ofNat]
    exact rpow_le_rpow_of_nonpos (sq_pos_of_pos hv_pos) (by linarith [sq_pos_of_pos hr])
      (by linarith)
  rw [integral_Ioi_rpow_of_lt (by linarith) hR] at hmono
  refine hmono.trans_eq ?_
  have hm1 : m - 1 ≠ 0 := by linarith
  have hneg : -m + 1 = -(m - 1) := by ring
  rw [hneg, rpow_neg hR.le, div_rpow hr.le hR.le]
  have hr_pow_ne : r ^ (m - 1) ≠ 0 := (rpow_pos_of_pos hr (m - 1)).ne'
  have hR_pow_ne : R ^ (m - 1) ≠ 0 := (rpow_pos_of_pos hR (m - 1)).ne'
  field_simp [hm1, hr_pow_ne, hR_pow_ne]

/-- Large-$R$ asymptotic equivalence of the hypergeometric tail integral: as $R \to +\infty$,
the ratio of $\int_R^\infty (r^2 + v^2)^{-m/2}\,dv$ to $\frac{1}{(m - 1) R^{m - 1}}$ tends
to $1$. -/
theorem tendsto_tail_rpow_add_sq_div_asymptotic {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    Tendsto
      (fun R : ℝ ↦ (∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2))) /
        ((1 / r ^ (m - 1)) * ((1 / (m - 1)) * (r / R) ^ (m - 1))))
      atTop (𝓝 1) := by
  have hm1_pos : 0 < m - 1 := by linarith
  have h_upper : ∀ᶠ R : ℝ in atTop,
      (∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2))) /
        ((1 / r ^ (m - 1)) * ((1 / (m - 1)) * (r / R) ^ (m - 1))) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hden_pos : 0 < (1 / r ^ (m - 1)) * ((1 / (m - 1)) * (r / R) ^ (m - 1)) :=
      mul_pos (one_div_pos.mpr (rpow_pos_of_pos hr _))
        (mul_pos (one_div_pos.mpr hm1_pos) (rpow_pos_of_pos (div_pos hr hR) _))
    exact (div_le_one hden_pos).mpr (integral_Ioi_from_rpow_add_sq_rpow_neg_half_le hm hr hR)
  have h_lower : ∀ᶠ R : ℝ in atTop,
      (1 + (r / R) ^ 2) ^ (-(m / 2)) ≤
        (∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2))) /
          ((1 / r ^ (m - 1)) * ((1 / (m - 1)) * (r / R) ^ (m - 1))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hden_pos : 0 < (1 / r ^ (m - 1)) * ((1 / (m - 1)) * (r / R) ^ (m - 1)) :=
      mul_pos (one_div_pos.mpr (rpow_pos_of_pos hr _))
        (mul_pos (one_div_pos.mpr hm1_pos) (rpow_pos_of_pos (div_pos hr hR) _))
    rw [le_div_iff₀ hden_pos]
    have hint_dom : IntegrableOn (fun v : ℝ ↦ v ^ (-m)) (Ioi R) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR
    have hint_rhs : IntegrableOn (fun v : ℝ ↦ (r ^ 2 + v ^ 2) ^ (-(m / 2))) (Ioi R) :=
      (integrableOn_Ioi_rpow_add_sq_rpow_neg_half hm hr).mono_set (Ioi_subset_Ioi hR.le)
    have hmono : ∫ v in Ioi R, (1 + (r / R) ^ 2) ^ (-(m / 2)) * v ^ (-m) ≤
        ∫ v in Ioi R, (r ^ 2 + v ^ 2) ^ (-(m / 2)) := by
      refine setIntegral_mono_on (hint_dom.const_mul _) hint_rhs measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := hR.trans hv
      have hsq_le : r ^ 2 + v ^ 2 ≤ (1 + (r / R) ^ 2) * v ^ 2 := by
        have hdiv_le : r / v ≤ r / R := div_le_div_of_nonneg_left hr.le hR hv.le
        have hsq_div : (r / v) ^ 2 ≤ (r / R) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hr.le hv_pos.le) hdiv_le 2
        calc r ^ 2 + v ^ 2
            = (1 + (r / v) ^ 2) * v ^ 2 := by field_simp [hv_pos.ne']; ring
          _ ≤ (1 + (r / R) ^ 2) * v ^ 2 := by nlinarith [sq_pos_of_pos hv_pos]
      calc (1 + (r / R) ^ 2) ^ (-(m / 2)) * v ^ (-m)
          = ((1 + (r / R) ^ 2) * v ^ 2) ^ (-(m / 2)) := by
            rw [mul_rpow (by positivity) (sq_nonneg v), ← rpow_ofNat v 2,
              ← rpow_mul hv_pos.le, show (2 : ℝ) * -(m / 2) = -m by ring]
        _ ≤ (r ^ 2 + v ^ 2) ^ (-(m / 2)) :=
            rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hR] at hmono
    refine (le_of_eq ?_).trans hmono
    have hm1 : m - 1 ≠ 0 := by linarith
    have hneg : -m + 1 = -(m - 1) := by ring
    rw [hneg, rpow_neg hR.le, div_rpow hr.le hR.le]
    have hr_pow_ne : r ^ (m - 1) ≠ 0 := (rpow_pos_of_pos hr (m - 1)).ne'
    have hR_pow_ne : R ^ (m - 1) ≠ 0 := (rpow_pos_of_pos hR (m - 1)).ne'
    field_simp [hm1, hr_pow_ne, hR_pow_ne]
  have h_tendsto_low :
      Tendsto (fun R : ℝ ↦ (1 + (r / R) ^ 2) ^ (-(m / 2))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun R : ℝ ↦ r / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsq : Tendsto (fun R : ℝ ↦ (r / R) ^ 2) atTop (𝓝 0) := by
      simpa using hdiv.pow 2
    have ht := (tendsto_const_nhds.add hsq).rpow_const (p := -(m / 2))
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
    simpa using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_tendsto_low tendsto_const_nhds h_lower h_upper

/-- Elementary reduction at $m = 2$:
$u \, \mathrm{pfaffHypergeometric}(1/2, 1, 3/2, -u^2) = \arctan u$ for all $u \in \mathbb{R}$. -/
theorem pfaffHypergeometric_half_one_three_halves (u : ℝ) :
    u * pfaffHypergeometric (1 / 2) 1 (3 / 2) (-(u ^ 2)) = Real.arctan u := by
  have h1 := integral_zero_to_one_add_sq_rpow_neg_half 2 u
  have heq : (fun v : ℝ ↦ (1 + v ^ 2) ^ (-((2 : ℝ) / 2))) = fun v : ℝ ↦ 1 / (v ^ 2 + 1) := by
    ext v
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, rpow_neg_one, one_div, add_comm]
  rw [heq] at h1
  have h2 : ∫ v in (0 : ℝ)..u, 1 / (v ^ 2 + 1) = Real.arctan u := by
    simpa using Real.intervalIntegral_sq_div_sq_add_sq one_ne_zero 0 u
  linarith

end Real

end
